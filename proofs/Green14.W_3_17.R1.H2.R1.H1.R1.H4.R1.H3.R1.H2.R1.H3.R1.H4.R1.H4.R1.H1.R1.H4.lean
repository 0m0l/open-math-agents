import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H4`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4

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
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, true), (106, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, true)] (rootT 1) :=
  ⟨(brp 145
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
(brp 99
(vacF 99)
(brp 95
(vacF 95)
(brp 91
(vacF 91)
(up
(br 83
(br 121
(br 105
(k 9 13 0x5a48d534a08b908690a2d408d62d4d2728a9c22521694a54d0b4a9a574bba7217d29ab485785c8c915ec58558af5dd5d504f50ba9fa3d42344a45caca5dcc54c424c4a453cab98a988a094d2527a824c4fa9e2ba55cb547429a4545a8af38415ea69390ae9692d457a827a82bcc519298ace4a8ae91d2d22ae7e8a78ae957534850b48b953d6514729e8a85346e95e1fa2d48a85a54d28e579c22621fa454b953d6714d094a9a9882ca63d4f5e4a6a3aba9622822725344e415ecea1aa0ace0ab132dbb1618b5a4b7aeeba94d53c3d45851529aa3829a27d9566ca785f4f521abb86e90d59436668c9f0c52651d55c3d4132ab96f4745042d2a79574744e4e12d426a51c9c96a27428eba862d5d13a9c9573d4b90b50ababa534f53246b02faa6936628a09c20ab2ee55d5d0ae9692dea096a304f50d197955c5dcc596953d1d0b394708123a5a926264af2545345a8aea1a1692d4bc94d47451c9c94d16953d152c559)
(br 101
(k 9 13 0x3647595713e4e94d04e9d629a70a2a0a398a2d4eb0bba2a2de5ad513850d0ab9832deca97704ea324d47096f5fcdd0a794d4c4578454baa9a4c49c9d61d625227276a627e8528a79592bc654a6969062a9a469d6a889c89c93129ec289c9515345450d0ab99530e53d4d2728a9c2b388e8a0868cad6559b366ab87e87f51ceb0fd2de1574c4a78c21493ac55c7ea6206361cb78af53d953742bc5a8ae95729a75811a568c13ac15e2727591a6eaa21473ac8e8768dd4c4fd04355130e9c9692de7e95e15e4749d0648cab12a6947454e159c1c22d50d0ab96f3851503ad355bc1156249d16aabb2a05aa82b7b560b54348ead2ac90e03f4eb5754715715751c55cba8af0b3aba55ceb5357f0988a6aceab88e93109929a4a4eb5742ce758bea629c91a0628b3947454af38459cb087ea521fa7896f3ad692c40af6ad692a20af70c3842d27095e15ed9b0eb380912d28a9c2a8ade10e09a9da34413a4696926cbba3a2c22ee4749d21a70b361c209d4747091a2da5d4b384db0ecab66ab86c89a82ce2193a26a78b66ab8ab8234ca886c3810d8763c2fac3b46a896953d2f)
(k 9 15 0xa7a3a29a14d2444eace16f13a8e94d4bd5100794bcaca1aa6ad20a6ad297aa28a8b58bd98759d3917b1fa1521770f6949513f5690b4a9a18729ea68264b95452f2b28a9920aca724d4c515923a4d4870a795d1e451856497aa2504c927453c28c438a795951d5114d0a3977315595750d37414d4549c89d2a214d454474a6aa24e47959c26aab8a889d29a3c83c9f2625572de51d9515153d5905456f4d4a695909c9625648e85655729e9a9e21754d4265512ba8682a24e4788feac85449cab25297a0ae92a2c4450a8a8e55c5654d2ba8696f09a93129a26a535591e49d314dd023aa894d2f4a30b7a6a26a4e4a492a534a509f14a2e58107885a54d2b25d49aac22a2b798a26a454b91e4d9086a8e30e584bb94f3022c58751c5856f5749c8232ae831595316b482958b5454d05aa1a232ae951504574595572a25353959c4e43d4868fd28c254a897a161534535393043f49c962c883d414aa8a1a4d8b784e951375191c228e4e42a24e479534c5564d13ac0d919d6706751cab8545470c91a22b2bfaae07e244ab8ab86e2a21ea6892eb38d61412ba3757b068af65184e4609ba36470ab212e0d91a23847913abd8bd9565bc5f5dc2ae434c12de2de2925a95138415955db323a6890e0fd5a4544a6a2a1695345354714d5645bc584b7b0e9789531404557f2f6e1ab2a385e91d1350a517a62ab2788a895d274dd2bcb3)))
(br 117
(br 112
(k 9 14 0x2c259ca5a3a2a28693503154b5446c82a57d2c266a9a0a8a3a2b28aafa4d411a6255123a4d50d05b4c54349aa520619474549a8f221a1514348e98a30e51d15235610acaa26042b2619894543340f2689891892a51523c15222a544c52d233479048879314c0951023d872a45ea2a46ac222a0a55448a90e1b234aca9b2169655152a2b3862860595235591e4604ac962868314cd4a54d32c12a3447905515929642a522fa0be98ab394b5b4ed1ba30617a375574d411ebf8478468bd5855708d0bd5845cace0b39575f48f046afab0a968aa7226a4fc23c30eb195743430d2953429a4e4d10a394f6149a996c185c8b116a2fa2e5390468588a55a4ca8f2658ca8b51311772bccb06891e4345c96205aad2654d12547b1390468dd5349c9a2027440a9a4c5952bc8e9964381514354d0ab951275312724a986b3816313a6192a2e45ab4a046952c38658c38b193a5a4c35349c84685c93aa8a2a13908d09d252bf969254c309d030e4690a548ae474cb16ac2a960a5ac2534a92a2157474bb8a68a6a3a2fa9891e4356916916d32a9f94b06192a1632559553529334fd)
(br 94
(k 9 14 0x10d26a13f28cb389f29656aae1355842b29a8519595450d5340f1172b1a6a5353915705a8973d48aa7223455c12a5188d5349caa2013a46aa251a9a2523c5393145345c80695a44ca9a4ba2a0ca92e5c82e57d3c5390352ae9e223499474fd3441514749a9e25f45450d2b21875442eaa89b23054d0ae91a4d462a726e861d290504a14a57509d5441752baa3aae0834a454ada078aae5851d2ca2ca86aa2608544b90868d24c4a68a394d32a16265421c693c51d5a4106c3846aae29a57469c5958762c5fd6352c2ea5757717f2ba55d6d51c2da5dd7f2ae14d2cac38a69632caae92619155c874fd293f4cd16f21a584948988ac9095b57f0564b192e8696f252b485bc5f1291fc2deb087e9e22a28e9592da868b79021fa94a9636e55c2044288e198de518428b08c79632b2474f110943494ada2721634e4f121a2c61e2348baa622ea58d6d4a4fd1392de5e494a6a5882748d0545752525089d141151564949e24f99a195214474ab8ae9315d49c96a09f9295d4a105d8d1a7e4a5753c47f1612525349c91a13a584294b08594a31822749915727e5bd7543415a5f5753c55117510d2de15728e18751d61474f15a43c5390a39633c44fc5dd695d5293f45bc6544a4a355d3521ccb)
(br 124
(k 7 10 0xb68545474749a82eab0a3a4d434423ab096f34e654cd2b55705a8628b55bd351da1155bccd9953269a8ba9355f5570aba2a4740b521d574d56123c2d45d42c6b699a76a5265834462aae1b21b23451504c88732ced5841573b4cb4a539)
(br 97
(k 9 14 0x18ab0859d5113a86946a681e535304079474768a595aab854458479055d51244316a88f2b395a09d0f2628bea3212a4342a5150ac91a1732ce3293262aa251a9a22a2347a82cea6afa2969498a9c8be8b195753454432a3157d2c24354d1611729cace27217d544b0a3a18713abe846a1a0f2b0a9aa59fa6887e84d4ad0a309a946c58c153429a15128caba6a4c8baa327e93a0b3aa218aa5946163312a685194f2c6a89fa869ba0a8aea2751d14a0464ab8f247afa0c52a2144464b49623cac2129464b69692ea11ea885448c92918a2c8950fe4e946a6894852aa21872c694a32608162438f22ae61c1623425d57d5351923c868b188d1692c23c96517516161cb1973163182234644b99751e55753428d474a4fd33429a7e94d52cac8f233455c5790e28c58cb38b19675349a8ed1e57517529628cfd1fc52c5749c969534c51393f5670a583c99a21b0e0c397f0ec244436cd5723c3b49a9570588c54c4fd05d47f374264ac98a0d95d5350ed5048113102b254479655751469a86ea824eade0f21465346297526a7e8234ed059c8d534cd048a9a1324098a4783148d052d152c6a694126a3c93ab08ac8c3aa216d5842eab6ab23f4584b88c796f30e5a5755454b26a5042c4544b484395958d670588a361cb3a8e31e0a95b47eafe18ab487e91a2fe604c798728d4b5350d019a2b262a9a3b4274fd52d7f05fcd1aea628629da29632a5fd753f466d3555c504ac8604b29faa5ade1bf0ec52466aee5bd634a4cb)
(k 8 13 0x304a6852d391623049b0a594955c2c6655654e57b0a5aae534574be9652c228c5f478ace2caa5a726285e53f29658429a628b94e4fd1472de1e22d595046a624e4a08ca89f94d2727e90eb38508b50c52da27c790b518a2723c91aa58534fd2725bc5bca3aea3323f4265890874e48d14907b5b44c89f0795357f2c453418ac782dad3b86bfa961021983a88d59cb7846a7e55c3f8f22ea588b52056d14b27e534949393f455d3521c234629cf0650b15d49b0b513a16a40a962b9466589a85d5490c54c45d4c0a6aab8302ba9825743049d5342c69a8c54e4dd16115252455cb294929a9894105dcc55d46580a952d615f460c1a524d774fc234bfa8eae9fa2ea11aae855c9f11a9f949282b684f9951465054d4a4cd)))))
(br 105
(br 118
(k 8 13 0x15753d3128212955c2fe304c31eaae818a5d52930c709faa68bb9651860c32cac5a9a1863844c8ab1dc55ca096523539048a9a5043c430cb295d69c708b52348f1329c87085f4e12ee9c83141869cafa58cc5a9a989fa132424618948ab084aae2a4c32b44a4a69faba92a04c94d2455d21229a55c55ca7a6a6081c2aba6a7e93914d15729a3f54f0fd2ae61ace0beaba584991862925049ca12ba962055a92534abafe2625342c6b08bbaae156baa9213e15d5848d4a4cb00c95dd5d16d2ba9f84aa9acaa527e99a0398de30da707eac66586cca78c369c4a4b786183b136d98988bea92a7aae3b847494b1a2ba5247890d0f54a42d46cc9b07153ccb55c34e55d6d2ca9c81c230d7d4e4334255a50c09c230d854a4fd23455c608989753f429a9c82d4b88c54c48e9fac5898851cbea3ab08fd1a74e5c716126216a156384fd4e40c54e48e9fac484e4fd535635fd4b)
(br 112
(k 9 15 0x1225a5511b20d124c2c6c69510ab14724c61ad24a99a2c45a4c09851b23d54b11d17d534252a690d59c06311e8e94d6145a8949eaa5aae0ab33405a475335614742c466a9ac28545594d41522ac8d13a2962c50d0cd0cd634234d9162059d872a48d162b4ac28a99634e5dc5fcbbac60993d46eaae062d4d23c4c9ea0535872348f1622b21fca68d92651559c18b2b247957061b16d3856a9a264f5061d633162bc618bd9696248f0588c31fc6c9328aa969c88a94f14d4d426212a55d4d28eb48b68b1a9a51d293340af2554d0c4a8e1632d221aca8b8a9e469891692c54d454614326b4a8e55c61415e4ab2aa6a520af32653d692ae5442546c8615874a4a884aaaea6a6204aafaab951061c61d632557d0c296211e61b16a6a72b38c49710c491e5fdbf115252c783254d16d4c430eb0a52d3831e6fd7d4e4988b1a522fa584bc89c931614b68b196f1728ab422fe14d455bf14d18629a9c92963c534a8985061afa534c4ac25b4b8b4ec58820a69713d42fa5c86cac64696d163316bfa9a2fa585394545fc26c6b563316468c3615870c48c3454588b51696157915c58c352468b954429ac5858d852aebea720b3615312642fa62d690b797d61cd3ae216f6745b5a754431eb196d2d2a68625155851d52cfd)
(k 8 17 0x272be861d632cea69475fc0caaeaa693aab98611d2526689a866996b09390cd2ce51cfd11d1712d22ba5249495aab82ae8e93553c579964e40ae9695d5471572c69aa3a4a49c9fa5886582551d55c4a49a91d19a7e99278862cb48bfac6a68aca720cd23c2d258ccd4a45fcc102fa69d5d29aa59475fc0cd61c5a494acea69350b3afa4a54705ca3a1a2a696f2521a71e4368a388655a96479fa17f564057481314c39fa5a44ab16a695923d6704c94d5fc94894863cfd34e1fcab23d4b4e4534a58a695a4d40d3a3aa5a624d56f0ae84c93530559026da71325fcaca3aa597218a2640f2b389519a56814d61ccaace3c89506d142669fa94aae618668b4a5205354f69d670948b930d4b13530557055d4d28e948ae89f9474a4cd055a3a53455d2952cfd324f5)))
(br 101
(br 118
(k 9 16 0x16f69cbb8a79636340875745d54f42c19a2945bc875d56d2d44c49a93914d272be8ae9355bcfd0534c31c2948aba621574c4a681e47f26a3f4c323a4e88491d2d57521c13f5b5290beada38549163534cd1631492720815b49d09d434314669e2ab96f4bc2742248496a00fe9891d1c21e27e90a4e84fd1d2d48759c55c2d455a3a061adaa4a52534cd07d950c1a3a3845d4629862ea2d49b13f03857d55d391311c227217530d293f54d0b68c5094a627e9861862d56352c791650baa72a59350b5524a6813cb513923a4d4f126c6196214d1e25853902d5c75b4b1a965bd2f1631575b470852d610e15251d14b17d2caa4a62534177186ae94d3f45d4156bb8c3574a698a29a2eaa489f95751d6d4a4cd5fc42427e84a163f49a851cc3957574a583254b3f49a93f474296c396f2ae9884c484aae51cc182fe84ada34e63cbf9831328e93152c9b0c9aae2ae848c395727e8e83c44d90b1fa4399abb85741492d448902b08609e20a496a438c92751d1570f110255ca6aba988624b8aae31257462aea0b6a92abafa2960d396ab6983132a49415850953c2ee30ea7aba5bc3042ea1e54129a5255d0948f29cad61392527e83283c8ea4d8c552cc328c2de52c55a622ae4fca5a3a4a45b45048eb3230218a594b6b32a489f9634a4cd02d56126a8e82ceb6aae989e233a19a8e8668c32eea0866a920b552c2d49a90e244274c31293356109498a23ab39313220c3b4e8e931252a5aaeae852cb29574c4524e14e415d26acc8438ae957296b09653251d2622c24d430d5d4a4385393f48d)
(br 112
(k 9 16 0x9495127219a0ab335295343345442b56902922049d5448d4bc1945699ab0a3a2ae5a41693348d584334a895702e95233569434282544cd14f2a24e455851c7916252d293f42d6a49412d215619a1527e91ab0a3a0a89ba308a6afe2a24a4ac9412342bc8ead28690ac284e8b487912255ccd058d576544fcb1b1a5a457a523642a2312a5ade2ac59ca5a7218515c163535852bd293f43f4a0951141334544990a3ad20915454d03c8b1534fd2bd0d2942d2544cd0a499a19a545575f425e84848969296a88b4823d47234cd5845a41e5390b4879334a88669b2b081e5394a54d0b4a961694fca5a52059d63694d9534364564b38f20c35a4cd5450d3142de6c8fd27209c93aab8869b210d3649ca5e3f5950abab229a7e85892f4e57f4d42b2ab98714d59ca58534ac99a6182bc5491ac4859cfd2aea38a88ab9594d56f029a62ad23c8c483f4b12bc55cc382bd4714b2ae6186e2b263d6f33423a58c318af61c6d45a54753ca92356109c94d26a48858cb691d52cfd2b214b2b2618aca8e625570a5aae1864bc2baa22b29aade0a3aae3f57f0c315911d61c4e59555c30acc9892967e91ab093a28e6240b0986d395752c31a4c96118d18aaba7e1572d2caa8eac83658725e0b4b0e2bb222a4649690fd2d2c48911b2c381e4d9312caace1891872cea395e1925a4c55b4c08b48d90c5132abab2a68ab813a58d9555cbbab22c53543424452c8e9fa0ac91a5a5611691223f55116918730d4d18f2ee4fcc3a8e66858c2154b174534cd1590b3ac661d4d1e4d92ad15)
(k 7 13 0xa50a69b22fa8c82da58d4d2753930c2044d458d4d30cc90a784c4ad4d44fd1d2ac4c4618ab8baaa29a82c648a6a2c65a8b110e2a25249f848885594ba99a559ba4a4f90b193f30e4387914107510a8e9293342b255d1d2c4474584fd04d51d26cd93241612825651d2d44e4146548ab98d146ac8b397542c3f90a4d48c89f9575648747429e519630acaea55c8591915754487424dd2f4f1)))
(br 97
(br 112
(k 9 14 0xc694d5ac5845caae59c0b1afe55cd14554b05f55714d59cc522a2f42ce4695e1ea45412a1e4c51eab384881725088d315575649d23c4748685851d21a2a85348698a3d44e4a8a6a4e82551d1ea37486b1a28e1ba4881e54d21a0f2b096f3642a26356f172aba2a14b5bc334a893959ca385345098a3b51d1da4549a8fb18d2849d1493349110d19a62ca39875a430e5bcc517a1515bca699a1ea5343893aab91e9783d4a912f33454466884851d1d29ab489d4bc52cbb87aace9c8fe1392d2a690d047561272524a8a5e334c526a4889789c9510c91ba9793a30a11a7a9352a4474cd55cad052c5fd3114b4e57d0bea962bc11a5a52933415eb48684b4b162bd3959d4d02bd694349c8989512522ae2bcb48d9535670a6ad208f535293359505a4795845f40f255ad21562f24e8d95453109d18b2ae58427457aa2b385a58b2c2a5a721675341e42c6bf93a5a54b4a585254057ad217f2bc54ac6b394703ca9aa5a520624c2ade5f49d52c17f58d4b5a41674a46cac655d4d4c4163316a6ace29a5b42dac493aa5a727a80f25489d52c08f1a71ec9d52c5bc5c8b79322bc13ac3b1697aa20c395623ccd1630655632d2c3b1655d2f0c3ada30eb185b5a708d2fec396962d4b5342d6c38c3a9a55c2fab1861d631a7584b4b16a5a728a806558b5c462d4d58d872de156172c586c98b5bd5116f55d2f4d4fd)
(k 9 15 0xad18229a16532aabac69c8a5860aba2ca655393f413a18a47a5e2ba4c4a68a494d252b698206fcbfac628d4d29694828451a9a989fa6685443fad626a4e9610aba6a15928253589058d8762cb79574d4f54bc8682753522a3e45049a93929a7a94623a43452c9c94d055ab2535352327a9820a5a3a4e4a89352ac51c28d4f05596f4c54b2a2b88a89472f40f559cb18398b38feb58b1a5e5596121aa69fa6c83652f0a79514d4989fa29a4d44d46290b4bd411324d4a88a49192b2a68604aca9a4d5391514d4a88c5296a68b69510c55353962c504a8ade518ab8ab8555d48c82055742c55ca68990a4a5e26a544beaae3c84e56715169cab8abadeb58fe568859511715bcc1065515324988ab8c399116f55d710c596f4bcba862cb7a5e5d595545352721634d45d51916d4e44c46256329618958d3962d4d3f49d09d18236413a4c8c14e45c4a69353f41fc1b24ca722ea58c59c66aa27e83f5873056b09c8fd1fc26a7eade3d82458d1511352165449d2646084c4b2a960c5b0eb1861d634e54d04ca6a08d0eec3ac65b5513f52f2ac3043326a5710d48a3265753022ce13aa58c08c39811b2d48bf98717f30e97b12b1a9a29a17553c99544fd434dd))
(k 6 9 0xab0fd324a684c4f114d25e5597a25e4e421c57aa2978c129a5e8c937421c55c534fd334ac8a88315514740c9585572a29a94d4bce1))))))
(br 87
(br 163
(br 121
(k 9 14 0x1c205d595584ac96a1ea2da7eaf29494901aa669eabaa82058a527e90d0f51793067e99216a3341964585aa52534fd14f0c918533541434e105d4b55042d52905dccd12a2c4b53f4a69a6b488687e8d521a4c859cba9fa0a319ac9a1aa786a8b681aaceae65ed594354154425ea885b4cd0605b3346bf969564b505f4c3a9a708b08b134c0e198ac18d32eeac8306d29aaa4aea1750594fd2ea6a9612fa97b0e167654b08614d50dd435650b499a0d55952f2eabeb26a8a9e8a818a5fd594fc7e8ac8c519a3023f44c956be82c4c4ab2312a09e21892a2a78bd8629412f6cf8594c903b96262b86aca1a0990dd5d4ce94d56423429a628559ba2d5590c4a827a92a2925345a82d4ba93a175312cf8b5454a6ab258826d77282669a60b526c1bb61cd2a52bd832c7d3f41835245ca8209b1fa3e85997f2c25aa52b68649890cd5441752fac998754515292a78488cd0b93124d9ea0f21825f4c5079177504949a60d35049b1a65f4b10f24a434c33e6457f1d51425f58326dc324431213a3256d70cd297d3158328c5fc33e5fcceb0657c9b1772ce0f2bf9a65a8c486248f504bf8694bfaea94af6ac9aa11a21c11a3c4b115c0a3454b92c20b90b110ec19fa949920b68bd3c54103564598a58899434dd3ad5d)
(br 117
(k 8 14 0x2b54d18333e7e8544fd73c0c327494a9a5ec306534a897b1832f69499230cfd28c454438438519512527e8b0a9a648f918605a9754740c65a9fa2ce8a90e589961862f42ea8e91508ab0e30ea8975275610b11925c8474ba97a78a5e173374584c9151189325831320b51c2e390e15d234b49628e81e4e14541e47284e9ba3e57508a88aafa4e8394a8a965a428c588a930d0d252a699619622a688196345150d1475613840b52d28eac23c4c94bc2eae785899628c15d15d59d61474574a6864c26c8b13251b06949920cb2c4326688b908d2a265ace4bce13f4570bd1863244341c2325610d11c28695a2fa3740773157f30e6185442ba4e98ab099251a9a0a6992385672ea0b392a2523c4324972c4535fc1a2708ce0ae8575835851d05748b132c1a52648bf986519fa1922a23128a9a23143442a25d51d0ca9a28aac24e822cc908b0c63b8454b29a23246b2e42fa584545752f4f14bdc3)
(k 9 13 0xb3af27e959474a0aba29a28c1465fc4354d57459c25ec396753d512627e9ba048ac2564244564a68f28a9aa0cd2ce08692a2356714cfd5a42b253515244584b5167544d50c3830a58a52cf8c49954a48eb3eb3ad27e91e06051d584a695a17f4348f1610c4ac25644346aa9abfa960d588d5847e9712d2c3aa2979c215114d30e59c8f4bc7e859c68d692f216628c6eadaa68a58995050d0312be9ea2fe23d670b11874c4caaea28d6905698132ab495d146a6a520fd2da3355d0baa82574504a6adaa58518fd544d53942ba05d5953554f544989fa2fe21aa88a7a2a04e90ea68b6995544910a6a2acf8b396d01a2cab36b3aa27e8235150caa82868a097711e428c5474334618d1455610cd1a26550d2946284796121a8aa9a22d791a2116344791864a455b0a5348a9622c22ac868d1252669fab49c215d0fd324b51ba2c419f5652906696a055aba859468e85451d0bbaba949fa6a9e204c91e618f914f35470856cd5a9a2a2574573546194d53c30d3128c29a434c32521755f4949f221a4a44352f1293f4e121c2925343fb3e08d30ca30a69c23e42faa6986b499a729961c21692bab397519a478709934a4b08162baa3a39433433e5a45a5614554d384cb084afe1092babf8cb15d14b2babf8948e52faba91e0cd23c23ce515d5fd7b1b425229ab3959574a881ca9491e5840ac989574f12128eafea592216152c2feaca2a1292c4e52d4d50f51862526a8989293842ba558a69315fc3859303c51d262bf8264bd11d3542fa4a4f530c8f5d4950e12524c44c4570b6a9a1e28e9315fc07d574f11c2659620688cebf85a48c97a4a46a8f10a68d15a4949c24787092932ccd3f4d3)))
(br 179
(br 121
(k 9 17 0xacad23360c93f46e86e9d6564990ca97162cc9818acab1664c8115aa781aa37421ccb61c990354fd6cd4f4755107eb16326ae8708709fa34c31457432441956c58ca8bd2b2789baa8a62056a9e6a8eb0658a515a254e11ea2f46081c3314e11a6c5a9eb48334d516b22d511192fa2b2868af82c5792325647d09111a1e46f34c13a648c10648b1274dd3ac57c3f4cf8a31a133ae19226945199f564649291f411d1e5790911461a66259f564948de6aabaa682cac3b6664cac99b0709962b2ae83127eb6664cb4a9ea68b09890634cfa9e574d516a16a69867c9116a70ab21c221c326a79fa32651aa28a843812abc82e58915c58aba03cb4aac98a05cad67e8b599328c66aa26a82b2624d51e2b58ac8c9aa2a78b53746245a45e4d55345a9c28e85dc5a9fa3d4366aeab21592d4d30fd16a70a529f8454be9c23d42525955b2d40b92c4fd05a8bd3d4d317d29a0b93f44e9962f4e10b529a3d4d55e433e62cab2fa3c433e5b55b095146a6862ab22d4d509916a70ad616216a12a7a9a6142142518bb98b1e42f6634d333e1bb366bd98d33e62ab26a8ac862d4d1322c47a8628b51a6ac9562b24e8698bd99f16aac9aa6eaba9c8548a8a1a3245e8b48234b519216a4a81025088f15ccd3d42c4a885eab22d45dc142ae8ca9022b99a869a60c28c299a868b50b094d3351d1eab4819a86b0aa893938415162d4d1951962d46685a9a6ae8a895d1060d319a2d55d5f45756f15d2a2b581a65a8a36653f2ac1a6ae866851acaa8a1a2a22a25ec668d327217a33469abac2832c5eaa234d7516a789ba0d32da668f119d172059bc2bdaee0c92b266870cc4ab2488ac96a69aba1191a67a867d4d385390a791d1e44746692f5ec1722cc468564b91664749915c2cc6f28d5135541)
(br 117
(k 9 14 0x1e2272438a68294f122a979395440a69798a0a6a5e4b84b8f60b4a9a4b86516a439fa68832666c87544a093921a6e8658314a30c55854d051aba47465432c6549d5854d3f40af9e2314b2a3a1710a310ec593a2e51554411562c9d2d2a69414bcc90c92825849c819297a3a4e43221322b47954423d39454d11411322a22a25ca2a0b55851d32cf9008d23cc55843a6a8ade9789c823a535613152f18c09362c479a215f2c4bb996338234c50a6a2a2a28e84e8b93245349c85347914f23a4e4a691a4798a9780caa2a97aa232a3ca1a5f4b088f5345f539344fd11514f29a5048d23a374282469621fa31429acfa2a0992a2a69414347932c5703446495aa68a881ac4a9a223d4d3f413a23d4d272c9822a688fb17aa88345515bc5348aac2978654b4a9a4e416d66d511fab788aac2039569504544995350d32c8738425e8e821c4a8a3534fd0fd25eb784e41ea7ea9a2b82c4689fa43870d5f5fc5049ca5e1fa4bd6f04bcbfb660b521d9b474534fd5848f0fd01fa29b16a8a5e14d32c2a228d4d3f45701ca478a89fa28dbb5345bcb099618b5452f21c9d0b095132ca083de2843124c8a92b2d9b76438624576fc6ccb998b57d4d434c3)
(br 105
(k 8 13 0x186949ea32406f254668ce7082d22d48f15a7a8dd0479ea394588af846969282949ea4a8b119cbd0b496d39464c62cab2da7a85a85a91e8a9c29c82b89f8728f50c3afa12a6184e899122689c2a6afe05f43345ea52a69ea6185355f04ca9a2fa9c8ae7091e09526429e534951bc1875f42c4d1534a79c2339fa0574911fa9c94f5dc25248848a9a04cb0ea694f3f5bf0a113f15d0ad12a15c535057764c22aac86195d03c9ea0ae6195d3f448a9a1fa2d4c582645a8f20e12b2358b1284628ae1652dabd95d15b3f4674e57f0c316a296564a094d1ac334534a085c8f107a846558f214b282544ac9722727a8d62bb7e3165fc4a4544911513f54d17f0b51ca1fa2d5a962c3f45a97f6cd3957c8f354434058922ae9e2394d5055b660de5fdbf0ab57cbb84554d272394534d114b42410aa68e550457384cb)
(br 101
(k 8 13 0x57cb50146aca720cd312468c51fa94aba2a23f51d3541395747e9aa17d4e44e46490e6185d4a597d474a08bea72354f93745446688d1fa0a32944c8ca9292d458ca892e0b6ade65446a8216913286a9a1fa9490e6189c860d6f4c41755bc6a8b95b5412be4a4f93943f48a97f11529a5fcb114b272af8bf88f0f607eb1258956df8a0aee2a24e44e4a8a1229a544cd072a9a08d1162e4454795f53967c6e88d4545050d1152c4544a68a6a2a3c8e512f3347f151282434314869155844553911514129e528c50fe57d4d5a453c2523c9514e45a4a892904a5395fc468daad25889894f1a230c79534fd15c252a68534a0ac28e8b0854561434264a0909050a1ab483f5612525bd9521585086a9a0bca52459fa528a09391fa5345050d0a0afa5bca690d1fa418535291954349c91a7289c84c89d16f21acf8aa2d22a29f94b04693209d2acd15345f5396251521ce1)
(k 9 14 0xa093929a6e89c8978fd2f4e5021cad5340855451d2725352f14d2524e4fd3840a6a725747931452c9cabe0a112a1dd4b03691e1dcc511a51862462cbf9293122b95d534322948c68a319f1e4102c888d6d4c5a9a9c9fa15f4e416d535393f43f43f43f56b25e3590e1190fe1dd390b5a5e52d6b2fa52cc5a725185bc773043244e4c585198b6254d3f4ab02feb18a3624a8a9a8686546b0264af8f2255395ac18a3f539296bf84e44e5191aca309107e9323d82645588e518a694f2825452f1dcd537429614d11a48aa233452cb535447412a3550d504a686cd4d2d25bcc5aa29781bf62d4b2b2478d5015c8f31402545710e3691e949ea08d6345fc469226aa9a9c8b7862d690b592aa895b4c423c5e895316655293d43626552934a65569132312312b4a524a81dc4aa52624d558c6546aaa2a68615292a25f43162fa94b0a169179285293d409515d7f11a6aa9a9c9fa70854494a622ea2a25bd2f504146baa962a22d238454afa3541955a451b12314314970b6b126ea1a05a4955fd6315f19f3765ac5190e468af92e94a9a1c218a6fd4d0cf8a35345b4b19fa17a28c5a91ebe85a8b196d3f4d50469690a331589067c8d534e1062d7f5a55f1692ca57411e31563534fd4a539394c3)))))
(br 187
(br 156
(k 8 13 0x25e02b264a315b264fd0f21324697215d3ccc505195f16b146ac9aa1aa3952930c3cc3582fe6a8e114c4547e9e6589a61c211a28c7e8708a35f4b08728a34a4c30b59aa0b9264e13cc730ac98a05f55d31559354708ac8b58fd1635f4dd02b2be9ba4c8fd384c3159162699561a63445ecd50d61e23ac3f43d54116a7992a0b69caa483ccd51a2aca5e05e9a230ceb0fd34c34cf32c49715903f4d517aadb7664c1ba518519691fa5882c4519aa2b26e8e12accb0e10688dd2f58b3ac1593747a8d55741a6ae8574d51a67aa820fd34c7085d4979ea2ba5acbeab26a932798ce0533444d4af9ba3cc0fd146559ba16126456855a5e708be85ad754a4519ca618708cf9635f43f5290fd58422a708164af8345636cd99374ab0618f9374708618f91c2728559612fa8a8b09293f45732c87)
(k 9 13 0x3746aaea385594541e616f474e11cab483cc8585c9fabaaba9883856b0659c2b083f4c31ca19675aea0cb0649d6b0b063260d53c4728eb32d755753504bcbe9c21d6b0a3a2523c4b08669611caba9611e22b8708f12accb1752d60e55d4c32ca474669aab183ccab2c21ca3ccd54541ca618eb1612522ea728f1156658be8b504b996789aa182324668bd8f1374564668ac9322d4d53cd5d52421a394cb18b2c297821a619ca1c23945850d32c5bcb58669ea34a53cb2959434f35a46ac728c91bb2ea08d32cbdad66a81aa949991bb584cd0d79a3354648dd1a334d6f0469193756b3cd5d5044a47583852905334cfd025c384b164c668a66a8564949aa3e4334e10574f13547c810aca99a624e12ac3f4584e11753e43ac3f4e10e521a859750728dd5d4f95bc1f26e8b58fd384ab21c4b9960d31f4384c49322d41ba3556d19a2d66285d54f16a698254588cd34c132c48cd1a516aac9aaaea3a11a2d428c5a86c4b4b466ccab664789615240cd574d50872d42b2698fd265290d519d2d22d45647a87725467c5a9692c4d319a04daba6a8dd02d4cb3748707aaba3c4b48b52c4634b499f3356d0cd385413cd3f))
(br 59
(k 9 16 0x7e9566e8979c20955fcb589ca5e1394bcfd0ada722d6a694f2965182d47e87e96b11d2f16b28c14f534fd2961fa4d4992a22ad6b28c4d4af858cca864a9ea89fa979aa163534a8a1a6e828dbb051a52146a694905aabea5afe1ba1465342ba5252921cafaea0fd29a9496f2c56b1d31636cc74c6aca4b1268d5f09aaa25056f05b569296312182b4ac6a6a1a29a1d4544af96329e4c9aa979ca11523c32211eb4a9a29a9c9fa15f2d47e81244c84c9faa8ade058d1d26a534c523c29e5451d29a56ac20285893f431456ad2a694143416153d6307294d2445e4b696b3f55116b29250458d4d2c29c9aa979c26188687e8a329e26a474f10ae9352a2a7a1a608648b117d2a2b58312aeb061f22c575055aa297a9e2a28e98a05ad9f4d49faba0adb3e57c9515b28d3903f5652da9f8c4864ca34d4a4aba0911fa28d2f5454f0534a0ada9f8488fd149182518bc89928258aba1725d4146a7a5ea8a3a6a853d2f1620a8a5e2c54f31429eb4951324e13cc32629e7993e1e6af805a8d62b9aa47815d58c8e8f51565b5891632daaf87aa9a6aafea58708bd85ab2623a534524a69392be70afe6a853d9302c66a93230d4d1634e57f3f41222627e8fa23a45411d5753f2727e9327996269814b23db330c29e3c4629e65bcdd00a6a2aa798ab08186478995456f4bce1029a4fa9e5bc0ae799612dec185454d52ca303f54f4d418158d350574756105c54f4d452d1d3c4099594b8aa252c504474a894115c9b5bd2f324eb)
(br 67
(k 9 15 0xcd0beb66a79932be0dd5356b3f46ccb98d59d303846e8d6a8b66afa5e09909a946a684e54d191544fd0a32ad6b0471322345449c9fa2ac58d0d4bc2c67e93909cac652db308a9354e466ad60b55844e90d15121a4e8bd244504a49392d4a4951474a68a694f2728aad2478a896914926a5458116f2d226ab090d1249c95a18b08d2d2b7aa215f2c686a9a7ea5e70829a3f4a78b511a47b7609d3f458d4928217d6553912917d19115a9484791adea9ab581c48f1022a416a4785ad513125f49d03588f5350d2445249c857c8f5f4b785a54d435954bce530c192504b50a693930c544469353e4789ba0815bc8681222993a0816e442d952beb7858d4d2828698629e1024bd6f1727c9ca14d2c213945472a96be90d0b5afacf85acc493945421aa696152c6749a96d5445b5415bc235610a5a8286a5e48845486a5e29a2acb08c2a3a4548699ab489888aa9a4e49a84c569334fd384cb0fd13929a8a9691512de978b79920d6985534a494f22c30ab4a82282524b53342ac53d0d14f0ab0a8a9e8688e29ed99821412625356d1fa1463f5513344e429e31ade135574a89e22da868574bab662d4ab32cdd3cc2c2a586594d7dc1c23258934a32d4d2a2b194b6ec2eaa88658e11929f9e609a9652dae5aa22fa594624c596572c584bea9ab185bc2a2b894d62c9d1e2a5a5e023cb117d4bd4d0568d11922f5611e2a8ac65cc0e51ad4d0830e11acb0a5e11e65a96d98584cb25e2ea165344c58658bd66d2f192a882c24a4d138464865834499366708b797aa894958c60d3f0a3064a9a0e12356132c1c2658395511c7644d14bd4b18c2c2a68869611caa587caea0b19a31e2585f7052b221951e22b5850ad58535068ac26451571c15a4e88f0c108f30d3562d5109d02b535544b49155854d0dd05851d1baa8b5616a608f15252f57ceb)
(k 8 13 0x23c5f57f34c34445486996758244d53941223f43d4f33546881aaa59a63ac354f31bc1aa3c4a59a63cc7593e1561ca52cc31d60f553475830ce51d6a5afe1392926a9e6af92a02455f23cc30488fd2722982bebe8a114ce534c31623d7f0c953ceb0d309f94d29257d1d354f32c416130c2d45c9f226a26a14d4547eb164e8a087eaca2a23f5352e4474f13242c26545cb1617ab097d545150788b099158d512922c2a5a3a504d13ac03c95f5353903c9a357c57ca13f4a098623a799aa012c91354038ada58d4f354f932c2f4eb1350995442cc12ccb1fa14f2f4b1825b6626a5249c8e9b1268d5f23d7d0549890a796d625695350d15f2da5445459512a11e25491354c33952f))))))
(br 75
(br 105
(br 116
(k 8 13 0x2a24c83650d10d5044cab20cb2ac1573f53522a648434ab2be2be3e85453522a4c9aaa78bb83b5392925342923b486baec3ac62d20b8b1e9aaa20b91fa5a58732e8a85358f2724a42e44e4729222beb4b0e22a4359758c21a4885fd5f28e8a8c15648f15907eac25f5711325354f08f15f2e429a5d8a1355634d45dcbe94d18229a234e51da3f52955cc30ab98632458cbb9571512ee55cad4d40b923cb48a6aae619fa0588b955d293944d4b28b8856aae7e8a68b39655f5393b531023d7d0a49511b4d545435458861a828680caaaebe8a15d54928209117d55d5f32a5d5393b509)
(br 88
(k 8 10 0x7e8524a08da6a8a68989fa338be92930cb48c34a5313f429e5c891136568849aaab82f4911365344fcfd474988244d54257f052d7f2442ba7ea3a424670be8fd52d1d5841828ea1a2ee525612ba2857557d1d136534d555ced0fd0ce1495fc15d354914e4574ac9490e51912b25dd5d4e55742426c57424467c7351c9aafe1fa338ae84c8cfaba565470ed19f574b329e284994d557474f102ee9fa1aae915055c9b3b45ca621775742ae45a9a5041a24d86899b1cd3f474f3)
(br 165
(k 8 12 0x948fd29a2ca53430ca09095f44c484a520ab91e3f57d03791e948d65e88c93916329e4a4b90d912215d2fa5c8b317a2ba94aae849aa1fa32cab8c10aba524886a82ad313f41aab693155cc317f0bfada5949133e1aa2f45d41425f58733eaea52aba1202455d354192ae9613f57f0c131a694b095a354cb8c157c3549955c1925855f1322accb474ed05e8d563c5f4948468b4a522ce61d7d53461c61d294e42be5a4c6a72b895f15f65c0ae55ace2622e57d0c5ace65c57d874a4fd30c16d31a9c9221392526194f2ba7e9aa478316625874741695f4bd4c418b5b4ed2b29c8284c3047b1655a9a0c5a9a8c8b69752b230ea6a726aafe15f5649c85e4b3b662b25e59f186a683543551d57cb8b320c305caba6aa3abe8594fd0ba8de2641bd652f411a569da05eaca8499f3541727e83f56529a5f47930d2955cf5)
(k 9 17 0x4c98a2ac72823d4d14d2ae6489c8c13b43f43b5292ba2eaa086144510207eb16a6aba9c9aa0d5156568c13ccf50ad0ca9292cc0c6a095127255cad3542ae569da848648948e535415d2faa09ea7997209494229855ca11291292e4e51470509fa3054d2820fd2d2a69574e4f523cc30fd08e894982ab9390a79720af9165ca3a7e97a2520bd53c84941474d50fd04e55f2824a4b90ca8ea063574b91762b509354e504a4fd182618b195f0f12b46085a54d262186949fa5e8a69392820c353457c9c989574a094214d17aae96364c5057d354f50252aba12474ad1860791663684248e8a12cc61aae6a8fd3b428e5dca097a27c1725a4a097a7a8a68b915d4fca0a3a79817d4c4fd2825e8c91412ae6a87e823cc329a6a9ca1fa13923cab8c130c504c795f09495f4e4ab95a08ca9a1475a5315f414723cc34a4fd1825e8a69920c116330d4d2ba06caba2f5755046ccc597f16363c62d5f0c3282bba726a9ea1292f43544c4fd30c15aae855975191186afa727a857d39424ed0789da037b663982d24654d2825e8a095d1295d54731ecf8a6b16156bb9ea79ace4a85c8b39a31672ae488ab8da6a90d02ea4a97aab8ba8598ae97932eaf8bd55c13f55c2cd4757484afe6a8cb47404e47d1326aaba1775050d0bb947575152e42ae504688af9775e44c89d2e4574a08d117f2ee62c6b2f42f6ab98b3051d3cc2ae5e8c304a55730c55c30d5f0d65e91e17a2642ea1acbd172ab8ab29a6089c94d051ca6aba4246d059d5d32a9c91d26a6cafe2ba4248f17d17768cbdaba424bc97d57c16536abf985575952521826549c97d53417a3a8a12ce5f44749a8509674e49498617a5354f139424950cf97b346ae859a1253c6b55cd509c8a39392ae458c49393444c9722f21672ae6aaba6088a9691822ee62c6b2f4f33d559))))
(br 101
(br 116
(br 132
(k 6 11 0x10b136be9aa19730e5dd411aa5e855c4f9772c642d4915b18a16aaf9414e416a5f4bd102062b2e5185f4592d549262505653b414a55cb4963594be9712825e857c5e95726cb19aaa8a1a0a55f41566555135515)
(k 9 15 0x26a10d2f4648949152649aaf21614d4a59392d426a52d750584b52ea5e5354e4ed17d2961da0ab1aa46a2aa48be85e57d2f42be2c88b10e2f5652d4ed22a9c8116468ed52419562587172a886a96117d0ed5fd290949612fad98d99bb61ccb91eaba6a17d21a1616949a90b6f414a5495710d3058961c76a9a6185f51528232a2ea22c5aaf209d625414344e46083469c963634bb89485cb46aba6a2fa0d555d4d45411a6c8ba9632d50d30d5905a4a8afa534e51da17229431accb2e2fa047b0eb085f4992ee2f4d530c5f43c5712fa5d4fd21c4c85f5712c25e972ab82f4558af8ab3547eafa15617a6a98617155c628518234c8b2eabafa17d17d194c315f2e23e9fa5caa29a81320fa558a89592e57d3e40fa5586cd872ae65c534ab0abaa22ea9a972be8314544ba9634d57d29a1727eac2618ac94917d0bc96161d4d4d4132beaa26aa2aa7852854547434a685a8654b555d35029e5c9572ee9a9fa454c917d08d02b94a0e5264c504688755cb196abea6a11a14a2657d0f3151264b9454f90949ca08b4e4fd0a78b9544bb861c9916a53d6312955d3515115114d22d791352d4a0a1a5e82a29a89a91558ca087e86cc3b11657d8714f2be4d4acb2e26a644314ca91aab91ebe85f4a68b517a9a861c8f4544d4fd58418a534e50a6ac61caaba6a0e532a29acd8ba8c568d572967ea52061d5f2ce2a5690c495f61d63534a08728afac6a58a69590c494d17ac399758d51434c33ac059d395f4c55342c6b29da15b0b8b323c56361c1772f4f10a69ca31a5a8ed4a5574d40ad94f2d4a8afa5281715d5692a2be8be9292d4bd02f56905d4d594ab894d52c61d515f459c68d574a4c3030d851715f54b0b955ced3f531))
(br 151
(k 9 16 0x52d1d2d44d4d52c203449b564b90bb8ab96a6a81aaab967544d1474f305c8d54d426a544c917a1ab19730e4d8a35445442ec5e8ab146a7a6a6aa3a78829a624a0a9e4257d026a2d2a0972a785c8a79672eea0855c872c69ca12be97a00439631fc629329a972a7afa7c85450b2da1772fa2bea8a6a504216a8972a78b695115729285a126a81574d59515710b31a605632daa68bd14b2ce57c312d99a32bea78a0857c81164348518f2b68235872ceb191e27217aa082c6ba98953d352e57d0a48b297d3462e55153c21657d3917d545630a30b92725e94d09cb462e55f5b4d51690a906c96961d635350d30ce513116129a1612d4a68479616358753c3146556d0c3b6666caf85dd09182a4965474a69310f10b096aca8a326230c2da5dd991612be5b5810c08a790e1e5b334658d752e53555c60ca685a8c11ca161474a499760c504bd29ab685f4b0a3a5355f16129a4c4c552c18737667c8755c1775f4abada5953103045cabed68628f22ce58d750cba9658cbb9671951720728b5654b92c2438bd55d6d4241222d55f0d9b2a2c655c8f1632da5d49d5f40a52044887957c2ae5289114659d4d3545d4b18bbadab09869c9da09a96a3956d057d6d4e4146aba6a76814468cc49326284d58d39445445559055d51455092f42f4f31da18a0b547459d1515f39499055d3509947455c4e9870f2a698a2ce55d4d1c44689a9412d4519ca6185a9e6051a72628af89b1465a9da4782c6a887999b17aaba6a28257ced0990a893517c3d87f2f42f4f3454b95f40bd54458d4f05ea72bb861db3336aba6a08d0b9264c309908d1325c9f21a22e4bd4541512f4bb1a20c52646191e0a930c544c90bb16a344bd2751d0aba6a474c082a88b4e45242aeb6a72505093b5611410275571925a8545872ae03daa2a7b2e5e818a2f57555ced4d42d45e99728e13a1872f5755451d3c4eb)
(br 60
(k 9 14 0x3ac8495a1fa19134666c15aa796d655574d4b93b453c84884a521292e4c31091352825c84d49c9722b59512951ced1f2728354f111521a7584c92929a15b4a415d7d30c7c85354f354e514128e0c14d55706556d2ee4d55b4e4ed06a9e212930c53c4a5093547c9ca0a6a8e619d614f5749f9570858c5424a7ab676aea28e1da2babb85dd5d4fd090a0ad275817529ab29aa9f9611351aa394534ed5754f60ca31392a2072ac6a682e56d156adabe5d56d3b5390e5504c30728ed5054f0c19292be6a84e4c31aa7289f860c9498a57d393b50905356d13929a628ab8a52727e9da2522725344a4a69fa768f93953107ea624e4a08618ed13a58486a9a75ace0be92930c2fa4a4c33f43245ca2a434eb04da1253c1392ba6aabe50416d3544e9815f54d17d15757458d4d14d30a574fd4a4c30619aa186949f27289c8a09835d42ad49075a5253455c489092c61862b4eb4e55f14d1094a45b4ba85c8ab5f5393141cabe8628c29712ba94a6253cfd3b54b021a4d9727982e50d157354f1051cc3534314648b94545d50d3ad59)
(br 67
(k 9 14 0x15d3f4b508e96a5e85dcab967474f31290b53c40ad59cf308d30cd111d1513f44749a93a1575645445655747415d2d5473f4f11571fa949921fa5d44d4ac90903f51d26a4d902b08a88b19574d4262a39352727e9e21475d4a58bb8ac97555d354a42c616363cc3a96b08c39631151fab3a9a09d212a594d26aab84a4a113261c1323f8fd51c169284c3132a68ab9774d575434bd3ac26a5049c9721729490d0baa6a26426a5cafa29a5050d0a68fd2beb387e94752c2044c8ab9672e4182274fd2bea3aea949862124e44d41843faea4e44e4fd2e40a79475b54126aba9e21415d4a684c5792fa5dd570a5aae504a69220bcaea9895d51d292f404d45d15aa7aeabe857d7514b55cb39354a4f939414764d870c496d67c9a82e4e55dcbe82e460a624259355c4d42ae9496156d3901723c4fd2c2c39475749cb062ae4e43f94d13957c5350b0c9a3a29a9895711d4fc2fa98a727eace17d61ccb8b092917232e294a4b66ab8a491d14f172475611815341722ad094e55f14929a1652ac2e57d4e423aab9875856d022d6530a8e814a8e97215f5b472a72be82ce728834c4afa527ea960692b4434c114114a5c8a58a5b2e5dc52d4711d29a17294aae7889d2522125e8b90a3a52504b514129a728feb683ac5ca724745286ad6d21258cab9774a55f1492822f49c8b921a1722d4a69391341e25045ca3a9f89c94a858a78eb04e59556cc092929ebb853c5cac6cb87890d19713416a32e729a32e42e4508c13c44eb020cdada5a8d199730c32eb197294aae9a80ad55cb953c16a2b489040aba2949a9728e94d14705a8a151c2d45eaae52ceb4a4fd5d4ed)
(k 9 16 0x2e426c504b18de9482e54f09b232545093542eaa79313e4292af9411412fa4c4bd0b4a1aa69867285c92915614d4c4a791d14932e13694a126284a50929e161424c695d2ea2d51d57c4245c82e5651575d4c10a09aa181474848b9584b55b41563245cac229a575293f4ed05cac229a948a696321a09d2125045052907c7b13e5e82648f1292ae7284ca2a7c82e56121a3f458c584b91752c25aa527684787511d21a5845cabe17d29450a9a2f42645e8af9ca13ab08544a69412a4528a14345330ceb11d1511a214942c244c504d90957430e64d4f2cea8a3a6a9e22965241022f4b55d4296ba9820574a5afa2ab0e09630c4d9829886545584db06a38baaae2ba5d4608be9faa585584b2ee9fa3a1775d4cf99326a5c8c321630664c9b0b52faba87e85c8ab244670b915660aba18265c5c4989faa582ad5d282534b0a7ea784a48114b06f31e4d9775b42eaae8a4aae2b655d3942c17d27d4b2524c42fa26450aeaa4860d5d2ca296618c1aee296baa7262a127684a45c9da0a3a964d8de0d515c378ad93f2ae25855d290c78961bca597a4d8354264949da2baee848a688594d1e25e8132ab9e25f4a69da0572eeab83f43ab062645e85758317a85aea534d553c61cbf8434be92951d751290ab97735494b5254451cbbafa12915c4349497d51c6ed775d44343c6bf9772169497d59d5b09916d53465c5fd314a54b30ce504c863c7f2f5472ae5dc2342a2425611513c4949922ce55c59d390c398f5c4a692952ced15c05eaeacba9e1921da264b915c9f0c38b4afea397705e97116730ea6a1a32e1992952cc33aca3)))))
(br 97
(br 114
(br 148
(k 9 14 0x1674e459d4b074ac619b52ccface0fd67c0fd66d672bea595d51c29ab38bbab62cea5946f18a38b18a094d59c1094e55b1890fd5954b61c07eaca5754b0c512259d4d61d5f1752baa391e28e2ce30eb2a9651b9e1d228c28c748fd5dc57c7eace0e92eaaf8a307a9fa57d6753418d3a5635240d59a35f4b167c8f146386b39fa0fd5d4b3aba3a54706aaba13665d7d16753462c2ce604fd3d48496357c1a323cf52121c35e4b39694c54752d7f1491731166a45e4b9afaa68be95d4d403b95f534b29165f4fd1391b7534d48d497d56ca3644212b295d18932a18a655630644b332a314fd4c54d59c3aa654be9fa3545195d0c15245f426c871461465f4b918a9a833e4d89518a655631910f228c609a34c45f468cca8f228cf55357505f4b48c513931a5a5895345343f41f25f55f23c51b0e1fad1b027a82345eaca3550900de635893f5751792fe18ab38c118928d4d4c54b1952ca4d457ccaa9a1952bea683e8bd14d2fac385c8be91a535954d563032a7e96317abaa6a0b56345eaca1b361c315a3535313a557)
(br 134
(k 7 9 0x3a451afaa79327e8518c4abe6a8a88362625955a44ca5ea0825eb48bca965456d1892d2a785a5952f22c6a78a794b2a2152b19a20a35a44c85496d624c559c5e5511363f4e92d214773ca31472c616231274abebf857cc4ad20a93156d19f3626043056958d2f61d4d)
(k 9 15 0xed2ba5b58928c6555725e0fd1d2caaea26a5441572ba32a6a7e932055c8f1fa76a720b9aae5452f1513a53557c59c2ce5a91e09cace479fa2a22a29c83f4a8b2a2becb85353959c8f14d26a504994bc0bd63c4396d54409a9facaaeaa782fa960b2ace2c5391d226458c505672be5e91e0a31652ea5e8992daa884d4a8abe504314a8b2e2725056723c4d42f4af89952c2d22647e97a4d4b6aa208f2f44ca822fa5e5cb16212294c087d1a226a5341e4b31a297826d350c54e4fd0a8a5e12f2f54b0bf9753a49c89ca96151292e18c49a352d2f57c16d53497a824642daa6a72b3829ab398f6cc5345247e8589632129cabebf8234a30c51fa4d4b10bd65c524544a4b2a1632969c97a18558cb6949535b30731492721da723b4a596379c534a48d1a72e988a9352920c55b53970d5f4bd8702f44ca825252f1691d2a68fd51c0b11463a4bd2f2589671463a466cd98c52a2f7a9a378a6a8e2724d416d2ce1d84e56729225b66c386545eb66cba5e05b52f296d99c361c52d9757d5723c55c14f5d55115155d35028c4797abaa821570a78caa8a6a7e83149906ccb9b02ab8b18afa9ea8a6a2a22d252cbd5052f14b0ab9734bc55c876541523f44da962ee05d32a2fa5e18a47aae5e865d2f0c391e162bf8cb9870f626cbd52c6ccdb8d99734bc2f54b55d5f4e4b95f42fa12aae94615d2344e9322ba0b928c7492f544bd04a92f544254aea7208d3a497a92af85758914d1722d47eaea07eaca5f4afaa2978544aeb122baca8505752f4a69462fa2a22a29a97a312a699555d4f09cace29a1575f4a6a7208d264544bd0c4afaa6a6a7483b8c593629a3d8488b523d4b05f58730aa88c385f4c5abe5448d0ab97285a7297ac61722cc2cd4d15f29a504296bf972b380751a43c889316a69365184e4890f23f4061c5f55d5f4e4a89412e52f5b4d5)))
(br 108
(k 9 16 0x3a4534a8a96c783a8a15dc33e33e558ee21a21a4a8b91fd671672ee5d46243a57166414f4d4e94359708693958c545731751fa5743a50d1731752ba5cac2a383a50d2c229a3f4fb59dcf0a3aba52c748b088e93116121a12a6aa9a7e86a90d42c9a85e8a11f24d9820a590b35575059ca3aba52cd55340c552d4d2ba29a1d4fd5847914b2e6312312ba98f14d56c5345348eb121fab8a96c38868d52c221ac3886ae6a383154d1fa4745646c54d43567544a30c11193547e84e96121a0c498ab3ac6a685d9355744e4c39672c6a6a324d4f51f26a86a93514d4c4fd2545345345756715f26a535751191f2a59aa167534a59fa3c821aa6ad22ce0c51fad5a8e4d55d2721195347e83126a8b93d4c1212a5946163354b082f4a494d58d3504c91a2c258cc5a9a8a8b894d3f41592c6af8fd5349aa1a74afe1fa3a44755f04d55914d2724d4a36a4535670a6ab229a4a8a33ec7c82f5351512c653d4d3a4d50ac85a9d29a8264ac97117ad48f94544d4fd5855708eabe0ba9ea4e8fd23a5585c4b19754d42a29a9fa4742c69a8fd0a8a6a3f4fb0a68fd3a49b2ac151314991fa4eb161393d45d45d5571752be58d514d48a8bca3a17f282524c8aea30ebc8ba88e99561cbface2ceb98c895158c58c11a3f53959d8b534d5009b1225e8b92ecc0b0e1732ee6059d55d350c39815342f4a69d68aac21690ca96961d6353461d354352f)
(k 9 13 0x1721724ca5e1515344e8a5a5214b0a3534aba525084c9290a325e2f9727e8868a6ad25442ae1721572c23eaa2a7a6a14d26aaba527e826a595512e4a68b883f5875342d4b1ab286a2a7480f2519634e413928ca6952139594ababe60852c172a5aba8e9fa0c7ace312a39575444547a8790bd0bd2e49494d28c454768a6ace2fe59c7a9151daab91e9c84749c862a2a4c83b53908d474a89150265872ceb089c89d046a3a8485458732e8aafa6291e978a58a5aba1325c4c494611e5ca9609917a5ca5ea8859d4b05196723d7d0a5b0e59d610b114686a9a32a5344585caa29c9fa759a21352527e93921210b1fa4e49d14d0629fa9c9411e5670252baa8e848ba8ab1750c5425290c10f2a6aba1775d4b38ad9675b53928c13a47557272084a92ab8594c10f2d48d99635f5574e55f0c11872ea59cb1a72a6a5e1395b459c3d83159728cab1634a46341e56d2c662c21258cc58a64d85f49b55c2842989b4bd5f52c5f45f56315756423d0d065d751b4b18ab8be98f58d4d4e45f48694d09914f5346d0afafa09a8da57d91535574548488a8b38a6a8e55d510ba9572a28aa9e10d544524a898a1495d50b424a30b1ab21634554908d17a9c89ca160bd0bd252abaea0772ac21a55c76aea9485dcabaea5eac69a96a74831458c8f0f63c8ae82ea9492a52c9798d4e49d14d11952c2525754b42453433e949ab17561d5b05b5cb26c31ab296d65d4b04c8a13145dca6a3265d674e4a31593124d4ca8a685cd5d5645345ea321429a98217728d2913257cae94d1e44a47c9672740ee9794b57c550a11761464788e26cc14e41469495d0cbaca654ae946d486291959d392fa84aae28e4d41425f49497932a3cacea692f26aab82e55d0951791e5190c39755352952c16d2caa596728c16d2bed49675352f157296296b693a0a116d2ca535574bc56caf95d0a35356705b451b0ea696552c794e4fd3d4d5)))
(k 9 15 0xa685590d172a88868b94fc4fcb54742b29c85749b504be94d0519594e4be94d4a4f5055d9f4d44345a93614126c4d4c10a32ee2da2f65191a254ae8795ec368c39770ae5181e55d0d14bd5726d3913f06655b2aebc859d4d34428c5dc3caceaea727e9ea0dbaf2ac92f13f2a2b3859c6b0dc15d3f54d2823129fb3e27ebb84bd5127e05aab29faee3663b45a80f24fdb3575591972a21e4544d14bd5726d1d3543542ae9aa6214d1390bdaba56d4126cd53d414159cab05197a2d49a9e215d3f42fea493f2a23889f83c8a3574a894126cd5474d9014a9a9566c8d1028256495474d11d20b1a6a789b25e8ab8fd1322c655d4d15632a4a4558a08ab0b1afa4ca9e2ba2ac4c929564b915129e5245649c9494544bcb397716a32651aca09b28c59c911672ee6caba84826c65455a9ea882b25e8ab53c2b25eaae9a941474d52ec1724c817d2652f2728a8314992928e9a23641329482c6869592522754d1772ae59d3910909d5f42a28e9155852f3444d442812a265512ae12f3a5634d4f114d2ae869b25e84bc1467eaa255d3528216a29a55c28d513f48484bc53567544ae9572742ae575352e56104ca6a141544ab9d204bc51b0ea89574d4fd3c455d29324eb))))
(br 163
(br 117
(k 7 12 0xe639e1513754d0b090d544e905c99221a6e9fa5182757d0c08fd4548eac216a2547a8748a33352955c0c39ba55c9d5f40b55b4a8992335614bc574ab9291b303ca1ac387f18711c4a48686eba8be861a1a1922aeac9728a85458f32e1462c23c4869520fd28c8a8b0ad2588989152e5870b29613b461b1e60c50498b0ea582c23c98622a584c914aa8b9e08a9924c95d0a91ba2522e44e9fa618588a33b55715ccb)
(k 9 15 0x53c1aa6c9f219237417a3a88547412228c1223355d3f51d354f103350d2ea545410fd29a0d55451553ce9051ada0cb9a355c8701aa5d5915b4d2aaebba5227e17721c5dcf119a3f88581fd5d5dca317530a61c2e4beac2669791461e25f45c8baac243aba7e8978478cd26c265770c3977326ae8c9ac243aae8e86656d12916d3c5572ca98860c5e45caea7ea9e7685745645d54d304464cd55c0f23f55d1575e457cabaea2ba4547c8fd584574668fd23acc90d3640a332c5aaea07e91e32d870afa3a2da9494d5fccd04bc51a3aca94d2520cd8f2ba92f32c654afac2654afa3a2f49894d07eafa29ac8b3265cca8608b69fa3c84796a28d754a4cd55c3045182e410c519560fd5855f474304668be9fab699603256157d1d252534d552ced03faea3f414d28c7ea9625e535c314d1fa4bd8714929aab83f54b30e55afa14d14d2e6a89465d45a8a894d3f4564ae85d4c1534a88b69faab9aa2ba3f50d37421a6c84790b14d2166599a0a68b99fabea6219a28d1515943551028d5153ca09290a8afa4a5311e4066aaebaa5215153d0d0a894d53caca2a608292ab9da0a35450d0ac98a2a45648731e8aa12749862ba13155ced22a02f25a9fa8e828557326849da1da1663051d3c44a4354949422ae1292d45e9fa3557d3d414f1571ccf10644ccabaaf9da8e8355570a4aae76a1258aea0ed58415d5dca79962ba3c47691e7e87aa9a0ed584a6855ced32c2ba534ed157252789aac8842455c504cb5dc3554f3c45f46a86a8c34a4f51092823265dd2927e1776544a4a694975d573b57533416653cbb9aa1572fe6a99a19615716653cbdabe6aa3a03655d5fc574ca909252ab9aa7aab21611324a4a6931055ac24c4a6afe0c14746692932ced03b4b315d23ad9aae5fcf152c11553c8f2ae2825dc544a696953ccd0ed0594caa92564d5455090b49fa055d875d529535313a4d3))
(br 171
(br 101
(br 43
(k 8 13 0x7699a066a9e424e909d1aa6c8669da5283b4cd14a1091e26e90e1751a68e876a1215f1a67699abb966074a124e8eb19a0669f24388714a334cb9daa783b4aeb26759463764d49c93107e94b34c45936bf8bb87e9d23343f48a9d6b49621fa131374868325151fabc9d6037587264b5a5e1e2a5a3a3343e4798b88f35bc47561046a6a474f153c11d3ac868dd25264a1254819a4bcf33644d47e8868fd19a4089a9b24c4e911521a132575351153247c9d603c451b0e5fccba3a4a54b15d4e44bc3c4a30a7879262c88baa5e4ea6a769720294ca99a3c87e992758272c894617213a648a152c29a4a4a1334ed0fd07e8ed22c668d52525082a48599a3b453c2e452a627e8f2748364669092a226a4eade09d28cd5374c3)
(k 9 12 0x35494852d973463f8a58a58c365c9b086b662be2f25a50d68ceb0a319aed96b6bc2edb310d1952d294b46bb8758d52621794543f5310eb1863b52952c2da09d68cb5ab2619d63b47e8758ed2741822f4e94a45acf14c5355bc4bc668768a58ed2c43cc7699a1d23b4a5a124d8374949f2296534274668ea2f45b5293b42f44a48a8d5564e930dc315d1da17f2f5310849aa262748234bf9822c4ed26c0f2ba85ea5e0ed1fa4d48a982749860a69353f40eaa699a618608d996228ced3ac8f1310d53c4768788668b13b5b314b0ae97a6a8a68a6b2226a6cd753b45344d4812622f4e953c135146c884d4a6b66ba9da7581a365451aea13a28cb953c3a46e8f901fab59a353d913b531296b782927699a564334ac82e4d517f3b4aea964d85c8ad1754744743a5352f413a9a9e61da334334d55354f70c67084a1a18623a424f108ead657484a1ae18a795d1861fa989095bc2ee30db30bb9fa4d44d50d68c478d19930c33269a94b5bceb0eb29e4243f44547e91e2e4c30dd21a14f3f5352041e26e83c4bd3f43c43c4dd1fa9aa62748294c11a93665dd5f1852ea474fd11d42c0c31e48e89c9e285870d8723ab59776bccb9934d4a313519a0a34d45293a4344d4669e219a13912f4d5613048f234584a69490c390928d9105e9e2334525094bc748508dd0ad19a2f4f15d5950cd2720f2285751392941823c52f057499274608c48c126278b220f23c5754d4b93b487))
(br 105
(k 9 16 0x4d54f21229a9885bd3113612929ea68b294d4c4cd14f21226a4a4a6a6274b2204a49897130aa68b6a6a6197766c53c6189a8caa9e47b4611d5941aa43587534988b29712624d4a6b820bc991354bea9a23a9a9315fc3d419d1d262424534cd14d26274b2ad9aea1752f26a97d21a02f9aa2d89b5fc644c69993025f57713126a1aa29a334949d26183545e9ea84b3613914d3a4c307a91d1aabb8b78d553c618eed1ab21292b44a4c311d2126a83d43d484884966304736ccbb8ce1aa4e41dcbe96929a8e9312c41aa8e89ca120c117729a599aa17a4a453cbb8c3354952fa7aab21351ba4c45846a9291dcc305f4bba924c4ed21a849d2053cbb9aacaa921aa1873554f5345641aaa6b6625229a3a47a91e6197715ccd6ec23a424d51e62924d4a898609fb0ed99a31425bc849310b7a62c896202c4d19328e9aa0753042ecd50cd9a329e29e2ba5d4c3284d51e4f50d1a9e79ab20dd4d4584b7a9e061b36b79294c4139594ed21a849d21290d5534cd1771a12fee18bbb3668c36a5fd8747484b861e247b6609b3665dcd1a3a424b111d2624a4bb8292ca94f3554d3357516f19a0fd19a3b529030d3566cc9ade9886a8ed21a849d209c9493557f10966cd1ab2238355591fa1294c4e938e175376c38644ac93f3547e8598c316a2f89f936bf9a302fe6a93630ccd1092627491ed983b4cab36bb8aeeb8354b798630a2123345651d2f442426ca784799729eac8c484dabeaea3a6a9e20aca9a3f4c3162186424a79aa7485353117125257c5d4b2b2e68cb7a120788e6568fd4746cc5bd311871893f51d75c272302332b09494755f03c8fd47498ae24a48d16f0b695d4241aa2ba3a4c5c717117a5342e27e94d09b3545730d7f3b54b)
(k 9 16 0x16b336788a15b49fa524c45b54d15d16a0ae5bd770669e22e49b3643340a499a7890d15d772de0fd2a2234cd21cdd05702d4cd5b416a97a3a2f25755926c26c8e81467a8ae9c9495dcd508704a59321cc91752524342d44c886b46438d629e17a37453cae83599168cc94d56f11e5d828cdd09d5842ec1b35dcd197626a68c518bab0eb58334a5b5e68cfd1acd50518ba8ba8f27499a0e91096bcd18d66aa522be2f466c768a69d2be81d6cd8ba8e91d6d1a9a94853451a5e09d1463caea146334ac9093a41a94e49ab2e66c2ec66b667a9aa4783a47a91e15f29a568a30a3264dd0ed08d19274ac20ba9d23d4cd4a409511226cbb0fa464f51d246b0e5fccb9462f85183c9093a44e8b597f3367a91e3460c39ea4a85fd593747497628c6b355c307eb461faa885648e96568d2f19733668c8e8ac9714c43f52952c56c3646e86e946ba86e8d55645acca9a34bc4a44c4305591c48586099274a6ab786e9290dd4e44786e8274dd2523b46ca962de5849499a7e84a5352a20c528d7504d96a2e45194f0584b513aaf94d47484a9609c93a26a534d93d45aab22925347a8949fa464a899a6a85a8dd29a2a4284668dd0fd22a6491613129a7e8a921609929aa785ca629a82e4fd2162a46b11e3c85c8cd192374a68a79aaa888aa12748ae16a454a692913530429666d6f3ac57c948af9825345185d90909aabe25e28d4d304f50b50b5564849d26a8ac9510e94d45747eac203a5355c4fd23a5c84d4ba8978a3534f514d3a4d536415d265350d799734666d355d484897aa2035a9a3996f0d99c31cd5f0fd2b25a8a30a8ade0d6a69766a9ba3b85456f2521da26a7e9153a44e8b78469291293f46b11d2523368c88d23c15f4a54d0a8ab2524a6a2a748518b09491468e8b6a62534535293b4cd0af9323f4468298ad28c1092d45d8ee28c5642347ea6207eb2aba95f4d49d5bcdd21cc3)))
(br 187
(k 9 14 0xdd30c69847411d34d49314f31d6bd9930c31e64bcc983156125260864d09355750b5a2a7492f5245d4b492f5042fa6e8d9146146618d34e5870ac9561aa2ea162d98608b16ec2ac5d5b3664f33263d4d30b92ec75a7e1751d2d597b3061aa29e588e91412ba53cbb64c4747e8c35ac97ade16930c9f84bd4127e758a08a49611613f53f05d5413a4c314127e7599a282524524c10ab2ec282b79d625e3f486825e28cab4e5872de619ba1353a43a47e89d5f43f4768eb584af8aea1a2be16c7e8a30849ba2ea60c7e9da9f9561690ed28c634af8fd27475b0e2b85d4fd0fd1da3a5350ed1fa4548ca7e05d49d3745746accda1276ada4643064ea6aa0ade6590e29215d2853f0474fd4fc3d539354504292668fd4fc9c9ba1725bc4e499119504d90d505e9ba2826aade5d835432ab7a9ec98ae8848f54e41aaae96953dbb06eccd52417a2c5695049c9e6698eb06ecb916228d4f05c8a3574b48588a3152a488e95d5049cb0e2922c25a45a57553c1723b4668636ecdf818dbb60c3ce438a495965da34fcab0d31fa1753b5350365155642ba2ba7699a425294fc4d464cf308c99ab085959126ab581463655d74d755056f32c67)
(br 195
(br 67
(k 9 15 0x26a2d228cc32620e928c5447884749a9155456f296979d61513f4ad85f56907895f3f53522aa79091750b116d17aa6a1a2c22d2a693502f5950c91e22f51d4bd5157c0853247890d17a518618bd2354b0a094b434296a8a2a04c9823242b59517a25e3a4baa62a8a6ab79d613511a4e84d4b13c4a58789391755055d594988c34e49f8aea9e858b598329e5349ca6a5188489a88d274788d48f9175284c16341755bca6aba2da57d4b27e758788b916152c14631278a9e9a8a794b4c49c9fa769960a6ad214d53d1514d21aa8986282186a787ea626584fd6d0a4ad60a352d2f30c57457c8d09f828d095754129a8585754f296534fd32ced0a0ade57c23c2deb489d16914b2348f4bcc312f29a1da30d4b10d2ea534b0a7e2a25056f32ceb3344c466828cab1e25d857ce91512929794d3ac5340fd62d752b6535512de4e4a584d55119a13928cd88a69516347eaea0a3122a88af949424e95ac28c4d4ad1fa272c58534518fd4e4a58488fd146a8956296868274518d5976a89415bd2f30c1e2e1857ca8a3a5b50d0eb29e3f56f09d08b2622646195d24457c9f9d621630c649faca8558fd1d61d686842875a6a7889614d53c8e89f87492f5bceb05293a3c58d14f14b4c4fd2340408791326193abe853d411514d43f4858a893a2ad315bc2967591d2128684647e8655d4524a890a29e5ad353c4a332cdd)
(k 8 13 0x1313652f12f13f6cc3545d4294e96ec2acb4a5e1aac9a9e5d856cf30b11d217547484abe14d14d3547352db30c105b2ac654a68e91da4783a48f64c2c4749e6a79a6282534a894f0ae94d3d48691d364574435512b653cb79ba0d31daa786cd4d292bf82d4dd1313656b1325c4559b23b42ac869ba1fa5446c8558ca94d354869bab5946ba83e41cc519dabfa960be94d5456b29613521aa88534d3146dda9e2ca4341a5454be8ed5ad492822be0a32adbb52d093a409c8b557c5194d3b47a9aa22a29e868fb0b4a9e7e91d14d3d4d90730a3176be8a5870d6d4e45acaf851a9ea89aa43419130ad5aa252d6f3752f30c1fa2fe4bd6f29a6482963f59728cbf8264a7949296cb94d17d6cd2f30ceb))
(k 8 12 0x1fa544b588a8fd5bcc327e030d515bd2f27e759512ea5a50d22a0c15bcc30619fa4554f0a893f4350909d17a2b44d44347ea7e2a24e55f22c2b24e4435512f5090a5ade4341355bd5127245986758635410655090f13ad5f4e49f83f5651390fe5bd5f2daa59da6582a2b7a620a79095a49f9515050d0564c32d65cd512928a8524296b6a826581415bd2f52cc33b425e5d465ade5cd512966193f065a96769d666857ca59734bcc985954b16d3025ccc5abe9c85ad3929614b57ca796b32c6709c9753569c8c5aa297abe5ac4bc658f3156a7825e2998632d4b1fc1e6c197305d4cb14f3cd6d2e6788b9a1a62d3f0a583f551282b589884e84e8ab1f45daa25052f30c7983ac61a2a11530ca790954429e14675aa29a82ea668f153c61909504cb5bcdd))))))))))))
(vacT 143))))))))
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
(brp 135
(up
(br 97
(br 103
(br 168
(k 9 16 0xd10ad18a3c9590be8f2a482ecb6b2a5d4a597d1594d4628f29c8b38b316721c4b8a720e4880d69a91a6085bcb093544cbe8585951a74949aac60504beb0ac58c56f42343c8c541d6d092b725f4a08ad514a92e459c0c55b5790a726a1f4b3952de8bc8a941c0ad4d49297d2da4886f56d24a2c69a9525c8b395709762c2a56322618b18a4894d18b18a83adab082ea4d4ad18a3c8c69610a115a314eb1615b4a91350a9584b917518b5f465cca86f55762d6b0b2b165f56f52545204146488484a13045b4a285089f146515a32964d47904b922163234c12e414625d8b09716650429655c628f259c8129ab6a720e5b16166cb85197eab825cc595f375670910bd942344c141d593542ae518494c4ace2f6abb02116142438b38a108e25c43946c584949a97218169c4949a9820c48dc8d2b0a4a3029ea0e54ac60d2b160fabc8a130aba8c28e54f41972de50b3a0b914ec284f8a714683b169aab217f62c2e45497969c1a718a5194e0ca97d2a4538a51f4628c894283ade1af41c13e1a254a0e29dbd5ac1465f8a732e27c2a45cb22ab8372b09522945c8584a92b22e5a70a11612a45cb22b3a8a788538254568ca14e254568f23581e44895a29c4716615a0c1ace518f624c0b192e11d792ce3d94e0d118b2c65b4a289f2b4790b6a722fe62cb3ab26e8d62cc71145011c9526a538870295bd594c2ada14e2ce58c6b514790b19671ec972a4c7)
(br 154
(k 9 15 0x5145d49cab252caf86a9751ca58c608bf02ea9cb16282b7b8e28a52cb1b5e2b225c1815d4b52b45497e43852ca31631633c4a90f12c2608549450ec4e4515cf07957cbd8305ad32e28d4b62c0c127c504ac9462cd970519ca5fade33aee1463946094b16f0810b7b4256a8a3056503c4a128c31678982ac94e05cb0213e3cb160f2284469722c678b025adaf0204a92b4284a69465f82b45c8fa159304a29752847d8b365c5dcb785c85c95a095142ac9aac59955d4b99632ee34262d812d6625af0729022e42725a9aa5f90e1aa18a2b26a8b92fc970ad2ea28c60872975182b7819ca90f128a4e47a99710e518564d09e260b1653aae0d288b284f10a48bcada5a85098b3c5750609720bd172c59e21723c55f4e4594ac8ac94d1651425648b14d09f172225595d57308b2ea1762f25a89e2f25d56d5ad4541c28c13957c9f1261ec7d16b2c62c652cb78ce25c194238a912e1e47b29c304272489ba172788a90892c6304b515914b6041265a8568a73057505c8a75b462d594e42c6c58568b5172bca8a3c8d603d887604b52ccc7)
(br 98
(k 8 13 0x12e1e40f2b282a5614941a529d634a42da4584b8a72f2baa72a5818958cf12a43c8868f14e422cab8ab9ca0539ca3c8cd1e2ba8372b3854aee3385488b41c2a46684895a5389758d295345dc29d6f1572da079394668b55d5291e2a48b385bd790b96342a56141c4b8b98a5b2e0fe29ccbace5bc0bf0ca2846759c2c2b7851833952594508b559d0722dab07885a97d205390815245ac508816cd6709f16aab8508815dca5a521be5c85a88b14e25c518f2ba8a48bb9752fa37c5994d16a949ca2c22ae5dc688975e424c5389717f32a6940f22a57d5b5a70972d52958d45)
(br 84
(k 8 14 0x20e25d450b38b517e438970b594d2c2a2a0eb68a2883916d58a28142a28b55b4afaae0b5a8ab6a0e25c2fc508234a54e42eeb394b0a155c4a4695772356b2ca20ebeadaa28f119c594524a58b2a72b68568710839794e456adaa28f2cc83029e8a56140f263aca050aaea68b696552d253040b6ac2bb96714ea0878a922c214d5dd291e2ab8408f152c14e388b315a06e58b584b394d2ee869495b54539429c294af96d31cbb824ac08a53c417e285894342843947905fa4a294c29e294a9a2ce29c63819d1ed89494f11670b0aee62cb389743425c5f9023c4e550414e1e2a6b4e1e2b38b08bf55c83883ada17d2da61463a52afa7a16715ac58c694d18e5850751563)
(k 9 16 0x58cc2a82869491211ca4e4282ac859a726a90d5940f1564591ba09f335610ab907584c10c120e14e78ac69e839487055d993343326a921172a5872a820a119c3c8489724a545684332668908b952c395410b08b966494a8a16b312cc8c14e5571612522e422c3ca72a28c49210d51029ca96de8a082e43c8e56e494a8ac28a294b1452423c8c11453957762c19a22c5a879664608e55244f4a082e5592ce9c9630b309cacecc9635150705158b2921024345caea292534599ca0a3166948668ad146408b955c14a9490d1725142ee9c9410a31662e456a8ac581cac88791ba50481172baace3382b58b17e0a32de2f85697ebb855c9c9452ea0ad68563146d396f06e9462e4514ad62d6721c0791cae1aea09097e51b164b8feb68b385057529217520486a420b390ebaa72394ad12e09cb1612622c5989165c0b33354d21a524c115a4986093ebb8334a114a2b54d282ba86088b1669cace3386acb198b05a8e55056f71c0cd4f49cb16ab84f5750608792b459a72b390e1293c49e8b528216627a43ade0b696aa085b4b519a3c53d5d416a948f14e50701e4ad1823168393e2cc2cc8731c4b8e2058d8b0c165c5f0509822b43f8608cc8c165c9f5dc1771ea5689318222d3959c6702fade18b30459a72056b323053959cb194b03058b4f55721c16a438b30284f14f56305cada3d459a72838972355f)))))
(br 110
(br 156
(k 8 14 0xc52ce789370585352ea788595514dd8b1670c713aaf81aadcafa0ba93acbb121aa6a90d30455c910c79aa1673556569c8717a1a22f41aa6a98b65c9719729c63a96c1b7a13a65c0c52ead395f65cc1a9655d7704e8b32ea59cc70c54344d4d55356d0d516a5d4354355652eaa885cd574d42dada85dc83adad28c58f23449d16a305751750b52eab6862d652ce5d55121da70c5a6a16d316a58cb9ab5ccbd8868c75ad7502ea3e946788c7544bd1ab34a5d46a8ba97b2ae5dc6ad734d54d19705e96a19762d3530427c4989716613e1762cc8712e469aa1a529434ac5a6a5d50757d5915f1515d469cbf9835b41e4b58af97312629c9b2ce1362ce0a526c438a362c6b1c4c717b2ce0dc9895d4c183c8c15958b5453706093e28c28c4b89359c599aa7a8629350b28f21491e5b92ea274c18b59832ee9a90e0c56ac5b57553545)
(k 9 14 0x3422da9e921027487514aba6a30a1575d5350f116d4854d066557204638c14f5892242cab78608a512eaf8af8c55dc18a13aa8aaeca813aa88b509b304b305d57d4845d44eaa215126a4384f89757cc162cf50b790231c5a8c52ea57ca69952042d4c748462cc105188d484a8855cc3a425d59507d982af94d2756d053ad62ea0f2dc8caa6a2fa5acb7aa243a8aa48b684e86a8c72d60f2caa6a0439973546396b13a9a982ba83546945aabe9e862cc1050982b796316f2c6de8b79632d665435460abecc829dab06965cb58509972de13a51b2abaa6a788ca8a697b26c17328c9d18e0f530a305a752ca6ada09d30431c608469aaa59750c11aaa6abe9085884e8a10f2ba85bcba9422d43164885089d16a1e57565487163356a6a8a043911274a11450a537c2751124409d4d4a111a788274751ea5941427889d4d4c1010e3197b27417b25c51a6a7894214619517ac28b2b96c589aabe1632d6d295f41c9104385188d485a72be53430a5fca13169a982248c297504eaea59c6f84dc6335462cbaa22ca8322b796d1855d4a11f613a1a230453829d75285b914b2c6d3b160a7142dc99159c870ba8ce8439424ea6a4f55f1751f630ab399d5347954559))
(br 102
(br 164
(k 8 15 0x3420fd32ea2b72175182ab9615f45b54105997718241d6d564674ba9610ba94a41c6365455c5ac59450adebb862cb79730fd5dcb317d142609070a10479d641c790f22244796a285750bb9663ad870b311e728c16e4166ab8e52eacaada43851431450aeacb8729950bf16a0b30fa30450aee41c9b1952ee62aeabd8b582cd751755ad773f4684609751752de8387e9112c23045bcdc94118abaaeeb6a521870a12fa3c5755cc18a0e51e5b94a419433abd96d1fa3cafa0c15ec7e9e2aba9a0bb91a2845aa4202cd97614bbb3218a08923ce518230a394710a1294931871825daae08f15716d2dcb3234508528599fa305770870b296d23c5996e7585f49d09b3c4638294b116d61c4f4c13022da7291ec285b88705f59f2da5653d23d075bd5f)
(br 172
(k 8 12 0x17730a5e4b99663acbb8bb182c594d02754529c5146093d5bd0714129aba85d4838b35149e8ba93d1072eaa2a52cb85e8695a12ee5d5290bd5042c2ab8b718b18e18278b0a32a34a94b420c15bd074f431c41c285b934a948f1063ae6be83c5792fa4e8839752dd4d5ec161664a6aae18ea584a4cab3234ea59412ee296c2b1641c1ca2ded38bd504ca92929abaada25232e18ed08468b798b21c3f8c75dd25055c8f18e388328792dc1943c8f11fc284ba976a685b4c29ca634b199919708716ebbaeaa08254599ca1a118b32ec2aae5bd994f55f)
(k 9 13 0x810e6468b5594584b6a4aa58d080e9b7ac5ac2b6aca2da0b3316b7a0eafa7a30a2c2c18b097514e41c2343c8a10bbb72ba90769d6d51458cb79753061611e22ea5bb06bd858cb3aca32e59cbbaeaafa822ca28a11ab2a420ce29c838a68c53941e4a698ec089e837292a964f4372b6a8a46858d3d28a5aac2166614c68b6abe1caa58598c76856d29a5f4b08598a12d6c6ac61662841e46d0c2b060b358cc28b69cadcb16a28b08b0a8a0c2a8a58cb0b06c589e82ccc75955f665412a42ca4954b29a0fd58c2047e96d5d54515f2ea5bcb72c657cb30a711e2044aa9a28448a822425343f4a683f48389d21ca69422d5450b18671f6274b329aa095205ecf15352519915f16eba857ccf96d5d54d50423c5b830a2a4315653f5ab0c29fa5b5755340f623c5f56369cb294d41d451e5790eb3165cd993025d4584ba9d609b6857d026d072c63ad750cc9756856d57d3d15f52c2ea3956305bac25b40a9584b758ceb1792da5842dc59c5bb5628c2dce55d57750459c2045488955c58c8d0a72ae11a2a5672840c55e5572da2daba9d632a2742757d00b2ca9fa5b5a71122fa5d4b6adeb1a0e18a372b682dda532e19959d6d494234d50b3b320ca94259aea2ce1677057d050966bcac67eaeea284848916d0c52057d0b691216606758d672a54115f0b696123c394c56942442f472902be8ca1633f424427c813141824dabe7882f24a8a93f4b684785b58132a515792ea4d8ba83955716758d7b2da53852895152394ba98a3c84096d17a2ea0d4aea634a758c950494baabe2be5d56d24c9b0950a72da57d252a423c4858717f2dab1975314a153529)))
(br 114
(br 166
(k 9 14 0x789524a56317b11e0a92fc524ad16643aae2a29b81525face02393a2a4bf1772ce5690ed58ba8f11612ae2be31478aa21572fc568c5514a90d391e1465f8955642faaba922c651447828a3c4891665f8166ac96d5ecb191eab8b9a6edf8514acace57c2b25f82a4bf12959c87037c51ace5f92ed38b1857d2959c5b91ed58fe0b1b0e68c8f07f14668d2958da90a4afab694517b5648f74c175315292b21e41e45f4948795ec5b4a2b46ab8ce07f2fc54859d131136244794915f4a4ad054a5243447966438a28329461571e4314a31591126a97e2cc970a28d517b4a55703c91e315632dc93086ac65142823c46290d2a58915f2ce5140a92ccfd2be11e5b8d3854ace4bac694b06292296b08890a94343c4868c0879024444b12c09e2548598b70790d898d6842957559c599fa12e62a52b185ccb3aea33a17b3152955d131672c655c3c8c51513c42ae62a52a28a885d53713a9a8ab97b2925d4b7564a7)
(br 117
(k 8 14 0x15128ab395719c2f4a4a6e25226abd8afb9669c275a312924c57c0e23149308d18acbaae338a08a892526aca8524c52b294a6e478af8a09455dc152a88628a9515670588b9252d3ac665cb384f4a8b4e65d5f23c518fe1293142f8b324c971630c595217eacade52454462cab9512929a82e55916aa28ea11e0ac8b50f2b796123c5ca7a16331647a82af8b1816a47aae498b09592ae2b255ca0aea2c656457d614f4a2ade948b185f88f0b691eaf82e4b311eb1a822be0ea57cb95442ee5456f515832dc2caa58c48a93164a5631676ac2a22a2c582758b6ad670ad57c0a895ab3b165dc2fc59b4e2529bac63f82d416a6091e59826a5a912524ad24c05b88f4a5635045dd4b1772da59d450b39a762d5160c59c59c3c95223c62457c7d14923cad018c3c9292a4b70449594d4b689a95106310c9d23c15a2a56d2a2b397e32a4a42dcac9492523986089123cb35bc87)
(br 194
(k 8 12 0x25d5f0c5abeaba7a2de11eafaa218917254525091054a964b9a916f296c4a820b75bc1a32e58955ca8a7a08715f2cc8f16f2ea4ea92b68545252522529eac618217b2a25f825c4792612ecb8872cc5391a1575b4b18cb8ab89723d5f057d7524a5caa23f85d4b90b92fc1624794a03988f57cb11512ae25cb92cc3ec478b324c3044e8a529cb75643726456d07505caa2c18b58fd2ce9494a02c9615447e90e4a454b06354ba9491671616542a5835442ce439293067e97e0b0a92ca88f3062e49498a1632c20c52a58318c32aa49591d458d2929c9707e9721522e42a45c9495b40da5c9493f4870a08b52e4504dc9522a2ac9491d410e7e87eace565292cd45)
(k 9 17 0xab95109e92652c0d67885b98d2fa5c88f545630aba7a08f5bd49062d574d457d3d58c4d49e857d6f5256d09e91e31657d3511aac89a82a4b1abe9e8bea8a5645b4514515612e424a275a5564564a5858d5f3020c1695594f42de65cb3afaa2a520ad515491442b2478449aa13556537062c53b4a605591814d4181495594a54b04eada565491810491fa2b4a92b210ea485f5672c6565295148d0a929205c92ed399752cb385b94b2eaaf83f81724395f344529520ad3625857d0a5172baa52b18b19670871a72ce65d8b2a494a8a11e0915b5a70972ce2ea5ecb757d59504b36845642e4a51260de0949491ec39ade2be514948fe468932cc0d654810cb390d17c3595a2e4292514b3ada296af8ab9452922e53522460c0fe358731bc1faa29492ae054b4ab096d5045b54b18b525c726eb782a5410a95158323431256535282514564a2a525a96643819ca314128a5247f12613a2924a47f0a28e60871cd6f0ab90e10e4a56f1fca92cc29252d7b28a1b9514a4ada0a360d35224bf0252a28b93f45b82e89628c3d8fe2ae0b121c5e85b8c54a4bf0a294b2be439572e43f43e8b915f354b324c175584b3865d4b2c2b6a8218b18a2ce5b4b0972dc8b097566459d295158325d77))))
(br 104
(br 117
(k 8 15 0xd19290d18b11ac2b4518b128a04eabed58af94560d6159c670af8afab29c858cc5514a48529831591722e9492f6b79671d42ca5d4a50d62745d96157d5141c1162743c8bda52b786286e4752c2a88fe2ed3723c1630c52a21522eade838672ae45828ab69512748f0b0ace2a2b795728cbf15f28a28a0f15453931422c3d8a32a44442e44e84eac215f484a289d2c48f0bd296518fe0c502c53923d5f1e4494ba94527418c5eaa25d92e1414949e96502ec8f5944e823d391823c44eaeaaf94502fca2aee59c7f09d2522522754523428a4e952b68839672ae52c292514651652342de1fda329623c792b425c469662b25249d0c494532a4e8a096106256159d253c4a954487)
(k 9 16 0x27a544372624beaa25249e9ea27a16521d5105952527aa8b06b183065249d0ad2a5450aca9652464413ab68a95f446a8a908514b90a913aa49fa25224aac857d6d14e49494829c57cc0b1692ab2a582beb6aca3d5491630a72ea08f2ec3c4a721c2ed5f0b6aea94aae9e982d083d8a30948f61494dcc1146b782c6599523f84d97607f28c2ce60d6d2be4e8594b6a4a514a91450ce5982dc316d5a72ac8c196d09296526d6f52c59549304870514872242cad296d28a2cd6f0d6438ce0b91e24385ba523f81a52429491a204670929454a48928c26e3f8a30b194b292515ab0b697b4a43f4bd5bc112b6b0633887274bf0a289b8f2b7828c439523f44d8d60fd274549412de5998e090aca18b5b4baa7216d4e4b187eaeaa08cb8bc9652ea7e81fa5d49d62c62adaa2b0613a062936ba9461ec17e35643a8a7e855ca59fa0811e2518a49faba8a29412724eb160f62dd371fc2f6595490f150409526d594e41fa5b487252a29764baee0a72ea14e2c4bbb2e26e31d654e4788234a90f20ce9950f16f5890f16e4a91952e5632da0a72745c8538468a35bc6f37231d590792ca2ceac8639b95b5395440bb57d6d2de5442dc7eaeaa48be85b4b2ac67e87a82e4d514ab695f02a56362427559183172b6a4a595510a895f594172a88c38bb57d6d4e43c42944a8971462e55116e0fa5b4fd5d5410b791e2a42922a48b2fc4b8b19512b2538664c591a0b958c2ec6056f59cfd0a7191346b798b1412ca56567544870fd09d2a4b18b196773c2dc5495113ab08a482a5492b2d39391d4346a88b3963054aded19773f48765458c2a59719717558cc505d96f59c5bd635b52951507))
(br 111
(br 166
(k 7 11 0x2c6c397e438c709c9455cd3702fc509161615447e90eb3815f2a47926c2a4b19672b4c76ac55caf8baace58c2c65f95f2ae2ea5443f56359da7089af655cb9a6e0bd97e5b9376fc2b22c62c65f95959da716ed58fe27a16327a59b5e1529c9452c62a4c52fc58cafb0e17361cdb845abe5b857cad09eb4e1bcb331c514b183f5632722c6a29525442fa458d292e6282cc3c95263ace2725d4a882f2bdaa2899454dd83)
(br 117
(k 8 11 0xa1172c5ace52c2be594b392e2dcb30a884b8a310ea2ace52cbf60c544af8af85449d21c2a257c4e90ec1ace55c32a4a5632ca9b8d60a913a12cbf69d632be0ba95125d5f65c62cca8af9720d294169cafaa24e86558b0a92a23145cb4e65d4559c62c5f4bc9750a528a5d595252b185459559d371fc1720fe568a14dc15ac59870c1ada5456721c17b2523fa6e17918a458731291fcb70a911132abc89e96d0548792b44eaa2b38a88b51525090e5f828a3a8cbabe1825145fa525b9670609754a5372cd6f)
(k 9 15 0x5449a90e4a46b059aca5842ca584b1b165d55160c296c18a4823455ca1172438be16d2ca4a58b15f252bc90d26d6f09a91a26e13d59c9b91611a4395a26e1e4949362962ea9e9492846b0fd14158cb08605352c25045049c8a21392921ccb723427ac1ace14b2ea4b8672de09d26a468d39c35d47f65d5f282549591822444b89c8488a9514acb2a2fa5053d17232e182b78565452729b8a28a2ade17258c14c9d1fcb704eb061fc972340b95d4c11672da2b24e96f09d5d43f4bcac6a29423a85b44dc3fac657dbf09765c2c6a094b0b68b19fab3997296a2b0632a28a508285952fc5b4a28a29492c25b9670c14dc8d5bd292cda10752922c618ea2a5257c1424dc5f17ec183a8b38c74a4af98310c4a4af85c8a294b4a4c50b71454dd0d1fc18a2a25c859ca11722f852d751632da2e55105b5a752cb18c58c559d452fd830b197265418b2fd572ced395f05458b59c2fda76ac2e40a8936af9723c84d8a595f2e49d65c7f25c314448544b718a28a7e9720b785e1fcb718e15160d670a595125c0ce5c82e4971512349d1fd9757c0892b2ba96a2b29085c8cb941226604a95442a26657d16f504ac82d4b91612a5950a92f218e5cb06a28ea2c62be5056d1635642da08b60cc588d3f46297559ca58b7ac6a2a525980be32e58c4d5132cd510cb9292cd4b60c31643431c2f32e4dc9b13529260c2daa4a522f84f49a9811d4a485246f32eaf8a5a5259ade29216721da71632ce52d292be0c59a559d51094ac65b54b60c6b30585)))
(br 166
(k 8 12 0x5fc485a92da0a15d41a52743cac6a29212dc51417558ca2b0a7898a0509b93223c8142d5acea28628b30b3142bd8478b7274a1166c8ac6c285f88716e31c953f4514b6844d752a215128428456922a28614a12fa254fd1a426aba8f52a25b42ae59d850c52049aa8a3caf20a13044e858d454d458cbdaa210e2fc5456718ed58608f113a11e295511210a12426096e1425ec898b197b23d3524c5dab20a31e44d4c104b84b8f25d4c516e4d5451572ee5f46fc5ddab5fcb99670792ed590c52be4341e5355b539)
(k 9 15 0x2d6595513d44d4a585c9655456302ca59d4525cfd24213960cac83d53957c51450a524e8b189c96d15f2da9aaae1665b54b0b714b27aaf8bc9632ea5bc16d62d8d2eaafa6aac982d08a28af8b52e454431d5f16eac8478ac96e4dca58c74a45649b828224a6a3f4871291592dc2b2a295f2249d0b531cb305457913d4a455c4dc9a91e11e0c657c6b21c5bab2508544a590e08727c8d08f2dcb905088d2e4449290235a7063b4e23cb3abe4a493075252cbab2599820bcaa25d4a089499f2ceb18a09511754a56d16d2c65cc18a9488959d4560c2cc224b69662844487932eac8c51d42dc388fd21c296ac823567296a2a524985c85cab2514bb25d851352c60b916d17558d292b2afa7a2da2e47882849489158cb69faa08ca9632da5f46b4a08b6a224d4790c897d0da4d4c11765c84a8378c7185654750b5926182274305355bc5d90e13d2ea63465cb797b4d4a104d48d322284c12cc1829a972afab2a883c8892b22ec2ec7e9720fd5e4ac813aac8b95447e90ed385c85bab2ca86656b1752d65e4c2850b2a644fd18a1fa18a332332bc9853f4b69261953f46296d5bd631972deaca52a2a0e0b1a525b84384349757c2e459a6a15f2ccb74e42ec4e4aca6aab89093505998b2f265caf97518ab6a724a41666388712e09757c8d08712e9aab2a5816643ab230a948b916d0bf2dc1762cd5f4d5390ad3c42f22cd632da7ea8218a17933259c9718e7e8b19612dc2ec2dd6d05c8a125c599fa3324e458cb09729a90e1971665b8c51fa3a8b382fc59ac665cba96d2dc6643323eaea091142ccada0bf166284c8ace0a127421c9158d853f4242ba9633152951577))))))))
(br 117
(br 103
(br 171
(k 9 15 0x16ebb9932f662c2f6bc64cc5862c9766d670c48c599b2048b1761b53122b46724c4bb2e06362cc985ec314568c6d38bd88d19c58cc48e5b1643b5e0bd8ce25c9317b376fd98b59c6b0548468b5112c491628c2d42a48b59c1465e8b90a32b415a2e5974d415ab6851ace468ce0a362c544284a96bc568cd8c495115ad9ace439c6022db31991892bee59b318c8762c2b47d8a105188b5b4bab16cd83c631b16b789e8b086cc8762cb1aa23169ab5e27a5345156d02b45cb36c4aa2b382b47114217228c5691a0b522c4f8a315d9717c32e176bb9676cc5ec284458bb2ced9bf615a32666cb70549421725d4b71ec1824d4a2b265d8cd916b782dcb39723145705493524c312549352e413f116b6845b125487da6a5a9c63b85ecfb0a310222cc51932c662dcb0509521512ce09a9e24389762c591425d8c5025d6769c1452a56d1451022e55126a2dc62b1645b662ce2a2508c48c512e0a8932438c52048b0570be51b360b798ac986dcdfb4a534d39635ec5b44e4ccaca2524e4ccb8e69d6d139252d297b2c6cab162de0811e2dc8b7a6a5444d49c9511393c494b4ac596372c1c65e42eac5a522c82525256d2144b8439452b42ea718b19754a589284292a2825d7b3169498ad98c494d16d0a890e25c5bb162c83056d16d28a54854aa22dcfb05698921c5b8a892e50825d290715144a54d3159b18cbf)
(br 179
(k 9 14 0x3142b22eaa0a72372645a72ea62c592c2a89720992e45b434a4c98abb8628bb172b08154c52154516112528a4c86295f214f11b333610a5d8930bd8f61656942f25d4996e5b30a8946cd8ae050952a2870d7557c655430a115258466d8d544870c50a954431a585512e45d4a89e20b916a3d9b30850b09792a2628b96e42f25dcb098a545ab66d4525df704caf228654411a5d85a8e5152c68bc8c5152bb89c90aa28bc9390bb1dc4e4ba95128643ac24089c8bc83c9414e55128618d544af8a8b32152344544795e457c5043caa29c90e718234a18a91dc5041755dd6d514a88af975584972e4ad0be9722b2534172a0a8a139172a291ab685d5412421725d4bda7a0bb3443024a96a1c65683d47f2e53957c0b957d390f15344e47882d5396945e49c8b96e54531416a2ec518f62b25e45c9810b92edb350db51510c524211aa8ac22821b931a5d5a72f6504c8aa227a5dcc6a725c82c2c08dc9a537aa89754f40a95955129a908294c116a545390584a315a728b6a721cabaa82718a082a4bf18231450a9a0429529f9432821a2284628b9545253c589)
(k 9 16 0x628ad094aea2723c4a88b91ad7f0ac9452825a8ad0a29511ac0c5514b515a23b5e0a29261ec530535291e2544c515a28a5c8d6bf84585b4bc945116428c62a25142a48b12cbf58c2d43154501f4c5ac262a52181316b08948b958daf05c8b1a5235afe0a95b45652918b1613144e56d5145c97ea585e45098b2e460c62cb95b41796cd8b59431405aaf23153920cb91e2afb2e4b8264c51122a46645bd492b44b85bd7509512eac8a1ac258c0a9272af96314c3b9262a257c4b96322cb90a698a2c6514b915f25c5843025d4a1172af963625292dc60c5d4695b34a45b41522dd7918aa2aca0a69e2c498b049ada2dcbc98b6e4cd8928d1ada2522a4b28b52726285696ed2ac218b142d98515791425bab21492f2568a90c5aea62817928dcb4d4c198b38c4e46ec152d2999524a69752847731621ce30ad0c5a7232ea4aea395455b42da468172ba9f65e4c5a6aaca9614d296514c526a0ad4d4871451455fc2b92e2dc60c28a4c8b768cbf58c62c6296305090e5f9971d337665c28a5245b9f6315650fb2f23156104a9f6285591dd6f0930628b694b69c9c9263389c94b25c1422b54d2722dc14d316f19cb1723592ebf84a4b09260a115a58462814260a9a2b45c94169c9319c1f6284305a73169496f1e22824e43949c95a304e321dc757d77)))
(br 111
(k 9 16 0x2be3587761c1791723badeab810e1511dd9b61c312948b955c4d4625294dd6f03b93a2c655c7b1ac9b094ade55c4a5370c19295bc5bd5727cb3013257c592521f4a19360de59ade2be14213257c949363024a4b35bd892dc151274970a8ac632abda6e55c74c60d630b78a311c4baae16f544a28a8aea1ad3762c26e55d953062de58ca889095156455d451573065146b265791512ea132a28a28b22425d4a28ca9890992b55138c22c4b8a896d0b11647f66c28a4bb06b385d4a8b061516acc1ac6099316a88396a89495e4182274548a5136a8942b7b0e2520ad13a284bcada4d42f2285b3336a89c60a28a88c6c58b218966ca15bd5713930217528a7189c94566cc1ada16528a274991810f2568a5594408604a95144eb1613a1821e4e35d55159c8704dc7f30e15d632ae28a2b2bc9831662a22ccbcb9604cb2a599830c65689489498b1644a44c96625260ca16256f2dcbf16f18b2f2ab94d0ca96555c2f2b7ab2cb8b098b1752cacbabe1632dd430c104a894a923caea14b4a45b4b2995524654565293063162ea5bd972ceafa7acc8bea4216626c094b3246aae60c2e5675b4a195f0fdb50af96321c9bb3e2da50c2c49b04d8b20b21365098321cbf16616f286c3854975136ab93e4099a2de0b3136b7aae25c2522656f0b7b364da6e28a1dc58caf8fe0b30e60ee2cc4b72c26a2a2a293257d9b5bc5145456f60cb703b95151455ca5a5203b9023584a44c8eeb79362ea306b19870694be88d3065bd45205670c59632944e4a4b2a2c659c336dcadea2a6e14622c23415ca30ee22d6f55cbf16f3062ea58c58c5a932a28b783f8bcadeca94d4dc534ab9494a4b718cc5)
(br 104
(br 95
(k 9 13 0x272a585f5290be962bc96127217d34abc961272b2a8a5242ae0995954914b2724f48d149057264bb2deab936da85289913a13a5d49c89ca6e4d902159176e98a49592c6d58a0b064baf614a374524c509ba7226e90aca1632b2a583956350525167139152235571754dd3d624146274a2b060b09524784e946ca84793930614623d95294274bd0c588f4844dcabaea16123c628b0ace92860d65514995443124e89cb2a13955d2916714511e2ec9760c312b789e949272ca8ab8974a425c47b065289c9512f56d16f2c215729247aca14b5849e9654945046e89caca1762eab7a7a2b25852526c0b38c64285d2744e44a485294282514515292745149c8428c12729494a46828a2caae0c162cc997611eb7aae61c630e0860a7a6556f66c9b0c193a4a4654b28e50cdaae524a091ec48972a56d16331e1ba585670bc8b372d6f0a92f24e58303c93a2c62caca84d8d62ca2c292b125491e1652a44e8a51795645949eb1260860c654aca42b28b39832de34e58cb7983595450b304eb2a5d4ac8ba2ce585654949954487)
(k 9 15 0x5940e524a5d4473045eada08e2ca5d5670470fe5eaa21753125156750c870590bd9323584ca862ea28a12528ab0932a88c609c94502356715c5ed37594991ec8f1b330611a0a2ace4caa23d82f2af9674e4788789451e45149d092ab226e5b5390ad1465e817c6f0a28aab0932a88c64b82be544951395b5952ae5649c88f2ceb68c889488f6ccc1abe2b2a189e84caa250c955d40bab16ab9411614fd6d05658b55c306c5ade1b3306dc95959d51286928c1856aa24e4a1a8a17555cb393f1b930e23c6093f5b41416cd6720e23d5f0b78d3aae13623caf89b9075bdcb62cb383756728a23db35441456cd6750c59c8387189f94516d2bea091e468514a0ace23ca960d6521cbb16f04eb122059b08393710712d6f1762825458323c26e5d88f0a894b41d8325c24a514a906e9415453706f1870de2344b05b48d10d8308d0de5d91e0528fe2a2a18de1412a25493d16d2862fa544c08da265250a92b2a28514a1a4a4482bec397772c57ca88ad1572a2c4b6628a545835948d1650a55d460d45374e314308333448951052cb3ada3f860d3f13d32abaabe28260d514e48121cb3))
(br 110
(k 9 18 0x1395d42de8995714aa8826a3c88e50cc115129a0c6a189faee142ab93e0ab8ce272244544a521ce309a90e9b8ab8a68ee21cc104c926629660a9272d28b397b534544baa6e2ee29a564b094559c0ba4e456829b5678abe498508a896f50cb38f62924e42b27889109117a295395442a2af9451355345ed492740771024dc4e926a684e5670ac93a4e55f18c7925c09c8fa25cbd29aab807162d5f3c44d4ac8a8a9a4e94541c5bc55cd599f32660cbda9a3b93e0b2869565322e598362d6f544b689f8295892da59d514f4274a181e4ad3062de28cc18b69832de594ad205515142a227545484a914526a2ae5bc770baabe5bd07060a6a545370515b376ccaaceac830eb698b55c182b68d5a6abb83eade57c316ab81dd6d1364d4afaee16f2da31b0e4f82a5572de57cb50a1aea544316b79955156552427ebb98316d2ea14a594baaa2b384d58b2ee5d455cb397538d5f4e4872ec60c9f9630b1ab229458d954dc09d13262454a0e3f8a596d2c64b85ed3716d41ce59831ad8b054a9a5142a409d2647f1764b85495a132c4aa20b69512045d4a889962428aca95a3f8564a285689914aa88ac8caaa2d58fe4bb3627ac1ace28a29a58521145264485890caa6ea48594b396d62ca29834e4c50719615dcab85dcbdab2594b78718bb55c55c6b62c1c660cb7aee13f38c5daae29a265872cc9f1631632ee9a869c635b44e5830ba854aca04eaae5dadad982749f8e62ec7f0b1a6a1895bcb19655442a25249d28ab68c61632eee59831ad8b04caa216f2a2548e61572de60cbb0a9294e309fa925445442a952409661955349e890854a725156d08889925c195514b29524e4ad3062ca295895456721cbf)
(br 102
(k 9 15 0x32e14a6282c2c58a509e9755bcc191e2ca5d90e2c2534bc8a089e94166490aca252504bb9595d49f57c564a18a492126eb281b96757f0d2ade60d6115f37218b57cca96361c5bd83595994f46954d04496a2b253457d9912929aa48f2ba96e2ea14321ca6a4a0788896955929214d5257515932a60c17b5645c97611a5996d32a5642356123c62cb92dd5f6653d0bea920a5304be8f1565210af93e18a0c111e4d8c555c0fa4d855caf93631479172ba97609eaf65f4b691a2d4b30c11722da468b506297d524cc8f25ba5228603b9262c48f04691e50c9f0af94326c872ec08f26e499062be2e421cb697b0c157d5907726e2da584af93e2da43a52469660cc9834f48d0372655994f4a291ab685298a5f87eda84dcaf92609fac2564a6aee15f2b25344d9768393e2b211e38ca913609b2ec19b5bcc198723c71966af857cb1b0ea190ecf8438252b691a14b5b4af95729a5494327c20e09b5347727c2ce498af8c50f25254d030e6657b55c9316d1364fa52478292ab93609e94962c47936af84d8a48c6a190e5d8af846a52534314468ee05ed87584aba525353708319c2ae286c38ee3325d5070ce4f82ce508fe05aadeb085848f58c9f95210610a4a4a10712ea5aabe2f22d45bd4950c872cc2c68396709b11eab855d6f27c2ae5148d1360fe38c23c4b03f8ca936b7b3660c8709fac253423d63094b165e55718316162ca597941cb38c6b6855d292925e4c52fc81)
(k 8 12 0x2c25bca69430c608d14657c930c6b382a49a84689e2c44d4a324c31aae0a957c4f4b691a2860c2aae50c4f56712c8d23c1ea52ca4952b6862cad62cb7913625511833169a88e50ca30a683c88d5b4a90e5b0e0ad6cd572cea88ab9832ee9a85949cb165e44796757c24a5258750cbb21c4d45b49491a11a3661356ccc591eab8ce2ce9b8b28b3ada544584ab9512b24689a8b3aa24c8ee29253411a285574f452cab94d27a524ad046aca39450b1254ada30e0e5194c293d6242ca5489c9495b42a4a4b02294394a486cd5763459d612963195aa885e5590b35dc0c6c08729a762c2ecb355d3521cbf0a92924a425c12cc191e09925c2345149496a47926598584732ca2c24d4b908f1721815845ca6ac485aa920972fab283997216f16a16f4dd6526549514292122a694525c1571954d625292dcc5))))))
(br 137
(br 111
(k 9 15 0x4342ce72a52a68948ab9662eaa68a55241ba9baa22922922a4632ce5ccb18b3b064bb0a16a5442de4c8a91672aec28de2dcb31a50b98da0915458530613272afa2e659ca153430a60ca93754509b306136589732ae58ca918a28a58cb153426ea29ba12e28a628a6945434a51411420e64344d8976140e32a44eaa26e8136b195169c0a13956d1fa54557534871632ae5144d9830c521a60c55c9761460cb30a2ae658c22c53aaea696e5f84d4b329a3f42c29e8b195f2ce2cc5ca821793f45ba9aba82fc5bb0a3146e85ccbf13e2dd4d16f16f27c5b966a29aa15f65459cafa822ae2cea2829c508c55ad494a4102a28b3a8252426c5b4b091a9485ed612ae57c9f0afa7a504b72cc26c2c4b994e17b2c47b1752ae4f8525752c62a4525732dd4d3340a93956304c9ab6241e5795d409b16ebaa922ce16eb185389b1c6aba9a949510d3af2175265632de15f5bd4915f1c634eb1a9a2c22c6614b90c2ac65bd370a738d514d41576445095257c58c3125489f1362dd5766405990d1ec3194ed398704d94e21acb8e355cb7b020c4a1a4a45baae14e38d4d0cb93e2cc5babeba8b196f07b166c18b18beb0a5c8438a738d514f4c10b18b195157c0a8b5e41ad6db96e05a8b90b91ed636bc16128a9aaea0b98f666d490629caa28ce979312694be99b30aa8ade1290ac9794d4a8b96318b31451452a45342e65ca8a2eaa0a6a5447b58ca769c2eaac949041aa208319ca8a8a2920a92ea338ac9caa282a5451c6a894eb584f4831665455f0a28c156466c4d4ba8c55ad4919b30aa8adecb8c198d01463c98a94aea0af96abaa825440cc902948568972a56d0dc9812fa9482d5755e4c505c92e1522e4ad5454559ccf)
(br 113
(k 9 15 0xa8926b38bd2ae0c11ecbb05acb3aa25e8bb9513441525455705248d5b4a885455129aab9773947ab12239353042943d8b784f5576cc34e645b314d60d5f30428a30e59d512a451459d51564dd2ec8713f28a2f27e81611f4534ba96d205415dc0b92da9e846a52daaae668af84dc43ab210e57ca92ec544bd3749f0b38544bb60c50486860d4159c7b4fc534142a694916d2c25bd3d2a427ec58a154417518c3dab20acaf29bac65ad353045345b4930baada14929ab69614f45ad41154cd29c58ca8858c874d4292534ab8bb9872aebaada5448109494d2045249491a069d592c2438acac6609454d411e5dd492825341829a9455e4fd6d406094d5b55723ca8818c6914a27c29a4a4a4982439425685dca926a5442ae4dc8d14e26a55c9914a1425e4868bb9374d4930b6a52564a8835e64ca11a762c86aae9e89b96b1635dd3521cc1624bf0a88182aca7a5456f05e42b24c2a4a89410c11ca2d5351ed6315102b535514305515ac5453f65ca70af82853f2a54d29215f2da58ccd50458c564a494116abaa6abb8312d298d0cd182baa9a54454541033854ada15228d512b54559ccf)
(br 103
(k 9 16 0x1ca57c6146156d18a33240a920c11caac8b39a70548af8c50a12a5892b28682fca918a2cd293940b720c2dc930f69499aa68bb8a716ea0ac6034aee181284302508d2295892c2564e50b6973312b09590c4997435814f42a45ca825253f0615292fa15f18a9485b434942c49792ce86a9a086b466255f2c29e8bca9216105acb7ada43a52a48172c4859a52af8316b6ac2a4a7a09a95a5c8b68b94a45642dca51726aa825a8264ac815a628f294a9a1262cc3fa7a5245346a9594d4e514906aabe2dd4105b8c55342dd410c516ea4a5266aea16662c9a84d4a9292de8bd983054a0ec59792ceb086bcb78548c162cba9614f43123165695216b2ea5bdb92be2dec89829a972a88694c189a96d0c18b92f29aaea26a72ae60c50c5264568bf172498568b91ed63056ada1522f29a85198ab98598a305caea306a88f6b78c69831526448515a498a88548b54d47b0c531631ac653b4e16a2e45496d18a5445fcbc82cd9f0c53165e454b4eb6869ca9545631651612b2c585c84196a2a5792da3157302a4ac8b33942e4b5aea9a8be99116b2b5515bd070545b75acb185246310d086ad658c7b166548bb2b42ca58daf16171d730cc9795fc972dc594cd82a4cc97918ab2b060b314ea89595bc314c58344b718a2ed791751791795d5351caacae60569ca2d49305aa6a5d4524ac9ca0c5172deaa25385689a8f216a335750a315aa896eb5b2e0c2a7e4298d17905996a102568d14a44686345690225c6e952b682d4548b303c90a51af22e42d411a598a912e1ca2a493146dca526285c8cd8bb033662d6d2cca91323145cb723362a45c92efb83224c9416642a4b92b55159d45)
(k 9 15 0x149252252498ab852494aae498d2302584a08c194d17217217d29aab96f5253d0ab96326c2356d1490f262a52da8a68aba8a2ee5344f4a697917729a94aae11e62cbc89f41d6d1751575341365848f1492153d0b6aeaa0af6408a485b8395572c662a9a2c22ec08555c9f2853d03154929432a5e49490a28c2ed0727c4a4a684d98a60cb7515733342ea429651655143c4854f42dad3a8a16d51507182458a89060fd15254411cb6a8a83834ec1a8a9f8c15e4504a2a1a2822825150d1025982945495112e28c2a48b1663f82526093f19c4d88b146539832dc27aac94129225214a9e951304504a48b6845af228c62a8a838c66880bb1467eae62b4b68c55145ecaca7a2da2dc2e63c54d052ae6a298a94836ab185348b12628d793f45d44e94d15a5ba820e51735d44cab22d626459a8a2f22e658d59535353542aec49590609365b5751871760398812a4acaa259a7a04e952154acaa29a85982da60c870c6408274b32655109d0b354559514dd))))
(br 122
(br 113
(k 9 13 0x2ea5643165482b5674e5512f4286a699a1892922da624a90d7aee62d3511c534b58b693d59cb2a866090e0a19465e8af94915f15f152bb84f55f152aba7e152a699a4f8608bd1773164f83349f1262a4478ce15127c51857d351512349d17730411a2849f3347705444788e2cea19aa11a668c121cb3139151272548b50ad31208f142c48ad18c17c27a49ac62924f4285890ad18b6255121ca90ac9572f45e45e49b9261bd6317911e2f8b79793164dc594b6aae5ac874d4c106094d5b414b29acfada2a99a53827a484a490e6082f559087524dd159302224a4a9a08f1a5322c0843963544c10a095a535450ad1512f4588c096317a2c64998223a6a08717ac2810ec5a72564dd29a1622945a89e8bfa72ce8418244c123cbfb1610e5dc2945a8ad4e56757c2246e821caf91e146274538b162cc14d43029a94129a1a130428cdd1632a25d54d56417d21cc129aa4a86388608c396353417924c57c873057d16a2940b3b12a890e294b1862cb6963544a49455acdd0b6949224528a88524dd50c87043b962f25257757c792a4c718b0ad0bd28d7710e58c409632d45e8b91212722d4ad0b196ac4ace292245992b4a28b90b92b2524cd0b331659c624a0ac65a91a09f16a2cccd03b93ebb9671265a83c98e9c8c157c2de4382d438926b18908568b951422c16a458f624d6359ccba860bc9992c6568f22e414e2646517929a55cac94218b52c26444b4a2b25e5912c65bcac9572bed3991285813043165e4c1116011c8728cad18e09911614622c8762cc11e5394d42144884384e49118b2c63c94e568b38b39225c82cc3c83c95a4394614620c2b45c8a521c2b45c8a558cc70a714a2842c6c897d09a8c63c8a12b408e58cc894214229465624c1544cf)
(br 111
(k 9 13 0x5242a25d53728a29585121272544594995d4b39512c6a29662722fa284b1a8aa683d8294772ce43ab259cb18b79512cc6e8b38c56155116d2b29c94a3a816e0ded09661666eb8e59d5f0a890e0a51eca71516ac5e4315392c607b58c43952c1a9a638628b90acaea58cb304b8b3614ac8b95440a8b2e59af219716e59ab29082f25b4b295116ec196618a2dc644b3535393542dc27aac94128a3a86044f4a49412dda157c1495f5811422ea3ca9a6681671ec770b18de1ec5349e9513544e8b92cd8309b84c8e5abe5b83144b2d66390604331cd385c9325649a83b98e26a5c93d72d5f26c2ae4f84e82e44e896af9830a8b024f5632dcb35bc1724dc9b08731c1ec4f84e8a6a6e4db5611629a544c0966c18d610e13a458b78aca6e31c7716731626c2ce3d98e9e80f69e93955c26d59135544b929cc10166c5a929085d5412d41496f4ad18aa88a8865d4b504151664594f410616320d812a222cc14d42ce2f88716731a2da2cd4b62d392e43144382a26348d2e4629162dc2c615a3044709c98acb92e16f2e65ac872c65b9060ee19c5b9632ccd5025caf96f2d6419671662584187721c14e09712cc0b4e71c83060a6a2dc7b58cc70c51672960b92448b66420c16ec599f65c2f22d4a490214244840972b68565c732e366b3a86ba8408ac90a2e45ac4d4c297248aa217234e59d591575ad63514cf)
(br 99
(k 9 14 0x15f1732be438965ac26ca68871ec57cb19670af8de13e58c4b15f21c21c9b72cbb936b295128659c871455347b6ac6b09f09c967374bd02a4b68f666a9a5380c11664dada438bb90757c524810b19770b728643b6a2ca565811a705b935564a890e10623c59abe25b960bb8ee59c8717a5442be5446f0b72a24396610e27c0ee439ba4db363165dc28a839770dd2ee4f8524ac951304bb90e41ad6b783981e4c0a9a5057713e0a2941595772dc23c5b96721c0a889c9a2294a93745a90e1a2534a08890b718a9c8be93d02955128a439ba534a91bcb31391394d45b8a29510dd534a91ed8305ad4529a1432a26085898a3caf205285516eb183052167c8f08f14a59ab214a2dd3905d57d2820aa5a9662c6224548548f26054d3341825d43053926c1396244e9525282a22eaac96d4e59d043952b3859cbfab210ea4a863c8a89452922c6514a8a86b59ba498079314238d62dc296d39c72de57cb59062cc4b09317513929a608b32dc1e45c8c096b0f22e4c11669a85149314609c92620d4b17d524c10b5149514a68e696b4e575315770c11661675e43045aab2a18374a516a2b42d45690614a3b8e20a8b5e418a88b51823b96e4380a75ac305811541591123594a29c710538f228a5c98a49825db312a16e35e4b8504b716a4a89614516e50423b5a14b2864d5b50c525cc4b02498314c49432b25a8ad5ac0d2bc95929c831792b2624a08ad1662a22d4710b918215aa2a6a16a20c4b8b32dc7b58ccf)
(k 8 13 0xa4b1643aa2175116a493d059977146b6851a86a096a17528ccd0ad0c50c48c55d55f2ae9c9591394f416e9e93918a14b18b544b190624c1426287922d353041415d53d0cc9755645d541494cd2e41792825648508d2ccd11420992eabc94927217d5249caee62824467060d351e408e9a8b64395a059a921669c9022e42e4204b30b959c8d09f94222cb70992da40ace58c26565484c2af217759c132baaca9c8ba88b524c50be84cacabc9590458b721d4950cb50b905253f204b30a49662e5430810f25245c98a1665b99aa283c89a97212e5d44849e95126a3594205f5cc4b85082b28394225c631633146b22c18a5c8ac87118a5285dc972dc2965342c64baa29a921284831670abaf24e4c509caa213965d592ae5b820cb718228a4e4c5199159305355dc0c14d57717c2845685b9060a891a284850a1132909664394616e11a2dcb908d08d4fcb3334d5))))
(br 162
(br 102
(br 64
(k 8 14 0x528a1a7e274870a494a27c29a368b324c2524282ec49a7e2e6c98bca9aab8a6983017c5990a9498324c43aee13f13a26cbb0635bd075b4bf1292fa2daa098316d28631458cb364c4a50709493660c628b6929175166a49fabb8594792da04795249ac65d54d31c1634a47b059cb6a822ce9485bccbaea27549295930e52f25d42a462b06a69be0e249409358cb30c720cc50518a52fc1764294214a19c64cb99972ee62d3f2cc225992921e49097e2e459883ac646828d3f1ca1e45095216327e598833156d03c843a7e5d5790be8c55d54950ccf)
(k 9 14 0xccaae5acb1a525644e8314c70949592da5297e2ec6782e49f0bc94d27d6d18a18e58b723c86394d19e25214aa49fa18e0792944f97e146678b1314f10372b6ac25c8655a10b16e5490b3b025b5292b24682345494d29c2f2b185dc752525356d1751632eaa6a86638b68b098329a0a69363c89d31c6f8ea07ead6b6a524f831c83ac65d49f82c65359531c83858cc769d4316b2c637c5ac224528b358cc71767e90e1491ca0f254ada16b2fa48472ab252458cbe9d51b5591ca5247103cb4254a86179534c533c058cfd21d7709f4dce30c50b918a8399e09f29a9b9be14a1721364e8ca2c617d30a5e5632d67e85357918ab68b594d0cf29abea863c98e1fb3e14929a34e5d54321c26c5294d1ca274b710706927c10626c792dc13e2353f05858b20e4e8539834fcb76942c6535790a494a2dc2249f7441aa1064faf2525b908d13f2945b8a693e949fa17708741da729a20e4fcb085d4872eea494d6e45345dcc1a7e38262d074a56d2fc564438ac94930aca98305b8ea598baa9a6f82956f14e0891364f8a190e0a71ed6310c0ac9792923db4ea185b8a96949d0948bb41c136a18c529414ea196d18aa68f263859855d8b4fc4fcb28b765c1dc1ca2589496158c830e528cc501a4a92c6bc85e56b2caa48b1831ccbaeaa48e55654314d0a91cab089f8e52eaa48664a4a7e5d4b194d4a56d33d73))
(br 92
(br 103
(k 9 14 0x18a5a8b715211619c539511522f85485aaea16e9faee2ae2ae60d4b0b5a0e9a8838c71612b25ac565754d4548b098acf8838c71592d65453504ca6a584bb166838fe11620cc50544bb41c4b88b2a422c4196ec58548970c52da3c86e56d18a9faeebc8a88ba88b55cb385a853916cf8549752a22ea18ea88ba2da1fca18d6c59be2962969c8d516e16ab08b996b0a919c2a43f8b71e5992ea2ee1795ddb902b4baaeedcace2dc5acc5ac29f85acb395209715a5498e322322ca818331654b32468b59e2dcac2a88548c708d16e1e2688a9584a5a8616b2a4ba80b760d735845ccb7ab220eb58c596f342ab9162ea55cb585bab23c82b56b5453521c0f2ba8a930a07920c5988b2d6bc84b8b50c196b62c62ac228268483a961222c25cc569522c26298eb68be9992b26e41e269c3cb722e8264c72c2c8aa21076e4d082f25d59116a638dc8a91a2b0b2a1676445aafa296584638b9a1a18e68ab2a18568d50b08b715a63865561282565a70d7ac2bbb5a2ee55c29c419576e56b4d563)
(k 8 14 0x2da2cc9f859961161306bb96e1912c22c8b11930b31463f57721ce30b691e26c4c88393f1672ae4b9fa12e306b996e5f84d49713e11617726a3c91a43810ebb9462ae4b96e1fa0a13f42ec8d27ce305bd85087664b18439410d6439292d56d2a246810e4a497394b7024d572a22eeb392e1324a4b1ae67e97e6a85b98a1753f42c6c196e12e27cc509f2c631415920c590872c43d8ac93652b260a10ea244b71293f44a44a4b3ada54421c972fc27cc5614df16f31610e2dc49ac625c21c16a94ac61324955916f28659c5bc5389308725c264498872d5632cd9307e89b2a22a45bade2ec58cb09592ce50ca89261631ecd141c14a7e8b70b30a0ada544a51d40b7126b19673f40fd2ccb389b18a2dd635b52900f2949513f44d8b72944b90ec28372439293063145bada10e17e12621d7958c0528b6569c625c598c88f6b39fa099225355dcc7))
(br 77
(k 8 12 0x2c61e56f1ec5bcfd17641897163097594792a41854a5630b1a0ea196a2f25f4c29291665349358cc516315a09941d6f5440bb2de4387b69c5bce58b1b66ca85b9974a431c4e855cb1ada654bf05d96f11a438ba96e59b261461ab2de7e8b72fc34a1295d56d5bcc7011a4bada438b72ed7734424c32eb9854ade318318749761522a2564851d216a29468932d385bcb1a6a13258cb7aa2ca8ba95113a2da528ba9512ed4d2fc2b258ca894a3442ecb1828cb1b4eb68be8a4aca564b7a860a558d510b7a862dea8b2a438ac9511632b24e4a50bb9265da9a639ba05a94a3756f0b18f6538c98b1ade2ae29cb1b662decd8538972dc21a544a510d2de5ccbc94e1ac632fc29a4f8b71732c25bc2846e8b716f1bd7504f8b755d5166c65c18e2dcb35bc4b04b8772c62a24694e2ea545970dd5bc63314df)
(br 103
(k 8 13 0x91152bb95716b2de31a2b242b1645855d8b18b5dd3f0b358c59c5d87d1324e4428811dc594672cc4b8ac96531a13959416648877565772dd9705d54914b2d6948594a4afa2358d22cbaa72c58ba98117527c13e595755242d6baa72bb894ac6628b999f24a33e59cb9a9a1772ca44b320f24fc7289f8569cae29755242a42a4df18e10a19b1c4428b75d46a96a1775ac74c17e65d6b2fac5aae4fa5231a31423462a962ee2cebe85f5674a5732d6634639773163165dcd996b2056566450462aea9cada14d0e5aca5349960410eb2831667d7565c63ad6a48b58bfac614e1752d4b3175375b5063ad62d6b1b3e10e354a68cbaea2964585b8c758c72ae6aca861662a45d549058dcb565910a9040a922a487056a92504acb164f8a68375cd31a6942c6e5b224c818d644be95a37499664644b398b1baac8b58b5afa5bd4959551)
(k 9 14 0x15d773444a4c1817365d594a57710e6a82ce4396618a2dd8d1595dc0be318a19775342ea9c94916750c87374bb05dd4d27c4e4a4856aa2438ab8252bb8ee4dc9f0a89ca30a544b69672eca190e6a807b17ca71432a243966689c62923525249cafa2842cc3a473544614548398a94a56308d1421296144c8c1a9a3996322c50c20cc504198a284b70a88c54dcab860d4d27c5b9666a9be1632ea605a90548e6605290a9176a485a98515a1632a4d116313a6f8b198127262b4a1be5046848515a6e8d51be4389cb061ba4e54d1771762c6c28519a238c2ce58d851672c6a69be94ada0b68ab96725c30a395910bb665734a4665393542d660c732c62ce296c596318c3a4b38ad16720c5090e6f9fa1be3462fa6e96735e37c870932641672dec29d22a5830c5ad658cc18b1b0a30a1329fb466340815d5491d22a428c549326eb2a2da2daab96705fcc18a93a4ac8e6b1a9aa897e2ca6a4316b196b2ce61458d4d564a48534c1ac6274264a6aa2548544a317629a4a49f1752c62da949512924998a152306282548996641991525988f18ab181ec43912b3a5215208759d994e4a49fa1732cc2b8bb2dc1e4102a89320dd69c37410a5d4e314e68b2a2e62feb1a9a03d9a2375a717d2e61466ea9a388b75643742cab996b6554950cc7)))))
(br 102
(br 172
(br 185
(k 8 13 0x2fc67a7a2ec14a5f8c6608df0f665c2fc654a69beab8a68b331c9b055c33d856653d0ba99e31c37c9b5355f09294d52c29a6380a71ec956045299eb197550c2fc678444b0aae33c598c12c226d5718e9e82fc67a4a31d4b66433c4a4cb8cf524a194d5d429a31c9d4856d033d632de488bd9653041b33426accea52a684d96118e9eb02094b4a928304b0aaea4839460aae0c9ade63dcb36657d634f59909d05f54929c5d982908d28cb8c58f219e224b5524a194d5d4b7)
(k 9 15 0x9e8498c129a64c59aae41cbf1be126639361c613abe87905d5b91e43057d26c33294818562cd56e4609614f48d5b421c06090e4696627e6acba93e7181824fb2e59cdf0931661662f4528599264d98eaf817633c59b4a5f4b1ace41c166b189d02feb1879534c99264d98e5d543058cc724c29c5d90e20e16a242d294e6782ccc70e308f31c6f90e12627e5986a925284cf57c21c2523a49314e14a2d45397510c1ec5293a2f660429599107143294a6aea3c98e0c710eb781e49f29cdf26c1975dc83abe50c17b58d993024fd3d14118209fb0a6554908939460b1a1b5524bb84f8cf1be29d4b15f2529fb320c15dc53a42b691acf85344798e1c731c930a51753325999e0bb694ca8cc9814f439452c9fb3218290ada46833c27e4989f1611ec5d87899ed394e41c2c6c6921302282524a6aea63a860a6b2a34a6043ca4a2822cc9b8839ab50ca6aea6385bcb1b26534df26c372b697d2ea1992c29f8ce9cd1495e5754a40a7194c105aac65ec71182d29e21b94fd8f316b68679952beb78d09935ed990b0b4a18e584beaf61a131e5f56350d814f43324486795f30430462ca1b9a3c81cad097760465467b3246a4a1e21e41e57553413650caf871a9a6082944e827ca52ca32982be8f116a90b6a27e4f42ea2ee92a6e2c2a68316b0aae2c2b7a7ad28bc8b0997504bf8d29752f2a68d294129a9293d57c2c6b2890afe31abc818eb1a7a0c7695252cac0833d415d54372c55))
(br 182
(br 185
(k 7 11 0x44b322a4cf4fca6ac2928b081ca54ac2dc84d82e58557c19e2eda127eb0b329e854a420b32fc6e48907927e29aba9022be534ca86099932a3957d2742de3a8b790e0795d4cf31d490b31632eaa693d06ccb5aae60d3f0bab16315490a49421422043049f2ea62a9a5f82aecc9756845d54d06298b5d45d4c15241661422cc7b55c166ab95f0b32be5258d5dd3f33d29)
(k 9 15 0x13d55ca6829444a9214aa086aa9abb8144449262ed3f0bb2de8397e16b5d42ee598b194b2eaa69262ee41c3dade638a69be18e296838504a494d14d3157514129a728b094129a52494a7ebb82cc664550f2ba8e521ccf0a494d282664bc9292c2718bb4fc58ca48ba9432c6a693f21d870508ba8b094d4fd2916f2925346654b21ce3027ea0b726654b094aeaa494d2fc141142baa92534172a09992c229a948baa929f82eaa0b726645d54952ccf5dc2c65d4469663142eaa6859979524bf41c16b5d5490d0977664a497952c6546790750c58c4a4c1b2633c2ea59aeea08909492f2292baa9a63bc20c72ea6e47905ddb921c16e2cd9931aaf91a5f42be2d56105f49b372c08468b5286b09720b32c262c5a97d55c316b299b2fab7827e6855f32acc975205494f41822d54948461c18abeaae0e094abeac61e4ba8ba97b0bb94d61cba85294d19e3c8ba84698a60aaea48af85d4ccace199684c9b16ab8665a129a20e6855f58d3d0b31763163161dccbaee4f8224b50f2214b088d29c664c69810cc9812d5b90b316b29c62b4a678518a511a314bf4fd296d41494fc870b78b797521d770a6ac20ccac25ca7a4a4a4a0e18a2a45844954b2e4a733c29a1834a53f27c524b094b29abb82c6a697761c8704a53f584a58a596b52414950cb1b0e52d4d29ce302924fabe50460d4d136c383052929a182534a590e10e306cb96b33c524a59971eca737c16f29a5e5411292f2252b08b5995524b55d4584a68909295f42e4524bcaea2a541274524c58a093d292535752963c84f5612521aa14ac985499ea08315295356331d9f))
(k 9 18 0xb54fc1661122a4948cf2dd3f29692b4a50c18b52ca1b0216e26c638a75e45ecafa42b2850811e2957d142909d20e08b75f5b51a516e16ec69756a431d8101665b8fe29cbf05b8c520c3d99eb9824d7d1b51b5634ba9fa31a5f46d5a15ed670628a9695614a54d0a716638c67818e2cc67b965cd652ea6155f0e319e50c694694a90e9152dc8b298329a5f5a90cf664550c706797231d9505498ea6ae6c08a68395a129aaf85357b14d3f42cd5f5d469424c4db6a17b535736052919529a29ab98d097d29abd8534cab52a1ac29e8584a70b321c2ccdf0b294a2cca697e16653431aa18f6638cf0df17e33c4f462cb394364c50cb39612eaa6820c59a866798e4085994d0a721c6785d53d0ba9832cd930a7166678b0975534c767c5ba821813329f83a5812f2a581c66099952d210628b70598b76040b3224b718a16e2fc2cc5b89f31529152d2a4a9fac20c10c3aae52b6a2bec2894813e2fd291027eaae1fa3156b5d42e65fcc71c6175204b999e0b335eda87d16f242af90eb2a9216527c2eab1852487594fd054b1a0598a5176439c633c63aca5d55f04d967292167664a49faba833d7b0a496721cfd0b3b3262ce683a4c5a92c6abeb28bd8fd5f4810afaea1792c2af97533c2c24d8b19fa57cc767d411372fa175102284bf16e1062cccf4a413e74820c31c9358c4f872ac2948948a90cf129315732825bb4a05f8e55852930206e5291e2daaaea4af6179292b29632ea17e5e45d8b732a5cc352126e0afeb18ba8c717eb3a527e89f9750d52c25b84a4c09d23145293614a3b9792ce499831662ecc705e5a75040b720cc51760b9b1a604ba94259a52678b19750b09814fc4e97527c2523f8c1152678a59632ea59c8738d5f53577)))
(br 177
(k 9 15 0xa91fa2a23f48b0c12da3f4a89361161164796e1823f422c3996e11a544728b51292a27e9266a8a89611432a23f53d2820b349424a6089e9e24d9511fa0a88895bc8303cade4d96e27a504a88604c11892a213d605433c47ea4a1321253049b16e3f5751ecd131c1fa4d4b50ac9525449aaae2869e8a129cc11661fc2cca19510c1166294a90afa7a2ccfd31c4a4528990b328668826551282282548264c1166a198e3d84d4a895927a24a5d54330407d3f4c10c1234b309a9512b26097e0c4b0aa893d16750c2a250cafa4a1669a9526390e7184d86389b12ec2829650ca890622ca909495126a358a726cc10505830bc3f8a704b87f2cc4db2615f3069e860d8918325d51614057c2f12cb590621c45ade116539825b84f4a8b0a17b4f44f49aaae1814d54b16b3065f4c2aa2608f66f85389312a59d4126a25ccc85b4a193d26a4383d92e282838fe26a628b68a18a196d152b0a7a2ae34e55d7531228657cbb886aae568459329ab025a8584a5a522d69a82a56d0b730a9e84490d4942fc50caba1a062db96f4af9af69c5b9169ab020794d431650c50a7a0a11e5352dc584126358834d4c55d4c10ca97d30ad7862853b4ede9670928aa6146298e32226a568deb126084698911126a2b4a09895ec1429297d2da1896053569cc8952a881529e9261124582a4baa7a27a5452508711a25c2c2564c4aea4984b9169a9821675d454462c29d4360445a6a15149422d3523499025c45b02d78a705398e41d431250a72ee302aba6a4685449a94128625d252a47b3c4cf)
(k 9 13 0x788bea4aba8538c70c599e83aa204f9764dcbc98d2d4993543041ecb331c13e609be0b9b2e53886aae1433047884b8a72d69cb3e13e2d64c8a8af22cd8b17518216a599795dccf4d462431c9a92e1be4e9932e625c5b13d26a1066789625d572be5bc55c225755cc871250cf4d5773041266a89d18e37c2cc4b89120c6f8b362c294791825d57312e4399e9c8a095109710e6a89298208b10e538838c15bc4b8932fc6244c8b310e1ec10622d8b3044b9be7296e10e10ec289294b1bd4d42646f86faea5a89a8a50992d462cb38b537d3909a98921cbc8155352ea27a2a25d53521cbc9327899e19e52c27e2cce504c9e22cc4b99ec582dd391cabb84e8274a50795d53913d3c42cc5b8bf394873447f04d5392a22c25b9aa05b49a96a9c8b695126a0d6439826a97e2a22d41432ec5990e609c627212552c50d35304df08b1351673045f1355dc5982724584d4c5a722d4a717cdf0c5a6a13224a2869a982c0857d3d0990f231650cc14d4f114b31a1070f63c96b0b9b665ac8b1829aa72296624c69355448733c8d1392a217b2ea2f61e446a4a608529752ee9c9513442eac9814a4eaa2c289e9751752a26652507905516a4c95f4d42ea9495f614c137c9b)))))))))
(vacT 135))
(vacT 118)))))
(vacT 151))))))),
(brp 145
(brp 123
(brp 102
(vacF 102)
(brp 122
(vacF 122)
(brp 142
(brp 106
(up
(br 77
(br 174
(br 159
(k 8 13 0x6f19b1a50f2c58bf8792744ec3caf22fea696e0b998b1bc9d17f5342743caf25f8bc9593123165e4cca4a0b6b82c49592f2ba85b599034ec1b16eab121a36642dad399960d490695b1524c499b5e57f2d41bc0de64c25c5349f5fc5317f1795dcf334c51869d7f284378c88a1544504c8925624670c298b2f2c48c528cbf1751732ee518b90bc959312508c496a31647cbcb22bf96e6c8bb8bbb265cc11e5587717731651a4a34e614292c58c55ccbca9a2122dcbc8c11596443166cd592f2624518ac9912f234ec49b250869cc59775245e589179564b55fd8d17730631631618262b4a5e57f0bf9c762d890bfb16a6ad234a189694c6afe1a52f2bbb4618934abc8bcab2c98b486d5c15fd9b1775cd57)
(br 93
(k 7 12 0xd78654b48a35246bc314bf4ed770b919529a4d45a53b2fd571512f6624518b90bd96d58458d893ec27cc495717734e2e4b48a31a45713e2dd7902fc9915c4f8b73153b028d3b5e5355bc2f6a09570b1b2a4c82b2b7a825e8c39575351f)
(br 115
(k 7 11 0x16d2e609d3ed7708f12531614d5e462aae5fb7e05a9723ed612ea1722ee1f69d93529a5faae2ee16e16a2e5571b2c39830b92bd476bc2d4264ac97a17a2e455cb194b28e5a91e195364a698b0908792741c2a4870a8e5a91e5b89085a93a5a4a6850a42a3b820fa12151c8f6bc51c56cbda9258d792bc366ab85a89958c1162658b52c5a44c8909696954d05649d55d352fd7f)
(br 214
(k 8 13 0x524af6bc524ad9de1952d258479a924d45e42dc57b5e1f6494bf0a12f22f23e92505b96a7d9de9daee1592420b71f4d958cbc9690509a52123ecd3b82624b69a52d5632faa48c58c591e02b2b691e624b562c364c52fd4b5fc0edb4ec3a9206f69d4d0bfa9a2ee1b2bfa92b18312c397b69c69cb91593125357f52d1f05e5a731c5e45b9460b95b411e314af3162fd8907d31616abc969090ad26282e5b131a5a4fb58458c645a50b50a3365794953b5bc0c71462d4508b92bdaf0bd96ebf83e8fb142778b68d9189484644b6b4a5e56f16f19164cd38d78bb9f65e5610628ea2f2314ab5fc3145fcfb2f2a68f20a4afec396d0ac8bd2d4af146172242d796f1c11212acd9afe6985fcc112e0c4ac27d85eafe5a825cb917b5fd210a6afe17f6949d9795bd692dc5e41d45e4bd58430e5ecfb534c723d47)
(k 9 13 0x5bc6a4c2a0e2d2928c2aae1492b45fcbdb0a30e55c55cbbb2a15e51a92644cc89f1492bd7f1f5af02fd4b5dc17ea5afe0bf16e9d97f5bd8b1350bf94653429ad2a4229a638bf949242535692bc4942c29dade2d229a908a35fcbf3142765056f14929a51d7f05b89f5bcc71631612f65fd473bc2d4534a32fe5f9f61a72fea585f56132632aab8d28d2afabfa9234e5dc5bd611a9322c9a820d95fcaba9a8f8a39411954ec62d4d17f23e1412dc30ebfa8e4ecef169315b31492ee2fea385dd792de3bd3b090afe5a54d6945f469d1f28e0d9146d397d19934ac1adea88bb817e79946b797f4d41af61d5b0c9a76b78146494bf96a579de1bf1f62d5632962821e628d3b5bc34a4d56f16a8f93a58c7d96916a18958cd9a923269d8bfa96bb97e0bfb0ead816a7d8b95dc16a695495fc524a68b547d630e99cb3269d8c98a11f65a5415bcb718dd91632965a40b76bd632d2a493b0b734e58cb48be8d99a70c496a484b758d49069cbeb1a16a5fb16142d7a96bf8b18d78b19f6a098b17d34e6259b30627cd78b92d2cd9952dc2f25a8a369d6105a89d6fc61c9f05cb365b9a74953b5bc524ad94b0b50b552c6395b61c5ecbf82e4b517e31d4b69c0615a5199275a77bd415bd1f14929614d5fc654be9692fea4b661a65bc584c29792fd3b03057d29a2b29a8b7a765b82f4ca93b29a4f8ca96f2d2379a6f7aae14961cb68558bd0932d4af14618225c5341e44ba121562f4a6982b483c82f49d8b660aae2fe2bc608974842fea495917f2c27d8ac9935a4b52dc16ac385a9de2d22d56f1692423824982b89d1563045ab66bf9a60b08f2284366c398327daf0b48b52242d45092612c3d9de07dac25d5ef5bcc751c8f)))))
(br 187
(k 8 14 0x147584a583c8e717628d4909db1a6949a8f10c6a92908ac9350a1525155e45a42d25d5ad17f39d471a50fa2842f5790bf97a5e547564a5828cbfaae52cac9794d44fc484cb93f5a455c484a3077b3a62c97ad247d8755c799a716d64cbe8ab9213325183326cac6484abafe35a2fa62db30d9afa62d6d32eb4af20a22645e5890b19570fac69b22f2b48c48288d91f450a42caa925a80996242c6695a72feaca6aab8c19750bf98f5a56151c58c5fc9783bcbdb3262c316b6af258cb55a458c1952d25b99358d610d397e5fd57455493ec0b097e16d5a4b093eaba762b217e332558bd5a54b05cd57664b798b4fd251592c213f56441c2fc65c92af25d5950d2af25cac66c85d5631636547d8a33c42dec98f30cc9495e45f4b08448910f21f420e28cef28e2cb32ce96a0bc8a50faceb325bcd95a541)
(br 200
(k 9 14 0x90a9a24252d6118909f62c2bc4bd631462de909421463cc2945d9974bc7d12112f58cad890ade47828d8f29a8faa22b21472feb48b4a7ea68a39731734fc3369785fb164ed6f54434aac94d0c5aea16331c5d8da972c3828cbb1722fc8309fbb627ec58caac68faa24caf217328c5e4b198e2dae185c98917b5e4c79635bc5bcb996366417ebc869cceaf2172694caade5b50729a4882ea534bd2dcbd96f16f2f47b1732f6d986956f2e6ccaa22eaa585f8b71752f2b781f450aea9fac66ca8214d0bfa96b09e205bd795049eac6097ac6d2ab26c85eade65cbf98931e60d4b27e0d92f44bcbf8bf93f305c15356902fd8f142b1979306284654c1b0e18ed398f58d2f2e60c598f0bf3ccc4ad2c182dc7d142b9a7e15e17e264c4b3a62c365630c19462f42f569060c7d5a451b16d2831d631b232ac5af2b7aa29285a54b28e2de2c62d25fa962fa5d4484b498f675475842c628e625616bc58c9fb3a195172b094b47d411350da0f24a8b793f28e4bc9109796f24451c692f42e48913258dc10b78ad56d3509715a31ea397a1472bc51c7b4848f0bf1351932f42fc57a42b785ecb197697847a8e358638a393f28c51cb78bb27e3b862d2f13b7a423c2dd2f385691f470417ec792a2825ea3ea88a593f14b282055afe5ba7eb185bc5cd2f16f3069fb3a27ec5851a3ed289f8a093f2fe8f82ad3f62c9d05796f51cbf85e8a34fd795650902ed4d5cc17b06096e39cc7ad2bfa9a4f4a0ac62c62762f263d2f544624694c7aa25d5415bc2f65b8275610bfab2a6a2a0bf8e1982a696e31d69031cef5342f65ba5e63d5151cfb)
(br 57
(k 9 15 0x11f58d4d6242c6788c11894856105c88faea5bcd30b1a7a6397314608f56c11ece851a3eb09732bd511a52425cc18aa88a318232a2ae5f5b331290ac22ae182bfac6a489f82dd4929aab8588ee12151c9f8cc8950b72fc4bcaf544b912f0a6aae2fe365476cc5bd8b16f2ae9dad208f0f2578e715122a3c49083c4b11dc55cb793f17d58d7f12111e5c9a615129a2b8e70a394d2949314663932bc829a51858d3d2f228cc716f2d25b4bc96e2fc5e4b6972838b9a9a48aa218e28cf105cac627c1693bd7551c5f8bcade2968f9b2a08544a09595bcbf82945705656f30658d2f2ac2ae2b9460d98cdade58d51183336a3a5eb498e08f66cb98a8941172107694bcad2b7855d492828f85cd574fc1bf5a46c9562f55952c3cc5584b9735b5490bea9655c4fa6abf97e18717eab9471410ab1dc5c8694f32aeb4ade29630e5bd4147c30e366655572962f29a8d2a8e4f851cb11562e4575fcd304e9022e45184854928ebf855ca30b7963544525571212c6b0b2a26a2c6695495fc7909d2c62a258cb9146a082fe4b8790b99632ac5e93b1f59d02f5512925fda514958d8b1731475fc5fc9fac617f17aa393b484c502762f47d205510e12fe2fe4bcab276a4af2b496e84826abea1236465c17f2f54b276d294d5a42e6509690b9b322d25eb4aa88ab95b1572b65fc60c70d7f53569055cc4b0e69d6d30a27ecb85a54d5fd63704534a084bcbfac65bcd28a5a12ac86656d1575cd510c49952fab196f05f4c49564ec911593045eb4a17f70cb9a9ab4b3a0534b758ca5a5e16934a6254d04f9a6a5afe29605bb36624c1995695515bc2d2a685185bae634ab785352f5a5514fd8b05fd3f18e7889d93f2b28485bd4129a55cd916f2e655c62caba7e18358ccb9872de1976cd574bd515e5250b916305755cc71ce16929abf8b19410d3ac29d97f5bc37e26ad3ac616d66c66d6f4ed572fcfb)
(br 44
(br 188
(k 7 11 0x4ed7b2de8a82f65bd59276a385fd59525210a6af651d412925356d14d2c25e8ab29aa3b6662c2b6b794d16129aa3a76b4829ac59475a43925d4c6b16aca7e09f31c524bf16e0b72d4ac9a52d22d23c54d0b697d29ae08d297d5fc53569525b318f1892f60d370d8f5845a478a9a9daae0848b55653f26a34e55c37e2dcef1b2694c4afea481e2c685c9b2b796905b9b25a53f50563)
(k 9 14 0x19d51c9fb82ac8b997d52455d61062d6d5246ccc5ac22ea484f151d212eace88a975242c5ab2bf82ea55da5242ac9723125f54b2ea63d610cc9892fabd8b7a7eac85f4c7989585214f455c5858f3121574fca394969451cab98927a4ed215a417d4f58908a92128ebe8f1584a685097d1833122841622bd5b5f5211632ae584c4a2aa48312cc85b59d51c9aac22b6332b096915b4853d0e096d1462dab4b061614846ccc5ad2be8ad96d2c6242508d29212c647b12a496ac38ac8b916113f58d9916f09e99d5d56336427ab78b6a7e28cf10b196a31e5094d05ab1e1872c25ea8e2c69fb3ab4a8204cb1ab09892b20ef63c638c1063d413125359d13b29a6286385ea9ac59b2052ca0b1ece8b798b2e6d297a2ae29632e5bd5967452c9d93f62d992d5694942d25055b2b2524b98ab8d92d22da5245f4b6ac2a38b1a82638504bd1722fe23e5fc3796a2e4790ac94947c0815f5492824ec9f65c23e624b796a13b0812f58f5a40e11322b96a3057f14b28e2de58d412e48f34c58c9f8be93b55c276ab93f28c1612dac7963504b915713b5bc63d3f5a45a4163624b4ab2a58be862b06a48a49594d57f2fc28e5056104e92155ca30a48d38bd564b51572c6beafe13f564b18a082e63e97f695472ac9dad25ba1214d2c25fd470b698f5042dad294127aacade1ce65cb793b17f30a5d4c49562f49db4a0d2982bf961534c7a8eb4817e2dd415bc6243c42dd695357f58c2ea5b4c496a1c2be93b424b494d15929a4ecc12dc312a494731c69c634ba9892d2a68199634c2b12b0a762da5f4b09754d4bf55cfb))
(br 96
(k 9 14 0x2ae17a17a9e9692dc5642d2484931e4448ac9b23e89a969159484484b4a925083cc9d97e2bc6b05bada1472245c94b5846253d03e88f2c42845788f625490242bea7a534b1b122c62c69e86c8af12ac784a93ec4ab6176b9aa20bfa42be97317f58d491751215f41461dcdd17623c78863cd3b1251d7d545612658718b0b182757f52d9956453462d3b04ec9729a6286b25434aa593b183255991c116f31ece84793f18e29a5bb165ead216d142dc98d0993c4306c68cc8bd5b5a50978b797aac85eb0619d25462c4797aa6ad2a8a4a0bd52c9d8c4816ec4aae9d8ce89d97d3144ec8f51d610beb322f42fe5ccab30611e5ea8e0bd2dd3f5642fa55d6d1250b555d594d42c6c186eab20c560d692f65fcb1973173375592d228ec1b262d22640fa23d7b4842fcbf93abe89f9632dc5853b525091572de27c18329a4793ea380896256f4ec4a813eb4a9a4ed49058ca3942ac8b094d25e5bd692f4b714927a2c631eaba9a5d858d4d1574ec14d2dd7f14d55d492fcfb)
(br 226
(k 9 15 0x55c9d0378da5684d4ac947424b10584a8b1e51c4f0af61c990b109913406f25ea4951484ad1350b7544951e44bca494702ec4ca92ab8848b496a16a5ea8ed9834ead9515bca385b4bf55d3b05fa96c589085d89e27a504a8b0e2762ae4c8bf0ad2d47905aa925649e85593b5a4710b49511095b4bf16f2ae5d912ce8d622a13ea88524ac9b20f25f5150850f29089085249a9b227e55d15099276908f245af20b09323284c9ba15e1323b89d0f629234aa89612145109f855a5e1a5654b48dea48bc9592c215ab4a422f29a8f2848588991b22744d479494c51211e21e2a88908f11871e2a884e9210991942ae8aa9251c9d98716e908f245af21e22e4b4a8209d16278a4a1691494847909a8bd2b2524650e24c8cc85b492b4a63d691e2448b92d463c4e8b71495fca582d4a0b1a296bab6a62418c1a431b12151282b782f49d97eabb6a3584c84c8f22c4ad0510da2422f4b709931d474248f05453f2925f57913f2965a8d297d05caa25654b1574fc60cbf84cafaa4a1204aab65cd5105baa29f8b6a96a0a3e0518a48bd2d4c7ad22c24bcc7aa2a382d25b8c751c6955905b94631d515bc16e31d470c497d34a4ca922c2624baa6a16e2f25f4b69892fd3b55cfb)
(br 125
(k 7 9 0xbfab2694bc8bfa9a5bad2584910c73bc9798f545470b718d2d25257f58c25e31d510bc828da5544b718ea38ba8665892f6b0a82b7851d792d2a6864d794ec625352dc2c29a9692ec15cb798e34a624a68baa6a1895e53b2fd57)
(br 143
(k 6 10 0x14b29232a2e451aa21e2ca8a30f22e4be8f1545790a49462b25c96a16331c6254b27e2fa2bc4e8be9462ae20eb1b2aa4a120bc85eab6a897316f2e69fb2a52c10abc823cb6b1e848b52e541)
(k 9 15 0x20e55c97816e848d92042f45f9220f62dc378f21061bc996542bc2fc5e8b722c55d25132bf86c88b05f8bb162288f10951e5091325185f8b105257328e5885b8d32050909f9762c4790ad36569032a4489958458c28ebfada5a549057afe51d592d42925d8af0a8ade31e2949daae5f94742458c2ad4750416f2fd090a4b1a5bcb562c4849a87385fc9795e30e55c9f1e5490a08993bc4f8af12f39cbd02bc4baa297857a76504b9055d2f524a08839574ecbb17f13b282b78be85b5514eca6aae5faf23585245ca4218e2e5511211875440aba9ab4a2a1462ae1722b4915a5511471572c22dd3b4848b5e451c19d5a4892f451c5ca421215fc5c97956418961c890f29a851858c1c5795b45e4b1b0eb48bf8ab963654b48ab95b2c65a46257f61d21524b513f2a21e2244664891991e4a4b2a2da5c817a5256d2445245e808a58cbd2259d2d5695041544287916916e388890b136a51c20431c51b6a51c6913b14b2fe525cb1952fe28db528ec38ca34a5d4ca8b496e2a24ed872ec518c71a62dc2dc7972c069264bf09d1bc78b121a62dd471342824fc4e8da4d45d4a58bf995146da98915418c5bcbf957296da8d61720890e25a8792dc63a8eb68a394b0b7156a8858a9256a120ac98962d6f2da5e46745e9d5382b48b69795045a89d0991762c655ca8a6a5a42ec6d3c418962d4b1574ec9f85c9950ad312b48a3545094948f05c83ca2a0f29091e05358d2c232a424f81e45197d05c9221e451b4aa883c97f1468a83c9a548427e5f83c94a1692f43654d25c8b5e40d21e42f4c485fb06535695446642a2534796942f429a5b902b49b29284d45fd490b7b2a5e4b68f2dc85183d921146a889787b0a2a4b4a0ca97f1443da920a31ad355f42444c8ab9465fcdd07902ec6f244254791445281e53f1ed69424c5))))))))))
(br 91
(br 157
(br 119
(k 7 11 0x17922c478b55742d57b0cca821956654917931618b2d6a496ab482d85088913e3c8632d63e96a35ac29691e4c58bc989494b59b2ae85e4b09695ad215dc2ba5a5630c4ababb86c85dd69634214634915456b4fc1892d46caba2425a45a41f642aa230a654b48fb5747b15118b34eae916b582d55d0b55a41224186297922d215856f)
(k 9 15 0xa08a6af61c32f6cd98b5a4176bdabab381916358b0b396b4247d8b55dd5d16d0aeacec48b0aeeab8bd86256d55c2c2534a0af6b399ee78ae96715108f32666d5d22c66c5e5513ec2ae1892143ed09544614c59a71f6ae91e0b52845181f451abac58b495d2a228cfb11e27a1b242551282cb8be0a33ecce9f72f20c9644398518735758b13517933a6655169cbf5ac2d2ad95717b1a72da66c6c86c99b694bdaf2177694b5ad20b94245a4b59b22d589575250b58be0795e4b485a48b4248f05048f0be428b38b38be0b64848f574b905e56934e3c85a464aba49469cc6a124198a09d1894848b08b2d41212ae2d5a716963589424bf055d0918d16aae969624574b4ada0b499165491544fb5856f02baa0af6b384982543b20c0691262c8b647aae2ba2f6282b182d428d252c24183e8a117d5d5dc161312908b5574a8a8e14d48430e624bd96b28c584b5a422d55d59caf0519211256ac5aaee31a495a526a5aca49611f6bbac654412620c2e4b58e628d5d29a1096256105f5794255155cbf020c5f82d6c39ab17c5f8e63565ecc6b16aeaee17730eae95151c544a695d2c2142212574a6af25845f17e0a895d4259517247aae4f816a364bdaf21461426c8b56255d2822ba5447daae179282ad957028cfb0d92f26647d2145e423c44b2a2e47da12a886c8c4921614624caab61211b22f99517e1565c82847d28c7db22aead60b520c2ba424af11e0c9624a897e1b83e80c2ae9465c8a08b523c484bf5ac18d424aeb12146245513ed615bdaf0d916f1775e4c88b48c893a0a12e4d916ac4aba31a06cb5e0d916ac496962d6f18b1a559d8d5740bf28d792d2a485e47d0a3424169315092fc191362ca98d244b491ea8ad61773122ceb4aba02148f17e459095e55155c116bc9632d20c6b4ebc96959cc58a886cb1a5a56b5353f))
(br 177
(k 9 16 0x20c39991654be8bd85789718b1425bc730d9645954940d90d96bcef2ac2ac73182b586485085099eac884b122b2624be85f56f2ae678fb5453501a52d46cafebb815ac89b22d5895740bd5e4b502445917a62a12191364d28b5575594fc2eeca8cf017f3bcbdb2a648bf942bbaa24846c9771de34aae86c865d9515690afe32ab4ad63e86297732a20e1a75ad7f6945fc9f8caaeeb4a1223e6244783788911e24c419de0935fc19e4fc83047afe3db4e508bf2d41c28f88319e17e23cab0abab219547c778bf5dc2fe3d8bd8c716a55ad642833c5f9152a248b127da920b95445a559169524524ac96a2b217f565690b4ad6322acaa292831ab7ab2524b49f69e808f65469ce120cef05acd95e4b999705e5a52fdaf0508708a520c5596a0971f4528419426c9debb83645a9772fc0ab2ea6c97ed785c86c8b22f44a86c8b5574cf59c167424910a10ae989284648955448498e11e2845f96a0fa59c2f29a9426cade0b916ab48b4ad60cf0a12d23e96a1721de3e9b2baa7ea083659118b0bf15a2559130e3c8bf8d92d223c5a45fd912ea568c89693bc322778cf27e5fc1e4362705953254918d322acaba3e8c38b497ea0818e55d51564305690ad17e314d949416912a3bec499e18e8face2d231a3dafe2b2304a88c93125a5573ed4d)
(br 87
(k 9 15 0xb484585a4908c6558a4951156535bf149090b2aae86548f545af047a9233a156838a491ea8a5e47c2ba4845856953429a654bda422122d4585c75a42f68fabaa4afe0b9142ae8778ef15a285a104aabada97965470a92565775ac484488b50574708f624245a920c948428d5d5357f0624bd8e15255d242bbab6242312a895915915d1e4484519922fe1b3494c4b86b485a4908f21166495aa68a882f55d0852d2425512e54159c244b39210508ad4843845584795a1061eca15a4b50479de545411212f60be0c541c2f8c391e978458a31562b247afeb483c8c90c39615a4c48c92fa6284785f17a5caa28480ae17c7d2e4534558c9314508bb9932f61c233c55afe17f33c70ac21692f6629795347905341c23098ed7906738292ca8b973c535bf1091496545cb5e21207522c5595917a5a8d1a425ed7f23d5d51c4842f2ca8bd204384678bd2b4694518c92f29a82f5092f219e3843245a97965561033ccaa42254478bd4255102e450a42325950678ab64c1ec55afe1c2b08f216964cbd91eaea8e2d62d4b49214f4179192a89092e42f2325510cf574a15056f)
(br 187
(k 9 14 0x8485a956d38ba9a52d22d434a5a4bf424bd56418916a3ab4e5a45a41cc5647d3bc5a428c730bc9b25c97e558d285aaf217f2d6c5ad25e8b48b51692f25bca105aafe16a5e5893bce15743bc9f9610b4a424fcc483c93f2ac5b4c489d2d24842ded19932ad616543ec8485e56f57425e5bc77ad239c5aac25e85a85fc5b5612f23c86657f4fd5d385470284d2ab25ea6a189454908d90b59b2455af2d25f44a84eb5aae85acef4847d0bf095315090d596b1f4848e62ba16a574710778f61cc9d17f48407d3655d0fb2d28a88f84898a8481f4b52fa4e8574c5485951d4224568bf0ad16a1152844a8bf3ec910b498d4bc8f93f16924227eae8224375acef1f42fcb585fd3f30eae8e65581debe9420ad2d4d909fad22d5090508890a13641065096a77aba70a9216b16d32eb782f4708ab2d4ef5a459c34e6c9690b95d5592929f81cc5a97e2ea5089517217213a3982845cadaca8ea2de4fc7786c9720bf274732ac17ed28b904a851972b59756d4364364b90e6d38848b9584bd1a51de4fce157541)
(k 9 15 0x14d23c5b55c59c15d59cab91e569760ae9695fd470aea7e2847dace19529a5a46f55c7b1a524214225c524a093f244630a4aae59c3ed4733c2ae5084892a708ae8529b24842f64856728eb0a9a41823d09062b56ae85a4544ae9697548f1af17c13e2745088f574ef61c2bac6884ad29f817a535c35a417ab4a4a5d4aea9a0508bd544b49b2a097e06c8c75454147c5fcb495d4fd6718d02fc2f97227d513644bcb38bf9675856905fa12534aea42b985d4bcb2a5f423c2f85748f5fd4717e24a2e65fd5d4fc04590923d7f3842fc1e4b485a48b384ad142caa921065a4bf83c8c92d256822cb4aba2d29297ea6aae39b660b52d6b78c6ad20cf2d6b3850ade23e1096e4b58cd96b2f45acd29c22ba644bc98933d6f4d4372694c882b48117a2847365433c508ab5646482544597a1de558c10ab17a324735ad2f54417e2d21b959694638e711e1b2564b498964c33d7b574c392559c1c15fd691670648d964439a3ea880faa899223e5fd592d2aead6a68324730d2afe65d6911f30e5a55d14d0cbb2a4fae6a48694912d25e46c836484a4ac486dd6919212a12228c458d93845a45c8b9af2364bd64460ad609d10a508508c9212ea8c88c9364b48b50b4b2a1725a44247d1921ccab0d2ad25e83645a96917ce15ad5d0d29690690fa1cc5a9560e6574e15ad4904595d0bf9692fd0916a558744bcafe678479750b4991574849795fc1691cc3797e3bc5a4d28be1a52d22fb9616ad3ad65eab20b49dec88c117f0ef0911cd6b22c2b2524a33123246c9695745e41062b458922b485759115d5a4d94954d4fd8b)))))
(br 119
(br 87
(k 9 17 0x5349f0524a69161515049e94d2925593eb59630584932b6b48bd8479c32455114d4858f1692ba5f45842d4ab2c2b49874848a860d992c2aead637eb18ae8478789692ad631212d249424ace88f2f2c88bd98d2d2aead6a69351212c61e24842fa6255b2b25ab3a9eafe09f574a88132324508b55241725a8a15055d071cab27d515ac17f5242654d6fd6347c12116a318929611e4b5aba2fe1562facaad62ba17e2852126424c558a30c6156b596aa4805f5bb5e56b2d56903eb5e16a8fabaa0aee3220a1324b198e5e4518a88c384caa258d9d2b29e8bc96908f0d7abac9ac22f25740f6ae93a5a56b4ec07d5ac47aba13e1ec51aa21e25d4a8af247d415bc2c290812647ac2a885097516118ea88a88b79874848b5e42eaa8a822c217904991ec3ac290823d612b2ba8418ab1262942e4558791831262f4558b247ad25a8628428f11f45a85a84c85896a4982de639e22847b0a32d24844c8b52ac8f05fcab0b0a4217f2c4b0ad24598a1561ec1ecc716a29a51b5e1932f65353b5e47957547)
(br 99
(k 8 12 0x1465dc1495751f25e14606f126c3a5e2baa482ad1f5358b03eaba5e4574b49462f2cc8de3260915a4c515a3d893525775ac19ec584859f4f4bb8156649795dc17523c6456b574bcb3ea0ade0ae9691ec8f083156c382b4835ec18ab08584fb062ac2624c9abad68a094abba8e07334c2ee8392f10725e15d2a2d385aa5e478de24a2d44f4a0ade6790603064c94aa8892a9a9799709916a8f8508838a5142a0aee498b59770529320a55e4be99524a35eb5aa24f52f2ad63)
(br 105
(k 8 12 0x5095a11e27c364908a3a0e5598a08b5bc9f9772fc132564b491e0a69475e4ac8d9264b4afe5e8b58558a158c23c2c5633c45a8bc92505597a2c450a821422ac568a484ec631648f2d5690654b517917d5ad7f1632d6c3a9216a16ab498711ea3a4205bd2533cad023d6f494b597a2de4fcbf544910b11935bcc398b5acbba9ad08c5b0eb58960b7a76588b595a4593e0679771e49f95a4b84ecb116a27e06f62d6b2b49316f28e5dc3c45a55d242bf833e4fafe4ec5249daeeb581dd6b2de839561210908b4aba3c9566282f8564ab58c9d86793b574b5055947276b48691325e91e3e85588f02fe5e4933653f0934ed5d13b13f2b2b58b494709fad69daba45834a5f4915448a8a393d2b2909320479795853b08f4f42f22dac4aba2ba5dd594fcb5048aa212e2acd91630a15a4126b6961574b5504b9)
(br 103
(k 8 12 0x16a5cc8b51c534a485745e4ae916bfab61795056f02e5794bc534ce869c5252f22c92af2c18ae892b3a1ab22d795fd3f67c16a534b09595a45756f05fcbaaf2ac85cd913122e615ac8a4aa8892a9a2fe28cdd9a722c558935fd8329a3e822c4b8935fcb95753f62c25e3e8929492ba2d49fb161894fcc797f23c2645fc910b509296a5a448a7e1492d4524975fc8f1790a895906e1ac914952f2ac504a6816aaca7a16aa0ade10a282528914fc2a2bc848a4a97906b18574b497b070c8b106242e7ac2b78488ae96a5a53f23c17922d6108f04796a11e48ac2b785e54d0d916aaea7ec982f25a84184196ac7ad20bc922c7aa21792d55d41d3b)
(k 9 15 0x534544a6916b595b0a131620d631632d60294832d45096b58caea8216336490883aba0b55a49095d5ad3b5dc22c3989087353414ab1a7abf85187da7a1b22445a8a52c65ad41022c9116ab096b4ed6f037b4e0b55ac931061790635ad770ae949274306cf9a72eebc862cb4b065ad4d1bca34fc4fc484b488a9217156b13f04597223c7512222c908b2b589f96964559022d915ac5ad3f5343064787acc6afe08b23d3f23eb58b5adeae84854d1692fe518d95742feaea9230e4bcaeaa2b596f0b5ab22d6a692512534e2d64bcd3b22a8823c51b4e08b23dbf5753f09796f2925356b02d56b0b54bc8f0a495d81c518488a35ac6f4fc3762c0ce96ab0ad605a8fab5aba1691bc5a8bc92e0928fa378975753f1592ba58416a1b85c8f24fa8e1222d62d40b56556b27c2d29792e3ea92bb81125a85aaba69c770cc8955dc6f0bf96a29216ac382d2c5c0e9f8de0bd2442e49296ad391e0ee1bc24a478bf2444e87e05e9222f24b8264b904293264b22a893f1255352f58c1426c89d17f1692c65452f1dc4bc9f97725c1a46c8891591b24f8a38449694fcb18de5e82de8a95128cb48a69510a3949265790a38f2aea421692c6a48b1a9a2dea88318bf9251e55d364c508a9212baa393d2a22c64b89f95128228c772e4544b1862c6f4fcbf1cc524ae8a482747b17241cb5aba4f89716305e4915855116909d16a17247ac213a2e56b5756f15d1691632da5a58353416a1222d5d70910a4aba5ab4e47ad69f8c18488b916ab09070bd96f274b48b51dc16aae9692f634e64d6f23d474ecab)))))
(br 112
(k 9 18 0x2ba1790812baa694b28e62ad22e48b1328a801e5df5e49107928c8b3145e44c95d1411792ce5190a5caa215115d2a252c7915d2965245bcb3aa24198a84823c5255d1675a4ad1610815a418959da52c65e55d2e41795bd5d15d058b86a4ad25096a5780fa5685a97215a2e4771429f8569511728f8b785bcdd12a3585acad0b5af22853f13f2c68f8ee5580d2368914245a4a113a2122d20795b55d284b501e55d1162844ca2a2c20da2056918b2c258cbc8a594761c1a76253f2822f29d9475b55d2d4b923cd315715d15d62ca317b0bc98a284a32bc284ab8a895729a4c817922ca331422cab972aea2a04d4790c62ba4fc5928cc504ec3291e27e23ca315e3695a84862823cad2820992b428c5798abc856b22a88b794b2925440f220caf0830d618c2c946628ab03222d8ab0ab0de524651b48f2b5092442ac2d2574930ee20c5195a6c8584478da2d213211e264b90b2b0b322c29a85693f14223c2fa6aca15a54904ec9f91e558bc89fac6498990498a31f42c62bc458935fd6d2842fe4982655b23c9f95aae96a678265610b1a920ab15eb7a82848424b595610959caf54423c55858455a8e4d41624184e956a4a1207728c52ca4820d8b2c62c63baa25593210613228ccf09d09d20c424952bc1791e4a48b7b165183c9622bc8f574c50a494136408311e5aa920b55e5415a450457858cab05190a57932a88a394915733c2924e95e1691e4bc862c6f19e58c8f2d6b7aba5098e031244b2248aa22d415e28d5103b95628c57a822de2bd614242c23e97711e2fa5e42ae5dd492d55d0ae9614ec13f2ee3d8af5ac97a9284828c5516934a5f41b49a83e96729ad2b224895d544ad0a4820c9913ab18de13a5445595d0a32d69d8ee132424ae83d8b49569d91e0a4a12534910525092d648ad25798a169574b0820569010ab397923c2fa762ce5e53f574b51992ba28c57825eb195655c518af215512e4bb)
(br 154
(br 87
(k 8 11 0x1411320f12a2a08a49591511ad6b1f407d5ad512828f84c8a4848a968a8c48bd8b55e55d0da28cc4aba52c52d4942428c31c648a34242f2b78849875f45e591245512b428d252122d42d4635bc52cb1afe14b2babf8928a88ae63d6f23c326519075757701e55d2a251ade5fd791632ba0dea8a3e5f8564f11415d45d478ac62b252ca4a2a2da192c882d4d6adebc97f5745acc797d23e2c61462ad6b4bc312ce9a332205598ec89920914ed795bd51284146a88a88b19514556b24a09dade5dd792b2324bfaba18d5bcb68a88bc9852dab78f257452ca48bcaa2be8c9424c5)
(br 95
(k 8 11 0x7d909525632ba0b6a120e6aeb1621231292ac6a5afe0264d3b16a8ad658d1f067d794ec5ac2f2cfa763997f16b1612d67d8848b55fd631635d44954b5dc33d091b2bc9923645a8a3574b08b1a7a17958caea820bfa4ab197710962d4b028c9111634aae90962c26422ca31b29d863ac6a8ade2fe524b68e18b59f62f84f8bd2ee10927c34a7617f67c2c25eaee2c29db9e2da5fd5967c5b53b2eecd88a99917d424b1244614b685b59f2c6614bbab23125d4beaa2528284b189d564b08519093cc38228c7db125853b1cd57)
(k 9 17 0x1515ac2ec678c758c5455716f15d52cb08ae93d0b509118e2d48f52c5f44ec458a332411e33c5f2d55762419e6948a8d95bc2f627c5a8a319e3656f575790b18478c719eaba1215b276bd88f97f19eb18264c717633d574554916f1b5454b185bd8b5d42de56cb1af23c98918f12f16f2d65d58f4240915bd8b16f4ed7964462cb198e0a233c9112f2de33cd95e462c67b1257419ebc8f2062d6b31c992f2625916942de6384b8a518f2de58c9914655ccf04bccf0cf322698da18e2dec88aa48afa11f34c3064f8a318b2c65598e64aa2568c58c495958c58434a7d96b565570c70bb13e2ac4c82feab9f6ac8d2867ac6a49222b266458458d6d5247d45418e4c88b0fa0c758c1464caae7884c98215762458d590b1ab23e96aba8698a30bb17a26435256464b223047d0c747d6b16350431c518bb157244fb544dd02f8a59632ae5dc930bc8991f48306f08f13e24c23c4f8864c83b862d512babc9e62f2564bd1cc4bc8f85f12216f4bc18762d512babc8c91cc4731c0b797f5e4648be4f84b8ab47c23c47cbb84f8ab5bcc70c10772acd91512fe16b27c4588f1dd571cc17a3045ab1a17aa892269856d511492b2ab8565251f65056301e4b1aa2bc8bf9575245bc6348a9752ba157634ba95d2d433eb7af22f8bf92f2aeb1ab23e8a59512ae2f2544a0ac65299e5080d363467af25856f16f1460fa28c9f19eae85dcbfad62d619ebfac6a483164f8cf5742fa84a922125755952c524ac8519b20a306f2ecfb159292b5a2a13e2fa63858d5931267a120c91f417d23cd316131c735755705757b0a31092f26795d5bc47c6c8a32de32428cc12bab5b1614617628d8f051aae5bc9f051ade55ccf4ec0ab23c4b9a60ee47c9798e2ae3125e49131a5f45ac4c9820faae9760529069795733d63544c5)))
(br 105
(br 57
(k 9 15 0x558de032ab59692de9d9923e82b47d1425e82d65bc5895a3e8bf82d8a494748460afa0325875ad3b5bca10b09515bc292545af13b65d5704c92567d7f3147727c2e45645c97a15a2e411567cb49572e57933e544b4ad65fcb78971162d25598a2de69ca11dd3f0bba92534564a494d5e432ab19570d92aea5a120a1364172284be9a752dad1572965345c8f20da55d3f5742f45885bcbb9562f4a11772e54147c2fe5f4512d20bfa424c9421792c2544992b25a414c22c69093264a12f40791d43f1320352640f2265572de6384c97a3785e44e84e8b64842f2c398b2d65fd4d2645093e1324995a075244ab9210750ab932484630fca3851c9eafe7382762daae09967d2124cb923c2c412a12c9f11e1772ae4fca693e23d6957413eb594b1410b593e9dade11e2d6489694fc13ebc8a483646f1622744fa9acf8d999b4ed5722c62cb18b489f32abb85dd692ae2f54b1772dea08ae9612d25bc27d574ed090b1a9a37ea5834ead9612ba9dade1592f22f2b4a9a2c29daae13a3053f494bf)
(br 92
(k 8 17 0x6752d8b2c624c51c5a4ac95d12622c4bb16a59475fc6b0ac96d2f2a39412ae2fe55d631572de9d8ee11624c5f33c3cc0a65092e1592ae5acb193b0991262c64ecab165790ab1166285596f0be508ee9f85059f0aca7eb1815cc7a9609617d4125d1f0bb9631421ac970a593b27ec589daf20b79572853b18c8b16b27e17f52c6b2a20b51169f8aba76bc89d96b08b62cab94229655d1f24cbf08f8acafe2d25458f52c52ca88bfab25ad3f16f27e05aabacfa822f8584ac96a2feb48584b68b563c2d4bcadea09570bcab25042da5e4b55753f0a8b0e17ab6a7ab19470a89695ac2d2ad8bd8bc8da34a58cbc96aae8122d3ad62f5510b1baa31e69d6d5856f28e16a15b624b496d2f2ae85e57d34a5b442aa2585574ec8f)
(br 62
(k 9 14 0x16927c27c2d64f84f89923d3b2ec0ee4f96214d564a484faa20f222c634495a433c5249d94723c1323289dafac68478955a45b14b2de5aca389f31c11ebfa4255815625c29ac61e655d3b33c5bc5593e13e1dc5589747c2f2177524aca424f8a498b24c25c25c49ab227cbd17ca11510f15045442ad4166452cbb92104f8774fd6b0b52a2a0ab229609f5ecab85589f51d590ab0bd6445daa217a5ac5bcb19762c65d4b596aa0a120b12449f97f24258cb596a19e5d8b124c162679162ee2c65ad9f27e27ea395613b1dcbb82ae9096a2f93ea49ba07393f51d5d27a0baa7e4544fd5d5e4b4a9a2d20f25f55d2ae4fcb5a9217d52cb593f13ec58a484fd8b5ac09f57445aae13f5ad8b05e4a49695755717f192b5b3ea68be0aea12a596b01b5255a41a55fd5d2d6a4a9ab18b78b799e1a72debca7e27e1091924f8bb5bc5f12109d16a485610b524279831eb08f2b489fa920bdaba544b0ade2a2584aeaae8491e9d82d6c597f5a405f5fcaba7e4ed792c20de24c4b83245f27d495dcad)
(k 9 14 0x62c694b599558c1265faee0cf2ac4b88f025d7f5a5632eea5824ccf03c9566288f51c0bbaf2498972fc1615bcab06d1571e4ad23d3b0282525772042f44a93e25cbf11e12e3cc67845822d5723d3b2b45f01acab1768484c858cbb13e8f8ee0b58a8a82495592f42b2b193b304292b489e8654bb93e24d49484b528433c9f833c9312e2f8498ab11650837852d252122d4cf1ac2922f9092d23488b292424535632761f890963276264b7aa258d79034a4ab48a3a12c891e177524a6a3e56827ebc89fa4a1632a28f8cf4249702d25456f4ec7727c5444ec2ed512644ed090aca4a13b27d093048f01dcb133c4f88f0cf03f19e47a764598a02644ea9a25d6323c63cbb97f27e2d6276bc8524a69515acc515747c9f12c23c23c408772ee2b8bb8de27cbb0a493d29ab593f0abaf29d855c9faf22f25f51f142b18a494129623e2925b5796644ed615dc2763c85a57f2eeb593f62c930a693f55c2deb48a68bb11e5ad5727ecf8212bf96f52c9f89ead6c58b78ce84eaf22d2c28cdac25b5574ec8b2fc91))))
(br 98
(br 87
(k 9 15 0x534a4ad21460f2292508c9214c683485a5672de4bddf245511492b22de61d514842ac2d2324731593054d0b48c95453b025ed2982b48ce9a54844bd5152429ab483c8c910a1ccc6891544524a68c79872cea8a4245ad61025bc3c89d94729a518bc94d19242851d7f17f2ce61d61079276b7a4214d324be8ac92e20c5588f34a534c15a45e45a54d13a518b494729a34a5f54931c14d654bf9925a4304b796b695211f42ceb495917908b0f283a8e5ac5f45dcb4ad63cd490792d2a68deae84856f09517a15d5a44918f0c4b4aac9512454b08f028d831563b88f584294244694a89692ba909162f622ca312f20ccf51c146c497b1790b9192c4861cb7b0a59d6b1690c928d615745bca3aa29d861d6b1930be9695ed6b1695857728e0b5973694c6ad252c51cb589131aa8a5e17b4842dac196b5a4dc8ae97328ed28635692ba2757d5fd49424142b58d2ade0c7b7a694c68ae982b4a9a0c15a4a6834a28579332624a30b1069162534c15a55d4ec2feae848aa21a5245091892ee33ac79a50bfaba608c48bd04b86b11e5ebaa1e660d992456952d25)
(br 99
(k 8 13 0x7d1bc524a30a32de52c831671692baa582129799720c244bf5257715d16907b5acad8beb2e64cad90611e51aaea482d6ab921264b49250ac9a9694b4abaa6859cb792f1bc08f59d4d292518a891524219eae96f04e8d949447c4fabaa5906c58b385a44ea4a5754b0830912fc4252f5257712c2a22a2574b4a9a3b84bc772ac292296524991251f6a692208f52c33c8fa9a2a2978ab1f4830c29970ae5f4b5a3e5bc7b58c242254bc96b62cb182645a4b79792faae91e584584a8a5ea385f5510bf17d3128faba1b254458cb788f0bd4bd694954b0a311e2ac2fa8f841823d5767c55828d572fc6f57411e254b11460a211e3a96927c27c4a9568485f89f16b2acfb047aae5dcb5823d5767c5acbe96347c2d65dd214bc995244840bf59cd90ae8fa265490b393232b4a2d616b265512426e8544565672d6d296d2f23c82bad9ace24a62d9f1634bd6953473)
(br 103
(k 8 11 0x7d8bc8ceb4a5f5090ab13e2da4b8d297928d5d0694beababf84f8c1146aba921695754d09518222c1f64845a55d59d4d29210630425c4584588312e48a1212eaea9608494647a7ec58bd8b48b4a122c29091e15d15d5447d0ae96126422c79424a30b4a4a2c25250902d9572425c8a304797d2ac518faae98208f20c264524a8a12518585572de5b4a48beac25b4bca8e2c256ca49796255116719f31259c58aae11ea3ad2459229d816c4a91e0c48c64792f24424a5754d2964fc9792e27e5fc2f290a5e1495fc2ba5245b24215d14d292bf8b63191e4bcc12ad63)
(k 9 15 0x3ead22640d64fb2625e27d7d5245a45c85c909654265792da24a5a4d58c12baa6825c4798947d491a71691825748f0aca1229a9295d1dd3f58c2da5856f0ae9615bc544b095d55daf09141c1575747d0b794961d091dc55c524b7b4e2d25ac84b1e05c87d5756f2ac1691f442442972ae94d2922c205526451aa21691f4214b95756f09083c897544a69325a42648163c5716f27c8f0534a8b4e488a32d20a89492445c8a36945acd1ad2478172c4aba2d6a48ab96f5445acb7ad23ba7e9d9762b22d222c51aba54428c27445aaea485a4d952c5f499146254458c96242aec4ac20a34fcb7957544a485883c92ab4a760b4951494a893f06e7993b4248313e25c62cbb85ad8b5349f89289f0d62641acfb4eca304ca9229a265630990ee10292a765d85a490a9a16753428c4fa7e2d25fd4b62c2daab8b5a7e17d55c9f93e5bd3b22c9104a92230451820c91051851ace2ad094fc90ab214648412e4aa12495510b49f64954d2941b2d584eb2a12a13a28460a7e34aa69461a529a608d95a45444e85a54d2926c841c5a557149296bf96f3655d13f0d91b3316b4a9a13f2dec696112e41d3b5e48b0c68d212a6089d04eaba16932a488a3544791572ba0bfaee58d692b2a59511890f25a54d365251771635fc3cd570bb9e6364ab812279aee55cbf96f5a54b16318931a316b4aba5242f448897116ac9514fc1576256113f16b69412ab497d09714664b12ae9490c49792faab8b496f4fd514ed090b49515acab816b5dcb7aba544a302544e8c651aae9d82a25a4a359c5a4b1afe1694ed57534fb1ccbf))))
(k 9 15 0x3e82fac3a92574a13042de4bd7903cb7eb38a0a3e1732ba909425c83cca10f32e458d2f39caf08b1572ce5c8142ce9212f2b78b7a5e282282624ae979242508494a09795a4ae97b2425cace57816159c972e431ab390725e5782bc479722849308f0a0972d39931f634eb792f2ad6333c2aeb1897957035ace41c32a3c91f156b592f2bc2c2578cf2ae47cb090915e2644b8d618f6451f4bcaeac627e2bc2de35af29d9722de47cb38fb0649591f42bc33244922a08358ca92a28c90a123ed9100ee578a31f56b304dd2ec09759cab8c18195284559166cace39b661212ae5c8265212d255ca518f1f647c970928fb59cb5892aae5bcc10b391f142558971326cac61b211e2550919d3325e422c84863ca33ed611e6b78212518c11b2b5a7e0a31b222d790a33ec2f25f4a3425574ec5a45acbca421796fc3798f084b3a5e5690ae9422d6ce8c7af290ade16b2822ba2ba3058d326132495c3534a30c1212b482656b2ba4252159caf2fc15d24a5084c9920359cebc9592d25e95e0ab58c4f87d8c137425e578bc9690fa9d81acb795e1f647d6309f96f0eebca761f95d2b4bb0b396f2ae5d8c11751b224438abc96d1e42421f4791266c8915e47d86cabad28369670af66c4b869312312695250bb3ed692b41227d82444c95e15a24521424dd04857924a578d90b795e3655d07d3122b2928a49f6609426785586c95a06b2b44f8be1560b38bed98b79574ec1f6d2b161f8a489524a609220265211ac8f976099484a08953322d292922304a50489893063b8b393f2deb48ab96f17959c574b793f62c8b0488d959cab8b795758d2516f2ae7d8e62d2284142b48994f44f42d6ce9795a490ade47c12257484b1a2ba425210c499917a305252824256959caf2fc71)))))))))
(vacT 106))
(vacT 142))))
(vacT 123))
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
(brp 135
(vacF 135)
(brp 110
(vacF 110)
(brp 125
(vacF 125)
(brp 120
(up
(br 103
(br 175
(br 97
(k 9 17 0xa95dc2d4a10a68ea2b2534a516a15953c5dd392a20cd5dd4d3147705495716a24c87063ac65e46b0ee03892622c674d48e94d27a2f29289e9352d4524a693d3ac8704948716aab8d625c4f4a88aca9a24abc8ee508928928d612652897344c10242ac90925c458ee2b229a9494904a4bba9aac949484a10498d66880c6338ac91d25c4594213917548497294212389392d4bf3541592925a97511b04d4a48c68496a1e46089e29231a2d4baa96544b391643856424aa59512725d4b917a458869820fe21d770870a13055727c4346a8c506a8e21166294213d55ca094929e3ac5dd392d41fc2fe2988b58c31492af25c92e6582e49f0a49514249a942139634544a1010c77139424a51fd670a893958c9094d05ed352924f84958d2124e4a494a17a52462cbaa6a50b660be97530a4f8ba8e54253d11d4d59955c1fc1fca69a227cc70758ac909684349422ea58cb90b50eb5449c97b0eb2f629a62d3959c2c65e50915126a8eaae5f88489a9723c85349cac616a272564a55d42eaac8634a54e4a4b329092e4782853d063a12a885c8a518a18231c52ab29c82fd2514d3140912f694a9a2b21b4baa7a508c689118e23c29a48916528b558d07)
(br 117
(k 8 12 0x2865e44bab2948674cbab2315390bd1752d45c86097555c30aacac69a86386282fca18c5295b530ab1809772d5953c2f4629594e429459cbd152284c285298aa6aea908608152ab96712ec290a2c60bf21c1ac4b8e2c28564a1196d296a1994f42d45e8bf18a9c862aa227250412e54a7ab181f4ce8c54e5795d412e5a8c10c588f55cbb97e09723cb904988b18b30a4bac662a6a848304baa9617658c196438932d5b530aa58608664d2b3a5d4b54fd5909f02fc4bb3aac9612d454a6a0428c2ac6baa5217d2f65d557584182508b797d2f65aab29e83125491e152294990a513e624c15451d)
(k 9 17 0xcf90e2824e4544c49754944f98e12159c494a1121236bb8c72ec4949c86bd8d5448d975065d1b21abaaf221a33254460a6a5d4bcab21754e4a88265590bbab28f9854d45d53d0624c75d4c09511511511a58d495632e446c908448b558c2c690817e948b95dd250294c55345ca36498929c6179494484544a7a4a50827ca7a4a484bf2eccd05fb1a2d4cb8c5ace139282545a52f20b54f56341c152c689f84ba7247cb518d17a3045249a96a5084f44d48d2644f4c12e48709a96a2920d625d3516a60821d5709a9421794e4b520432a9f9570d0b4ed989aaee58cc592e1772c643575624bf0a8a6a5d43129caf24f44f4a89851854d5632e40e25e4baa72544a49350bca725449aac6629262ea18558d35058ce516a9e8d29634d4a10cea7210e5bc4b9850a15dd3504c8fe58c0e29c96a9e97e5d8272b3838a1a47c8707f18a5c81672ee9c8892d45c90e13d043a1a21a675754e4b51c41c45d4a890e1a12ee614c195125d634d49903f9351352e46a8c121c6280ca3f97a31460b4a15118a53d755e49f17505f8b518238817a7287510a2d4871fd3d0439772c64b821cbbaae2aeb1ae69a94265a122ae15727c5c8a952c2ea4b94f2f26644a9631524b96763462c5ec9317932d570a51722a4c754458c2e42fc5c9322a551157585350c732217658557027cc72f63585ecbb25d514f423e2ae31d5952c55cb1a7a0a955d356142eaa78b1862cce92632d4b090aea5ec65a9eac8604b09321d52ec7183045cb6a25c93565355dc58c08765cbbb3e172304658bb976ab8624ceb4a62cb556462d514fd1d)))
(br 168
(k 9 15 0x16338c59cbf12e52d4f0518a12fc2fd410c6ac6a5986ca98908f25cb78ab96f2fcb3859c971a72fd4115710218ec4823d6725d9b0c08a531d4b3aca904b9951612ce58d8929a5d831259cc716c4b866d572fca91420aa6082a49731252ca526463453cbc863ac6c484b863967624a2b3616b2cea296316730a5d54f504b905ecbcaae98855ccd17b2e4619630ab9862f65c92e9e85ec5ec5e54f25d592aebaa361322ce5ecb18196ab97b2c629cbd6548516709918b3026159b15230a6bd7d55c30d7b394294548508a92f21524c8c50bf04194a629aabe86a8b18368a921c9964416f2ce584a918a75815253b4a6458b0b38972625f84c97243b36a282d65f9522e470c18ee19062fc29c508870eb2fd6f08310714e5faf6c8814e618eb2b2bd96352d3505acb3b72564c498566ca5830ca70704b38812f4628a54e459c0fe3e8c553c8328c196284bd18a75b4a1af1f4b39850bf2a4528c596730a5c8e08a795762c55d9d17b17b316abb5ebe859cbc8b3a7a2cec290e1422a45e4b918928e629d614e55d8b66c5ed4b7457542451cb18c4ace26a694b09750295af69d630cab065e4bd97551c2ea5c8d28b90a558c26452af268ace4b83445297604c56f4d5593126085ed3528a5d4b920c0368eb58da725c5645c8950a510ac48528b91fd672fc58c625570c1ac25ec5e45ed6153c64c5d4bcb5eab8284d528a14533abd835b5e52ac64b828ab192e0eb5bd970c1172638a7a8e4183aca2ac629c6bcc9aae5fafa2ae2a41570c64b88369c5bcb3b22c597b04a8a52fc508ba8a530409769cbf2f6549d60852fc518b905f9521672fcba9792841ecde9722e86245c8c1262b38758a318eb7b220b09a2ab97909731231268ace6590ecd89a8c58b935a0a5152284c31d6ceade5f431292ac20b914a63ac60c76757552d1d)
(br 154
(k 9 16 0x306a3916b094f29a0b958484a725d42ee65d595ac674c58bf0b918b0c32fd595156f16b2ea24a75862465aea848b596f1725d4604929d630c604ac97516b2ea43a125f82b2cc975152d48a10ba972868ac9811b35d5090549869292eab8c58c310e1522e4a48ba8c29751c447c284d56945c86144191f2d42fc8f9aa1ab2ea4597243ab2535450ce8a717e33a5d4c50cb93e25cbb846845a1a439721165d4c51822d47110d21cc3564a494d4e42ea6591f28a1820d2982aca3e988c30b90c4b8a29c29da55d42eab08c2975065d3123e3b97b695593051d1771770538fa17ca30bb92e29c2f8f60c0aee4c5d527261ba218617530a618cb946508ce8c30c30c118d3129c5f8d78c28d09771fc68463284614519774345bcc69893429899643a12ab86047b17b28a3182648e8c9a124c55929a4b80f6608992e46183d88329cc70a6b3e634a2aee0cb1a1053b9e6bcdfa3e3db021722845f976abac6b982eab0a9e0c35dc2e5750bf5ac2123885c8c321d73564316ac8a95bc212c282e6245852d45cab22ea08b2a58517262cd2ac2a285482a42e4836bcb998e1935d4bb854a1a1729292e172494b983164b91e8494eb1a8206847d33a28e65cd099d2857555c5bcba8b7b3a1262fd8b1852ea1822d4c2b1602f94e5ab3a0a31f4508c492214e62cc3314710c2ae65bcba830a5a942ce90eac8bbac60172c4aeec0ac6928177605635d41426182ea43963264b914e08d13229cc0b6a08d10a285313023925ed8b614634c09751f4c10cbb7a6b4c6832e439164a97530219721c285092ea58d9d2d5594754b)
(br 161
(k 9 16 0x5840b529d1d17216f02d5a7474371721724c4c729c7b0838f65d829db322d630a11321ec18e3c94636618a2e50722c5dc67cb78be58c3344729c1525246595921a11629d1f2d45d8c70b19591ec65847c8b264b921d455cc2ee10d2d44890eac9732c214e24a528339070a52ea2d49294e2ce494a698ec884749297729c2dec8ace19a2e5070950bd16a4c86689129cc75f44c453420ecfafa9484c57d2825cb5e1896cc5345ca0e5dc10c4594e0a71ecc75cd630ba8a55345ecbab362c25dcb597b2de36a495630529d6baafa908bd97904c8b5142295632ea6bd770a55341a229d632c22c25a8a514e31c5cb225d414a2e4d15e5590a553429c438c75ad7316717229c638ba821aac96a9f90e14a5d4538b908714e9faeecd8a796f18b58c56431463ad653c41c29c5a8b931c2945cb5eb1b3e2929886ccbbace17735463975564a686356f09931d635cd7d514830d3a3a05c94a0a722c9f9212d5b529a0d9ae662c8b18e5dc72a8a2ee41d75564b781ec3594e0608d52d57d2ea316bf92624a0a921c6b10617d5145151d1410cd5352529da7069cd79bb38c9319620c0ce31db30a69792825d5c11452ead692632c474928cd1eca75dc5650758d4b)
(br 98
(br 165
(k 7 13 0xa494f272272b1814eb18bb853ac630aaba621292ae5399a8d85dcbdab255c615634854d0909795dcbcb3e62cc097529ab98bc98131a5d5570cd0a722d610634beb4e5383d8931168381ac930a720cc758c2c22b26e494af284af62ae22c2ae2eaaca12bc8b7a42cba8a052b12b19791572c6a281d6dc9521723ad8958525)
(br 205
(k 8 13 0x5ed59514424b0aae2b2534a314522d072ae25c25ca695732c0f64b88b1dd7302e54529a638b796b51c83046d5933429c4ba6228a55ca4a1215729cb38ab96725c93033eb9aeaac839e5bd295cd450a2ace4b8a685bd97564a722c28ab38a294d31c8362c5145149894d2fc4b833477052a8a424352ab9674c49724c17207d564ab9674249732c36673d6109ca9a14627d45564ab85c84fcab99629d0925c7b1310a50793345ca8a2ea086949564b39611c4564b09675e545424835dc17523c6309f91e21251ace08f182b38b793f22c770a3ab2584534ac8528a35144254759c830295595d42ea22c84ab2a284854d2b20dcaeed988b0548e25e5ab19734a84a8ab38525290a49451c50929a4955725ceb)
(k 9 14 0xac82950917214a6957553d3929a34a2ce2eaac813e31d095ad4f1c4a6a8a0a794d294a297719c2b25148f31c5344949c93151419d4f29d630619455642122e42ea3894d5653928aa7834a30d7553ca684947129a5e430662c6cdc309c986d58e284a8ab38a78eb2ee0758c64ab1629e2e46bceb186bd83d8a4832d092eaa294d1e453c758d6d9aae0a94944a4ac8d51751aa84925514d997b3126e5b72ce2f659d592ae1caa2a720ac942618a91d63124e44e5292954d58c9714917b0a93acaba9a1863ac8484c4a521229a53cab986d286190905257528c2ae86949304a5625390a796342410955c4e563294971292924089c94d4c42a4d19770b39634a4bca4a1aa0a24e42a46914930aac8e284986a297e2b2262a68bc9575240d620ca698e0a331c83b5655c564ab9b32d694a8a14d292668ab95929a525310ac9792929c8565a5515090970b5a8a8391628a28a524a698e41b1629a0975150909c94527cb9060cb5b4aa294d28c1ca584b58c28ac9611c4bca12a293f20c2b258442579109695450518a713e66a9a3daee12e0528b9514970b531c5390614d27e32a12eb38cfa0ea2b664585d53929a1421722a4970548b08da22d0919a53a8a3dac604b95758d4d0bcaaea482eab78865dc584694cbb722ea5389758ca69774a45c85d5d55e5250b90a35650d18d2b25d4b08316ac957755790bc96159cacb4a58d095140a32f50721a1592c23884a5675e425d63514a48528a314e25d4d19755d3930d73)))
(k 9 14 0xbe98529614a077305851850c2982d2a8e08dafa4b8c2a96a7963564163182214b0aae8e81225a8b958c2c2be9868d858c5c96a84a7a14e2c230aacaee2b21729e8295a55056301825c92e0b54e460906bea9e1211614e45056325cc343429e30ce50a7424344539096949085385da0e0a5159434d4b222722e48fafa4b85f5070cb25daf08305097631a5c8f612e61ae6b1a8a05f9d618b58d4b14b53d2504ab2a614a78c28b533a47d4b47455c2854b12e2fc175484c697e25c25cab986a78644a5ac60b38972fd63494eb5343ad4900f69294b12e31a5f986b1808f2fd63296929d6047ac6be9851855d50950418525c5d54b47458c58d0905394f46c14e59d6342575504147425572f217d29461a42a4830d571672ae17e61a122ae5d4eb0c2b2a14e23c5f9af30abe834284aeaa0ac69e85f8484b197e14146c90986a78ba862c5092eb19d6a68714a690d075a9a2658559c2fc538c28c2a52a68dc8a0ace2e6d4ac2b18c889e98b2e6be9791c5c50b9b52186b3ac28485f8a529a29a619ca1af52423ea499155c644a0ace19562c52d4f10730c28eab9d6bc94d0eb186908d482ed9f186c89410614a71ec4bae6b1aeaa2af629e52c19d30a509794254916719911d5d4a498117d18566c4b821ca35ccbaa12aba7a1733362eea7ad611e30c47c29461a42195644a5af2ba8948a71792e461a122e69faae0c35cc5cc538c311c14e2e48b1262e65d8c36cc5dce359d4565ca9))))))
(br 99
(br 97
(k 8 13 0xa59733f44489487918714d52c61d375eca8853492a0e22452abe4d84f95f0a51825cc4b8848609634957b26a11226e4854129252c9caf23b8ac9352924e57f0aca0e3053d094a4a56490a9aaf825d070a5304a6aa24d9aa23a4342c63594a12910ea094b29a9284954d1820ea4b93611225c2c63594a1461e545189282312a68514a6ace94a4a0754345dc58c3ca9a92936bd81491f54d2a48e825c87494fd1890a914a758c4852b2a21ca6a4aa880cd534c0ac6172a88a695130525024cc120e25c4d95211e26cad5d423c4d8a908f1fc2a43f89b1aca557cd1)
(br 73
(k 9 17 0xba8928928a093d2a5751253f563159092a9a29a5e4272be979314a194a2862647e972b181123a97231424abd943295752a2a284949914524a5c84845fd751c416c9b2a2060af694860a726294a534c097532aaf84954d2824f5632ae12157cab8a08a0a7a14a5d54d58d9f28a5442a23a8c514a4b8909492825441376aca5ac6172a8a4ac4952758a89432b20fd5157709914a08f132a893d28a549d6159294545253051d143058d4b514af81e575564a51372be163514a49fa28a629d62f22c690a9a2c227a524eb0baa924749294a16311290a9a2a82245c9361727e8c503f4baaae18ab195f3ac0fd10a9495f50c2151f2945e54d1e40c3af25d5570c558caf9d624a2c658541292bb890975534550525752950967c292ba818a94aea28a57d792a2524eb179242a690207128aa18c52a2286314a890a14158ca89fa535313342242a4b39d62c204d4c1154304a92e4a6ac612929458d432a2a285d49a9792a2ab8529350a69cf1ac16cc391e1894a4154488ea23952b19d69290d14514b0fd514a894a14b2b258858d352d4eb0c4959172a1858c57d594d4b0a96544c147455cb1861c23c44899172b196a515431631729a8ca8a55453138c53458ca8a0e24a0c526eba96b09b18ab1b3e544252628fd25ca504482be8f8f2224a526ccd1772a2294344c10ac9612c660951094ab2544a526d1d1510992be545351512be41c6093626a1463a8a51454a4c5424d5)
(br 61
(k 9 17 0x15918258ca881848f1360c12a25244d8721a45492e3a850c55cac9d6475750314bea722a49758d29092a3a29ea68a68bb88e4d8a292523a2944f41e54529a21a92936bd82f2ba8bcac6a293d29a7e83265f563514608a6a4a0a52fe2e5771592c27585dcbea8a5645c93d58ca6aeaa187586548f2d6a78106a7b263ad1d5449911d047ac6928a69495d42ae23eb192525c9b05352514d515631821d6294a68b196b2dedb9472eebaa86139654272568a0952b18c11375dca69fa2de514b5847ac653c2c65ac52b5e53d1d544870a68a5973172b18a095729e848ea2c69284c48696a2f4a685c8a597a13d29a5e8ba15a27ca68f23a8a694f2c692af611e5344c45c9092f426c608ac8a2afa5250927cc5075aea53426c870792641825dd7528ad482d4a68264a6b622b54558c2d4c11630bd2427594d5d57d0eb1825352550c23c5649914e0872e42124397a2ea2ea5cd572c658b5207129658ca78872d45380aa2d8872e49f0ab9632b28497a3a82e6b197292a6a0b192e5681311d5491025694d0872e46293e23a2f258cb910a2b4608848c11e45341fcb91822b4872641632ae4b8993ac4d5312f55132c262b58eb1355dc0a8932479d62445cac61435fcb085d4a89d621d6f2ae262b5b861752a226a5454f60c515770a9514528a8b065dc5457d29a504fd26a2623220a57057d0a2afa5357f4a4548b950d6308e9821fa545315ac5dc5dc5cb665f5576bc10d2954505d5215bc0812a4a88ad23d573ac0a550d590b79d6a8a3acd8a88ab96f2a2ce828ab196129a14a3aca6aa292af29b9c614a2f24dca6aea58c295090528ea14a2e48717a535510b11721515bc50494ac6478cc8c097d30ab19511729885c84a8b114a3caf27e82956305294d4a5752a2424c505bc830a88fea590e53414e1dc1e54b16316ca54a4424bd50ccd)
(br 55
(k 9 15 0x18a0c12a28490615118a528438a53acd10ad14d2a26285357b2c69a83ac7f0839774256f57ccb09c94a3ac59cfd26a1822955138c18a3f4548a28fd0fe7194a0a506b2a52507e95f2c4528a69452a5213ac3149a85456f2c665a1228658c61c32ca8ade58c8712528a3442c6a187f0b1a8a929c65282a4a18c514a908548a518a50d253ac314a89432be2be2bea199684866e58439592ae54471853c6b2ce28a0c3a9a5dd63494e32943045295f12e1962ec2ed5f0ac95f38c658bb4a57747418a5d94706147118aa7862aee4b97629ccb4242942f45a89f2be718c514318a659d628a3149a83f90e544244e3057d610cb25d77053ac625c4f9820ad2653147428e3145d9060871fc4d4a88c50c52ce9897629e5399684851c2fe3f8c52eccb09f2be58ce33ac1b1090529d668810e5689f14d2c47f0c52ce5454732c3ac23a2956714d32ab19fa1629a858ca50a50c12651d544e312db30e30fd152071a42ba86592e1c652aee2be59c50ca8853a6a2a8a93051d1432a22f2518a19512ce21cb78bf8af96f4d4b3851497314a1aee65a121fa2a468868b161512ae3f432d7b2be2a56f23c57ca887194a0fd38cb11523e82c4cb314eb66c29e5456717638c58cb38c52a298831427c529fa0a51aca9484a89d62a212e244c526a2ce5184b89913e54429251497122628af97729e2821d4a8ac69a9968482a2d2abe0c15456104f499162c08bb58c09930475aa225214abca8a7e814a359d628ca947583)
(br 67
(br 181
(k 6 9 0x8696f14338c0d6434bf08f28c1511ac8e8afa1a5f9c65284e4a897e14f49458ca92b25c84d53d041aa27e8419528e81c4cb424c11951b52a2515430e35f4c299527a544a297e7e8264b916a0992fce34d531)
(br 193
(k 8 11 0x1412921d6a68a5aea534a098558cb093619630a2c67593126c5485286b12e0eb1823122e4a558c3ac98ade4da3aa884d8849511513049f16a2c45505dac65bc608448b917a3a936658588b915271a6a3361d64c5910d798753417e1726254b26d1d09c98726d1f58c2fc29a909456cd673f454426c6592e21238cb391d0529c632d0d5dc0b14d51d1964244d98219aa68c889a8b5212388a914d26c5242a484967544a6b560568a94755129aca93d3ad5f)
(br 205
(k 8 13 0xaf943494ba9591671431852ce534fd5d459cb7aa2a282ce57d87534a2857d950fd2be26dab5d459ca58545b30479529aaae1524d4a88b38fe0771f4544b091e6249b5bd250d58afb2aba8baa8a1955d4b7a6a8f9d61435dc57c9a9d629426a52ca1ac24f42862957755cb09592be2ce57dab27a75aea2a85655f0ac94aa19351e40408950ee1cc992b4174a93ad5109b2be2b22eab0a962862a44daa260a3a2a226c5182864d94a6683f91f059d5f1fcb79435dc15aa89351751624d447cb396aaf9d613650cc132d09)
(br 217
(k 9 16 0x514bf2d417e32d5f27c3442c65255f2a25f94a0fd59caf8a91ddc105d892aa22ce58cfd2fc294e319615f33457c57d613ac98898a9a5049b95f53d632960fd59c14a2a4fd26ab1a8a189295510cb424350ad2a229459cfd1672a4776ac38c2c69293528a548545253f4b90cb02ea9c9d6af9511fc14538ca512e06b0ee4289295a759522ea175514a695159c5347595157c38c7594d58cfd65461c9a9511fa2be3049b1672a43ac8485d91f58c2d5670fd15257c777040fd152b397e58c544b1a6e52c224848eb57c2c2534cd29e4c4a5875909262a8b0ed58a2866a9a2a261d310ba9870bf2a4a387e93547d570a913129a7eace0359fa4d44db5e0d69bac63562928f9092a2af9d6ca86ac8494721a1964baee29e58cac9822ce54429625c9b58d312e41b09885cac67e9350c12a421225c6b23e2ea534928b928a544d1057d1f2949899a4d85289f09c8b394b187296b195f2a4528d6689d607589ca123f853ca09855d51f57c1ab1fca3aee12e4c460ae658d350b38fe51d5132c29ab18a69212ae758b9029eb193929471152af81d6a099529ab1898ace57cfd0a91622e5350caaae57c2e4c29890549d63057958d5138c4b)
(k 8 12 0x1963f9630baa9e62cb196f26c2a2528c123a0a524a3057729a14a6693607f23e4b8c132c33e2fa1c6bab466146b07132ceb57c52c9b835aae14a106f589759cb197d55d93282b197729a4c42946094d14d182bba964dc4b93611d38d5f3f4106548658a31722a535041ade7e84dca894b2de7189a9963f83046b2de16a3f4528534d16247519a2ae52c12e35ac630e614609315bd5126c2ea2de304a693668825c758fe5bc6088f23e6582e4302544a553d250ac94a27a75a3a71abe1612e6549770b99962e454a6a1792de5dd573f40d5aee5454f2965bce31fc5ccbb8b7853ce35dcb9a96a185346b11e0c14245345532c2e462d4f21a14f5dd1d38c1875d4a6b56bc98b2fca191f3ad5f0cdcb)))))
(k 9 16 0x10703fb561e46088f32c294e30c10485ab57c2de51c5b0e2bd9961d657ce32640eb5e5511826ad4d0294988c126c758e355c5bcbb83349b5ed5917729a2726583ad9f2ee71abe9482e55f1c614e38c38c7f0c394aaf8e60baab2628fd1315440a538c8fb0a14aa6abea785482e42386b23eaf9573f4eb04f50726c2146292532c2b2bc9512723ace30a3aa21312f2a89961613acac95f38c9914509b3f4c48628ac93d33471abe948a395115f2ea544e35344b72c20c38c4189a8c532d7704199a2622944c430e52a9a3588338c1c462996a785e94d0ac97729a528c3a62718e60bc99611c7186b57c47d5719529a0e62ec35abe0996056161ceb0c12ee1375e5952e46a8c114b604ca8305811765e84d935264a6ab22f65fca397717653413518ac3a8e52d815843562eca69360428893acbf10710a2e49b3341361e4bb0471ab2ae218fe16ccb0758e671abe0d841c9b11e2a219a2e4608f223ccb0a89492949c9c623e51c0f23f8bc8712fa8f94732c55c7595f38c991210cd21a23d471752a271a9a25b66161494908294a68975d46095156410714a4d89905e5595ed2909b5357516f54545071816c99252b7a4a2be9089a94505b0cd316bc92115928e55da55d51f3ac3ac17d304544eb5bca3ab21361515bca39322f5610992520eb23c868bda3e2d865b764dd570c28eb1824d89e98515130ad297932d5f4259b075875a12b783150923a2122a28e9360c52ec1d6a894d1874849b33423e2d87591e6584e479151474e357c26a57c4b97b5dca88c10713ac5145453518a38c66b0220e1327591e0e20bb8a64b8fa5dac2c18718a8a623042ec3345b13118241aee1961c64c85293120e29251c71aee94896182294544c386294a1fa8399a0a52fcc39512be718e609a9960a897a2653120daf1831512f46085c9325f95f53d6b))))))
(br 95
(br 97
(k 9 15 0x13a58c5645caea3a85dcab92e4c48396a29e9289881d47f24a4b85e94e41d7b17523a25c4d822d0713d3ad6f0baa9a3ac2725a8b925c7f57c20e4c56f12e2623f8b38a116f1428394d26256812ec28ea5eaa204eae65ad312ee1950872a2564bd4c42755f292544a294228d075bc4b8544a4a6253443492aee26283b0607f2ae28c4b97a53a6a1252745285149e90e25ca91672ae5184949d2a4a497918a514fd14a14a24a4e91e1515841fc49aae1264b8a28c529ca35342c65454d0628a93ac9c9492a2ba8548b90549fa1525ed4d0bd9522e55158d250c52fa948691a71d4c888712e224a951507167051952a28a521a14662858ca2ace06d12e5498a92aee6889b85194e11e58d0701fc873ac13a3fa9a2b25244843fa9a3ac8f0a6ac683abe08f5d4564eb0a28e2988a2a0e5343ac4e8a5495510a114a2ea12928452a9a24a584eb2624784a453a9a129136b7a8a8398a13126c4994d14d284a08478a693d0b18daa294214a3ca5228a614ba8a092908f1a4a508b2ea55cb5524fd33426e479572ce08f5454521a1961512ae3f91e1529292e1452a4a49350cb25c52aee08f18aab8564c55142c6c4831454ac651529494564bb8c50b0a8a624a94354d14d0a30812b4c5149312545354c4e503706b18a0d24788919c3065bc8f0c524c7716126e59c0afab255cb18e24d4a118a4992e2be3f49a8c501e529142204c526a3f497026ca122451ade145494136509672244949760d77045a6a282b182f636a12a887e825c930a89162945aaded38292508a895a458971122d5950c51fa94a8a838252508ad514ac89c95728a564449462c65643f4bda424e87e83147ea52b1818ab19674a545051aae8989095126a12e28ca5038abe5449a93aac92619a09b18a94a4a44d83534d5)
(br 73
(k 9 15 0x4c44bab230ea4828c98aae348988afa0e1454fc9889a94541c7342415a8989891d24aa8855cb1a62474929fa23a9a9c60478a34a4a4a9a11e9f861c29460aae47855c851120a4aae609632b2ab9215349f91e0c152d1f57c1792ea4fd5713d29ab191e052aeea4a3e7e82054d08f1465289492529a6098ada84f55714d2b2628428c12b2535510c69771875e55709eb0e27a2e4a72aeb19fa9899a0b1b0a6081caab94a14a26d0751413530557474584b19772ce16330483866a9a4755f1fa5346294a1b8a494d2c64745051305198a4d50961c1755249c94aa49391464d47288991d4f4c1121062a9289a9aab857d5711d3f53f6d4146ba8b19135342aea88c54fc2d63154541c810319293147e89e8238a15447e8a89594d51d05289908ea880e2a294a57cc526a8492e21227a8e852825c4e8528d638a12a885298a569aa1363f426d45187060abe5455747430444ca2aae2aeac813a17260aae4849b57c4745355715728ab59fa19a294c504da8a4746b6d433414511d7921a315131514748103898a2be3f4b905eca2aa22f27e8b243462a262a23f51d25c26c494fd04da1aac862855c51a9a86a261575451d624d1)
(br 49
(br 106
(k 8 13 0x1462ecc52a201e46b28c29a7e8c52ed211392fa314a09592be8fa9e14229430e908a0ac6514fd2a26689f85653f30a9e82159327ea886149faf2095265513f42b255c519829aa3a0a0b0aba93f15718332ab38518990d994aa2b0a31a0992ecb7a8a8385e5454fd5114909f14617652a8a628ba8bd94541c564a48a32ae41c4bb0a9aa1204396a459570a33142c6c196f16329a55d733f5131592ae58c61cb18972aea68b78a2ac68385cd830fd1095444749761d4928a5644e89709761425d4d4dc24a2f654585294a6aae14123eb18515955bd0712c28a336bd95126aab9460b7a2613530aaba3a6094d163151515074f49b)
(br 104
(k 8 12 0xab892885149654eb075a4a4d85d94d20e085272ca82a48f0a927a42aea75abe13a29c2a48e9451723588f88f88557c2156725c5d49291323a2e5893f423aab889a0e15744ca2a9a12a5140abb225848f0b0b12b3952929d6a885c89e90a04db268ea4a17d4e49291341c1d4a8858cabaea2b25e54544d4d04ab2aac9512722e42b21a90a11e47c955d45497d58cba96708face58cba9fa5454516314d29e29e55d6123c544a28172c4aa2b0ace929d64c84e57502157518a89a9a2725042154d1291216542724a8c528c5caea4f4eb2f418aa58850c52a2151214a591f53c899460b1b0e2925456f2ae4786b14d14d57c850544871ad4b04b96704ba725055f09c91e28cc55d51f3ac2ea5153915128a928991252a24282a24e86755ca310d24a60825c519571ac25c9bb0629d4d26ca5)
(k 9 17 0xb095708f53d251870fd02b5b32d643abeab85848716b4c55144c2c2a583b8928ad21c4d4995451d1872de11f3ac1d68f8a76cd5705156320430ab196f4c50714d1633ac3ac9894d55c5382857524a83b1215a2d49e8c093d2b2898759070ab94259d3d42461caba3a05d9d6535571752de4950726c39421c89a7e16a2727594f29ab3875810a50aea2644ea1213d5bd1341c7f57c6148e92505da0e5c8ab8a72b44c4a282153123a494c113128a5c85c94505e54542481084a6272898a925690e02ce61589494a29723688108394d262438849d65693227a1ca2aec2a620a14c442975424bd5440875bd310b79d62a253460c58ca5a625a88f9d643858cb59514c4a694ec3808735eb994223a4250d3040ea28d1f3ac47c4c8c129ac095919b09d212d9b1a0992e5a15cc302cdade3125342ed7358c2de84858c992e4538e58544b96bc2f45a84e8b526442b2a43ad698aae03f8812e6849452845acac9734c5074d4cb0b106908391658a126284c4a329a2de838a7023d4d292ab89face29a5250757c28c5157b29a11e26c518e61061575248491e21251a9e628504a6af214d55cb595f282a48a4945085146b985254529a98a527e88494904799542481079212564a6a62a88658a593f1135bcb99822be5844c5510369822a2534a79fa53b0e1761d6b791f14927a53447d7b0a3182628a28a68be94d1dc9ea927eb6a0c110a47c9b18ab984f4a28c54a4a6a62ab8af8b094d262545872e61fa9fa0e4f89f9510948b93f4a714d12109b4f55f1fa212a8aae2de3f427a94abe8397a14a25423c2c93628252458d4d2042129f85347f17647d5720eb98ab828525212409315445e4a491f0b51812fa5e5a51812f2a286ad792922e5854c4fd21ccd)))
(br 67
(br 154
(k 8 14 0x11d15f1095bc57d570bb2de177182ab9424c57316f2ae25d631752ee52cb98848eb0c08c6a1ab9a6230e172bba3eab88fac6d9825c47d61262ab94b18225c758c2a3eab850a96ba855d8d06a58155d1f5dc0a13945390d605730b50b9212524b0aee24a4c48f9d6b7b3612e5bcb185bc771ca2e46d16f17758c9896a163704544b7b2a4f4eb0bbb2a3945ca8ac182847f1092ee2e4c110928a8383026453d55ca28284e527a388284e527a2382e472aae514b78fe2de2dedb9870bd16a13a2d49910aabb2a98ad66585acab86091e8481dca895927a60977474d5)
(k 9 18 0x9488e9210b084954119d535636ac2de9294d292ca9d6688528d89212aeba847b2a2c29281fcc3a9655c52cb98b78b955d9b0b1a4a2d44b0970da2c2524b516329675b066593629a24a4f4850929495bd0712529a5249e8b78bb55cc116324205ca0e3ad412924f56f0bb96a1094f4eb242c386151f176ab99611f66c4f4eb242688564a698555cb19aa0ba0e626c8503354d55c2e54b09face53d3f29a524a7aee5bc9fa0e5dc4fcbbaaed185a8849133957303954d55db312c2129c93f083aea23ab38b227e2b23ac89a9a5244fcaba7a508504c2aea8fb3609eade839575accb0eb09b2142ea2149b12517227e534a49396547293a6581557527a0b95d49e92a0d652925264d11fc42460466a9a24a0cb19a84aeaa094902ed212942129c832c66a12a094d068ab253d215d49284fc75ab28eb562261392d4aba127282f4608a112e0d16955944c6686a575060b0a2ceccab25851d09b07598561c524ac94259ccb4253d1c44f45350d24a14d13d26d5729e14a9085d41ac4b27ad389eb22759a254abe24a1aa1873346a8da4d8a90b396b16741c989963f8658d10cb4c426225ccb2ea355090b929e92813660b261769f931475571250c0a4a548ac94926266817aba8ad1d49299627a14a8e85bc60cc4ac65848f02a58958567494d13ac2ec689310e5284334688e5262528848470811326595a13112eab963098adecd83ac5e4d158cb7b064d85f55710959c262ab81724b84c95a4c4cb59d9b13f0cb41c32d315ac7f152a2aa21396549e85352122653c5caea2a24f45c94f494172ba875b2a8e84b82e465264428ab9772a5451491290d5abe55cb5a923029e8b1a8ada85a9a51723025e54527a0d094d6ad792922e5854c4cd1292924f4a68a48aa2849888e8a894f494c138c5148e89091d29a09b132baa7a1adcb12113d3345051323ada8528ab95f47497354fd))
(k 9 13 0x4941592a23b94a8e824aaf98926c53450a6a0eb4d44d44d4eb2c698a8a4c50726cb502aa120da4d9822b4991131d6508fe23c28c4c5091d6a884c4b526c0b79634c58111e84a6a5e99627e41c98827e398a32f5093141572a25189d3ac29a3049b05d83faa2514351460a341ca2b0620e4dc548967593208941c1523044b20c1fc15c3595214f59cab98a518132bb8c112c51451b064d94a6882cebba7229a57d210a8b32928628fd0839024da8a0ab936544c127e2a252a3a2ae17622c5349b57c524515793f4514c544c2642955f0a326c524a298a18341cbba6a849aa1316148e83ad6f2b45e85bc4590a0973ad7557c3045d89e94e10957d0726c5bc29a6093616f61c7723e4c4c117a758988ab8971168f89b2e53502baae5bd3d2142de948962c2c188396f2424dc47ca68bb55d5f07594d55c5348114d4c5510a28ea2925654d14d175182bd84854d57d29314544a094d175524504a6af229a5e4a289e97d242af94d0fc94a92da89493d29a4d8bb55c60c949575ad3116f03c8851824daaeb99fa66855c4797908f1545ac2d639aae989fa4d4549c6129474564a895f0a29fa315292942eaaf8565293149aa122ae1122a8a69575cccd1832de57c2249e94d55c0c166d6f29a2ec38eb78358fd28a33b069b8a594541c9b3549f)))))
(br 83
(br 113
(k 8 12 0x27e544898226c29452147282649110ea188ea6a988928584a1963494ac97208561414d295853f486a622c6544b0b0e2b25854b50c7e8cd8b182658d16aaca969aa3a29a5249e8ab8a6975635510534a50c394ac2a622ea2d53d3f5133042c2928a28515510b95e4590a8a9a4fc60ace29a504a2a1a898a19510b94fd1d05359f28aa194a6883d8a6aae4749287f31a514514a6a621291251792c25249305aa623188ec385859b1592c2498b78c118d4b50c26252c4c48717a5c8514b132a2a25caf253455cb594d242a48234caaee1261ed630bab0e20ca4ad617521ca297759d293f4cd)
(br 101
(br 165
(k 7 11 0x524cd26a28692afa5d48e8bda4a2c65eca118aaca6a23a4d492aee1292924d95121221c6194243535614c118309b10ea28b194505cca118aaca6a84a0e4a54514558cac84ca8aab872ab2bd85a8c516351543312544186b79730f21a7565ad1512c6c0a6a98892975033a625592d51d24aa19514fc5d4b1957062ac6544146394c526a5455930c3149a8e52c60e530a634c526aac9514c455c18a9095156450d293354d)
(br 185
(k 8 12 0x1944286154d4c441c27a514a4a261ca61a621850cd30e4954d5e40f64294516330e51429ac294555c754c49b5ec4fc16266a9a1ca98834e98a8a5d428a9f9314742ee565452ea848534bba8a9290e16330458ca296f4c44854d0b0aee9f8f6a18494849134fc18c2126189f4a531026c631861ed2124a0c339451a26a68514102a2a0e61827c524ac91aa2a26198b191321228e5244e5392ee614baa525854524a24249455d13534c325cc50988b104f53155cc1474604a298506159d182508c503053d6053155c2de5ed070c53055942535)
(k 9 14 0x10713129a2268393f0a68c130cd997d55c4fd6754455c29aab8f641cc51612de59c9fa8625260c28c9a97a2a24d4544d130c2ae59c59cc50cc4d846863d3159d632126295160c17b55c60d6344c1453149b2123c8f60d11822857b04e8c11d4728a154409e24a3c8ea2f459c7298509ea2ac655d291292ae1640dee198f1e54d314c35f40a891a1989b6cc2c65dc8d136c18034aaea88fe26d130f23d83449b26a4a44d4bd30d9125c29a5455715751c9f84c5572de4d84c4b7aa241c9fa260be1315bc9b15111a8993e11a19a2f89e91d286544732263d843498aae33e2ce584baa7ea18ab8a2a9a079132a2a7e042acec28e52de5153154418253471cb78509a95dd3155d3521c44c9715112e16f2ce439510c12a24da621435dcab8caaaebb9432a22f84c5572de4d96705dd574d4a19672a243a1228e54427ea38a19355dd590a890eb384d85dcc14d49f898aa2aba3a1772ce5357b059d4527eac98a09898525d672de2de9faa2898decd81223953958c23ab58899572c2424634fc16b10c5f11613560c44d6b21c4744f4525834246308ea6a6198213517c55c9b0545355ac2a29a96760c870a496a29a628a69ca2c69a8c6051a9a628534c511a72827ab1951424a494d4d4c34c42ae2445f13129a3154f08d14618216a9f93129aa18424c129a2ae5bd314d4870a894f26a2a243a622625449fa3a1571cc5449a90e53d090615575451318c26241d5129a2626285453120e2a2584c129a9a98619841c60ac617550420ea8a7a8984f455d353042c25456f41c9fa121430b0aae9a9824fca8a3a27e0a6aa2b385a8bd946bcaae5bc4f4c494129a0e6396534bb6cc14d3149130c4f4212a89cac1ac6988de1ca3144d44689b1753147501e481314a893553417cbd07907309a9212645e94d6cc3309921218a26d1304693d58d3160c3142844c4c51d428462a9a18a26cbd30c6f25d87)))
(k 9 14 0x6148394d54415729a58d29294fd1492ea534c50535510c1112ba8ea121534c511c2623d88387b23441c3d949314534a08a6a522ae4845d54d524fd5cc6149285097903ab0a5142a2a6a4a5184d982bd8a094529a1452eab194d4a4295493f4252a29592921594854d1590f252484a6262a960c11dc3d87f14523411e5294d0a4a8a83aa2185292a68a694541cc54dc5640f630452939292294ac92e62aea07928d450bda8255ca59454942b4a287b18228a43a1abb8629251fa24a514294a283c86f2c24798a13a25ca29fa1a951145061c3c9223684b94b2e63d98a3125452528c58ca89254f54d02fe62a9ab19510b984baa2505634941fa12958cacaf65458b2f20b19615cc9baf64e4c55150734426a548b09490ea4a45243029289707b5ed452a49a892811c288e263ca3315770b0a4a5149494914529221a59c971292926095230e59c25d0924aa88949510712c2a298ac2815117c4489762c12e305290916256716731258d0d2a4129244a310230e4dc8f0b39222b2244a31290f24792e0ab926a58ba9614dcb988997325c7b31458d355345642b54519a059d292921e5872e6a684e573514c505cb2230e8494b5442f5354c4e5)))
(br 131
(br 101
(k 9 14 0x62862a26a3858cb3a8a8f826d632122a2758af8a693d58ca8a26c1844d611735640ba5e85d85d08f95a2e479235631ec2be59c142afaa229a2bea08928d15456360c0b398a94a8aa398617319728e52d9f14725c9fab20c4b024d8a293929a629355842b25c9091d608d67c758c54fc2ea5e5090cf93f12e2ed750972ee9a9d69cabe14b28eb08c3ad622613618a89af60ea4d4eb57d5127c14b58cacaea4942122124b96a284a68ac97505da12b3a7a1634f49c91a1411d6564a14f4a4ade25c4944947d16a5d91f26d5f16f2960ae08d3064c4b392e5acbb6341d425cb794b494eb1b304b976b182edaf5acb7a8aa8817a2c50967429631a2a2ca8915bd09284544a59772e6988a296b47d3521c29aa584254b28a0bd5d5592ce5357b2d61615d44e55902c2c2af2ca929296a28ac93f27252d4d314514b094d2962de18ab9828ca118aa5ab29a82b42b57d2b25d4871752b2d29429e94110952c0a14f4baab22ea4f5130b3a7a75a7e15932a758b393518a33e27c628bd5d4bca129cabe13e04b21c3196f0835ac30a2050957cad04c90625c15a3acbdb665ad5f2ec2745684e93205b296274991ec296bd8bcabe5ac9f16b145386634972de52c4955f21cb95447f)
(k 8 15 0x544b1a6e18c4f89b90e0a2926bb8265255842c69296123c494a282655118a57d6125c0a195f5dd295d4a28b094529a2c25bd5149487344102ba9510848da2048f15129a13d58ca495157c2b2b194529a545371451fa438ba86347e8eb57cc3aa24f9422de13d2d411e2d53d58c6355157c15923d6329a544a2a6e4d83f42a451aa2a2811ac495f1725342345caa2b1945494146ac9632a21cf59cb18644caacea896151414a5445c94158c2e494a8a9292e1392f6628758a35d4a285c8af85caa21faa0ac61615ec94a8a9291e6880d10a118a6443566548f5ed854a54d15f16a175284fd4f42b25e55f505632a21fa314528b559cb197f2de4584d591244654a68bb97b27c43a6e0ac9422245693eb9858c9b2ce18a23c4d94a2d44a4a125d45354c3))
(k 8 11 0x26a0feac96b05c8ea3349495f17509b4749a8b93045153117b2ea57c13a5c8a3162305353ad5706090a2ea0b655cc10a09395d4eb57c5dcb78c130e2be162234519d6172988584af91a28cc155d3521c2aec28564ab97aba85e87b11d0b195a2e5452357b06557705aa125a89f17a2e4eb5d539292af856452509172ba859cb1b062ae59cbe9634a5453142c616153c57cb1ab25ca72177584b1a8a08d2d45e8a30bd0bd66c9f05c9632645e8f60eb1822e5750c8972bb82c2bb9723058121d574d497)))))))
(vacT 120)))))
(vacT 118)))))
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
(brp 135
(vacF 135)
(brp 110
(vacF 110)
(brp 125
(up
(br 103
(br 102
(br 84
(k 8 12 0x284628544ccada5dc10e5f95118ab0a22175514664c69852da147594a78b28c55b55144418aa894547410eb09511452841ec5ba82929720ab8a710e46a4a2ca51ca7866541292a5865d2512a53d51444e30ab8b5aee17755c8729c05aadab58f6598126ab94e2ccb714527e28a53ca583da7e43821cb30f6a382343dade0f69f94e218b6830ca7af6a081a45baa28e8605572a25845856d4f42ca5b54b05b8c6a8a421651c45f4a89790930faa0aea13f50561514670770ce15f0a728a2d58b55c5b4b2a8e2f82356516a16a584b2a8a439168d8a898b11b0f2a28a88eb57cb78a729e18b14327e43aca2d657c9f90eb297b16f10275aa22eaa7b2e5ed3d29e514a88a2ad60ccad6a78e597b3ac3bc6851b0b372d8b594514a88b0949224bd85854527a524b566c236c599f13d292b68eb57c544458a78c167c19930ab2aa22f69e94546d7d55c5d4a08a78a0ac2a291114529e5251f19f10e53d1d51c8f)
(br 164
(k 7 11 0x55c55c8d1662dd990ef16ebaa8a199302bb81e41e4be94acc8bd95f23d5706a8f20795ccbdb32a2855c5157b28551474182ab93f0b7142315750a51662d4b28815dd5f17b2dd991475451105b4a114e428a516e2961022255716e45850aa2052aae29c8f30521)
(br 172
(k 9 17 0x6a8a710a0a117229c59af60a51668e8aba4aaf91a2a228ea2855cbb94e11a5dcb346cb7010e6a912304a517228a10e8d94e05448730c459aa2e41ed1b284ef06aa821aa66451d752be2ea0e26aa962ea2e46aaa28e82a2488d21c635438c244d51c4791511772cc52cbb90e5ca2253418b29abb9262cc5eca79510b74f4a692216e315a52a25ec17b18cc530ca70ef18abb857ca8b3a46aae15f2f65d45ba3a4f4b546c2ea6654b2a29292a24a6345d4f105bd951a55e4beaa2635e90c51a5062a363054b2624fca6b1a29a3157506955746c92aa2c285ec55cbd98217329d614f40c5aae9e96e57c1222f6c290a254b2aa2889750544ba96e2cc9507797b55cba94b2a2538ba8598ba97d23c2ccd555ca594a8e8b98a129654525664590baaee51c1aabaaae4fc57c778baa824f4a6a3618a11e778af846ca8abe46830557175514a891b3bc514c572c4f452c3c94a2e411b18230d5719c30d472843044385f0c514b544c329c63614093314bdb160c5a965bd4530c30c5c8a893f1735148765c10a47d4559c1aaa281aa778ba98aa2b96bbb8228a28e05d9de16662aee2ee5ed475151b0b2aa288846c60a96172515430b09a5514ef0a712a675514746042e5511752a2a2a4ad68da0beaa2478545752e48f82eaa0aee16529eabaa203d90ebb9573bc14eab85a90e29a31aa0aee5ba362a29297a16e3042cc0c65f4911825384a85398a514a146c05b5a530a8da9a494a105a91611ea882dc62a9a8d9220c524a508458be91e529822c814b2cc9158418b46ca1052b6a614f15340ca284a70a738c2848f3046908d94228a5a8a6abe236a584954515f16e458c10ef14d2c2af8b746da522521)
(k 8 13 0x2c25048f1aa3041a52e6a297555ca08538b559428a484a7584ef0584c0a7a595572822c20a75848708d2cc695212caa296e17752cab8baa824749eabe29617b29d4105ecab92562ca75445f42f650ca71652f653d5147498811ab2a969280b7b1ac594eb2925505bb1451452825d455d5128416124a468ba9de3d94e08b55c15155ca0aca4a96e4382da5455728e0a1164871fc23622c5f092ada2caa890e4683f88b151262be8a297b2a2a096e5997214b284ef0813145ba8a28a8f829e5097d544b2a222c20b7614cca8a29ea896547418a2dd452da544b2a4a18b1d6bd85d4a88ce46c3fa9ea082cabb85ed1b2a2a796d5045b4b2a620955451d05bb0a0da0a72eeab9516145b4629028d855ca69de8fa8a3c8a685b5411414948eaea2da55c7586191b23abd8aba9ea8853829d4b594494be9855452112518a21417728423c4294e77821445a36628b7614236bb96720446ca88b7485451a579))))
(br 117
(br 144
(k 8 11 0x624b69835d4a582f454a9650c0c5152b29515145454b25d970a4b6e0aa9488f30445975165695970b2a89611310a895256a8ab78af85bd512becb9612f6a196e2ca5bc5955f0a50bb0a29321e4ad2345bb3216d0ee2dca50b731416eb79c660816e94abe1e238d4f09f176a1aeabb82b5610a90a9264f10c494214f624a90a890e50c544a696e569c612e102548c316e14a284548a897525c116d5854aa2d298a0f25d45e4bb04cb324b8439522f266454951204ad51567)
(k 9 15 0x8d0c49524d57517518d524c1060af62d4ba8a9062d752fd353c407927c498baa525a8be9471c655cc102fd5930a608a92ea78a960993042a46089705d0be91a0a92b4c15955723c19723ca9142304f154426a2a4b50a92dc628265b92f20d15e45494959418a4cab20b7152b396f0b751c8b6ac26a5a82fd652b4aca6a59c5b8f207923ca966450c5857b26a135645795d43325682ca2355723ca95454505e557252c88a12c217752cb3a82021ca9625612960548b95d53555cf10585a55dcb286296d0a92da3ba961523155716e608428a59572c219159ca59575e425c8b0ad056ace55da518b5053f2a5450c4ade2fe12ea58625912cab7b2e14134a3c5bd0549023c59159c179152ca95964418b6eca9595575452508f1722522dc5c828eb698952c5c88f2522960bea7a5855723c52d29694a95d409f5dd8d0479291dca905d53d292718b92dcc10929c62b45c82ae47ade5840bf5bcab8795944a9c609716e2d97254831abeaae0abafa152265a5594e31472ca5f4548b72e4c1544181695672f60c496eaf9675d40605b757cab9c60a95f45a972c685ca96b28569750b914163438d4b294322548ad0a93049490ab6a728885a8215291e2ba8c104791613523d7508f3042ea2a51d1754d4f155c1752daa594f65c0c5294f10a918a5cace1652da2a4c12fa08f2b45482f646aca4d4bc972ccaae9c82d4628b955c2a5670c50c559c1a53145cace45b562da15a34450b4a0c9aca584ab95a2e5351470428ad5b4b382b44caca66cbbaae3c952cc855c8f15a16525cab85c8ad51d790b5152534c51914d5755151f))
(br 97
(k 9 14 0x4d411eaf93524acc8af8ab8a73151b028e5f5592ae8d98a23a4953505346aaf6585470bc9752fac597b55cb3aa24b81729aaae1422b42ae9a9672ee3ca8a2da26a26a4b95f65cb38b6aae9c85e8a513929a514ba8252bb8ee23c438f256a4218d26a4b95f2d65bc24256ace062c975e44397205c90e4887927256aaea897628a18952c1a54514b2aeb6aea0b3b225bd452daa88b6821cb9252ba86145f56d2e4b0aa28884754502c259c872343ca8acc8a2859d452843c8c8a42145284a3a1a2f25caea0c56f414e1fcbf0f22ce2343c90e5caa2568c485d54b5849e8bd84697d6f5510c2ac24e4a88b08bbaf625c31665d5155c25cb0977485751510972ee90acaa78315bd2722945446f56518a295210ab9511e455c62942baada157284284bc82aedc979285911741423142f8895d42ea5dd212b4d0ada5d4b5965282544711e462cb5829c56b160ad64469cbb99f505755b45dc55cb2a3e1a75b418d5752d9721d4546ca904793555c948b29792b259cc29652da5dcd52ce2b51f51421d391792da23d211291724e415243895112272868b92b41422e48711225cd50711122ae25ca123c23c28ebc8ac90e4847506a88f1dc6043190e5086aace3caea14b29eb695f03143752ca782da1ba96514875dc3145489893d754564a2afa2ca4f4a28be88f1722856d2be43aae27a23e5dc5dd6d5d4584ac8a10fe152bea8aa382eeac9450a29295b4a92842ea4e49511ebe92e8d96a09290d284434ad11e06b2844493e3389090d06a92524c479423b89c9650a5b1a4e56d16524a1b44e4a4b1a2d471023d7b51c4b95712913e25d4b0ab95a9cb4a2b2524ab84a4ad124478974848d0a7092892ab24c48f172ab93905855723d213bc2c24f4a48a496553c6d0b0a3a24a4e4b913d46d5714b16521aa7949484a90a68abaea3a8b695923a6a84746d03294e17a568a955d6505c92255d25029d6d59424aab89723d21544c1)
(br 92
(br 67
(k 8 13 0x9a8c88b696b65cb3b1a2360d54d4795142da489352c29c82b46aa8a063102565351592ce595ab4e450c77aea14b272514d513527208d4d545077935564a29435d49922c4a42eaa795f2c252d390dc929234408ef5151b03faea2da9c9310ef5153f2d415725d5128623c55ca789c92509524aa88459512ea9a84593f2a2a19323f85452515124a4e412ec688b4d42a245a8a4c84d4b09764791a788ba8aba6a13532a3c91b4e455c9a98d5442b45b9771754d42ae51c59aea1751ec790a3aae45a3e056a7e55d7716d52cb0951494322b296105697559451c972ae5cd6547c5954b65c52c594b094b62c4a5751b105d5d44fd616856d2a28da8a09a99b55ca18b08b3252a5aea2ce59450c5aac20f694a8a0c5afa60d652ce2ae514c6a9e15a66cb3b263065f4cd9676f551474a9)
(k 9 14 0x55d8b5b4b2a7254416d65c13524d8b55d4b17551c5942aebeb16a8a3a14767c0feb385f5392dc2fa499cb55d8b02ea3d9de609351e2bbab22ce54407f26ab59761ec2725485498249aae2a25ed471752a21395d4a88aa1752ee779821421aca8a364ba9e0b2a9650d8d03698d62d511571653042ee4b96a9882b85449caf61511824d4930f6ab81824987b55d8d19c16d4e599161272608594930c68d82faabaca5b49aaa24ba9e14e2dc2ca5f5e32d6ab8608f15dc2ae78829d4b60455cb3a7216e55ca39675445f15716d1574d5390b29612daab8b6a72608548b546c2b2bd9655454f16dbb17715106714216527246819ca11745f514a913f08b27e5dd5714e5a9662d62a2b38ba96514b2d4296584a907f2d54551c2964d44d48f1ec50c5493508f1aaa291614555cb0852cc526aac92e0aba8a5493529d9f1730b2ae62da564a88f24988352d9704fc93116cb85f29c1652de585452a4b7052d6d2ca9891d05a8f10f2e28b594e1e346c8f9516454555d8b09293126ac08629e20b70b72ced58f224a50cb68ef4fc15a584a946d455dc4e447d4502b4a951460aee0c5056a8a5448e9524982043c9524785457d2ed570265670be8feab9761570f6ba96a2b86dd45145302cf97b51c46c514ba9352842a56718d26aa884e4c12a2be8a29751674e47883268d9511eca9504304be95152c9753d79))
(br 142
(br 67
(k 8 13 0x2ce4b957354910488318f25680f25baee544d15145dc2a24c8ca2545dcb08852b5210625352843c8695672ca1975cc2dc68b4abc96151434aa2a421792fab296114729e284346ab9451e5750a795f65ca381cb2358b594a7aaea891e14948465d454a452c14eaba7a53ca58f227a50aea17d6f5510b9b2e3165cc778e58dc8d22ae52cbbb42cbaca584a8a8a8d952099544264a90ab8a2aee4c9a22ae2ce55d510abab29a8a89451772a2ab94b2a4bf3c40ad4d5572422862e65dcbc99755c3324c943594354ccab2a28948b39651452aeccb26145296548b38a292929c796f48b1772ce21a5b447a9e1aa4a54b0ac9652ee5b8cfa862b2778b09594d5450b6952152538af8b75dd575d42da5854b15f16e1295dd6d5d42e62eeab9612dd4546cb5)
(k 9 14 0x15a3c8a1514284a594f2fa129284b313525253da509f08f1b55117d0f20bb2fa2f94f744664594b7aa24a5a5166a29520711322a414ea58a7967152a88b6c681c44b17553d7b0d52ca53c49462b021aa23d8d151342baaae0a92525658d14b5ec2a2548a89320b762c2dcd1142acaaed29820e22a42c212ebb932688a10a8a4a15269575304f10b30c125c2ae5a91b1e22c24a4c8a8aa38544a296e19912ea295159cab82ed592c254422c4994e2a2514b702a59b22c224bc8a724d570dd8b0a88b72ae5d8544a2a36142478f12a416e428d5157494c10ac95f2dcb394b14551c29cbc81e4a71825e58b55cb517c5142964d42d5451e5990494718d55654b2ae60812131459ab2a583225ecb75854546d770315593042aeb085a85a98aaca4217946c2d454b32a2834aab86244aace5f4972ec54aa2a79222be1451fd7314e59ca580b7215455e54706059b1495f41262da5d59b23c78b12ab8a196d2d4598c551c5386292eac89eabecf82ae25c8f4842d4549650c529c1aa3c493166aba9617d5d53d1572de5e43bc62ab20992d423ca95954562c5d4b782cd5951cab8b2816629c7111a25cb506a92638cc15654b038d8d2ae60860a42a481062ec548f2cc816e5a8ad15290aea0beaf2ab85aab28da8abb838caba92264548bd9573c42ee55cb51e2ba85dc5b4b2a9657c5da362b278a420c5054aeeb286297b55d7917d5254553ca5))
(k 9 15 0x2a255c1452a23c9212b4bb04d55716d4e4a583022653555cb6a8acc85cc5cd4555c2ae56479252b696522c2ae86a7e0aba8a5b89c959043579514564a5a723cada8d96a13528411ea889526a16d0f29085f51b2dea895a5d85f414e8db129c8614205955149a89c9895b55706654555cbea9e090ada2dd8b1323c49aab25a80bd62d59252b68a8831a4858b56494ada16ea6b0a60922093116628478355492522ce55d395b456442975484ac91223ea49de2644842423b8a710e4196d50c0c65dd1b07f12e418ac83caf221c4c9165b96a16e16e2f82056d2864383bca1af21de2dd591431de2dd29292bb850c990b39575b45ba725258d2ec12e5b824c855dc175332c8aae0b355c4b82cc8b15723c4b96ec584fcba96627c1323b92625d7712c0bb97e2ea204b32144c8ee1662fc670e317610a3f88f2dc5f0a090a5ac10a2650d0b346d6504ca3608f204ba9a15b4332c888d65d570b31c6b390e548a69392ca52c5dca591f51421a9c94524228a1652da90aee16a2a54b1e5990a922216a2a40a92ec9910a78a42ba85a8a90909392d49314d2722f24e4af95a31a0973bc46aee509768d85ed4d0f10bb17d21a5349355c3145492e9c8bd857c775b4b28b2a1a90982a78a28a79432ae5bca28a694f2ae8da42132524868cc929292a282248516e264296c48891328d85e4851323ca420a710d23638c8509f90247ada26422c8d96e9c96a2867882da1a4a6af24a44c94960455cbe9650ab8aba1ac596e9c846c949de50c55c435392dd8d0a714f23c50d0d484c14c4a5))))))
(br 102
(br 95
(br 144
(k 8 12 0x564748595673ac524a28b297d544b31591591595b54f07494abeb6a16f18cc15b585524116cc89d51429eb29452c25640a5525991652cc52a9253d875b48769c594594b0a965642ca75959262a897a30e5642eed587785f4675ed9951455cbb85ec52aaebe8b0ae61615b5875245bcb38c316f2ce75aa2ca8b0822460b0eb28b09770855654b09d0c2b3218b614c155cb089d2de13a618f16145f4439d6c387897d0f119c608b693abba920b72ce75aa2af8508c69e21575ecca8c397b6157d1672ae16e6085f45f57b55cb3aa2ac857ca894258428452b4a2ee5157d3a54d)
(k 9 17 0x16d0a6adac3834ea4ada594a6aae9881125d5573f43ac989732eeb685bce7ace03b986b3b6ec18338630bc95930a5293113124c2d44d8548ee274539863a830d570b9aea4c430cb99316656d21da70810bbb4a274c30b33265dd736542b2d2830a50af27e96d535451592c20d53f4ca862cbeb0e3045dc60b4e2ee5aabea48584c295957c77a7a1651aa315492c256418b61424d7756421c5f55705989d10249aeea4abea58619731de2b229cbb859cfd2e643b4e34a1521fa438812cc30c409d6ca8bb8664fd59d835142dcb382a48716e10e4096705495f5bc594b3b06619d6304172b2a62a8a3a0ba9262941a1664c6adaca831ac397d5b487018c499825f45a8e5b0ec68c297d34e5ed9957d4902a587182c0832a57ca5182e38d28b316530498b160d2b3621ce30ca96e30d6f2fa75b321c61d6a4aea9e8ab821d831262741995d54107e97521c664d589357d49295770ac97730262d5f1875b4e318760c871830fe619d60a7126a49821995b53152c30c55c5b8594b390e4082a56507f10e4a986758d2982a88295752ca20414aafab24c42049892612a29c4e8a91025cc9890e9fa2214e59c2da5358715955c7314b30e16f614a6aae4d85ecb6aae59c30ec191a2f459c66cbdaae409d615952c9f94d28a187614ac93f29a2f5771572a258455d453bc28c28d7717759c332bbaae4092609b4f43ac77aa22e6a296e2be0bcb06a282a2afaae59b0a051b06b395129655ceb0af9652b2a58cc8ccaf2a2aee15151428a3c8abaa2bc86a8d2a8aaca9a6183f4c39663ac16d16d60ceb61c172af96d1d61727eaee5654b0afaee3f4584eb4fc584093534b08bb5dcacabe3f41aaac8a9172152b0ada1611d6e58d1986a8aae0ab9fa2a5770acaee2ee2a2a697355dd30bbace2cec09612b244830d671de5cc13f20579152b695969d4521d25))
(br 119
(k 8 13 0xa6a364fc26c08d26c670bec5aae0bd2e62e49b29c2625351b0b28a116ac58528b911a33b1664c9b14d53d570af94a4fc484326bc98346d4d5dc57c5e8bba9a9b9262b21252924daae2b29085ec5aab255cb28c9b06a28908afab2608a09490c597d55cc692156426c1d252aca1a5564895154d0a2a8e2ca2f4544a298762c2a2c390eb58c5862cbca365154d55d310a4a3a5349282d4ab94d18329abd8f22f64ea8a16561c2f6be93a908a68bd94d504664dc9652b255ca6a8a8daee5b82753103cab22eaab8448875dc55d3105dd595d44ea9aa28564c0a9a0a756426ec18a75dd4b15954460c1592d643912bb85ed5113aa6a8a92857d5705957d545314745347485ec4eafa13a534a8a8a2be9b94213a0439124eaee13a594aca6211e2ca9b982468b5484c3)
(br 91
(k 9 15 0x1312c24dc34ab0851c8f2a4748bd862cd0b2a2f66855f6642f460b02ac9314f45dcb685f4224d526ebdb2a3022d59931a605771d616ae5814a2d48f13a8e9860c2a3a4e9775cd5f52430292a9a2f630c28eb698209530c5c8b79612caa39d616f187594eb0950f25bc5496d2be08f4dc30aab936ac9869293102544db2a152479d61862e4c12628eaa22a211ac39571862d44c4618a894911a75ade2861873ac5aa9230c16a21d492b250ca6a62be8b0830a655491d2bdafa4e859577165564594c34dd21057d41242bb9310872be15f30459ada17b2dea09575dca915126217b31a2be585755dc2deb297b5b5412e4a68a885dd6d504a68a894d4c57904c459b4a545571412a2af8444c0a7a17b2a2604b7a7a484b365413155c870abb0a4c49b022575504a3aee5e8628892be1e4ba8bd86155f2244c479694bea9aaca360b39612d62b23cb325d4177614baaae564b0a36448a482251b28e5ccb31d61d222531594199356a085dda5605672c213a544505250bb9128d947262bd8b09752365a8b79731ab2a2908bb93146d6560c10e46846d672e6565a51750ac8b2484549492947596a0c30c297723446c619735f4752cc2ee30c8d8ea18ca5044a8e75af62e618c2245a8a90b35cc528bba8e1665cc5cd7746c8759595014761479565a52825d41e4688b994703c8a546da52faac8e95ec3a56553545)
(k 9 16 0x2e49b02cb1a0e2079534c126ca508dab25e846d4d27e544514a19511e427e26cc697546c4fd43165545590a88f2a482a27e9660ba3f5312e4870a4ada56411a3a81ccfd11e4396616552c316b68fd1595ec5657504eada5954b5042ca4dc398f113aa5a421791755647508921d4502748d484ba887525770a10a111a3d8a29fa23c1faa29410bd5643f488a92528a48ac8a92f43a98217513aa0826cc111e1fd7b225851450b6b4eab94b18528aa88394888c15b4a88a897aac8ac9122f65b413a5156d2ca5458304eada544875253115106294206318a50b0aa28a88628a29fac28951e448549112078af64d8ba8bb9672f612a1ed5746cc515731e59c7884f11e12223d6d17d26e52c788d22ce52cbd8f2a8ab2a698614b3f42b29f8891525e8214a59fa2a4930448a095255cbd090a9a65417ab29573f4584a295249aee1612dac38a694b09897a2355762c22451cab97715160c8d1752f47b08d8b59654c4a8b0e14d5b4a881a4448b91528d93155d8b0a49575b4a1b3e152282514a496529a7e8535a550d7724c5f0ac95729a3a8b109fa862a4282bb94d151565752f42a47e85653f2ee4c4bd1431faa692630a514a6872d4b162b68c396f2d69889f8a193f61c2425ead6d98a68a28ab94d28a7e85eaa28d87e9514c58b18c73145131316cc8e524a4855715731a485491722ea1e4a58b92923f8a49752a56d1212ea28e594bba8a30e1721e4549495b54b05351b0f2b68a4aee1a55e4cd96b2ee98aae7e861d210cfb1e61d4b50c46ca382ae8dab261ca3a9a2922e455d594c55121ce3))))
(br 106
(br 142
(k 8 13 0x18251c439450c28c152c1572ce3147913ac2a8a4b8a29de1fa1495b58303989730587057cb6b1a60826d5926a524b50634beabed898d30e21d6d524949fabb83064b982a885cd5929e16121c2b467062ab24baee0f217361412e61af27eace545450beb3219b2d65dd351dea282ee4ba6a5e4f1021c4cb0a2faccaf23420935dd870a512e2242fa4c8892d599524fd2a20fd2a24c8ac93d05ab1aa495157cc155cbf06445aa8a5449705aa8a448b09490584344875dd4525ca88a295110e59b2a05dc599421492944b8f22d5590a10911852841773f5851e59116ab3a8a94852424cb502ed8d524c155c30d5157cb7)
(br 162
(k 9 13 0x1362e494855d851a21572cabc9591674a4975dc6544289d09d4a4b31ab1592ee438b3b062ce9494a0f22845ec51c645674a417b28ca104d8a5284628891e55961424444817c911124d8a53454d2dc14a534a30a50c2af2a693a03a44493abbb320f21124a45c84d8b91e4a30618b230644826d413a418625d674a49d6142f65c9ca5b84fd510bb1773c412e225990ef2e625d852749b040a9a0692cc584c89122ae5446d2745443149325cc30518bb1e40f294979079112cc8811324e94a5fa4a03946897521c3452925c2ce438a309492e2843a9ca598ab85a8a30d12524baee13a4a4438a32cc08a3c8a31391912aec293aa6936342524615591672ae5bc6304e4bc946b394960c614bb8b994159ca4a5217515927c5648961472a9a5296e0abae65982e6c293aa680fd6ac875dc10ecd82ea5b59b62c6355c971671572e62b43147e8b3ada4baea12e2da9c929394102b685b967157132b9b0a4e94a10e0bc9fa4b8a35dcb92fc394ab828c4e96e59c2d4b316f2525285cb165256d1fa292ca99134ab39ab29267d8307e8c559cb6a524baee16e59d592de55cb383caf22740c65196e528b309b0b38c61e47e94208918ab396160cca82dc7e88918ab3862ab29492ec28508488a12528d9750b99350b712eb387e96d26aba8f20bc9fa1426292e1a25ba365184e4a5122728b395706a4d3aeab6a52050b0a7e8b72da4d5792754d30d1f)
(k 8 12 0x524949fa29252cc114113555c504bc94952d7714126a282a884e8e516a304a8a922be94b0a03caea7e8a88fd5e4a482e6518fd122c38c395f2f65b818a5d8932dc61d1f59c39464479122305574e54d03057727e31659d392a20976149f91a5444d9352be4987290eab97e27218d57cc116657c60897252c585990e252bb9ca5b857cc697518d2ea949823c44a45d4c128255cb726a3bce51e2bb85d4b71751e224a72aae2524d4b55d42fce51e2a5805bb1692982afaa2c2854428ea5b4a28e5dd7528c59ca8b1a0608bb2dd6728ebd84a8912a246c8f97555d4d30d59021d5727254425caf951304bf0a893925cbb010ec98628af9673f54d4e4332ab8b68b54e5110bc96d10e53539434bf0bc8a6af65b5390b695f4e5112eca50a897760c4385dcfd2725444e472a1a5f853557182055da92fac39670d28c69fab395725d4d4e51f30d4f)))
(br 104
(br 119
(k 7 12 0x9b146a28b90ab843a8abba3a2ae54447cc192e28c4389b0e523652aee0e52954d5141290f246ca30a2a5246ca95dd1d2dc13aa685049493f24cb904849953c60d45474bb0ba93d564b68a585b9752ae27443a8a16d28a9484393a90aee0568a539455c9d514145182ab91e14555c61c8727521534c3)
(br 95
(k 9 14 0xc323a09b53545179306326909a92f2a69932fa60d4553c23ab08d08c15b44745c9162da275834746094f29a11d60ceb5f54b0b94fc52c294a696d53c17d584b6a967582e54f24c23aa585851f126a798623a0b0a9a5b54f23a9085252109d1e24a54b27e7590ec382749b09f9d626da92fa13611a2044494d28cc304a4a51723142e4fd24c97019d5f14f2152127e152a285249d0b694d23a4ea962e43262a4beaca5b54527e7e90ebb8518534a501647f51428c28d4560ceb0c19d6c48c60a693a2947f075ac2242bb9466181fd3f0272a794524c9d0bbada2ee4fcc528ca51450a3132204a88909512dec48fe758ae28a242151475ab058551475830bd8c5514a093947ceb15103057b2343c4c52949304758323e2e4fd03f8935841451e46347ca330c97075a721d629a9089f952514475512642da4fca29d6544850a69412724e8b927e1830b36d461a3ea29fa43ace1d61360a35dc60a3a1822648884da3e28c459d6cd82e4bb1452eeb58534a2a3ecd90e172474136136cda8aa684084eb1627ab7834ac593a28c60b3622d6f16528a5da3a3165ed653369c97529a0beb2abd85ed9529acda8a8f9d63185349d21a29a2745b4a55143f4af96517b1faa29512e43c4608bbabe166caa3a4981fc8f15f27411e21c9d12e28c8889c97528a8f9d628a44451aee1e2274274a2a3ea6986ab8bb9510a50f2a68544b956418319cc307294a60d930264971468f96f1732dec18728854a5770970a530d4d5145144843c95128c514a89522ae544c1474b7)
(k 9 14 0x275472ae04c8ae2e43f88d13c9302ba8a4a4871290ac95752427454aea4758914927228a1725353959c1952e454a8ab29fa15946c0b3a72a6a364a4a3314c31411822aebb8608e5060a521e5211391754a44e47946d4d09116d2ca5d4c117b0baa6e909575dc2f65dd81182302ab8bd9574e45d55104aafa1e521534252655392a25cab212e30c458b08c897b47ce50b5b2a4a51b11f03d98328c9b0c193646c34ab395747ca564c1125d5590a52ea1e565052b32099295912823225056119910e3325d43c932b2b063325e45d9491492c23a8529751a5434a490e34a5f45f57519139434a528d297b55cb0a361e4996542ea2ea214b6b22505670baafa694c8ab294aee14722c244bba362f65b4e502b2d5a8e14a8d88f8ae5186ccc192e5d9360fe2943c889025c653144e4949593228f92e2cc44b1648986a6a8a09491aa28438a894628a5489494ac98294b0828c5512e1e5492ae908fd0c89462ec5487904b87568446cba99b59cb09651264b8694a32249965446cbaa52a2aee05d8fa11ae5aca2a2524b0965314528a48b28c5544bbabe0c514a525214a4c1474b7)))
(br 113
(k 8 11 0x46b360b93f454818ceb172468ce24c3f452ca8a3a2da5341325359b0a891a2a24cb0e59c633ac7703945b4a496a4a4a3ada524a694a7e8a5951242a1a6216552c24c132bbaea1592c2594930c6a5a8607d26551474a7055c994e4949250a49515aca38a194d292bb8a494d18d2ca2f4a6aaec5a620b2925265512ee0214928b24caa2c5a3a0bd4f4a4851d6554457c11eafaae9c91d02656f544a6a4a132292535650792fa2a2535a55d429a5bd652eac4860d654c5213acb7)
(br 97
(br 143
(k 8 11 0x14e548b95d56d2622925b42bec09722eeb094d0b70d2b16c4815ac5972b694d29298aae2be0a6946b694f50418b17e25cb9292b6a62a5855c59cc39468d9570972ae5187f2ae274b15f56d53417d10ec5aae2da14d62d572ce4b9d60abb165256d18b535314e45bc2e6ab8bb97e13a2cca717d654750db8d59b33164baee615291672c20973ac505771c42ee59ca71972eec5ada2ee6156725c9d0a70b39fa4b8b72cd830b304b95703b2dcbf14b2e655cb32a455c595310a905f2ae5b8c89fabb9721d61525995a4382da9c94a1024a4c553545)
(k 9 15 0x2cca915f504a685ecc1ace9c82824a47f2de59894b0a5dc2944a84898aa6ab216f2ae5dd591595353107f17b2cc32e4a4a91971676442ca3fa6e5c94d62c5684e54d1472cc51cab82754712e598c1a6e5caea2b25f4c55142ce55cb79771772de55d8b0b95d4b70baa9a17b535393143120ead09520f2ac8a597b2de10e62cbaaee3160f2bab0a535410bdace9cada2ee16eab82dd595342da7ea969885b8fd0b32a44dca594a05c90e5984a4a925c988a50a094aa6b160b93f46d16b2f6282644b6854ace5f45baee144a093a12e548ad14a2242749b9591e585079535750750792b29b859d291525657d3154529c5842045cada5342be608c5a9a2e42dc5bcba895332c5a6eac82b2ab8949595dcbf177166304a68252bb94d28c60ab253a9605cab2c28585670ca9522e4b73aca6aa22ea12217d25c2fab3a9a2cd2931413a538891661572fceb1751410f121db905d4a717eb3a52bb9522b25842825f49d12925c59af616d18a288b695102ea6e274976145642cc9baea5057729c55c59cab9d61fabb97e5ca8a92852d310534a3182c58a6aeab689c859a8a548948a296616d4e54d3144c4a68af98d302534baab21595342f62e5594c5390b50b32a410e594512b23062444ba825ca8a5b85489894d28c16e5b54d0b72da98a7202a49d166c194d5ec16e54860c9d10e5c94d5b5452fd0d))
(k 6 8 0x5d8a89391375140972ca59a8abb96e11a137565592c2544b93124a4b714b167514398b915715718cbf47ceb))))))))
(vacT 125))))
(vacT 118)))))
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
(brp 135
(vacF 135)
(brp 110
(vacF 110)
(brp 125
(vacF 125)
(brp 120
(vacF 120)
(brp 155
(up
(br 95
(br 117
(br 97
(k 7 11 0x16562c5442b29094d62d672ee2ce544a794d17abd8545a71a134abd97d23439e69d8b2eac89776545eac615115118a47ac649415f62c59d2122cdf18b17f2fa84abe59d510ca8a8b16b3a8a2caa584848d2520ceb46c2a4ab18fedf8478b282f65d48f3950957c0afa123f95a5e8bd8ba9514d44d4a88c518b57cdf0478c568c33472af69283348f17b2a26fa42ca831672a1217b395250ac9572dcc4868d9157d754a56f)
(br 49
(k 9 14 0x159152a292944c56494a4a2b22dea296116f1621425eaea848ac9450ac90a58432aa8932312baa4a2a22f6a688514a14a32a42b287e95139a6d57507f2de9e87ea824e5752ca36aa282954f2a214ab284ba8a90af236ab38b207f09b5bc0995847f2deb3a4a09713a294594a29752c47f02a565544ac9455bd2123c052a425f4b10d5afa548fe0a2a4a4c976159494ba94506955909911ac4a42524a2acab798a688ba94f2b2226bc96738c5bcba8a2a4214515117d515b31fd090c48afaf65d47f15f28266c40989149242e5ade2b22be65452a12b383f5630a91322944aaa232a69d450a798b0a96557528a9084e8950a2ade5288142579164424ac857caca42c58408b90ee25c5150959c145654a918b15159d0916a4c8af861cbdaca5d59528a163654b38215ab57d092c46b1672a211a4e5630caace848a29593962b24255f2520b55640f2e58ad1022a551081152a2b2ab782049b2ce22c26c3988b1650e62bade34a1655e4c28f2212be8a89092722de615452347f6fc0a95452503fb162be59d590a49622a42923f94a1655bcb3ab2caa42425ab314df)
(k 9 15 0x5a98a418b316f1c61fc810bd9be23c6b0bbb0e5fc3f85bcbb8fed1861cbfb7e0bc96127ac3966b785a87f14271ac617914211a284c51fdab18b17f3162ded5abe1a22844c8284c56ac4a42824f529294274314a5152284bd0a1265631fc3372c132a294b2c617f2f2615632960b297961caf98b37c6b6fc5444584b16329a264a51522055109b514c50af9be508a28bd96337c6b6ac5145e41fa4c8bd252294b3142b195f38db30b095f1fc2b2ca95f5bc718356af97f2ee3f89a92127a4956f0a896657ce372c2965444c9ab0bab56af8fe25228a6884d4992522eaaf9beb78e32046ac1515d49a9324a4afade15f2ea5647f195062a4aa8ade688af9c655d8966c356af8688508fe0e0ade38da3356af855cb19765bc2c6598a11fc11a2c655d1362c5dcceb56af866e5858ca58a596374c7f09915a2a258c591421adab0c3a422fa5e55719d04b2cc544a2a42285632be28ab39c6d980b22a2598fe27a514495511022fa151565256256f3442a2928813345dc21456899142b78a2ace55caf9c6cd90e01cd5f424948fe5bc14d0a29325359b59cbd8b29632722ea5f4594ba873485ab2f6af8fe0591932cc4d98b72c5140de22c3f9321cd090c54959b5bcdf0a6a4a5249081122a565485cb3344842264e85159b2942a255d89284730548c1494b338cb7)))
(br 166
(k 8 13 0x14e3c9511512ea6698d5640af957295394354f0a5136152345950a90a91a25649d0d11e5bd0c52f6d58e50abaf260cbf8274548c530c52acea88bd8c505e5652b2689360a513a6f828254af67298686a8a18b1793341fcc687eb125e5950bc991284645b7386d495957c274608bb126352548cd4f4ca8e35d41a2c49fa1a531aaf8ba99d2faa485ccbdabe18662a52728312c5aea64cbdaa2ab8bd80a755d8b595512c22c2d4819a2a41e4c56ac19a3caf6b29511732f65440a15ec9d2ea1a2a88e3655575e418abc8e52e65fd5951513)
(br 131
(k 8 13 0x18d5645449c9452c2848a28730a293524cb931c618284bc9721751fa5ca520c36355913d2828980c3635595bc2f631d5f2dea8857c57d63504a59490c7545754242a28485d85d9ca4397b18a84872ac252458c5d96f5642ed65072ac65bd516540544bd96518d632edb709305ed632e6319764bb4ea29aa2c630c186598c55141795ec598c50da96631595515133442de5653d2921dea894514527c2c6db8a59511fc1094f4acabe5447eade2c65ccb7a8a438514a702525aa7aaf9492a25156f30ccd)
(br 194
(br 82
(k 9 16 0x157305590abaf2a791328a1c62c659d8316304db96b783fb56136c1a122de26c718c1966898ab96f2c62ca89aa2484264b7a8a28a524ac951425951512ae48484884ade2b244ce357c2c69e9492b294844d512122c659d4560cb70848a798a14b424a2a1a3f858c5916352c28a6295129e8494e2be72d6f1511452ae849210b1b06889092425145a94ebc8909452b24a4c50594a09455cc425895bc6349094513253a1a4d82a2a794518944d7938c631211955145449094515116a4844f4a49412f684abe2c694ade2ea5445d54560cc337c4a444c59c62a8a14928a899fa3c89e9592ea60859c63ab25e418e079284fd53d11544126ac9490654992cabc8a88f2438c534a5d43bca897534a4c8284d2aa2afab22ea594caa92a781a44c8a8a92caa8a9080f2628b756434a54559292505750c50ab9675eca8b2a18a2dc2ced599154583515093540548c362d4f544514ac95118615130c8f0c3152544b344c2be2c8b31570bd9511fcad28a15160c2dcafadeba9862a2514d542428a306a09295ec1aaa09632b255d5f434e516517d524a284855f56457c2f45bca0abe5b82ed5f21c5bca2b06b982f4504a294921ca13bc424bc8a2ace28a504908ea2f4544564505751aa849211594955f30ccd)
(k 9 12 0x125050967274284b396a31cd51c628a2b22c9410fd284cd0fd1213542752128a58c949be149514ac9ca618224478a930c504508a91fa2ed7333415f1fc5456f30c55cac9451866a8b19831831452a261ade6f855ca898666a2604c8bb354930a2ace226ab9636fc4a4aba6a504a898972c23c23c8725261ade16e314b089310e2dd452524f5630cd1be31c8984c976a8b06849662120a88b75158330c2e4aba8a899092ce0d262c8d1325c9096ac58c898a2a1218a1b7514b126d830a296360c4d96e17242418ab08314a8ac2d396724aa29866f8c18484a88ea4a45158330c394a28fd2e418aca8b90c513618cbb0a0991544a58c897751583032a26567515516ad09354970b29751aaa88a89614942be638a892555ca5ab225257d8d18e3f425cb712631a5446f95918d2558c55c53caca4a0bb21c49a426682e4ac8e34d42b2afa7a2b221a2fa6258b2b29eaae1be2b455c71b12a8a260aca524d49909a8c515722c214629364c8c615f18c94862885252539832dc16e314b3ac252455c2d5491bf176aca6a6a8cd424c1))
(br 187
(k 8 15 0x2f2528cd1c6c3aca0c18c55d47197d57d3905a8c74d4334848285092262be94b1a0baa1aaf8c515f132d68bb42489a6a5aac618e6346342d5630b56acc4a1a595390c31751754242d4c3354718b299a90ab22b22fa5d5092ca0c6abeac9615bc166728729725e4b29fa634bd85098d1d24487e97b18659c634e52cccd0619ca8686a85999a898be81665b99a31c2dcd55d49aa12b1a82057d355bd09084aea1860c157ccd595215241095f45e53558c2a40be9fa3154924aa794a2725c821d110bc8b321d21335650848c319a6285d4928688cd1fdab1c630cef08496a635355654b17919949431c314d542412eca8126ca8e3306638928d51a24b9de195425351751635e4fd21c5f4bc85cac256430c66859cb0b4aca9b94843945d4bc9a2868ea1210f218e1e4549a24d8548929aa1b55bc7187e9262f25d59b292ca983294564b096705289731460d353550926545)
(br 201
(k 9 17 0x12108708d6d4b99a237c5d411a43aa248454559292306a299a19b18b2c6e5ade14559cb1b0618e33493043ac616a136638cd24c8f017c4d9264c8b79672c61aa4d90e5da120544d121d6f0fd1412b26a8b758c2ecb7aae89853cacaea2a22de31caba129a853d51121565250baa9e58c2fa4997533489815153d7d26a4f5632ce1094f45452526aab89093516a2a24d5575648769c5649a8565751754d4564b1a4a5c8be8b7a920c5b96b797f2ea4f5594249905e5352fa49444d5158cb394960cc10aba722eaa89590c491355ca796311318a10914f2fe90aea2a29e9252655972c2e64d83f459d5121c4b0c68df514425515f437d4158c0df3bc62ac653d5915159c5ec2c6514a8b566a86290d37c9b0b19452ce564a89aa5d855d792ce718c628a424424c5ace1215d42746090955cb3ab22fa2125649e9de624a88668973156324da70212beaae5d53917527259c332425571b51b51de31ac659c664848d390d16ab19676cccdaf2a28bc9895242feb196f14524a14f5e4bf99d58cbd9676cc26c5bd09226cdaa212e59c66d73121212c48694ba9634842ec63a12334c50c4b362eae5aa21215d4ab84946358c2ed733bd5903f49d2a2a29090a8a8a625670355215d421a4e90955cb3ab228a0c51dea2a422f253c44a4a18a86ac649b2a0c8a1228a89884acea894f03f4c8a4a42463aa21252eac688497531c7ea821be31c694a892e0c51fabcb6a0df424ef5156360ca5)
(k 8 11 0x55c2ed212f61213142ea90abe4985f4baa72c189c9252b217b4e4b293558cb913d2c25645d41cac5a7aaba2626a2ea306529350ac94a5d422cbca6a3189484d877252539832dcdf0be8a7aea55d392b25242de55cbab2231a46a6a6aa122722827292116f1732deab846a42ac8728a90b79ca4784689d152688908df15224a30d63366ca9833449b1792b24943225f59511a9094aa28fd1aa2754118239472d591290fd0618fe72a7aab84c9490689496549d0b7983524ac9ca11a21c234992a54544c30cbca6a234628b758c5ed6109a9ca0c72ae9a9aa438565630549ca9e8ac94b312296bdaea9482345f4a498a08d565353542f626d6f1492cec1828ac59635bcb737c99424b3)))))))
(br 70
(br 111
(k 9 15 0xa481e49b17217d544a4886ab2628c60cd5f409eb965badeaca5211b242295450e528a8985bcbda8a4d5091492b24e4908be8489322c2c1a8a1bd5cd3531aac9612fa2b258545424c50b7a8a52ca4889ac25bcccab22a4a4852a724855f0848e5242ac84d5092422fa585451342ae848b0959515131d424a72909242949860b929229545226292564948b793e84826a4956f1095ccbeab25242ce6e55116f5243b24c92556545314282b18c1aa2524ac8aca5266b265985149095126c28acc9492dc27c664ac96e1631215458306692126d6f0fe61abe1592d422cb3890a1a61851559292628c62c630c62a5205c8d64d8484f51222e432eac9495141591e5212522e4564a4a8a4d98a31628a544c5094ac65cc2e49096328ab389498ac18514ac98a59d4730c970949863342a265c1fccbabe4a4c307199757ccd5642926684d4c501fc911244e986a8a261512c2664b91615240c2898a48aca26629320b93141acc31a92b2898eaa2966c284d4c297233266838d5127a2a26249cabe5284f466afa948c693519a15f26ab78ab96328e65d8530d5906290d0f626424a4d46b21a0b92924e5832946326c1512c292861d654845949aa1ac194730d4f02f6d2a7a484b09495f4ac98d0694de98d65d594d5090be9592a29e816aacac62f6565514d51330425251cb706b28e1ec3164d4928d651c63166099252598594992be719472dcc10b116a2941512b2d58d65bc484a2a8e3185f5632f665ca396f14a3d8849392262949496615f2ccc4857c949663f8c4ade1091364c92951cb731428a62c84ace58c152a2862aa214559c5bd590c5594b0a421395f4a89592c228a5f4b098a84b2a1211ad5f16f30a1660d65c8c55f52930ceb)
(br 119
(k 7 12 0x2d43141654e4a2972688ac929334bb09aac62c65943d4ac91e2c6564a2b1668822cc107510ea289c9ea6a88484245cb0629545314584af824d59282b19450c1ac6594af8c119c0bb90eb2a4258d87129182ab99a5b866ac2524a2b0661c5a8730a2b0661c370e92523f8a2827521090abe668e5614a50176ab963565251394f4564635252be2c62b26a84787d17666a42b298228219aa293941cc3)
(k 9 17 0x305592721392963f9652a228a594971292725146f04bafa5bc4790e6889499a27256425c63026443aa29281ec9910ea29a215921ccd2ec15917b54499514b0925252252504a8894a4a4844a547334b71450bba8ac58b09513140e55ed45145594a8a921492a2be9650e50c69aa49472982d085f52131a0e5594c6a82525770ac93d282544cd086ab272b0a3ad5f0bbade1d6b184896630475adeac8608eb0fe2ed570d151425c17c344669663f84d8eb2ec1ca334b31823ad6f62c242c394517355c514598c15bd4909092e12e3acbb07597717c1a2728cd2cc7f0cd2420fe5988497730475adeaf90e0a499a2d42425145a8be26c975dc2a424412a548fe728cd2cc5642d53d26a608494e53ac7513d15f504494c28c55841d648563075a124856f2ae635592929484e82a4588fe26a4949d0225291fc4b91e728b28ac8c5292a285f49d2923152105248759458ccca4a11b62c62949514cd092ac226a2dc87139109272b09492b23a8a09592c2525293957714914929432eab8c52a2ac8d08acb16314a4a8a08921ccd614a70b18b79d6159694d69952452527210e1622a243b2aa2826ab7a1204eac6212bd8da18d564749092455104e89710ed385a9490c542595514d505a85aac25653d0c6ab2b18594ca9590a9494911d6a8854487514cd41cc30a29661771ec2fa5957716328ac29fa0549592925990ea899a1292b2524a295104e8b62ec8729459828a5447f29451452ace1452a4b33447584d563099059559265212be7586155144cc12dce3)))
(br 90
(br 111
(k 8 15 0x26a3066184e4a496526c30d5f26aa782aebaa7a525131752fa316b29ea514909832922b258d291324d8949060aba52514c193620c9f0b712e2424349b18c5d4a48991591594a4cd1ec2c69a89a85d49f136d3929564c10b1a52524ac83149a97226c8993205c89b26494ab24f966c982dd6528a5d4bc8314c32e444ca2a925646a961162a2854a4258c564a48a29865289e9490a09723d450458a8a4b8a294129252b06318505450619de3149aab226a5045054560c1975654526aca8ea2ea53cac8668c3159292898f555c1956256529e32eaca4215917230d3d58d5f0909ea44c22658cc51ec5644d4b91750b7594f53041fa514b916f0de1ed132cc29e2cd211134f4a294a4c85d55922615f565634a5850770de31258cb716625ceb)
(k 9 15 0xb702b2a38ee0911323b8ac93929247b2a57c9496e758af84889731411e2dca508f304ef30c4a4a094712928a838af96328a2ee15f2925156f41c7596e618a70a093d28a524ac94a0525875dc8908f30e55ca52dc0e94857720e619de66825d8304849b106528893342be58cab93607918225c9b142c283baee2ee272524ac98230a56460a427785055f0baa82b1816eb09636554541cc33541593bca51661293f47795f334524565350f5027ac627aaba265b8b31de609c61395645056308716721abb9075144d4b283c9295dc8398627a4d412621cb364c5f457d6f0a0afab1858c99515071590b3961292ca85b96760d450b796e14158d934d5774240fd24c4f97228a4f41652f2bbabe2dd39294252bba42718264449361de32a60c9b5142dca48ef2c626ca4af62ea514ef26ac19590ba8b798d5dd5957c5ecaf8afab2949862c25649483a9291951574a49b5ec0b7635410c309732a5fc9b5d55f18317f57d35424d51d6052a36a283bd592c29e8778eb1663f4870a2a422c221d4916711b61462ca49755dd4160c1d2b293d1791d2a097a1094f446c0fd58cb35dc75a824855f05dc5e8a9584a49595d405cdb15d4cc8a55f4ca8d2ac2565634f529334c7))
(br 80
(br 111
(k 9 17 0xa69365883f54d25259846cb32522be5d4ac94911b2cd4d27c20c8685652927c242a89450791364c85f4baab2948f6075079264948e615126a564992525c8565452424a4f50a39592dc9b0c6975484334ac8aca42a88a79095242ea3a84b89b1164ca8a52b0a0a8a8a5289295129224a5249f25266828a3f9060f60f63588327c1ec1cce529d131751fa54414abca8a4da9a0ee06f66c099544acade252b18a48811521dc4a4b929aba8f64d9d66282947e87ea265985c8910cd53428a5454d17219a9494a28a10a899664f829428a48a9a4185147ea9a25c9b04d8a5514899665b9aa13d29a5249a9752422be758e61355647584f4acaea4d509226598bd9630a893d26aaf844d5153491039ab29090626a3165655f13d2a2c194d28e4d93527a544bab061ac544a493d614ac8ac94927ad087a89e935424694baa264c844ca790624a5449e866d754d4731d419b5d4b7ab2948668f515744d4d27c0cca7a18556521294f513d0b713652935058d854f5294246f0b1aa252455cbaa9a2c62eaaca521591753d455d1353417544d5716f5652927c634ba8a8853ab2534752920ba8c555d132c618a3bd594a4a510905d5132422c87714f2264f98a3bc31a58c294358f526aba8da3ac909364c8f66081ac2ea9eb426084f86f0b729459b0a3ac151282525851d6b786b1490c16845449e94908b13a588b18929092ea29290abe4b85b84b98ab3b0ac18a20b3b129e8504aca1213a24454a8a13527aba982d084e8c10f21824892104855f2c6c18aca8e4b8d6acec284b8b7a4a0ca902a8959484eb1d44f429260b4216e09e8eaba9252a4629d613d58c27ab194b42490b0a94844d5130e089af646d5f15128ab3b062ce54547534c3)
(k 9 13 0x1ccb717207b5444242de565511ccb73ac02eade27a3f90251c870ac8eb544a29251ea5355114d26c5e49498a47857d5127c5645e94908741c5fc9ea9a2a221ca68a6a5254817541d594a55911e1e454929292a698a539861872ee2f94f15f60c57c29e3baee4a407746d775349304fae653cbb8f60a2a0e28abb8baa9ae08564870bbab2948608a8b0a5dd5f092b1a514baa9a3b85257715153483b2a619de668a2832a60cbd949112a293a3049b0564f5274931591a54442b2d2a6a5245e4949492aeba89a95129230a5349aaae1594d491634564a4a421630c8ab248aa226a525450a2921164224b31452ae484972dc28a485952227793a2a228a4d8439072be534a49292ea7799a619aa0a2912294b70294a6ab257c9f1510fe129292529450876142eaa09495dc28abc929292a69fa5399a27a5342eaac91318c2a2b189e94d44c544a6a9e7e87a9524d444c1755652151c2b29e95f29a8d96e29e1bcb187a9772dcef304e3))
(br 111
(k 9 16 0x13284966294012d8b544b19063f8424ac9363ad472dc2b45c90927c05921a4d8a72a45344c9620990d64358514a2ce16eb19594a4b91ec1632f62cceb0a913a2954d12915f2f675855cb29516549482424258b55cbaabec2b2e3f84a4a91511ca0af9368d94f17528a89952a68b916709d01e459252639524d8548b38a24a4b9166c2b061661ca5245cc53d835d5850548a5514a8a9aa39862be6542c62bea892927275aea19732a62c5caeaac8a8939594157099545094d42cabc8ba99556521252c285d5292b24e54d072a262263f45e4b0a8a4845e4a29674258505ba42424eb0a8a2619561d21272b29590b2a424257910917251c2dca3b56ba9d6292564252ac94942419756595485851e5b90514a89324a5852ca09944c74a9a2942cc1d2424a50f62424447296e4887490214d29c528eb1662a21d6908e52dc991445442a29089c83b8528b7655215d4929d60b7565851591d644d4d1e5a510929244c5e4a4a8a14924a4a55716354427ca7ab2c9858d5929215944551031af25654561428a928545491495d451d45424eb0528a95142b2a29ab44c9282b2899ca4e50d5357d3144245144d509172c1818c9b10913658cb364c1628483f49f2e415928a244c520c424b365c6182dd092525144898a2e42125145c8c63593614b2ce58c94a122e4b305c9290f2628b330d83090ab20b298a59d213d45e54551d8504e4a553ca289c9eaa69aa17d44c6389b09b13e48894889a9a2c41ea2957b08698a4d4912424c82c659d0913d0c555d1326434ea894d2ce4342649494929a6294a3d94e1292ca528a79132643d421aaba263db2e30c544ba9211512425ed4f1ea425470948a50f65c8a897514a18688a9e1654e4929752927a8a69632ea13d2ea6345b0b0a7a34a9a922a8a2617d5d49a8af9672c69ea120c3acaa7853d754252160cc1)
(br 106
(k 8 12 0xa89ea0c6a287a89b60c4981b448aa20c52ed45072ac6514908484c10f22449315715113958c8492232a908688c5514bb145242a396e6183158310e07912c9b02a22598a4c9263060770d6628ef24c0ea225470bb97f485831831761ac5988921c9b5142cc5282444e91e1dc5349487710e4d9762a22ea9092126c5b8c2aa24d56315109b46d4560c544a48acaeaa3986062a4249890a8e0871752dc629361212dc529269c83c830ac195f5957d5240f290a527a8ac8bc8a7b0aa2824d9514560d7d13928a195514515632c232aac96ed28ac8c697d4e4ab8c1929062aee9c8c2a82baabe32257c60cca97f58cb3b262821e464499615450950af887294568f218a2cc995d55104993214f58d831631911916155157d35424c7)
(br 114
(k 8 11 0xac9450632ecb90a296e5f42ed093145445995f0272b19591ec991472ccc5058d592525452501ec3991e3c823d395f5092dceb15728a1632aebb9632aeaf862d975d47f28e5c84e492a8a4a5252ce534af8bd95f65c7f0aca9a314bb159212a391e0a65dc2be29b2e0cc5ec306baa8aa39662ea18518d6514529a5047b5d4a4af62121b4548b92125e9835d42954929aa882aeaca4a9a8252be875129495772a217d51494951614167515392b24944a4564949391e48f534c529cc3)
(k 9 15 0x28a489620f2548478b293558cac947304272594fd13524a6085055116518a9cac609d182a8862a72ac83bc41aee1911547e89d2a25f499306a29720b08ac99558c990bf97326443b2660c6b4306264ac98ad28438753bd775142b2b18af963544aba6a8485d4c118a272484a285fc752a42fa88925242514c55dca88274a91755fca88608a94f54d0ac94524451428acaa42bb83a8a09490a4b2a9083aa8abb8af8abaea4e45d545534a90ba892165544912426096e17b1229c82f6b19594955102f2565515fd4d0275912a59551507036aca09321ca9182afaea54415f5dd39060a7a152a0aea544c31392a22ea29ac48498bb57c5fcba907544c35644940f64d95f15f3045d54d30c3143065342fa279323d95f23c15160c8726ca553c18aba829d4d0565515353d46c30423c29d6754525060aca052b2a5fda5322545750bf9835957d484f503144daee54454521166c18c88bdafa136087264438f6be893295930bc9391325b97b1653f57715141d950a89752ca548bd86183cb2a8d9515e459cb2a7207918ad29515654d514c708708f1ec618628b324c10ea284c8c310ea897630e57cb1975052932a8857c5307b10e2a249ba618a3f44d9762ce61cb2a8eca85d9475fd210cb94721c2ca51563296498c30629792fe5447b1266385456104949910ea8ac62725455f2ed073ac3d4ac89b14560c49818c499452e4bb1831791ec5d46452124c1ecc182a29292162c534b298a499ea0c190e30624ca565460c5da9aa289c945093264948872e4c73bcd1)))))))))
(vacT 155))))))
(vacT 118)))))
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
(brp 99
(vacF 99)
(brp 95
(vacF 95)
(brp 91
(up
(br 121
(br 116
(k 6 10 0x40b4ab0ad2a0864a2a26a2d65050d11514922c5aa2a2a25a4aba9ab5851862cbbb3ab498d504cd5642d66689ca6a2a25a412ab48c5aa2a0a1a1a6062a724e89f99ab58b5454e10ab8558b90b955d355ad31)
(br 108
(k 8 12 0x1410469772ba7ea623161722eabb98b0e6ae93a2d54105cb669f817cab5351d04e94d4d418a3989b0398408be26cab62c4fc2ea5aa82b789a95d0a55d4b9475590a0a6a26a13e5dcfd4c41412bab793605ac9d27eaea82bb8a0b16534f509f9361352822ee5453f2e59909a94126c2b6645415dd6f0a894969cbb85f16b02f897574a8a82156a6ace1672a21b55d5595056f62d1d28c29a8a8a68b7b1645862d1d2eeae85dd3f29a68832a4fd6156409b2ad3f474b5017c4d8ba972cc85c9510ba9722b56762c6145a8a8aeab7a3a0ab08b2e44eaba534f5504cd)
(k 9 15 0x1820b096a2e4c95641723055d28209d2527a8a60ae9fa988ab8abab22fa16a948a08b52ad67139175505773d40b7aba505592f45ca3a2f8b291d2822d45745aaee51c2ca2349494d0911720be5aa827aace11d2d423cbd564af2542bc5d53114116a8e9622b25844a5471155242625247d14928e5aaba1752d45dd8d0ad28ea885dcb7996252324ad0912e55d05853f2ce5bd7717529a5944a8f50568be32cb516f2ce23c532bc08f3d56762d69504cd03325a8b48d327eb2a8203caca428a8833ab48a3594caa8266ab28694d05dcd327e5356903359d18b5f4c494d5a428c29a5599a2d55d50427e2ca5356714d564950acaca2e4559469c9ea2b22d6a89570acb1619a0a31893f58b59d510a8aceaba9a0a319a15a584b55754102d4ab1811ccc485c8b55dd672de3b60fd59db32eec884a8c515729a28ccd079304574c0820599302ce8c12d5594fd1d34429a4c4fd22a13a22c3396f1774fc2d4af0a913a1a27e88a96a58b0623a2ee655293f48687eaa2455470b69fa16d2bd5123a9f834db30af23a9f98b22a0f2316caaa20699a2c58af5a54d14d14d2fa2ee3b8b95ac3122c4578b56ccbbaf29c8ca8b684aa1a47569272a0ace05b5693d4b504d5414346294d5444d42745a9ea9c828ed196a62431a55c5aa7e535791620f91624e87c96ab5a2aac8a68bba7e5245243228e8b15348b11d056ad24fd492d44345451d3442fa62cb79615a4a88316568c5885615690569475a44ab2a8685a56753541334e1)))
(br 105
(br 116
(k 8 14 0x4d44c4cd1153844c4b184d4a4aee70b2a09c91526a5f48b58c0c5a7ec497745458c62d1522c2ee568fd28e454b5385791590ad04aad25450d29a709315045042c2255795f5391511395dd3519a434050aeeada725bca3a2a08692ac0a9a708a68a894d2de7e80ad3856f192535574d531059c914e4346ab9693344e4b78d908d2d5350a112a2e44786686c9695355f0b4a9aa396f454122a885a4baabe59d4d435591391fa17163412917cb50fe55cad1fa9a87e97d2922de634dda6abc94d1570949fa9c816a94b1a2ae1dc4a88b11e7ea6a0d511ea4829a55ce5525292a21292c2bb97f4d5bb2cecaac6618504cd132272af82bec6ab251c2be15ab19aaa4a2a312316b496f43509)
(k 9 16 0x5742d29495d51c1a74a55b4e4a085e4b49412f4179184caaae574a09aaa684a4aea8e5041571dd290c5a822ee594a0a525e8bc95d28257cd54e41293f59508c8a92d2be92958c2445fcb4aba5043f59562d4d59c2eabd89485f48e986a3931061aba9aaae2d207730cc153415d2e45a93a2ac11a5a8b94a42c613a2ad6762c425292f413f2eeae94116c30d57355395645643462da5d59555d291310b49fa2eaaba52a394103f8a759c55c504ab1592057d1572826a8c58654d1aae2ce62d6930ca08b49a294a9a6684a4a0894a9a7a90903f4b798d1a4aba522644a4a08b198b2d2a690261855ca098d424d505dca6a7214d2b56d30c264252baa8251d090a69574a5310949413d48481631dd394a4a0894832294b16b18575294c54d30c1415ecc6957424d5255670a08645574e4a4a124c40991fcad014c28aea9485753926a504b91dcc32c417a2f66aaea2a215d3554926229294aae17d524b482d25756762cc0861859d7d345634a54d334e513126a5041cab49572c6a6862d4d1694c451d7d3f5773125f4a8a2a43455d4d5e48487e93f2a21691694a44c9ca1694a4fd2a2a6b2a21a18b5a54d5042820b36c462d69534e505a5852da5357904e8d5172bc85f450af259a7228e535313f41796153f057a7ea6a1a27251d152c42725045f494a9a72831661a9a1935a54705dca6986bca7229a2a253579151655313f4161655470d12f2a6829abc9029ca2a18b534a0a1a3cace06a8a72d49d29a2c213a9c94d45427ebb9414344342d44e4a6a2a29a8698650418d505392126a92a21a2c25a4a6a2a58ab227e0425951955a4ad504a8858d9516f5040c36156951d1d13f455610caa1a4c4a480e2498bb873186caafa8eaae0caa529f9473f44740b4a527295a2d257c1fc45b2a4a98606199b5a58b3020e522a618b15f4d10a882b58b5a5675054d334e1))
(br 125
(br 116
(k 8 11 0x504a499a16f23c5c92930c15f4e4b7957424524abac66a82b29c9226a85a563394c3058c4e9aa9c9693844c4c09632ae66a9a07f1672ec609861290b5384c34e416951ca894d30c544ba94d335313f40ab9aa5854d0ab8b53554930c5f458cabb1a2754914916355d39355090235491025196316a51d7d29a6aab217d2ea5c8ab2545a4ab902ac8186c58d52c2b1a9a0ab62c1027c94d5857b2ea5acab95917b5dcb19aaa499a8a8ab8ab9aa3246342e55129a2fa58425cd555cc302d5630a69aaa8986ac82ae72986988186b08b955c15a2d47e8a958d390244d52ed5138535)
(br 114
(k 9 15 0x29a288fe2444baae58c58d7516d4bcc3061aae2bcb199a0cd1314bc1862f52f2ae47aa2b782de979c227258c4e49aaae28cc09634e4a694159c132a6aea2da9782be59d2f146a894117525e59d4d62cb79860bd544544a4aae16362d4d3349d1492824e40970c89892c5b717d2d2644644b4b126356730d63057c314254c359d8b5a42d2688b117d0f2382b4aceb19c2a6a521670972c57d0b6ace7082da3f4790ca10e1957d30d3516517a3849a8b69652fa06530d354bd511510ba8e15b4b2a624a5470b6aa21869ca825c85d4ab95d5245d4b7a82093136339773842eaa48b39574e44e4b7826d7b12e3162d6ca946a89575941a55ed291832eaa48bd9672ae9c859ca394618b17c62c371365bd7b31aa0aba848575412ae53426cb79623165dc177275494252f0a09495dc4d9462ba504b78a696f28c2e52f30c1772d6a0aba17551d512de534524a6aae66ada14d2a21fa29ab39754e4951392922aea6962085524cd58cd5)
(k 8 13 0x252634af16725e4ea725442cec583164a92f244ab8ac9672ed393540951aa8cac615e2acb0ad26045f459d411aaa899a04eac2ab8316cb8af0cbb16604bdabe2c2aba5ea884e94d062c95274d50b696a2bd5918b05ab16628b698b3552f4e535019b2d42d56958547042ad2a494d0c509b35412ab796b2bc5496f32e51d7b16f32e51c7f16f2c25b4355912440c35bda5192ab93aa8a5e04ea1251d612ae5342de4a85bcc5a5e2c2a698a3222ecd55456705ccdd97755d6104aad2604aba9a0a6956081215615a458cb08deafaaba9216931a3556f29aa082b46341fd8b12f5bc8565455cbe8b497d584a698a12a55cbe84ab32524d5544cd4744bc0d49a178cdfafab196d25e9c84a8a50d555c59c6882549d355390c49aa2c4354355390c31aa94ace335635346ac6653129a4a44c55751c4e40b793a6192a12ac284e9aa97817a2042acb792ab48c96549899a0bdb32116c5abe55d35544fd)))
(br 97
(br 116
(k 9 19 0x234408409422240a3152468fd4a46a9691e45a92a1921e45a9120fd58c6a8a883aad286942498408549422241e4548b52547b135079152a68a8a1a16a1292d4548f615b3168692928c950ba951434a104695228cb917c2a421ab384694d58c8b32c3f4a68b908a95f23458d4d3545dc544a6ae662d0d26c5342344a46a96a316a6ac62be1aa57c9496a5342c22d42c6604b54a55b3f451a7214d21a4685c81cd63234649fa08d5ccc5946a88385152125042a256451a2a504b91411c257ca88235595350d5a41f6dc172b494d0ad9672e55106a9674e4b484a58d29a1aaa8a6a0d92be5d5514345dca886cabe51d1556423cb4854443abe8a81b2afaa22d2a0a1a8484554926a5f42924e42725a8d94d4635156548d06cb6ea6ac64b85ac5655b69ca383953959c29aaf9476acb187e89c94d14d6dc5257715151d1507eac65ccba95f0fd5dca8a6ab080ad2d446b1a334e500a51e567192ca9faa689a8fd1ca9ca521ca25c4687295a2ca51c385513f4b905d5590ac91610e385095056904c9ca2545288d5450d1fc3162c284a1a3942b2384911595a47e9410568e51b211a624ca97d0f2324fd58c14286ab29a89a88d19298aa2b785f53925205cd9558cd526216318212ac0975334694c48b9b465ac34a37a3c8bf92ecaac672a52a680950793959558d4d177057ca55f47094d0644e55f45a9654a5634e40468793954d2e29496f4c4fd16b2c25bcd18438c90468c93355951c3e4c495919d2c62ee564b1abe6aa9217f2c61c2234b95f4385610beac66aa721635fc102ba83957f58cd5535150fd17f05aa52c68c495a29a4a4bead62e42fa5c82d4fd2fe1b2b9ac205296a7e85258d2fa16a1e57539529655631752e60ba89921cfd1952345d4b5192b78534b19fa3045ac346684c49953f456aea31a234c8aca2d6a69ca94a621b25446088a89496a3044a46091ac6828cd5535594d557)
(br 114
(br 179
(k 7 12 0x129129574434b78d51f2385510ca9691a15745a5634a41912ea9886cd73316b1a523c82aeca8d998b58d290ab98b2ba94a624ba9a2ba384b696517216d2c66a8ba9652ba94ab65f45741bd5f4948fe3c8de862b162e8b1146c485f4c5574bc92ea6858c84813a3c9c253451adabe8a696d3542cad9865d65604a68a6ac694aae9c8342c59b753434eb594d5740598b91fda7574a6a7210d4242e56d54418b575755bd41)
(k 9 16 0xa6ad658c7f05fcc5a9a94ad25bc4a498832ab1a5261498a9a1772fa94a92ab82c694a9a2820ce8c1574b2aae948ab98b2d22d22feabac6a6b76468524a092a0d796d4d55721c29462856ca3a525c88689d1953469aaae4e432e94a8e504b921c434146a68a695d212ab8fd5f425262d4d1fab49412c4524a695f32e282bb84a46557d346a694955c1955a4ae9fa0caa529895d212aba8e4a92e29a1631fc6c9692d6a482da62c6cabad39775045742e42f2d6a525b4a6ad2a386cade15d4a41a3654d0a62a68534d51632ee65d2952432a948ad29a37a5ac2e59558cb6a6aab8f20cba52a384a49aaae5249c98a09aa52ab9361322ae4e4a4a521411323a8b79472b662d2926ca31392ae262a39412542b4274cb15e27251c4d8af94732c972de1734a4a48b783e8ad0ad4c5294d55721cb55d455c518a68a3a5216365cbb85c92955c8709492a17728ead9572e432eb998b26ca302e93555ca394102648f5f4868989634a54d2c49704a55751ca081956dcd195f55d292d2a682c6b4a9a4e412958cb4a9a7e810e9c89c9895357d0b313557c4ca52ab9621021575349489909956cc59361394a4a696f344a3234252588b694625204789d0caaf8995f4948b6946aba722baa382c65d451a72be8d50af98b60468d3116b3622d6abac694a9a1391325355d50479644065c2e57357ccaafa1735f412623d950eeb69aa9c8ba84c5755cc5f59105cad6332355a35b53555c2da2da4eafa059adaab9753554906aaae57c2756316f2fa35462c9a8b2a12af91aa885ccb598b5a4b79515042ea5b4b1afa43458cb483149d6dd8b5352f))
(k 9 15 0x2926693501955d53555d6f4740a32beaca7201424eaae97a6ab789c9411465c84a415d5655f4d451aae2baa084e8d915e09d12e3055757c1821fa4b8ac93aab92a2ce55c56c275574a4a34e430434e5aca35d418b59cd39463355d012e4a8a35fcc155c1fa4a83648d33563534d53d40f27e89509a93129aab9632743f43f42624a4a89fab4a8e16916f47561504274578c585a96b2d2c285aafa7ea7237a129192caac63641e462cb1afe9c83c961316a882ed6315e0d11e4c507e95e4aad2a6ace04ea72b6816ab6a72364a88ab95106296a2e450a724ea6a1690caaaebea8e10e2cc5f421d6d1f42c65a850aae4ea728a85f49498a3542c2355152bc1429c8aba2a4e8b08ab963354d95345a46ca1aac85787a90d12a548b49574541632a24098a6c8a894729a7e8ab89a94d36429a2e5151572a222d353f49d0c515e2a455c9d0c522a15136468cceaae4ea6a3160d962d15157354b4a9a2c251c132322b093a0d9644d55445a41b24eb161b26aa9a8e81729aaae13aa894d3f47906ab3213a5b4275512821514d4bb5bc1513156f12a3548686e12a0d514c9113a1695341dd513f4af28409b564a4a7204ea92ab84da726a8a3858d392ae9a8b498d1368aac20d1aae9aade5aa5e16b5a4534474a6ad24a8a894d454584b68475612da4a595161252b481aa585576545856917d17d354605572de12ab4891655614742de5f4953f5510b4ac2a0818abe8d56f42e6d896b32a2d62aeca8a2b1856595544204b0868c9515294ad2a68f22b2252ca894ad22c60e6aba92504b5334e1)))
(br 116
(k 7 13 0x9c93522c2724549aaae2ca4d5515ac27559054a2a0fd1894556322c274c089f939292bb855d4d17f1322a5350a913a55db51f4274ab9168aac6b58b4a82708534a492958c1fa949495dc252b194922c2b258d292925a8a886346ca7ebba8266851cfd2de17732a94a6a58c17227557094aae5bd6301fa9487e972aba6abbad6505311411322de5e8ab8b51226a85653f09d4e42d5494540b55fc21d514fc544c68b50b55a54143509)
(k 9 15 0x5acb0a92668a8a3a2d657428ec99632ae2825c8ab9415bd310d396f544ab9494244e42ee9f941424a69311752721411165ca6215d5042d69f8b7a824e4bd4248759c0bbaae5056f4c42da6a965043aae5acb196f5f4bd16315e6aaa203cada6aa920b79675b551505094bc4fc989490294871aa58d51292b594d094a7e524a6aba16d2ee48821c57ad65d4a6b1a16f4bcc997529ab4a822ba58ca68ae93f14d58c9104d977504a6ad20424bbaca5753f4a415d424d5252a494d262ab8f225222c2f4a68d557426cd10bb96d5ac2d2b6a9aa091a669ca1955444c55714d14d2828682da6548514a459fa5788a86a9952fa7e94d58c0fd5a5472824e5770584ccaa2424851950af5a50d0b4af215e5281428e90a15e52b2a7e89c94d0caa9a4e58928e8a8534990a50a52bc489062822824e47f29a274a13948709d0b48af5450d099042a1a5789d4545a46c8d51571b29a8a38d945422a5455714d15eb486a96b2ee6ca1a3cab20911091151aa27563136ab82f2988f27eafe1325044e97218a052a52c29fa17251d155a4b104747293a15e6a85c9ab5855105dd6b4d458d1529a9c80af2142bcc5474544a68bd455610344af1ca15ed5a9a1672bcbba8286ad208f0bb9ca4189b35432a848274b95dd6103959b5349aa1aab8b58e5013ac8ad65e535064b125b5155441895a472a1a4d5415bd2f05ad4d58c2b2524b0aee26c3f5630a4ad6534a08fe2bd3f0b59632ce2151d29a5bc7eaa216b27e4247f04394a214670a92bd690d5163544a4823cb7ac64586c8b096b2de2d67294d5a5410b697d5245442ad691b2a0a124185aca88585695050d13f169545151512627e82d2588d55ac6894153479334e1)))))))
(vacT 91))))
(vacT 143))))))))
(vacT 145))⟩

theorem cube0 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, true), (106, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
