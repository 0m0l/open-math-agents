import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H3`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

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
    ClosedP 1 [(145, true), (123, false), (103, true), (163, true), (117, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, true), (117, true)] (rootT 1) :=
  ⟨(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(brp 117
(vacF 117)
(up
(br 157
(br 171
(br 172
(k 8 12 0x83b462da455970c52f2bd86a9991e233621c5b9f60d53cca3132314e5078b467dafe079a1a3d57f29c53498a0e15d2da41da31a53325f42fa6aa2a0d522d0d65c32ee7af6fd8761792c2594c4b261655e4b8b2e146604605970ca94d6443c50732e5186b5b57b73c2da45486b121995b59715d5ed5f08a97d14d21a4557164420eae865c8b1468694d5e59f70c454212869150bdb9e2f2cfaba6a834cd509094d3545f515304e705e4ae98a3554d21a78818269afa16d2ba609e22ba182908668af97b32e3357d2ba849aa7a91e23234cae86991e2fa6541ea3957d5e45e55d64c15d5e5931956dd7b15d2da29c2ba5ed6d7dc1ca34d950b74257f66d6f)
(k 9 14 0x2fa7a9155a45e4b79812fa0d51cabca52ae85e4d50e52ba8686188caf278a9a10d4c48a95d0d521a3c54d0dd21a4541aa86a12574454bc8bea1212a4fd5d3844c42f2a8a9a574f11092ba2ca3c4848425654346aaa276946c88534654664ed1f6b6b1e0b4999252b696163d7d0618ed544cc8cba7ec28425315fc28c7d8b317f31e618ce08eabacc9512babe9714245b0c297d31ecc90920ce102122d91a2d4b31992a232e5fd0928ced0b09975f4534b0afe13121abf98f5b4f123c5a46155d0bf9e23554d67c1c28a866cb29f6868ed1650a8aca4250d1e29883321666a8a73b56d21a9486a8b89e2a695d644cd1310f51724c46290617957c322e3af6358a705a88691529a588e70cba1ab29e621a1ea9495a2fe25c19c4b8b720c22cbd8be2be5f4bd9971dcd50ec57c27c2e45e4d522c51b5e5ec2cacb8cb93e15d21abcabe29a18a1aa5f435476af269abacf8ee0ad30c2ca868d51513b47894616a16a6a88c98f28c549162f814686afa4548e94d29dc30618f52b42c4b29e60b32348c8c516e6a876b321aa2ca5e4ae9e63b4c11651af0c11dc5eca73b5515bc16530c2f68e94d68cae9793041092c24a46934c1975f56518a1a21a48b186608468c506934cd50a90bdaa28e8584aea122a49498a519da18206bd652fe84afa6982fa5ecd35745a43145b9820b7424d3594d53d434cf123d21))
(br 131
(k 9 15 0x14d33e2bc6096a594a68b085c9612d51d1673543343bc8b0ef304f530c13120cb116508b1568e99a0ab1aa28447b3a2f663cbfa629e867c338af156bf8eb8a6b3ebd95f30c534d168c394a69650459de39d1d6544747289494d1991aa5851d59c19f4a4f52ca5343d46aa3a58af20312788cd4a57d3d408f334c1a928ea121df79c2acce8609091ca5e5df0f10cd4a4beb46cf82cd3d191564788ce8c51922cd2973c77c2bdaf084af25ec694c497b68d9f16d3120b34f4f133233a1b2598c5585cf60c0e560418a51b06e782f26a9293859f56c1815259f2da674c88bdab20e799f624c2b4633a644728b35ed3d57c1994f42ad1d73c10922c7f66c73ccdaf617d252f19cf21276c7287283cc6e8e5625c357c4a4a698a3324a4684851ba5f4849c2cfaceae8644c299a23a1862ba8e8618f11da425ad3341e23554d5657b08f0849aa6245ecb492a2124745399a5586a8e51ba4749308d13e1b739e384ab474a360d51)
(br 121
(k 9 15 0xdd15d3c54d27a13d182b79ea27a2ce23d5d2128a85497b22a5442a2548af182908528a895d18a789468684550913d22a575a115d1151ea9085ca7a10d2debf84790d2a2ce94ab882ba5cb325442a25857d2ba8489095d1e2585493b43c486a9a1935745742d2bf86996d15eb096a9e8b6a1a0b519abe96d3d5290ae9514348a83d5292ba27e1c32bd5d535670f516f4542ba578a52122d468a1a9088a9690b4b326895d4f5892344342f65b4b7a1a4f4294538cd5a4aea9a6282bcb782f6b395eaea7a27a5b50d2d5b50b7a7a53486b0a27a10913d5bcb523c5c85b4b54a4f515d0af43447815ab495d242539728a9622fe25c19a8a82d4f5054a1233acc9da90834c34daf64d3d5bc4f416f16a48a42768b793f3356104848caded797906aca75bc5793f5fc1628a82d55d4f58905aa7ab097215d32e0cd5bd5128c312b786456f326614cbaa29082a468a424545c841811a909a251890952848af19abda1ab28548bd9e24f45eca8a1a064d4f2fe2f9162cc4195e2d2544ae9151ba48825c5796a2a231454a1a5c9ce16628c4b83155942429ab397909315e2cc478ccace11a51aca21a5e45957f10d624a6ab290859c8b12e28c34664c6291624c3b19d2ce5e55f1ac578a797b18a51863d4d13d2f2af84b8c4b3eb3916e184582e55f2d4848424a68b54543453d67c8f5a410d2f2acb2633438624233457b4665d7d30a5e55f0cd2f22d21da345652f2908146a68b334484ab2bdaa2086b12ac86696d0b5564519690cd0c51a6ac91ebf894ace9f85e4d3033e2bcb139e25da36255f06995f614be85c8af0b909523cd311514662b12b38614bc98967d930ef1d7146fb84988f1460598c50dc8f67ddf19f386b3af6ae83345a83c9a6478b39af29e5781f45b0d62f28c80f26891e628c4a9e518ca97d31e5b41213bcd7abad58778645cf0be98277906c982f84844648f6ad5f08c96a314ef0dc8b5bcd5)
(br 136
(k 9 15 0x2de29a6cafe23c5b80c15ec6c8b55655d05582de47aba5a4b51b2c1a3a34a3542de478b79862e4b54f4ef0c197b574a684348f6146291506ca1a4541b2aea7ac48a885bc5bda52f651aba27a5a8c50cd2ba27a564aeade8a98616918328c5a4ae99a19f574a892a5589e95119133e60d5d13d2a27d94f2bad28d8b1e5e48f13d2e56f019a42b0aae85b5835450d0c19892d4c882dcb518a23d690a35456147414f2f2c19595440cd665a3066b3a615615a429eaca2a4f45ecc28b38ceaf664db317930a1ba73d7b66c27e345590b51223653d1a51a5214b08dd59d89049ab228cbc8b323a39e67c8f05b96a6884a8cd1469fb06ae9aa7082445c8c11a52f65e45a94930c28c668b912a3065eca49810d3584b54741de5a8cd0c891e2ccbc9a628cd557416f2c28e9460d56c45197b335513b42b2b68518c32f2ae86685198616d5e56f2ac1466185a9629482c428cc3312ae8b796d2f22b261aa2868a88aca2a1595a4b782cccd2b2a8ada2f61a2c18508d11665786755957d5d354e5)
(br 166
(k 9 15 0x1510a78a32c4c4b265fc5fcb70d5afe31e5fc970d32ba1c25182ba8a9ce3d4c167c8f0bd19a2b45195127e5743bc4fc34ca88cd27ec98a893f19cad09f951384a3059d1d384b72ac0e16ac69ad25745a4ae8909da63c972a20ef0ed60521189545cf27e47ac20bf967624e524218218262819160cb397b4545e4589ca519c21ca1b23122c4e5384b7574068acec496d2b27281ca578729c2b3aba0b3aba709b29f84559130a5e45e4908254e13645e45e4312ae91a474e11da51b06a8a1a08f59c3155d15d2febd85fc23cbfa9e574689793d4728668b12f262ad21675ec1c353c458c12f2628b39cab4860cbe848b125ecbc98aae8655912f22ba5e583544a33c468c624c89a21672b268a423b4bc87d9790fb29e5e5c317f17f53cbc8fb6d4306dd8c196e17d53cbcb2611e3562bdb530648466b562bccfafabfb460ce23c5185f5930a118abf88f2fe64cf11cabc91615e394d10bf9827d9620ef304de8c797f34c53c7db56b0ad22fa5e4312be97967c15e5b8a30b76ac1dee3862457ac2d7b263666246eb3e1b21222bd8973d831cf0a339ec199f56c16e1a55643c457b12e7b061822bc23ce11a6cface1df0c11a64782f2deb46c9b3e057b1222aacb22525cf5ed5d068ad25b467c2c2bc8b09f6b4afe0b766c1192c57918970c574bcb22cf8c4959694574ca8d11f619a655615a5674fc146564ae8ed19537433a435cf68d9130a5e439e478af16e179574b48bcada428b69ba1222bc66857a421c23b4a358583544d5)
(k 9 15 0x84ab2524b28b2886ab29081da42521594b682fa7a90d484b693d0458e21f659921455595bc15e9e8a31c223abc88ea9e3ec3ec13c0b713dab22c4fbbe1c20b722c9723c5788e93d12123a4f57b17d1cacf956d1823a5b48b5e411e25cb515e0b32dc35897394d10f522a474b68d116f11e28cc52f2a788e9f6588334a48a49215f4f52522b28a91d42569094ad2594434b28314fb455594fc2da7684848f1468e88e8909da6293d1210ae96a9e82d4ed1b286b4a2a24fcb78ef15127a0e7b261dec8ade909dab283ec2d423ccd474ef0a31624f42d22deaeace1671f65e569614199312b3aba2ce28c9ead25aa3a7096e23a59428c6e83bd3d3c52117f1a268c57cb798f3ec1625a824c479f666812a668f22d46f48f3840d32cc4ab5a16d5bc8f3c45e4312a7a422ce5a9ce8ead22ca4353f022c914745bc0d129e7097947417d424a79793850d60ca30c7828d9560c28c47afa8e870a1a6683bcb7a3a37419a558b31832de5e4be94676a42a88bc8478a30b74842dc57897544b68b728dc3062b8e19579cc48c495ed7b262121b2484244848af755890c516623c51a3a2425b4628b71decab9ec18e78518c4b9ec1ab61212a25b4d2b220518d973d91654485890830cab22478b70644e1624bc946cd8424518d9744312628ef16e90828c708b51b2e78b72cd835bc6240b76256f66c24228cc511d3858359d5d35561))))))
(br 167
(br 174
(br 201
(k 9 14 0x46462989474788ef066b66694c49da1da0b518a3b4779461de58877a428e89083bdad11e8eaea658d98e11de0ef60c61567312389a505a567475790cd172097244c517905c92eb39a62f277a4219a364908af0af0f14247a87aa426288a8848bca3a638ad172d29913d4793642e59f2ce2ce4b8dd3d52116a698669deba81e25585649723db31460a35f4565b33845646ccacaf21b3564d6995704d3090b860b1704bcade77afe6a8788d51aa32cab18e28cc48d3028cc53c5192bc304698c491908f1aa584d339c0d5162509a67886a8ab14631c5e5753bd1d0d30c73bc5fcbea32668434578c76ac69816251a1a728be9833126cc66857b561562c4e51a66a9c2a68d285e4a370c728e706a820c68b4e63af216231cb93bc17918ea89a1179344d51693322a2665c31a28e9810b518e739c216a3bc73859caf16a6e8cd1ca8ca222d2564386aca2a424c4884a922b22fe3d45c8af0b11aa2e5c1454d30b919a7786386286396f2bc2ceb29728a8dd02648f5bc594589727aa321c379c234668d569c2ce43565312172334578a33556f544f3)
(br 183
(k 7 11 0xb15646a921069c658f3645af21ab08564ef444564c492106ab221da3bd215841c2544870cd2b2d285fccd3251112134a6243248e991312b68728c499169c624a312135a65aa2bab5611a2fe28c6598a2fe32ce104848cafe558c4842961474e1444798d528c47121119196385610a305a8af119312519c28e8b1444630d0b8270c685ad0d51963ccc5019d7f22cfb3bd83)
(k 9 15 0xc52eaca858858af2c8829a57ab2334908704af645b301fd593cc4443d4d50d5485c11d5435a35fc0684d35d4c7645670a896d25c18a2f2af8bc9de6a85c8b112e2bd115fc3d4182768f14741c2a683651d4442a25348d0bc9092b248868495364e1354672ac46477831470b4a5e45e4ef35415e7086c9de4654d05e4cca1a579c2364638ef47418e2bce13551128c1aa508a716228c18a39c4695122caf18e79b060cb21ac4815e589aa0f515e909e21e21591624b9213548f06254d3c4625611591592bc909aa6282c5610973c46a9f61995d4354a6ab24850d5fc11a31c6ab4e12e2bd7f05a92e19970c3042c4779aaf388e8f51b24b8d29912bd7f22c544708c50cd08e9c257a1a189474a69e23546386a8c53bca311d17225c57996c1b5616212157c7f078a426281a11e52132c1ea2e457a4239cc502423c94956cb392e0694749086694956cb391e698d28212bc9462bce10a331415622c579c210925c608af11662b663a219568d21162366bc9a6bf9aa2be5fc5e4c4a327985fcd521a2fa2f22bd0d39423c0b111e6ab82bf8f32ce698ba9790578cd5d4bcb065f45a5671892fa18328da5366334734be9a519a70c73b7617d23cd15fcc517d0b397d2bc66870cc13d4f1464159614bc9ab03c4c7284588708e52b43c4588e517d3d4c178c8f0ba9e25f4cb17d0b10f2604af19a79abea683948f1963cc394668b90cb1e6af8fe15e1591e4a10b922c28cc099a14259c66b3221a09514633549354e53842e43846e96a395194459f)))
(br 168
(br 201
(k 9 14 0x848518424bc946a0b862c25bc5bca5484354558c719a08f9755f48f11117d4bcb39562126a9ca1464441463e861541212b38c531c32c2946698a1923225290959d213b5650b7859dad5a5110c7063b5ab4ab20c71bad796f0355b52dec2ad224233561654374c8961199614b7aca169192b28831426a85c9de394648579ce5e85a4f30d5394cd0c737575097ad25d4585af1651461c2b48c747d7d4544847046e8950c71ba28cbd1094848f9aa1755e40e76bd7d23eb286dd752f20e71aacbafab4831ccc8ca9e2c49790d51c33c57559d2f1690c55e459cd19af2f2b786297932a5d4d197234a68cba8dd3542ea778778c52f25585096718a518b38c52de2eabc90663a220669826a91517d0a318e344d797960c5a5670ed1ba19a2e4d5485950b3b125f5650c8b861de6b473ad20e759cbca42baac28e828c708cd056a123342bc5198aba9aa05950915e4198e0d531d590d533429c418595671651aaac94a2ce60cbc8768d55d5090d5334a33cc1823756719a1b228cb495907396959cac906c28615672b2b2839caf172335754450d)
(k 9 13 0x798cc97521a2f20d14759530a30a1b2484a55d5a759c2ead3b1e30a5f5a30bab220c723c909aa1aa79aea12e97b2e0ed5d4b68b38888b48c35d4971912ead391e0baaca43823d651aa669e6c781ad43561242c7b4619947428c5e57d2da0672ac314a35d4d502ea474672ada716d2ea18a2bcd50bcb4a5d43b56d474a34444545b51d063a2a0c75b4ba8ccac28e9561af584b388e97515e3156d28d2f0a30ba946868518c7454f360dc31810c891e48486ac22ea0ef474b6a223542da5d5610d91922ac1a4438c928d1169c2ea76851921454cb0a322a0af28d0d3cd835bc3b43946eade282474475691b278836465969694519bb1b70a325c57b1e30a644da8cb15e909aa2ca1e28e8518cd242768c7856b4e2424787796f28cd511d23e24262996b08648b496d04356d28dbb63cc086256f376ac8418cb0d50d914686b1e3126556f5d421a1b245b4e32c21add8d294110d18e8eada51b068886bd9530a35e8a9714bdab))
(br 180
(br 201
(k 8 13 0x2fa354b786b4be8cd1212fa505753545242ea23d7d1aaa09e67a833266961524be81acc50d56d4b78bab323152f2de4446a99a0c5354ba85892f1bb354bab82beab28a87082e58919a18932a979c2a085d4f12123046aa42868628ef1e23842fa77996062b326390d4441e23d4bcaea2c42faac8f53148c85e411e58afaa49c215934ccc9753bcd50cb0c7182484ba9ce19959cbe991384312908ba97d30abc9deb0a3a0518479a68eaea394322589670af07ab5a629797847282bc7a9a61b7684ef5d4d50c48af1c2628cd0e71de62af28c9892bc7a8e119a6a8314a51ea334f16d42eae083aaac8cd34d195f40f330439cac8a31952b2788e52bcc51891461c1234e535670a1a0e72bc59c908cd34c385ab5854d)
(k 9 17 0x12f4359708881e24bacea682c56d5d58f05d4578cd2cea6b1e7992f06715e10d1623cc78a9a4c5752422e256448425c79a1ab296d65c14d142699aa2f25786a8af344b0b22bfb8616d292624d503948e956dd8588aca1abf8cc99688811e738d545415286a62798524d50c291630d0d4bc3346f4bf847b1e6d4d507a9625d4729751a63047291e3457908312125e4598a08f1e64bdc3284314cd02a51d23c79ace788608458c339423cbf9c21672bcf34354d67c0e99e24358f53458490ade03948f70d4d2c2dd863d4d2de584cb02bdc35341aa3454d22acf96f04354d624b7ab218f534cd3cc1fc4c5ad10d16d4446a94d56412e2bd650ef5352117d0d529aa485b4d50f1535c1262222304a6890bc686b3e24238243559262b7afed18c28262be90d5d5970f363c66407094211e66b76888f34359f01eaacafe584d50d50cfaea5fd0d445c356c14d2c2e1b1e10d0cfa42ba9aa10d39470a223126043c42da6a90d70c3856163d4d021acca22cb8385110d52c2a6b1edd91e111312cb83bd7529a5842ea7296143416d6ed4d3c58f0ef10d5856f28c4740cd2846288f072b82519e22ea304394b09463850d53429ab085356123c394668e114d5650d44406988b1acaf12e28dc30a692e47828d215bc56428d1d078a9a9086b5c333215e9096f68c5d48ea1214d25c534a31211495b48e8644c7b866d54d22cb17045643ce6948b1265bd1d29a7d815ea6ab24850d3557f0628a491d664d503d4bd19947575028cd51ea478c5534f11115bc4848fac265805790aa69a1384779aa0af3145d4a6985474f111d062989474fb58410a424b08ba94d3c4c514d3850d4bdab))
(k 9 15 0xba8ed474334694baab22eaa09aa1831750ba9a67a90d64d413cc146c185a8d9021ab2b825b46ab461626945f4d564cf31a517f34a6456d4443ec6291d21a1a366486adab0ab21ce3bc57cb78315a564c1fc3cc8f9a62c46a9e63d45f4e50c339cc567c156628d3055a5e3cc698fe0d339c7998e0d29ca354c528dc30d30b79427790d365590518d906698acfb061ba2ca6c99f64d490cfab22a4868d91833260c5142cf8d9564c89aa193306738565931a6798ef31d4d5d5150b2a5e1a63c4335615341deb297907698a46419a629deb0ade0c9ab25c8c91863122bc564c48c92954d0c738624c41a5e5789797230ce705e949354f503c96f29a1e2a494a1aa7a9da1da4742b664cc75342b2509670ad1ba59da115b0af172bf9670f564c6b0f51720f52b4508b91a48f354d30b91862c26084c51d0b39936254d3c42ca5852f063986a69da5480dd2855935456428462a9a23a1ba35462a9a659e20ad19635641ac21520f1624a5534ed57c1491426a96f2c276864c31d652c25bd790c72de98a3a070cc89426a8c998e528c3534ef5d521))))
(br 97
(br 171
(br 122
(k 8 12 0x25e31edda12698e51821ca5891f0cfa920ad34d214259b0cd9a6a589085ed654c4b68bd9a31822b28e860a4219b346698e12f69891eb78be860860b4e17f4748394212129669afaae817d474c134d592e40cd5d4a698a0c55d42ba5f4a69420a68f21b55929cd341c058a3aaf8c55d4cb0aca3a5244c42b2aea3a698a6949189189284668bcab22c55d464c13c45a46c89095d02348f3344ba928480de6292e22c66aea08b2845685093e3c92114227d59292cb8ee1ac1752ba509e24242d2142bcb46352334509ef5ed2123cd306b08b0672921bc8f0a11acd31211492422125e48b23c2da5f4a491e27c6b464c13542b2848cd0e532c19f5a4e52b40d53345a8ad34c5882b46a99a2c5095b4181334d30be8cd2b4e553415a5b4668fe0a13345a8bd12a11e296be85399a568508cd354d305685ea12484d30bd29a5f4f101fcad12ebe9ca334c55d529)
(br 182
(k 8 15 0xa515a638b51aa1592962fe63d6115d2ea304b912f31d1d0b5374584304c7454e705a8585092a29785a8d3212a5a3a0a35a54d0978a34246685085fd29334a58a3574d50a92ba314334ac8b9152a885848f0b335509454e10b0b3273450a5231ca89790a95342045c8a4832c59b32755292d4875d43042d5492ea32e2f2524549755ed5102fa4596a372baa9284a5e0b917d5851d262a582854901c4b32d4628d542431d310608d5054aeaa694214d23cc50d52cd29334ed11515946432298868d1519b2fe68d3123d6f0bc8bc9466883345a87923c5195a1160478ce57479334b3354e50a119a54411e629ca11d2f41e49498a23a5a851851aa25f4e532c0628a94a4a8aea262669da2ea5454d41c1da1f62851d2945d41c51d2d47298204791aa69750ba838aba204a10bc9424f8b3060891534ae9422d48f0a118a4f8b31ac51ab20ea942a6a9625209313e8c9292cccd354f1)
(k 9 16 0x3942d452ce54a40bca96644e54a54d0e50b954515072a3248431cbf96f0cd0b32f2be9ca1c22f23c42f2509c294830a5e4a134d213555d028cdd31c6a8e50cd1a639c3225e48f1a30b3334314afafabf9ca948354629a62e61aabcaea2f2a88629ca78a9a0e153472862823cb317230aa894d38411eb78599aa72b2a2de304ba8be9caae83554d10e7da2aac80ac91e728ed5bc5caca2ea2eab98334315732f2a88d30acaa2334e50d3151314304e519aba9e20cd18a788b98629165ec0bebd975334e54a54d4c415a354585b35441aa628ca99b34e5f57b02b59b6bd510dd18a2b5c510229c60afa5c5975242d52902ccd539411e65c608d5484ed5941a6314b29da067d4923c5e5295f4e506b1665645185999a19a1a2aca9215a2cd213555d0d919d1aa574e108f0234568f2599aa72a2a848a58ae9823442ba6284858f2ea2eabf9821a65aac22a20b51af5754b25eb08584cd2965457d384344bc82f666d2133ea48ae97b0adb2e5ec60a92545095f411a2d4cd242182ba8d1584ed023c5d5af66c5457b09511e2b490847982cb9ce11e2242923c8b52a42f2568c134ced0b097b2de614bca221855bd2f384c70574bab32312b08a10ac982be84aaa27385f45f55d52c5a4a89854bce115130a5d4ae8ae97d52ced2e42a22ba628a8890a925e4d33b424c2f2a4951173584b4a5e0848b5624be9855854b0284b491e66aba709aa33215128c4c8cb0a91a65395d03ed592122a4bd3040a96ecbd19a32aea2a25340cd68da5304a5065aea234ae80d6469722fa478469191f4c12d42cc688cd17554433434a68ab26151903b852c8f1aca134cd53c51d)))
(br 186
(br 182
(k 9 16 0xb90e519a47a222b415a2f4e507a8c552cf132c2e6a8835a7bc94b561bacd90eb787894d32e16f66ccbaf2a58314c7a1218a12e1d4a12a42f2b7862a1a354e5152394528d517c314728d51e4cb9e232e63c62494ade77b862821e414e4090d2a4628559ca354354b08b0ade7785e8e518a354394628d52f2b79e2d894626220e5fc1aa4790766dc302e4ed4f4ac82a498b628e82a4cb19b34eb7a82a580c092932c9769d670bc8b12b28e9490d54a57f1410ef97f3b52911d3861a694b36b7aba5a85346e91104b8931e4779aa0ad1dea6876a221263bcd519da70a90a6ae65bcef28c0d3354f116f2a27682f2afb2e5bca69de4782e676b4e9798e18e35476cd992f376cb97f03bca309732c839bb65cc783624bbbebfb560c714641d67023c9759cddb1e0a3354dd98f20e2be41db325ecb86c42c5790f51ca84b66bfb86b48644c791e5fc3bc868ac8728a518ab48bcaa27892928c1da4a4c72b40639292a4bd18a778cd0cd1466e8bc863aa2314ed1ad0c51ba2c50d395111290aeb861e2c795e23c28c29a3b4f1545cf41c6b4ca886b2e33229a30476a1ad9842460ab21da3954b0a08a13b4728dd545a74bc73cc7817f4a4f12bcc513d2961263582b4508b5156b3831d674f4a58cd0d64790734c0f5564cc92973c34e4a54d2f2639de6aaf62b266c1722d5070335ad4a4a49aa304658868b51827386a95929a5043050d3942fe47859cbf98a51834c8f18a28cd50d6862a52dc8629626588487a8cd2c5073c569047b660bd39416223a4a57f141252b39e22ce729963f813e298728cd1412927a91e6a85aa0e69814622c659da1e26aa5262aba1ba11e304534cd1aa728e74559f)
(br 122
(k 8 12 0x3352919f0589e28e8be8d9ace23d210e51da9499608ead22ce6a450a42d882cecf981624474d906ab0aacaba2ce4a5091c42424a4b508f1492de9789496932ce5066ab25342425e95d07f534cb0a6ad25741165ea42839e212129a4581e5090ad1429095e6a98a1694a43c4c116723a4a490abe5bc770a623a5249e8cf8a6bf8668608a09494246d1672f62ce594acb9e9091e6a82825bd9f05ca3a524b504996f284539b2ae8be8be8f12f40f223ca1073c8f5ecab095126579aa0d532a9e8ad4a5210d51672f663db717d1794a45043345ea52848478ab47d9f5a50734c32c304789b915d2c41aaaca96bd84c4cb0b79965255d2d45bc1728e8b125e2b6336b79965a8478dc8bdb9e839a6179564c14841fc3042accb0459622f65cdb941db75a4ef)
(k 9 15 0xd314918a0b0b56b78728f15ed514bc15203cb3e5bc5a91e629da8382b4b2989352a88788af314574a08bfa96334909a66a8bd8868dd5cc1b223cd515d2f2434f157c3745ec8f111196cb821d0d1caaf8fe30a65cbc8e71ca6982fe5a85aa5e41ce71aa04cb2a598bca222ba6585fd5d2f25a54d3942f65240f26e979484d512f4340cd146bdb3667d7f5745cd952f2a69e262818ebcaf618e908ae9ca1732de4395d2428a819531dcf5ccbf8bf8beb2a32a334c517f19a7d8284f15e57b534ef56439414b32ce51e21e23747296f34c56c63cbf8c75a4b79de9e8788e51ce4446586e909314a8a1a0cd336778629890bd59cf11b218f3c428cc78d93957917b0315793c5671a71e2b9aa218a31c568b3b2a90a9a98816a789961e23745ecb4afe41c8f8d91c41da39c6c8b48a33c44f0908d959c32ee7af6dd85292f0bda5e1e25189e23c658fea88be8c72c20479692fe564bc9426a9e20d5424355793b4d3052cb90c117a639ce20e50429688b765848f9da06b14626452a9a4bc1463a8cb96a659e2548b796118e20e32cb90cb484548b48b798e28c19b5748f2de5a8b48978a32de639525e85846396f23ccd0ac9692f42f47514a1695ecb9a5e14606e21c4796a659e20951e4448b50908b55e4b7ac20a10792b24794611e908b573c2e65fca347c56ccd8228bca9abd96f31cd53bd1d)))
(br 151
(br 189
(k 9 15 0x16d10d2da59c5ccb6acaa0869d6d08f1661da394892e6b2a620b32346282de72ada5c53101aa728579ea84ada19d425655041823c5811b23954d52c070966cc813247b72374629ca17d5347a813277982664a118a435a30b304c88f2da599c21827aa12aca2a078a62b3811aca9792fa6a82a5b9131302be84699a7682e5672fa738cc9deb28b38cd1972ce6e8988d521ad19090284d514659caf212628c111d29a334609793bd5948439c2a45a88f2cc569ca3056d1e20f12bc7298a19a3c4182dbafa7788e854a1a454e10728729ab5bc8f0e11820672cca69ca558b91e2588b6898b625e54b039c7714e548d58a73847798e03894631460a1a0d52cc56868a1a17d2b46a85257d1c56d0be96211e5e98a728d90435955048a91d385095a419aa485bccd314354be86a8e211e0fe55966728558b398e3541bab78989563542accb966728524ccada604674609892de2e5313b5651592ce5e4b68668dd19159cb4b2a17d2ac5c98a2da6746ad950e1644d517d0549de558b90b31de63aca8e86a8645593c41ab6ecbcab21aab6b4e1a33225e5596dc3c4312dcb4eb3a9a0b32faac81cf53559704ce96f6440d511ed39b332e598639a75356d45551)
(k 8 14 0xf11b94341c2848b0b4a535c31310ef4744c42cadda3a388425312c2d294d6ac5b4d1868c68d6d5851d17d0e55b53103556d1b21b2b0b465e54d52c32a614b693d1a529abf8c75a42dae18f106a8ee374438a68e523a3fb4ea8ace0af71c18a5349777c63ae608eaf2ac965115384644ac8355915043953122ab68c897d30a1da3957d18eb6898b0a388638e50fe4388eaf223a90aa2161474729311612b22b21da3c561624c511530a23ab49c218a098b4a528d564421276aca39417132a2859d30a70a2aa8b5607f5fc23a708262c2beea88c56ac0728d6bf8728ee29d6d077545a352c23a45561062a12ac88e8ed072ad262847569385ab1591c2594362605095b5a35cd6f))
(br 131
(br 174
(k 9 15 0x644524ce991334644c2866ada17d70c11634c772ac5f47a9091091a4304d10b519ab691ecfb463548e8dd1ea255c30699165f59f19a35e2853d0315cf212cf814245878845a52e789e1ba4259f07889e17c8b146e78d32bdc366c08499f2da458af35478862862ada9499ad5afe12923a668614f50ef47521090b2a1ea73c674dd2f2ac85858939e8e87057f10e674bc8d299a4850909493d5fd6d66c0e219c43a3a4a45e41aabcb3a1ea3657f5642fe7a96d4f43c4a888e9593bd2168d6f01222d56f2bc615990598f2849c22de5846e823d9f2de8498a1952b25b56f0f52fe34a624b69bacf9a6b380788d669afe57819a848af314354e11212ce16d15e3c88f3549481ba3595e23c509e269b3e2e2614bf8167314a36243357f4245fcc29614743847a8cd9dec0819a9496a18a51adae7ab60af1a71e4479aa5bc2ce645593c46045a96d4a416a9e847a3a0d9474b682ce7898a4742bc645673555973c6f0912423345786a40af6c4c49ea50a7a1ea1aa1822b4f516a478bd18a90b820d919a484f52dace83c4d51b23d4474c08f54857968c27a4856f16718a7882ceac9222d43d521354dd12119a1e24889911e0e22cc59c6c8f2484669aa5940479aa5f4d3484f54257b)
(k 9 15 0x6682d5672b22ce2f62ce2c4b54a56d3d45b43b5312b2b2859d612b28e8564f10ca8ca847ada62a52668669aa33667c6256f0b50cd2cebe9895f45c961384b50b52c26aada070ade5a9652f698b620af19d3342f6a69aa5bd5919f5b416579d7f0d896a3bc6c823cb53856f4c5a34f42c25c84259f2de12a2de66428cb3afa5a95616a5c8b0909161334364578b54f4d53842d4669de8e860909036457a7a335a3212e18478b11aa13d262d19793045642b23c8cd3550904686f13e22cab11e5aafa2822825657d01b47134cbd1aa2c5b14f434c58a9a7885785e9a62c429a34c6716d2b423cd533419a59cd30af15a2c4354cd08931269ada848212b38e22b40cab3ec4ace3356d27a5aa5209498a27a98b4659cbc8988d527a08b0ced1859c698b15b5094a59d16d0b5182588cd1a33365b46a83bc6916260a7ad88cd83365b4b51b2305676e42d46096216721c58a12c4ade7aad2042460b467aabe262564346cc9792b28e9de27a2fa2de2ac5c8bc949354ef474346ac878a62a68af8d2ab22b2182334af95b5257d15b2ce9e85656f1bd2125657d594f55ec654bd82e4334b78b53551d3bc7889484a44799f5f4d30bdb46424d517d0698c567da332ac49eab481722ca2e4ac85648f1725eafa0b38bd2653d4a4f534c5486682de6691e8e8458ad19a0b915a4c9a67a9dec0a421090a317b59d6d3b45843056f19a3461465a573057b9e5f466af62b23342f2654d10bc9a25b4b3b4ebd9a35bcab0a92b23642b46296f484b90bd8d92de5a4b399a122ac8b09792de909aa8e8669211912ce36490ac219a4846c9aa146364f153551))
(br 166
(br 168
(k 8 13 0x474988304bcab218e4345f4869821de6a8b694b31e18e77b4e3387890d0f163c6745b498bde2dac79de1cd5644351d57465559156c88dc9192b2b6b8e518644bc94b63c19a31486ab207290d1a4394d1565910f10c8b460a53c5955656d73c8f5ec26247db12f21466681de1ac29b9e5e451b4e32d595cc2f65e4b9a3a1732f23225ccd569c242d1996acabe32a2bacd869c78b2abd98f2e62f665463dbd5e40c15eda70c88d38f16557b2e6e791f5642f28682f651b2a5e4f14c430ae798f19137a3b57b5b567)
(br 165
(k 9 16 0xb68314af169394668728cd15e568ac982948359e20624b69193c59f3544b8254384639aa668f10354a138478916d586683d47086b1fc6395a3c423aae9152420ab5a4bc96d34e5fca167c639e26a9a612e0beab2489690b69aa3c45ecaf97d4a4b4b465e59f3942347a8f123215a6987292e0ef12cc73048f08e979262c785858f2ced781aabdb622b61914a57b68dcf056494b9ebd86a88f262c7b760aeb9e395670acaf65f4b698157c08f57d812ce4c58f69c11d574d51312da728c095d1792da6aaf62b21a34a44a478b86c0ad2bf8ce1e22a42b698a521153843145b4d53c45ecef6c4156728615bb17d0e11de948f15fd5906a9c28eaba16d354768708ed0d53c5bd0b3a525f4e55e4a303148a9621e4519560ae8a9384789560a93847a8ed1592da2b25b4c51523d4f122dbd0d522a3d47686a9592625b422c579ea2625b4c53c5ab0339de3d478982051b3e2fe59d694a42b2b48ac83cada346af8a367d7d394cb)
(k 9 15 0x1f6ac99d2da60839c7798228cc708cada0c13bc6c8d19caac9aa4341e2ad83c55b2ca59c5f42bcf14c461415e6ab46acaf690816d77cb38efaf2bd81ca789620f110d3956d19d2f27ab3e2f667d5f1892f619f62467cd9af6b68728305b36f469af2b391ef183623f89711930451b3e10d1aac7819559c66ada564e50f11ca3d47798247819528486b2259cbca3a18a384778be9b93956d28d7b6ec1cad1872b560ee0e568c8f67c6dd731731951b162490b3eb39960f11ca1aa3c48eb86d99910728d634c1cabd9461ea58b3e2523c4568c14a4b08ab1aa3c43399a11d302cea7a18933657dc30d5182bd860b66252354be8c13663c59f565a30cd06695919c4b9827dafeb484a4be99a454c8867cf11aa7a85e5a307886ac509c23bca36441aa708d91e266afe2f267c1aa708ef1621c23c4cd5fd5b0708b10f1484a10e11e2364cd5ec5fc355890354638f27086a9e239caf07aa3260ace8e870cc8b9e30a62465b3e0e567c69b3616777c1823948691ecf839469b0a5e467d6769c4341aa434a16446456773d7b0c88c15ecc08d185eca134cd581ea299422ac3343d4a10f52c48f305a70645ab67ccb57c39a5f41e22bc6cb9a5a5b30699623759b67c1ba334e11a60f13d472982033922e78e78de47c6e9aa1c251b861ce39478828cc51ca948314f11b22fa72a1a3126b4c88c530a67491146365cf0f547c6e9aad5859cf518a394386c89951c323c6885e4a119ad18dd3546541aa578c128466a520a33950d5ed7f5655d)))
(br 136
(k 8 13 0xa33342645796a25272aba4541462bc334c5434a5a6209eb1eb084797f2c27099a2c419538599182b3ad20e128c2f65bc23d7f384cd0e70b509516a1322d5b3664e159d5d070ad25042a5650cd22a5a5610b38479a70d512ac4afe5ecc09c2aea961a70e1146278bdb76b38c78604ed2bab3a96a8a3a0cd5941953850d0b79de8ead21661cf37486aca3768eaa217b3ecbf96f0873765fc5eca8966caa2a1a7644bc8598c2b4e17921a5187295123dbb5ec252434b79ca47457ace0e11de5a8d90e133437a5a8c11ca3657905c9322bc524d52cd7f575590cd0b32f22f65e4a0ade2826a9ca1521c28682fe62941156b78a49aa19a504aca1a72ad214b4f419ab4a920b35ecb7ab28a82acaf21a5243bc5e45e4389421c2b39222ce728114e115a2cccd3540af2cd7f2de8aaba146376bd96f028dcf5ecb7ab20a316f23a3148f5ed4b0b91b30cc9a71da388b35ecc7b9e1795ec69d9b5bd675456d)
(k 9 14 0xb3ada949650628d95640e12d4668e50ceacaf68a83bcb68f54f4ac83d5290cf90d474b6a7a2ca21a474b6bce3aa334f5565a30709663d49483846296619a7aab284ad222a36467cd1ad22d24748aab24a54b0cf916364bd85199a0b51ca365594540f26c8352665c359c16a365b3674d18519baac857d591895a56d4f4334518ef0f89496645646691f34c2b2388f53043850923c28c608519e2688c88628e159c668cc8d318a39e77ab22ce1de5e559296338a31e51d0e78f219d68c5991f334332e1a7a16730a788a58e79e2394b319f2f6bcab21466a428ccaace335094a55d0ac8478b908f3c434ce7474b50a595139cb78ef14b11d484474c0aa276aca16f2b277a2a22a22a22a3b54b1154f56d02d4f15a428d5115f2ce9085c8629c208f2d4f152d1d14b10d1ba45521564cb0644e15a49095114b2fa8a859cb996f544a5aca39e051a96c4979336b384848f5bc384a4afeae81692cc6715d2a25bc8f14666817f3c5692de59a7a0b318ab795f2fea5ada18f17f6ec909793bc14623ccd2ce19a25451b22708668b48a34f4625670cd9de90ade23234cb68699da314254334910b331c5186248f2fe5a9c2a5864460ace374b4b125b4be8a352c3bd2119aa88e787094b146bf8625215bc2d22d46cce78a31e4e159d5d47457cbf97902d4b32f2849a50d9454519215bd5935561)))))))
(br 87
(br 183
(br 207
(k 8 16 0x6b4f5252ae9410ac98a34c5e4ae8e115d1a2ac9962ac35870946238299a60de1a62981c28e96651af6bf9aa0bfaba14132c875649885742acbca3a3557f06a8ae88b4745f28c5749e9150bc9466a99670a220f1212c496d0b6a82424ca9c20ceb46654b69c23155908497913d3856905b5a3212468b697b31422ad19092f270ab2bfa5e0ee474a08870c509e91d12c772ac2da3f88732c5b42d4bc931384830282468d335416d424d34a4f502cebd9895f414159c8d5b4f51ba16d23434d414f426468d59212ae9e22982525741e446a42629aa0f531411a7a8dd27ab69e2252179574849aa7082da5744c9ea2ea9e9e205e88d14a2c4f11316ac1c5a35b4e515d0c52ac5c9293847f22d0709e94122c11620cd52527a88688697550411a9088716259d5d4241fcaf8c52ce106bd8d3564f3)
(br 227
(k 9 16 0x64c588a088eac20d19cab691d5452f02acd14543d55d4f41410d5424e55b45447a86a9e28e93d0354e11ea978b71562cc79a2a3124a4ac8708b35841593548e9c28889e8b32b283abae18544e10b093d454428ac9293947881028a9513847894eca86696d16d23aa8a8232260c60ce10d53561aac9ab2083b06558d51e28eaba5187981a65b4c4b2a9e93119312f32684a82b388693d1093c41728a884981474e15842daca9a312f32629c4bc798979eacaa2a16d2cc5b96116d1c22cd2f0d53cd0956441c354839c2222ac8c49831e28e8f5574b50504caab221a2cd0935441cbf82d52f20e2fe59ab2162312694b698f346a0a621835b4628b722c55a5e41d093948e82cd09051a1a314658388cb1461465998f3556115d15932a63cd5086aba29d1d444141166b69ca2ba68d3d1910c518c589814750713d0d290a585950b6a1aa086550d22a475094bce112912f394159504f325e868b695f4f435497a3a788212bf9aa27a2c4234a091d6944749eb1218ab6a0e7aad221a4f427a1835fd5d354f50565952bac482b28691d6545855d6acd19e29086455d15d42456589159051921109242ebb86aeb2a0d1ab24250d1414f4f30d698923a7a8d51ca4f43228eaa21095f49e91d346ac8314dd1ca23432a565210f132a949aa18a8eaba8385b4ac9ca2ba2da6a8ae8d1474e14457b)
(br 257
(k 9 14 0x1ab594d78d5ababf8bd85197b574a884a4b3146312655c35b5070cb0d62dc5b46e94b66ccb2f62ba16d2cae1af635afe17b5945ed5d17b4f42ea1416254b6ad6d41c41c121624b697b41c5b52f2ac52cae9212a2658ee20d671dc438964bc7990632c6312f20e3586a8e51ea2625aaf21515b44f4f50b38d612f544b31612a241a3a6883c5b11070ee2dcb518e5ec12f66cc7adaa8a8216741c658f30cd336b68b392120e8eaba0dbee27a28272841d5d0a095d41ce51213cd09034d7f3551d1071512ba518b08dbaf663c2dc5980f294aba838a88caa2a3864a4caaba51b36b38454a0ada2125051d52c60462515094b36aea7a708838f309e92941c798ae92915d14152d071e648b621e61672da5e5412624f494a0e5a8262d599b6248ca427a8de1e641c15175c3d5ab4bc7990608c9ea122708c66586989789ea0e7885191d20e10d6ad2f3846b29c32c242978ee0e55ec908474aeafe2a29783954b34c7716d2a24842a2988e121ccb12c5382122d52f1dc7985ece7a5e5387a8bc9315b4a88544b0a3a5749e9c2839062824843c41f94e13127ab691924227a4c4909655ed7f1ada3)
(k 9 16 0xe52123d45d4cb0e12ea3d43d5832dc614ca8564989093946285a909385a50394ac96a425a35b41a35b5095452f04756125e78860d11045b4634621a4f593564342ce9954348eb5664d692a2979c21190dd54469ab21a67a9e65387dcd1aba161384346ac91d6744f48e872aca9885a5732c262b4a1313946a8c50615412bad589e98168cd315d0d1ad25753d385c11ad33a7ac1ea94828d75504395316ac5a58f0c508ead2156728f14c5a35b434635462aba282424e52620c512a558d51468eaa2838b09750655515858336252c33a9796119d57439ec8a82e18d29cf1651ad574ba8978d33a673d95424594584979651aaca8b293d50474c355c35755906a8a32327885046f4dcac234ab4951654e1475930b492174ce1b1eb38ae90908eb2a42434dd76943aece8ca909362b3a322da06756d382b4ab2484306708f14755d1152ca1ad764e292f694564949313d423aa58cd2cc2ba7aa4213152c90b6284b5615d384699190d51c24bd9d32a08eb2ad29590474b2a122b24755d59d1964dc306b08e931694b68f54f44c54b04c4b76940a11fc2acb72d56d4bc90b46bf870cd18de1c31a6298ee2ba3942b21b9c23585384256714ece8654b28d535659afe798b4890b462ca5b4a8a122da2ac6dcb350468c4849e9a216d4c5095fc362655b708e9e23cc7a8354f11e63950914d670ca87aae664cd190610d10d5a49e951384262629513c46b29d2f0ae96a3941561acac9c23cd7f05a95d384574ac995395674457b))))
(br 225
(br 121
(k 8 15 0x3ae1595857f1291e2b394e1dc3ae67d7f2ce2fe12a354a8bae1097bd675ec531672f604a9aa0d5374990909aa7aaba5042426a83c8873d5091dc4b1412121421aa378504dd16a3544b17c539461592babf98f0951aa1fc1fc46aba17d2da6ab8ebd859c7717f06aa1219f354574dd264771411fc3710e2fe1aa31c908990f121d830f11aa7bc3faf6298560544375195647a9324247710e1522ba424c51bc09e90d5647a932099355091dc3c4314a0ab24246f5ec4b2cc282788a08be0c55742f233ec4aba505931796cd5d534aea1a2e5153145b8534c51ba8cafe058aba5e47398a2dd830434dd18aae80c5574f11dcb157d590c1a82544534a8af2988348c4ada544ac95d0b5505091ea14209486e469662f2574f51790be97f574bcabe2a28c8a897512922aae98aac817c3b96d23430663cbf91a464b30575691223c8a3315093548b)
(br 122
(k 8 13 0x3c8a66988b41c2b2978484792ba16d2c49095d0994746f0cd1ca424baab28395608c916b4862a5e1660cface60cc7a825356d15d29a6282fa5a567504d341cf1019d312b6a122da624468ab67cc7acea086293e16d21470962b4a0e9485646b1661c20e11acab5742ba0d65757b4246d10908b4fc1ac41c5b95620e2dc8b574910d119316eae8a0834d9316e84aea05b8ee458d30671a259afe0de1ac234235092cc06f63c6b2ac23a574c51c22dc8b41d6916517f17f5949eaf60c522c2f4568dd4257502b57542468ad20c19892f6628ad97b34d07014c4b34c5588b5fd5d484d5)
(br 112
(k 9 15 0x72a522e416e638b90b38ae89567c77354530425670849aabf8ee2585745751129ab385a42542b24c8ceae9aabf82d529050ad215a2855d355071ac0bf9323b81a2bf8995646b3540ee4a8cd2dc2822d48a93d29a3b8bf9510428d55a4a89595ecb38d6978345692ba1a2424504ae84a8c54746f18c5ec1ca448d52b21b84251d27a27ab488eaa209e9aa2d48eafeae8de35a0e558a682555d19a09eaba3c837aba4255927a4689510919cd503950d172298d50e723a354668ce88afe2fe5ec08d5a4a8b0618ebd8a60ce264a74bc27a9482daa095d1594248d13217b16a4c8951ac1e42646b12a379aa2e5072cc4741c410a21a7391d0dc6b0ee1721593950d14d7f02ba5e559212b385a8ac95f5a49fafe299aa079434534868ee5b8b084759529a06ab82e3ada4f41dc355c75856908aab2534564b094d52c425695fc5a45a8b6a826042da474d502b23b91a29d694350959d2f09e94d59c4f4a69795fc67c0d567d290b34f57f0ac91d5fccd894856484b125e4d52facfaceae859c915442544a4c50b94749e8e503125f59d59d9f31e23a4f57f3556941c8b0574a89693144aa3a1414f42551d5f49485b4c516d3940b12a25a4ab3957906f10a31c5a58911a475950bf9674341ca86b122c419a94b0221a8eabaa683952921a2ba4358901acab66486a3a8888a8c713f14132a425694352f0ae8cd179215950c498331e306b6aa20b495d43463a3a8498a18132a9e80dc6b474b506eace12f2cc810978b11e45748d4342ce688c78d655a2ab082f2655512ba4a8a881bd4d5744594205097960c31e32aa6afebd86e15d534c797911c6b0584bf859d512fe0ac88ebfaba212bd8d64c8f20d616d454565091bc8111a22cb3354a3)
(k 9 16 0xc51ac12f5446b085132379aa1692ba4857f25e5450d18e0a94444c9511672f215d5a4c52326a9160254533557f026521122358b941cd3059c5745aafe6a8d617f48429c630ae899354be8d683835462ace54410d4446b0b6a52354535fc18abfa5e15d17f484c52a28391601a6e7aba5d4b481e4b52d2b68673557f062b2a9780d53155d484a8a0e59ab20de18a3585a52f1323048395122c5fcd34c40a94346a97550429abe92f0b30314ca97d5fcce9795754d4a40a116723458aba5e4a307f18a1dc314b34445fcbda5e8688699d15d5e42ac4582fe35ada8c9a205ed5d234a10454aeafe698ae941234992ccd5564050adab4a822aca884bcb308cafe689aa41d091292a202856d50459d092fe2825fc5aa22b4a1a989ca27a14614e5aa3a31415d1a2bf91629c31eb69610bdab2bf82f452a3abc85fc8eab2688c99953125f4c5232bf9912ce4755d28d4d15d15d2825980a33146eaea0a33157f5750908c9661a6c981211ac712ac242359a62322d2132909a629afe29a544a34742ce2ac45b260d32445e5210ae98a5e41215748491a121574c52cc242ae97934c535fc5345348d0429a216617f0dc6b574c528d59354262474a695229a629510b3a3a0caab2a698a1674755122c2b25842feaca9a628344caa3aa8946978ac867cc1ace63d410728d50794a50917b2822fe90ab2ae8242545951b53466455d2f2ac8bca62a68b485ed5d56450431ea0ad21aa5655d5b53d41cf1))))
(br 99
(k 8 14 0x3145eca7033eae9411dc2d25a8bd929326ae94159d590d3146079544b304a43c906b38488ee62a126a820ca8b5e03145aab2379662b22ba7992f20d6739c19f2beac862a12ae91d11d16a31418ac996d0c528cd558459c03c9aaaeab23359315d1512bae7862b5e518a75342beac8af8d314e9e8738b11515050d0628a75754d3cc3744a89313129a62815654a3aa8a5e78859ca32d22d2c986695f0326b3906d7aba0d1435512dc181575af2f657c27a5a88a9a21ce434668b51562cc9519a28c86a3a35e67c5a8d13555d59c53a220b71321151ba334956055d021483166ae8b69812d28a88e83c9aa11d6bca3544d114ea68425692a20992cc5ec8347c14620d690830a62ac51aa2b38a74bce1)
(br 85
(k 9 16 0xa094231411aae85ba820d12fa6a92915d2a22c50d5e416e544d109911a3545886a8b14a4376cf9a35f55d535591832f6252a59514c42821af5057d1aa838b49312825452f424196a6872a0e0e510910a629464f45748692a11610928d07196468628ae862996a6884a0e58b1215d0e54f50750410aae8a885a89110a3355d66410a2545aad218a335511675745e44c82d5690cd574715f507062aa2a6859cc99460b559c2d416a68946c9aba2fe306d88b552c2dc1465747931465ad2b0a3a2ce332b68bfab22c25fcb6a121962d451a7e29a56441af63060f22c25b4b3946d885b4a529a1794746454d3457b5445645c8a11672f24892a362212cf8da2ce1acb52f668833ed9afe0ee20ca08a15ed290774fd5d0a313f12927e45aba2c22e54109101ac6d2456d3445a83590d07720e62a12b49aa16d212b48bdaa222a2ce2f2a8a3acc829ab68cfab29f8a08d1212b4a1a2e659c545835852f3845045055d0baab21596b4689095757b13d282425690a5034c6d5748e8f216e314d148415d2123356914b484574b49215d4d50c0aba3446aa9a0cfaf63c8b512a3345eccfa9636e63cc98c9afe2123459f18f1a2bdad216e2f669a428382f6aca961091a2bda4297afa1aa20e16d424d55a429a65a96949ea18a2d40c5162ae8d15a41ca3148eaba344a353406e35848906042a42244314371ad7f03146b5fc2ba6288e518345b10389a228569046aba3452119cd50a08cf97f5645451d28c0e2314469aa11a504f51e41dc18aba8991aa4741fc629eaae94103f89618cb52c4cb068a8219a2961a65ecc4ad2be894941296b69ea1a25454d0b694b5053d1592da252346698d1adabf8a899f60c6b44a58910910912ad68d12526aaf6aea0e0b5212ac843509282b494d11d2125484c50d29a62823e59d7b475514bcf1)
(k 8 14 0x27a5a4e113d22a0b525e574a8a3a25e8a9c220e3cc979ea5c823a688ae94ea685446b0e7b0647c2f916167314a890697816a46af60f51fc5aada3445ec628628a75b4544a69a25181ce2646b5ecd30b6b3e68c2dacface544b99168381622658956429c4c4c519aa68b685a4baa8298a7a798484dd1ca4f418aa68a09ca2d53105aaba15d2c52115f5a4f505747f2d27a823e59d69584ba96a8e99678888848459cbdaba6282f6acaba72a9a0a733417b574baace4c4b50a099672a7a16953411a20c45822d5b08b59d9f5a50719f3ccf54a447c3cc5b8ac8688d21bc9092a0aea0e2dd2923427c4a8d111d3c49521227d7b16a4842b20c20c3846f28c73c2eaadb3e16e2ce839061674bc384a897341c518be458534bc9462d41ea3c8a35a42be3155915d3d52132c2f659c4716722c29a239461672e64582557b34d071acd5)))))
(br 67
(br 217
(k 9 14 0xb284a4b56543cc888e5574374789f61572e4332a5897a7e9e83048d2ea949da12a3745a8ab9ca0cd14b1622dce54a54d1671725746989782dcb55853f1ca9e8698a88d331c2aeae9728a8658ad21472a9a41c5748a8e5624252838cb234334ae8b505baba535151ca58855d611692ae868c71832ae45472aa297ada7087885d4a89e2868ef0ef1f68a88892f2ae16e23c4bcf10f32d59506052918ea6858a221672c4f35744bc5b9f666841cb31722d422ab09932ae57455d4d0c721a395892c44341025aa2a3952f385590baa1a244166868dd1672e6594ed31c4f4b289785a975394788f3435691791da0a69e2ca8595513b5674845b4bc85356705a8c759d6d3b54b08695234c1e2869652d44a417522ce51e625e78a1abc85c54d2ca16533497ada76aae988768b70b28b28b6972459da22a01588b2cd0d394b70b32b557052c9496a544b28a49892a2595753b419b2ccc48b15b4e541c06e90d2daaca2a708f10b2a422caa4823c5c8f15d4b2aa27680b35650d22ce54bc11a625952ba594ba95116d2ba0c75445256d4bc5b4ae85b4a88d2bab120a955c23cb3172b29da2ce8a9e68482d515242312ae85a8c14f45a42f2ac8b105393e624d355c2624857527a5350706096d55c3bd751572d25754d32c979e203fad2838b9869aeaab85c8ad1cac4879831283ad255d6d0d15348d0c4ad219aab815a3faf2ba93d179534b14a4f5)
(br 227
(br 183
(k 9 13 0x22a14223a989de0b49522ba5aa3a12f2d51538430455c4f4aea0e698384b51a65985b4f359cf509e931304ae8b091118266857c830b32ce4c56d2d4ed090ab2504504464f51c259cb0aba12f1e68484bd952baaca2a16a334cf92119f19d5a460cce8ceb4664cb556420eb4a629e8a13947a9150e54c432c9f15d0f3454212ac95d3d4b10a8b0668d2f11133e3225f4c1b621ea1ea395096243b5615056d2041111e655ccd2ceb68e50988ed1c23cda33263953d1891a6059ada84a0e55cf54a413d2ba5b4b5304544574262aca3a60aae15d27a5096d0469ea598b49894c5070504cd27a2956d3cc2c22ce584d1aa28e93d4bcf11890ae969645111694bc45465428ce10b4a5e48509624c2ac22b25b46c4a0aa22dc2c2b695f16e5a88e92f0f11e6c4884ac2b484255955d730a315132c15129ca32121462dca88e169c65ac20b7424f3042470ac221232a8ead2c483954123ab6a5ec18659570669c2394b768d0d)
(br 225
(k 8 15 0x115334ac8ae84bce14550910715f0979ca5341de65d2f47441cf55a42da83aba29a1e629a624b0946caaa2c185a94d16d3cc0a3475514bd6703347aa9a575910caa3ab08838f3146b6aae788a6841cf529a1463cd3d5a4312b3a7e16d33420e5a8e53855d0ed2e21ca3d4b13362124c4b68f5625574a403c99a29a72ad216d5a4f325e17d66d570fb097ad25458331e3396605b59b55c55d5b19b33e3cd676241c25b92f1e60b71c2cdaaebe83cc2a4424b69ca3cc78a5eb4816edba2aa8b064589794d1a22b4ae95105b97d66d5702d2574e51c2c19572dcc783cc97916cb9660f12facd98305f52f55cc18b6539468681e641c5b86e5986256d27a2ba4f430442ada5a86250d11116e41d1d10722264c79a7ad284450d0644cb9e2b4a5ec185b8995f42d56d4744fd3d65412f2ae428b738479a2a25e41c575573d48b0f31890b55f51d22a2fa09e942b49812ae5b5071e659cf534cb9)
(k 9 16 0xb54244fcc492f16a7082a425eb495727e5aa3a0cdaae458b71968a8ab811697aae5a9da1a67a9720b519a708fb15d27e0d366cc4aae7686586b3952902d4a8a3a65828ccb14ea68ae95141c22ca8a5e0beb366586b2e62da988fb55cf11830adb1260d9f0e112e1ad4745844bc435616546554d60c3851d2c23d4b914d4a432a65c5291626272a1a0a316a8e9e2c48ca83c477a3ab08c1a0e30697afadb8be89790d22c8486592f20e728f11a6cfad20b34344b82c2ca8b98cc9c28e8ed2e4042b2a28d69474f10e11963cc1da4257330651a1adbaa210d6c4a696d1e629a584798b096d32e97b2a0b4a1ad188690910d1e28eae60a366d676253f77c67cb095f02e4ef326c18af92e14d20eafb3eae8485832e63264baa22c268c1511a629a4758924422c318d32d451b26b3a7e1151ca4355913148419a484ac99f5f4b996d66c326ac87aa421212b267d7d2e60c156434d9f5b59b2343442b2be822cf522ab6a1221a3c4fb1c11091eac496d2beae9622e61da5ccb90c113f0d1ab26095132cf1474604544689815b4c9845ae60f51ca6056d3261f6b98c616d5447890d65d2f55da7)))
(br 207
(br 112
(k 7 13 0x2964c4e521208d394cb05898911a728d30548689ca334ad0cd2c52908a9460a32cc5685196272a1a31d4d02d54b282cca3a5a8ad162b4869aae1412d48489e9a6b791e16908b0d35751d0ad0d3575412d4b901629e96a3356921216a2b55d4a5070869ca4542d434c5198e4341992d55d2e51d44408d2126ad69434638638b4979435570ce97913d41deb0c1ada565a35bd2f)
(k 9 15 0x1673c4948b7a5e5341e65a8c11220ab9f63c8ab9071e6848e52cc1da394b51223044b9961da1ca8686245bdb141c2ce41cb3534f11571e65c916f583c4848f522ac4886a5e1833c42e4788e552d071150f121a98949252abb2e0f35bcad83d4cb34e238768f11ca0b13c45d4ed53488ace2b608d1ea4a4b52123b47daaecb8175504b519a768569ca0b32d4b91574a42cc504bc82954131298ade21222c714e18e519a598b11e4948a566d673c5071fc166ab8534ba8b51ca7a84fcba9e28e9960b53b472822c5993e212589e28386e84f8b13d42b441c9f162848434ed0ba99678a3a3880ed22c16d474f11ea394cb68d5703128eaba524625293b42dacc8c1212788e541c8d57c175395411f625e504ed0504b525e18955d0d29a788444b509785b56f41d69504e54c414b2ea83a8205ca9623d072eaa08798c4aae94ada7681e6baa620f3625414348aa12175242604a09493b45346145a5974bcf1474a90ae8c2979474cc82c5592ba2ba8e9827884257d2b2624e5052822cae9827a9e2a69110f53cd190479ea08eaea768b904c45b23c474b93d55716f2b6094b4ead9c359c17d2da5c9ea2a4589151ba3b82da7a96a1ea454b923cf30a11661ca2cc5bcdd4c431d1d0cd2e5110dd0262a097a9e8dd3c4059adaa0a1208d2cc549570234b311ea0ade2c5313948e84585315d23c26417a788574ac93d264b922c4796614d252c488d05caba8e8574ba972a09422522d2574be8949752ba2e416c8f2dab7a822de2e51d2d4f541cd3))
(br 182
(k 8 12 0xc73cc8383cddf18eba86693d25e9f886ab652d9717563c14d4fd8f32e16130452d1169c68c5d5972dc5d423a788b552cae8728f516aefb465d411d2d57565d6932c6acd185e59752caea0eaf81da3951120ea5853418e768e544483a96d398f04355117952d4d0ae94b1fd070729751f6b49514bd9b59c09797516ecda3ed384a486886a123ed7563c66cdd85ca5e25e5d4334f1524a58638b91a52ea474f10f11ca19b72d7537a86ab204f9895d4ed1753d52965d57)
(k 9 16 0xc4aba0e5624cd8395295354b0b91a6252728948b3ac29f8c74f45349ea5e2ae2822ba9e9212ae5c85a4aea0e4bca69573c44fc41c694c4aea535692ae94855d492ce2424f4d3972057cb15752127a534f115729a2424f8ba8e52c529604f51690a0ad27a8cb94b2d2524ab9515943b47985e5073262faab9eaae8c7837551624bea2a12f24231cdd055d973264f8909514bced5d434ca4951023d492cebe9ea24231d650568b76bcc98c9ace57d5d070ac231c5ca2ac082523245b9655d490aae32e0ed594a0aea1a6544cd3cc594b38a88b9a82ba8594f5485070b4b2e1692ca64ca89751eaa092159c1bac49491c22c23c55155d2f655090c99a360464d7d15115128c544e155c9f82d28895725e28ce10d33b457cef31c5d4ae96913f3565d45a4baab616a16e32d695ccef01f64aad2454a918e2ae2aeae96a7085e55d33230430447cb5068aa2ab9162a231c833b4b906144bc9518509514eca99ab49092ba544e10b08afaea9099927e2beae810a60aeaa89da868a88ef1812e65e4b3852cb3916b09572a215d52c2d4bcae62d2192abaa23bd7532c534ab83457d2325d5613045a4535891de2ea326bc85199559d514bcf147433ab48c72ea2ea435df0979935a405ea1aa896977db75cc1075a43c472a5e535692bac48aeaf2cd9810624a6b365cc1c23c5894bd69302db8474f164c34ab0839478b129783c4b564d3f59c23c5e5a70baac20e116e9fb0acd973078a3a5f4b28e50b911d1ca78aa21ca5b88697d3859755c111615992ea30a55c4347a8dd2fabab2e3564f8b085b8cb53465d076b466433269da336ec283ed750659e2abb2e8e856c9e90d356cb863ae62425a4b086e8e54445a50711d15d4355768d8957d59)))))
(br 207
(br 47
(br 132
(k 8 12 0x18e28caeb22674b788caf2149464afafa2525242cc7aab2b68b684743857d5a54905197a1ba5a8b68e12cd592924a455af6484132334b315a70ababf9753545043555f06aa2a8c85988685ecd55748a85a85a91528c4c4cd5b437234f308f1262a4384574f11754a4a30a4abe12957d7514618f2eaa0931252b685047f17b2fa4686a87295670abaed88e8d508d152b68ab175131252b68a4a3a5a8354790d5334b922d070ed05e8b323c408ab3940e565cbfa1a47423a455912feac85c8ab16628c292768f32d45049886a957524e55b48d0e50b6afa4c5572a416f5b5410cc91d5a5493852f)
(k 9 16 0x15612f5b4fb2826685fc4455d56435529282708a08b48caaae8684456d3b5310ac8992cc518ab0ab0b39c251a2241c1572feae9c2464d54740a91723d48f32c29ab68a6a3220e534e120c574a4969159262504f30f532a06c9aa708f519aaea9a0de0b523c3ccc7565112cc3b43c51d0b50b55a48a8598c7574e128dab0dd29a2ae1e232d6929a8e8354799ea15735478a3a8c8a684a8d51b26a8cb11e28cb31722fe41c475112d55d02a4954346a8a50a692a2146a99a0d5474b50b53d5693843b41eac4a821aa4f425e4450d1aa3d5410f55e56905fc8396a708798d50b941ccd0d53d55d5b457cb785b4a69da2daa0a962b21e2988e10ca9415b4f50bf9f6196a0a3a53569023cf54643cc2fe669663d56d0cd1460e74448396a70abad5820e66ab219530a2146aad21aaae9c225e16a3c4a50b53841da5a8f12e41e65fcd525e41ccd5b41ce1955a4a91692de70a5e17219a4a8bc94a2ce574b49792d51105a95610a5ca0e19a2d25bc2cee7aba709193551d6648b03751d0a0959252b79ea5a89794114125e7699a1961263cc658aa1ba3cc529167881b2ae8b53d410aaea3a17219655c3b5074747f57c3b42228689e94a335310c48dd4c43c57907397f2ae979f63b43c541474a95d42a420eb786594d3c56d0769411461e22ac7f5b45e4196b4a825494a1562b42aced0ad14b2ad410549495b4166b6aba25ea0916668ae94116d10d252bc94106a88d574a092f2de179282c492f52cab32c5b43553d16f1aa5096a0d113d1465aad25744a54b0a612655c52cae9463795a046a9a39ca0afa4bc534979560b495d534565571bd0d08b14d2825249e8de08b574bdab26a9667082cccb15a1962ba56b122340b515abe8528ad5b5075045052f3d4e5))
(br 132
(k 8 14 0xee2e425cc989f14c0fa5e42c5493c4484ed3140252d2aba519da0a30b1122a4aba7898a0b34740f22b55d3b4d308aab252419a5588f03788e51aba70afe23a1a628c574b697d2f2629da3643b494872a524c4a3242c48729621462cc9f05f55d3b470a3a5683956d2fa8c8e12cc5e4b698a0b32f2708d3242ae8193574f131529023dd15fcbe8708c52fabca926aaae0bf92e5682c4499793c4b49a53145983155d2620ae98a949aa0b35d5413b428cac8949312c46a8624a95050d02fa59cc535559454f3072a823548e85d4b897d2daa4aae0a09ca3556d22a4745248a9c2b486e8788e53144342ccb6a2a5e4e15652f0be9621166a85bcc197529659a824c40f12ae5bc5598a2965d54129214694ada768334ed1c23545e4c48694cd27c334d54a49081ca698f228c70a82ae8ae87f18a2de1495a4b795d2ac2d2a495d354e147507)
(br 142
(k 9 14 0x1992eaab8628529825d41664794d19704198247aae0bd9265aa5e6382b27d850aba608b495d41c2d4aeafe1661ad571f4d3060ad28c9aa08f12622ca92ba8682ba5a8624beaba20cc13148c84bcab9265482d4c9ad255c1dc59aba69972738ab8b78b795631d811415d42da5a82f25a8fe2f2628d32442e46299aae82f2ababa1aa2be52a925d5213b432c5d427e65ada3f832a5057532c4f52f0458d15e54d2a42baab8458d12baa6a320534532ae5085e452c58ababf84caae334b3354d33c416ab483145c8b341c2d4668a34455d2822d250420e59aba10d5754d6ac1a9334352624bc91ee185a9ceae86148f2fa10a3150d1721462e4588b52ba6aad20b55a41cf2cc518b13545cabad58b68478598b54445185aa0e355690334b317288855a0eaeb324582d4aea0e534638839572e4504ab979079574d534c5740cd57497956cc822ccd1b2868b685a9415a42f2c185197959c70466851ace5e57f574d54fce1)
(k 9 16 0x8b41c798524e51111aa4a5a51e61aa2c48c966ae812f2ea5691e2cce51e6a08978d512f1aaa6815d23c41b369492f3145044f8d52e4354a09667685894125e354fb0979e611e434ceb4614622c588838c127c27cd55743cc9797534a2cd41031cdd444478c11aa7d802ceae9166a9151dc1213555d22a4b9a6464f3062899312869e20771266993d1791664850d39cb95641a32f268a9a063a5e41ca6ad29e8a682cd0739c39ebf97b2fa17f4f4b305fdb32f694af20ab4a5a50cd4fc728d32f6558b1166a69aa1562cd415742ced285fcd50c2aae5fcc496617f2ce588b3862afe6aa9aaea2a0c72de4a45c92a0ad4a4b79ca45427a728ae8b9455890948c75344f5072c444415d2d48f41ce713d29a97b0206aa2aae85a8cd4a44a4838aea220b495268a9ad585a85fc4f5072d55d0a691e1aa5986a92941ccd22c28cd0822d5d52433451aae10d2a466a9a19a4552f4fc19a4551105255d5fc575573540b3a7a5aaba3350734c0b4a8255d0713d282b791e2fa2c452cc1a824bcab0bc969534a0a1a14629a5046d2ba27a2b25a54141c122ae9690a35ecaba926a9cab69c21293122e4ed0ed2ea668528790a522cf10cb15a1da2d5573942dea085d5571755a50d01ca58ad2ba9114f4a69521ce3945345b4e55e434a172b6a960cd535213b4c514b1073943cc1e2a0a0e9e8728789daa68a099a2e4d30d90ccada534e50598b116f2f2768b5395570ca907312b782522c4b541d3d0834356938531))))
(br 99
(k 7 10 0x73a1a159384d511117955d1d1af1f629c676645b45b9f629ccd0b719a9885ba3aba86ec538ee1fc4783548f16e7d86e8548b7474354e11bd5108e8475af19d930b084a8cd23aa89c25b9560fb5a49094b0d523a5bac23cc2d22ceae92135467664ab816e55c953842f6478b73ed510b71da16d2ceae8ed0b73eccd0bd91e1f65b99732655d1d5d483)
(br 171
(k 8 11 0x6b0ac96a2a46692f0b6a9616a2e52f66c3325c92965c8b0b50548b51311c23c94e6587083350d1aa4a4bd0ac8cd3543350d2525a8768f31ea16a6a8992e48b0ec2441c227cd516e1ac0a92946b1c25644696a2a4a58b63782d94e5986656d2ea2643d43b4ae99a79894a0e070af22b2728ae99a598669752f25c81cabf997564979752d4d522dc31750de1e22f27287285aa963c8548bab5e2a2cba5e6585a8708f23341da668b60f216c6f03c8cd16c7894e59822a979c23b42a45748e9c225e7696a3d43842845d4b52c27699a0354b5166bf9975642ea86a5e52ce522c8f)
(k 9 13 0x11d2a48b14e5ec32c5fc63d4b326458b70ec3c4ac8bf9295ec6c4c79832f6a595606aafe3ccb30385612fe6a8a897b2d25d4bca0e1aa5b956161161574475755fc2da594ba9da574f31792fe63d0722dc30ddaf665c25e3b43c51d5d472afe2ba2645a8cb0ef9065b81caefaca2ba6e956ed84788e8dd5ec978b73ec2be584bc9670b92623d575484584b38839935e4444fb5a402d4e1585111e6bf9675748b0af96d52c5cd510cbab2484a5af211d0f319645afe6bd5d055afe2dcfb7fc7f05ba4217b1722d48f0e11ea5baba1671565cdb13b41672be83a423b4ae91611e4bc2d4b73ec5b47a87888b4745444747a86c9215448b0cd1b2b08f154418959cf12c29094eca816d664b0aa2d885448b152909da2ce156bd82ac789225ec584d929c16670859a3a2e45647a91d2543647985c8bfa526a99a45aba1b21116657b0cd0d905991e669aa2dd5d0355c31b2c19731110cd3557b544fb19dcf05a8fe19a3d48309102a5512ea8687a9e26594e0544ba9654c47a8cd3cc3543fa5ee19661752c22c2152ba9676c45657952c3542948e9e2354b0b2a23abc9b20ba9792e65c90d475b1544674a6879a1aac9310b54747ab2a1654c425ed0a3abc82146ab067dad24581caa69752ca354f50a69612343945a9aa1514357956441c58441cc9ad252d990b49912c265d951f61522d47885a8a92c290af2ba859ce119641c789935451d2adb7)))))))))))
(vacT 163))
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
(brp 97
(up
(br 119
(br 138
(br 155
(k 8 13 0xa3aca58451c5a4bc89314252824d691e54d09a9512e4116a59513a430ee09952e2595871ca30ea89d2b29352729c9692e25a89a9565f440a725449a942cb8862a2584d48638b53a44d472cd3aa230ea6af2358285752f65a4a88af94d0b52a24c94a3445d4a32d22d4a8afa37abc9392d25d4a3534142a69513347924c2ea315690a6b0e544e951d4f0499975e4b88468b50534a31612f655d955e49d6f45a4c89651470b498e28c4eaf6558c8942a8a8a17701e4abb2a685391324e84783c9162944c96a4984857d3422f29a8b08b29a14846f45ca6aa793d191182a88508c596a2741ac5c85cb5a2845a4a537d4560d63)
(k 9 16 0x29a565072ee1b760c31414a35a9ac38c3aee1362d50758c17a29a1720b51e47321c9361d4f14d17a14a1dcbb99eab848829a5b5791ab4e5872b255c9d0bc9c361c55ccf0a11773167495724ccd05bb06564df0cbab213a11f5f49a84996eb186b4bf31a5b455c8b5653909c89ca6ac38cb865d391394d58721c664bc95909b304c753c0b48b92b2478c29713a5b50bead25647d58c14ab1ada9e96aaf840821b16544a799e5d57d15f4d462c4c95f2ea1755e4c599eac862c4c91a2e45f47761c264304518e619e2ea3998b21d77051823d8b0ee6099e274146b69591591dd1f55c2e2b694517117a5355951c30651c670672740d6224ac91f19ec58ac9322725e45654d5d4a300e6645791a4449395b42ea679475648f0a38a789e1cc2b1690ee4d853c5dcafab2d58a79392ee6782b2c5aa25d5691ac8731c3040f2c1828d793057706f29e5b4be87ea6a5dcac8234431692b21ca514b48862eb2e43833aa6ad2514aca8e06f0d6518294beaf2272b681225094aac9822da5655131cab02f26690e1b84e83b8544911fa43b06c38518a50eeab97e1821775f45e4b88994d58718331633c14f2da9c84e9022657d08b31eac8bca6acb8172bea72332264c58b90d69ab0e43847c678eeab8a296d2b25a4b88b8932a384c8a516d56426429559274c72d54b))
(br 144
(k 9 13 0x14aa494b18217217d5e4a50bf5449cac62ca0b5594a4b0a0c55c569182a78a39771652fa608cf0a8959614a109d1592ca468a10cd1592924ea0e2fa1595f4a1305370c294709d0bc97761d0719ea4afa2b25dc0a14dca397d5650719eba9e27a861449ac609924d5715f26e13718e2ee31ccf182c68284cf3356953c2b2b484e86689d2942e2c69829baa217760c6845e57d0c595f5f5591ac2d2c1831d8d0d5abe60d7d1aca517d05aaca685791a12fa14a684be8d2b48c58675692f25dca162ccd0bbaf2142c5afaac99ea5a4a18e28e31d4b1592f230631a6e2c60eeb997d1252faa58524c74dd77055afa0a395728c5c4b51e43162d55728e4596318ea599e1635f4584b1ae615965c1a35d4c70672e231c5aac6498b9a8e9ba0ea28bb82744c94a33cc70b997b2eeac96951c37c5a4c71592ee51cc11392b264455d8b33ca105184a4a118711a4eabe498b4850aae5dc5199e5f8c3861cbf062d690996358758c5dc6445ecc898b6856357c930a795f5d422c564a158ccf05858718e30e31ce958ca7861ccd13abbb0613a51408b61cbdad2a785ccc5565473c54d)
(br 146
(br 103
(k 8 10 0x7daa216b3ed450b514228ca28ce4785b5352fa5658b52c0c1565690cd16a0b522d7351413d2d55f0b519a5fac68385585f94b21c608438ab58d770cd2c6544af92211e1dc43982a5806b5a55f08752d632d42c65455f0871512ee51a9678830430448aa2359566382d44f8daac97eb69772c64882fc789222d44309e14b2be5a91604d58d62cc10cd2fc664564c13ec24c58c4994a29e5144893e2e652ca33c46702d4c152c2e6338b191e24cf131d57)
(k 9 14 0x5a8ab56421d4b07d8b51e2ab8558b508b1562d4e54dc3346f85086d2045a8668e515637d5921d690f104ea6ea295115f13aab8ab86455116a9bad25289b85e5371593ed571792520fb142cf95716aaca960fb565693045645a8afaa21594dc5aa8a838514a894b5a45b42fd631692c65cd452dc2a2a29630a6b7a5442dd63163315694dc0b4912a0ac62741823b84490ea585b82fc519127289493aa2aee1455a43043944e8c10b50cd5a48114b4d4875dc58ca885454d1d2a28728df16ade9515143a450ac611637cc55a53710c5dc5340b6ad24496aa0ac62da1e24dc5fac6a8a0ec186696d1372beb18e515f55c31c5a98b1574a45e8cc83eca362c7893e57d690992be2be638c695128a9b8ab83c4c71f62fc9ba8abb84a5572be4dc63ad25284dd4517b5443c45fac60e50a313a58cf12fc0bcab2a293a322a88f14dc3944e8790a52eed19f6aba9a16d58c0d1504a6ac678856419c638b558d372d62fd4509d1632d663aa2839262a200f24eaf6bc9595154d0e51e21ca3683c55116a394564c5ac644858cf116a52ad20b894a4d56316953c316b494b0c2ad2b1ab2608448a2a521222d4788b69562522aca55a452c4e8529e2a6827a5355f0acb169bad25442d25658b15f2da564b49655e42d4ac8ac942d5a966098e031a52a82534f105b5412d56958c58cac96d5441ab2fc69c5aa6eb196b5150714b0ac96d52c9b9ca0b0a8252d632da17d17a21cc1a965349b98215672ad217115660cb51833563c814a58d794dc9d09b9122ace5515770c5ad23c43c42d5692941e24e8514728f168cc594631d4d55c6b))
(k 8 12 0xac9e22da29aac82d6459e22fd455a44e8346acaae2ea9c8ac8438ac98e9c82941e57d31c0f25f57551d4505fd8d3054d56415931c5b4beaaea6a7218e28e2eaaba9a043946175534c71e4cf514a10b8821d9718e2f2564b8a8e67a8a5aa9614d2eeba828c33cc71e53905acc598e67863a9aa886786798e19e5346dd8b52cb998ea2833d3916d5149114b29a0bab0a5dd592a2a299a5082ee3956d4e42e6bb85d463ae628e31d4b33d452d5410ab96a1823354d0cf0a59462e662ca316e16e60a72aba9ab69770ab96e2ae5d4cd1571575dca503c942294564b69570448e221d752d4cf1591ca5442ae3c855d39394112abaa25182ddb70b72fa16e9c97155c9d535453ed1f))))
(br 120
(br 126
(k 9 14 0x59cbb9a228e508b38a118a3b8504a6ac65f8142b49393741423789b09b2aca51821472be534375415a414a558a6ae6a28b38b394a17359d4d4e4af16929e524bb8a285a4a6a725149355cbf44c4f4a08c285e4caabe55cb3a9a9c86f5671792d2ab8b894d4f42cea6a82898be85f8a1534948aba6a14d2fd415dc2445788b12609355c8f05a4dd4f4949410c8ad2a690e0932844389a8a5282142a691e63ac60bf5dc23cc719515e31c31d7105090eb4857a726e8b49792ce06b176b390e176ab8294bc94263a9a094aeaab8174bb142b392ea2a1e0ab94f294655691851babea7251c6142ee7aafa5a5490bf055ace0de2941423b9265f82ce9c969294c758c18d5dcbaa925a42bc5d983204c7836aca98f5a54753d4d4842924d49eabe51ca686caa20a3ae253432a5aa82b4a262d24d45a54902844d99ab4a9abb85c4b4985284274bf06549e9912844dad20bf2d219530e50b224985f8508cab22578a51362745daf6c2b4294a9a2e25a4bc84e88114a5c45e8d15d42fc68afaa084998f32a17ea0aa2b18322d5ae258c2c6ca96f322a88a094d1422942f60d6295ab59cb1868aa24caf213e2342ea22cb1ae2614a11360d1234204bd9852844d8d2b48b39b22d6a482e250ad21712f25aca117612e6282946f2d65face0b89850b8926295912850f0932de5f97358d2951507)
(br 154
(k 9 13 0xccaae1b25c5510ccae22e25ad511575f4a6a9e049aae29abb97e1b211eab99e14a112748534c696f544a113663ac62ae5dc18225c9b31c17e12e528c5545070c8aae5dc55cb796332c0e2a4971314cf1912ae25c5785bcc197ebb8c104c98317f57c2fc6288f5ed5141c9d0ac97d3141bf635591595bc2ec4e9cf12eaf97b1b41715f4c55155141c2be58c970b19572eeac97d0ab8e2c698a6791a05f88f26423c9161418521c205772fc658c533c18b22cceab28384e89b304bd4241575c457cab85bcb8b0e20e4eaa244b3214d2ee23d71364535390b89421ba3588f05a97e23c6581acc712e5dc24c67aae44b322ee2c2a69b2b1832eab91a1f455ccb84dd8331e5ad612a26e8b5a0e2c255d395142ea5dd9d065d8515141ca10cf2de5f841d5110765cdd0bf99741cbb8ab9972ee11a83b760b799755cdd0af8a1545072759d5ac16a438970baaee4dc9f0439261ac12ebb84bb2e679420b599e295572fcfb5650f)
(br 98
(br 146
(k 8 13 0x55ca78bc81a58d5c45f4b89612524b80f2bcafa2f25c494ac611ab0a0e1712f28492933d45031a2b5095c507544296848408d15144a44095a2c61095c5512960a52bc5ac5289733d4f6340d16ad070cf2e23456716353ca5afab48b3843c528bf41cb88cf3662944b916b3b561715a41cc659a51692c25e57b59caf0d105786959cab8d163d51041d7f19559d692c20bb14a409711a25857d01b235a0ebd8cb63d6305f5713a45dcb18bb8976ad6953d4d)
(br 122
(k 7 10 0x14509730a16723c2ce4794a25d4d4e49c94928abb94d0a2aee535471261a15d40d63c9462929094a57832a9ba42534a88252568ab16b27c8b12e14d5e4b885c48d14d5fd5914d4a4af5150709c97a1592a22b2c691aa280a31a22aea4a1246a8abe8878a3534cf)
(k 9 14 0x2be6796707712e68cc2ac61672fc634bb99eac84dcaf2ae8985e5672ae878b496710f5d436ace5ec5a55f24cab8b495717e2bc6149f294a38b3820e25c916c58514a2ce12e878b48245a52eac2a0ed0ac633e55c1b56918557c179285755ec2c6c298b32ad2ab29482ed071671674e42944b8ceaceb49616cc0a51265f8cf6fc878654c389719e578c385f9a7655b359da102ea679ab57da30839571072ec374b0a8eb985ed8d2eaafb2aac8b3812e295475ecab07912e284b3b0e1026842ce5dab2af859ca52fc29431a5dd5914ab499ea7a421572ee1225694a1572a23689753425c408a494d244dd03baee2962ac52d4d51c59c31a31b2a2126357129a9b80faa6ae6424970b4a8e4dcb884dc9112e5c50929229a23432aac9422b24dd67484dd2bc204498bc91e27c2ee9c8bb99d1775352905d54d4e53729458459d4d09f034ae257ad26e82fa535672c255d390d9a9a9492e878508d095a16716b1a2a8afa0d15f4b4ab2558578af5ed592a24f9762d659ca8b2e1762bd6f0af2a20812bc50afa116568ea1512f2c2846897344565212ad95030a12137424af1760a10d29b973634212468930791022849709f2ecdd2944689717628465dab59c6ad51142bc95e2b45089b12e2ed632f6beae20acace908b99710bd9a2b495a9485ccb495e5442fc8784a4af14ab38beae6d585a40f20e65f88f6cd0f59c1692fad98e6b19262e60af13e25c8114abd97606cd7f22ca893e25c2c2b49371592526ac5a45859530a5e5b32f6b995ea3a9a838848688ac9694a5a504ba12b1921058d0924246b1a30a524908348815c4272c29710295851e521102d08388bda422055937424409f272bc9632946d0ab15e0a3344a4b4a09735252ac6468578a32f24e50f5f4116b984a43c86d24c5a4b894a0af5a49c9028785dd4b4854d33d45)))
(br 168
(k 9 15 0x61567346ac833d571b20975a425cb797e2ae67ab29e8f50638af2942e2204dd0c741cad0812f419e41c8f0639ba18e838cf1ad7d0cf18529404b99e68b3a3d48d0a30711362349906b294dd01c4469ba9b83197e0d624ca382388f17eb7824cbf11a2de51d372bc2bc479672ed0718e56a8a848142c29912fe30acaab219e1426549305782bc6321c6b142c781f4995f41f44c8a1041cc2b2a508de1bf19e5089d63409d2fd8b142099655673741423059917a274274d130a388c59bd31a0c1284688de1a2284dd235594f414a2b4791b2224a6862d710d156429a509b29e8ca8caaea17f30a5e595535393d40dd1e4349422b4448a696f0c6ad65bcb1a0e4c8634c298f53407d20e534995e57d0d15647105048932ab48344ca8de196c684c8d1375592354543c0815e5070a50c759c2955f6141c4408cc91218b674d15a44242649b8810d22758d18d13acc85a50909d43cab89758ca7b3220e20e3595ec78b490719e10941caf5ac28a9e98d09e8cd0cd635692246a4991d21a22bc6342bc8f41d092345a44b85289731c294c7a0e4dae204e936234a50b1b1a4244689b18e0b799a5f91225d6906c96960c5d8bd9631695bd8f0b8b1a5bc8494a21e274cc96f1692bd6b05298f5c44089d26c1023456909d2642d2408a29a28491a838508508af5ac52828468ad226428c689694248d33d95055cbf18e2c25ecd90a50a518e68ad2b1859d692f21762344d8b39571a4689261691a46894aa2811a4985088917e3446b59c5c4bcaae0971a2274bf15e08f1a2b4a0eb1855d793d58f53525)
(br 175
(k 9 16 0xa799d0bd90f675412faab9751ea58cb485d4b4a263d4a518317627cb18f519a5a4bd24d411752d2408899631ea1ca2ae5d4a52d212621e284a558c31cf54a5a118d18519e6add50a143d8d5e4b48359076fc33cd5b46ac97d0509691692045297d093684cd0b498518529e67b1631a684c2aceaca42a682844e8c689d24c6156b18d5656305a4a133a2ea4a4b4b425f56306094250413a5a599344c2ab2878ba9590baa0e4dcc3ad21292d2d886094d30a478a69852d2564870dd2fd5744d3d17d163084afa334d0a962faa7ad24f46346354b2d219d5a56350414a24c615630274cd20452a9e31a7ab665f54d4940af05791eca8d1525210e0a72504c885d86b19e948348b48e92722264e49f50412e295e519a3d52924c2eeb48b4b062422426790f6348103227496958d215f40af59cc39854844842850f0ad13a2846689494a83ac62d255d1313915e7ab4232261468c65b1a5a443cd1a7230a654356508d59bac5967485595341222d56305a50724c32ac6b425f40cf20e61595284142ca9ba5a468ab22fa1a166462cb3b1aac9ea878839691a92b25a43048f18721d5744d3d065c0a56aca11a267a9e11229431a694ca9852e2508d214a68ac6b480a1634a5041d8d4f56b58d291d216952d094948d090a92504928ac814a94b665f4acac619134262d63126565215342de61d130c38812fad98b4b42565634f4282bb96329e19a25d690ac9f6102334528408a51ac244935a54d0488cd2b24956316f2ae89a7a5f85e5591495f4a0817d645631b353caca42a693d0c12d24245f41acd158d2531c9b)
(k 9 14 0xdd08d922a689d13d5bc29a494371452eeb79834dc2c62746325c55c102564238d6b985d8c10baad2585832de9b8304529ea848971411635a42d2be93d304304b1a9a14b1dd7712e9298e14d18f2eccbad20b8b1eb08be85fa8aacade0bb17ea282045286f60c24a52976a6ac68389e94d13d29a47858c9e94d23d37023d8358c11e614de9694f4a6ab24b89088f1961ba2b221818d4509753455ace6e88f2ec7704083b94a2183747711e5d8205bd1022495a2fa9a30429a514473744b9269b8142aca7a18556437545028595564a28b498753d4d4842cea2a12a395e185292909410f507712e047ac64bafa52d215142c64b8b1a369e8564b4a8e55c0a51f57d25c87823c970ab14252c770ab296a3a42a699e16b52492829289ad258d3d02ceca95eac98705d8cf28e564af5a45a4644811291bc3646b05292e5d8cf58d4d16109714223c23c509692ac59cb49591ba2ce564a4969284b0ae64dcaf0136ca8d125cbb19eb1873c5a8d62bc479674254541c8d))))))
(br 122
(br 135
(br 73
(k 8 14 0x5ecc119a2ca9cb420bcb32bb85b85dcd92f2684fd5d417111e5b48d16e6c8638b70a10af264254f4b4e5c48f16e6ca0e7eac6a084f49a9b2334ba9210ba97757cb59674e5590282639b22dcfd2b207e9b2a09595d430e4682f6638d627cd1abe097182afb4e1952cebda6e9ca9a15f2d69c85ad0729a6c85197206ea0e2e5b30a0a0e3756b5b432e34ebd9ab57c19e5299759c6656b56415e315670af534b884eabe47a0e16625cb715f11e2744babe33d07664172838b75f418ab381ccd918225c67a0ed381e4af0a113a5f47e85096e8385348f17916e83abe6385c50715e9bac6a880f2284c16144dd4d08715e1125e45eca8b5e638468c54dc6b12e14d24a11aa092e26a63966a58ac8cc844879172a882fa578975e4c559c2345085c8891325348f06794d5449a8f21322dc5c9fab18234bf8f23f45c8d79371ac47a9603caa23144699e10e2ce639ba09915a3144695e275075ad45)
(br 103
(k 8 12 0x2b23653d29a5049086c8af19929a4f88715eac99a25c364578aca7a5049f3344baf651427acc8a0897364a28b38b315e665395b48d06e8638af1e462cb3982ac8534a11566c831a6084f9b2838b595908715e6eace318970bd942c29675644b8be82b26e946a28f22ae59c4ba720c598d41c8b15625cd923551040af228a90828a57aee55c4ba726285359f2d605f2ad770bc897594a895965c0ad19c43aee55ca30a6ab209711d7931c2845c9791790d614d564449422e55130425c2644b95e07d29a509820c11464382b45089f1acc712e55c37a514ab8ce25d971e539032e508b355c6704a93e6389736535)
(br 53
(k 9 13 0xb39572ee9c81666f88f4e45344f5073657b0534b694a2cd392e22ca515213142ce41c41d990792d60951e57d5e45ca8a0de5ac23ca594d3642d65bd0710e4ca8218560c59d6b29655c2f661d672aea6a727e8294be96b62c1e47e8b68fd2fa608c184dc63956bd863295850ca97b2d659d5916b14a56539374274274638a08f2bc85ed6b09d18eb7ab213d0bdae218ca523c5ac9f36507055cb3a723658f163356aca9aa882ccfd5e46093959423c9b90716f5dd5905cd4541c2de7e8a58b796b544c121db90874dc838af18c41d7b060b2211c31847af6b784390711e61c63b56b884dc838c75ecab0b19514dc5149c94b185544c720ec18bc8c11fa2e2564b697936455cbba72a6a6a04d5992a2c593e182364304a691e09cb565349f5dc5345057759c671210dd1669c84f49c8c39774d4dd2742729e89c8ba2ee544ab93d1729a982438a084d4beaf20876fd595443326ad8b1712b25d53d3045349e89e94d6345349e8a8941342535ab27cd941c534504a6939062d5141c4385450729a2848f4d461179272ca827551041c9d2cea8ab2171294a69b24e53d31d5f)
(k 9 15 0x45867008d2a2b58e6aca0e0fa234672bc564af8608b306e93a364564c111623aae2ca2a25156b1352b2afa0e1714d4bd95109a8fa2fa6e4f8ac8598af971305570595451955456b2be8391e0995cc1ab5dcbaa82af823cd584c9391b246aca57d4b1791352f4272c597957cb889c93d655570b8aae5fc5954b09ab16294beabea88a0883871544494c694516d2f6a08c6af29a86c88f0a093928a4e9212cc8d564970a097154420e37551304504cd09a8609075f55129a142142bfa8abc814b2a24ba8a4f4fd14b08911ea89825c818aa696728c296225850b32ce409fa3149a8b75348b0c52be62c31cc58daa88534b72a2608d095f13552ca893a9c8504a29fa3045dc28acb92e41c504141275075448966429ab88c582849713e23cb5a0e53551058cb32ee6393716314d2ea50a0ea09b205b54162d7718b0d0abecb92e2be5ac9a98e17b18ab2a6e9c8a69772a21355fc504a594565c9713531c0af142b19fa1422824d47916d3655129a83af221b062ae2b21633f5410c7514b31411452825c8a88509411352823c966bcb0a1823346c89e9755642746c85b8be91ed1823cd96e42fa1e4b30a132a478ab31c2b22e4bcb169aaa20ac97932aa893a16e23cd95042844a88915615969c9d19aa2a0e26a26413a3049b8c727c3046385093a438a3564dd0ac9794d410e4e8a318ea285e49d1463345b4d909906f13e6c8a33f5415dd6f))))
(br 110
(k 9 17 0x5f51f4d4514a693d013aa2a3e4b8c27e87e9820be9855149d50404398e55d350a08b9a6a8fa8a4e8c10aba6a11f275450a293aa0932cc802bc795cd1f4d545018cb5889504af85597f2e29a93a305515642de5983e8b3515490c196737c24cc70b997b31aac8c3ada5d4504b317326e55d8b0cf2da17330e359fab3a2614b2d65182ca5198d5444e85049d0770b21b4795b48d065d735641564389714d5cc5ad8728c16565d7351430468c9713a29ac395f55c1e457d6b31d3515f342634b68069d871dd8529424c59ca8b0a4a8f261cb98976145795f2da64457da128416761cb9b0a15e55cb39636449953413e24c4b94a2c62bc99594fd47d390ab9471461dcdf07531c55ca385598e598599410b395e272524a35941671aca30a337c59c518951591e4af5148d1453160f22fa1d4a098e5985994b03693a2bc51a82173564b39414e428c5785257d2825c49d5148d5b4634b29750c72ca5d4b3a825255f0a315e013ae1ad6a0987296b69850794dc31c13663b5e09b31c518af4dc2942754541d8b08718e0af92a3c95eb38d62ae13a2bc2b57d51461caf98e16b224c397d2ae52ca347c1e44b85298e13a2bc8d2cd514242746f84b94b15909d5ad492e215e5c44b825c9d2ac15ea589733d452340f496616f2cd575f5493f419e274a116f2965d57d06546796611a33c2346b136c5afaa493957c18c30a33d7d65cb5833ccaaea30a62d7d1e456412a3c8812b25c5750791022342be33c7909d3458b1bd12e0f2c898547c62cc2966bea120b58b594a5d5af5f54954521)
(br 155
(k 9 13 0x28a2c99a2725140cec5ade51828d5907913a9093903c95ebb94a2b257cbd95160c0da4995e2dd3917b2a2668d95343148483e8a4acabd95123c1e4c54842b2a89450c52a2248ac9452929093a08913a4d95112123ccd05ba425149e94d3650706294a08f18a9095e20e59c5c88398a4985b97b2a21dc5c827507129172908578864786c9510d0a728d8bba42242838fa077614a6858cca8b9545073158305645ca8a8d8a29592a28482344cb3a2f45645648f2cebea42a392e2be534136a898e41c1b4bd8c12ee1095ec2bc4ea8a83b2e0fa59c9a8608d603ca9a23c628d65783b85257d26c4253531c5ec32abdaa283b061362122925452105f4af4846caee5284d49e95162cb398228a57c644638c528a485590cd19d4842bc6089d5ec62c3e98ea8a0eb78525211b24245949b03588f61423c2b23cb3a8394d5443653502749094529a3c95e364c551cab030a4212932a4e92e3341464e8af84e96e4d4c70a39972529092e1594846c94abb84949ab1a1215649aafa0c6b16a89751396853d30415eac857c9b18a9c85d559272608cd1512be2dc15f634c8aa2929b2a685d55914531a4a5630b78b798eac8c898d365510af9632de2decbab21632deac8b95452141ca1)
(br 160
(k 9 14 0x5dc5ecbaa9a29a51cb9a8a16316e5b4a69b21b2275510a89661b22dd4d19ea2a4a0b75346786684d89d4e4c70b317333c2a2b6a9aa28b68b895f16ea689d3651f1792b22a234e4ea8a1512be514ba93a1715454d1514f4d90364cc9291bd6707909315e2759958ca89fa83824ca3a8a07918522433c316655672bea69b2a882ca545351b45dc13a1b4796156d08d2be16763d5116ea6a722ce544b9967564b295123419e3cafa5345d4544b913ab6a8a8f8638b6826d6366460cb68cf29aa89b20b694224c790a897d6acb693aa2a4a1855445c4af9634d411e6c95126a1972249a867ab25454523428c26cc72f45442c64e98e11e26a23c9d172a2afa16626c44847ca311a3425d4d9059a8e23c678bb9a147c6d2e42e2a2858cd96549d5b50925c36412e28c6393a364364cf54425c63836ada0b91b55151419e9a8fd05998e0af4d4cf515131470449366385acaf9512de63b0a5dc18e568cd03695128a5ed4714625c8d33d0914b05c8da3653906d51418e3c89714529a1596154b1b49b0bbada534294b598eaf8b3863ad62de59c27425c3b8f2284a30ac97d1e4c761463d4d54413a2eeb6a7208d274a883c89d2bd454d51f0c72fa15a2544eaa23f42bc5b44d82355104a99e285352bc790b59474a4fd1352754541cab)
(k 8 12 0x2b2be9510bea424a58716d2a2a3b0a28e5f4a8a9a05992e1325e4baa8ec281b2545472354d37c24247c971323042a2a3a9a18a28e658314771ad772bc2be3b85e57d28e7e8a38a8856966534294d90a897d5e44947d3047726c1b2bba6a6385985f44c95e334608ee0c117423e3147715129a6c91a1c48f29411acb94d0bc8eebbab207711e84a6a4b815925444abe1352546b1c4c702e2a291a4d4a8a1211a3152151ccf14526a0975149c8af02bcc5515211792521123045285295e1b267ab292aee24a484792524841dcfd2cc3f4a509491a2946095e0791fa59935135272608a531c4a4a8866a4a2a214646811eafab266a4267847d3928a1365e92111f03c9364d4c72424e8a29352724a4fd25d850812fa294544b6a8e12e49857d7916d5140cd564c7545250bc9913f42e25e4fd15e315452a20c112e2bc63b6618e55d594e51f534a1)))))
(br 114
(br 126
(k 8 12 0x57d1f25c5249e94b2ccb51392da1395cc342b395164430a9c9495f5450a6a7212e5d4166a48aba72be855d391725d5672de94b220b392e4a8b95a5452dcfb0b304c96934459a1aa08438b709905b93a2956d3654102dc8f12e6c82554527a3cad23422dc4789716e1acb78f2a2a5259825435ad26889e82dd3d18506b126c885b8975a5454a4515512e50f16d29e23cb382e5692ee434930275392be3c92905b53957ca2aee8f84e828a2893a5dcb49b21416545a4a48a09392756d0950d65bc2dc6847515630a5ad29275451e4b30868d24e4a489513a12a23e4e9b2024d392928f92a12e24c3581a5390b74a51f274791a10872ae4997d26a1b24a4972454d0a08b224c35859c7702cb22505454a421ebb9570ee24cb386b0b38b74e42cea2a528f8f21456449c9510d624cb9294bf)
(br 154
(k 9 15 0x13a5b4b1959454b78a52440a892ed1a9a109244b78d9455870be8b75ecb182cd7b23e9c8beadebb8b5812e4794a678b318b30e68c9713a5acc8ada8f85b5a12eeb7aae2ae17d212494971572045f4598b924a4c8928b7565772d40cb1662fd7d5dc2a22fc6848f67407155cbf62c2ac2ae51c8b2fa5a9666782cccf0c8b16674272166acaae459512fd1517705fb4253433c5bcd29992fd77564a8a4aa588485844bb065c8a68ab03b91a25c5a932598514aca9a2345a8424ac89d2344b9661092924695a578a38bb11e0b321ca691a2d4b70438be8b724abb8b19512ee8aade534644a88b0884aa2408b0aee524a68514baac258da160cbf4dc4948f85b85b54b49425c5b85b97d5151f5dc2ae2dd5915716151430e55d395b51f534fb09924a47c16e2b58d23e5f41725b8b697e31a5b52517d19f5b460d4547c9709717e0f2928a296f2be8f8b72cd7705f4baa9e514ac96d25c56816d2d4b34254703c9a90b55f4b30438974e51f0b34957733d410d0b0e0b7abe33d6d55c58d4d060d995dc5dccf29aa28a6835a675991b2468b90b95f56354412e2dd632da17e2dc1963e92e09710e5c966bb821cd48d92dabb99ea084b8b704997b2eea6819d7712e21ccf2fc2f44b8b72e41255dcb516e16d6e45595f29a33c790930d624a2dd6f2345b4bd95f0cbabebb8cf504b35650f)
(br 91
(k 9 15 0x14625cbb9492de09722a2cd752924982dab2a924f42ec4f4ac9964b8c1023d512445b45cad24245c8e914d0ca8692e06e3443c88f454599261492cc8aade2c617d55d3929204baaeb69635351f2fd5f05189d24c2de2daa28a347ca5033ace13a24c490a2a9a6c96616d2c6658bf2be1692ee2fd830bf57c6318d21a9496a047c7d0eab69b217358ca2859d455f423e9c8b30bf5156d139435770a3122122a8813a3cada2e5456140ea4a4af91a2da9e8a395f4344244346ca8e2ec510b183c865122439265cad208697e2cc9304a9d25d85456d47d4d25d410a88b5424545451bd0972e5630a522a23c2be4596614a2ee8a97e14a5aade11e1154242bd452342eea292910d2ea8492ea3810921a4a88f1449716a5da6e12a274524b48478635158316957c51417628c7713abb9694a41221a43c97e13d13a3c8912545c8ab9491832521291f44eaea525455dc28e4a53d21a16d51c5b4bb1445cad24b82744baae03c92a24c1f4b925c2dec1929275452cc2a2272afada4a42be92ab2608b494917b0c115a29569056ad228cab91f4e56d0baa36544ab8ba9261770ee4a8a52ed5902f64a8ad11e5d8930e92728fb1612a2b41692b2bdaee68c8f8f2baa8aa69f615f58ca2823c4bac6514b905dd651964b8b30869462ccb95a423c60c9495f2ee5291508711e2542ee6c93a59ade11e17e4b81e49530465cbd88f2c657c16d4f4792e4b324d0f)
(br 70
(br 175
(k 9 15 0x458ab89c925292be85f539292d09411742bc11e5689d55c274bea6e28213ad0823d395f49720421215ebb95719c5344e4a6aae5442ed37084aca535291dc23ea692914d21a2ec8fa8227221aa0b8a17e5048f90f6842ee5b48fa7252484afa4b94a0b49514946854116d2fa1b2d0a9a408bb8b290d42447c9c88fada21a8492e2922824e54f139282b6886a123b94a0408935a54d29214ab29255dc50486ad226e5951508aaa2524454b4aca505c50df10e22a9bb4284886b06684bf0d1504a49570a690229a49a960d15f5395b417e2189719e2722ce5dd6914b544c6a9a4dc6fab21bbe209726e5dc684b4afa9c8b48b48936154104dc58d4b295291690df2a25a54f0770879a96348692eb1a8232a6a5390cb987316b482fd41292bb86a4bf11f21a4bac637d095942d252d9716917d52ca89410bbac62cd5933c2b2634b4a962d2a08c29695449349433c87824c8faa22fa2aeca9594e4bf1974dd1575c13a4dc2d5392bc6f84542fca6aee9c8c3a962125355160c12e11529a528ee5f9260bea72bb83b85344321d5715e1b2244bb95714d2eea08b525d1f05356329611ea899725c21d77011e3394a21cbf16aab99ed18a496d28215e24a4a429459a82524775dc494a89412921412fc5d8de4385f82cd59494565292a2525570564772cc14aa09492b25789290d151454bf4dd6f)
(br 189
(k 8 15 0x1665344b80535f56325c5980f259a8e849670b187112a4ba1aa081dd7719712633c9710951c2cc2cd0d0ee2ac0cf28e869962545992ea082a2b796929a1663a58310c28a5a50951c5da6e578a381aca34dc17c339561dc12e12e4ca820ee25d372ccdf0a68a5212358cf15e12522a4e80d63694928c57a9abb81c459c1a4448810e2bb8be4988696733c970a096a16924c564a0a9a498cf294558a69452a230ea596636825cb786ed6f12e5994d5dc1aca6b0ea48af1dc534848a6a4a2526fc2f494ade33d4b55c2ca5a4a50425612c6db9695f42c23389729ec7817cbb86e1091b4a48ce3582952912522a8485a54b292bb82cd83177177425955156f4dcbf0a691e24c5042fd4d0a691eab85685597ebb8ce08f2c6545832de17e35a6e169534a894115108f534584498cf5056309314d33d5925d0f)
(k 9 15 0x2642ce4c8fb514b18a685acb7ab20891bcb0ad2a2a1e09533a2fa0cf5649bb3aa2ad284819d1bca5ab2c2862c2bd8d654ac826e3596f5659d5a45a45a44cac618b5a4b3ab2a6a4a14d2fac585f50961c2fd4b0b4b5a5f4748b7832afa8482ed6958d370c5ad226462d5943d1516f14914f5f445460d0d5358714d14a54425c9314529a544ac99e0da6846b0c1a8ab7ace126151272c597733cb78d094d5255709291f33c5680f2beb7224aac96604b8770d6be9a129414d3445999eac84259d21a2bd472ac2cc8685f466a122b2664b48d6ce90d495770bb9155f4a6b0e23e166b78594be95933cb7b1616f1452d25f5a1292ce98b345572fd4b062d4b33c18b52ccf2cc1e451cb399e23c5795608f8f2364cb1a24b886829449ad223ea6b0e2d64943450d16b47d77033c972045289c9a25ad672fd4105109709755c16625c7961455c12e849495157715130e55c5455929212e28abe9592ae9ca9a5f9f63425440f2be860cb3afa2ee86a9a196225510b79975dc5bc32ebbb62b3a8a1020a532e33d8b1e5415a4504a89b234211562cb5aa222a0d665c69d6f4945dd4d52c19e32ebba9619e2cd6f5055943d6d)))
(k 8 15 0x6853d29653c8494d183126294cb96f15758d0f0ab9872fc87a269e9090810b313d32e5bd6d212be8534a596f5b4a7b4292ad202fd0924c52a961a155cb48b4ac69e868d631691a358da1535290126ab8c3ad25fa265dc14a5f8b542412e2ccbbafa11e2cc6151f2fc7dadaa4833cb50b690e8782b4cf16b12659833c498ee2125a5372ce5297e212122d084e8b312249847da92ce43ca525d4104a8992d25b45f44ea12a08a084257d05689d2da84a82c282daa0867afa84ad20af514b698f14147d4d2fc53416625d692fcfb1412fa2fa5056d1412d2a2a1e0478e92bd3719e23e4b8528cf08912e33d6916919e15915e358e9535250a30b7abeab86e48917256433c28c578d640ad28a82daa6b0e19158d5747cbf0a68a689755cbf3ec2de225691b215e1324389758c26eb489951412e23d9716910eb786b5650f18d51)))))
(br 116
(br 91
(k 9 16 0xa69512926689714928a2ae524a889721c434524cd53493066a8a109514acaf60a499ab8aa2b784d54d27a42411e5ac932deac827a4d94d1263c84996f22c15127a4a4598a526c45ade3399a049ae256509086ab29c9490838b8935455634f4b557c12e8485a46718e5456314d61c27c27ccd14a2cc41c1d48d08d14a6c857c94a0e5a91610722a508b331c28421c45a0e57ade19a31c5a8af02bc4bb225dd6311512eab90e0b516424ab49071514548d0a2ac661d771d4485290af191544c3a9a4984b865ca6ad22ee4257b2bc2eeb289ead25358714529a5655151c57c838a51592be41c8905349514c14527a434532122891e1120f24249517c972ed37056863893176a6a8a15e31ca2a1205c4932de86912534529495a4b195128a5f99a1075146688d27a14547d4d36428a57c8912e1614e461c84b1658c4d486abe0319128692e0af5145f539295770848af5c40632244ba1261c61c2250957c57a1a525690b882ced2ae258c9a95aa293d41cb5504332b4825c5345999aa8ab219a30a334b894d18a19a5351f1e41e4224a499aa8a8a28a5a42d4514bb29459897424fb)
(br 154
(k 9 14 0x1ba2ac439762a255c2de4384ca8e55d451e41ba534790a68f258d3922a1592e26e9415441a51e4c3a9a504d90319712b231a61455d7d57d632d497060c972821e4434a124abb8a8858da531a5448d0f2a68c38ac979284534284a2823499425712f29b855cc39162b25c4bc942afa2a06345417d424b1a2a087615390beac68faae0992e28a86e8318b891a8aac617d12ec2a12c388a9090505634345e9422bebe852caba1258d255dcb52fc4548485444ba6e2a26ea8a0a4ade84822d652c2a296a83884847cac97e17d2b2439ba0ac9512353716f06b20e24d7b2fd09046afa37423457c5648b2fa5fb1a8a8da26e0a55dd4b046a96564a69070993755115102654f544565633745e4b08bcac614f2c634aa29b8be8a165d792a2534aca968a88a824cc6afabb849855b2ea584381a563226c38be8a1342bb959375392442b2c28285410a1565770a5ac62c64e45289153c142bbab28a812c7110e18c49a125a82857728e53451c5f5770990bf142b88ab41d4114d0a69421425c4a695a245d508a9775f422a5095a0792fa2857f2a2a68d29b8b99970a6ae6a38ac9714dc16b1aca12a22a216ab8afa8a8b797729a58c5dc595975cc21d4147cdd514af0839322f44f8264bb17aa08a29511872a28a8163224a2a9a4548f0f2a586ca82508b19092a214f21228a89b062388a87952c4d8bb8a29660ad42507504ab05cd711e42e23ca3e2261e461d1f1630f24da7215924551027d4f61c2844c95e29ea8a2a6e858c7d2b2454264b1858cab132bea8a2b255c2ae264449591dd5f163505092d4c7)
(br 98
(k 8 13 0x4683ecafa9a11a8a92e12e535071252ca5140791ac8f9020f249959534bf025d7d5dc157544975342de4882c6be95114c59490855a8a15124490a9a3b92e6e8a685ccb484aab25c440a8a4b825d4529a5453741cbb03c94a14522aa392e14f4548484557d16f4957709c8a79a112690a9a2a24e4aca2aaf82b24e57d2a28a96502f54b28abba4a17720e35883926a6ad25f8235391711775f45f497156535450a29215dca883b96f1262e22058d1455f45ead21692e2545455352514d1692e2a2860d4f634bea721565c54514f28aa691629e1715f54514f535250514795c4a6aa28aa6e0ac9229c8c69130126c396959d4f28e90a9a1224e4122ca9712b2a8a2a0931e45cc379372e6ca9512d25f5832b21652a23885a4a8b2a5f4612ac2c25a4a88f2a692a26e1952fa28b061592ce585852a24854d24545374af)
(br 168
(k 9 12 0x1595344c8c399a25c28a6e8b3852ac612e55d5953415f335872ae25d1547c5349e88f99a12e2c66e84b8a0848ab26eb225da0e0dd5ac285590bf11e28a378514dd22ab5b0622a28a53458d075f45055947c22a4f4a68ee115644b18ab41c29abe8dd10928a4e43694a9b8d626e0a52e23c83783b8955649b9226e9765788a861caf9415348a92e05090e668972fc33427a6ca82052ac656497375071150f21472e2565a93745989529a1b4499471e425cbb504c726c63430ab495e05d92ac698e1ab2d290a9a2b29e8a094b12e0c7334295090af18ea086f4cd27aacad214a14237e5c4bd98f5a55953525171084ae220e31c58cb7b56be9ba17d28ea69693ec2b26e863907714a6a6e14a26429a3c92a30a2f65acaf374a69320bb25ca51b42ac5f8c723e66a82a28e222a0bd242c584892157c4546d2925f8909691092b29ba0e084ad224490aca5649e85ad212d25651507113712eaf83697a048ab25f94126ea69265784854d3648d)
(k 9 16 0x225a15bc6c8b791514a4a55712e1771e48a89730e1a153461cb19662d41663c9561692d49c8d925d41159084aca5147929a44c53425ca7afa5d9ba638b7858d1524228e8482ad4528e4f4a6ad261cdd41c4f46544895953427a5353745458c2c662d4129e5644b9495a45f44b96f1694957708495952c26537454b511529a4dc5a5770aca4a296565155bc4541b44f47761c4948a93d2d64a49baae4999a0b32b225d0d1594f4a68434a6ad248484a8e04956942490a6e1774dc184dd0b52424b97a1594e490a522b259c6685f94b4854d24caf11527a374292c39092c69ba0e46829e5653915752d1518753414a5a858cd95340a54353914f2b258d4b29a8a92e2ae25c42494855d392de2fa4f58721c47c972d42044980f2b78935a42b22956f19d7711f55ccd2fc5044854d16945422a5a5634f5070bb21a4f42243349ca824542528693d2d421a505632126e9260cd212a08155212826e9020b512e47866a522822d4bb564c714d0bb94f484a68ee21c424b18be985090afa8a96a4b85f492aee9296527a27a9c9572de052ac653d0d61d690a793d2122e57d14a2ee55d594545dc338a6b0e1632b29289e9594556f14d10e8f811d5713d1772121b8a68b32ae458ee4999a27a23e24c434b1b425654d1650b1b429c8caa9a5c49e8b194d56515364bf0b18cd5342c65654d4541692d4564d958d3d41c2b226e3794d0a6a6e4088629a48443a3e02fa4206917cbf1664b8212d0ad22b273c84a7206e68c90ac69b9265791a14a11a2845a81265bd69494bf0ab31c8399a27a2d2564b1a4a6c82954d0b2a963425a4c2a9ab18528dd1691852d2375a15354f48418d1a52d225d855050d0b2857ad2a5a4a525091c55f)))))
(br 111
(br 103
(k 9 16 0x1ba4941421ac59a4aa58b48b399a1ba84a8252418e25c3bac607712e52ada1572cec68b3863966375695653d05587912ea081e4b343c50452d5935610e25d0f3740f28789701f59721c2b2af85655f12ec890f59cdd18d510849565a455c56466539169514a4b2eb98a38359835a4849450d6a39560ee4ba8228e32e69c292cbb3a3b8b352c1160a1564872c6b381ad6755c4ba1e06b2ac3b8a5aae21206b2acdd06b52d4712ebd8a483b92e1672ad690975042cd4b056440b16b38b38d62cd0f5443745a8284558ad102358579511163b85a4a89422d48759c374970545592c64247755d5f2342d42b29c83ea8a6e89c89c96a54450abe52c5cc21a2854105ec3b17b5654f2e66e94b1dc971970a12de87835e47d735ac6b0b515f2966e8ee17515947c84b864baae0910f235828c558d62647d0971dc2e657c530174a50f24b94b2de3b84546c93957c3c840840a9a0f23e8875d4a48d6508524a28b694f4e46b0ee424ad0af94b1dcb331c514a48a284ba12a094b51d35052d470ce0991e42be5794559c770ac9395cc0c612c3cb2e079122485592c65b4a29421224842923ca12528ee4b9ba0508d63389743cc5)
(br 143
(k 9 16 0x17d1dc5156d1633f413222461c8d1dc3145f4a38c5514a88524a8afa5b4948a397d514fd25c0a114c4d92e0a10a1514c51fa5444d8ee52b0a30407758d871591fa5b55704391a558ac9631fa5443f44e48d0972ea51ada50a9a0c196ea293505653922418b52cb598715e9c9095b413ab39972e614a65c1224ba124a56d012e46acec596f5454514f14f2e69c8b9a8a9ab0a06cd5159ca59735141835f4c78a51875cc5b9674e42945d5672e6a295118752d6d5354105249d51428eaca2a292149102cba8a84855d872960910f255ca4b72be83795714aa68b395731aac81b4890770d648a829c8488c596f2faa282058d2ae1028a859d592c6a68b69712de32ebea8a46828d870a297175d8b356b3963296146c392125c2bc5f4b595a28c8718d5101e5571663787309c8ea5240f2ac8254794e54d1322fa52c53cb99632dac38534aca42b38c64b8294aca8a15959caba722aea58544a5a1214f534b6a72c3830aa8a1229a2e634e5bd6732ea2ab21574254909114669c514b3b06346a6a72be8ee62806b274610be93acca8a09d51551053cabafaa2a921632e607758cb396d2954d2d62da58d650870a51dc28d6d0b392e21c5ac4c946a782344393a58d455f5393f42e6274d186b5142cab98ab95158c0ccae2a297530e30ea8946a7b520a6aae5ad6d0d1ada156b5a9e2e631c594be94f2a2346a6b0eb1a7218755c55c5f55153cb794552414533221cbab2e29a65d575cd594d4dd)
(br 163
(k 9 15 0x94966252b48b69351fa2b25e4b6942a682d2a6a1a4245b462ab2e385b4a8b064a4d5856494b0a3064a56925c2522522992e2da2ac672cd9709aa1212925c559972cea2825c5996b51486b0a0b55b42dacf98f32e2da4ba8a4245b45a8306b68da4d85a96e868fd5a54105cd692de5d4a698a54426a5457517111529a5a4c526ac381823354d26c2f23148692e1ac26c9a8beb8af6a785cd590c50a0844a52ca91a2ad691714549aa122ce5bcc1860d6145460d690a111aa6859cb38c560cb997b5a49709b1732845ccb4971315150c1ad21362dd9117b30a59cb991aa69692c254583169654c297b0992b216160ccaa124685eca88a22ac54499644b36b40ea2ac9708a9425e41424dad22f83383a8469324b966cb8ce82049d5e419cc50a68de1322ac672cc1b3534b72a2099674bc93611a25d0926a2f94aa2a6e0534fd182869155a4a48558b492e314112b4a1a0892d24850d169242b38bea7846991175132cc8a59732ce2da5447e95653462ad2a282ac534750af2eaa8852cba973534c54842bc8684b9662da2e6598bda1a4d8c545559060ca32e22ac5f09f0de598274b48b98ea598a0a1a4d8b38a2967292358b31ad0b365c9b5b426e59c6b0992cd51075097264c5424dd)
(br 53
(br 183
(k 9 12 0x4355f10d52ca48565372ae9a8a083f54159c284815045059514b28a3b98e13528a3f4bf21eab82354521a0f24a489af61594355f1091591e489a6a9b9662f29292952ca495117d4f45e4b68b19429a8a089d225451fa63d6d28a44c848a48993f57d2d6212212ab8c70792269ba6a59b0a13726c292cc85fa1261d6d0b510d4255f09e96d564b58c5a8aa888496d2be0f22d48d0a2a1e11a5f98a12922c5a8ac96d0c396a9e8f24d8b695128a7e96626e59c09bb169eab2af89eaa227a544a49295b4c15a40c7564b597d4f41452a223aae26a514c743c1fa5b484aa218a57c9a8fd55cbf109084af62bcb196551458ca88bd9515157d1092a25e41512e484b065c5454d5374545149e941151282115544a0935265990a0ada2a2a2ad25242daa09491372ae59cb68c551435668cc88408996757d1875ad51424504bd8c510f54426a22a3b932135274872262a25ecafad6ab8242a59731564d8545914d4c718d17310d57ca8b2a10d57cb295162d37564dd)
(br 213
(k 7 10 0x13553c14957ca59ba84817e2d4810a14d54f08a8d097d3755f26a8490e2a229e4097d062ad2ac97e1022be438a343d4d0439422d4c103f48495128c770a69513f48495f21cdd59c17d15f296ac9365a8544a4a1258c9a85a8a32ceac9ba094936b194f0dd08a94d252af8afa964d8bd9734d559284c7)
(br 193
(k 9 13 0x29645429ab194f0b34e42cd090ca9092da2455f454bf046ad213d57d152d4272b68a8a2a484504a58beaa28491337452c8a95f0dd16d2128aaa20a79428a8b93f457c4555108a9422d46e9fa4087e95f0fd44c8482fada3785b4dd21e0dd4e5132122a253c84a2a9a90e2da2daa295f2a218a3f40be468fd0ee378544bf07e90e28d0f2054d0a6a1e608514ab1022be4242bc6f169204870ee6e843c6e98a2acaf8374813f428a5448d1dcb359c4f421ab493d29eaf84f8810a292a59ada58caf9671672a258d6929216b1f4524b4902598a895f29e8a9427e86e8425632e652caf8454a12057d26c142a094b0b327a28ca2a1e0770afada58dc14e4dd4d4c70928a0a1ab48b09691ad1baa88375515951514f2a22d2a2a9a146304599630515692c6d793621258d5f0a11452926e8a594d28a5998a1632846e9092c6a292522a5348d12529a2355f0baa9a1712c28aa9e58c13a375bd2c65d545314816842f68a89cac622a84826d151152be545632122a25ec544488b958c534172a8a2aa28545150c52be544dd42463764424a88a8a8a57c6e85449ca9e11a644ce8a342454545455ad0ba9095a40be2d2425af26c292849bd2357b05a539534a488497515ea298a89afa1822c25e41e450aea545151511823742f26354f2a28aac61462e42a24c9632f22f25ca2aa28305632be84853453ca6aea8a9090b51422cc6e94d515134d537)
(k 8 12 0x16d5a4a894d0dd2d221ea6ac629a5b54b2be15f2d4296a6852cb358c8497e29a48416d5249caca84913374770b33147ea9a54424545145424564848b557c2724854d1092f6b98772d2628fd5149e884aa26eace15a1352a23f4bf5345a8af98215f26ab589b0a6ada4f5130b53f4dd026a5984d982af96a14526a424b32fc61caf8a289b4245147e89b159545213747755c1692c6b98b4a964d826cdd09b2840b552c9b112598ee1ba57c58cfd0af9635f4a593616637458d4d4d5af05ad511453f4dd59cc709d30e146594dd1592c6514a687913a598305590aca4a17d0b35658d4f49cac64255f0b4b2a53458c84afa14d31ac59a30afb4659c614a6b16d6ab2a88b18b9ab22c661d650848f237458cc15c45cd4d1632a24255f4d537))))
(br 183
(br 33
(k 8 16 0x13517350426a60a9609b57c5a54b0a495157c8126a6e86b47e9295b48989e8544dd2d2d5941296be93526d9716d1513744254117c57ca88dd26a2d2545152fc31a4f4a095113d22a7eac61213749aa122a22824f4a4afa4d56d1dd87046a9621e2f8bf0a115a26a5f822a304a143c454bf22c3749f05f93522cb30284dd11662d5f1695cc18c948fd08b5a54b26c4705aabe1362fcdd1352da1ba4d50952c7755c26c1351cc379660af9735656926a4d88e0b350457cdd08126c7731c2ca142868a51dc9e8684acb16b48b4886a1212116a869255648d159044a1245460b4227a5645a93a4d82e26546913aa285e4a4a8a16684afa2ca19d27ac5ad2acaa22a2524b28b2a8a2920811424f965515a114908b195275455f45a4508a2965375593140d094ab188aa8abc95904c97e0abae660cb19660b354515235094d537)
(k 9 14 0x5b5690a1305290458a30e65fbce26e09628c6e8eee5817e4587759c3745082e48b156285354dc172224a32dc5f0a11ba18a14aa893d2822ac3bace08b2fc22d0f2dc1cc1cc950ee224c72cc1415f49a96a18a6e89e88a8b30c19ab544a2ad25f8a29690fd36e65cb3504b714b0a0b0e0b52cd4b1dcc718b2a211644d711694a44948693503188494a9aac622a3745e46294aa2821254460b16b48305a113a6eab2e585a88921a544508be9b9360c596e9482dd37304564544acb2a6e86091504dcb5455791ba0872d46ea1a08e10d2256922a26e65cdd5649a8ce5088a86e915284504a58b48dd5650d1dc2dc4f4a115f434434dd0a8ada031b165bab28a97ee582ae50509292514b709b09b434664a8942ac826cbc90d08b13650a6e608c395709aa8a5453715104755c43a1e8a859d7d1670ab136b6843ca15455909d4d4dd17c5a417ea096e13d1e4424b72a25649a8f22049d15916e3aa6e0af8afab2c597e0849454d44d4a8b0662c474dc06c94560c1e45152962cbf1512824a4ac94543c472dc8b05a4bf21e57cb71cc2b22d55f1b52cea082345ab6a132545674dc2b220475374772cc1b))
(br 193
(br 33
(k 8 13 0x4e54d292b686299f5145042fd0f58c2c6a896d0b298a58cb68ee3f4d5a962965054f04dabe5cca582a2af94b374811454d42caa28525691354e59f236b6abe1092da5986e9351dc16a3f5450c54256952c282cf892a96a792ecb8239690890a0ad240855a6a4d86e9211422f88a8508de4d4bf15f2965a41026e8caa42a786c9214242d56325c27c0c54e4a49353746d08d1364d4b50a6abe2d64d5410b6a9a4d54b3642bea7a423bb0e0b493d54435eb197312e57cfd2cc3b82cdbd13e9a8b184e4a4a9ec39691450eeb985f49a8976bc3b8b693528ab994f5040ee4a56d2c60f22954f57c9b31c5145a54b1452fa2f25249c94aa78b489ca9e1bd5f4254c29ad6cd4558c2ea294770a0a3605294d1dc37b3ebaa2624a5f4baa122fab1abe1ad31ab484599d454a68a28af86bcdbb7ab1b665282f2d783c9396f56329e4257d544544a282954f28a424772c629e424a896370444d3d4d537)
(k 9 14 0xb397305992925c43c2eac294d504b75b4534b6850a2a294b597e21e52cb362c30eb586ea9ebaaa2166284638408b3a8a53c971630b317eb4850a825b9fa2c61724246d040a7216a284a097228284aea9a82846e8ee26e2dc284212b38a11cc972fc2ce2dcb90b913e899632cd5f0afa6e1225a82d491102bc84f451a6e2d47d0590da14ab385254d204bf1ba1494f4a589c909051654812cc51411ab58fd4e458cafa5252412eb694f68ca12741728a8a09452a22842cc4d8973f56913953459c2444f884a72af84e4b19427e82fc6e9363f48168425c25c9b0a7aeaa889c850ad27e8b48971662d22cc848971742cc4b902afafa0dd59c1667e98eb5838eb1a1e175514b18b1aa29b84b858ca1212598b950416a4d89707730458cb357cb71d43424b82cc848dd6f45cace08125c9b0771152d20b519ab4a82272a683b94ad9825d8710959c21a849634dda12d6af8af96704d9422cc0c726ca108d21e57cb3205b30bf166b5aa2167534b69511515d4a480956854559ca8854494b16685634dc2d616d19aa293959d8516d2ce18cbf16a668668b54f486ad21452a2b385f8a158ca4a9aa08b1a1e1152122482ce4348b2fc910b496d2c64d8772d417259a1eaf96e4484b89c814a25c912dc06d4248da8ab3ad2129212d3a965f81664596e28c58c2525ca8a4ba1e0519223b890852a724249737404e94a468519ba1091bc9726c26c518514849164b97e14a05a5212948a91a458a31ba2a222a4e4a4a9e11aa282d2469728492925c774dcc5))
(k 9 16 0x2421168784d8252b48c12848b1ba4f83e84c94f2525cca10314633742848685a90d57cb9a8205aa1a3148d15f2e6b4a964d84c8b69451592649aa1e4a41572d2484735655f1092b226437ab6945090ab24ca1e4a413967cab82fa9ca2a90ab2afb1617d4e49aaae504a49695b42042ea8a145374a08de9452ea5a50f13928a5a521565730acbae15957ca29295a54b2cc9707e9510a157cdd2960b557c156284892340a094b1e44b94244ad24d8112508b55a41427e8484b49424d9ba4085a8dd2969a90e03e8a162c4540d9594b491ac5936a78b304589d6544f85f4991852d2ac86ccb3142ca92e5c55709b1150ac9452cc9722c08d2b24da9e1955a4acae63398a102564848669091a10baac8b4884a2a4091608692125c9b18c20426c4b8d9b6e528b4ab233abe159212b984faae2ac30e4d8455455cd710d1aea2b2ababe9aa6e3424d429e5b5852d2be8929a75642ccb48b48b325d410528c526a3e85cd5943455c21aac87d57c434a298a4d4a10b4a9e13518ab297155c6142d2544c6afad9abe10d424595151455a573235370c3973296b684dabe2be52c53ca29594dd352d40b5204484a526aa78a48a296d52c242514c5565730629355cc4d5372962b20ea90859a124baae2925cd6b05d51521aac8598a112e2d4810b6a7252cab9512265653504ba124847e8b52955f37477)))))))
(br 125
(br 91
(k 0 0 0x0)
(br 110
(k 8 14 0x16a5140518f230448ada9c82cd49425870aca72514bb84885d83cada27448a7229284b0e438514ba89e61d47048a9a3b8b313a9c90909d514159535391490c2a9a265392b2a298a15768c4f99929214d59cb282858713ab6a727e829ab68b394d565390a598b28d091710c89322ad470ba97d62d570d99596f567515510564b55d40fd5c4ab8912b2a7aa204eb2e55d712a22ea2a24cb322aea48508b89732eaabab2a28cb8564be9325355703c8a15b54f4e53525c524ac82944f8971e48da8a0872ae9a82ae9a95921ca691a9c85148d167545090a2999089159132439472ee55d754d4b533c14d3f53d2a20a8b2e534ab9671751a4970ab93571cb390e9c8c593513209710e49821c79151244bb4e409726ebaa6a5a8234970974f4c15642ea545370628f204eae61122543887959cbb18c1354e4acaeaa6824da313e4c92e2a2678366264acace55d510d7aee4dd35167167264bb9693f4875150f)
(k 9 13 0xa285b54d1514d58714d14d0dcc3a8e062ada3f459d712b213ad298a292274ba9fabb9515145b42e45082f4b8b52abaee5453503f5674e426a9c8a3aa2b68ab94b2a2ac87e8b9a6a322b89fa4d4b6aea17112a6454708d1429a93a1b359d515154d25c29a4dc5a49a94d04f58b2ea535514dc8f0c597529aa882eab8aee5353525d590baa8229a4782ead3a962ce498bb05658d296b485d4cca96bbb2e4bada8782ae3c8508e63b86709316d47c97092abe2ae47d3508f8c189310c7716f19cb31450928f23f4930274c526a3f54547c975dc57c6ecc3aa22de2de24c772ae59cb30434c517a3f49325d690fd13547c2ee2dad09356dc2e65dd1f55c0e6544813424d5871dc2eabb8a285ddab2eaac82eabbb069a8d6338bb8234791fa498ab96703ca8a13ab68abaa240818ca14d51f25d4d2fc494a48b4ace27aab82922544244b96d6954527a388c6957060942b68434c10bb8ce55d1b5ed4d2340ab59d6b12e5342cea6ab214213c5d96f1dc4bace0b3594a68b4ab2ab9471c434aa28a3a9a46aa229e5446854b04249752c285455dc2cc3465acb9b1a5ecbb8ee0a12ee3894d25d570a59a56a429aa2942545474d4cf)))
(br 156
(k 9 14 0x3b96d3422745b55109d2be5b44ba1e0751545a93e0a6b0e4985258760c27a348b5967684a093a5441f43389b10eb185a4beac61692fab1951294274a0adaaf98e0ea21c21ca7b0e12e21d970be8ea8f83a85346928a3b80deb4a8a5b4529351f40552ceb197717d5b4a28de438d6578438b68b6aa23b80b6942349a161c5525c142438284871ac4ba1e01a51f2ce4e90e2c6544770b3b0633819d872a24b97e06b5dc2fc9709e92a0c5abe2c84986b5dcb397e43861d4d2d657c772bc910be9411264e813aa297e25c8d0af12e15e25d7d0be8d62ca5dcb38972fd41244d115f0bf17330e284af98ec18284870b698a2dac5abe0b343c90a9a499671570a50ee57828c4f8ea2949111a274670ee5f82545144760c57c57c4724c5cca5936638d616753414ade8af89f6a57d05f90e14d294c758c18f2caa6ae616721c59d4d5f5450872be05090e5184b8c75fd7d037893069295850bbb0ea4a9ab6a3e3c85f5570b503590e1ab535772ce578c70af0bf21c24c438b29852fa2947731d1f58c69cc68c2852a9a0af2c63b8a35f51f17704397e31c4bb0a2be6354d24d4f1572ce2ce6acb182bc4eace8fafa2c62ce6acab9635f42ce3591f5cd851992c608797d5dc6b2bd6551499)
(k 9 17 0xbaac62c629613ea78f229e13ab18c29a8b196b2de51cb3a7a09724c166639972ce4e8274bf07146c4e97347c2363b8a168c8392e23e2845998e308af0b7ace55c59cab92e1912cad588fac6b98638a152c1662844318a1423145992616341c4f9571ad0f1e54510f18745455cc3a6a14626a61ccaa2aa784984f8a31ac55cb396f2d6dc8b396f64545544296a78b78498912de57831c5fa1a2458d0b3275630af19728e8da8a1265bca3aa2a08ab828d4f6a4146358930a792e59c17eb393abe851caf15728e59cc893ab9a8a16357cb38b9a8a9e843d9519507d61d152fa17e61c63a6a09d28c1f4bea2aa785ac932ce15e28c6b2faa2aa229e58cb794714503babe2fd632a241c93058ca89225782bc772d46b167275416644f45154d05a8a327c4f421d4514a6390232a14a15e29a63942a2ae205a97d2ce638a32045281d4af0b32c635663460d9514aa698e50a8229a14ab18d0ada0a514d0508d6315711bc1aca3ae65782e2508379732554d10e6385dcb38a38d6a6946a28142438b325c578b54542bc638578ca98ea6828ea6946a7a423c851d6d016d1bca121c4a95e14712650895136294c71ac20e508a504a8d629a4995e2ec2ac5797330a29424c21c8112a614a131d450c717615e2ec63b160952bc5dace31aa7a4218e14a578971452c6534a114559d3d1a56918b2fa2845f45c4b297d2bea8a3e5a4356c382858d5a4a3a421870a11022454146d6d0c197125c5f85986b08fae2684a131c2fc25cc71a32ee55c25c4384394632e3ba9e8f9075f4b497351549))))))))))
(vacT 97))
(vacT 106))))))))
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
(vacF 155)
(brp 160
(up
(br 95
(br 132
(br 103
(br 179
(k 8 12 0x58cc996f5b4af89c9751752da5942eac48d39935b5630c1ada2beb2a7e5abaa5442de434a117a16d66c619527298b5bc872c65485497a2e66690a3f82fac496d58c4fd5f2d5b11610ba96d66c62cc323c594ba9632e4eb0d388f2a22da624b99512c62b85dc5d56312c7596e3f862d752da5942ca5498617230d510ba94a3556319c19a2a45a8b330c5b4b29d6b7af60630ee5a8569652a44345f45995a0ad58c62cb51463acb717330a30c584c29a12ea56952bd8235b1644c99833165d4b517207939464c812b431664d390856c4ba95236e5bc5d57b66d6d0c298b2ea4b82a58530c33662cd3b0a37a64cc2ada5d4ad54545)
(k 9 16 0x2d618358d8b07588b19c2e4868feaf8c58569893264c56b0b516651475b06b7823d6b32660c22d6f02d454a8ab595f44c4e4d29512cac68664b2b4aa2ad65bcbdb162f62d42d49316622d63058cb919315f66cc596323c6314675b6e5b8b6830cc5a8ab982da584b2951694284a88e2c5a961611515958b16d21ac9a9e18d296b69732a230abaabe02d4a13bc3f99622c5483bc2856d2ea568d524c64c5457d0c996a51475ada5cc630b51422945b48f1aa6185c9611aac1ac616a25cb182d48b17b24c850b532c18b1a4618e253ca329da705083949a90223ca917228db102e5352c6294a903f97211a294b19525d8a36342ca225b70b6902142544b69ca2d654ac60a962d4b2e61162cc528619522ed6f5142ca0b92c2779891832cab6ac652db714505cb16a58b2ad609615f62cd392635e57d6b58c7f05090e5856f2d50710d10d1291aa434b7352af8634bda1aa78beac20d55d416e6aaca0d55944d4c35ccb0ac615a3542f66a94a2be94a962be252584c98599aab681fc54b1a2da584635592d50d4fc624618a10831520fe6583b87f2ec334c35ec0fe5d8619523358d17b17b0b2b269ab76056a6ac99312fa418d897d19a64d6d13114220cb72d40c35b4a13ad6f0cdada58cac8644b698b73cbdb2610d2a46a8549722b250baa0b595a549850408fe15a54ada3162c65acb694277afa045152c88b690d5941dd5916b584b751577))
(br 148
(k 7 12 0x6cd750599be07f32c2dcd55dc30a6a97530d7b18b0728bd3ad752621914e416e56aee3ad915d57b0e50509961d672aeac485d5450b52ea2ea2ea4d8b72e4cb19a3556d58c5dd4b097312166bd862ceb0bdb4ab1a7a1775bc61475af63bd7509f96a614bd97527a16a354b95b561032c6fa7e2f662c638d298d186bbadec28335770508e5645632ceba8c2830ceb20ec59634f41a54fc5bcba9631a73069f9965a85a85c975614d55b55f)
(br 175
(k 8 14 0x31c4e86fb16a885ccc72f631a31d8b5bc18e62d5125c2de438b78cd16f355b10cd2eabd824da92ce639130b397652c43463ac64b81a55ed6f18e6358517b18e3a5a916eb7874ac60c76a53959459d7529577013a729722c2c68439630a15bc59d612d4cb09713a1725d8594b6ac608722c2b4c296eb796a6a84e9752de69424cbaac663a0e2ca0cb34e728478e959402b4871fccb3946f8a94358d1850b3b6658d65059da533ac18468b96356d03fb1a60cb2869d8d0b75bcc18b95b4cb050b1a1872ced99772c6b299a5aa7e2ce16f62cb703f9876acb791e18e0baac65cb322ea5b45b8638b723c22cd4a3eb789e8e513d2d44e8b9584cb05958b1ac5d4a1052aca5d56737ceb)
(br 94
(k 7 12 0x2045c89a93a23c21c5995a2d62a44d824d6b4d4a898e2a258418e5285b966ba84c4639de14a58c59874a62bd8638b9545650bb9664c49fada66831d3516160c2b92e2dc294c727e26a2dd777340c65acbb8fe2968f83189b18e5dc2d4b75bc8316d2b216d2e463ac62ceb0a0e1362de5b8b196d04b8870fed396f2e4a10b918eb388f5d4cb)
(br 67
(k 9 16 0x890da18727eb696a16364cbb9752ce63859c5d041d7558d8d05dd7558cb396a2ce63858d35355990b29852ea5c8176b6977322b1b1a1725d4bb9075b43b9960b95b4cd061cb34d4d52d413666cbb9664c4c70c4a7a59c2d49f8bb5b41626591e15a639d6b78ac85aa9686861454ace2de53cb58595075cc5bd854d45dcb99852d6778186b7b221752b5675442b45a89f96b37c684c293f2ee204d505d17537c59cd52e42c65cc2ee568d55bd9119b2eec68659391673544fcdf63ce55b54509f97561c27e5baee1ca2c6544d51528385f4ef1634d4a896f1b420eb183356329613558ca59aadb86a90d4fc58ca597729e262c38335630869aaa5b6e2c69f8e61752c2c489f84c4e5382a484d8a941d6d098a9258d355bcb509d1612a259cad0a896713ab796132c2da59c5289d5bcb09be7585bd630b35d4b984d4d513513f2dccb5dc30a362b6b42b385b85b4a8ace6f8b096d0b72a2b39aadba8a2ea0df1aa4d96b5b4166db9752cea885c85b56313153c2cd6b64ca8a6a0bb92e7482c563196989de63b060a55bcb185caea31a3acdf16331c0eb2949f9be54825cd51be0891ca434d519a5a823ce53ac1666683ad3f12e31cdf2a41946a8989072d43544c4b951475936025c5d2e49e99635a3acdf0cb1632ded68bb27e21ab08df3947f5b41071d25c8c716d18e98ac61632e53f1630c2ae63065dc6ace0afab19d20cb1beb18b9ab250a8a778354b30b79362ca58cbb3a41632d425d4532ca11632de1452c6988eb2de6f8b196f3548b4d45bc25c9f97229e5b49fb1a1632ce59862456ace5bd8531c186b78b699358c2954f056b0a30d675142a414ab1967023ade52d752b4eb545a7)
(k 8 12 0x5ab562e4a885993f17b4c44fcef334172b19671de27eb985d4b913a66822cb921a26a10a22ce5274cb16327e2ca2de4fd6d5ccd52dc2d4204a516216e6f8545ab1466385289d11628c4d8b73546f0614d55140ee29c8d07289558cb396ebd8274b90b59612dce55b458c395453bc59c274eb20ea89861d61452dd312cab196f16f2949f9612ea6690713127e5bc7593f524bab0e59c29298859d6f3ac9f96e1366342e4b09468399616f26c28c2c54517b085514a561434e59d451452da51a7e0a92dc28ad084b99b62d673acdf1510b3862d672e6a294b25d85024cb712eb68c5aa29f84b88d1765450735463))))))
(br 137
(k 9 15 0x668e33062cc6dccf20e26a2ca1425e5a716526ac597213a1d6c39c6af82becc97d61c3263aca11ab5e5a753c2ee2dd651a50b95958d0b90b75ec4388f2ec5986312e6781d6db96e10ed39be20e5dc1d65b8a737c10ebb8b6a0e6a82be5b5071fc41db709a8a969cbb92e6796a14e5dccd5d4274294e306691e2cd650569d69aaa21991a24e8c38b72ee71817560ca56d4b9812652b56bc9aa7eac6030eb29025cc5babe0a9674c5869d49354b0adac6857d7714e2dc664bc9590bbabe3f82f433c5923c58cac942292564792dcb50bc8d3abe5c833c5d97957d611772be61c584bb96e71952ba8614b933262c34eb69651721752da718b2972c6b06a88a6975060c51adaa4829565664b99aa2f217958d7517915ab28548a35b4e33f53f062cb09750b32b498ac65cc0679525849495a30c98ad61a253433c9716d2f2988679292b5636dcb706796319c5ccb188737c2c65b5834fc2a2428a79733f421c21d750ae6580da62ca718c4385737c2c6bd8519523265cc2d45c8a958d35163544cf25da70bc99919eb29610cf5640cf584a8b6eb5869ca69a21262ecd50bb33d6341d45)
(br 162
(br 134
(k 8 12 0x548bb861acec182a4a533c0a929461acea685dccf031af2bb94f2c62a5830ad2c62c65dd3933c19e25cb9952a694a14d27433c509522721be33ca91b437c046ac2679a2548b396ec59862621865cd590a95842dc5857760c322685635349b5ec2e4cc8bc8a917213132c6f90ed385cb060b195a5c8c333d35019e5b94a1464d8f214a10e62c51a9a528cf25cb98528cf316619521791a160cdca4a33cb90b90c194a26d930e55dc183394b194a30d4d4e56d)
(k 9 16 0x2e4e78c362d6f5b5670d115233c2e42e4d11aa0c3316634a933d6d0d53f5630c2b7260c614cc8d11523326682a54d30661ace2b20eb234498a559c2ee2dd612ca15230a645770a93ad6760c6145f45f4a519abba52054af2c5854a9e0ce668b90ccb4a2ce549d667af62f260c30d2929a0c32e65482e4a935a4eb7a1ad1934e4bc929204c28cf08f1c90cd2ce4394a0c3366b3a5254aea098b5adc85ccb094d186d486188f6e4a90c316723c172de9936b433660d750d564ca54e4e55b40cf41cb90c726cbb8c31611a72ee2ea6190e1665dd835bc262d38cf2eea7a6a8f8548285515e4791d26645d4a88bb9632d6bc9852a5c105d4b5aa2614a90f272863d6329e152152bc98559cb989f8bb063ace7eaeed5825c838b99772ce9fada5c85e57329e18d5dc5e53f58c3945bcb39725e56d05f4b7b22356bcac653c6cc5e4da89766c152d5986b39fa0c35bc2f26350732631eb7ac630a66c6e4c359d5104e9422a46882a4df1963326894a151564bc8bd8bab565bcbc952758684bcada0eb26ccd985544b917d2f217b1e4a88a9614152728b93321ca2a4a89792dec2aea0f227427585152839863ab4e052b56bc8cc96d2e42f21d25bb6e0a50a91722dceb6dd671041792842fa584bcac65cc9769c5e4b0aee0c32a47e861aa2b38da0811c623ccc95217716e509992e430ad3af2bab060a51ca31c668c285497d1d3356baaeebd82e461b7a4fc2e5755b567059cc8b56394644b9afa183332d5af27e8bc8ba9915dd7b069ca908d63cc18b94fc2e4c6a0eb6ac6948a8815a31db3544b68f21915ecb38688a35b5290a52ce2c42c6bd902614e904b8ad21c5b86f8e329437c6893631e634c18509de5cccd1511a241cc32a54d02b4a9142758102344854a4bc8599730cd92e2f22e4ad186db852a0e17968c6e4bcb3669d752a56d0c319a19a30ca13bc322614bc8d218333629eb5b1a30c429522e55133d25))
(br 168
(k 8 12 0x19a1e431cc3b0675859cc769c61831ceb1865e56f2a45bc509670cf0b38bd5d4eb5e4b905eda72bec28cf02756f31cb39d6ac86397931a2e434ec699e19aa6831da70c70b961cb390675ac60a52a474833c8366418e59c2ce63b0a528cf0c72ce75b4ea78b78af96561c306b796531c1722c96518eb3872d9330a19e6182e5a72f262c6e469c5eaf2b79673ad6d01e4cf30c63859c4bb264fcc297215f18ed382c8c759ceb5642e43f4bd859cc72f662d852946785f58302a44e972d392e62c2da2cace31ceb53d110c731a0a163463ac6146564b19860ac9422da142b1972658b78b90b95b4d13ad07)
(br 156
(k 8 12 0xc198ec497b0d3af2b6857d7502d46397b6dd7d5b51f0a931a1a95f4a6af657c1c6c998d0bd926635b72beb6a1a2f65dc37c6398d21c1774d49d1ca5e8d5975634d597b2ea4e8df57c2ee59cb50b096a4399e0d518e38d6d072ada23e9a8b39830d51a28faeabb82d4c6b322f647cc685a8a95e57533d4f17b17b18eb6867a6a0b55d50758cb90b1b6234ec68b18fd1672b22f6b199ed08595592fa59cbab4e62d6d1671652da14ac6b6e61d1f06593a094afabd9ca0cb16e5296a86aee0baada5198d01fd631a51aab6af686a9a0b51a233d6d0b558d0730c2da62d5f0da94a356baac6052abe565750172ccabe59d7702e5991caafb16b2829418d38ca52a442aea18338ce55b51117b0c71cab682da5caee31d4f1ab18b3526ac97059599356d4aee31d5f0bd9523325d55f1755b56747ceb)
(br 159
(k 7 13 0xb69652b201fc54a4ac68b558d750c4ada988fd0c49291c65b8b92da17262cb68bb98b1675b4cf08717233cb39a25485d4b094d16131624ab1952c48ac98b57c2a45cada7285b4b72ce0875bcd13f4eb0bb8634810b55cd6557c5d4fd0a32f20e32525bcba96161ceb2ce050ada166b99790bc902afade146949526658d0bc961204eb05e4b9abe949673f57705094e2dc758b99673f563494cd)
(k 9 15 0xafa3ea78675771d62be33d1f56433c5c9075b41be528d10b31422cac588f98b0b78ea166929a2b69d61725b43ac679a207547ca553ca912505dca796d61ca92b252892a522be2cc1d6af8cf47c5dcac97b49599021c5bd8529ab6852a9ec3821cb304f9027594d31c2cc5bc59a4a4a5775d4cd0a92b20869892954f086959614bb9864c4564334619a55b4a37540a930c615590c2ab25b53169c53c98b0e2fa10d252be9862e430d251a51752cacc929335775ec6145c82854917229e21ab69525292963429e14a5256d05f51f30c9715f1495b49493121d8708d16d2a4929295dc2a45b4af85bc8d5649d16d5845ca0e759ca0928e55dca693a05e4b9a4ac39755dca699a0e3594186528cd62c524c497924a17917a60c7524aba8549791755249d05257531c2f210e28441b125494961ce35b4eb0c3af262c594b69255dd4f05eada989fa14a14a618d69721d60b530ccf2a4354fd06791e0d799ec68c72f65c8bd9861a238c678b39791be18ebd94a27a2ce67ada19e284bc9672e4eb0bd9061675dc678bb8b73ad7507796d31cbb8b70b72eee685b9775d42f2bb8b9a9aafb1a668ba96d14d5ec16654b1a1290a96347f0c4a9abd98618959c635072e42e418c618b908761d7b322624619872dc8391e0552a40c31a4a916ec8861ada598b08b93060a9644c499916f5d4c359ceb3940634cc94abc9753357720e0cd1e414acc91204396737c9d17918923d6f0d39cb21c5e98e0e521ce32a464431254ada06695228452b56bca52759fa928c4830c5c97725d5f02b2619315ed9936246810ac494a30ca943563)))))))
(br 75
(br 103
(br 162
(br 186
(k 8 13 0x47c8498b1ab32666d770d144c5dd591672ee60d651862e4c28ad47c899090bca3e44c84aca54862ca517258c758568b91a28982e461ac65842ce35af25c9770b3af237ceb47c2c2b3997316285132a57b10914a16732623cb5204424e50bc95a2e4d1306a796734253421262da732eb9865d83084942d39a152c3ac848870ad44d9b2a41b53425e59b59c212cdb2e5dcb75b4167226dc95256469c372b398b66cc1af20de993316d38755913b26159b2cab387a8d7b2660cc5a9e84aa21732ee8f8549292945dc21d7329e1772e660cb53d432232260da76bcbbac68488f94f2a2284296c594f5e45dc19623c35b5e84ac65c9de1632842cab999130ad786bdab14ec585685098635637cbb9728f85a8ad0b9af258cb944d35)
(k 9 15 0x146448a53bc0750d21c4c32a45a94e086952215b1061952a69250c3354a10b38852c2518294549262dc5198e2a211a518a894a0b39511f453946549862ca5d9a20f512558c8f0b69511ac439be1351a235858c6b1e4d52e458c728394ad17284829ab38f232ef199b356b390e18e34432e5846dd6d21c455dc39468ac60cd95a2d4478c68996e14a3165cd1f0508812d458cad424ef05b9aa0b72442b25090e5a836eb19472ee5b82249cacac995a0b71f45b42c621c795945b95a1634243c9aa122b09729a85c84d4b944c2c6be869d6761509544830cf98b3265ec44c54ace1774d56305b59753c16ec597b59dc31a752c59c5ecc9864d092e54f05d8a969cb3ac652c6378c16562cc9a9e2f2b1828453aeea583bcb6b4e226cb8a90ef14e2cacbb16b9b9632626a5456305ca26bd832eb697b53cb3b860a92d458cbd972a58688a1054b2e2c6d39772e5731ec0a95b54b0b69970e55ec54aee152438d29510795eceb0b717289ace2da65cc5ae6cd8ae1861095953924a0b5172c28f50b0a722e50d04791358c11e5dd632c28d952bd82f2d394f0b917969daf58c354548d1172b285c82e454b0a84acea8811e548b5424212b19591092f2565652941ecb08d52e4ef0479612a4284b50bb3542126a951084ae6316b18acb262c65cc8b4e4b94d46d))
(br 132
(k 9 14 0x32e2ee30a644cb96d57cc5862cc9b86a7b4a29e052b1a50abe6f84d4a71de09ab12538ef5dcb38bb98b17559c5d45bb120d394eb99774d5d7078d7d20c35463aea69cc1a7a63462d650c198e322bb84998311ed3aea778c198d31636e69d752ee9ab5e2ea2eac898b3122ea60db70625a968408f645756bda7165050aea16eb2b22bbabeb1857d850cb9832dc5dcef0635132eed496357d651832e658c6c460ce69656943165dcc1b4a3d59f0b198b69c62d972eec6abeb6a7e1773161aacfae62dab3862d671de5b56108f1756247786bc53aea5cd352dab18cb8ef1754d432e634c1b26b6a9e0cb9165dcbbac258cb99972dc6446ad7759d750d799d5d5350c198d3169f862cb70b532c59cad172bbada2ee2ee58ccb1a92da58cb95955f4e41525a8488b514e2e5d50564b196a28d1b06757757d2902b4ceb4a18b2d5b11775d51b5b49a94232e0a969cdb8d38c65dc3f8d085cb3ecbada05694a4a57719b306cb9debea962da65cd786a8ceacac1818e69cc686a8dabeb5eb18b2869ccba9ebaabe16d2c65685b43d9ea594b916d2ea6aace2da2ea6ec59cba97d3d5c31632da59ceb17563446c2a426a3c95a6384d4c295a6a88e0a365c2e5b11d6a582445e9ea18e59ca70d69a931a9c8d52e56562d51)
(k 9 14 0x12ab197729e7797230c52816e294b6a5226a5cac6898afa3e2b22be6182da50a52528b68508873bcb946c224ad0f2358a71160d623c142bdb5e3d82b428464d1b584d797b58cb38f65ca9e17229c18e2e4a75b45f450853ada8d8948bda36b198614f316be84a46b49450814a6389e8a12ce5c85b4c4972929291ad633ac2c25c859c59c93142d39772ce6247b2e46bc499670f694ac61a728eb68b90bdb4ed199715f35ebb96146d132a418e3543551b5e446c6389291b34419623cc3355591651aa18d2b51306bcaf91e59d651aa8885b4c1a9e2f2b18b294f59c58d5f14f199352b2b169297226a59c34e51cb396329cc3175036b4e57cb3ac60b3aca5cb167585d4c29720a52dab398e34e62cb38c5aca5b4b395f69cc74945d4b2a36a78bd85957b1645943320d662da75958d1632be30a56a6a5ca2654807931c2f65e450ab21e51b2954f05d4a334456a2642aa20285752f6aca3654423c16d47d4b0a558ca89961525d4a589a8a958ca894e6182ee58cc498b46d591634a4a4a622c22c24a5632a2759ca17531c31d1f0d79975d465cc697b326b6a362be2a4b6a1a1352eabb98b13516d2ca5d58b37c11f245770df62c8706a9675b4af97b5e4b698b59457c6f9610c596e59d7b5d45b53558c5f420cafada1511de639770c6aa25dd1b23eba860cbbb3264c31a64d792da869514d54f2e423c1772f69a9672a2ac8bd8b2aa24d5631b42ce58ca914f54422ca8967053b4e59d4d2eeb6aea1672ca163235772e42d4cb57cc305698e2ce0a92dab294a2d4b90ad05cabebb85b48d01e48f2b45c952b3a3e758ac85642b46382a9722dd8b16accaca534b68af8bb8b52dd753d539)))
(br 101
(br 168
(k 8 13 0xc396757cb90515475d4af96e1092cec185690e1674255f17a638bd96d0d559c53c5d5872ce4386397d2365e8b39792eac18b38b39972e4cb8bb69c8db6604eb66cc91b44c3665d8b3b06a785d9975655f61459cb694517530e57d134fc167424d51631a7386b69720a28c76cd6730e0f630d630c71aac18ea1aa17959d450625b370c28abcac64fca394b69c16369ca59c32e46ab06438ac821cb935618e1752ce5e4872e5b3186d3889b32afa0e2c646c59cb1a8a17959cb195f44d4d)
(br 156
(k 9 15 0x869753442eecb8488e92ec9f96a2ea2c220eb18d9ace53cbb14f47cad07a89b5ec9a85b45baeeba8b6831c5c96e2fab6ac608f9723456d5850760c2ca4d5770b69755dc1675d57720ebe90d0e52ceb090e21a2ca4d56109b1debe96728cbd041db32ee5b4bdace0d7af25ed451771792ce5ecc196eba96d58c0b75d5770b68b95d5072ceb0a5218758c5dcb196e3bc2f420cba9670b1a525150770431e5dcc3a3e60ce55b54d06a431d6721a3894a27c5c80e2528b51728f85a8fe6185681fcb915a4f85c9863c8618a529a18d2e4618a55dc595673a42c28383568faee0a52ea122b6a5283baa2c66ac6ad8d1228d8b6a525843569ab32bb86345ca522da6356141c2c2bb93f29ac3b52252434638332ba96d66c096d5b6630c7f0d2ada46ace438b18d199712921a46cc6b56bb86644d4b69754247aaee3ad9b1631d63d42ce65d752da61c5d4b68c6a1abba12d982e4eb1ea2ca5d4394585756ccb1872ada84b0621247c2ee5c8b51fcc32dd5f)
(k 9 16 0x1424387b16e898b684f43096d285292942f44386a8bb861b0a8d942ac80feb38b1912949ea12926a6182049a8fe1427790e5c83bd750d511a4d477ab20d20a512c518f2bc82949b1de7487793511a5d58311f1760f22445d8892b42b2509671732c659ce92d4284b389103f8b711ab68b1a6a2e658cef1e4b904ea8e2ec309362ce65c838fe5c8cb8bb35658d35070d7329ecb8b9b5677b4e0b92c24fcb19de59c6ac2dc77972bab064385b4910a5ada3bc7909d3a54d0c8b562ee5e453af65cc1991646884fc2265a8b9614591a2cb96eb38ef0baae60b95d5671072eab1ada94a8a0afb320874c4a28eb2842ea508d2023d5f58c9f9451fca38a72442ecba9a70c357c795642fa3554b52423e438b18bd0839672eeb18a79771733bcb39355143bcafa7e438fe2ea27e58d5f05dd6357c488b195f27ec68b397328e58cc1a8a438b183fa365e96e5c817330647cbd96ea2ace1ab2ce60cb758c58d5f4a4e50226e1abe142a7b0a0b757d770af96e1831835dd5f0b90b53a4ef59432eaf8c3ae60e51aa2e45babec1ada9f8b994f2ce60c1836145dce52da5ba5217753c3366acb7306b38b29612ea59c1a7594b09671fcb68b69352ed075cc8751441ccb8bb9750bd08717a77aca0b534e4385cb062f56d05e92221a5a88f972afbaa0bd5cc3bd7705dd7560c2ea5c8e565d6d021ce5172b686faeaaf94233e5dc30e69ccbada4d85c8a310760c949debea9626a06257716d0b6b22d693f69c41cbbabe4383d9892be30cbd1fdd30872ce2dc59c20eb997517757c8712c10769c5bb124d47b18626a53b560791d25b857d0721c1612ea5e9292dc9a8f65d8b29613122da0ea2f4d796e2c277a0e35e2dcbbaea2ea5b4508e957d8358d09)))
(br 106
(k 9 14 0x1ca0bbb06b9963514544f503cb060f24384a4d111e14608f8f2205ab1462248726d45021c569833bc4d8f22ce949511932ce2dd393d4126b18af8870b3b0657d85544544af93613614453c874d414626c59b061261762946111e26d5f1672c69496e8498e04d90e63830a534c19124a49b5141125b8b302dd674a45353947cf506b2ce51c1ca5d45ab2eaf91f0b716729ea3859c631ac8fb06163515292e42a259cafb0a0832b44d96e04196eb38af9854348f9720cb93f2c65b9510eac18b6a5259a126f83f46392628a4e47e8cba12c18514e547c30651cb30a38ea4949b1632ca585452ea52583109236af8585752be525292dc57c2c259d832525b54509a96d2eac192905c85c9365aabe9ca3ebb851c2d484abeba8564b69422e47285f49b26a84a960da5d41b4b697560c0c769d591ea0a513a638914255f5440f23951f1762ce5445c8e560c1cab3a5216722421d5917217229509252ba8a88daa2b0a15f26c5085ba4a24c23c11e3c9363a4bb04889d1cab695f47d4d023d5f2fa5b5090b91d256430608f614b398b57cc7425510d1109544b68fd16d26a3f5730beaa25b56305cd6d1fa26da751d4541cc3)
(br 104
(k 9 18 0x8d145272544b904e5592c6544b905dd7560c2ec8fa9aa296e1251ec8888f14613617560d111469c892aa204998321d632a208709d16e544a55d458d654e4b909313621c518b7064c43ab22e5a72be535513d40a88fe3bc851fa2b4a390e23ea68b1a52162274539510a88e21511d4534a92b20fa948f65289487e8ad21c5b936d5847d8309b2365454d16d4a4a3043b0609d59cb1a52544b9514c70a29510a92a2b194b2be2e49305c92615157c6f60c514a8a8e151272b38af95158cbb0b3a725151f0c594f5f4b692505b48714a3a92908725292ac603da4a2b4a90a90f2b6a8a2222223ca722ca59c515253f424ca68b390e2e55131ceb0751632f67282ea9496e58ca5a8a1452a4fd16307546c28cb184a4a75ece5087146161664bcb06167494b6a52a28a29654a4c199722228c5b96723eba8c49452ca5ec6d16557d390c72725142ea57d6d46cfd5dca8823d2523e7583f4a29672dc8f831cb7059cb9af2bda8a16e9c85baa22267eb561752a47ea7a2962ce2c28d8295795d54511b4e4a89462a258c294baa8a1495b45495129c2a44894516e8f9caa68638eb04693a2e457cc75442a424c5dace2f259d4715158c2a4b69634a431ed598b2e658d4d51418e595872a21226242ecc5ada3f5730b18a28f25b8a29525447eace2ea3d4b696557d3941cc3)
(k 9 16 0x585452a258c0fa58d832ce2c694aea2ce58c75abe2520545852755f1fca391e02f8ba51c7313a14723cb1048abe21c0fa2c64aaea57d292e4b30b10f22e48d8588b928c236549293f4294929351fa534615511b40ea548b90a5a4a4a43f4b305c9452a5675dc2ce5485caa2c294d5d4a494e2ce2ce30a534b3aea5256d15f1752be2c44896e1624796605e86317c43946031a9e9a95f23c05f5dd7531a2ee5d5452dcb947c2c62745f45b851cb196e569362c454a8a08d9fa5882c63e9451e4a90a2ac61451fabea365a98605eb0a4e8b283ca6a9c81e4a88a913a2a25d90e2c694a8a5c857d6526a060da54f4af96a10e17a2dda518b2ee2dc5aabeb2860cc99775953558c17ab29352fa0bd5945955f6155106d16215a30a585831d459cb98544b930a59c568f22ec875150931c136438b71451d65a85b847ca89363bc872e459c2e4eb0569d69c8af9390ba90e57c5398358d0910917218b3aca9544790a29d64c4fd07b1471de59c872be47c5381369ca3e29d4d0a291131659c590ba8b95b4b38b396e8fb06528af9671831676ac53ac6948514af884a9658c2da0a34259752c6658b152b396151462c2e44eabea8b0a1752c657c949422cceb11b1caa6859cfd1451caa68639456144360c30aaf82eae195f6e45988689d535670b1b5e1755b5730a8963534c2abed3853d5f0a8b0a57c2124c54b2be53ca88eed38a69632a257d676ac296af92911b2a20b9166a2ace21218b0ea4d8b369c94a96109172a5abec2846c72a8a28a52da71674a53165c7f0be96530aa58988b0b0aa285c8b30a7a3659c94b0aba94951c53c29ab394f4e42cacb96702dca1172b39732dac5831eb39735b4cbaeaa28c4865cc3b065356d52d1f30cdf)))))
(br 80
(br 103
(br 165
(k 9 15 0x3d4988baa9e51424a668e52a2424a2ab22ea6c4a295121231a6c4c490946c0e562d1b21298854866aea28a7283951b1722eaa2a12d088da7eb68334a2ac64fc728c682e4a90813357507195272a221520cb8a56356d334334cbaea0b915277a8a8d832ccbada27e65c65d7546c5c8afa5232e34265d6d515090a50cd16a9f86a96f28a728ba8f216628a4a4ad4242cc0feb68ef2d42d4a78b691a3bccd07f0cd4fca946c770c329e1972a465d1b5146342a4949864c42da468a946ccd0bd0a92cce514510a2364a43957d2b42daa292928d0919d7701e47b05cb42c1ada5cc172ac8d094d27eb694531a5d446d3f5b4a890ec58544bd99a2a4c31090a916ab695126a16aa1ac61755b45b4baac6a7833aac96a2e42441c44299a2d4a51522c608d99a548b95b42d4ef4fc58d295dc1725145d5095642a4a88a28e54942d4618988852ea30d45172848bb94f13f1896158b14568453c61aea8dadacb94e0bbaeaac81972fa5699d31240a1230a4fc65d775d56d51c32e62d0910916a5c8d516351507)
(br 175
(k 8 15 0x46cd39291d630c2dc9f85ecb720e53d632e42ee5b85c8f541c17216e71a269f8528c30a52da2e48f90e2dd1b2d45d49f85e5252ea1aa2a4929021aab98ef634cca7e08117a5358d0bb16d30a5ec710870ce54aea8daee2eab399a23604997b176bba36668eb39433ec2869c870b50b521c6fb1a6c467417acea522b5a55b420e35eccaea1072ee322d7aea9490d58c19f21cbb97b61404396ac68bb8b76953f5b42d437cb71990e558d775d51b0635cb18d5ac30a48986e38ba98567c20c3ee5d8ee0b532c875dc11e5a823c8695a624831772ec2e4eb2dc614614ac98b4d42e6644c6ac65dc644c29731dd7541d6f4241595d4c2b1a30a4881752e5891862c885212b382e46a922172c6a0e2364244258d1d61d66597b2dd51)
(k 9 15 0x5d4212ba99315160d4517517d2f21772a57510d15a2dc5d57b59d450a28a297d53d4711341c14f2f2c9997514c5aeaa8ad62ee1091093bc4245ca365b9675d431a62cbc9de109172c8aa283ac617552416e5ec2eebaa8e212b7ab28d844d752120b55d5594fc17b2dd5916d2f26645dc41da52da5ed47084ada18b4244296e988d285e484ada5ed752b5675145acc596f0bc9855d5470848a39d610a89aea658b791b0a2ace898b798b18b59d0964459d7b5445641775d45dc342db8bdaeebaad61774256f5651b0c681ea5a96e334cbaeaac94d4fc1854fc8485d50930a5dd4715a54b2e1d62ea89af6102040aeadc9ca262684ba8ad4256d59c11b2d47296eaca8a2ce5bc28a669095d416769ccd1672de84b1628e316849d62360f5244ba9092f4514a944d5111d9b17530a59cb68c497556439450ccd0568c496ebe97526a84814a2e5752d42f2bb99a08f2625b8ef04796e3bd75425af58c42458cef0cd0c4ab284ada9f83956728e43458c72858cad2b28488494f2c6b691a16a4387921ab39631ca2265dd470448a342461442a7e534b18b69ca9896e05dc5dad684a9e212b18bb97b316ac9de17730a8496d0b72eeb18358ef5653551428e6684794f1d638c6aab219a3c8c685926a5c8a38a399a2b4244669728986dc53cb18fe3163ad6f23c5d4b917b29e5d41143954f13e2ce62cb698d204ad172a2a12a89062b23d42dc3d5072ceb181be342bd972b185b56316346d132a45ec778b39590ef2ceb1aea16d5dd8d33446c58cbd99a728b3869cbba36ac85f4b69ea20e2f6b386f97b35e5baea34e5dd3558d09030ca9534212ac8a917716eb18ae0b758c66484ab24183365bab205dd292a56d534b3b1616f5f4ac85e56329a7793541c152d382a49a9992f2d390758c3bc30acca6aac8848e51521be30d7b59d7551573)))
(br 101
(k 9 16 0x16f16d514514212b687587f5d4a290e66838c2b84c4a6ada5ad1f1752861627191f02b4eb2e6ba95f1fd6704891a26c9fb2e4384fc14a2e54520c2b8a884e8b913e2958527eba8ea28a948a88b69754fc3944d54530e4fd3115128a7590ea39be2da5445654527e17547c4c4e31512125145b4a29594fd9713127ea389f852c8927e848b18a287f514b195f6ac5c8f214a2f51b175424cd079212306514baa365a82e53117512210967d4529446c3f94728a9f9cabb90e778898849512c64fca68de1515648494d52c2a2528668e5212bb88489aa8a988a8a9a0a35e4ac89aa1236b9a0a3424234a199a2b2424a69cad0819a4256d52c9fa920872d4252b999a1632ee52cb3424146bb94d50c146395774d42f6514a529a19a44d3f5457529c0c2a28514614244fca683a95126a8482e5751ab5340c2aea2cae694a8a4e8ba8baa8a1490b957d852ea515093ac4a44344a56d57c2dab7a92262524afa7a1634a5451452b22b2136a288d96f25284857d852922f4a55dc5bcc39473ac2922f5134fd752d452463446d6321231275abe069244515830b793f24483035e9f8fe5c8eb1af1d684aea5244247584fd091d648abe4394d0ac94928a989751473ac58ca4b0614a3ad5f29a3c9ca5b8af8b196e3bc21cb909d0b91aab181854949d2e5595442b2b7862563151564b92627282be545751894d4564c293ab78c481fc5bac6544b7aea5c8af86242dc3fabeb1aea94a1216728c59cb50ba9511c4544ad1252e4ac9ca1675441af1fd6316f2f258d5126a43b4e2a2a682e6b39632dd2951507)
(k 9 16 0x1fa5b94507eac613aa295f59c5d48495f09d1d459d290b5122544296c18b3a52a294ac28b3858ca8b0e5141dd4b60c24a5d4fd0b15bca28b7ace438b1a522ceaf9d616a59c3f4b387e9452c659c8769c61ca5a52988a889d23e2ea5458728a1fa306a2acea698628a23cba8339662622ee28a5b53144c316b782d4ba9fac38b682f4a516a7e95120c27eb68949fa1fa4fa968d97d30a524a897529a4a828c8d3d429a4794a16d1fab18518a69faa2ae61495b494828d45094aee535252a4a88bc8534a9514949493f54b30ca705391a5444d9751792ce26c54a9a16728e5989b4a44fca68b699f262948a694f29ca393e15f29a5b51b15f2ea535290948ee57d671292ea614b9a8e618eb146634d89095b42364dabe5147e828a54a7e26cb90baa3e1368d96a1873acaf94d30c8737c5345349493e23607b46cb117243853cb59752ee4382eebab0e4f85acb19062ea10eb1b0e30618d4b29ce30a693127e17546c2be49a7ebb8ee2ee106a796329cbb0a684396329aa5a8a296949867799a13a2d40a52d52951c2d422452a262e51b0c3ada5d42ccb5029aa2a52564a489494d2249d0b1aee5a96e0b22b2a89352be04aac6949fa28a3f49a95f2d50730c16a528a309f97228a5449f9462d4b703b99a514a882ea3ca8a58c57ca55dc5d4b19515348398677826d830b71369484d95104d93e30cb38b757c2d4588b70b528a5449b21c5d5296143f45d4b185b972525830b72ceaf8a29632ce949660baabe59cb1a525254d0b51721471724394614a44c4f96617244c60ca68b19674a5452dd3f37cd5)))
(br 103
(br 165
(k 9 13 0x2be67cba82a5652da6f898a222be5d41aa6149fada5982e56d4c509015aa294f2a5650c33062cc448b92358b1c93125e5755b453d5f46c2e4ba8cd2525bcbe96616f172b6a62848598598cb5b42cd751971debe87799a8d85f5a72de5d4354d515a5bd7d19a848e30b68ef6dc2da59aea3aa2f22cd6d57d1b1dd7716f2e650c54ada4d4a18b68df16d4fc3762c5b49a94358c4d4a1a9e1721728892904fd8b5b460cef46d770b902e440aee5982f8ad62ca7a120c1ada5958b46d9729c3340f22946b166ba852857d99049b6a1ec62c75b36ba8f28f81fd6d0b194f2b2ba96d57c77a36638bb9610bba124182f6a2ab22f62f22cd77594514146568b90c32cd095b45dc836dc32267432eb997b051a12625835b447d8535e618549d60a918659aeebaa8e16d2ea58cb926216d16662d6f0b695a2cc2cd353545b4cb821d6d47c1976256d4c4c5972848126b68b30d3adab0b161315b466d8b5bcbb96351507)
(br 175
(k 8 12 0xcc8e3252332434c76bc2f2b297521abb835e5c889ada3d57541c166635772da394172bb84396d2b25dc529c6354b744d754fc2ee6188f8b70428715dc5e9855b4cd0c6859aee438b18bca9e564c718d0b331cbb9795b431d1f0cd2dd7546c23c58d071750949a723d636bc2ceb6a7e16d21a5dd6f05bb0a16721c2b4478832dd6d4fc30669cc6adab1bce11f5d42ee8698b5bc1075d48f316435630b94fd9918b13f1ea59c8f16f32c2c6479672e565424172ac9090c71ea1ea8483d4b7084b32212ceace38d7719d2f218e41d8b58d651591723ac84a6a29e2c61676bcbba9e5c8948e33d459c2eed5ac231d672b432247ac62ca16722440b327aa1232e2c2bbab2ba8424cf9755dc32e5b88490d21c212d2ace9f8ba98b1091cacf862d2958d075b539)
(br 185
(k 8 13 0x594c28cc8c3394584b1b1a17b16d2f659ac20c331cb38b758d090bda12326ac86196558d39030c418fe15a4f98e0d3aca58d6d1634d47790e0252318c7244831525696e30a4d4614911852a44d4bd9972cecc93106fb2e2da65d832de32e5bdcb594a75140cf8c35ed614244249f8c35b45ec5e4bd93528e599a7316b6ac216e11f2e4ad11f16e7aacaa28bc86392a23631ca711f1851663d5091a746c8914326a5cab204a8f6d78a70d798ee384a8a519329da710959d631a728e65c106d3af20951525bace89aea2ca59cc5834ee098b5bd6d33a8498d0b6a12b28b68d396f72c5b477986baac6212094b4eb6ac69c81525bace0e559469cc9931316b1ada3bc644bc9990ad1935b5654d54541c152599311131ea0d55b5094fd49)
(br 65
(k 8 14 0x16716d316316b2ac214e6242cd47564189262c596e0c6a622cd490a75653575c167316de889262b68319311315dcb766c16e5e45c8a197b4a57505697b2dc41c092478ad31c5d4c6ac2778bba6a8485398d0ad1654c4bd9892dc2ea8390d50c0a762d094d5d758c1095dd652c60e311e89aea3bc44c1d6b79670c690e62d6b4256d4fc1962b4791122e41ea2c6584ad4241222e5653725848110e1025859b42494ada468729591652c210e7282eeb395ac2a120e210a58cb2a6230a435470a7122594b195a3c89882b5670bbb629888b61410eb097b2da5650d224b70be99130a564b682dd6108f2b49113122458cb0902849793bc21c21c891135642c63182b5752c62a88b2e430aac96d16d595094d5451612da0bba12b0818e2dd9332ec588699b1c6bbab2b585b8c59895643aec597b0b68b92b57751427eb69d6b38294b726a16e212778c59794d5af58c2ea5f4b3884adac99770438c74d5af53d39)
(k 9 14 0x58431659d090a926aa7a7226a2a419ab5ac229e1750b762d095acbdaca20e15a2ee5bb2e2eabdacea282a48f0a92b42e459cb307a98b23cb75ec23c5ac4395208f1726397705f4f523c448b941c933bc31c5ba6ab182121771e42ea8f952cb889af637230aba8e519316f5d5095b54559c44c5d4cd17527216662cb3ade4fd090dc884ade5acbbada2eebda8ab08b791b1672de5ec8d0c594e32c16f27e53b164896e2ea4e49f9deac82ea9f88398b30a17514684856952cb82ea28d093ac89af630a394087704518be598ba95adb875ade84adaa2ace2da4fc0bcad64fca946d4516d3ac5ec69428eb69672f654a8a8989359d75316d2828c5b8be388b698921c15262da50cd05f27e518e216f5b4c490e538c597727e778409961392a45f437ab79853356d2cd095842dc8d82cc369468494914527e1de84b160db96f28e4796e316779435d41395b4b312a2de5149fb164887189517b3bc5bd4913f28ac58478c7044ca751c4a9772dc5dcc59de50d751e55911d9b)))))
(br 94
(k 8 12 0x35eb19674c4089136b1844a629ea1202254f2b24e4a546ce331c58c29654ada1d25e5650b69523a4449852b22b26393116e2cc9f9d215251acac680438c71851b2255911f27e23c2dc638a75e4a9016e30ac24f489089205295d4112ba84094630a204988b34f5093343a431c5ba121612364389ea62a193926a5384398e17727e43826c8731c2245296e41bc60528b19093ac8731c9f82740de6396f2957727e3acb757c1de9f87a853a520a714abba12408bb82dc47cef29447c9b18462423d594449e912ba82c694aea16e31c618f54e42245880ba86a4385f62406a43afa3f8ef2050941ccb)
(br 148
(k 8 12 0xa483a8b72ceba8b3a8ac2810eb1b16524a5a626f9070749862c659cb089f9495b4a711b26d4b2be3bb0e51c2da9893f2c25396737c2a4b733422652811257d772dc598665631852daa2a0e6184d8899456149f85c9666f9aa27e143296bb93f5d42da57c21d3f65c5b4a2a8e27eb39be1312eeb785cd774fc2e6528295670b3b0a2c9124fd7505b4a52eabb8eb1a360cd5aee3acb1a7eaf9492dc58c272468272cd9732c6438feb682725bcb1ada30a2e4664815d48757c2e6b195f1091972dea2b0a524b741ccb0baaee2eaaf86143acbbadaaf9615bc5b42ee4257516e38cb3aee3ac38cb39072e56d57d3915f52c2ee2eeb6acea2861cd79732cc5d5770c496d20c36a621662fa5d5771d64c5091312be8684c57d28a3122f25b88132c13d5d5993550758cc7)
(br 175
(k 8 14 0x2366f85647aaea638c58849652de0a953c2cd6d04496eac9095d51b16d21223e38cef0cb1be43853cacaea63a9652866866846ccd30c7184256f2ea212564668f22c6899965b80ee848cd1c659c7931c17630c58c8d90e778718868da91b61c30a5e51b186b79965b88499626cb711b38c5c8cd17559cc72940e32940a9444cd3f4b398e59aee1be0625095bccb0cb30c7196e0911722c6669675946d45659d2ceba98523e0ea26cb385688f2dd0931ceb0cf97732c4380a923d1b3bc2eacb860cd1b0e65d6d0868718ee22639b0666d772c66582ea71a262e62b4b1a126a96e16e2e421c20cb7166668439966fa7e0b2861ade58d0931c0c35b51f166226425610b196e6381fc5996f084ada8f90e5c99622630c59c10e23d6f2ce6181dd6f31d0935507)
(br 193
(k 9 18 0x1dcef02a91e08f58c839492eac396733611b3f49aa96638b1886a8a28a3d5391633a4255092922de1163945198b514212759775859b0b69791cab19612ea0d54fd490399965846aa0ec3831d4529227eba84244247332d075ccb706faea33652c588839492dcc705ccb75d427e58cb741ccb1ec1c6524a51ea3ac8485d483a6a3bc41c424ef2942263d484aea524b732c1852945993f5140895d4a496e41d130b7424d51bc16e16e31d0958c2dc779675142c228ab396ee185f4b687296eb182dd775d4a48b78b688f1fab1a0ec386b4b72721972cec5a8ab98b68146399de3b83f44db165245898ea598616e2963acdf20e0df1dc538b096e2c22dd9b0c318b2dd673342c65b83b9660b937c77a7e07eade61a0e6a83b8778de1361dc294bb9de29c5baea0a529c5b877a12a485bc58cd52c25ba0e658a782dd7562cce8e08b95e5632c20fd58ca2ace1264484e4598891524256314559c6f6bc3165b5452c2cd85f4b6ac658453d750848fd58d07292c382a4a505cada58c791faa58b394b292296838c29455d57331c750296b6a625d49f9de09b2ea5256d0548b928c4fa8a6f86f8bb0a527e27e6faea1bea48ee14a424254549092c26689898730c59cb083adb71be4fd6362c58c425615d44c444cc5a7ea496e2f252484823d492ce52cb1a7e29229252ce34c45d4a4889a7e16f5253132ca718c0f23bd3116637c83826d1f2ce16d47ceb0849632cc524b18fd173515313a4c70c3ac652c5c8c597516d172a5a3e0b2a622965bd8527ec597546c31c58ca593f3bd0933426c9f85bd0730c0ee3c8449092943f4b331c514a7844aee4fc839de6a8a29632964242362753f05ba7e3ac8f2ee1d62e51f166ba8b685b53116647d4b0b71de9fa922964e41730ee5b8a5a6a84ade1612c64d8ef67c2c65b8ef4fd0732c87)
(br 211
(k 9 14 0x3c8bb31c26cdf0a296332d070989be2ea1734250729227e3bc5bccba12b9a0e4588494359ccb0424b9ada30d071de37cd514527e46c62cbaae62622cc758779614fd87334470b198e1075bcb199609f8bca8a658618bc9966aa0e45863837c9b16641cd51452865bcba82c63fa128394932d7d05998e16641cc30cda8a58ca193f32d671bc2ce1469f9be16764c2ec7e9662ca514b38fd4c47598e2de58cb397528a1095bc26ca18ef58c14a58c839dea2afa6587e87eac60ef1e51f0c28a95b47e8a79632624fcef46c1315b4c7098ac64fcef424cd20c31c5bcc397332c2923d8b31754fc6242de65c8fa12b6a0e458c307e8c337c41cd5042507292b694332d7d1652ea16d4c51b16d42414a212525311d62e56d2868f99aa58478a585993111c5d4b09671dc1fa26d312ea439be41c30c5f4b096d30a16d46cb1a8a1722ccb3aea6f8a296327e7782ea5b53f02e423ab252d1b614df0a5a367194e66837ca18fd2cc13e6fa7e1452c661a0e6a8848262b793f4254928a14a5dc9faea0a508d10ea29061d64fd7537c53cbb8b1a622ee58d3f3bc1862e5750b791f21cb09632ce84852d6d2c65f4b385b4b19676e4b92f2a2a0e65821ab1886a8a185564b39633aa13630d494248f03a442a8a2ce58cb6a129881debe96d1525e56341c26cb688fa6a50ceb1e42da30a5b5892724d94315213938c478779963794a066aea5f56304c48321c52ace5b4fd31c75)
(k 8 16 0x2623c8a91de2cc21aa591b0b91d2a28eb37c0f28f9311091851e47e8a28ac96b2ca59d092cc0c6aca6156f424a2a627498e0b3172ba9850a31672b2584cc9755151f0b78b68b361ca5b6e30e4fc4c49f977336238c296d2245ca624fc59a961852daa2ae6c581fa448b91d298832ec59be2ed3f1664186f8bb2ee2cd7546c31c0419dec39735944fd6d059aeebaa3616e2da614c75bd093341de5b8498ef2d626c7e98e1431fa638b92cc1466fa7e0b7ae661a0e6a85c8388ad424614e9038a12758b30ef4fc58c4fd7728616327eb68335772c64fcef028ac298e4fc892dc8378c0fe4483f850c7922644aee11e20426cc73ac0e523cb71473bd3f5d41b15b4b5b0e5dc23ec3977212a58bb9132129fa922c659c424b68b69352e56f1130b7136849aa272b08b697927223e5c85b4b302e56d5bd1f7ac4c45bd1f2dc66c194b759d4541ccb)))))))))))
(vacT 160)))))))
(vacT 118)))))
(vacT 151))))))),
(brp 145
(brp 123
(brp 102
(vacF 102)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 152
(vacF 152)
(brp 132
(vacF 132)
(brp 157
(up
(br 92
(br 138
(k 9 17 0x26c02f5255bd693e4b291e2fc1255f4bd192ae94708f08f14e5e4648c4ad2b793f54417e17ecface02f5252d6478a75ecb486496ab78574b696a9fab20b7162629ca061c09d23d6f5ad3d3e4b282ca479322c57d34c649d22ae4949c82dcbd8c5a4a5e56f27e55d590b59255949c8bc8578b75ad590b5916345511390c496b5e46884896b1467daa256b5a08d18a11ac496555c0c516eab96b22c2d69f96f2d255cfb16b2ae5aab231e5bc4e46556955c64cd3b866245aade5a4bd862aaeaca4a16f64c6896b07c98aabaa2b683cd8f05d8cf3155715705baae90aca0bb26c5b82c4cf31539015e79ace18aabb3e0679e692832ec9af2624694b49994948b0c4b9a314fb5bd59062aae68c2f23ec9f2de2bc9b0af057adebc96b3cd515f45ec2fcbc96d192b797727e06d23c468b527ec485a8485512f6b7977067af6625675ac1629b82ced9afa5b5790b70b19372d4b491a3621365a859c47b624689bad236b122d25ec5f4b4aceaca4a167322ac8acada6242da478bd96d2fc9b0be906624b704f97633cc555d5d15d2da58cac8aca4a15d1a2b796716915d59dbb1510b491a26d5d15e9b81e646ad21a6ad8b7aa2c7b121a62dc18b484c7aa2578c4aceb5a7a6a8be96d05e44cade4793f16e0ae8bd5bca32bcf316f3a419ebeaae2ae16f5f4624f3189023cbb16e6aafaabaf205bccf9a62bc9d192c48bc8c955d5d16d0d55756b56433c578b72ce0b591e6982d2b5b1e579e608f61c0d6ab269adeb59d29e82aec49595b417633cbcaae5dd7d4e4e1)
(br 146
(k 9 15 0xd54e5a50d317a315ad0d517a0bd39c356d29693558b0b79a15a4c55b418f2de5ed3d2dab4836469b4a5b53902dcd916734cbd0d896e33e9c84fc5f93616a698b75a44f4d93542dc5b4cb8d33c42f4d933d63504282624e533e1aa34cb505f9aa594679b218f2debe831e6aafa1411526997ad2833c698f363c3cc58ade31e5bc7485b8b79e6b3a7ac4818a578cf63c63d6707296e08f34c6a8d13cd6f5b5690d28d36b4c486c5973365a4d299e69d672ee63d6d4e55b13d05f8cf2f5a505bb4a728b7b020699e65b45e8b76943161933556d0678d52d45e9e6d2ade0c996a16abe8bd34c62a6eb481b2d2b0267cbe96d4e55905a461559694d91852c29c8e50cf05a869a72585af0cf08f34d9f39c18ab486957918f19ecba726aafa04197918ab482844d8b173462a726a8418bb27e1f65f9ce09f11a6a8136136b48e5734d52fc1822d4d533c2346a862a7e326679ce358699bb2ce0834e4d50d53947895ab6aae02d48d274bf05bc9d5ec27e588da1672d2468992d4d31b20c1314314b516113f16e14e2fc57ace13616eb395723cd14a40d32642bc5f91a2dd670bc9a611a264bf55d5908f0b39372bcc51a6589ce1823641326996a1792d42fab39632deac85bcb39573c4b1314cf09d0850bd9362b25f43f98a11e1fcd3274e71ca2b216b27c2dce72ded29b25e834a949895a4578678ab2c65a827c5f8af4a4ac82fc57a5262c5dc79ace5aaf631615967cb7af22ee304ab8bc9632d434a5e56f5656d18b0fb06d142bc96a1f65e4509ca3658926c34a518af05e56f1792fc9f94672811eb78cf27e2d9822b20398ba50b126c96e15e0af366be8b3ab217d67cb4b1236867cbdafa5a42f2d2811ab7936d4ab260827cb7364c50b089b04cac226c6d30415626c6d03691e1dc990b0979079ace9b91e0fa1b4458bec596a11625c4d8bf364d33555d)
(br 158
(k 8 15 0x2d2484365952ca0b293236442b4aae85c58b5456f15d51c165644c2aba2a2c5862d5d59d6b0a0b4a595613cc33c1f4d941c16f17eb289f0c2ad214a61551504d93a43a426459d6b1630ef5750733c08f58459d5d2c6678e938434cad80a75bc5f88f504c59a615e70ad22ce316312b3af60bf3449b16716f19e21cacb16264d305acb79a6478af3855d3ccb50e93945a4b196d2de2825842c2b79872f6908bd9872d639e6242bcf32c2b7aba0990fab18644c4ade5f5611870654c3a4257adeb5aa2d78504cc9ca1850ef3954118718741c2fc832d5690c396a5ad21072afa2c65ecb7a822deb5aa27484dd5d2b25842d2c795d5ac16116e688428e55ad510624bf4dc32abda42aeadec5862cc3aba31eb482d4f306ecd31462fc579e6aeb1218930a62cc38af242aead63125ecc598f02bcb55a4e11632d231262d5d2dd6159cd5)
(br 114
(k 7 10 0xbd2fa077b1659cd502fcd51c2bcaaeae85dcb3afa15e5456d0559de2fc57aba1af58ca88a896916959d6d03558528438567575070558bd9692a25f97a74a8225262c18b5aca097ad685f9771debe85dc9f9462ce5642dd3f2eeb482ec5ba7e2fd575b40a3384bb36666cc5ace5a47d14262c5f2dc2ce2dd69146578364b705acab5a46c86c96ebb9de17915a6a82dc8b2f4bf57539)
(k 9 14 0x2358907d0778fad2af631666ccf8f35a41f64683e96d1f6d283ead2368694b728c62c6d4c29691e6b38d49891895a56d1572fcb78af5e42bc5f96162c2c255cbf1932bd6d0479576ccb28af392c49360479265d83a8932bc558564c491e2345084787724ccf3845840da1dc572fc28424d8b17c156b397906d734584990468b216726e799611b58b23cd32d41916bca30b5883ada1612d6678b09852bce109934d670c291a08d614e11852c277862507175af2d42ce4b8ab1362ee4fcb78b77342ceb0906142185284b38f22ceb5a0e6ca820c59b2d88d1ad267c28c62d6969409b2fc518d29692dd8b19f2d2364c560c30a584d958c3144fc20c5b8c5142578bf28c62c315a5064cef1f5795a42f227c778fa2fcd95dc23c2f2579c219f15e708b728c6943cd870799773859f5a462c629b2b380beb3e4797634c5b8c29914fc5f4cf16c314b383048f2ce4c86555b2da59cac97d3223e8fb69411ed28c4a5234ab2864cc39776bc6cd9f5f57955d3916f0b797e4d867aa22ee69834a64cef62cad8615af0b718716ec29917040bf694caaa23bd8b5bc644d485ecd299e2fcd316e35262aceb5873cc39a61835645898a0996941935ad8b050a525f57930a77aee9c83e96711e0b396ac29910bc9852fc9b16ebd82644799e26c2ce28426c8f264bf34c30aac8b72ca2f2564ca93e33cc555c62c64cc296e2ee2d6679a62f262cef020c2f96e34c7d30a1de34d8b0d359c62b2a17b59c34a5b8bb82656733cd31c9545af0d3a6e6a4bc98b3bd7d58521)))))
(br 112
(br 138
(k 9 15 0x634cfa72ac9472ba1394fc59d5d19f0c8b12ae85b8d34fcbda9a047ad659c53a9a1672d2a685348f14eaca7255b161392bc167162628a753474956187099314f31d2062b12a689c96218a79ace19f2ba628314c7b1231e5899eab91ebe8344bc8a705a9a67491e2bd370bc9572b61672d26887e17b5341e54d3445aace2f25a4beaae2b9761322f45acbc9592d4d30b3820d6911a2d44caae5db1e2dc15d1794e56722c0915f42c56916920c3ca9a688ac8bb850aceae96b2d4af0332bd95d5656b051aba0a31e45f46356920cd15342c45a8146a697d20cd10bb1462d48f14208f28cc555c2d2624c8aba2da574beaaea399e2da2da575510634b6aaebc8375890b7634b6ad639a6455d56459c68862d912dab59795353f35414227a4796e0a3544bc95933c31251c8f022cd54f4b73a415d2d4a894e13d28e2f2ac96a29c8f0624bc8bcab25a9aa0b55745acae8a75445ad593142344e992578478ac84e969574c509d324b73cc1466285656b0d518d56579179574b755d6f)
(br 154
(k 8 14 0x2ee778679b2b08e929a05b9aa5786a85d8b514d2bd9f1de9b8395070325611aa5a8d92dc07d87d96a5bb5eb0828cb0992355072bd7719e0cf2d4314d90d2b16322ac8cd8ad4a44c9992d46cac26a82d48f14e11e3145e8c92bc3646496e79adeae82bc678c963c5ecc7a6e0ad17abc8568648d9575610bd0bc98a324af16e7985b867b4a63d9117916e518cc9790cf16e51b6231e5e57b0b7364d50bc9767cad6b7aa202f2cf98d146ae95e2b61b2ae9debba720574c52ec574d301326a8c22d4bb63c8f05399d11e4c8c508f0479aa5d8644a11593144796eaeade15d23c11e569ce2b22fa23c838c89323156b0832fa544498b51b27d8b6991574d533d57)
(br 158
(k 8 14 0x8385b82dd612d416e679aa6c8b5867a0e7282de5b8b79611aa5e9b22ce282b7857862c8f16e2bd6f3cc2ce62cb099e83867c8f04789b2345bade74859c4d859cf32d65095e3129b96367cb7857b1e47841d8f2de59c3456133c2c22348f16e33c579de6a96a05acd531667a0e0d14dc59c4d9aaa69cab4835462c62caf5accf0bd0d12bd370798d92944a8ea85e9b26a8e55bd510364bd2542d2b7862459cc5b5ab7b4a51c2ce4dcd30468e68ae478a716eb78af3cc12959ccf41cb51ca2f65a45181ac5095e3bc16eb78b62de2bca32745ac778cf3642c2cd96b0d3af661cb5a8216f31ab485ed614a4a4b5a16f5ad593120624acace5bcaf3cc1af30e57ace35e624d398b5bd6b614b53555d)
(br 166
(k 8 14 0x374af1a6b380ef11e628b15ad3f0cf169169694c398a375672ac33c4e835e5781b5574bcb3e47ad215667ace0cf23d5731418a34458ace55cc79cabe85d8b708f31a6c4ae85baf2c185a58d1a50e3b4ac6b0a5b4bcad606297628c7716e1ba15d5a4c513218d5a4519a25785798b33e2356b2bad297d15d1a2b491e05746d6357d0cfabab4860dcf0fb04ab4ab5b1a468634b595d28cdd33d670634bc9763b8b705d9322dc2643d8b71466291e2b65b4062b364696b59d8d2f235e63c574c55f4cf55cd506495127e6349cb0a3940a895e67b1e2dc2babda6e2ba2722726895e0ae946122688d292a9c8e51b267ace0c8ac65a45256d60c1d2c1833cfb6343bcb48d95e56b19f1892d2c18d959d3f35541)
(k 9 16 0x508544d52ce83814159ca118f2d261cbb98a558bb83ec68a7e51957355390f301465f56733c27e67961214ab05f4cf98a2ecaf275390c599e14628467d692bc18d62cb4ad65e411a3e8dd14219ec5b069f8778579a2bb8d29631a562c306d2ada18b0cf315a52d2b39575641762bc5093a69411a5d89d2f2c28b707722cbb16ed2a7e3bda72d20a32d216e6ca7e34ab3b16c48bb855cbb1a52bd9f0c6b3e19f5e55733c6acef5f44fc19e2dc57ad65197b31a5dcc18b59776153f15e61cb3a7202b9762f48f16e047976c68b709b16e51a7e1460da479671425793a19f1773bc67b3a08f19e30a33ca126457aee5088f7249f8dab3233d496bc1895bca30992b2678ce8a15a5672d433c19e5bca12ce5b9b2a082ec5b8ad142b59830af0af26c568ef142bb82bc6d0af28d6705699e2f2478a155c1365b826c508b21acaf04d8ab1423b82ecc593624c518a498b2dc5f4fc62c62c57176316524b70bb1672ae5acd367c142e698b0572ec20c5ad8b15a5bade30e2de2356d1422b4af23c28c5b43e926146468498b3b0a508388a12b4cf2d42dc2ae59cbb16b2ce6985a82b97616a5ecab96eb791e05096a69859c7705723cbb0a32dd3f00623891e1465096a1846895e17b2dc579de4ea526a82bd490cf62c2dc2f22ce5f4ad20ccf55c33cb38af0af2da1de33d852842dc5796719e83a820d52ec28462c5f2dc18b2ad6b02d2d098a3f82d2c59b25baee77835569146578558b717628c28c5f4ad0b13545a45f4c59420fe28c6c95a55ace0ad4a55733d393955d)))))
(br 72
(br 106
(br 166
(br 159
(k 8 12 0x34e584b49762d22d2c187dac65f860cc68fa2cea09250b488d3442c6c18c685f316b3a4a30659d41624b70ac8c5ad2c198559cc298b2c65a46e84588f1692ecf16245a431a615392c25a56b161495a53142d2c69410b39c16356b13931a31a4e5c15e4d30645575e4c59690d3b2234a33a6451562d6b2c2a88bc98b3222b4162162bc95a4548b0ad1672f262d89026d911e5152d26885e4a897e18a2922b48d33cfb0f10e55e4d28c1ad292859c970fb2f259d895056d)
(k 9 15 0x614c52d2ab9670c52d226c5acb497b2cec88ae2acbb15718215ab48b5a426985a49c9411325e826535034b2a2d23c5792d66294116b08b34c3895614169c2da4d8b226a26d9115cbb63c5b82f6a8a6e51c26d792d6484468c4b225d8b592505acb11dc2f48f264d316eab85ecb58bc8b597d30a62aae5d8bc8ab97b30e62d6924269b3e0bd1824796b01364caae9b82da5e5c32c2a8a0e5db1e4f82d2c6aa258c2d63445adc3316a896363c3744e4c6811ad2a725ed6b1153440f331adf98f5a4b1a4a6289c96eb3809b67d7b5a439c56d8f54537061d512f62dcd12f2a395e1b212526c62ad20995aca08d1544344345212f25045b4f36347998a34dc308b1f6c785e4c51a6cf8b75a4314698b7069b7e63c2347db9ec68bcb3e9c8df8b71f6b1ace151264928b682ce2bb7e39c5bb12688b48b6967624c29f609b16ec8862b7206c93e3cd8f33eb4af22f627c314b709f67c34418a26d791a2458499f6c7afa17b1895b4d124a16d34426c5b9b35e48b02b88b08b2dcc517931a544995ac63426c5baf27db4eab8b38628c7af6b48bdaa20c513668818ad9af25ed2555d372fc2f6b48a0aa2242504bc84790716e3ed630d287d9796258d1a530acfa720b70c6b822f4c5494a08454c698a2c25b9a20629b722c4996e7dad2b3828cc50bf0ad23c7d83447d88f625af33ebe82b44797618a2dca3051af634cbc9320f15e52505b946688fb0c497d2f2614c516e1352fc132a8859c994e4dd1392d2454c523417e3ec6891a34c5bb2245b86ab8b49511692a27d97951ccf))
(br 154
(k 8 13 0xb58b596e2fd7918d31219e2dd6b5656f034ab78cf5e5250d95842fc6bc3ecbf056b9a7798d5dd490928fb694c681b2d2a4a63435a675795ad6f565630cf97d1322fd6b09f15e17e2bd250d3b1a4cab69c8694c88bd2fab7863d8d2fa61c991af0e531a31a4c8468fac78bcb166245659d23437a57b2231658463dbd2f2d88bc9b20dd33aac9322fa5e4ac8645591f2de8fab7ad63ed510bb01e267ada615592c25a86442b5395b465d7d0cc98ab08b6ab29289c83e8d4932a886ed652b2c2807d6f4beaa2d78de8c6ba231a2b5a531e275c10f122a5459d6442723c48f0e51e2ce85f8ad18f624c55b56b0b68614b6ab2c697d2c2544bf0c6866483126cbada584cf3ed57)
(br 138
(k 9 13 0x4f8a499e2925f84e4a495a159272524cf284284c594902c98b564a49f65fada04793e5d864cd3ab255cbf0a3ade2ae3ec68855d6f1ac4fc972fd6d0494b51a25784fd5702b96a4797627e5dc5bd5b1a71f613e69c8f0b51f69fab21791f69c87dab2ab97ec49361a55a42deb4aae17d17a2b5574845a45f5474f41062b5574e45dc2f2b2a7ea4862c20d572fc5ac39aab8b169ce7a4a5ac8128e2da635895bc22c5acb54fd592dc5f47058919555c5a42b45e96d2d22d2c48c28cf9895e57d55d390579ba2342eeb496306789f16e9f8af5ad955245bcb68b7b1217a2da6345bd7d31245aae27e2bcb78b719e23d6b0b71572da2ce5bc5b4c2aae58c8d17a5f85b82f48b55cb599e7d82ed9f17e33c2042fa36b5a19e2bc5b97ab785e96d55d25564c50af0af1ac5b86e9020af234c88b72b45f4ce96d0ce96d55da30cf3cc2ec1424699e2dd6b22c17a578bb06282fd6f26d7d5e43142ca5f4bd3756b2640bcade5f48319d2642daca97d3155706795a28c2dce715e3756b34417915718a4dade5b8b584caae6785b5571795bcb18b796326cbf3ed51)
(k 9 16 0x778cf17e59c31a9f9515ac19d5ad5919d0bf26c20cb755c2f25b56b2cea095106b05ac5ad57316678568c54fc5b2c69c9bab28b09871072d61de5b5613c45bcb58b29592fa77883936728b385b8c79de83b1a2ca19e67c77b765bc2fa37ec4936161312a09a62de77a6e20e584b5ac6189282778688fb282ea834c7796b2d47d9416158f5a42cabd95b0bd9895bd9517b0b7b2a5ed61344069b124789f2d58705baceb5a420235955ac58cb5a82c78be8b4af60af3bc5fac69b8798578b72421a22ddc9163242f08b585b9f631e2dcd16f595068ac2ea8e55bd514f416e2da16ed297e16e314af56c7780d295ac4af259431ac7adaad8cfab2b385bcbf17a2dc5bd792ce2d65f45bcc794133e31e34c5b8c68c696eb7b2ad28b7ada1670af13e9bb3e18ad58b113677dbd63c37ac78b70ad31a675a55bd8956cb2816d2fac98b71e6b7b4a32611ac487059d2fa77a6eacad21362d217716e5bd95585a532e31e5bd6d08f15e2fc5b8c799ec48c685bc8f1a711e41cbf26c5bc364478af6bcb70bf142698478bf15e2ac26c57b1e2dc3942f4d95bc2d62f4bf1562725baee77a8211e2bcb78b71692c41a55bcd95855958c5e43c59d05baf2c68d38b716973478ada1a50d2a72364615696f4ad062cef18a9c834acd977163655bd5a4bd0c493a1de6246295a2d2cab1a17e1772ac69cbb97e778c69ad0bd654c4b1632a624c55b5614fc5642ec394564b29b25f9361692046c89497d0812d24689c8caad2569065b81e56118d5a405f97abca725857d1392d2b28bcab2628c697d30a05e97d26c6558d5a59f1912d2634d917d0956541b5652b4d31790b14e41a29497d17eb48948f97245f47296f2d2ac8564e59a72ec31a469611691ca4d97e129322c784a49c959235b333c6b0a312933c3ec6297e17d25258ace2723c5912b56d55d25))))
(br 103
(k 8 13 0xad19506e8ad5453516b454f30b49a22824d4ac96e4189a88d28ce50bd365250a69ba16a2b43497a2b45ab2a5953d0d92ae2d53503bcbd18a9c82dd4136525584169565250595512f42dc929a27982f53d0c116931439c698ef2f52516f16a55d355843cc5ac79ad270cf34e5250b496a9e815273a9a8aace05a9e63053d22aa380b11329298a26a69982abafa4785bd3515949416729a2b4a5494d909f94631614d1a6b594159d390b5aa28396f3741ac5f8504b5ace27ec5a9a10a2645bd5918b535251410a08b16656941ce52ac0469465059508388f5ac2ae9c907146ca98a0dd59ce5534654504e54f417a3145888f13211a5a8fb55c27d6f4d455c5bc5f418a468b15b5574d40b13bc6988d58d410c49520a9624ab8478a30a3625693154d494f10bcaae059d693ccb51ca9e82d5574d4394b68b48c10499de5eac227258c3bd6f56430423cbd1ca09f11a5a8b13c55749529)
(br 94
(k 9 14 0x5195714d2a25a56b2fc17d564b4a4a2b22649d2dc1671793c539534534534ac8cfa72bea2a0a8afabc95916b4e53502cebeab28a815e3d8f311e9bad25842aebea72929ce058525058569494fb1ecab04d9561de4f49a8c5584092af24d9563156f2dc4f49c869559644a09650815a5255bc26a59c2b2d2965315254dc2d22d20b759da550462a4a4f49aac25f9b20f14e43045ac47a9a0b7ad2a096b3cd3d01a49909911e4f96f61c13e39d51272bc87788f0ac9793cc5b8c15bd6b4d42f2a085656f2c2ab83bcab96a322584c59b2c087985f92e3142fc559b22fa4a4ad1613bd6904d8bf13a23c990abafa274c54e52534c0579e25f5954e42a2ac8f90f329a585654f40d6468acafa364316ac96a25218b18a3988111ede8398810d323c6d08f16f674c596ab485652914158423c5f8ef5f53949454417d23d512bc5ba2a6882fcf30504bf1ac2fcd913505197e6c9022bd610698b09572424544927c1aca087994d59c6297e0f628c8395e9b8379410ad17c5784f81ac9f28c569767885049fa9a2829c9072acdd)
(k 9 16 0x1513a4dd0ab8e50ad13527525364564b2863d6b5444d426a5456b3a56f18b2ce3a537374bf01822acd92752505453527a749ba6982dab0a4a1252d462ade16f2ceb28c5011ab396a315690be93a11a3156d4e5252fc2822c45bc810aca2a5340f9605572729a94127418a344a0aa29b97e6e82b49289d5bc2c292a7e6c829c4f91a2c46542fd8518a594dd0bf16b2d2504b54f404695a14e61cdd5bd51062b0e13231478ad6aba6a31263cb38468c515ab7939062862ad659d614fd2534cf309cace5441f62d5351254a4a6aae24a2f6ab8bd95759d3709c92534405288d535673c4c50bdace1574952914d031567624c28568c9a9abcaae9b97edf8929150aba4a3822357d55cc596126ea681ad574d4c516b3743040f6a68e505448f534b5a2a494d116524a2a29a83c56726ea698a5784d5632b65944d492ac20c4af658cb0a9ab39511250dd4d43145accdb9629a4d44689a9f6395895f494aae5fb5e0d28f14e4c51ca15906997b4dd4d5a42f2ac8b4a9a0be98a4d85a8ad23cd355d2501573a46093924a62ab253429a6291ebe82ae5a4c55353745458c1d24e5495dc1765ac608b527c5dcb597eaba6acf816e62a9a2d692829a628ad13a92ac218a1892d234c68a9a929e20d105696d34d57495294fce7))))
(br 82
(br 166
(br 155
(k 7 10 0x33e928a72ec304bf17933aa09ce3546ca4a494688a764d8f5ec5ecef06a8c99cebd8c799f0d9635673156905e4bf59c33e5d87392514e152314d12fd5702fcd15ec0d12fcd50bb15e7398ab4a2a14e06a8e52fc73a2abc8bd823c6297e8a9a21762fc3225e4bd1923557b50551)
(k 9 16 0x61d212722dd670c534a37464a7e0b759c1255a4bdace24a1ca375894fccf165324ab141066cc497e689e617b2bc272624bc97eab8c4a8e15e2ae5fb3e2ae2bc2a44db3e31a182ab83696b1672bd9f3148f39c2cebc8dd24a1caa08242454d1182b388a8c551cab91e67afa09f0cf1411b46cb1ea881a2909412d2bd862c0fa8aaf61b2b1851ad26796e18d5a408d6346d18d33e5182fcfb0c68da68ad29c8bd97927224a5e43edad1a2b4a2a3640a333c2d2c497e146c399534415e2dc2648f17ed2ad69098ab3808d1acbb16e02b8d65d8b70bb16ebc9161692ec5ba4a4f84d86289b2049c828c60aa2b584e49093a34e0e52d2bcafa6088f2ce4682c96e0ae4d8398610b497b0fc6d314a33445e4793145b8bc96d45459d892f28a98d27472863cc51362dcc13ec0c698ab498213220468a2a9297e115272b68d92d22d2bc88a859cd14e46c91a2d61515649c9691b2468b764424a264bb09291a2dc4c85ec6b08d23cc528c624c297916e45b861a25e47d8c888d182625af33ebe99eab816e33d151910b759d213442d28a9f65e5470b19690b5b6e5b8bc985544b68c2979315390634b758c694c8ace19354462af21a2b6a2a1252825acc296e314d90c78c79853156d0b68c8aa2c9af206c98d644bcaca5a428c17e5198ab6b0606c98d2d2778b76445a463cd7aa2bc84549c98ab6ad6092b1211ac2979314b6acee188a9391632cec696d0b70b697e2dd6b28c17924a3b9762dc4e426c18915ca3314fb2fd570bc88330a59cb7365a70689255a4b68694c516e5a4c6ace1592f25a4c50d954428c6c9692dc77ad6c5a7e6a84d4909aa1472acef04f89b2825e863c4955727c55c5ad694fcd52ec62434e3157955cb48d793e05a47f08f484c559caf39c11e9f9470c11aa2a42bd2534450415e689411ac4d47d1f66e84e4b497916727e45ad60bea725e46d1672aec69a23ec28c6256d1692c655ca9494c533cf1))
(br 146
(k 8 14 0x5e86c85485b4b53bcf133c0b76757b3125b42ec679e205badab4a7205096ec69b26a831a6785b85058d1b45a9aa3656316d0bc95a34e59d8d0c7b1ab69aa9c8354ceade18f3866a99f06288d33cf10688d567c6ca6e17e2ec1ab3c58f33c6c86896eb7b12b4ab61e61b2b184e4bf17b2d273831427262b3e578275392fcd51b22d20d92dd6333d67033d81364304678d95a42f216a16ab697d274d54556f56427e0f116a5a44dc8d26c2724698a4f85b4b39794a403c8dab6ab28a831e519592ee5f46d3045aadab48be863cbc99913a5f4c55b5392fc3642d4608c69b24185e4bea725a46c98a5b9aa0789373144e4ac9693549f06aada9f83149d0b498a9b8608b48c1272368ac9392745a4b5354bf39c304b792901b40c1332be9065198acb84e4634c1234106234a3116628ad5b411a2da60a722d46ca6a6a80a34e57d2e2628628b11521a2949715b411ab882c4c89422a56d4d4f133d57)
(k 9 15 0x3559d061cbb28c6c9d2a8828c2fc5790a6aa722d458ca88b395141c2fc6798f27e18b35464cf15a41f66a8588bd3c5574e43a4b781672fd6d354b7ad61463645442ae5f8cf5f43162bca35b4d54e40b397eb59395642de1a25f9aa2f267aae94aca728c485a9d20b5655670f330e0f91aa3a56f5ad5b1930d1af616e2ec28ed18c79365ab126a80479a2678af51da33cc1d2d28d50ef16eadad6b48a08354b70d93bd6b0d51b283ac616e1ba19e364d563c1d23ccdd0af30e6a8c11a29b816e2fd93504374394c10519691b2c7816eca90a909aab581aac4862c6c90aca9a217e3046a82fcd52bc6c8b75acf35bd514f416e5a86c85aadeac8c686c98d302bcad604c9aabba7208d19eb88cc8ceb1a6056504a4cf3c43c59d5b41d230aac96d2d595062b5e33c9486c8e55bc1913058d1ca1dc5b84e91e2fcc517d2653935420e16f6745f2ec67424c5d942314cf3c56b033ee19762dc2dcb527c53b0e0634b6a726a97e1e2679f6ab82ec79ade1aa374af0b7995364a71872f630e364b197b4dc5ec6c80fa519aa364f35bd7918f06a8f163d7b08f0dd2fc678b706f4c9644355795ec2f25b8cf3656f08f1e209f2ec678b717e6a83c4dd1921822fc5b9aac8aaeb5aa29a831419e479821513053755c18a2655705e4c555c8f4e4156679ca04e98a3057d3cc2ae67d7d19274828e5a9795642fabcaa20beaa2bc96905b9467d8ac9351692b29e96ac4859c564a8932bc82fc9b1594d4b53cc16eb79690314cf08f0be5bade31a5b53f56418a344cf0d115a5b93f5456b0c6ad616d5ad670b713e2da57ab6545390b715116e688679f62a25940b711adaa725658d0b78cf33e3e82dd792d63edb55f5e317d03ecbf142b6ab2064adaaca6ae682fc9b2645e417e7cada0cf16e2fcd15f4674b684dafaa88b69514d42fabc8458fb5b5593155735515)))
(br 87
(br 106
(br 172
(k 8 14 0x5aabae782fd5d2824957b18d2d633e58c51aba32a5ac73cc6aba5e4b2a422ba22cb4a2a2ba4e45197b0f35a52531415650858cb52426896e1510b523c8b0aeb162da575797dc1922a2314795759d033ca117cb38bf13623d89070d9d64467d7936e2f2fb88a93556c23c2a24d4572fc22cef62d6b1215842f259cb509d0ce93a694b51363c8f317d322608305790bf274a30d2af262cb396acf84d8c52ce3cda51e4beaf6ae862416e4db4a5185b96a8a840862cc116a3149b5a5255bc2d4a88a89a2094b26bd9690b7936314b39e619f59c0c56d4c2acebda9aaea8e0ad98b2c6db9de24a29a3bc62ad248424a62563316aeb3e02d55d2d228c5719327d255bd37)
(br 182
(k 8 13 0x31e16f5e416f64d9b2d650529574505510a491a504bc9ad34a07d6946498294aba544504524949392c4a881946e8fa608b78e519e59cd16346d04955d1934e4bf0bc817e4e91a94aba37e9cace1bf574a8a8e129192ae94106489d575610c48bc85f93a94aba92ade518282d585e5df64d5d0d10839de6289b6b4949dec98c5af6aeb7e1462c45ecb183451570cbda9a62b7eb394719305757926c628ad41c0a6a7262ace504929e6c389c89e80da8a9625844da9a6881b4e52c57911a674b38a15040f3534c50e50f2305072ee92b1e0c1574129574a09167980bf305a55741952ddab0f363cc4ab692adeb485bcb3ac6282624948c4a7a5842ce61d630c79895bd5b2ee92ad23161925045a43127985b91e1e65fb165e5295bc3cc4d4358a12f25f81261ad8b2f2dfa0e26a504ef5dc5e54705096f2dd67574b5)
(br 202
(k 8 13 0x29a2d6788a08a13162924a47d07d1424d8b796e3155d05ad8f2de4dd3d5444546886248d09518aa6a4a17a284284a08b1a4a468aa284648c5574928ae9253943c84d8c50f2285151f429a0d126d7b18a544f114d1255eca89ca24ad20ae9396bc7d01e5155a49c95d3145dca383451516b4e4c5050aba5a44556f2dd8904e8c50fa5aca6ababd84f4bc8bc8348b75ad155bc9baa25185bd6b0628d7b0e2854705bad618ab084a8c5142c4ade07931567574574c394d1672ba2844daf60ae96b5bcbf16f2d650aa23bc9902755d06248f316b79674f5610628ef5742f46eaa2b58b29612d25ecb3a9a688a8965067d7b18b18b5dcef5742dc7795d5456b06a4b7969574c5068a7a1496bd5d545610628ef5753915d1652d2c397b06498a2dd675347d4840d64c84f55d2844f41892525a567574a497e0a09690f2ceaba4daf61cf59c0b391e2855d625af0aeac2b796e0b59894855d0a391e1f53d3bcb5)
(br 212
(k 9 16 0x4848a9392a20c54e54d1691515bcb3ad61de694272454c51b4142778b38a16252104daa24d45b8a396729a62946ae84f55117957407911d7909cb1a478da0ae94d5e4b397e2a24d4a128c990c59671675ac59d4d4843125454d454d11392d22f208d5f56917928c0c14dc8f16f051af2bb98a36aba0c4a6eae963535250a3ad2484584485af07905f4a69829285a5674e46d0ae94d494a48ae80c63c96b575674e4a314d484c56942d21492d4a09369e9250dd2422d529192524908a12dc92839d3737e51cb78839631614857726c494c55757b16b2f64f451d651375355117b0b52f6ae858d4909c9796bcb09075757715d2c6545374d44f427ca398b1292d2bbaba090aba4d577094aba16e9eadeb589a85e569242aea720beade2f2bbaba9285e4beab658cb5a9a778fa09497d312345070a119258d6b1794955d1355440791f49eb723247c8508c90f2a084e56512553429abc99d2cea0892b48688a12d20b718aae982189574b4a2a18a2bac485fa6a312b3a72544a316911a4d434551077aba165252aea4a544a698215d4d4c484caa28a8ae8aeb120359325fa6a2fa2fa5756916b11ac69de0fa345674e46d15129a0609de2857d16b4a55d0a88ef5ac11e5b8b3a9a5bc948b385b8c55bd895748b1891390519bac4929574d1484524b293d13d24a4d58d077a7a07d27a3ca4ab4833e4db12136136e4894ace1369eaf613d594a09de19f30e9b83243eac24a4bcaee9aaba1de624948408a10f232462529575212d455)
(k 9 14 0xa68ce89b96f5e430529574574798c3ad6535511af0ae8a696159d393141776b4b09795bcbba52ae9394d434a305295ec1155e47cade4dd5128c29272826c790c228c0d228d351a54a464982ae84d579192525511352a28a89a8ef14d18d07928da559d391b4282525632c2028c83b5a3caf22f634a2c4ef5241615e4d2af61cd6646c5792c29aa52ae96a2925444f434a94aba5456115d1de59d391151491a54a55d27ab58d28be9872f6a4a9a9085e89ca9a16963c13d28d515bc67d67242b5831436ad21153149a8b70b726ca31674855d1290b39469e82babb9675846254d484d10d2ade29a2f4c50bd142778625692722f62725e49493a4dd5d062acea69463124d41de304b38c55a54d2721773bc4e5351393155d1b52501e529574a6829abd9e2544534ae96b3053d077aba59d3901e4348f9304c50be929574a69de9281e55d1ca929515e41de34a5057b5752902ba77a4a609515a42ba56cef18d59ca8a723689292914102dd25282b4858479af294ababd8b482d2ceac65754127a778252ccaba9a96a15d27a5456b0bc9a52ceaea7227ab082c2634c516eb3a9a908a69210b49612f2b3a7229a3145749b5ec5bc9baa22729a859c2babba7251daf1691255e56f2dca31f5bd)))))
(k 9 15 0xbda9a2c2bb89ba2a19f0bd3c53926e0cf91e3057d1694dd150bda9a2c24e5774d40be8b54d49d1af3c55d011ea695967d690b48d25b4acaba2c2564b4a72b380d2bc95957432aa69592b6b4a6e9298a1252ac1595f52529a0aea6abb9673c45ecb481ed5d0ac8f6b4a4a9b9ce2b22b22a4b4a9a2d228cc58b496b14678a722fa5e49c82dcab0b11469bad29297a728394a11250359e2a698a1e61412b2272272b598a559ca0e52840f22ba5e4b5a72a68ae828d692c6a6a4a629e2b38629151caa389a89a85a45196262a4a08d04196e5b4574aca6a5085a55d2b262a4a72ade6785e8b11611e290808b59cb7ac25b83bd650b79672dca8ac2534bd4f411e5dc5653730e5dd69272629ce2a45b8182b492e2d4ef49416723d7d1892a29ba2a13924a3d96b16e0b720c2de59d413c41065b9472f69499e729a207d17e558629650c92d62d451a6ab08b58b3935137544a30234a315ab3a42a68c58f12c22c22c25e9462fa2d6b68a30a3315674e42daa0830478ab213715b1464ea6a6480a33c48d59ccf57405f8c55ad8f2ac9b861d7b3242822ad8f33d510ab2c216733cc39469ca0e0c55bc26aae9150a91891525bc574acb162c97e056464abab7a6a4e4c52742a42bab7a6a2b25a8574b596f4d45a9820c5ab23e9671524e4bd0b7823458ace5dd39292ae8b5314f13ccdd))
(br 106
(br 95
(br 182
(k 8 13 0x2c65443163eccdaba2923a62d2ef85a96934ad6abac986fd5d5ed770454368c123c564fb73406d45559199574c50cd8c128c5a9a74a428d9957463d695844547342b2aeb165a85e4b518237e4e9a279ade08b23463cbb9f639434463c8b063ca115cfb28c564bb92515d584b505e56f2dcc78f35a53f0fb1a217d5a45a5c94949a85a8d10c51a292ab20fb142e6834525315391392521a22d47d98216a3ec729420e54950707918218f534d111508d305253146b0b518a17911a11a62a724a4d113922a182629f6c485a47db466cc34ac984a58d04e9ce4a5bf66c336e6adeac83447d93a5e59157557)
(br 172
(k 8 15 0xc697d61439c4faf2cf849468af65945ecc48ca95d1cad99655e45ec67d6315d1ba2425e5c3594274bdb32c2b7e1f62dc1e6d39b2454b48908d9264484d111526a5a8fb15c20c9f1151212d25a8d91251f66096ee68d38b1b2262c6444593a2c618b6fc9d4f404ea4a5099d156c88fb18a62d5d6642bac583ed8b2c2d2963242b2ade0bc9576fd631352ba336bc8ae93562d6f092af25f42aedfac6d98494b0ade16f66cd1aaeb2a6e2de5e460c798c297955d5d0b53061462d4c5ade1935e4c8aae8a8b49795353f)
(k 9 16 0x56cab8ab98318b5bd5d0ab9832de3155d0c7aae5bd250a89b316eaba9abc860951179484d10c59573642dc5845dcb796962cbc8ae518b78a893555c6d3ec15d2925e5352d25f57726e29a5f55717b1412bab784c88f1a29b83ed352d22c2928624492d24e55d5dc272ae97d17d5344e4b0a6aabb9a26e322584b48a697d5e5576cc454ae92527a58c19358c8d0d12f44955d5dc5bd370478d14dc7d9791795346bc6296175c37e6bcfb645575944e43645186d5741e4368a6946bc8ab8be96f5741ce2dd5715d5bd7922c494729510bc88f5752134433e146b09895740c52f292abab78b292526aab9f634b520f25942243c88f574484b51764e4478a318aae89c9215342f4ae8b51464e5152643945945e54d4544e8694bd157534d9494594ab8928bdaee132ab8d623c454574aba720f2534bca42629a20a89462d56f1612babb85358908a932a895d55cfb063ccfaaea685088f0a122c62aba08f2f2908e534457455d4d0a8ac29e9f61793942d25e8aba9a4f4d9494691792ba484b48c18b0aee5e5a516914d5e57b13f2f62f2574bdaae2ae56cb09255dc4706c8ada725a52524216956c17a5f53955d150d92425a44085ecd922a48499535cd0b49634dc2d2b1a7e0994545852555db30b19212bab7907062ade9b85749916a29a2342647d8d12f45a8a2ab8326b1921234484bd5dd6515595)))
(br 119
(k 8 14 0x1612d2bb9f61f4970770975745bcbb9f60da27e5ec9703727d253041a90fa5a49e96d5741b4a39f634e4fcc7a4a6089e8d395d5640f22256f31e51d6d2d48f051d6d2d44b869ca3af6182bbaba2baa8a0e0d931a395632da26a1f6b2a9256c5b4494a132aa095b2d229262dad2f23445a490a523e85a9693ed5d0ac96a5e4a085a47daba18d2d27da7ab082d5630d92d2ac8b48d919b20c3942d4fb0c49596956962d5d4956f05ecb54f46c84f4a69823645aad254427ab081f55d5352151c29a468e51252d4574535411952ca5852536424ac18c59795bcb19775a53f2dc1263384f84f8b798f28eb48c109f2f46764c4e44e8564bc8991955855d2d25a851c5b09e27cc123cd3)
(br 159
(k 8 12 0x34e08d1b41a71dc46ada5a91e5a45e423c5e49f31416a8a94d0bcb26aeb1215c4fb2663c18f4a4f167419969c770cab46b4af211e27cc55b55708f28cbb0b5125234b486c957183316d788a96d24a55d9713c534cb8928e914c5f0b18b516d55c8d02d58b336b7ad24796e193594ae96916d5bc13e2d42f91a17a2d5952d2298770132468dac68b68b6959234ca96a336b491e1652ee5e45b45b4acaf294aba2f2a685942f5955e41e25695d5b52555cd3)
(k 9 16 0x284b534c09d4f4e901653d22a4d4e92d41215748aaf26882ae7291509d364e90692d20b520cb48d6b16b68365992d2ac9429284f5933360e516a2144e969624b6b9a6dc05ab9e948792c2ae8254a35458b3ecb703054d05758cad85749a8aeab8564b52f2057674bc9b361cb518a30461cab5754734c15d29a4f5632b624a574a6ad22ba34ead9634dc564534c4ad22ba2b2534b49a6625792faab8ae5d81f56912509924a5e8ad1572c65b4b496a498ab04ca9a2422d53d04c939242a693d15cbb63c5b85749a96d2c437eae8264b54948d09911a2ba0a246881132cc9e208d27464cd38b493d1647496a05752516cc10b2894ac2ae96ac58ae818cc14944598a5b8f30f113a2ba18f5b56911a264b505b45b49416cb4b0e559a6b791e15d2ae5a8fb0b0aba484ab861d3d3647d1570144318faae93d36595094aba0c5575251250be0550f22f8abb2e4184955d27ac596a0c5574b488d26a2ba2c290a7a6cade0a691e4693d05ab0e16a2ee55d5d2349e8fa0b52f2575572eeca85f4b4aae13d29a3125ed5d41cabb0ecf8a88469695342b6c396d4f58f0aca7a05a87964d690b74f56105ab262dc628f116d04698219361cb523c5baba92816e90aba3269a8234b51e26552555d6f2ec558bb8b4b1e0b51827985446c9691f4ca8d29372f2acb26b784a55d2824f4a69691696cc1764c8ad16a3a42ba5a9421212649298aca85a4908b78a6c983c8b50ee798b2878878ad29293555c7d61c0908b2979535952645e4654c89775747d55c2f24955763d3902b460a4a65d570f10c1314252aeb1624a2ae3161e4b518aaeb3218a62d655bd6d34c9f))))
(br 115
(k 8 13 0x314135584c52dc55c4549a9575e413713210a2648d27a7997a1292725e89c98a56aba2ae4a4b534c26e628bb83c43c46ca6e92aae2ae5dcf31151794d49280e96253d51c61d5715b129132aba4a5a8a68f305a4b555d252f48f34d9f1250b0ac62c2e796e06293a928dd3cc3a4314e9534ae93516ed78494c523c5749286e8b54d5610bda4a94aae0274c523d7b04e8bc97b2144c98aab85a9792d2604315573cd372fc24a5b855cdd02d4c51b2bba4ab0816ec585097934d254a431434d253c53f)
(k 9 15 0x3746884f4d91a21d22824e45aa0e6e97e2de4545e4ac9614943396d13d24a1d23056f1154fc3746764c24a4f48d13a479a6092ade3787f0fb27220eae8b48c1ab22ba5a56f05196f18c5bafa9297e0a3ac24949c96e08f534f13445dc9f8f109294e0dd6f13f2ca27c1d24f4ef13eb089e93513555c4f5610c58b498a55a4ab796e2ee4fc4f42b6574955e5a1132315255bc314838564595811a53157949537041d8f0c09d2b7a7a1322d5351412d23ec62a4ab097e6c8788564c1043a8274ade0c156427222d073c49f0a694626a5049ca0e0a3574c51d25f9ba0234b498a6c97953413e9e811eaea6aab87788f534c11952d21b22ba505932d2bb98706bd5d4d42c223c9f315574e42f662d5d2d24fc17b2f2368b5574b4ade15669c5844e8c555cd9494d32f418b11e5a80b15748f62d2518ab7815a2f44089d4d42f44ea4ab785bd254fcd9023cb709d18b5b4a897ab78be98a13a15b1895749d16a15d2d2b791ece84dcb52722de5ecbbaba62a4a26e22a4081d5392b23e49d06555116526aaeadec58e908ab2a16a2755d314dd2fc15d29a9c92915d18a2d53555c5e4535872ee0b52fa9aaae30e2b62b48a8c551c8f67c4f405c53761c5393eaba6a13e92b1e14d26a135654c7ac24a5570bcaae9b97e29a45492a7e04685088d0fa23d5d2d423c3e4b2b3a2cab097a9e85e4d92ae09f189234c508f2f21f4b517aaea6a1b20628ad6945896d0ad162c4ab61a52da5aab2b482349d0ac97a264264c52d42f4d9575250c49695742f5790b295908d3e4b502d46127cb488d3142ca4f9792f48f04696a564588368b55749d4556f34cf3)))))))))
(vacT 157)))))))
(vacT 123))
(vacT 145)),
(brp 145
(brp 123
(brp 102
(vacF 102)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 152
(vacF 152)
(brp 132
(up
(br 146
(br 106
(br 165
(k 9 14 0x11a2a25c8342489692b45f411eb397f5a55d31463c2b25e96d5a46746256916715e05f5672bd5d2757b1772c623c5784e84e97ab3ada4685dcb7977674be9d22ae4791a5e42f2579772c6bfa6a18f55c5b55931258dbf31ebf8bd97f0d99632f494ad2478ab8abad21636fcc7afebc8624b497b2aebe82748f27e1634d57f2f4e926c13a2f45fcd9694ab820cf32ae5ed7d0acafe0830d67992255c8d17f1072acab8568ae8ad31e579e6095694bc84db1e58cbd5a4c52fc1722d48d16d2ba9a822c4f8d620c56897023d892ba2343589722c4bc835a4c50470c515a358b79062d41a22b551041ace5fcd2979314c7ad257832eb48b523c6c8970ad16d2d49313511a314ab58ccf03125f5b359cbf0c8ab2b785fafe06cd6963d5705b4c533a23da531e4a4bcade19d2f24f8ac91ebf93605c8d624c5689733c4d89f0b90c78da568bd18f0ac98f5fc5c936bd8ac9892da2b4b50b7b4a2febc84d8ad63d6923d8b1652fa6245f494989694312bfad217f2fcd90bf93624c26abe8bd2da2b4264488b397f5b58923cb558cd3)
(br 159
(k 8 14 0xc51650c79774a4b2ada5f8655690bcacacb85dcca8b52b4b9ada5b85d98b0d3ade5fc5e863c6d18f13ad097e62d6d0ad09d04bad21694ec679222d4ad19519562c316bbb425eb4a1775cd6d2dc18d654c48c4adab485a4bb3c45cc1a4ad16b17a1462f45b5695dda1058d8d27589694c558425c518bb067cab93ad097e1462fc5fcb18a33062640da28c8f08d2c67d97e62d8926c5a4e68ab9696842742ce6bd8d234106b3ad2c482745688d0973163056916c2cebb98b27651b4a5b8cc82fc4eaee0dd8f35dd695b4234304bbad233e62c2fc3c8f35dc2eeb499f5aca3695a106958b2fe4d8692dac6833cd28d2cf8b9234788d905c92e28c5d846b4a4dd69624c55740bb6ccc893611a2b4574b48ae92a5b8488bb31a0bf1762dd672b4aeb66c4826c6289904b96ec597a6342ce1223658b2dc2de55cb726cad1b304899d5bcc19361693aa674b762c8d65551)
(br 157
(k 9 14 0x33d7918f19eb08d285a98d19ebe8275895856f0c4af2594312b3b1a9c8c786798f2fa04a8d12fd8f08b14667b12628c48cf96f30e479bb18934ab59a6b482b96905f57b2d25d93e0bc93e3be62dbf5ec5ed6916e578bd8518419b25b99f028daf3149a8b72bc17d5e5352f61465f4b096917d2d2bc98a5faee0cf93e2bd892fa0bf67d630c493e69c67cd30c497d67cbf5ed370624beaf64684c8ad34c1695dc10662d896fcc52bc5b9e1322695892d21893645196e34c2d2c497d314bf0c69691b2c48b484796b67cd318d34a5a45198a67ace0c12dc5ac5b9760bb16213e608b761cd30bf1a6e08cf62434c5e4ce97e33d351350af1a6c4b3e368c497905c976305a50be99b16ec89790bf16e235892757b034d9b4a417633e698af625371792ce31659c5699162418b714df9c725529695690d68c8ad6c49b2b7aba33a17605aaf215d64d856fcbf58c04698a2b97605748d10662b7e578b70c89a5574be8d308d19d5a4be98a2ba5b97e1992c65a45f96e19f5f4ae9632d26299eb3812267da5062599695690b50468b52ec57b3e4eb3a09d6f45a88d0b713e2dc5f91a4881acbf1362dcb50bf18a6cb4a0cf13e2dda55a4bd05fb222f26957b1913640bd26c0f2c5967315a55a55d04eb82694274d2b121a52dcc496a19734c33c69b12cf817ace9676945bad21a759d7b5f56f5640b916a1722bb3e17a2b58f23c2ba67c7717d30a5e423d8f4e42b42d2c79792ca4d85f5692ca2fabc98ac393e16116532abc90626a65c4e9791592f25a4c55bcb70bd17d5745f4ac8da2f22d233e63d7d315b305f4bd564b28ac97d3222524e9795757b02742756b6455d02ba4eadec8985565352fc2442457d046afa458b29590ccafa594ac98acb85f8be8ad0ad5ac2b5971dc15acb82fa4c9722b45b05e9324591e6982fa5698f6445f4ac8ad6153533d57)
(br 156
(k 8 13 0x5f819ec4b1651acee1819e624c51a6b393731c1672356d17f4d41a55b46955d23458cb3afa62b3e0c69a64d45b4796e45e431cc519e34d8926aae80cf31567624caada788654c4860d5d2da3c95931469cbfa6a13658cd36940bb17e33c57b1a31213767cc528d5d2b217e27c2bcd2aceb691aad831257ae658c08d33c58cbf564c798d067b5a574c6b12b3aa204d9722b48f0b118223c2f8264314bd2f2bf9364f8bc97710608d26c15c6291ebf96e1065e4bb8bb8be18a26c32a5e49b27d9f31c58cbb97d19f17d2b25dc9d2c69a8314bd18f32266cb39794a56d2fc0be95a9a83c4a310662b3e2da18a5b48317d34d6333d57)
(k 9 16 0xc585b81ac91112558972f4c685d9632ae2ae30e5bcbd9632ae478fb2dc1a45e899314ad0d2ade316b584b8bb58c5791a046969322c5ad65bcc78169322488d92dc2f4c762d6359434ac5832858da55a42de58da5234bd1571a55bd6d5642bc32231a46a5e0ab0ad2bd8d2bac3b160b71762b58d17a235632b63225e4364695b158c64431c468cf6958b5bc23c4f8575912fc15d6ed9131c342468b50d316e1362fd8f06cc8f2fc9d644644c2aa25e85b4acb3e58ccf0564b2afe1911a417ec793634256ada4785e8b118e5fc5b85fcb5b3e0f20795b4b2b223597ecea52aba6a0c52babe9350b49612f6be826d294d4bf02fc47ad25858f04fb2e2fc1a127c4993658c8f5f4d30c70be93a2356f2d217f2f262c79adeae86259d06f5912f433e5f8af1561dcbf93a2349b6756f0c8ade6155705dade1a32c609b67c6391eb7831c6cadebc97eaea6a17a2ec558be98e0bf23465c2ec5f8af6957d5bc5f45f44697eab84e8af11a0f367cabafaae838236afa0488d622c4d97e65c12e2fc91694bd18b18b5f4bf989575693142d44f8ad867d792faab824c4db7eb197e2c605758c8f13ebf8628bf17f26d6f34d590bd17e2dec796316360c31c6285d8bf60c1440bf176dead26942444cb221e97a2de59c25eb497b2cec699d235950af19517e3645785787998e78862c4db7a2bd692b42e45d8af0ce92236658d910b996731ec6ad25f91ac485d82ac6d34a5a4bf06d0344916443d1850af2decead23aa5cc5cdad34a4697a17e19131d6f5755954537)))))
(br 103
(k 8 14 0x5fc8f13ec5826a5656f23d3b1512b604bad217f5f4ac96531e47b16a58ae8cf91e048869734b291eb7a765e82de43820c5e89491a25c910bd2522c45948d2d58b52c0a520c5e89762d6515d2c446ace9c82cc5bc8f21d3f0aeb1215b63cc54ecd105589f2b4464978c71692325c97a6c82da13e59aae0b15b54b4d45442ae5c5352a2c680478a355cad96259a6abe94a3164ec2ce55d3b5749c83124684b88b15e28d5d4ec2765448d29571014aad9516348d0b196b5fcadafa0468af6254b2aeb682c47d57535314f1)
(k 9 14 0x26a564a8846827ca5962568316bea96564b5063d4b19518b5fc5bcbfa6e4f863c56b1215163c544aea6e4f8ea2fe296b78ae9514dc8d4d42dea897d29626e5fd5d0a59892345fd5d594575592640b7aba9bab215d2fc3fa761692de39a965898a6985f4ae82deac95d2fd3b0b29592fd3927e1662fd4b2c42f65f8b702ccb12745bab216e16eaea7e17e0bf5f4a91a6a5a522721392f62757d5649f8be8c50bbab24e8b484eab211eb2966a5856aa2529a21322baac852d6f0b5aa252cad0638b304ea765b8ab13eb78264c516ebfaba9a9b227e02f9464782a246a5e4fc9714b27e5a9661612a29f8234a316a5a53716f0a31629bab21375649d846a96be823d8f166b297e18e5942f25bc7304f96f5e41ac4b89f63d8b52c59d390b291e0b495a5948f2c208f67cb49a55756f4ec5bc19f5bc9f5642d2b7aa219f0c24fab69b9a61792dcbf0f62ac32e5586293a4fade0c52fc69434d6916a4fa6e0bdb163157f04d8c52fc69adea5818aa59662dc18a5589b8c596f2d65596631d514bc055966b79635a42ac63b2212f32e5585aac209f2ac698bf5bd4b0cbade9d93f5942f217e1664f9771632de97ab213e15962cb796b2f297aa2d28b295746417e3ec13617c9d2cd592f25aa6a6c82ad5114b0b55bd650a596613e4bc27cbf4dc2d43144d97e2a216a9d96eb7ab209f5f45a95919f136c880bf1cd714d42ae11e62b42275594dc17eaba720ca4bc4d4b292f36450973544c73a4bd)))
(br 138
(br 112
(br 156
(k 8 14 0xc69aa17aca9891770b11462bcd55b4342639891aa5fcc798566c3158917f2dc47cc70d9b122c447823cc53544699ebe83125993a16e2744d9aa3462fac497731d6d55c2fab38275895b45b46a819eb69676257d24419ebeaaea58ab8b686548d312b59731465f4ab028cdd6245e59518f5f53705b8bb0dd11a579221762da5b89b95e519aa0abaf256cb3902067ace5acdd624b68beae663aa219f58c314bface16d33e17abe98a4e827e628dd28c2d6b6b1a5f416d16267a7e2c631a628c697a9797762cab0bb2ae0bd2aebe88d1ba4e98d0136d3897b865d8b72442e6978bb96d4fc2f56713a51b4a6a837450ad616d5cd2f0314af28c53aee2da6155704c8bd374508579465f42cc1664c9ba284cf59cc75641192f5950bd19e1a51465f4bb18ebb8aca5e32a17a3457d3557317d19e654ac8e29954bc13abe861499374d56d561)
(k 9 14 0x5f4624bbac20634abb125dcc55853f02bd810b896218ac491ea39e60c4afe08f2d4589a6be8578d317d17ab79e60bd2cc6782cc67b12b6a5e11e2bc3144799e6a8314508b34bc3545fc31d6f4bcdd62458afe645572c22de62418a59afe748b084088f17a4e9aabe8332c48629aae18bf9891993548f5b45fcc8823d893cc274d5575470c4966694c517a978375852da19e3245e8e962cab16d02dccf17a5ab1ab783a4bb05ba5e5dc375893141ba9799eb0862563045afe58c9b06eb122f81e45a936314b719e6aa7e0b106295e6aade4fc15e3249d6241764e82dd6f5f4e90bd9aa0b70c533cd54fcb7ad60a3314192b78d52dd574ed5916f05b9e6ae82bc5b9e63a55902bc699e61a66a8cf5fc166b6a5ea582fa5bd712b2574c5062ade16a2bac89aa5b816247ade354cf16d17112f1aa4797767cae8978d533c1cc4d8478ae90630a5b4c88f626d9f0835dd6f31d574d42da639890a39893145eac22c218a31c7b17d6245f434d6f234f305987d314314638bb0c71763d9ba166469d20aba765184d97a03eafa2f4910689062da5753f28cb70b79366ccc598e08f63c8f8b5a7e5d85744698f3140d117a6ea8e0d11326eb1218f51c9bafab08628dd5acaf354085195142ce98a5840da628578c71762dcc89a26aada0c96145088d0c50d53162cc8d142ca8316b79635a418b204c72842d6204a32d264b3a5e84a833d8b5c4316b78c8ad658dad09918e2ec15e4c8a1322678a3614214b08579aab68264102b0946598b59632f65d8a395709117a284548d15bc4c82bd915acc7654dd4bd51))
(br 116
(k 8 14 0x5a84c8b51f57d0544a5ade9a95a0a894b5bd352924685f5591492725885bcbe8fa0a15bc2d6438b355cad4d4c7079983156be8b708f16e4e8c285883cd892f65fafaa582758531a06d634c516e9f85f8b530a1762de64c615572fcdd15717b0812dc69adebea7609915a28cdd2fa09dafa1ba5f58505bd894edad2fc3665698e36aa217d11a23481122615a5564b19570be98d09b2762acdd614c505698e698c2aa29c8c285ccb1b2a5d4ad16b2d22d22d59513ace813b1ac9f1366295105d5952b255cc5195544bf04c98a63858da73265ac27c4589b5fcd33744fc58cadb4a5ec2c6caaee0dd2ae6297b16e1572fc5b91aac858cb73965cd656354905dcbfab25bcb19570ab93e09f2ec5bafea48ad85bab217f2ae5dcbf5248d6342a256c245572fc56c518b131c5a8ab94b03145d932e09915447d0b79572c65b8b51572b64dc56d632fc8d5f45e469cb195719d5ad4916f2c63122659d544ad4d4d5)
(br 110
(k 9 15 0x31c2ae63a7216731c14255818ec5aa2314994bd5909b8c704f8bf4dc63aa2594acaae0c52ac4e8c705d8a30a3176b8a6e1462645645195e30a594b59910a115ab690e63aa297992046ae2a896117d0ab18eac98218a31c0598bb146b2902b08b89871a22ed370bb15e28cab0a396f6b45d96b31d514bc584585730598e665c28c4d98e15727651aa252d7d0bb97333e558cf98eaca725e8057922678ab2356d016333c915b5890678cb97aabafa6286255b34c2965f8bb09c9572fc5dada2fe16f31cbf9f64d826c459761672fe5185eaae5f867a960996142fa634996642fcb3a5e5dc6b694b19225ea7216715e67a8e2ce19eb582745e89f2fa5faae9d98a16f28ec99670b3a76b5851c9f5fcd356427c55cbf17f2762fc55ccf2342bcbf8bf1631572fc62ccf2356d0b095d60cab857a8e1565fc5788b13233d6b0c713f13f2fc18c9d976488af028d7f2ae5f8cf15e3cb2a3325fcab98d15722c694ab96364c9dab2628bb85f89b69c5ecbb867ac6c996b0991360fa4dc9f5fcd35242ac1c4af04d8ce5f83d85787e2c69797613e18f2bcc58b39731066299e27e15ec78c916731626c26cc54dcbf28c2b4558c594609b28cbf051c9f2f4568ab2d669815a3152f58c9d976bd85184f83153b1365197eab85689909930a6242bcc5aca3885acb792f1cc2bc39922628978af1462de7d8c526cc7544d5)
(br 106
(br 154
(k 8 12 0x18eab8af0f32ae1dc5b8ab91ab7827d5b2c61572f4ae96e0bd1e64f9a62b652caf5fc2c6a8957296978674c6815ec8ad6aea762da17a5b858d6d2ea67aae19e22d4b067ac655c5b40fa5a8af6756b52433c62c63ade58c2aec485ec51af22aec88f212e28c28caf3259d2baa895a0a5af258d390ac95b4ec31d511515d56f045ab60b113a2b44cac6a485a85797931645a96bf8316a8aea9b826c4ecc791627651b860cf17ab184896d13a58c6744cafacf8ad8be98f2cac88e6b0a9d91e2c62fa644a517b2dae19f6ab97e18d5fcb1855d8d735592a20bf957625cd57429655d892b214b5fcbb96f2aef0ada4682c65e5592922b58d2da16b16333eceaf216e22d6d1e5b913b0678d667c20c264488a52fc46b12ab82fc6792217eaba9619e25c4685198b0e6574146e091a4c81e84b8da1f446922a8afa0a55ec544a305288b2fd57324c5)
(br 168
(k 9 16 0x14926c68b7217e6484bcab8c91b4b911ab68ce88d2f4ae8149245b919209f947694912356d157167097b1659cbab3a2d21a6648b48e62f65a48d6b4810bd9571e46fd6934aa482deb59572d25b85b8ea17935a5b4c79631a44099e6895a2d218a644510af18a4686448d04898a28b7a057902b4899674bd02ecc95ec5acc75759508d18a1a5235bd0c99a75e4648d39932f2146234c96b4325855b45ec63abaac834432433cd1102ce8bd8b999527658d690ab18b3ccc911ad695a18b644cd82b4c931c61417628cad11ac8af6aeb120af14a55c8112226e55c469320a317631c04d1cd9d08d15e3e97a4081cd852da23417e368ca08d2f47d2441b4073614bd1042344d0c71763e9324d832e36b825741570e64c97a12e62466ccb93236b0a18912f2c662c816b5b930a7546d2ba0af1464097ada96d1750bd1a62dd911f4b90368644b71763e9220678da574813125c81bc9b16925c2ae4097e5e9a20af12e2da7048d16d2f2326e087311a488c4972368b08bf11e25c2fc7311a1361f431c731571597048d264244468992e4bd0488a51a433d8934431c5bcb19375ed5d3157d)
(k 9 15 0x5757b2e65fc34ebfada11a5a4234f35dc5a45b57f0bfad2b0b062da1a5116d28b715e46ada674b495d3145b4d28bfad2234ad5ac27eb686ccc596d5fc8d0bf867ada5a47d2ba68858c9f9a511ac68bfaba17f60c79ada4daca07926c16e55cb1b7248855c793142d4d293a5742ec5593b0b096d2d4b496e0ab8f2245b91a10a311e2446913eb498a13216a408b096b2fe2d47934cad13f16d2ba5a56b06fd6d6942ca23d8d2dae695d5fc33c5faae46b2a27e52c524b6aae0bd2fe55d3f08330a9d96e29259ca59a62c60d358cb6afe1c32fccb8b755c5a427c5eafe2fe5a4bf52c9786247117a2de5d5a507517a4e85b9f6a38bf8ae97e32660c558f3176b685a8ae87d0ea2f57f1460ea3165e91a5ba7e2f234c5e4c5b1209d2f2c48c29972dd574ec9b16d18d234d28c495d0bf97e34c5fcb195733d7d1890c49755b4ae8bd5a4ab916a5839a5258d09d5b408b5fdcd5748d05b4c6a922f4910b68fa2345e98928da503994616d2fd573253f06497f1160b79165fcaf33c5b845956b687348d2d216e64aba31218e5fc5793a0bd704b69616957d51c15d62c4eade51c2fa4eb1235a634b495d5ac6345e4cbade2fa654c685eaf2614cf15d31a2fa6345eaf22fac297eaba7662ab219127446830a5e4bf55d7d035ac497e369490518b1afe18322c69d934fc655572fc2b658c632ec56cab98e4dada0d12b46355905eab25248d0dc9595b4790c2ae63322f4c68d3b4ab3963023d3b11a5189f1160b13445e97e30a2f44f98eab85f8b199e55d4b5f4c505e98d694b686258d2ea18e4e8b5862aced2ab207d2dab285696d5ad492c60d15f45acb297f15a15a655792c6cb856b1230a5256d55cb70c515a1362b55b15917756cc734d39)))
(k 6 10 0x2de558b914731c27c5fc3eaba28e5249c85589b564b104698f09f5e56f4d4c5046b1626c2e45588f2c2a5826d512b25948f5bc5ca7618e17ebba72159695472f412a5b88b14b29c31c167234b2aa25c99e1fcc9)))))
(br 154
(br 106
(br 86
(k 9 15 0x16b19eb79395e43b23648d19216b16b1b58d0b7937674c5af628d9127218d2f628d370af146bb96f1b2bcaba9d85dcc8b42276cb8be8c908b18e33cbe9770698cf5f5b36446745aa52ba8674bf9296245f4bf96f17f19e5e97f2fa33c70b3e08b5bc67d7d4ec8f09f33a7047d8cf0a316e33d3b5ad915746e44697d09d08d0f23259d1f6c898918f1162745a8488d08f23259d4a56d55c19e34c4dada5745bcc797f17f2fc2fe2d4792ae2c6479a615e16a5fd632ae67afa0b52aeb6916a58bb88d2b60b52ee2f6beadaa585dc5b96b2fc678358d35fd630cead6366264bb8e119ebeaaea4864467aae26e38264cc48c9989694ba8364c911ace8cd9a5312aeade15e4bc2ea5e5b934ab785bcc714625ec6b220d9694c697d23418e3256f5756b62c61cd3830ec7afa33d5b0c6b1eb58678c8ad6ab809115ec8b5a5f4648da089245a52bab7a7631e62456cc5afa16b5bc978e633a122be897b1a4695d58d51)
(br 95
(k 9 15 0x634be91a0cfab25e56b13b56c0ce274b58b77042f4be8b73ec31aa497d2356316b2b60be98ac485f58d1b25ed8b19f146365794ed5d296bb8b198d0aeb522ba67c8b56c67cad860da51590d39f66fd8d2346e56d58d491a717a56c5b4b196a5745e42456d2b25748b52d7f0bd9752faad8cf8cf9795ecbfaba17d2f2df8dfb125d406989b6345ab7e2ad592fabfac69b826d7f09b08313618dbf09b27d9304898d41c27c5aafe4582756b1a71a76246456b2f23655d067c8d6742444e8b53cc634da89116ad29b962cad8274648dac8ad6aca7616d2f25ddb12f63122fa488b6b623648b52c15d22cbeb3e58c58cc9ada3226145e9d2a0824433658c911b2ce91a15e3225d4c59791a45b97a15e0bd23c6298e2f26cabaa8ade322322b297717f322c686459d274ba8a89a92722344eafa1652343ec6448d13abe857446b3e58c678be96515d2ca13abeb222fac2a7613a04ea76244cfb22be83989d146468b52f48f8145645bc68565234ba85bd5904db1eba9652f42746cccfb1ebe8798245910c8b423149d2f56d70c2ba5f5c133a1895f45f4bd614a485744504988b1462dcbab3a648ae828d3b23cbe8fb27591062b3e122678b197ab6ad615d2ee594b68b6b22468274c7ada594ae8f213a2d663cbd94664822c5bafe19f5bcbd84daea5959105882593619b63d9f22cb18b75b48f4a557)
(br 98
(k 9 15 0x15715736a58cc6ab204f9a633d570af52d6d2a217f67458c1c4b195921460c9d5b42feb19576354918b163574b68b798d14b0b755d6d09d97633c57abac48ab95d05eaaee884d93b17f2dd631630bb15eb7a6eacb9a46828c6d08b0cf9162e90a14a0af70d632de5fcbb2d6182da8d613b116ac94967c58c9705d49f12e308ac9792a2428c69325e81ac8b12eb68cadc85dd5b14b5b45dc685575742aeb68ab8478bb15e9d8cf5758903789f2f428ccf15e060d9d5bd370c719e5b55764c5aca589b89d0af6356f22c0cf62c13a2bd9f31aceade55d3b56467437ebf9775b460c23d632aec6a9207162433c2bc8d03f0bb15e6248d1a58d0c68d225cbd062cc75bc62537575513c458c5b855c490ab1b4398a527c28c5446745196b2feaeaf65799216f0b597b27c5e59f15b5bc67aba9d85b8678b716227c4eada61411e638b719ec4aae17b2ae698b199ea581acbaad62f6a58698b719eaba9227658c2bc28ccf1ac28d8912e13e132978e0ade3982ec5189f19e2646b15b25c0911b59d6248d1372f25bd5d5457d)
(k 9 17 0xb596316b2c655c2c655d495fcb709f31c2f628d5d31e58c58cad8ad93ebf82daa095158d2f13b13b6744ed7912f2342445aafeb7827647aae15d08d2fad0975312ab94958c8f5fc316b197f4bc0a8a5e574bf9571f455c9d91e46ade5b8b79630ab96367c2d4588ab8fab78ee2ae0bd16aab99f09c94b5f4a8b1e47827c8f16d2b25a8b29291572da52c8f2f45dade46816a2ac5723c17a1e44c89a2ec2f44c8ab23c2d45d856d7d2f47d27d7f34c2ae3ec9f04f8fa1dd6f0559631f41563e88f1dc51a5e63856d512fe05eb16a896509d17a234bfab22fe35ade52c2f22357b18e18e5ec1b48d5bc9b8a30b75fd5d2bc9b16516f08f2acb705fc8f13e5a8122bbab65bc504bc94958ca89762de2ac5a8518be544c71632ae5bcb71571491565b91ac685a8c705dd492fe2fe58d572dc2045acb7b3e638a48b7aa25d8fa0d616f4ecb72357d0b7ab22c65bd512ae17f2c613eb7ab614617f23d630b5136b7ab225e5bc51aa25d8be92f13e16e27c5589b5bcc72f4e9))))
(br 112
(k 9 14 0x1590a49d2b19571572fece8e92ae2645bade23c5bcab98e33d7d0a71592c60c2b1a97aae638d92741075bc4bd4b1ad6d059ade2ba544ab857ade52ca895e2dc2cd571ec2deabaee0af3165bd512da52d2f3245d8a89630c8aa2b78ad94b2ae574428a314b4a4574ab2c4cf16f2fe0b35bc94852cab252bb8d229655c156bf8fe33cb134cad16f074adea885fc8f1662bd4b06f0949a631d0716f1425f47d97f685570b70b32bc3a4c71ec2dc52d071d215e9caee20e3a45fc638fe2ae4e4ae91e2bcb1139047aba4e4a5a0e3a54101b2b7a6e4e5590af26e18b6556f5441565fcb352cab83a4b78a1272ac8508a3544ab98e9797a14b5fc2feb1a6e1071d2ac8bc9852faa894b5bc18f5bcbf8f609dade3d93a0cf91e11eb79512ba478af4dc7b03c8b523c578ae598ab9590a88b6aae5656f23cb703daae2b65acaf1510abb3e3dade63b3617d3a423c5195a0a323c31d57574b118b0a113a635630c598d18d31d630364ab192c5ad6a88b18b19712d65b4c755ca58ab8b689d17f2dade98d5646745eaa2b7a5e2fa0af0aebe96615e4bc55d6f2dc574b795929655855d2f0835bcc75dcc5)
(br 116
(k 8 13 0x14b2aebe8ab91a698c70a59571712a2468544c6957296b78a8a6e4f9a60ba8e6644cf84fb66ab85f89f3222de5ad8b366a898e568b784c852d710a5956b29512359d04c8a516e3e8a89492358d04789b27c4c823c4fb0e5bcab8a595763c55d37234544ab95b0730fa4c98ebe98a1972fea59511652b22fc2dc5056b14a55ade2a22c65bd4109f2a22e25648d2825fa6e0be89b5bc27c5fa72ad86456f12f043b262856f4dc33ebba72ac8ba858d4113e5956f08f4bd510b293e16f1cc4989a10e58d6b1911915d4be8872e25189b67cd996323d5731cbd)
(k 9 15 0x5b43e88d09491a2ac0e63b89b27cad16f0bf8fe2da5448d2b4c904797f2aebe8c709b11a5040612849f17e638ab027d7931ec58d2b3e19d16cc79794ec8f5bc5745d4ac95b2fe0ae932684a12eaab93e08f5bd414dcbd032abd93667c63cac9794ed6f0a591e17952d7f04daa2b79562de55cc709915605697d1856f2fe15d18d5727c2a2ad8be97155c624625572a2b791a9b98a03499f3120508ba3487d5749f0ae93e2d652cab14e468c93cc58821c20e4d8de2cd6f0f3079b025ad7f1fc5fc26cf305097d2ccc127c3ccab8aba7214b2c65449c85656d15d33e2cd912feab91adf82cc43b2a5fc4f8c896d10aaba0e5fc608bfa7246b3619f41cc79395048f2f42ae2aea4860afa3e858ada2b619d62c312c5afe31283a965acb1811acf93e16d2b25f48d625572cc2763588f16f2b22f9631572ea838c1744c78ab90e4f80555d48741cb11512ae5642a2b596f21c24d634bc2c4b785d48711aab9410aea9655c17c5793e2ea2bd413cc08f1f4b18872c4a0a725997a17b2b6a88c59632ba1595acae8c488b11ae8b3ead9634e57f04ec9f0489065b5893cc545075bc23c574b13122e25753b06091eb1aae064b16a896f035b16a5957052b1631a1f4ab58d2f314cf3c40c52dc27431c4e9322fe6055d2b557058c69cab16e14663aa20c7265572b52f06b13a2cc2a252cab0b88b8b3aab94b2744dc5b829d8b136b782ded6a6e2746393eae98a2d601bd8b544ab5bc57427d572b605f55cb34dc2840becf8c5aa2b78aba5e6395a7982ae2a255d2f31cad33c1561791665b8c718516511ac59791bc6786393eb78ae8ac95111a5056f4dcf30c50b305b93a62ade16602f8921ccb31512b26293e2353755c1665e56f0ac95107316aab9669b85bcb30c0ac60b711a55ad611ab7aa209d2cd4b62d2f2f4d9))))
(br 110
(br 178
(k 9 12 0x16105495614a28cc7063aa283a822d65d4152b7af616331d5116f18e5b507046aa22a4408544b6ade09b5b5612cc2c64d8a9195146a898e979190a32fe5cc634b995d1462e65fd7d173584ab18b2ba75cc74e4bd0558c726458c58d6d0ab16331d5132ea089d95631d9d2de59c1322359d524c58c541c2a44bcbf87714b62c9f93b2c64c82e6388c52945e85798b28c5cc518931065758b028cb3624ae95eb38b1aae4c98e9c99e2ba1634bcb591a0b7b1e58cbd5b40e25796316f2ce2de488649465f8204b9af628c15e5e973167204912ec20426cd99631c4c754463c63cbf0bf16a7491f2ce698638bf8a305cd832ed2f26c2a2a397f2bc4fcc3a7615131c5a82d6ae9562d4d304fd8326cbb89fa765d8b617631c5f93f19e2fe2fd8b58d490578bf15d3147916d08d314c11892ee5fc5dc67ae64885dcc51366382765198a2ac5444ecc512f17a4ec9b2ecb389f62cab89b2ee6381dc9f15626cab9a62d8bb86295e0bd59c2ad772fc28cc58fb1575fc9b63c2ac5f84daae12f19e6289b31d634e4d5)
(k 9 16 0x8523416731c752fa2fe2fe55cf1235390a8a0e2d64ca822b42ea609410d317b4dc1752256d505070990cf98eba85089931413262afa2c25f46384ca6e16d31ccfaeaa0a725e818a0855c42ed895453741c608c48ba9828c86388d0ba98ea8a8264833c6154141c628598c705e8cf18e3a89f92ac286782bd6b27e33d9b1a12fabb863859a7e2ed89315393842fc679871954fc6557505f8cf2da265951c2bf82d6629a12fa5f8558792d66984d87d1321a5564d0ada0d2afe678af384a367c1a16745f51f41c60c28c69b2a2c6ac8adafabfb1a3065ac6782e65f9d147d072fec3976248ba8e8ad651b2a0cf23ed398b56417e6a56b08f97633c7d5f57b0b589b2fc67aae1f62fc13a27c2fc995ac5d85f83d95e26c678f26283c96b34c7098e0bb9465f8d302a244a0e0f626d7b16c0fa4d89d1c2638a32ec26d3f0e12ee17727edf89f9f65bc544bba3ec68698578678af2ceda9c2cf88f85bce1614baaf6b5a820c4a7ed29370b598a3844d82fc9b019e3cb42d284db1262818a265a515a679c251b3e15e13a5acbf13b13e26cbb17f23e33cd309f06289b13a2762f455694bf09d8af59cbf99e51b1a1a633d570fb0678f212a2742fc995acc5067ac656cb39572d66985ac20d672bce131d3913b31651c2765f85fb162ac5d8af147276d282fd6765427655c5197e1f49b5ec2ce568ab13e6980af564ab4dc5ac6955952417609f5acbf6253b02deb5a765f99204da765f8cf0bfa8e32a9d95e3c98a16f4dca380f25fa6ec59870bd2b23e8b59590b797e6498a15e6242bd9559d51484d5))
(br 160
(k 9 13 0x5dc7d2ec47c3225d56f28e59c5ecc6a3e2f96e38415e2ed7b1b20c959c4785799e2f65d91a07d59c0fabba7e1a5312b3ad258c2bc47af62ce1062ad1f364b7058d870b197b7353767cb7847867d9133d670cf8da1566ca3e699721872f63265d4c4a8ecf93f0ba97a31d6f0c71465ec2f6b794b61411a28cbb60cb99632de5d4bd96e3eb5e2c615e19f61cbda5230e5a4bd91ea385d99f17b17b67cb995e9b93f67427ca385c8b198e5d56f27e7d81b2ca99f5bc2de6399f5b4bd85d8b90952dc31c5b8e22f44eba216e31a364bd91a18e2dc9d17ad2a3e4d8b997b05ec5f235770638b704e97ae0ade2b65d4b797b09b6753723c28c4e8b69492345d45bade2c60a334e4dada5453f3ec16e34d770bb96f5b4be9512bc31c5b89d0b7aa22dc4e96b3645442925b93a518e615b0b75b4bd93a15b2f64e8bd6949b47c17228c6d0af2f40ca95eb48a35b42bc6749d17d5ad7b2341b25c89934c13a0bebd9465a458c0b24e8f25ac58cb90970a32745f364b759cbf)
(br 144
(k 9 15 0xc586b18a20daf0584b718ad795e0b5b16698b098a5f8698c50c508b2d65b95e15a67462cd32c20e7b16698c516eb597e18934c312568b916e3156102e49915a698b718ab599eb3846856856b125786749b2a25f860cb715165463432a5f8ab69d8958465433a5d8c59af30e57aa208f116d796e09d16e6498719f35a6a5690b70fa2b4c3b4a62ad6b78418705af34e5ed6f09f0832dc568be8b71672357b0b7b1226cc52fc64423cb718a6784789b18a18a23d9f09915a314cf0991792f6948c50c55acbf34d570af0caaf62b25a4c52fa2d669afe06295e2d25f4bf5ec0931322357d2fcd35dc1b35f4bb9952d6698679955ed5752427617d23c35b2a5f82ae5fa7617f2f64697e1325d98b1ac644beaf213a6145691ec49360ab97e9d855cbf04695ec48c99752ced2ab26282f426cbb5bc11e5f483ade57832a6258b69c5ccb1b7e31211aac97d5bcbf5445642c6558569261892b43f0991722bb3e0bfafa5647d1572b65fc9b27c16913e568bd98b2c659c8d624bf85a4bd17f2ce46ab213e2aedf8df9a713ebfafa5f9a69b8204608fa0b71a63e97207d11ad282bc7d11a608b91926281f4b71a134c34c34cbd8b75f4ad05b8fa2763425fcac8b12ad7926c2dc5fcb095e12e2c25799e628f216e34c5a433cd3312234ad05ed6934abc82c56911ace93694823463ade1462524ec584bf8fa2f4b72bc23415a20d672dc22cc533cd10d197b16ebf85ecb75bc2f66252917d2f4ac80f2bd93a18a46b2a578312ab96e2ac698ab9671cf5ecb799e9d82f65793615e628bf8c117217255d3b34d9f23d47)
(br 148
(k 9 14 0x2d2b388f2b4af19d34e62415ed48ce8f1624b4ace9d84ecbf4dc33a5fcaf52c694ab96305688f2bd470b915a28c22cb397e2ed3f5b417531d472c61832ae458c19769f8b79570c751c1692fd3b4dca5af61461465ed8b2fe5ed376744fd6d2fc8d18e3161f612a2c59d4dd6915727e52cf16249b05ecc961ce6861d9d18755c2bc675c55fc2bc33a57afe5e57b312b482fe28c7d5ec5846747dafeb4835ac98fa5d4c7694192bb98909d17f2358d17f17f69462d6b177316695895a45a464cbcb9a1672358955d3f0b191a09d1732fe46b1a31da54e459c12a608af5a40bf15e64b5e2deb4af60bf5bc9f8b797b31a2d85e43ea7e51b4a9d96e047851a7e5fc579760af2b4cf23428ebd85fc9b2ec0a24e88d17a5181563ea8e2f4c76940832c4162418bd28c5788d3442dc5fcbb18e4d852c469372bc4ec5797656ad27084d858cb7936ac823413e569e2aba7211633c4f88f0bd91e4da8e19e1722fc16b1b4bf62c590cf0ab8b75a4bf59c59c1e21a4ad0f1316bd8c5ad22d878aae39a3c4172c48b3b762ae67d795a46d23d3b09b1775a43125f89f1365dd5752cd3)
(br 164
(k 9 14 0x9d1a118b594acb1a1470dfb6ab1b421e6ce96b6d4bfacabd8628bf19e2dd5702bd7b16360cb697e2b468aeed085b4bd9995fc33d57564b2b9a6548d08f1462f69d8b72fe609360b71a6d08bf8709462ca51cb598e2892a047aea5ad5917f18b5945106cb265ac64cb592a1162ac5786c96e3cb42628c1851ca36841c24a8518d916e4ecc565460c3a93b05f8af4ecbf98a28cbf9955ec51cc70bf2fe6c96e3c93a1322c628c41c34d6b067d7964d47684792b430eb5862d832ca5658d1731833167997b0c191f15ecfad6183654b2afe518594ca97f1e4ac860d9331628e59470afed683062dd952cabf91f5acd9235a5061d510bf936469762bc4e818ebd8d3204ad02342bc11abdafe55dd11e4510458af17f15e519572344e8d26282ec63847cb134c9b0971461852ea635d72f65ccb10bd98d5fcab91a274c5564f113f04695e4fd772d62ae36a62d7b2da27e2bce134a4dd9502d65e4c55dcc3b7e4fcbfaca27e55c67cb098b15e2fd7713f69464ccf8cfaae62d7926ed0ad234662c5acaf19e17f2aedd93717f2aebc9a616223455cbf9362fe16233d572b45dcbf8638d313e33d573142bc678ab94b23ce16cc2fe46867d7f19f2ec698b716c2ec6785fc9b97e33c0fa4c93e28e9d98a2765b94618a0cfad651cad6d419f47d6b26e15e67d471f4c769463451c6cd8731d510b115e2b423c2ec993144d84f8cf0abb2a8f8b62d6062a3eb59612aeee857ab634e18a2357719555cbf2742ae5d4d3b5e2fd375ed7d)
(k 9 15 0x9f8314c5afe3ec4693a1f62344a98217f26cbb846a766a45dc4d84d93ead9761672ee2dd7f08f16e5fcb5b0e69815a9dace16731470b3e0fa31456a7e678624565910bfb12be97e2d63225f56708d4fccf062ace1720ab13e7897d3147099e26c0c55f44dcb5963235892fd9f1b40e15e5772fe4dc59c9b97f64c23431669d6d6443144c87d15a2ce5fcb68bfb6a4dc2dc17c4d9372fd8b235a54fc176ad97f09d34a6543069f936b68ac87348d1e2c48bca765d89d97f7ac6786785fccf1f44709d09d0f633c792bc17e9f97d2764db4a6282fa2f93b23c314af0b11673145699e70b3e13218b33c5f8af26e1566556d2345f42bc8d3845645dcbfb125941f44c81a4c1235a513b1875457d13b15e33cf13146fcc397f189276d393604e87d694511a50c52748d2dd8d28c34a62862aa258c594ca8d313667c26c69b4ead85f8c51c22dd7705fae627c5e4b1ab69b8568b70990f22f44e86248f12a788c4afa628315a53856731c1950f2ac93a13a18abe84d89d2358917f0c53045f4d9af21912fc46879274b703c5891675f4b997f31456851b761894eccfaf26782b2136c49e209b6257d31433ce131c5f416ec6afe2febc8be9362fa61464d794ec2fa33cb918a17f322be93b2ca47bde19e2fd6b34d57))))))))))
(vacT 132))))))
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
(vacF 118)
(brp 136
(vacF 136)
(brp 142
(vacF 142)
(brp 106
(brp 97
(vacF 97)
(brp 137
(vacF 137)
(brp 122
(up
(br 135
(br 111
(k 9 14 0x609c628a50c5b8ccada16b5e4beaa26795f0ab0813f45055f2ae3365cd5919b0b760c564a561428a336ac983272599ba30e336ab9672e613927c63b062dd4d0ab99e534225511412a25345d5396540b750cb39720b7534b3a72b68b795f15f2de1ad9d2e650c2c4608c7156b3ab243b8e069d732d635eab99e418172ab93e71857cb3b0a2be1592fa342af8eeab9661672be2a24b8c393e2dcb360c0ba95150d8704d55f0a1534b31872ea6eaae4f9c639828a5449760c11a5c8235572cccf17db304b813d1dc4bb425998557c31c0ee4f8ab61d4d1cc2d63b9a7038c9f156af96b61c8767c33c6086e8cf28c304679561821592a2c8b96e38529514dd6f12e6ac1ba4dc3145c92e4f8ab0c12dd971570b711c18a2dd5708e2dee382da5f4c51724b82a96ecb8966790619e55c11c2a257ccf156b390e718b784bb0627c14a7e9562dc197185544504a2951564b75bc60c63a9606b0de4c8b712eab8628ab19eb389659b161825341b369c5ac5698e41812ea195118ab38628b11a74d55722ccf0ad16f1c733c832dc2dec59a70c398f34e25b960a095161c776cc2ce4b8545872ce3bb060225c760c2f2dc20c639572ce15128a428cd0f23b99e5985b85b98312e0b31121c4c71ac71b5e17c54450ca8b320672cca69fa38d6707194a305372ad63)
(br 113
(k 8 13 0x2ca5789f10e7e8b38374b35953924215e55c4386794550c514fd26a28a34206f2cd453f45789d28a3f4608d9057abea6aee9a932bc8678b29823742e4fd17733e27256a8a16751433cbe8dd5452104e82b25799ea2aee0d92ee4f8c10c594667aae9aad60564cd5b48d1791b29a8c3a860b927c558af0598bd1724f8cf55c9b855cb5af25645c90ea8a4a05c8da294af09c95e334cf0d985995e7e828c4e865caf13a9c8d94d40b29664c9392bcfd5dc67059ac6059aca5b5b327c3f49c95e0ab19eb186789cb6a09c9663790257ace08d1394d419a274519667e93e04ea6aa29752720358de599fa57aee3b8bb8af2c69b815aa293911ca185dc459667e816d5dccf166a289aa720990358a159d392ccfd2bc4e80b150c469663c816f2cd5f286cc9122e4cd21d41)
(br 103
(k 9 15 0x17d3142ee9c963182514514ac8c11b2cba6a2a25f4b28578912bc588b90cb15631a861622445c96e0b28f25798aa28ca8b69652ae628ab96e9c89c8a68f23645bcb19396b45ccb7841caf52ca8b2e9a9160d92faa88b688d51418a18a46b1a02e48d5656719555d6d4e42a258cb718b35e5f5571592a283a6a2a216eac8ac8c68dd54565050c628f2bc86342bcdd50ca8ab24e5450488c1544bc83058d072d512c6ce9e21622dd455640f2a28c1064d9762d592f2316a8a729a8fa034257a0e1a12bd6750d450ac91a9c8c58bba7258c2fa1ba48b3258d4517d322aba6a4cad60a1afaa2858cab9e218251419ab195728a44b322c655ca2972b88d905acbeace31c59d97514b28a296e14d365355e414b5b48d2860a150c9a9a5364a28a1a42ac8534c10dca7a5b4468ad22429a5b4c1564304b90ad1660d62b459b1626a15a2ad6b059cab634644b729563365514942b2a885c4215592faa882bc55951564f14f42f6ac979065c4b9baba8cfafaa185f5792ca56551484132cc8b71720f218a5457d16ebc84f42bc599ba235430ab2faa8ab2a289f8b6aae2ea5b5510c50a237462c515772356505bb2e16e2386b16611ab3ab29c9a2062d9d2349eab22e42fa4d4af15a2242dcbe9352ce5c9220d0a86614bb99716eac8a197216b2b2af81563c98ea18ac96315a5bb32668224ac96e17d1e4ac8b95442d658c594bc9630b2ad658c685791e4ad6742641515acb195a3cafa5b5355142ac5ecaf0831325e819a44951664316614b3af608362c9f564545792545f45f59917d5e42fa4f49907d2c45eab2659e22a219130a5e5352ea2dcb397a17716ecb8bbace31c11ab399316751416b2be41b2e59c4d46b62caf5b42da468af9772dd4d4e40bab325b8bca6abb8458b71351161565b966c581e4b30d3967116558c60ad24c458ab2342ac4b88b2dd6336541)
(k 9 15 0x1072bc52c2343892e55827e5ec8d564a88a89561dc234972ae4f82644789f61c18a2ad7725c2be4d5992a21666c82bd5126abca0e17918a4b82f2b193a5b85ec18cf8a092525c50425d4b0b70b718a4ba8abb8514a893e09757ca29772dd0716704e8fa4f89737420e5dc484a29322a25dcd918723d9d18a2ee34e544c3a9a13525c5449f41d7906292e0a55dc4e4dd179534af59d8315c166b1803c91a59a822f2abaee4f8141684b313d19a2750758c13aa284ea82bb96eb7841cbe8dd5442b241d514d44d4375514e40ad2ad0730637545050ca8afa5955902883f5a12fa3caf209d5445bab2a28515594f40fd1bab2b06565393441823c54306089d5c55102cc930b321c9a8aabc850ca6af216d594ca8654c8ac65b54d544d90a88af8e25ec2a225b563586c8535435142c65b94348461415e295ab5355124c54454535062d63156839772dd6f5652515128a3c4ba8b760c4eb3a3343c44e8cd4f43425dcb3abe15f306c5855aee1262941dcab58d65163156a89fa29a087156a296d4d427c26a5892e1351a25889a9428382be43a6a19f5bc655831bc6649a89524cb33f57908392619d544a2a6a13d2da2f50712e13d30a5f55129471083aa2334b75642ee2de1636ccd0b067e803c896d39fab1926598c18177675992daaf8b8a9a4994a2ee2ccab18303b8c18de59859956b785096b11e4996e6c82eeb6b060a691e4996e29a2da142bc9262ee5b4b58a6b82655833f539504c7))))
(br 120
(br 103
(k 9 16 0x2f6a185acb115e9e85289353416b20d4318a08b5cc50c832bc344a08a18ef18ab5956a28ac85eaa21de31431c296778c528cbd14137539031c930b5ab255ca32f4282b599a9482f6acaa2be89caa258cbd95731a322bbab20a355c55cb1ab24c97d0bd9772aeac96306356b2b2c89852e2a897d53c17ac28c2971544bea829a8644bea9e09a95e5d55904a95eb3855aa2a08be8544930bdab226451afa5785e57d2acd15151f0d29a21a2a4817d33a59cab5ac991a23bc56422d791591325e57d50c5ac6898aa2851c5ec4ba8657ca7ab22866eaea90847866a9251455cbaabe0cd2ac31ca50812fa234bd5445245e8564b58972e6c6a8a08f116b88ac82ac8b2e625d7113e2bc8d1452ae146294abb5e09120d771472e61452bd6f2ae31a5d4a2aee2d6544abb5e3ea92be98a2b2244588588af5f432e4b8912f412e57c5882c64595f2c42ae3194930425ca3956be8fa2343044895f08b2b2588b896b28cbd23c3aa15ea2ab22f45246a4a8abec681823e88d5c415ea298d020d9f5145bcabb1a3ea92be98a9aa1214d296558a094b27e498be8515712faa094d030557535793bc09531c66ad60778fac694a30457aa20c709314a948528b79635ac995c4be8334bea8a54428ab39515357950c0abb1ab88c18c6ad65c55117126599031a2348f55ca8ae2848d94d525)
(k 9 16 0xa8959344a792e41cbd05654f2c64582fa5147d345770baa425449a94a29ea68484a2ab254507314564bb97927a0b1ad69aa3e2f231a5e551494c10bc8890a4ad6544a6a86634bc97d2ee5354318a3795a1433744d45c49a94929aa19125889f8a894d26a4389f94d1592c64b8de5e82348f18a13518a4baee2a26e89aa9a558628bd02865e5632ae4ba4abb8bc8c53061712b42b5831629294753415a15ab5a4a2f53f3bc10666cc39733dca38564b3a8a28a9284781bcc52b44eb0a1454954d25c28a219474fc0b393a23559292908545670aca8aa1a126e95e2e62d654457cb595a2d658a9251c197564ef14157ca88b19592a257c558bd4f45c4a88bfab29ab3a2a257d6704f95a2ac17aac94d0a0b425f45d4b7ab2af82f6408d92b455aa24d8a2951058c8b13a9085ad45244b11452eab5a9252ca69512c651cad17a77af206cae2a28b7963027cad5156b4a41712b545424c541ccb19f2e65046882848318a17917950cb3a8231468926b182d6564bea6a2e2564be93e4189c82fe6eab218d545394d41592fa51a6aa79451f40dd1125589b146a29a20a395a2f42a24e4ad295850be95a2f50716b14a6ea828f84e57514337417d514ef1fa57ca1a0e0ad61407d634ab2941467e9433754f0294dd5d414aac85789114aa4afa68a421635c4654a0866ae2a88a68a28a50ad50424d4d3bc2c657d411575349b5e429429551135534d90b194b24cb58a506158d294322b1926a6a52928a0829455aea0956755918512e2957d544156294cd8bfae6ac957139282af86e89701e49f5f45595a22415aca9592fa5c4bf94a2f55126c0558612b4668bd146a08aca52ba8374af1462c4568b5ae6a2a86052a92568bd02ac49b265dca516f12660afa0ad5dc2e256a0ea298a023cc118ab88c9ab22945acb88af96b41d51058c9b28e53cab2ee2a2838a38b7a9260afa3e8b589b033126479512f535424c7))
(br 110
(br 132
(k 9 15 0x304514a098e17d2b21d4c713e37c7d0c72cc1492825947d10624cb38b30f2a295e2e618d524a0afa17d282568b3514a333c2922ce5799e2821a25ad45067aae59c26c57a8ebe9666f91a15762c6383a8ab18e5984fc688565391d4559662e2524ac93902f5912454133c8d5b42bcb3824c910f259c5047133c304b39be175504b282924e4771aca093663abe04d97a14a5c4af0af59c59996083564b889b9460d61d49b0790752341444d83a8f24f8ab2ccdf0ad09137c0d659cad17a4b8b597d2960ad47cb3a9e2cc1ac418a0852c972aebe95a2cd8b28c1212947905b56b2fa2f5412442824891a15a0a38daa09223895e678b88a09222540d62057d2e2090afa5c4835acad07d1265285f491091294564b89a255824c438f22fe0ab14abe95f1ac599a24d98ea880a35d44c9452de2b85248717315121c2de484a2ae63195e14625cbd3dccb1490b8ae6a2865cb392e2ea595472cc2daa49826f8a88ba9652a2a48184711751465956b50459d4531d43)
(k 9 13 0x304a88638a89be15126c7e966a4826571063956162c58638df2cd49514344b296b0df23463863c638b337c2ccd126d3902cc309bea28c117b5040cf26545053cc74d5510b326a16b31d51505990ba86393aa08a88f2264af08d2cc5582f65799e31d411432a210e11a55863274df51460ab205ad512342a2a0a6a0bd8a350567099564498a55048d0a79225cc0972dacb922a0a6a5799e0acad65fc7d0b696530a488a150429e3e8d13f4c704895e0af33c594b69512cc8d0c715729a58c594a6b0e2acb33f418eb585b4b310e29e55b0e15e2ac27461c5592e598c118eb9a6a6fa728f80fd2ccdf6142a24d96b6542ea28ccb18e19619ec58578af8a531c67a860a531c67966688bd95f0af8ab19ecf8bab2a5982bccaad657c11ab58cf67d430ba9511fab58c2abec59bebe869c678514598f208d694550c71964eafa2f6326a1821cc719ea8aea688b997b2a20c9a86b98a8abeba85885d4b11663c8c11456157d37c0cf2855f53d591750d10df5d5594e521))
(br 155
(k 9 19 0x14630e83855ccd28a4e46ca9a1b25296e14a2bc2dd4d2ce718628af0c527c424909292dc1212725bace3158506295e14a5b925534df04e4aca36484d112911e92857d09109136294870de1091f458c58d092825b84a5212121aca360c0a6aee5b9a253c564a8a12159424a0936a3828c4245289d146c59a259c1bcbe89c9a24a417abea1262926638af045b061832525b82dd3928a4954d026d832dcc11f42b29a9492522fa6083b80791d4f728e378564b19ee319361095f43c906c282945ba72a698a18a2c49280c6be9672e42344245cc425ab5649a8c614951cac8568a34246f315850378f217d1bcac93518cc11acdf25c28c2dc5c55128a30a0f22954d4e4df02f5750c8abea6a72a79070564c753c159295851826fa421590a692628cd91825b829ac89b229a295592526f8126afaa228a48467459cb8a9aa88a55649498e929420a39351acdf0a798a06f94f1acb914f31521282494ef01acdf2525044d4a8826c793150960c53d4731c24a16e1c5091fa638b295924a778689250628fd136a38931dc212629351363f4928d627256453c5b8688c9a9e49a42494ef25d770142a89351fa6f8909de5c8a798a121212a38e32dc21cb189c947292149655510275591e444aa2848a8a4abf93d26c2429285f4c5424770a89214940f26289b4246b31c1b292939282212504928ee1363147e8d6149484ef1c6bb80c5172284ef53c9282845737d2106298e84b0a52837c68a7a0b1aca7780fabf8b95f4d11be1596343356553d211590628b72bea4afa1595bcb188f4d50914f090afaac93d159545253045645644c94f514a483154f1be2dc314b39a29c8565511515152553409d5d45657d29a13aa2816f1e4bf8a154559494545410a0ade2e657c26c418953222256f56417d0d64d8bd95f314791a2a8a126382754505c8bba92b2959484296ac8b9544ef41cab)
(br 160
(br 85
(k 9 15 0x11a5b4912ce5342ce2ceb798e7e89d04491a28c25cb191e0f72dee09430976142c610a25d77364b309141ccb02dd432fa5282b4369362345cc2344ea8a13a6c96e08d5249a9451592a25959351cb337c1125b82947926c294545070b12cc1121c4ad19a2c4777042941662947926d950b728cc709314a33a12ec58b69712fa614715442e4598488c7065922265a508b14626448a8a3e853c471b4b18715b462d51031c318fa1c5455f4ad4d41121f43895a1726696e16d1641b228c2a29aa8a3595a0b90be2dcd914628e2dccd23c16e669664699e84826a2dd792dab1833ccd1432f619a27a334cf3656366430a41c7915920e4485199529a05bd074f49d0cf2b4891352e49119a0c71b419a1b5630ad2da3358b33ca69b2a88ac94d0df1ee46858dc11632e40da344791222d69491a3656d0970ad10732eb99222b26c96e2f22e4614b1ab229a6caa20a31a22c65ccb5977146638f20ad254d93bd4549428a5ed731b25344e459d4504b91a54428a4489c96f244b70b73358505bada29659d51534df0a894525c57ca2aee2723654d3bc41cc293502cc52b0a534df1a21ddc117d1851a25355118529a9cb2a1be534a331c4246c8368b6959126bd8bb8345470a1172345732bc6c9092dc5d4ef0c5aca2caa78b29592bd355142126149aada535390e1ace20ea596b17b12e2b22845c8d151caf0c712e2fa1b2b886d26a345bd18b0ad4258553d5133d1f)
(br 80
(k 8 13 0x2ea2f4b881acb98de24d9958cc73f42cc9f8a58ef33c19a52d590335632cc56b4a534b69b217218520e6393a0c72cc57819e59b32448b933418e3359d15a0b7674665954f4a689fada6caa212e2746c89310e12e4792926c2746c96e63825cb1a52534172a88b196729a5ba7e6f85344998e1b2534b73bc2da948b916d3643bccd33d454949c819ec294d3346142e40cf335855657d0b91b217a2cc6784b8a519e2f4c76156d0ca8b73654d54425c2f42ea67a9e16e37c5792931c5b8af25c31cb315133d850f75dd6d04999e364544a30af9362a25b98ea6a7207799eac9510668a88f26784ea0e13659afa05b929614578b925c1e4b3175296326a899eb6816ebaada5454d5151f)
(k 9 15 0xaf8b285b8c759cb1a8a2b25d42729a97516e518c702e2a296eb38a531e2dca3aea10231cbd1851713862f57559d5109b19619e518c7595bd030ab395965d450d798b594a58c5ac69a8a58638cb19331667a9e316645635457d02f4914fcba9ab306b384aaca58d4508d0c28cb59cb2a8acb833cb2ae61a91455f56552c6acc5ac69a85d4b2ac6a18b19850c7594baabe17a09fb06599be1452b4cf0b395f61459ccf32c2c65686791e0e20da4d94a63aa2ce84782a8711361369488f31c2cec289f89f89fb0665c751472c6949666f8518f705e8b92dc0d9654b717259b066582b45e9962e428e59c4995a3583184b23ccf5b5090b1aca5640ad5e4b6ac6d2815a5b91206b126c79352e41126393a2da13626a568b91662dcccac653c09d6649a96e31c5c8bc9672da67b166caa211236459d970c19792fab19593bc0bb93a2bcb759cb1859ab2bd860d8f0c759c5c9592e2a881e418c678da5c8b3963126948d95b54549419e2cd090c582f64496ec294d37c136ca86cae215a26d5f29a2f4c717b19762c2f6b682b45e922bea9e02946359d8b0529352b45ea9e5185785c8ad53c2bebdb164999ea8864d652ce14f2ceb8aa20a32dc2cc33c5789a8f256aca0cf166b3aa21662755967459c2a284ae22a22a284828ca895a2347933d7d29a0c994d5ccb712932e2e4b318e16e0da2dc5c49a95a4189333d6d5141b4564a318e16e5444d4bd6f44d43bc67ccf5dc598638468b717a4d4cf64c372568638cf2f431c678b72442cc796156d0b318e63c5b95f17530e77863d8b18b15eb395f5454d4e51f)))
(br 80
(k 8 14 0x29a4d43bc7b92120e09095e7185349a9591dc7b98241cab3bc4e49093533c995e40c725c9c92119ebb85f5790c6867a3eb6a724d490b0aa78cb831d850af1662ad4d4e418eba9454a432e3f58529a10e264558cf11a0a56ccc78b996d5654d4e409d565850b1b0aa6a528f8564948b30bcaa22f62f6e69795657d1513f585484df01dc9b090b0e55cb32520b9252c294d066b0a5349b146438c294d2acdf0a695914d3049b0c68bd0632741dd4d304ab3bc0c696d534d9544534be8a5177135534d95e436411266460aeeb794d060aee35aa6b5616d17ac294d54452ab20448b3565454a4c705157d0d94d5791454a40ef3359919930aa285dccb96f2f26697d0cd1462bc8d485590409b20d9674614c8a9aac8ac8d94d55133d25)
(k 9 15 0xa8a124942ca9c92124a52818a84a8a2f2a8afa1510b891a5cd7d18b0da2356d4253506f85b4be98a8495ea38121634c892529437c7bb1e51d6506357918d545254d41255958b12553c62cdf2f2424a7aca1515952529431658d510b895a84a6a51ccf6bc0bcafa6894f514594b68754e45942fa77af20af98e33d7d344a7a4214a3340d924ca3ada1475b5a90baa92514694a2a6a1a54d4a2a9ebe8cd33c234628bc99720c33c294c532cf74240d89a54243dcd95e53504b88499ebea8a0cf424c68304ef2f690aca19a0cf69509066af631c334d96646745ed7d48465cbd8bc9dea2ab292aee2ca524be825c529473bd2126a0a319e3c8a28afa42be861ca39de3dc67916bc8a28c702358d19ab28c74848fa9e11a19e08d16626d594e42cc4d8fd4a51f06b09761c57c7e89b31c564a8a8e909be0cb8da4b82b59716d15abb8cd33c1664b9be26a03c98a4ba8a135294bbaf617d0dab68be95a334cf3dd091630cf11a15e3348f67419933425c77b2eac9290af8c716d565a55458b09b2cc09d56467b4a26a514779975f579495850be8a35e4544469a21666f8778cf2fa146304678af1452725d4a897d31cd105794630e51c8d37d1f0d902bcbcaf6ac96d514564594b68f218f62c31d591b2c888d5452553416528a13aac8beb0e9093215931c11ab28b29452a2332acafa909a22ca1455f428a3057d26c9aaf205ca6ac5aa206698ea887b99915e3bd450ef2a290ab292816d2a2bfab216d6a4a8a6a07712e26d9d09aa8abc8275453157d32c16d304564cd62c2da6088d19abb85648d12108d5157d0a39591b42e2629592356d2bccf42507))))))))
(vacT 122))))
(vacT 106))))))))
(vacT 151))))))),
(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(brp 117
(up
(br 99
(k 9 15 0x314544345894543148511d304304454708c129423a5b8e12d44544850d2e455cae8848474792652f07922a534f30a7a9a2ba8e982628ee2ce19554414ccba9ec985d50d55c0954348e9521515948e98a6089e8544c5594a09e65386294d2821152851100ee5aaea29aa89155ecc1a5e7788e816262982a683055d44423a2c4ac98a3bc5441212d2a791d314c15342a2a78ef44593034ebd9730689dec995aa68366b3aba544334284ef0c094e19a2f44aa9ea8b26888ce22a334cb866aa213129aba95104c4b14342125755915d52d1d304c50b5385570a894d17d4559304f4b51e5692ae5bc5bcbd95e16a3b5752143b42ea588b5474326a78b518a345152640ed53ca087154429a5089894f264c51de568a69788a8ed19a0a11a253cb157c2c4254bd1091af32eaf95129e568fe25e2a212a2c466a5286873a2a05894b5ecc994e0d15ec5399359ca7a9a629e64185a83c8a895d03c92aba982a68079475672eaa89154442ceba873d7b0ef15ad3a9a19a2a2529154446704c575142548334fb2f2a880ed5d40f2bab22438a71751dca92b417514a2551d2a4c155c22a27a5c8548544791fcad1dc1fcef4bcc3)
(br 134
(br 183
(k 9 15 0xe58795e5590694cdaba94ada129694c79790c50c53b5216541da5e466821d9b4c4395296443221a53152966d750bf96eacaae33616e1468e94116ac182ca5b5b11712ca4f5952821836c4a0aa2d285b55163dcf32a2d5692ea5e4ac8d89795442d254865abe5449f1511ca2d4c30615692a459cac9ca335416e45a4ac9650b4965474b6b6223a372acaf253c6244f9650c116a8eaba0cd1ca5b8b4952a090a2ea3943945a8439792dd5d2c511016a9f9510e116a3c8588334794748b29c0a764c6b490b3660c2a28e9590b52c56722c154484bc9165198a08712aca8fb2b4b706683c95211d22cb7095384a715d34423a53d692ba2caa895a888538345a916e5b4326a8a9eb285b96a252474950ed1622ea94829d8f1694851d314c104855f0628f23562dc7090e28da50234b51e2439790d115290b12ca9511151295d4c19595b4cb5844245d56d29e21253c10e28d511952c29085b5694a48d6b43b4529210c514a418655212845e418aac96d172ae894a1253cb10b113d3b4424305214a48d6245b41676d41c359cc8b26d496d544cab4a63c0d14248d0624d1235952b290aca10e2d2545790a796d594132cc8af2d5a5504f3)
(br 211
(k 9 14 0x18953416e32d59159312142d6853cb11e54d5d4564a68372bd99759c4242f45c8b1564b096e14d30cc517f2c2644cb8cbb662ce5fd7b57d754842dc2345b87f2e4518608b1384af8b1444798b72840a35654d3142be18a8eafe167315930c52123057b23e5188716e11628c670a31fc2ea31431458a3abf879abe4bb863185a828c589ca468729093841ca3054d1e6629a214d1892fa504f35ec624468848c119a618668e52fa424b6962bfa52ae85e5591a52ea2c5610508f162418aac93d2343843c5892da5886285196e8eaba060a9ac485754d4742ba504b094d69416e2c5111a5584304518b75358966d671ab57c199504a6ace16d4755d0b718a5b4ba8ba85b8c51e2aea9aacb069f85e5591791da8e8c30ed1bd2ba334baa3ab08564a5054b0a5d4ed0be91542453d89234a09e60a130c12a5757514a5e51d0a51caa0a220ed186b3859cba986b68315791755751d11f19323ebcab2a6aa22e632e2e694aea32e2e45eca75642bac884a5951294c5750b715d3155966c5345744394d0870a723ea6b36ac91a1f65740b7424aeada948564a753410eba86bc53aeabc814e949895d5094c4b10b099a27e584bc821c458a74c5975d42fa5e4a705d4cc9f62125d4bc9165b8cb65d5947557)
(br 225
(br 121
(k 8 13 0x1595ecba95125c458871410469411e44a95e21c5fc970468b712a2ca9097213f2a2b38b495d254c522c771460fe21c2d4688a89892b4a308d16515d2355f0b95448b17c4240ad4255f5745fc1a458952ba9511692ea2d5692ba11a5c9750bab1250abe2ba2e4ba8ba9152856d05e91528429ec9972a88ac81fd7f2ce73859cac94d4fc3f8ee629160baaca59c691671832ce62b122d2574454a12ea3156d1670e7b1250583544a31ac1212346710e16e544ba8c50cc195534c5057afeb495d005f425cf29eb3b2660d5122c0b6afe4bb661520baa12c9983545cf1aca7)
(k 9 16 0x14f0c1aa22cac98ce16957cb685388d13222cc55fc2a25b411c588993146b1cf29ca305d4aeafe4fc73c5fd3f59ca70b512a25cad09709f95d1952ba90afe2a24858312123a5656722c2fe379466296e0951323589f17b29e0ee0f2242a7858aba578a789f9692ba22cc529d7f10e2985084a8a70a114ec9aa21a2468ce1b2306a88989955ec29e264ae8d615d59cca94f25c4f8ca8a929d930a7a420af624608d95743ec4854f5a49fafe568304fb0c10d295d5fcba94e072ab22ba90afe2f22ba5a4fb0a7235830792ba2a25d4fb59cc522cb706295164c2344fca90ba9da3c82feaeb122c43626195d29eba8ae94f4542ba5a4e10e55b59528410a2b25a4e523412eb4823a7e54856567544d10a15749f9751751fc2b2c9af6bf846a9e0bd8de2c47f0690f24681a4d11da53c8511c2d2574a891a5d4344a795d2c4973146b057461a2a05a4af2355d1da264e50c329eba9420e515eb495d0e5544d117c5fc30634a5757f4fcb70caaea306a8b9e2f20dcaa22c49777c0f22a57518224257afe1312dad88b28aca2a5b59573d7b29ca35342c2332acafe34a5d5672be0a316ec197b2be1672da65cbf96e0af23a429c257de50a797964c5b45b5752be4757f0e115232e539460baafe2ce53a3a5bb722ea16a25595585690b90950a115a28ce538460cc997b15919a5b430453a3abf96e57d5d0a7979294728b694f5d45d428251adae78ba8284a360c6f16515a14f29c548cd2556154511))
(br 239
(k 9 13 0x17abaaa25b45a8a892923a6294613225c08e5fc632b42b45f18308b5fca72dc5745d5510b397b1fc498be058b064594e2ce5e414ec1ab21bcb098627c5e5a52da5ed954756919b2f660d5d060cc79975d4a7142a894619f1caae85487f16e9fafe8881e4a88c13ec17522d832f6538ba84fccdb76b382ea9f876aa2e7ae604fdb729cb733e175655cf60c25c418a719f78c312ca8655674841a2d8aa2e7af6518575ab12173c28c45b3e0d929d3f5fd4d0caab260c908c197f67c5e4c1847583655b70b3b3e60d5d17331e2c2e79835445ccb388e9515e4588cd9731792ba1b22a595162c1a9a2e61736559b58423458afe9f8cb92911d3b467c909511833369faf20cfb069faba0ad172af8534b496128c3c9212a44745a96e1611e428cc3315955d4cb10910929eba82dc59cb08e72a5754845ecc185ec8d18acfaba1792122beae96239c14d5b4acaea42433eb397f575891735053f0ba95a146628ce94d0c514ac491a0bd4842f452ab273941544f3)
(k 9 15 0x773cd672ae08b3cc32c79abe0c63122c42c4cb16e45aaecbb6619732dab0a329a02ce53a42535cf28ccf9e61752b2db9b355d7b011a4596e39e67ca35342dc27e5394688829ca3057d696dccf83145b8ee9f916798b485d5af1696dce78ce67c21c2be5aa225b421c518b15342c48eaea9f996c182851d0a89a2284c3072921344b111f02c4791ac4593f29cc50d996523a14e5e4b165c11653a9a13f29d612dc19728c32ebd8548836ccc994eab858859d5127eb0a9a568335991972f6ba8e50729423445911d2ea2dca76e431257cb52eab0ad20a716ed99834fc09516abfac219a394b1574146b38d5a9e0971462cb2e18531260c60ccb9935d4a929d514442a20a8932b28f2548b7019c4194ebd8a684695127ec48b1282c184848d16e314654a7aea175484a0a1211a504564a7acaa8b26518cf829d6927edb8175534a73145bb262fe20ccb85f1cf29c5bb66459e618965cae8ba95d5fc167544a31692ae5748b14156428c3c88e9c22cec4b2ac98ac85e48b1cab4829c8b5740bc94a4bacea88284438ad1622d453b5a1161fc5389765c0c55e476aca3caead98234b09462d2544ae82a46f1469f94e2f21ab19ccfad257429c4386f4fc8b60ccb85c3b)))))
(br 120
(k 9 16 0x1932d5711da5653d095474628334a5ada054942315292a2ba8be9ea2b25442a4b09515d42a253b4a0bd152508d15b45b4bfaba8eaae2ba2b210e25d5f1525451d0aba3a4f42d252cae96d4749e96a315611411952da59ca08b6a625e82da9492157c30cc52a27685e49889f3bc4f55f08b12e629ea0fa18127e54865db727e7796a0851422a56d0a91467784f88b13225c43abe0a58ca51aa25e810e5aabe544ed4757532c0af2f45a96d2346555f094aba4c4b0860a7a54418a2e55d042a625449091ac48312b697b2d429d75504ed3cc3141592ce848ef264a48c15f4314a08b0a427682b25a89f97b2ea5ead29e8424c2ab24f42f2ab8214c29f65e4caad20429f6b496f4f4255612a41792bc991a514252817a3b579132304a10bc97a65aeaa885ed792c216a32c3ecbc90ab49de8ea5e1812daba9951a23ec32cbc8ca8fb21430c4c95d1de329463042a43bca886510a5194e1865742a4518b10a713242af265aea14e52a3a14f4c41f6ba9513040a330cae8fb29eba94266830d5f2a229c302c285090a294689527682846894f2ba5e4c10b3abe15e29d6d32cf5055ca36540c10b13cc5eca35747dafe5cc5d4be99317d336aeaf2ac8ba8588cd4fc564588cd5a56d0648a91755e5510ed061aeabca9698822cb395e14e175654ae846a9e578ac9672c23c9461ab22c11659cc3162ba8af32d213154d)
(br 148
(k 8 12 0x2c4d105a8b13145baae05aaf2ac94b32c2ae668508c5195584af8658c1146314314cd5b57518111a5395f142314cd0182d29466295f4841962e55f0538d230cc55d55d3b42da5881095a48d282be818a469752c4564b51413356d3cc564a585b8c55d417aba9ca2ea909967a8ce9312be29619a1753346094216e5aaba88816e4a8c16745a8ba8b53ed6102bd7b2345a86696e79a7a0af97b564c50b6995314284ca8c50c55b4ed0ca98ab49521f60fb5d42845fcbc8ca2355d314769821da0579622357f08d1595ecb4b2a62a4202da5eca128cc365466c304c33b42bebe9752f605398a46862862aea50afeae99a2f23b45fd5d0aeab215e2a5953441e41958907930c5748d32c2e65e4baaae32a5e5690cdafa33ab48bf91a2fe61595574c53954d)
(br 92
(k 8 14 0xba8f22962ae7d8af9752da1e56769412e1fcbc96f5d4a1019aa8a9eba95d1090a916a335755b54101dcc13126284bc66adeb2a621415d46093f0ba8f316e6686596aae8ae8aeb5e0cfa82b4a620cdb2aba8ba8b52daa586185b57515ea0ad21755b4bd8e1575676ec2dc418e716a574302bf8cb52d110a0989234f31410cd16eca95d585670ed4c5a50ba9612f5214f425e32c60ace0f23122dcf302cedeaf6be8a58b3adeb682ceb7ada5ec77aea97a822de5f4234f30c0862adeb2a5e909ea0f32c2ae8235995940fb2ca234bd5842c2b68a517a574cb04697a08b19aba99279825eb38fb3242ce3ed6f594ad16505e88d4bca59215f4ae9320ca97a334b694229e5756705b867334fb4455115d070989575af0cc8b795e5d5950e1575674f411a428cb13204698a284b7167444a70bd07932c889860bd264798b3a222da1625e996a782dc628b13cc08d18a458992c4cb222ae8b083345b444fb56515)
(k 9 15 0x791f65684a8ca88b0ad16e57951315210b519a2a42b5090aeadaa08568244ad57c5485698a909da1415a4a595d0b494b27e5ab4a27eb29750c9aba33619ab9a7ecaa7a15a18a328a78fb212468654564b708d3cc4c98a15e424ad14ee182d45689798aca9090d5a9a5f45b5750c55454f1e417a538ad0a7a5e2b27998a7382b56d0c9ad25454f18315159c9e85a8ad2ae97b2a68a2a0b695a06d15eb69421750c499121ca15b52f0322cd983312b6a5e2f22845b4795d4cb5042841e4654a118a9785b479595310bc8f22ea5080a35454f5d4ae8624c19cd0a9325755b541084aca988a88658c557426265aca909da0b39792dcb51b21e4162334b70a5b8259ca142416a59cb75d466ada7982bc594be88b2dd672f217536250860ccda125d5675b52f0b72ca15a3345eaea9882dd652f20b1574f308b0ac8f2658f316ebaa427a82dcb6ace2849882f466aea3645646caba88866d952ba2ce6582bcbaace3ecb75841756559b07d8a08fb214b0b4ab4a5e2be29c15e1b8a72342eaae8baa825b9e69e85859529e2ae25e2f679879b2217a34561654344708c50f32ea64ada3063cd4f5444ec3ed6d0445992ea6c8538ad625954f42c25384c832466ada5cd7516d0bd57430d95444a1046ac21627992f3145841c5113ed594556f)))))))
(vacT 117))
(vacT 163))
(vacT 103)))
(vacT 145))⟩

theorem cube0 : ClosedP 1 [(145, true), (123, false), (103, true), (163, true), (117, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, true), (123, false), (103, true), (163, true), (117, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
