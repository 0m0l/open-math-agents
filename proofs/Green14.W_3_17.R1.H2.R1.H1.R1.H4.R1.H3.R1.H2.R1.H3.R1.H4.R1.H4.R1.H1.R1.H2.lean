import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, true), (106, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, true)] (rootT 1) :=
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
(brp 97
(vacF 97)
(brp 137
(vacF 137)
(brp 122
(vacF 122)
(brp 132
(vacF 132)
(brp 102
(vacF 102)
(up
(br 162
(br 82
(br 135
(br 111
(k 8 12 0x2961692cd6331c62cc2b6e17ed383f5692e65442ac5985b972166b4ac69b8314b996618c62cab59d6718e27c558b710e2da544b38598bf2dc31d4362c4dca1b3e16e1562a24cb522a22ad591674a5635bc58c55c8304b8d3ac62864390604196e55d632cdaf0972a218d10a2d48358c20c8759c05bae64590e0c72cc45ac63b89c859aa21724e535055aa22e6a1ace2f99e1622de156b19674dc2a24e48755ce304f8b755c2ae59825c9f16e39b6618a5444f88b0cf19c55855a6e16952cfd2e4a189493913262852c8333c5892e0b32142ac679292e2c68b12dd8b072ad2286ac96b67d97)
(k 9 17 0x60cb889909c8d65f84b89c8794d40914fc3cad20674b2aee16b27c871e53556408921c9d0871e5392ecfb09d041aee2b8b59672ca4b96f2e6c885341ac975dd693f49a9f6344a88b69591724a5412fc4a45a4ceb0611e25c558862da50c11a558bb96ecb8ce96716ec18ae6582cc2c4aca865b4265513441f4a193517d2d2a896d5ac07d265352ce2fa634c8aa25b54133ce50bb97615e58c7d0fb057ae22ac9496a102a093a2b45c45ccbbb2a50425d2915612e2ecbb89d3ed9703e8992745f96907d2bc5f4b8a4a0b48f2bb8b893a7d98a0ad5ac25d251912d2504b5996a8818d59c872ec1564b85d9632d65bcb732d433a40795dd4d0a18be1692b24d57527ebb92e16750cbb89c8ba92a9a90e0684ab5a4ac8b49591a2a89351c416b2ad392526282ce359395acfd31c169535251a22646346e8c6073534be9292e2040aeeb49713ec689393145645d4a6a729a8449410ab92e13f2ea949395ccfb3f4bf0892b22642fa535392a25c4614a69714a4c506accb9f65044cab216b564aba729a824ab38c7063ae2534895a42d47dab2a199e788b18af1355dc9b85f84685f9fab38b58505353222827eaee1fab38ee15e9bb9e2520dd2ed5109d15e16916d505772ecfd0fb2d69a8c603595e3ec0fb2ec6321c17c3325a4fb1dcfd5dc176bb857a822d45a42d2bb963504fd05d90e2bd514ddcb1511692521123a45c8990c6a885dd391729a94321cad05ac564fb4d45acfd10ebb93767ce3))
(br 146
(br 120
(k 8 13 0x5dcbb15e94857833c628b19debc8638b899ea88fac68684b48d91851a294b7a0d95e4284b8a52c695a0bfb4231c68ad22ee55d790fb5a5372e64d83a58d2ee629ee1792bc58c9b2fc5e4b886897124c559ee156b193663af61731692e2499ee129644bc9710449a25c56931c644b88ce9710b1685692f267a860c89792e26393f55c19e1565c4c73dd6905fb06b19de09b31c678bf0812e23c825cbf18d2ece91b217e31d695454d09b02acb89de5087b932bc87b84d92e2fc2ac5f9deb4818d4314d2d2628af0c52fc3142ee55d632fcef3a57d)
(br 125
(k 8 13 0x5a44c87344caae5a5710b68b759d290679de18b2dc4c8c296920cf75642dc2b4df14b2ae7782fa67ad22faab8b68db9ab0cf52d6953411abe85ed852d29e85b88d18aa6ab27b8615290ef33cad17e2d462af25a53f0b397d564b485b5291325688d6649114d0a6aeeb48bbab20b537c9b1de2f21022ad69314d916d15606cd692f66acc1a9abb9762fc2d45a54d0b896a5f9de2ae2045194d12e16f5dcbb0ab89b2d21695e4d5aeea69ee5b8f20990b709759d2961416e37d6719555d99074899634b68cc8df18ab38634bdb926ad4d5c49d)
(k 9 13 0xbb829a62aee2dce91be31c3a4628b88a35dc2c63598e7785ecbf17717750ce312917d19ece867afaaca865b4684a190e11a5b46332c2fa332aca865b4cf2842ee26c46af62d2b69567b826cf70a6ad2b68be94d18e2ac2fab4b2ea185a4a1252629be1223646f8c7025c67b06be96a29a19e13a948c61793325a49760cbf045891684d9122f49990c7a52c29eeb4830a7b9975ec32e5a59d2faccab217918e5dd7d2b2b195677a9619e1beb38ad31a09716e5f8af0b196e6f8156b1a9a30a5a43645a4a792ea693638229ad78b496b6748d3dd7b02cad22c665cb3a522e42d2bb8b738c142e08689296745c5793dc6cada0ab095284d90364ad2dce30156358975b4a68f216b6345596d364f70d58b8b1a4e8b1967534e95440b7196ce8b205d2242b59912a50860d692e21992d2469123a4b501f4972dc2dc5f9462d214b21c55afa5b4b50a89635b45687b951534c71e42d65cc5ab1a2ac18e4aa9a5b4d93bd4109d16337c7b8ac9691832b22d2b89be2ae5bb2e1692e26280b2b495e58cdf179055afa5c4a6ad20b52ec558264931566393605d8ab26d69234f75ec2e21b4970a697e2dc569c6364638234c198d2ec18a5598e7b85a489172167534d937d5105c4a68b555c5045a9710d98f2beac6bc85a84e8972fc60ca69772dce90b19732e231977031c71b26b194b2ee4382d4bbb2617d1c6c997758ca59562f25f4b9977535590ab0c52b4b88b89833429e8638a5b0614b3dcbb9632acb8afa0518f25ddbd18e18e2c4f7535693bd37)))
(br 138
(k 9 15 0x29a2dacc86295ebb8c753c31cbb9a23065bc6296718e6f80c75a4ab17e778e305c4b69de1715b4a10ac9ee1d2564ef5f455ce32d5a30af18a2fc5f426ab68c18ab96d5c57d2d460ca697d306564b89572d4cf1972ac8b3bc4d42e48b1652b20ef2dac1afa5c4b50b50992b4396564c1a6a2047d284f70778b196d13a2bd352d41de688a10ef132bb90e2e2ab82ac4c9712d4f738d7904bafa2fa5f8cb8d5ae22ca31cbbb0609710e0ee55883284594ab97122c6645cafa679de17d2dabc97116d01f4974d4bd96d0e918a2e4ef5f465c5a4ef2da4595607d5f4b88ad19926a5c56d284f705a4ab15a23c2345595e7b815e658b92ac5f90e71a9ea581b29eae216e9c8b8969272ca818a55855c972dcef09a8b8a425a4ef26abe8fa2742759d2d438c5a84d4bd89b2a25d8c73dc995e41727b8e305f8b95e4749de2d226a1de4d5a50c7284b4af226a1427b8ef05fa6a3bce9644ad09a89a9767b85185a956778b48448d93bcc71f42a20e9535691694e5c10c18ab1427b85588b3bc5f4508611325faf262a9e1c60ab17d2e57916a0fa15131c458bf12ea693d5a4ef34427a315691b213d18ab483e8ad18a6c8579691ee54425c509161392a25a47d2ce7182dc5a88d1f416ec59422d262936c18a21422e26c9511124e4236bd9731c61367bad21461b26289c97e15a7346291a13622ca160d4d0c509c97ebe89b13d2845a93227a2f2ce84e4b496a3e82f2be84dad24b8b491a628c618e20c458af1672d25442249b2c6598b499d27a2c8c889c8ba15e545211f4ab37d37)
(br 141
(br 160
(k 9 14 0x2ac2643c96abe8a11bc284c73dc156a382d45f1427b9be19e2ac598a133d37252564b497e728af059a6e47c6786144dad22e2a795951cdf0b91595f42e4a13dc8d0cb89ca3e3645a46c8ab51cdf07d9161f62f8ab17730a5a4a13dc0dae08d10795c433c7b9b234a635390d099e65c33c57a8e3dd692356d0364e315a2757915961419e47cdf1631636dc6bd7738d8b0c29ca1856dc9b91f0ad30a4dd4737c0418fab1b5e29a614b98be7baf61bd15e5697d0cf1292e23658d1cd12a332ce91a1062cd8b1f647ce52e256acacb8d999b06ed771367db061a5352b88e55945dc9fa9a07197edbac6b696e16e15e3754703524ca9e578b70af16eb1a6e1361b2a78234a690a12a6c9422d6599be29a0af58cb5b3a1ba2d2534791b23e91f09533a5a4b6846b0a374a13dc1ba5d8b306eae21b4cb1852fce9544b49992e4c28e91225e43ecd90c5b322545cc2dd8b5a4c285dcb5b0a5cc25c5bb16ac8948a89631e46c95ace816599059675992ac9f8cf704b50509722d4e50678c72844fc679372d4d90cc9723325e4911d215616e31c679426c95a06cae2cc985048aca948c59855648d6342445a8c19715a45ec6ad7707d17727d790a10d62d660c678ab1f5691e41964b8b496a74afa19730618b32e60da52c667ad21d560c544b48b52e45c4795e42ee18ec5ae22c6729b24a56d18b2f65c4b997705b8c71647284a8d49a139452cbb94618b6bca799f2ee638f2b4860c614d4ae6b68675735a5290cb0a11565b8c73654d3bc132284af0559290891423ed833bc5d826e4f9423ece32dc4a427e7196e26412a3c8891329b97e0a116926c51b0610e2ee558d61792fcc5897142498142674896643425b4895a4dd31cfd)
(br 155
(k 9 14 0xb2874ae20ab3bd5902bce32dc4d82d2ce8d619d5a47d055ae2564b49d277b2a05a47d2d4e32a23dc6282dc558fa314ef3440e52fc7b830a3597e77b16171171534bf0a689924c5598e5082d25dcab3bce91510e0a9a61455ad22d29c8b2a9262a9e0c58ae65ccead2524ac92e55cb896e2ca14f64cbdad25645dcab96e779f60b722c5941f4508fb18ab49361661835a4ef18b15e26d51059af63bc9f0e328e5bae21362cc8d5a49c84d9de2ce5ed5105098a0911b26291a4f859d472dd4d04daa24c82f82bcf720c5cc2d46295160c2fa5a8b104698322ca898a7b93616e718c62d23742d2a38509de17b51cb72a259dc50b70cbad2564ef164292c185716e1422cd510a7b2e2cc7b9475ecb391a559be18f5c4ac877aee1712d4654d0b3a4e8685211b2284292d09951e460cca81e595675692b45dc6f8d59773147155119316971460cd3b5632a69d773bd7d02d24db066f8f706bd6937d7b0ca9a933ab497d356a883446cad25f41565dd4f1e4ef5340a6a9e5f8b738c60c5581e4b4869255952ca06ca9e4a9855342dc58c8b684ef3f579)
(br 125
(k 9 15 0xb5694a68b333c59cab97e31659c5254f37c0be96a7b89d37c9b017c792fa7b82d49d1b26f8bf040b3253433c5f8685995f434267aaea4837d6729203dce31e56b28ed29734a42d4949490df14d33c5d9b2b891ab684e58b2ee39a2d4beaca55cb4851db32d22b25c43dd695dd7b1712921b75249cafa2922fa9cb360f732ebbad2b685089c91a27452467559252388811592922247d6649c8b69495a4b50b8aae09d26c4184e8c28955345f3dc79694b704892e2525a455cb49c65b8b38b8aae10e4a4b492e5f9fa13e06310e4d96a0f75a4594a49690b296965c7b9775c43dcbbab25a9560ee24c25cb90a792e1dc2f8931165a99e12660cbe85acbe926ab97e1693dc67825d771652d210eb585a8573062749b116c5975292b98bb94d17729a7b99719eab96e7785b85b8cf55c2dc2ee52da12841e5a50a79ab0cf5dc915f5790d49795f45b8d28dd2fa2dd6504f8b73dd6b053cbb25c6f8b759d390a134a0c2a9ab69672ca3ca521a531a37c5991a0797345085ccbd967365a553411a0f76ccbba9a48afaac85b8f705b9de33d770c199737c5f825d9728e5dccf52c37cdd5a4c5)
(k 8 14 0x3bc1c66f85ac6ad4f3bcc771c37c2dc7e96231d67060cc69be59539069d93594aba921992923a49b2d63f57104d9a22a22fc638fd18ab584189762d6d1bc628973dc638cf17e2ad4f05f91a0b32344d90a2d4629beb484c8bf18e37c3445a4df2341e42cea7ad24e44dada0f20f255d4914f3a5510b48c2a725254f1be62831c524bf53cfd5f4dd0b92d260c5585098e2fa1ee51d6937c5c46894f1491475c451d6937c8d0459ee2fc6a42ac67afa08b33da153c6884589f10618cdf314306be83446fb4a5a41a153c970c7a9e7b9165dc1d25e54f1be08d25cd15f4ab0ab0f737c19e5e57d0559b22ee63ae2a79420b19695f5831852da17938d775c433a4683c9692eebe8718a10bb8f2beada6796a77818ea49690c75c54f3f54b))))
(br 143
(br 125
(k 9 14 0x5f85fab22dc5dd6f1b307e94d18cbf10e33c534b759c2f236428e5bb9eb696f0b716618a5f80c64cb0a0c2a725c5a5534c99beb38645850c2a72a68871321de3643a42ccd96f57155c9d059c439793c429a319b24b82b25a8ab818cbb21cf114d2ae25cd94d4cf0b98bb818c8759c973f4bf16e1720a126d4b05aab2d984cb522257114d2824d5792b21912dd2918412ecb8b72ce9c812a398971365094116a6c9be0cf52c5645ccbfa9aa397709355cef5d4534b68272be99155cb68c659c3069c894af6306535351672ee2724b9730c8ace949fa5f80c65f8b928c599be087224ef087028cd0ace9c94960c0418bb6ccd098b59caba72a685cd650598836ccc1ace9496e728535592ca2ae0812da2b56f0cdae2565575dc66c5dc17155c9d26c2aec5946b9a9a5b831643a9e5bc4f9730caaae15918d7704389b5cd4d2dc534b88b796e26c70cb78c62f84d5392b22de53d850b6af25657715716d5cd4d5f4bb0c517d0bcaae5b8ab53426c508ab96f2dc564285393158537cf7)
(k 9 16 0x31418a1463189a9564882bd95352614ba8c5485590a30fd2b2558628a168d3937c18c749392922a2193544baa920aa342628cf0cb2347ea72a78d104e8c52a269d7b2863144c84c94d68c2bc518ab6549116aac82655152458ccf8468fd18ab98418bd96d2ad4f1732c62ada34e4df5f418e7e8b18678cb53cc514f1a21666f9562b25249c83dc14633d853bcb51fabc82acef1ee374d10cf16a2fc5c8394cf92e518b3136ac9491325d44d8b92c61727b9561562d4c28cf5e4df0cf2925e469ccb9a12925e5852e2a7afa2da15933cef14329a3bcb68fd5e40964b89b16615e58c7b9566f8b19791791be3946cb421b2b8a9e50a9605599331c67a861362b45d8cf17ea885f9fa2c60cf374a111a0ef5657d09b15929277b2a2e217158c678ef5f5792ce5a8ac85655137431cad0c717e0fa234cf0acaf62d5492f226426c62a72be9a22c62863f57108d15111a2e29a9ba12e1325c4bf3f59117115609721c272b19792ce5598e0fd614bb8b898325c272524c51325697e2f226a314bca7211a5c54933d7d53cf101ee6ad855f4caab25942b2156578d937c4e46c9ca0c2956ac8b91b27b91a0d95d417c509ee12237a9c8b91b20598bf196c885f8a16a53939412e364cb17d2ecf72356d05f8ab274196b39651763c8d909b0ab2cc29a508ad2bc30a4e8c2ada5357537c30aac94d3dc60c67929043b060f2364cf252b394d394b70142579753757307904c95e6f89c9ca3dd650d2af205d9d2364f15c41be5c82fd830419be678ab4e464cd95b54f4d41856f4ad0b91b2b68ac8e9374264749910c9b2a69c364df0bf3a59d0364df1d2568dd6f461472ada0d99b2264df0cb3a54d59c33c33c5791a2ac5c4b70ab19b61467af6a385f8d91bd2faec837ab8965374b6b5231a5f4b6af2a7aa22e663461467afa1722ac5a89159429ab985ca96b69513bd41))
(k 9 13 0x58ca680c247b825e56d3dc0f725d653bc02ed6b564b391ace82e2525792d6a18ef6340c51b57916718a68a9a17112aa0858cc717eb59fa7883dd952e219550cb51a214732e59c5c4ca98a50d59197306a49be0b19d25a8df1972ce578611ee6f91a1d2a885a8cab822e632e5bd492ce6f82d4cb3a5435f428e4b8bf199033d592cacb95e6f86f86798509d5e458c4e9a237d7d0438cf5f45591629e37ca694277a9615153c5a818cc505098a2dc4c95e0dd51c139374c50ad2dd975d45f4468b895a132c28dd544df0df11a142628c28dd544f70bcb4229e1726fae21592d4594b88e92b5ad0508b19712354f0b8959234509bec68558c294902dd931f46ad855e4b505aaf21566555907d524d118537d7d3bd370374a6aae5bc4b97e2ac1a26791a08b19e2fd6b1a232a5354f3145e4ac94d29e17d564b78b50ad5e4a78bead663852d7d0be94d345a32d653cbc99ea18b196b35a17153cac96b6341d25a8ac9793445256b5f4564c894f534ef3c521))))))
(br 92
(br 126
(k 8 12 0x5bace0d15dc344b745416b24c8b41c5a4838c1a2a41ca38a39a2559de22a718b31bea581634d51520e17e1512ca3e9566881264b90e60d4f3bc29eb49791350beb0a4c8d1179142a7a2a718ab85957912e2145fb062ad692bc09b1325f8c616e4d4ab58c2dc558409363225e4be9854d55137d370930214b328c2ca2eeab92651c972dc4fcb497e0c8b76b882acd95e4be88905ccbb96e4b8d90ab37cb347cfb068893024cc192e439f65f8578ab93e21c5ac43b9608713ebb8b4a6ecf9c615160cab852c9713e55cb18b72cc6644d57908117930a9a97d545150b19620b758ca890a09765cb188752d6937d0f)
(br 158
(k 7 10 0x16137c8d1150e91be9296e24a8386ccb316562c28e6f8b49715f4df26c49465cb78b8a8e6f96ebd8372ca9714945c4508b4ab25f4df54441c2ace93bd37059cdf33c50c65cb6842aa26f91a1a22e62a265d8b0972e6598cba866f8e92dd0f)
(br 182
(k 9 15 0xd111537c16e6f8e549459c719071ca3bd7d05b9be26c77a521632f27b812e3e96e13665cb38488d92dcdf1a10a7b1e58c50b820dabc9ee1612345b9c692816e544ef1be4b80d6679562fc51c3bc7d25d790558bf54413643929614b88ba4b84699e50812e469be38c4d9668d812e2d48741c5d45dd733bc5cc2acb9aee7b8b312917304695e544831352accf37d1f50450c0da6657d2e251c688bca6a15ea19c609717933c5d17719e26c9314118a5e5473dc28e5586790758c5dc50d4f08128e6890e26a1835f4a39a25c5793bc2acc285f59728eb48c29991a234e8f84b9572042354726a679bea5837c7296e0bb60c2ae778b324c18362cbbace55cb70b39bea392e0bf24cb59474fc2045a8b70bb16a3645baee1a2050b42408ba2342ac6d21422c4994752ccf03c96e0e56843957d0b49ee5dc2ee21c7d394b725c5dc505a12e21762fd6b4fc664368810be8da204b51b267a4a0b73947787baf22e24a44382dce55dc2526f8e5684b304d4d95e44385d4a89062fa2345b9566f99e8f9f604995a5b835825d9727c59cab1832c61564a56f2dc0d12d6b19062ce25c6717d54427c558a112e21c5b88d22ccf37c0af2ae9a99e4a42c66796710e5dccf89a8d12b48d38d0f)
(br 190
(k 9 15 0xaf05aa867b83ec559412444d4b537c16347cb53bc1be6788f94159cab892ad215623e3ec9296ebd81066f99e5a551037ccf52c7da8621e9a84991f3bc9711f2862a22dce91ee3bd07092a4207750cb50a395e2d4b30b526a8a8b18cf23e5a45a445847b0a8a8a1a0e7785a49b29647c49521090a4a6785049b8f22865aa0e17b4945a8a78a19694954b454f70b319e0358c61dc62b0a23e0d61dd4b33c911472d22cc2bc7b99e5a80c52a2d683195112ecb9364d53713543d1537c8d0469be3bc05524cbb0cb96e1967793521c394628bd8c53dc77956bb821d4328e2dc484558b72d66f85049290f2dca89ca598b1848862a966f852d4318a9285a8468b1922544df43ccf1510a89412ec5b9ee33c7485a9de8387b8579c631428c688e6822d355e4b53bc13565ca89be38c2ac4b94f16a16a25c559be1562d4d13bd3709a9c60c522cb19be5445ba1e8a8fa0af52c4d46282bcdf1eeb98ef4dc23e4d4a188d2ec6f85d8f75c41ee5d8628b49de4d4df1350bca2ad39672a25fb064b83bcbf41c25c5f8b50972344d84d4972a241c632d61961becd8630e90971be7b932d38ef11a4d4a88c54dca38b49510fb51cb303bc6fa2ab283bd4b28eb492ec189a94318a1be544b320eb893e16a43c23e3184b8bf1f64daa210722a3180d64b9be4da6a1f616a1be5f96b1f6dc812e5fa2ac19de438a89351430af08faf650d6337ca8832c37c7d92ebd9ee4682bc7b9352866f95126c6282c4bb94b23e5a4970b52a20fa2c45e54b2d67ba2a779561773ec16aa197b52c15e8f858d1f16343d3505792e0af6356703196a7ba8608343cc537c21e2b5671770b51f6aba6a51ca89c61563ec0fa4f8b18f72ac58cb491f242504972d4ef33c6d)
(br 198
(k 9 14 0xab09b2a24d53753c4d44d50f37c1225b8ef2a216e879f60b8a9643d430812d6778ab8b1af25c5352d42ee33ccb96e1b22f29f98520e47c4daa20933ec8f9073bc10e37d652a243d3550410e2ce578a196a878b71514dc28245822d4b13746c8391f2d4ef0cf1c60b55c54f13249420e5091f50454492907165455373dc25c30aac93533c2cc9282dccf2a28fa8218a59c59818c8126a8aa6e036a421432e68a9676648b16b58ca8a1e6f85ac5b9222ec5a85b8ac93516e43b7612e2dd3706d26a08dab2368b71024d4cf27e6f812e429be2f65a9667d91a0c61352448d06791520e77841cb8af24945dc8ab22a193528417910eac9713bc41c92a862b25e5352d45449a8a785851537c8d0b30234559deb2935455910ef26a564b54dc6442b24a4b71764b8628644949ca5b96605090a2d4871b218a54431b224a4b29712dc59cc8ab25ac5453537ccf0c8aa23bc92a7e7d8498cf015ebb99e718cb96b37d350ac9394d4a891a0c196f2c68a9be1291bec89ca5b8c543c33c59819e7b93720e31aa20599ca7d8f70f733c13f20e72889595970bcad658d512dc21e7290719e15a71a6a19725c2d43699e47c25c2ad772d65ccbca7e41cef5047d)
(k 8 13 0x1b211f3946f92e07d5946fa6e43c09310672aee26cfb04b9be3ec584a599e454b49be1f67b91a08f92e33d410df1369b8395771367d96ebd82ee3e8b997747c83a820b5204504504b51bea3a961262ac2ac2ac718975dc7d11e9b816ebb9260971224999e03192e5b8cf47cfb3bc0b896a4089352c2f216eb0b2a87a860cf5042d220416962d9926edcb2ab082dc970df4dc7d936a887d90f1691f64948f82dcfb26d7b04d94b64543008725d773ec8796e26dc107d8da37220e47d712d43eca5b0a26e52c7db2211f3edc13bc4dc8784dc9b21ec8812e7d936b4aa214f1f63c88796a9a82d53516e10e4dcb484dcc7af6a59ee0b8a964dcb496a77822a5a46b14b26a679222ca63cb896b0a5b325a54726a5a9be1712d4d9235ad))))))
(br 77
(br 125
(k 9 14 0x30a7e828c8d1222c25249d1fa5b8338bf1de2dd93021c559be5a855c632ec654b897e2ae5b8564ab96e17d18c5b97e25217d16ec58c65daee4b80cebb8972fc25c13a4a54719b55cb78de1752a2428ca9712de2ac9493a5b9be598318ad14232631a6acf71751755cc3a444b6e6ad4707eb1664c2e25d48912ecdaae5b83266caee2dc5f49a86caea0fd2cac5993545572fc5d47b9730f72ae12e1b2abb16318569265d855c4b97e27c1292754705ba8eb995737cb353418b24cd9a7e0c64b8bf8bfaf65ccc184089508112ab99692c2409591b444b6615709f5ec8124d4d0ac8970975ecb6aee1761269faae5f820d5904e8975dcab97e2b4ef055d3f3145984fcb3204be8b516f32e2ac598b5564df16f1a160cb88b09695dc6acdb8cbb0a60c5e4ac9575dc970e92520be25c1295cc5f1773164b9ee488779732e204093a244f71762f85dcc59ee55c5d92e3ca9a0ab9d24e9665ba4a047d732ae4b84899135ebb8315775cccb92e17b6ccc5973224f72dc3dccb99316e16a2dc16ea6828ea696e688534b496e94b66bd9be09d53429a4496e1b22dcb30a69513dc21ca697e2dcbb24c05f6fc5a57d2d4316ab8b48cb92e2eea6ae65b80b6aeed9a9e2b25b5732ae7b832e4b94d5ccb72ec6304086f5cc2f25a43c9733dc2ee18a525e739eb98d7a8e4b85dd692ca4496e12e1975cc1125a54d12ea396e2d25a9be1a725cbf60c5dc1de2fd4f64c5942dd4760c16937c5ba8e17d28e5a8bf53d7b0b28112d79ee65d692dc47c2dcf7565732ad1b)
(br 120
(k 9 16 0xc78a69695e458d411772ae32a5c5691690caad25e45e45e5695348303dc63a9ab49a210729a5d8b486886d534bf1632f2584b48ef20c68a9a63926d98ab9692f22f22f249ac20176bd94b3dd575e44dcc8ae22f62fcbf8c597b5c415e2b4f73443dc638af1a24985785ecbf9832ec5fcd13dc62d3f20569535a104b8c68ad0a31622ad4d1b4f713e09758c66d6f41c2d2a886894f0931b43457b0810da34551534bf0bb828cf75348389732c5345097e77b1e06d5c4bc96901bc638bf20cb98da5d8d10559831a2b182ec5f8d2b495725c0c51a4cbad283afa9283dcab9975f42f67b9571bc31c5f8af0be9767baee1a12e23782e2cb9d24e4b5195195564d13746546544a58f2fa1622b5a158c2fa3eab2838b098f036b2255ce93420c7342ac9830ce97b565293442aed08568bf17b2ec8153d4d48406d5f45f48d2d4234b9a820d1282564509930558d158cac94f5f4975dc0fa2b45f8b19fa2d5790be8ad5bd4141d1f)
(br 110
(k 8 14 0x638bf1592c22d2275850990f25a57165417d50c5a5952e260c6f1265d9ee17d544c70a89712d23597e688a385f5970c634412e748b88875a49b9767b8344992d22a228487156638bf53c54416132eb9932cc8cb8bf0c50f732e31ae6ac83149a9835cc2cac18f70d165d7d4e42047b8a39713f42c4408c565c15a3488916268ad26f83c8565432a26894f0ca97d2d4e917d0cb8921a4534be8348b1654d15649c9be908a38a08d11d25f814f16a378c6508c5053cab5f4408a78c6cb8d10b48e930628246aa2314bb3dc5045a821c4ca9e1fa285410a6899166a89a24985a4689fa5598e13728ec18c1a7e65c046b3ac1947344166a3b2e5581ee688d63146337d1b)
(br 155
(k 9 14 0xfa33a9288f09ca363643c89c8d92d227a2a41c1f458c8d86c93ac192e5a84484488a96a3e88f092bce5083e8a119c534cbaae3b65dc55db30bc9690ae3e8d99632858325cb718312613a2d460ca6b3a255790c19692d42d4a0b0a0a3274488fd5e460c24cc196a5059d044ab25a42745aaf26b5251ac29a5a5830c193a535b304eb0a2d492b5a30a35624cc1a9e504fd284bf0a49695dc449470b528e1a22d58321c58c1f468b0651cab0caac61a22d51505aa7a448a08d109d4954d24cc704c9661622d51508a9695cca79561352d41624b98a318b08bca9a58c0fd18ab19614e5150448c558cb716265c344cb9123151b02fac59a2b19514956909f1421621fa4fad2454a12d22d4234b495629a5a458cb4a2a31afa1329a886c18364b31a117d345210bc932224545690b8ac66ca2ab784e84c8892d411a8a89731406353455ae65a42cd630558992cc18d155bc1f72cd7b1693142d2d09021665a4264b4a2abe93560dad1690235855f44093560cfd1ac32e2fa689660b4b662d269cab5ecc1a3611a30618a60d5115eb48b09713651551cdf0929975a40b28388920c5e4ac93a0518b118c9703646325c8a91a0895a48a96a0a692ebc8c506292e0b8ad25a8c5454a68de689be24a2b25a47511507d3368394229a29a8383659116ad695663812ebcbb61592345f57b18a4d5630b1a2a18ab494d6ac53c11aa88bca6ab197372c0b4925242bd9511bc4392e1695f45a57b09c92e534b49253148d02149713ebca6ac182d25654d234932ecf7)
(br 160
(k 9 16 0xca97e5a49f99712e27e5086384bb2e2186886898e3581564baf21975a49f9422f659a8e18e5dc3065b84a956a68bb98b4fc27e5a824444b060b72d4c18ae4b8fa1fa18e28c5aaee32e16952cb1b064b84a47eb06a686cd832ee5653f28416d29a5dc8912e638d67781731563eac65b836665d6d675690a7afa1a2b685b45baf21562d4b6b062da949972dc5d8fa2857717916e13a50b0a4b8948b706b1562dc183344b71762ac7d25d4d3dc2e260c9705592e4fc5d8fa2b418ea88598ee4e9d21632de6382fa5644092e5f8564ab17606d5349331d7b32e29a2d42eeb194d2a24e8d92dc09496e5993f5bc4b85cc4b8d92dd8304baf227e50b2e6f858cb9b3a2da3a45b59d5dc33665d6d19729ebb8948bc8e9142658b99762dd8525c2dab19514fc1731e4c716e3642ec658b115619b77c4796e4ba9a7b85a8a5ada058d9d2d48d2dabb8cb8c196d52c252c79d705bb062ac68b6e16a2c4558b765d691ab0ab16a364f70b6b0617e358f2bb92e0b71ee31c12a2c4f725c79534684498c18c1b6e62ccb8488a316a29a6caee5ba7e77a4a08d2b2252c696d2dcc980f2544c751ccb8a59de0ab53cf70448b765c949be0be8ab53cf717e1616accf9debb92e2da54434eba82acc767c28d4b3bd4d19b2e652cb78a88b734451d292cd1f05b9515bcb18274b726a5f832e4d45a56d66cd594b5bc36425d512dab19ee3f41ee6acc5a9651c2fd633bd07)
(k 9 15 0x9f96a53c6388a9075e420e928b528431ca78d62b220438e49563040aa24fcb9ade5b9be0c55349e85b86d0b7535253a425c1b44b95e20e26abf883ad25f8a692505a92647858caca4a9498e1252b423e51c8714760cb504496a638cb88a90719723e3baee8d9630f28a9075f4b51690975dca3825d7d31cd10359971e420ebf88d275252ac20e0c72fa4957720e0975dc83b66d58d612e24abbb065f9de159454838c89772d211a8a9070f2be8564d68da928b4860d15112a783788712e9289484696925225d9b09491a5a58306d1a25c59b252224c1ad21dc87037ad21713bcb9a2a3196a1152d2a782351512e5a82646d1b209d12225d5923441c63d855a5252accb044a9e17d2b2b49ad17b4a5250ac9691a23a9071121075f449a4a5a8b48265ad4545e45a52541ca131cf7022d5712e06b25cab2345185583782d46b07524a448c52345192ec2865c9718a51cb6825d970b50cb96a2ac973dd255a423e12951cab966378b490e16606b31ca3ad2558519692fd4d37d4b))))))
(br 120
(k 9 16 0x41820c4c8fa234632d624c11a31a6e1511f46295607118a3e88d1692ee11a4995a4b8a19352a20be92e9298aa682a25f4b48dea7846ad62e6a09ba24a5ac494102928d12654d08f9326e85349929247c0932d6bca4a2f6838a7a3e3195a20e17b272429a2102093204730e92f24a57b494a780815e47918c0e24988122c07325245a0e3794f2b46e98a14f2d66ea6a2e624c59c9716b12e156b9a0e20e1732ee25d7d1266894f47cfd2fc16750c0fa3588713287ad60a6ab25a4713441ac2656b09929e8f9fa26a3f45ac9f1590835ac9a8be9430853141bcb59fa4d46b16b0c55649aae6558a69670c513518a6e8b19facf9268398e0b397619b50ca89733dca3a9a4d45cca79350c523ea3839e2997b1f57709288159c8f94111a47d6728ea893505359f2ee7b96750c242568b4a9e16760c94a4a628de23e11aa193521c14326a3e8e231407910e3e87127c3b91a5592e1675ac4a4b4a4a0fa5341f45e54d28e4c823e318d12e2bc9492b42644095929246aa21b31bc5cc6308d13e0c64a48b156b58558b88ab5a494a4a6284c949087234a6a6a838b58be9472825651f16b056471264d1292a88564d116953c5f465d7121e2ac4cad6a183182ad7d2d2a798a28253cb18b5a1e9a9ba65853cb096347ca684c8b54844f425ca39ba5e45aca7925284196879320cead647d5929246aa229e132928bc840a4a5085a4ac979244419a216b1711ca5089503c869132be9a2ac817d43c715ac1a4632045f4931f468c16231d694953d0838ab2ceac8830544d1565a30cb9212e6ac9495aca79ba1252924085cc4a8815ad5912646a8616b1f429e51c7d2c68f8ac9392921a9292a7afa159272b591a508282b9ab258c132b8a9e15919720c9cad6879ba535351492b229e524ac8ac97958c2d6bcae651d7d07114722ca78b4a4a4683e921374093484d129e08b204499294954d314cf)
(br 110
(k 9 15 0x47d4f048a72a088a8cba924e4df0908fa23ea788fa820992d665cb304bab20b8b2eac89951ccf37d7b0be96b24450847cdf5640a12ceb4a9e2b2688f20fa21443cac9c622a41c8f97e32c9905f54f2825f8564a09422444c996748a78d10cead221e5f4d11be505590ce98524451d7d11b0d163cb2bba675472b29b90f26443c28ebe9322d25f54f04f89361437b562549d504e91c437cb5818cdf2d64885f47d142a4859c8fa9e5647915935221e4286d12a14f2de5ad7d524992355116929e68c12a25c55ad22e625c55883524d11692926f874883997524b88525212e2b9828cb9b32b48b38e92d287ad62fa23eb883dc639075f5490b390f2fab594f3a421e688df0df29ebe8344f718e2ac839715ad691bc1c4b8843c559715aca78d15a42d4688995242d6639d24985c467afa1732ce4385cd671732c67b89718d950dfb1665c21ccb65cdf9675cc4c863a1eb582ce9090e0635f425d513dcd116b2e60d12d6cf8b994b65cf709759cdf565430e094946c2b25596719e5c573197236be90f0236be9562fd6b28e24c16b6144e4a89d25257d1855a46f53c2e21a5151372fa5ad490b599e535390630b9a42a682448d1621a4cf564df31459c59cbf28e16651c4998e0d163ca390f2d6a88c5a822c659c29e3cafa2fa51c6f96b5cc0b346d7d5442cc638bf505990638bf53c10e25424cbf2c4d10a1162a085886937d691692ca2faa78df0c75ad4904bafa1261632e60d65cd6760d7d17d534d109733e04bafa63d671bcdf03595666cb9860c43ace87ad6505393f45245bcb19be1c332e568ab0bb91a2ee65dd719e4b94753c0bd9754e4acb2e6fae62de29e5bcac97305cca337c59b2e4c8bb1734e416521cb53a54117d26e2b2388a89472e6b5828ed4ae25842c65ad7d4e42ca5c5370cf8debe9d2a78b997d3324e4284c9ab26fa2a1322725656b43d35)
(br 111
(k 8 10 0xb69511fa18a3f46b15938c2849a88d0831564b92920c558458be9066794d3dc5985a4949662b25b4b4b2e2f631455a3ea3a960b351c4a49cada11a29a4caa25689d32e21429a418ab2844fc592dc2842cc8d32e56416e46a529282ac59b0a142102cb91a9c8468ad26411aa3a526784a56d2a2a6a3ea084c88d1560b165c558628b74947ead22a2314688812a2c189927c9a8fd2cc17b51cb706d2d2a38b720c5998a17b51c5656754416960cc517b5445ba4aa6828535050a6a345510ad18a28454465d35265790559a2063234c51fa162594b708d1953f4595a43063199716e18359cb48be837b062dd633f53945537)
(br 123
(k 8 11 0xc615a2753518a5b419e4b83146f1632f231a18d714d51553c4a45a481067a863155949418a13a1f44ba6aa785e4b4959315252ac32c2c6b4ada36619e5c57d0cf22aaca8609d15abc96d31a13aaca6a5a84a420ce92dc4a56d2344a4a396e6582dca88fa4d43689d5e4cb2ac28e5b8b5963544a10950fa23e2048d1774d42ad7341d2523e2ad7716d2b24e84091a5b92e26a17321c20c55ac64684a96e4d42dc9aafa26a2856d1f57915126a16e2347913211a94b3a6782456d0e92e65b9510b996e544ab5354109303189729a2b429e5691a5d8d154460c2fa22c50a2a25d4f1a205daf211a25d691bc12ebc818cbb5a4810ab20e25d59494c5015ab89613a54f03c96a314cb8b18ab2ed794d537)
(br 116
(k 8 14 0xb289f166878ab02e256a2a9b96e0b552c5ba860569612d5374d42d4378a085ba52418b58932d6a193567c504b5ae61792d6388b72824e93d2ac26a5a94f08323c16a499835ad15151050c6d2ce9285ba82498545412841731dc9929e5045b9472ad4d0a0aa24d4314a1a1e2d4b331c4d4318b509a9474544e95624a51d4d1471471564b80fa8f8b508113e4e92e5b9355040de4b818c4b8ab59c5ad9750c59c2f25c57d4945f4b4ad66282c6948ab25cb743ccb09909b9412645593a4f458c13a4992ea682651517b41c27407924d372824c92e11f1321a4931372825ac6f2b46308117d1695346f0c18c605e5072046325224cad0790b49714dd4f5348b024c792040c624c5a54f5346d0b88f24ea4a62860d632e25acb983725c57929e8a95a17153d4d4d4bf)
(k 9 13 0x51d1f04391a2ad2517312e132378812b2468b49732dd2515126a53425ca6a7212e94a3ea0818c2bb2e60c948a343c3444996b2b24a45dcb78b492912e2cd7b09b8d2a8a4a08d252a0a3e1262d62a2928d22de1022355126aac94941cbf14f05a4acaeea1a4a16d49417d25d510ad1669a82e6beb2e5b45994d4e494a3ea08568c88b31969282cea18b758c599a21912faa888d16b1669a9321422a22ce6589e942b189a966535592528799e1a12e256453d1b16ab38bb85a9250acb2e53c5dcab21d4328e0a15e41322ad4f5dc5aa6aa58bb8b70b4a8e0de20cb70b496e336598cf284a58bf46d4109496b0132bc96634563035acab59fa19e65c5f8870bf1dd7926411a6783e89d1323596a0791321f44684395a67a829aaee2825ac1b4cf1792d6a182cca08de5acfd05e4b309924c6544cad6a89432b56743c17e61468af20d159d510bb4d45b92514224a2b21e456449a4a468d10ca9262842eea08b199f5e458d1b1bcfd1590fd0f2bca6a5985a8691420558fabc8bcace284790599a21322ce53d8507d345793f42845f45694d5e453c1fa2b5952fabc8f229e344bc932a8829e5949916a0b572ccf8ad1e5794d5154dce3)))))))))
(br 167
(br 82
(br 144
(k 9 15 0x14d2ec2a25d8de2d42b4928304cf0c724d4d0589712d65346b0c58c55c4933f4ef1be09361c132314264d19fa4992e0ab1ac18a62d4d0611327e926638a6849855ace578b3976167534a893232254464565093176b4a4a748df04d84d9d28682fd651be7e96aaf80b5595252fc08d5658d2a22ca7e8b2959494ef02f6c2ab25950d062aca5652537d4b0bcaca1515944eb5a32a0ab37d5f0b48e93bc02f8e92e4ab3bc8b5958d015e469d2b28b2817e2ec8d65467ccbae21d2afb1ab495949418c5597b15f0bd91a17e628494c99833149b18c559be1952ca5f9d286824cbf0b484caf2314bf59460c5a44caa22f25a56537cfd4dc1762fc34b1a18e2fc18e6c8bf5c42866385f9d24e591292564106678c70661b36346315618ad0833c5da862fc31c5f9de3482acbb17e74ad20508c533cab08b16918e524bb6cc3225d8cf18ed5831463a72525830b38c76d433c638638bb19e55b1aac8c3815e5597eb382acd5ace63b42afa9a2d21ab2fc63818d8d18e9c831c5fad2a4a9a5c4fd3c41710c6a86ca85ab0ab482858d2f6a58679ab57d591931be28411b1eed28855a4a4851c2a8855a5952b24685d5392e2524142c681e5a9342ba9b50daaeabd8c781e4df64cb38a1695693140578bb1642ec6917cb38378a331acaad22ea3dd5950c694c699516259dab36ab4833d8d30617e74b526441d25d5a91690cf37c2fce959da10cf0cf37d5957d4d0d5863b0e645a917103497e31c31d47535690c2abe5a5493f4dd)
(br 138
(br 155
(k 8 13 0x37d951711711b3156ca98a0af6acb88b299558d5f6342e2d485dd0d2e231d955f5690d93522ea0792fc50aaebc818e7b8bf26c728e32fc6f8c757c156284c712638c590e32847497e778508bf1767e8868d10f70df1a474837dad365e531569534322748a68ad364694635711715ec0fd285ab0fd595750be976176718df0c12fc2ac5d86097e5cac6bca6a0df2341955a4f70b497d18cc19be628ca97d0b1af20c6b49be7e8136cb85f49b116c19be31c71abe9c8b8858cbc95f64418eca9715a431c478e918a4eb5a2f25a4638ab8c76441be3dc77af2628ea8718e54e4b4b6abe8c89690996d4ca8ca8fa2d25e4c53f551)
(k 9 14 0xd08cf0c51363f59508117d5c55110d0df1debe86fada9285dc1beca9716348d0ef1ca37d6d0c5435590b39773946f8728df5b44d87498a17138cfd18b1423a4394c391a09761c63aee77a9a07924c1c4e30812e22144b97629a204ac8d13946f86f9510df4e40df5358b1ab1ab62d770589a1534b6b0eb48495690e34e58d1b418d4d4a8af20e51bebdab21d238d3903caa6b42c382bc7289734aac92634255ad248825c930b889921cb49c608738cdf3f460c5e409d5eca89266ad590c58d66ad693bcc702c436ac3ae2c697d2dab4831cef1be15e31c38c832dab4ab20df5e469c37c5b44eb4ebc92e1bebda6a0a120c2849b1c60bcafa5a421d592fce94e4b557c2bc5c45b46cb06658438c18933dcc71250438610faac93939a315592e25e456a6ac68ab89124a1f463afa2ae36421ce306c8fa728564be92255cb89ee31d6d33c2b21424699e3a40f2469c631c08b23433d352441915457b31a2a25ecb6891172b48da07726cc73dc1724389731ecb8c597b3dc33cc756431c6c8be8678b9146b68af97131ec6af22da08b14267b1aaca6a169322275ad2da0c75e431cc51592f2da96d5f5513bcab1652da0bdae2286679ee0cf156cc838c2acf718e358a16b45f4b6ae277ab21e52dacc8d90f704196d33c5f4ab3bc638e35e4634b68779161713dce3565352725a855ccf1832a24946b15116d0ad5e53516d564a11512d219eac98a1225a4272be9252d45449d3a44e4b48e921a08d5649a9422f628cb4aa27283197905a4acabe5b44895e3f44e47eb0e13518d5721ce32fd4b))
(br 141
(k 9 16 0xd09c117756437c67837d675657b1595b42fc6382d2d997b3ec6eada17e37c63abe4d8678679be2d21872ec558cf3ec6e9ee02ad8d2eee09492ec2d25ec972ee679e262a9a0e9332428b496a1d205f8ab6ed6934e61467b1a5f42d2c59a90b9352c2abe32e17e7d865d693425dc7105f8f22923658d27217eb491ab69ca1a15a4684a49695b431c31cf70559b21be31d395b49b2d2634c29872f6318d905f9ca38c6c9262723c43825e4d4b1a4885f8df5a46cb660bf4dc6c85f9a91be38d8768463abe067b16285690cb18e6c85f9e277a9a1372bc1e44c838d790932f2358a14dc21cbc871871af23587194214d326bc84c8b494d5e46b0972849361cbf0bb89929a49824ca1374c73f5410bf2da32a2ac9b0e357c2f60bf5b4afad216a7491a7283324c8c38af12eb49792fc5a4c73f41f62fc7186f96d0bf19eaf9cab4851c62cc3993087126d597e10a63ad217ebc9faa68558498ab2fc6785a5975b4654be9a10ab116374cf0cf37d5f0c70df1eeb6863abe4d832e47c6319e6f85d8af1561693eccf3dcc54e50d)
(br 143
(k 9 14 0x1d2364f15c43f434a5d549175564fb18d0b8975694c6a92067b1ac8975564f155c2e257c57c132176af9fad69a55247495937456461c749590c216b2fac89325f8c395f1593742ad8d2fa638639912fa364cf3c5514d42be16d524cf2ea728f11b215f18e33d592e2c29936345c4beb7a31a5f474aca5b46344d5591d26eaa2a08a0819ec2a960f22d4508d95048d2be2fa564ca86e82e4df5056d2be2da0a16154b2be4d81066e9be62a1a2da544ba828c5ab0669c20c5599ebe8c885acc1b22c68156678c75ac18e558cf58d7d3c41baba97b0f718eb5864cbf19e19631cf70dd1a9142c29beb6a821322ac274265932fc28c2fc558b5142c29be0be8d965d7533cfb0bf1ab30e438364c699e61c970659420af2d4ba8e50d4b4abdafabb8c757d3505d4b6b52684c51632da31cbaa6a09d2c6342ab8c74d4634d2841b6662afa0bb6cc4d861d6d2ae9a85f56d05db660bb6cc55b4ab398a7d85d8c702fca31762bd930bb67c6c91aa0812274b1a36463abea68c38be96d2ce4b829ab686eabe59d8714d132ab8ab8872ee2f25889a97d2645519529a05ac876453532a789771ac2ce2eeafafa65417d3224c9baa692e5f826c8730a374c70972ae0a35356729629a59c4b9ba09b2fc26d4d2962d65b4dd21cdf3f539)
(br 146
(k 9 13 0xbb963332c6a826c85f59902ec5a9d26646cac6a09e20c28da2be6858d2ac29a156629ee38c14d1b45c4d0b1a559de9b821d5f06796d31a629de37cbf0cb1263144d857d8d29a5082558d0ef534b68c518d18a534b68da559b215f2043a46fb826155f50423437c468b21bb3bce95c40ef36acbae23825c4cc8ef33c35e61d8d068971304c3b2eafafa2860e365cc6abe86857d975b4b5061ceaabe1de1de314cf2bed08364c511aea92a66595056a863bc2ac8d08d65462ae2c687043bd716342fce95f417620468b7a0ab3bc7542ac68b7abd85d8c73aaa19ee07b8cf1a45585d8cf09b3dc2ec579d240b82286315716342fc5d85f90e06d2fc631952ee314b899ed5a9a78ad20594caad23c41912ad37365bd2b41825c569074abe1692ad6552c2cac887155f1e9655692e29b8156284ad244274991723a425c3bc4e9566ca822d657c31665cc7ad2b8844825cbb3a431c679b2a082ec638ad0bb15e46ad264d953c58d1991c617b564c1a9609d19eac8d90cf5a5415b551)
(k 9 16 0xe30718d2a5af207926438d793f417d5e5570559ee1770bb26cf73ec5f87b8bf38c18726e214bb97ebd86acbf19eaf86fa867282ee1bc6e8e31a4b897e31c18ea39be7ead2a686a55f2ee3325b5631a9064c99664bcac67e815e2acbb0559726f8cf50c35657cb697e0af17e2c99e468ca85c8e317eb6837c63b2a1e3316be8dab2ab88a387b90625ccf50c32a2acf726c09b764dab2a5b4c696b57cb50a383c8891366f96a16531a30eda91212610e718f25f810e449ba639fab4a8206ad37654c185a4e52b2a697e0dd534cf05f58329a33c5737c0fb21ccf0b92d2374679be0dd2bd835b432a498b694d60c5a5a10b48d597b5dce533c10c2b8cf37d5f012eaf96a748f70284b48f2449be4d86a56d34215725c28c638b560cd0afa0bb0d09ee368b55f45b5873ec18eb1959071956352c1adaa587b98d18e34a19e5ec5a8c75f56318d2ee5ed590d38e31792ee5ecc699edb85dcc98dd17ec18cf2bd6d5040af5dc4b97e38c2d45e4c698721c33c9737c63abe9a8af838cb48de176394610c69ba5f499284795349a97d15e29a5f5d11790796d5410872645515715e5a42bc870beb065a4e51ac126c697925cbf18e17231c31c430a30caad25c8af061c5f28c45b062b80aa4397e719be7e85f4b497e31c6784589718353428c26c4588632e20c4b8ae31822d8d1ba679be0992ec142639560a35f415730e25d7d3ec58caca6e5d8c608b16925cfb33cf731539))))))
(br 92
(br 103
(k 7 11 0x1de15912677820c55ab2469be0cbab24b9de5aabe046942439571972ae20418ad9b2e458ab564ef093025c40942beaa217a21d593dd4b05aad21b2a88b68c6ada508b49592d54318aa585a9c62d22a2a0832eb496d50c2fa4095923462a966fa4a04696ab4841820c8d272a09be0102b497d634c54e4fb43455c1164b85e4b1a725a84b82d455af2cb95752cef031a56aa25d443455a72a08a897d52cdf02a24192e6f810e55cdf4e50d3ed35)
(br 138
(k 9 16 0x16d2a23bce3046ada2cea88ef5645447781ac5d8469c631b2a0e318cbd20424a5b5a10ef0fd21db908d1363bc7eb2a161544728971de5e92609f13526c558d615c718bb08712615924c30e58d394d4ab3bc11a545210a896d3bc871690ba97d2da368b54e45a55111f176908c60ef1dc4b83a4778a8b4e4bac61fa2b411ac684ba1a74a420bd5442b4ef04b9de7e90e498bc86ac872f2bb8df06f97b24246aceac8635630e92ec3f48f8644ad1fa5d86fadac38ba97b5dd352fd5f0cb8a35440bcafa4b88765c1975e49718b21cf756421cbc85b4be8bd5e5834d43dc4b85a97915e0ab25c25caf10ec1a6a65828c28d7721c0ef21cab3dc5644393514326abb95e7189a8af9512fa748fd1350ef21cbe8408234e924c60c7ea6a4bb0e0e318c1fad3926ab860cbe9de3a410e778d6a6a1264d4fd38d772fd4b07791a2f4314177434c6b2a0e36549317b0f726c62afab4a4a09760c3147e9be38c1fa2359519769cef0f70569462345a8bc9fa778718f70a331a5e4ef5f438c2343e9ded09261694345a58d0bf19769cbd98306f8e35d472abebe85f818d5f0793064591a284c537c7184d8a317e38cef071ad27eb2a40a721d21d207d24d8d3bc37cbc8bc9c67e815e49ad292aca2d23725a47d11e3a4102c8868b725a417ec88a12d23222345092651cbd0e31be7eb2a03bc74b065f92e0ab1be4b93611a6bc74ac2beaa217a1632f6749af5f461cb18b18af38c1faba98d097156b19de2be3062ad6310d31a09727cfd5d4df5e41d25f86145697e2fa559de0fa6145085e47d11abe8ad37d514d537)
(k 8 12 0x1392820bf2d4a0a1a29692821c26cdf0bf05599526cdf4e50d0b896a136558bf0ac9562fc4d88d37d255a421c1fa728319ca9aa829c8a0a362824dc2b25aa72748e52fd0d07295952d2509297e3bd21057c6f947484fd26a15937c748234932b2908b50b6a8272a4a1372827b81265657b26a7497e0c55643f54b2829ca6a26a26a2fb2e04da72be89c8bda96ac9ee242a39be86b0a049b1a2f4b6a820a108728e6fa427e86f84d9ee1565b5952be24cbf342564af8ab26cdf4e426cca8c621c55a861262ec7297e0ac96a4d8cb84d9ee319bea0a1a1512fc2fce50ab18a16326e318629565d9ee06b26c6284698d32e17d2daa18a5a1a7b8c66fa4ab492e23e05faca71a422965a41562fd695f40ab26e579c637c7d03e95e26a564df0ac89352cf72352503dc6fad2928b488d026c35b066f8f75f53914b14b2fabc81ad4b4e535434c1)))
(br 103
(k 9 15 0xda2d49718a08d1b4ab435390a8ab22c616320dd718d146564ab4e5150259960bd98b70cc515950c18a31aa1a428695102587937d591265acc506fab224cb597d50c51c4f8932faa8a2a418b682454d50c6295102c543454a88c521aac956b48bd81b32f6ac9951a2628d095928e34255a86b4a420874e4b1a6a2c602c662afa0d9b1664dc317d316a1a9a41902b4a4a788a889c98b2c65ed351251590b5434b5ad2e18494bdaa21774e4b197b4d420c9a82da5d59756463306e192e1932ee65c0f25aa1ab486e8715442728694d0e324c8d0388df47cb190d4d4ab50404894271a720b4b2e5aca11351264b9ca2725a4156419be22a7196a0ad59c72ccf8ab08325d5909c8994553511b24cdd06346911ab48628489960bb11618c55a42aca9a06e8fa21d392c6495353c55f17d3422b2395652420cba8628487024451942cb9ca18a0dd196a18c55642721e44c9695f45e559544f74545440fa2f4b68be8a11a4810d10d2314935a417750c34acbabebe8685772fe65c62adaaca4a2f208d15ad682aca3122cb8b54e40dd65da90a11565e55926415970cf71e4565254d54b)
(br 138
(br 155
(k 8 13 0x8d14631c0fa6e8fd544b081fabeaa25343062accb9226a535031d7d544a68d68a69ad31a534911a5d104b8a10f24db529a9ee19554424cbe94d3f4132285a916a9a9c6bc8a6838c81126af838c5d893234628a69faca85c55129a1ee2fa51cdf1c6ca8f229a0bd3f5a906e98a29a7e82357d1fa31d51654695a41ab654a318e08d2042ec6f0cb8c66f98a05d9ba38d7d0bd29a1c663c49b2ab49fa1be38c5341b55fce35f49102f5793f4704df1cacaabe9c82d2d097d2442d22fa9c97eca85357d24a01265f922b4a9a4598a02ed21654dd1712ca0ad594912f25a463b5a18ebeaa22e20b5122bc97158c31d514d4e9)
(k 9 15 0x4897d0be9ad534102a688d695591be1ca37d6d0b697d38c74aa20ca942378933f411e498ab0be8a12ce9c96937c7185646318760c558a895931660c2da1324e49161cac848969187356264fd5dc8738c4e4e50b48b09265e54d1ab272c385dad237893684be8a89634d42ceb49832fa17626c4846320455811ab384c92e908b50bb0971e4911252fa544c724d950d5b1a18ea886854d5a5593a4bf57c2ee5f82ac60c559715f49704898d2fac397e156639d20519569a82fa48aa250c46826a55b96cb82355f0ab50c28d355dc8738c08d18c5b58324460cc7062ad20bd5449a92231cab05fd77097396a1ab20912e25b5791cb12eaca6a5a9eea582d634a8657c28eb39d20c3b2aa18a118a2fa28e24c7d5c41fa28d950cab0ed497d2645942d6638c3a425a5953a5510ba85d4a8ae221ab0b0e52da914b06a4992be48aa274a6a2ea5a424231d752d2af8a88c509b1fa3143f50d17a4885599717a2d258cc19673f5a90558bd31425cfd6f40a365c6396730ec18508b198733e8f8c1a1adc8b38d11994355f5b57d0585b10bb67c638fd61c13221db50c1b3e2a85a8fd17a4bafa0df2442d56d18eafa6a9c8a193904b94770d5106f8e3634cf97518e12231d5157c3dc4389328e17a4b84d8c52a25585dabe1c6c597f2cea19510c52dac795f18e67ca387912e508bd185185484916946f0af8971c44d96a1ee59c2ad4737d6919f0bb9c6e58cb8c757d4b564dd))
(br 110
(k 9 16 0x1323a5510b597d15a6a41f4be85f5652be48a9218e5f4264913a425d595453504b90e18728d832be2da31417e2da4bafa7ea9a17d5ac146235875b4af8418bf16d1763f587154558368b50498631565d9223f4974d53918b11a3142a257c992722be24cb28cc8caad2122a49fac58a89d2a0a362e205dace9c9471a931e59ca49471611262c2a39d2c39590e5b561766ad5912651c18c5d9a9684da8c3a8e2c459d591bc49b6634224ca384994765418adaab2bd8c39c317534230e51dc36542fe62cb3b86aca8618731ea3849858a8eca9fab4847cbf18e1d2684930356daace5d8935655f535211471261361c5591d217d58cb49fa1ad1a22ec57da90850e31ee2eda15b56903c8a128e1a4126366378d2d496d5a4fd1d25654d1591fa9a8348e906a4f71c62be2fcc78afb42498d497b0c3a863f4bdb2aa3ad2a6837c0c624c558a13dd7b0cbb2a32eba863462d95245b550d6926e57d594845b462861c8729a60cfd183071b3e2da5a4af8468beda8975f4315a11bc1221a43cad2234628b496d2be1324b9fa4984b96d2be1be2ec8d18aac8488378ab0e317643b3e3f4146284f708d13e3b85d8bf21c5518e1612da57cac9971566f85b4ac9223f4bb25d354e50d)
(k 9 16 0x4e4a482a29a92524c90824a49abeb39d211f4d4ac9e21e22d40572344e9d256525125394cb0912b264cc1a6a4696d17aa8a822d4a591b09b8f1544a5a4a1374e50d049a6e909ee11a314a883184d96a57c2969098aac8fd07ea6ea388f87ea1a2ad3537c091505392421ca2b25b43a50d4e424a748fd484bf0be8468e557d3529646ccb5dc4841be2ed590c516a2fc5e8bb204558cb8be83157d2da468ad3dc4b1210e92fc93494654ac837a820d212626ce92fc2fc5a85c4caa4249451d591e45585f8d20c68c64082be31b56aca726fa1ab48b6824ab68fd38db90a89c6565710b49be38c60c16724d6923e272869ca1394348d9c65fabe05090611626c5593525c4344353561cdf18e0c69569a8868beaa250cb68e5b2e24a46c90aee439c6050a72868b09590bbb6a25c565cb5a5253dd4b0c1a420f71c61c649ad22d2545594945a4126b4a4a4e49aa1a9b83f53509a8fa929e26081ab494e51bebd874936048897484e931459459cca9c637cfd15930610d5a41fa86b0e272b39c616714235630ed0a1ab4939292728494acad20c22fa5e45656918e86a720972c2ca8c3b525a459c6389724c070dab61c4e8de318ab04b91a49b42909d2af8068922d49320bb2da86ad2728142b497e25c8d9fa10d2fc6f8bb06f90224c5dabe5b47b825cdf18e21a7b9360bf38cfd4e541018cdf30631c49abe126176d094701bcf73049b1ab57c3dc0911bcf7304c51fab487b8e30d09d21766ac6557b234e5494136319471690b4a72629ee38c2d2bc9fa8da6e2be05592e5d98a3f4a38b88688244e51a23784694312e40ad24d5250830e92ce51c5583798f2b251c55a8657ccb0b3abe3f4bf1591436842d2645b31561435a4b3b425d859c314b3b0e65b062863154725d213c54d))))))
(br 172
(br 87
(br 111
(k 9 15 0x33668ce3136115156294e3018d0d242418ab33c4db8e11527e4184344e51538c5596e26c2844d8ab25c59b2e0b493927e2ac831666780d667a1a16e2ac35a2a71ace17b47cb695104ba4a4d421d0d04d8b325c2d2d98634949a9064396a09749426d0d2ad9709709714a488869255a45a46791f09765cab09a9256142da63c50cb689b65d255a4b53dd4b051ca32be598468146634b49cacda1a678c28cf10d4e432e26cb3a723684393f0d633c4e4af93648826c72a4a0e531aca8cbabe33d0d5a49704f44eaa22ce25ce54940855a4b711a1732f65b96709a98d2e44db2e9ca1a0cf4e51f2ac33c59865c5bb1a86975059d0d615390bd99e1362ccbe84b8710b92353d19f2de674675975b52504d85c8c65b92e4d9735b426c8d65418d6d214b728665cc6b366784d83c9a211a26cb92ac356b384bb2eafa1ab496aa08a886288d19f2cea6a7219f2f6545974d41b559c1c543136b48af8cf10e1565a4c69ee31ab3a72868b3825cb995f65cb3a8652c5d411aca8ca95633d7b0bab2a62a8e0c55cca8857c55b6a5cc5ed9559c544bd96751d4d484544a18a88b5a86b48b69435cc27250d730cf8b50a15cd3521c18c5597325d971692be2d25bd732d62d22d4544b9a42caace156055b2ab4ace16f66c2d2a1956b9a8e8a9ba3365eca889e8af84b8c6a883198a358504af9212344855138c2e69c9412a28f97e2be59c2cec6a7a26a2dc04b8c62acb50b527d5f063315690c5a9a1ca2e26e53d37a53569545250559974d45b82de65c63156afad22de2de5b9ca2d265cba98d0970dd18c5a4be9750c62ad9757cb38b74e50d05bcb30af99f316b4afa9280c62849b16e2cd9705985a8a10c64db2e0dd66d6f57d0d48537)
(br 120
(k 7 11 0x63a965d45ec9b2863145a46284d8488a3314a8a3612e2ce6555f15f5fcb997b6fc37acaace628a3865b7ea1a42688a1832ca8b2a2be5a4838bd83899667a82878c59472ce0d12d633d690cf28d5146d3d0cf07b8c70cf98d6a5774e437483aa2b585d4bd9ba2bea896f50441ccb86450732e32ec5aa20bb92ece84e8bd2fd4143d35)
(br 123
(k 8 13 0x5f46944eada0bf8d6e58974d51517b063a2a9a88b11528430aba82f4b6a860359c6e58974d5152d5791a21222da34ab499e18233cc713a19e18233c5fcbe99158cc7ad217d2da33c4e8bd50d152d432e5ec50a6a0b518eb6a2a2f641d6f2fe2946797b31d5108d1975b453472d9d54462ad255a4a0a12a24d4ab05cc9118c3a43a4631325a85b87291a55b2a14b6143945b4c6a72bb817223cbd1772ad250cbb1e58d0d5a49704f49131aa88509ca83831a5ed515e4a18b493943450ca89792e465c172b496310d2dcb53442a22c672a4a16332eb4939434a133d41034ab79634852513d04b91ace8dca7a5356914616f2fe294ab31d2519d4855102acc7146a898d2ea9aa6e1262424549b26a22a4844540835a479485436540a150d1527a05aa86545155a56b05cd432a290803cb2ab48baafaa19374849ca1a688c296d2864e42445cd3916a2751f504dd)
(br 116
(k 8 15 0x32a2dd7b0cbb1a6554319530a6345babe86a8217a27aaf8b88be93d33a2dd5f2942fc9749427aa0935059d855042f652c63b0a18ea6a4a4e82349e89e92e0c743ca5838c5dafe5e537535252455116b061551634be8b71692a29e832a5ecb728657d694354116916e5442a25f8da05732c5d92e1774d4b485a4b5ade46966929ca29631c31c71abe51c5b8af8af96350ca3b2a27e0b54fcbf18e54432e5a826a5aaee41c9118e5454b15f28615f34a9f94b24432e31d7d1422755143d79031d431672c6a8a1e0bf5fcca99f316a685aa7ab496f1915455f0af8c533265d7709315663a96928638b7043ad22d2544c73740bb4fc6356950ca8a1eb5a2a18e4dc438b717731a1562dd1527eaf862c2dd1557d9504f55f2d431c8a9691972d4dd046a2a87ad616931a32e2345baf617a2ad351950cbaee5ed8d57d0d50539)
(k 9 18 0x7710e51c9c94326a5a811ab5a1e52c29aa584d50f22c4f4a596a435250c8a4a24a5f48d0b52f69e82d2b68b721cb1a1aa09420bb96725ca390750c16a5048313d58ca696e688b18b4a4a17708390e508970b98974d4469569294752c12ea8863ccbad25444bada32a2ad7d0488a32d21422d2af90e46825c2d22b956c78cf05099e25c872dd0d5040c614b5dc8a8aecb8a88b38b3956b18b333c0cf59c5728d0f32c4942d22f65fd4b494a0a0e0b497b16957d0d50453458ca5999091142b48b3aa2248b78931222de29abd96d5a452c9b967544694948d024d4143c284137545911a5254d4bf059d0d0c596d5dd255a424a5a9820274a68eebc9255dc5ad674542d65050f2de177494a0a960a3871434728b9504296535774956910d22a0e55045bcd9b225fcd59970c121d6922a92aee0b5a7e5a94159c02d5b32cd694953757c8d1210dd10f5e40bd1ba8aa1eb594159ca38b386ea82534bc81e4a52f22962fe5bc8d32659a4a9baa22be2824954b092a965040b545409d72cdd96a92a960b19ca86a823baee16945445429a66cbe95f455791213262c6694cc9613262c6c6a2a5a59543c2d25a81ad515acdd17d0bead272951505670bba821753452151d4308a92552c52c272868a5a2a5a817a274ce96d5d5411150c59caa0859a4aa5821d0d2da2f44e8c5ad65353943d7702cd5105ab1a534c15e42ee59851aa292a6e9a8868b4925079454810654c6a725e51546c15f32e2ad0d2d410d2d46308dad22365aabe2aca50b185a5255ac1c59b2d45599ea08494a5125305372dce3)))))
(br 158
(k 8 13 0x779075ac26d2516716d2a2c59be04489737c344e54342ce2dc4bb1616718c55a1a8a8c29690bd9d237d154941366f8ef0df59c27e748e30b3316678418b31366f8ef55c5a4346b18e916737d1524a4b96aaf8c5806326cb19be1ca2d5255a55f1de4d4163634316b8ad26f8c29712d292aa29b80ab2945996e7282a24694338c1965b9ca9280ab96a8a8d9234e36542cea18b69510d60ab98d22db312e6785ec4b08316638db327c4dc38c50c6b32e25c6cace5591a12e0b3316e58ab5bc366418b315665ccf2dcdf43c58cbd82dcb3b16c99070c5a3641d8d16f0b320eb182dcb330a41d8d39426c57cb699763412e41c630b6b72c68a530a5ec5989757cb71de728a18ef16d2863bcab04298d2347799e31a6655f2d5690b315f2cec289a89b18b1d28db262be19e0b312e558cf2be6f90a36e62caf936b48294b58ab1962ece51ee3bd0754541)
(br 134
(k 9 15 0x1561364d4bf16611a2ccbc99e12e27c5b82d48d16e13f22c4dc25c45ac64fc2ee9c93f26cb557c2724b82be4596a8aa6a5f9d209f8972bea0812e49852ade689252fc2deb495718c948ab15ca38870b4aee2ae4994725c2d25bd410934e4a39667d96e728a385b4b54fc634ab85b8b99912fa5a58b5b42dcc54e465cc296d19e0bb58c29421c972dce50b74e541055a7e29465c5b4629564ba961569b9ee16965412ea5afa32e485850b3b2a5f4c2a2a0a0947087156a596ab4833cb48b365c8fa720c596f4fd5f21e8aada19e0cba964b8f712122aa3956bd8a085d48aa8e14b2824b9ee5581692248a8c62ac6b57d4727e5c4948a094b65caf8b493f2363dd6927e5a91521c2be9c8b493f52c1ee9ca823184e465d4b3dc9f9472ad6d26c31a5a5390c69caa086353943c17555c2ccb4adec585a56f26d370156c599e5a53905bd8b39467a82bd831ac290f0b3b1ab4a724fc28e5bce55056d05988927e4556f19eaf96e17b2eaa38a09ee1413dc7723e05ba1eba94b1a12be16e1f62acaf97526dc10dc94b22c4d8f7235690baabe9fb2e2c6043ad258c8b15667acea182ce12e5a426d3f16633d974e4fb1ab31a65c65d210d599718d6908307926c0dac2a72528b488d0f258cb34dcc518515733c1635ccaf99e6c809721da7156c28684baae657c5ccc6ad65ecb18cb9572c6c299e9c8cb89717e2dc12e678cb95723421cb743d154d4df)
(k 9 15 0x2822d45042d4bb9f612e27c6f85a8df33c2ac438df2dd0f4d43327786f8459632f277a6a12106097565d355e54b0cf26a19e19e4181be679429a8b71550f4542a25dcb7a822a27d8bb86c8c138c614a18c137d0f04fd8b1d558cef16659c2aeb19c619959c719be5aabe2d61435ace3057cbdb169c8b4a866fa1e0971ee458e352d1523415f2e209b2966f8da15632e6ad5f0cf2e21beafa865a832ebb96e72ad228611a0c157d3702dc5a94b136cbad2a19be3dd214941dea18bc87796a3154b032e6f8aaa195143c1564b8cf055ac638d5f13928e3dd9504d8bf2a2af90f37c2c6af857ce317b3dd4b4948d1631ee0b52a2778f75e443c3954b4942be468c510f50ca39be36a2abe84b8a09de41c2ee6c82ea7d9b20bf16b2dd8d3950f4d406d23425d4114b5a4f7065dbd1976556936438d210b72a272a4a1ee1ee458284b49ca1512acf749411a718b75ad152f42f62d27b83dcab5dc684b493f0e32deaf8499471665e96ea082ac4384b8932de5e96e8780b55dcd0aea7d82d5774e4608ab833d9925c5bc25c364b3182cb82cdb3156679be1be5ac55cd906099e2f539067a825e57538c1665e85e96e72a1e9a8a19351a116e5bce50e5033c8d664395a10b513639462b2ea5837a60b42a1ad20b7a8219b55cfb26c33c438c592e41d4b545250469be49418b2ce469be49411a6782344d96f3048d825c4391a26d3f37c33e11637d994e4b491b18d17967ccca7e7796aaf82ac679de3dc2ae778f713507b9de3696abc8678234872f27ba4aa585b808b21d6b24a469c619e0cf62c4396e18b4e4b38b4a865448d37d0f4556d))))
(br 160
(k 8 15 0x16ec5ad243d3d0cca7a5b45e863cf72fa3bc970214b726a6f8ef055ad65f4f72ce6785b4f741c9118b5c4bf17d37c7b9950f718f38ccaada16b62d5f0bf20e0ab5f45288737c5f432663d0d5b4f726c16737c718be96d3dd250b39be2e67ba1aa18ef06316920e4d8ef0771be9aaea5a832a4d4bf02fab48d65b49b0cf4d4df0579367ba1a9c85d8b326a09492e20e4fc910975ec2b42fdb52e60c7b062b8b68bf17a4992eb4a4a2ca1665a56d46c24c4b84d42f56d60c2cd6f04b8ba49b6a2b50f2dc2fc1ac2dca89ee2fd69017c972eca88df17e2dca527e2da5450718c2da19f30e63ccaada4f4a55a4ef3941425b8b6817e5bb16b48c599e9e82f4b706f91a33c2ac5e8cf2dd3d1932ee33d3543c33c33c36663cb5b1aa886f8cf4d4630529be41c4f45e9ee4d89e9cd15a18b6c4395955b40ee11e398ba2b460cb586319e2847d634b7494d9)
(br 165
(k 7 12 0x971fac88cb17a3dd7930ebe87e85b45a55f4345a45aa2a16a37cfd5f45a430eb69b12d47eaca9c857cbf15138c0fa2d57d3bc2fa156b28b296a779fa9085a4a1a1a3141ca5f8529be7ea522d22425446656916a17e30e5a4df1eed98a88b517ec7aca0664f75b4af8bba86b48b6ac2bea4a30e30a6f821e608d91fa33cdf5c419e92aa231a15e7185a9de19f2acdf05297e16ae5ade2acc18fd37c77b0e33c1fa2bce30b53bd775e535)
(k 9 17 0xb516e718be9be17d4549e9de05b893162685952529c8322684e51be94a7a7eaae24217d37c344284bc96537db94545c44d9614955106f96b6346c8c29fa2ca5b43444c8df18c1fa2fa45af216d394d124c4d4b6ad69c86e53511524a5acbd046a4ac6826468a2a37d7d0c3907264688df3f5510342729a2135284359be8a8b48a10c292e454e94943941351ac872ae25cdf4353d0c18932d69c816eca83f45b9163066fb429ca2a0df434728fd4a43946c8b6ad292a7e3325b41c12056d454bb969654179654cc9fab29351351735dc8a9695f5390b4a4a16d126d996b4a42ee37c37c97454b8a6aa18c58b4aca2d6332b290d4e42d241d8d0df3f4d996b4a53f12522a1711715a50d22ac38372bead24a5570bf1de33d074f4b557c182364b4a4a166454af1392d24946897e2d27784349709b2949a84b82b8972949a9561b2454b737c1fa26cbf09b26a11a7b83a4bf2ec630b310657cb702ca4e5793f45b9c62ec1a25f9de3dc9355c055b5ec6ad26442fc5a47e9be395950608d94f57102bd2538c62cc885bd156544f57137cb702f65b96937d1531a39414a6f8f71ca928578df3f438c5f9850fd13263591595b30ef1610df1364b85e49b3bd155f430a6f9790c294292a6aa8a6e09e93524d570b58a12dc9aaa20644beaa250d6f09a97d5449e94315cb732c54411a3b8970beac24945bcc1a7a5b996748cf02bd9533c6545ad5116d2a215ea1a4a2ae2aeaf80eec395e0d13048750c345514f48d1950d116a9e8aba527e824cb5aae9a9c61950cf156be8b750c5c45bd8712e0fd2da06c99e5296b6357155d3525216d33c5b8fd26a16625d5f1560b8ade3b855b0e25c3424385c59533d6750d3d033c4b96e16712e558b763d3d2d631a30a9e96b0b688d1fa69c850b72d6b0a2aca8b498522abe83156131a5e4584bc99e0b72ae25d5f18a5c5854d55137d0f))))))))))))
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
(vacF 160)
(brp 165
(up
(br 90
(br 103
(br 154
(k 8 14 0x2856d0b91c631838cd1b3a5b42da6446bc632e463b12ba85948b199564ba9915142b26646509310e15a2cc1e4c51d4c713118224cba96338d810bb9422f22da988f265c4c4372b69792846316316608b51d6d1855945d441c575e455c4b81aca72b44c859a0ec58599631312ea2cdb91d421cc596322c624a15b42c645acad3832c5985f95ab68c8aca2f2ba80c65398232c4c916043982b68992ea50ade5c8b695906b08d32e1c4b322cd51830b318ab29590166dcadad397904c5b95b5470c5166ac8619631791329882144cb2259916f58cb9590c510732e59acadf8bc8bbab22ee56483065d83322615b95b4a151509)
(br 162
(k 9 17 0xbc85682b45ca3ede9855f55707595a139264b304b9752b51f59417253d1f26223e2cce503ab326442e62b51f1664c57d4240b947d571ca18555cb096509915a2e69cafa848c89492f25845f5655d4a95ec1e49c83caca5dc4e4448b946c3322eea4b722e415abe94720e3162cc509ea17ebb9028482c2c59796f4bb81c4568388ad52450902be822cbaa3e3161028f89c8f2e1841c8117223e28459a1246d9710730ac0b72548a48c89614241e5391722ee11618b3228394947c59aca2725257d2042722e5310be8894e4548584a92e415a4e5312c218b2c63ca0e4085c9aa8f8c5931040a62665c30595072ee9c8c5a92d6834a408b94c459b2e84b7246ada18555cb183b97f32e2e5592da185564c298b32e30a65cc3172ac9496b412e29c83b161723ad9b6e5750b69836e4d692918531a30aba9a55645645e52920e04caca48959172c5807113ccb25c5e4ba96151cc322e010b0b7265c2c25d5b92f2a38758b956469c5e5470eb1855d4d2ab2509651591594a4c1963040996306565a70ac996a398645bd616329c5e5590a70b194e41c8b595bf053916252b18c29652f25b51b03cab25e4a49295d4cd081030c9714eb1a523025642eeacb825257502a43caf2525b93022c69495a2622a47283d509524990bc952525395f4c511f0a48e565cba9815b4b1828c618c19c633479302bb82125d4a130658d772c20b9585476b45e4bb9850ad5b42f2bb90758c58c568d5061aae518a217720eb18bc9393623556d2057d0458b914623e448a218b18e618c191611620c30d1f65c5e4cb865d8b6bc6317908b3228f94a40aca1061122e51f18a11b1c451832db3186ba858c61a3e6ab0a3163169c8619aabbab277862c8714a2e4988564458b7aea43b2e2c6316ba98e2c62a4a49211cabb867cb1afa3025e56541d43)
(br 142
(k 8 11 0xe318ecc9122e45b4624c71c6b29292ea0b918e3556d19d18b166bb93f57c48997674cc858cc70cba8671b020bbb02a1aea4a86452917550c7931c5c8c099117530231d436b4044ac663b0228646d757046d0bda8616d38c5fcbe96d31d312dac498a8d9325b46098e38c50cd51971aaa7aee90ab218d2fa50cb68e231c2eec09991430cb6d4c11163d55f152c6a522da30414a5954329c639c6a48a187f0b93140995d46098ec0838c2e49769c5ec758af9896bd5716d51c631491520d3a86deafa18157d754a561)
(br 178
(k 8 13 0x408d55dccd2b21663162cc9fac22da53cc58cb0b3316469aa848e317705dcd3ae60febcb320fe6bcd6b16b185f51b30c58c5b48b18e7a855c4b97231c719d630620e5b57d0bc98b6b4cb0f6264264409de234548b6afacc9722f22da0a762cbcafabba363162ccd5425390409630ab8815b4b195946c2a4c298e6181e4c71571633bce33d418b18d6117918a1660be53b1636ec18c59970a7166be8c195f2de316d3916c2a3618557cd54242363555916d0b31c4428c5ab25248916d30a2cc2cc814240c55b4812a4cd0b306098e1022945f986236355095f458c5e4628b31595b51b302668e35dd21)
(k 9 16 0x62bb284a523120792659d18b07931d310e36152103c8a5116908bda12a485f4afa1258c30a3ad7919730a31d1f03ac5089231ccd18b735773b26183c97236b5a1ea2e430c5c942c28759ca629435643ac47d590c532ea78f507790284a9217d424107624be97731436ec49773bd630c09ea2ee1ea604edafe18ebcac61b731ccb8cb8c71ea38daf2eea7822cbe92e41c2fa62aee84abe18e65c628cba7e1660f562cef0ceafa62aeeaca72ba84fc508b32ea1422cc468a76b4beade15a087664d891a6a85c8718177564beb3acc99a1b7624635593951b03aa488a14fc2cc508c565d8919d2fa0911429f859b2ec4b7209f997624dcb0a2b4b908d0cc916fa8695972f260c7158b1720539165dc6691ab7b720d2b82665c30cc8e228d975f4814253113f0591522045f4aca3e1021022a4c0b1283972177424d5054b325d4314c131c718528c58c565c0b91accb92e31db71b105494abc8dcb2e1cf664728a917c2e429ca538c1b367cd2b2ebeaee0a762c2e432e60c7738d771791722e660c8b21d3f46d3904e5777445dc8103ca924c44e484aee2722b460ba20b0a92de8569991994e5312057d09891608b3d4e318e1c660819762c8918a98a362620c594e28462b2e5851b425890cc8f23047a8cd049887186294c131c62c336ab9a7614294d2af22ee30d6f46d594856d)))))
(br 113
(k 8 16 0x10663828c57cc717e29ca50b314629c5e9ea3adcb0132294c714ebba3a0a75dcf51350bd5b53116d2be1fa639d6cd8778eb2ee51c16d4c48d09114a6094e0529fa3bd770eb14a5998ec187586393206394a3ad5f4a428a5286688694928a1594a51d295770af8afab25951d4fc564b6a620ee1fa639d6e58514a508d94abb82f49499a988eb66c1652eaa4aee5145996d2623accd1dc0e62cc9499a538af875875abe3598ec193e055c3b99a9893f1d64f8ab97e15946c8693f2621823342f4d39834c419760d6d2c29fb1653ca718c094a3a7e87f5dc2945caae13f262518949493f42da9891d1724d44849494923a7e9825389a82c6599523f49ab0a3062649495f0851fa2645cac646c2862a49911d3f4a50c490a3a44c8552364489a8b90c5a3a7e982bb85dc2e56350c0b9305814d458cfd4c41655245d5293f4eb31c93)
(br 111
(k 9 14 0x1395d49a8b2935063aca8eb7e2841721364e87298ad3ab22363025096319adc8b1869d5946d7d51453cb68afab21aa31c31cc30873d4c128a14f2dab28d39472beac83155930665cb6a8a8da4213a043ab2264a12e461a6a18115f30c65ca38c714732e5caeaac80cb98650aeaac9ea0729752c662ab2a2a52c2809f31575564316cb9634e45b4f519a06294e51c2864384bb16cbab214e14632c3590ea4a3a9f8624bcaae58ca283055728e31d59004db4a3dafa63ac628aab8ab94709099934abe98eac83f49aaae58c07932c669021462e57d312b689c8e518d2e48d8a193531d5921db90a29360539122e58909b5656d0ac91b18e4d94f27c5146e42e472b120f2274728c15656d30c16314ee08c591d2e421ae08b926d6d0638619462e472ada7e8ac9494d48706256f28aab96317d2722fa634c526aac932d38b1832ea1b1aaca5298831c565a7172b685c81d56d2ca5d46098e9c860c8118e28c5c8565a73064e8c1ac6a28a29852b2584604ac83189d186204a30314c36b4b95d5291492ea19ab0865cc5ab21835bd492c22c260ca495f5f49d0ac93a58d4515f0fd2ea56447cc1ac630260b8216160c50c5490e0f2304991dcc715f28a58cba84c8c12eaac85d57d585294740c7564b0a3a0c131c60ccb972b28316b798352431d390a4b9a15962db54a575444eb)
(br 101
(br 97
(k 7 9 0x9b60c5e8468b916511d525af065d5948494b0aaf8af8ac8ea2042ea58d854a4c50439361fcaf84b8875249a9d613558c5bcc1ada98b0e1424b8e61dc292af8fe0a113643adebb85c8949212beb784b821ceb57d1f55cbf1451115dc26a5c9820a3adabe9454c4ef)
(br 49
(k 7 10 0xeb0e617b0615c4c51f21c08d10e75821ceb262cda3e2624256f55c26c47ca290d189234a518a04a51d50c8712958d3f0d9aae61c876e45b50d2de46d8760c0c54256d1b329ea488696f1634fd5969c2f64d94318a94a6253851c10e55ca3a42514a56149f82362e5835b4a39574c4ef)
(br 61
(k 8 12 0x1d48d163132628cf99717a2e4c1ada27e1751e50d0ac9892948b0f2bba1a9886e11a9f8468fe43b4e19a1d45b44253521d8317526a5e8474ba8ac89d5dc5653150c1363c98a9494e18a10e2e44d40e2a190e2944f0c4a622ea2e5771fc7511d03caf60f28f87721d6d11f1d24c44f26c2debb8475632de98a860b18f2304993157d079334c708eac213658c2f88b5949a85145c8e55b45bd3521c07f0b91ca9891f5b42cc50a6a43898862a8a4d49969c4249c9352f4272b6831d4911f4e45b53126c4c49c98a2de31d3560d07)
(k 9 15 0x22c4d8c73020eb2341365f89718e4cb4e18124425c539ea3ac4d97a1ea3ad5f0c70be3ac4d8bf14e948d58a726a058463a8e47c99605b904747592e8fabe14e14e63a5219844a8a6043c93126c848eb14a30217b25c7787598eac8a2ac217e25c908f569c9904d96d4e44353126a5e823e4b8b0a0e848f516114a4fd1d57c3144d95f062ab2584a709b14e5f8df97d31d2966c1364c50716113161c2126aa0e4a49714926a4c4a29de17d25cc70911124fc4d8a510211a4d47517a062936b1a5253b061de17750c9a92920e53877935252a381d61724692e41d5f286145614989de8f841c970c720ea384b8c747c0975dc6082f94e3ad970ef26a4a5471311d68f8b60bd0dc2225e8b908486e368ae1dc2b2585110ee07f41c4b8dad382245731c9b051c9494e9885093141c8b06c32e3ac9faf218932e4dade10d28a5d4a70974d446cef5dc10d644c29974d5571431deb085189c9ca0bb8eb20eb7909704624ac94939426c4d4408fe5cb4e30a2924e5770971d642483b02086b0a4b9071d6cb84d5311d641c65c4c5d519abb8f2dcada135272838212bb8eb2fc285075bc1425f88ea0e3f84e5750b95b4604ac96d4751f57d9b0395492845990d18e0c225272a3e27243429e4b98747c4e4988b90e51aa4345cb722c44c45cb12b691a2de31c474468d79728f85243b98e434434b95b42de5091b17231c5b5316249b05c85e1ca2e4bf098ade2cca723a26286a6a2924d4a285b54926a50846c638b95b53128e04ba8ac293147cef60c87))))
(k 9 15 0x498b12fc132398930ea0812349497e7584c4fd17d145252c29313142524c4fd2cc0b35bc498a35f4bb88b166568711460eb2624d4ad1312da2e4fd21d870be91160c5f47ea3e4b8af8888a35bc1732da988d65bdbf1290a330abea3eab97e28e1dc1311dd8322c4c46091f21cef30c30cac9310c0b0a1812f23c8c2a52565451d4166948a297228a524ac8a2aee618b19594c57d31c16360c594b0b0e2124755714f28a13560c5b57d42453c84b0e0a2afa52aaec28ac96d2122da5651d4fc3225651d05c9452da4389726c2da2da31aa4a3a50baa0fd6ccaf84257b1363f4afade12126c7e926beaee08d57c21d6d087132a28b7a6a26a2daa4961475072fc524b28ef17d24215926a514b694210e0975655f5f4bf5dc5b40ee5094a15921cb30a284490e55cac966294bf0ac887484ef15f3066ac2b258cb6abe3f4484a28469291421b58b26d1f25d8530c0c2ab25b4a29862da584ac85b57726d1d1d4528332a4a3a2421de5b5456141363f51d10e356d3835649a3a2de61abebbafa639aa13161c5d49f89f41c564598eb0a34c42426a9772627798629c16f524b0b061494fd5f2520d54849493121c3063a8a492157c18aaca520812b24a4851fa1492524855f2da6a90ebb8bb8b09292da9f8a2a62538ac94506aa12908444791292de5b5095dc1528e84456f1e4eb0b92525153155c2c2a493128a0b69023554928a0b95b53121d072fc14a30c408b69292b2989262b22a4888b90a94a4870f61815245b429565484989291212625845852958c5245dd295d4551452da4c4a485654304d90a1a7524fd4c4870b6a922da98b061814755f0a29d62b298a523c8908908c18872b2a28aca52bb86285cada18a3bd594c51b31ccd)))))
(br 95
(br 190
(br 131
(k 9 15 0x992beb78758fe31c4f82927e9aa2de6690e33c0cb69c8729a0fd26c196438fee989f4748493129a5142123f94521dab04d8f257cc712e2625358727c69c8747c3165edb733c1aac387f1ab31c57ca68c3861ccd57d1f27c1d63347f21c0fe20ccd18267896d98136a4939098ade438424cd11f4e4bd29a0a95145197b2de67ada2de10e2da6249b1a35eda729a0e56345194533d5912510e13623e7588769ca68c597f33d6166c25c538398524b0a3a4c49b1313ad8704e5b518e4c4eb07ea922a51d0cb1aa848de14667857d1d26213a36eb09d623a2e4669313f48760c2622126fd6d29a5bcaf9d662c0cf6dcc6ac63acc5afe2f658c3a6705632f62f61d2b1b6a3f98b0b189b29c971492f66d4146b68fd18a98aded383ac51467a6247c1aa8fb1616f29a7598a11f3ad7b5b462c5edb72fe098b4e75adeac86dd7b2fe23ec3ac2cd8688688b197b32c678fe1492628f87f19e37e47c67b1658db709757c2f63f4a71d60eb1fa8e93129a8fb0ed989897b05c9491528e9312f62627e9361bf47c25d8b16f2623146dcc3ac2e394612e146334628972041eb3a6ce97961c4b93a23e5c85245c99a989d6c18c60b928c28a6888e9451fa6a92e0a88fd3551d262425870b928a33c7f0a513207ea72c59452e4988628af8993551d31c93)
(br 171
(k 9 16 0x2a5b32f630c172b68a947cbc8bc9a53362122a4b6b4ec58252c5b762cc1796dd8b69434a625a766cc512910e5b41ca848cd1361c619667b360d857cd297b2dad386958b3225ecb6b3619ed98961ca18b4a4970728b36ed6f18b043897146c5b6e12162cb9b4e12edd99e6189c9a2c59912da3f417b5658b3222126656d69c4e4ccabe272524c089c9fac68274668ac989394718468c533d8b08495f234c48fd645290ccba609d19a3047e97212e67b6618a3f5bb5e4935dc17712ed38bd98f34e2f663c9718c62cbb99ef18bd95f31219e38eaf89094928ad394a179514fd24c21c5e95f0791ca2e469d4533cc30cf28acdb0a29e474a2848484b16d385385c91d212212314e524d7718b09c97239577046a424949cabe2125d45c8e54a4a512908491a3951f10919a444334e524c2922a49c87290ed38b6abe109234888549ca94986161474668c5a8acd9661722424a4cd149252848a48b698921c94a3a60815262ca55141aa9092928a6686296d47418b28de304a5b734ebb8d3b16498bb98b66c484a29296cd0905b4bbb4e17b5dd6f6ec6fcd3ae62121293942cd0969d8b30ccf68433c2c26157b69c0a292e3057731635861c8d1ca33d1f1290949911ca5257b47c2a4cf12db305b5a75bc2da614c50a2b0a6445b5bf3762c25b5a747d7b0bd9851296d44e4ad69ce38394ba90e718cf62c21c6798b11d18b30e948c58ad5151f6cc630c49fa5b474d6f0d0ada5ec0ae5198a62ccf09c94569c5e8c4a528fb3617b6fcc585d484942314cf0ddb0e12928c3be3192e1be43b168f986758bc98505293a2b4628a92ea33418ccd9d6316314bc83144bb165cd1f30ca30c11d6322ba99e18b30a5b4eb0ac9869290d3954d)
(br 187
(k 9 18 0x8d03c9963f425c759a2438196668c54c46384f8873044b94e26231c18e6094d1fa25c9f028a4b9313bd5918b19aaf90ed58bc8c51592dae998b07f32c19c28a315091724b87f20ccf04c5a719e28a525a12f2b68b697b16d1364b8608c52f69885d52929a0fe679deacb361825d412e31ddd131252534fd34a57dab16f07f0c59824e46698e48475abe149704af84dac67e97b12121213663921304758e519aaf8c51292927e97b6d43f46ac9b2f698b4e13161c4b83448708731c4b9360eb21a334871fc2f24b88716d74c10254966182a799ed982f26794d5b418a5eda729a3bc988314cf1824bab2cd89609d53413a4d887344548e515f14d1451fa4b9a229a668fe2422b2d58a30e50a325c9897a21c4c44b84bab2948c592521aa694e07eb224d97b1461496acb6b8e25213a25210e3999a3fb76b786dcbd8a49795b46296f2040a33bc28cc556415256897316af96f4a415a549720468ce5181dc7908d19c5199a6a99e6186884e46698e6286294d2727e828c748c14a45ec9b05199a3946087f068946394970668f223a6098e62ab219e3165e5a509090962c425855ec2924e5a72f20b9494668a4a3adc9fab28438628a333ca68908cd1ca528395b91aa30431460b4e0b925c6287f33dad0a689d28c2e46698228a6a9a2139312d3824a608e521c5eb72534fd5b42846294d1d229a24234e6754929a6686a8d11ca0e9a42314731dcbd982c387489915a3f89090911d212242468c5304728a786aa3a7e92e18b2e4484cd06ad493122e4fd19a136314c1474c757c93)
(br 195
(k 8 11 0x4e4b08bda12086a724954f0a49295ec90a122c25951d30430c54494ac653c252bd8d68a525290a1225212157c628949fa60857cb29fa4ba3ac28a492947db317b47d612dacd88890923a5b5830bc9095845ed2915f18330494a92da8948595b3764b68b0949252deb121614745bcb0a421c72dac195f524584b1a52619d6086a725ec909861865fd630929525e41cab19814a4eb5342342e4df0cd18e628a48d384e4a3534bc98329462ada052b4e2f4c1860ccd3156d0bd306315515bd31)
(k 9 15 0x47449826c62a3a242514cc94a5458505299aa6824d7f2de60d310378cd136c199b02649b129474988cd5fc932cc704444928992cc62821c4fb066cc6b0af90e314ad052ada5bc29ac1abe315b50c1ac613ab68c54c4eb0399661832cc419d63362621362cc98a3a4358321c61414aa2a9a0fd18253d8529ada85fcc52f698818a6a94a14f6151d2624b862cc196321c3b6bf91126cb324db731c09094d2a4812c6618988a2ac6b78b78274848e52a2d994f14f3058514f0a330c58d6f33c1ca33db30c313633563534334121304a55b4a29510848c1172668cf5ec2526698a29e6fa62f383f4658a330c17a1cccb53cb19313364249b1a2395b31863185c857cd54245b484828ce56145b474a9a6193124de7058ceb18c18b18a758c6688cb062c8496337c9b29c2e43550926249ba60b095142413684ab2c296328a186a680fe6f94558d316ac3ac58ca296d4942dac283558551475a121fa2da584a2b0a2ca584b69d65451d1454c58306a8484a28eb4758b1ac57c5355128a28a4a4a92841468e9090d530c2c6469291027598a16d5153133c9709310e159274908a7982545850b199aa684394f36658c5b4b192698812c1311ac4b6accd98321c53c5c93124c970262408965284c83b94519ae08c1a224384949b30a2b258c9499a2c6989265982599b3062f61068f86b27c1525642645696d30a5998b16d47c98b820568a95958b1664c51121ceb31da7)))))
(br 200
(br 80
(k 8 11 0xc10c190ac28849891723f4e55b44243325bd095e419e51a3a608e505c99637c67a12b6a6a1fa1fac087eada1814a4eb1211ca98a9a23a1de52892b0224a4345c9ca06f8a327467a6a4a50956429a0e55b53108e9722da564d525da716d3024c45c9090d5475871752de33c2e4d541d5106182156d33c306b695925da704b825c9d1ca4399614d1e44a49d1fa394d50ef1594d4664685092eab699ebb86fccdab22124d4acb4e26a3f43f48715926a5b44d454b0267b722ea5e54d084aee5ccba85dd992ea4257b1fa94aae0cf26a3bd5941d45)
(k 9 17 0x2755728a28c2751121a14a13121a568f221a5bca28a2b064c830c7f2de2ee41d832e4cb0a901a44c8f2568ca1455dcaba5228a5c99e1355145c81ca3f4b94c47590e2ea94826a4c5cb264c192961cdf09c9452e4515290729455dd0d3440a6a6a2de62c8694d3956d06097243430475a425356561c2cac799b2e60eb63c4c59b5bd5709a94d27462c748305351ca98972515076fc16330458d3116310e67819e60d6d5142ca8e9453f424c67a424bb4e0fd242242b698607e9caa68a68b9306b6a6213531260931475871210679852e5590b311a0549fa33d1f30c5ca8a13514d3f467ae65e468439467b16b6a6210e57c658e50b933cc28b32625bc871892da5bda717a17226a6a99ee18b283050d2de9ab024a50955c23ac68a308729aa28514b933c51428a8f972688a294d1fa6aa0e4583ac316b2a9e5296d16d4c418941cd119e0d52c2594275892643044c89d56419e609723586083550726467966056b4a2e467ade5b5314740d5172c28679d62da9885b53129da71a72de4c460c26443ade75b0e0c1ade584cb1aa83a12a88a2860a6a0fd112b69ca0c49993953121a52860cba97908d4c56d2ca33613118d871455dd213ac594b90c12b22e4af82b2c09829a8608cf16617298aa21823121ac989724a4fd474e300f24eab2294d50624a938c949d64745345489498315233ca5058d452de2746aaee2ee33d5730c242408a8838d8329a3c8992b430e60cdf15733ca904c8c384721ce32de609d6bc87e84a4d126c18eb79571c62fe18221c549c61324a421d9b5bc4b0439a237d833ac0c7544993122a2515592528e858ca296d60c0ce4e8cf09d3946aaee0bd93a2a4afb7e17b4a4afade33d5730cb3060c9b0a95b5450d392e152bb98686825ca68bb8fd15252a8a1fa2a4c33a525))
(br 210
(br 70
(k 8 14 0xad60ce54240a360d0d177355390e310d6042ee678342c3a125dcd508491d29ed09774341d6c58608cd5b4e348422d395944d4664ce98d5b419ac296d26ac58bb8ce9774849a85dcbd99a929aa031577335731d61be61417312ece8c1484c547529098ada19b316758a3242bb849498b32304494e50b699a90aae71ab22da26a26228c2649890931241ceb5bc9d16d2122da4258720e6a8242668624873ac9884ca3ac39c6a88b68909516145b4a8854a4a67815933d65484948125591592cd253342425649caca2b22643a6ac96d2cd253ac0d554466aca84ac21310672de678594b096d22c5b4b1a4a4bb4e18b594ac99e4a4c18cd26243418aacb563c89c9292745645493958c5b4ac8d5425770458cf1856e494b7a1324a456462cc29735dcb6859aca67b32ab8584b2b324e4315590d519933454b720848be518cc8a9334cf41d45)
(br 60
(br 97
(k 7 9 0x15f135272c194d0a89d62a26793118b23e5e49893ab7833d6d315592ca4bb4e0d128c2b4cf55c19e848cd179342315255dd45093356534314cf047d39535871592f22b25e4cf1392b2a6aae142334664bca4abb9aa05e59955d452ea57c1212f6af8b9aaec08c2aeaa686698b1570cd5dcef0e557c1ca518614a3354c556529)
(br 73
(k 7 10 0xe321a31c2752526c67a8a2b25449484eb028e872a1219a33c9f8a2a0e408514a50e33044eab22b294a3a146275090a69d25b41dc728cf47c6299ada9a114256488867a424354f0a89aa848ac9510a31a22ca544cf62c33d6d47497072aee2f65e55905297f31c7eac61c6212668e55b531)
(br 193
(k 8 12 0x13a5154f2c65b4849aa29e58c3f4a294a53b4e1092641513547592e29ca561c14a4e8d541c47428d0913120e14e41c9b09d1c631ceb2640ee2ee6390728c31c658e529ca51bc09769c28466aeea28424a31166a8e333c62ca789b06ab163aca792e23a3aca798e0e31d66385b4eb1dc51b0e3324a42846a8cd42431d0d17f4957704d9aa8393e19e26226ce08718ee2625451131c4444a5850929c64a4a2af21c633c728bc8a91424c5115b4eb1792725944c494b822627284c5392ea595113f487)
(k 9 16 0x2b2595732f610ed58eb1311d61293349890e8883ac87394484a882ee564a13ac66a8a2be087285594a4cf0af9294748484a4a687f28c4d94a10714e4d90926426211f3acad14a658d50eb38c2223a861d1f5349499a4f8ba9591572b2c284c5a12de424acada2b257c2ee989455e4514ac8aca624e48691f0eb5e56d1dc870a90a2b165dccd0cd2621529087f28a438659d667b3608b33c4389b18b2fe136a694a304988971d6d398e30a1a33ad6f0519d653d7b05bd1123e4d88b05293121ce30cd34e67b16ab819ac58a2af2b294d1a30a328ac58c597b2ded3ab283828d45252284668b698b5bc4c431ca511d262669c6075087494508cd26c4843f90634e53467946d5aee13622c14d35466b564f80cd13237c9b6ac7f0af8bc9fa4189b47c870831160bbab29097b2ae6a8ab9774a4cf6cc55c9886d54f0cd5e469d6d5dc5bc4d5770d7aee55d4f021c67ac6d38b2b46b6831d591ab5357360441c53c38d7729a51838ccd14d3549f04c56d2f2b784c4a69368f89c93138c8761c58cb68b9ab20848cd61c5b4acb4ee08e519eaf8bc84d5875bc565ab5dd8572c5348482542f8e328c4d94a10d26238ca31162ae4d9320c1334534b69aa1324c4e327c3165b4bb92e0eb3165188b55c5150733c604475750719ab5dc564849515d5851312b24e4869455e430e6f8988a538c47cb79593942b4608d533d6d21d9b12c0a50519be3fb5614a424594b1a8a4a4cf16f1515d4b6858d3153443462ce35940cf315291c6ac867a8a53b4e1322ca66da716f2c65b443453c848eb2656572c9485458527e2de38c949d6af8b696311f3ad4d61c38c314eb1310989451d4a50b29324a51d16f14547ceb28c28a528eb19a28a4a51d33c4e4ac85658b1655e4eb1594c511131087116668b789895938c949d672aae07290e5ec594a8902b7832ca32fe14667a8a2b2544d541c63))))
(br 40
(br 97
(k 8 11 0x29a518564a6a52514cd0ac909272b69512744743f48b035509205510909121fa948e949413a515091fa5092ed387e87e9ca094942668c194d28c770a314d334a71392422424d8c50d55444a4fd25d8710913a3f421a274d107e92e274a17544a4a69451091451aa33a42668bc89489d564252ac945604908b6975665255dc14e668fd27225226229a274954a5813349c8c388b484a31391fa8880a119ccd664ba99e1614e4ac86054d2c24952939557)
(k 9 18 0x7589b0eb0519362729c96d2a2529453ac8e909204778ad12929a2653166c41c8e90910709d0fe262b78e33ac849320ee1c66381d23ab4e18eaf94d41ca512c2528e9311791452624c8c73ac0eebb8a294e1d24e5071290fd1de7188eaa26394a1d62da5188b425830731162cc568584eb1292b29890939457c9a8ef139252424e509895131c334272b69367583ac98a727ea22c182745285515a3bcc109d09b2a23bc9a957304df10907ea8a47484b5629e889aa0c12945149d04ea727e9a22ae484304248895645cc284ef4a45dd093345644c5390fd1de949093944b21c0ab88122c4199a3ac1b0cd0e3604514608b69c6528c588110e9482b46a92e212518719821661fc418a3335770671821fc51820494946304458458c12521fc8755c20c544a31164bb4e1095150712c5b45e484a8a4e428abc9393541455e4b69395dce360ccf037c262438a51adab0b295147458d252da425830a79635445188b0a12a27599e0c69825145452147418a33d7333448425d8527e28a67a120ad21c32c8893915a528994c4a769c23e38ca514f1d65184249889d2645ec9094a538294df0a53445448e909354971612f24e42644949aaf2424949d61314a4fd10d25214f23a6093129ad5a4243b0e30e5d4294564345392f4304539321de18262a525189c9591d62b298a220eb116cc9750970a126a439826789889499a2724a4eb39557084884ac24085e4eb17b2c265834e438e51462f5592126693a14a334424cf514514b691d2126aa0e3183a49494d2a266866a120e914d28a949513348e866a1218e04e8e26388b146a2894a3a19e848d6f08639450ac9a28e8514cf4249709c9c65148e8e92b41cabb8394c52f65e5590a8b1a2a2638729fab18424cd0c53956d4c493))
(br 50
(br 97
(k 7 10 0x274518da62d4d26233c1b48e8508811ca628d5abe4bb4e10d28a28cd11091fa508cd0a313a1d25646d0cd1caafa4abb88e8669095ec4c49494d28c4e474850a527e813a43ade5845850925275b0e04a587604474afb32668889fa2b26644a5452722728893a1312249c92939557)
(k 9 16 0x5648494e47c5144f831cc121dab063b563ac2526693121d1108f8fd1d6439ca2120c5aae4599a1511aceb33c4742ae31ceb2f426c9903fa0e1dc3994a1794942f56d039ab24a4bcaee668eb1dc18231c9b1d62de57c735fc41c629464f8bb96f2da58413138cd5aee47cb08acada37e6dd791dc87021d313042da5bcbc91620ccd0bb8b67599ecd83044348f8e3534af860a5252826c758a35bc719320c13347183351f1d619a294e3534354719321572ee668e34a49f0929510849aa4d85e4fd1de1824db7e3585093126a0e67e86a8205791594c45099a4dade1160c1252668d526c2f2949fa8f80b64c9422b44e8b2863aee7787591d0a13355f38c870204eb314224608316669de3152955c13e458a341c39484821ce312e608cd0ef2f6314a35dccf12c11d0fe515ab13128a142515091092a27599e10928c909451612de5b425d596142c662ccd5345ccb696f4c43163985b4fd21c3f5634fca769c4355f304398af96d66c3051d262c689d1fad584a4eb1fa728544b29d65b4988b29fa8882144e8a317c28ca50b69c66084c9293ac77084a7e53458cb6a625388e93121221226cb198b1ca344a71d61ca22c50a3e4bb0e0eb0bc9993349d0a7304a30b79d62da98a2208933410e668eb304cf09499a2c24e4949d672aae17b1652a240ade212b08274cc90928cbf8cf5141d2669093550718c13144487031d5128ab19852e60cf1d6a78a28cd5cd6514518b09713e62a72b6b4e13154459573131212b689a925332262869295e58703ad512dab78bc95135427cc741c534a287594516d425d507ea622da7594523a7188e96d4942124a49f0a2af24249490e66aeec184e431c4e8ad146a294a19e395310989852ee908c49fa1512da6893a8e825c2a24b90733ca31ca84814abb94d3a46282c294a9a33c9f9020a3212508891593a53133493))
(k 8 12 0x2da4c46254d23a4d40fe18c7e90e3195f0ea21c7e98616d262475510bda12475352056f0a899a47430a8e866af60c35dca30c314aab8609513561793057729a90ab26a8988b6a4209aaeeaca3a718d09832da5350d0ce985060973484c506297b62cbc818a5eda72ee84b0aba830468573335255642ae758758fd58c33490ab21822e666a62a6a522b25b40c569d732ae5bcb6916129332519ab27441c2f2c18c2a525357f1792522a4cf58c5b46f95918a2da564cf42545)))))
(br 220
(br 60
(br 97
(k 7 11 0xa893512133c988a881aceb2a233d352b226a395312e40a919a314cf2da518cb1d24949769c05b4cf285d54245b5255dc5ecb687e90e1caa6862c8117267aaea289287eac61ca5d4314baac6a686054d57c31431465172aca520fd24c90850a3e0a13341424949325d771452a248428c508cd47d4d066aee06728c2ea509793355733cd5)
(br 73
(k 7 13 0x608c71ca514a88cf2e46155f26a5b4ba981304544c74741ca459514241466793f0bca8a839020395812ea608fd0cf514b910713228c604ba96d1753f4c147428d090638ba9fa4f88f8c529ccd6d428c5454f0c12a2b68888cf21c3f41594d4d51ca508728fd4940fd354a116d62d512e422ca8a124b83f57915126aac831d852f230a7e95126ab18514cd18528a718608fd1462e4e55b531)
(br 193
(k 8 12 0x4c432ca720e4d8bb8a720e848518c73ac34e5dd450d528c0b6942a295125ceb33c16d4c46793f28a37c5cada17251475aca1253ad6325da75cca79812c65b49f8bda620bc96d2e4973ad8704b8a32e426cd541c630a29364244a4a29d61755445d46a8cd28ab6847484a9223aa8939595d131e29e252759310678d519a848a2a4abb86a8eb18e83af24f84c53509892e5dd6d0ba898a3a4348f93638cc7094ac62528e94516d4c412ebb8a4925252544c109741c989360cd23a6093138cfd1751795945e4b2a6a2caa8831c71aca5d44a58557c2eaa89450a8a226385093138d6d3ac87)
(br 49
(k 8 12 0x2a25c87f6ac21c5c85c9513accf14d2e6c08b1ada6153109b0e62e49716314553c4399e0bab165185c9313f53f29da71092625b41828e93129a908a889a93121c614baa5219a30a5b51d35453c989c67e89894f2da534a308717229a94857cb290e719d6c38c58439850a362ca799e1795645649299a0b92525396f0b933d1d30426d4d0c2ae619b62d6f1455e41b762cc28d096f6047eb36b6a621252e4334604bc99ea285343157562c49462af2948929c675aae19a5449889893511124a19e608e5564b90b99652ded38c2866b165bda11656642f2b696f66d450b6979514a88fd35507)
(k 9 14 0x26c5450914518e758594a295129a6a86694e1523ac57c2a54d3343346a9428f93e29a564b68c3aca0aba222e49b062cb926c7f74c51416521a5158b18e4d88b1fdab1311720d3b1661d6d2be668ba8fd28a1aa5156d2851f21c0be4182ae43ae609769c515071812da5d4bcaaec59160ab96d514a119a544eb33c16d5bc8f840a0e29c9b0e51468484d8c71c628ceb0bb831cc126c848b79d66584955f1455345d492a526683351f1455bcd50cd0cd4c4544b695f3ace327c212c384d56f28a0e34d4a2b0226a5457562c56438c29ac0a3eafb0a1352a2ac85dccd0b942475abebc88689a9592a21825147ea625c838ceb1fa515c10e31771d6b78a693147ce55b48708b0e35dc484a28be06a8e35b55724251487021d7716c4b9d667b3606faae41c9b0d542471851471946758252bc82627ea3ea699a17b564a69511326a8af89938c9f0ab8c29311a2172669363f8b2866aee3043353126d6d0ad2627e85e5a32ee21a4c58772c5b47585156d2eabb898866aee4fc83b16cdade1ca1365088b145262668b29851caaf83ac98b0e29a41c98b1626228445b0a7ea3e0b923a608c38a13ac2dabb95126a989c6438bd8e304d58b21c2522e581316595b322c2f65bceb28c28c1723a8a285c9d650baa33457c779c6bb8418cd1461d616d21c8b0eb28d571510a89d6508629164bb4e11628d0733c4b)))))
(br 50
(br 97
(k 7 10 0x2525bc28c4a4eb61ca289498128a2623ac4594228ccf66557098b32544a733426a5c8cd13119e172514eb18c2b2a2a5284855c8b0b918a2c49712928a1454c4c297763c6f831644b025454d28ce50e52ee2522a2284b93ac2da5c8c7a8a98822ca1534fd)
(br 73
(k 6 7 0xbba3a6a85c86aa12518494a7172b1898aa27e98e2ae2a24d4a29722da252a2a12728bb8b6a9a1429f8a698515733c9fb6a29a5144256d4c4cd)
(br 49
(k 8 13 0x1b3614b19632e65b58114f6346cd854c4678c5851ada1255b4b29fa9f8848a10a898d5b43958574c30ac68a31733f4a2b5610e514518b90e52125445c9d66785151d1253ac28c75a12c192ed3833427ceb2143ac7309918251838cc114f26219a8e8da4c47191629a42866931304fd098982535210284e33044a45b4e3214eb21c42437c66a6219aa685c8729354c433509304a711d2624242126f8d129c758509091168f89f9311293ad8325d870a2af2584c28334458719823958d6bc2da62cc7b0216562c4c56d634c483acc11164258569c614bd8c69895bc61561039466b02c68424eb5bd6d66c16f3058518b17b53ccf1450439be30466ada98830451897604689d6ccaae1822c43344d56f20415929a5099a424d51251852ca494cd036a6a8489a88b146728988b6aa27e97216f2f6d68c598569c594b1b322f25bd9b51507)
(k 9 15 0x424c11ca31c1fceb07499a4fc15f2e4cd28a2f25b4d53f49f0c38be4fc8385448493f1fdd31451312125146b10928a142668fed58424608e51fa508b68594c13f4cd47c87022d5728a84822d0917260829c634bcaae4599a0a29425446b3accf06f8c126c28c2146397a2c44c9d6129614a296d4241825c9312622f56d24a514495290749fa4fc94a9a668c29452da33509145066b0a8f8a89c67593e11f394565852c22b22b26142854957d770af8728c14d4a898962cb0ade19a424a28668eb28a3b8a28fd2e5790b79ca6c49c95110915a15a25ce5604688929452de2e4a8822d1f394fd5b487109043a62424c108316f2f24599a0b67599ecd811a2044a9467588b13f2528486f93619a19a718424d51c64c823e44895102668eb5342e4848a692528a5dccd0af99a71a524f82ca7e90928a1fa34475982136638d60b299a3955f0cd5b412e5084d99a22cfd47c182334831161822626f84c460b0266ccd26d6f0cd072abe948bc9310c1116509fa7190e1293142e43bcc48c54a5570a341c10628cef025ca13ac6698abb99e2583049b08394631ceb0eb252515090eb0fd4749c9452121824246686a8cd3f5d10cd16125d8f09f9294244a4fd28abc93e0cd1d628ab1b4e41c212b69252ca5157733c594728c5aa24e4b6826ccd2a2304c70bb8cf5b4949355142be3984a47328a46859492b824449b26a7582846b0c11d61424c45b099182359c60b92924a4cd0752a21acd526c2c69f93122cfd21d83))))
(br 80
(k 9 18 0x1722da58d310a2a623066ad8525da70a896d3ac3945b4e321a98b0e2122127588499a28a28a989cabb8394b91aa0971de5cd59515070bb96f5d47285344399a2de728e602e8c14c56d2ea30a5b472a6a2a25b45643acc6aa25b5a717b515252e45149a96d38c0df4d455cbba8a54837d752da4c50914d304534e5435810334a28d99633953116353417258c672de678678534a32426a92ed385b4b9a3a58cb6b1a2da5186d2426094d0cd1c631a5ece54c42e41ca439c675b0e30a62430ac5ade10928ac28729455b4bab4221239421a608ac8b93958d09a97238c86aea31a2122a5a116f66d45764179494b913129a868d09750cd1d62e4e55158155c212ba9310c68cd1caac8c5aa25c85bcb9ab258d4515923a514d541c63017247466ada11d5d55129ac584256d29abb9462622be2a4354c5aa28eb1a1252e4719d69f860c5b4b1a9a668534cd1ca2b8a88b6a8a1be929351ca5c804b8c36355f2de5cd1d28a30a4fc066982888e560cd096f5dd6d524334b69455e4d5075aa24c49094506aada2e41d589474e33f40c68c2a42afa3a5d549131029267b5eba9092f2bb87eac6a2817f6355f4946297505e557604eb26251418d495812ea515635342c6909091211d6608618ba8354cd21261aae31a30a9092eaf8514c697555c24a66892982bb9de199334908a68cca4a6085e4c29775d45d5454257b56529)
(k 9 15 0xe319a2c672853c5c96318633898ade6782e4b690d21d3f1211291821cd1d0e5434b296318a5b5451fa19e909161352e42e4d55441fa5151d1720e51fad0872b0a618b18b1a522e4eb4949769c302b796d2ca21225275838d813f4b305c9293ac53cfd37c212608eb262908544b6a62538b29612625b42e494baa0fd474b68eb4942e46aaa24b84fd1d25218b262719293ac2e4a49850d5594fd1610d52c2435654848761c62ca799d31667b4262419ecc8c11cac28c2989394608e310e2e466ada988514b0af626a5156f0334c10e33ad8b594394a2b0aec86a8b921a688316bd973564b09894a4474a285c945594fd13521a5840df4d4929723347285993138c86ada17238c3950d5942645c8cf0571c6434e55158155c594544664a899a4756103358d2123f48718524ab19720458cd634c5aca2f65ccb7ab22da3f563514424a28fd355070d1061952728ac96d1631ca5b5451723a85c8d52522c63f4b6a8a66821ac0aca19a25243581242ac8605730549ca58d852daa2a4a0cd1d69f94515928a9486148ea92514fd38d77))))
(br 230
(br 60
(br 193
(k 8 14 0x58c62ca796f2c6678c59634fc062a62849495b45456525da723a5b4d516d5145e4baa6a594a68a294d4a457c778bc9fa718a69652da928948a49292f27e8a49315ec58cb297b2daa299abb861898b8e1095b57729e2da2daa7909262bd8b684c5090775256f16d2f24c4e32527581aaa4ada4a42da88af27eb0e0873ac518b697514d62c9d06c47eada9885d49ab162da6144396369cccaa25c87e9aa8382e4518b61cc358bc9293341ace32a216d2628890d05b4cd28a4d8fd47c87071951294758a89652da8e8de0b1a8a14a4c4fd1d4182af9c623aa88cd24cc7)
(k 9 16 0x5d492b825942b26a90d2cad98b78ceacaa885451d0d5425350c598118516f72d5916f2f6cdaae0a35640a362d452f6b2a0e1af1af376498c36845bd9b19b16d26accb96bb99e131292b785dd49272ba81fa334929096849caeeb69510544a92945eca8a120e3614474a796d61d4916d17b2da5458b4e56517517562c2ee5d5ab61451468484b0a212b29751653325d4cf5ec6745fcc5aea2eac2aa228a4e4285090c7172a8a6a336342c586a9756146849891f6656d565a70bf98e1392425e4d530c37c604c295131c86a6216506fd8b47d6d4e4684d5ab22ee66cd0af2a2a9a14d614bc8bcaae30a5e4c09750c76ac67ab20c7999515790c5aee535750baaae06198a675255dd593bc1b1515631b15d414563d572c65dd793f52911d2121d61816ac7590e3f8a68ba94d28466a3e1213545d52933c20e4d8408e33ac41d09075ade2da614a6a3e38c9f09a94d0b95e4c28b20fe0e52b56f1c6508c2a1a13923ab68b697512e6155929a8f90e1792724856d2ea534cf66c2124589b04a57933431ce327c334758e3564b694d26a5941fc5d49aade38d791643ac719420b2b0a534ac9be34471a1a0a52ea669851ca8f90e08b2e455d2917523a7199e25822c7599e11d2da7e8b78973ac4745b47198b3ad9b1ab1492525351f6cd870ac909684a68c5b0a1595bc4e4b914d4a4719d6ab85e4eb2f62de4e830aa89352847485d53947cb90fd3326aa0e3181cc7713a41c23a26c5c9823168394d31c4fc8390224219e0c758cc12e4494cd0fd2428eb6a142494a88c7090b168e9090490fe31c7e9724b9261592dabf97b31629a5bc2de439d6c384b94d043ade15a8f9d60e52b43165b4cd354cf55c284669291594957730d5f))
(br 80
(k 9 15 0x5cb12b188e9512c653453d7557c2424985d43ad5f4a45c94533c634a2b56ac87e9b128a1720d52e49329228a67b1a172a88544b90d552428ad698527e6850960d6d0186a6b125d563061963544a2ade19e242424514cd182628c28e3125275510c14d55906090e22ccf12e1ca304a570c664c48a89092b2c2b5a292262c494d3f41fa8e851a129fada53b4e189306b782e484b0a11d615490b923a9a94d57c26a4c4c2aa21d63954d58c5d41dd6f33269c57d8527e1a71c6c4871b069894d5b58716d2ea12930aa293563c23aa48615492f2b6abe0eb29e4754918507eb0a212604e55b5310b6a129ab1205d4a5302c69796145d484862925304615453ac19a4959911d24a4d4c1145425a15645d4bc8eb094a8a3ac2a4c328c28a62d7533c72a9aab832c23ac49752056f0678cd56460c0c621d8332c5eccf544b902e66699eaca8a18d4742e625d59514d541c3560a3182378c29452f25b48766c09713aa290ec18849866582a4b90e514a2a4c0a8a03698a518a69522ea2ea9298d3052933c3047286aca296f524515293f4d517521a514135634c105b4c1524a29813f51d38c1115b45b4cf18557c94a921ab2de928628c69debaab21833bc5d4fd2f65b54533577)
(k 9 15 0x17214f2c63396f33c28c21ce519a988425630a8b1a2c67e96d21d3f0619314345151d252564565352daa28498cf4847e9161852e40b953c8496d5940d11d6c1aca8eac2a88a89613322a2b196d075a42ac8bd96d5152525da714521a2ca514869a232c1728499e23a2b25b5451d45b4b288e85bcb335549252514cd05eccd56418aac96d515250c0b622da564949d611d2621fca527e4a58d15f3f43bcb6a8a71aee2c23545846a8ae0c11d6b19812ee4c56f0b926271853d651655241d6b7ada11d3040a94758921275ac2c1858d510d510e2a23626250960d6d0d12da3129fac218d1b45dc42499272519210871322e4849d6b2b4e17730a544c69811b423a605492727e862d650e9292c2a42161474909353ad5f0c2a3a23a495614a5870b91d63446a9492c24e4cc866ab2dd98918b11f5b41825cb1243862cc0a1217b2de60ab2625210870ae5999e1895bc2dacc9492722725b5896841d630599272ac8b296f1c638662c68ada0e318d351fa438848c11c613521dc31a23f499066916312728a78eb1720c64393930462cb797b4843ac5b4cd18922d0933da70848eb23ab08c68684c0a42b293562c2c2604a4a3a11f30490ab2c2862c48472b0ae182cd8933262cd11a16056d57c49424a8eb1a199604c6a8a94aae1aa1395642e5890d11720eb18c514d12744245c9aa4c823eb6b1a5cc564a8b0a2b2c5831a5c9965bd8921da71892922da62c9d1091513324251d5846a89c8e923e5cabe2ca1852da4e874972a883349b2ee21c6aa9221249462c424eb4756160c4246a83f8a92e458d4533d07)))
(br 240
(br 80
(k 9 15 0x131186b78314c48c35d4b98d98cf5ed5909a9454c426230d7f2ea51467a9ab184a460535181544c4ac6129129684c50848c1685350d55455906a87e97230c849263ac24a5d52933c674bfb56af92ed383125e5350c69a15e5450c4a4aa6ac606758d31219ec2a3aa49750bc99a6054d57c0ccba6484a2b56bfa4ad697914f2f2c68e09255d4093186a7b42634515796155917531a4846343f4baa3a484bc90962c3424948492133cbcb323065e4a6a8a1b1664d08a510924a9f8e58cd98b57c5e983212d6adeb6aee06151d26aafa921d658c98a9a30230aa78c294d62c614c5ac623a48424a394873ad6f5446244449884c4a30a4a22474989d6b790d60c0eb5bc3958b5255f29ab6b0e2ea5342124c4668c626a474815bc30a17b305251caac84f95910e32c67aa22b25e4b78c699e9a97214d0d9ae63bc5c99eaca8a14d57ca885ca6a0cf29aacaf63f426a31559514d541c5b414aba93121203ace5274718d557d6d0c68c69853f4d5475491890c1181425491a11896056d4d4664182425a12f2c281c6ee91d3057508e94a4d4c08e5252c6ab21994d424abbb422e6615590614c596d684bcaee1a7336c2ab26786657531a94a8a06192928c678e55145e472a6218b47c678bca5238ceb53557)
(k 9 14 0x8696130a5444942e5653446a833a8e93161c182ccaee718b28d528a1be1072744b8c158cb90c12a237c9b05caa2514315250772ae719d62e4719215949282cd2511d3ac83b161c659acaa89450b29632de4585caa21d671a6a0c58e36243345dc599c651549594fd21da70615310872c69f828ad8aca584212b2aa24bb4e161474bd96d14f2da584a31652c67e84256d11d584eb61c474848524a290e668a48c496d474e35dc312b698d23a17cb19610b696510ea499a1723542c6318875bc475615450760c24a2e46190924cd583449d0748b310ea499a362718aca4abb86690916130a5444758d1b43547198b0c5a928e9fa0594cd62d772c216d23aa4b0a908585210c28c55851d26a75b0e2da5245b45b4c2b164e8749722126347e96d3545b4928d898d4756141c4941b568d850b96855904e8b96151d0b6b425dd090e33ad5757c29229262a3a1a11d6bf9614946041d65dd7b18aaca8a9485145c8484d51724a42ccb6a8a66851466a3a718618cd2cc5cb325bc94945129315255dc1215248e9453349a8ac9454941165494519a0c3484a79465384755128a23a564618b928a9292ed38a28a291604597260a3a0e52cd2518131233a2f82e5812de62c8b4242de11638d6d62cbd8b28e362429461b0a90aae31a5ec51858c5999a28d4541ccf))
(k 0 0 0x0)))))))
(br 111
(br 171
(k 9 16 0xb307292e11a2ea3047726c2946a9661822b2af8848b91d61d6a29321363ad4d27c14e458609360e2182468b932c87035427cb921c8b08b08b4a4408b932c5999ed98314668cf28c15f33d9f2cc1475d421c2e55f29ab6b4e21210e6089a945614304d3a62b79361d621c424988c10cd16d3048726c1d6534cd0c2a12534c51824f862cbdafa0eeaf99ef1828a548c533c1dc4f916322c095f2525e4c59973046685499e5983049929a18a3046f098935304a690e4db662584d8f50eb16d2ea5bc43494a124d98a1d60ee2b25b4a6a3e51c9b3045b4234b7936212304eb32c16638c4b0948b91fca396f26c304eb27c1ca2c44c4b932c5347582e56d4c4cd084a925644c4e513126a5c98243828ea2aea624a68c5028accb42d984c490982262728524ba90237268545425975b40ac90e658b365c21c7757cbd99ecd81a74d494a125c8e514516d2e4a6884a52668514949661165d45149aa125c99e21a26c7589a8528cf5146150d252848e53140c54949a972292948a6a1a608f61351e45649a945145525971313f4212ac9750c2aea425451451756241092eacb9d6304515315b47e90ed38304598775bccbabe146a68cb95f0cd1e45157503b9aa2a49a98217212ea2a12678664d0afa5649885e4c5b0e5d54d0ba97b515494a4c3)
(br 163
(k 7 10 0x30a33c61a62b78a8861a620eb514a8b0669c65a624fc28a9893520c312c28c127eba90e17251410262a621029a99e28a46c86a9ab6828ac086cd455d57914d2425d431467a8ab98988ba96d28a314eb5bc21a3953112924218686b0a24229d4d5ed59)
(k 9 15 0x26216d5349f8eb60c18a4d4a8ac617b2e6608c356460c9a856491314758a9186b699e1091863accf0a695133c24aa893560d632e6d785cdab1851a15b430d5f2e66781863a85143c98628a7599eb6b063b831ad5b0a68426a544b933c831963ac494c357cc184d4beaa2515630d095f33c524c48a2949685835b54f04385c92933c6582da6797321c8b6cc30a53462c7e8a34fc8702186b21ca78a694558ccf60c18a3345c8fe252a28fd046c988989725256d1fa668cb182438212524c4b0ab687eac6a78f65382ea5f54f212172c09490849724353557c30c172a78eb0a2aea57d51292484a2b4e2be8d98628a28ad093f32c1725159b13126a51490b664199eb685c8c5a523047582e49498a3047b1861452e4212484c54a4242a784854f1863b9aa67ab216d33e046da160d6d36662ccf17c19ed985c90d1ec0a49c669cba99ec1adaa794e084b0226a98ade29e172c09092921720b94246199e3053557c15f6149f93133424a614cd1ca30aa29721252442fac2a423acc11310ef47c2e46a99e61ab217530c1226086099672818272a628884d4ac89a9594358527e26a394608618c169d312e45145f4ac9896142129a9a52ea515a11850fe514729354c4514362a49512ea6258508d909514ba92505ca129ab42c18929314fccf5b48765c2124c457cb78eb2da4d9820b6a1a4a4b7936628af84a50916f4c49b15f306a78b69d64f80eab695f69c948b6a360afb0a4c56d5bcc309b14d2528f8948d5236c1830a2955f306a78eb27c1a75449a92929a29a8db0647cc325c53834e988a529a3ac083292b6a622da84b3629ac199605f56d524a69622625c99a1492625292915125214e9a94d24427ceb04c56f2daa8949252535213042ea62d6d2be1d62be948989fa3584a4eb26a316525315bcc321d87)))
(br 103
(br 171
(k 9 15 0x16d0b6ab29282dad09852e6be830d855645dc2f2be91692a8a0ef30c5683bcaf96d30c5b4af91666a420524c523a3c93528c534bc9a10d0a8a53481094979494b91451724449294d3ac2e494a3a548af8494bca8a534a90a729a524c508b186494ef335750c50629222da8e86298690865c5c96d2f20861dcb6869d7d65cc3514a90634c098a5d5591751de2ee564be97531545069585314afa9a069ca96e4bca8a18a988bca42b699a8d85e8c4b0a2da615592922525257526a1853142f2615b9332644d08779355d46e45e4beb62684c528c5d4bc98534232268494aee1a1177342ba95a30a38afa54a8a848c29490c29356054d08d8d55b49293529a428a697d14d2fa5258116d24acc99a092b0216d5dcaf8c51dc778e3236c2a42ac8c29912da1c64a5815349ab4a15923ac28a694a1594749a9252e4152a69494a47185651d1855351b6344d42da685351ea5e4b929a52452462a5238d753040a9514314a7ab2524cd0e33ac38c31256462ada8d9454c42ea2cd6f2fa09714621cad18a2cd45424e5)
(br 163
(k 7 10 0x1d61d6c0ade0815148890905ddb95142a54d26aba85c9891115e42e4a2a12628425352a28eada1823941d6ba82e4c2986bd875adea886a85d4c35ec9085c8e5514ef0c119a2ea5e9091093956d0a316f20c4585bccd29c7b0cb96d5eca3196bb8614bba362121968d8368ca2426a94661842460a522e4eb31559)
(br 131
(k 6 10 0x2ea848495590c6ab269cbdaa26649a975135635590b1b1a614baaa260834eb1aa25497219a2b254456535304166668c15ec31a395590b954491354152b18ba8524c2ae66647799a19a294e556545)
(br 187
(k 9 16 0x61417d484c1354060b1a9499a46c72921534ba884a6aaf85d53508db1224294a9a1662863bc870c298d5ccbc97f14a4d47792e15221c4b986252644bc8928c52a4a75156312104b8854a4c517211b4844d4a2a125187dc6191b57c29c9fa860a353430cd524a77820c8892529a36836859214518f61862e429a515b346c6729c4fc8484f94f46c77314cd0e30a2925234b30a6a8a628a5394314a6834e94b02484cca4a4d429a8d97d0c54a492bba12131a6058512153438cf51294949a8e234a14f614484369812e6d2a3a242a681b5812429294a608bd8eb0fe1b362d430c31729a8948c328a304c697b3bc1d6928d528a29e8d81ea6958531694a1262aeaac8515492ea694c88729452ead08658c317517c3bade19a4843c838d8d2426089294539418969cc8a628d85c8644bc9b16e4d0a8a37268462cd08c314612628cc54c51b4247342129a884a92d88754a492ed99a55d59709299a4845c8790564c5484a2a3624260832ecca623aca29ca0728c498a6853146ca2a1217b1d6ac94928abab5a19a3948e8754668a34c4a4a125d492a7e090ab25242343f86a87130d993342925651128a728634911d6484c12956d)
(br 203
(k 9 13 0x62c47490a9e3ac355490634c12e53557c0c3524c11ca0c16348482f260a6aba972044b1698a36185262292424bc9916858305692569ce2afaa2ada17531413530ac6982514b90ef1751791468492118262a5203188b242c585d483146a78c3304729aaac8b997515c5189317a2e5590484c54c446c71b0a28a205a1172b685bd8b0b914517211d684a95b59f17c1752e45d545185242152a29751468dada07b06528c60a520c64d4b9564c3025cc12e41a72eaa4959312e98ba945236d0adaa794e17d30262d6f0e98c3316494495a118528a98afa1751ca718728a546c26a60972c48395450a297226254579312c58544a91d64851d0a89a1724c4aea1ca5d46a884a8aa4b06b68725850ef4fc24a514ba93e2eaa7af230a6849fada19a424ba8e528ab98729092425d43d46a8e524a5d551072b429aadeac82e45499a08eaa252494b5e4fcc11250b919ad78fe302d2982494848e50b7a4a5f5512da16d302608e52129a92205f4c15648d951614b6a4211d38c2f4609494a4eb57c87)
(k 8 16 0x4a47b15f2e6d783d8c30fe25275afe0f63143fa9e23a5143ada30948b957cb9b5e098afab18ac8b91d64855f53c831520c5152a28d0862a628d8eb07598a1d6afa521ea3ac62cc1ac65cdaf16d0b914ab18528b962c2be949d6bf8614be97557cb68485593142eaa88319825c8909a12a24c51b16d5154f1ac2a22523545caf633eb9ab21721725242e4a930c544c18b91836854f0a91512ea424b93ad6d1290489212da60986090ab24891b172a7abe3b828c1214c50946c42545172b68519350d9a3610928c90a52628b9564262b782ea2ea8d94662951066945314a88ca2e5590c285196f564c4881484c52ea8d8609722360e2849252ea535455b4c301729ab3eb98394172d0ae62365246050960d9f0a31729fada28a1a11351e452ada50d9f5bc87004bb86e6ab2a882e49733e62583084b06d0adaa785358d0b92b25449492529a4d491125484129314b6999334534a95156329da7))))))
(br 83
(k 9 14 0x1491632ea43854a9a7e8a30909571223191129a15718ca316d121544bd8475472f6be94d159292a28f64e8a88bca622a23155916d1575e40ee27cc55654d46c514ac824a5d4ef175315590a51faa2aee28a988bc9872ea1de316ac8c52ea518b19755fd4d4a4c30751ca4944c484826a9890921c61842498aa217b4253560c9d5bc6147297529a12129aac8a683c8518bd1ca84ada9898a03157f5b5312ea10e9f94d5451b072ab2146394395592ea0c328d354250d05654d10e234cd021c6366cc189a94d18a6194614a1ec41ca68c621ce55141492ea66898925305430732ea1755249099a1865dca33152932c13528a518e54c45282da5bd9b0fd1773bd831cc5dd4f1311851574c4a68b6b06c58908244a55b4aba9e318ab8a50f529a2959f14d2b28d8ac8524e55b4a783949a9fab1a624985c8565213d4bb96d2c63f4a890630e18cb795762ca49354c43d42954326a14a4d4fd4748730429a4a5a729e1522ea5e89894d2b29493e3065d44c490949222b689f84c4c294d66cc18e6c58c1a9e318564a4aee614a68ef059a8a252a695146c5344758551c30a514fd0b79855655105cb0a2f4564e52424456d4c487334e3)
(k 9 16 0x2eaac82b2c2abe5b54915953419c5b4bab0e3041663988b16d29a2da252ba8eec38c3a8e3326343025f4c6a521fa35487234ba94d1751aa25257ca68c51cc7755cc33343ac524b69822da5d4a6b0e3120c36155f17219a21a6091aab83f8304b955c3042e5455b54732c18218d24260abe3142be5d54929a4a4fd30c1295d4c11ca0f63f8608b90b694521d830ae1825145c8f60c1242af9450c1146b69864d85145d4ab9634a46f0acaea1ca2e56d2c63d8ba96312942490986629964b8ac85d48121c18a58d450b1a8a2e44d8bd1ec51417a4e8cd1ec18a5156307328c631fc0cd564b928a4f8524a6abe51457c5146083f922aca6a07f306b182e47f306af8ac963262b7aa24399683829a4e91209f51c3384a58d16d23eaf9751dc2daa89492b21fa5d57729a29a5d52921cc10c297d57cac96d2ea1aa524ba92905355f2da6a8eec382525147307321d835dc1732f25f5291dd570a68875145d4535594a5473341255149491b60c46d870b91295dca28f62525dc9f1a129a4fc8d898a3e0b90795141edab1fc57ca4975146c1aee09a9225dca492157c52484b922443faee23ec28c1a7eb685143faee0c3514c69216149fab2cb90e12e29a3f82e497262514a68a3185262534a28be26c61a3eab824a4eafa35429a43a8a838ba97d17529a60d4503057528a485594a54732c1ea608262a494d2ee5d4c10b69352ea608bd564870988a6a426693e2b255c61c2ea518910fe5157721ccb38cef)))))))
(vacT 165))))))))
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
(vacF 157)
(up
(br 112
(br 154
(br 177
(k 9 16 0x2c44a4634c08d92c24a5932fabf821c364512cc23cbb19e1b22c4a89a6ab815a62afa16a9497f19e1a65bc7785bcad17aa88bf95719e2d477a2a0b55bcbfaba14e16b35a8f8b32b4a081ed1f27a33cb505bca716aca97f2ba629b2b084a57f05748f08f29c7dafe7387295d2c54d2dc16e7c8c705f58f2b4ad99f16e31cb106cac25f42ac0b331595176b08c72643bcb75dc17abc8aeab611e5f4ae8fb0cf2659f05eac26cafe2fa2dc6388f0be97718e8f98f056aee63c5f57f654a70be9996142fa67cc55b56b17f19e23c33cb13ed574e417d544478bea7263823c9b2ec4a4bf96a1392fe67d7d0a12fac681362b4af11e524acafe5aaf2199564bc8a49ca2fa5d8cf67c639574e4a88588c715e17d4e4cf17615e31cbeaee4c8a489488f55cb55ac5e4bb84dac24e5410368b523c15726c4785fd7b2ae429ca1362b42a256a3e3bc911492d4b709c98f2a2478a49792fa15967c23d5731e9c84caa28f9761562da5f5572a23645a99e7d8d78b59de19d4f42dca8ac2b78bea6e1425f4564c69b117d4e46d1595ec33c5b9b22f211e9486e88f16eac96abfaba6a85d83bc7d31c3541766a93218f354fb24447ca90bb1a62c25e4be98e02b48f2ecd53eca0a722d411e5d8d317917f2d6359610b73bcb50c916611e5d823cb59aa5dcd3265153a42445089d19f4e42debc856ac23626358b544ab8274c908531c2b46a4c790a15129abd8b0aae8a8b095703d90a63a726281565b82145fcb70bc99526ce76942dcc92f58b15117a5344e98d314d929c29a628c698e3742c2ab93d1393022e26058b0d95854d0ad064ac262d4d0c74f4294dd18d0a53749e94ea8b0e0d90d55458d5e40d96953d31a18b63431c6aa7a32429cdd544abad64c8bc862d9d16e29c264c58d933a3a5954f45b4b0aae2e219e3e57952cb506a9b217b1b2a8a6e13a32a2a24e59d31a5eaf2272b6816e2ccbd365615052f)
(br 187
(k 8 12 0xa315e2dcb686bc7d9aab08b5a0eae864cae98116d67c0c5b9a50946c6ab206b49d06ab9ab6b322cc5798a6a463afacf8d95243bc3bc6f0628f2284c706e97616e7782dca35746345ac83b3e13628418a3c8a0942519de63b3204c96e778b59b218e3641de5197f2dd5d5855b4e4674c6821cbb1668f88f82b5390ad3659529c17c29cc71492da94827262b2a3957d2deb585bc94b02302f082ec599ca2fec0b3e18511f18ab093a12628c419aa6c96a0d515a728d93ec35e5196d16b1765f55b02cd5b58494afeaeaae0c56645b46ca724bc181575071d22825f53904e9662da63a5e3083555b0ab16a3556d0c08c597d3024ea0e0b52bcd55757f0ae85a95e26c5998a0b52bcd53954b)
(br 197
(k 9 15 0x1322b42bc6394e9782bc1aa73afea69075743262bcbf9aa1616942b26aaba9e8ae93d0c5192518568dd1a67c8ae82f251ac2cd98331e6a8365951925c45c42b2364c50d931d9529c2f5794bd515bc3e46a86a86a4c097d67c2b2364d515939d3d5fc5656f574a48635970af18ecf85b8b115618e2bc5b9aaa69610c518e18e2bcd55241aabc9830698be99e2fa5b9aa0cf67cae8465a9634c0962a686e9b95657f056b4a374374604c696618d65da55652f4e40ef61cd50c91b231c31c579aa0569565b9f28f83a4e697a4f4ae8598b736457415ac88d92bad298f2f26a8314a31b27cade16628c568b706c97a1462bcdd0b72b5c30c763406a9329e8bd15a17a31dcd2841462b4ab18e64bf20679aa1663bcc736a6f4d698f6bc77946e185e86eb5263c375b50ab3bdb10518af3558d6441566382a44297a375b103edcd1925e8194bd4f4d929d2f5456b0d2a5e3a412f604ad5b409e94e635712faa885a818e9796a354ef5b5870534c6a5e5bd5103658d302bf82ac639de29a6ca5eac83949ca0e18e978c08bf92f4e4ad5b5790bc9aa1b215e0af1664e88f39c559e641c0af5657b04da525a8d93557f5754b)
(k 9 15 0x1aa5a89797f634ab8a6862aae2de1aa77a968a8649992f25fc504cc9795bc0b54a59b19968462aaeae80e66286397f2bd4d0c39992fee18e2b3ea495d035463b4e02854169cc767d1f033ea095d6a45b98e3558756c15a1aa7798d18ec3a9633e0d329c6a95a15a8395d0c71665f457431d9f1cc2b4ae93662aae9c83ec3243245e9f6b0aa234e1af2bcbfa9aae84a57f057afe2fe83a9a1b25f463a9206cac22f52f12f20e4388f856a5e57aa2b58799070d94bc584af0f920e19231c5ea5ec3833a6c97b18e4c82b5910ad1922f5612bd6b2f2b785e56f063b0e5bc15a9781f2b795a3bd072d56d02b5295fd5d52c5844bd870cf5742f46989795a16f2c2569b257423e5395d6cc7317d0b7a2a3946eb6a0b53246795a162ae90e0b11ce2d4d325e18e2f4d92ba4d84dcb79292d47d82b48f2feae8638cf132252a496f5ad9f55d8109c9aa2a22da9cb4e5fc34ea8816631d8d10ed38c683558d5b4c0b3e9c8cc8374c8b3ed399935494aba0e71762cd9f094b3e57a72bf832eda999544634c2863b6a0dd2bd992c29ca5eb58a08d92f20af4bc7483549b15e4a55d2f2bfa964dc1b216a3659519350416e6a863a0eae8bf868d2f1aa584b5a2a282354b5aa20bf96a3226397b3555d2bdef0ca96a09798e5ec6c8d55456b02cc74b22a8a82322322674bd860cc898e5ecd541cbfabae383a4b517f0c72823145e4d53cc1aa5049d41d5d67d6f1811a51b24d8b686758131a365c52520b747cb78bf8d93e41924dc47b6673864cbb09b314b896f2dacd97b326638d94bca76542dc6392f2de25e39c871812da6459f5ac5842f667cbb17f2dc679aa7d8b68c899e3360a109d675913556f0d525219b3556f5fd5d55d59))))
(br 138
(br 156
(br 104
(k 8 13 0x16b2c25cc52cb0afe56c5f4a698959c6a9615a44e91626c5b84891ebe8850ab9615a4be90609d65423c4eafa0b726c2fa2c46d13a579aa3c98a27e14d2c2f29795ac2fabfa9656dcd5ccab95b2fe59c26c3996e2b647831d5116106e9469bab6578b995b0a689d4bc29a4a91eab9060a30c49ba63aa233a6346eab62fa6245caae4cb0217331aca8b589eae659c6553f2ceb68dd2fa518624be973374c75441463541aa6ad691691e52f5cc20c698624b4ae65885b82d25799e63c833556708c96d2d258ad6a68c498d0354cf16731d8917d3bd6d2c208333c638625670d51f26257f25e47ad2a5b1606a48f5f45f4d5534bc82bc5f4c491ea58136244b395e2ecd5535690dd29a2fa3145e89d23c5f4a69952ec6782a4732dc19d2746e932176274c529d5758c5b431a31da70af5b4b0ab65f431c7786398d2d2c4a960be976b08c755d77)
(k 9 16 0x29a30e63c62855cb398ad98a695b2bd6d0b689797f6c4c686a92f5a54b0c4ada5853f62c1763686285d9aa488b38a6ab65dcc708f037977314bb16e31d5718932a0d556cabb1a316177625570639575dcb1a96be94d5e49916302d25fdbf16ec5ace05eafa47ac6a682ee63b621995b4b0b1aa58d0831e5349918923c5bac65dcc555c063b3a6b5a15dc2ae4eb122c60f331463a960bbafe62aaebe85a58b535790b09595fcb18bb8b9977294c717a18d584584b48c9ab2b98b6aee58c5b4be85f5733e4214bd0b197711a5e8bbb8240aae62b2a5385f557063a7a2c2c6ab21aaa684396306aac631c37577684410284599612f58d17d58cb68b097d5dc6d13d1ba5b4c6866446966e78ef07797a295a56341a631dcf34a9e8728c69c36656d5642daac84bc7311aca97d5442c4468d55358b0b71990a35b431c7367c33c638b394d2a2558638e6c58a696d16d55c2ed6958c2ec3f87796e31d7731431c1723f96918e6986e8b9176578ab8534bb2aeb198b0a30c5ab25f4b18beaae5349d0a8a5e638e606e98e5a5590a690a23c468a3544af314a71590da34e0c52dc698e6e3828d6d06d5672feacb1a5a4af16d31a37408f33c699692c434c6791a3554d0bd16e11a518628d517a5f46e85c91ad8aa22fe25e16e9f97f28c284315b563431adb97f5a55962c8b15911a2c630a12a59cc28cf624614b955d7d0cb98956459cb097f5f41a570c6d58d565853742fa4a8e50c49952faa8b1667c34ac2ab258d3d0468b11a6c58be98e3554d2656b))
(br 166
(br 197
(k 9 15 0x325892b25a45484789fab2224548519925e8d48698b39e6b48978d50c92141ce3548f34c9961c64461c45ad218e5a5372fe0c918d0d55a48b0c929d7f075d6922c3246394e97a960d34646482dc6ab6218a324a331a4586994e9faf21615fc2a2408b08b497b31d8959c9f8b393f2d227e20c31c9b9920b497b59c8306392a648d2c482bcb39062d23c96251822c5bb2214a3144ab121ac4591eb482a258d891522dd910811d72f69b8a599f30e58c8f16eb490605bad24093713a3c820cc716e64a5e2c21622240d6488b388f2c4449060912bc5b8b11e5691910bd5a45b8578b71e57917d0b1112b48b4857ace41b126a9a22fe67c2cc698c908d0ab2c4a30e71625b8bc9aa9f87388d0ab35435469446ace518c90a911a322bc8c96c4322df855a3e63aa218e2dc2c2355dd34abfad2b58698bd9aa1a62f65bac6169302ee8c6b9eb58b48628519693442fa5a4a31aa464c498e28cb4b2a2ac564b48146d8b125a519315bf2bc2dc2d25b8a71461666991e19333e5198d2d257afe0639a2c48b104782548319268b1208520c47962234a306257d08d5a4c5354cf59c5e416263ad210e15e6382adbf06f5ecef28d370d318d1925b8644ab04ab122c5190c519e468598a7324a34fd5d)
(k 8 12 0x18a1a618a27e55c9b3557922c0c92745786498ab883249d2a4a70a51893146249d0b498ab08a395716916959cab946322324b48c54bcc71790b111215e3145b83e9623cad26a9a209d1732645399264462434c2dc4c8a3344951692f5610bc9a21921925e4d128c7486382744a992c48d32653706886b1a609d12a6895d6249904aac2675691d2beb022ce18e584bd1572ce2bc17f19e6aaaed985851917f33ebe8c93024c8be89798e53af22ce55c3bc8fb4e1de17a629aa17a354bdac2b582c47d18a16959db51cd08d3142fe5e48f2ce2d262b6a6a82cc62a8e5e4b999f0991b323c7399f5fc6798aab85e8a715e19f23c678af315675f55d5640b134c9918d02891e588628b3aba345892dc26405ead268b0e978678bd18a15d5fc97af605e98a2a4a7189345692dd610c39322fa624c697b5743124c85d8314b388f1e4af5a4d135563))
(br 158
(k 9 15 0x3162745e8b52ce0b496617d5a4d15fc5653f39c61c58cc5ad651c51cd13e459cb793f17d604488a913a04a9322a48f2d5890b198b5f41a223cb519e2bc518b75758b62416362d5d5640d11695758962c61d632b2b082d4ceac25a4b685785793aac857816a28d5d2d2bf99e0a34fc574b78b92bc2bab09592d2bf8be13f2de5a4b1ab254415e3c8b534428cb923d8b5acd515b08f5640d523cb0ade5798b1612b61895bc9f97f5640c72bd510c72b2b794eca85bd5b3160638d562d6f0c795eb3aa2063b3e62c57aceacad60638d5265a916131659cb7ad205ad6f0b559d8b264604b78bf8af16916ab7b165cb122de264275890af0614b518e5093a6aab2ae9e62c631216a2f46eb2a598b998962c60433659ade19d172584b69a2b4a8e18e06259531d6f2c6538c59950c497131e1e4624dd62d6f16958cd1062499604b182cc2acc70b328dc30b718e2e46b5cd1892bdb104698f624b88d55a58b5ad5117b14262c624284d5316166b085bcc729d950af05c85c9612cccf0b314e638d562d6b5652f0a8ac6604c48b48c488d2fead9613161616556305bc995c42f65bc2fe6991a4db46ac96a2b658c62d51018d2cc5b8b54fcbfb1616611e5a8b75bcd30bb0b51762dd633542de4c8b531d595ace9)
(br 168
(k 8 12 0x5759562cc4ac22da2645f45e96d58547031c3e88d5f46e9325ace90bcade57415eae98f51c5acaea7e798214b08d882e454b9ab0b2a0b585acab5bd8b5a414631d6b5c58b2c664b3a5e8bd8cf16b19e0c7344a362c316b8b0a5640b362c4cad617a264564b098a3166394e3220a928c31c31ca72658b345953740c52ac63b1614e344628b89925e48507cade16b2ac63b16ce8172628a9655615b52f0c71461a25749b0d12f22de51d2f2d65782f4ae8af2fa6cd7956425e1a74bd6d2fa265791790dd66422c4695e05b9465e82e4a316eb6a7eb580af6452f1915ad6d2fa6889f9375758b0978b697d5a4654c497d55cd10bb15eb595d58cd5)
(k 9 14 0xbb84e873aee11e59c5e8b36056105a9770c55c433c31ae498ac4ac29f8c5862d8905c8c514229dad5dcaf0578578c739cb7aee04c98e47811e59c9d17a6395ec0a8e7982bd7f0bf936748634af18934a4da5e55c0c72457d18918b2eebf9e605aade5dd8908f15e08f58c5799ebf9573541775b45eade3aa31acd87d62d2f5e42f22f2314af18b15e67afe06991ec58d596931a579e6ae8bf87992f2c2578c497d17d79cc2862b4a4d8b68738b89ba2f5c50e92c21ba97b5605e91e6a8e9235950b508f08b39c9d0c719e2fe11eb796eab8c4864c8f5bc2ee4c83148f302c481e47393a6aafe79abaa381aab6aee3120d55b5e71572c22e45bb4a4d826d610c9132314f30dd09b2c662a5e136284316b6967694295633541895b45eac216f34a58cc54bca765422c5a86a9612ae2ae585852f416a3145d9aa604b086a97ac68b798b18b16a6aadabc838e62cccb6a13ac4b861610b5354bd04ea5e15628c5d9aa6eb2a386386c58625c35842f2c48ef3556d05b98a3166984799e18b33c628f3099199314e92ac1d2e398b5840bb17a2dc9118ad2850af230a644bf98b58cd56356b05c9565a8a316ee6b1659cc88c68bc9461c179c735632f25aafe2f2ab9aa1816245dcb38b9664b782d4c69a628cd53cd5d4fd59)))))
(br 158
(br 114
(k 9 13 0x5980fe839665c826c2852f2d60de4bcacac6b785bd5d15d564a68151292978e65986f5ad8b2dc16f57589055b169c94d25e11e4a43162bcab62458ce7151159644e28b1859ab2b7a5eb584c96f19f2ac163634b34bc2c659a9aa099e2a24fc4fcb30b39061bcaf094b1230258c7b0a493a5a49b823cbfad258d2939cad1593120911672fec5ad22feb1a525b8b69590f208f1632b4e70ac95e2cc7b5f429abe8be8beb025b47b28c2cebe82b4af1669b85c8a92522e49b95e568bf93f2dce731614b5f4c5b12b4a721662e658d370b6aa20af6242bcce932ac9635bc5a416aac99e1592e44796608f2d2ac8ac9692e4b762d2f3442ba4e57b2b65bc51d8f29ab48b5942e085a4d12ba19e838508b51693445c95eb380ad4bd696842dc4fcbb524fb12f2d618952cb516b1b2b79692ce15eb5aba0af5acb797d5440de634d1136a696e1515aca68a6ace5bc8316a2ce5bcb70a6ad2544b794b2bcd105a95e28c15e28ca11f52d4d194b6255d33d8b0ae95e2ac2fe5bc9b15e5d85a85b8bb346142c68b50b70af316bf936ae9392740832bcb59a21767da9aac85a539069cef1595bcb741c5757f15130a15130a5f5b12445a82feac98f34463d411f6252b5ad2dc82feb495e15e574cf52c2825ac4d8923649d2d212f5047d96b2444bc5656b2d4b71412d620e1495fc8394124c2b4ab2d4cf1671421a24896905098b2ceac9692924a4b52bc5ac7d8992fa2d46889b2ed8d58cd5)
(br 106
(k 9 15 0x7c94916b0fb2cec7a72c69221425243c83ecb3a82284504794a45ccb595b16e2f46386895e0b99767d8a118ea4a724e85c8b59612fe62459d074a44fcbfa9217d2922ced98b395edd85fd472c2c7ad25a825e64cbf96b2d5690b58b3afe5aaba3123ec3444bc8315e5a85ccbf9a29c84d8b395ea88172c2ace5fc59cb7857857857936ceafe5a8518639562fe4d9b2aea6e1733ecb584d9b209159c59cfb17f5ad395342de2de5ccb59425fc1e66341e4c88d926d7f2d60cf8f20f25acd96456f6742d418d1bcb716a31c3c2248bf8f2579421426eaceae82859f15e17d59cd106e98d59d5d4e49d564564a58c794d1f631e0c7b1268a960c715e9bab22fea496ab4824c518c7156b58fb16e023c4995a29a51ace4bcaf33c5b9a211e2de5b8bd3ec234634c7b2ab5922a886380f26354d2dc14657859c8306b2ce5783c96e4899e18959ca598e6882ce2dc9133cfb0d319e2dca6831cc7aa22d2a6b7a19e31c5b8af17f5342b4509b2c685f4b718e4ead69c8275672de0c715eb782d45191e2bd7f4dc4fc2feb79670af2f631d3730a5a81cebf8af16f614b50d111e6383656f2ce5b93ac4832abf96a05b8be9f96f36413223c625852d4710c70caafe2bcb5049a7e33cd96ec06b11e5a95e146638ab0e70de698364518be2bcb72756b5758b0f907c8e963cdcb1a5240c7ad2a68c8a5e688fb0674bb16e2bd2f20ea0baa2fa3ed850a0a525642feb58bfab2bd8b59490b5ade59d5931c9d0af0992ba1424e97d31c2645f45f59534411e5f4b59762dcfb245390ceb0e584654a08c2a52b59590379420b3ac262d8f2fa6894914129225e5acbfab2da846929615692d416a6785296b31c1f6778488b596a6785096731cab0ef0c88b793f2fe50ab2ae8ac96a2de4bc50967504b736563)
(br 90
(k 9 14 0x149161564a582825b92f5841ec5852f14941d8d58c2fe7382b46391e3bce920e1a5326b58ce8e92c2caa5e2c22fe292c4b0e1676250718929279a962ce1cec5858411e46ad6698bd3a411a698b996b524584585951672b2688ae798624614995641a2c58bd35a6544cac21ad2d6655615252f4fd8116b3365041b2d6941312d28c4862c793029484ca92365951891895242fe584e76bd950af5ac6a5710b0b5e33e9bb12c08bf8b7859cbfb3e9bb1217f4dc69467d895bd9d5642d657873d6b5fc9b89494905cb52b891a26e2ce4dd951670b92ce265b116f365a56258b3cc5bcb889491a19d61cc685856f33a59da52daa0816f4a4b396b16716e6cb4ac59810b90d39615fcb398726ec089b9670cf4a4b5b16cab1283aba1472de598c7ace1895758b30230eb1862c1eca731d2f02f97231e62c62cc7a525bc2dec59894dcd3051c8f67cb792f31cf3063b165f45bc8d3a44a4b3316624b38e26743125f48d2b46c4c48ad4bc14e6c83656f1894dc28ec09894a47102f852d8962c57972364ad3cc3ec6747db0259c2dc97ac62ba0bd5fc3125f57f2dce725ec5ac22fa282d584791a2de639d2d28d69892fa2d6b18a3ada14e62c4fcb78d62bc15e525810cf97f15eceab22ce5acb798962c8f033aaeafed98af1b117d6759f16f312c5966798b3963163234a3989059ade312b387796719eb1a82838a485c54928ec09633161b218e1366c849675594bc2fe5bdab16f2fe2feac963234504c489331ce96d569)
(k 8 12 0x12f2d6c5b12688f91d2528264811f23a45343e4ad255950bb0cf1765586250725e3a4c76144bca68a6989614584a6b2a18962c31d0706058931d4d1d25295212aae8518bb19e1662d661d6731c16b264c7015e488a32cc9d06058959c9798e68818eb586b56b0af345671f6c081163689133c6249798ec592ad284c82b4fb2ba678bb05ac992bc53853a5e63b0a9c83a5512ba27434c578c714e9c87c939050a724e85346552f62ca0907364950448f9152a889d04e99534539097b4a2743681fc4587329d8b014d6952f62ca728255862d4d3ecd9294bd))))
(br 166
(br 114
(k 9 14 0x14b2cc5b85b88d0c19792c423c23c8d62427e7da5e25e5b98a169574cf2ac2d6588a59672d6162ae91e15747ca5841cb1312558c39570b3aba5ac8b16b2ae4c91e628df9672d60b72d6379595a459ca30b18b347cbcaae1362bc51859aae4e9a2be82bc5f4b48b397d2fe2bcfb564c50af0ad9792d24d8b12cc5f42b5812ecd14dc5ac5fcc29f659c59c734b498518555d7d58c2fa1e57902349b2ecfb057b2a68ada17a1622542d25ac9513659ca31b25b8234d10a32b4cf62cd50b191e12a52d670af1672da479a20b723cb3825567136be82c8790bb16e2bcd10bc9494fc8f936b69aa4dd410564b19362b4af06f11e558b487917926c2d2b384da7ec589f97f23eb196e1f623c16e23cfb2b43ecbcab25d816762cabad25f4ad05acae8b128c5b9664585ba826782ccbd98d1395f45b8598bda962dd9159c5ec5782b44aafa16246946ae820c24c5fc479aa7395e0a31ac478a5b1256847962b399e09b1625187387395e2c4678498b123cad2cc0de2c48face1229f96eb485d83289523c5985fd691731944286448515e244952dc0d8b1ee0afa054b1e2bdc15a4382c796732232252b2a56ac61915a423c5b8ca2722fe1462c45ba8e59d696755934529)
(br 110
(k 8 12 0x6248cace4fcbf83ccc562c15e6286387988b314a356417331c8504bc74b2a6384c8e935563544c08345732d616731d6315d2ce274678c096b2ac63b1617d58c27463b160cf2ac264cf6d458d1f316638b398b1f69b90ac28be8bb0bb17a19ec59561672b2604d11769b828c5f14e26c6245b4b9a5ec380a96d5075b54108f967264c5ad66394a16b2fac2867d3718eae8146c398eb681854bcc495d61cb598eb182d65195618925e5993a12f61cb598ec598a06a5a52456717f30ab585d8a33ec2bc15e62afe17f215675740af5ac5cc569f64898a34c5ad4915e31c6893a18a52431c3159f136d38af0518c761468b6a42ada1675f45f59f1892fa0eeb398e0d1624c382ec698c7615b50bb13631c67afaabac615e05ac6895e429460379464bcb58d6579a215a7d9226781bc529a25ac59d5d31d8b35539)
(br 106
(k 9 15 0x1762bc8d1b10c596e2ec578f2d28b385d8b74fd4157415e68889189122b1aa20ab2f45b85e93f1f64d9b20ad98f5049b15a1795fcb39a206d2f42bc9d1732b62fe56d7930e3ec9b136234bb17a2c45784eaf26884e88f9791f63695ae683458305a5b35e5572e615e67c2bc8d5ad4904299e2ce6382744296e31c7302dc792d2234d10469762dcbf9f64d82356b1691675f4d12bcc5022c4c95e34c6791a05ba7e52c214fb5b43c98d122624d11f6b382dc6357f4fc2b419e578b718e62aceae86988f98e18e2b4cf0a318e1f633c911b25b84a4ae8f219e4695eb5b4a0b71a55fd6b29618d2ba5b86955d33c7dacebe86dd4b2fe0c57053f047ace16234d3f5742ce5b825456989244cf3ec18d296678c724416e2c4a318e296578f2688e08e0afeb5ad2c58b48af1a52d217633c5791a62862cb993659c274274a315e2ae459a92146c91a34a5f4792d262aba0a33142ae4d8912dc3265ccc19365d9f617615d31ad496d06d122c4afa0d49c13156703598910a62ae62ce67ce0adad286382bcbd3145d8b11c131a488e08f2b49a2ac823c1562648f0ee8f83b88f26cbb04d88f264694d1282282b395e06acbb16e8fafa5044bca585ba3ed282fa478772ec6786895e1764db3e4883445687d9365d87d83ec9d17634d1f17f1a64db4a0d09228f8b698930a5d8d319ebeaae0af1e462c911a61673454b02b4c5922624fb1a20dada962b48698cf07d2825b9b230a29262cc28ef5ac5f423ecab4a252b49a20cf59d4108f574c758d39)
(k 9 13 0x3cc63b3e26c57a6e2dc67cb38cf98d5fd7d02c2bfb1a5b8c758c1b12bd670b75fc2cc6c4b74fd8b57413f2dc2dce75842cc15d26d3f2dc63b166c82bab99851e455cb396b5a410a1a261479694b4ada2da614ae8f2625a51874643456958c14a2444e88517365459cb996303d9a26156d1e5a5232d385755715d1f6b38694910b131230a3448f0d131c6d03bdb1234a4852d7f31e73855d8533ec493ab68344ae8da312344911560da2ceae98e1852bac48c70c739c9d58d7d0c497d23cb997f17317f345951671362bcfb067d852fa2bd672e615ebfaba9b83ed691692ce20c28cb49f65e40ab4fd83575190b385ba7e16eb5aba15d2d68c86955d2da3c8b5ad2e0859cab16723c0a32ad194fd891a409118eb6963029d851a2b68d8ac63cb4a0a717a294c71162dc6345e46d2ad694bc1b4428ae837aaeb66b48f20f24dc214ab0992ba23c4298e8c962167574b596d2d22d6ae98d14b2d6be88b2acef028c572bc3cc7f07989b2745791e59820caf33c8d62d39))))
(br 174
(br 114
(k 9 13 0x5bc6057d0c09775f49f96f2dc2ec2145fd772dc33e23cad33d290af1632ee59c24c558a362d3f17933a16952c5a4bba8e5786796916a26cb74fc9bb1607d15a5a88d5257f0b916e2f24d82744996e0b915a9f9762924d8835dd5705dd672bc694c297715ea4a826a85a84795e16a2ceb48508bb9635bcd92dc5985a45c88f2dc09d624af2ccd10b18af3545982da5ab3e4799e83811e558b362c1629497d59cbf8d097f1a15dc16e2cc4da7ec497d314356bb98b26e5fc0a12f26a9295dc60cbb8598cf1c42f4cab52c5a7e5184fcab13711e738bb96616727e5592933c5ac9f8bb1bc4389b15e08f2c45f49b2ccd10ab05f2ee5d9aa18b5ac2f2428b6962b38c58d54fccf28d9f17d17f179166675774a459cc489b11a3542ac6aaee2c4a34fd8b0b39ab32617f35573565375a4624bb97d19e1732eed097d2feacaae0614bf9425b8bd0ef0b728207f2cca11772ad3f2e5a70bfab29b85dcbfad61aa0b3735771770b319e1365bb128c88d04d97728d694fd8b36539)
(br 106
(br 148
(k 9 15 0xf30e25240fa2bc33c579060b21ac2dc378fa4294614646862cb38a0ac66782fa7e0ad1acaf24c2f2cf8af0bd51ca495e4fd41292664bc8abad2cfada2964fca094958c4dca593f62c8f344126678a300536c5851e48d1461acaf059d472ae4fd6d13f62c5856323c17917c678ab1f45789f9415b452cac85d017c188f2d891ac290a5c822cad05f1f439a2b8bf8af51ca082499915ea4ada1491f45256d15eca8624a481245f6645dd4105f5a45d17ac29420b6a8e282b18b6aae2c64dc2dd475fca591e34a5e441d992fe2daa08c5a6eb7852d8b17f1ac61c5b85fcbca8e28ea4ada2b48f1425787d96d0b76144687d16d2ee5646d3161850facca929f93613f5b40a391e18936c28e22da1f45789214b1c47918b1a10af564bc820ecfb0a5b59951c163625854dca17d45dc0af41d9b5b45fd4b1594dc2345acaf2fea4bc217a2bc1472b2c286115a4784793f3ec3e96a0cf989092c2b920b718ec2b3250b9a0fb29211ec2936144047b0a1f4b51c5b11120478fb2d471112cc85fc28d3f2dc578bb0712d4796941f4584b392a0578d623c7db9219d1f6e487926c50ada0fb58459c28ca12bc59d3f5dd412741f44a8679771592ee5d8c715eb48b19775040b223caf08f2ce5d91a3162bc2dc5792a2340518fa5e55715ed28b6857946a08bb9792da15ec5ad25c84587d15e508f20c72ae235e105b8b91f45e88d69459c14263ac65b541214504156d2817cbb28d9f028b4a2eea08a118b5acb3b1a0a159cc71772da5fd5727539)
(k 9 14 0xc731a5ed590c71725ad6310705d9a223c9910716717623c9962416b1244795e4fd490b59671470a359cb591ecf8cf98d4fc2da285c10c9b3e5ed675bd592742d65bc1f5630a487917283ada11e614838bb96d1596156b285c10b91612d6a485ad850fabbb5e16b5243bc4d8af58cb4833e5ed495b5470c4ac69b8508a30ab5ac39cb58a12bd776741dc418b48b78af564d10792d228cb5907284176478cf0a31322b24288d2bcb959cb516f2f639c2853f09d5ac41cb096b1674fc0fa5b83e98e77aee2d605b956b59de0b09562dd6f33c2ac5b8a11369fac66c8bf867ace2d219e5a45b91636423c3645f19ec1826ca31a60b728cb49162d26cb129f86d57f18d59c4fd850cf05d8ab18d2bd9f028d9f2bccf59c62c62d6918b18b306da85cb0ab3a7ed28b98b48c298b4fc57ace5fd375640565a562cbc99e5fc6b4428b91831e44eb4aac9412bd6709d0cf976368b986b58319e2dc85172acb4a504a31890792fed29795a53f0c4959314bcaaeb684fc6788f1365d82c59311e312564beafe59cb595e08f67c326498ab3bc2bc20c4799eb398e2fe16e9f8c70b72ce5fccf3656305fd992c616b6bc5f4b49a26282dc50ab6bc98b18d1465a4cf86345c9691b4518d61462f25a4d120d672bc2d21e4b717938e37826cbb17916959c3658b2dc5f4fc5a45180fa56c7913a5185fca11066c96e0c52f2519691425781423cab614624c558518932856b31cef5dd39))
(k 7 10 0xc49665a85785785798a6054726e15662cb78b315e5a9e618e18e4e9850af1325a8324ab02bcc96149d04ca7e2bcb53cd4108d19f18ec486397d58c2cc578c75dc5fc2cd57057a6e5e8cf0508f22ce6798e2d64fc950569612ec284b38b399e638ac97a42b0a0c75ac5dcaf08d27e5189d62c33cc717f4dd590578c766427ec58c5a6ee28cf98d19f27ec58b397f4dc8d62439c28c7995e33d7d31539)))
(k 8 12 0x2922745c96e2922cea88a4ac616315e31268ade14247c2965dd691f2e686354b1775a5493552f0c48c49664782e5893441472ad691695e412258c26d691f44e96e15e22c4983c9695e458c5891e679aa83a821c51a3654be93a1775f4a30ab14646833eab94b5f4ca859cadb62162564adb3e55d6b22c16eab8519692a2564ab0a316e5c9f616614652cab8ac8bfad228c07926cc555c8f5f42d25795717d059b16b483c88528dc916e2ee55d952e4d10b194b5fc52d670468b1344b5aae3120a362cb18acb3eb58b3a822b4ab33c2bc4d95b0af56415ab5a921f65acbbb4ac595b05088d2144daa219f15eb59792eea494614b2b25795b17d2eea48ca97d2ee52cacb16b484e8a115a2c55735539))))))
(br 172
(br 87
(br 110
(br 121
(k 8 13 0x51c9a9211350a6ace5bca7654484314c493519f5dc22acface9c8484459aa2ac70c9eadea8ad616f3c4c6828cc91aa1aa21c5992213278aa233e9ca8218b73ca5864ccf090b660cf4e49eb16e7ace51c3161676d4d59e2bd82968cb166cd8d0bea8e90afe18b75cd5885182d696b2fa26a2746a8b398b4f4795ec68d215bc5fcc581462844598a4d5391995051f051a725049eace13659c2842849b2ce9eade0c541c674628f13225f57f11959d4767d5d)
(k 9 15 0x2645e9e24d408d62c234f159c9b91f5445ec312648bd15d19e3248d162b385fd5d51d210c726e09ba6a59d5d17728e4649aac223e2fe59d4d0c5afe59d3d5acbd026e9aabaa682ac63a921562ee63a6ab59926081f646a6e31c2c2b58c6921574bd1370c996b067b262cab5b1ab3aa24d4991832823442a2b391f2fe4dc5ac2eab59411a2b68b5a6a4dd9f2f418926ab59e2162a68fa5744c8ab1a250463ace679469c82823ec5a8e22446897a22a64817c3ead65046899e22a16b4e45acb797b3129e9155440e631cbd1890b79632d6558d667a6a4c84844847891abd8484bd0ab11a484b799e3256d16b1f62d4c50b28d118b5adb7063a2a5ec9e9215bc5054754485031d515ac14e2cd6b1a20b2adea89f65e89b9ce60a5e28228c2acbb1a218a1212724d460aba19f4e4aea8255823521135244f116d18a1372deaea6a6397a2de1772fe5bc9baba608cf9515045ac26e5bca757468a426484589909913e09a942388c513231a4848b2355d1a25045441c4a68c9242ae859c71504ab0285411a2978ae95118ab398e67a0e12f14b16f26d15242d1867c7d2f60cf6353927a5ec90ace0d697aa20a68ee19e5fc6b4e40a6a429cace5bc8b31408faa2b797f70cbd88f97531638262c8fa7205f62c8fa2acfa6ab5859ca3a420a3122655674f462c9b3441bd2c6634911370c959c8f90a2ce9eaa22722d458c4bd516744e51f4d5411370791a2b7826462ace51cbb89a96af38296bf96f2ceb6819eb397726e9c98a19b59d5163462cc194d09b34a3256d0518518d2ad63e8b393722d393141b5306bfac60991e45dade11633ce58bfb065356b4d59f0a103c94641c5bd6b05196b2fe428b596228459cb597f2de3c91609cafe3d8b59770a359da51f4c506958b73c2ea6256f4dca3aa2908bf94729229216b242b79752fe50b822eec58a0a3e1732fa69446a9a3369e94159d7b574d5))
(br 114
(br 106
(k 9 15 0x2824895d2de2824f41f49ead2b19792dc33a5e56f0a685959c16a4091e4685e97925211a5ac91146558488a311623cbd252b780a3644c1a4ab7a6e11a09123cbca4a12628cb55fd352fc674bc82cebda7a1062454d17927228217f5ed3d2bab18fa5b9a20ab58c5a96f28e2de58d3715d2d2156b194b14b5bc4e43449d5dc9bb161021642963587d1291294f56f03da96bb94734452c79d6313d5bc9b94723d9d0cf9512f65f43d0b58fa2f5410ae946244f11772fe52cae9472d5793bc14d2fa928b558cae85059f1632dd6f19f2fe39d370ae93a2baa6a8e1291252baa684f4d10b55742d22d4b7495635fc52c58cc4a7ab78379252fe39d3762c2c6bf9a332a28e01f4c1132bfa6a5a894ad2ae86249aac60d0ad2a696352c16aa59512d2b79770c1ade33e378e74dd256746fccf88394b5dc67d3705ea6a574544378b728eba8c599f32a4a5255bc0da2743e96a29abe82dc6507d1325a9473042c69a832a2a488bd9e2bfaf24d828e16728ea895d2dcab13216e296574b7a6a678fa1492824e59516a12552ca0851852cb78c65aaba4e58327419d2349ea4a26a4f44f56912450435a5ac8d13a4f5252441355bccf0a09952dc7b04ca4a26abf93d26cb558c28211a9295d54415cef4dca1)
(k 8 11 0x4c82d29ba4a8c82fe478da04c8b4a9aa5afe4dd2526c2e4a689ca525b85fd7d2de05a93a234b760c25e5249cad61635a4a59374945a9562ba2d69796e7dafe51c9b92f53433ec585196b62cbe9375a55d4e44692f2ee5b89794b1670bb67d395f44bc70cb488f52d6f06f1f22c497a6e9297a24a17f2e69ba5e1374949cb06023d6957539023d4b5f42fa9c89117f25eb4a6e9297a0359225e88d23d7d0429162f4469e21692442ba9291a2c537534e731416a5184e48d08d4d4990528bfa725183481a56d2349a84c94a839e220e5e4b1841d8b28220ebe84f42654124a97ac65585fd3909aaba4f5070b5a6a979e2508bc89496e464d104d42fe59d6b1a29c94616725e4198278824a5acc116eb1858af21061167897d534ab314cf))
(br 106
(br 174
(br 183
(k 8 13 0xbc8c962c38e66d9119134a33c62b16638c8af60b6afe3c8cf98923c2f6bc9671752f2b68694cdada3bd9d4a433e68d7917b0f36257f485470ba9895b45b4a10e796338e67d9359c19f5b57509d5ad1f5043169a82d4909362f441c47956e5862d752fe505950cf9ab5e464ccdb3a62c33e31d7524a77a529b8634679891e65a82aca11a223c4d98e04d96e08d1429497e02c9365acbf3cca318d5fcb5a52674c484db2a19d3166249b3ccb503cd6b252508d12821061ec6249b2d46547931c9d0c6a6a544c49954dc33a9a8655511de5acc758d3d)
(k 9 17 0xa481a55358b6d4c6b5226a314a10bf0a11ec55836aa498b2e6c18b998d0c562d4d0ef26a5ed2915dbf0bf0a14d4694c51bd6b0cda520c52dae3837ed69a362d7b1b43166349a97b312ea98d275d11925e4b52d21911369e94d0beb12189235351de11a5f58d0e69915357b1b42fa2fa5898d5342c53948462431a9aa960dfb169aa7a5aac63320535e36458b63462d211391c53966b5cd336f3ada18a2853506354d3063d8ce98b27cef67c3bcc693558c29ae091f5ed6b5fc5fc5fd8325216962c6754109d0bfb3e8f8b4b162da5ed494a44e4f35ac1291565a9695fc2d224a68b06838f352d770990bdb16a88bd99516932a5b9a22d25f4468d293a1935a4c6a2a05eb822f6df9b362c146d29696d52131419b16e638b52842dd690bf16e4e9634f409d5b48d04798e484b48ab2dc1836952131a2d2634284b498ec997d1a10c996b694cf0b584eb42d298d2d2798b48be98910a6cda55359f0c72feb198a9c85a9692f618e5ed510c716a2845c9692f65ba82b3802b8ab75d93146779b367ca88484c50b54d46541251ecbd1561bcc50c9aea366bf9894d59f1deb18d98bf8b498d534ca98ab3a6e2ce31c33ac184a5752f6e78ba9893265e5773bc0ab4a57b2421671672925e5f75ed4d6fc3066243ccba94d2f2bd9362fa11e41d213159f17b1210ab28412923cb5146484bd9a25b8274bda5217b6cc908b6b3e4799d1215e49b12916a1216acbd9b323cbc873c73d294859d3bc326b499f0d997b39eda937484c55fd47))
(br 146
(k 8 13 0x1e6b792f2c65fc59c2cece96d1c459d63504674bf92f17b58cc4a7a2522f5370b792f69418a6885889b17a1de3143c9a2bf8688689733152f53462cbf8bdac61a2a6a7a3061a2a68a6b4a13e77a6e608c59632d629a2f5671792ce60d37191135386d285e98e5ecb4ade1e664c6386099111a1912fd4d73c29ae78b998edfb7a6b4ce8d6af22344f5630ea99d326b68468691725eb4ab782f43454d62c0d6c5ac65ac2f2b699d5bd2f185312146b995b2ce60c4f42e423cbf11a5eade9b922a885e45eade58c33eb1862989062989705695fc54417ab498ab3a9a1735a4b1833eca9891de4e9635bc2dab79635fc2d228c63aa2b3a7a0c596a312b4afe2fe5442fec598a978778b69513122d5c316d5a45b4c75bd4b45412931c9d3162fa13a5a56d31462c136c58c51b3312b4ac6bf8628cfada0c5ad26297a39e46862951312b189d59c62c2d2cf97f1b334abe98a5445ccef4dd39)
(k 9 15 0xbdac65cd2f17b0b4a72a5862d7b0bda427789098ab1afe04298d484624912dc31a358bf97e34a5ec8f19f1c1146d2a7262ace2d21892feb48628beacebda42a38b486291f12f2feb195b4e4214c697d04b9892e65b827479315671732a297859c8513a54547485950344ef4e40b731abda421a15ed690cf9693bd395fca88634bd99f4845442dcd119f30a634614f111a62a72b3ad65e42f6c68778bd8ef344b58bd85e92926ea397f2ce624c696b534d13045fc5ed2f3165ac4bc7796758c9b9892d56916d16d34477a723363366254117b0bf634c49955ac31ab59630bd973312316624c6ad268a9adf85ad631a2b785ac68ac618b58d6f4bc5bcb3864d6f33a5ccb3a829baa29e85fcc4a8e11e4f56f17f2c23bcc4a960ef2dab793d2c60c591abfa92ca81896349118e5dc3bcb552c0b55fd6d5245fc5fd4b5357916f16d27a544a10bd2724f4b90d29512da9c949090ace5a54d0c6afe5a45452f2de4598ab5a2a0c5afe23c97a961422da3082de5a97763419e5a8bd58cc117506345ab16bf97752c5b45eade8a86dd2f2dea8af216e17f23e9c96f2a25f85449c8fa2724e8625514f4a116f2fe2dec699f0c91e22fe182678a31ac15622d9f2a22ee5fd8d3bc7d3156b0cfb3a5b409b58cbbb3a7885097926e47cb7aa217705fb3eb5a3e2853950535)))
(k 9 15 0x58cb3ad6167304fb02fa4594630479ace0a33126cc8b0c11464e47d5fd5d05992f2823ec8516a9e83ec2c64695d6fd7f15d2c617f574b32d45ac5a8b18fb060ad61e63054b146aeafe2c60bd1ad6b1f69798a9a89786909ca5e5e8459673241ec2b65fc7b2f4ef02d4b09393bcbd4f424c4884e4b4aee4dc970b12d5253445fc2fab38c99ab51d5d17f2d25b859c830d286d344a508f26e469822c6544294b088d3042d6b096e90815d624f15fc29467d7d16b0b1574f159c67c67d672fe9ba7208d2cc182b48b734410a5f84bc8526cc704bcb39a25b8c4823cb7305690f3574b54f429679833d634bc08b3cc9cafe1820f13cc609662fcc909797726cc72f413a4e411a5a8f30b591e9c9e2bf89c95129697817a97ac69b98a9a8bf94713959c2dc4bc5d57d2726293a020491634534a3a422965a98ab08a593902f4c116ea687d89917a9cace19f29aaea8e11e9798e8a84a4b317204997e5285f85ed2f26c4bc7b2f4c713916726ea8826d5d274232ae95104dcb95449c92204dc7b2044792211e60ad25e80bd252bf8bfaeea593726cb5344664be94b02e59f4e411a4e97b62cb08b6afa5985ec5e97d62d791695354b5fc09d62c2fab4afea59514bc09d31d5d0c75a4a882f59f2d29cace32615d272cface56cc18b485ea725d57f4dcc5494e7))))
(br 146
(br 158
(k 8 12 0x58cc496d5bc97834cd993658d7f19f2a22e69782dd5109d19e2dd972dab782c65b9892da34d6f2cdd3019f6255d2d2b586a8d4ad2b1afe0b326eb482d2dbad6a88394b718e1b23555158d2f0729660d969414a6c94209b3946aad25b85a4b723421c5947c88d1aa2f85a85b8b53548f34d6f62c58ca885b97b1633641aab493908d1322dd6334d7f0bdad21aa31d6317b16336463aa2978638b48c713a3042745e9b25b88d0d516918e364b734d6f3a41ce698c997b0d55a49c95d36a69b1658c0ae96939cd1234093574469ce2f4d367c8f066cb49a562cb196e06396ec596323d6f04cb4a2dc4e8b48b797f6dc41cb495d6cc730d311a3cd9f06997a355632fc2d418eae95162ccf85e88d6942d46c9661b93556333d67)
(k 9 14 0x2d6738c59793547286dd8b18e1cd62cd38c758c5b46caae39a31c6c88d5bcbd05bc5bda52f4d906c97a728728b19671cabe85bcd92da5ead217935433c6dcd68b9b9a5b4bcade5d42debc9854bcbd54541019b5d42fce539c6aaae1aa1a21a26996a395695f416a5449b18a11e16259cbf34c55c12923d67069af239a94aaecf8cf9292e2bf9ce17e0b56cc34d9f0d52fd670d11893546cade79aba0739a2ae8e50d906c93e63813e26cd95a413a4797f574e73140cf91e73aba0971365f9b269826cb1b6e734ba84f8688d30bf13e6cb9a1b2b2ade18b5bc63a5ea897a9b862cd11ce11a166abada1672d656c55cb339cc506c8d51571732b69b9ce6293e0b71b2628d11a61cd34426415d6cc8f2f4d30b70234b32f49f05f4aeaaed999f23cc539c55cbe862cd34dc26c698b758c33e46862a6e4f9aabf8bb99f1571772ae508e906c96e5b56727454417aad9832fe4da6e31257434ca897ab197e1665a4ad85f5691b2b1833ebe88d19f6945b0bd11a62c6299f2cc5a46cac6b38694468a116c598468c567c43846ac6ab99e9c86149d1d21796fd7b1852da312bcaee58c21ccf08f1a704c98a2da34c8f39cb30c51aa3825ecb697ee39790c507f2cc558b69192fd7709b16d2ba5f478ceb9bf5e4d30e71ad34269d7b0d5aba5f5890f35a42f55d182738589cab69662da1a6364b30d35e4cf62c2fab485e9b2b1afe0d913a2342cc4e979314136284468614851b2e6b16a897a2f619e65cba82cd8b32eb498abe85a425d5139c17a599cab6a5e0bc9aa18e34c689e633d7d0f30f31aa1aa4d88719ee583958b6256d0c59220479a66aa2a2747285f8d3364bd5bd4b))
(br 138
(k 8 14 0x11ea393f27a23e28e648a385aa7e7c8b127426c478a70a711e3e89d31452c4fd6b06392126448575574bd02d6bfa722f217d2d4ab116978ae982679de04195131499028e7996abe82f65a4f95ad3d34c1169f992748b58979392f4e50a88a59424585b82dca31165084591a27269ad61461a528ca897e33c55cb0a8e7d8ab98b4fca59575e4b484fd8b2d65e4b502acbf17633d3f0cf51cfb04fd1f19219e4bcb5b165a82ae9f8aba72d28c93ec8d0ab97b5ac7d8ab8728b28ef3329fad62ae2c2a385583699e9f9f6d285fcaba9616a1752ad8b2ae67d3f5e47d5b426cca84d97f52c55cb785a95752d790b3b4a33e19eabac634aa39f6be867d6b05aad6b1a7a0c5ada62462cd3af65a57f2ae0fb5fcb38ab8f21e660c67d2123d4717f31258d3d034cb50b198b34c7789b32a19251afeea85e4b519216d2f25a8ba942e699167c19eb698955d3f574d5)
(br 158
(k 8 12 0x1e21b2ae9510e93169c80d94e56b0c59ceae941215850d92d216934ab58d14e4a5064cb59d2584d916d12f2fec58e90d90d2ad65758b59d395945ac2352f16b1d202649b58d7b2da979ce0498a52ccd11322d62823a881132699e65a80b55fcc4b161e6625675745ad510d12ba9c85bd5d15d2de2ce9c9a62d2778b389b316a8a6e1d22bab38b4b2e0b52bac5936bf92f2d65857b0a096b2f64286889926d5158cd50615412f426cd10ef15d4fc59d5126e1692f6574b71de17b30a4289b54563354e5)
(k 9 14 0xa32c616734c2ceda9855acc496d0b7ada614ccaea5a8d0ace5dcb79a626c8f860cbb98569d0709bb0aba8b38b70ab47c59da52c6b59b20c5a7e5dcd90ef2cecf8bf8bf9916cc5fd892daab8146cfa3e5ac5197767cb4a7e0cf364b4823cc567d670b997768426d1f55da504b8bb136628679de09b4fcbf91f2ee6cac62fe0c52ce5e8b39732fed38f336418ab99675a42e659da167c6146cd6555d374e4284b48bcb4a2fe55d4b1750c9b4acf8bfaae316b4a7e4dc51c18330a62dcd2ea9fada0be23cab96d3165ac2da47cc15d4d32d43bc4fda50734509465fcef67c5fd5709f9372aed2ad29ca5208f70462826cb719f1cd30a2dca10b7315c15fc1a65ed9f0ef25269db30ef5dd791930c55fd670c58c59635fc59c26446b0a5f9a61a75ccb196f54458c4d8d0aea77a6e19e2ec59c33cbb98ad28678234d29325f9a62c64dcef4e5210c99751674e4d518a062afe7385b8bba726a8fa2d24e41225a4b70913bc2fc2acef16ebea820a316f6d4c2a826c91918a5e80b76958b05188f16e5e98a04fd8b694d53ec68a7217517703ec9b2fc750b71361752d67d9de558ba97ad285d5515e4d55056d094aae0b717eab8c51b29c8544c5a720b29561425f4b704296673a726297a2c65b411e778c296d33eba9f62da5096709b05a53f694b196e1560fa284d92d277a7231661451d7b0b5975694ef4a4d5574e5)))))
(br 146
(k 9 14 0x3022dcc5897aa212f2a2c58bf0d317e31d375a42fc5ba3234e31e5acbf5e5a52ca2f2ca8bd8b39792d669aea09793f654cbaea5b85fa0ea09b20bf2a216f2dc24c5b97ea09b211e12f2a4a89422fcc73a418a34caea965c433e31d6d0c490a13d214a92d54105e8568bd5a45aaca1512942f25bcd30972dcbd504d933c2dc282be82faba93a9e9a6344f90b0aa215e23c16a4e56d15c06d11a2b91e4c8748fb15e3193611a2725b4ae8c62acc50b3a962824f455dbf13963c8f1421571b45e95d3ed6d14b2824e48f395a72d22824e58f5b42965a86d1b2aeb124d8625612962342f29b98f1955bc9b544bf0dc969312b08c12ba18f504c4a9612e1891b452d7d2ba4198a0af5a45a91a67825e4fce517d304504a88bd27a57ad217d20c4daae04d96556c5cc5e8ad55d39072ada136584bd504584b28505a52f4162a08c4ac2b6a7e1652824da7a48825cbd15a2ca5053d364b705056902c86d12e2b9362fa5bcc49410bea722d4a0b1eb08594ab2522825f4bd15d2d41895f57f5a54b23c4e4ae82b9361415e463d675841bf6257f2de2cec7a965f89e824539169364bd05911512e50811523da716ec4847b1ec58c496531e5a4c55b40a12d46cb125955d4fc23c9e9411392ba5885f53d2ae1695ac11e5a9696253f1675056106b0ee0d619cab0369565a45b43196a4789752ccf34cd5)
(k 9 15 0x2ac4d84d86248f2d66996a0b3b124797f52c5b97b03bc4db5e2da50817eda96d34d672d4c49952e65d4c8942584136c89613ec544699892ea58567365410af0bf183312738ab26c5f4c50ab19e778544c497e08d2accf04b9a613f25c5096e3e82dd671360b756cb3aee16eb0a826ca7217d544bba422722a26089c98a09b1792d677a826a85dca59ce3547d02ac4c9aa9c855cd54a4ad13925216e04891e5587789b2fc10a3e96e6aa825e80ba92f2acef17b2ea5a4b705f8af18c2d65f8ea2d64bcab1b42fc25e7795626c26c4296e5e9aaa082c4d117a068b12156a09955a416eca8bd55cd54e56d06c8b14e405b9662ac4d9b29c97a16a0932dc5589b4e40a12dc24cef1366c96d16aa09aaae9ca0b294a4a43bcb6a8283804cb32d7af6234b6a829782fe699d20b68cf132bda82979ce2824a4e51f218e1a55856b0e704291a24ccf1ca0479ce9c9a64c82a22f64bd6562cb39b2538166678e50b33652f05b49316734cf1069ace2ccd91ca8387884bd691e24d95105b8c717e498ba9a52c21cc469362acd93a5410be8c597d595391654bcd12f416d58432a63d611916e5515ac544728ae9970caad6a8a4217d544aeaf64c8b496b32a4a42da698655871d277ac25a85785ec832dc16a7797b2a247852c4b99e2c25a4bd96e2fe4bc2bab69512fc5f4b726d8b2ce6885b8698bf19e8392f16f0af0b72ac5d48f3bc1369796b2c2bd8ca97d2f6365516bc0bd5d4d91692fa32eba9513941752acef2d4e905bcb70d8aa25a58f2fa838364850b534d752c2b3a826aa7a12f0c58b74e56534412f544aeaca6789c9511f2728c905f49f932698b5151324e902fab09574dc5f42f42bcb48c95b417a4b8835f4d11b530a234994bd5127e2d24843ec688568bd2dc24c6099e15133c544629325daae9c863d5105aac22a2dcad60ab17b2a24c8b761c584a898b2ce6896b5f53d35515)))))))))))
(vacT 123))
(vacT 145)),
(brp 145
(brp 123
(brp 102
(vacF 102)
(brp 122
(vacF 122)
(brp 142
(brp 106
(vacF 106)
(up
(br 112
(br 166
(k 9 13 0x5acca826d6331452409b14e6ca7ec289503657f2ce4fc4d96e2fe4fcb33155d0b70d35e428cc945416e33cd90324811792f5510c917a33d5d65411659c19e5e491544274b4abaca92a1b14fcbf9512d22fe47d6b27e0f29794e0792d6d29691bc2ba5a4598f214e2cd6b0b31369f96e6c98a27e33c27e59ca33142cc539928a9561851851e4b39795744642ba3c9b2544c51910a7325150c514718a778b59792ce13ac2859da52ba629b223e23cb397a5e4d4992c497921456cb39524ab2a1322ce6c979315510bcb2218114e599928ab4e0ab5acb18b1a5e5744bc364992ba1de47d6b15130223c5c4992baa5b0e2d65a410a67aba29d6762cc71731872cec494730e4bcb398f0a7754a95444e95d0b59672ba63459d892f2a890a18e32431c648f26c43bcbf92ac282fe59d7b3242f628c5bafe6c519064828cc92baca90aa8863dad17ab498a15d1792d631ca90d314e5e85fd5d0b5b3a28e61cbfaba3c98ab489945561)
(br 121
(k 9 16 0x152b0826d572962965a4a8a5e1772d2a59495fc27e478545610a8b1626c8f2442baa58624c191e9f82eeb58fe1364793f524b509b1092eea593f274b30b79574d42d416ab485a88f5757f52420c1cc8f4ec54416a5a5991775bd5d4fcb705a56f4245bc8f5e4b496b084ade568cfad22d4b588f5bc615996242d2b7ac2ae8634b48275895f4376bfac2ae85c4b095a1615a55d4254b05857f17d0b3585692d45f45756142549063cbcb0ebe808f63c29d79214a31095a42f440922b780f2539225741e509585512bcc50a59722ba544b78a495107f62cb798a0ea14e5a9513125c9660b3aa25742ba4da7e558a88aea7e5c81892d62fa763129faba09d16aaea824f45e42b53513b315515bcb73645742649d22a0fa06cadeae94e05749d17d7f15b2ba26aabade4fc9508f2ae47c1cc9dade4fc2de8493f2d22122749517cad2dc574a8827e569362821225e4b4aa252c5a55d23c11e0e62f95a5bade1091525689d1512764f4a0936b097a2fe47c0bc8c69d93d29d6f14b15d5bc8f84389b4fcab02f8a58d6ae847c8b604574a595716147ca709aaae4fc1f55d26c57427eaeafe4f4a127415ab68bf89e89b1694ed6f56c5a49fa920b49794ed6f09b5fc5bd3f5742de47d6916f4f462d7f5848f2d42f25388716915b2babf95105aaba4f45e5412965456f23c2d2a0a3e17908f5bd5d2ae1792da42aa29f97269859d5d1511bf52cad86bcb5aba0b596a2155d52437eae8aeafaa5aee0b08855754101725a4ccabadfb125854b2a2b395e55c67c166316bc98aa88675353125454b1611091b530a5ac67c8f5749d1892d20b33125a56d574b51611615a4584478c49855ad5d255410b5a2a3644e8584993025a4b54f56f0bc94e08f14e214af179166c598a0831a529c7316a12a2d4872eeab8b09510ab13a538584832d54b4bcc7)
(br 151
(k 9 15 0x30216f2b50918eb6831c8489d614302b7adaab9794d4b493f033c6396a0c492a548bc854ada2f24796ab7ad2a393d06cad61923656906cad616b2d46c832e5a9a55ad9d0628cf2d46c95ab481992d4d95ac9d62c18a2ee26cb50bb89b2d46e8b896b2650955c2d65dcc596a3156931d490950af3145e8cb8569794d46297612a179244c5029d95314d92dc1662b58b05195e1660732dc67922c59633148f0bc8bb2a4648d916d2d22e261d4b0cf15210a1951e4c5365630c918a10e364628364a71ccb70d918a59ad6c58264c5056ad66246c8624af16910a28cd9314b704795e58cbb17909518ac596333d6f2ac1b21635bcc5855d7933cc8839ca703caf2459b242b2a1793225b4851328a9721a96746c88518b0c4a2a34a2de55d79215a901cc6f0772acc5364a70c51a32de8a81424a83c98ace8ba0c91425a41559531a4ab12848ca9a50f22840645a5654795bc62cc880e6558b362da95acb19ba08497967417933a3c8aacaade302624daac632a6341cd8b3220ca98d1cc43b16d4ad64a93263aa20c3b6a8a863c5996a18e25431cbd3328485a86e8bb96a8498109b68cc79992ee5aada1b31365dcb51993759530aab8bc82ac5e98a8482eec48bbb66ce85e9995b43666accf18e2f5952d56951c2ee30e5ccbbb025a86ecb9855966628a91c535a28e55cc5977654b596ab4a9218e15e26c2e587454b482b45e98a324c2862ad216a2accf4254b02d254b1a07d2a44c8aa63822ca933c17a6383ec3e97633c639ba4285e8654ad192548778ad2153505a4ab2f45a4cf0a90c7264dd4542f2458a70dd26415a5e8990a306e8aa6392a8485e43cb723740e651992428674c69ad0c7b5a1f6255d5292caad216663cdd244c554561)
(br 131
(br 90
(k 9 14 0x31e5f4b799323c28e624b311e31267a964ec23c6244799e1712daad963059ada625615bc58467a96a085c54b16f55d3516116333e4784799e1a72d65dd9f2ae63a922824f4a49b219d2ae654b3a8e28ea58b0833e678a723cb08cf8cf1365dcc755c36a5dcc498eb1a9219f15aab8b78b786795ab6a96585350624b3b4aa5a7ac08156a394b584234b08b38ce9b165c67451cb3ac247a821471de67c19e4795a5ad7d11f585496541025c56f03518ac48b905ac8b2b663cd30a491e67851c8f16b4f56f316568c76940b39722a547296478674950ce9675f4b78ba16d5bc715041c46386384795abea9219d2ce19eb9a8252ca485bc8f18a524ef16d0a90f21c4ab16731e5bc8f51d61715690b39616a461cc5961067a7651dc90a390acc9722c2b48ad867b06a48b782ad4b5fcb3aee59cbf9692e25f5a917f6d4724b485c9696c56d0cc9a95b4325355847918b1de2bc3bc578d3059a8e6795628e17d55c4eccfa8e678bd23c2aea48d7a9663b021612e65b56f19316d624b0ace2c258d490b31562c25fcaf11e0c5956bf99ea58172b099e18abb9874edad0479b535e2cd492de35e5dc2bd672dea093b5ad5d)
(k 9 16 0x16132ea08ad28e1a631c504538598c928eb083294131c67b1a4c8ad2a5512ba2823125f464a924e834c47ac22c22ee63a9208f156698ad9632ba1635bc2756723cc7505091612ba1992c2aea922120b923d5d5042bc638810ab51c18e33d8318b2c6b796b25428eb798b2b551215950a09b215a5845bc2754b505090d90b7141302524d30c4a82312a498e4eaba11e3245256b0a097216b574a493a6c8a09492c28490a05848f34c6394e189175410625411421e4b9192ae834d4b0c75241692ac5bc8f34c2d6ae8c4ade63a828492ac28c0855ca098e31664b325e41924285ad9506498b5bcb593230e5ad612a408f932584c719e549ba0244b72a56f2ae63c678c92b5510b316b2b655c2dc599791560b317aca91eb79a60c79572babe91e6782de4c92a2ba55c9d31d094d42e208f32a16e5e85589d11ecca8e08f33d3b585091b227615623d470ab11e2c22f647a8e52caf18e0cf91ea38156bb9de9d94b27431cd957430e63cb79612bc574c70b711e31c1e5612442e4639b2055916578b59470205792c650857992ca96e1561472de559466789a8c39792cec196b31c85544c5))
(br 171
(k 9 13 0x13515d0c55242cc7da8eb08458fb2e46342557d28e58c2cc51cae97d6cc5a9633148f15126a31416a4a8c55742540952d53b315610b308498a2d5630ae8b52548731c10a454ae92a5c99e062b66274c485a9690992122d59531c2eeca9895854902d59531cb08d94d51f16d08f2ce1423258906493a255995753f017d9315d05f26dc70c99a371cd79815dd470bf9b52fa6955d2122e214eca8cf17d0d934aca936e3836a6bd5d28c2c26497d34acaaee9a85ac4e94613a7d85a47d90212a5c8519611612e47d93a2f8cf169172172326b498a12a35e65d7933c8f4ed6f059c6ca7e33d5d03244690acaaa22122ba698ae8a4b122ba9d8a89352ba678ad8d999f524a88525512ba2fe33d094d4d323c574b95f423cc08628314bb19e3125a57d2d22d57934a47aba9d94b0678b923c5d96a365691952f2a895d4c430233d090d90d319e84ae22daae85d8ca96e2cc678c9545355bc5f4648479790e7176e496a0324a7254679521b32c62de63ccea764796ab48ca85b8d31cc6789d8b193b33c4ecd323d090738cf254244428c93141a633d7d4d55104a9a616634ca912216a5741f6549090c7a7621c17ca4935264b52ba6791e11f2dc1355fcae9952d4d327581584ad)
(k 8 14 0xbba9214728229c5259525411e5f54703256f0ef6ed472ce0ef47cb3a82ca84a8f93144d8b396f23d470ad2ee5cc655475242de8f967505c52d56917f19e2feb4859cb50c55fc314b496d04792a1122ccb497a2d2ccb2ab7a8e0b492a312c285396ab7a828485fc314b396a09b2d4c883e4b5212645d1166b7a8e8a828cb18c931431456cb53bc16a5a55b5fc05c8c96bc7d93a2d56f16316ab3a822f63bc5ec5ecc698a0c928c9d1c5132624648eaad25aade1725a45bcc50b533d674ec16a33c2ccc71851772feb497d30e6285a89d16633c366c396f31c8f7bc16a16ab4afe7385a5151af1f65a88ab2259d8151d5d09116f1229a9690a3a2a3242f2b7a6a5e8b585c8cf1461e4649691c315d31cb4b2ab796717d2d211e2ccbc9932cecaa8e4a828cb48910778f2325355bcb38424ae95e5bcb98574af59d4731551))))))
(br 110
(br 120
(k 8 12 0x2b25085656f3ecaf1612d428e8494615215ea893516326a584b52652f0c0a8e4ec069a1236485654baaa22ce2d629cd91954641b2bd8b691955c3645acc394a19e2bd75544a353427e26cb52d651d512c21513ec5aab21a651d090c72a57508cb0e1512ae5fd595ad353040fb5349eaf60996445ac3658708731e84aea14623e364ab9875d5a508504a885265a90810ea25442a120851f44d9b2caaa22ae52c544a595236423e14ec597f5ac55cfb565354bcbd0a693f21c26a5194b2bc0b555d3529a4fc29a4f98b2eeb5826cd907f2a226d5950429a548264a35445654b2bcbd065dc54d49e93f29615e5442eab69512ce9fa8267813eab88f96f5441814d4a68b155ca594ec389f87f2fe1162f8a75ac27e3e89b1625bd4134cf3)
(br 99
(k 9 14 0x59d4d4848a84c87da9a163316ca8af41c1af2ad6b4bd5105ad8b4bc2ac4c82ea2a8fa03e87ea8932b59821514bc0e64caae8aa6a30e212ab860a9a8c84d4c12123eca085bd572c2292584a8a0e4bc30a8f8bf17530a97b4e09f1cc2f88728c9903e961544a59471091515ad2f0c58af544a48a897552d072ac097b4e26247cb39464cb0e0af2eab385955147d6b151146a0a9a54821c508fb2c29a815253a3e3ec364c098b17c578a090ab397e152b588762d1f5441b2628a9484a3534157242b5a9a4d42dab1a821413645aa9683821d3d28e0a762c4d8fb27c2a23ed6f2ee51c2ac3d893232b395e1872d6a682b65d46caa2b5a6a8f98229a1514245a86455127ab58a62122649b1852c22c6a685858752c1261bd870af5ac2bc4d9462c60e658c57ad6caaa2073136c5a7a53a5e5e8b38fb09b1f6ab858429ab3ad65795716b2fcc11490c52a20831363bb0e4c81524397b2c626c772d52f39c0a910e544525090872d5572b40ee548c5077264568314b6a8e2c618a29499545094bc52cb396316329284858ca115109315628ca959d4141ccf)
(br 85
(k 9 15 0x2f4af59ca32421222fe90852854469ad65e8cf3640995449097e51b160d35ac11a3ecbf93d5656f07d93e2bd610549515d42bd150a897f146b5a6a649820855ac4d4292b59b21f61323b8a88471fca93242123ec7303990a538b589116a438428fe1824245aac25e8544a68584b790a3b95e29c1522347714e08d5645ac3e8fb5459721c14e10a84aa24fca6ac65d8a882e6b09510c4aa2ac951242a3ade28c4c95e05494aa58a8a7ec581f46c8a55449fac684824452b1614ab184c95e5a99e9782f667a8e2820af33cb50bd1471595fcb782a57b16a24452b1667a12a585d859d6b2fc2bc4385197e6485bcc1a5e5cc5bd4716f62c9d85bcaf504cf5440cf3169797330e59d51064ad6a69490bf8d32c218333d5142547485070aca7e4f45341a6b7aa22d49fb2a0af52c15ea5a925358716f05fa42a48c5a9a0b31a65259929a9f827e47cc121c47cb78bf2bc2ce5f91f30ec5aa2b581a66ca7e17e2f551504f3)
(k 9 13 0xce99516a2a25d85d5512ca5e85f9922a22a221cbd09a9322a4438a88fb28cc90cb85eb22a8976978a88a8a824f41922944daa216a2f464a6a5f85449904d8de21cbd34d070b52b64fc9e89e9515aca08245510ccaa24856b2820d1aea5296a5f8ad95713d0b52eabfab217a2fc43aa2699e60bd59c628548628fb304173314649521f660a5e2fe5dcb3818abf98214e3ed2f484af39c5fc5fc27d572b41ce4c8b12d64c8f9122424bd16f1515ac2eaa8a1264a5e2de2dea88628b7aa27d909304b316b0ab97ab786285697abf9a62de2a2628a68f359c32a5bd510b7aa290ad650418a9d8bd424bf0c798a17a56854858d5116a484c51929788c9510b503f9222d52f314214594baa5e2a221c9a946649660b52ea6bd070ad5bc55ca494d19108713617a3256329d514bcbb04c90915a5e89f08717a09f2d47d04da2a629e6698bb93b2144896f3162aeb38a892131455c9096aca826a4c8a70a71cd515aca085e8ad424bf20561))))
(br 115
(br 99
(k 9 16 0x3ecc16bd6106295e5a41265a97e7982d55d02ddaf574598bf3cc92a820499e626cbf52c30e4c8498ae819e5998a92b7ea5817ab59522dd3d0544a916e7982945eaa292a820992ba568b19692ba628b495d041a4a57449b1658ccf0599822f43c4418b715133e5a47b2b40f2d295d15d2c68c969314af0494c11b22f5191412a41cc4c8bb1066297ea6ace030e4793ed98af04d9321365e9770751360b526cbd2bcb76bc0af26ccfb0e02f6b3b6adf861cbc9612ddaf2bc15a59db567d5d1f6a6a8e19d2b44d8b591e10615a4945f0508bebb8870ad26c1752fa3e8b52b492896e08314732ee0bb96e4d4698fa26a5f4a117c0e6d991e1752645a81596e4db2a2ca132a397219524acb8b901f51915211926a3e8f60966995a2e45f0c48f1654992d2a685ea6a524524b497d17223243aba0612d2a685a8c55241595acae8a17053530432ab68b8ab61812da609691e2a6a4a47b3e1423040ea598932d42e4b19323ec4d836460a6a264a894d494bf0830831792fa569256fc65cb38608930b94948f0ae8b52fa568fb0b329a928becf8ae8a68608fb2ba9ab3e4387d8c158ccf55c18a169315955245ec69423ddf09b64ccfaae1816541b5b558c16e2a40a61cc2197a3149b23c15a3649b09b3147761c242a482e46291e2cd515ac9906bd8b043966e3aa22b23645b54d16d1df1791cdb35455703644e936bd8398628bd1b24db0e09b11c2e42daa8b4e47b16a5a4a1360b09572eaa39492c64db5e0c51525982dacf8962c6578871ec55c529631475d42c9364785ecc182944c936c3a9651c772d52f)
(br 176
(br 103
(k 7 10 0x2c655c58cd3087464548692b430454a8e62cb1941276488872f42ba5e5631694ec28e9d963244c513516a494f1151151494a0817aa89f6494a090a1a62a44949505a5253045495aba8909572fe51d5d0c51632ae51cd30c596352cab9471474bd6d2d4b9)
(k 9 15 0x2f65a426a5fc9d94e2fd570ae9210e62e41cc4195e2fdaf16509916a3ec59a8e4d42754d5fcb702dd7f1cc5949a8ad16a578bf30429651ca695210a2541f62ccc58b92f5655442a25ea6a0b1aa251cbd29a5ba5e2ee5441369d9730c6a76caaae52c17717a8aaae2aea58b4a9a182a3b1e2f61630e65f8274fb2bd4d0bdaba2ba484bda92bb8574a89256541365f9f60b73ec2ba2d59527d490bbb2a24a2647d97e9daae15e09d16aae85a989484a882d55d2bcb751daf15d15e2ae242575952d21575748a9212f4b702bd5d3cc27c5798205cb125f55d09f17ab4a4aa585644f8bd4553509b099192ca8992d41e42ba3196a8a8654c3a8e635212d25b826c5796a2e6b48264b5574f302656323c5785cc7d93e23227c991ccc15240324792bc4d93a3728aaf6182c68c49632da04897a5798916d2f66258b2c647ad20b189b5ecc496e90a9abf8a595708f14928e5a8c15a453403989b2645e94ec3a9616aa3a2a18361cbd98d2d630e5ecb1a9a55c5a4c38b4b12a3a420c795eb485796e2642445489926c29cb18b59251f61e661ca72bc1572c653afa32a4956926c8106cc8f61cb198b2d631655cb19660bd23caf1632d6336ab94e398312c3ac614e495bd0dc8ca324852e5514bcc509b16609d91e2cd9555c61c16e59aeea382825a4bd1722d49b02d24098a3245caae538bb98b27c58c4398b23d8f0b705a94e2965c8a59632b58b14729abc826cf315a628788730494b596639b5e09b51ca6af2092aae5dc73296628ae8624aebaea5b164f85d4d0a6a634bc859861c993044d8b551c524a695d17b31224ad098d52d8b05e8995345a8534992d25745a96e29a2d4be8beb0e13516a5b97d5acc158c8f5fcd3))
(br 120
(k 9 14 0xb515129c2ae5382bd8752c42a9a0a75ac5a855ca693129c1355ad512cc9f15e6082f25695e15214b2942aebc96b5d55126a53a5e2f24bc15d4d4549e62649296a12608755d5d0a8a329298213b27eae9512348c8a93cc152564b54bc2ba498624b8aba46919157545252e42da5a82a49509f91a2ba9a96a05745f59c8b08d2d408d232b39165797a7996667817cad0b895a29627cf32e455c2965348b0a5b165e45f5fcb389e89faae0be1952f242936a695a1361f4535790a89160bcaf6ac842a9a32aa8936c5a5e5e84d8ad09b5442b5190a88a516a4d4f324a4f9660528b55e4a095d09a94a9296625e16a79972679b22a21364ed5d05e9852142144fcb5b1658cb4855d8717f5e4ae936baa9a0a0a7e2645389e91e5c82fe2f92e08b2849f0ae98f27c29aabafe0bf90a255794fc9b14b23cbd3cc14e0a72b6ababa9a823d5714e2ae4fd6b0ab8b6aeaea6082febaaae5442b6c095126421c9dad227e5acad95109daba545572e414b5fc9915713f464c117f1574fcb927415d62d4b04d9795342f247a76ab82cc5e4b4ad6a6951169312a58b697f19f5e5574fcad494d3)
(br 92
(k 9 13 0xd35749e9511752ca2ea5945a9a61a554427c5baba62a7e0bb89b1f6bfa8e35e9d82445e4a754429c5989b18acc93aaea7e1750b51b226d5d09d88713653aa2d395a29619ea38b58bf9675753f0d295d59c3ecae8b55b53b09d94b23c678ae9514fda70aea7617f5754b5f4c155c5e45a8a88a891a2dcc902dca50655512ea5e90a538c58a71665a9b2147296b485b98b1891825383058b2645b41022f4a70972658b215513152f13d0a12f29f81193124a982ae81ac8d2d4a099e13654429d2f16e15d1dccf09f14a17934c4d8b32d59916713b27ca88a5a5ec59b205a95e23c67aba057afeaea9609b13eaea7e09f244574c101cd574bca7544c53cc09162d510a5ad22aea89193045a8ad827559312a58b48cf296ab95115129630a5fc4daae2d652d8b4fcd31570af11ea593f059d3b55cad94b3042bcb499f0b519f5e4b4ace33e33d5716d2ccbe8c1b165ab120af3cc60ad2bf8c595733d4b0684b8b16b48ab93a0fe25c4f89b1e6264b54fd5d0598bc9732da489361830b726d3f664085132488c12d29f82ccbc92216642a5ec5aa2628624ac96752cab8a58cf04d8b76248ca7eae84fc978bf26d5109f1a12f21ab2f2bf813642b06e6b129f95902cc2f4b75ad3f16b13697aa234a1a61fc4dad219e2b427c699e6c48b38c78b34bd5152d8b03153f57413e62a9614aa88498a88ea294c104e95124c164a51024282cc4da7e189574ac93a1e64eca52dd9936525)
(k 9 12 0x3cc4c85753f494bd15a0598e60d2264489215aca58e647afe18d122b584655d18d5352516a9f98229218d535630bfa5e5acc4b4aa68ac9496353f18724aa584c84ca4a5fc9913ea68bc9e609911a6085fcf31fc731251e64daba2925345352f484c513f1a5524ae8ae829c59abaa59e67048c8c517f26cc4a7e18909f5657f52d250e6aba4944da329f987296312136125575896442ea45826d5d495190a4aba0b729c4cac6d2afea680c4b2a53a9ab184d8a593f2c62f24949b29c4949e966aca5e6c8a485aa7e04596e4294b53427e534b193529ca5a5e6481324dafe21ca38574872c615726a929061495ac58c58c9d92a1491f4ad55cd33045fc5ac62d4b0aea96b39e60b55740b53cd6904dad22bac5afea5a4a2d222a5a54b2c617925c19ed1867b12548c104c96b1cc608b596329c915452f0a917f30e574c11352ba26a39b3e0ea2a45748a9324d86253558c0c1574a8b5e0c1312ae93567d3b55cc5043aae3cc4c828e3993b10e47823ca71664f982115332ab94b14b56455d4904c9892762b460aae09952c2fc2aebcb3e9da4a0acafea58bc9894ecf3574c52757d)))))
(br 108
(br 99
(br 94
(k 8 13 0x9a8c5135424534aca4a03e9795d55d13d167534aca4a12f2cea88a08a76144d89334c534a09de14b62cb3aa2ba85748529a628c38a0862b4a4656f2ee59d250ddad157027cab4954b0a724a9e829d0713616f5e4b3a4aa0b2e151296978494895bc5d4a694726abc81cc488a75bc544bf59c34ca395127a53429c7796f136b2869a4a3eb021de31453826c4994e0a8a5e53af2504f102f9512ce5a4a712628cc912512f0c54949b04bd69544314b3a4a5395652862cef14e14e3988fa6a2ae2a2b38648ab47d4d0a70979e23e8bf2ce9e847cb394e2e459cbf5056b)
(k 9 15 0xfa5341f45348504c8e69a81672de2aaca4d4990852cea68f603163faa23bc734bca695656851817c3fa6a25e548a8849a5e77932053aa203baa24c9de2a52f2ac5a48c8a90a72c65a4ef534a500fe48956598a117251ca4925282265952e25345f0850928f2534751252ac9b085324c89752d2a68a49471512ae9aa1229216f2d23aaae2ac1e4c5b2a27c7d2d226d4d5740e6a88b4a9a29a3aa4a12f524a68ab837ac616f20c5f1a55754915d4d473136ca84db02ab94d2420c9322c0847c735ad5d09aaae535751842de5ad8b16f25eb1a7a4c95a12f0b38e6929561470a152509157039a92b5aba0a12d2a8a4a3a8b58cb96b284494ab89b0ab14626d2f1e4990ad96757426cb396b2f630ab1834acaac65ad8b1e459d69534c50504425711d415717cb314105f28c9e9364c8598a316326cb484db16a68f226a49417c9912509a9211849926ca10b197728e378a68e614d47cb30b7a4a47c29ab4858d254f52f26cab294b70c595a3142b45c96b16b5dc5f01f4ad26aab97767c2962422753d62ccf827a5696e16e1669a9792945f0cb8e612552cbc98a2741ec62c7329c14e5e4a512113d1f4bc95a2f93eb7807329c59b16a880a68e6538b362d2552c5dc5457955d2f3cc0be5189303bcab58c2f9422e42dc9a94109114624c284284b7146ba8a3941265091512ce56cb19570b72324d4a10545672deb195692966041a9a4d55728e28eb7808313e928a3544aeadec58bc96709aaae2ae51d6f67c1465755129614d57452ca6a4ab3b162f829a5c4b70285892ca92ade55c831a7054932da8929572ba3f8b795720cb3052d6f29a9292f2ad632b4cf))
(br 120
(k 8 12 0x850a894d2245694a05ad51214a72f52f24a0ba97aa895d05490a1462d6ab97f27c9f90a5ea9a49424a4f84f93627e544a91572de5ad9514aa891915d05f2a2aba6a5e9e6598075574bd16b02ea3ead64297aa69252b4534a895d11f1791f575042af22de4fd410505751d49aaba4d85fc4ba7e2ea8f972799a60429e65c81525185c9e6bc85448514d29654453451a322de55d352cd2529413228ca11592e458ca59572d25744ca4a26a1f4ac95d14b28255cac95d2cc20c8c8a92e4f32d4cf)
(br 183
(br 92
(k 8 14 0x20e4bc06359cbf1a69285953f27605e8bea382f4a74f461431231b2a1512c6b894a2f54141c564654c48ad17ac59915945942ccbc8630670be5eb2a42855aeaa8a5e1790ae9852f2ca8bd51c9b2ee2f22745e45e56b69411629da531235eb5aba9daae1972f22fd5127e2c608b274bf69c54462d3f282ca814e26d3f2ac5f97a1a55e418a59da55a4a0a769296e27619715162c8b41c2f24584696a9782cc8b0a92d420c5595a1632dc2d422cb762415633241ac6a885458b464a5494cf024aa59510b526c17524abb89b5051927cb306655d27414a2747911a28429c0e628c8515ab59890c48a1574a09654945f4ec0b35aca08a8a4a2fa7a2ee2a259d3b4fcb704fa82069a4aa5892a7ac584f8ae95122d3b33cf3)
(br 64
(k 9 13 0x5449e93213d0c552cbf1665e8598bf1466485a9690bc98a648314c91565ea5e29618a2d4bf0599562ce314bc85e4b3b2a314630a8a7a2765dca32acbf2f5250bc9361796557704c88569428d7508507d2d5955045c45a8528b52642b2b19692f53d0b8aee26c2ba654d2936bf8bf97951c32aae9512d2165624b896959c544b4af29daae34ace9752d62d5590a7136a884d829c731365582f932e58d297516934a5e5512aeb8829cbc8b306948b1362cd8b3155128ecaa5e09b0732ccab16a166314bf0612fe136322635634f5a7039b1626a4fc2b2c5a7a4d8a8ac6e5829c4d9562ce5f82242697e5982f265d4158cab93a0d28f2284b4aa23169f98aca8ad9792ca191184342d297b31251866c5ab4ab4aba9da4a5b83e89f97a1361364f89d94b29cc505dc4d93e629662e2564aeafe11aa88545254f42cc4e9795049f93615b2eaa0aee0a5166e68295514f58b15d2ce5e45e43e93616a294a1029da52f2a895d3153b2dcf3)
(k 9 13 0x18a4f9e62f418a928bc93226c314574a5a321812f2bfa6a41cbd0ab90611650473324bf1752f25642ea9e959304838494bf042a4a5989b2f427c4599227a15a4f84f94e799a607b564ad85987b65417a504378f6b1862c55d711e62ae51d955dc166538504aeb2a5c47b58c5f0624b8ab632aa38aea82bb8b882f52556432e625950bc997655252d6a0ac6398d28c294630a4685a99519524ad2afe2b20ea2f55d51c9f846989197654798b1a4aa08505632b69e93605aca70c594e26c5096717d5d3cc262b88d286bd855acbcabaab84fc51aba5049ea4a9d96e062b169d85b85e8a516a9eab209114a314a75442a2564379360c562c4f4a0936538654bcb1611f2f2538a150459c50a7a2ee9f96e16e18a2824d93e599e613d17a224b48e6c5846885316b1aa23164f44c53d18a5a4a706332a4caa22d2262d29512f2a39362ca28e4d42dc9a8c55e41632dd3d5ad59135136a5818a214a71cc29d63136a89661422b42b57916a67a5e0b71792a25eac60b4aba9f9350bd19ea5b1619e9d8ac89ea960b1ace2c63597e13e5dcb19665e84f5812d218b624d30b30bd58d51276569221d12f2a894b2ee17f1422cd354f4b70b7152678ef58c9d94a12f0508b32dd412fe2822b2d286bcce97aa89974f5630d30a30b715a2cd3d1974bd51296c58aea7639852cb317e05997e27c850f64bcbd07913e4fc599e60599972f2b1a825943129faba11214a2f5690b34f5512dc9b494ab)))
(br 92
(k 9 14 0x12501ad79494bf2145182ba5453f2a2564bcace5f8ad25e928a32ac15d3bd4727a2ea624a89635042fd3b13f2824ed6b06153b2fc5753f55c282284bf0bcaba504a8a7e9296e1592ae5449b1a62b22aea8a5e2dc13aba88d16a26cc48b38b9936a88ac95d2a29fa3e798ab83cc97156ae8ae8a50a55042cc558971065a816ebaa8217a575590a55452558ccf09e9592f29784b89f30424c4188b152838928a898208522c49850492aa241a0e5285048524a2764682329f947574ac9411d4544bc909163276b58b1a820b1a7e558167504b358ccf1694ed2529409f55d470b1aae1772c6b4a4a9f82d2ab96b4fc77a766296e0ab12e9f852c9f2ae2965495102d5892a29f93629603a96a1f49f4fcc52cc2ba9d93d2fe2ce16732e59aee11a4d8b59252f211a4e8be9f862a3e5b892855c5f2765a99e79b3201e4c4aee59cb719e839250bf1deb580c52ac5e8bca765b88c99e92a7e0698b734a92ad21754bd3f564116838c11252b42ceba96525e4944ec9f8212b29569784bcab19e9294a2765ac9f8c4a4a0572ad2f314b702956733c8f92f3cc16b2ba9fa4a16558c2356b4bcbd5445fc1fc4fa0e4bc15ac495908516a15292a5e0b29692ba2f92610a598565a52a245a0e6782324f8a92cc624b885484589734d25011625d896957f1062cd5d33cf352d8b)
(br 197
(k 9 15 0x2c652c26c8c8b52f42b25754b3cc26422c4d509132648d291913b2964f5072f4bf0bfa9241c9282cc4da4a5e815d27cad5348399215d5ac09f5fd5d52cf334c18a5e9710a48d317c9dad659c31ab59672ea26d4d1250c4b9a9f949026ca7302c388c91f5ac604c6a4aa6ac61670c6afe166caac631431a6257f23e5ac34a6298959c7307926d4d08397e3bcb39874ec2fe28cca86299526d4d07d3120be5189b05f31226d7f4953f574b705449f2cc5f84fc8f94e09d11a398912fcb70a518a2ba29c2946711f1deb5813e42afe0ef5fca53246795a2ba264a30d2aba31a079312428a529d6305a4a75fc192b5aa25a41915adcf574732fd6715d0a72d2b58ca97f58c4da3e04caf23225a55d26c5a45a48c9515aca54fcb75340c5142398b30624a75a4ae8fe1662123fa96bf96716b47cf30a51524ec3bd7716313617a2d6ae8322624b31bf2f47f19eb1a9a14e07e598cf136a5afe059a32ae85e96b5442ce5b9830b75aca59631512d22d2678c518131a5a4b7534a505a4b315aa68332b594d2dc60819c5b9665e8ad544910322bfaba544b726d3f4940ad18a598a754408b3149a966a585b84944d56333c544a696e5682dc5452526a22cb31513bcbd2442841631fc2d88b0dca70a71422dc58c494508ad64453aa208b2a2539791694954d3bc3145acbb8a71fcb329429ab1801a90a314b48c913d6b61d510c3ad214e4946555158cef163034a5ba4ab1a9a52429c0fed78a75ad510c510a2f42a25ea4aa5966398534851250a593f2a2928993144245fc23a4a5e9660ad524a68598265870c0af6694c4a4aa6819c42a4a424d78a702b90ac3aa2b185d45aab25453f2dc9b4bcab)
(k 8 11 0x8d132a493b2dcc51cc18a1653f2942a2528b18e61312943982c6528732dca73bc0e65b8acaeec893d58cb496e528b52cc1092f2529472925e56927e58cb52dc9b4bc05ba7e52aee18a2dc730d18574a898a32e5bae660c212ac95d5fd3f26cf31590b19672cd4b1672fe5b92f58ca58e62ba2c64bc5753f2cc9b13b2965fc0bfa32ae96505fd5d2c65bad29f9366285b96a0b4a7e5981355fd632cc1975a53f5042cc9f967544b70bf810a5bacea89352cccf29525))))))
(br 105
(br 121
(br 98
(k 8 16 0x18f2fe0ab08495d78c3128495d6ec8f5fd4b0c71560bf9562747f52c2ad3f5dc2ee2044e92222c33e5dd5d084b16a591f1515bcab12c2c22d84e8574b09515bc8f1f45a429d6f033c4c96914ea8ade4789d2441890b58b6aeade0b5574a8ab65848f14e5ca762ae2aeb585249daae2ee5bcb095752d0914b0c6ad65bd3f4542fe3b84fc7727c4784e93f0c5a968c93a2648493f6345f59f1fc29c45822c9d2c24faae09f2fc4796f31d5d11f1792aeb7829c4f8c75bc8fb16a88b08316b5a924ec5fd4b27edd809123d6f2b4468ab14e1523049f69404f91eb7a76524276cc9774fd790cf97f62d4d5a473027d3b5bc5bcc794d55c2d2b78b94fc0b497b6249289d2febe8c397b5855b17916917b2d2a881bc5b5753b5bc102b08b913aab8159624b52ba495991511695756f4fc5109f13215d4fcab0772e42349d3049b)
(k 9 15 0x9faea2964fd1527424aa595727e4a808723c5f9722b25a4a152c0a591ec5961136bfa920bc9695bd5b161172aba7605099d68cbcab25253f2d412514c9b14b27e27ea092a2c25044c84fd57242ba8ab90a2964fd250ae91e23ea093d04599e23d4b15d2ae9f92a5c8a593b29a0c7a96132b791e15123d3f0aea7e8f97216b17c0fa2fade5dc4798e569e213627a52c9f97214e29ab58a58a11574fc4daba0a15ac52c9faba8a8604a70a717e26d5d0a15ad352742ae8f96b13123e23e4fc1e48f88d1cc6f0cf27e2e47d57455c9d935424ad03b93e23e5bca70bf8e63c4c58398b92643ead617d31a398b913b5bc264c48b0991464a48da5a42e44ea420bf1cc4396f31d5d027d6152c5853b0c75250925416155ca5a6a4fc9e95d0a156415d4fc9b2ac21cc706790e13f1acbf23e5c96a608478f1029a928e612562c6923c8fad212517f574bba962ba316b5a9a8c85456f31623c63cb0a962c215d2d2584a88b647a76848bb817cf12c262d4d048ade9a8488690b48cf5bc8f4ed79027a2f2a08becf8a0aee16916a13a2d55d2a247a76b781326555d254564a89692964f5751572de274c7a6a78809d5bd594f4ae8204aeade9d84947113a63d4b62ca10c72de23c52c0b563d692a2ca902b096f1772de6388f2445bc0ae91ecfade62c6f0bcade848e65f823ead82ba265814d4a6aae2fe5a42f2aeaae9f9e20810b4aa255cae8de27c4d09e8de27d810ae93e19d2f2d199b1bd3f05744889a4f82d87115927ab29791bc5958f13a47ade2ae18f2ee5fd5b13d2a2b7b5a09f5fc69c4fade3165e44eb1e5dd8116f1650ea2753b23d6126c316b5805f24cae86b12ec599e2fc13a63d8b23d4b17704e8be5e56f17547d41055ccf17c284bf09d2ba254b291e9d8ae96b0b5aa2488b7ad255d3f2e4bd))
(k 8 14 0x1695ac7d13218e5497a2fe0850fc5d49d18e3e9922a251c0bca82534a95d428251c8f0b528254ad20b52845caba5e8142a0aea14e21c504a496ab482654d28e908a3851ca129a4e8a396aae84993510a0ab26458cb794e62858c3988769c95544c941c54427e4792205a48f505632ba1695357f2a20a91224789d4fc2c65657504796ab485a4b5276ae831ca9063ac65a464cac96b2d2c5922a8ade5ea4a1752d65495d1791364c827c9f96b1f45ac853245d42ea3e8992764f89f98f0be47c67ca384cb1e47823c17d6b424254479324f847c47884ad2ba8848ba932ca8de5eaae05693e2ae6782844fc7d5ac2555d0751422c22cd47424bd5d419e5ac950ae9322cc26c564a1166b684fafe848564439422cd5d55c284bfad65ea6a60858c2ba64d6f2ae439322d22ae4398218b2f22cc58c5759f23d6f1895fc2ba9daae5ca4a788b7))
(br 120
(k 9 15 0x2a2bc8c728c5e4085564a14bc2f2459e60b495214d296b4a322ae9a9661692c6a69de9296214b1575653516926a929821f62a29785d5091327985d4a90c5a9614b2a4312a5836a765056d23c52cb8982b48dc9413325c4c48c496331cabaa29297217d11e20c51a6a04f86323c4991a5c8b39475844f42ea624852a41794fd5908751cef26a1635645493d024c41a96ac9574d4a14bc04196d23d4158c18310e47a7e5fd5d3665fd812ba1522deae854aae9d821d5d4fc9e89a95d1522da5745748f6254b28417f2ae42863c592ba2e2b8969164624b8aba469b93125c45d11a5491eb68ae82ba47b12a5a325c82ba2a48f2fa15d15247b12a58b8a7a29611e28c54adaa086254b023d8952caeade2e22da584bfb1eaba6a59a4a2fe59d5d2e22e26256d152a593f27a0b6b125754b08755d350d98be21c265612dada89a96162cbf967495891575754b1692b29e8cb88f08d59d4127e598ae969062c6b52cab8c4abab68b088f14b2ae4fca0ada548625612b22ceaea325c9e65a82baa69460874d41795d5510b1aa255c2de55c872c6aca6a9785bc6b0caa6a564a889aaba5e45f1354ecf32840a0a12b68caaa228255c9e93f2d45e4a694a29615d17c424aeb162bd6f0ca95d17d574d4f32cc1164282ae5048d152429612ba052d8b1aca95d4f32e4bd17513b10eae89d9513ecb0855c9fb2a5e42aec48bfaf64ec316bf9574d49faba05cb12599790c49972a56727ea09e6157654189585470215952fa634ba932a8af21352d2ab93d0bdade55d513ed2f0c09692c2549191612ba245890224af6248d0b19572ba9a8a22ba2ba9a852c23d5d5bc9f8cbaae439321413bc2ae56c994d452c9fa32589511690c68a360d5126a27e4d5193042ae52d691632ea5e5410a593f06d23d6908f5058904b98923c639572baa88c182ce5fd5d1b35a58952cab951464b949495)
(k 7 12 0x544a0aea594a69524a85a58b2c628e276aea0e5a827ec59634bc545072945842ea5a54709d9568396a5c820e41ade24c58d2f31c58c4bc6394d62c11e5fd6313b51d610a8a4a10eb08282b7947284c728cbd052569028d5d41c92ade2b254454525092952a6a7ec58b09251612ba534929162e45842d5072ad3b12f14d15d4948f0aea9a2a211e52a4a0a8952928b54bcab58cc5)))))))))
(vacT 142))))
(vacT 123))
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
(brp 99
(up
(br 118
(br 156
(br 112
(k 7 10 0xb56d5632e42d5952962b60b55252f2960a5b4a5047928247a5e52c7913a5a9723322f42d5496556d0c6b6a14159c58da51a5315c10c3895694628ee12a4bd955340c397930c58ac6748534790c305ab023a8b5b264e8b097958d2f14d2b625e408b12820872757360d35)
(br 152
(k 7 10 0xd3062996b18c1995654876645eaae0c562428d7d52c2d4d39876245198a2aecaa92b68bd8c1ac655cadaca32a1953145aad6594beaba1fa42c1baae8f234a6549d19f15d3144d9820fd2da70485834ac1989704c56d4beac617d2ce628b3aca1653a59534d4d)
(k 9 16 0x3caea2ba3881e52f4d414b2ceaf8e2608ab9461a732eba95714d09b09d0f2caabe9784da9659cd50a599569cab9a62ea2ea9a8ba99918b6a5650c4b3e65c2ca7488723caf82b4e95ac5d46446dcb3b16a6a5ee08cf99714d1a2978568bd15f17a4d4a49752b65a9d2ca832a9a96d67caf861cc89d25d54d2ce17d2ca534e92ceab9f632a07926c54aca0fd2555d06555b4d457ccb9572e656d653a43142f56d1614d45b5650b28c19875f49b0ba96565c7f18aa585d50b2ca2da5d4b2936ad86289b574cb2e5630a70952e45882ae5397359418a2c5570cb52d6d1e41652a4afb022ce52caf82b4795356d00f24d8c552cb932a65aea2ca5d4ae87d97553452cb294d15f2ae9ab020cb27c6198957cc98a5b4e5ecb9854acee083d972b69820a562460d653220b56d465d6526a16d6d4b294a15a08f534bc9752ca52896e08b38a683db065d49517e2c4fb1652da5d45f4b696555cae9721652fc17aab8b54bc61b2ab19d615f2ce55cc08c5946f686ccb1887316dc8ab17a36658c85b062e660cb198b2ceafbae062afa504bd3061961d2ababe5c85287904a912314b50698c53a55b0b555d951830cf8cab2e69d0b18ab5832a61c6e98658c6248585490b18626da710ecf8ea094b3eeb8e094961c1ba618c497b67da76a4312d38870c3302afacead834d675057506fd9f0a304e946dfb0e33e654c8828c755d5a719f18669caf88759d5b1650c516a5c8628af8c54bcc8b2aab85d56b2ca60c57c5a86355f6e5c102883f9025a8c5655495b41ba57c4d90e216518c396759415f5d4b38624afaea5688f175654d317228c9502b55b2ae518d29912545f8ca8bf1a72ae5193615f2ce4a8c59632ce5f8b134cd50dd0995f42645e96234a1e4374c48a31d4c997d60c34eb583759f30ead95f5d41aa9498317d34ad395f59cc557509)))
(br 165
(k 9 15 0x282a782ce60a9a2e2574fd4c43f4ba8574fd292d38438d5061d5d324b89faab8a49614bd1d070a8258c0cd2eaaf989306649753f56128225ea4a3a18d2e2a695d0fd19a57429ad999759d854c457434ca695d3f42ea3f4b3b4e2be294584b89faab8baa5e8e8eeeb867cb3963316a689892915d29a2ba58d292ea3d9fa1415d418633575091574624c09753054d0c4a3a5341852da4e8f6989fad3860466a921fa6046047e8cd5b43356f4c4a0a5e11d5d45d49894162418a989412ea74857d2f2eaa482958516a94996e0858c7b0fd15a1825986a8ba8b53a4c30c4a9a0fd4743f5310b7b1265cc098353c750c09c21fa8e8ad95d4c57d1eda7062597106a783c84757529aaf8e10b523a13e949fa438314294fd4c48e8529c23d996062a62b186054957c1894757d1c218d2eaaf981335614bdab06299618ac48b283f4b6996baac20ba8b513a2945d47f5b4709963a541059cbe9fab886245e97155c34e658d392f2d4c48c53f56d1575753102d462ac27e8b1aea1574c4b1aba94972052852a9266a8218917516d4bca95054f1610cb1aaae8c119a2c25486698a17d1e2694ba8c9182c485d4b9192b09fa8e8788cd182157574668574a697159cc131414a26ccb0e9334fd4c4a3)
(br 174
(k 9 16 0x18a265991ad69c2f2d3afa0ccafad39915c4fd0c30264871d610e18acc80f25690e3d972d39963063066442e487624624ba864cc4b064f95f61c694c88c397515c26c5c92617243b4e7e8c883562e49f64d8302f4c0b2628c9f61c60c192c1975087645931876a5a75843543c46496216228c6a85c8be0991922e53105c96275b26c88c4864589252ea83c4c08792d6658dd1aad4aeaaba6a1792da6259f05e4ad34c5e42c4668b523c33244b266acc18ad30a4cb0265867c618b513634c8f0953323c9aaba8ba8588b5132cc8c91573261a72c4c9b0e34c2c45c8b55d579056aea2e4172338c128c3c495624fd0ba97d312a782d4c09952fabab0e59c0c926d890c49793c4be860985324fd2dac1ac20c319619526c599aa6681e2ba9aa8483f4cd12a75a52a380f2c1851983374b282c5470c51ba2b5a75f50903354760cc394f2c6658629651865d433e5f460c588995f5a7314afa1230cd519a10b2bed398704397d42c334c567c61d6332d6b0669aa1476b4f1066b0e23a315832d65a8d985ed093557d5842d65f4c492917d19acab3e13228c948bd96d31242d955d4afaaea48ad8ad96f5b4b39090c1ada08485c9d6d3adab78212335a767c5c8eb0c4b4e4a45cb66b3aea11d0c2b4e849c742c3f8212baa16cfad60c9334b583a8699568e8254b7aea1754a4558b134cb5a126aa82161254af8ba96730c18228c644baa6a334c353c59c3122c55f0dd4d49d19a0b12644d49d2b432429c58ac65d4fd17516215727cbf304eb0b134a0b39226e860963524bca1632237413edf8c314664a6a3f43225e49117e04a922d3ace69818ad2a52324cd4c54d)
(br 171
(k 9 14 0x478d16cd87034ed2ace63434ed4967614fd18105e98a34d0919ab2a6219a5d43025f4c2a5e195664c2aeacd993037ecc8bd4bcc88cd5b4264ca8bc9912f4b88c8971605654c40c32e2baac214613e30c518d53356d4a547059ce10609752fceb00f24a9fa5d46296d6545199a9485c58d19a181182528510a53926046087498a328c299134a3c9fa98a9a0bf30228c604c69822d65f4cd67c182604771461c20f26682b55f1c2315096552f29a2d603725a9123848f1c7186b582b50b2f23ca12ca8848295b51aab580cb2d59d15a19a6aa123c5951f6cfada03c8b53359505b59531261ac63ac2f6519e22d4c316ab587914a28c42c9906156b3368590edc8749d7033e30cdd5ad0b2f651ae20872b44c842db92f22164385a97d2649f09b17d12a699020cbba24f8c304c95a85ae2caa12baa920e1149654594b09729785a85ad3123ac98644b9604c10c2ac61c230d6b0e91d6136988e15cc2be4bd815942fc2c4cab2233230415a2c5c90b5132cc8c14c44a460ac674ae21721932e54f32a30e2e2624d0ac674ac27e85c829e6597228d9116b05cb023025cda95852f3c447461847425cc49726590e29e748a79890312ca8fb21d972de758cc98947416a74830599374654eb0b51e25c8cea3aea8ea19f5c4d398904b9e22d4cb0b5043b2e65ac61521633a4791aa3741951362e5633a46a96a6182c46a9322e42c45c9fa10e1364c8b92d454a3a0b50b52e4cb3ada95d535)
(k 8 14 0xc49d205b469b4aba812ad2aea6a8c2965069b4aba9d2a786a4c5bae2522ea5b45e91ed583a46596d594b95854118d195624b68e10634ca9fa6043a463478981265896fc32eb5abe1756ac748ba8731752c2625ab3f430c5c993304870c0ac235a2ea7e9816dc64c29da961d2f4d4212172c9aca32eb58c19890c296b21d713f42e462460466972b2a5e98830261b6e59c5284d4b2b025d4b38988b28a560430d751847d982306192c4864981312c5830ce9584095624588c52646442ac58b1618abe9d2989fa0fd18a7499a17d1527e8c10669673f4609752be6182ea4a9fa03c9fa4a99a6aa52a68334334849d21955ac30c848cd5d45d54d67c32c608334d55d4186425753a59775c19a2fc424669aa17e594c11653a56b18119aa6b7e1350bf42d6b0b2b2e2ca615d732a2161953acb299542d0965c66aea584cb0ba9823354d109026c54b2e61aea334e921c53433438ec08f1212c18e95ad5f52563)))))
(br 112
(br 154
(br 151
(k 9 15 0x1dca7302d4b0e65430c32ac596129cd90c099518714ebc85c9875c4fd0caaf26ac61ca73654f58cb782d6a7a1a2da5a8a79fa0c331ab583aeccad63b81fab5b225c810616a3d9bd565151fa34a6c86c8fd665952746641b55ccb594f5c4fd173181584d958c106c88b0981171302c89322d432c13653d713f4a70b8991454322b89fa4381d223c756f45085a9612da5c986c3aae2da0df93ad3ab214261c6e8ca9872d42e4b9986af82d42d49d6542d42d453adac3aae0c310eab86e9c152467cc585b59f2bc30adf93aacad618664cc386294e2d4b08c285eb2aac9790c2b0e65432a538c362d4d58d390558b33246e84296f1cc5bcc329e2de53d4106cc852dec3861d4f2ded394e18b57c5e45659b0b8b0e35aa0b16b785c429c5c4c3614b0b0e30e62c61cc59931f57958c2f2634c395e31ab1816ed4906c58c3853b161ec4798d30c644ac98d1dd6b75c1876a4c58d95e4c08c30b895930c3657906eab2615415bc36ebcac60fd1324188518732c3d8c353dab05e8956943a4bc899644a085ed311b229c619912744a8c517a329412ac5c4b59853221fa3a58b0bcac65c415630d8b5add70d393229ca099114114ec590a1794745e8615cd3225e4fd5bca105088919169cfd06c94f179265a71128e8f22de10e2cc5acb7949274990a1132244e908916f69cfd37595032261d6b20c5097a19126432461ac28e85c5870a165462cc999b32a2f4324ca8a769d790c5b6a316c096b0650f2b8830ca16554f05e56f65430eda94f186af96b644fd2e551)
(k 9 13 0xa69fab18b18b186a9955ad4d2b69c9410cf9870a116a67d4f0c09425c44cae2604a78b89812e59116aab9fa2ae30ea6a2a2c65b4b583c97228229c504b95cd392c45340c3604b555c2d412a8a8b530c58ad650466c544544991e45acb12826583326356b55c5acaba2a031a619631ddd75ac57c69cc5ad6a6aa26a815e5ab360b993a5b4b517a6185a99f15115ecd86e8b92743693a2bcb50f2478b730c2843755116e2f662c7935430c284b92c56b05ed9f2e6d3810e578da96d2759f0872a2665a75ad414e5590c39862c44c8d5a9e0b52c434c33265469b22b88a7ac261aae3363544c54f18b2b21426a932043893156c594f5ad4104d9921631dca10a12f43225f4b9aae5acb901dcdd28416e3b850b566a9222d62f4a930d510338d35bc53d570ca96b2e65646a93253c53cb59731852e65e4644caa9aac83245096e5cc6446e8ab5ad8b30d514541aa2c5630beac62b2b98d32d4654c385456b62c316b597930e5f429ac29790b9b52be8ee0a116a7eb2a1512fa7e8bd2e56330c05c98d5458b5ad414e4e9))
(br 138
(br 156
(k 8 11 0x1ba5f4b68c496d2742dac49612fa17a274b514297b2a8485b4c0b126555b15f62cb6ad20a14bd950a762d670b9b16978345692c4af0c5ace20c5089794e4e8c58c5ace69a9a0c5b126e8a11721ad424ca8ab8c598157c62d6b2e6619d22ce2be5b4bcb2a30ca11bad386197a97aa21792faaf96112f5a40b93f434c5789d23cc318b2fa30e69d8929d6d52c25e2dcaf1a60b91a62bda516953423c538b9274c30bd2e6274274b515729d9506e96d17a185c10b997b374c6853ada5f47709d1732f59542415130c4e99f15e3b86b5a517a2d42744384e8bd4bca165416a6956d17a5c9695ad59)
(br 166
(k 8 13 0x74b8210d604c4b2a1863444bca76f40a732450a5e3a45e5d70e90c9624c8b2ac38618428ce1ec978cb2ac589a228e5acb394e2e653dab189055a5e30c470429894bc749360c35ac748a78c34bd5f61c28e7e8b716729e4a95f0953a4d35a45c4565791792fa59c1796445e4a7275bd04793a69b823163445381322990e2cc5385091e1ecc36ac0c323c659a6b4a960b6989322ab95f4bc5ccb5ab216761cb886a52f5e436ebcab22e65ac26c418a73258b75c28432450b0e1813165ccc9344538748a70af95b2da5cc7728421c4a87731664986d5819268ace167624b69791592844ca5e0a716e648d133474b2a09519a32c0f6cd9ab3262cec5a5e538624624b706493697b166885e8c58b711e6684bd8b0b998b68d59254c35a551)
(k 9 13 0xab82d4be9721a6b4a9605cb0ea59810a71862d4848d35a5470d590a2d6ab8bc9610c355c29e336bc989186578c293a97a9610962430c538355950d55f50955c212ab9692f661435442899294cc88f5ec5cc294b89612da23d0955cc0b2a97a8eac8654b714f3f46a85b8d50ab2d2b081925a59559cfd3346246aab230232a8494f05095721cb986058532a64986748c583165e5ab192316b4b3a1712fad596d172d39fa18731630c3a4b919b5a57d5854b0d514e6acb485e4bd99329c56591064ad6564b92d2b685b4c91895e4b899214ac886e8c9106c58375a91ddd70bd14e2be5c4c9171375ab0b89891716a51d0a710617126c53992c596d5a59d0c3993336b89892b20c32f2c58b8847b125650975c1923526eae2565ab0284bd5c4ac9895a5850488bd6449d1028484d89d53c1eca71321022f435474b4a2746a8a55b42646a885474668ca052912c38294851a23a4294fd62d692ac2e22b86145eade438438af0b32f23989d30c2e2d385b4cd1872f659cfd665470d51693f44c8a52f2362264644fd15c812841866a8a72e25ad891892441061dc9d35450a12186244e903d8af1864e8a7909186344ab0fd2842147e8c329c890b796b70c29c578ab1667e8538b334499375954bd51)))
(br 134
(k 9 16 0xc48c4ad230a3554b0b499a1672dc6aa12a38618d506a8c35f5611691092ce6246196e3566a86155955c296b69fa0d5a9ec29d2a3aa232a2da7e85386aa12ab8584abad25654b4a45e414e5e49565453cd315f1952658718909794e2ce4ab4a14e53c61b0a252264d506aace3a4c08c09892524ab2ab18e084384a986d5a9631259cbc9912b260418a3544c8f2167694508c8b024aac630a694bc98152cd909505389b2147915229e34414ea796b255a509782dc7d06987b59c9794e167364509864a9faca80f24294e62ad206aad6ac8156b3b0e5c436a614c49326a8e961cb5ac65e464cb5b1616b1a26aab2eb8bc87b1b20b9abed18afaf2ac830cd53a5ab0790956941e46898ab4aa2a68635592da5841d232d952d60cb58432c5285090a978e961414ad2832d6103c90a2952f1d2c2952b48438d516e0952dc2ccd558412a2a44eb4a74827459991654c596d0ca92a355614bc0c2967624a798b4bca51d21954bc2ac509d24aad2848658354b4acea685ad8b29e18927453cc590a535851a52d6156bc94d354e954541)
(br 142
(k 9 16 0x16b2fa28e324be947544b196f654a08a396b282b4ac21512aeb59812d2a699a0956246542d56917b505610ab9b25a40d1624c596925462aa2a6ace1412c229ccd053aae58428266866ad242b0a2a22c4424b08a7334c532c16a6143065ab32b4810eb3aae095614d29955a54f030e3cae25a85389912a5f58552c1ab60cb39855a430d4b5840508ab624950a11691424aa8eb3aa22ae52cd58544544b4b16585676541425e4204619890a717ab0ad2ca92aa69fa14d58c2a2a6941034551534a0b2a14d2d61895354102854d5e410a4c889624a0b2aa89092556714d212588a684282859555d4928204a96620dab03c8a130c8494165551334544a081412cc57aa22d47b6ad4b35426458cfd1870ca8ab214c4b32b483143f5855c54b19930e52c0953f595312b4a8e2d21ab664848c4ad2a786043358755c6145aad2a3ac20b557cb096d19919916a428a3ac2b48478af90e19a364670b52742d22d25b4b8979654c696a2d66e8a1425575245c4b69812f21b20a15e4b69892e27e98116d6558706558b365630c3ac65b4b098152c0a712aca8c562d695341ba2642cc284264478731e4c3156e182845a44c9791e4fd16e2b832c4a9561e46e8988ab28e3647d0a78732c65587b29c2845acdd26485654264688508831665b83c8428913747b18d04cb1a3b8274b5a921e45aca3a12149264b59b2ca8c598731ab4956628c885e4c69662ac731061a5142bc8c3ada0ca37430ca7942c68365991421324088496b29e30c95644773560951362844c96f2cc1e45096e0f20f22546e8ee1423747330c1e44d89d077136619470bd364ab654d55452f)
(br 166
(k 9 16 0x588ee5085082c4773563c94e53c102264791a204094255c9c9632d2538d14bd952be5aca7963163264a112f1e461c5798b1e92f26249c932eb8b1b560f207d58ca106f59130cc486c8b3942a897d4c41426185e458d8b2852f17d15b2c657ca160d396545ac24c3d8ab0b494f1e45729c2c25a4ca8f215717cb38b734cc31a2d292a162162af99531625e6242fa4a8be8796155117d4e4990ab9712ce30eb1a5e0f6578578b3973544b484bc772d2c38544b196959c2bcb49634bd9515c58cb394b097b2a9c96962ca70792c6a794a14118429ca78d12ae5442ce53d69505950604c352c5b8a7ac63465aca78c5a82b48a08a58b72c6d5b0a2be0b725ed295f2bcc39630d094961d572a2ca92a03f5952d22b98b1625249794e16e6882ce5cd955a45cd51504a53342a2a08b59414e414e264a0aa258d950c3a725acc08c89813f43f4c0b5628216b1dd3916b14e624619fac280fd624c5ace5aca0aa258cc0b2a4a8a08c396d04cb2a658c596d196a0aa26041e45048704eb12564c68c38a093a625852641854bcacb6a42a722a265429e544ca932c489796b4e4fd294dd1190791421422dd63296264d905383c9a253ccd5a459cc396b544524be8b18b12fa59d8532a12a2c43c8214791624c8af5ac5a458c214772d2c3855d591732c65a52f654a706d5692fa25e2b24bd732b6ca8f268a72628a78fd1a63641566194f1b216730cfd58c1b2d58fd52c0ca92a2f468ace5ccb5b16a88c396b2da5640d16d5872d6564bc8da84a879282c2b16eb8b1858d85062cc359d6d185564790c33a5c10c298b58c30a508284c31a23cab20d28a12444e8fa504e90abada1871e5730688c362d634bd954e4d5)
(k 8 13 0x29614e6244a85282c48f16e30cb551ca5ad232aa88264264b514aab8e08b79a72fad5a962fa6246ac326be9b52d45f4a751c2d6df8c490e51c6252f53d690e69915bcb38528bd5a52f65414ac884c96918621c5a495285890a59632e6618a71322d2264a55f5516140b92956b02f25390a0b95a4a56552f0a51791a75f4b496a6254b025e42b2a294a71692ae5aa8eb68162adad604096a5cabe624142c382e4102cc942af8a755d950991a22d4b597317a5c8d559cca832a57cb530ce915f2d6a885a4d3052972d28d552d7d1632d662419f58d7d32a0275b72d44cb2a9785e56709d06eb6ab1a5ec4aae050b2a9797d5442da58cbcb12584be8be9895a54b6153916d1932da065b2ab394e08f334c296730d690b530a16369458cc4b0ab4a960daac65a861b2a2ce654afada18606190e5a85a962b6ab616a61418661d8558d4b4e529))))))
(br 120
(br 106
(k 9 16 0x14f5449c82bea396f5d4a0842c5ccc5abeeb8a30a359d39065a8e26ca484da826694f06a4b396d3142bcd35d413e51860cafa1634cb10a8ad65ac4f98a57c67d0b60c51c4f92a2b440aea518af99aca8a3963062b7eb58afaaeaca922ce0588bd59cd3136ba8eb9675ad410b315a1635d4b392a166588598ab11ec48770ad17aca92a2be588d38df8af60c69d6b0b585f2facfaae51a160af2446245e92916b18555c15d67564af8584bd6549502f50b244684ac97d1f424c5589f62c2ce948bd09f62c7315e518624ac9834a44a45589f2be58cfb05713e2bca32c4c51571a72ae4a860cc4b4e55ca326d394255d15f2e65bc5185745e8b7946ebad62de545410c4ac60ae2d6558ba97d2d6afaa225e2ea4bd630b11465655d2bd4f4d412a4c8d100810dabc94f2642b440a123b8a30848991a2bc82ac571b2b1b2aa89362ea192a7826cb1b0e15f6ad4f5843245f56309315628cd11750c497527dab146a7aa22be60c2ac1822cc95265891a72ae62415ca326c57cb0859957564c49a6aea962c234442caf8bc9a617519acaac2ab84a8b10cfab234e64ccaaea584790baaf661cb3861d752bc5f40c247aeacfa160a32ac57834269d752843e8af5e43325e58309515e558bd584fd5741755ecaf9674241d4559a23125f45d4b392f654990598ab254528cd0c3aea1875d5bb31215620c47b4e17925466aae4bc730ca9752c23c92f0571564a95ed98d28c909525e28d79156a7aa2a38a582cc951621663caea34e324bc828c28c5b1665e56f0b352d7526d4105b5755bcb58255892b22c262497ac6a7818451ab236458417531ac29f653caeab24c83ecaeab2afaae13214f62453d6b0a7932ba94619d5d42f4c58ab1f628d6b5642fa146b59322d65f54f4bd514d51d)
(k 9 18 0x4bd350992828e8979393440a89329aa5e0b595b654993f4dd1492be30ea389aac626a4756102545aaba8e82ea59d474749aaa27e9390b19594d52f2ac3f426455c5757551ca0a3a5881d255d0d2ba9a8cd0c3abe09b26aab8d32d66082b44daa22d414e34551694c28b08544a5365354bd1d06154b4a432ab494b0a51a2a88c0aba8e8b88438c09955c4ae9d64740eb61d2f0132655871f4eb3a5511632a22c4438a315109f26c5c4a897274a9e9a9fa6482164384248750428243ad66595703dab20a35d5414e42c216b3a57d2daab85ace9544ae8c89732eaa88b1b7a2a27d865551504e91a612f374af5640b79d24f86556f1c70439d23658b5ad2f5443a451887021d9130ab58544e96552f55d3102ea3a56f27c57c295634bd5107b0e927c2e4b10a532a2e45aa5eab8b7a827585ac9f08732c2624f8988970875055116158ce91712ea03d972655710d95856305499518b564dd17232425c5ad313a42945c9b2a8a5ea7a6a1352723356304a92f0b158c172978fb14ea8a6a15751c27258ac6949d61711710875449f05f4ca8f6b183647b10ea8a5e9aa9e17551cb581322d52f14b28e1f62655127ce95f45745d5571750e927c2d6654991b297aa29aa627e8a78b194f5f4ac88494f51c584424a89d22f697a8206cae297834aa78a72b25c832a53ce95c4ac9d6ab83a5872d60873a4baa9e58d514d50d14b011e6992a21d75162a382a25656b37408f136ba92a6998226a1591472967590e2a2668a35d452c65d4705c8a35d53555c132439595accb05a89952c14e24d691621964389551c051d755e495264d30a7053aa2519b27e82555109b2d426c4a8cb26410e10e848a9544ac9ba05e49f1752c63da9e4d8ba9590a50455d5511634d4a73652f474bd))
(br 116
(br 106
(k 8 13 0x28229a6c89a82ac4c9894d491544544a68af8550ab2bea8a6a17529a479a68a84a44a47d4d457c61cb5a9a2d65350d32aa882ac4c8a89895345ea6a524d9034d5f2522f53505d4b76f461cd35353958c2968684a5574d4264af94d0bc96b5350d5440a12d6a8a1a1422c65e8aba9a9a9b20dd17a9a857d7516e07d24436aa234d4d4e45f41569a8a696e50826c97156be8dd24421a3a8ab2845346e97d2655105094d2de5b8434a10752d48f34d15564136a894d0fb07d8b54544dabe0b55d44e9412dc1f430c7d8a161453cb5a1a5055156416b2dd4d2a2b199a32a09f2c69c98a1c409d1ba2b58554417d624ab9510e0afabaab2a382aec68ca18d5ecb509d3754906985696e3a80e662ad65586189d07d15a2749b57d3945417d5d426c5b8ab5ec12253d7d545471a504c8ab1c4d28bd5454143509)
(br 94
(k 9 14 0x21551084b169c81850916305f106439521320e221ca90c68e2608da90aa8a621592c6654152b2861aea98aa20fb0ab30c2e6c5a82a8861abe6687598aa682d5650fb1866f466a9a0508b958cc34e4a78a385a54f0c352c1f6b494b169322a7aeab88ba8baac6186b88b15d45aa8e2ea12f58d6952c9c85d4c30c592a5d4fb01ccc5194995457d09cb0a18675c614ba92ac885d4951632a4132c396b09530d51272bea9a989fa1653acac8b195930c5e45a4ac8b89592f2baa12a38c32122e4d29695d45d4c2afa0d9a8ebaab22ea34664c6ea8eb2a9e1fa1faa782ea50ad258c5d4b18ca98b2d658cacad2af8acaa261a9a0cd5d42beba861a9ab1a520a95a41a564d4f0cd565510b28b569416ed2ad204a90625da51a55ad51425414340c5986b5941182ac853c6444f8c316a989fa4e406132a5a9860d9854b2243986a7830cca89f2d4549d616a16ab28b10b52de61a62ba8a78a78b518698982ab8a08fb06cb16b582245e5411ba6c8b5982618a083256528232661d2f25c25e504438e6568d912f12f18727cb796b5e41756ad8b2fa5bc710c892eca95f2d6644a115216b28cc121cc353c5c4af8b2b261722a4a78fb28230d8b2b219230d953ac15b2d64c8715f43f45644c99504fb0e30d4d644650a907130c2a4873741763226756b32a4299298aa214f5d45f5510c394f184544fb3ac34aa89751524e4b903d96a4c45c9392c430e29e4d8c20a954432a4c8b53f4eb0654be932a89392e52f0ac9423745a8ac99531613623cca8c59423755116132a26d5775c23ca88508da0fa32e32e6555721d756f417d34a6556b25ea888f5bc0873f4b58ca0be23ca12e4c358d35)
(br 97
(br 138
(k 8 13 0x9a8a115229a4d4132285955d4550dd0b89422e4568b78fe64870d5f2de69c47b160b915a648324509fa374488552659554432421c548ad0ad0951322e456aca654c9544508991522c466aea3043023357557c23cc596934d4d0af96b0dd2de4395f2845c5a92facbaea08729aba8c155c284548c10ad1952e2509912fa348be89796b5e4439321ba25456992a8a6aa78375511628482657d0d32a2142545354346485885b88f34c604c5828da72aebcaa21812c4b58a119260a9a2fa434b50614a692a284c9334264142ba9572de0ca90e508990a113264aa29a8d337559)
(k 9 17 0xc90c918d264715442d4d3057cb192a6c8c127212958cb48594c092a614a0aa22eaaf99aa6817265557272be8ab85f4a6a9e29a988c694d1821ad2525f4752d5635d41e4ca8c90d29823254f18929a655630691755f43c8c94c55115f2ae1a62ea5cac69c95a0772b23a821c7509f132ab96a29a5c4ba89919928412a558a158cd90ac92a2ea4c8564b59422649105192621c21c498ee2ac28c29e5cd8930e3b8ea60aa22c630a0b51423056b146c5ab22b2142b18d29c9ba9a85882b425c3c8c92e5510b78b95442ea6459b09f5cd5765430a654264cab122d661ccaae2585570d597d2643641724c8a16a55f09915a2e4c3ae214226c4c856b8263595544624c297d0de9f66acc48c4b2ac59615356317529a3660fa2e591182b8843ac225e13221c5894d62425ed585c982b886ac87585630a113e1820551f456992438e69466e975654af97d2844a8ad1d4172cc96f12e172634ca8fa4caa2a7a6a14d0f22842d450aeaab860b022e61952fac3989584594142caab69c847a9626a1423a8cd0cd32a4a985535634a42d4be82d5950b88be92a1d4b1aeaa5a5203745493230475162ba8162be9915d41b24c8b1614375952554d03048725eb88c38b15345ac5cc43b2a1bb65cc38608ea1522c5a909b0ca8f2305972dd711872ea5cd4d55c3045f46917d32217d32a624a337499545354c4fd0604c11b21522544c9fab1853cb2982b482a469ad210e594b49a5425411810953f42be5356305e5752d55952d290ca9fa5d426cb588f17116b1faca8e625ed5823ca13054f2b29a83741b2acaea1522442aaca4c8156a7850ac65685092a16b58c1723e89753c1ba6cab24c85f4508b92d6b185f5bb1715d54f0b59ba505591d5355450d))
(k 7 13 0x26a16509954535021c85151312264651712c64988713e1ed511f456a6aa79fa055c9d455590b898953caca6a5050d05bad65442ca5355f0978448951562b5654555153c14d5ad2958ccd05954b29a7e94101363d89353c1652e45bcafb2a4c84b89f3122b54f544584c484c8b5654a7aae7ea6a049a9e9a82f2565572e26054d2924e85682b52f57c15aca9812b226a594b92641ec3124396555cfb545153ac1f6a881f44caca6e8214ad4d531))))
(br 117
(br 100
(k 9 14 0xb1857c296a88fe20c4db4e29865573151294544792c22ba16d32a29567545a71ec17132aa4a2a1492945fa3a06199559d5102c515294544d16d54d26a2be2fc849351673455d55c26c52d6526a2ca17e2baaca6a09b2d4d2826d5915d52d6526a8eaae07930218b544c09bab28142254c3136a896929412a2fc58aba2b2a8a6aa698203358703f59ca7a9a09b47494a8ec98475930d15343c8a394d2c41dcb48bd1725849483454d2c257453c8a985545a752c7b094b3e0c4965161475875745952952c2965cc9b2ce2c46883a88515cb99361dc53cae9065f826d5113a13610e5f94a0f2604a8b0a09b0ee20cbf14acab4e1362fd295342ba5f853c7d97ec8a6aab9fa0a8a82568a081dc505c12a56537415a6182ce62cb7b3a52932a8a12169614215a503bbae704b4aca548335812122da5e4264568cd595510c12a2306848ee212b49368e830c2b4d117ab2861426d6526468a9a7e85a8604d5b0a4c96d0c31321675a4c595e157316bc9712da6049d534614b282be299422e4c309d172688614c398b5c409b5e4a78f66885e55f3165b4604b68a5316b883db12848c296f30e62c43986568ac8c5999352b28c09651794746ad8b6742bebc95930218157cb3b16a6932a8a2a01dcc161c35a5b4b5026c49af25c5af0ee7ea9eb196f0534b88ee1813045c96a09b644605b504d9facc8b92c24cb0e0cc982b1a9eab862d6f2be19d13a3f56f69c0a51dc9b15a0fd15a4d8dd1e44a8b961c1ab5bcc595a0a6ac65c4b7b0e3b98618b30eb881edab57c5e8604c497130a594fd2654f16f505514d52f)
(k 9 15 0x1350872125695929a2ba504141264870a0a963d8c29c853ca09522a250509024456aa25050916a214acb2a17609914c9308494a20c7b1852f0b18a897229a21c498a694f28ec985a88eb0e58c29ab18ce17d2ca534a75455702e44fa625354f4bd6905348361cb18b54a4fd33433419a2c4a10b099353cab97e3389714f2965bc7f1872de29e25e52d875444249cabe2de4d52914b3f44d49cb2e418848fd2824e4ae9751824e41fd512648491d26c99212979410609152654d2723f46170454425e505515bca3826a4c9095442c64ca9aafb5617551ca082591d1325094114d51272132504848509412dea893926c2ba4e49916a505351393f59515f129058aea3054b2725a95108aa5e8485bd515056921c4a42d4b1ad22e442413a4c8baa12504830328fe3f44d92e1363f49a96a438315092822d45bc5bd632ec5048493910929e5049716a52a5e28e50421d6902989d11c3389f20cb11eccb0c10ae8c125452a9a15a4bca913925e8a90d0274b125c0f20f26546953428e232a6b2a8e92a11e05ca5ea88b125c2968e8f2b29fa1753040feafa7204ca324d4c10cbac617ab38d1abe14b57c2956769d390b1a9a21c59413a304b192aa6ace29a14ad3a967e8f615d1c4274a68389492324396711952cad05351d464565353042725293503c94d32a58c4e87d898b2a43aea2de21d67264fd55c0b7b4ea88fe21c4d4272af85bda75447f2641892de9a9310fe4c8b195f4e4fd058c58cad1fd5109914a7e8182b18254528996cd5761cb7a6a3ba5e6e85a4a107907f10e8c88c91e0baa3a5484755f0b489f61cbea9a8caae06551d29a3c8fe23d2f2b458453531011ea894aa6a320afa3a5954b29a0a15d4b18534a154418557cca94d474b28f2ab84987f050a3a47a5eb4832aa694214252c8f4a4fd334c3))
(br 125
(k 9 14 0xa95d4872b2ab82b2a89463054d0c48fe4d42cea88ac855d514d4a35340795949909957c2ce2caaf9323f815f32e4cac6ba85d59f5acab8baabe4cab29aa723041890a8946a7a6a0c4ad69a82ae9ab12665754c4991674e4fd30c2b24c4a493555c087544544b68fe6684c5651312da2953528c60a9a26a7e99223a18a16b27c5084fa9a2653556413ea79590baaa28e8a50ab8acaa28e83984e98953d093142722a2a79867e94616b0af93a2a25d5592c69a89c9fa618544c54745ac15d5d4aba9231658c13e3a8ab5753931509254d5058d4d26a28e564a69463d8989351315349f28215f1fc9a9151823341635341a74c4b1a9a157284a8a6aba92a0531024a89b334fd0aca7204aa623355105d51562d1926aa6834e27d8b2d6a693504a8a55349aa627e9466180c34555d3045a4988565152ce618464a33354d08a93553cfd32405715666a9a29a5d53926a0ab95f534b19362be5342a24a97a9a8ba95d29a544cd5640ab3354905d4b595f69549282aea121a50cd455490bc9fa3140ab0f6c197558c59cbaaae8ca9a5042ea57d5901cc3d8ab69cafaea58ca54d54f354d9)
(k 9 14 0x14ea8b2a534c9052d7132a1822754d3240a55c4b29955445d4b38d3a9655d4d46415f24ca11852953930c0c09926a414a97b12a6855d4d4642642acbe95f0bea5e3b9aa13209962c52b82a6a7219555c6d45f573062d952e661d895340c91dc43b0e12629c43b16a8a5e9a986b18ca94d0b298932aa885955d53428c97a6a578b198114654424c5c4c39ab322978c88992e2594a34d4a5051aca2324bc132caaca0d4b0e62d2f5c4caa2a64aa217503aaea59c99574654c0897b122ea3358d58d4d06490e3125749919732a0cb90e4c8d928d750ab93e1ab58d890c913e6244c8a35452f4d4c3189051932a882745089f12a28c32a28c7d2655104c94614d2a2ca92ac49861895343123b89a93265551294d553c1871915ac990b59732ce30ec493212a28c12ac5ad66c8c3ac6a694a09d1466c859cc48d189f1716246249515d10227c51828c95624655d49908104c92a5c4d90954e40fe4cb1252a9a0b7989544990c4a9a55cb7832ac5ade1910a762c995ad514bc2c6544be8ca8c398b535891572b6cc93209d12f2644ab2a534d95d53530d31))))))))
(vacT 99))
(vacT 143))))))))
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
(brp 99
(vacF 99)
(brp 95
(up
(br 179
(br 156
(k 9 16 0x9d057ca69fa34c9111a2243b9aa196314274ba9aa0b515a2f4ab91e699da17a2ae67dbf534a598a62caf851862aae57c2f2cda9634e28c5b95f29ac593a3160bd1fc52d9f2aed38c798b57cb904eb3e55c25cbd17515e62d4d0c796aaf9aa7282525a8ae9a212e2dcfb3540ab32c6a9fa5d4354c1ada7685e8395292da19663c1ca5eaaebe9fa0bd55c55863cc55b4ba9da5742bc5b8d31b20c4b7ecfa521b137ecf8e9b1ebe863dcf16e05b9cad8a5ec5a9a61ac61566345a83756b0cf9aa06f67cdd574f30354699d2a68b295d374c30af858da5574b69aa5cab20bd95f454e90abb4e17d2d55f17d0a333eaea5202dcbab16595412e42da2da569720d318a5ed4b2ae47afa3162f655ccfaba9497a11a2dc2745aabe0a0af655d5d4a430c13a2cd7b1463385dcbea3234caf92e1022e4b72f4d539428cbd85c8bd99116a94ab60d35eccfa8237221cc18d4977316afaca1aa2fa30cc515734cafaba0e518abe8c19aa2ea948be95f0d54a4c317d21c32c6a972b69da8483b4d314b2ba5641ba18672ad61ba3955d072b22694ed5343b43b4d315d29a6eafa4e8165544a6ad618a3f45e8c3574769ba364ab02ba7e9da594e52e5310fd1da04c9867e8b514a454769a20a50a5534af8873b431663d4d2be66c29a5e4ae88767cab95f69cc3394302688bd062981344af9da0688e6564bd1e68aac21652fa5e857c5e98672830c4caca2fa5e9fa2be1833f4af99618b594ae95f344ed2e4eb)
(br 160
(k 9 14 0x17d32ac4810ed3b26ba92f0bd9d217b594ba9da4756103b472ada34d750b68cb1095ec51aea364d5069aea624e905f4eb5d41b2548c596d694e55354b01d636561664cd14d0b69655ac3554d6945b9ca10b3b4728b69aa2dc2dc42d653a50919f065ada3cceb2ee29a1965346a9ca16a334cf8eb3b54f06a9da196758d9475754fc0b730c948b68b71561a56556125266a9a0669a611a759e61920cd6153f2121862dcd33a42da2dd4d3950d0a69613ad1d5a44bc3ccb59750cd62cab1091226a8978b717517b3169797a19a5c8d517516e1d6cd99316ebaade10e1865eb162ea2bc9f96b13f17b5acbd3556d39430c14a5d4ca99a394eb5340c328d8b061a9a7283ac6193253453cc994d6dc64cb594d62ce901aace95e3355918553c37466829a68952335653acf3434052b163254d3ac3acb49e68eaa20c31720b9212d39293b42124a4bd39433ed38bd06199f5b4bb9da3656b2c26586683258b544129394d3061a525ba621d68ea9a13a0a3156c5aa230c2125b4cd1862ee424d33b42525b4cd094af63645e82f57b1b2baa12729aa16a0d309d624b59aa2f667cdd2bc28c48a620b53446aa3a06e95ebd86ea321ba34464aa2758c58af2d20d54a4b4ada2b23acba8d15442d44785ecdf97567cc59266985dcd12dccd3cd5d)
(br 166
(k 9 18 0x1ef70c34cd298967cd50dd29cf310d1aa11a2f45881858b15d434dd0cf98d4549f8464aca2a33e9f8de6a9e63940c89aa7e9ba5a41a2395690dd2f23a4b48c49ca7ea1a0fd2bebc9590d53a4688e5454a553c52cab8ed2d22d252ce50728fd074ad218923dbf67c5a58f4346fc32a644c49ca5b85d4274ddafa728cb0ed1a93f5c1245a9624c291e32ce56fd9f4a4195274ed0e79696fce50e51b25b8b486547290e6fcfd4bd8b58c5d46a8dd0c4b3e28c23d6317518b15a294e55a50d53c2a274ab2618408c918d5644582acd919215f3a46c9aa7d8a71a206aad66558d2ba056b1663c2dcc53941fa619dab1876ada9481564a9aa58c6ea3266862407db1251868a5e648f362c9d15d1621a22a23989d2f56101a263cfd58cba9860a330c28c0fe6fca330c53cf362c9d0cd0334acb4e51995324588f3585190338af12e6882d27e88d344870d39ca05458f1fd8b1b11b1545cf151296d39460a95b4ae8b4b2a31263d6332cc309f97939457d5d3b42ea544ae9ba27e574305690ac8a562d51344f3434eb0316a894e27e55c33eac8645791e55d3542f29f98d0d2ab24642f2519951e55d05ac51b86654594cab1a3f58b544d13cc6c8a89910a3574192c4b2a1927d8b48a896932418632563064b122f55165454579064bde6cc54460b4eaeac21a2574bc9691791a25e85a4ba99532c2b4a330d0d3ad1d0d919236a1b2baad61b23a464b2a312364764e08528d9192d2a9e3b563028cc36c54b0186729b2ec875ab2ae8574a59632ea3f4dd1b20e1aca30ccaad629eb199f296749561b130c6c4ed0479d60e933434c6e9faa78ed58c1a6ac9795757d02fa628cd62d5d16b3a418a55cb19fa3043f55d3b45741796c4c6963296dc85d44aaae16eb1b2261834cc318a6243f5913b4e54a531)
(br 159
(k 8 12 0x528b921214a2e484b4aa78a785ea12b28614e91b333679ab21f20e942410ec9a9eb28264d5624424574f3074a1a1b32f2d39aaab832a6c98a1e669ac2aca2a07c9cab6866cfd5c4ac815e2e4a332a2dcc90dd5655d4640c15ac5a96916e5e4f305a8684795e4fd18a688695591773127e9aa7982e4558d5694fd5e4b5832c51b860fd182648d5172d2b1276aba0d93e42dea78d98d3a9e19b5ac655891bcd51b31931896cd4f344f303cd7932acd8574ca9e6d398b3ad514740ed5d4ae96d2b25c82cc5b8872d4748e501467eababb8bbada7699a0b098a5b4ed42529)
(k 9 15 0xaf8c91b2c58ab9592ea5a51d17919a3440ac9aa798e562c2ea326b698b1fa6a94a0f92b2c58c998f32a6a99a1d217a728c998f3166a972a78c886d05e9aa624e5424564ca85c96115a33897068ade438132c5a9e7985e8d11327c868821253c5710ec593a2be5c9927582ad8b16f314195146c59566e853cab18b0c8af24c9aa1466543f4ab8a353c59487344f30644d16542f5090c93ec0f317a688c365469c62cc30872f5090648d966c365935e56f0bd0439866683148d344594c9584eb47551064d6f594374b48d94743ccababa3065c43b4758cd062ac674afa17525e55d712743b4be8528990b4ae25eaea2faae9727e87e91d11d11d16b32a16b3a4cab125acf318d1465ed2f594ae8fd62cdd2ac1f27291d2e41bab295d0ca9b255c5e4eb4747eadea8a621a72ae648bd0c90fd18a1a7624a305c5753f4b93b417d1852eac4986d38bd02ea7e85198ac4b4e17569d5f3b55d4743ac1463950d30c558a79793e418953c849ca6a823a618bd19275ac214a10d1725d4c33ac19275aca6248e9fa1d62ca6254f1752ca6186a9711752f5093a55105c9da16f063cc336aba972a79793f41726987e817aa798674aeabe83b48eaae3a4374698e50ab0b91a6315713b4fd625310c30ae97558c5a46a818a618d5574b2aae849ca02e58f3f4cb030cc4afaab8d50d5172b0a120c8b0a574fd4c4ed4a54b)))))
(br 171
(br 106
(br 102
(k 8 12 0xa69190ba8a4ada9494d3b423a524af929275090ac96d1cc5257729e23a57c1d4afa92534933ec2324a54b15f2ee09d5dcb6a52a48b6959252a6986175106a894d23229213f5dcb1a52768544a484e9ca2924a4ed18d090bb94f28cb18bd8bbae64d9f63381ca8491d2d63ed5116a30c84ab2594ae92952c564544565951d416aac9512ba798b9965067d6b2eeb6aba94a7e27e5ac544b68d32da4d9511a631b2a2ba17b2c6b59f62ee5b4ae9caaf8f30ba9da16d3b472aba94a920a89d26185cd633b42b26188ca9e58cfb53457058c3996d30d4d1092ba9f82ee58d153a4ae8b695d21258ce5524b7)
(k 9 16 0xb7aa2565150564ba93a31a5d4c14d4a484e85d4611dd513cc32230535037535644caaa24c85e44b9913f48a87e8a11e431a645351fa2f28a9222f22ea2ea5e4c4b1a50982a68ae85acbbb522942744b97a9a86987eaea051aea6c8e55ad4d0364732dc1296ed39292bb975129624caa925d4a697d2eecf826ad992e29a4d4775cd63032a4e8b524cfd0af93a1a75242ea4eaba948fd07929a0cca92be8f9274b1a727689c85257d13925eca89797512e5e89c8cf97503ba72c8b36a695f70c4d45342744767c978a68910912f5915ace55b45ac4d4f90364ba9324a45ea6a2a28a8a889c9a62d66ca9a74ab26189c93525254422a435510c917d3cc5ea6aa788695d1152da26a3cd5d6942962dc9fa2abc84fd153255915105d47ea52bb8b74fc2be4a45e9ca2fa594ca8d93f42be5f5653b53905acbd2dac987697d2be5b5991511da3f4948b76253558cb904e94909d26c2da9c94958c5445b4ae8b6b229c8a5a92af80b3594be95f644baaa215d654b2867c8f0b95ad7d4e4bd0a5aca575293946e829ebe8b70992bea8a2a2be2f2b2a7219d31aaf959524e9067d5d2645e4b1abe36658c5d426d7b2645b55f5242dad49754a4ed4241752965f58914b32a57d6126a0992be84834cb6b3eaea92768584a69796cca79771610d117953d512929785ad4f15117d574990a33443325c96aac8285890d32f2ac85184e8c11a637a9a175624132508b55653567cf31353ed1d))
(br 148
(k 9 15 0x18a2eeae9794c4524cd024d7729a524cd3442ea574b197a0afa1217557d792f50d0b909f9752c6bc95d2f4fd0c515d0bc9955349a9867e9922e61894fcbd8b497a869a22ee5b4b996a7987e97a52c6494918615d22c68832aba99628cc3534cd3ac3045e8c696a19a2ca6482fab1a722c632458cd34d4c33f416a9f94b43417a6697913217532a34c6299a2c65d4fd30d4d3a42d4458b919a0b1b225e48b16a9885897715f2f61b32eeafb3a315654242c65cd79322574b28ae88496f5954b1732be28cca86546c5b32dd9137eb999f58c5ac5ad912f234a645734c54d0cc9955d4624cf815abaaeecaac61950b74c4b1aea1d228cb1b3eb9821ccb11e28c11614a5baea2e6a6a62c8a6a17d3a42eedd815a65aeecfaba2f25f458d9f5342fa568e90ad0a5634bea6abaa9261831a5f4ad175274c313119a2fa334c894b2f261aca7c9ca1491492d59f13529aba82b45ab2a698624c0a6a4e4be96d0c89ca1752b4748ba9961a95d4e54d42d45d431a6259f2b4e552433e6457d29a5b53930d630604c8a6a7e8c105b539292528b69492be5a9350a58b1a6a5c85dcb56557532c32a9c9a21fa32a62861aea2ba5d4a6af22ea13a2945198609b26a6590ea4862461a9a0a913abaa6ac89ca758be8bd99f57433eb6a722da9fa121955b4a58302648d367cc8a6a0c53f4294629823125cc644c33954d4c45b40d2b4667cd9aea5cd6d5dc5f54b0be95d5ecaf866d755b5490cd93e1462da3f59530d4d334ed)
(br 134
(k 8 11 0xa593f076a9632a658c51a67686985a5770d16259f3cc16968cb599b3cd594fd1d014ab5ab214f5ac68979474f30d994f2dab2866d6b30aac97aa883ccd11633747285394f062b3e2a2ac9a22d23643657929e322162b9979344bd0bc9ca314394a93b4eb1791a214e2a2689e68ea9a1811513f4dd05a93a0a89522d48737433ec08548608a937465aea768d9474326a785d56d3b46483254f3a46c9723022a2294624a79fa152565813cc588bd05eb2a0ad312ba9da658d93ad35)
(br 176
(k 8 15 0x23a33415130297a3a688132b999b4d44d4bd1921592be669353e4d90b2a7206691aac8b113904cafa544af8c55f53934432a9c9fa5e85c8cd3cc2f44c82f4569726589d1492a26686285e899544d13e5150c317a14f2e41325c8cd96a13a5eb2a658604ad17a5743ecfd3253504c8bd192cd8d98ca96966cc9a92192575351a71692fa33468b36a5a3a758b287e8bd19211e2f46545dd4f3f4c30fd16a1927d85e8648ca97a7e8be95aa79729a90919a1723340d3972be91a0b51629a9fa2b457ccd30c14f2e48d0314afb2aa494f027d4f654be8c3544cd3e5153a45d4bd819acd9756556d2be0bbac64257d0bb9d6b2866ccb5b5390605770cc9932d47e8c153c459960b196a274cb1a66181162ea4eb2acd963326182649d69a818966d494bcba85a8654cb5d464a6a14669c5c87e8b966d4b474ed)
(br 92
(k 9 13 0x324bc8ca99b5b48e85d4fd05e9ca475514c45b41d6365155654b67cbb8ed18619530ccfae61da29c5c4c364430c79a9e0ad5d4cd94f0b75b422c618e90e518276996438ca95f0c89933127699614f3cc619a63649d053d511da574459d60fd544e932535053d714c432416b544f9394684655392ea76ada14f3e42e666832d755b5592728a83245e9594645c4aca62030d91394ed2b29caba14e2d4544d105e4b6a7e52d5d3b46ca3a0bd3947589916d1e65a81816249d15c302ba8c09ca19119cc121ced0644a70a729e4e9e63a4d30ae9511167583125c54f544ac9d264832a2dc9d2f4d94d5a70989f20b1594649fa2da0644e557d6d2ba9c9da0ae9867284c81e44e84c88b214eb32434cf33f42da478a314f2c60c1116d389d2c6b6996324ed4d40a72754f2f23440cd4fca5aba4d4ed1b28eb321930d1644a796d23aa88aca961fa2be2c67e96d32276809718cbd0b10952f4fd3ac152bc83f5792e6b19da688d30af96208730c3f4b6b2a0c369cb9abe768438978b142458ccf9161512e65b4af90e6197a72a722da2b42e64396d6545b55f16d0ca21cbd0b519130c132c89d601167e8e516a43b9a326b1a9e7499611617a618a79e63a4d34d57d)
(k 9 17 0x2ea6cd35374689e63b42648c8dfa7232a7c8a309aaee35e238873129aad627253456ccf8ba9895cd3558c2e6d386589aabec894b39a314caa722f2a68534a3196a4b3eb69ca32215ab985accda92b69da564c31592325247699a0a7b2666c67ccd9863354d1ca0bc8993e461aa252cae83f4518cb336618f3535150534af9862f4e51950ad1966545182b932619ba9a8ed3ac22a7589c9ca15116b14a9c9ca3a4bd0658589caa48afaba76a1207999a2e6689d634c2be5b4c4a9276a3a06289f10e2655164ccf85e5511515251d26a0d119acd9860af96a33433465a12a4832d090ca963344eb4e43ad4d3b465430cb1a6a1868a8ed0ed16a2f50910934c454cd3a43342d4a795f162758574cd0c9862b3e21d39424bd0872ea5ecaf85b42944688767c57cbdb2275a727685e8534a4b36d38d38870b1a72574bd1a93426fcbca9acf95f30ce523c564ca84d85c4c332ad1b8e0ca9a2bc832a5e8c922d9319166c2cac096d2b213a5e59568ceb0324d19d6bca3a11d21c1fa5e8c93ac0baae6758dd474b298606e9fab8839575624595931af23a3b45c4fd5ad4f4c46e40e53b461adad387e91d5c41a321213a659d617d5e4e94545b51d5654b02daba9513746ca3a0c32a2574dd1a63b41da30da50ed1865748739531064c459ba14a7290e324262ba9592a2b9864ada758618a89e606cb5e5b4d1aea544728e219537432c749ca438a8992a782d468d4f3a41511824699568cc99d606191a654599da698cf861a6210e0c321d913ac17a2c5a753ce523c1fa6e80872b4f93742f4e509b3b5310ed2b236464a3a2e219553c64aa25f4374af9f20bd0f921d952be7286486488722c2ea659423e4ed30c3b4564a70a701fac48f915da72eea7b26061b22cab360f31facaae63362ea5dd8108b5c40d9654cc9811d47cab21912be6194f545a33ac9d4d56f))))))
(br 187
(br 164
(k 9 16 0xc30e96546acbdabe9c82dd3f03b50957d3962c13f2f6192578cd374f30dd109454e90cd0c319a5eca30b59462a43cc658a33347f3b40669da3a5b92d29f857af6c583b428cdd4e4b4afa5581b2618eb58c3ad1d0669f21967582be7d995334604c33a42da5a89fa9e574f345410e6584399a30a5d43259510919a518698cd27e5ab625ec19ab18628cd4fceb3b5611750cd23ab18b1a721d221272a7e16b4e4619630a518658c3262dcbea129cb6e1a728c15d5ecb6a12b5b3e1832be728f32bc14611569ca553c28c5ba124753f1dc216ae9390c198b5b4424ba95d42d3f085aba4e447484a7e2ba4e49f922d883b4cd0b595f3947486696b051aca529da84af60ab2ec6884248d1562122943b4ae99ad386893f2829f95f1da574cd62cbe8da2721592bad3860d6d6d4216dcb169f94627e4e427e345e169c4fc5b8e519acc97d1a648b1a15f45457c2f6a0aba8491d3646704e4a53b42ea5754f085b262dd0923ac1816eb196d30c1dac98b196e574bea121093b51d6542727287295d2dc6ad2f57c0c9b1234cafaba8e9e64b9aa0cd3b43540b763466aea5ace516116b0d332d753b563016a658a32d6619ca3ac28c7595f2fa4c40d56bcbeaf6314b695f334ed57529)
(br 160
(k 8 13 0xd50ed1a5355750d33a54f16e1d63a5590eb17b3a45acc99dab08698d902dd091a6748668584d32da5a9e686832d6d21a72ad22ca5b42ac76aea3223e58928ce511912e5a8d95d4d506e8d31aaba85d56d334f31d21aa2dc7485a8674baada34ccd3cd591691d21e6758699dab0a7e0d51864a56d3322f61aab697526ab083ac354dd4d5594e40ed07597a3b56d5bc21c5d4bd16d3b56b06694634c5c85c96a1835bceb1b2b09960698b74242facf986728b689b1a676a7216b5ec9a82dd090a30ba96eb599a728dd05189b156d389fb060d3335293b4d502853f2d66a8be9ba2e42d64ea621da16a624d118904fc912645a9a66aa3a05bcdd5b53f1a2758949692b25d41aa949592d2b6894969172344d30ba9da438699752dccd3cd5d)
(k 9 18 0x15e17b3146996d0be9e6ae9ba0ba96330ce91633ad3502d5a513aaf80b757cd53a5094543a4688e5057c5732c689da26a1a276b4e1862beb68b5ab21965ad0915916b17b19d0969cd502f4b1a6a7483546997542412e6584b946619da0ae1865b8ae8b28bdabad4a1272a52032d6330c849d205a996b19093b42da619f2b0ab6057c18a75b56baab28a86c8c19aa2f4604c685e9d60dd30c6a9fa18664c7c8bd365b70518d198332cc9aea302b08d39752fa64cfd5bc3f4508d39a35f418317a5c9fa1da2f57564d5d4d45943947997d0f32e2654fd5a41a6798728ed1e67eaba98a9e0b50b69d6ba8668eb4341da6683b4cd196759fa2122da75a72b086e8e50cd06696e6a82d65844290e32c518c596119cfd3342d651a12d29da06656d2c2d29da344f306accb58419614666b4a0ce1422d4b49965e8519927e834a76ada314334fd3cceb4a48a81791a9624fd1a95ada53b416a1a234c99734196344c497216a34579694b49e68e87286e8bd0cb04fb4ad49da7582f4e51da84a72ae834a2d4669e63755d032c5b96a748b69e6868658d505b96a312689e68e85d49c9b218d694699893a43124c8b53cd155653f)))
(br 211
(k 9 15 0x19aac93513f2922d62debaaa28e85754d13f2deac9f611d26c47411a574b791d1627e972a797b10d16f0c52e6a8a3a689e62b23e45e87f06e21d51272b593f0c5986a587c8c31355aca68798f95c4ae852959312a895d3cc7cafa2a23cd0d0c596b54404894a4eaa2574f32ad4f0bd1e631a1fa3cd512ba4394b0fd30c151474f30a515126a648b13f54f5bcdd02de84a824fd6116b27ea6830c8499609d16a3045c87e8c1335310c14756b065a3a4253f5740b93f46282e4989fac597b57432c668628b9312172324fd4756105bccb186d583358b0cd26c619462e56d52c2c2a58a6a7e1e6584a6aba1e6584978cd02b93621c409965a85bcb6a9614932ca6a7e29a3cd5d634172325612625349a9faa79da0fd5bc3b429608e9f96f2f427e689da378a6812913dcf0fec5a96252b797330ca30c598353cbd8ae96122aa59730669da2b8ce2ba2da3b54d1610b695d534ba96160d4b16153c53c9a9510b522a4d426595186b08a083f4bd14a3b461b2a0de51aeab799632a32a6e84e868aa2a0858846a2a31664c3756f0d15055153cf33ac0b533462d1d1cc4fc2baa485756b4fd1d3449888a91d36414d0874d56b5445444e466a9a4fc0a519a61aa22d50d01fd5f2de61a2aac85ad4109cabe5bd15424e90b5a824fca68a697502ea3fa9a9c95d2825256b03fa725255f2de6181aac697b5ac316b5a7e062cbab2ab596f35416d62c43ad6a0aa21aaaf81866aad657d4942453430d5d14d1f22e551030d512825cab60c357430d515bd31394b7)
(k 9 13 0xe52c63381b2ac82d27da9a22a575493348e825e624e51b2a883a420c4d9ca6aa92848ce0f35242da2ba3f4b6b16619094e418d35ac58e930d4d25d5f0549860bd424618a33948e81fac59864743166cab29a89a865430d914d44d5893942d69a9d29887984250d3a45444255d395415bc3a44d45e46197d109186ca9d22ca344619caa883625a4e530d4d0e521a1aaa48344f31095cd734e4ba96930ce95648e822a4d551292534e902e5915f44e57329a306a49cab1abe2c230c8b152316729630c54744741d44c9869a87295923aa0825eb28978fd654e50fd3a5315456f1610a6979564b98acade4d8504e905d5153a55929a4758b0564d94547e91d29ab1a7e0cb3741da2b830ceb17d252584ed32d4d03068eac20b09293f48d58ced05d57d584b18bd18675a9611d1b20cb1e6ca9ba9a87688e98b1861da3accb63d4b06e8a8a3a3acf35056f01ba5e8759da5182b27c8ed5bcb19963786589b0a30769462b9d6c78b74fc64cb784c826ac796f3b4cb58462c658c596330cc98b19daa687684c4ed18c2de5d4a30ed64c990ed1b25e8c590d0ed5854d3f40b934c6eaea3158b31e5bc468594fd2de5c82958b31e5d4c99ba345510474468b162cc998f34c2a2868fd345693cd4f29db7))))))
(vacT 95)))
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
(brp 97
(brp 166
(vacF 166)
(brp 112
(up
(br 162
(br 135
(k 9 17 0x16f0fe2a2454a316f0fe28c9f05e4b89733024db5e3226641f62e4bb6bc5f0585ab0bb3066ac9d2d217260cd5ac6605af5dc3f41e4549690a31fad58568fd5446d06eb562e4990eb30a3744a8b90a31ba10c4cb06146264bb3ec2c2544ad142d58b92d2374491be1ba7e8d6b390e011675b56dbade30626c5db5e1761361ed6f07f5dd7f04e8890eb14c7f03d8892745690d32c4db2e5b8b084c85693acc84549914613a2ec51adea883583f8c18d65684488117732e3f946578b199713a604df0fb17215e274ad03c9ba2b4a30c59832ce6e8990d13025a4ad5448707f2d219a4485d9365ba6e04e8f6b78b4812a388f20892a21e561274a304ea2a081284dd3f46b31c15a2346695e52415e669123142641e45d1671f65a56118a1633f42d6d084cae21325ad592750d0b093a3f43424e93216959c2c95e0991e4c563cdd0ad0ba05d6c4ce8b59292b49d05695e58ccd09a971374668f2988594dd09d15ed88d69352cace84c8ab96362c579fa0991fa2bd6343404e946c58c5674578868bcb3a4c8604990218fe03c946cb8bec58af3f58f454a7)
(br 155
(k 8 11 0x15a0e7aee448b315a20444b5a0eaccad2668b39591ba4e85d8d158c25428c688c7176868b30615ad2b40fec2971275ad08d13ace98a0c52dc569da75865c689460fe584bb0990bb0f24695e1672a25198e6ea120a318e2ec54a1a051ccd2bc2ec3f96ebb912068a1a3b47f0345770af5fdb32f6a39661760a317c4385c4b2aa259c7f176579ba8d8774de8c513a43571086ad2544c0b5a2f26046b4b1aa231e18a254b1b42b49656745944342a26e86ca1adaae25e4c08275793025959d2642d2578225511be2dc4f85c4892bccd0c095e58d0d3a515)
(br 165
(k 8 16 0x7f17f0ad17c299970eb60418a3747932caf0849d64c4df1093bc4740951cca31528481948d15a578282688953745651527484aca5b4579812625a41468e8af15a2624ca8e19d264c0aae22a5a44c4ad0b8a2a4c4990b49ba18a8a94624b7e07e9664c4a913a1fa1fac58518c293a4c84695e8a8ea08d2a45782549d1151ba8494606eab2848434733649908a93a7e9422c62b45784e9466694e2ee3344585cc6f8ef15ea39770469461f64c4c591d2745784e8af334a71243ac27457a3a5dc13acb9774340af65cbbad22cd1b6042624e814ed093a5246f8cb9472ee578ea13a15e8a91613a1465a509284cb21c0e93345fc519776645a5ab1771472cd1b604c7)
(br 125
(k 8 14 0x1b354450a8e1322b4424a119a22429e508cd1128680fd284eb166408c883f43c9ba3586eade4c9761d4a09593221e46691a19a44ace15a23e6698129e2840cd6ad732b2544a78a7b02cb8758b3044a3628c2b4234dd1667eb7a15a2d4374fd1ad6721caf05099a03f89f51cab9d65a4ad3bc2bc6685c82356f2bca896627411a5787913a6e82547915e2742750d04087913a254dd424a303a9512ce225691ba4c4ad05796613a32e5acb395e6e931264a70b09672ae4e85790d04d8be2bc3da36668cb9730a3172b3857951212b7866912b48a8855ccd46c86a6208113a1c44487917b2ce55cb7aca8e9d60951e41fca92ccb7)
(k 9 14 0x3ac6e8b32ce3680a3234c29ba4c56706eb7a4c5472bc4346e850877a8e59c1763b8b331c6d6bc2bc22c4489915ea389884e88907731cdd28c0da5a972558146a88a107eac65bb6e0c72843f48696ebb83f45991d31c63c3158337d670dd11a1522b45a8a31b41a12cace8ad6ac5199f31431ed596b306306db99f475470bb23a1fc434568fd2a262d6f08b2360c51fa434772bc166628fd23a5b85c4c79830ad1ba3595e2f663d6f29d6710d1fa374374374fd0fd434af03a45f166578ef0448be6f8da33a5b46e90d314322bd8f4afe2f663d6730611b255814754770c14214237567112578ef06ead63f46d19a2d48e8af59cbb90e19a2eca70890891b47e86f8ba31421a3f466af619abb99159453856822453b3ad08fd0cb2ca6056b0b39af1bc6bca3112c1a3aa385190d1ba3f45a8255512c629ccd31cab5a432e51c8b1634c4264628bb93a5b82a58b12a284b38990bbb162649d31c166bb84e9ba1522ed310fd0d6a825642dc68acace82dd710cd6b45dc628d1595b12c2b495e062c66b5657ace13231457857aee5983345a8469fa5786f98a19ac5ad206ad692bc19abbac624832e578cd3a44c8f2b295773c334768669d26c5852e25a5ad59d3104c8f20991fa4e8bb29c564b88990fd2743c98e28e2846c56707713a21cab2bcdd47c51cb395716e2e42f2b396b02b4af2cd475a41463c9ba8e85dcb698a31e6cd1d0cfafe2fec2828e59c6b2b45b8c75a4b304c93a2ec11a28443aee11a2b44ca8e10e275672bc59cc7375090ab93208722ce90628954244e946ce8674ac93a4746e9323342e24c8cd3162f2b189d3f4a70cb0995642642643b8ea2843a4cd5dc2b26049905c5815a4fd51caf1591792e2644c095955c2742d2c0a3e36660cc78be2d223a2bc4c8becba8e6f8316ab93a1815643a8cd2bcc745573)))))
(br 154
(br 138
(k 8 15 0xb8aae04e8c514eb8946a581025089b98a4e81849d18e2d6519baa885bd5129e5cccb5e45cca5ab260414b5c4a894e0c59375446b3159d0cc8a79571846d4c299d1e57119956413ac58519595bc1e44e84e9469b8b896b1656a4ac98ea89ba3025e4a5813abc98157ca5aa28e830eb1a9e2f25c54b065ca718ea5ab28693214716d52d1d14b2e255c18e1e4cb8a752ca79575b4306c58b1b3a52c5bc604b1b3a9baa24e84487904495e1e4cc89559451cb194b09d55c50ae2352018e87ad64cb16b88c3b0aa89ba888bc88b05c537156284af1870da8550c24486d46d2655131cdd16a74853d9915f604142af863aae1875ecc096f51c3165382849d31d4b5c404c93a538c752d7902acaf1464c8751722965bc43ca594e15f1acb9191008579195ad2849d544fd)
(k 9 17 0x4442b57702dcfb55c18e88a964dc4dc5ca1e7590702c64c92a8685b93a23a14f2750d4c42742deafa3a759b22923740bc8a75dd0d504c0ac62ca1d62be2eecc98e13ab7ae2ab8b19850a716531cdd013a35b065bcc73ad4b3f415ea589baae12a3b45a8ad5dc2dc2756f09d15714656a6e132639d609d504a3a0e848638639fa2c226e2dd9d0c28c2b2ec59630c195f2749bb0226e10e2de57d37275ad2b4584848ad3b410ea58c708718e1612748957d1d06149d2b4638af9727e9d62de0fd31d6b07695218e11265d8b2b24e81467699138665d8f2d64e821c409467eb161da1467eb025656f43c2de548ed0de98f1810c519162d8f6b56f0c55649d4dc10e3683acad062d8327c2e4871b4565852740996a51d0fd132675813165643f58511263abe83805193a56a1eb783228e99d26419d63cd696b274ad1d2c5a620af2ac644c289931c2bcab80995c4b795927d0f4dc1f68f8b78bb16315f62d871632e29ba1e438b79610989322d6568fd62c62cb7a3e444a70b590e1832be21e5bd6b64430eb795f5858b19d5650707e899184b08644379713f57f05acb8a265646b2625180f21ec6b5c51131c9d37551))
(br 178
(k 9 16 0xc39732960cd52d810759075bcab821ceb52d0916f10d26474865d0d1d2b48868cd53c87821d9714e0a7434991d231d4b564053b2e55c63863a1ab4829d8719d15a5e5691d6668c28a70439775a50d4242e44d8a70a718e598eb3f54b4a411d1bac588e8dd46c364548cd435690b7865caf43569018773c2e4cb1e56f5cc19661d6f5a51551d3107d11d36416f2cd1b0a91b229d4b3f423631cfd030e5591610e2dd1b1f463a3ab4a9207b0568b72250d5dc758b19ba0ad0fa254d883e99a868b55a40e263809b31d070b512a59ade52d610c72ce3340dab086c46d26475028c752ce638cd254dd0132578c71b4669ba15231c4a96686a1236409941d0f0b196941d2905a88b5a4a59632ac36eb18b194f2bc15e29cb18c75a4b303b8ea0538ea5783a932b19ba8685b8c70b718e598639ba8d9faa083ac83a824c45047496101e4a725511028cce8da4ca126e8989ea15a14b2e4eb05398e6e8b306518e15a2dc63a36a09fa0ad33416e2ae2dd610991122fe4a98e75812a63b523650757c07737a0a361cc8ac2409d64c4fb021d6107d31ccb9d6a585681523eb322222b549194628955a51d0549ea29c46c8d26e0a726e519ba099222638356ce8fd62cdd1fa2345c989332c299157c26428cfd52c2d663a1e01ac9962c598579d26e8254e914666a6ee787e84c8fd57c39a74a6ec084682acaf374cb45551)
(br 194
(k 9 15 0x544c09092746048496a3d458463858547296de8c78da1470c0a3e2cc53a96b08ab9690a5ac246d81524cd053ac284a3a282282c780a759d412b2b49813340a710ea589d4a42bc538b794b2cc2b445ad2a0a1286851d690549662362744d8b33025aa92544fd0c0ae62f62be12a55ad2a781974349929c14f2f24c996438c752c57c6a4b495f3745a4af9fa58c3125a45d13233a3f4b4b8a1816747486e9321427ebba187264c484ca6e1472bc9b8df46c8d5c411a11a44ad218e8782cc5099a11a6ea6e8882855f2961561d2264af98e6e96d56461cc793708d57c16e2d2c38da3344e98eb7937189362674375111d2c591214b30eb7861d6f0a718ea5ae229e62d5f69c53cc18c498f1376056f2da1834dca5870d372965a56f5c4a315f0af8638a752c9d6240c73355f3a5596b55123a2c65b4b78c4886a9e1875bc61d0d51d6911321a5ad7305382498ee182645194e07b1322498ed682745194e14e438af65d4b4c515)
(k 9 14 0x10d5a45e4b4a962d216962d6b0c712a2a4302b784a9f558caf93a1371372d652cafb164e82ed632be5ac5a4b5b166eb32c48638538c752cb495f063abec08315690a752cafb1636a0a718a2e8e28f24e82cc50850b022e8e9335375c4296b795f1690b5ad21b4956d4c085ac2ad632be5bd910a34dc30eb595f5bcb196b30e356af8b796b28db562cdd0409427e85389b18a13631453b1622452c32261d895bc29d712bed5861cb5b16605110346c08d8b169b94b5bcb59464eb5aa884545aa8e0afaae52cc0846cb7b8a2f25bd6b18e51d692d549013e3698e2ac44abe3741022acd931432c4c8628955a45a46ac30263afe5a5c30b4a362ac8b57c21c102b794e31d4b455510cb8c715a5a8a718a167356b785aa52a38c4a9e0d1314b48548bfabe4e84e95232246b1216952cbca221ab11aaf94b265155442be6c96915729660407b1464595616e26d1b18eb496a14b364c09513d5496942aeb9851ad254429c6f8af52c2deb48b996951c31d4b2d56147452c1d64e87586d4a4a8a1228e58c20e4ea3a6c8525290a95040b4ac683a827e9311490c3a9259d690b4a8e838525694c51d2d437420e3742d4a898e7ea821fa949ea0b790d61d690a308714e65a961696b45a42d6879696b40c728d4b5c452cb49ad051a96b8b622e82968796910f2e5ad0c713ab89fa18e30615255ad20bc93a3158f1ad5ac31d7143c31631d710c760d4b445510b7ae61ad332658c752d594556d))))))
(vacT 112)))
(vacT 97))
(vacT 100))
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
(up
(br 114
(k 8 13 0x1392bd5d234504b92522da0a53c4949575342ac23458a6a1e20c13c5352ca056843b469ab1a94aae0ab2b29a85bd5955cb2814a4d56f55d954bcb5028458ada4a49aaae29aac91a594589290ac94d3c494afe11ab795eae858cb715d16d08f1635b48d0ab0c7ad240a7a1423655d5bc5b4ae82d25491a2c65296678a0e2c65a458cf1047ada4f458c479662c66eade97a826785d84d44dade2fcb50a585595e2e4b53142acd93e425e55d6f272534534ab00a090a3c96e838b48e74e55d2e420e4e56d0a3847a9658c8385b8cf91eab8b95b4b529a08f5bc33e55d990b391ec5a723424d4b785bd9b23c2ac569b12fed6a0e11a1e473a9aae98a11a624978ae8ae8a596ac596318b2c69795723c16959d5d0b52820af2355d41c5a4b182cd6f5052f059d5d22d4d2ac0cda7656aba15a2ba459415352933ce1)
(br 154
(k 9 17 0x282b7aba0504b32fe7899e3843855d52c5d4b695d177384132708cf0bbaea6c96e0468468cf21d290ae88d21cf139c6c982ab85f54b0a0ac655cf114118d2daab86785e4b313663a967384f4a51366c82dc9d3852f021cb33c4558468f91c2c683854b14158d7d0e14f4e915729609b27cbf8ab1a42129491a3240b531c10eaba52608bb82d4aeaae2bd29324e70638324872d460aea18e3247daa215b5f455cc7424e9033c7cac625ea59562ae0ce9795452f2ad6f1771572c65e52f026453a5eb197762c0b897555d09324aeade639b229a4a44c8b11922ae5a8b7833d6f19254aa22c657425eb193a2a255cbc95d5bcd9384ad02ee534e73c5570698e15f436434cf309d3858d14d0799e2738c91c2b6897ac6a5829a738c93c5570baaae1854bd632dea894ec3839cc116f3640e12658d58c0ad2fab1a5e5bd515e418d524e905c5875fc2b25b58d4bc8382e27395ebaa960f139c3c49b1c2ab96a1b252c18b5b57f2ae6986999202c6c4aa246846afa05f50752cab91ab69e267a1217f2ae6986996f1e26487899e06094d23451afe39caf05f55b2ae698ab8ab9e6739360f329abf86c49d5dcb785a8c955ce1574c5060ac628c18228cab1e2bf8bf84f8bf5bc2deba8f158c192b78fb544e915d0c581e2bd95eaea96bf9e618e0a332470863b2a538365a50b2b16a88b5282b1867833c63aea3c5411630c15b42de4caa2c3a969785a95d06495a3049d15d02a5872647d854499294c906095d2d47d9ce384c712f043982182598cf3ccf155cdd)
(k 9 14 0xb499551c5955d1632ba2c6cb96d0b9365410be96f033d7d067b129491aa38b78c499d51cb1a82b48b882656f504282655b14a55d38416e6384797f34c2fabf96f08714724cc7384e90e10614e131c608cf5641c21a76742e269c8d634be99ea0ac697814ac59c239c0c71cc788af545672760c91ce7893b55c13a708e709d0b1922739755f42a2d297d3122ce0ee26d2f0309364f9ce63827d7f2ce594b8b161e2529b23245445fd8d1493124889b2344844d94a789ce18e0d918e1cebeb0a2faa4a720c7146c597d544e129d8714b14b0e119e6356708130a385515f433c152678c28a939ca50d90af52cc93c413ebf8d91920a53c4ab9ce2727094e0ab18ea889d0b3afa9c9752657904f8ad957234589a61e20691b2564f15fce70518fa15927246ace046ace788c739caf1ad1621ad11e4693a39c23c1363cc58b3e3c87999b2757d059ce7694be98e70aba628649591c2062ab26781765198a70a7217f1b20852bd670c9604ab1950d3192ba82bce13149d3cc324748548bb18b33d2f1591391e64bd49053864aba33d670c94bd510a30b18b54bccf1822ba79afa1f20a5364518a899731667a5eb7956272132ab861cab9325052f0519574e42a2524990549325a854a829799e1091825744bc7f5445bc2a25056f4bca9324c75945fc504738e13a46081755ecb6a82b1833d6f2eaa8a5e165574a09e69e8628ca8589391b2ae9e60548c5484af32418a295390c09392b25395d3cd7d0c3a72574574f30ad15228cae99e25e0f319253b0e2fe28cb398157433c609f6c5956132574528549675040c4932c39412a4ae87d8c3aba1464bcaf028ca9264a5544c900ee978e7854936c489f25e5495d545872647d8b6a827380a57558925e2149961caeaa212f264aea727098e0c565411a62aba504528ae8c533cf1534dd))))
(vacT 152)))))
(vacT 123))
(vacT 145))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, false)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, true), (106, false)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.1
theorem cube7 : ClosedP 1 [(145, true), (123, true), (102, false), (122, false), (142, false), (152, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact useT (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube6 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube7 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
