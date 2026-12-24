import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1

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
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, true)] (rootT 1) :=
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
(vacF 143)
(brp 151
(vacF 151)
(brp 155
(vacF 155)
(brp 159
(vacF 159)
(up
(br 99
(br 167
(br 121
(br 180
(br 166
(k 7 10 0x1a661c8713e18234cc5abe31234c70b16db9870c5a3a50462cc3acaf789f29c14e70834662cbf67cd537a2d657c6cca71d260814e399572fc06f24cbf2ce29caf0e916229ce134dbf19131218a1a25890d1d211e66b0e1aa624c88334e93124358768c0e1435892ca0f2182644a51c2334d50d31d61a661ce129c34cd164d47)
(br 163
(k 8 13 0xa3624669650c9aea33419aba99359d4116714a8c8be86c85e9a6baa627e86b4b297766419a5dc7eb326d5752fa5bc3a4b3ac2142314a312a5e8628e13345686a8ad574564528e10c51d22ce5f4830ac9aa50b7614a4382b4a11d2648c22ba59c42469ab25a85dd670e128c324b129d93454584545930c99776ed590c4ab2584748c39775d46ec5dcae98533593124354bb8c48624bbb7632593564bab6a3123546154107094e5d5972ee0bb9067080f2578a51dc478545932ea62483355b359d0d)
(k 9 15 0x6084997218b322cb90d34423c3f95b17765ce112521a74838541262262daafa594fd1772d62d6be8ac8ad262b295d43419a5754945456469831aa0b7e5dcaf99a42452a4a0b29fa454b10b918217298a3a2820cd15aa0a4a434d10cd22a2ce869d223a1954c577161326ae9c243bce07493e17d33292b7ecb8494cbafa5c5671bf3661fc2a22b9652b25f52523a4f88765d8b0699974741a6c49155f4197315756d48695d07042a462baacbaea92aee11118b5946aa2a14262c62a3aa48ca827cbb97a2c4708a55f42eeb8911162ba823c5f9a61a6ad8ca97565d1d0314930bf2f4d314a2ee70a1a98b761775d462c5d597312a895d0294479265bd8b062ade65c659672d416718a3c9b218b5dcd329d1d1771773122bd1102debe8f25dcaf3540f2624c517a14e312b38c498a6c8489aa8ea4a14a3542b4314d9474aea9216a3446a8fd0873164787086cdbf2ee928bb9fab38a88d33a45ad6b32e64c5514e1aa2e474b125dc29cad0848e167db51ef36664cc497759d0d504294312294a7384a0812a2a4a73850d17515b1bc62cbb8a532e53a3a98b4a17d5440ad2ba6a9114554923a1c21b21955dce104a8b134c528e15f4fd0b39460c517a5f8b134c59c589c28ea623265acba875aca33e5d4bb8d9ace8e8d6834d671d2c98568e15850d5057902845dd671775d42fc538ad595413f407f254439a60af212df81a6b5aca2d64a8b5312438c4864d67654b2aeea0a1a18b5d45d4c59655445d4a88a71a6a4a2a0d30cd50487066aa23f5bf0579522ea61c579fabb8668b91a62bd5f494c9)))
(br 174
(br 92
(k 8 14 0x4f9fa3146c8e11b31b35dc385a70bc03caee69c7b6cc2eedf9a65385d4a89873f4708c496511918ac1bd66244792562c1dc47b5e67cc3818a4e91ed3abe07704b21cbf03babe479a6498cc98330e5dc08e9425f88f24cd356c34c7087e8868c562434c62acaa8834469ace0b111e698e14551951c0b110e428954741a6479572ea6281e49513231414223c0bebb9711e51d214e1034d8533264cc38c399956d77056c955e57d1750c990e61df1302c19fa988c98564c889f28462ade0b2abe4781e44a9b228c7593ec38698a116f16f1ecad869b120d30a32de70a3a625d51896048f69d35)
(br 136
(k 7 9 0x30e332668af0669d6365510cd1932be32662d513ac6c8fe07959cad13a1624796a274d147475a3219a0933244a8cd3ac61c8e99919a6882b4790c395a669b27e84a8af0c94545a84a850926478cb119285832de0b560c61cc1a965e57d1875345aace53a3a0a12d4214a305aa3a4347e9812558905084e8d294b1e4a7664c385e8cd12a14e2d44a9fa604af5dce1)
(br 224
(k 9 16 0x4e9322f44f8c91773842644f88f142384364478e12751d0c916a189274474a49592d4e10ed0454ab274e132c4c4ad0b50ab132b29a2438274569a63646484f853492935564d52bc3b492892aee27c18a17d314af564d54240c54c57705bd35564d53847901e47e9c20e12d49295e5087e83c9c2628849a214d3143125a90917937e51cc494d314e10b50f2424d123c156c1898ab629a4946a8fd2bc070a92d3b065bc3854723c24a3c89d1222de4388f14d08f4547e8ed16a4959f1fccb09110e0f11091e4c51fa6a85388492627424a3c8bb9fa3f88706a942142628a72bcd303c9aa13246515079314e11dcb110904e8fd18a8e9a22bc648244c511d2f4438b10af04749927438922162439260bc97a212122588c51e47e932258fe27c2ee8e90924dbf1a71311573b6beaeead8d3ade698bc860c8f1a2488df9772bc18aa482fa3c88f5247113a3250935411e4c8b10e627c1923f96f20ceb2fc16aa485652523a18a5d456a622eaa4864a9a3099a1cb61c60c3b6bb98756cb7b5e0ad9831bc4fb0e326bb8c98c3ba61e73a6c99871bd1dae1b061d3396c3ab65bda70c1987284708af06044fb96ad90615a2f84c86a92656cbf0ae070688ccb7ead8be98914e171312eaab61c23129a83653522ac08769895258369c64c69cc4b06b3bd61772fc5dca72de1892ded389f06a8ed312848ac967385470fd30261cd2aeec98df9a70c551c312e59a711ec396f08caea6ed7756c14246468aee0ae09d17c578f65386a8d12fc1aac489f23d8373ca3)
(k 9 14 0x3246c8e10c51fa4341d6d39874d58903147e8ad264649a63644c4c88c93b5650c50ab049887142c399330413aa598a6982f260cad18a3c9b21a71e4e14741425f8568bf23c2bcfd187306179284930ad0c52ad091c20c38de30eafb06292565472bc7935430e508e115e1472b45f0a3b262de5d48498167cc3b96ad98b20c264488a88fd24c1a5315a72dead97e0cc86fcd16255b2facf8d68425d56241da498d697514ec4b263124248c8464c4aea4d5810d523a3b4354bf11ea4b06d38cf9930c4b4e53836470b265348c98960d677ac070b0ead983316378c398327c74c694c48e156cb79935dc1092c4bb989109384710c189a8fd35468a3a11d26a624d90a495b314d542459c60d87212302a89c2bc85448497e64b4e23869cbf2ee2ee5396f02ce2585b23d4713e16f312d39bf07094e1066290d142a38ae39a6957764c6fc645a70c551c34eed866975322e588f61c6456f0d7aea6ed7756c13e1c2c491e1a21c24d47e82f8af1eca717e2b82f8d10a73857760dcf28c0c932251a2a15e8c8cd030257a1a648669b21a66b4c4ab20c517a754b2b0e62c62c644c4b06b3a32a686a816a4658760cba8cd6bc14ec3b1623a07960cba8cd16c2ead28f12faa698aa48644bab5e3120bf10e698e11b28eb4e1811b23acc192a28d874d43b40b3a3ad29b2628c90d92b2325351652b22b25dc6c8c92542f4bf10e6984e8d935a5dce10c51c208513e51895364fd4c595))))
(br 168
(br 81
(k 9 15 0x61ca11bc13ead98b28e418a39833162f81cda70c91aa2b8d3ab65f8625d314e0354bf6dc9305fb6e6455b5ac6247684f0aed389f2fc4782d6605ad69c4fbce34e53b2622a2fc2f8475311021787094e10d18ab08c498a284648e91dc464c097e23da752c5b4b08354b08d12da5f82f11ed386b58523a59464453a82b3b26c1bd60e3b0662c6f0b798371cc398b27c56c1356248aa12334a08e218915b3066aa1218a4d43065bd351fa6a9153841ec262e194930ec1861cd51b2ad8354bf5bd1d5e45044189a96d22a848e1325a711c31631259c31247b0ec18de19115c594c2ace322c98ca98519530ac4b06df8c19570b7906c398b27c20c4784d58928238818a4c45720c322ad8a71bc1a23f5412625f82591e4e8538e90ba9da3f44d5410a5354bf325a70a08d55b4c898507eb0a18a1aa7eaea0e20fd1aa2f88f1e4334688d520c14eb38e93256564d4773c19a628629311250fa6c9720438f21423b478b123484e8b91a208321c4999a10d6149a9c2a082845515a142a38c883c881424528966a8408348bd1da7493e4785bd890ad1724649f37e14121c1d25c93e178a70c48d52846884e8c4932135624c910e27cb90c90869c23d94e2b85d50d3860ed1fa5d56705f4ed21a3886e5673f56564d4717d97)
(br 92
(k 8 16 0xfd0fd65c5701ec9d3847919a09293a344528a13f474826ac893a284529c2189274d321c3241c251c7b1e46994e0f22ce52c66a8247434c50b121cc3db4e61c0f2c992656cb782d89334c5643447495a1c259469a621fa30a70bf223a4547684c4e11d22b5356459721c59c668a596715aa09890e91edbf0a58cd20456cad312af821d8922a0f2b285950d2ea3354151c8f07e9921fa474e109d1fa28e698ad21c6695e14b5e46293103c9024c4cd0bc93152c594c197109291e262418a12a4cd3ac18a62c5087952c3147e830e4198a28525334d90bd0a123c629d24f83984f88f5bc538434bc98b5bc830c49fa434d1020d6713e24c479313f41024195276823c4395274810d23a495892744292620424cbd34cbf)
(br 136
(k 7 11 0x59c478c50be98a1e42fca93343160f2b38c529418a66a4a2ea6945d46694a2ac498f2b397916534a624c5474d907e98217e5e8568bf1654549299211e13e51ca10812fc324479492b4cd3ac3640d93154b474c49c215a2f42b4bea2a4942b46497d196558bf13e32456aca2842744f8a11652fa5d4a915aa099a384e9)
(k 9 15 0x2fa6a975099192758558ad14e2944ea3a15a294698e121c3147e86c94a32451c988a53b421cad0314a3926528e109ab0651caf3541da3f5790538ad3b47eace15a86a82052b0e60d4b2ea59cc18c51835e4d91c25385c4bcb5a1b2ba8708c55f4a11712fa644c196710e56a3a3c8988c11d631423a608274873b4d30cb2ce167244848a524c5acc1ab66a97e0ad264648a38768ad1aa399914244d531189156644e13a40578e1504295313f42bd250d52ea64c6ccc9b4e332204548ad4c51d59c22a7081fa4748a93a2956732c5685291d344870bd1a23542aebc8e621c2825e8d52bc3546894a2f21cc4f862d6f20ceb05ad1d13223a594bd34c648c496519276a625f88e88eb4a21c64862a8e0509927e8c5821ca959d25504cd01e46495a6253511524a6688a9c20c48c92b427ced17a9aa6274b2a1b227c5942b54113e142649d630e1b2ba85b5252ea4ea3a182294474509a60b3a82594aca4a23a529a24384d49d0d54340a0b4eb7836464b0e62d654954b015ad6aca0ad69c57a823552559c1923644fb5a21a31427cd919214a76aca0d92b43246c9fa0ad424ed5042bc569aaba8f216f326e39571651a227c498564ba9266ab6a14113e7588491d34c274648b78bc89f192ad8e66a95a0848911ccd504e8ed4d413a75891495410c1a9221c0d324d9114e4ea3a40876965192165194594c534d312fc02fcc917a204a9494073284c93f54114136a354294a08c91aa568929ad17515a64478a3a324495411aa40931184cd0a38ad13a6a89f17504395a365355043645586495a668a083d95a51ceb18d060ccb95ab28bd0ad1da2f49f4d5313a5c1))))
(br 165
(br 92
(k 8 14 0x1c210e24cd3034c370fd23a4549513a698ee49867011d21d8b34c932b62587e9350832be7589a9d22b97e1c21574d49d2ca2bc4946249889aaea7e8e1029ade6990e0f60bab2e418af15d5f11921a1c2a09251fa1753f5315dc5f0d312614124c5291d6943d8474a930e274262584c49fa2d4e11a64381543f58908eab24949a90249abe478629313321fa18262996056aca505253124c4594c49313f4af847a324d4eb04d4b29fa24a4747e93a0ea6090611d304a10989352c27e8f26c8498c53a49f)
(br 136
(k 7 11 0x2ca2cac48b697d69da560ccb96f115159305e116d17d2da594fd064ada65c74a2ade80cb952465654958105a8cd1653ad412627e8192b68e918aa4a2ac38564c55f4acb4a8e86495f594b68548b298a9299a0315596946ecd2aca8e9b216d2be668594cd3a4564e11b28ab3214a17e524cd0bd1020a53b5892623124c4c90bf19228433265d5908f2a481262669d6102624989d21fa18a2827e99a0a529d1d36575)
(k 9 15 0x14118a2942bcb69aa474192698e90cc94a2bcd5454464648648d561c13a21d1d34cfd061d65312528568b38ba942c8869d6730e60c4e94e8e9b226a1671bc438af1ec0a14d4a5354364365890c39835d4791712ce14ec39fa65d1d304284528af0af17c35e69c604c497534e61dcb56cc59060c913aba8354a13045797e0570f2379823e8af1023846685ed28708cd0e119ac38c115e388578c39773857911c5044d4ccae234e6ec53ace37a66437a5d5711755b419aba999585a760deb1890e114a2748a8cd664295750871892ead391e15a18a4188f27d9728c0d94d5712da26a3f414a28468a3a4d4871d2c485651d18d0c1565150d3332315650beb2e61c5956f4d5570a49350f2528e91da18a2f4af09d0d321d1d09d28221c57c7e99266aea11d14aba8bb8698d919ac08bb98923acc86caeaac821c649a63ac748d916d335410c486890e17e29cc91546e48c9892b4334d9595250730de1c22f8af0304ba98772d5b316418a089aae214169d670ba8a711ed3b06f58694cd0608d96951d13522a624e115e238628c4852b3219a2957517c494c497523d9728c6242bc6987f04749d244528af5dc4395a1b21c25185788723a699421591d29288e8fd62469d7523c23a6c8ed07e96a4d48a8c5384504b2875a4a304d120c13a304d11d212217562c932de6997e2587e93114a1da3045285f8ad324eb0870c52bc1824e83049321d1d34c13a2b4eb3a40c5624a501bc50982274a3474d91ddc1)))
(k 9 15 0x64c8f1a5192ba85485f9a6354c2a1aa083267bc8765c5f9bf1590479aa284bf03f97e142479d2d38274ba97d1e41753225f4831791ccd517934cbf17d3125d4439793a4614d407493ecb821c5388f434d3232a0832c6997e11e0c969cbf0d321d750658c527c439d29a9721971925e4c4aea06c9a6bca3a17918234c060b6abcb3e6456b09359dbf08e8cd3c45d474a1aada9a2de284534b898a142c8865cc69a95ac2dacb96f31a3125bcc698a32e634b79894359356467c3649f10e1721b28e8d569c10ecbb661aa13a62884887172354cba1a23a13e6c8d52856b5d40a142591182084b22b7815a84b22cb89a2fa32a28c5c93e0d915abaaca3c828c43a1204faea34972b59d29a82cab3b6618d69d6b0bb9a60f628ca708eae2594bb8fd11d26a3f59324dd30372c6a9a5e56b2ce5dc19ac8acadf8624b28d321c20c23a6255929c438fe1a628c2b24d4b28a3364830d329c9f65c18d5ad350d48a119ab8b3e5dc5359111d0568bd4d4e90f5ad60439fad3b1210d21d7705f9426951d34d752caada62ab8c88a72ce3221aaac81d2bcb7e2fa6455b5349d06296d5646445ac6aab232e5ace94d5090499912fc56ca332e14d26a5dc4f9466c8b91d260834ad1ac21c21aa8c8be9a6c982f2326ac9aa594bf0bcb267483a49f23aca8698bf034c60b26365592545f4e92e42e46a91d14a3223849d0e93045acaf28d355bc334354748c90c9334810cd2f2324d905399218a16250ae214a335652b417e3a4509aa4741a72fcd51d215e294d52845c8e967c551ad23a07314a5f85f4bf142519aa408d28b299217e28c749421aa0a365c9f10ec995a04193e5c8e9064a122845291d28cd94d4364b38beab61496543a51160d4d0c50c9334b68af8578cd1a52fa334831bb1b23544e942628314af17269ab20748d31f4b12ca292334d5535475d515)))))
(br 118
(br 171
(k 9 15 0x2ce314b88519872b60fd61459d895bd6115d2ca2ba0c5664396cb98961d6528d210c39720fd604664605b91924c8bd595251890a31f65e58d1892a2be82a4628fb33e668c49774859505199519add94b24224214a3146a8e128c88af20873346a8c13ed6d0c3ada24230c4394b62434c62b2a3855d189052b123125456b21cbb8529773123125dc28c7d9863a84447d9865dc3a4528fb6248769c1865dc4c86190e408cb95b27d951d12ee32ec4ae2baa9231a654474634204908c9654c8834ad38f1322c9963615895441e42ce4eade0c893ab38cd69c2124858531a8686087eb2a03c9fa635b96141a6908cd0b91791723c8cd3f5a5475710c699930e5a8c38dd0b919ad298a1fa32a9087ea96bbaba07d93228ccaa4210e17a2b474b2a698146694ca9322f52119a628324346325212656f0c99a35bc87545654c43ec32ab6834cfd21230571171302ae97e0a8971212ad9460e128c8f1933ec212305651a9182b88b585cacaa8a62c885686e8cb136518b90ca8b95bd6b0ca8b95ad5b27c62432c588a34746ab4e478588bd051a122e5bb2c6628568d506495aca8a3172868b59773ed751892e20bbaba30260a620f262946332434c481fa4e987182b8a62314b952c0cc8b9734664708b926460ae22b6595613f461419156cb7b7a634bbae2595091851a730ec48b896b6ec18964d6f1a75ad915445dc325951820a8adeb590e2a25e8c88c10d29915c4791891a7544c90d4b0e5a9721911911e4b903cab651a12ba9d29a8745a12f2058b0e68c6f0494ba986e882fac39676ccd1b122dab290e3ea625a705e4889862cec4b4e53bf6242574c69790a7167654d311107e8c544493304624485a10d293569cb2b025f46558d58dbf09d2ea61c0c35d5a717518d13114ac4982cf8d08d0965312d28335752f25f5a761ca30e92ea3359556d4d)
(br 168
(br 146
(k 7 13 0x2ea594ca96b6e44097114b2ce28cf10d3a961561a2438bd59c6257507d2ce66a82548c588eaea0c3b72cc95f312a593208f18aba869c1fc8717ab397550457c31257c57cc48feb38c498a65a9616516750481334b916b0ba8f62b419a4394b62c7d1461950bf69c570d115a2fc872beb399228213e594a092e1a7504648976246682f5a70910c92544f0951671ddbb30ce9)
(br 136
(k 8 13 0x175066996628d512a57cb28c52e44c8cb9713a43845c89951c18a5c8990cd3a418a5d4c11c2a4afa2888e84a8a359c314cd0b293260cc48b90b919a74a963121aabc825c56989244669d219aa4afa0cd5b4be8c1052c9f314ca97223a4cb72328bc826cd519aa48619d20c3ae262dbb0d569c614704b698566460d7951da5052b2a12aba826d4915a6ab723c82cea38bab524c8e90a59831c25d45290a1c22949d524dd0d51d22e41523785286f17530a49b4e3a85c8a91932ca196b597560c614334548669d2bab4e4381c4d50952a4749560549723a5752f541)
(br 116
(k 9 15 0x312264c50d38c897d5bcb1a62c29410b93122825ad8d0a32be6344c9aa2825f42b454823ce12745cb12585854342f25c47b1873566a58732e62cd3ae261cdb98b754c19ab1a530e755a75bc18d6ecd590e1411925c8ab69d63624304ca8624876ac2b4694d6b0665461d895bd930625911925c83f5952be61ac218d60c322d2b26312634ddb6e199714609910ca9ad5bccc9fa34a6458d65c31a5693169d6b4d421c27c4382649f10e5c92e2b428c2f451b96654195352439463225eade17a264c6afa9881324b8c91ec5581fa4c94609921cbd72ccaa8e172634518214a313121ac69ba09910e51992c480d29724c9c117ae5849b06df85198d17a2649f16f0c12fa6446598d65cb390eb5810ef795f6dc18d322c18bb734e88c91cb3662b90d61c374c88c951d615940f264837a3ea425689097a0ea4d4c1069dd11e4a083c94161ca90bd12a0ea2f49b152322624a081ec4389f0fe5684f8fa64a6a0b2ae23ca1a5c83225f4791ba568c88d28f25f4973121935f41461edab1366e99151c1f4c28c5985254569a5505090618614c951d4133575)
(br 126
(k 8 13 0x97294990f20c319ab38b096b2ea5b4ca8fa648c8832d7518a5c8b28a33241ecb91321e4649461929085c99a189326655b9165325670439793c4be8c95d547474306bc98917d2642ba5f5931912fab59896542de4f861b4e1c2c4b0a9886a88e96512a2fcb90a589517e5c89916b1462e5911943545c9e21c22b4262438c8985384b90991c2214ea85ad950c1172bab72bc8f208eb4e518438fa3ecc94d41352b46a8e117abc82f57507d15a9a859cbd2ea2b56532541)
(k 9 15 0x17a5244c8615352e417227ca398913462452b0a135242d482b4870ad505091472caa48fad78a08c49475bcaf8a08a09896cc0b914a4787f21c7b69d790265b33268e8bc989172a0ace0b2a12518425651e4668424c48991ecb289f484c5015abcb723c8c914711e21237832c7921227464abe2881e2a48cd1f63883e8c538228c50460db932abc8315b932a3ed491e41473ecb38f6649560f2292618cd0a307928256a1209b1ec519923a832c5f82b47d4d4324908a317932c9b4742545f8c91460c89a751cc18f232521424993541862ea634d2b4e57d2110e10e2e49f0b29a615627c43967474528b92fc2ca438bc8990b78b965c479795046294969cb3aea4085d4b2851a6a13e595491f46295a0c690e478c524259d8903747890aca9650568dd2fd354c4cb0c897d31a322558cd306df821ac4956264132306629464846699565c9f05f9914d46dd7509d19acaabe0a32042ac5195a3346184c856a924785285588f1262050919a5fb4e34eb39aab584c93513519451d850b289d15a2e46b5754749a8fa0bf4d5791651472ca8eace292132212264a395619a2e4bc93e5194b09917a0c69324256523a288dd484c502ed790ea3481ec5195609b274c309b334c90751568480c5654c6a422fc136908c913a51a3a4c9aa0a9594264c50c90dd192b284d9aa1ba62a3a28e5f4b28519aa618b90b906a981312c383744e8c9475a713e5188e8b92fd3530561)))))
(br 165
(k 9 14 0x62cbeaca4c49a9fa3541d29a9495d42e4b3ac20cbb020e93f466b2e59cbbb02dcaca585250c4b2e2226246e46fc70b12cbac615d6fc5959759c3a452575065db9605250e10c8b6ab8a22bb8f609b1772e27e8bbb564e859d89092ade59d61304594bc97d31216f316748c5356bb9675d41a23848317717724cbf7dc2ea5f8bb8dc8e161d5b0b3b3ef58a71351355b4156929210cd121625b917ab2b2edd9460568a518aba89b3542ea618b90b919a4d9d20a510e14a21cf119aa09810c4b56b0a4a0f26041d2a08c516d5257515f0b53855d444121314d517518a8889a9893a44c44c4748ea334b39fa13a26a60b2e0ae21c27475062aea66936518a48a49613541755049a8b09352e5b90a092159c9a931624fd054aea21a59d5d0b39faa09490aeb4a98a221413f40a965c7ea82ba83aa6a748664172b3b12b086245e9120ab334a91720ab5d4669d2a0a4a3384d4a493165c7087486098a1d27e8ee2824c462474a4a4d85845bcfd1d2b385d44e946be874a4a378c084d4e916f4c4fd1814943f4585252e419a5c8fd29c7f1eda70870fe27c102ba8b7ac2cc89aa9207f57c698e12c21c21c2df975504af8e165cb78996241973f45705d565494a08fe5cace0ae9825d49093209915c4f972222a498a021c3fb4e27d712e43f4c095d445310872be38432ea09675d4b083f54118a57498a22bc82ea594ab146409311c20975dc264570fd27cb93a4cb)
(br 144
(k 9 17 0xc08b799362457c295872ce14616a295950bca3a604528c38d3654991812f5933f426c624e916f32c196da9cd264c88d310ed583025e4c8b964c8bd156518664bcb5ecab260bd322c9aceba8698eb1363142f26a423d8926c32a479a6314d506149962434c3263cb5260434e8e983302ba8ba946bc8c93f55d0d1ade372474b2b26187424122629810c1b261d49b62464cc19fa518b798318108f3147e84c88497a4f87490ec983a25dd715d418ab8abad483a4fd18a66b5613634c62828c9b18a6a8c397519a748748a90891525a837253ace3a4c93f595584264ca861ccab4a2dedc98a32e59c156c99675bd8902cee099534d655ac1790993a5a7312b89fa988654b696558c56ccb98309b16b34c2ac4f899314cb06e509314126dc8b5b4e0ea619a66aaea16d60cb58c584d98a3ec475892dac995f0bab5e18a5d4c10d598a624af9aad486599ab08dc98b1b932acb95f0c199564caf98961c326d9997065d6b1526247530d753a54907485e90e32421c9534c3a4c50b1b1218a15a30e698beb293637e30eb384d8a9047b120d323d5f2d65d4b395a28c7e92a11e15a698fd0a33164d9aa1fa3021e5a51aa0749a6c08b5ac637228c64b0ec2869cc3b560a969d5b0c0ab632a356d4b0e59d475d47530c0c11ec479521875b4afa9218118a6558926469c5b469d63193306b38f6648a4831499624cb3ac0c16a4a91911e20cb57c4d9ba0b3aea6e9523262eab38c38d395b3566447eac62746502cec6ac6689e24cb12018ad39ba32a6acf158cb2b121f6b6832cc59a758c60abea494a1921aa2a4b68c50e92921fa64acac38af8e90b28d53a5911e216530a354fd325633354d)
(br 174
(k 9 15 0x182324305676241a23847959c66b326240993f4afb32624b50c9b32624bcb228882f2624d51964d8479a619a26464cc39832cabc8788951920b51722b4cb21d893f5750c90d36cc6a56d0c8946c482e4c490e5e42e4bc96a1872e57d07d96721c709927eac211e1832c4cb0beb4e6996d05f8cd32a62862ada306c48629c2b08be8d3abe5b416a4a8cd385115242f2664790956545dc3065dd9959cb519a0c130ec18c1b3216abc819521cdfb32c18be8708d3182d2aeec982d4ca89918acc861ccd2ce0f11324a8c5664b90d5b065c458d7d5e5a73f5310fb09923c628d985ab4e0b5322d3ada314cb06658369cc486241e26ad831995d4c8b4e478bc98ac9869c2e4c532da9584146648b91890bab12c99a90993122e5a723c60c5c8c1b269886ad83175352306624146c193e5dd9361c17eb19753222ea64cc8b561926458169d793f5350788e1434434b38304b2b2259d31060a1a59c70b124c84d46ab2659c3146aafa3c57919a0c38d35f478b3e18a384c4b065d5490c19f638428c70a1a18709f60d351a6988cd3254d)
(br 177
(br 175
(k 6 8 0xb5a222f2605792e26043a45f982b58c133232d971a969d75074ae292a6a1625245d4c1b1216b434d598b175186625a76054d)
(br 211
(k 9 13 0xcd63460db50f1294669b93142c4d30a5625750669896e4c38baa22b68c098d1fa5d45d47ea2212a2943a525292618d50294b13c45d4c11fac4a9a07e8334fd6951d5c44446d42e4c53f57d0d294a31a694c5535310e12da1aa494f10a531235474a1219a424334c89791f65a90914a17e3a8c5afa4958926c19a9286e56d4442e46f41f6eab1a10e47b2e7495213629c8e82b4e91aa84821d9324ad59a6ba8c48e9043b1219a74aead69832ce3a4cc8645e369426c322b799778d7512c20c0bb21cbf19c1751e5791d2658624a93321751d5791253a48f6ac0c310e32d6719ad2823c9b18933265aea88829a664bc92ad287486199aba85289b11e6a9f67ea8207d9fa16221c4f5d432c4db060c126cca87e8fe7485c89314e5f86ad1d1f62e42e5a90d525408f32c5d4a698a08f1fae6b56258ba8fd2e47d9620ab32c2c44245c884975172498875048f3a4490569962e432d1d12a0c1196ba8989fa5f8bc9611091fac48ba865d75425413a47506097e0a7664c488f09932c18921c8f18a5c8eb5d45d4e949535)
(k 9 15 0x4987e8fe23c2221fa3c48f65d8304256b24cbf06654129a7e99a1fa0b926c26c479fa39859426d3524a2e493304e90fd14d31a2fcca83f56b1cd9f0fd1412ca8892529a668be90929a0e1504fd30218b6e4cab2e748a094d59c576fc282535671bf0fb0fb0444c529d832c4db8a6ace3db761252c429ad09830385895046354d6fd6723c504a689888f2ce294bf14d2ea18971dab091444b132c6f05bcdaa826543c4c89251755058965ca6865ce922212634cbab561d21d29885da9a3123a5256442fcc107eb2e1976449b1ef32a69841898a223ed9726c6989e17565ca494d3962ea136668b39faf78fe2986259735660c3f44dbde14126acb86e59715c3a4444a69521d27e9762f829a7d8e92622627ebde3f8f60fd60c23a504fd1652827493634c0fd29a5d492976d98d359c1a6b29350644fb356a09353f492b2e47b2610634c29a3f865def20c29a548cb9fa4d45f1ec5f8cb85c9913562f8bf09a9fa7d8ce29a34c1912edb361c594445490e94d59723dbb1353063846981a63a56f17c5fb6e1413f492866541644172479821753227e8c16d40e92a4708b923c0e92a47ea824d4fb2c5975ac2c2524bc8fa19a59c8f1654c40793327e8b9212a083f4c494a595316442ea6245ca121622e4f105049b16274979312444ca8b93f45913513524ab784d4b956cc116131256cba9830e3b662ea625972ec0fd64d6529a1413a5971fdab32c87)))
(k 7 11 0x1895d4b291e326b382acd335461434c12a3b8b917ad2aea594e950419331274aca9883144797908f18a5e4cb64c3042fc6a8c88bf2ea65b8210e60c62972b58625412f20ea5adbf04389539aa0999312d2aea5e420498989595933a535)))))))
(br 112
(br 116
(k 8 13 0x4ab56315692c6668c697d04797a31a5f462ad6b78c69912eeab82f4b58d51542f45acdd30d514d469c5dd692a22ae58c5acc4ad22faa8b0a5345a43745a4955f54104d8d35c419930e61b220ca986b097d31abbaae13623c0b8979505a723dab58c0a117ab784a87d2e4c3545353f40b092a3557d2b25c4c306ab0aa3828cb4afa132146668625092a261d8d35412ac68c4ad2ca859c23c9d73cb3b12a894b2d2c2a821692ae694fd1aaa6823dab13652cab8d58d5986a8855d9f356849774d50d1991a61a71795f4c35441775f486b265bc1525c428d852fa61aa2a385f56f1a61625dc550634d6ab25e4b097d5dc812a22de5f432262cbeaa2b582e55155cc34d468c6cc1864a8d534d6953515)
(br 126
(br 165
(k 8 11 0x2ba2faa885457d2eedd85451d06a94632cc585dde35f541062d672eec297d4c5890c4a620d7ade635714d40c09729aafa6258755c30a2d5892e23521961f43657705097258ae29a8bb97d1b2625a531a6ac4d5c95c5310bea6a136d28b694626a312b6b56a082623d94e23c624cb2221320de6249d18b18559cc928c5f4659893225b4bea3a30cc298923cb9545a70bcafa6b46a9891850c3183574c498562c312b7ace8e8c69691a71b2625a550561)
(br 179
(k 8 12 0x32c51864c836655d04798611e418cb08e946c185a58923a23a43b26a88c38d31892f21892be5d8a761c69aba10d36ad998b3120abb665db0e37e51cd35a41ec658b48d9635635342ee5f55d14d2fa5a45f4ae96ada82eeae94d2545a42e25ca3a2ee474beaba5ab4a079142888645512ba5c8c49475a42a25a4a70a70af2c4bb9961965094a0f630c69851969284312a895d2e49516917a3125dd712d5850a890a29429c6ed696a4e49992de60d5d04e942375512545745a57707b16a8e8a895d2de618f22e25a460c5dd995742141865092a37452aa243b2a988694b51aa08f1ec418c4853b4e2b829c7b0b7b4e4a8cb1bc1764788319664487654624b6aa21b332662ca70578d364d775a541)
(k 9 13 0x3265e45b4da97d2d2b180a16ad8958c316d5ad2a68142b19692fac28b54c40d3b56b1957285350b8869d355e4355892846647904a972be83554d262b4aba169354316b4a2a050972ab9790d3af23522b6d3942bcb56179284b9575350d550429a2ee624a690a14d1e4a56142e25f55d4d5311ab0c32c2cc8c983cb4e62c654c497129a50993312d3b0eae8624bb83797725452a62b48bc8bc8b95f430c69d79316b5834eca97d5bc62d6b2daa0821d6b31217d2de5ad1d186625a74c55128d910a896315cd383654d28214e31247aba326312538b90b90f247aa249829c991524c4534664bcaba544791721634c4b51ec284b78cb06585b479142d3ac61421e41421e4855e4c4abad589a95d1425c9621351aa6248e84c9992f26248eb0e508ce0c9312e78a3b32172625812bc4d4988379b21776ad7902553130a8e98b664795740a15e4d519203e90ed7b4e508c9474050b4ed7850b2a8ea6230a354b697d0bc942324bea3aa389a86256f654b6a82a8946c182e25f587306a882a48f17d3025a46a9422c610ab4b16a6864834ed28876ac60c6659f3223659558c356cf9472eeb4a820f22ba6d45496a2e2574be851d992c6b4b4a1712a258cd91520875acbe9475a5854c4cd)))
(br 136
(k 9 14 0x6b54928432aa395159c2b23c8bb95912aca82ed772d53109b12a5f46e83c8564af5b4c498528411e2ec910a12745a85a99aa49aa0c29b2cc8429771866256902ce538bb1e5775741872f26aa8e1592f26aaba5f4c481cd28d8960cacb0aa8a1a18552412a614d2ace095142315672d4cb32e26c61c8f047a8e5acaf0b398b654d290a2c2b799ab4819a428c569414e32cb5b0a3156936416d2746685187907911e284cd6148519160cbe8c898959c9d119192142a499a1832bee188f614950d11761a255830c4991e508b48d92f23c9aa0538b911e3c8cd6d45a4bc98908f262cc8479832ce4c59513111eda92a5aaba2d6346be8508c56b429c0de6a84798a5182844798b6549505198a65b06386694c99890ab14e23c658a360d670c4afa1495742757d3540de264c56954b5451d059d8319ab1981018ab38c599a8e90ab481422c266b0a8e82f24e96719a30ed198611919264583183356c39852f28e92aaea9a08f5a434447aba2ba16d5bcae9aa30d59065c47b068e850986a882d2509990beb3261d6711eae834e6ecbb8cb6649d1bb2bd590be90218b5c4be9862f230e59d995755152c5e461c28c4aaba30eb4a3a31661cc353515)
(k 9 15 0x604c695b31261c30e3c84d9ab2bc61d895a40c5302df84da8ec998b2ce0b135ac198117123a6293121a2c4b3b0642862d1d060da559cb098b31430664cbb30286b120c4b06b38c197110d624c0a8e57b9e09131461862b12060dcf654c29a547459c314c1b4e43589215871ef37e34a10e2c4850851e466b4e51cc3b56ae866842ad214633410a6698aa883068e83dab2a88b12c69a8b7a2a051b124555d15d05ca96bba6a262262cf8c4ace30e17d312d38d356ccba968eaae1473068e851cc1a3a8a83325898319a52d151f42ee8a8ac94b2f5790c2a3a11d51d1559c0b1574a8a6a28e8a86696715d52d1d3156106548558c2e259d8706159533563364c0866830e58ca7356669893156918923a23ac28c982d2d699a59d870b107919a3db5607b1622accd58cc506289d2c5355742d28e8d3061d191675655d1871a6b49628aa9a6581dcbc9a519131ac9ab2504332c18cd04a8d934ac18cd5049aac65a41832de379462b2334b3b8a09d1b2664bc9461792ded3a6ac8aa22d256419a5e4b4b3e5dca5866856c8f52d5d2b2a4833e322ae962e08378c88bb991214564645515bc9d28d3555c61ca8ade56c6f2b6c398b2ce5bda72ee51c1b2575990c4947694beaa2425790644c4aa22a284a3a08f2ce2de665476445bd774543225f51d2924d55d2742ee5e4c896347486851dbb292aead20a8a3a57567051d835448695d254454ae8a4941274a30ae9633162c68693666b2a2ba5a462ca30ae9622ba5442ba3caf251b0608f4555915d0b116a28ca8b4e57d4b19ad5ac23122ce56d871a60c6ace6cac631628430eb39792eca38df8cd2be1465d9476ad6916701bca10f64891e344244624550ac9491676244792218315c498374d151c852bc292428d90c2b2228589274a30c3afa5a413a6895634c5096204d5912142c4d35e41a6b3ad210a2d2d18d3564791693355d534d5))))
(br 116
(br 100
(k 9 16 0x1213354d1754547f13113e0ab3347f14745551151043aea04f9862b4dd545154d428c13528cc317651c870b598626a5c93e09d53419aba84cacaa085084c9729a8fe7e89a84355f08730e5dc3046e8ad65cafa6a34c13529aab86094b28ca13f4c30264b51427e8ad3ac16a2749305352116a4555f2a20a8a2a2d4951511fa4cad629a3745697755cc30ad3ac7f1dc21aba91513a29ab1856cc196313aa6ad60a33343351517a19a9282f52505bcc32d65685ac951566689d4547f54405530d0d17a0bd2e5510b904c89f1465ca1a534f10971720b78b95d4ab94d30c55455350112a38f64f8282ba90e1ec2b55128c13eab8af8504a6a8e4f8f67583d856aca07b2c2ca85d4871472656548457d2509f0870ae264a30a315121c4f9761892ee4c89f1ed352e403d8aa4c89a92e28cb90909352823f8a313e56843843897065d7521c4c9462a942619fa0ab0fd55cc305ad0d0973f4872be5c9a62f81267e9722a2175284569fa6688a82f44caa21e4fd13a1261262ac4f9255444e99a51817a9a965544172498eb09910e13aa69767eaae5f80568c2c1aa23049f15113a5345713516a1a44d4928fd29aa082f4668ad5446093e4389294d26a24a5349a8f222a4949a85448a98621d950a890e5351113da70788c14d4668909694342f466a4a29a4358118129a17a3049f060b262786e14d1fcbb82d4a68aea098915a5347f58c0fe5684b97aa887882b4b95d46918210e0c096a2a9325344f0baaa2494a094d274fd14d21a494a886544c9714849294129a7e84b94d4d4791ec3f4a690d066aa22754107e8a8b065341859309ea38f634261c4e8668dd0691321d44e9faa88ae0a894d1a45358705090e2b44a88113d5b13529a0875bcfd0f2c5986518a883053521acb8868bb96514d5d4b1a6a135645512ec434374a6a6a3c8928bc95b2caa6858ca88ae27c25c6547d29a6185684392e264b94d4fd55c9b)
(br 106
(k 9 14 0x5949b165136a881c5511a6a0a1a18a57c4e9510c195f6345689d2a2a4a2a4945d45196b0951368697d05e5512c64b84a87b2d628d0d2de2de58cad2ac1762acb196f1f415a398baaee6457d0732ee0e258c7735628d0d2640ad5456b0be8ad544b1aeaaf84a8892de20417764cb5adebc957047b4e57d632f535090a9a52458d2504f8bb2d623c48a1a495510c3a9a0b54342b678a9a4785d8929751e458c5d5152424796957c21a2b48f0f224ac8aa24d84f89306707929a4db4e24aab819f65d952be5349f126b585a4b1b56634ada4210d1851553454417561cb395b4854d16532a2ea5a54d454ad0a0a1a5a91e6981f5bf09119931a5acbaab24f97707b2de2deb58a894658cab16b07d1515ac9f2c6af858cd91633c423c378ac93e57d512f455c56cd59e20d59425f5754554d4d4c308f0f60f624cab1752d258c909251962425d4b4a9a4d84987b051c9517c5f8cb2ac284558519114342d25595f4949b544cd)
(br 136
(k 7 11 0x8a92510d2a462813a8a94d1845352527c49429aba98a0b532d5f06124aa8aca056aca49551504cd2ac2ea61461541544a680972d6a8a825c861c69d7530aa084fabe09b50551335252f417a1a758d4149424a5a892952c486685589925415a17a3357519426451cc496b5d42d655aca4aa1a0a92f423c4d99a92821ccd1ba2b515544c3)
(br 94
(br 154
(k 9 14 0x1250b90b895930c6a4bea623884faf2ba82ed7104397656d6109f1861a713ead84fb2e398549311f4308953c42e44396259427c2a47890e61b220c32623887e8e9b665ac875dd7508f06191e26ca33055707f2be1652fa98979065dd55d45cb4e1722d4172478bf3f47890e39869cbcabe0fd2e46190ed58c158c0af97d65c972e432a5f4b5ba298821c992b212e2b4608d96944c4510ad18218298afa060afa6a4c8a626eaca15a12e2b4bb08f0ad1b2b5972a08ca85086557530a182be90ecb98b0b59592be655752d6788655572d6beb2e1e35d4b5b1632a37628d751b355d8727c1fc32e5ac5f13623c4994213e57c4792e5c8b584fb2e55c4d861cf123d6f30d510c69a55acb88306e78e65f4c88bab56cb85d5712bec3825d7d0972d63166c99169443aca0c3aea15a3656b69415aba96b0aa43a8216b27c073504872f2d38bcaee1412ee4397918464c27ccb11ed586596b10e1ecb95bc1625bc6f1932de5ac5c4b5b3e2d65c4b283fafadd93e2de2ea5bcb593e2fa2d4c8aca5dc8755c5f45bc5cae22d6bc84995f1ab21d650be9711cd2fa65d7569c32eb59ab21d4158d09)
(k 9 15 0x1020875d44296b5441572a5971751953a2de827d931955ac51b161522642a460946beaa29895f04d89f484b48c3975165314594cd57d4d0b196916364d410b091e69cb58c386546ad8130d7512158cb4a9aaf82e2564c31bb595750cb9872fa11e26c6ad596b575065d755a46eacaa38c294704c93e51d651655ad415450d01422e4c3132b8aea5941425a4c35341f6ba8545656a421415a3d893155950b18bc8c5acea8aea151595a90baaa208f69d63654c31630255a710eb1951654b285a4d284389358c6454d19473c28d6729a4aaea66a820c32c2ba8694c89ab16ab085aa8eb2828eba9651a4142d595b2ca15b5d428469254c30953354d4845a4b79d10b3b4e5a5631572d258c13a6143a96a2b460c3f89311e26cb528259d6f191282d38ca315755c41516549516313a5a8a89633147446dd632ee51cca869d636a462816227ca3bc66b4bbb76b4aeabe86dcd3aea3145d462a4215b30c4faaea6a627e811e619822e4b1862d6318215f30c6cb02322a8aca0b9274608c518b13e30d5156409d6f4669950cd725751752c6b482e4970bb11e5acc35442a21512ead38c390eb199a7ea8253525))
(k 9 14 0x5d4c398b2b515061c699892552137461cb19753341692e28a942175334316ca833591454a1254fd0be94d0ad5945a458d4d254fd021ca11527ea4a0c48d35a4a8a1a16a545250d2b4e1461a6b59875a403c8d2568c5942438baaf2a8815a2d5972d62a48709316a26c508568a123da758cfd1d54102d57d0b1a622c6caaea7e82c6ca9fa9282d66ea2a1466ed9717623cb5aa22d50d5645f45042d66c8795448a9ba4942ec4796b4340552d4c8a4216a928b19513522c6caa827eaca0ba85aca134d152b455cdd05dac61715d5151633742624a9527ea9a4c8a08b4afa57c47823d5f16a2b4534439a68a858c7f2d616a5483f8672d6504d30b50e247a1a12a61c1422557550417d2824aaea2d53102bec09692851503a94d5d4b2a8217d17d282ba92a2d53103ea82595251dc1815d4b487d4541671f57550419728e5bc7512eba834ebe83eae2ba9852d5310b1a829291e7e9623222e20a12faca9a6b5861d4d0b91ba16b5e4744875c4bcb2e50bd61722c42a4588ea30e5dc95087375a917730e5c4a6afaba85dc4c8ab28c5dcc488f1872ee4c8ab6ed4b06089521c5585581fc7d3124395a21a282624ad0a115a304fd0ba8d5b0e5185c58b30edd96b374750fd1ba1ba19730e4fb763e87e96b1c41fa3eaf20551f487265510624be88f18d30a694bead64c8b5a9adf8cb8c119708f304d5b764385d45e4cbad65cabeb185c84f9771c4b18b59771976ecb1b2a16a3744b8dd8d79b35c5770ad0d799f17165d755ac2e25f4a897565db364465cad9892de5ac24c3aae2608568508fb1727e9624385447d17d1ba3121b3644bbae27eb4a11e16a10e5dcfd2e42ec16a5d95b17c9f6ec2fadf88758c990dd15b5f54d55d35)))))
(br 120
(br 106
(k 9 14 0xc198a518b117556408f2ce2bd4734c312ca8479895d4c50af0c518660c8f57d2102425691eb083c817cab0cb27d970a393213e30c7523d752d609f17911ed39775d42a25198b2d2a593604c8ab17ab09a5114b19794651d17d2ea1a519215f5d5795745e5510c1b122be2f4c18a354460caf8bd5854b4740ea2f51d0750c928c5a8bd65457c5a44c9830a15e412a142c2932c4a3a1925a595575210a51362c6664891b20af25459ca316252c9916334a136372cc9d55d475466afa3a84a8d91325ea827e8b389b09b06ed6965c5195626411ead8cb57d4b49423cba8bb1a62d25e4ae9851cca13f42eca50a4b066acae88f19f2ce64cfd11e295475a4af0ada3218a6085d9475a469c61c624c11892bcfd18aae94610a34c465bd0645bd60d670fd18aae84f830e8c8c528d5b55c790574b4abe4d8b48b4a827e861d4705097a525630baab627cc3aae8c99a14734e1d5752d628eb48c194aa3b12525752d628eb4942066a32c18a49195d41d41d469a922ea8c91e30664469cad851a8ec4942d78508ba96b2d22d660dbf2bcc53160cb15c55823d6318a5d85a4cb32660d4759d215342ac23c52b5615d2de55823d1d1ba4c94d0ab30614a2844cb56a58f22fa15f56c5daea60c27c419831761edab05589b60c04daa2574ab60c5709f15d2acbb3ec9516302acafac6578a528414ab198a11e1632bc52942212294c56ac5746494d0afaea07b2ad8358cfb2c42ac5e809b18a52ab6ab98353426cc928d35)
(k 9 17 0xae86c84796b34d1d15704c53528d6b1a6608bb80b91ab4c47f176bb94121c3ac5c96228d350b09521324649896721c10a5489b28c0fe5ac8716b2c4d3474cb1192d232c2b651c5d9ba5185d90e3345882b2b691937421c589a63351d0d35054d13114225c2c42623f99a3d89889093129a504cd27c04d92a2c51d15e4f8b908ead21422c4cb13223c1d45d5950284691856926c1369a89928e26a12aba89911e8e8b12e48734c1412544daea17551caf8d2898b76bb8be01f6baa824a8a718a528de05caa25181a4bc94a16b2ba988b94d49509b08529c4a99a4f9b27e858ca88d34742ce698cd0b39ba162204cd09b0790a90f25e51d34c668eaba8b68265212d2af858cb495713e23ccd464a501d4dd5d42b64d8c5a32528aba6a51a9a0ac9321d4dd14a10e5a814ec085187514e3c96b3753530409917aa086684c9baa685e8ad0a11366ca3a12e264a72c4142b497a1325a4ad19a1465342f2146a6a3a509b2189534dd1d57508f17530a504504caa62146a69b20cd14623290a9a29aa09ba528504dd1625a82c49903f8a752c5897200facb9ab21cb1aea37658d4b264dd0bb8e253455c51a966ca6a7e8588588ea0d3a96a094d04c8a11dcb12b41423a81ed4b29a28ca536418b544b7847ac614ea6ace31257c14ad3a82a59a21691b2a085c4c5a32a699a929860b597a21d1d02951d09095d2d25d51d57cb685d5212ce6983f95f334ad26aa6829a2a28eaea1369a9a66088e8cd29a0a92ba5683f88711d19a5356b62c7d17515f52c66a1a3120438a6d38a3504b895f0d3535674944d4296ab8334fb2f23d93605e8f6a09212b41e45188e8f603e8a52647919a53823a2955128c534cd26cd909b14e2bc2f259d572d6618214bd09b26a5c94721cd3051a822825a85b54b494d13f4c9))
(br 117
(k 9 15 0x54a9a8a8c194113257c2da2da644b49815944a9a2a69fa159292478274830f63a89f07f0a711e3d82844793128e5381948f3449313ea699a05492a15a3ca4a08894d1eca945413a5389305f16729c7b14d55c264af94103a96259d4d23cfd058d75254a69212ce29a2967e8b88b19325347b6ec2827e94d11929c3f4888de14a0f22549903c94a0fd2949912a8887d9312b47f69c53434ebaac613129c4fa96ab9ba119444928fd0505693f4752be2ce23c1425387f13e14e5687b0b198b69c4f91e8c82944aaea316b484f9527e88c969047a325a44f95aafa9a6698607b2a45349a982095544091182a892a2ae5fab28880b9314971fcac8a684baca908b11112d20a11fc539312fc1769a8c50a70b7ad2509fa5885d4a529a0fd284535692c4535654846f0a5a2a494a692112114124250b5e1832de5f9215e410a7e9650bf4d53127ccb1511752be5455907b13e1fcb9093041aa2504a68f6548a894d26265857d6305387f1ec284c59212624f9720f624cbb8c9a8e131544594bb94129aba850b164f95f5a4fd0830f630c284c593e9299a5e87e8a90b91623f86549d15e51c9b0fd1251fa4c8b29412f409e4d8a153493054511125304931752c6334b382b8504b959c618a1494061ac666a9a2ce2852514d2a28aa223fb4e26a2ce306524b3a2a8885057526a13560cb19f6051caf17d8359cfd0b3ac62cebaa9a1bf65c1dc15c3f4a6a8e2fb0629a51d6713524a39eb087f5ddbb08aa2228e7e88a8a5484a09fa4d49288a82f8af3f5831d424a4a81f4fd4849904949b3345849292a5e8bc9670fd51c2cea3ac2a6b2617526a7e9250b515a1dd670fd5e49887d96707d9367e9251fda71ec1fa4c97113569c1fa304929362c25e94d09b0cd494a684d8dd30452c589fa279261fa4941364d55d1fa4c85e5932c609e625a713ea697626a0bf27c1fa2b90613115c9b52d6f55cc9)
(br 125
(br 108
(k 9 13 0x3794a1364d4a3534464534b593e60864cb593e1bc08327cb9136518bf0a093614d282baa8e669fa13615d2ca534bd14a29a8a9822822f44c84e8b913614126a3a94209d5042645ea6a35627ca3a9a4aaea0c5a9a8c862ca305e9a75d495505671710a51422554d14d504cd3f4c30bb9362a209d2e5612dea38528de1bb176ba85c9462fc9f03154d22a528a68a6a8e2be545652826695604daea6e8bd1945291528c4348a8a88a09fa16b5449f264262504fd05bd7551d512f43f54d2540a52cab193628e5dc27827ade1fc95334c34441fc09b1ec4f8fe09d2942ea528c34d42751928d4d08a94a1ba454a698615d4641ed5f0a30a359551335110c323229451c9b3042d2136619462fc28c5084d94a146618112ba9461064d8a904f2b47b334fd324183545750afabaa49410c1b125445589f13628d8310d17a2b4bb32eba9574d42baac8132a894d2ba7e935136518ae8a694114d4656714129246428ea685da6a5bc6914d04e9faa09492323eaea2be26c55d355649530c5349a84654d1fa1bc4f92a1fa26a524b49872aea69465284a89b04a9fa0a52eaa695f0ea4d88315c0a3aba38aa205daea306b1a9a8c95629a464af8af94d0c299129a5858351c9b04d95623257cad13c7b334d5)
(k 9 14 0x242a6827c951466084d44854d2b426ca69820a693513e14d634d394721c28e5bc4eaa251aea59c993f4c305d49d21c26d6d0519327e83c8ab96b21c5649954419ab19512b20ba9423f90e60d491930871fc5448a8e2ac8ce1121363149519a15d2a23894d5647b04e871544ae946558a88c509b151315592f51109a8fe043ace334af8fe0c493aae8075575495b4cd26c0c317a2a91d5d447461ace1422bc568ab1362ba26ca33355144462428d351572ba66857dab18328d215345bc27d473044d48a96f15a2844f8aa69c4d4a094d28d7514d175505672420872423f813226c1548715ca31512ba4847b60cb795e09a8bb2aeba90e28c0f63f81ed8960d212942b430cb2a9a10e0a3594baaa2a099a7e99229a2ba5bca8ab218a048a126289b1d45644097a08495115c4c87526c294fd3244d4a489b14a29250509274a69460c35d4624a09fa0a48faba9672b2085324b1a3aa889a8fd5740c92c6ba93631509254d5))
(k 9 15 0x32a5d4b2aba0a759c1f49f07d5955109f2ce62cb2a9a3322a2b2828d673322a450aeaa08418a697710e668ca93509d434275670155751dc9a8654a704296f242ca8fab381d52110e3350d2247b1110896556b0a12ca1328696704ca8e132868f627c284b3a825195e0a12ca146c58326a3aca6256754418151c28cd587b14e2ce29c9d15ec4a423122ce3dac6a68508ab98952c5f8a34d421a5186547b0a91656648758c051b9aba9655c49aaa2a094a079294284c9021a52ae214aa0b4ea585c4a518d534a0ace18926a868a1316264988baa6ab88c3a9add83a8990990994c4508eed3b560a1544988b582849b69c9890e2621852faa88295752fa9894105f452a62b78fed393228e262284cd2cea6a221411d44c869ca38f65ac56d575341f44a89a9425ac53498aae1322ae5090d15a1cc3c95115e4ca623b89890d1922844c55726c870b8a625342844c87721c2646354d2824aace1675442854d029d6369d4133414d2951907b0a5534c9485950274a50baa6a2eaa08ea12aa69b207d316408b394d295191510a10a121a3b84d4a126c8705d5951216045d56d28426aba8af1412750d0caa82485671d42b6c39673162940d5aea3a942aea9a648988bb97d52c0ae4d8af0beba9670c113a2ca09d5dc439475d4b58be28e59caf5bc4d421aba967262a88988a513aa5b1227c9928cc3024c909675351903d8fa59c508a33241463e8a6941654991211471191126249f0891bd5114109d10251d512643562ea88995132a893557c28eba879040b2232432450b1290a9a528d396b0c5aea28c28d6717530a284c58a32ce648285211672558953415e26c26ca3324750278a115e27c952ce2ba5444e94d28c9930cd5))))))))
(br 175
(br 179
(k 9 14 0xc4a221690b5312aea527e8aea2a0cb0e129a3cdb31970d13cdc35a469c624d11893b4312d89750d11a63b59f5354b1db33e2222ea0ed30c70b4e94b66366c1abab683ed7b05a94d186ca8fb5a40384d11f66ab660cab4edb9c32f661a9a45551027a79b3a2dcd506aa220618d367d850674d2b866ab06a6b661893840d530cf115e15edf9a73665b8868d3386479c2a68578cd34e0d5322e7b1279af6aeab215137434a52867cb315e3122f6bc95d121312e79866a867cb31561b32cc544b097514c296544d523cc369c67c438af32cf10c48cfa22ae96106a495574ae94b624bc969534b095e06cd1169cc1abacc85b9830bd9aa618bd87eaf658595302688478b71966957917917969cc0abad9aa27085759f10e2c261821d5d2c2544d986a8479fa61b4e14b5d4d985d55d296cf99676a3a18615d252619da3146e8fb16e2bc5443b430d515d4e906a8b123cba88a86257b574bab3e115624a88d30c4975314d52bcf3181181252ba8a8894aea0d9acaa8b6eb984548e95ec1ac28485cdcf05baf60e79925bb663f82426487e8b9aea2f6a89861b35444242e4c4aa2bd9832ddcf05baca1ecf317c1a24257b03daf60b119c498fed3813d624b2b2a604192569651592125887e8be2bdfb5ec29adfb66799061955d4a88b294d0ae8ed1fd1d073d51674a6b7ed998332ceb)
(br 71
(k 9 18 0x13d2d420cd1016a58951344cd0ae83db466a95eac85886699f0624ba9626295e6aa1207925230ccd07ea7a2c45242d5293355d19f0d4aea584c08b08654d2af25955768c67d834845f42d4bea420c396aa499a1fac19910d4af264467d831a56cd7557421c5d4c3306322335b35451d0ba92a3047985899a19f32a908cd1626aa1276817529a94a7a6a8464d53340a53445a8993cc588bd1861863ec6683ecbc9862bd4d27a6aab204398233e21d7530e544cb1860b49792b57508712a5e80ba92aab95a4c8c310e769a61a62945a9a22f661cd98564b099f312545a71892a20d152ca8b4ef88e614d31273c7519ad18f632c58860cbd93d344c392657861d753122ea58433ec2989535e30c3ac23125b4c3a9a059b524c9992f25657569cc31b31a30589595e5b31cc0d49422cd591e46685e4b4b4690986ab9aa8e8668769823cc19a2c51d058aae2f264575574d5424f10c3ac235617516ad5b2ab29491a31ab169356caac22ea3222f2bab66a8a1a165525150b527a05b9aa7d99a15116a8693d0b510e334544c09755351530c1892c2be9ad15b5d515425593a41e45a85a986169534ae87e96922a1fa62479abacf8ae96960cb10c30579a21fa619875a469c4544e8b56255d4f416235461a9a15d2c46a8c34f54b0588c33b40d59692d4b10b4b0a35256cb530d292a27e830ce93062c5156041e42d48a88a90e4e8af027457a2a5a9790d19831cc2746999967c0b71e4508b524c9b15eae9aa10d5445a8d582d51168d5d42c1a345466a9a1152845a9d23125a4ae95704544e942d1a9a6a986ac822aabab2115312589e619a22a2ae6255d564d5021c4eafa544cea2a74a123125a42da604c352c524ae97967cc18ab8cd2f617b3359127a0fd16a698aeb0e664a8a9660da90c8aba544b48578b3354644b709eb462d25454b0b76cc830c4aba54484942868b486054d52d5b474e1)
(br 203
(k 8 13 0x424e91110ac96d6ac84b12b48ce83acacb56c4aa21593a405313dab0749862f89b3ad751510eb0cd344a88bc8ccacaa5a222a20ed32a61dab30652ceb62448427a8e9513b57532c074b66a88fe2a20c09753a4c31d627b562ea604b68889755654b69c1752f25898956442473027abaa425a4a8876a96419d609e90967ca5981075b2a56484aa2ce81da2dc848b53ad651aaba825c5b9d6c48be798b291d2b219530a5952176c474b68cd1d21c23b52904d99930a868304fb4755967c5945946756d60465423a3b599594b6af22ca16626cc35d46043deca96530c594b697906aada594c36645944a56d61c474ac8474b911d484c35d45f0ed061af220c3a49b4246190ea896d05e51d2dacfa922ea13684874986ac93ed985d4a4ada0baa2ac0aa23026945d5b50fb5f43463ed9922a6543ac655db1f6baa1aacae616d16d34ad19752f2ac96552d57)
(br 59
(k 8 14 0x1ba35452d5716e15d0711bc699511c3252ab9aa2dc3468a85cd15604e9564c309b166ae97d3546e9150d3aba55cb7ada2b66cd810abb3e60cc093d61c10d30d59544e10e10698574fd5d59f30e6581dacfa9630e1792d2cf9fad1aae2b61875e5a30708fd56d9f05b9b330c5d4e995b67c6f69d1d0ed056cb99866cda735467cf302dd6f252d1983366b08c89a134e61ccf8cab46aba1216222a74822ab0ade76cd995d0e93021513a50d2ba5b8242c4aba1da355753cc1863146aaba15d67c5759568c544869155cd57424384356575832ea07e9da3855d67ccb34e06f186bc814ac2a42d1830d8552d57475af)
(k 9 14 0x5cd750b73ec619510d32a22ba3b4c49650b73ec619d6c08574618c2b66d1821ccb0d32ea20d5767d1d0b70799d64186e8595813a49b42467c6182aed198326c1f6ae95767d1d0799060e22dcc31733b667c9b4243567987b0b996e55c3d93630c5ccc19f67589e0ed26c3b4cb0ab93605eaea90996ca85b8c193613233e3aced32d1d0b70fb16e2ba68d5726d0927c2f41d24d8ba94d2ba4e9921920e955dbf07e8cb73c22a6496ed693e13d5bce795730c1f627a869a22e62f2a88bca421965d44ea7a7eb122f660c1d2306b096e08aaa2bdaae35a79b2a8485b85a59d32c4f4708eb2dd912f2bd95b0659d6c18c18ab8334e12dcc3021d876ac2dc7eaf660ceb6a4334ce94b067595584ba95d60db34742c25d4b71891e6584ba9d62ae2f2425b70b71963cdab5cc3565d438474b125b8654ccae621a4757922a6dcd996e35474b22ab8f35ec2dc475b31e60b56248e9d6c1ab2186186ab85b82b46596e758f35bc16e32ceb366c18574ba99652c332e5aaec3ada0ed2ba4a8334b730c8585d4575292ca175574b2a427e8ed0625832dc79a2a1756b465b224f45b8f30bd3123da7a5259f6ac1960a173cfd0b73cd212aeb984f83f4b71e632d8960d953ac16ed5829a3f4c31f6ba82babaaf25255717532d9f0a8996c1a3a1aa594ae8384c1ac23067496e2ea5bcae98333e798ba91555d096bc5f)))))
(br 183
(br 117
(br 179
(k 8 12 0xc917aa88fd1ec5445e8e132c0fd324709063263121eca73cd7b04c8bd1e617a7e8f604e8f6bd85e8c964c8373c0bd21ccb0b919b3064a8ba91d2d413a2d51123a3c84548e93a254c91ec3126dd7b18960ccd8e65b821ce78b732c6182a4628fd64c3245e8f35ec14a3745e8b12a4628d883cb2a192a09fae782ba4e9925b8f65781e4c09da19218128266cbd1c265ac22ba0a12dc66ccb0a764d9939e05b8cb66d6d5d465464d1d1753b5952da32a8e8f214e30ca51c32f6c0aa28882ea5b8bd186595511c21c24f47913d22ac09d20f232c0449c1654fb34e5b8d38768a765470996cd8be8bd1b91c20c32f2ba95169d8119b39e262505a765573076996079142324e7b2a298ca8dd29d933f47f)
(br 83
(k 7 12 0x618bd13e2a22c4c98bd0c513eab982326151334a584c9a7252618bd1ec7081862f59b34e5e57555cfd0dd0a889b69c588a609519aa885450d64cbc8f62ea69c3ec86b3604fab24db2652d574441fc16c3f9ba3f4bc8bc89d17c3f8c51ec1fabc9872a260c6f2f42625e4fd14b3141ec4f49f26c2f231494b363f9da136296379c2658278a896d27ac18694bcbbe0de2c4831790be4f47b5ec282d383023f48352ce11fcf3)
(k 9 16 0x5747e8aca7a2b25a4b988e95d5e41fa60d1d58421ab085b87913a7e8ac98955d6d2d4192b68bd09e96e55d1d1ad565150325611514447eb06356356544c4b0611d66c4447e88a8fd5858373cb704f9fa1e44545855d274a899615d504bd9510ad0d11fa4e951624f30644acb7ebdaaeca817a659575447982f45092932c569571e6b68c182d46accfa825e99655c274ca9e67e8db83c8871ad10eca8bd66c2f432a564e91ec564c36ac2125750d16116d574fd0c496a5053d1613ed832dd751570fd32c26c5d4fd2a20f626d9332432ce11860c923ac9834abaae65ecc188ea12db8504cd91d74d872dc196438419c212a6181e4cb0fd18a274e92dc6f05d4908a626cb709e9c26595e0cb21c1d2419c230c3844f4e90cb21cc196e02b4872dcc91c232caf0618ed196d38fefb8ee2ba05bb06b0b9e15719630d111e62424f432dab0ca9964f48e843936c99832dc2dc356bba524c48e98ad28614485735942ea948d5993484bc8cca7aae8d69652421852d5291835dc27c4e8c32d44aaea6b42753d2820579a230cc91da90b2a1923ec62979475613f45d4c98654c0a42b283b4cb0b12ea7e826cd164423a67d935e42bcbaa7aae8ca91d35a35ac08c08c560c35a18ac1b2ac984f458a1a22a594e918329662b52b0b1216522a384e90ba99655c5d4bca22064b5a8a9d21da3845e8c90c9aeabc8c1860cc91ba3c5a9614fd6542eabc83065e57518a18aca8f604daea254c9044aea254668c51c23c96eb09574743b48e9c30768e1614fd4c41dab2876837575444b29fa3225e42546696e55d1d0424875d407f2dcfb334132648e10b730ce945581545af)))
(br 187
(k 9 15 0x8cb46c8aca0f31c2d18ba8d0b0616294b0aae870828dcf0a3196d59836a43a45748a8c1911434e123a5b86591921626c7d842d750f310690b562ea73c3ed1966c16e27dcf60ccd5841fa312cc93a5d4c383cd6d028ce10e1212c49196556160c2b28696922a0e167479855d99212df9cf5b57b16d2ba15d73d9d076adaba828c3eccd1d2e78cb06891d2ba708e92dd6166c2ca574454ae890a160e12dd195859b0fd07087d99ae78f307e9d23cc454e12dd6160c0cd0cd484fd5743aae78b70694cd3f5751d242c0a347461b9e3cd21585ab6bcc98be0c355c21c61bc62c2578708caaf261466c66cd1aae2dd6d07090955cb08b095e8cba61411863b5b919b384584b703f55d384cb16115d0b2ae2575c134ad194b55daf1610439a62dd6d07eaba0a316ebaada11d2dc61ac2d581c2b094b6acc1b5e0ab2dda316d17b17b30ca334652dbf1a316e64ca58fe07e9aa7885748aab2166565611fa7095efb8ee01823856d30adfaf60948e174d6d66c3859355c12173dab25260da9326608e10ae90d22a70996b080c966c9b374574c982f4949835b4cd3b466c64cbcab210d5758319d2daa58518de22a619c28881c2d5aba1ba0a3384b4b06169674ba9573344c54b5b4c98c19211952523840c928c7b196385ab0708bd1464d87f12174d930869923ec6292160ccd58452d793f422a848a588aab2709e62ca4543f42b557196668ab8868af3cc65879a22ac879a420cd32d8368ca7)
(br 207
(k 9 14 0x2d28e9a73f41c2658ac95d69cc98af4441a68e9090c9af2acaea0b334c3841c2cdabaf58438c368d5717d0d6b3a888b695d6241faaeaea07ea624e8acaea6587084e975564454624baaba849e616d6655777c30a5d5711931751e6bc8c9a3aaeb5e2f2384888f311d305931863c664ce10c34444c4849d221279ad25d422a5e4e10bda1a1a69e9e62123128a99d05ed9368d3d2ea74ab208498a30c859aa1aa5e419a6aada7e8cc8d310d16a34ee1a2264ce11911115e4664a08d322212933266aeab69093b41a6ac868d7b1a6849e6ae8304a506197a474d30b68d3474d50fd23a2168687e9291865644355d274474d315d1a35650938422aac9313a41852f28eaba4c4ed55c8f0bca2227a5043b47ea62475891412f20fd62479b7ae183858907eb121755b49eb721895b484a52f180e1624949795b4fd07f15d23d1106a52930c11e6aa121fa1fc85a3abab4ecd89e8ce9fa1c23b5110c49993f40e15e4688ed282cc8af444a31592124c4141694bc88f6f4cc9fa1a66651169c332598d32121694244e91e19d5b4ac9092bc1c2b68ae9795641aac4a122f82d25752927ace85748a93d5644348aa12c4bf679af61095d42ba8e9093b41da988ba915424e964d67)
(br 247
(k 9 14 0x94b5612ad3887222584ba9571570f628ca70bdb6e2125d45747eaf63225ec708d352da759c27ac09852da55c538b70bab2239e262425a75cc0d91da298eebdace3f8b38322b696577d5705ba1230a5f4b2a620c954419567551444abaf6db87eb0e05cdd773cfd11d262161384749752dddf6ac5f06ad7534c16727ad49325a41fa94ada2ea849aa0a8b4e30a61d4b1811329e9fa2da6844c8b399134652d1d44411d2547e8f2b09c22ae59c1fab393d69c60484834ca8adaba87e9e2d58384a88cd58488b46768a88c29152fa6553d161086aa2d197b4242ce2eac29fa989d247853887074c74b26c38306768f60fd3b455ce14c455cfb29c19132aab8e90abb22dbaf633a32d8330eef8be0795d455d3106990e1fa0792a2889723a8909328e8908cd42414b69d6d0994f4ab827a61af660c2b24e8ac9a6545a344423a3f4a58f2b09c22a2282ac85a8619652ea9e8629da988c99752c2849d2479360c194e648c326203146991e19357464d4159d590ac8b9983326b398a46469a126a9e627a0ab59c9893d3f416d2ce7e9a60c51dc424ac91e326b39aaba86184c8bd3742b262967355613c465450417cd556423c53847860cbdaba16684ace6ab3a18359c59c2d453a62c99fa11d60cc893d0d559c59c60cac9aa42c5451d6741aaac859d5d2d28eb2688832c770c329c1324d8c316a20c8f05b8e7b6ec199359d61384af)
(k 9 14 0x1615d4ae9150ab91568cbaab21af4f4d599d1af55c6ad754c41522dc7dace146b39595ec1fa7496e34c7704c4d93f46994e16e16e3b96d14e21c6144c49e85bb36baace3f8282b6aea1a616a5047547434c4749e96d354f10909415d48a88a93d5644f5313a48f69c08f354fd1852ea1aa6141cd3aa478a32aecdaeab69da2b274a520c4ab26a9510a8aea7e888855c5f09e0ea1e44e9464d8ab855cc95b4fd3745741612ae8ea166a859da714655c4784797930a14666d6747459c9e8cd10eb69fa7882a2cdaea4c455c216b09514242a25196727a4a56d3545451112927a079192a895d474989fa7682c25a5894348a8614909fa4f5311570849754349eb1234ca8ab274b2a16e23a3f41e4a31dc5384546704a8792ccb71fc5ecb683f49d4541e466cbdab23366ad6d354624ca8a8af62b2545ab73c2b2868b393d3f4167674c296d545110f1b562dacdac25b832a5b559454ae8aea524755717c6142d5111fa2b28a8d509515d3548ab420d5574868fd0b54549902d4b75842740d55445ab36b38cd27a13aa5a220791693545ab36614a59fa8e91e708146334c965459d312e20a88c51a6849aa7988e848443986325671e60cb34c4f4848caa3a6aaea1955b429c4c8ab0d56551d584f1059d6d3549e88695d27ac48b48bc85196d32433694894b0217966d1d675673f42ba669150caad22dacdace2daa58655672ba9ea2222a35429ccd11d22a4786551d0b1336b6a1a020cb76559b59c18961d6d302a58b68aeb125c466d954f561384af)))))
(br 207
(br 71
(br 116
(k 6 8 0x5341625aa7a30e30e9ea2a17543434d3d64cab8c30b56547da2aac8b39855a4b55d4a097a2965d4709892d5694f4a68ab9da9886cd5721a1aa3120c4af6c8afa5d55945509)
(br 112
(k 9 13 0x1aabe96d424888c306193a34d4d06257d1422d49d1a69e8664cd034c464c35356d2b28a8c08504be8c334d671791792745e4d35b4fd52c1aa285091891096754122a0d52d4a0a7a0a13548a86a8b10f234cd15341e48a8669153440d4b76cca3a5aa2237653430c344830618b14a4b52bc15edd83457b16a615e31414c48e8f22fa2d40c321caf16ab38354a11722d53d34cfd5a45c4ac90913a2d2588af4a4d50caaf6614c398350468cde8d31a31a66a88ab021695e4ce967425930b54a4a09192742d44545796215e12266499355591156041664a827462906518274d522a588a1425890509aa1e635686af61bd2bc69ace2922f25a4a4b7a169525871a68e88ab02a68284be8c496ac086881d4c32842645c9292d4af0c3a52504664c3a3a3c82d4a0ace4f416a9493d6048e9a67e81bcd523a39a694ce9791e611d1e50d5ec35457866a921cf22a61b0219a4351d61c4546a8bd870cc327470caf73c1325099123a4659959d11574181575790b114d30caeae20a6a3a5888e99ab48315292622ba8e86185a8c52c46a8b68d9aba366a6a3ac38f21812fa3b4cd1594544a44a4b13f4564b896d0518cd162b6b9e624a49915b4b897d0b522a56d8161c284c897d23a465995749d05a8d530a5f4fd17d4745755934c644a48caaf219128c588cd5b45257d42557)
(k 9 13 0x141212079334315093442d24851916a34c4a4a099a1670b3a2aac8674c4ad2694beaba628d3424d50fd2ea3025d55b066aea17d5e42d4beaea0c15d42d4cd212b6a920c35d462a9a1895c4b68b699a2e269a62ab82b44a4d55d44a462949129504cd15704cb22216be949252504d5424624c08b6aae16a8886984ab4a5f50b35462b4e16a34c8719117534c6293260c30cca8bcb062e434c5c90e15a2c45c8b5264fd4755d3b416aba8ae9820c516a90a620833f4ba8792126680ba95a3aa3a618c50fd0ba90e2d25e4504b49fa4aa3a1e69e97a15b2ce908568a94748484757530ced34c15ea68849e623a768b682bd19534c33442d2b38518ba989574aba522f4464cd0698c19892bcb38cd574344ae83155d2aebca9aac83824c8bd2f2ae82f230aba5a4d30d2ad22d2132225890bd5e55d3f42ce5b5892b215d5e45756778d4d0bc9322f4614bc95a5e5752f24c8bd34c382c297942cb6aba1892f27e8bcb0e30469a9aaba3a11d55c2f22cec498a0b395e524c50bd42d7505ea163155757509354f1)))
(br 87
(k 9 13 0x1f45e5090c52f269aba10d4249ead22f24f44755d3f418618a3f4d53c4758564d32820c5564d53cd7514b0eb1c2b486a8709660f34a4a10c39933847ea1aaea222b630c17b3546e8e156434c708c547475abaa689e94d17952c4246e8f15d41813847e9e605e4e1474759960c5624e11aa848c49d679b0e14632c798dd1c2ad8136518709967e87087099a8884388316617c384990669c234d5b094baa5f5793cd77326aeb5e18612117cbd8534a918a19230c5e9fadd81692ba7e99229b2632ceb1aa17529a1a624d5d14c0d552cae8c553473cb49fa518628fd252534cb3c432610632dcf0a0996ccaba3662ba505890d13c6518a08b505334d935a41a62985757b28c0874546a8cd574cb44406590a654699a2b48c9a2a0cb6f44a4e1b9eaea9a70814cfd0b113221ccb1410cb564849a633416d50430aa0a1a16a9ead24541295dc5dccaa82ce99308ab0216a3152909916a5f4cc9fac4aba534e10cb106094aba3f4c9a822820668a3675295756d38416ab48285291a52fa628d35755904198a4541e4146274c54a55d424d53cd67)
(k 8 12 0x175444748b69fa3a4ca96a13aae9095ec3a55b074ab65ecb685dcfb575cf0b49fa1924e90914d1f63a423abc84c4dd5b4fd5ec19d3f55d73c12aaea16518528d515d27426c26d6d0b68bcabac19faba88c90b14a14b5b4b49793f58732c0524c35d5b96ccca8528fd14d26d870d529a5b4ba8bc9313b474ab6ab85e54d07699628d7502fa3a424758a68fd28c3f430a7e9d618a1835e4fd474cb574c986284755d11d262bc9fa0cd3b4be84a4eb574a687e8a69da989362624a43b4988748d54249b030d4d4750b14d46464c4c5793f45f1311d61d63555d0aea3a2e2989da65aaed78989411414445d55b084b262968882da7d8c3455755641d6418fb062aea1f66c8988cd18a424e928c2f2ba8c1212282115355093a475b2632d690eb0caada5f4ed1792d25f51d0629d247432d0d5643ac7e8bc8b54742da4d9da98833451ada2da5d4fd0e94352955d97)))
(br 215
(br 87
(k 9 15 0x51b4a5f4b3aba62a12047aba849a62222a2989ba0fd0d311e11e7ea3ab0823ab09fa4f4a6b020c35340993550b1fab08ada62ba8b38c4861d854656152c2527e9190a49891a66aa121962ce2ee64cb38be1dc30c3d91e32cfd2328eaba3065d4b385d4c1ac230664c518cb59d1d1734c5513c459c32c1fa26d872eab286190918a19626c5bb0e1fac0ac29086e93d18a26d4b06496e17a628dd8438b113e4189313613632d83077136bb9673f55d062a3a15a5b8618bd0870b3a3a3c9927e8cb0cb30613230d67445513ac614196c197745429a61823a47ac25ab0230659c149192c1ac20c9b66c1af207e932336bc9831991461fa4ab12c9ace8e866983062b2ab3864d95183254668bc98328cd50ca9152545e8cd0b13141612ce598f223cd53cd0905b8b39894447986e8caa7a7e92a3062c29e8625c311d162c9ace8a84388ea223065b8f32d5811291cf6548316628d612223f465832cb7166376714ce84d8cb335870508ce1cc2dc5f0dee7b063021aa88a960888b96cc22294b06e7acebbaba06cd4d585912e23025c54b17d3021ba1e44745193231218a8e8d534435509584b894160c505731950d530c26461995444614a095d06e9a226461941654fd1890c9b66bc93153567544e1)
(k 9 15 0x65ce90abac2504ae830c3655d584b29752822f8cb3f4252504fd032d295d4c53b461c2fac39773a42ea74861a9aad8bba961955d416a1295d4a69867e9d20bd186a69e230e3046984d9773142f2a69fa76aae0cab0eba8768768749e2a6ae61d23b565545310ba9ba032a61aeacbaae1a615717c34c8f30c5d41853f57557432c7e88f5d5951f6b0b66c39831570bc9fa34d5d0fd1a6b0aee788c49952ba55c21d95356b094b18ad68fd3960fd584bab2aae8b0ab613630edc89089b2eacaaaeed9830ab32a1961fa4caca15119ab28594c0a42caac2065b0223d8726c6283ec5c8be26cfd585831752422965d49955db31612960c56542f27e8c560d5d0fd32aabaee76a3a3665dc11ed989b07d936c1977252ae84dab611918aae84d88f4840a361d210c19773155d047b0e64d513545bac22ba6440d53155d1b32ee65d1d5d410e32a908cd26c136314d519534c8f3b5570ca9b352418aca95b1955848682d4ed0b565cbb9b3595210d54542ea4549b05c8fb595870b8aea322b2aaea89d28483a404cb32b9aea19620d873f5210c3996a584c9892ea52c3ec1952ea3e9da90823a65b0ea59fab084a465b0e60c3245bb12302193604caaea17a60c32c60c9eb26c086cc2d4b75844849eb0acab0e11132a6ac5c996bb9faae86e8c91d20cd17a4a4748be2ba6596e1296241d2a486551d21a98b2e548b08c085c83365aaeacaac294830c474c484189b2d461b0eba9794c4fd55c1dac09951793f4b883249b0ed32c7dac20fd0732dc88b7664c3f4748870c92dc9b04d96e7d88306f179282264bd0b29fa584295753b4cb61c132ba9151da17d2f4648ed4c5730655b3186438cd1650b29921fa5e93230e66cc33a557544eb))
(k 9 14 0xc91dc2eeb695129c5443245bb2a2f56700cd4355d296ddada0b69956eccd5a40d515d18686ab2252434c0a7a3b8a88334c8ad28e93d3548e8bd2f233420d0d5748f5ec5640a73350d22ab484a4a71991661aa869812f2ac94b5757715d15d52c52c23a5757930aa8b3619a5445e4689814749e823d8538221a355b11a56ed5d5ed67384574a08b385599ab69310bdb2a17b5447912aca88317ab38b4853b0e5cc1862659517ab3a427585dd5d26256c2841464a55d2a2618c959c5749eb267882ba5ed6d4a498861d6d5441bb65498866cbbb3a32d415a466c30a5e4d49816257b57433a6ed9b1952e628d895456705298110b5b56916d0b48a123cb3b02aea7a709fa064adaa895d3020c31923b81badd9865cc564bd29c5a46ec65b3603c8b11edbb16ebdace758ce819abd91e2da34d6702b89333459cfd29c28c334c391e2ce334d530d691670c9ae616d345675a4c0a2a0855b464428d6d0a3254c31a229d595ecb98d9870cb719628d9b32a36666ccaaf6b3aa21672f20a3162c88bdace86829266af62f6b3b6a8e9810c3374478bd19a0b128cc50b12142ce615293557b5655d38414b5e42f661cb4b766188e95957477030ca32945e8b119a15d5ec2f261ad20d12ba16228d795ed592b252c24cc31623357b30eb69aa478ca8528c521ab68c294b14b68c1923c8cd162dd82f55928d7b1692a2b994e1692ba6ed9b0d507e8710cd0acd51a6618b10d10d537a618ae9515643f4a8a3a51af6b39e2a684844a93d0fd34c628c994d15d4f4e109eada15d485093547705345753d3843daf62b632d8723c07b2c57713d34cb9829abd886aeea58574b6af69e9c2538a8860484ad2545b714d2121290954350919a5b4a6b660574833f46290d624a69d6bd87e8cd22a6ec1cf574909fa2ba86915624366b4817a88b66ae81c28695d6cd4b6757759cf3))))))
(k 0 0 0x0)))))))))))))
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
(brp 112
(vacF 112)
(up
(br 119
(br 142
(br 180
(br 106
(k 8 13 0x13f1633062a235aa690e53d870e394f3ed47062d794fc53cb5912294f70a694928acf8b9b1658c2a265c629793dd4f05dd452552525c5242ee44a8e31658d510428f70f2242215511f4544bc8c2a78a8879494c7031d6b30630664ccb9931c57527e5ed470448a512e1123ea92255512142f2a385cd47514a695105447d30e44a927e8b994903e97b51cb5b3a53c31c4b84b95114a7bb16909be12e29a544a394f142494890a79ee51c51c3589721412ea792531c292a7aee5284b825c6b28e6f92526cd90a7ab216b2facca8a1771f5491450c98e35dcbe84593f1c6afa92bc818ecca8a2da5dca2867cc5b4a5b5c51791f6d68cf98b5f54960c224528b689f9495dca7af20ad33a449f6332191674cca8a4843dcbe88b5247d51cb5)
(br 111
(k 9 15 0x1f46d27e12e3ec5449f96307194748422aea3e91f2149281b4970ba9832d6cb8c704fc8729e36a8e428d9514316b29751510c5a9e4b892a7e84862ca7aca0fabaa4232e2eab5812521c5765d4f14f51c10e53dc3302a68c596530a6653f2a42e64b845ad631619760cb992e9f865ca393f1f48f8b10d65485cca3b2e112b5860d470595733163eb2e9f90aa292a08927ea29250a3b7232658c4593f5945d42e65ad992c6458a4aa23065e465d8b4fd4515f4947d14729a2a258c6154717930658d3f664524b18b2aa230e6dd4d62c51cb98a3b3258ca88a3a7ea290a7e832eac8ccacab98cead613165c2fa4baf2a785acc1b4a306136cba3661c53c5ac873dd49064c5baea29e7b912a38595732be28e5e56b3061af306ccac6071b4aa49452b2c5a7e5a81525148714e15129d0965c29d8718331c2ea1c55128a53ca69ee1992fa4a5a52ea5342face94d5145ccb1a4abca52524be9451492a2515970fe38c514a69ee0a394f64cb9bb61735159f1452a2b1af21452545481849b16b2e6cfbae0a49452e643b2e31c26ce3a8e42b3a08565c538f70a295129c4fca89ee8483f9832a263b163e829e6054565c5381e45f2fa10a45860cbda8a84a8e03ea8a5650929a7b9f629e51c2a26394719451cb92fa4a5311512b21b7514beac60f7306a2ae610e61d4747ca5)
(k 9 14 0xa28388ad1422f45f15111f2b4494bd1252925149728e42828a278e2494cb15a02794761c8912e5b96a4d814e3294f0655d49297a24a284ad1492b2514a38a3a625a8428a78f612e2158b17329e25d45314730a894f05d55129256b1632c651770c75aca784289b18a549ad51429c569253c413615128e4d90a32c59664a50368852b42b45f02145b9164a8ad0428cb514ac94729e5a97214524a6385cca90a92a253d7501e4b710abc82c6d08f12154f51412e4fc6390a13f594a79529292a1630bba7e58d2529e5498a2fa664664b69ad53c32eac9474fc2ee4293f2c6214570be5b8848831b454a8a1733dc8d93f29ea496a3e812ea78a716abb90905e4792120fa3f98e364ad08495125ccb145292544928c8a9e0a15149299919324a4baee08915a5dd4f24a6380d61ba123ec64d4f116a390a5299e147087294850214871623e95a064d4f51c8515a2dc2dcac94f0cb98312acc9ad51410c10ace8b5aea2b43729ea38fa5a83d80b54fc7d14abb90a1455dcb72ec2b41dc8512515a21577364e3)))
(br 125
(k 7 12 0x19d2c2644a497513a0b72ea5a89d345452422920c99875954f292908bc9490a79beb282ee5a9aa3262d4a39beaca8a52851428a1fcad21c9d1760b9a8ea2857cbdaa25149d354316a88c998b09d5cd4518b053cf716e4295a0f2544950a71ee52a426fa9a07f5445ac3dd4f485311592be2941b40f75948516ea29210484a2a9e7b94a5d8a28a295115128a4a8fa28e5295214f2ca2dd210f71b75dca785bab2585452d4cf)
(br 120
(k 8 13 0x2f257cc38ac96153c34a614294d504ca86c0ab215f29419161d5f2c26aa9a908af97930e2f265cc198b53c6854316b51d750c89851a22ea3557924aa681a51b4992946a862d970d29a26b5792d46cab29f833d6126205caee177264cf564214c3a62a183645d4b55653f092b2261c0a75fd870bf9aa18e7a9a2d0a9ab185dcd515930ab18615636949a8c1ac23f435467460cbc98525c67ac65ad7d033d775e4097344d5564b581166aa9a33d615cd450c197d58ca3830ad61aa214c71fab1947191172b58fa099565431790bd98762d43025d8b61c30e4d8c398134a70d8b31d5f0694c712ebf9451914940d135ac898134af4b0eb1a9a1455ac3655f4fc2c65d4674baad66c8baaf6988a78b198e51432c57c853d41ee29c6956329e4c8af975214a533d51)
(k 9 18 0xc29770fd1b260467a9a2ca1a32d41b23f4c08974d579191332364d1aca33d7729e0cf694ba87e8d91bec0959535631872fa09d17668aee6046785d4c39a237d4d0c2b7e2ec67a921632ea61d4d187525830c58b198aa69495952105e4c88d914a6389758c31cbd8c58d1176c3a0e17b26c33660d911835fdc7068841dbf19ebd98e37c242595910e35fd8762c604679871a334e61c6fb221a261d7f58d4d5440bb8b75e5590e3524b52a212517c332bb86292e528224930c5b064b85e5991dc9b36414929a58d792a2595bf0b960c594c5833e42af2594bba9238e62d5165cfd4fc1b230e5e4fd53406c99f425592c2bb86c97533c3f54d58c20e5dd592c21751beac8bb8c5585470a52ee6146157b16118b2eeb2b0ea486c85481f4a194a354628c2688c59bea6a422be51c0ad34a5ab025945e4c28c5ada1995dd653f5492c60d9316ba88d9293167ea9a9f85a8b294d36430a39e644ceb2e51cbcb26326cfaee2f61eecf9935355914d58429ac586f593362bbaca0ceb26bb91f17725c1915dd654fc7b82ee6aab2534b0b3e3bbae1093dc5dd4706c865d772d5590bb9a2b29636742ca53a861a28fafe05959717651d932941932d47e9a2bb8b2a7e5c8314b90cb07baf2494295095dcc5ab20f75e48485e59335e29c2f29fb46bbaca0d19bf5656504a8de85b9724b88310abb8df97d3dd7958ccf51573))))
(br 122
(k 9 15 0x1ee56a6a15a92aee4c43f40d692a0e6882d4a51827182ee848fd4d49894d07eaee2b26094d4956313146c18e5ed851fa17b18e2152553498868a0ea8809b2daa89b25151f09729a4b8a91b25147e878a9a30563058ca553431d6d1faa8a4a1452b50914d1820c11633c525354534b6856a1216d5dc2daa896328aa6a4a6ca963b83f48492e2d4b90b5a8a29a18b28aa194f5c420ec5ad6a88ac94d1452625357d14d61d630ac94d49430a1c63454d4955114946d5f11b0594ac92e525771631eea6a8ab982f253d77514988a29852628f80ad4d4ac97d2524baee30498a1241c1795b45d4a2ab2bb985063aa25154d20e92a96bf831cc10ac9312d460a120b51e29289294b2b21962654142563063a12a880970d1564b52dd0905b96a2c678a4aa283645a8a8a8a8f82965a82c63f8852857550454431d412e652d350c5a9e58ca597351509109165282b1816ab5ac6a2951494ad0d926a50418e36aa20d94942824d44095a26a41c6d4254b14b0a15cc214544b195a8f850cad495455b42a258d1f15115151525534cf)
(br 132
(k 9 16 0xe6d68a503a84b85a5b514f2e65e477364a509727e33c25c0ba3c861364a56b5712b433c27eb08b0acab986797735a3445dd6552cb4ada056ad24b8a50a903e96a5383e83682b47d344970388fa54aee67afa18a14b4c460833a629323044294a4e858d932a20a152c5e45e57f58d772b45dc6097f0b6aee4c54b05d4854c5512f428a3ec538a8b26528a1947304df0304bcac65a82f252cce853aea388a59825a8fa0b90851963047d2d56d14102eebe85f1f4b51b2a5807962c7d29e63aa207d14ad38b196b5cd452b4cf4d425c25c8396a2c627e53d6118512c614612949f8fb5445c54512927e27e53d6128a1f6a8b7a151704bf8a184fd5f4a5691f6b682845aa965157d2b40fe4857504387aa28a299718e17d5a4a717d14a3f95a3e827e4d8a2aeece94f19727e304528a8a6a13668afe5f44fc608a51514d4771513ec9d04b8b55fc1ac348408a52d56917f02b49726ebba965442cabb89b3169f84298318b65cb2840ab2b49b25e8315690a50a52d54b05b96a295450a29291f40ac84286ecba964fca78fa5aada28a12e29d4b09a9b2a885a4a28b54fc2fab4a96bb8a294b16928a31d792a2b182d4638851f431ca153cad33d25)
(br 152
(k 5 6 0xbe85f4e929458c6c9325e54b534c5061cbd544b185f43656d18758d4b44535)
(br 92
(k 6 8 0xbe85dd8147cb6ac65a8354b50973143542a24ba4236847c972249f91f2d4544b1a6a56816a6796947d6d514222484a527e04b91616e2b4d131658c8b18b544df5a429d1b514fd)
(k 9 15 0x5e46c8b882eed29ee7d84babe5a4644b89590772b2af8c987bb42116305475a4d54843023266cac6193365514d42a42d2b2a422fa2b4a68f20b2ad25458b3040bd2da1716d54d3045b4a6916b485a56d0c72f551045987352a68b4ada9090a1972f4b696a0f21a15a45a56d2423e89b842ad24843c83e867a866095a1b231cbd5d4564b182c661c77535212a24ea4a23e15a3f4e907e93a3262dc5cd255fc2c24e9f624a46c8f860ccb85d5974954b23e07d1fa4948fb9a525735fc975dc05d4b565c7d07d14256a4a2c61775cc344970d12251b163494fd5a42b44e84e9f61f60d93ec908f2d687da521f65a4d126a2fe58ca88345691f66151b3f40ad60d630d11f64a49d4954d0bb9f6306b485cd65177306b49fa2c65345dccbae63065cd41053a9a7d8db9975a5254fc17f56425c538b4a8e45b7a2e250421cbbab25945dcc52967b9511a32d21b7112639be19e5a57958c14e4b8a69b21372eea69522fe3ec9d04b8c70be3c973116bf93714f3eca893a1771f44b8bb865cbc8fa5aad2be8a78b98d129e29e67cbb8d15e5690bd9773dcfb534d50de96514e5dd69063ad2b58b88a950429cfb3f51b03c9d232cb686c8972b4056b165dc4e9f6b994b5340fa614a7a9a2b45f4534bba9e5ac7701f4d168c5dd6b14b53d7f3552103f5692daa585fcceaee2fa9b872d6925c658b55f4ac9715e56305c4c732eb49411694dd5113714e19e65c58d3768c29e58d3712e4282d2c1a6e1a12fab495965d4b22c5a4348c705a4c7354428b48fb1756d0952b45c4549fa0972d229d6318e0c714eb193754454a9a3c8a0869cbba82b182c6788b1a82d39775353f031c278c55657729e29e52c610c9aee26cba9630acaee2f6a6a96bf8fb2752529545))))))
(br 113
(br 84
(k 8 14 0x1ba2c65d4a296908893a28ca28ea869150495692fc434df0b29691695350d3dc28e59ccf05a547434929be2fd4505f8b529e29653cf710e8a94d1ba0b1ace1325f8ee16917c694cf51c5a4b189d22a5148714f2ca32e1fd693dd0d4c4a50a694524a438458a09771dc514bb83043753d4733c0774fca8946304bf0811d44a96528a296534434a694a2cea2a624948714514d2ca5148710d2425354f51c24a5354f4dcdf0a7941147262504a7ada869ee66814aa694f2645a8b71514945440c11f56b15129a5152521d0f3d427e3b89d2a222c2a25156b2823448715f2d21f45043705a9414348ab0e10d1f53f2dc26a2954128a26e45827e8693128a3b9325f8a083bace51c534a08a281f4dd16a0f666ad2a38b70dc19a294a0a8e2dca333d13)
(br 56
(br 102
(k 8 13 0xbb84389f94d214a78dd14129ebbace16921c2968896958c0a587e3690e3c85acb390e2d2b194f22c9f94e14b2825a50d3dc4fc61c8b29e116494a79b21255dc7f0bb8ee678204770a68fa3ec8743c12565ca7941292438b1a6e4fcdf57c1dc29e23a8e056a4a27ea59615a41e24949f95aa28888a693f29e929b25381b25388761c14622c584a74748aace28a44ca7859a4a9b97e09528c47452d9765cc390ec59635942ce8e91524aa7ad223a494d904aaca15a2545a4bea3a4954f514df053ad20b59f616b62cc3ad2438c396958c1fca59872d2a7a3a7baa216110ac381b4594b4ade2ce23aa790a439be0ee6781262d84316929a52c8b17c08e45816c950c3ac252c8b17c116a5852cb0916b4a9e0fe0863690e28852c8b1651162f821945177594475a721d6f29d43)
(k 9 17 0x1351ba0518a1ad23298226a5a4a29e28685184294b0da458a70850205515a4609ba6fa2a2c629c454454b570c3028694d0538cf1ee9aa2acf8928608f74342ec6f8b516d3dd155a4042ad26f8a321c2d4a71153dc34621456a2a14e928dd5441be29c6d053ca72ee7b8a08f158d0d0a72c616a9b88743d3500da429be43867cbb16a53a86a280f116a53a1e9a8dd06d14b2865a8305435a42d49a9e20b51e2604519634d4a1a8a86859cb598750c37d510792a229c2d4c152c54437c5a98750d69455312940b75a4df1ee09311629d693040f7545693c41ee2dc5d90a0a71ee459e2a28a38a5860a6a7b8b704589517c5a54f29cb501fd4f28c27e514b194f2d4cf16937c26259c279472d45a4a297e3b829e789512d25d83c84f26a10c4196a16a5a4c129c29e5a8b18a2a9ea8818953cb552c7da6a7b94a2be3c4ba915057cdf454788fe0fb08537c5baa252ca314f29614937c5b98229e78837cdd30e6eb2e2543756b14a14a2c9be2ec850a510a7886a8ad14a214c1545690ba8f74d415a51c8554405ac5290a6f8a30f25686fa8ea8ad2a290e8e88a84548743c6c8b507733c1b22d44297628cb71811b229251cc114f02d56b2f2a49412be5350f5d430429c5b96a36563067853a1e4dc790a722d454d423a22a879820a7a3a3756921e5d810a3788b10e5e8ad1ba17e21ca528c1168e9b2a8a262c608743d512860a0ac65b8a50fa19e2dd5f01fc45ace51ccf16ea196a0b72d4131544a710e879820a8a6250d1d29a59c17c928264b714b3dc4b70414e52d1d21e07750d255fcd9077017cad22c8719e2dc454f728cf5))
(br 63
(br 122
(k 6 11 0x7ba9657c21cb197743c5fcbb96d364789ee0a33dd1514ea78788d919aa082dca30852a229c29cad33429cd94942dca594f0b750c59c53810a35a2a7b8b75b4b5)
(br 102
(k 8 13 0x282ba88684fda34945a94f13abb8ba93f59c58c8aa6e0fa4a424a9f8a309287d5d4a789d21d770b194b28ab794b29e4959737c52c438a694b58c52d9729e0472624faee5694e29a15abb84e93f29e6e84e93f21567169053d4b2b51510a7bada2ee2c61ba4542948a8dd5d41c3326a7aea58d6737c8711509d4940dd5d44eb2e6f8184328f60475a42e827ebbad2328861a752c8b03b16313e21865d4b22c6d2b4a750c6dcd796729622a49428c92a3a5b48111524a32e59cbca3a6042cab596f514ad0a716f2ce6f8fb4c406d29d371ee1eedb8a5969474afac60b2282b38f70a50a517427c3e8194431063685f2b4a7029ca5aca69d9750d8b09ba8a14e2d25f4f718b59d1d0cf49426e2c850c5395a6e8568e952d1553d51)
(k 9 14 0x9a8515213740a79f64ea8a0ea908f143414ea19691465ac52c5196953c4442a2514a795a1ee6ead26fa2a13a214df21c3b97716f29c52cb495a1be3454d4541ee5dd4d43429c6ca4ab68d1853a4a375510cf0770ad4dc53a1e0a72ee5949914653428cad435351351691430a74d54543408521c15a50a6e6f8cf09922253820d352da28cb49ee8a8438364c4a8653a4aa785dd350b1a6a5a5110b51771972ca9a8a68795b4b4a8a868b39771672eeb585dc5a8f75e4a885395153d4b0baa860daa8ad28aa625282145e815a53ac65dc29d6d2d5351210fa0fa14ea196316d0a750c5ba8a568215512f5250a58851ee1ee5aada10f5445a84dca595f5454f0a894b5d4b2a622865454509b9be2d5350a59512d2988b494b10e2dd435b4ad14f2f5152e4514514a885f29c518f116d0a78a762cb1aa27b80ee67ace13137c1042e95a5381b54b3dcb50f716e29cbd0428ad2d46f82d4df09d264274788b52b4a709d2625b85d453ca596ab68a594f2c6a88b187897f52d353dc7d09297e0852d45187d97e37d671691151745a49f8f6169364ad0f116a15a264790a49b25145d50c1ec4c8a295a9a85a45a56562c52cbe96953d5129c53437c5694f52c1696456b2961693656303e8da5fc2d256b162854f5445443ed4f2c617f53d4b4d4f72940ba95a21465484a28af81e4ad10a295694542dcbb0a528a544428b70d7aa252415aa88a89695b54f3dca30568a3294429e20a19355145acdb94f32ea89f652caf87c9154449d21d1d)))
(k 8 17 0xc111528c7884e91510aa28182be8b558c10a274fb1e222d450c11e2028456a9e6bcb7aa27b9461e22754521d1d0b50c113a2d4a744c0f728c53aa2514f5060a1a1be8a89088505448522a5e9465c81124e90e0c3aa2b396b0b7a86525774845dc2d4ad5141025aabe08562c102a894528e51842820440b4a62cb79975dd3f13f51cb50812ec51cc11f4092aa25e9460852043e9312ec3549298243ad28e851857ca0ac65a808516a8e9b2af9827a89f85d47d2d458c26aa08d26c81b228c868f227541514454224d9182214164408bb2d56944cb7))))
(br 111
(br 126
(br 142
(k 9 14 0x53a922ca0ad21d67514a382f2a28a2987316a8acea68242a396327eb28615bf2d62ca59d7951414e9f8a284da7eb2a9214e0b762c9b0d128c29ca29f6a6ae61350ad17e2e4322c58d6a8a2a1513ed4d01ad494441acb94fd5f0c3b1616d61c116b292e8f82a23e96d2ea23e4d8bf31c47c518bf61c26d4704d98b10e3283694a53a9a16f3164d8545912ca5b4b18a88a8ada32ebab163e8b2a869fa961165440b521c8951c51c28a51d6723e448639471fc8306d17528ac592e28a2cea88e66394714529218b25c449755440dab3a7e438d628a33ea3821c3e916dc8cba96296524a884b88722d1f17c11f0e6a385148b30ea494b67c67c4098713f30e36ac610228a3684094b23e3c8454ad11f2948b21c07d48440a9a12e30e45a9219722d4508117512e454ad0c7295510ad1622945a94b4fd8b29c2a251cfb04bace51c6b14528e5882055119104389714e40b32a2a3e1ad23ecba965c8224b714e0a761c514a6ace3685b95214d0f2544870790895458b16729a52ca8ac66397e16362c4844096354418e29d6351430e4b8b71c730e14aa88af5bd491512de0facba960a91f435a7e2f664c5cca28fa5e43324a4790d5544fb0c3b32544b98af47d4726d69)
(br 162
(k 9 14 0x4b82f8732c65384297e04fd655e41ba638a75c56306394218eb294d30ab196f62c43d715449b0c28539735c5632a22929f99a08b2b44348f97e2ca59c8f8a693714ac085bd3724a47d512bc1165082b87f1470fe5694b1470fe6e9062de47c3f97e669462e247c13a5449b11f2e657a9a14e10e5bc57ace2f2a3a7e01d88729c9d16713aba93f026d4721ca9147147594b3916529f610a449730a723eeb8c191f6dcc710d4dc893ae2251f6bcc193731e0ea2c665d0f1974957510c23eb19472ea5244b8b78a697d2e28a84ba3e2e292b16a8851cc1a1a9f825c3587d11460c63d991a22f6b88ea5f416d2259d2865e5651d40d6588a12c636850c11c4d902358bf2151506b0860d64d826c731d453432e51d6529a448a13750d0b9b2e1125ec948b98976456728e8f95e24a1d731c9b8a758c47c5888510d58cba91617e1d44d8b12bc5345c456a2a4955109f053aca26d0d4fccd05f90a2ce8f88f95e5d49f851c83051d0d4fcb19362bc5f95232e086b2ede96352c2242b5bd2a258c18b59dbd29d1f22c29cc194708911f0be97167cc18864d8428b395a2ca535732fd6305697e23e51c9b544c72956908b13654459ca8852c8691652b0a1735944dcbe97358c5958109aa6ea8a2a10a10a0d626cb1017c971f4428b39471b51f2bc1124d815eb28fa2ca63c8147d511470b294e588cb8a3aea58d4b17118331658d650a52ca868c198f224b9a3e45ad21655cc2142045d14a435694fcb9)
(k 8 13 0x136baa52a38ba8a716a5f54917d544524a88539f647d4928e5458526c568a72ce544306a895f31c1368889488b15e2850d51d692940815d50f16514e1d420c4d8a1295215340a529c4d8ba8af2854d28e2fa535514545342825248728e578142c294a316b289f1025d48aaa26e857c228a9087205250a5a8228e57d294353f0bea6e57c5385442863094a4fd654942dab89815342ce29d3f08797d7054d4a44fca68dd50427e375412a2888534c71bf59c545370871420da2a44597e30e31c9b60c20c45859d412a2535bd29c165534a5a525451f5a41695944dd2926aa585a49a82f94ec3892acea18b29710c485395a458da967205150c48ae18915ca7295512e563)))
(br 84
(br 142
(br 77
(k 8 12 0x16a908524b529e5458323e0a494f60d213ec494b994927e15f524a8ade3125451f13f29e5446b5a41ba4281853f2362960c29faea5a8b2a8a252086624a51510fa9285142d92a2d4b10a594f5d44a51b2a23fad2cb8a785a91160c2d4528d7ad214f29a5445aad28fb0e16a0a516ab285a8d92a2af8c216a545110c583f91f21ca507d0e25a89504394a2d44ab12b4b2e4b86151f02d4428d61fd4b06b1852a25347f57c2a25292516a30b822d4b094929eaf852b1254458c58ca78fe5bc3b060ade53d255a46142de98a96306544a494f5a51131c1ba614a68a51821b8514dd27e8485290e32e32e2a265c951973125a8cb9512948718906eb2e17c60aca2a2a2b7e0f62142ea534792365447f03c97527e5a8d6d2ad20ce90d64c4357b33660d691512c2a5a222e628a5a4dd1694c46082f8b98b4b8eb797b0dc1b75a58316961c873ed47)
(k 9 14 0x2fb1653c32ea295114f2a2988a50545891acaf851d972c56921c0c4951254428a55a4312a694f494a8ad25156721c222af821c3f94ab498e04aade2f96e5f83dc4b93a06e484b50578a786ea380dc368cb95117451d211f4971510a78fa0da41ad27b94a6582ea3e8b28b3aea5790a2ea9a8544baa6a59459551286c390e08570461ca30baaa2514a7ad26383e9690b48fa2555129e7b8a297515e10a20c3ec9528643821ca353d475ac09521cb198b5a4a2a7e07b2bc2624294f3165a44390ab28a8a6a09710eb49515147d087021d3f5a45f25428e21cfb28a18425443ad241b2e28e09a1748704397b06e4847d17c25c242424971f41bc8532c1fcbf007d21ca39875a44315c2c653ca89ee51c7f20c21c12e21c908fa2f83e99614715c8350ca53745342ea0be1b54533c95097163094aea514874fcb5099021cfb5d4950358fa06b1f4970991941f63e85f32e5449510ea29ba14529a14d2ce2f8831f6c48a294d2ceb990e1211f461c524a894565c5f25c638a68484a6b4a5154f15e21d47294d1))
(br 102
(k 8 12 0x4d8874c416f5a460a628f828d314241e49f92904331ca3936375650518cf6044393f25425253d1f1812524fc9b1d40fe484830438c228e47c9bad24d847d6329e1469897e52a9a14327e51c9b142111294c2852b0aa593f4245a4b3a9e58d410be96558460a4228e1692557d16a09fad258c9b142c28a38cb9475f409b5f5694a57505a54726c5f88892ab2a6286821c712ea10e14d1ec27e308da4184fc94a8e4dc5f28409511c870870a68b2a38435974dc5f0cb90e31c2fa2ca8e419ba14a4fc5cca784397327ea39373ec5d4b193f5a49b03645d53159d6d09b11f20c3faf614a6049faa25fa8a14d1fc26c7b043a7e1423d8cf20427eb284fcb494d26c534bf5b4222b796919e53563057b8a14a33ccbae2535455cd25)
(k 9 15 0x13128a3e96d08d8c59a7484a50a194a28e578a38be9a2295510a3b222ce4dcb9af665c5945a47d9a24fc9b09719726e17d9d2ce3eca546c2f6a384b9470835cd9711b14717cb1843ace2d221ca1851d4d645512951f51408521c08521d6b545650874d4a2829ad2aa25a458c4e8b4aa2a294a14a1675d4bd865d4929eb4864c60ad25f45ac9fb22a8aca2f614f2d64396765d4546c30e544ba94a28e2ea544a694aa2a4298865cbd8fe18b544a31972f64fca399e15153cc58cf1f6a08a396d16b54428ca795165c4c453cfb32650c65c5f0fb286a8ae22e60b9bae33d9725c5ecc89432a26385b4ceb22a3aca32e3ec21ca30970b294f25d9771414aa896d03ea8e2de52cb98975d5976457d515093741695f45a54d294296be96d4241975a56d05f87d5b417c5f89b1061f54d2945f44fc529f65349d515250375752d2369210d296506e8bf136d2a9ab49250d289b5940c7a8e326d096569492ad257d4d484a50b0a9a5944fcfb04fc95594a6ad20830610be3e86a2ce328a6935274af16b2d663c4d9a167569058c7167425cc1a4ab68a3af61792424c9691912d213622cc58b4ac62eb3ab284fc51c63ad233d6d1475ed4d0b1a9a9a94aa286094527e08310e1476447d59416551c9ba8a329ba2ca504b093f25458c58d4128a14b2422b8cf1813124846d0990950e2cea8ab294a84828eb599751415e26d472ce13659d971941291d49aa224e853d652c61892fa5d56929a444871970b4acaa39364a85a4b194f021c755a54726cb50cf16a18b26c3696504d982136888a3b12d2ad219e146b28b18da27509026d651971c59d1472ce4c867a9aa28a694514d29e26d6502f99626d47484a54c50d)))
(br 91
(br 177
(k 8 17 0x988b90cf425350b913a13f2b44ea129284d49895a27460c4255f08489b2be22c4ba124c5ad2da56ad209b26a5ca1ea893f2b25351504d9312d425c6c829c68ad25aada1aaa6825c9f96926c454b902f97212eb4820d9114e67a125684d853af65449a93aa28a093f0ba90294894894a9a33c608408d94fd250bdabe0b3ab2a195129ab484da1e8a8878b9a7e16d43c205694a5453340b51b2b78dface61d4304a99ea680cf564b53449f94d2caa28a69af07f2fd5f18135a4a41eec5a7e09b4a4b58a70b296b2b42fc85695450c5aca57c3557d05e5992fa8a8d528ad683e8a75ad515a51d)
(br 197
(k 9 13 0xa0a1a5444fc29ccf182928a893f45432e47d691365aa1a2d28a8b90bf1250a6ad2136afa2a409733355904fcb52eaac8275511870c497d65cb5aa2b493f454a6a62075262564255415a40a75a5430cf54457d3f4940cd10a25456ad2a193f16f2be1712b42b4cd5a55145509017d310af33d1f05b5692e69f90f23e6a82b45a8cd5a42bd4d03e95e274f90cd33c2ceb78cf2e629ccba7e9282ce5bcd15445959707b99a5ac5c4a68f721256ad209b5450f4546dc2d4848f713abd81ee5cccd212b294d694282535b70af19a2e5675b43ec53884aca05796a33484ad24546793f56597435450b59672f6a8833d672d6a289f89f8cf0b5b2eee8ac94d2ca33cb7b4aa2ae619719e9f8b796732e33d5157c32eb78cf059d6f32e4289556407927e569f22044aa9a01ccd9214d512a12a29c184c133457cc38b59ee2be5acb29824fcb552409b27e53b2e17365ddd09f8cf2b44d8a7695450255655bc15a72d65336624b395f65c33ab38ceabe534c4a7e0229162047c95a11229c955ad515a51d)
(br 87
(k 7 14 0x4481ec9d03e91621c4099a1d84e8b9059cb996927eaca1a28a51c9fa3a448972d4d105193a508be00b211c229128e9a25a817cb91426a81d44288b19e5c99a418514989151452d49d09d0f61d40dc454b48be4099a09ba425c91101d50d23a5a8d51430ea66ad2a3815943466af6b485a45f50c47433569282b781455ec5f6fc4749a94565d7347c9b)
(k 9 14 0x27e3044fc60a4a2864fd1510d0bd973326b48c127e2be8a99aac825c751b2b48c127e2750d0c12a225c3653f4941435b4acabe286286acad28aa122a22d42b2b4a2a2f613f2eab2872d755a54743531016a44ade90851c5f5ec292b295927e27e364ac96151d7305ccc3acab78c39975445bd3f1871090896dc625bf5ecc9a8eb485a59757d1d11508522aa2865c14e608f922a5356d13f1f2a2aea6685a460a1a4949a8455475d4afa1211f5347c9470af8275512247f2fc1475a5870a3b0eb993f29d1d1450a2b2e11d53465d4529d7309aa1219b5a5310c9ad28ea7e4844e8c129a27e4c8a294d19331e2d2cba1aba89f9212d216965c971693051d5cc5a4a891508ead260832e98aea474970fb14559428a4c5755443ed590435310ad12a8494519abaad22faf6a395f26ddb10d22a1060a28b24e88b2fc444364909165399a2d24d4a28b4a6204197228451cad5a42d21fc8357d154244948a94d10d0a690d5ccaf99aac8c187d93a0ad19a2756f54545060ad22865452526a51457c565694550902a2909452d27dade1435bc0f2b48b4982a3ae657d1d26c504608ba95f2e6a692515145445417551d150f7534cd5641eeb48b996926c3e48a8892e54506092528ab48106b59472be2b2a1ad28aa122ea544a28848b54d428e03995a3348112a41ad28a8a28b59735a45cd7530e86a62187326b3890ad608519351c50d6f484535455cc1fd5f0a28c3a9ab395f14518130ea69475cc5bca494d2ce2cea3b263126942ea5bd912c2a88428b5182a48448a75156b5a51d21dc7))))
(br 56
(br 154
(k 8 12 0xb53025446e851a2a1ee4dc33c8aa1aac82e66046d45486a8a578444c7029c63aea868f210f2d4a88a8a2a51443c374a318743cb52a27d80f2be96a88aea4388a828ebe99626cb504d96a8695e988a28c10dd2bc3989b08a89a1363c92e1b228ca58fb3dc2fa494b507d8e63694e16a30444451a2a5148747428e56867853caf9512b44aa2a025ade19ebe95a29e2ca4aa1a988f2053ca32550d19e0cf182a78cb94767ca2a62304871ee14633cc72b56b4241b4878cf14311d2faa58a4a1e5a84757b18e43c4c4b686589b474b55d42b48e88e90aa8829cc39472c654531028d0d4dd4f1472c657d1d45452ca894314b53c0872b47d8b194f29c6d67c1b4a18658fb3dc1846794ebd8434a1821cbf136b78c228c6798e8487b8a1a1215115c7b82847b12e2146175c10e51c7b90a32629d093ec29ccf514a5)
(br 168
(k 9 16 0x19a33a31621c57a3e3167d863a868485d485043aea5f44258b25531010e4a8a553cb699a88815a84ad219727e09b106b48cf2942951f214674c2852ae25641857d13f185294d514a614baae21aa29559169595f90b88952945c56b1834fc730cbad2a1a126e84d93f19e50459cac96b16532e9f9f61ba33c5041644aad252898b028f99aa28b48b49450c4ad2988678a3058dad674c2ad20cf31c62ca7ad21811ad375c5092b429e19eac98e07f5ec4d83994f1466386389b5153717b29e3dcb289889895928acd9671442fa5c4b2a1247c14e26ca52d663adeb499a0a19a210a57a8a2d257cc393723e28425c5f48715e2c8146c599d5ac9f8e619d2ca5656950d090594beb2e2362bcbeb5ab48b497d61d3105f48316b31c409420e616c95334dd4542940855c5450c5a2a29435a2958b6f457c518cf1f65a571424ad02c94a20429467852ae229e5b5652b44fcd9335250848c125c254848cd28a30547042897704888668585752ca429462ea6cb0e0872144a865c850dd19a51b6218b1eed78c58f714e51dbd262bd829ccd1aa6ca9610a0853dca3851c851fdb110914e62c6aaf612a3445385f56b1a26e8429f2a29f60454d55ec6c92e21d5f07d13629c6682e8cd2b452827e5ad452b419a569aa295491790b5a3e8a85d48730e59c850fa294f90664dd21414ea29891451672f2625a5316cc94a2c810e25cdd21453809453a2a10e4283f99a5690206a9361cc0923599721c850870cb9671cc53b168a8a38a294662c25c7927e0f225c214ba9456b45707929d090398871eecd967334955a51d)
(br 161
(k 9 15 0x18b65ca382b2b496f316cba8284821c5399a22c16937467ac60dd5a4af47c2b41711755a48765cdd14e84a8a16a51418e59d4515e4256d05a49714aa28b6a125682d2b2a7e2943f89f89f8cf2545645929c14e5298e66a4a0569aa18e29ca542409b5b4af1654254119a0ac96a5784fca70a531ccd1752ca09b14eb486256953cacb2e84a4a19a0c39635f5692d416ab6b4a1470c598914e84b2eb49635945a425253ba619a6780da848430fe439670c49095a46794ecb8e597d33619ad698951d754c4167335a108493f29cb385d44fad24fc8765c2ce6691f0b489b5d484b2eb8829d9709b364b38cb89f94e2c65a4c7335655150d0b2ae633cc0819a435652ce579630a74256907050d19a1672bc4590928d7321e0b3ac65d4a525c8697d28e59caf16315e5d4cd0dd1892ea8696d4256916d14712e578ba84594e31ccd33c65d5f564514c4865c678a743414e31d732be66ab215e0a726c6399a2da21ab28d29b51b5434b6ab284ad292843831d652ce43cbe9462fa17d65c5f5472ceba88b06b4dd18114a86aca8496330eb486e810c5918e528638a71166699e98a2a2b257c678a58bab3e2962be5cd3f2d453cfb21c2d447d6d2ea28c7d85195f25d870cf13f19eb98ac9f605aa7e4546161ca703599e2c653ca709f9631465a9451f643ace0b9ab261d1551d1d)
(k 9 17 0x51c29d0d1ba0a7a1a5385d5314542d2b18369eea294a14a29c52d6305f90e2623e48a94e4585689291529c79052a1a454b49ee668a580bea3aea58c7bad23648aa3a053c97494989152b445452d252826681427b97d18ea29471a26ea1210949428e848a3a2a6e83054f16928214a4fd254243042d2ac94f14f51cb54c50d07d96a29e0b552ca7b2e07f4246084a96aa3ad216a3648885f54b29e61c5f5475a49714b0b54447d8cb8951472944c53f5a4a7474344455110a59452b23264954f65c23ea794961c262868aca2a5146951d51d69084a4a0cd565150a5b0a4551d28a2b221a4745f3ec15928a66a2a14f2c66694502f95a33509494514ac842525262514514d1252ba84dc4f20d0d18b674929752b276ca7860b16316df82c881425974756929c1450fca72922b2a38928529153348484b70407b334a7a4a15929ca794125214f51d314344251502c8a72528d852a12a2ad210d24aa78869154c51131d7b14f16a43c14f1245a88a945212164948feb4b2e1f644422a424948fe3045a894a8ab4a8e29e47c47c4742d440a3e53c6aa8e1596744289890d625975a48892e14f494a48baa1a16a5d48aa3a23a13f2d452a8a7d8929151452941065d50d22a08a1744fa3a5a82c99ab48164cd1b28894e29e5041155bca0ab24c5752922124a4212a092928a8691514129653d255a41ba66915444c75b49b013652d97434b522a092982454af53c16f595410a527e28210e9fada26eac8528c119ea7a4a524cd14f060d852ca86a8228209b65d4b1974fd290cead230633d4f09752c12eb4a7e92a1203f888830ec587f1644950d5a59726c0b51f439b4e17b2d2a7ace3592e2921fc8a865d3f22a5a8594b522a888fb02d56f30659d3f29653c2deac94904330460cc594b4a5975a4874755f))))
(br 63
(br 102
(k 9 17 0x4541657551c27c2624faea58c4942f94d12523a5347b164a70b197524a534a531c14f31ca49474449d14117522a2e6b4a8e07b164a70a09472b2b498e8485d405952c8a85a54b282ba8408594249b65c8709d2ce53c52c1e44ea9e5349b11122a5345d4b1ad25f98e14222c4e94d05656913a5d50d24a454a69362121a44589d2fc21a5291529a41a6eaf83745f11514a1f64e88b02c88b5145a46e8be1156841642e93e215691f62189d26d7506eaca45492867cb49361722faea84b2e2ea4244547c972145564fb1151162f653ca588a9621932964f88622d751151712ca92a12b4822ca7aea2740a0aea5cb26b1ace538b294d0ba8baa128694d5a42ea33d7d1651755656929a8aa8e1c72ce6dcc596310d09b4947910d22a495095a46798ea188a9810f229428a989152e4514a497514524ab79f62825251114128a296524296b488a8f2ba852d112743750926c4549292917c4c48a8fb222524292cc8a5aea24a84ad253b2e2d2514ba88f8dd17c29ab19750852042d2a694529e5697e14f29a458b79111692825cac627453ca094d5d4a759c5bca68b491158c534295251e424aa78baa8284892915274c70988a5434a68664b08d69295d50d5a43eccc9755141752de4389b5cc1722b48b2ea535694545d45a4aca2a84a8e1425342848fa8a0735ccb194b32e47c29ae08a5ab2a790629a454296369723ec504a68be94129a2854f1633165354b2b229a454a4ae6b494e7bada04090a8491118514a3165ecb395f4854d0c0a625345287d9374854504e8bd95a7c8810810f73e48506e94d2d256826cc5b2e42aca0ad08115a429f615a215695142923c85694947c52d432951d0810418bf31d5f04094d2843c82dacc9452ded68c597523a57cb2b2e146b595a0f947c4d84d8a131ca55a4204106749752cea38518e90a3284ad4dd1504dd156b46782e29b95f45467b2e14e31ca549551)
(br 142
(k 9 14 0xa506514a848368369328a8a696322214e51cb9033d1569c47c84a8e5256d02e59714ea28e3a8e9a85c8c996f71c2125c8cf65cb18b1acea1ae631617919eb1a9e136544c584546e8b526c8765c2a2a788305297e53c4b15118b53d1105a8fa294cf31c22aa782f6e999753d7530229a3e45ed1518b10e6e89d14aa8aceaf8d897b0cbb625ec32643a6a4949d0a399e0a8ad6428a53750916a0428b521ca7ace0a75cca79513dd2105945ccb590ecb96750c29a5ac9d0a3ad6344dd5442e65ac14ab996b21d9716b3dc375474d5453ec544b198b2222c65445a91119e0b198b1ac4da9e4b8528dd29a2d46145a972444a769c424b295105f4c4b5212544b92221ba2e45451129c678a2842aa20d90f2ba89d2a2928a28c597b5454f1852e633d0925d971090855445a81acad12c62ca799e2a2514b93dc0a894e9897321c2625c898a224da8ea5884862cdf90929d970ba8dfa36d290951c36e65d4f10952c32665d1b212a3b1210e21a26c41a96524b38a694f16f71cb398eaf88a831ca51252d48a8f229ab18b08bc92953421a62d9752c2ce5aa8eba86c86254f29251cb514d454f717b29651d095b44546c85d4b790e69421d973165ac8517516528e66d1524a1123dc66d4736eb585acc9aea3265ec5e4bdb32514b7a2ad681e48731617c514c5aea0e662cd965cad0cd9932c662c8b01e47d23e4d8bf31ca554569)
(br 132
(k 8 12 0x1512c60c72947d853ca52c617ccf6145d4b1852cc096b5f4b1a9e545310508970be13732e50c975a46795a27525051c92ad21ad5a55114f0cead21469baa22a25b5455c42a232ea1abe4dd352b45cc9d45422a5185958928a14226c4187d2642f6a79431435144ea4a5282954f28e1470625694553717d7b1970685694954f282af892b2e51d7528a29451c51c7528a9891550c57c14e3dd7919eb1a6a56a1a0ba9323a8a5062c8508565c2a242ad62954108504d951215971475ac52a62b285a44da8e2d2a1862d4f0b4a8e65d430a116950d6b5641422c8ba9021bb2da50c816b4316b8ad61892b4d154515068ad217d2e25687d1712142ca65cf718e51d6b056afa594d15b437e56415ab4ae2cba8616f5c4132beb0a18ec598f28e65cbeae2b58a50a534551514dd)
(k 9 14 0xa692113a2a24453508b1b20f23657510a2d44ea4a0a3965694564b514b1b52113a8685ec14253ac69a9511632f65445459722233d5f0a19a22a2638544ad47c534b690ab4a2a16a21a2b54d0d137416acb9b71475b46dc9b92958c112cb94746c375515a42b44dc1b4f720c5f851c5f33c2745a82750d29e4d48b0346a6ada4d456a1a369f60c746c534be98e23eb3ac622c7bada08558cbaa860c7214374d954569295450850ad0f25a81512beb295a2d4794941ee4444d5755b426e26a8796954416526a3592e26a5453715124ab4a9e2a250cb6935514ad45448453c4d5454542be5b52109a91626a26a568da8a94a1794d4949451412b25d429c1363da6eb18f228a57d1b1ee5aa1a5c853829d112743e8295452c614e136cba1e56810e40aca236a2829e2225398e529b210e3ec8893a10a29429545484dd0528a18da9085b4b59f64e83a9970b4aeaa39b22fa05f5475d4b1a862c69a95a29e51c4d4cba968884d9325aa1a11121c3dc2dab29352e467817233d972ceba96350c2da438ba936a3ae62c6274a18264c595a2755143c0f75b46d03694a26c830cb967544544f762c2ca374beaa21ba2b42b50d50c51d6d5d56945531))))
(br 77
(br 163
(k 9 17 0xa553c10d295351ba2b28aa1230e64cb985a8a8a424388a9354251d04557b2a2534cd29e13764c17332286915564a894f5ec4345297513a9aa8a29606eb9a3a14526a594a527e1654745454537433a50d5110d56515425d7015a98aea215090a73344dd150c293127eba9152d42b230a64d655eca8a421415642bd6d052a129a86693723aa8a8a5c89a83c89d4742da9f96a2ca2628693536414a1cf36ea693a2d5832e60b51cc4eaf6a29f62a24541baa891553c26ab696522a988454668d95ccb09511512c2a5a3a88850c98a120909aa335591931b55ed4f5342d46c85b49714a8482bc42a126e8cd51416aa7852a123262eab9a620d90f23045f0791d45a8cd0608e62123094a4246695926219a63875d9329c7920c5644a509262515750c10791121943e8810ea1ec370b525caf5ec5d45354f05299a10919abd9935d45aab215e3ae6b4cd99f396baa62a18848c134219a2d4a29061a51aa5a9452bc1aa508848d916a3a86099abaada868ac8a6b0e15928abda3619353cc39a90852955107915918442a120cd1aa1f8852bc2f632672d4353c3745696d42450c212334cba1a1df67cdb99332ea1af632eb9ab221a5f5315d51505f04bb2e53cd50edb3a6c4ba9c14245f45f5b737e64ced8c9a9ed28c984085a9932545f2fac488a8a51151aa102d489214a2045f5b432e53cbcb2619761d9b02959d32665d0914f32e6aaf660d5147569)
(br 155
(k 8 12 0x494a8a12514564b485a55928ab98b4abecb831d5109721a5c8a88c710d484484434b91ad4f068ac62362744548682bc4ea1ac08d6bd858c4ea1a9aa8a052a1a9a8294cd1baa88b095f2a27d88a8a52e45049291528ab4a12c189291526a0b499a275251baac818e2144e94a305251ba0c71845c9694550906e9652bc4e86e8d10f91a27d8a517232e6746758b5a55119d1729aa8ab782750d1720a52d2929154243164345c867d0d31617d494a0b2eb4a9e21a16a334eb9694347dae28d82957129a3ec9d51432e0beb2e92a9eb49410730a5275454257b04189d5141f47d9ba0b18a6b162cb3a1ad150cd13a2b253d7522a3ec5c96914a5694d07d0f266b1692aa216a3642d4b90b913a3ed450674611f65685685cac652caca1a275094d4a7)
(br 99
(k 9 14 0x374528a287e23a2a251515145374470a28d6df8a68a58a52525bd450a5a3ac48b794b54442535051484b264748aade212c3a86538a28515435cc9aa3e1251e422ab791f1d416a4b8306afa3a4a4851311e46b08694e47c8a84940b25391f534a51512c66e85455929e8a99a2c657c2b4528dd544a794142426ab185a8b694f26ac18c594e14a3345aa3ea5853d8357d1d185c1434b694d10a354928b50d795116ab194b2f68e8bd9515144348a9433120cd252b197322a14364d4f71c4348a84957522a8483c9492a26689890974d430c5b96a7951252535752923994a15158cbda3ac394e23a4c43168e9825144c4ac91d029ca51a2eb9b762c1935c4bea8a475c75445948a88e8eb9b762c23ac998b71d512820dd185454256f0db9870c3a925455f2968e858d6d2a22a28e9120cd212b6ae6c18534a50ad29a20d150a28b50f212e2950962c6087b0568c23043c906868569890c4a9e5344919a15a2de52aa28ea3eb48868a116d0a4adab794f03dada5399a2d20c59795bd69062d1560452abea88b4a9e0a743410a608bd983316b48d6a5a3a13516d5bd4b066aeaa494f4c511)
(br 83
(k 9 14 0x13f2b25451d0a89415ed0929e1092b28aa865157329e0ac8b2c2a96eb82d51d19a0a54741e4a899a2c88a8a8a3a9884254b434b904c54b36487a222e6212a193f0449255bc9faa207321e2d4a2ade5ed593ec040a628495917509742466a8a6e82d43eada28a3048495a07b1f40f21f8d91644a99a9288495107916a418b98c5a9ebaa2a29630450ca2a124fc32659412ebdae2a793f12952d75434524a79451731061731062cb1616a36466a620f23043d96d4354b1835451d5a41065d4a499a22a4d5090c58cd37eb297d26a8e858ccd0b294d2a2c5a3a1b224a90a12eb8494a88f20a7915484a88f25684c4a893f1e4cd079092174b52e4494a48a89354242e6a690d26a2d5310a69432a2908b5474fb0242529513354d16a29e14d1643e89514a66856852965334bea129282d4830cba9e4fcb294d5d50d05f5252caa78594beb16316baaa2052b1666a9a8a8c496d1892dab18c5a9e4fca48b18bea122fa4fd8b5451d5a5870cd14f26a52452d1d2d43342051d3645250f0bd99a22a52ca8a3a1b28485445a9a2a2bae07933419a4745910d0dc14b2c69891527e3c88913cb52e42c21cd4511d04eadaa2ade16d364a2a7e7d85d51d22a4349a8504a78e66c84c54b2925450f445a7)
(k 9 13 0x42909182274524a88a51732c657c790afa120d68e894ac64284fd1d29e5a86084754d2a252c43485830879212123c8850a09492422d4cd1842d44297214908eb16a897e24a15f4950923ae3ad2b785451d143434544a68854544348e96d26a5a853ca6a1a29e8aa428f83d89884709617cb505912523a3c80fc408593346e8c2b482ca5b57321422a989652da4c54b2925651d165514b507d0a51844948a8590814948e99a14309a409ba3090a0cd50c5b4294bea129282b5090754c50d084a96112af93f2a28e8f22b24c4a28a59452928e96ab48861f61a2254b511505647962d0d07910a2d51d5a51f65c16a58ca88d9474849450730a2a9635a9e05a5492a252c544a6ac68eb5e0b22045ca9ec3816440b8222a5c8568a685297d53cb9a3a0a553ca094322a2d50d5a51f18b29222aa7951212514374a28c5a3ab488495108e8dd15ab995151442443d597040c14348aa6252ca1a4a2868a95924aa183a97552d0d42433e5b5730c19cb5b54b514306af94527e21a4c54b15127e52d8b4756914b292544255691734c51110c21a2148aaf611d52ca894522a308a28b52e418b53d1d17d0ad1d50d5a51f65c97)))))
(k 7 11 0x222ba8518cfaea8a95116b1f658d450a13745a9826044e8ac93109d28d5104188528453cac9462d51505cc5f8dd454372d6a295e2be5ac5bc538cf50c31c6e84289d1f42d6609aa21d5107310e13153c255515f458d7315115a2fd5f45414633cb1ae616a29c4e9f6a2a3a1462a25684a8d504546128233cc0ac629c7b8cf58c4556d1452a257d9715f6054f2b43705194565cb78e398319e638f70a114f2b5475ad09)))))))
(br 116
(br 99
(k 9 14 0x1665347e8ad2cc4b94f5448a8dd08aaf217e9285a95124a3bbae1aa2862dc9a96a3f44a47e96f2a2928dd5fc5eca18a0b5a604106a09fab48869212a24544840bd3056524aa88594a6936b48fa22ac084dc6b305250615ad3521a788b530229613a375512d66051502151553c435410c110a2a220c5bad692ad2ac83755126a1fa3e9251aaa68428b513a8a8b59ba3b850c9a94d2246eafe1ad434a6846d513741ba10a3ea822e25f5253f569514af030e42aca514515431366e8a89452229a82bc990ad1365aa2a988535690b9a1a2b48a8b99632d54505aad20c14348a936c480e614151498aca4285154f0b8a8a2754126cdd09d15a13a4ca2aa883e88502b4868bca9a3b97f1e54505e4a7a8a57951455350b4a8a11516616625d795149916a2c616b4d42ca6e94d58c7d05c587316b2ad20dd58c59cd698b193316b8ad2a2a827ea261362fa2a250cb4aca29a515853742fa564a694220456a2a0a896959454545374594a28b2945214b35041ba54498aca17b4c45ccdd5140b1a1ab48f62d21515a545375410770791471ec44ca29ba4da9e3e80f24d8712cc17f5ccbda622cc2ca98a86a28af94345417748565292166a09fa5a80f22747b26c5981fd6916613a8a9021692965ec1363d93aac82ed9915ea281fcb358d73494cd)
(br 123
(k 7 11 0xcd29a2ca14a8aad20a090a6e83b8af3354511517a294214af19a3f8052b4a2754f4854d0a7a3e3c43ed2111f53c7d93a29e10a7d9ba29e5e54d2bc5ca8a13a2b25a45a94d116578b9454c50b509710a2d54507d9791e4c50fe16a0f1182bd8b55640fa3ed4d1ba435452bc544a29154c53511505a89d22aac83149d0c55348a85aa1aa295e22a9885151f059a8a86915334b7)
(k 9 14 0x1fc28aa19510fe3f50f21c18a3756512153c214374448a51fc2ce65d453f48716529a4949a84955126a315590b39773f49a97b515370a299a374334484dd1fc2144e87c8dd14aa298a0a511211242a8a7e8ee57814d205255a4535210b502bc60ad254525335592620b79472749b05f0b29663e44589d664594c5aa266859c6293a29a7e8cd16516a13513a7e8b5224314669f2b9866a6257a8a5b85b8a893f3f40991fc9d17aa8849486ace41d7b10d22ab495eac80773044e8b60dc1152a24849d1dc7f2944546e8534868eebd8868c110a2be545155a43028a86eaa226c62a4257a9e15a0791dc1cca798a5dc6b1775ccfd1dc9d2945b85b93607d97b27443442a6a09223e4c88fae67e8ee13a3ecbd94f2746e98a1bf1dcfd59c1c49a85ed251166284c88b3f5372bd4509d1512426e807753d673145ba8a1e23053515104c9ba18a5ec9d53d154c4534a88fd1691633f5651511fa2054503fabe5454f1452d2534a0853c7f57c5a41fc5ba2a26e2dd455445449f94129a0a6af29b8b7514fd22c2ca54452a422f62ce2b551514166a29fa7d8a88a89453f45dc9b0b19452b25ecb712116629e5651527eaf9022be1413f45b95f58c5ed5906657930a5c4fd51573494cd2fc3145e8c1a9a4342642423e88787f2424ca9a4349284949b16f28e3b8b594f5fd452741455a4989e228a4847c9aa29418ab594f2821328a8455591972faa2a4a4e85145154109d53cd514a1215a478915167274c50b4a8a2944e87f4954d1310a8a8218ab5a8a28a4e828eb5a8a9080ee4c86153d15374514c38f12421e2a08ac87f4950d2bc1353748aa9e494c1051caf26c2e25a48da8a16e61d2525c13625c3f95e2dc771590b79471dc25c10f25c773157f5145642faac8a50af16ea28ee8a93a2f40fa2864d5452264b89f82654744cb711314124a4d5590a526aa285651514526aa38ac9451fc772bd0d2d4cb)))
(br 110
(br 123
(br 98
(k 8 12 0x61c995ac7d8bf9772d260cbe98732ea7861c514bb2145f453d7b1a55a4909523e8308264a311d262b49752a41bc4b87f36429ca28fb16919e0ba8c24b89d28a65a9e9094a1452741dc20c3b9462f42fa544a2945284528975a4cb0a51422a44e8851dc6f02157b544a29691872d2908faa7830aa28a68a296b2e65851d484853ecaf0be94b2d212e2d257aa28a8a58a30e6214a116964cbeab22d231628c5f54f2945f4b095e2fa62cb48a31b239aa28e8a387514f28e5d5590bb2d65b4d2aa290851d6d2a25c42d2a79470a95457d14f27e2fa5a5515953115930a0a529c2e2255971cda90cb92134a0e6c2ab25083624eae2be8b485a4a52fa2bc5914e27e30a5c5971cd5151509)
(br 154
(k 7 11 0x608af1650a952d1d1872820b2a9e8ea966c815eb59413d461d3107ab1214a6c8c153c5ac5ad870e2051932c38ba9611dc378b0946bea9e3eca90398a561cd94755111d13aa28a78545870a1262a785390e8e8989590770988ee564990771854f2bd15)
(k 9 15 0x48485196242454a31091ea6c8568853345144254b2920569428491521aa7b2e29a51c484868fb53ca094a28232e163215650a2ae68aa129f8425412924848a82b452afa185425410ad121214fb5156b04549961c5147a85151b3354109b946145165692d6369712c25143125091f1eac295e042a96678c72d62965acaf62c18e504b4ad62ed6316b27e0e08a361d6b11c1b259b2e39a1219a28a2d65d8a321c28ab78b29455acaf11d1ccfb14522a474988625b511d1ea3359928a8f8528c705088719a2943ead261cbb20c21c5287d16928a988c38a298914ab4a3e6580950fab4aca514bb3ed4f0212b2915644af19a16d196a7b2e2b22d25fc47ccb53c7d89a09912123e3b8cf106a782b44c98e0e228a429668494a10e0a2afe84b169f848452a8a15e334bea2a0b8a8a644baa123345291d22ab68425650578cd5a51547d6b1fd510a696529429eb294d0991f6ba9154c41650cb5a4a553c2ca5854f2927da3a1325acf5058d4f27e52d312828482e6909632148a8a094a16522a84a7e165504a49215ad6d0a394929a4c47a95e0cd5d48a8f553c2ca52c5d54f4c4242a7a9a2ea42541294524b194d185052b42ba91553cbb14f0b28951ea8ea922caa0ad6bd8146b896953c9f82d2a7acaa0811b1f53159453d1d525970a785f54f14f3ec53d1b4c428ca79750d3b0e14a28c65afa98a12b28c394f2da5a42656b18b0d28fa62d6b17d30e8483e8bea3e2fa98a9e10e1cc5784a8fa7daca2da17d20d4f0832da7d96b0529972d6398c161d754744741695953105095e1cd1d53c668b58a305f5915acc72f684a2a30e0bea6265a9e1652945f56b424f5544a9)))
(br 125
(k 7 12 0x212c388714e0930a921d1b02a44f90e2e63ba8a7e859c7f0b98ae3f45dc3b1dc418bd9650492a47eaee242475671dc514aca6e35859c9b95229e1375a4a28fd5943b0afad24847e9451dc872141dcc12bc1521b8bb012430952a28514a9214af0b29454253f0a50a7aa24fccd0514908d64289905146b14523ab990a0c8a8a474a9264772bd670848fe14f1fc1f45286e54853c7f15266a8e29ccf)
(k 9 14 0x504a7952364a28262a7a3a29e505451452a253c226a2935504a908fa9e9095e0fe15a51444936294a70a91b22f6a289d09d0da1fc5daa247c2ce6584e9aa3085296d28a28a548d90d526a514615040cd14a3f95a538d12fc54414d5a4197504975147d44c5dc28a5347d5445140cb92e5dd451f54129e549212bc28a3e8a7334cf0a487d5ac58c295110a687d58cbbacaa08b482757d0b2912b48d60890e21f55126c0a116659d1b5f458ca88af11b295695ac0d65cd690a32ca3065dd692bc4e8b49733228da82a28a88a8859d711915a5453445a4b38a287d544a3ad62d22ca3e9672da2dab4b063164c96910ada87d24c59cb48772ed630a394658c0e6b19472ceb4a8a0a52cab38b18c4ace62cb6bbe1af58cb38e616d5ac514ba8a559d915454144c58cbb8524a095a53853859c8682255128c11236ad2579a216910e29d9d054ad21692bca34354151429a514a51452a26880da639260bb58caf86a93528ac18c3849ac64fd654354144cbf3f45448a9090609361fca7084af62a228a1fca0ace2de515311dc1311f4a19675142ca5f4a29514c5095fc21238853c852123f9465783346c81b5410bd8d951c29497545091c454426515052a820a1316a09451a2b68c58a51a2a8a123f99e1460e2131544b19523b85b4ba94d1c458c24cb3947306a89faa08ba821513544545450a29351c44291b2fa3b8d6a89452a44d4fd5ac089a8a5d4af21428ea89faa08fa1822ea3348a8a526c3f8a297f29a524a09fa5381512bca351406d28d51041946a295205488110e2bca3136a8a2a688146548b798b29e898518ac8a31c56b544a1828ca9056aa2898bead6a2853d750a7b0eb29450a79525142a452aa2bea620a333c2b4c2a262942bec28810b195a44c52b824d87f5050931cf5)))
(br 108
(br 122
(k 9 16 0x2be0da474a10710fe5683b85b95144c5194d50419a3883d94f0e62389b0fe1121e45344c48fac617729a3591f15126a988f25684dca59fa2f21948f936608ee5385fc430595512825656329e52b26056b82b296d0cd2daac84d87f5e5770a75347902caca564a6852ca6af229aa8a6a60a4a1422c65440b72a2ba8ee28d411772824549295157cad141051ab28a9313350901fcad151474b70ad29a16611d14aa885691d14a9aa6210f1e48498a53829c42aa22828496e3b82ce544594a29354c4ad1672c6a68534f113129aa5a3a538a89092dd7f14665828ab28cd29a9884b86d1451512da2849ba6a5689899a8482cc5685999aa293514129ea6a3e2a22c6b982ea9897753d4b474f71091631092a256a822c615a84abe29a1324951d08514666852cd3b16849455dcb196715f296a792e1412e68498e358449450368f24c92515116d2eaa58a09252a2afa123b95a14a24a5a8282b183ba9656a1222cb317929e15a4745f11d2d42c6bb9514942a257cad0da849963f8545251324242c644c84a8ab985456d19a5350f01fc5f10a2123495a15a22c5399aa096e14e15a8488b14d23a29a5242de3b88498eaf8928f718ea595a2583689a9512922122beb5ade514ad14f474a68be15929a5089292a29ccd1c4cf)
(br 123
(k 8 13 0x544b2a625dc2dd4d151534b29632a252cc526a5381f2a296329ab98292544a698a538d55a579032ebba8a51d730a295129d695ac1fc5485b46296552c32e628d55a4cb53c0c8ad252c6b53c4595a03b932a88a129c214b34741512d659a3a5489880e65387f2cc4ea8a4d41fc458a7a965a51d314a504a98a13a4c5752f2544b695a1632cc5b97a9a85b9310ad12aa28c988b16e9aa1a1511fc62840ad22b20c515a5ba8ab9a3a1694742b4509774d415ab89590bb95a275352ca2965a43f88b474c52942622945996905a4cb966b895a6285b8598b48b9966a28b196529e9898a868a59510c505698a2954514f0b362d515a51d0b68cb8b352c7daee0cb52ca0a629a8e6848534ad08495a29c29a8f90923a38aa2166548214514b4b16459410c5916274a72dccd)
(k 9 14 0x449692d4a883f93a05690d47c971250772d45344e98a5393614523a53a2616953c6682d244a4a1315d4a2a2627e14f23eb3aa214d214fd3347713628a4d418aba94544c1c47e99a12a3144e9365397e1252b46a8a50a73342d2539793064d824a5694a1c419abb91305057759ca6a8a7e8a28a293553ca694a4c4a29320ad2944d49529c2debb94d4949b1e43f45487ea2604494e7e94a24a3f4cd0534a28c25295a538a688e90d4c49924a4dac623a4d49285285148e95a5388ea4ab48264bca3a0a547466a4aa6815252a3a5149aa62a898e16714e6699e0fd0fe12a2f452827e5348b12a3899a2f94e00e6a89263884289d0e653c7f14f0fd13a2a5771dc0e2a897714529a7e89b29ccd0629355dc504a893529d092fc09513c5483f8a78eeb388694551c5399a1351c43fa12679f6056ade9a945014f29d3524a56996528b18a28628a15a4a70b794f28a928a49450534a496ec3ad21fca72fc47c534a293f0ad16ab494e0c529cbf26c52a3a02929894e56a6a51428a136b494e8e82741464e98a14f58ca896f2b53517a2b25151502745bb0e458b494e8e97e33d1314111b5d42fcd505396a15129cbf47416eba829d7916d19ea7a9a8a82dc5399e045952518d51412d25ecb72fd45334f9)))
(br 106
(br 123
(k 8 14 0x438b4853c52963282bd96925ccb0a129a109454a695a6389f82b4a38974756929a2d2a0812a22cad42427e8494929a2d57310d29aa090613a25ccb0893ecb702b4848c221a3b8358848eebf98e28a2d4cb0ad2dc1ea9b8fb32e11d1ea53d511343d47d8cb15ab588e9a83e82d25294b2a2849060908731f41f45283e8e6848da4b852853c6d25c2d2a7829483164a31bc27428ab993a2949f90621458c97424145242b98e658c9914b0c392eb4a9e3b85a5771450ee06b1163783589728a3ba9e528594b495928a5441dc3592e5289096917712ea28fa8481ac970b494512ea78ee5c8b981f551177515090a28fa22d6b052ad21375ecb48d60d63ba9e5797614d484a289710622c22c25445a12b48fb2dcc5)
(k 9 15 0x8792a438c514b2a210941caf04b88713656a8a1514245a4a79452bd251450a195ea3a9a1632a24b812e4284b96a3889b2bd1d32c0a7a3a38ad211d136b4aa24d42a2534b4a3a44cfd0a6856abe5ec878e214a1352d252a126283265a55127e5351d2267e8ee14d15ab49350fb3f45342b56909294a424c511d2e69a8a09732de7e8eebb829e8e9255a4514a6856969475510a68a78a2a4a3b94a62847d450ceaa21a2a6813222d851a2b9a8a8e9fab386891319a4d44d50941cbf035a3a53458c58d3503591f58c4956f5445654d23eb188e94d57c47c9294d50c47d350c120eb784b90908e94d1ac790428d60fa2651f295511dc2dea195129444a8a29e9a84b858d45135564345512942b29a9513051d07d2f21251a235b7e2a2c1a9abf8a18224d129ea69510a51450512947d11292853d5f2a28ead24d8a79510a533447c4b88917d17d61425ca3ad2a88bb856ad2a1a8a17f26d3515126a494a78a395a066af627ca78fa4d8ac9452a268a9a388b986b11d26414158ca893214158cb526c514112a6a3a689fa6383e82654d14d2154504b8da848514c52125184b843ca28fa12e51d4d2bcf1012ebb8b358d410a0aeaa694929e059a824747d0ad19a92826a3595a848389a2a882ea2c6509fa26aa28b18af54541056aa251ca49451451635454129e3e828a22479182b7a4a14a12e29495060ac61822cd6f0795449b424770c128a2cc11d4f0474a693678854489089514fd3442a27894519a1e220e544cd07d3056f49429e47ca392e2944f82b93684afe182224344fd0972dca331cf5))
(br 103
(k 9 18 0x2d44a83046596a84820cb52bc1323049723a534f50af0359320d65194a14d2bc06b2647d5d4f510d0564b3aea514b09322151d2e427e8e85352523a7a90d32c19a928a689f95929e5a8cd4341a2214a50b91a25aa3a0a7aeaa59093d55f012e3586393268a3a0852e4cd11d08529e6582951d344f55442941092142d4994742650d2e45343684294d29e3e8b5197434cb4d47f057ad6ba88b18258ca784599a534f514d19a9285159728e4c4344514a729429ccd43414eac853a965846943d44a8855ec2eeba868ab25aac61962c225c539a2a2a3a14d3d4335250a52ea32c6689543432c4a9692ce29a53cb492e8eabe09529a1b4f50f524a20e5f85356324a514a794e668368850a70a7344a50a50a72549299a0d15ecf547551032c4a96a0f212e3044594e254f51f44954d0514a729432cb50368fa2d45d8a52551d1630a730232d45435351c429a9285842f99614d24aa785e4995144a9350b39325f94a13257a1a0fa0be2a25346b2940371f4b532c04c8eeb394a5f84c81dc9910a3e92a8e95215153cb188494a0f72945ca8a262544a485d4712c217525ccb4d42bc47c58ccb973424975142e6848b096953ca2a4a3e822c9294612553c988a294f1454947d2bc7aa9a11f26a5184b92510628e59c4194624a65828d4d26a16aac853ca396a988564b514aa28e257854825ccb14628e4d4ac8bba8a3895e14528ca542432cb9434c5)
(k 8 14 0x5784e8bd18a21a474a28fe28a549322ee5194a0a51fcb910e23a2944c94e1253147ea0e5f85a5412ea0bdab24b8baa7e8e827e5aa862a4a8850c9701d56925c50d3f2d50d51441c53c50c9b25c1fc9d1522125148e96a9285fc5e91d25c2bd4d15114d2a5073d4cb057a8a28a13650d092b4544a48a896328a4954d3d400971d5635a54526c8495a2825349281632b56926c146d0a86a294a8685482feb7aa253cac93624a5645fc51a8abb80f64d94a3d54d4742825457514d0545691d49b05a54d224af5148e85357f08928cf53f4c7)))))))))))
(vacT 85)))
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
(vacF 155)
(brp 159
(up
(br 91
(br 117
(br 100
(br 148
(k 8 12 0x16a5d56d3cc66818a5a9095b466aae07d0ca9652ea3eaba6683d98aa683a5650ba8e917e5dd651955d4a6ae62fcb2916bc82e651d7526c51cb2aea2da5d57126c7d02c4b2aea4d8773141365cd653a4b50b796526c2f8770b7ac2535730bbaea2eab0a8ea08c58ca9652fe4d8fa28462b5a18b32ad7822cb119abf8cb0bfa8e2f82b97ec184485c932162334608fa09b18ab796abaaba7e8df82dac3ae22a44a9975945e4c898b1360b297aba8669096b5610498bb594bbaae19a65462a9a40861cbbac2176ab8c1a9ab980febb8cd6b430e62cbfaee33261d655d416d24c4a8ee17c2da62dad69c31428c4a8ee3465f8cb5dd8357525)
(k 9 17 0x51aba7e85b42dacab125940beca8b69671dd753f54103b89b50426c62aba8e82fc8519a34e3645f93612a1640d91dd7519a3e85f8d92842fcc51892ca12a848f359d5d0bf1892cac885f89514632e66aea05f6543b9af18a69cc5b061e63348e98b212b3aa2928a69512125747e8928a08d3a4a3f4d797f60c9332e0429096fd6708489b4959730e2f88483182c83f4592c48b2123f97e0bc8bf142ba9675745745696750416a07d5445b5635d5413f43a4428cd17e30669c5f9365dc4745c4b389da3ad296d18338672ca334e6ac5fada3ca26cbba3a32284b12ae8625a710931232e4db16282b6826d8b346644c18c49bf0ad312cd98b59d95545255bc9d0b2814660cb398aaea327e9092820b3926ab859cab96d3f466aa2306177276b39463345faba1952daa885fabad3819acbb060e7b062e26544990959cc3aa230eae8bec5826c189102518bf3f462c4d99aca85fa121022b45f9412cab6aa22ce0428beb397728c2ce2f99a0691fcbf5756f494b914112a594364c5042aba2d42ce18a3eaba16f5d4b396a8c8c59672f22f23a45dcca8af59d651951472ca5bc655d42de2b4654bba8eba8654cb59c7496aa09fa0b8ade4d82759512a62c654c599a3e8bf062cc39a7505755e42de39832ab7aee5957531413a2e4cb3163145f8cd98b1955445447724c2a26593b3125d82fd3b1a72e2b198b5bd6749561))
(br 108
(k 9 15 0x24a05d4a12d492a7a23a2ba9e8c495117a928e2e889e8aea4ab185f82f55d4941892a29297e2ea2fca3475790f324a7a817a384b196a9e8c50b529a2ce5e86698a92ac20bf0a71360a75d45a97e8e85759116a9ea221d22b45081bca09ca29c529222cec894113629cbf0f207f14e8e942ca8508c19752ce8c98aa68a685345098959d510624a32d4a68a1575250c58bb97e564b3a223d417cb3817ebaaa22ea2d55d2b259d114742b20be2fd5f2d444470aba9e8c488e8bd574322c48de86659547541545255bc2ce6282cec48b39c25aa7a0bf0f2a69772823e459d894956127417a3161f55d1429e8f50b393a2b45e82ca6689d27a888f2285252e45a42e4b0b122f45a45748d16524a3c83c9c21652fcbd5442d4195564b52ea5943165d5895758302744db2a234b52caaf8e10ac96a594bd4f429c508ae95f2d457cb28baaa20bf1511e57956433415a2d5790b5274bf575110c8967624625514942d4372b298959c574285512d2ba8c28ae9a31c4614cb9a32741e579565574741321bc7f09b10a5388b02b48b2ce3f86ccc4ace53ad22ba18928c2643a8631365fa3a508654c58c1aea6055f0ba93229db306294e2ea6157918b0bf2ce8ea4aa88f20b3aa20a3544a7312c386295f13618a519895748d5350d)
(br 112
(k 7 12 0x1ca13d21c3f48e87e8b38fe51dbb1d442a1ac282baac90913227ab790e729420a72827e857cb0b0a14aa89950a75342bd414349e8f2094aba9c862c9d1391ca13a3122c4a1575295342a2b396114d14d59cac9775a45a4ab8abaa215917f2ce25589162aea9a50a1a15d55c2d2c5a9a8e98a0c5a7a4348eb0a11d55ca698a21a5344788694d62c534c514d475950b0a9a23aa3a822c20505a72eec595f5752915d4745844a4b09624753d2d4cd)
(br 102
(br 90
(k 8 11 0x9287d18a2e25a459cb6a82222474ba9410f322240ab20b2224159245114655d23c3163a46342045eade51d7550466c2048f6556516511aac8ac8c3aca588549591d2204bd4f417aa0854919444b2a4ab0855cafb5e62c126408913142544d8282b08bec587c849902292ae91e2e651ce921c13c69c2f8bf62c494e908123c62ac69484747913d3a45b5590a08b158415d2c5292b2ba817c49a52af834ab4a8e574ac8b49572eaafa3a438574b4a222f40bec5a822ea5742be2f4a3941695691975651d1c50d)
(k 9 13 0x2c23f4a684ea3a12614c444b094d2742ce9e97214d11ece98b18a94b0e2ce2c65fc9b0af85f04898aa69634a48c8fa1296840b94458512ac584ea3a314a75745748c8c598b232ae862d83545112ca5c826c79ae2594316d2a225c8bbad223a8cabab78b29912e65b423c2e2d397762c62aba14e2dad084a88f62c5a4c5535290cb1990a75dca688f62c3323429d977444a696559c62ac29282cab089328ecea524d85f12529a538b90a6b065745858723c584b99473a416369d6f1252e4534c292558567504474475a72ee5cc2b45e8f913a1754f4b959c628b09594342ce8896123223a2c2b38fe2b24a4525775a48c82c9722f48eace16947494a1a29a6294eae8bb9672ca47423ad38314ad2c6bb8594bb8ba97ab0ace2e24a4b29631672325dca8a3ab78fe1a32cab79730b2a224a46dd4d60cb18ae4ecb89655bcbb9610870874745ea1a4a41163498a53a4a0b3aa258c810c213a26c2b85f15a58d6f1632ee116b38868e92ce5cc3096316122d6f1fc15d5849d1722ee59c2a44595a8694ea097e1a52a2b08ba8baaa208f316948a4ac2a68ce87c83e575695671a515927c5d4f962d3d13d2b286a2208891eb790d4742ce62d611510b2ac24a54d0b091e2c2b385859d2ceca85454d62d3d1612cabaa525a4a898b4351110d2ce3f4ab94d4758711d2ca29a584ba8ca11ece8b2a1a5b413a2e494aea58458494a9ab982c6d38b0ace5dc7f14d2c22e48694e5684348eb4a0a72cebb8ce90d654fd2daa3a8210e1672042e6ca88d35a94b4a314a8894a9a1ad584a69650812e62b8b28b0aee2cab18b296318332e5448109f136b9b2aba82ce9d977584b2860529535a11750bbb4ab08505a553432ab894d282a8b16888a094d04382cae218a79aa2b78595514351d49479))
(k 9 16 0xb296d24a094a8e5182742ba51959212245291fcbf2f44945947a846a4a3f42a472a7ada8928fd1cac48728c55741d29e82d4f5504494464a11325dc5faba2ba929ca8880bf395751faa08aea4a15d5653d2f49d0ae9ca15d2da728fd4642f259cb68772d42ba4c8ac96d5e4ac96d2f5753127281e474aea7ea8217a3945c4b49593125a8e94f41912ced3aea1a52da5e8c557432a5d4bd18aa8a4a4082ce3a4bd4f417e544b697a29a62a4a1d27e813257cbb2d46291e27a3149285a859d252fcbd2756105d45893d2d4f50a695d1fa5898a0b52b24393d17e16a15d5bcbf0f2bc8c539424a5a85a89d24a504e51fa7485085a89e94243822ca70fe1751fab787f2be5097e092aea57cb508d0992be51cb539458cfd3a4bd4a41e42f49e8fd3a458822c630be5f89e8b10aeaee1623a56312559c8d0f213a58c2ce929165f8fe2824f5472e45749282d5590b52c4c5177302564624bb8b51470feb38b399716aac90e07f5bcbf3944a45a4728995042beb994d0af96a5358960450509179282425593a404c89117cb509d0fe5090e1412a4494ba93a1526048d1592be51cbb9412d4e90504470be4e815abb8c63f815223916264a72fcbd434cb)))))
(br 121
(br 108
(k 8 11 0x2b2474ab1595841261d228266b0628c2be498a389e2b2425832ad990ac97f3349e8ac909146a3ac211d57ca899a3a5df2fe1ea17c9e97f51d6f26c16724d5d474175574f55042ce8ea4a081335594542cedf8b3b2e8e86fd1d494ab6640c9a2aac85955924ac8bbe064d15634ba965565975bc3346289b2ba16a424ab1722be59cc4a4a0b3a82669fab0aee29a0b3334b3a4a0f5504334b3a3a189565151610c899a59d5d28292ade03c96626d2515d15d282928669674756f274146498a384756524acb8ae093495610628e92ce5e48308eace59ade19715c9f1671d228c5f2e53b)
(br 112
(k 9 14 0x2c49e96708b06587359c5f0472fe4dbde0f50cdace2cd5d50459d1d4ec77c565975dc23aab96b0acafe2ccdd85cc5f21db30bf95f2d60bfad62fadedb8bf8628a31dc47b4e0648b528245946cba760731563b84a4b79424345f2bc504518599970a0a1a2f99a3a421a2acae82fade8aab2bb8fe0b54542128686556727a7e88694d27a8a81facaa52bb8d21fa2123156d2ba2128a94902d459ad26455d0793453d169142a696213d5b4f90950cd362312b4b0a3d42ceae859d895b4fd5054705f0e926c518434a31fa3d45a95e0b3aba584a3504fd21a2da435155dc1728a8f509d03e8b51e4a11d22f83a53b15e479a600be55ace5aa3a1672de5849e96a7e89496f3d4869a20be1594549e94d3a42ac4f4e916905cc89504c94349b05744aaba5058529a45a765dc254ab177324b33340e6bb93b13b28c15622d5d0589894348ea1257819a60cae8f529a59c8b2bc8f07f08ead29d9660a6a2a748b695d2ee146326bb8f951c1222d4aba2a43451b2eac86689116a22a33486aeec1936628ae11e13d68c9b0564a3afe2d2af8bfb262c25659b0b116a3e58326def068d5f2d62baab99a16968c65d572d6ac82d55f4f5db0534a09925188e94116121acd96b59c2545a88694d2c4a0ab214123a534791922d4cd4ec4e49483e9390b0adaa09fa2ce332584c6ab28a864cd19566451d0a1192634654325091a29491d0955050d5dc93)
(br 116
(k 6 8 0x2822c28a86d5694950d2823145e93d13d13d51cb59413355909d0b52a28691505ca2a2d29294d324504a685a55f494cd4ec2d4bb82f4504b2a1abb8fe169172b28c29655042b252a2a1695452533509)
(br 104
(k 9 14 0x7e8f50fd0ac97eb499a2d457c60cb0b221064346351d565772ce16620c5f8b10cdabab382d50d5653b1592fe23a3d55d18319355c5fc5990d5a4cd05657f2ac9490d2d45643f48eb2211d5655716d19b32eac8c4abe4dbb60b39934743d4928c8967474b96642ce2ce594d599a92ac21670cd2ceaea4a9482bab28598b54a4a099a16a2ca20c1ccc54a5091673221112d5594750d5dc2b29c8fd15d2a25b459d654742bab3a4a1fa18a644b3a4ab08312aea4a948575772fe1976eccdace09119a2a242aca1523347e8a3495910ab99a0be518b55650d4ec9305faae16a33597059459541434444b88dd96758410259aba9299a12617c4b997093051abac1991495091252b20b365cb38b38be5c8335650b488d28c674cd5b5293d42ce65c32eac9672ad9905aab2b78548cd1592d50d475770b999a3768e83d4b305f59cb918d19a5b49293d4a426c4784747919a2fa1a13d33431a1cc2fa9ab48b533484a5205fc47a4ab499a3f4b902d4389361cc4599a13684a1ac1b6617e322bb95f2ce17e10d2fcbfab259de70fd09298916acdaba31a2d45b4f5564336598ae9eac8ade24a19a474644fd5945656f0b3b1a3343356d24a948545912ce31a2d559435974ec5713d0af9a52d42decead23065fd0d29a32a2342cc62afe17c61cb9bb62821ccb529a29ab48fd23c59cc197f17db35b40c5106b48b2a822d50d5dccd0b11460a33156d0a36542b228d655450913d1775bc05fccd6756d29ab4a527a87e94d0c4aba534146565655450d4ed47)
(k 8 12 0xfe51c9e9965a8bd08697a454b915d16a2dea0861ca395e1471fa478a385f2b45fb66b688a96702b56109317e5bd5d5050d5dccd0b90d196b2fe5dd693350d1fc15e5dcab97215e0bc97e5aaee869260be3365ac3465e4b52fd775bd1d02f92651c0bb96aac95765c5ac930282b38c390e47b662bcbba8e948b38b38c63262f88f05f5dd6f3d40a12d59716f126b38a3886ab228e65d671dc2de5a8bd0504991691fa5c9ea2f5670b511d49459d410cb9ea1fca39166691e0b9047492b4ee1860b3639ade11d2d4474bd10d334932fd3b)))))
(br 105
(br 122
(k 9 15 0xae862c2324eaeeaeade16d2d45e8e50478b32f462cb56d42cc509973164b8505b351d2915f3165dcb48af95d3f45b4bbaae5c83855d1392826e42ca9caee5c8598bb31624c8585e90b1262ec216a6902f089296b1fa55c2f54d6d42ee64cfd29aa3a5215d3f492adeb38b785a9695ac32ac68d196b4a4574b94e411a72a9a23a21668cbba52abab22c6574192ae858c5e9faa0ade2d255cb91570ab91e5a45995a0bc8be5a97a0993954d0c5ad2534fd4a428251d692ae2ba28ea09fa6a85c8d52ca2ea51cab8abaca9486a82edb32d662d5f4e40bd1aa7eaea51d4115718b5a47e88590a19542d8d0a39823f4d55340812d2a09252cab78708c92825c8a09791691692ed393555d59c6556f252234728aa354344810d50d55dd5d1391fc2529c96a17229a9483055d2826aad223a2f2574d51750e55352955d5925428262c24a504bb97f2922f9aa3e856519165494a6857cbaaca9482da94aae7c941022557122929472ba504d523c0ba916b5a5249425218b575413f45b49106497215a51d291aab490a0ab8fd29d290ae9faa0aee08587f14eda8ad4a415ab595d3558d2cc1815945ad6d24a9495d2322ba2ea3f4a6a824941fa55cb4ada49455c51d695d5292141415d5690b5a527eaee024d4d32ab4a4a16a30e5adb532a49456a52c6ace6685a95d1391fa5acae83f966af832ac6a723655915903e48ea4a5ad5f1395658b2e45aca395d2b22b2c58acac6b7862cb1a7252431658db55a458cd903346cabeb4a4a0d9564c88af95916762d69574d5053b1658c16a5d449563029d8b5ad8723c2d665cc391a598538a911a1a2495690892d5676d43169c8a6b622ea2b29c8b5a9ac68fd20430eaf86cd8759c970af0d56cd474a53d)
(br 112
(br 158
(k 8 14 0x57d6d3025891d0b52c21325085d8b096f64c5859b59c3450d2bc08f584b516129ab48af10e0b53a4598af51d6114e65c584aea1abf8b69710b32c2c3abe0d296aca95d0c9a52b685a8e50b08e658b02b3b662de07c8be3f82f9bb0b09624394eb5831a2c56b2fe11c930b088a9f24756b0c6ad6584b4a9a53b0e13910eafb2e34a1bcb0817c93354354b098d2d2364f904394e58acec58c68f916258419762d1d1aaca8c099316f5fc1692c48e94ec5ad657563)
(k 9 16 0x59a3a4340af244ababa06f5bc499fa6a8a08a68b194d504b33942766054d4542ba5fcb595729ac68a48b22c617c23a6888e8d55742928e96a47b5e0b09fa538584930932b429aa091529c7d0504a76347e84990e0fd29c3f4a08b524d871491fa5b4a096965c8f62c0d558429d5d4a41a55ad695442d2b085dd69575414341220e67eade2ae14d654b092a1222ae584955748a94e2d210eaba8e28e14d2c4bb9491494756b0951caae84a8e55047f2cccd062d6916a9485da7216a5a45c849b16a082d4b4a7255c439392ae4982fad658a723f9576fc31a5a4aba525d82ee94a22a384ed115bd5d3946243163558928e0bb95ea3858caf16162d6f5754105a9852c21ad2e42e4c5b7eae8fe0955742e4b0b0a53a7214758457c169655b351d6d0a097762ca0966324b18c912ac596329dbf0b1b120b362cd3a82b785ddb3326a3aba949fa0c4adaaf82c4ad312b0862d69192ae8b58a73025b55100fe29cb4b16ae9fa0bc9faca98906558b5bd5d5854143431616162cfd5442daaf8c6ac29ca2a2c232a4345fcca9695858b0c59472558918b0a72c24a814e7eb2a21a4a46c9ca42a82166284316635293344a9aa0a128e7e8cd13b2c662cd50ae9422ba3fa2a2822645998b394b1535670791b216a17ca11112feb78579762ae5fd4718b141354b7821d6706a9422e47706aace1bf62c9496f5dc5f0b7a824784e4b78fe5fc55cbfa8e59aba728394b105d8d95ac2855d3554d04a8a12f4668b11aa2ce23c624aeb1616d1626a9425a81266aaba6ca2a1155dc574b118b08b2de2ed6b0b48fa5bc5daba6a941435590a89aa16b5644c8b54544e4a885a4c6a828683f55145585095282023d6b58c9d9aa5d947534e9))
(k 9 15 0x13d1f49d1561324f468862cf92d632ec4a4a2ee2ce5dcd5162ae8574bb9890f2b38b79652fc588ba84997e6c865d6d5a54105bc8690e5a82d2ae93d5bc23d8b0b5434a109308f12a5a891344316b585e96d1621753549c8fa18b4e4d15a417a5742f90a1aa2f5773643444caae5cab229a3165fca396f162ae8b594d24ab682c68896b29aa09250d108c94958c525772b4444a69411632ee5052905dd1162d19292ae922c68c58b105dd6f5ac11eb59aa0afaeeaea223e8a688695d29a889a20913545046aac692ad21a22b2594a687f10eb6824cd15dc1812ea94a4ab1aae668498b31690af92612557d6f0ae96abb97ed682b44a4b79662547f1972de508ad29a3547912a2f862c5348692979c932de5f812a2c45d9423b95e12924c2d24a47f2cccd0929aa2ba654b2a522baa0972b385bc8695e21a62cb78be2820fe51c912de598d103549490d24c599225f84c8a09aa2c4b95653b3942828693d04a4fd22a2169ead65040fd1fcb1495630454b790b62c5aad631aa085a53d1692ae4585696a06aaeacb8baac2a08b298d28292ac62b215a51cb516516a3f5415dccd0b7ad61615a47ea822ca928928594928a8ade534571252eca39aa488bc96524a2822f2594928fecb8a085444cad6505651412d292ade51cb94ece9)))
(br 95
(br 116
(k 8 14 0x26cb524a668ac9512d205949b624b529a29a929aa24a1792c65ada7534d94ec292d99772c633a334594a891a8a8a8a4a1b3316a8a1a8489e87eac60b51a32d292aee58ccd1411511b25950d15145457d254ec2d25450d0c6ab28a8bb96317a5c4a8a4a84ade0b495a3f451ac25dd4124a66828d0d0a3495091772121774948494158c5e4a092522c62ca32e4504928a092533462d0915f13d58da705a8fd5942c2a0a1a495776ac43472915092941365630bbad61773f541177494cd0a89654348a9254ec434595254256f1fc5ac21a45ab250405693d58c8b2eeb585d4b2ac6a099a4250b)
(k 9 16 0x15931459d3d28214e0b5274b5b1605a52526cc5abe1952d6c5aa2b7a3a10d27a574d10d908f189141312d39429287e85f0fd1912d29e8ae68ac61772da5bcb3055c9b354a68c696958c09160c434935a412632a8696f5a51105fcb318d342b3aba31529282bba4a0a6902575691462d24a45a56f5dcd1334122634b48d95745441b2635595e43556d2fed3820d5d59c10d20c494ab2445c84a4b694d2829299a3f859c5045a93a2ba9486255d2b25450d60c21aac95109b19aaeade2ba594b49512b215d282c599b59c2f25b45e5a7574a682445aca33445ab160a126c68a92c19aa2b8159634d5244574a69b2016529574b290d35452589282284ae9653549490d26cb5066a522be8685b55d10655c614c6abe59cd5494574ac8cd1692b23162ce4686e56d2be869222ba434b9354d124d3b02eeaea4a3152931615f594a09262d2564a09655bc69c3165e55d2ca565772ce0346d09895dcc1963574644c196757d2515f16d2522d2aeb162cc12a13d8b2c609e59b06b585993b13617c5b4c4ac6ab92616369cc989caee141252c5991166b58c999b09d89b5e5a30d3abe4a59155c2be168afa52b38316b592608d102b68c586358b69c28d67136ae8b207928c6c96613611a254b315f2ba54579435830d909520cb1827446922122ae8469b25585657f26d6f15cd5424e5))
(br 116
(k 8 12 0x869152d6335572d25045aab221a15f2f47f2168485949285da1a2924958142421aa085a94176c306435652de455095649b06c8fe264a08949490cb85f4a4a496a2de4347ea820ab1665a55f2829299a115634e100d55a56f57d250ac9572ca524d545457cac8b49615050d4257709d15631a5847e91613d4a4b514d05a575204b99faa086a85dcc69734a47f0c68c6aeab28b89755056f4943f49e86c8fd494a084f44e8d9132b594142c3f42ca9493927ab58cb8cd504504c48b99675dc58a4a3f97206aa9a4f40fcc89773128aad6504e116f0afaca625250c496f3551542563)
(br 112
(k 9 16 0xa6886ac251c504a68fd1470fe5599a28e434b58a14f451c2ecac94211d29a668b13149e85a464d572ec50456583162a385656f1692dac194e868a683c96159c588868b694d21a438b387f1429e8b16c44f53d32a5b4a091d2c242567066a3a534c5195161424a68b0a8286ad20b7ace688b7947504fd2bdef167047916b482823c85c82e55d284b159c7f0b1066956b3a8e05893d23aaf8ebae65d8ac93d29c9b0504b921ab39ab14110d4259708e959274a70a696111d2da7eace5645a4b08624c3ada7ea7aa384f4b49574a48697643bb622a3f4b484e872969434a11470fd274729562da4545b4a0a1a1aa3f4cd84a4e522a354ab34eae8f20558b7942ae9ca4545acab9694342222645046c9aaae85b5574545741aaae94755c264d9434795642ba284434bf8de5d8a90fe0fe3f4274868fd5bcaf2c422a57559053a1a1fa3555d4a4435410574a494e5bd6b11558410eb38b33f4ab335770b3aba1ca9e8b397f35e65d8d1151674f4a08cd3645745ad3d2827e87a8a69410a091e65cab3342ba156c6a2a3d45854d5649e8ac91d0cc8a1192df96f5744e48a91d4243f48e94d1eaa0ace3f85882826a8d95743142c4b091ea686c95d45459d3d1e4648949425d8b38b399a22a5747e9415bc13a7e8f519a52462a520853f433458a2a4f56129d63)
(k 9 13 0x1770c52de354a096158ccd1411722742deb1a7a18723c2d2364bb1595bd6315e1492be5756912215d244282b79473f4af13a588bb8a6a821229282f8af2ee136a092958cbb9595bc478b320ccd354439ea0d39aabb89d2da434d39aa5bc55c8696f26c5756356458c2d65050d0b695f5dcb1abaac9721652823e47f21615d5bc2ca55d810b35dd293d4654cbbb65dd292de0d38fea095d2deb182d665cafa525bcbd4256715715d454ae99d5acb69755bc2ee42d5d11a5342345a95d17933ad28c688d65d654a42de57cbb8b52ce5785ad572e50d5648703f96659c17f344b5ad22bd5916f18d16560459cb58b358d293d53d0ae9362ba58cb38bba161671675bd630929412ea9490d5dc7f63426cbb8574a49aa5342eeae925212948f216513634492a5246aae2ba424929c30af2ea314505470af136294bb0a08fa2c65dca0a4a4247f4a42ea4d87f0c52ea57d770bb0fe5dc830bba8e2225d50b2ad0d1252fe2d64449295e24a5ad775bd69334e5)))))))
(br 171
(br 93
(k 9 14 0x869d6276698dd0335251ba534869d20ae03ed6d5dc4fa4ab0868d6505a4baada575772ca92a5275992474031ada0c5634b6ac24a4eb49424a949ca3748e9f218969c18292aea165544595253345e4928af9894e42ca5b4590439952beb293b312b0aa25c85c86085c9895751d0549793ad4d0c49d60d3ad643a3a4ed514345b4c4862859c629f2b68528932da2345b4d318abb99a2ba5b53b08d16d11a2da324a90573159f0a931219262aea75a527682948e95f13c2445349d95f3348e88e23c2f8d3847abe3b81256cd7726c4744a4334e923abb87663c1d29d8768fb2f2634a8a9e3b89d874a9e3ec9729428c4d88c87d91a3399a1512da458a30fb26c4ecb194f1dc2da5450d2ce3ec972e5a718c0494a88eed3a9e528de12253419ccd1723b49f1511512645a54d0acb2a2b27484e4b49513a42725a9ca03c98a9c9513b4a50868d3951534e92453b0e50d30995450d06d21a5456d0b391a7697229a2d4ae8949690b4abe544e94945b41a35dcb693615926d6357c53c57cb6b4ea69f62920f22925848d4a4ed3345451d15cd5)
(br 233
(k 9 16 0x3946a8c696d3e5a707c91d21c3e45b4b49aa2bb1e2ba4348e894969322b682d22b9aa58494a32bb89d9592121da3646988c87dab2232848ac9992d28e88c9652a29d9aa2d25647e89daa286b0a16539a5d5510b49aa4a4ba94d2ba8c8fd64407da32bb99a424574928494cd30a62886aa24653b5859b05e5a51faa788702453b23abc8b6aee15d24a668b6a12b088e23aa8af25b46457715953c1512da4399a768d90d50c5434e518c2e40ae9d977334434cca3a34e334438b28695a7564bb91d2e54f34c06aabad0af25b45e54d2e21512da1aa2e5a53cc15c439caac84c8b2a123ed9126d930928438698c53b472a52bb8bba3a2d21e634d7729aa78534b488496d4a58f0b6ad257d7767c57c7c8dd1111823e4614bb86353b5e4d539410e8685e42d50d26c5b4bc98a6884ed5f05aad22e49b12e6a8a781a22ba1a8e88e85e4b5434b934cf356434c6c8608d5394594af96d094a4abb99a0d53441366a9651f26c85450d3753b09b0bb9aa594e51ba09b354f34259168c1aa6e85e492a522527c857d09272494a68494bcb2263cb39754a4d53943f44e4869293945b45c4a51292ca6691a0873f4b93b5631770cd15c18cbb8848de5e8f900deb68c506b15c4fa4a7c86586b0de27cbd3ac69822228d0d2f46489d1f26e8928a89652e4146b6a520cd91d5c466d4d69d67064a4a151334b90eb172868314eb4a5753b4a707e9d21652a26685dc8732ced02f5251fa7487c9ca4742f26588eaa24e4ed69c0ed4ec3b5770204ed495650604ed544f93343cc76a1205dd25334649da34c6c972b083a55922263ca68798ed5dc2dac8842479b22c799301a36455f3a5255dd650dd069aba2eaa89da3651d4347f)
(k 8 13 0xc95843e4949ca1a6252634fd2a27685dcfb13b1654eca7b1a2924a5772ba729aa1655843ecd52527c85fcb697735418a92951584534b68315a5575293b45706ed3b5fc336b590eb386e85dcc097968c5e45e466d77315a506354f68ccdaa257cf315f1292f47c8d393b5acb195f634cd97f1292bebb9aa72ab22ca53c4547e9250d32b41faca965365771652da57424a5b57733421c6a8b6aee848544929aaa7ad61772ba6690966c25224a534948a79091dcd5394494f958d9113b1632ee5e8f90fd1f23f579191434b38cb0869292f4cd21c0a11cccd1964f9d634c3e4629670bd434dd0b09513ec049b4a94aee27cc519b59ced0669655dc5dcbd1f221a0c5494f907e8cb1b2d38568b09392527e90e27cbd3ac698bb96714d434dd161092ac27d823ada89c929625a72e6b3819a649495843ac5ca1a0c5335295d4ed7eca7)))
(br 179
(br 133
(k 7 11 0x2a20a3435413f42822826c95627a156659f214e53cc93348e9093741325350d0519faa0829ea88a8a828685aa7a5c85a8a690d53c1462b85a96921d41334849d218d544545110c5aea3f54115127a5c816d62cb790a5854106ab7216ab1a7a6682e4b09968485a82e4a316a504aeb3e6345a99a88813243951434175665412ca544b932c0a3624bc8b5574316c6aa26a82e43122b4b90518c1624d56e5510cd504fd474ed)
(br 183
(k 9 18 0x1ba1aa9d838660d512c61b28c8fd19ccd0a78ce2c63f9721da1633646997207e9513b46c8ce6681fa3b46291d324a311e758c60ab10628d4f3cc29ed78e188c96d6e58b1c30bfb9ec5b0666c06c93a7c8ed1aa518564b195e53ccb0ed0b194a2bccb29c79bde0d32c4ae8b69f22f4798455590c1aa22c660d4153ca514f276163354ed13b2c66e8d94741b2748b18733542c6c496d2a2768f3425a71bc3862b2424b6b72c5836525051b9ec5b0623a2124758b66c1a53b4364318d33543b46c8cd23a7e8e958c0fd3b45745b4fd23a649460a0946e9983336799633ac2e48e8a50f31b22ba475111d2ac84947e9b20fd1b2519f61b23747eb62a08dc8c287eb863424759127423a314f30712ac5d9222d47e8a3355a508e95d28cc960c0d636541312a58768d91aa1ca3f4318505b93b48f58d4f1410798ed4956116d1111ba3a4314f345559012928dc33ccc55753b69c3acb1828c4793b60cb99930d558df713b2e664c1413ad9b1194ecc99467d823ad29a14942bad28a895d0c49d2478fd06e91d4447e9460912ac7cca33cd830929561da47ac6d3a9eeb8ae3125b4c19d71ca3261fa768e90ed34415d245111d23f4dd69c29e668888fd1a672858ca79fa2d4699da3ac8f0c4b4e34ec180e53ac66b4ea0aea0cd3e4574a09da698b68849d218353ce51da3062ea3e5a73ad510b2989282a78eb3f4cb0b698969cc98b98af1a64ec6f0544acb4ee183749116a3f474c631a6c98624d1196152544398668fd1ac4760d4f3cc87)
(br 193
(br 106
(k 8 13 0x156e19b30a08a0ab25cc23a7e95f574ab5dc28c7e96912211628d091bc1bcbb1770d08c52be8491d15e37829e768d918caf9263b853c53d7724c07324c7eaee7992e19a18d0a34258b2be276424b498a748fd1092be29e316848bb9092d56950484b166856d2be4686849d4942756d2be848b919a8c8a79fa7282ac499223f45a88e95d2ee4ec6242bcfd53ca33742d2574559592da4243795e2b21412a2574b49fa8e9090af1bc730d8ada282474fd2b257d7709111a1d72bc8498a2d4199474a33f54f3cc57)
(k 9 15 0x1fa1f23f4570eb19a0b115c438eb3948f0eb15f1fa6e818ceb2f43ac7e9da3381f23b46329c5aca087e8d28d95348495d3245728c1255dca799aa898d494b291a2a418a2a54f28c2a2575b310e7ea3a111334929b222228c9c86888e8e229e235511522ee519e63f4dd09295f334e902a28ea9e52821d1d3f4ed07e9da19a15c7e9ca1f229a4f48a9d2394a3023454a223f4e51413a4294669da33b165582e221ca94749e857443a3a08f10e8ea9e7e8ca94f3cc528c93f43cc28cc90f35dd253ac3347e93d3a41d6af8a30eb54417719d5f29e58c5dca78a88cb474873f4ed1b20768ce2322ba7e946bb8b590e16b16b69464b9eafb1607ca2a748929d64746c8494eb0605251e675ada3648d14106cb16475512a439519062d113423aa3651d574a89fad39720eb1b25e88e8cb3b4494302684b49a2798c09da394574b4909344649e632cb5abe0439d65e853cd111d1d66e9e60f33ac849daa891a1b1504a68424b4a822d23946ca9ac48604b4a4a5aca6abe0b498d2ca2051d3cc3ac6c8a72f43ac3ac519ba76aa25483b4648d91d60af1d66e9e63b82acb4a222ee192444a6a9e16553cdd0a32d2759e62b98a06e9922f42bcf353c444648332b29ba3a5413345345e8ca9770990519a2468ae21cf33acfd4342da315b3066abe3f4e9057d6d0a0aba7e8c5334849da2c62b2424b4abe09294d2bc6695d32a425693140bbaba66a4a8c8fd39529))
(br 233
(k 9 17 0x34c15d544ed2ee1bca315c438504504d92f4544af8a099a768ce1d23b43b45e8f93741663acbd3641da2746e8fd18ad38ae7586e8c94242f4cd28c1d6d395f19a2bc378af9510e91fa3b41fa759592124593a4399614d1fa4f4e910919a09db4a504cd15ced2be47ac21960a53a4c908495113215a3643746590e338a33ac57c378970cb21ce92f42741466e8a8996759090519ba529da8682da3f4c91320e91fa6489969ca30cb1920cb2f43349e9f21512ee519927483f4504c969caf875996768339b23182f4e91632b24242a24e8970b696318cb504755f2da5a916768e532c872e424a4e43b47cb4e2b8630a79da07c93a6eaee0758cd0949fabb91a768a786c8334fd3b57715e648ae1ba3b46f28c3ac66cc99da34c3e421ced18c1093b50d252379965389d8eb0cb146bb8d3abe10923a2bcd506711e28ced1bc27a7489e96d19a9486eac218d1d6d38af8d316a478695a72ee16d2e5932e657ccb3b45b4a89691d66490e1d218d1d6d396d2be7682e4578da12e6c9aa06687585c8eb58d25272d3858ca7b4e534ebb267684654f2766a91e029a748a69413b5a753d9328c572ec7982d2a096516a5e8929f22be2122522b8da03b95f34cb915e5a9aa34a57cae8af8d367c334698fe14a0d34449c8ae21cb53b41aa6e86a8bd39434ea789293929ab685358b544ed28c2d2b69a70cf98d69c4e4b0aee698a786988e90934eafb3e125272af8b499133267c9cadabba962ee34a34ab68d8aa2a7b2615e0bca76489a65459b3cc93)
(k 9 15 0x2e606caeeb59460cd27a748d909e9d25ac2be748eb69cb90a7963276c68d91d6b09293e41965a97307f5049c8872be5348f19628d9f1a714d2c2dd84ec4391d69c5359f2eeb5b1a043b4e23db33aced05349d97769c0ae29a37b3e5a48f6cc16a244c686769cbbac65cc5dc1bcbb89e94d2eaaf8ac94d15929a57d7927a2bb3e08e93b57c332af91915d9f0dc91d29a5b54f15f2325b53b69d8d5acd503746cb6e1fa3e475811a558eb1bad28cd3b5bb5dc3340d67e85299a75858ca6b1a3ac7e9ba0fd2ac758f9365a705dd61464584669923e42f4dd1d60cd2c2bb93b0c593a264a69d6769460635a73b56d1d629e3acfd32ca71e6057ad65585b4ab3662da33aee0cfabe34ccb11e03faee23aaf8d33b56b21c29a478bbafe28cb983756527a2769291d0aeaee5cc434a68afa52cf9da1b264ad62fe0af5ad5f069ad65fc53ca35dcd515c1093cd9f0ed0e51da3656b1992c25b466d1928c1a6d299b2be79aee0c5a76bb99b354364f91391ca3345c9dab58c586eac21093b4d50c525249437476a72b68ae8c595d3946ea3236a9d8b0aeedd99b19915d5accda32545d728c1aaaf82124759f57ced33647829aafb3e0434d35dda52a2dd834d7766cf315c2f457c3f8d33b42d457c3e4cd9a67291e05c8996eccdb4a544f321c9303f4ed0fd3743f5b31b21fa19a3f4ed2ac374630ed12973c4649485cb9e4986e8c65187e86e8c665aee21a3f4699730d366c8729de7)))))
(br 187
(br 51
(br 133
(k 5 6 0x326848cd3a46a8d119ad288e86aa12a48558d54e4ed)
(br 126
(k 8 12 0x129172d39d63a40975054f23a6a8d906e86a8dd294748d953c2da5750d2521da252d3942758355890d5332a08d9475d50e91da0a55054f09c9720cb2f417ab29e6868769a74a4eb23ad480fe29ceb2f45b42e4e90b92debc9613b41e6868ed1666885c9b29285a4b89d63a4b98d92f40a93ed613b52502e5192f476855a3a3555d0549da3cc214b797516f3a4798ed2ac364d50f31d23550d5045d42ccd51631653a427c529e6928a71610a1060d9d332baa820d62cda5574ed4a4cd)
(k 9 15 0x2ea6e8e550447476a925a44343b4d110d3758d1b211d1ba7c8928992524ecd506e9f2538ae91d0e921a24aa799123a62c31aac95d71c1aab195975d935bc244758494e916924a688ac94f21a6e9e63642d2928bca3a374f91b70e7aba179574916c42babf973634524ac95d3642ba435a52c6b49aac193636e68c6dcab0ba9ca19a7682f5091a3335255bc3b4728dd1252ba474911b3356272e998b1ab3a662cfb634474d59d60ab3e42f2494ba95d23a5d8475595bcd504d892b563f84555924ab797a6cb4e0d8b323325a4d29d70b49aa375b768d830b0b4669dab060d2574cd58575251255a5a35bcf357c0334612848d0911465a49b60c15e3354109d1466245e4b4aba929095bc136bc85bd090c196f334b3494166ae8b7b1a8e868cc19362ca54a1a6885d56f05d4bc996a09392f41b33263193b1930de21a5e4b4a4ac18625255bc9b09dab228cb4942435830a49593ecbb1695bc8d354e509499a14a424504a49252c23eccd2343cc424574cd32c7f3b41562f46b16616123a5bcc58d63544248e8d52cc5050d6c4272c58d516f0de5acb30ac9e63046aa1ac69ba24a3946689c8cb0439963f89c8669391ca9291a76834e66a4a2b4434bc9965e83350d092a5234e6ed0d60c1cf2be3591a1fdab3cceb5b4013ab09694956f354d912523a7584e4888b481accd4a5252f424ab79293e41b55a4ac97505998b634495695b58305ad255a4a09595bcd539519)))
(br 83
(k 7 10 0x2e43f4569393742725d8d319a0cd444b503eccd1ccfd3b43e48c8b91fa0cd584594f917a6e88e84956d1fa3ecbd3ac19a928468c93f48494b2344c88e19a15d33529172498574a591d3446f0cd42ced28c0f923a4d9d60eb2123f90b1a676819a3f9da0aea8276ade07eaba6683f46f10e75a525082ba4d8bd3ac0eb5745aa3a424ed434cb)
(br 59
(k 9 15 0x1a6364768758e51dad386c87598a3a43ac990e94ed6106ca4a868758769ca9483f8d9086a76698fd074a521ba3646a8c61f2474769a65d86e8d91922ec598fd0c65746e91d1aa3f4b11f23b4d35bc252748d90e91b2c98f942c172474f924a1da1a6cfa761aab49ca3648e86e8769a6438e39a30b6bced3a761d20ed1aad2989395292ec78cc999b07692934da307e9ca3746a8c91dae3ade10e1d23e49925285856b58374759da1d64748c855893132629f20cd8aeb7855ac209f3ad293244945791d35667cb499b4ec8e8af31453cfd3541ba7c88e8bb0a124a64d0914a4751906254153cfd274d50d59836ac585bb3369291d3ac29e629093743f4e93246304247591d2da6e9da1ba364f903a66acfd1ab336928c6758559ba05846353cfd3a4c91fc172284ed11d3745947e9d28594616d22a5756f0d51dac983948aada474f90212b79aa728ed23a3ac470494859fa1fa7697206ea16b29254240fe7e9d6748504505591ca3b4b921207f216aea3a3ad0d32c3545c915169474584304319aa0b9264d36941aa8e9fa57c1d6769151fa0fd19234d4143443425c4e8912be3f4d50ae9aa4343f4b906a9328e9a649ba60dd0dd2a42bc489690d54247598ad98cf8ccb46afb060b6a5224a3f5613ac3b4dd02848d10913a28cc51fa499aa1253ac21213a758fe658ae9592c26e810924a48abe3f493355a76acf3)
(br 67
(k 9 16 0xcd32434c7e83f4928ad5bcbd39485834d6f0cd42ce9072a4a19a304d30b0929334fd1492c22c26984947f5b4bb01a6ba8cd504aeb1a2d4334fd5bc524b08b919a859da0588c914a2d5293f415a648b797a928172d38b69251595756f2f4e504b1565b52915669cb796124aaf8b78ab3f46990b3b41fc0de2d55d15d31292ade0baa82b785bd5f1ab1fd2907f2aced04947e97a3b47f1591895041415b4af97a3b55d5bce52840b79612ca7699a6983b5650b49723352557c312b794f0a79651da2c4b91563f9fa1da3f50b3a43b4578504e91d63b43707e9893ac34cbd1921a676ade04255f2f4649d2092a125d4b48fd2f4eb1ca2be5b43ad6f356768ab1fc3124d8ed0b09253b56d2ec17916a4c9da564668dd42d0d32c21a68860d4f2c26e8ae91523a075a1a4746eb46c193611d5e48686d56522ae082825650d252e0ba61153a4bc90d10d5742ba86915704c4ade6981b4cd16a4746e8454b92525a42d2575a3296869a60c91593750d1fc2524346e84b85750d3ac6e936d1b060ce9da949610ac9ba3450d0758fe0eb1fddb69dab1ab10d16956456877ceb16a3743748e936aeb4634609b60c26da3326e98d1b8ea7adeb68bc892929594b785050d2deb686590d032cb95e51d19a2520b7992a08b79833563b5293342e51d5b55d10d24a1292cc5750d335610b92c24354f3f4f3)
(k 8 11 0xed42431b2685a1226c8e9aa15d3941ca6296d42485a520ed216358769423a4b90d5574b28b92c2498498aea4a498730c66aa121933545cab27d87685e90b1925c8d383f44718a18c9303198a5d90b3554f07690d1aa1493b5a742ccb10908499634d0d0475914948ea125a50d5b48d1fa0fd2e4579a60911fad38b48699a35b4574fd12cd524c09b344b90fd2be26c1155649b2be2ba7e8ae6a8af89b1fad1b062f247409254a1a3f41095b48d15d3f4d51d205650d1aabc88a9255855f021a469261acd108691a6aada3f5a76acf3)))))
(br 211
(k 9 16 0x635792ead18354d905c9da47ac611e21c0d523c9b10ed183b48f10e1b231ac60a69593547494658c3645287291e132534a315c43a9e01faa09d264a9e0ed34c8f10e15f3a458c259da6581a68e93b57cf31fc0a6979354e514d3b54f09dabe7996324dd30e505b4bfa9e5195f2c66a817abf9632be5c9b211d1fa76857ca783a4bd14f3b44b1fccb21c212c58564b0a76bf82ba5b4bf9aa7286a8b92c2424ed53c931610ae9714749d9595fc19624a3549367d5f3cdab0e51b214f5447e81d22590e6587688e9793ccd11b25c8b193b0e54252914f16d0fd23c2e484874976518c6212474f309d96d1462cc28c5747e972479ca2c6748545090730aeada4da3a798ae6ab060d50b696335432c874744e5091512c228c282544b0896659727685844f5632e4849d2858274469194ec4ecb187ea82564bd0cd212648928cd27a1515bc24a4d8c52ad1d3e4189434cb0fd10a23a504a30329415d4629465bd51364204869965e853d2518a474f90519f22b82f4470a897a5082ea2397a8690e7584e83ac570eb28c1f242ca30a327455b16358b080632749b3245e9462acc50cd0fd1612ea534b18b690e5e9d6869ba3025749c82d51d6c42768893915ac684a4a099a474fd07d84a99223427a544b916d2ba949261514eca78949fa1924a54d15ccd08d0c508e6880fd5c4b6b165bc8d15ceb28c1fa398a50c1aa23f42b9d60a89d628c2acfd15ccd075b1614a869ba3383123194a15d1795445aa1a3348490e0a5212bca9e2a22de1515bc4722c0ec3f446a524346f3accb3b4a7)
(k 8 13 0x2344e93226cf90d10b4a4a4e4b096f2e6518cb3f4bd12527a7c9d60752c45e8ab0c527232cf93743f4316654c08629ba518cb3ac28c65a3a2c2849da378a7853c8e8b962c2d469a1a768fb02f4fd3ac424a78eb1752a229e58d892e65088e909434ed32c870b0a1209d474f90d11692720cb5bcfd2f42de929f215c21a4d90e758d31410fd5449c94d1562725346b0649466286254d0fd504a8a1a6e82d47ea3a2e4668594a08a0ac25354f0a68ae759461723ac1accd0eb3746711d1d62a2534a10eb434cb3b58f)))))))
(vacT 159)))))))))))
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
(up
(br 119
(br 101
(k 8 12 0x29a8e9e25d44c5090a0ac611d5243a55f2c69f83d47d262a596a5441e2a6857cf14fc0a55e49d4747aabe0ad474929e2a884e8f12c216a2741f52515c4c45a92514239a967582949f9be3ac4fc7594b2625a89f85aa3658c4c4509ee468b197d08b1472d44b8bf5042d425d615cc142bb93152dab05685b53f504971615cc142bb93152cb95142d65354514529a4c4ed0b1a9a51ca495133a1d6509314743ac25d454952114514b0b55dc52cc393f1615dceb05742525052a121d67885149fa124b8494849d617938c28ebc91f294df214236a486bc7d23ea29311314fcb547569)
(br 77
(k 9 16 0x252bb9632da30e5dd3f2c266a4a13f30e668974744d458c17730eafa523c53f47429a5a4f12c22ee61d4b0f14fd253ac5dc13764ca5a9e4b8a894f23a46cb1b0e0c3a527591d2c69f9fa1255dc24a6a85cdab14f2c65cb4e074b5692aee4b8b19772d29fa8a11b264688ed0c142416a8ead2a28ed30e544425411455cc4743a8a105c9691ac299a36dc5a4a89352825358757c0b6965705874848e91153c970514a79fa534a51822d21a23b44329ac58848992842d2a28a29694845a5091f453c2d5451c24246b4dc28a4b8c12620cd5045a8ae29a2d26a8ed1ac534b49410fd29ac394747c0ad53c68a8a0a51845c9693f4514989da9082d4a89d60a097d2a2358a13acfd1aa88a9663866866b0e5385c82d45c96957cd383555f2fc13a5345a9123054b31c474d393f11d27e8db0e11d28215129a2a88e912af9450cd28ab998e14131cb483e8b995f62c2a2638b558d1d1732c618b65d695149708dabe514fb0ba87e8274eb28a92b1646d9752c4314d28a58c5345a5451452921d6b296965c684a496d61d4b47c5a45340fa21b16a5861d4d052b165354b3eca70474849455a4fb2e64fca583ed4527ed38c751cdf)
(k 9 13 0x1252a46086e1825042a4ed16b3d42144ea3a6389f07e8b537c13284861d4b27e94a227e9451510b4a9a515631291e25153f4741e2a694513a28a25c12e5289d3c43f4528a15a56313f13a25c58cb68e361c2d2948e35dd4b494bf07ead21095a4584fd23ab4b562a22eab4b0e11d5a5c31bc1fa0b547569514a68162d79fa4254158d871ea2d458cc3a9a5d49a8ba969212a083d4a914a5d44e9875455f0fd2c63044e92104e8d114a2d42945a9122ea509fa88a96639d610910914d61cc5aa21773f46f90916d2f21795a4f14953f28a2222ee5145dca29429282f450a4a2b4a2a12a597e0ad2daa888ead21422546f0544a52125f8a894129a5086f8b51ad5f0142a08b53f51152cc7052a6e28a4847592552c2d211d871871bc304514889694c450a961ab52cc3aee5381e460aee11d1d64c56961c5a4a794537cbf066a420bcad2528ad1422c61d65355157d1d31ce31cc3dc7584c56913148475b0e07e9253ac5281ad211d6609421d652ca2811ca28da14cb113a1476ac4696910cad0530d61aab488e8fd294b937c5a47d87d84a99a212608c384e91b52c27462d4b28e7d94a218928fd28a9f94e0cd49429a5249fb0e8e809d58d250baad258c5b53f475873ac14f494cd0b1b0e75827e7596329ec3a3a7e81b4988a08d5ae653c971d6d382e4974dd452fc8b)))
(br 175
(br 99
(br 77
(k 8 13 0x1813046eac630a1873a46faca908c28eb2d230a3ac37d654845d4788758df6053506bd77594475614a54b1731e229646c26a53d8114f1a290ac62ca1bea790d5d5c11630cd14f58c8db0223a435751790bcaea6f8d129e8a86691f29e3ad216ac1e4214ba8cd1126fad2a685dc4498552c35e5dd1d236c08f10668c3a3ae0862c50a3a535ab48453461c334449be8ead2a48ba82cd0d5a41d6848ba94d3c416a8694d5a47509aa125087a85a47d594614528dd43446d4d3354103acb48dd4242c6bc8a1474bf29e17522a425811a21ea1d28e90922ae08f1644708ee1091d24f88a94d23a4483ad151da5345a51d644bf0ba9ba3028a98553dc70b30df6bc5e4598e92fdb70848d13d4374598c129a768e14dd51)
(k 9 16 0x84aa214a5044b8a92121be424768e22c8454fd29a4748494222a424c395108a975534645510b5524a0b8e59d6510a2d48a9350a91d21c57d1152842955115159c611632ea59c0bf644b097571c454a6acea8890a92175425416ac594848909fa0952ce6f8b5474316a8859cdf535155a4544a081873f46ea96544df0b49fa5d4a8a825f837d5159d111ac22a709090a691534474a9e11d30e3ad512820aa274849a21c25cace0e103ea3a504a7952294dd1d23b8454669d63b42f2758b919a7e88e8a09d62126e8a69da1e23b41c4eb5446b03ad1529a4755159c334e92fcbb0eb0eb1da948e10e123ab08d79794d41328a8ed1671c23d58b0fd1da1c29aac61c11727697917959d1d5447048888e8e15a42d67ea42302a8a920e107a952384d10b2a422a27a8cd1c276b825a54d0bb8dd1d6b29750cd152385690e11eaa888681bceb444fd504b30869822ea8a9510a13d45446bd4f1795dd1d0a8a222a28a9d622a5d4a8886a2222a758a78eb0b32b48a99a29e7a95205b4c3b02ba9510a6b02d5a2a1ba4351105948da824348a896668316a8a2a758605152367a8e214929a5a4a091b3345346e9692361ba8891d54411b5349929e099674c28a78ae29a214a554515384e3))
(br 111
(k 9 13 0x10d1fa4545a48693f2b48b0b492e15a3162e4fd4fc758d623a53cc08585513ac474c588e8eb5344254118b1d69fad25f85456932c0508955a4471f61dc8b0bc9694749290d32c1fa4847585050d2b44f9162a22529f84348e92552c5a475a7ec58a894910d23ab491516a8d936218b494b2a20c124ab499671b2e0b6936fb827eb6ba61d2758fd2fc16a5a4b693622a26a748cb3adc7027e4aace2842c97e1d63f41dc7d95a19a4748a9351cceb1fa5f89f22c604a69212d28ea924fc5349fa52c0a6aa4ada5a54121a27e9f9255a4908ee10d1aab497eb784257522a23a5a48a93f2d490a364d88609f94f1d65789722c474869350b491a9289a92e23a759962b8169474899823ce534a7a2a0bf4748988aa9e4b93f22c5d48a89a93e5345856715126a6445849496d34659d652fceb16f2c22d28e9aa4d54928223a3ad4d042ad225244cc11514549f8ee1151522151d097424454eb2fca7936358a48a891519a468a908aada534455912ea152534b49152ceb29d623a53c548238733ac9f04354d3045a4a6aa2494cb38d87)
(br 95
(k 8 15 0x66866a9a6a8bc8cb1f622c4da3a4346e88e8a9092aeeb78b191309288b1828e8a95344754905d5613354161ce30c38495871253ed77334e9076aa25a48488ab5613aa58a695158c4d44d442581196a88769695242da769355056f1650d11294251d19a2ea594ed4fc4fc4748a9a22964fcd59da2524d5090849ab19a769355041e227484a967daee19a5b4282ba9da5342da534da94a2fa1615e4cb5d42c238dcb3861c6215291c6df9c3356f59a35951d191179322a6a2a0fb2741f6c89e23026a5614d587078a7e1ba3b4a68b2a3aa8ace7589284594f2d214f61cfb35459c61c9f8cd2ccdd0a595127e8e85ca260bbade4fc9f152669da16927e116b199a30a1728a96353ce909ab225044549a8a08e61f64f83ed4d282296545356449d0bb9875942cac38a59f65049f94a17552c970c3969534a094b6d5293acfd)
(k 9 16 0xbb9752823842a25a4e109b91b214dd0a6935384a79d25787e8e90d13ec5684449d25229a3ec849410ad544a494d674748fb61dc7094ad21655049aade58c252a693516526a5b4b4a82524b0b0e8f8b093f151282534f159c6b087876254544b38d608aacec38be26c076ac21da7892e1da4256f54426c545350d13f45bcdd50458d4d27e2d2504a6862c9d0b2b166756f54416a6151d29a0cd205654fdbf41cbb0cd2ea4544548ead22a24d4ba83b43b46f41c7358410a6bd652c20af2eadb96310f0fb2d26b51f61c83a9a1fa0af3ec76a42a48b48b49faa086fd0730e08e90ab49029fa52599d609a9d629e3ad2161c2e42e46eaca1d6a69690b51e25a51d26a4b84747a9d6434474b50f521a27e5ab564444342c275a3ab4829e9290d3a47a8909ba2827591a09d1e275a6a10d0854749aa127095e1690758f5545c30f12a2505630f51613ad4b25c0f158c90a9a524474a6884a4aa5b3e1694944d47aa920f52d4789095042745d99d5456f0b689d3ac5a83859f0851e22d44e9d61785bceb33e5acbb4fd0732c334608214cd1d65440aa2b4cd505870c0aa2b3838445b0e304ba872d812cea89351872cea09762ea2dea094b0b49755dc116b4a9ac395127ce3))))
(br 203
(br 111
(k 9 15 0x16d0849755b50d0cb13666cc38fb47569021286adab4a824d4484a0a9e2e20971c25ca820a33747c89b3020a0adada98164cfb1992e63162e54105791610964c36e199d6519f6b382e44fdaf5044542ead9a7eb98458a31361092ce5189b374759f6b289f832c518de95ecd8459092367d89759c70c6dc1794fcdeb6e75b361467da8e19626c11d21a4595216d23ad89c2e18d98868dd2bc8e98b18b764baa7e67d735a54504b96b5145aca7b0e5043748d89facab9862c6a8e34747e846ce1ae61736c4bc98b1b1316d0a7e47d455a5490a308e9c6cc8a796b5f44fc4489705293f49459d0928c444fd50428a9f9671c625c4fcbe94766c1aabe9652ea5b5875a404756928aa39362bc514849466e828d451692ce8e9f23acfb5442423749f8719453ac6146e826d453ad1f01029493638ceb08d93615e544a3374fb1210334a353ca29093746093f435650a289d2a24691113f2e51f2421f6928b912e434484f91824fc8b11d2921753e4b90fd4441f23044b8eb6f42ea544fb172c293f62c5244fcfd1d62ea5254569c9b135222141684baa1a0a92a23b87e93f2e40be6e8f927e508759962b8a0884a8a8f8508fb1754349f94e518d08484a71462950d0cd1822a4294a88cd28dcb0cb146759c6b68a290d086a4a8e8514b2a1a474e113f3f45947e871a4ac487e8849292ca8683ac86b164252508491a236548e11faa282549f89722c2d4cb058b164da3ad880eb38d2521a17d49486a8a474a908e96521a538a29467e821ab699a0408869291b5148e90926d755a54b)
(k 9 14 0x2a206685c932214e108d87610c0ec8537474a8a0dd2d261c3748d86e8e9515935ac28ac992559d512bc4d41d26e9c21ba2e2384b68b88c09c25b5c351490a9e1c25b41451f4dd4749aa921374546a8519712daa286aa420a29ba7d9875ac62d3f54409faa21f65ad3551413559545434dd0b2a962965c89aa6e2125ac568cd594cd94b204374668ad124474b9514e12ccf70a7aca5a42963dd452d23b448425cb987ca965a5453743b49b5b429e5ac7891a11a5c8b394b28a28ae38e194b53ca30b598721253ca59ba908848474d53c4474515132126e81ba57a8a454929d2b4aa229e5b4c09770f51da3c54b078a965a81d24b97370c1bab682da5995e518b952d454d45144a428a8494e518514a894e2a28393a2d261c0eea29475cc1455b44556951d4b2bce132c11d22a3f48b30e3c56951ca48b689d52c9704fcf15445a4a897d12ea394b41c1b12f2a2ad20519e2a887883f57522ab4a8ec38788b49255140ad1fab4916a392e17109d0865687e8b5205453ec1dc0ec3ed455b4b282da7d969514b305985623e1d996a595e7581ea475492821452da475513ed6b0b296d33ea292130e1f626e8a854a4251822aa8b0e65a9e1155b42f2344ad1aa32c60ad2a581b12746094f5b54b14f24a4d47d8121182c5b7ab6a96cf85456b29e2d2a59ee2962ca4944955128c59492ad2125544494a94858729ce3))
(br 217
(br 126
(k 9 17 0xa8adac3813adaa8a1c261c6e94e0a52faa295eb394f10d24a10aa281f6a099a44c25d45354344514a7a1a2d658c53ca2a1a29e282a2ace5d81655a5452926884fd1319aa09666e82ee4fd452e44fca889f96b515130c39496d49f99a768a6859d4127e535631722a2a7853c9baca58cb585289d0b31f622caf08b1724b82195ab3a8a7497e05a4a2ace58d4137413a709a22a253cb914529e544b182cea094f18410d2cea094a379ba3a4514ed2fc14137470870972444a3a962825d4a286454d2a22e4a2941222d7ac609bb56242c3a9e1da2ea4ddaf58c3747684445c9751adaf52d6505285b50d374788e90bab5e18b37470a6e5b47d1792da5aa8205510d44cdd1c268ad24d8731af0d7ac65d54d2921b75041ba505132da6f4ce965504f559cb18ed5443b47a86149aac670a962c62a270a22070b0ea597222621a524ba8aa226378d12d629a614a289b9671c4e10b2945504e95a4b331c28228aa5831d751870975d5a753c30ea09470fb53c34e4fca6aea34e71da152d6d0b6a8eb4810c172d3b0e23e6397e3425d54b58c9b01ad4f13f29eb68a68a58fb294a769c58cbc85a53f296b68a691553d8705a4b919a5f8294b129d6709494d2a24556d0fb514a7a8e459be0c5936444544908a4a3e0c397e2cca8a825251131ca2a964fc1be0c0b0e358972fc47cd79750df0a48d6d7a226394552d650a89412f2639071be1072ee949454fc4a428a5257530a638af51d690b493f53418b5042658731c78aa22821412fdab06f92e2fc15a5fa4ab482f23595e1be929f6a2ace18e1695145159130a252b697e1512525044a4b3a7e5f89a95117d2ca5d54128a63b5e17e1292ce5f8c71ac4a452cc726cdf58ceb)
(br 154
(k 9 13 0x29a8a9091d6078b0a878ba8be9e218e2d53753c3ac2fc87aea29e0eb2cc98ada84a82b186258529e60437c708bab5a1c23ad815e42ea6043b8df31c8483b46fb0e5a82b5113ad650df0df1aa316758b95d41965a87d9d684832ce11ba3ad155b54b0c3ac651c4dca7861cb35ac644ce8eb30a3c49ba120df53cb5a2a17a3743744ba9e3024c84b98137d1131c30e6bc83ad60e134ebc98558d0f54407752cb9936638bb99638c75aca33a6a4c286c5856b4bc8a590f0c74dca5176b180d6a3b865cc31d375841be5686f9751e2868638df12e274789da09d10a3c4e304bb4e6f91a2962bc9b8df1632d6878b0ae67097230a196be98121e1091a953d7d14b21e1374243b50f5458558cb984c5b92a2605651090b50f737d8129210a12ed89092346e9aa2b4baa82b682e6d591f0dd43541074b566dd37585ed01d6bb8f752c19f2ecf753c33eba9b7302a3ada10f326bb9a736e21ed78df5942bc7b8cf8f71be869b75843dd6b3ed45)
(br 112
(k 9 13 0x14b2c619a1be425290cd196295415a45041be668cb5a45a4a510916a768f55b4504a48524a099a29686ad2296c082c26e8638cb13286a8284831d0f0549320bb38c4c48d98e42861d6932c43c88ace6e8f5545650ad0294df43420e37d293356909bace1ea8791b10f23698aa2a682ce9b96d296638c28df2dab484084c8df172c4a1e1671512657905e56d52cb1863b5620eb49a2065ad2579be53d4d04caa24fc5e54b29e98a2a16135e37837d471493dd730f70eb37d4b21e0f72cd3710d086932d785799f27eb9886a6e18e4dd0f1dc59cb28b08cb18eb98b094f132161274cb52c10a528d610a4d98e29c57a6e0d88d12f229d672e65da1ed5852cb99812da8a84484c98e32c6f9da1962966fa1a5c86f85cdad19a04295e6f8a90a53454d454344538578c7424dd03898e1732965799615213629c8b1966fa1ab4806b59caf3ac11b3748695e0769320ee42ace879760bb1666e9ee29a334294449363acdf3ed45)
(br 168
(br 84
(k 8 14 0x878cd2fc639da0a6a427b815a3b9ab51428aa0ad25f8514ed2fa132a6842ada58d4d1ea45445489acae08584b194f26dab2d2639ba0fb51443ced0a5494165374a698e494335210fb5149b37c37c2ca6e91524ab48f51371bea2858d8726e1e22623d4b359d0f0ed1324c43d4a29312d2d785f8f50b2a263d5371ac0fa529312ec6bcc38455c153c6bd471872d23c43c4b2b5eb38b621e444b331ce30c3ac23c42cc57a0e2d2444c705f8a598e43da712522a595870bf1662ed0758c9f88a86f8c720eb686ad45585470c714d0fb594af1ab14121e3edc362c1daa28424bf15e929e21e25850759ceb)
(k 9 13 0x42492a962ce5f4b093a04549937d6728e718494af3c42bc78ac61eeb5afa3e4854fcdbb46d491b3326e9095042fc2fc538b338d3710924a7da8a18711530eb5afa059ac67ba6e2da1be658b31d6a585954f0f715e37d6b0df59cfb4841256146fac65ac1bed38ad262b68928718df0f91251eac490af285ad4524adc8398970eb1eac49313756743c3ac669091135341be4290910f1a237c2cd0935466a8a16161c9b86f8f10af20e7595a212c4a4a0238bf2bcc59be1ee37cb3a121be92a2ab4858575292c394708a92e8393a2c67882ca6e8ed53c1153ad1152c5356331c1d61326fa963ec9ba422c62c6be858c5b4bf25d3f69c58db728ea083c46e92e2c663a6e3ed4509718e3ac6f824ac39d218e789071beb18c3a7e0c73ac6fa8eb493616728e718ba8b18c3ace929e216530a15a7aa262ea3d50916d13729637d654542ce7a898a362ce8484dd652fa52d156ac1be8aa2263859cbf0b3a1231c972fa07692e788e90c726c29ce34dc1ba8482b567494fb5140f144c9897e15e27ceb0a713e718759111f65984c8f515e3ac538df2223984c56b11524a12e3ac98b563ed672ed0f06f90961498866a9a15a43c5f5090d11f627c344a09652145949fa126e8cd5143ac7b96b0e328a18e759a22da2cea28cd37c5f4c496742515038d4d514848b08b0b0e1bd585673ad255a471))
(k 9 16 0x1095044c438d754347a8435210dd525651654542964fcb39d63d4a7a4a1e26047a8b9aea4542ea605650c8a1e236a5ac6e087a93129e3ac3c42fd0d58c605616ac1be86915092b16584eb5a54d035a84a4aa59811611251ba435410c71613ad4d58c37c182a694931c9f822aa598e758b986fa964dd215944fcba9152ca0c59372b5bd21a928a08789613ad4d5a49b03448498e7a8fb0c7175484514639723eced18728a28aa08534a293f2fd691f60fb274a28e096906e9a28898ea59d62824347d822ab494551c28aa08e3a965a467d7331c52c9f91509d0759f625ca5a1258c9fa8ad3b4236ec582224354b1f65cda71411f6db85cca598ec3894884a8a31d475d4df0ed1ea2925a82d5410d51ba37c9293152c3ad3f4241d6a594d30229698a2a2924341be868d11ee37d412627c9496c437c56b022ce22a86a120f735443ce307c91527ed887b93f6044fd0937cb90eb0579676c5bd1811c62ecf70eb1ba849f6a281d638d875343ed4f0971a7161292cfae61be878176578f721414eb38f737cfb51437c514eb52d2114510d1aa7b83354d28a524a39c613f2969291505f92521eb3a8a75851c8b3420d522caf3160b5504a697314d4fca58a2a8e86838c868429baa694710916a14e3698b0bf2bd4559cdf5a48d0ba8495875a419ab49451ee7d818ea6ac62c65dd4543ce3084941214608a28d1292504ad0a094938c58ca394929663b821a25056907b8af214fb37424ab4870cad0fb42545038d2518eb482b56921e25d4509297e2122bd8721ea0ac61155a47da8e52410f59cb4a8a2ea5a430483a1e94a7e24a2bc2d492ac228e30256a8a11510a5d460b82444c752ceb05d54d2ca1f6a29ba2d459d2518717e28e2d9c61f630a5a43ed4568452c9fb162521113ac9d14d43421aa596914533eb998eba936167534334ba8c114a868ed09f94b29ec38c58af59d2522cdf2a56d)))))
(br 77
(br 111
(k 9 14 0x33eb99512de2d81ac1ad5126ab194f1412d25245f4b4aa2b797e07708891d3adc12e613a2e4608b52246b1850b49d6b68d58a694558cfd47d4b14111d5445043f5690865f8504b497eb7b6e63829a5157329e0b1886528dd1113ad412fc0a8a3ad78704770b29fa2d5113ac6b0e09d68fa962c62d49f8fd2960faa28282b193f28ad783f5b152cb9a3a172a281244449293aa59d65f8a28fd0b91451fa8ea96a78d64b81f6a2ae653ca8828a4d5712c25b4a4b3ea5858cbf1f6c985f87e85b4b51630b95b4fd62d4b4fca769c23aa88375210a88cd6751d2266054901f51d1faa88625912da545691690869fad087e8b52654158c5b44754d16d2362da90a92b987594d26a2da4257514d24ad085b4ba96526a758e1524544594b09f65b45350d0ba8a6ada638b69515bdc70a897d19a638fd58c23494818ee08ee3e8a48b6ac28f85b5613eceb4754b08a9c24245bcb696921a8e8a8a2616d494a491d035a3a949d69f8a596322a22a358a753d8711f21a22a27e4543edb75b4e111526a22a5a463ada8481f623bbe16961c7d94e47d1d0b4a1a61ca58fb169063adae9a3e070af2b482ea4259b5a4a5ada21a4d4c4ac2efb3e05148a9423a59b1352825e54b1613ec1095a4a0b36145584fb11ddf031ca2a96b689494511d31d6947ceb0a0ac210d2da645095a45a410d5b4a2ad2b7ae607ea3a4244358928a3226155118528a8dad25b4fb1450a09455b45b4fd68468c0b55b49a9823e475b628e86e829d6d504304a685f1f23adb15d54b71c11d22aa892161c61cfb53d47)
(br 99
(k 9 17 0x2eaa69492d25145244d4a8ac22f27e91523a4245d48ab0e7582fa7e96a514e95a5470ba9091e2a084d4f123aa8ac61513a4444dd12109ab0eb18748d117561d513c54f08e99f5a4b996d29e0b49d6a396329ec3a3e4b8be9610c99d62a2385875a41692227e81fa6aa08d29355142c2c3aa2b19730b09696bc3742d4748d51ba3856961c5449a94d1ba099504a8b0eb18385872e61da354bb0b49735dc758b09732d2d7a8e278ee0a89752c63597715151daf1510c11466eb0ea782d24d5636bcb781fab4a925ccb194f61c5a45a4a7b3e0fd22ab4b0ea3a3e2d8a28c389958ca78a89452824441ba28a7e9a24256907e945212a083f4d1212b4ac675829a505630d15a4fd26a0d64c5513c41fa2c69aa8211b3f48a88a885544993a41411856311d54458ca295107eac6514a897312dab0992e4ed2fc3445945dccd28aa08b2a9e2ca1091a2ba98b544f50fd0a2a12614a6aa24d4f101495dccd594a79fa534a2884a6a05da8a6e94d1822cc2ea6e8b3425513b44d4b2945165169534a78b191b5143448d9115458b14d28ad08a891b28aa486156313529a248a108954499385370264a0b4e1320993f4b692126a45407d23e5ab0e3451d185c1054515344a0ad22625e416d36a308b53f5410ba9fa454d1444eb11d0891820ba9a25e5693acfd26a13129e4c8d1544f111d26228a23a3d4a28aa11d2a47d07a8f2594b321a6881ac509fa4c46690d236a081f45753cdd04347e8dd1d46691d1e4344a087d0d128c45453ca091f5b4b79633f49d1321312d44c91f46c1a28e86894f45488aa27084b8b329a2c62e56d085146242b682a8599123acfd3345b44c44b93a29ab18b6a425d43850d2363a85b4304988b32fc758758b35d51d16d485513b54b)
(k 9 15 0x18719f14d61d772a21820f126ac394725c708424909463053113a434dd0b7a8a2de9082ed4516a46861d1f52ca394529a86951027a961515bd4715129ec39774c4a33b421a544990a342452c1d4a3274e129c5a46dccf825d5158c9fb5e0f15a59b0dd11f16d23e5a9da115212519c2a5a0e658b30584b296d52d8712e30e0a2adaa392e658a385a4ba95158411d22a4baa2b1878a7ed78b085b56127e212505475a59b0b0a125449f825c5718926ab791f2741f49891f3c42123586f2c225cb352d073ac354868cd1ba2a27485a54b29258429650492ac65849d11d14d2c23ecb4a4a78827e929155a40cd58d412922d29fa520d152ca084954b4447d93ab68235632920fb27478a969a8b19110f129624a32cc0ade1e23353f41c1f64c87d93a2f23a4988fb3c587544eb07683c46eac653c9769c1ba3b56f4dc2d2758ed02964b93f2347d9d63b4850ed1f66aada1d61e2274b91f69aa8a24a2de0d6b1868ad23ecd505ca9609753c1944b8d552d650b329a1513045985991a2e4a6b0eb188e96d145166505b51726256f3b404ba266882c65d89744c66a825994f030e5d89d58d4129e334a2a1a6e8116b199a53c2829f96f2c65a5453a426ab18fb17524a524c2ad216d52c5b41d2c38d15bd511ab58c9d16d16514ac3852ca6ac6525b512e9485a4b78fb27e25d77514eb3f4bf)))
(br 35
(br 154
(k 8 12 0x29e43c758b09495bc61c1e2c3a1e53c9b87587696a17e32cf10eb1be848758bf3f54158c30225d4f03ecf738d8b0b0b0e0bf3c4a0832cd58b371d875bc3c43ed611bd302b7a8e758c583856134e4dd6305993138c44cdf10726262ceb5bd0f08eafa5bc2c64597e2cc30262c59ade58ceb3f55109b859ade5acf728e21ebb9b71311d65dc4ba8214e25cf117712eb99962ee29c60428cad13729cf738dab08b1664686f92e3ada70eb0a737c2e6b789732d470658a7166be8374cb14e2cc4ba827b82a4e34dc32c7bca796d23e7b8eb28ded067cf72cc2d6cf9b72ee7182bcdd1f26f8eb3ed45)
(br 126
(k 8 14 0x37858d414a42de51cb3837a82e181bcb3116cd81025988644ca3b0e0f15442243a86b086a29f657844c2ce4b8a75148e859cb4a3a6a8cd05953f2c6899da29e29e669d24583eccd0a2a26334dd0cd23a5147d9da59825c5bc58c6f1ba59c888fb275510b49e2504be915252a68ba9655240d15a4a08fb5dc08b3c4a0b561792824948b5a413a2242195e7dacea29d65f81870e19b7514fb59ca395e0a8ace58c9d16327e368949525f81b5671cceb061ca38d6568358a296213f282e18d64956728eb48759f657858c58ca4a5229e4fcd514d4358705a47da8a578b4a3a06b23ea29d6b397e1451f669c6d0b398721a62d694fca722c1122858716929a28a53cb1167374a714d29e5151f14f33614d3347091d61c3aca886dcad14e67d453ed4728cdf)
(br 112
(k 8 11 0x5cc514a2ad2544813ed1d15128a374a6a2a1472a28e91508d1322b54542416a37941084a8a1095a47da3a2a253434487a8a8a95e75828a569161694fc3994e2d24542d29f8eb22a458732bc454454a110d0893dcad05154d584848b529ca337c04e95aa28b5aa25185345a51d22a519ee087969594cd13a0b62644581e44ea3a43ca3514a738c2caa89151512ca3d414637ca70585472eecd95ea2a8214d4542bcbb88a9495b5455cc2ca84828cdd0df435450215452bd155a4cb)
(br 168
(k 9 14 0xf126e24a3d43d48a99623a3d48a9ee24a454df71c38c6f93762c22a71a9e19a504b08fb0454a32b45f89f38c11d24a3ecad2fc5183169295a2127a95e789d628e29c15a374af1beb38474b31672bc5fb6e0ad1ba28e29ccb2bc69c15e7d856a82375672fdab51422c598a306ea6228a4546ea265f8df0d3ac6166454519075bc1e292892ac215e6eace75a1e23a3a415aa29131673168e9be17e27c518df38c28a5b52506aaf259ceb316354fb5146a8952261aa9f9be4951d6e42d69286f83eceb1bea292509f12e32c578b33551d58438e6a828d150ad1aa28c9737c2fa3c48e9612b4eb4241cc27c2f4a2942658848fb2d6344b30ba9851672de37cb5a8ae388a96130a514eb0df1f65ad8b28cdd5a458c9b8d127e056a8a768f12fc20e2050f1a709295a4c4494c0a0eb7878878b0e5153f0fb0a29da494f11691f68e892a0eb397e1ba2c227478ace1e2c39471acad182579d6068a4a4e87da8a12128a7687c96947408e9d64e9a213a62d3f4948b08128cdf14529a4948a81152fd8b59cc09473ac16716b5f54529a6e861cbe93253d154c443c539ea1451ea538dd22a0dd61cbf44ce32a40b59464fd45374354504dd0989ee3361eac395ee391318758ccb0e90a09da5a47da8a08b44c98a1e5f8116c3ad216922c9b85b0cd24a3d58709e5387a8a7a2a16629c3ecc594f28d1d3dc30e6e9150f13165acf50bf14e89a1e7186687da3a45435e3e444cdd212a08db9f6a28c58d494f2dac385154f0db946b59f6908d696b167424c591319a30e59d1d5a429d0f37c1e25858734e23a23a4c49d1e22cab08578a316683ade30e9f8719450cd23a38a6c4dc98935a92ac20af23a6f88eb0e15e7d9ba0ad146a28f14256714530a454374848df30e5784b9af41d473ac8d)
(k 9 17 0xc38fb1a258c51ca0ad64fc5f8a48c296524ab08a69490d127e5793a07a8d65683b541125534a497e28cf13ac3024fc9d10911321286827e5349d3aca7a4a2425a44289d12a8e91621a0dd4351d1d6519be282524a69810b4975534a491544ca78f503aa1a3d48aa6271821a2149f9ee598ed0a115a282169514a0a1e2924fd871f635840885344a49453024fc9d12528a9484fc8ab0e13ab391628a169514a4ade1255a53f1ccbf14621216951d1327e23a504a696524ab0816ab48fb21451a8a1073348e8f51da9496675828a4949f93ab384949d27e27e94b0e51c42466890925212514ba93f13f29c8114d2124fc75a52145374a6a1a5182d25690a1021454a49f93a9289096917327ea289f929494cd1da19a5a4608754348b37c1255a54116918717eb1a9a21aa394908b2c65d54538c58ca394f27e14f2925a8f56041bea694f4541baa496307584a4df1c6b291561cb1a9a908252345411eecd86fae61be878b18b59ee14684837c718eb0f725dc31671eecd8e386f8eb69cdb97ea0824a758e31beb3a1e11529a4249f9beb9bda1d615ede8374df42437cf73ed4506a8689ee6e8a38214668b515aa090924aa28a29254a4eb0d116330e3dd4124a7185349f94961c28aa68a2a927b821a92a9a2c64fc1ac9f8976c49284b8ad4254559c2e60d89462fb86e3823acda1a61c8fb3e27e424c39153ad4737d692356d)))))
(br 259
(br 126
(k 8 14 0x61c2ca3354d28ab4aee2eea7852c57a3e0de52d073ac4543b51d057aeea289f9d60d526e5994f1692a26a96653c869760f14745bc789d635b961773a46e8eb075ad2a48c3a9a28aa7822ced1ba04e8f11ad873ad4b6d43c4a691329e0a6a1a899ba3a43ec5a4f13ad890e946cbf0a8ad261c2a2a097e0a92d228413a5454116a888d6a5853cdd09d3a430eb28a49515bc29243ce12825156b15153c6b2ec51853587061d695242fc344768e14dd515bc1da5fad619f35ec39690f5304a8a965998e04ea9675852d4d14b4fca70a4ade13a1426389f52c29ca32c653c2c653d4d22a4fc8b61cdf)
(br 112
(k 8 13 0x5240cd5dc9b95e15e2e6a6a1ea28c394f5443746888e9721454c45c8c89373a47714e2d24242d25445f46cfb08a94d2a29b94b1f62e5452645a426aa59492d50717310929a544fb26e519667b887857859a3e15eb08a6a52c385a4a590f2bd073ac2d25045a54b2125446b0e90b90a8945344a914a4282a44e8b9214454e91dcbb0a69ba53c5445c9694c4544a794529a5094611528a545370a89462a24ca965998e09a91518e359d60a5a8a43ca722c594a29351ee519be09a93aa591b0434a35949aa120af52ca7a2a1664fc08494ea597328577514cb)
(br 154
(k 8 14 0xdd53c5350f1d65bc1e2c393706f96a3ac2ec658a73c43ad0950443d4d58c5c4b18eb0df29e11d2d478b5a23a2e4988f21ba2927594aba8a79794542ee2cc770b51466a8df02fc9d1f62cd6d3ad0905396a0768d65f8cb1667585e49d142182868b937d8152c2821962cd4b5bc322a596361c1ba4c56f29e30e26eb794b2cc6f8c58ce9613164456f3acc71f629e62c4dcb314f1d67d875a62518604eb1ea1d62e5130dd1e298a1ea88504b59ba37c7594a2ec598849421667b8284d51d29b8a70768df7bc3dd6d23e3aca30c71be3aca90df0658b352cf70f74dc7591af68b187482ecdd28cc70bb8a71bc3dc57a9665b561be5c80f75b44e97651843cb99762fcd51d237c5d4eb3ed45)
(k 9 15 0x24a524584a4b3a1da434c0aea1251ea4746ea964fca4aca0a7a426e8b490f11d28cdf1632c209d1bec596152ceb53414b2925998e3ec274638a310f296598fb08794b41c638fb34424aa094527e0d64ea225a4388929825144447d9452d242a965f9d61ea594b4852cb796128a3b96909d1667d90a1692fc5da0e28a21a7b8879073ac52ca294f0bb1a2a698e519ba1752746e8a598e2d419a9090f28a2948b0dd1ee14b5346e94527e539466f82e4454cb1f67b80f9355452fc514608a5a42659da17751421ab98fb10d2ccf71871765f81e42bd2113aa291532cdd0a297e3ec5154b024a5f8af2754b1695049fb0e2c25341a24e8b352d073ac4fc23aa58b1a9a1ba3acb4a8253c1ba909695258714d29e116a58fb3dcdf2356d1250bf0b3182639da26e1132d65994f31c5f8a288a96562ca784c48d90a3047d1452c6a69766e85bc990f13124c4704888fb26451b0e1da2ea43c2ed2517451a0e7585349d23a6046389090f28a458a337c32c32ca11d216126e398d52cc087976839d629c61cdf04e9813aca79452fc6b0584cb4944dc7d8b95943c4b08f526ea6b1222a5947a87ba8a9887b8bf26e8d91a30e53c18b1f66ead2137374b33dc51437474ad25f80fab490f22c519be2123b4b598b2264441ba5b476ade5d94f04c4dd1663b9466385a4a5ade444222b68b6ade3c45d56161c166b087a9253c5073ac58420478946514cb1c551))))
(br 101
(k 8 11 0x21a5aa9610d3dc3ac6fa8ea28758df1ba8a8534a2ae658ca787590752d2109294530e758a09ba05a91551d1f147434df5a42d2788d5053ad22fd451870e93c43c5890a29423a45987aa96a383c4ed4c48d5441eea7858d4129251c37c788599daa596a03e8b352d6f2c20ae191544a4ade1663c54b61c3c5473ac37c2bc1beb791a6ad471af2de16d234d58b352cf751535059a1227ea285bcb0a6a4e9695445949aa1217223e52d9f2c6a6a1a53d1561c169435150a7059a9653caf5154710922a2a258c22ab796152c9d41ce1)
(br 93
(k 8 15 0x3c45349f9d628252458c86931534dd0688c394518e598fb3ac85214b32624348a94510f13f2825150d2625188a9455a4514fb37414127e7594f61c83829a5258729e28a7d9ba7b91ab685385f90f26e5984c94f3a41ba5994d0fa4088491d1da3ec53ce96241bab490f1f618e2ea78b0e988354b30fb624375312343ec1f4494b32624541e28496141c639d629a53c7d828a42a6241c408fa6e952a887d87d1722ea424a89632cc05f90f20463ade598fb3ac58c226b7898a9e58d5122a1f62cc4dca3514dd014a3b9e2b184548998ea889ba8a74a6a23a5140b497e61cb31d2a4844c6e85f9d6598759453a5515bc02cd51282b7a6e0b30dd16286a82535872fd63058c579ba3127497e15e7da9e7e85bd0f0514a889e9b83a5512121153a4b993a3b98e1d20b53a4770b99462649b9667b85194e33e61c0771122e4f75154f3ece1)
(k 9 14 0x9f8ee5785149093f5cc534a894543c10d51d691821c25148e9c72c6a693f52c534a8867ca552cfb29c3b44fcdf29e1155b4a4898aa209fa1a545132628782c68ea9a4540a7194f1624fd61c21e3f4ed1453a4a7a6e5f8544b69ba1822a43b4cd43c5b4375133f43a50728a226424a28a2a6a226604a29fa9b88994b28a1872d67e8a93d42a44248e89916d2d6cfb822e4ed13115128a9a8a29fa7485a4b9b0e15e5454b0a6951604a29094dce131c0c728aa0883ad2b790f29626a545351c2544b68a496d7043f5695bc5a45b5410cd1daa3888a966387a9251631027ea52c382c2a5b0e7d9d626a13728a58d5116b1f69a89f84249898e58c9907a91d31cb08fb26e429526e822a474c70a5a3a5a8474b9adea29322d22965aa0e709ee5982d56122a2c25450916128a16914d292b6b3eb989bade4fcdd02949a8c39c216b2a51f37415129a8a9c2304544a49ba508ee17321e0f561d4b67c2a25358721e1512eab6952768c3876982544fd1c2a5b8e4dcb331c35e4fda70549ba2841bae394f17c29a9a92514b3ec5350d29c584a494f29a4d51f27ec383758714d292515730545c717d6f18753c9f9ee6f82ccaf16d2ca8f93f047c47c92ada40966b79073aca3)))))))))))
(vacT 193))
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
(up
(br 77
(br 111
(k 9 13 0x1731132e6a69612a223a14684a961135045148dae611d1dd4b1ac5a42e662a3a67c1cceb2262c64fc3bda70a693f2928e91346c6b23e23a1615349494158ca493f169544a0a124742a2504d958c898a58314a920423aa5941274eb0eb4fd6f11513f22a5a858daf2260d69f9b228c2a42dab78899815849d14b4a4eb69c7761c19f514bca1228a7d9b317c9f818a849795a434a8e8628a8a3a4d5093eceb77c1455a5df47c58445439886945505690b4ade2de2fae60609855bd5108491d28ab7ad27db8e0fb0a28b6a12efb3e5cc5b4b795e5447da8a2e65bc1827d94b6c51d115425c717c1616dc2856f5a423a5b484b8e0a3065315092f2ef8b0b4ea581e4a311d1fa548c13eceb0dc5e4508ce8e92f2a290917947423ab48a596977c8da3e4ba8e26a1696048d951534274284fd29a51d151632d25d4528b481f59d30a294dd04916f3f5155442a24b9695244545ec39a3c8af67c54ad22d22d2bd9faa6a2618204bb7a929755a49a825d851ba16912451a2aa88434dd5044549aa8e8488697931625c4546e825d4d1133757b2c65bc4ba2aea8a51a214d1ba44d610492123f454ac6d0bda0a8965344529ba15ea69f608b21218a89b3e22a314869811ba29489baa22a294c08a90d9af6898bc9493f5a10fd2f6116b78cf979322322e38579515bd473456951537)
(br 119
(k 8 14 0x3ad253043b4a286089096928a74a4abb850476b522825094f17329e5152505e9294948e91b61c1855454f13528a495630bd252a097369c9709708e9455cd7713f13f29a9296926214d47498a36c394e0fd51430509145385372ec3ac749310989e25d88e8514bb0b48b528a5daf228a2d4e94957714546c5151f1d48e8759691b2d48608d9284514ba9691452ec2ba4a1aa16a3d55f2a2584a7a4a7885e8e611d2d4b494d2428db0e29e23a5349892528ab185a83c5633ac6c9455042ee535455cda725c0d528abc85a5451455854b6dc16a6ab0e23a9fa8e15f2964b8584b4b6e4fd4741ccb09ba0e5dc2d2848a71d60e683b0e11d24a355074fcbf)
(br 95
(k 7 13 0x17718228a53cb19ba059adea29da04a9122942244a9b27884354518a6e84957709897728d873b4a70a69251fa788424a31fa768e914b29a2965d4c0ac20c524a0bd3c44eb5a6054b2bc534b491514d12514a2754158c181584a31612354b61c534494f10810fd23a4946b4a53f16526a524b084754b2a276827535234d689513a294c0aa24fd090628a106290235a969289482a2c28fd24a4e8ba1ba4d5615056f3ad07)
(k 9 15 0x374494e904854f28a3f4dd09a8e2264e14dc0e177c5147684e951384515cb5bd370524a2ade2f9255dca716914508db0e5dced0b4a622eea29d24b83754f14d1e28f85a8e11ba4845a4bb0b49ba45416a748be2b8ee1415a4a286e91516a4945709a94d23a494a29e229a3745a9d24baee28a11a314548a7969454e1031479514b492117d2d4e951caf0a2a62125514a691b3645449f92511211a474a692e112689e228a09761d2102fa625dcb514738e5444c54f07524abb946768b48dd21a1ba2950916518a3d4529b20f24242a4752a2a29c2538354d916a1822d4ed0d92d21352a46cac2212949153844944d4a69aa1462d4ed3c50732c5bca3810952c5728c58c1e54713522ac39964b813a7494d11aa78658fd47c3c44946e91553c948628dd22a2743b028d612742344954d23a274f10b29d2948ae1ba2da27494a964fc13a5a8dd52424a5a8f51baa0ade3b8a29411ab222a7853d5f296bf89489d29a474c51ba3d43c44e8ea455a91450a59f65056f284252a684ea824fc7d8e389493f15d4b494775dc2feb494f0a29290a3424bcad226a3d47ea82cd8b089d08e8fd5a52961c424a084e9452522125056f1dc29aa291d0dba8ab68a2ac28f97f52d472bc1e2c393f0c517a2d42d4495633c4504a49474a497060a5224a4245445a9251cc24a61d6914158d2925cb303b0544a0ad2b185847ea8210212526a4e8dd644b0aa216a3f48e8dd5256f61c292b78212e3ad21095a56f51d9b0d697a2127a8c500ad6f11d24ab09464e87a94d09d494f152caf41ceb))))
(br 81
(br 189
(k 9 14 0xa69be2cc25c37c2d26fa6e2d27b8be528a687b8c736476a621ee1791f6efa8e6f8a39ee2f82ccc71be39861ca394d37c5995e8e84dd4528e52d091370ee3dc14e4dc7315e59828a6594e10d5a44dd4d22a6f85351d22a7b8be7083ecdd24a2ce494a50a494d28a6e8f12ce3b5310788ed31c7d8f70dd1f657a3a0dd1ee3b54528e1daa5a120c394e14b514af32c7b8212504b3262d48455692844dca0ace639c2bb817c5285851d29a454e13dc14a115374e10e11adaf12e6382ee59d453844b8355450e195e1aa529ba7b87b97712e789961da3745286e95e5fa9e131544274628629654a54b145169282a48628b68ed2fd4b29ebb85858716147ca795125c5a45b4c09315442fc628a8868868aa24eade18718a8e8ed0d496d425255842c29298129a5dc989e2a5a0e16d2a28483149d11d2da454a2ad28f86dd692de838c285b5855445b4c2894a3a454a2ad2fb828ab4af21664f8b6894951212b49beef828a5b5c32bd4f51ceb)
(br 231
(k 9 16 0x16d18a54451c7ba8a30229630a455515b429c878f7514e107194e2a2524a2854507504b598e2a27b9ea29629629670a8a2c259ca38495ad5ad514243743dc3dca39be1ba51c5142c9bea891a28e29cfd08aa8e1dc098a82b3a8a28e8a9963dce106394b3d47d8424b5a8a31c7d9c25985bce141caf0638539eeb998728e0a743429c6fb4e29a29c37c5395ea3a9627e0b99ba7ba8a61d6b0b314b18a2bd1d0c28dd5b509029cb352c0d151c8796b374a6a8a70ac2cf87b82fced52cb38f10f70f738c544dd1670b9a9a7b8c720e8e84d4c70c52a27ba8a52859ca72e659c7dada4d54516b1675047daa252d090d7859d4d292544a916b2de9a98e2de3dcb38a738cf507b9aa1ee6e828a2f9ee6f95e14e0585c70756bd452deb996731ca590705451d5bca6813a5da7e515733dce162c0fb514ba887a7e28a3545f82046894e1dce352d6d076a8a0ed5ccc3a3a053a8a46ccb18e708a093530e35e709c6084a6a3147ea9692870863a0e62d0f5944d44951d07dada4950903ece321ea29c2b080c71da7e8214af04295e639c2b987e8e1504504768cb1c6878fb515675dc5445447ea8a1c658490b0e0e318e2fd455040e35dc7094ea58a886bc989bac386ea825d82ecf715e7da9e1312daa89410f50f12525489496d3145bd3552ca7814218a929415bcaf29e0a51ba3584a4a29422da584a7a4a62852d2528a38d352fd7709487352c970358fb17c18a254fb30e238314508a0894ada585f71dc18aa58a0b36e394f2bc4ba8e252141316a8ade0b697e1dc40ade29a3b4316928ed5b418a6bcc5aa28e981584534a89351fa78a962c22842f2a59415454741ceb)
(br 35
(k 9 16 0x838f71be18e0a73149a9eecf861c9f97e31c5e4f75dca7818a7b9aa0a393767c5f1671675a45449aa6e8a85cd4d2ce8e93f37c07da8a3ca6a3f429e628a29fa4284dca39770df1f6a68a8932a28a695128a5ac9fa3a53c8d374af0a689aa8a53c53d510a28e3aa2a692929e428a8935254c70a6ada0af59cb5aa213f5359f0a4b125b49aaee6587b8c588514f2355116f29e5dd3538cf50b284fcbf1beb3a8a53c53d8914127e0a20b335476a52a2ada28a51d3516b1661664c4af0c70b320eb393f62ca7aa2848315452824d41ba3b47aa925449ab0e15129ac3a7e53c05b5092a2e982a2b4a12505c770c5059b2bc5a4b08545c766cc3836e545452de4a4c53ecdf51c6dc5249a8a0a8e5456f0929415bc2d2628c390f5b5294fd073ac32c1e442915212638df1153dc2925b48a94d5a46148e8f50df2125ad15544534638a711507bb86b496f5b451cb5865b865bd51514af08a9315454f08b35228a7185cd450639fa2f22d4c3a3ab4a920b55b49a85b5453756105f37c578a71a261c71ad216d5144dcc3ad2b98538f74fd4d29ecf82a2584a78d78e64a843d452a25a48106e8d64298e09fb5eb48fb38c1ee9f8b48b6a8a18a2044aaa28a9bec5816522ab4a9a5241672144a90f1ad4529e6382bd452365bc879963025a49a88da8a454e35dc21e23a4d587282b794f16904e98a7d80a12056913ae19872bd47023a3f5692ca94a7e5bd073ace1)
(k 9 15 0x98aa22a2524a2ade1c2a58539311514dc2dea88e13dc5f0e141c4fc384c726e14b61c7b93f2bc2922e6a2ada29a708384e30b494b37c718ee29a7bb0e22a15ea28a5a123d53717d9f03850d262a58718708eed7831d310d78c537498aa218e29d2161c1872ec384e331da70434a52fc2843b98e2bd370a2b5e4dc4d46bd656aca889892161cf753c5a4a89410709423153f0a111f2da548c552ca782a25fade05b48d29a5f8772742da5f902a5a0e7586288a8f728453ada21aa29c20a8a82638f718a7a8a893714e51ca5a122d65a43b55110718e29c7bada98829cc728e0ee7b8a38a709b9eea886f9fa14e708be11d37418ab68a5969534e141caf0708e30df29638c578eec384d48aa961ea2bd4d35e6382d261ce329c424df06098e23a4c4a71cc29c658df2bd4708ea9218a38414eb9adaa689aac27bb3e2962e61511c29a8e11eaa59c62a24d46b6bcc70709be2bc538c74dc5a4524a89352922fb6ed785145b4709513ec5f5bc2425a54d28ab9814d38d696bc53a7e7b85383455126a584951351da5fa0ec582ea2fa584b284ab02a8b5e638b09652da1af37498aa2c386bc3dcfb514c3b3e14e12a1c28a93131c9ba96a783b5810f12949f853d2511d1eaa6843d652d2d298a13f3646e86e90225243c5f8bb3147182bc7a94e41c718485871f67b91ab681ea5098e28a474bf3f40a718e6c81dcbf0a131cd506089d294e352c1c61652f271a3a43ca51ea1aa3b50915ea2a6a0a114e53cf721e10729c8788a90928a6e8b488ab0215e2754d284c70d928a29e8a9c615e28a28aa598729ccb385770a11f6314284af0c096d23aa8949189181544b6a9653c2961493149aade5f8314a09355bcaf5dc1c2314af51c770a896d2bc1514249295ea5843cb2a529f84754b24a2a232cbf5bd073ae07))))
(br 89
(br 99
(k 9 15 0x7a9420811d250897154528115264a6b0e1ba3b5413aca90505092a21735bd4514d4549903c915264e93840e12269b8344f522687aa22d6212cf87e8548fd1da87870a6eb1a8a29a1c22265ad35226689792d658cfd1d6a28e396b2c643c316709132129b8eb5444729607e8709dab19795343b4bca961ea384b18ea9b72ce5351d5455f5fc3b46a8689094544555f05a88547415a4b8853d40ba4b890915282428c10afa3a3b4454429ba4c9d6548132a0ac62d68798726eb1aa21d2a58b190f73c2d68eabe151294899090af96a758e2089a82424a11312124c8eb11d350b5aa230e0fab1a822a2749490a8a6a4a46bca1112b196735e535b35454129252cf523a0c39af58d4105d35e1512ea8eaf65fd4b3acfd1150504a5ac67e91522402aaca4d4fd5043f45aa9642452ca6a2a4c9c2e08758758e223a548a885255f0971420f24289952ceb3f42544c9c28882bcdd22a29aaf88a8429ba5485042cea09ba89828a5449734420eb6949504eb23a7e8a281d4434a494a7e91221a4749538569)
(k 9 14 0x3985aa2626a545090a715e1ba3b43b48d2e65394b21ebfa8a14e948b788559ca3a8a177515090a893528a524c5364d53d444c54424a628a3a6aa28a29294c4af3a416928a848a28408733747a952073314529b25384d509050445ad24250d1b4079584a894b51c1a2425735fc5044588917727c14e51d7b2ceb7ad2a295e7081c23b49929c28a3f48d10a13226e59cfd38459c9b9d2579f60ee04aa6a608384a29325d8b50869c23047329ce304558726a5bc9f8b0a8e3b85a98710f1cc2ea2d460abe16d1fab29690b557d3f4a5070a09962644248d02d445996a3ad23ec0e2c3851471132a38214c51ea18abb87aa8e3f4534a387e8e1152a0a0e24a5216a2a27a91514516a315770bd1ea11a3a435a965fc3144745e94d21474ad2a38b68b6a827e921534a49471512920d626abda9611aa0ade24a4d46282a5255a4a8ac283902578628a910923457d7f1255a40b5212a38628b557d071cc11a5fd471fa69c47c570e6a28a2947145242bd8505632d216328a5a84c9dabd9522d230ea594928e628fd0baa9a524a08484b48fd47d870b49632eaa694941d5f4a4973ac1453a4af07336454828a7495e58c1d6b687598a57c718748d52bc52ca09090b6a965245ec2bd6d514fb14528228a92818a429d684ad2b7aee0e34c4898234a690a10a314990468a5544e30b69da949d6c38ee0535252825ece92bc3b46ca26425370e91523645ecaf8a49515a4a08578b78e6b089f8a6ad21523f5414a4eb41cbf))
(br 69
(br 95
(k 6 9 0x5a437c7495e0c55a47183b4a93c48a853d5112558c8a93a758a786f8e909f8a92a26f8e9514af59c29a9a8fd18a748df51458c5345f44c514af8c142537)
(br 93
(k 7 10 0x12e0a69d2384771421dce11aa4fc4bace1453a5372bc29453cb182151d1dc474e161c21453462a9e425373bc294a68a288a8b53842850917c5cc4b8748b49453845f14d4dcaf0528869f66ac1c2629516bc4ba8a1154dd2153cf7)
(k 9 15 0x758a38d614a384314569471cc51ceb3bc898d99512263d4a7877a8e0bc96917c9b8ef2b423a454e1224f738c17c628b193f04698a788ee2f247c1793f48aad25084283845e4c388e42ad262a8e0c51692b5371aa0a29fa9b8ae1092c644c16967d136cd371674fc71ceb11c169514fd29a1151fa435370a2a6e7481c2429fa3588a90d3dca105149b90a7e90d14a6887e8869094843dd450c58a6b8e7b96726e09487359c971454dc474a29eed9ad2568be29a4fc1aa4341eed9a8a568c55a442418a468e15a42ce7093509f91a4a44b98aa28da08d097314a88d9a6ea28548c5475211d63b9be5785fca58776cca78a299f14153c9f9633bc758534e110d44c75858ca791a474eb27e7881c2b4921534a593f434af023a549d653cf10a50b54c4589c67781aa3b8572bc1aa5288d9ea3acef15f29e8f92ec38568a508695a2a513151169242384748f110caf29e1d210d5a4e115c14a878b6945504364788475512da3b54544ca7889abe090ac65a54d2a21be3a476a8a18a2bb664bace04ba8a1524d4629e214166c11a474f161ceb052a8a14b5151508aada22aa688aa1a3c9c25785cca58b12bc6cc2c4af5a4454b485a45f5145a59f384011d691ccad14a2f8af4741150a91628e98a295693acdf030eb4898a422fb660bca3a5145aad27594f3bd470a515208491d2d4ef1522f82d4a6a6a314af0a494b2a28e90911553c6cc2a5c70b524252ca895e53c7770414b53c9f98a29e2e68e9de17153cb096f4d5ab0d994a1415147a8b996d2d68e8e623a1152a26fa8a4c4af12122aa791a15e474294848c4851d0d2524fc718d55b51d05e54d2928e9decf85793114b0a3af25ac731510c537caf4742bd096cd693dccb)))
(br 93
(br 87
(k 9 15 0x46951594c128a06b59c514a7a6e428a294f14e0a217b514a7a9a9b9fa25c2843b8b4877cf1af6a285a410f3746b514851dd771452ce6e93517b5348513214514a4d4a11127ea6e1fa14527452932538428a091a16922a51487aee141235671dc2ce43d4529ccb3840468fa125234c525ccb08912e689e20c51f43147e843204504a894527e4287089d18a29e18a454a6a623858704e98a28a9a843d4522a70aee3b81baa892153c1027e88aa6a2ee1dccfaf6a287e94529a4d4e14dc1ba388a798a4b9d207111a1e235a9e2824940c55352558c544a6a7e22aa78ee0d61295346e93514f282292b79422c2514514a68a2ada169514c54a52521e3baee7582f8a78214e117d45242242e788e8a28a911d3845f1875dd7b046ad2085374468d514f2a262a4226a0e12745dcdd11a7d8c516d5cd45051484a6a2a4708be30ebbaf62982c6c3937212bd8b993748438e2e62f69bb3e6dc775142a2bd8428e951418aa286eaa2535213ec29a3049b9ba18a6a8e10e13a56910cf7)
(br 83
(k 7 9 0xe324a1113755161c1ba5286e94d3853713129a3741ba3ea121e24dc6e94a4b86ad4530ebb85dd350ed2a47e838c6ca6a1ba7e94a1455bd353b47b8dd42452881112659450aa4e8a52645a8fd3845f0c51fa18a3f47d14a28a0c3a7e8eaa226e43d3538c43c2753518a3f412e3f47d2343b9da13521221a6c99623a424a68628a55449904309d224fd38513)
(k 9 16 0x29e429ba5281c26e90a29a454e927422a141384dd2144d4385153a4a106a93a2841a5130c50a68aa0e961cc52744a409d18a9291561c63a9a549d61e24543a41c68e80fd5137471152428c50a294d29e282544a7b0e7591a5297e0e10a2937214c52845a830e4fc5f21460829e929d2214eb2742a29a94d0f11c64a43c4a287889fa8aa68a69454a57714f4dd251291c653c29a544e329ec38c7474a53bc1528e945282534284115214e12740b51c4709122ca504a88a0ac64294a2f83751d0a282357b2a2d78765281ba849510a6a6e8a90a70a9e7b83c5131d61ba1d63a4768dd1c43741f428a5a4e91ba898a79d6359fa6382958711d1dc26e9a8be7b8514789b22ee544a69a2282494bb88d93713a2f89294558c18a9b8f130e27463a9e528628a299623a494d14245145442758728ab181b84a4a15dca8858494beec3abe1a724a282bb878b0eb189a8a68fd26abb9510c51eb4758757c3b01e2e5b0ea89452ee10a1e24cac6199d67792e33e4245454f15129e524a685b5b34fceb0a78eb61c434768dd42475a825156f05a54d5b4af8c54fc10957d9f30e778a28a6b8e87aee0af9d6252b491b06155128aa7b4e15f29e529091d6bb9de4b81d67e82823e9fa6e83f47d03eaa22a2389d616a454a294f384e91ac2142a25a47d10a264e10eb14d28abf8a894553c7138c29e214a507eb562a2514b7afe5a4eb2fcc716517b24aa69510bd95131c7796506ea42afa9e0b49452a28798722a2f88aa9e708bb85f09718ea7a120a2a121153a45f8dd07e8d550484ad263af689a6e1c61dc4d4548ef09a8ef514a52121d20a89ba84915214274993845f3dc9f)))
(br 101
(br 83
(k 8 12 0x2647a8be14f16a3c89e18a2523b82a2988c53d45291a5ec970869ba0792a4849c25783b4971820daa69ea434226494f125c294b52341823650d13116a21e609c626278a6a21a7088d9290970690fa899e205f434e12a45b08126a4345348d9ea07a91a6c8c113511b28a7a9526e8ed0b482353f33ea2952708514dd109384af02d4a2ace4345148e9b27885a9da10213161c9a8f52a4e144c4304c9b212e7684c8dd2a43b425d450dd29a6c84256f16343c1e4975fc365114d415128a4c95205350720499112294d938473)
(br 79
(k 8 16 0x21a3c4572bc1c67587186e10f0708f22f8eb15caf12c504a68a69623a41ea424a69aa374869623a4af262d98474849aa2820a51e4578c15350d67c5bc789d62182950d1aa53c5b0a593f10c2d2c3852ca2892454af075ad29290f15c16c3ac431412124d48a94524a5790f5bc71aee18a2bc2bcd5098aa25a49f9e246c11d5a4a29de25246c67d7f14124a61d6915d770f522629444c2a44b15c5dc89886d392e03d51b21a4546d0f51c23565a4e9162a28314e9484af1b228a6f85b4bb9691d6c38239be23a4540eb2a4709511dc3ac5aca8a8a484bd91a5fc3856915c21ac396b282b795e1be7788630e37c5b51c3145783d4d935415ebb87685449fabe7a9d61513d4628ed44cf112114d5a457d3f4a507)
(br 75
(br 119
(k 7 15 0x1450f15343554928acf8f11aaa693f28ab18788d95dca795a2f4524a296a29e0fa568a11522f4730a2886314364a912528a5a9ea28a28a5a54b1610bd5449a85a9695049f94558c2c6a294b67c69d4f00e6a595aa29292d26a4508584d949577424177474a2a361a72eea29214a41326c96914929e5a945354a507892928a69ca91452d42be2be949451f4448a11cceb)
(k 9 15 0xa146c1ea1d5450f54a43525a5451aa3d47b8ed5146a8ea2f4604b49451aa9491ab685683dd6921e3a4af05e8fa4c43a4af11b2948d0dd1471bea286ea3614d3d45e9e254aa22825442d4849aa11f21eb19e211a1a758cdbafe0ad21476b56a2a6a0af14ab182a8509022ce5dca95142bc15ea296930eb3876ac6a694903b9aa4a54b0294d51e2b181d55f56369d791be3b43b5ab386b3a8a30e2c66f8ed534a48c38be97522678a9e2583682123aa8a2123b52928448461cb3aa2524a794511a21ebf8474a2a12b48fa3998a1e224a3d4b09450d528a282282a2ace4c48d5b43ac514758344dd43dab2220dd2641ea568ea2f4889520f524a3e84fc838fa4c4ad089ace29e988e92bc3548d94a46aa221e302bc8e90b521e6a8879e21522a2468a10a3b463b5ab5153511d0eb21247443d811cc48453cd921e6a859c8996d5ccd590f51428a87a5226a4942ce5694f1daa29e262b9e0d51ba578ad0811e22948883c5ab2222aa6a1a244c2a2514d50752426e95e3ac3ac398988eb23a44c990eb2f44946c51d4a4b50730d54a4a523414d28ab394f44c7586a82d492ad252d4514f24a788bc9254a4af0571693549494a6286e82d294a3a44cdf0733ac29e62875a6a1d692859cb524a8e9e254af62fe5043545fc572bc8d8534a0ad246d1f0424d50dd29a4854f2bc2bc584eb2121e28ea3ec384756910923aa889faee0f1534614b494d5449fa260d52c290a9eb385d4a89ea1da2a27a8e61da2943c4949eab185a85a8bd3c4508a69494a4eb0a69e2314508758ed4a51341d5f))
(k 9 14 0x8a83c8b51c41291dc7102b9be374a902d22bace51d452527090a5281c2a38f751428e6f8e11ba3dca9070a9a1c23a5471d641c4d4a29ee4088928416a424771311d62fe43d455441ea7582ca534a528a869be2f61492a2e097f15c22a5150d23e309ba54875843d4d22a2b87587aa9a1e2988860e928a3ac575dc5ec1dcbf91f5141dc8f9d6a38758d541c16f2c651444896d5828ae39637542625ab0e3b9ee9a88e85050d23a84886a2a04317359c7708694d35647573296a3a8a709320793842364c5513a453c58d415dc2625cc282708a89d2258ae1be384544e910c10d3f074a4a2824956f0529295045a4a2a4a4545729ebb8908eb14d1aa544788a091529a0811e55112c570b48f11aa1e2868821e258854513262384e910d871dc584b496f1212a25a5871215cc10a2d4908bd8da1c2548ae2f88a8f15dc3ac3ac6f8f12c448415d1f1c2a29291e2988708f14345ad671044348a9d22183844349a9d2368a90708e91beb998711c7351c3d424a4d4989e24a42627892912ceb1c28383c4a886d5ec454b513129e908a69151413745346e9152a26fa8a0a6947292544df4740752d4df515693dc8d))))
(br 113
(k 8 13 0xdf028e6f8fa7584f26e5a81be758ee4dc9d14511d226a89750555dc748eb0eb37c14a1512bed59ea3ac790a5184710e9384c708110a3ac3e8454c75fc22a3acc71eed5829489a6e3dc8d0b29452d48a85fcc75445a9691f45090a23a4fc9915a708b48c3a421872946fa6e3dcef1cc28e61c4694a384362694c39cf52d77060aa22745a8c08609ea1822d4a54d423a4c82a23b9324e8b53845f05049aaee2a23853f36426aa891111a4e84d4ad2d51307d18114a4c49909530444c2269bb564444709f8fa13123a534d927e4c87a969304ef14516a5a427c4489536429a4c4d9264e11cca7)
(k 9 16 0x1de5a85a9151ba248a137c29a454a294223a2a27a9de0a09691543e942224fd17411d284ef1411422945e81d4b11e42849d3f485050895154848ed0768fd1d4a91ba07d5f48496a1422543c9091ba528e21521524d56f02a49a93a4c84d49d14a60b0e3861e25854b07e95f4a53f41c1af2f262d5f1c41f4284713f41e45a9d21426098e29252caf8970a894116a142a593f1dc57ca598ec38284424fb16928226a514fb77c4704e8a94745a9dea39be4f813254ac2314544b19693c41fa8fa522754d23a45410a4e942374454e104e97e2de6ea6a094a964e8975bca594f3864fc524a6a524285349293a7498a3b84a4b0abe53cbf824a4e98a4d431453ce11454fc4947a88e8d2a9a628534c5385292146088e8dd08a9ba709323baee142224888c109d22a2d4e91350a797e14a22a514a593a688ea2848531c2fa09942492b865044c58754443c31cbe96161c30e688628a131692a9a1c23f54158c3445a94152413a18ab482056f14d3c55170c5b5874fc27c5084290210a4e8534772c2445cf0c70c51dcb085e8c5142b4b660d14746ccbb8a111d2eee9a4abda96838848f10b6942374628628d16c438462a12b481c26ea8a1ba9a8a79faa0822a4d4a690a304384991dc2c2fba3e53d8714d17941c1d422462aa22da50bee1424d462814d385912da688c514513a50b62142a0b8e5fd4b51caf017495109284ef04a9de11a57c234949254fc254c72fc9f1cceb)))))))))
(vacT 193))
(vacT 55)))))))))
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
(vacF 142)
(brp 106
(vacF 106)
(brp 103
(brp 120
(vacF 120)
(brp 110
(vacF 110)
(brp 135
(up
(br 114
(br 148
(br 175
(k 7 11 0xb3052b4e4b95715705ba8229a2cc61ad215a2cd41684434b7495773342ea2d2cb92e3122ccd18df534a496b44c1a22cac58fa2dc58ca68b7314eb05b85b9a21324fd0d0b3535bf0b30cb52ca682ceb4a9a604a59752bc2ac34a6048d2cccd49559)
(k 9 16 0xc594e52c2b458d7d1635ad41034a4b986988b313133a538b4ace053a622cc6c56730c6faaea6869c5f56758c44c578bb96730d4d2ae8681be5984394e2f65056307d0bf166535255dccd0b50fa7587597731637c59a8a14555c16310e5399755ca4aca10e10e5a94d65428a08729c59aaec585694529ab19be14e0b55d4b7a920df2b5455ac1971b15ed6f594b496b0d2b2262cc4ac6a0a625b81f4eb0a48bba82b294d4c416119abeac616730a4c54104c4a769c2fac5aeea4aca2621262ae59c8133aab9772ceca85397713155da330c44c69c5589958cdf1632cea0a9a1a70d3ac66fa9a0be92e618c89654c475aae0684a769d635053d5eca285f541195434b295717d3422954d0a691a15716e9eb16758685672c614aa4a2629234a1944694153455c1a5294d0ac6a6a1a0df18b30d574f5316240c5aca9897d4f41d6b4875aca4c54b0758b5a262e62d6b7a62b2a9216763431a3eaae2fa68d3d13116b1412947d744262b29692962fa30d572ce6f84c45d15a156b7966a2b2e5485a4b299a3ac24a29ccd58417d3ac66ad22c65dd6552c16a5f5751316954905bac616724c40a260b399ab18366beace899be16e5dc16eb18b4afe75a4a17b2c44c8488690ab9464687905ed7d1943c932498539572ce5dc0a769d632ce2e6b49571730dc8d6b39695ed950b3ad212e29c8d34237a6a57d6248130d4d0df16618b2ea6f99a33a1066f8b316930ab195a2d6614b39733461a75fcb398558c19a41859cb192e55cc31166f8ca966be859cb9a4a37c29cab96730c30ab195768d4d02dc8d6740af20c61a4abe85f5952de2acb3066b1610625c25d6744c25cc337d97514c5))
(br 134
(k 8 12 0x27a0c494e5285a4a515ea1818968ca537c1964b9869e8b4821c29cb7186549622654559410e3356b0668af2dc4c95f6541be5ba7a0bb932528af51462465cb3ad25ecdf2144c86ad251665785899aa1ab23122dc264a515914a2c44c8a92bc5a41a130640ad2264aca8a92810ec49594c429caf82a59559d1337c264ba963204ac8a532c28cbd97e04b902d984b94a5f4acaee3225f45295929c5ecac8468a95b4204be9590a9205691b2565956f45d4b48d8b425f4acb1234a52ace61a9a1452642ee34ab099a17714a669315bc14a618a7061b22bb8d088114ab3ac618b2eeb28634810b28e2584a6b722956d514a90bb96e15a2d6549862d6988584a90b707925450816eca97d584a9204cd02bebb8d25694d0c28f2624a690a52ad20c4942b48265773325a55f0b490eaf97b2c6578132bdb325a4c314a4682945f4ca98959d6350c18b6242de5dd8921d3119a2bcb756541)
(br 113
(k 9 15 0x14b2a24d4630cd50c2624d4acb161512927a868cc1a6a545315bc870a489a97d2b2a8ade898a884c87931614262d134d444ca92861352b26f8aca8298ac60c115a3194a2f5311352d67a85499a0b699a1755053162c2945e9354c466b16b78a28c5a62a18be2b260c5154316918b5b4b28989412a25958352c2622faa49692b2a284d5db5456b2bc149594ac89a97d5456f098969594514ba9692faa48b48b288d32298aa2b5a26cb94e149262b29890a6a4a34415a488a118b1424682b4cd16b4c4a95056d0316aca969282bd972de09914257ad6a0a6a0fa2b2292565352d429a2c42a5356742bc66966928598be94d2644c4cb5047714126252428292abe2821662a5251413456d056852932a08302a59593ac52caf4953521d770a19894f44f4514992a2b28bd29a34a33a5b4acaa20634bd624214b2ab2a8a620a95942a2dcab2a2ad6132163634b0a860c4ab253899152a68a684cb9e5855109918d5641d64ca862a54505e8c6b12ac94d16529a54a62ca850c1d640996295691772c62fa7594526427a5f4995646242da3353f24c5b56b14a2d63125297a0be9d6b096d0a6a7e58d77204a95056714916b16568cbeaa236a14e56a6a2a41dc4d59505f4a911ab29593440a915ac09974d4a69590a362d253ac2945e8ac9493124681dcb357c10a3045eab2a88518598ad37c332c898b191316ac949163624990b316d2c65094e33a19329d8b0b6b122b4a15ad353d41595942cd5f6d457c5495a66837c564b52d2528bd0438b5654b591a1025642ca564a537c0c1564a5045b161124397ab5aa214e2d416ac48c5ad2b294d2a4624624a50a315a1b362ca7654152625632de6f85e8ad14e3225286cca717e2a462db918b6bc875ad354c557)
(br 162
(br 64
(k 8 13 0x3169a8322b6a6ab082a265d8b6346694d0568fa284a69675b5410a097d1f42a2508c55349e8468b69512fc538a114ac8a9a1732daa6a6a5f4534b68a108d19a5f8cb504a96a40b514a2b4c305a95a15a2c25ab72b5a6a2ca151634b697d4d459cbe961504a90b2952294be8545410beaa2585352b49e932cc8a582ce5fdbd17565cc51631bea185f45699731458c6fa86b29620caace6185dd3f4943262956737d4d0a90a937c65cc58c1996b69515056918b0c5b1aa882658b29a9a859d250588b7495632d6175494b598d3d459cdf50d59)
(k 9 15 0x12e2926188313206196b52437d69315971670df5a429c56a92a185885b8c52fa4c8bb8538df18658ad2a68508b585d49296231a4cac614ea6a86132a8ab22fa5ac5b8be8a105b95246ada2d62c65ad8d54541055d4d2c45ac6057d1632e65854d2642da548ad0a12fa0be9bec08a12b4996641576558d2da0b12b455c1af18acb96f32d6b2657d524aca6a06329212ecb98a33e58d4308b1060a74c45f4c565c11a29cb70975f54308d064d432a24bafa0fa20c314972dc9917d1771e4518cb1c59d0b75d42a45b85aa864c94ab282945ba863145f45dccfb72548b392514a37d695345ac578a51312dc177294cb0b72d61615ac8d14d294a95b434ec5967545410a112e0578b72858d5442d6b38b716316b65cb396a0beb4e59c5bac637ca6962a1ab216b1bea48644a09325f47d0b5a922a41be5d549152504a55b42645f8b59411c4504f5054b72504ac8549772dc29cab97f2ee4cac617d524ac9611326f91a2ae60c34eb198337d4d4d4570b498a2d65a4b1a8618a10714ec58af50c2dc628cb90715e58d430b75449905aca1afa52d492d22a41491f4a917d544a193252aca16e186548b38a716e5dc618a5162b4a9a0bba622ccb70b70cb1420cb5ac508b723452952b685489954541050b1a12e2c6318294a715e1a2838972354316eac86e56b0490c30b362c5d29a5486199507d1eab58df5242d6ce94d564544b0858c7f16e2ca58cb09590a72ee2dd6b2359d0c315e1422b4a5634196b585786d316b29635f434eb1977534994d4ab))
(br 85
(br 190
(k 7 12 0xb71c72ce65ac6059a82535770bdaceac859ccb81658b0fa31922538318c507d012d631f47f32c9730c29a4f4a089e8b1a82cc89a869d635042c659ca55342dd3d6249914332a1a29e8b758ca688d2962cea1a4a1771f45448d5055914313554462c6148397723462a9617716e598c55bd493d41be30d4d0df4f42b42a45b96615ab385699f50d41334564a683f9634f42a2534b19320bf14eb78ba83047d41c628a75ad494d513)
(k 9 15 0x16d016629d8b2dc899322be50c54981294b1a7a18d2ee52850d6b0539b2624b486c9892d2a193d16931aa494ac5a620608cd11ac5aca16e5ac2159518b2de5ac8d5b432ea18a88c5a86b582943d45791aa196d19acaa2a18b2dc29cd14f45a4b19431631632dc990c305a9862bd6d18b15e15eceaa23342bc3358b50c8d495590c68294ad62c16eac854ac69e85b9590b48b35dcb194a3122b4578568acaea2a4c49692958b5b53105ed632de16f2ea83b163f85d58b2c65b82958b2ee2dd9959450c5baea544ad0b3b4256420e5647f08314e2845696e1b26c4a891ac5ada7a8265592d6294468a9059adabb82ce3f8fa4b832c56899234a730c5d42a45b8285773162b462c59ac2b68284528fe1025baeabd8bb8a70a70c5a625ba922ea58559152b299aa085954b1315442a254889942524a89ea4c433ab5ab21ea5091ac684c8a7545132ee2a244d5f177594544a194158cad08397752c52ca15b42f6af8c195f2b214129da758d3d0528529a55ad752be04681fc3191256a0eb597b54416d30c41c539ea928b298d19714a5d56d5054b05295a15a18c3e8c48ad0c617460899294a70af2dd6362c2ee618ba95144d6105acd291ace8ca9415b4504aca7a32a31ab58b31be16e69d63294122598225312b2539862a25842d6a493d69430cb32c6898284628b365c504770a595128208930c898a118c62b2e5385256b0664892b2c5a4a3162b4b6a8283883883159141524a72c65dcb73d56f4d426a564c309316e564cd0c344d4d))
(k 8 15 0xc49692f4b685e96d565511510a52d61692da5eaa2b29594c4296544bd062c8d52d594945f46c4d1aca06196292ab29e8c5815ad6b16cc8d918b1d61427a86298b52c3ad4307a99562d5162430c32a6196b29c5ac89942ac82d6ba9516645aca882b56527a5b4a962431aca8c6ad6aca629a85b45b49e96e758564bd0665915653d1591b2b69ea10616e784e4999564a89460995942dcb522cf50b73ac05f17e43aee29cc362c2d45e8ad0eb2dc53a861653ac2a4acb722c6564b159c2a4595691352da2da10e9eb1232e31666d6d5d5594c54116b09face5385b9432da6886854d17b504a882fac5aae9a8ab83457750412e29d4d3156d13527a59ca6ab26182b535028cbf55c26a564be97ebb85a96ec5827eb4a4a0b52a44ca6a6285ba8614d49416529a654ad0a94f5a12fa27aaca82b39d61352ca5653d14d2a2b3a260c51be50c30c27e62a4ab4a9a17ea095933561))))))
(br 117
(br 92
(k 9 15 0x62ac6a29590b6a96565252f21452849a97950413928abcada22a2969291a24a2646198a2c60bcb2e5787d941214494c152d3519c0b12fad99162941ea3357124a5284c9ea335591151864f4284bea4a5e82b4529863343345e926a08fe1951992a24e5413d48a8294ac94169d252340936e4b4ae228abe98a28a12529437c5452523559054893494284548933345f45b4be91624cf5504770a917a2824945480b2928c522c4194a6585e8a094a13f15e3f83eca09252945791aac90a11524ac682c28a92550c9c8a1a8abe9322bace04cb2e4c4bc8c565cb3b660cb23462b36458bb1252f226a6f93e26a1311024693522c7b05f46565c1f64982fab6a4a4549a88a12622d630c33d48d0930d61324198a3389286285aa7a17d2a462a4a9482d492ace4c5590c50628ad37d314d47755c2dab88b18df175294588995f42f2a18ba8ad5440feba9515042825e865559282b6a7216d505453d42a2528930544bd2646fafa04c8fe5e96d050cf518637d95235594542ae628beada5645f42a4cba525654b2821412942f42f446a96acaa22fe564565971592fab3a86928b197f14116a16ad9ace65c50c30c5fac637c50d9708516224a5e94159c7f1612ae1165445b0c5ace0d62fe6583597ed3ac60928d6b38428cb50cf502994a2ce32ea1ab26f91a0b2584a94f4106b1812c35ac65f8b68d7ac6bb95f0c58fb2fc628c58928fb1ea37da76bd570bc85d46d316b6a96175272544df14b2721752f456aa2bcabe31657cba86285700f26290632c4b0a61eda737d5765d3525c26a5e8f50929352f47a9121b355cc195f4e413537c28644a4a131286468a1504771412ae5149a9f63d82727a95122a514970ee1152ea2149a97a458b795f2ee515410b09515bca185bdc735eb184582c8c51dc2847b55d2532c05d59757d3528a7d87724cb7)
(br 148
(k 8 12 0x5b5572fe5ecba8235570bf1425b98217525c2eaa085a4baabe7d96e0ba96ad185a58b2da5d4d155cbd05d57f57cb1868cbdabe58cb705f8baafa6182943b98225c5b9f6bb812e6197e1be3baae628548ab86156316355c1a7265636945942eadeaaecbafa2d20975fd632aea68534bab4605a902ab8409652e25bcb7214214d19795dd6d315450a916a0ab94d142b694a6085b8a58b72b25a82dd6d1630fa658bf142ab8b1a9654ad21592d5752f42dc5a55715717559417a294a95a54b19f16e5a54d16317d142bb8b68bf97953485058d57132be96aa298a928077214b505f8a12b2b685198a928c35dc1f4988bf061a4a5083b85714a2fca90418c32fc498773155714d0931dc28a4092528228cbf2dccd)
(br 113
(k 8 13 0x2824099a2f2284bd0891411a2ac91a17a3053514529a2be17a9aa823ec5d46087d941334bf06085eac69ab5e4385b45e53530416a2a4294c15b4cd1dd770ac9892148b1062b2518771951693ec5d5412f53d1650af9432a2bc97a8a8ac8ac93150c0a12f458916102564b55e42d4df0af96aa09ea1770f222454ada50caf99ab38cb813f2d460912115564568f2b691a0aca4a60868c508cd98b28d1505e5152cadc9a324424c49487304bd5442ce528cd0a524a5f4bd0ee1823342a29297a439520b196a2a27d97a32e16a9898b18b494c14d557)
(k 9 14 0x27a495590aba7a9a96a050d594f4b522a688545650ad342099454a8afa2ee5ba9a0ab9525e5151575449ca6a62862c7d97e2c41992b56709f96e59d255046286f96903c98ab185e4bfad26353f534cd0b72b22ea669510b70bd5e461a420ee2dca886c95159d410cc856b162a2baace3125f45455955c58c655750770632fc45a8219a7d96e9e8ba9630b750c624ac8c31a29e85e8d1545151595045e8c55b4a19571572b25b80ee2fcb7504acac62b20a959d410b750c629161612dcacaa292816eb180f65b8872d4bcaea1792dd512f455c5e5750910f25e454aa262850ccb365355bc15950c9a9622921b4548990be8b72c41795f4a92924caca0c32a4265792d2a685e4b505884bb4eb196f265790b12ea265495f53531416d594a094a564d10618a9294152b6a822c4cd04c8a1ab24685e5972ce5882865892e2da2865b56705892ecb94a16750d593442822c53133411607d634995942654d1691390f2265651391715a54d2941625189904ca962ce22ccb9624b832e5b854ace4c8b396298afa2fa4e45f45a9520a30d6234b51f63c8cb88b0b51dc994d4c515c272224a52a219725c15a428b159d430cba722b41752c44cafa5b5710ba9395f45685a43ca725282a4ad265650c197932e3065e4cbb72b682a44c9392d58d1511652a2bc8549752a26f812ed3af2b1afa9a8508790509572ce54b5217f5dc37c65885326b3ad20c198d2fa7dace9c8328a13362ea22c792262d29faf2a698a2861e41e5350a493937c2dc588a115abc98a15e314589a20ee2b2cb8c502b4995942ce46ab2a196d2d4f516317917e9f8594b765c0f22c254a8206195a2dc795356d00f23b976b382eab2b2e5ba860952dc618830ba95a2dc93314cd20545))))
(br 113
(br 102
(k 9 16 0xb2a4abba965241a119c52a621e45784984fc5d4a4ad51413d564a68e229a52494aee65c10c5dd3f0928d20b4a7e929632ead090a043aeaa094929a58cdf2041972ceac9be129694434c58b35a5250ba98d2c63da8206091accab25a53d0df4a44a4b48b49292942c4528c156525159505d502ae3bac61fc438cb93e6f92568415c08559c4095e3b88718e418aa0252d08a5504a4aee59c8707b1526395aaf85d56f10a14a205b519729acf8a69412b429a5a48528224abb84947d8875dc58c9f8a594965ca767c534a496b1292d420458cb315959cdf0aca7a534fb6d414b2bd412d61f6608b594d2b21727d90a9891a2d21672054114a2ce21caba5212516a2e8a505f94d16628577064cdf53432a5a9654f45d54159c8178428a948bd02e4852045696a1722b4fb0535752c6ab8a28baa9a5656737db50564b529abb81dcb50a53eca68535752c66faae0a2ad6564b529a50421cb19beb3a623f824c2ee65d8d2054109f2ca28a2e8929029482e85341f653459a7e2bd255dc284c714d282b3902f085e4bba9a2c227e928a528a94b3e2d65045157729a14114a5356331c294a094d52d312a56d0528870930ce1ed630a50b2949294a0862d4b5645f0a59262b25156b2bd9729c5f4d981dcdf14ed08318234655692fa538a69f650467098881214772bc2243c83ecaf5642825aca310a408a08a52d62bd3114d2fa162a095a43ace0f229421ca30af10a4981e4b58a758c7b31d43)
(br 122
(k 9 13 0x294df0509465e859ca48c4aae5284e5672f4b50ac8a095e5c85dc1dd57282598a294159cb52346086f8bd18e0994fc6055952d252ceac9753129e8bba82524b51410af2f455c5642bd3f59c565772d53909cad6087294df24a60abe0ad29418d615590852bc8d0870c5a6231818d652e2b59253042d6539670a592156410e50a7251814229d8918d5656b0539061892625388b285793042843297d24a504c72f55101415f452aea1a7282458ae5a85f5b337c409894f4908aca62312a8a424c45f456a8ab585889917a17a5f4a296abc865cd59935d5412bc2cac096b1be5048759c2f45c8b12821be504a10b12823c824d630932bcb531d4313d2f22b458cb585697215a0af5042bc2ae4c8fabe828c872b4b11e5450df2822b42bea08a12f53904cb32302ac82da508a531c4c4a70a710eab9be17d2daab82b2c5989262abb1a2fa6443124497aa88264c887962c544a14e56b09514231a544a49390f21e89919722d7930535)
(k 9 16 0x49463457d254a41895f45094a1262a4ad0c49795d4284624a5132c096a18b55c8d4d42940a11265aada4f53503b8874541dd252342d65b47d27a26a2345956d07d5e51505893d11a5a84394d2a250c4694a9295eac8564b3a86054971295650c696b2e25288d5651529a05ac8755ca91632ce14ab5a86868ab821d6f2c62fa2aeb6ad6528528295575acbca1a2fa2c42c4a88cb9572a2539495ac21cdf2b415a2354b0ac8f2264a509eb1256420ca5132234b92d5354c429a868a88b5979564a6a2a2922a25645b463ac657cdf0b529a4357918b031cad29446aa25dc2b5495ad3544c45415a9a8c4a2a15e22c29c8d17e9295226a24211a20c850b590622cc1031c4390a3055f06088520c32aa2065694a08b595f2c65dcb54d5c908a8b5272b58b114d2349a93929c5c89c962428a88b5a2a2d49c932ca85a86388d0c654443a4a0fb59d3d244af56458c21c5aaae504cb8224b518215e9c8a69412a56d0af1751523048750c18e59c21cb197555d6d05aace58d4308514aa8a7a0b4b125c55715715e59c21c31d69021d6562cb391a2856b0be90618e50af2a88b396b06097521ca1165099564b550d150bc96315715eb5a2a2c65d4ac8990992bcb5035e43aaeb58418b590ebc98210e32e578c70af18e42821d8b32e5e4c116f2f258c32ebe8a1322b5952a8a6a988ac9410b59325056716a0a15aca08a89520239321065aac617f5456b4d4c704fcb1a9a548b196f054ade18eb385656f2cebc8235972ceb5a2aa88272cbad62625e432eb59795bd5129a05e551282548c169d634d4a744cbd0b51570b50a9294b305298ea1a4a45418227a5aa4a2f42cca184e4b495159d3d05a92159c10e9cabe0b548543434af56408d2d456ad65642d4868ad2bc14621c2d4928ad234638a95b431d5106318e21cb3a8652a8a16a28a15a1972cea88a88a9514a5594544bd4542b250427252a8ab685488757d0d44cd1)))
(br 111
(br 102
(k 9 13 0x15f504831295356914d4545eca195f0a1ade2522942828696eafb8e69c11a5594e20d8b02dd6b524afa2630d9704695f5644349296f504a18a196d5156702cea195f5bd410b096f14aa0a1a2b28a82cd1310e5b9622342c42c47108d1432c5615642be63863b8a2da5694a9e8f2cc82041e461a52ab8a0840a9ab3822630d675042da52a7a5355f1452921e430cb10831461732ceb4a8aa685ac27c8114a418c31469498a05f65c21c518ab59d4304a8812ac294831460a09595bdc707955c38e538f628c8716b29a0954f4a6abe8996eba8418b90a71592dcab02848d1572be5ba7a52c14a508a716e3154d4a4c10d19060ce0bd9662596b0f63bb5e1061eca714d36628a504a69295f416d1dcb314e21ca5060452abe38ab20f229a5042e29e9454a4830b6ade14d2cd5f1ec2d4539565bb8e10621c3d8a68a5156564a769c252a686554d16d156a0b4227a1b34a5451431525b54112918aa6afa14d28aca8558c3106a094a34e156a198b565670b902357b564548618b32942ccb74a45f42c2214b7695450598c34a54d55d63)
(br 98
(k 8 14 0xc120ca543412e418650bea52295750a55454502657d2723e96d3d460cba84d54b2d65353167c4b0b38c75a461454a521452d262515079604c6969434639821962cca909a9455f44d4a28a5102568948bea8aa69229889a89a98e53417132cb2979265453d4514262544a294ab885e4b396d51486a5205ac8331daf1452a22dc4595771c31c20c3598325da714e9a972b183288d0651422cc8b04089610c57c14aa695159c531164b858cd9ace2525159755cc311505d57d2e45acc74d412eb996314e04094e348a559c5cc05d589205b320c518a559cc7020cc1272b38b696758d29534041ad663a6a535490a116b0b94d4850beace594b51670fe0fe5984a5a70b771cb3906b185e5a70538cb65cdbad614eb78b294d59d5151513)
(br 122
(k 9 14 0x14926a1b22d48d1492a228659c8d5f40a12cc59cc3364326ba9632d56d02dd412d4a895a31607d30d9708d316544316318364634d42f6ce96d1412b25458b2356329c1f471c8314e05e29d632dc15950c6854129a545630389422ccc30acac631abe8258d64b82b2534a891ab194eb395604bac6b38a88b58a8ac65384f4a12faaba6a16d18b57ca18c5aa2cb84f55913d1665f53555c5442a29e96d5642b49e97d505671fc4e458c9ca6a3322cca18428592944aab22c4a0b169e8ad2dc2821432728aab2272a5814b5b55926a9c8f2cc84e5572ce2726142e69c9572de8aab24589e89a9412b26c85653d455630cc96d30a5f55917d16d2fa65d4b052b4e62c855040852cd9730a9aaa2469720a1aca564990a096e5b5631432c62c613248a6a588a09590b313d16312e21d7d50cb13441635f5430be96b16eb69515042cea186348d54559056939244544854d4b9514102418a31af0a0906e384a844cb1902418a5012ca158cb31dcb70a307917d2b40eeafa7a58814a5aaea514a8a8238858c2b5512725c8508ad1995b4534810b3294d916d29a0471e4d297d604a88a696d4e4292c6962294c14d4c7)
(k 9 15 0xad1590b195a9a829c630fed396758d3d29a529564342ae54535282052a4aa081425998e3025c4c48b6b325855709707b29da74d5630a193d055b1658c8d4541169ea1a0b31162ac9e94a9282d446859886916ab8be2f2585634d5592e42941351023592a639570b514a27a4d4b90b5584564a6a1a4b9860b90b32b53509eab28a85c8b50b716316eaca7a86a2616d2cc5c4aca8618e17d594992728a850d3d054a865b494ac65a82d2448a9214152b6ac66650d0a0842a7a5f45aa4a14a2d4ba8495692ea42a1a14a0feba86246c8b697d2a4a51412b22cea196a928ac8baa7a5050d22ab185b94b05aa5217d342b19752965ad415b40b532e52ae22ce65d5950c1413224294a2b551514b90af97231c2c6a285c4a55451515f2720a511ab295951414a5aca29522d49ca8286a266880c750d994f4a582dd3d4a4a881dc538a8b8e6384b8a769c29d574d426a4189f1962ac16d27a9a89920c3d89e935234b50a194a2dc1acb3885167286b08a1a6a46a2aac8b89650c7564254b7010652b4eb18c7052906264b90419722c65595a9a826483099163058c6329d5915926aa894a5585b85457d0fa2b5352e51502acc5883295651651652525b8624b98d9b2265c994d5571350abb024e4a55350d4c4564af84c8ac8ad2e53529a16723427aac85688d545350b59734d4c7454094aea4bb2e26a2dcaf9670a716920ca55350d44c2345652508d45414aa6a1a10d32c13e3598e21c11a2f86b55d3530cc1))))
(k 9 14 0xa88469822942d45e8265754344944681665e5352150d2e559029a5694a5445442a255d8b2b4b94d44d44d55915930d0d4c45645c8156bba7e564810b28b2b1a5353f05397a294a6aea428ad3342d65648b05e4cb142b19772dc4d43f8b72cc5049a89930c23457d3d494a493d28629650c995942eea58c6a7a3345ac9958d6b634a5977235590ba9022a25ac5b95a14a2653d16327a46a8218614ea5829da72eeb1a6a1975045e4b594b16d504770acac630d670a588b2c65448d0304c365cb1a6a5385653d2a24d45b4c8a82282bb96eb78116164508ce5b815a1fc4694a4b830d3d0a554458cba951505671ac2942b2b1951234594a4941040ab2594a0ade282b196e1415bc505a72961a519956411a2b5315456f296cba6a53b165585453d19524a22c618b70538d116a42a7a1392862864e56b63418b4fd395b40d1654854f48d5645444fc2b25ac6d15a5c5515b41892b242aa29e8342d68fe16e6693d13d16e52aeaa080c13322e9425056d050a4a30c545414f4214ab9510a75ac6189e96d5048d4d4b90568112b295a5b4a683e94d19a4096ea08449650558ce5989729406d24c1dcab2840a14f4a690253805346b284c15b47514a618c58a50a52a25696d5053531cf5))))))
(vacT 135))))
(vacT 103)))))))))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, false), (159, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
