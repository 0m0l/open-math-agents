import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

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
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, true)] (rootT 1) :=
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
(brp 105
(vacF 105)
(brp 101
(vacF 101)
(up
(br 99
(br 116
(br 112
(k 9 13 0x195146d2a722726e8604b195115676856d632a26199a5a425ea88a8a725a4c502ad8b544b49aa1da274544dd03c986274cd0a08c35a42c259cafa724e8618c595f5a49894b61c302b794113930d7d30a5c4b4abe2d2584c09854bd632d41862d56305089b156618b19892d5690c596305092261b0aa89aa9e81633b539058dab5bd412d227255cb482dd1f2b66ad635342ae9c9412622725a458c59cb19694bd41535952540b1986aba722ee988b19671635bd410b48d5ae2c389795f0a0b5628257d955c4d6ac62753d2d41632d5710979da30d5116330e30cb5a9a4a41635351f25e2b65a9774e456cb195f4f5853f457c57cadb0e2e2126bbaae15f2eec3861d5f0be8beb0eafaee3ca720508b597b374c3244428598931461562ccfd2646a83f451adea0b6a146b98b58af96f2e67e8768dd06d0a31e4fd64423c598a3126d5986c58768c54c55102d5492b25f55f05f4cab2e6355f2eeab8b58548a157d5102f559504be95f2ae5456f42535)
(br 132
(k 8 12 0x953554105f95216f62d512c232a58c5dcb1af62e2a8a9257c19f5dc382bbabead9412a29c83358516f2545eca8a9255c17d26c664c58e2af95115b1972b6cc98a9c85ca82b29da29234e17a6649f17ead8635d10ad17a2c5792ca1862f276a9217aacabe050b7a5d4284c98b7654bd17732267c32218626d952f5592caa0ade07316abe81cc9f16656827cb795b2b4c314626c49857d9725d911752e22cac88f213e57cbb8caade5a9da2b20e62ccf316f126af9aa15b27cb7856c9f12c1712eacf93e4d8b797d2e213e2f8ad96f30d372ee5eaae07d5f45bc2ac2bec68d21664cb162ae57db32b42ac5bcad8ea1b52fa3c8a1264c312f09b57c18b2cc6d5f433ab7830d5f2aed995a6a8264d50ab1652e5a50b915a15a2be30c4f972d28ca09b354548b91ab15f2de3b8a31522e5a51e45acb996f504ed54535)
(br 152
(k 8 11 0x17b0a895727c5451f30ccd0c3055a965a8282b7ac6282a585bcc316abd97a5453d05f54b2d416f5d5632d2a082fa5a85a84789b5d56f504162ba855c792c64aa9a544c33f430e1752e56b049b2e18215a2f4a6aea8f96f30d5705acad2646485bc3c8c92b4c35453509aaae52cc08a68c533416abe83149b1862c54d1991822e46554d55c59c6149b35e3d89318ab1a967e8b28a69573f42c6a698a9c8ab8ab89b2fc31630d6b2ce18a306535851832fab2ac6978b2862d652ac274be8c917d26a9796526412a26cab30d6f544ed)
(k 9 15 0x5ac65d412f4244608b52822822ee504afa72ba82ea9cabe15f24ca92a29e9da1953249493927a1262d42fd7d06516a9e89c93d4a4ed3f43525d8a106555f25e5d95b23e4d8d5890a5e56c8f96e13657c0776a4a0b225d9361766ad5f23ea69ba272534a88a08a0aea272a693625e57c5bcafaea549da0504b52dc2d65f4d55456f1a50b59952f476aea1da34a6eaca0b932aba85883d97a264594c2a52d496a0b56a450b525f4a88a116a3522852926c284142ba8f22525a96e6aabe2ca5e8ed1aa2e2d5abe1aaa88b506aaf616aaf848899544bb05aabe1aaa8ade97a7a0bb12632a9788f5342548f95f4a45bca696525e05a8f64c8328508ea2d49305ab5232aba91eafa7a05da9a9782f56503bb0e6554d47c5f45449508f17ab2abe9c817d61cb52ead382fa5949b5dc26c4a96e0be96a5d5a723d6f1951952d432a408588b55c45eaca97a827e9861631414d4bd0afac6050ad6ba9394d4048956b2aa227a5bc2c6978c15949b0f104c922305512729a9ba13609b58d3d26a27a6c8374508994f4a684c8b59229aaa26a986ac81aa5956315627d4d06aac69e8a594904bcbd03dabe15a5b9aa9eac65a8222a894959430e1952ed5f25e16e26d1f58d4d0614d55443f41d42dd2917ab783a8bd4bc284284bb16e2d42f43625d5974a49b0ba97d2f66a8bd0a95acc286e8b56547b57d634f4c305ed752bea48a68a6a5203d9aa4d8a909795f2d4c34f5633b4cd))))
(br 118
(br 112
(k 9 16 0x56cb59670932ceb1866aae02e45aab6c3aba59cb19060c1ada6055b0a0b4eb1830d5b0ada725c81634f493504ad9370a0926b396aae85349ab7eab8f21914d42fa60d31037ec5b0651a6aa880b931262aa26151d03c9fa0f2334ccada30aa8a6218b262605514d54b1a517915261c0b32d56d6acb1a962c2848296c5a6a5b4c2aa20c917218927442b0a518479310a71462cc5cb06172b392aaea820b9574c08c48a08d396b32a2e4489866255d61c34a6542d55d302d38252ae96a1952ccfd1bd631890c3282316c49520f25caa29eade1392ba2cea692a05592aa8a7a29215d524cd2ce03cada58d3919f2ba9aa96bb8ae8ae96305a96666a92185584a496626cc59a518a2e4c4aa21852cc629675754b27a8e82d539055a92534cd05c98916a16a6553961c04e4c2926d491e5aac617223c59aa29e9861392964f4ab13d26a3c89c9632d4b157c57c07b1865056d1415f5390a0a724aace0c8a6aab9811494244d4b68b94e4b11952c65b4be8b1a9a6680f22d4b93122da534cd4c4a081e5c10b52c614a2d56d2e53952d1f01fad49895342d48489eb4aa0ac63021352925989a9fa3a8a494d3354b02cd4957c58c13a5e459abea4860cbb862cd3b4ab19871d54b5b4b393d1870c099558da916314630d675353915f2de1955bd8b08358cb582953d11d60cb594d05389b1466eb2a04dac2644bcade5ad3520458cb380f6538c594626c7960cca96b4c425459c294c537434a4a992c48255632d630a654655355bcc35452f)
(br 102
(k 9 13 0xaea1209b13e3145d5954a4888ab8c51929883d87917e26257cc904a94a0956549b08f67c9b14e2a48f98694ac6a6827d1f26e2eeb683f827c6a91129ac1936af817e47d755ec5dc4c5bf0ca8fe14d26cbb67c534caa3eb685dabeab88f8bf0b319547c0e25349b30d5f58d491651672de0b330c4fabeb682de47b4e1815f52f16f18b0d51623c4b357c978ae09496ab78a714925e2ba2be9496a34e14aaf92f1e49b30d634f415f5851d15d4c4b882beb0a4a2be3f53d07f1713f5311810b6a623c99223a302a6862c79058ade2fd634f4a96e41922ad5f0b791f5ec2755f5845ec5c56d16d2c6afa7a2ca9285c56d18a98b3213e18111f2acb897526d7b0bf25e47d6d04d99230a4e8ceac611f136c385595d274b1966afa92a583e84d8c31d45594d13103fb16b396326e5f8654558988bf71c1563cd652d6c5855986df8548e396352c988c369d6f06185ac9f192c182a4a490230d951d40c552c192c5ade399e60f218b30ab18c29654c4c95352f0c913623c628324a4966c096718b1362e462a1218b1666485994a16f26c5d88f30d6357d51)
(k 9 16 0x1269284c84caca12f17e4c95f494fd02b638abe2a5392a21a22e54116f0792ea8f94627258823d5d0dd5bc59c2ccd2abaafa7a1655343a857c711366e82f2a097b32ab794d2d6a8a5e2a21fa5444e44d8fd152ba92a27258816f69ca891e0b55242ea3c8b54a55f26c2cc4a9fa3753d02e454b2a1722ca9c93d57d51029cb788f26c26c539fa2a45e8eaa086acc915232a375395352f58cc30afaba25e2fc2da3babe19560c56cab95f2fc97936a48b38b30ab2fc4bc3b936a08ae85faae524352af96f3161665bd830b78e612657c4bb1626cbf04cad6136b7830db30ad62d5f4bd514d419758ca90bd17e28d6d09517e2e2b385d4b2a5e3eaa22ea4bc58c54a3ea485f85297557c6284987b156548624c52ba14917a57d2f03094a3144d97ebab8212a30c18926eba8ccaca4aabe1832beba9654bc7705295226c2baa885dc4fb3ead98a51a726ea121320a557cb39262cc192af9860ae0f23a86281fa49b16b283cb4a6549958c2e42e56105c8992fd6512a24a294a903c8a89222a599054afac498aa58b784a9fa575412920910f2a89092ba0c9544b316b27a5f82dec5aa204bc6962caf8c3544b317e238524a8b062c662563524a895f2ae5f860cb79265bc88995316afaa29789791f04996688a960b35453d26c1e45f4990ceabe26cc905989517ea8a6a09b5442645289b6254b0b789f136c185f956a09fa08483988513625c488398bb1363caf297aa217d544c4a96629aa09527a0a95d54158c2ea9a96755c1122be2aca95d43144d982a58558c30548994bc58d4b314324518a90a5ade57c1b4baa5e408979863e824d8b0ad0c534a6558958c61acea89ba8e931)))
(br 120
(k 9 15 0x988cd058c5e4b1936baa820335634bd31534504bd95f4f4bd0a6925334c90a50bd4f405293697a820755d41634bca55353127a7e85044bca519ab1a4a61866825e61a9a5043355f0c91865485294d31525097a4a06552f58d4130cfd34411f2de3d941574282ae9356549e828d3942430a3a8a50ac97a29414259d750b6a726aca55355f024ca51325b54d0ba96758d413f41216549f2de1635352f075013d63534a52849b0ca98b05193d57428d95285594d4c33742ba9e85bc8f893574a093613729a9098a2de1bf5bcbbaba27aa0a6a29a16962cb3816aaf96724c4a56f2cd3d16f29a29a4f4478a14bc544908598a14f55f0598a1484a080fa4c96612630e6154d2d615126494b2a50a7a7e86242ecc398b5355f2de1a723c2de2da5d5971ec25c5085097d1f59957d3d14129a2be9e8a09251510fa9e9762822a257d3d5bd2f26d63050a7a0ee5a4a696d0609512c6c68c5aba9eabe25258d5f32aa49412a22d2a692f16f1514bc284b18c11636655f4f49b12f2de0c6932b5862d6b5753d4d55930c5742acc324a2ba0f65b4559594f423c559a14955f0a693d4a410630d63284fd16315e1594dca4a5216357c1636755f5653d1491494a41951ed634f4b5094aba2d256d4d2a214d3162cd6d0d391e0f6af92f58d3d30c2a25755f29a0af976a6ada5dd2526ccd04d99a0ad26d2f15f15f564a8830610266b2a32aac936a480b7a3ec492a4da82ae81f4b78ee0952eeae9572de598ba818b5d55d2555115115b1dd5931535424d5)
(br 121
(br 112
(k 9 12 0x525292a252c2cc2ccaf1590af1664aadea08b48af0af14e5089785395d4c452c29d392bac58f22be4bccd01b2c1a5ea09aaa68ae8ad96f28215e57c57d392de4ab060b7a825e88f2be4e8af212544d556457c6a86ab0e5042bc2d46a8b957d5d52c1792dacfa962da2c2565730b519921261c39b06afa7217b2c257cb798aa8a5e9a861d4b574a895b574be96152c302b695b5f54b5dc296544932b6b395e55c0fa31268a9a0b333458a9216a344284598d59511fc35e59d9914d312c5926aea96af83224eaa218b5445dc57b0ea581a223c9d28c5a4b106cb62584c4a962d239e33e62d89574955056f0628d12ad8b1722cc628a11665e4af0b31562858b5bc166c585798b60d675445bc5382ad832de3022aca761d4b4bd1d0afad21835bcafaba15f5742be5aa722ce16a28c559422f859c6f1462ad6f2beae85aa72c593a011eb79666ab16a884995b15b0b324dbf0ae8ae93a2ba5a8de1425bade1515bd2f2bd3d)
(k 9 13 0x332aca96544cd06494a1920b13345bc9d2baaca6e2b62b62945897e14aafa72848a884e9515b54d052cb5093294524a0aee1b8126c5aa20951e54d2925047315d024dab32a908c584a8f2a6abe5b823c498ca13224c7915904989913a5f95f57409d19424c7962d5152c07962d51534c547416a9e8b495949424aac9494240419422cd2516f16f4bcaf56462c62cc29654bc62d5d42551024d5d04e8f2a8a4a0930ae97d2d2aca6e92a1209111e24cd104e8b48f2ae81a4b497e15d5e4b48f2a8a9a15d18b5449915d5640f2df84083caba92ad2a5a3a628574674c499109d5753d5bc1422ccc10ac8f22fd5d1793162fc5bca08af2ccc6ab25e457b525f47917e50aa214205faa2bc92216f2ccc111c5742de578af96f62d513151d0b796657c5bc9502cd6f0d998b2b55f5452f15705587362d6f025d83544ab857d512ae498792644888911e20c23c735bc612fd094d4d503156549409d5bc62a4a27a3440b35d420c59aa2af82dcafa6e52c146c5aa2b7a4a66ab202cd6f2bec58528a13145b824cb498aafab29ba4a524a0a1219a4f5310418a15dc5a4508c567c09d1e4b7152152169142929873154b0c596e9eade3162a2534a495204981fd6f1e58b54427428c5c5512d23ca9662a5e15a33456d4d0b7b169e83e8528790a5334a11663f8c3839aa253462d692a418b24c2a25a58b5340b362c9352c793155f474d9))
(br 112
(br 154
(br 168
(k 8 16 0x60c674bc8c556ca5b7e4dc474a094b27a1465043065b936f78ac98126226c09527ac194b1bc60cb72bdc70bcb2a32ac09310dd5645653d30c34a4c8d5282378b70aca7a558df936c18c307e8ae0ae8e8575b1504a31b152d8b5bc32a6e8644bd98b5acbc96f3551f029ac18ee6a8b90dd0773542ba2baac83ea126a84095d47583254474c586ad8b1562e55d52c2ba4d84c8ac9aac584e98b0b797b2755930d3d57c2d6c08b79874c421261d5f6cc6cc2be5bcb8b0e5e4ac852a124093126c5aca582ac3d9322b2424c094a5056f2bc5acb783787f14e4085bd6b4c41722829e8e612c79192296057264a0ade518b787e902142988849312dc9b052ade1bd34a2747e8fa29d6b03f595146b785ad9547c5bcb594eda860d6f07313229d6b4c4ab62c3f46e9c31af30eb58a70b58dd2b2c88d597b674c2851837b221cd8b0fd5056f30d2f)
(k 9 14 0x61c770afb0e11eaf96d61c61cd8abe49b562bd9f172a596127a30e01dc9311e1e4c361c5ab3e024c4eb3ebcb561712f262d5f2dec3a967e8382ceb4a314ca8bd1910b698d355595040b312d9f1420a16fc142ce98d57c19d31a5b59f6fcc9adeac8b6946aba1215703a63ca964d84f49b6fd8724c5ac2f6df97916aad98615b141146c1862d4d52c14e56c6ab5216130c6aa529eb0e2b231609d29c5ab5a6054b5dcaf07e8428dd665412f215e2c22e651b32425830ce9ba0f26a8ce95e1aa179354cf983355c11723c8bb8c30ae504a32741a51e4d51422f5095642c25a86a833a3c9aa3749d5642d450a529eade0c0b165cc2e6cf98b6641c3674c892a84983564172498274b919d60d9902d42ee62cb31723cb5249b56a584e9594f55f57456cbb95f15b109172af8bb95eb98142bb99917767caf23e1615dc5895d57d8317711f55c332ae90957d590af0afb0e2bc0b915ebbb0e5a94167d4b0c38a75b4326664c0ab2b985dcc5b0e195274b50c3b165ccc31834255f4bd39))
(br 142
(br 165
(k 8 13 0xb48d90be932345510c49b157cb48af2c2ae8a696d1512642bc5a4b6abeae84e860457d5d1e4574a493ad58b494115f5759916128215e126afabac396ae282bd5103c8b3156a89a22d46c96919f0fd16a5a5891b2a085dc24d672bc29a49abeae9aa03c94626c47b0e4c8b95446c9690b494d1e55d1691814f4ae8b18af3344f428260cb8ad298860cd5adaae8f25a80f23d93a15e4c8931492da5451105b4628f2ae9415a4d569429a5bcbe9fa0b894d3f5311b2538538ad9ab67d5d047aba5bc5bcd950585)
(k 9 17 0x146628cd189062d835bcb58172509693f56765495037561322316b78598c589d322b78848d159c2856315c5bcb49670b594259b5216f2c6364a70bc94237499215950b498d32a31ab592a1421e40f22d658c6f29c816b42f262ca718b26571079344c501cc47986345672cc5789d1323445584489d30c6cade0d15e45b8ab1790772d22d2d28448d913acaade61abe1560a130c6cb1a33a62c30c895bd6b034a654811bcb3156c19aa97828563302166b48355690af0cbac68f97715d2c6af92a28d831572c62b62dc354ae9612b6bb95e1aa584c180a12cc7330c544b496eb5a3e0c316ab49632ba0a111ecb87f2b6cf8599610f62d25595d11ec1abe6686a8d2b2a1662f24d8c357c5e461829cb512a5846a9855ad694bd49053a5e156668132508a7574abb0a05087959d5d0bca5e0a3264bc96959d5119a0c3ae25e4ae9691e4519b2628bc8d92d21fa5882ce618d1544b4a5e2d2669aa1633f42ae538316b18af654c35a4186624d536a32211f324b48ae1676255b0688c359cad96b0cd36a2a4c48b3986afb52caaa216b2b62d2285672bc5a45a4d5b866a55f5749553423c25412acaaa2b79770584c2ade428b59770af58c212634b4ac23166d4c28ca98511ee7aba322a8ade4ab0616f0b5212daac618567d692c467c15b6fcaf09547d6905dd832bd5d19906cd89186ca92a1aa1b5654952bd510574b190662c5196e18b2c6112d68574b3192df92ac48ca8ca98373c35a4ab12b08ae8624d296d5746545198556cc319534ab1b4eb7acea08525810a13646145a82cd5f2de1422acb799a2c65a9aab483122a8b194d634a9030ca10b791ea0b125249d061a92668189284c3274274950b19862c62bd6b524d55453d))
(br 126
(br 158
(k 9 14 0x97942a883222a2b7a5e2b82c6a8a5e53b0e06e9954bd515ac2da654c68b6b4ab18132daae2a8a825286244bd6b282a898116f0ada9a2d258c56d4d30c53b0e2c6b58374455758515d16b60457416957cb79862baa08f21412bcaf92f2ad8b05755f29a6192f1612d22d2d68b3a9a2de5a4b38b720d4158da506caba0a88af2645bca762458c29cb5aa29782757b2ba5bc5bcaf8b59672dec5aa204eabea8981252b1986508545671512bab7a8231258c2be4c98962cdd654950c32ba1411412a24abaa16f3655d644b48126af96b30caeb0a5985a4575412cc831ba19530aa881952cc41ade5046f364949692856302ac3c8af254ae850b0aa884d8930b7136504499426c857d5115ec4830a4a9662ac15eae9852856962cd515d2da57c5bcafb162ba2e2c582cc4d91e1bc97ada09920c49849b1615d23cc09862ab0e3122b6584afa724e8142b4ab60c1ade3c8b72ce2d61662556726e132b78deae95e2521831bd5d024d8769d9f14135a6e41865b5411b1574c0a52b782a5694bc5c4528655712ba614949696a55f58cb5)
(k 9 14 0x1622cec3aae2d2574c2b0215f57458823e59cb49424a98618961ca758d4d15d2ce16d61d4b0b3b4eb18bb8528bb92ac18c597719f142b19620ca9511fdbf19f56d672bc312704b16d4d28d792a655630b52c63562c2ca82cc73d636556725418934a4ab1651aba14a5a45e45986aac6588ca9462f26acb186ab12a5adab78a58c58b3995316c18c5b56b1869c32ac4b062f22a5a7312e0854b2ab7ac62c6274c4a9614a30d515b52f5042c462461b0e06149947c4bca7306c396b58cae84c8790b398930c1325e54d4bd85030ca12d2b386256f28c04c979284b4b0ab796b4bd95544534b697912f14d2fabc89782ad2f61ca76141872c6c2ae22ee15258afa5a95d52c0655835bc5bd672555d0c196725e5a8b38d596d4bda558c1875b4be8f20a95b4ae9692ce5f41692a56d5bda552d414c41635a4b5058d7d30cb48bb9632d5850614b55a408514aad95e5185dcaf23e312574bbabe4ab0613a5f45782b65795f3063caba187624a08a095f2d5b50a08be96a3c85054d0af2beae92ad2830c4aa3e2fa30c5a95d2bd8559c30e57cbb8c4977282b1b4a16a5f4c485ab3e5dd8552c69c655830c1969146d2a9614aa88bc9691955458516718729cb18b18af963285950b716959c58cb3b0a16362c5a573654950b38da99560d410c399558ca72954d4bd39))
(br 158
(k 9 13 0x4e41869c8b795f2c6ae9421422c62bd5d032aad942618619415749d1b24a8a50098aa25594e9785359515115e55a9a5f47a55114d5a47155d181534beaa2574b4b0a3c9864a8508ab294cd0a89392940c3335593122ba9c92a1222ba15226551254312079254c3132a88ada7215e57c5bcc495f2555d614a109d09d28458c624605392ba4c8655515042beae82844eab22655115f0af5753930c9513928252ace6e82c45bd4125e30d690d6ade57d5d0c49315a45bc5a4c09866255d0d395b24c35aaeade17d2e25b4c357c5a52f1e587009962d8916d33e94ade04cb16c492957d5d0598cface2ba2c58b57c97a724e8a58282c1995312aeade0aeb7eb393718932a9489957414e38ad2b78de1060f64d96e2d29795e1022be5bcb3aba0afb0ab596208f67c5756f02655d2d216d32acb97d4e5a957cc30c38af059d614a56f5754104d8a734aa0a5eb196a0a116ab1805296b254a11bd6336404a9852844d8f2c5897ac60598f229ac3abe564b18af284c33342ce5bcaf96662c1296c4b5abe4bd632d56904994213a58cb5013a59926c3816a5992656d672bc0b50f24d8ab19f2cd8316d03c9b2c38508b51b2b186c93a49abe09d2cc13a59ace1660af33e598618af0c4986de9423749d5642ac5985091e03796626cd92d239eac8f2c581a7645c119d34eafab21662842859530a948282598f25acd958d6f5741b21632cc992d62ad830bd9860c3284294b59970cbb0e35aae96b1e4b358c30cb595d0ac93a166186574b5942166379b249b16af80f22849d30c0a12fa6199a0b19666c8c897d1e4c31d550559274950c5a8216623c4c8a112a61b0a0d6ac662cb306c966a08dd036563079564952855d5bc1865085089d1bc59c50b1a3164bc1324a8c88dd5756f564af544d5)
(k 8 13 0x9c941137139282bb9420851892a24aa820d29b50d2d692a2fa5dc794e56718a0a152416724cc192a9cabe0d130a2d5415bc2f22e65e56f30aac8be81423759d57d830284b5b06af8af335490af2bea584a85a8b33063c8ac967167274356654b49262ee67d5b254af0c5b6a13ab69670b4b160b36ac2845988f6558305eb2ab392ab7a826a80ab2443c92a57816762c2c697b6a5288f8b6a5ecaa82a898157c9d564b6851ace2dac396316d2c6a08c388f8c3a5e2ce47cc3255a51870c5b7eb38c1a5e25e09d295411868fb0a9c897897b2a2be29c2bd9b11f2be6192f2544bc6894a6685e4790498f22ba07959c7b2bc4e51f66c15d14e579462521572d28f94e2646892ac48142578794e4b11510a8b0e5383c9791631732c62c65cd8561ca7029d691e4d14e52f3140a12d26199a19a15eb38c1ab2ae80932d24a95eae84c859d7923e5a4790c1ace58d2f5440b31e52f365413554d)))))
(k 6 11 0x9f15f29aae85294e04bc57a9a6484bc4bca5535390a6850ae614e5f5d335649b1659d2f50424c4bca7095132b3830a4c94d4bcaf9429eac60b3a9a2a218b5452f504c9059d4d295395b4c3))))))
(br 121
(br 95
(br 110
(k 8 13 0x39e70d671415bd5d0b295d5442dea891f4d49904d93a5382a4aca9a5945a93d3342ae57c9a8bb8c0922499ab57d8b15e189235671591822bcc55742b65ed8f0ae8d1244bdabe0b29da7485398aabaa215e2da59c59cbb8d589357d8b13513557561275394ec16a3353d0b54d4a083149b06899528c4d8548a36c490b16a88ca94116a1da5046883c96a358c50a91223345a85495159c62902b08112ba9492d434426cb51575acc1354316314b389914e608cd0ca952334234548549731fd8d06948d344a085390e152a69221da14a68946a8811aa88c1345212ad1d)
(br 106
(br 102
(k 7 11 0xb2a12928212bbabaa493b27a5342ba7694d16f4945250926c2929493d16915d4f4424b4a969294d15b29a14d4a55715d5bc9b5b4494b48b508f1568486755d2daa4a124f415d33ea5a129294d2342ea5a94d24a276306a4a124dabe0cc96f5a429ab4ada1363065bd7b0c1abe32ab7ad2aca4a0af98f2de59d7b0b3a3ab48da09d20459cb7aba9095742551)
(k 9 18 0x13d2642d2928545411514952f2ba5dc1c35449096959c31a5a5835fc2babd8ae9512442bad2ad24856f1bcaf0aca6a0578ad9369e96ab484d4c10ca9592742ee498bbab66093637e0d6ada314935dcaf09b02ce9491a26c5913c9d12e0b2284629822bc930398ab89b0468b2278a124c9d15c2ae2be1e46715f5ac4d93a05aada949353046b2455d0bdb1e27a27a60abe1915ad575453b04d98a0c512648aa22b60ca98f5bc49932a8a422b21420a162c5794b276628bfa6a11e4d9221422b21e473136ab8664ac96d2f264459d41142488caaaea8832a284635444da424e855d512420b48f255d4b2920954d462932ae8ab9da2ce3145753b2920f214abe8b9544d130410625c911571692c2a594927a3982de47aba55c4f4ae8ae8972aea4abe0baabe5bc8f14ac49360abb12504bcaea1725e55d4d4b547418a234ab14b2ce3989b13504886d4949aa9626a5444da82b78b388f0b38de5dc731360e662ab60c6a6aa892f05a448a9662aee28212552cc518b31ea8ace49859c5443157f52c12255d514eca0a3a17f2b2a58102b39221596446d5452509297d5bc67d570beb16a88af862afe33a33e5ed252354b0730af136c482fac69ab4955f2a25ed3b0b5ada122c6a82ae8628b32fe0c28f23584d8bfaba52cab89366c9119116f2a25f43226497d55dc11892fa6457f14b16f2fa2ae4ed91574574a5a8217b644b795b2e62f63158b5448d1b535274024c730d626d3b624bdaba5b42bea5a4217d3141693155d4ed1d02cc8d5b41ad5f52409b1ac49aae52419f2344996b55d7d16b16b2fe56d572f69da6a608b488e96524a358a59491cc252b680b35f569059ad2c4a969291a16d524a093605d4a51655ad89252ab82e4674c58b32357d52d352d509))
(k 9 17 0x1991521fc9d182dfa529d84a49d53447d4955c5dc988a682de318b794acc9092346fcb78feb685dc7f06b166274b69776d41496656d161424c5977204cfabe26262a962620794eca6a5229a1495dc56c9f26c05caca6089d4c46ad3b0d5a52525092357b0628b54a42d53d0b55256d14b27a1564dd491925355f5744245854913b316bd96f02a58d2e68e9652de08d57cb7a6e18b2de1951cc4daf640a5e3f82a464ade14d6fd6713e3160c92056f2ce979462b6594df96f55d5102764d8b9544ba9da0b2a761672aea8a62768a88a895f52509334e9067d392941ab4a49d159544cd16502ceab91a5953908d544a505b53b29a948ae957524a899a7682755115905a5772b2cca962de14aacaa26685f5692ba2b65b45f55f2f60b3a521675b5992355d2753b04e8518b118a2957d06d12228c274c556459cb7855aeeb2a9616e2ba628598c5545370872ce129312b382c56d2caa59595dc2be59d7d03156d4a55b0c55659f4e459cad8af8234a3315692f618a5ec2755f5753b4252514d0524912acbe8b50b504ea765355f23425cb702649d2fa9d98aae82be5588f525212de14a4945a8528b509d0b52ca6085f4b396a1462d4cfa4a8491ab68c58b52fa16a88859b562ae2d44bafe09116f2c25ab323126649d05aaca16a275a54240a51ac6733e25c5c82ca528b512e358e66091a0b0a4a2d46b2a55f15901cd613058d023c3c946245590c4b16b0a1216a1562fa1cd5f67c27577574c552c032b165184696f2accd0518c66d4484ab8c593b28d7d0499463344e82a49916762ca3242634abb12535a50c5946b28ca0a32ae7c84e92215f19c62d6f2ac8d2942c259c912de28d2514b19511ab08c5ade023c4e8795bd2f2e616f1bcd392f52d8b2765195731551474d1)))
(br 89
(br 104
(k 8 14 0x29a5bca3ada6681e46aa9a7085bd254245bca69414744b811adf94b282b78a894d11a18a2349d0c5544709091ea469462d457057cb513c9302d55d0b54854b29a54425e57d4b29a7a8c1951424970a587a95957c5bcaf96e378cf8a08b75bc1e44289616a62a964e4534570a924d5f23c3762c11d5ec3d55929d7708e96e2d45bc3d4928a3a12cf91e092a965056f02ac5cadaa596929a548b791d2d2534e10c584694a8e869d4b2de92aa2978252b495d15d4e4f52a20b955cb78234a55451d47c870f514755c23a2c4970791bd5f0b4a9a544474588cd57c2ce57cac92651d9f23d3b)
(br 112
(k 9 15 0x5847f0bf9571fc102b795e9a82b53509aaa2769522822bc50494aba29655ca092f4d4b508e95d1e42ba3ca7211e8485788f0af11e14d5e4ae8f29c89495115d0fe2bc9788f4d48ea125181fd7d029d5d2d6a682655d29a8e815ea5a6a5342f2ae8a89614251d5f47914b06255d52c4bca59675451d0655674a4748aea72a691a4e8ae852d6d2ba2bd3902bd6d2f25c54b2ba9a811eaea968e96a628584a4a124f4234649da15655c55c479da2c28482742343c9023f9690f251d9f1472be9d88723c57aba4a8ab96f1510ab13a55c235511fc479da424a504591e2a222c475092d23f851d0913a13b22c4e9091fc23ca69292bc8d1691295742bab48b0a128e8f2628ae81fd612ba23d4905754b5842d25748f156a4a3a11a0ab1fc5748f22c5845854915d4a4af4f4b533413a4dd4d1722ba534a88a88815bc5ca3a2de5445bc2845ab164e9371729e9b22ba5445753b03caba26c6d045aba16f475093344246ac8ead227661cb781e54126a3129eb3eae96a147574668a3a12066aba24c4aa12b4851d0905756f22ccd0a094719a8491a09d574282ae95126a848a59472a2504a6ad23c8da2964d49e84983c96b4f5691412961474a4cd0498791bc32a9487951d3d574b52bcd5)
(br 108
(k 8 14 0x8eabe2dc528de2fe23a1eaa085b8b54f56f1e221257d371fc2725bc5c9411aa7a80f26284eabe9b8274788fe3064fa96505250b705709d1fc53a965251d5dc03ca3aafb06378474acabe51d2f0afa3a8f9aa2be5e824a3c93a2be4dc4756f1bc474518cd47cb70b91252ba29224aa693d1e4474b53547881aa8f89eab855caeab24253727c24a668a093d5bc2942d4a097a4e8929771594253709299a788fe4d847cbd1471474bc8f9aa2582047884948e9023c47f08e8feabafe0f21ab3169e92e1472dc6f092a6e3c44948e93a3fabe18a2746a8b905e8fe788628789612ae65d7f035b6665c5748e93d32eb5abe2b827839e27ad5aba4e4c3abe1e26284755f5446b62c53457d5d2a255d3727d3b)
(k 9 16 0x296b68408b95442925356d47c13b234a482748491a5256d14d3145255f5744bc2356f0b78b92342f28ea891e04f21c544574ab8d602d56d55d4947c9b27c16d2ca535912920872eea491d26e252a6aeaab866464909098ada57cb7aee1b85bc97ada4389d52c2be5ed4911d2925bd0913b2ee2445dcc593b5ec316bf96f5b5295743243256f17b2de62c46a5ea88fe0b51829a8ed05bca894d5ac8b16a14926c14d2acb089d52c1615dd752ca235571fc4388f14725e57cb78b78fe2622849f544ed334e90cba9655c5b48d17b03ca3a3d55f19716a14b2425a5092352f62c2d2574ab97b51c0c10f2e19cf4746f60ccbabe1512422d55f10951d2f01e55d3d455c5aa3a8f9362ba5444d87a89b1e53b02755d2d24851d19a16911aa59472822d69aa1208d12ea88ae82791a5a813552d092d40790da2b91a6686ec583345a8ae93a2a2cb8aea3e24d5f01b49d16aa085b4b513a9e9515bc16ac1848484b3ebda8e4d84f46696a0b524c3129ea8ecf8bdaa212651d694ec8f02745767c33957079035aae8483d48eabe0d6ab98206716aaf9570ae95130eaf9571ac16aab95147ccd26c4b813a2d45b12e49867d6b062d8726d692a255c6b4ec9f18f2ee0a88f2b49211670ac8daa59510acace90b9e26c5ac5445a4c559c8f24c24265413a849952da4746f1069785ad5106f2b2aea7a11619c5a4470ae959274a8936a082357752d6f08eaf6334292bd8b519aaea3e2ba2ba7a819a468c55a4b68b697b574a8a122fe2d24846295160cbdab20b498a545671692422d58304859f574276ae96a19f575095ec8f0cfaba4a49e83353d5b44f4624b6b062422babd8b52749b0b4aba629515bd472bcd5))))
(br 87
(br 112
(k 8 13 0x57539015642abaa082baa096a7a84245bd511ec2965458710916a16128d5d5bd4114b0ad5452f4d4c90474a68915e431e51ca305e56f4742b2b7a6a9794ea8852cac94e2d53905bd7154456460c97aa20b523d4b4d5090a11ba234bb85a94b29a8e8b79472a2534ab0a72124e85a972d688f07b02357f1bc53a9a9494614d52c60d672de2ce52c59c7b2decd818b4a46f28ea691a1672b29c947296bb81269dace2c2a594d47479574c516f0a8a3e5bd6916f0c551d5d0aea9616f315512928482bab08479615251d0a117d52494a7a5a99a14914b4d509026a62a12bd83c922a8818a4892a14117952c6153d2d412951c52cac92648851d095ecc51e4252419490478ea4d8a13355d0c5029a8e8f262aba06fd6728e52cc557509058a3a376356c7a7a5a8458ae8c7a120ad4742053d2d48f142534cd5a4d5)
(k 9 15 0x5eca88b508e959304ae8ae99a3e85a96b2ba628588a5a6a152574bd192151296608c547416f5456b18a1365bc4d44d982264264c918aaeab22da54444464aba2d4cd2ac5445e8c516716756d3915d0a09462c56d0aeafe4bcb7a6a17f15d67cb7a6a62828d5d3055914d2ba669e215d5642c2ae829ca3043aba4bd3504d95157521564c916a14d484cd27414129284a5e0575694f4b933412924a5255d5dc484b49ea15b574595c311eb48ceab660d250aea42a394942418959c34a94b3eae94d4ed7b0535692c447c950a6ab611ea3a422baae9892fe19f5754d17f31e9eab64ec8f82b29089da521791f45a93aae8ac9292922f22755d425475ec14913a66aba08f3342b6534a489116abc851cb523cb15a56d26c27aac85095d1368e85652105a55926c5693b1e4c91252421595749e93b02848f8ea24c63474792e408b1368e856a4a368a10b90aeadeac8aea129099aa881ec1227892a2de30abd97f564b68255674ed5d13b05f4bb9591e55d52d1d16f0568594c199f1695dc79575090bdaa257469464ad2aca960b10f2ad82d24987959d5d4ed250b3aba0b48f2aea3a1224ec574a8ab292a9a62816f52d590a8ade524ac8488b524d0915104792611e3156f52c4f4bc52c5655d0bc8379593155b15947d7b05bcaeab252cc515d2a2499222ba4ecb51e45748498b13a2ba424c523e0c15745bcba86289d5ecc6a123686291f244954d4d5))
(k 9 14 0xafaa25a45d4b78b79169ead62d4cd0494914ec292534a33d4ae83d47348418219a92ab20f5574a8a820bbad2564b295d42460a8eb780976ccbba42534f513b29a564a885bd3715b4eccd4941a5156534cd2b2a89212de8eabe0a08a6a72459ea0b562c2442b4a6b4a5ec7918214618ab38cd5451d47cd10a0aba16a5749c9160b7946ae9514740b795f2745aaba5453532447414d62cbbaba23ab794611d54429ac597713b59c5dd5957426a5355f4e49d31416a161524a6ad215f31551474b7857c8b2a25753d334e1049b0e30e9b81eab2a6e584a6829ab393762c29251c7f5dd5d05aa7a27a9284ecaca4a4f537172b4afe19a19aa68c4a7a11d534494b589b4f55127207a98b25c5f2e45dc1998b0909ea1595753d04599a1369ea4a278ac9091213d4974dc19a92ac2af8a0828d1d5449c859c59c3ca828e9725851f050827462aba2f466a4aac859c13aae9752ea644b3aba56da52a251a3a18b2eeae9eaa085752151c5944691d03846f28ca11d21ea07d2d42b27a91d1bc0f2508be4db8e2b23d460814ad289296b2751d5443d55d62d3d5bcd9))))
(br 95
(br 118
(br 102
(br 168
(k 8 14 0x5f4a6bc257461925165424b78c597d2de9885c5491d208f5f42a56126e355091f2c683183a97312511e214632342a44d9250e21362748521c2ca9896b2ea5cd1d15d2ca9dabe4dc2be5ac98b165cd6f2ac57c9796f097b4e59c59dbf1952e2b78ae18b276df8b395f59420c4e96d3e4ab5ec59c57c978c625e57cb390e09d57cb387ca6e5281f22a5bf62c2e64e8f957c9b956c68fe2c217d30c5f53b56cb98b88c32fa11d2054b1a731e30d315bc2046fcc78be27a4c4a6b6230d670c58a713ec1967186131186324750810f94c4635bd2f28c11a8e84795d2ce5ccb92620b19672dec2a625c4e93f437ebe9712be4dca68b28438c36ecc8a764c557)
(k 9 14 0x2ea58413661af62e2252619fa2da0f93aafaaea05aa3a595751fab8abe9e8604a919209b5ec7e9865946a831a548c532a4a8bd15257cfd30c3fa52a68bf8bf82ea538c35fda7175186bbaf62ca2ca1aa4a58d3023688f8c32d4594664c694d4a47f57d4958c04d8509fa61ac6948af85a87e89b1832be32a60d7b355630438810f25a8b08890b51e460b4ab6a52136161355630fd16a23c989675b4b94f44a44f4675090c5161316bb9674a57b1991924a45a873c5aa52bbada1b11fc5a93d026d9f1ac2ce468c08da10e5a97633a6c4444ce9b15dc7f4a55f4ec4a4354a119226ebe8c197733e4dcca83c8e52123057d2340caa5260d6b5fc5cd775b42524697d0c291a2846499f1b413660ce799f6644a5632d44dcbe8cf90e2ee5eccf91f2ac7f57d495741812eab69634a46a8ae8b186d4bea52bbaea0c69292ed9f57c252df8324bea52ce8cc98d16a988654b5026d951162a451a52cfa3eb6a922ba0bdaceb0a4a2faa69310bd95f574674598c519d1bf4c59119d1aa31e6fc8559d6d4a53b1652be2c257494a765242beae9494253755c5844f94d1612ba4c4a69562ca574574b7a622e25f40c6c18ae9652ad494257b1810254c08548891adb9584aea3a5349e874a627e830a595092c6a482747f2120fe634abb320c530ae38888b9356d98c098d62d610438b78fecca7a2fa30ab08bf9aaa4a3a1929294d57c3326057d1aa0ea2ac3f9ab0ab60cb30870a32ad1f1612de2c6bf857cb2b322ea7cb1615f664b8ace9e854a9a1722cacc8c549426c5282eed0ade5f4a693a2fe60c27cbba12324111664713e4ab0e52e5315b54b))
(br 106
(k 9 13 0x2a229aab89a8af85ca52ae96a2820f29e9fa27a2ae4f4a09ca2824a45049491a5a82a222c8f15d2853d3f415f5446144a9412a27e93a2823f4af82e49b13d3f4ae8a0ada9496a61ac614a2524d55714928255ce5024cb54d41121d44c86659f24cb5094aee5f4c8aae4d8bd89497955c5b4af8bca6a5a986ae826c2e461af62946d06457b2d62e53555d514ec5e4a489b1612ba4d4c1099292a8826c9a8b3aa24e82c2a58c6a925455f27660aae15d5249e85b54913d5d46d432aa494107552d6d5749b1750b92f2aea6a5a8d5995172050972a8a6a15f13e2944cb1216109b575895fc2ce0e650aba584285512e54b03ab562ad413f51d03045d91aa4811abd8729651652355f5245b5412de4d457c136a49612654b2d409b1492755f574a085055d16f52d351412922ba524c12a22be54452494989282ae8a895b2de9a93ac68524544a49790b7aa2c895b4d49d13b2ca5d5b92fa23447a924a4c15ec1655ed492525049a96a368b093b2a21325b429667c49b7e47d5f5242ba4d88f1265acbb8bf8b512608f6456f57c17b30a5dcbf93ac8a769a86255d2da0b696aba9914d52955d09)
(k 9 14 0x2a29d82e5514c42ae2ca5b48d1522ca7ea72043ac2a888b1260b14e48f494a085c829a518948b955ca94e40b925c54a72544fd1572b6ce8b31572a2b3a720a34e4a527424a9c9511252ba468928628cf96749421d4d4e4a905f5390bea7250525274fd58cc30549861822ca3022945caf69c9511b42ba5b45ca722da5845caa25182ca5295d30414a2e5910be95d6455f06748d32a5e5915b5392a2aba7603794b12518ab0862c631324ec9d28cabaa20c6a965755f2a20468c51cd4b27603794a5958b276a89460b952ca495155cc109914632a4e8b90468a9624274c902356149425d6521c544928952e54b027454ac654525504fd474d11512ae5749c96d07f16d52c52d6f4c42ae9c83f8a59511ccab055a729ba120fd1529c9411392fa504544b94ecd139428c5a99f1392a2ab8275392a2c582755109d4e4e913931418f28d51062d6d275392945842769a85298b2ce4d55113517514ab1823e5194a11f28d355b53927455c275390ab96f5843c83893ab6813a4d8e2315632d4c314129655c314519575442dac5818aca9752ce54aa230259c6296a316314c158447c0c528c7310e608548548fe3043056f052946b3aa255a3a2ea5944a85498a15d4ec5954b2ac0c4952a88b55d537028aba4e8294ab04e90a2d56108516a9b828c5aaca748bea3ea485bc51aa22965442fea593b62c146a58b527655cc50b559d614742d42c6ba8b52a42ec4e85d96728c5bcb55b4152c68a354541424dd)))
(br 116
(k 9 15 0x1fa4d41511aaa693522d3b07eac62623543545f5571ba9daa219f13529aab9aa17a1514f455d35354b92622d25d4b1a9a2d25bcb1a7a5b8ba8ac9ca5d5692c69eabe2de0be956729653e44f4b193b355511fa66916b5827a6a80b58aeaf9aa9e99ab183543342345b9aab4a7a9d8a5a625a85a46c9ca05e9b29eac62c65a40d558d4d6241b2c7aa29d83f4d94c54109b96f5442ac52a725041362425a4b4ab21e4baa6e628505632b26a9b22a4564544c6ac6544ba96947cadad616b2cea88afa425d416eb1a52ca99aa683282e5632625a857cb53745ec5a4b5aa213612e5bcb758c544b18c6ad6ac8c482dd5f58cb535439ead8acade14d159664baad219556d635ec2b2b48479292deb1abe0a50ea478b79aa0d514a468d22b61365856f2dd513353d09116a4e5350a694117214a2f48f0af94d3352958c2d6a69414c4fd30c0a8969166cea92468a095f2f42ac1469c97a5bc6a9ba11e2ca5d4bc845afa348544a5b3a2f2544ad09d856abea885e89b5bc6d09b1260b3136c897a2b624cbea76ab8132be8bd52c2924c93b17aab96a2ecd54d509)
(br 114
(br 106
(br 132
(k 9 15 0x5eac6c59672a213a2d66c823cb396b2dd8905bc4db162ccd92cea8aba18b5bc16655b0633e63cb1855ade56c8f16316367d6b176b68af951058d5f2a25ec544b32b2ce91a11a19d5ecaf8f26682f64696604e912ca8c60ce9795fcbba96558b18a596347c55cd094b2d2bcabeb68bf91f05592255d6d1832765f418c9d8ab2345baf65442fa4e8ad16323c60d1f57d5d52416659c23c5991aca830659ad256413a58c5988f674b3ada2fa306ac96f2b624c2f2bf956ac8bf8b360d6d0ab6249b09b126126b386acb7ac619f274b18ab8b7ad25757926c8f57c2de558ceabe2be59d895454b0afab21561122442448f166caaa29b82dc46ac608d624af8b75a417957d6918356457c24c5bacec4aba9da4a0ab31a5ed5919d31aa8857d7d116191274a882a24eb3a62d7d5ed4b15d29631a2963c8a55e406e5acab17a1775753b1ac31667c504bd19f1362dcab5bcad91e48857cc49790bc91e5ea965a812623d912f45653b55d35)
(k 9 16 0x15104986317a4d85e8d92d25ba8201b45eada4d82449b2dc8f05e936544a149458c1362dc8f04daba2c69e942928624b693613d17a5b5692dd4104f4ab17a489574d449431648969166a094d1255ec1834f4a08de33e2de58cbbad208f2442cd695b45357b4949b03182cd691bd6f0a6ad25ec122ca94d2352f19529ab3aa229a494a88126a68de30624a504bcade559229a95eac8af831aa22dc27a535690b72455d0b914b15158ca68b78bb29a0afa9a4d96704d8ae0d655a96e1adab482de55cbd8c60f213ab785b4791acab26c0ab57d371512d22a25ecb1936a685a4ab8916754b23411e4896eaca4a66824426d592da5e5250c7b122ce6356d5042b29293555c27a5044f49311616d2f2358b30c48d250a4a4d85b5410abaee2b22cc509369291a2da57c26c22d7f25cb75a41895ac625ad1a2498bb1891bf08ebc83c96606e508af9165041764996a4d8458b51890b3ada534be9895a4aca4a1595b54123434662dad1a25ac4dabe2e4bb92660cad96e0b55dc19f1e4b55e42d65e4c19225ed594d55d01694f56b63c5ad5f2ae458d15453b))
(k 9 14 0x5dcafaba5441835fd694dc52862c7f1a25bc1775a537494cd01365bcd95749d4c45445445452f5a411a2ccd152422c11a13a53469494c51a21491fcb791aae8a331a5bc8d2ca6885fd6f26e0812e6b7a5e9299aac8488692a20af8fe2ed5d15d0afb1ab49a22b25752523459cb4a829d8574a596f22ca0a625585349c96f26e6285ed6d14d0d12ad692ae9d9312c42822be4daba1255e4489414dc3f44d96f4c44dc4dc4ea8259509131098916b283196b504b90ae93922c5dc102d2897ad29b84bc9c91ebea4a1392d2ae8695a4ac97d4944d49bad25a469575252725789b9229d8274af0469695748b09a916b7a620bca6a5954b06d0d292a962f2349422c5395f42de9a8565250692b29cafa4e8574b2a7608b126318b796523d4b2ac0b111eb485084d09b15e318ad91eaca4a2b29aa6e8498a2ba22c9b8ae941057d59574ab4ec2da594ab282849ba0b2ad29e8b288d57428425e169234c0a96acade047abeaca6e9282349ba4a8499a5e84c56d2922624ed3509d95e16d4c4a485a4bd0beaa255a7a66855d312e56b09ca764c4b50b6a763645ca8215609d2f2558bd52c2ac5ea6e0564c55a5372ae9d8b9494f9))
(k 9 13 0x13928227207512aca8a55049d024c4d992a6813622c6b2ce4ca824f4d558c18b2de59d413242c4534a093a0af2c4529569cada6185e8d50b197a4d858cb4a761812beb1a6e5d42c6ac8aca76181585392824e986031ac2b18a8818d6f14eb1ad60951aaaf8bd2be2dcd519a16f3545eb5a2deb5ac66185ad5f0cd17a17b26c4946693e26c4b986af9aab4826c5ec599865acd55453b2629e82d65ccb39796945acb396365429c61aeaa88a8a7a116136b284c94b3145a8495590991860c962c61aeaa8857cc32d64953d2756f47419a4ed511630ac95e15a66aa2b584ed515044e4b185b5211b2b78b197526cb19372bee78c48a52eab796b544c302d6b6959544c359c4dc2ce68a7216d2b2a886c8b52724d8c530c18a2d421c489569ca7627a66aca2ea1569c857cca93a1865ecaf0c34e55902f64e98615e55d6b54462c2c24e96a9ca769a8ca868a964d432a1b25d4c362d3d1512ea4849a8548cd16ac58544548b5655670618995445a92129662ac202ca389a2519b15bcb388713226a59471244264a95442a259d3d2b252d212ad1d374f9))))
(br 112
(br 87
(br 156
(k 8 14 0xad8ad84dd8f3154d050ab69a817762d7b2faae86e9a50f220447b164a4c50dd3d54d03742dd7d25262a9a2527a9260fd0a10f22acf51690b48f2255bf16e62a9a8f861cb4b0a314534f556d670a883145bac62fe28d675341735ec26447a3ea6956c596126e978368c693a37ebe9371bf16e94813a2ac9518aae9ba0a114d2ba3c98a31667cc09ba9a8b495d14625256c634a327439e5ecb1b164a46d3d55915d31e31e30e2fac79261223d463cfd29d630b0b1e07a89d2fac58b50a69ea2d5291adbf59c32ac3858b3e2b26557f0bdb1e9b96156d3d)
(br 180
(k 9 14 0x3599f10966cbb8f22eeac85099aa38aca6e0f22554106b52414e18d1a4c50b711f31529334244a38933554d1510504aeace5a8a3b3eae8c3a92544cd0a3951314ab5f423c424d1aba0cd14662aa25056f04ab0a0956145a96631e5343365fcc79b351d670bd30a5352f315610a095d29a18ab08f2079544a494d4bc292568a1334d547451cb08478ab0a112a6aa7653423e58cb392a0a133416a354c2942b3a8e17733eae86159f2fea3a769480955bd2f19515ab3a8e5453102c59f2b616d6e4b08b15bd6714d4bd413f40285474a4989413f4a4830a5e4b6a8e56d292925a96206c4b56f4b68b699530a254fd4a4ae82f4588a388767cb696316e8f8932a529534252cf95b08f11a6244aade11e189366be96d4a4b5505672b27a82c23c99a2b45e8ab0ad1420b599a388ad0a3a527e92ac2863ca10ae9424884a8b19427e9aa0ab0daa686345892a06f284588f20b3a9a51d292a4fd3d42b4284599aa5840d5147204a11bc1ac49ac23c8c68359470c5b125ad6f0a399b574adafe3784a8a12c428ebf987585292d53d)
(br 168
(k 8 14 0x28e53429a2baa396f26a4eab209d18a8e82843c93a375354bc2b462897a6a2ce2ce5ac46a5e6a89e89514d31459c1ac478cd14759d1d29a6a8356b7a5e12a2b256c9d4f5355ec6d01324ea7a6e8b094d04ea8e13a9e84ea9a6e823d8f13a8e92a29a16f4bcb3a3a6281b4c50ada6e5685e58f37e5649b89898131656462cbcb86ca8bc99163cacaf6b78b7ae6195644acab64ea6a51829a1d432a5349d2b49537412f27ab78aea6e5685583685692a4e9ba9a8a688e9354bc2de9a911564c515d14d1e42deae94d5642c6534bcb565b40f28e8b5a6ac888d4bc15a3588f0792853d35491011e2ad95264950674ca98d4bc9912f5042653d3541323256f0518c0af214664ade9793d4d4fd)
(k 9 14 0x16718f32a59cb502d59559d4104e8bd565350c399552414d1aac68da15b4f4b53342e24a53d0990951aac48c917f2ce21c5ba52a68a697d0b3a52ca84e8b393d4a4f5047afa5b42fa5b4b0adeb392f27a5a89793d355413f563048b12424274b09372fe5bd350ada827a8948468df99f4746e9260793541426aa52ad96f0f2665cf19b584355090614b52842d4bd8a166c793552951c28e4985dc355892faa3b3e73c6e96a2fa6b4f51aa1ea25466cc5946c48518e7b2ab0adea082c2374795ec518628ca8bc8f26a9221292c24a84a9aa7ea9ab38628524a0b3e5ecd50d517a9a8bf8a6a8e4d451c2cc6f28e4087954770dbf1acb78212a3850577386bf97751dcf67c5dc23c3589551cb7af6368bf81d43c92a314dd1413d4386ce94d4d4a32740cf8655cf26abfa52a698a2de33e26a5058b2de4e83894d26a559ba28e08f2742fe9498a24c7919f1775bcdf9470948bf94770dbf2debd8d66a922ac8b39612625dcac8538d54a40ab2fa3557f4246485fc25577354b0a52a38ce9954dc1464a96117f0bd8d68899d2c25a82857b16a6aa920a12c2948252a39461e47e92a2b26aa9a668c282f5851891327a8aca6a4e8374b08b72545bc1acad8de17f3125ec9551c5b93a518079274953742b5350a111e0ac8ea5092a147284790791ac0b2634a11593126eace6a92206eade624559321aa2b4354c084ab0a2de9a942949fa1351815c42d630b2a28e21c584b7624991872fe1815ed370b3585491950ca8de3588f1953029a81cc4e8d51bcc693528409d1adbf0ca8de19b5fd6151cb34a4b54f55d))))
(br 71
(br 90
(br 171
(k 6 9 0x17d52498a3e11f5f51d2daa485b55d4a41fa9c8b697d4d45a47e8b6a6a94962cf8ae95b32e4a4988b68c795b16347cfd1ea9cace26209517a9cafa15b2deb88bea722e25bd094d4e9)
(k 9 14 0x23eb392f4c4948f515f2f68ea8e32ea4857dab4f457c32eb3a824bc0b4b1acbabe9eac62c656c13a654b1a7aafa722ceae8ad8316b3ada6055f05b4b8a82c795f58ca38b38625294f55d73c4f0b6a8214151cf523a2be56c58a7a948f529214965d1d09b4f43629e8ada825256d15b47c8b07157d1aaa4a12094b1a1973a6d8ad2252ada7a0b4a7a6a9375245c4be859d1d42459d8b2fa6344da7a10959cc68b14747045e9495b569505630a3a5239e39abd85b5891712d2d58d497158d5f0ad9895ecb1a6e9e833258da732aa08c49634a45a49eb1ab3aba16757457435665d6d2baa0ac61352ba3d54917b3125f4316b697b1a7362be98932ad5a7aaf8c293d2ba4d4c29a532a7e95d26a4f4162b693d57d2913d4dd5b4e59f15b2920d51eaa49414741660f27aabe17d2c2b58598f557c9ba9218f26ec2ab69e83a41973d4b167c97a820cd4747aa9231e5845a45a5413f4c081296c4ceb1aafb2e282282604b4b1eada7ab184bc7aada1292c2ad9fa0b157c2f2655292c2ada6a0d2a524dd5b2c64bcc786757d0b331eb6963094ada5842f44a9495f4c4b4a1295a459cc4ada7a8b6b2aafa7a9c8bd95b2d609b5243826a4b8b9e12656c9b3029eb4e06252916d2f6d39814f55b2ce0b226c9ab7e2b82645c8b896962d3d094ace13a3d4b1a7a50abeaeb0e0fd5a459d5d19b0bdaceaea3a16d66cd588b346988b185851d18718934ee79615742c25b47913a2fa574ca96158cfd11d30a84ace26a748424b4ada4d52f50417161cb09892645c4274c3b126a4b91c12ce1ab69cb5a6202b9956c42845ba824e85b98922d8b4a457c26ccb8b716d16ed58c78f561c8b09b32e2dc584afb0e17d2e2ce82846f162d89616ac795a42827e9810afaba604b91611853f4c09d20d88a16555d0d8abaaf86355d5acbe9814a5634f56f))
(br 102
(k 8 12 0x6d03688b244569aa255690368cf89eade66494abe4eca4b0e459095a424447c8b048916b78408bd9595bc370cea88ca2d2564a88e90424612cc538b0863c590d2a890928c95051d612a28e84e951534c50b49121c4bd2d2b19092a23684f13a4d8424610e62245749d2ccd52342d28884a51f1572922ae948b2a689493d3f456431aa691f524749096142624a55d1292a2a698a2ba4741954a55d2a22a28e8ac9490caa520e2acaba0d2255514f4910caac67e858cae94d22c22451d4d0c794722d9b10c18719438a9a4dad26a9421293f4a883a51115d4a429c3591f5a54d04a55d5bca38534b09222d27e94e9e85a51d27a1092d25746d1592442b2a6aae1692ae5753127a7e92ac2894818722d694a54d0538ab2de2c2544a68aab4a3a6284f4911362544e8a893d2de534224ab8ae8daa38ab8fd47cb31512b22b233a94aba0ceaba94985534254ae89b1021695745a5852445a4fd4f4a135479)
(k 9 15 0x1b56f284ed15a2b21e4c503a85718a22ca10ed18a3c85649518a2b29aadeae82c2c394d2cebd829a2ce56c6d22ca111a26a29a5745f4bc95d4d4c517b2ae7a8f2cf81acbd1da31415b5ed8709a98aa88da26a26a768f51e58f4e459c31e4a93556c18f5bca686558f5849517b3d56904aace0b956c39edfacec38332b3a821426a43d4c5b0e9eadeae830e5bc2de59c6f08d5859563c9505f55b63c19163d8b18f2e4285795bd35544fd062aba15d2a262a3a2a2564285570bc9424dc5f58f56d354245649e8912ae26a25450498ace4f43d46aab2b78354629361662b25f44a9469ab3e1911613029ea6a0b79469a8953b46284893d3555111d15925e28d354242ce4a828cbea9a6293d15927a57459d413d53906a895504a68b09414f426a5f4b9051a6a59cc2af2a8826a7ab2229ab3aae0beb0a4a857ca0ada614f526a9c9fa1473147a84e4b12f421c5347a8bd56458aae1595749c83c92f314574d50bd8bdab255d6d3d46d139026d392baa698a3d4a309e9aa7e91a29255c5189e85656f28caba6a1792b22e5351b44f4504791724a828ebda7a27a254a48aec3b1a0f55645ed3d26c4f4aca6a28e56459c312bd9671b53d57c4d451ca0ace091354051892e1b3a355355643127a808b354895646252924419d564f526a51a7ab7aba0a325418aa380bc955442bac2a825251d0ceab24bc33aae9469aa122be2c65ed9f18731a47d670b397961c9ba5e30a57d3d0a32ae56497a6a2ba1675745755f2c69e9ea9c8be99529a29a9e81b5790b7b2a1955bd352e5512ae13d65409798f61cbeac659c9561455d354e4fd2849d)))
(br 91
(k 9 15 0x14e36e0b518a45b0ead8b389e9aa0a1654bb850ab294a8e0953f4ae8b3a3a0951fa314a314759d510e92c6274b69fa13a3551d1eab3a820f23642753505193a7aab21462a23649d00f65089b364d51e458c544b68d513a2e2b18f27ea7a04e92a2b4a3ace0f21423644dac60d69366c861c4596326d295753d2d42624f44f51d1e42d46684f4b5129254509311ec3e92928c9d04a89d28c14226cd53644f4b51471594f4cd1e55d02d4a0ace8e93542404e9468e84e9fa4a84e84d9426a87ea6aa88beb788e94d05096a9e8cd0508794f466ade0adace3989b2de1b856d8709e96a21d6f1bc0c51aa488488fd2547903155b2de3d856c7926c26c4a93d0ac93d574a89392849113d3f49d059d1d1e413a16f544d52853d364524272949d22ba4a49cace079139275ab04a5396947a89c93ac384986c5295bd634f4b513d5f05fd6113c1522746c8e62c64db0e16913a2c6aca7a1fa0fd4f5635041853f419a4a8d51e53d0518730f2284c50a10de6aa3a13a2445648e9460c9274fd4d5515bc26c1facc8bbb563c832ab7ac28486551d01bcd55ed4d545474bc544274fd16a5a412a7e8ad96328e5a9162fa474a09490b98f2a68a6ac64e42ce3351d0d55347eaa21b80c51aa97a3a4d5515bd1f)
(br 67
(k 9 15 0x11d13a3346d09d09d544a315d2a227a5744e8a91b42824f49d3f49513d0b90f2282cc86eb564e84f4518f2274fd3d42e41424c551084951674b0ab22c23f53d2742a27493d2a53502e8a32e410c9a94226c2cea093504f32e9e89eada4582c2a0828cb90ad4a44ca7aae93a23a4d5092d429c2acfd11d1594d41e4b393d6249513d2b27a8aca6aae823a4f491254519355441e4949fa4e81469ab2223a2d2544951eab387a96309d5453d2a412966c8489496916d42458c4e9faa0ace4d415a30a654c4b56948b69ab5a434e36269cad4a5634f4b51bc212275390748f2b4812a7e8ad96a9c8d59095a48b04a5ab51c9a8a8a7a15d4f4a8916b78d596f0fd274668ce26a70cd98cd0cbad674aae13a11d1faa39351592745a84e87eac65453d5bc13ac88d9ab2ab8de0b08e64a4950b795758426a4f48b1472922f25b4c59674e5990c59851b12c4c6a7ab19094a4b504e4952a2b384d47915a2ce5a8fa2fa9c9572de5749a9591ec4685a8fd4f4a12744f57c16626cb526a29a2c65b49a96a9485a9392744745b4aca1226aa8ade29a0459fa1eaa6a524742b67a94d504a4ad211d4245aade29a5645a816a2a49b4a55b0f51722b65a89d59d3967c3f414d59c8b3d4c28459514d42fa7e93517d1774d4e92ce5a8336a4ac216a9499a2da524c880ed2e57d4e56729a4d44d47aab23349d55d1f16127a1993f4669092543565853d29216b2e6a4a3a5a8a693758c0ab3f4951ea4d45ccb09630af9773f4a12ce4e8a31630cbb3eaf96a9c851c6714604eac65ac9526adbaa20356b4ac28ea8e1ab6c43f4c0ac69e935062d612d47e84d56d425410b4a7a1221522751d1fa4a8275b10dd09d14ec58ad28c1992f2c7995274fd4d5515bd2f)
(k 9 16 0x25255c275311573d49a9462724242f63865f5574e42525f4e1aae1465ed475749d1b2ac8a3819d51c9d574b1b9e2d658d874f44d45044755106e8ad1faa895d4d47a94600ae3c9295749d28c6cab22a21ea6c89d0951ea13aae85ecc592a2b29aaa251a7a27a3341355ec9d0574f53653d09e8d91fa4a99a358544ae89d4f44c4475471512c2a095918713a1e44e8a115cc7b16151275314f495098aba13aac9ea09492aae8a893d3f53528c5f0274a892a4d4a30282ae93a7a9355641221f2565511513f49d0f53653d09e813a51b3a4c547254cd13d6f02742a24e49d244b48d9146b089e2a22c69b9610c593758cf50ac9614e53519c26ab085258529a3156913d09b2c2a6ac62d60fd2746293730ab1aa2c382f27e8d958cb482128e8c7a7ab4a8e1634f49aab204e9465a53d0519691b219a2746c8fd6546244e9696153d0a313a8e92a0b928c1a22549d1693346ca3a628c784e92218f4c4c084889d09d6c58b0dc9912f26fd8f5eca309d3f5355456f4bc23a2c22da5c95215110cb78b79471362793a97853429a4d47307b2542789b55c6c93aac82184f04a4fd2546b07e94d254733351f)))))
(br 116
(br 154
(k 8 14 0x1ba04f88f6a45097632e4baea175374c104f9e2988b881bab888f61da5046b3acc830e7893e13e6488f3f53b02ed5f2debd8afaae28c6446e9220ab5acc10bd8912ec2e21822a56b61c5ac10c51b2eab8b58d586e976bd9ba5f4608beb226ed571612d67eb1e4f82dd7b18755c1225ec4f08f172c38da18755c5bb4a30e324fd57d3b0a30ab93e78a62a88a885f4b09513c45593e0912ea788c114612255c5190eaca7215f2f62455116a09917a5d4970992762f4b555d09)
(br 126
(k 7 12 0x30521047d295341362f8b7a5e9e9390204d912a2a56f5040a147ccd4a54d16515f4a4b5ae2654b29ba9e93912f5048702ed950a132a94a9a15f2c27696518717557cb0a521422954d4f48f58c27a5449c89e9392dd5f1412a255c594a6a724f811a6556555c2c2b19694f48f4ec2ce55c2eaab93ea68b92de1692eaa395100f278aae5449f16e1512ea55d8723d4d33531)
(k 9 17 0x15f13716f2ad510bd84f10961cabaa20bb2acab9374e49f15121204f9565bccd4c4a08558874e428e4f8a88a90bfaf65454918a57c26e4fa72848a484da824e5635d4ed0c517b28e18a1874dcbe9613342d2584cd23d8f54434a5453755c1ba4f88f4e418aab8bfa721e20dd3653917f23e2dcaf99aba837539545590ba8b5a4255c31a06d29446b0a2a4f12faa898a30e1755ec314f155c18727c4791f2ac2f661cb593e23cf1544cd4c42ea43811aca92e6a86a8629c10cd12ebf9766ad2902dc794841363158f2a235611acaabe7883c44698a0812ec56c8d08d544234c563c5b8322949762355f3348f06a86a831a5292e629e22a49308f026c97314f10b72826a9769782ae61d5f2a22dccd2725a46c8a947d6353416319497025d5f0af92e2fac64ecb5026c508b558c26c468a116a27abe16357c2ad514bc534b09210ad94ab18a3a525a85a91a2c66548114a0ead08b195b61c9b061d6516a9d85298d019d8d2948d0a516a0ead08978b4acac3936b1abe0a32345684d8b786b234a52eaa891e1610752ea2d49b0b52b2af8a95a415f2b6468ea26e52aa24f8a884d9b25a416f5a4519215942244794a46823c4dac644411226c23c8b58d292d4b73342dea883349089116ab195957c2be9c852a764f9ba2be1b21ba2349154409f5ecd90bdb0e09b5ed9f05a9b219a2d57b2a24f8ac98909f0b723ccd0668e2172c496aafad29d8a885d4c398d1c413c2d45712916a5d936af84845a97617d2d2c7ab60c799a908b5234334164b505a921615cf1876346344b91a1221874a4b496a32a11a25db14849b57c5a490aa2478564a09515bc5352f0499751e4e782425a4b52ea5d84b85a97524227b2e16a484baade4d85d8b50d91222348b6355f2dd633553d)))
(br 118
(br 110
(k 8 12 0x5189d062ca31ac9b1574d41f450ade3143151f09d1092724889c9462725e826d635352f04e54d11f55ca8a6a1512928488157c3887917a5a89d0ad91f3169a86498a51aea11f57ca682ec6089d57ca6aa29784e4489822d4518a14f49f1750b2ace5d56f0911469785451d19f2ae9c84885096a9eabe14623eab89e84e8b14e4594912aeaf859d6512aa891a2ee57cba8cc88f9465d59f050946275510f12c22ee16aafb169c847c4e8a364458465cb791f5b57555d3512f3162ea28c1b52f1f45d45187889d2d4a126c87)
(br 106
(k 8 13 0x4744d9352a21727e9090af8de2828f84e8fd255670948892d47e813627aa25742cc509632d47eabe9e8a680b96e4a487e9928e90957ca6aa29781c49d1fa09b142948af8a10948795ecb6936a499a18b5b53d29a1fa4242922ba5b4b0a524694d094894aeaa49371295349b335570ab1491723255f13d25eb6809161c4ea5e3355f4255127c0e24e8fd0a89413f43f4a893a4244a41294255d2ca9d89495153429a5f4baac6574a13f5411e5671630aa2c6ae84d5911632daae98225212926d633c457cb684d98f0c7936b68574baa52afac65a8b395f2a216f62cb39515b42c29d85a8af8afb0a2c8afaba2552958cfd4f4504af94929a1fa65430e1fa5c89d474a484ba12af94d5452f050aa22f65445a83a93b0bdaba166b6a52ab91a0a6942b196d3f413d322489f2424234574b519555d4929a28e29a33e3429eababd8afaea09157c5d4bda8e5356d4a49b3348f)
(br 102
(k 9 14 0x13d0508a3136ab8fd54467c5a89e9515bc524a6846b3aab80da4d89d1f416a948949493c4b311d24a5349e89e89b11a9494227abe04d97651c3f56f5452f16d13628e5259f0a489eb18475610a32925352955cb7a3e17529a14929ac3af62442bea496a4d89498a16b28e3152929a7e89882f6ba8ce28d2901362a4a119c51a52a684a4b091a0f5304ba936a4884a6eab8325610a33c42be5ec9b1423385587d302534584a69223f451b0e13118a7893755d5127c4a45953105a9610a116a4dae25d4fd57cb0a529e813632a509facf86acfd57d4d05c4c294d2eabdb3e08d142368ce96aafa92b18b784aa522de4d8252b7936b68285090baa522525253d29a4d82d54925246abe17b1465b49d8285635352931416ab795f0284e0b3e57d6353418aafa7609b67cb6a8e7eaba13b262534a48a499524a5355f092b2a2924c4b50f2b693614d654fd02c24096a2852915d2c24c5090f26289293119f5245c432ab695f52498a120c557467cb3991222494b0ada9491aab84d89d1652ea4f4b78912ac518519572eaa48b29852ea2acc685094655d095448f18728e4dc5349b93155c03c8e2a89f258c544b0a124782357b18a14d4a4fd0a394929ace8c5262abafe28e0fd5753d07d10928498aa211a2a25ed37068d295b4a88fd2f6a38ae9514f48f5bc17b3256304689e1cc518a48a9654212b790e535514bc16d2ba9497d55c0a355cb1a52a694947ca7)
(k 8 14 0x4b8ad892ac61632be55d255b48f4e42ae928152b7957494a69fa0d609556cb782baa39392a2b69572c29c9652ba5453b1ea4691e47ca36441faa68b19814e45ec94a8e29a2b62e45b4b10f5255392a2af8a082a54d1ea57d3947c574a394d2a216d2a23f5415bc5749c96347c8715d29a060adab29255444eca885c9290a51ea9c8da2825443d53928c8d03c829a558f2544a34e41e428d6d2c67898a28e5042ae5ca4a29a5f45f5252ca2fa2f4a6ac614614662856ca3172c795f5b5393f48f59c08f5eccfb1212529a5b4b29faa085bc2e4ca9fa58429d7b494694ca8928594b96e425d9521c13a6542349121c25c8f57d1d05c9223f40fd2e451a4a4399529ab6aa22ca1955445456509d0c498a78a9ab18b28c511a2c62a2538b08c513a5d99725d6d4e52f))))
(br 120
(br 110
(k 9 15 0x1371511faa08aca7a13d574b69510ab942545594d414d58c848908fd5d47509ea42524a682355929a5d5393d44e44f49b1392125e96a16f2c4ac85d4b11575647d15d2de5458b13d2a25d4ac9429aabe2c65bc2eaac94d1634f55f0a35444e4a89fa4d52f17509a8ce33aabab251c58d3d1950dfab29a8ac85c4ac8b29e82ea51aa2a0b162b2544564baa6a508c55bc136a68fd26a1fa4d47d14d0a554429a3c8a50fa4d82faa0ac6544fd26ac58534a89352345349a9fa508a8858d395349a98a9794e2c2534a09352a20d50f22655d159242a689091a2727e82feab99f5645652f4d450456cbdaba5fc61c3c97f5342b26a8a09ea29414a9ca9a4689c9fa0ba2947914a604a89125d4978cfab29a8d6ce8564a88fa1511754e4565211f4930a6ab24f4276c385654d1712b29eabe2be5fcbda6eae85655f15f276d58bd97307aab24d55f6fd3907e8d957cb597b15f25ec3aa235861d372d653b160acaba3f4a6a4215d565391390d5574a88ae9515653d02655d2929e97515d09eabacf9512ea5ec2ed5756535284051abaaca7216b2baaca422ea14667c27557565353149f03a8a528c07d14e2958b0a514d272488a6a42b3ada07aa9a9c8a486aaba1a532a27ca51aaa6a420f51aa508a693b59d3d5ec8d05bcc4a6eac939024451c59655590ad91a07d2f4bb12129539534c50b09594ec5b4285912ea5655b056cb7b22518146cf97b5bd5909db52564564a14f55d0c795b28c2debdab2a8a6a09781ad5d59d4107aaba282282ccac69e93215d2c25453515b2ce14a63d6305dace1671ac53b167a83149087d2956d535393f4af)
(br 108
(k 8 13 0x5195927aad8a693d51c1752d27a846ab22d4a68f24d995204fd284b38ac89b2ccd517a9e83154d0d518ab18ac82ecd5136ae93d3d52157c5644f429a9c9ea29a2f4b098d0aca7a4959759c0f528459cb098aa683445089d535250a94f56324c29ab3832a628d55355905fcb08ee6286aa7a18a26d2558cbb0654c5262a693d51d2f14d2b24f44849e84f4a09ea4949913d2f56f04cab227a3345eaea0caac6a0a4a062ab25a5731692a2a381ea408a51327e811a7ab0e314cd0c398aa88c584bb4e0c514a4b86763d2558d4d4bca704c84f4d557cb894108b0b4a7a28c97b0e14233575534f50a699a2be14d2827e95f5a40c3b2a50ad6a8a7a9d8a08b595d1210c52a266aaea6a6228e504a885fcb98458a15d4a8845951146528ab97f5acc51753554d0ccaba09d315753d4234af85989b3553d5649f)
(br 106
(br 71
(k 9 16 0xfd11a0fd50458d291bcb08ae851d5d4a4a095142414d2ba5d4b18285a355d5f04d8c5574a693567cb78ee2de534be9850adaf65bc26c848b7a6acf8da468a49411572d236855cbd98ad28b398b5b41ecccabe948cfa82ae855d5f0b1936cfa9a0bdabaaf874d9f55c5ecc5ade9a8d6ac8bd8b4957574af855d3b2a215f57440a9a9285b4b7b2a0448912eccb95b57cb7ad20b7b5261cb3aba1635a54d05d96f28e56d5d06d5357b0b495757c5a54d157524b79475b48d0b395b5745b4ad8afac6a69473f52933463cb785642f4cd2855f0a10a6916668c10bb1823585089e4d826c279822bc2bc508b32c209e4d99a468c28ac82ed850acabab7ac615f58cac96f5ec5a4a498b5b49b05bd9d564b6a6a488b089b17b4d457d6905bd8b4a4b395f1120b091a5989b5a56d12909496957cb08a495f5b48d19531e04f352334baa52af8b4862d5f4a4a4ada4dac65a809b58c9ab52a882d448ada08a26c57cc28b2136aeac69482da5a8a10a1335290ae94234ad27ea7a27a1415bd09109013abdab29a94d1b47eaa20d58bb19aa6a4a29a17d264b49faa0829a4d976074db326d6957ca88205512d27ea7ab1a5e2de2eaaf8b39a351ca4816751c5d95b2357b18a19534662d7b2eaafa9a0afaeaac8ca8e79a3565470af93609757c8d5242d2bd96b0a493a2ea4d8b4b1608d5259557d3d3d42ba65d590bd869cc4b1aafabaa48fd09b0bb2b63144daf60d3b3e94863d955a4fd0cab0a5243144d97632a1fa65591292d5abea68c78c793631a73c274598a694238825ccc97d6c4a6936af8264b4abe30e5a54d3f53d58d21)
(k 9 15 0xaea5262a8eac82cd6d2b216626d692c69e829aab8284598de11a4daba2ba55d090a10c5316285512ba2cd355640f55a4488fd2842d4ac8fd2cc15d3f4a11663c81267e89d16a5985a8911fa4d415c9b2844f4f45245f4b49754f4176a685d5971769eac614928eae8ae84d8c514258cbab2aa6ab290abe06289b5d46554d2d227aa8ab21422a262811a3e81dcc92d262a9a4f4bb58d2f0d9af61cf634b497b62c31a5ed4928e2aea68aea6abf863535136274284c54a45daba09b4a42ed3555d9f09b0bb936488bcaf617b5752926a5349b12929a13a9a966ab850aa23c8a8851ca684f1acb30b309d937575292a216d2c29da4a1572dac39752a2a69362ba2daa69473f4cd15f1325ec2f69aab23f4535694bc4dc5086a57b0c5a52b696a0bd96d2fe5989b4a4fd066abe0bfa5259ada2be29a30e5d936488388ae94209da52508b226cfd5a42be5ac995453d0575470c3936a484c8ad95f28457cad9369e9ea53413a2f57513717751c5d55f57416922cc514226c5ccc298b5d54d5652127c53428456ad227a2b227aa389499abd851d7b12654428e544613343c85dd47484b30b49490f25b53d2a22925452f0adac69095a4686254d16929a4ed292a21955440d6a6ad22b6534ae9634a53d0909612a250413e274b196f4a4574a89632653d1ac2769e9265989796914d2d2909a27e8b7894959129284a8a7a4bd350212aea8e948b1961534a88a682fe51d295745754d24405fdcf5749114d2bab4a5215d5fd351ad5902d2a6ac6929354bc5a451c1775d547575590a392f5ecba8b39755a456d6353521314af))
(k 9 14 0x4e416d2c6908a31470934e52f04e8c59612feb1a5e538ac83c963242316978ca8a30f2aca7209d1bd2923c0de5cca32fe19a565692c614a1e42fe28c3cb7eac92f4e42f6a38b3ada18f59ccaac69095e62a9a1570548cd57d6916951d29159046b129096952425eb1a820bd4e4a494104ca82484fd5742c6af821c7151c59d412420af15f55d2908d5042944e8274bd0a3294c512133219f2f6368a34248d56539292b6847857cbfac6ac85799a12e0791264e58f2f657c4c976c396323c1461e5390ada725a4fd15257ace1632f29c9814bd4d3d42bcb7863cb791a478a683f48f15ea085347e89d94d314af0469515044eca0a5215ea691e5185d8fd2a20cfad25689d1fa5795f2de43ace11a28c4485788f18a2c629c8d5344ec23d4d047a7608f57c53a9a46a526680a56244891a0912b44e8a52a432465429ccd5a4c558c146bd84e99229a65419aa6ad23f5635441675a459c2e2e796f62cfd58d414bd25))))
(br 122
(br 106
(br 144
(k 9 12 0x2ea578cd0af2acb4aee5bcaf8b482bc6c91ab7b2ab2825ccf8284b75bda7084afa5d595059d095f4c28bcaeaafab20fd0d3af659c8f67c5ec5e85b899654af0c118a26cca83f5952bc2745796eb785e49b21237442423cbc982d19ab57d5d046aae56cb18be9af1954bc2bc4ea8e15ee09af5f48d5ec5b83645daf23c9360f23646689d1f40bb1f44e8f22348f07313a5b8234b30c696e5a57925d5f5245a42dc62cb1abeac82dc628a13145b862abed18628b7655590d7936a4aea23cc117622c578c516917a136be92e15a3c857957066b2ab185795b61c8d59465425d8903cb4a5a450850969624c516e0a117b5ecbe96f2ead191ee0867c8f0a4976bd9636bcc5abeaea6e12e18d52458cc785d87927cb7936bd85ac5a5671695bd5d15d2d22cacaa8e7e89496e2ea11a5986c8c12842ba5a58962c2ac26c7918b32ab39422349d17513a3888d2ce3c9761566691e0c10ca96313c9d284b703887e94262c430d1a8e378508ae8f262c2845998b6243822cd9717656d7526c9757d3d)
(k 9 15 0x634ba8d9066caf2f6b6a8e1675b4c29751b2a082ec51c9a949274972de334534af15929a52408f3055919a4d8c50b5b3e2f64e89d9829a8da1420a494d27aaf8f24d8c508f9422ec1e4baabea38bb23e4d8535593149702855f4f4b73646242bc3c83ca82b385bc579320398972855f0b39822ec578a392e4c850972c4a7a334fd5742b2334bb25e29a578565752da504a684d8c557408f5753b175524a6af60cd524a6b1a3689794929a334197176ac85098b1669eabe14d27aafa5e47c9736403c95e12a284cd5352919914d2553d06c8332579321e46cace4a84a8579323653d017d2ee4c8c91adab2de578d94bd413f56302125dcaf4a5470fd5341427ea82282524a68a69413f4234578af947282534b7015ea394d655292ba2ee63cb7a827eace4a8574be86b57c9d91d025cbb57c4f825d5f16e3153728e17aa0a125345345357f0a3a3aaf96f3655913b09b0972dd5f0bd92a05d936bda7618b1cc2844d8f22341825096e1a32845089e2549b16e234c692eaf9b22bc2824a4591890a1172afaba12e1824789f1365bc578304579422524b8ab6343792a7ea7a14d06b2cc6d0790a119c0d63c8508ceaf830e3ca523693628e12a9e9fa28e2b25250916f09e252524a68da4d851c790591591b4a491ab6817a9e9420f230ea68ba8f29494929a3693612a2523694921246abe12a284a682bea6947285293f48f14d292252524a6af628e56c4a4a6a7a7e95e12a11e1cc458af234b73356901bc975342527e89494929a3f57525432a11a5f50927423a5249b26a284c103c84697d1ba8493a23e147292af93b26c574c68bd4d4c1026d494744694d3649f09a93e08d27c5dafe2ea04f26c9a97642457484a8eaf88492947c47c8481662ed9d57c8f93623423eae9094d49525d590a6a4a5242d236a5224a1164252923412aa69fa0a395f5a49b1fa2b21fa949422921913325a489169285292348f33557))
(k 9 13 0x2ceae857d6308d052a7a634aeabe9c8aea76ac84bcb71faa0811ab29752ba909410a113622d3d0baab257413614239abe9e832a508eaa093a27a0fd5049e85648d2749929d6f0b314259c5185bc59a7ab289e95d5645bc1592d24dabe2353d13d1469da3a03a9464bcb7504b90b714116eb882b2909632ea9eb2e63415d424c68e2e992eaf84f5712bece85355927a51cb782eaa395b25c35abe37811ab293d2645049eae2068d9f2c64992eaf8b997b5352f050abe17656c9715f142234ae85d92e5357b0a691a2a4264a69362845649c94d3159f05ed69534594a6ab616e29a62abac385344db3a159574a6942165484a698aab93e9b87e827a7e9326c82b29099a2d48716d13d0c119a19c9b0a32de9a828c284b3a7a4c9faae82bd590bb5d46098757caea7a136a4a420c157c2bc468b395f47ccb8a762d392ac09091a295594e4ae94913d0fd504312182264ceab2aea6ab7816f6253d4d41355753d0990bd93b5b48d26a9cab216d2ea9c95d2c6a0b16046ab24f5211632baa08aea6a5257d274484979632de13ec582ec9f2844e49e94929a292534af12127c0cd19c5d93e4daf62ea0a131690ade2ea4ea424e44f4c11762d59f0a12de2ed570d92421754857b0608bb26d9f12155c9f57c099624624c10ca94632aab86755730559575354dcdd))
(k 8 16 0x2e205849d1aaa699210e1762d45344c8872746aa5e161534ca82de979aa4c95ea0809d504b2ade2ce6a9329e815e21cbea9a5049d4e5630a898b2bac88574a895ea0835431e57d8b544b193213e6ca7a15e57c4e8ae95f2a22ce4eafa282b0a729d81ab62d4d18b2de13a151274af59d413244bc07962ca093a5284e8a695f2acb14e56d02dd5f564a0828d3b63425cbd06a93e05a4c3a766a93e2749b0af99a354b7057d6327426cbd05a53b2c6599aa4b82dd6313a2b227658c9b16e6a9429e8ac89e8c52eaa88af93d09eabe29c9d5bd1d0568ab3349c89093e09f2be5ac2c8668991225589d1aa5795f59d3d05bd8b56462c2ac6a95eb385799ab2aa2163272b2809d5bca74f45bd4162c5648e9392423e8a126c5c44c81e5594e4584a3a3a62832a43aea0ab1aac895916127a2f655c2eaca946ac93aa882b2af85458b4ec9d15918b4ecab4e535374f9))))))))))))
(vacT 131)))))))
(vacT 145)),
(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(vacF 163)
(brp 171
(vacF 171)
(brp 131
(vacF 131)
(brp 115
(vacF 115)
(brp 179
(vacF 179)
(brp 99
(vacF 99)
(up
(br 203
(br 91
(br 159
(k 9 14 0x494cd23a282166849ca12f166af8c18355834e497ab27a849569077a7a3d4729625955f4a439457ca89c28685642725c916778e50afa3a1022cc5a85c8b522d2f27270b160f32e4384494ba9ea0cd3bc929091c25c842470ad286abeed90e1253545c85d4b55641a2cea7a5586c9692e4668505752f25bd593125a89e9b26aa3a17524aa08ac858a7233492a12728212c1884969564505753542e262d3d306334588334c190a2c541494169344d50d132a9489e959129316b492a9c9ea23a4f427a334d523a889410654d54f4a0a7270ac621a58caf8355491652daa8b062fe2be9299a1aa5bc16a9cada1295fc5fcc1a7231a354505395b4f517918a4449c85e4c4ade79a2a2f23945a8c50b31c2888f3435594ec3169e83464252f654b888d2ca146334c949423a3355927a49423a888f324a438d18ac98b4f4928848cd5452f23c29c848b8965064a5eb7973494b91790335593cc9c9ea2be1892d5954f492a522ea4f41e4624b2a4a4255105a8f32eaca85d47916abc8624c542559434eb)
(br 135
(k 8 12 0xb14ec0a35b53b2c6a889c81f56b5653b2c66a92f4d46682b28aa768682e65bc69ab2538ba8b886c86c942aca4a16a33407d20ccd35541292b180cd50490ad66a8cc8a30b59412daac9aa9ca767a820c4a96666a821413354926a1414953d2ac5049ea52141334d558c564588771790af8a09063455919ab59aa02cccd5056d4453b39413d4a45d426a5caa2524a721aca84d55104bd35544b9252435791390ca8ca98b4d52f14625e58c4a97243551494eb)
(k 9 15 0x31a6a9392d2ac8355791f69097508eaa24f4242d398b3556311d316e18565392422a24f4b9069c8b306b193b3542764856313d4445449da4a1569c89ef393d2922c49a921093156ccac61167581f69eac63ad83276182334484565394a4876dc27658cab1aa0b92b2b198b2a21ea9c89c9634ecd1090a921751aa8eaa2bc8c58872769292e045ab290858cb487cd631d6478645631d67dabe1255a47593b18131a364494b591e4c42d4669f6b1ab29e8312b598b5641253342ac419cac681f4988cd22c4189e97519a23c872d4334d958d4113117513126aacb161b227a90ac62d64d418a459e611623a9090e9d84f52508f21c519d6a8ade06a90d6dd5f04f0ce10d2724f55916916b2d284a9235622a3556b13d26a05b2cc5194eb7aa27082daac95657c083545095bce502b2b992e77823cb7a823341265acbd91e849ca16f16b4e55915f524f50dd8b0ac8a893d57cb905093156428d510988f520d8b05a5415650d11e72808f3953d09e93520421424451a6ac5aa2b78282b4ab2869c2438d19250c13ec49445822cd1a4a2c862d254d424a454a111a1924547295a8484588e8cd1ca2c82b5794d43147288d4248f08f18a09a8f2848fb18c4f45a52522cb954462c22a84aa21351ea26a346728f525dab07d87288d425515bc8f05e9750bd15a8a8cd5449e972af9d69785441eadba72af827279cb485192f54419ac6ab233ad612f25d5f62c2a24e55f2d60a89723947aabe4b90e0c68d94d42f5395643347086a8cd3954958d1f)))
(br 67
(br 151
(br 134
(k 7 11 0x62d1d3c5690769691c28ea7a4d4e1212394c48458e51093856b2be1a3394798f104c9c262ce51e63c5695056f2425d468c19a708e562c2ea2d4f11c23955f4fd590594ed15a1ab57cc0ab27896d2ca3b5754846ac8482345499f23c2a47095a182509ca1ca5d46086192557c23a928c492532aa0952788f35a54f)
(br 120
(k 9 16 0x3d5392d2b580c4b1630d25474a952c32a5f4ba8c1047459142c582857d23a54a4ab4a9e16f33e272c6aea2d62d6b493f4f418d242b594b5d4b983056927e9e91d3bc0635a34c4ce98b5bd4b02ea6eb16cf86658b6341ba3045c85097acfae652d394d5590b8a9e09ab2a5e5315bcb58b884c5b7316b594b63460c17a7682951d0a9146295253440c15d51d0a919a92942b79d61413340e55ad594f422c758928c35bca58c48dc99518625d8b53d1d5a5510285354e42854b2a24f426a4fd590baa6a9c93d0549d62e55124c0a8a6a7593d09fab24f4a8a3a4a84d492afa175564a8a3a4f4b90ed27a2c47288e91f635352723949e88e93527a3945f2f44e4b52848b08e921254474929352e42a24f4b917cbb092b56186a584247294b0dc2a44d4a596a49824a848e55a416a848e54e4bb67c2a25d89e9353ad6f0b511d2ec1da9e85a8bb474eb4fc8f0b113f2125a84749e97a07d11e9f9092d44f46689f94b2ea5444ba3a5c9260a917a2d51d19a23a4d433a9a9252d4a11a227a24a5447d97923e8e9724590a08b0a130d3514f19a9293d13f13f05b67c9311d24a4d4bb07a9d65a4cf89e9252964d56f16a6191e1425e452c9e8848ed4e59f0459425e53f08b2f2b78ee6088e91f26a14927a4d47d2725a8608c909e93926a5c89a92527a609da374296544baa3a3d4192a894b2de9a97a4f89a8f527a06093523c5b1165e8dd13523a4242de9a93d2f4729762725449293527a5c8b793927e47cb5264374212479ea26a4f4424a79794747511d11d29e9a8f55f44589e969494b10aca7a49453c2a276825d512965bcbd425350aca7e1d61d6c1aa21862d54b474a132d5f)
(k 9 14 0xed54593296a78a78454769d63d5ab0eb1caa5abe5ac30416d30d39394424989da3d43deed98352c2ea1492356939476a9e0790ac93510cc13bc0764682a5753ecd19db3ac5a4a59492722b24f4a48235094e5891da68ce557d9f0758e10b20eb285911ea9e9350728eb2ca9283b47a9751cab6a820eb5b5350425355b53152c16a394cb16616a27a758e557c3949fa1613f454654d1a7a708728708eb4543ad094d5590ed1ca109284b68b31892fa4d53171c0ed1bab699a14615a28ce54c41ba4d4b33858b0ad19a1463345d9061da2f4568cd3243b4212769ca045b2a564e50ceab2654cd49462cac9952128a94275aa2296176a88ac8a894b2345a9ca11d24228d513b405aa6a504e1135262504e552c2da5a90919a4f45049e9ca3cd5967c0c326a262518a919aa89da2b23d41062345a966988a58a094b2345a9867284d48a9462b2544418b61594f4a8ad6066ab25443b30ce162c182335590cd346494688549a357d3d03348368c10cc352c0c12b5a302b4a9182768cd1e43345485d95a3048d05195a30461942a89d647ade0b52342a28e95215127e5e86587f5d49c8991355b48e93d22c5b48e93d4fcb509e95114f27e5451d2142be8e94127a4999a14f4544d4f527a0ce6188a8f5062c8d4547aada4f466916609de29632c4c82729eabe53d9f14b09a94152d0917d2be9c89284d4c2ade5b44c44a88f166b2b86a88222b68b2a826054b125544cd2442125d46083fb4e4fd6d14b27aaf898a9e5a9da1694544e4a888a8ad27ab495210a2962964748522c2da4594b4fcb5384b9)))
(br 143
(k 8 11 0x14b0f11da2e54f2c6186474769e2a795f05a972a592e078a9e4a54967c4342d5592a278963474a788e8ef1da5ca7e2c679c0be9293957522aa4b3e0cfac6545350cd1da26a78a9260ad633e11d22a43466ad20f13045a4b9544282b4b3ea78ac81525451d3c45d50d53c335734fcf314b1da5ac0469da4d4a35ad9f0acad65a9c214b5b4f517a11632c67c15247ada708f345457c32d4b3b4b902c4a0a1211a76ada07797a375591410a0b4e5ad595b4f50b107aab2b58588b958d353c42d658c5cc5b45ead67aab2302424768b295f3d54b4a539)
(br 159
(br 146
(k 8 14 0x648f183ac9f162ce8fa1d64ecb1af2152424a896914b3aca1151296608cd1ca425631ea4ec798d18b2a967583cc66b8262c19a5a4c4a82728635753b54f23c3cc15250854a965d462d9f3b4b90549ca0c12122d46690619a3d45c9a60cd6b4ba816d3bc9116a4188b2c5a710932d5f19f2c6316594b1b762c63ada716f3cd4b4a419a5c8b50cd6e46584a8990ce23c659621621a35d49e82c4baad22e223a6cd694f48f78c2da4e4b13124744f48eb62d3abe07591ed3857cb4b821415b59d2f2658b696f3cd4b1712ea2e2c5823c798cb475692daa783bcb9b060f3334baae20cd504c48478f31968ead2a89e20b119a788e505485b575172698cb78cd3abe2d259411eb49a6047a82788ed0a319a2d4469e6b6a9e05098b28d830624ed1822f4b29d61da3c475a3aba83ccb2ad228c11d285833accd5450d)
(k 9 13 0x2f208b5049e9e215f5e4eda527a90d0564b516a3248514216a5894b5a4f14742d4304ef0970bd3d49e90d1da23a504b53c4b90caa7a27a2b25451d3c43b45a9794a41822b458abe5445aa1a758166aca2a2b26253d0eb0ed19aa791e2b25449e9651151512d28e93d6242824f569034cf55049e96aba97202d54b5b5412a20ed5b4aca7a19f17953d412b219d3045d4c4ad2a8a3a7887794b2e69482eab285d51d212c4832c569d6c1816651a765d4182659d6b7aa22a20b9182a89416254f434f30ed1ba059ab22c5090a0ab27a8a59dab685b4ac8b13ad3d0a08658f35656d2ca3125d452d653b42ca778f30b1385150b2b2a29676a7a5c8c993b075aea76869c65abe5ccf50458a157d3d4a53902c5594542a2758cd4f4b285d4ed1591c28a81daa0aea1d6d385a9e68e82a5a32c61c2c5a7a47838479a7a1513bc70a3a33457cb2941272122334baaa2769720b558cb28af8e10509d6385630b796a32a66ab29ea5202cce51e6385594a416a6681d6bab4e0b55d4cb57d3d0564b2969334e55045d45bcba9732ca518ba959634334708f35a41e4bc8fb3ad5143511))
(br 167
(br 146
(k 8 14 0xa319a3b4c68334728a90832d58b1f42a4668ed0654cd28c659ca50850808d2858934cf30c13b4b90c6aa22fab48474b10852e541051aea5442fa6356f5040b558d41061b1aa88a0ad2c58fa0624f31968ead25b4b885b54b06258d186ba96d58ca8a6a509e212214b5a57d17516d11d5a54b3c4296be85a4b6a9678bce1a60488b53d4d314b3957d1da2c62c6a084758918b505693c59f14b2ea50428c52cb50cd34cf30618b15642b49116a418bb14611a61a6a14615ab48ac89916a34cc3152142162418bb33541394474b8820d8d0ba8b1122418bb474b6a6a2ea16d624be9a752d413c419ac68a33b56f23c0a13354105ad632d2cf9830b514630d753c433e28d753b45d419f34ccd05a8a734d590a75d56f3cd0d)
(k 9 14 0x26a728ed01b120d3519ab29ca24276ade1313bc769722622ea484ed43417d4c5751da5b44c50d0634835bc5d4b6ac69a9e21651512c69a91e0a0b22b7951242d78768f522a5bc5bc5c9634d5790a08c12e4728524ed26a394f105eade1465bc5a99f3b42843b4a333e5bcf123c1352a2b790229210230d353c43b42de9a9e25089a8a116abe8bd5bc5bc908b533e768908a31352a2b783b54967cf123daf0f50a0935204ed1ca050a6a5a8609de5c82f4f50a8a82484ed23a78af2ba99604fa6aac87698d21a2b54110d22ab488682e565564b7aa2060a2aac8335af18d28456a820f515aa0ad226a504c19650dd56445430456b1666aa2c982d47a87ab1aac886886a62b482127a91e3044d4988a09352ca8485048e9eab497216d47410918250ade9a9e2a583aa5198d4d42e51d1594355162421a588b90f121a608868fe13121ab4b3e16a31623a509315a40faa082545aad28e8cd1da7885953523a2c50d6dc624b283358d5641af4245c9da35e5e51d0479af2d434d093d54121a18d3045486bc608a720cb507d11e51a6ab7aea798518f30e52ea5a5c31150a49ca60b3e17519a76814632c98aca5b5ab141262c89ca2965d4aca2a23a0cd1795b541262728f315116a7691eb7870870a3a3342eaa58a5aa2769721522d4395410989ca5d479ad21465a55143511))
(k 9 14 0xcf8baa4a27249427a92827a589592443d5210b115a75a723385452508b4e43ac5c8a64bb4e27a4d44f4929e22724d49e84d49e982186929e21692eaaca52db823c7da7a0c13c56308f5d4142618e11ea0c32d47a8bd3c44d4b90284c176c8f4e59f5ac5ac92939061ada564c114b27a4d4284b52e424a4d4ac9861822ea7a9d6302564e54a44942ea7a96228411d2d4a113c16a2e45ea724b9e26581dab291526aa882b25a48323c2b2544b4b3a4191e4a84d5514c4b2a7a19f50416323cb2b3a9e8a0858cca9296753d2962960b516247a7a75aea658a58394bd1924088e9e21a619ca58a88e68f1106a5946c58a5852ca31922a42b26596a408196a0ac626aa882d4cb2faa59e23e82d632d63146545410ac9754a4564b18eb32d4b2841595453558c698991631ca4199d169346af8618eb5453d16b0a90b12d4334698c3196c6ac6316a8a821861d630cb1996a591e928564a882c6418ba9a647a3a0c3172ba9da07d30c9888f395410c319f1592ca5b4eb2c665a96115152409290c114622a3c85e8b934c2c65387593b304b523c5d460a629ea222b227ace85d48f16b5041ea45a96cf80b5564cd1352ca16a929eaa58ba87a91d5a4475515058b02848b5640ed2e45692217220d215453b3cd6f)))))
(br 75
(br 151
(br 167
(k 9 15 0x43405e98a5b4b93ac6a8d90be8b957c1727598a7a85898d3bd590a517202f4c5324c897d2e4eb056b4a72a6a16d6641653b50d4245647a91d077aca564d50c523a3b4f1022c61858b02ac9e23b50d5d52108a8624ba9624d5093d44d4ba98b37662535282b28524c55b418262ab2728af9792ea060afa62d3524a1792eabe98b3d4989de2fa0478c55f559062afa62d3557c3ce6357d594b69ca5580c15f4ab17d22cef05e53513524a315654244c49aaea7585b4b2a125d4ed2e42426286097557c16a84ada0beaca292494a0ada5d509149146634595212ea608bc975364f515f26a728be97517d5e43d4908bcada18d2eabc8f5242ac9421825d4c53bcd552c0b9564355250b9125192cc97d0c59c36acbe9aa8e9de1592e41925ca4a7590d17515932a9894111f32a1aa2ea429de34a47d5f4745c4ca9891ef1bb62d7d06495f62d1d11d1924250d494f1149056b165b450a8217d424314c58c5b1261a4a4c40ad5049894a18a84a1a72ad208d31411a7589118615f2b2c68469d630da33127291d18d0b295f424bab8676831ac5864c62b82212c5afa5b4e5022a62afa4c4c594a31a364c5a3a7795610a0992f45b5250ad1c360c2b4beb168a9d647418adc82b4d91d69a83057931621456a2a7782d95f0c597d2125d464aca26aaf9d67697213504d58d1f45696d2948e9de18d2445e4a3062aca909da0bea3e5b4a50ab0ba28d09394d50634bd075b1a3b55f01422e5cd18a325c32f5714d40c357d8d4942f2af862ca55c41795d4c498b57cc19713642ea624a532a35492838979312324955a51d3c551)
(k 9 15 0xed1e63957d17d0e552d690cc9de242768394769495f486a12af813d4e4b4ae652cbd85c91d24acc8454b923abe9de04f4b523a779720909792e4ef354869e61562faaf90d26272ab22d22ac1deb483d472ada5f5395643564f5690728ed4247aa7205e5ab2e455a3a35684aa2af88e9511ea56402c9568e9de3d55f4fc09aada594c13b45647a8484b498a2d48b3547284844598a3cc22ce523c0bc8e55b5351da9882acafbb617d1dab28908675b48b3d4ef52c19329cab0a0ad23325ec64cab1729cab213d5a419f15647a123d5391251ab1262ad1d08f15684aa2af83bc848f557c1252f2458ab5a4853c45b50954422c55ab29f8424c5022c7a96a259e62ac3d43d4ab1167289880aca72629aa518b917d24a559ea7783d4519de3cc7683b48b0ef1da2d83c85d18cb929d4b0dd8b0d5062956b48f104e4ba9ea6c82ac86996728b489e85ea6a9c9e2ac8be8be8d55448684e5495b45d45d50b564272a485c8508b931684aa276813c6898b544908c58bc8c5316284b4aa284862cbc8c55449089aa72ac9e201dcd51752f278b660770ec5588f2e6cf8142b6b8667d8b4e4f557c2345c8608c5aca5d43165ed352ea315590ab57cd50b511612c5184793108d1591ea62892b3abe98b2ac2125648f23e62cd53940b5304771960c52f23b9aa62ced52cc309c8f5524ba9351a34f40ed212d29212344d4728ed6ad510bc815a264bab56bc8c94d432ac59ad014a47911132d5af2bea2aa893d2e41091da9a8528bd12a8eaa217d16a3b535524272ba96919d316a8a7a7889288d08491a5d4c51890c368c5a52539422a588b52ea29272862ca48ad5b49a8664cf8ad2ead192157d093d43b43b46724a2f23b4315255d43b42eabea6a13518abe925594b483b5392620c55f4baa6a08d314bc98b4956d424424bc8c5a4a2fa5b456841b168a8b296d26262ced544b952ceb))
(br 135
(k 8 12 0x27658c05ca7a92ac6418b193b5fc6189d89d85d54b3aca728c15622d3b1d60b1355253d45c8568b12222e53b1253ac831862762967591103b4504f130d630a894b58ceb494a719c27a4856305ca724453b03b5394ec494b9186788529ca2b22b457c5ca2228c4f5253ac5313d24a50426aac84f4868bd18aba850a4ab198614b57c2f2afab212952c43492a7ab19ca09eac67889e94b26a504d513931407f52cb9986242b1af27a8a889ea9224219543450a7aaf89a92518a27a4d4bc9252e54b3accb)
(br 143
(k 7 12 0x1ea50842563186a485b430d63524212364f55654b0a3285592a252caf823d4b30c52c9a861a92b186c82c4b52a24786c98364c3b452864cbea327a8c328d4f0e51da4a45f45c9d621a1ca3b46aa963c825275a961ca3ac76a9e51996ba8c18a8abe798c5830cb12a217a32d5958c2c4ba87a885b2aacabe0ac972758424bd0c328c588ad08d2d50935442475a527284596516d5f4ed06a9295fc0d55b4c68bd30c4a4c5916478c58c328cf552d39)
(br 159
(k 9 13 0xa145486823c564d53bc354869e68e811e58abe23a435594241de3b4a5a3a2b27a88a85b494a962f57514611ecaab257cf50c18b10e552d6d4253907a94608f1dec1ada09527a2c48f57c3064f4a5a3aa8a4ac58c68548b55d424a62c5891e356644d53bc1411626aaea0955049ea4a788ca9252961aa68a7a3b4d52ca474a0a963c84f4ef1253c467ced254589721da2964e47914b0a618a78962848788859414a431469af2a49291694f450476aea6a8c98a10d329c3545954b33a314c59a76555916d5048b4e43548e894aca0b49162ec8f2c462c538b91422ca478478b92c53d0d30d3504af92a929eab185281dad3a965c8f116d151454768769720a50fa285412b28e85b48eab2146a09ea16d60cb288e96d21a5b45ea2a4348eaf22da4645e462a3a7aab2bf9aa1651653b4d521a1da5c82acef21a8ea222d25942123d4d521a518c483948f17228486a82594b10ba98921ab4862aca4aa4aa78a78a48244ed1b2355650f528d830f51ca0f51e2b1a9224a444b8a9e1e6af9621aa5b45186353906ab1ab69ea0b918a6a98b45414a2e45a9e64450d5653b)
(k 9 15 0x5d409c9724593d09283b5392e48b23c29ac61891625e5393ada706aa3a2964f4b91561952f252d393ac9dafe06753d474a58ac93d2965cac6047a7a4e4b511d5e4eb32c2e44547a8a8a3ac589e8aca722a290a767985c97d0ac986594768f22fa3c4a32421150eb4d48eafa26a5c83e8c9bdea59ca3b48f5f43b49a9e25183947889a9d6be88494b3b479242e083b4a323a0ed52c90972282474f15e42fac68b697d1da5282b5213d41eabe87a8ed594aca120951621425f4ef5a45e58d2122b4509461da4aaa2a086c8b12fa28c12a6c8868c512a0fa41946a885289558d350a51863d41ea478c58a119dbb06c9ead383bc768c51eabc996a58162bcac60b1394d08d957c57c6adcb5b57952c5a45d45f4b1704306b18caaea3062126357d52d7952428c38828cf52f2a59695646342c65d4f51493b48f19511d564b2af2069d632d28ea92594c521a90afe6a87291d08e9512caa59da0c3394262a59da1ca3b4eb5f4296a891d0a897516aa59da5c84a85c91d214394b102f2a89462d4ed052af272a966a81d6a8ab21d6baa1a8882e420c7d1512b2d38549423382e4c51aa658212c7afa1695f4ac9ca3542e42f4d31ca354f523c1e23545d4acb161e2354c5075aea86aa20c31eabaad21ca31632c26a7a8c323cab0c590963c212634b4b167a9aaa594616921a84823cc530c778b48d505a4bd23c6a9421aa14b394ba91ec59ea312604a0847ad2789622b22fa66478ad20eb1e22e57514b564594ba98d54423c6aad26283d5751631632d2c98a62b22a2505630eb17520dbb03adcb544b1b263382966aaca1e2b49462961da1d6acaea19f2e56307a9ca52c788eb5a48f62c0eb62436475aa2ba969434954954f)))))
(br 135
(k 9 15 0x1e266559296978544a5828d355652f24a3b42b252d390429162a255a5e70810a978c10c133559027a4d48522d2f2964e53105653937660ad652c928ce29252c26a60916979ea1bb160a89755b41c2518c1564524a889eb585182ea52cf128c790234f11c2518384a32a5511a62f826a788e15645d41ea3758b0f54c5391390ab5ed490305594d4928c89212ea768869c2a8ad624a1ea26a78a8225e494768979c2a8ade1e25bc19a788e10acb4e498360cd3c4ab52c6730c3c426a7a8669e2a48504f507a8e15242c5415accb0339862966682c4c308d334f10788fa141296558669723c4a13d5250618cd0a4986948a594119a5c9da88ac609a8b9564f52a20609ea375591469c8ac8186b1a7a76a229d89a828d8305ca7ab18d3adea885689a9823343c42a45958b2b294946a583055118a2c418226a51ada5654b15908d1c2a5972041b16b2828cb524aaca529c8a894b0a59632a5291728883154b27a26a0628fa9aaea0c552d253c431458c3154b4d5290ba9635450d32ceb)
(br 151
(k 8 14 0x52cab17b0cd5acb99e21594e4524156708f15456b0ab1463c54b19c5049a8244b959421a4f5c50d91e29a89a8cd22a4f4e15640bd172459b28a8dd15a166668569b226a519c224219a519da11d11d4942f4928cd3648b13d24a519e2a8ade0b496d6e51d21228c5583128ead208ead25b4932e4518ab52cb984d4f51e21893c48b15613522cb29e60f52426e8f11ab4d45d49f98aac83c4cd11d27a0cd2e4d90f24245ca62204ed06251d0cd4f569195364f122c3c4ab5456f0dd8b0544f15ac0dd2655921a5244e42ad7b292b994b19c1e4518099182ac9e2b59260c14e4172c58f154462c55a96272b98cee78708a327a4d46083844d4f1316218a352c0bd1ba339b20ce23c598a313523a3657938428c8488491e0672a4b93b45e423ab48d9146389e2a8ade61821ab296d2e4788152285c14948e8474e11e686ad211d3c45aced16b2842e4558f15e498aa218d2d2be8f152d4f)
(br 159
(k 9 15 0x42c548d90505191e27aa9e0bd1da314f10629ea3b529068d835450d3ac28c1293d4a35a430609319dbb47484aa23125943d46ca82b1822c2d8cb1461723c4658a36e484b065bc23c6585cb1228c10211ac4ad294894872c8f18ab7acaa59d60d93353b1410ed19a28c36a962ca758a31da2c4334c49e247b82066972758a58a33b47898a0c68a378d750cd146b88b8aa20f11622adbb146b4b161d62943aca319a2c50d53d250c194b47416a3046c95643427a778ed2e44548e93d3856311d1460c1aa22d51d22a7085197516a76a9e2922e2a89594ec24a4f4a30669060508d29293d28c8f066aa25642a53d2e42f42ca54a7a3b529028c5d4a160d51434eb4442b2848504b6a9614b31a47993146ac9ea2525643b5892ca0b2ada3b48aa96374790f525460cac8dd08f316859654f5630b19893b44f55916217f3d4316c49632b224ab2a969483b4929650b2a4a47a9615160c62441a969e8b12e4eb1831461ea455594ed39)
(k 9 15 0x928929d658c186b5892ac6a093b09e93530c9d96311d11d4ec519e611d564518758b59934ecb1a7a8888e84893530cb183c5353ad255441595b42d4f525292818c3645a9167a9e630c0c315c2d91e7596352c3866583046ca222ea494668c15ac65b7617f47466821417562c93174f352c9097228c4744d465ad6146798518cd494f10f3079926dd92103cd091c2a89210eb2823856928d0d0494f128c2d20dd544a34440ef334831752d2628a321a92b26262434908c58e103749a926c58fa435bb0e12ea2d2484f128d6b11d0b296952c589722d2146baa1a7983e1e209a97a3b4f11524783b4f15e43d49a83d4f15e41352e4f521a3b421ab49e260ad636e1724342f4a35441727a91521ab48588768f528c3c57552cf314b2ea0a899a709560d94748a9720e15a460c365592eaa8a1a8880d9334b966452d7d1e216919a2c4b90cd3c4146798cd0a599a146be9d63b42c4528ed19a7891ee08768eb07995234c3accd1625c8668951b23b4ab0588a31daba87795133428262479ad2a59e2c5828cac8cd544ba9694352519c1e6458788419412625a82f29a931634b4b22588799c31eaba91169c32dab045b1a32cb48d964c24a698459b23441e65a8d924a41ad6ac811e41a2221a9299a4842228a85e8dd5442a2455796443d5752424c42224949a9d62227082a4bc921544ed23c4d4f10888f356460861aea4850d28c1da1ea9890d594ba82c4834d41e26acb5a6a658a8898b22282ba88e8dd56511051ad658c2c46c8a30b50b52c451a82ba83ac5a8d92f4c590d56411e6347890d504cd4944949a9791415d421a4949ab162829dab279bae2fe0b109291d5049aba6c486a492ba6312c5ab27982fa1b2ac935705250833cdcb17522a2b2505250f10c4afa75a6a12526aac86ca82312222495590d9505d32840cb1e628d894d43248e9890f33d490ab26293169d4b5bd4f)))))))
(br 211
(br 75
(br 159
(br 167
(k 8 14 0x244868306a89222d4d5060c7d28c28c2ba519591f4d53bc16d2ba5c5252c4196304875d4355593c40951ac2f076519de16d60c545753b42b4479ca22a64cd295103654d23a77aea2ea624a09250911b2a6ac61461e428cef1513956d354544534ac9513950d0ba94d3540c92c56d2c6929e2528b69592ba22c2a2768f1584624789714950911902b5751aa2d4574851628e82c55d0d5162ac961454ef24a0ae962162baa4a788a581425aaeaa0854961494a89da5c821ccb0a696250525034d41494b914129a1e2424c6ada24a5355d0574a31b2bf88c8c55d559354f5)
(k 9 14 0x454ef5e4648172af9a605aab2115564d55e42ba312b69aa15d22cb960c0bc916d5972af9de0b9356af9833b4574ac8aeb060494ef22c65b56af9e28e860d6d10b5741ca9288b3ee42d5f4243c40b9122d88608a325ec6aa257457c372b69514f4ac8a88ab4bcf14744bc28c2ac8f3947d84e54b15f0a332622d6d4bced42434c5190b0a31164795f15f1460929a6478a352c6b3d430652c3bc8c8d3564216c194b5741e223d2f57cf515f1835445e55d05e55914622d83574a89aa77834d250a5aba6a9ea1de2ac29a778ab1a6bf82c52525eaf9e28e84189797f2964787283f8a33b4bf4244b62c1da3d58b0a89da2f262ca89de0b5122779e2c188e83b46b0b906b2d453068cf1564cb71c4e462d1d0bca524bce52fc15a2e42c4b531a244f50c59e28e9deaf90e1825d42ec568b713d284d90910b71426ca720bd5d4a696d0acaba534b6a7217157416a85b2a9e82f2a09de25e2c55f1a6929e21812fe5e5251e21752dacf9794e42da9c8b6a4a5aa52161161504588aca2a7793d13d0a0ada978ae89cada4f4850c591a11e698c552c589ea2da4349e8b894127a929e225e1824956d27a12f5b41522da5e4ef5d5416e45fc5049cadaa589e8b6a4a0fe87ac2769720b72c22fe9caba0b75649c96145417eb08768bf1629c8768354e518d1aa31a5a9daa0a5eb686a85e4b6abe948574949ca16278b125c5254242a4608ae93d2442be3151125e354b50b72f24bc92860cb51f42f2ae8d9244c583657925e282376bc97f3166445e4bf98b365752e40b9574b515d1412ba3e9b26a9de25e1b2928488778b71426c9aa7a89e98b2fe5e45b4bc93d2fe5a85e4b89894bc5e4b697f494162929222ea0ef5652f0ef2be9296acf81894954d15f5652f364f147563))
(br 151
(br 167
(br 168
(k 8 12 0x2b4364d52942b4b924a3162da5f4d51212c65ca2a19636431a3656316d1a2c998b2ac32662ca33551d1892f25846244cac65d57d09958cbc94a18cbd2e462c58c649729286282b2be98a478c197931617d26456b169a99558cb9454eb0c490958cac8a49095b45b418d4d5632eac58b18c30c54257d2ac42458cbab166a9ca0c49d6628d5062b16c682945c8d91d6c58bea625e8c5a4a2f264c14ac59796343545d4b88a12f2634a53651d3c40b9315c30bc9aa2e59318d1725e4212c692162d61084b165b44d5792620c5b0260d251893065e5352fa758b6a42b185e4beac60848c36e5631d64858b57ced)
(k 9 18 0x17d2da84a6a34aac8364b914a7785f55f316534f515f0be98a2f56105e96d564325352e4eb0b52ea3b42fa779e20ed1de42d8b0ed0c93acc54940d962cef1d6192364f103d4ab1e2c590d6046346c8315a52da75ac20ab394634f105590a634b0a3a0c3394788d9435895342ea768494eb3448686348f0fe528848b50a9394424728feb681ca3654d0dcb0663452a4a35a2957562c2fa7aaf277815a6c9ea2fa14a1065aa1a534f10b117d31ac58a121a72a16a085287697d6243ad610f10634a52ac78b021a9605751f10848b91d6e6aeaa082e4ef1d637216ae697d31a1b53ad5f3c57106c9723b41816e4e6b565f439af7b0675ac2c582945ca82c5999312ba8ba9bd5c42fac49810f12fa2e4754d95c5b51712fa604f785c4d96ec624c0ada1e2604319d6c18b88454b90b918a789d6365a1704624848c49812e4634c08634832d4f11b286820cd585a8d92aca50664baada5a8d92e417a30264d6d2e4be9d60b9284356848c12ec3ad813b42e4608d93d5794d45f40d92acf521ab886257d0f14341562d45c9de8eaea3aa4341d654afa3c54d0ab18b2f20eb7357105c9b23add522c2ac788eb6a43c4a105c9d60b53acf15f5354c563161084ac2628685095b418a60cb94d4192ac85ca6a8a858d3529226a14a30d495b4ac84d4acb166a863563159292af956728316acaea5c45c53518331a292624c698ab685f45d5ab564a485f559292c6abe7a862c524c53544242d5752e4ed52c1aa768435990ed1ea84b0208a91d6341da62adab086a8354a53bc758f15356315904745aab2779a52166258b2fe15957cc18858d2ab2c5b3e1a3078a1ac6abe11d1ea9881de8e9f6b0b06e18ca8778f11d6a68869914c5630c896d5341ea628ef565935d521))
(br 175
(k 9 15 0xa586ad1d2727786492109c94b06e60855883394f503548b52c1daa598229620c3bc8b156a8a3a18d33e30267d594e42fc6346cb56a883b4b91aa3647288f1562a26ac8352d0962c3d40b921a849da5f89c85c9ea5445451d3bc8706aaa2524534a49395b42ac628d50a5b122f652ca8b46a688756452c9e95114b14b4845e5395b452ca8a127684f486ab2474f117f0a696d52ca493d0628a1355391dc4f49082c9094e4a591e7a98605aa722faac96d52ca89255649e94d2a22b25458904798a32cab058a9a868ac951354c3151068af262c459561252f26c9aa1355449e9727785e42f63651d62d510c6a4a2e6674c597f24a61a9a2e2172ca9254f4f10b6a721aa0f14745caf217230c23d1d62d510a95346646189a9729e9da05fd59272d5892b1aa5829461b2a1e2454c6a4a3b54d16d2ea34a5fc2d4ceb2aac8674ef5c53d3d5630d1a9608a8e52c4d132a68c769795345ecb19394f4454356c5979314424d19ca16332abc98b1e617e849daa885458b13529a4545aaf22a2628534a88ad4544749a94d0a9544c51390ba95a2a5513b48f5845b426ad0a9605e8bdaeabc8c94d42f23bcbd11e07d0bf2f5795f51554432a6c5634f4b9023c172479da9a8508a512a8eaa22a25d43b4628bc996bf8bc9de0b12ea9c8c899558c31476aa247a9a1a323c6559d08f62d3d3c4eb)
(br 165
(k 8 13 0x62cb918b3ac1d624a628694e529aa8b1613562d710618f50b93ada35ed59018a68aa224a3147aa12758c58bd9863b62122a5a3186759ca0f562c31660d251511a2359924851501dd0960cf53ac316315511093025d4a888760ced2e411e4258b17b3166195602d5a54245c84798d3d58b08d1da3147a9866aada092a1216a624bda3ac581a2a890911e11e9291d62c0c962c8eaa211a8498a7587582e4a918331ab685f8a75458b0a8af623a24284b162a2424eb314ed58449423c23cab42411eef8258b911e619d611e29c624a69595fc1aac198d5b429c5f57f0a760cc6a6a7a826ac58a709a8c65d57f2e42e45449a8c52fcd53b563)
(br 177
(br 160
(k 8 13 0x4d4928ad1351dcb911e0c4b824c45d4162619095f58b0eb1c1544d098d62d09262b691e2da2f62a4b69862da84a1a7282945494e0b6a122a50d0cb2e416a5c909354bf05a8910b51722fceb18c16abe82d4baadae987586b62c7f02e43c8a6758c3316bd91e76821a549962f45885c8ee17a2d414a759a21d62d44350b0c5a6abd9724785a82d45e9734d4a506358b4d486a1226a3b4869251325c85292530ca73c416a478be8849395b48d0be91e3645c82e29e94d2f25f4a70beb165e48f3c50b018cbc9563161b2ce9e2538bc86cb3a3b85e96d0588bd3c42b4e562cbc91e9a9ea1ca5842d4bc8a53c43165a8e522c5d4a889c9730eb62c2f45a8d95e53527a5c8bc8990b91422f48f0498a70b51b245b161562e25d4f16743b5792145e472867d9d3c44f4d94d43322ace50478a5674c59793c4b13d42d42e4d918b1967285a85d5351355f4a6b165e4f14c4ef)
(k 9 15 0x33a5e97d1a118b2c2644ce97a18a3bd7d6543647282ac7286a9b2ce9de31a3bc3642d4f14d5954f432a7585c8f11ca61823a2fa628e514ceb0c68eb4749e9e20a67691e1da3acbf03149aaf65c83b53d0caaf63651d24a7894e0cb0c68e8b904549aaf20a93c5253ac530ab29cef11d14a3145f509186c697b1d67283148e9d65ecf10294533ac3588b3b44245c93114a30c4d48e8848c32f63690f1b27894e1aa3ac172458931d630ced2fc1b223a908eb22c474a73bd8b07684758b655cd0778f12f40d1364bd9e23ad1d0759353b42f6364f11728eb1234a0eb695350eb454322778eb0d917a78a3acaaf2316474d29cd5b44745c96d2c226a0eb4747291526ae6a1223a1d69a822ceb1aa8aaf20d947475a4ac18454729a223a4d44749a9d635478af21d61e2c4921424244758b90d534ab084c847952c6862989262849dabebbea887a87a9a51aa8e8478628d53c428462d8d1627a84798d3162fc588478bf624e530c434428544be9d6b080c5214c69e27a94e31a1e2b0986ca8868a89e22c215214a479e275823cc13d44e454986768294d90ef2a2788a8847b1218a788ed30c0d9192c59563542fec48ef3c4f513508f584314314a93c4eb4954d))
(k 6 8 0x654195564c318b3d54d1611350f5455595d40c30c33554d5b4ca90917255b56538ef3d58b0bd9e23d4c30f11723bc8756539)))))
(br 135
(k 7 11 0x444b09d63d416d2b2728f530cc583157515d394eb5fc30c7a830d4d0bda7a60d4171c3b475867196538658eb2fc60c24a9aab2222b693518a928cb1aaa58618f55244a430c7ab2a10d6248d3ac788c349418a618d297b312758f55754d5fd6301522dd8914c659d630c58c2c4eb09e9253c47a8549d62985c8eb20c1612da618f51d69e996e389e8ed058a727587a852d590aca1a52d3d30c21a9e94b3accb5fd5f)
(br 167
(br 165
(k 7 10 0x1729a8b0823c7f0c50c5624a08c65ca4a312504a0952424aca4a18a2a275a223125042d46194149488956084afa31a574acafe1352a252aeac59aa72818662afa0a13046c8518519822b2ae8aea422ba2ba5d54915d2eaacb16bf9aa474a09725f45f45c8ba2c431a338af935172cf89131a6991ec585c8a08d53063acc691e50a4a7a818ab08474c54449295609119c0f26293132cb915d2c25d4d32a231aaf8a362c1062924246328cc5354ed)
(br 168
(k 7 14 0x28cc68ef2623ac3ac7697217a146728519da474f10bf18a18a418fa1a4529461866c8b92420bf394769216cc21a6c88e8c328c9092a6a818a5e4a33545c8518c5975634909da36460c28cc6aea788eb58462c868f10c910eac875828563354628504eb1ca3650d2fc18358c56b1a0c362cd9058d8923ceb255250519aa03158310a584a33551d17239410a1c360c42b72584a33b4326b69633ad11)
(br 174
(k 9 14 0x3b45e46290b08f2f28ea6a16330685a6217d4246187558934a1ad5e55f0beb1a1a684b3e23a2c484b56bf84896360cd58d92fc58af2564b90bf1b256451a12316146c48be96d5e43863c8a1564f51090779b25caea9a9aa1da5f4306644bc97d24408b6ac694d962c5f5790b53ecb91d69aac20b53bc619314442426584d491162484d51d6159704c495f1d6868464b11793544647890d3ac1aa779611832f25d4f147593078b1630a3c4a11753028682be4d4f15648cb861d61aa7a8355832fe6142f5753c5cd0768f16ac60cc108697eb1b4aea8768c5146322b090d0768e530cd56a41e28586a8488a3394624ed30c179312464b124442cad8c31aa6242f29a9ca10b232589895d4a33d45e48c8af9861ca58cbab1275afaa68c588485845c90d624619d63bcbf10d0eb60c3ac5c83ad8362d3525426411e48a1218930c8489118a2e45345c91e788ef07891e109232479222d4f52c432662cc0b422fac185fc5a9aa435ab56525)
(k 9 14 0xf51d6119192758a553434634d4d2be6185642b45094a17e619ca1b2634b686c972779aa0d50d92e4ef1ea8e83048a97221a32c2d4a0972768e512519678a924d45486ab1a1522e4c68fe29a4d4eb1820a11aaa695f2826c84d5613020ed2e4a491e5a876878a3a1d69285c91d1d6628758a68a67781aa7d892956dd83d45c9aad0862d253ad3506c8b522c5da16c192a10d394768435253ac1722e4d529a494d93bc768435253ac670425253144d45f54d0a0a126a9ca1d6354608728c1494ed23c4946a84d4e510926a7691e0284711dea49353545d43b4c0a6ab0af24c4cb2fc3c47a9790f10f11aa48b1a29a75830ce51e21ca2e47a8fe0830a550525222354b508aa22758a6084a4a3225044d4a6afa4889296a728628c68c5494354b53c415f395113ac8f2c5630f105ca3a98865450a3a1daba9aa16d3b48eac207794a314768ad0eb58457d0d1953c431a62463583294619aab1808b14260991354ef0509aa142619da3ac30c508bd14a64c0a130cc51da65822ca50c3644d53c57553521))))
(k 7 10 0x35a1634d55d5653927a2b214d272acaf60a69e2ae9210b717214d3921c354c48d5312ac8b1534484485a916ea48cea7ab19ea29a29a29a9095d67c1967890e092b3a5fd3d04f57f2426aa9215d07d14a6c921354494f15356347415d6753d151047ac6544d1072a523c55d53439445862c5c82e5593155d2f2588bc872aba2e4788ae8c54a5894e4eb)))))
(br 91
(br 117
(k 9 16 0x2f20c5126aea5208b2e42f65d54d27a948ce11629a7db6e0a891611e2c2af96a2eaae82b25a91e928608791592be5848b3ed3d1512c61512ea9e8479ca888142318cd11eb1a4a042aba7d979585415bc15d24a94a9a10d1612b246a6a16124a2b892894ababaa7a1161462622f4869165384348b17524a4a4b090d18cbf5056f09e916afa1e24a5e43155d23a0bc98b2eab0a4a4749eae22ba5d45d42c55d4a46043345fa4a5e4356c58c5575615341cac48bc870aba424b1086ac25745754d234424668d92ba8eab2141534282b68a885eaea3145aaf2ac8222c595966c534b11b22d45f90962c6147297516aac9812dac49415745c412a338631621412fc468c922d5d0f52f2ac972c189e8c5066a826252512508b3348f05745fb169e8c494127a9297215d2fc29a6456d3124697916217a534b69892ba2ba66a8294ac60b1bae0630a658886b124748723c5745c9613bc29ac485a90962c3149e83ca1a0f28e9165fabe2ea17569579077aea2fd6d13d57c2dac182eaa0916d1aa212523ac893d3065b45d5410af94122c5db46356312385837dc0bf19a9298a5d423d1d5fd5d0e521a0c147421c5057916a86a222fe0de3363197e79ab20c4975314bf0b532a58d3d15f16d32ac89590a090ed18505953025659b435615bd3f)
(k 9 16 0x519b2c9ad68f8a68574b3564272126b597e0d55fcb5946848364b6a9a1461aa878b51b2ac8284d5146ae95f3d53f0535790a6af2d89222c25a87aa1e159334244778b93d427a334a71de1de5888f10d2baa09c2c5814670b161225cb061660869667288e0424b14a4c49ca4741664882ecb5316479c29f89e93912913c10622cb123a9f8b5067484ef57c56442ca88a8a821ca3bc7a946b595b0564991062ea574b518d0f539470b16b5a7e0b5a7e1729c9c23d50f47c564988544833847a8a093d0b5848972ae9514c4ef5bc870a48459b215127a459723382925a9162ac4f0b921c1b29a84388f1062ac7d81565a91d5646c82e55f106d785658315d664b50f25891d23c5645a9213ec0ac9625f59d322b591123a989169e86684596b3940d522ccd0ab10672b1a07d11e2d6989165a8418989166ca82b78b68e11ea0d51ea3959111d2fc1427a8e54f491022c8d16b24a4199a0b697e6a858a4a504282b599a728728c595612a4f4a138418b524bc9aa19a949ea05fade2fe504c485fb165e5293940a16ec8f2fe708fec68458504478d522c4199a39406647815d23c6aab28a91d08f4f48b04f0570c64789e8ee23a4f4a72ace117f2b21595fc8f15927a949ea5a8ae94d23a0bf9c23bcd50e0b22674c5a3a9e83557f1de29ccd125172312504e519a5f9b29f8ae8b13122ac35ea0ade2822522acb310666832c419620d557429d4d564669c206c8cd2ead7a822822fea69560cd6bc9f93d2e4282d7827a6c8cd2cd7f354f543d63))
(br 167
(br 159
(k 7 11 0xb11155848e85185d56f0a09da375610c488f8a11164396a788c6658668c10a099a1c28aac23c40d928ce114a0d928c624c13ad0d53408b2e51d1460cd28c5a9890bcaa219a5596a36451aba8e9c215623a518a083bd5d2928e96a76876862551434eb4441412e4d30ab2c2778304668c4922c69da29a624a08b88b898947462477a825a83351d29a6c9e20ad1da535890bf5043c4ef3ad25)
(br 183
(k 8 14 0x694438ed192438b91b23acf314614a658d8b06175495630759093145c851a1a1d6364545bf0a8b5a294d2b12c183ac788d932d59322468788ba99103c8d63bc45b065e4f30ba95974c6c85a9591b286a4a8e87596b028cc52f231996163192192ba9913c47aa4a5883cc8a8e10d33d5590b50f323424a788eb2c535044479a2a1d636525564234588d94d42da7992503c476b1231279ada9aba6508478a30359e623c4188e1e6484484cb0cb0dc1c24948e8f523c79916222518c61721ea479a662a960f11e65a8ad0cd1467681222c5093cc669ea19a066a96789220d35d47896a9285b48511e0eb2046c85a8eb1b25c9e62ea1daa8a2216a5d46c9965083223ad513b458d1d1eabc81a68496a151494799d626a614a3435410a89860758d91ba9aaea26a1baba8c66580d92ba8eb4a624e106c8a3474ef44531)
(k 9 14 0x584ac8b68ef1a6a689a8ef1ea12f5c4a49e27a9ea848dd26a979253c42827a9253342ac334d309aa5e78b1a488494a69de758535b31b34d426a5c9de34cd916b16d5846548aa9a90ac632660cbf8ca915444928384789196ac0f53c5191de608385a91b23bd635342e48591d01e23eac2518518c09e2488b90b0b02759629aaba2ba0f132c30cc15ac0a3475355848881d6c192a0d9434bf18b18b634cd4945b4156b6b261da3c44d48aaf24c5634bd510bf96d18d58d2f075a2a888a88c197d5743c4768c19633acc6ada9285f5150d2a2a0f11da69a4ac5ac2a583bd4d26a21a3644349299a1da172335410f142d755441560c3685755352112115626a24265ad617d2f28e90d131292baa221415d45ad5149409a9b28ab162ea484f10eb4354d58c1933cc494618c6a82b5aa252c24270c518eb2c4a08545d50f363490b1631a2f22f29095121ad69415ac48434c8c9862323bd1d5fd7556416a3ac5d475b161d68689aaf2b18a69794845d449424a768f334c70b162fe5d423a798a35f4c552c0911468e828ce145486afa5ac18b28d1d4d551585b7)))
(br 159
(br 117
(k 9 13 0xed6056116d0629624745b5256248e8d6d985044324c5841892b56d2e2468b6985384671750ba866a9a5449eb9eb0946c58608cb0c5a4a4f4b917524a624282358f52e4234ed4e48e8ad2348e8ef495510ba9522723588b23c659e2a6ada27232c2da9c9261ea5c85356d2f286ab20c55d432cf10e10a68b16248e91e18b624789753025b58923a478d6d98789deaeb061291a52965d4f15341968693d1ea18d2ea948ba9e2a6ab23126943654d0f3b1666d290c5306788c28e26943c54d0c52c418278a3a35b660a6a72494f10508cd53492a5277aba0caa9ad28a685f9594349e9256244e419a4f5713129286690d12a2b40a3574911e262878a4aa691a0c698aa693d2c5615fc504505510c5179434a0ab21462155d09e96216d3128693d0c522ca8996b08a88c494165438486975564544ac8bc85e5195645495123d1d444306e79090cd195302cdac23365b4c18c491d3bd5d03591e32d4b4956f1612fe60c5d432d2517529662b120ad694659c20c51ea9c819c6b49418a21996b682baef91e18a19c2ea768a6a1a2fe92b121594351d1ac23a6256d20db302d48f4e4296c48ad4946584a98362cc8a4a2ea8691d08f19616224c6588617e60cc4916b695214d296c486252529a5d561065a962726248eb9ab698a11d444658a6a7270b9e28227a314baac2534272608a691d282929e22e46243354116112521c669061ea474668ba93d182335251ac24a4f4a68ae0f52c4335410b14746b22c8f3bd63)
(k 9 14 0x42830652d390a8ada97a1212f5b434d5d474ed1b212f24a6685a95d4243629292f474f1035ad652c5acac81ad6b34da50928a323414b2d4c691e6992f5b4304978a342cf510914a3d4584bc85348e98a11d3c5256241a6a5aba1da34c7a8c1634910e11da1e23851d0f116d3852f0b6848b12658c118c14b384494f523c609a613d25e7889e9c28596a21631422c788d32e44bc659c2878534baa3a1ea698534b097927a8a8f5085322869c26cac61095844543b5290910d31467085a9e24785c8f14bd8b05c9160b95b4182458b514c47870946c5b0621e1c2564c888f90d6b48d15907096ab69621c22ba7aa161511e25756d2b21ead883d470a524358d71c2da544858ef0949de3b58d334282534ae98d34c28cc69de29a2b4ae8a342cf508a98d28c28d110518b54f4948b94e4e162d6b16b0cb2221c297ab25444bcce8a30e1435615bc1a6768ef12f27a6443b52508a9c21de3848f252c6922045952978c1196b68d33b45b432c9793942cf11150c5916978ae92f2164751115a708b088f11d3c42149c96127a5c9de5a834c608b93341826245325e78837466a22534868ad3850f58c87))
(br 135
(k 9 16 0xd31492b2545b7326b5878845a5ea582c53d29619a2da7a8e1504222a09a60cb125216669e21b234c10b22cc1196788458632acf50cd22252c659c2bf8544a686694d2ac2a4a0a1a7086c86c9567a8a08a690b1414d422c428a6982278bc8ce7a8cd3c52f04bd3532c528c115104696a4d46289ea1a979252e4304ed055a9a0c642c559960631829a8d32169289a8b6a961352f6314f1534365414bcf514b043479364cb08b10d364504b54bce10dd6302d46322c6986996315926258d6f14c2a2709311ea22c3c50b0789611c2c5a962c2b7946066ada544ed1632a2172a5831ade708ac822cb90429795053158c2c69aa961594d4a89635bcf14bc871610205393847897556406749465a8221a3a62fc67196a683d5590668a93842a4609da19a78a9a0534c13c50b4f57f0384ab10b152314f15341da548d90c53c5510d905493278a8297ac60ed1c21ea4945e8f11baaca72152694a8b22484baada15919a28c9518a708f5060afe78a9a2622eab69592c6a08b195d22a47cbaa92b58768d90f119a2a25191a0a32c67898a02c635a4a338a33b4a903c8cd364338454672a4204a33854b0708ed4bc5649896352c1252a25ecf123454a7a1753b46c8658b1a4a5ecf10cd1a67aa82b79860f50b0b0651a725346581da495815858f03397524c3c4ba8ae9254a4472f6bf8b694d2ea4c49a95136605333a5cd4d5eca582523586288b252d98625bf2ba6557b534a5afeb18544a08d615d2a28894128c4549a8a894128ccb0b6a961252f29a8659c2ac8458624ac93530487076a225049a94611665aa2f597b5bceb)
(k 9 16 0x911d63cc51a3a9a8ae95104c45b5a9304ba8a357418228d9d262a89862fe2c4b08564fb1b2928c688e96a2a46ca22b18588fb023cb5574a8a2215d2a2ce85848f3ed253ad3d0a91b22d41b2ae875aa28e8b19da2da5e40f1294671a21b2b583359116a19ab691eb1a4a3cd410bd8304518d930c43a7206c8c1146bd849b166188752c0428ad2c25a9c255876a1a16a244b985ecc69512945ecd12143162b2c68da2d4c104c8d6619e211616a1ea30c564b53bc244282428ad2d4e12ac8682f2ac979634c11b44592112526a0c622ccb0d12149101a22957b2155904d4bdb3a4c4852f2a096a78bceb189e06ad355653905c9da2ea78a960b93b47082da5c9da2a2788519c2c58ac96d5fc5341b228c78ab2585395ccc30e11ba33430c769820a919a768dd1ea2a2564a0852ae22f22f260b5a7882e4ed1ba1da66821aa69da60af6368708dd1350b93bcc119a1793d4929350bc96230d8d3c49114b11d1da375510cd19519a788618cd3b54d4840a54d4264428ad384ab1512825c8a6a1a15130c2ac853c4d958c670c6961504a8836454a822fe5854b028d7919abd8d903c90923c304b93b42f2bd9e2a89861b23c47086ace58c60e11ac31ba6a583b46e9523642e67a8f14d43645a9c2a08244ed1e2a8ac6b7a5e0e797b564a6a7219a5d406caeaa69390ef1b2a8b9e618a88f121d6b0212519da2ea11eb69ea9c83894d1ea97828c47b165fcc312911d11d1da65ac20670e2b682e56d3d45f45f55945539022ac5aa2b09750aeaea94a9a7588752d1f))))))
(br 219
(br 91
(br 151
(br 177
(k 8 13 0x16b22c62d2528209515a2d53d29a708314bc8ae62ceb08b0aca7a7092117f14118b545b13942b24953d0ad17ea09d6b78584d1052b166c8b517b02b2bfb329e96a4844f44f56f29a28217f1fc33966c59b27a85989e82255127e5351d1642b591159282534534d93d4e117d27a29a1b29e9ea29a614e119a27a04a9ea3358b5043d466a4a42827aac94d5fc16a7785f17ec5a6a2b21592d246b3a5f466b16a883358b50509394ab09e8cd564a083653d23a7082a28e91605eaa28a8585514749e9a21614549e9355ac15a9aa827782f466a7e4f4316272bca6a3162a466a7aa09d65c89e88b13527a6085a9410852424182547d22ccd045af23345aa3a04f4a694a6c8ab16a4589e94d1dc4d4282c59855349e99120ce10cb1421852d29e94d38427a494a0ad2668ac82d2b2b16644beaa22fa2b541424e50cd1410c59a2505391594257b02853519aac94d2826c9213d4d5)
(k 9 13 0x8a935384564709722b2868708869ca4f477ad21aa2e43858d27a9cab22d2a48424989ca334728b91aa9e91521e70aa2c58c5862d39242ac8544c695a18b5853d38462c142ce98b5643d4ab394af0e1062c875ac166c599b494d19ca24a68ceb1891b21727590908693d19a70871d9105790617c21cbf62ce508497a3188b2fc668b93ad595040d1b3a314c595e0b3156c588742462c84a627289e828caf041b1621c5f77c2cc2d6cea6a13121cc5a7a32a68d1d71ce15456f0b59692b28485ad5923a584564b596122c559de21a384172b59de438ac96f062d595bc27ab78ee2b262d7f3941612d2bf96b13d5bc5fcb7a1a3b9c25782f262d250c5a4a5357f5844949e97275a7e17210d2c23ed7f1fc4187089eade27a564709723023348489e94d3950d21c2f6ac9490535913453924229284819a4f56f21a534832d23c8c91062d422a4250d16ac488122c3d44a83d486b2a564812ace10acb221493d4a69560a4b665648fa126a85654d27a869ca57816acaa7a14d5e427ebc8b79f6ca9095844f4b93ad5f))
(br 159
(k 9 14 0x17ea885fc9c966aca1214d3345bc5c82eab4a9a564ab474ef0b59aa2d60ef5acd55341deb58126669aac1894877909354a3564f50afa3a3345acb9ac21a357cb9a522d65cc5acaf973384564b59832e672a1a5bc25229cf523a1462043346253d16b4542d2a68b5ac28691d29ce10f50a699a29a7aa522e48e9dec590e19a16b2de32cbf88e252434e18ab2de3bab210d22c4745348691d2c4cb0af9612c4434a0ab24f477384798318146acade4197f1692b220d1f0849aa4a4b78ee7a95e3165fc0b797e5eaca17e92a120ab62c5fcb9a52668316459aa2e45bc2b25d4c496a17e6c9aa1412b26c9728e9de2824f4ac82b29e9b224a62d692e41627284a8b12d4668bf973316b4a521621093163357f1deb4862d6b083334d9354f50335410c8ad25885fcb0ad219a6c9aaa68669414742deca8bf966584306bf8a762d3d3856305b1460b58d9564b4b1664483125125534116518d935486a9ac1829a708a69b24599a18d312b586c98d2d284ab2bf8868e51ea10d2d2a69493225884558d03e9aaa685ac849c286ab23b8a680c49462c5855850d23a0cd3065590d534e129c18316a459620e53143046ca9aac82de62ca68fa4185a5832d629a3e8b598316a62916669de9d829d3d24a03e96a9e8c519b35a6242c65f8cd314504a69895e5255845e4282ba8cd3d419a62cc4ac29283e8af9429e824ad9afe57c15c10ad698962d735352913924a16129d3d2e46041ca364c4b2a316b997f5a4624848a0b1629a654212d2aca1622d49eb12bf819ad69751654f4a0b4ab7ac210916a5e589045b662125e5895fcb7ab217e24d5f434eb)
(k 9 14 0x1b8830ce13d2e45652921c4f44f44451d2ac27a534ab1624d57d0558935fcb585c8cd2fc17922c7dafe1563f6458935ad833556308aab24f45c94d1814a4eb05a4a8a7a484ab09e95919a4e57f2d6458354b296123a4956917b4e427ab596530aa8bae34643a7615904597e6c88e9469a81168e935544594c49352c21ca4d56b045afe2c4b08588cd5a5255653b04948b2d6b18eb0bd8b59255a53b1125a8d908b1066a8ab58c75b3a2c60d54ed513ec1695ad5916b545314f40eb3ecc5ac2072b1692ab21252c26c85e5253941d6644b0bc6ba8c5ad6b181aa2ad1d62c4f4b58f34ec334334d958d515056f13b1c215e7a8eb0bdab210e60ce118310e7a8eb71c15eac8e109d97568cb598310e7a8ee0ab0a696270812a558d557cb59ea0a69627096b1ca6595e0aca72534ab1aa1392c4a68d53842b253468ad272a7614d5e46553b3ad7f0e11ea066a823d5592a228270b162d6282b091526a2d67a8b59ca9d8568cd21a2c25d49297905d4b08c622cbf14ea0ab257ceb5bd0f0a6a725a4e183d55912906691d584474669aac588e956a48335950fb5a54d58c54416a4aa721695349c8a885d5b32e69c96975c5d49a858a72c195e159306a483d5594e4252b48d95356357d1f)))
(br 159
(br 101
(k 7 10 0x970e123a624632162fc434474f12165ccf12de7a9630b5a1a7090e17f5a4b09632de869c206f0a65888721623a23ac489eade319e2578558c491d3c4175534f142d4f0a3062a9a4f48e9c224a4751902a4850a91e24688743476858846946204c5624564b28ba92527a43561092ac222d6f73ceb)
(k 9 15 0x2bd8f14d14d18b4958f53c62492ac61d63c43ac76a721d692b0610d594bc8579612ca21d731111995943342d511076aca2c4c10ed4956153c1629283167aa9a60cb2a7a09c9ea3b52921a27ad896a0f534c4949e8c59ea334ef0ad19a4f4e13656364c27a5887693d5945a42ac75ac20e12a4474d9434948594eb2c6334a791d5a4474eb3c423a6290b1a68682954f276474ab3054d0caab231221660ac659429a708dd1e2578ac8f11653b47a93d3ac594b0a769c8a68a793d2761568e9de3745948e9da13d21a5a4950b1a9a4f50b086a9a5251d384306c4819cb12ca4748b3ad110c1af2312475691890c5312b2a9e0f10f121a6cac611d3c46252921ab4a9a29a3329d87896218a1793ac669deb28c89091d62123ad4b27ac4ac292afe0cd1b24ecab0709633352921a0d33d4b182e4d30a51ba4890e0dd1ea9e8a68dd43cc695e14d1baaca7613d3847a83858b2bc9d95a9c8b182e51527a778334b529e4eced13d19a27a2e45a50d42ce14443b45a4cd1de0a099a788c69daa78a686c99a9d8b48d916a1692c48b14f0853349e9a6464f54940cd53c9d9da2c6778f508715629e334f11ea5884549e9de172768f50ac858a9a434c4ad2788d21293bc19a5654d27a78a1660ad622a1d69e96514f2a29284255105aa7a3128a9c23bc1c27685e4ef232929d6b080a690e66b167a8284af0b51592c29cb160f521c284214c5095334af534e12761c20ef5ac7090962c9d9da077ad2c58a6862c6291a2c5612b25957f01ded2919312b0a4ab7824a4f4a6b16605612cab99d69488e8a68584a68872a5893ac584ac9510b5aa2364162b59892f28aa9a7084a4315891c2b08c0975306a6b9e2a25350b434a3))
(br 167
(br 183
(k 8 12 0xba8a8a1a888c29914944d45e451902625315d4909591892b25954b16526a319962ea4843b4182788c60d21ad1a4c134d8b5ac5ac34d0d03ada5192505753229a8594b59954942d66999550417534cb5a82d285691d21a1a6a0b1218952cac85e91d21ab497511d2966c83c51d15e51aa22b22b25d4b287a887625d50d90a53bc1e2c68b518c831d69ab16798316c4a965ac21a4853b58464490aca21a396474beb123848cab21655ac3b486a22988bc8be86cb12a59630d931a2c66adad346605a14d57f)
(br 177
(k 7 12 0x26a0d934cb4a9a2963352513512118b2ac3850d075a1a295891624d4ab3054d19114d334316b28c5a82baa4a1724345587099a88b260c34d41695d490a1a1b2334ab0ed1e258421ab49212acc15346246ad350c59623354d05a4ab62c86aca928758b110b1566685a492afa5d54b4457f16916a3162ac86824aa8b16435bb3340a6925182559de43429a609e2b4aea0ed29a60a42b58758e113547c384ab0b494d1d621d752960a1535213c4cb)
(k 9 16 0xa896526a4ec4844356907a9563c4c15345d46b54b034c85b2a15ac4bae72d694943bc8689a8b49812fa92815ecaad25e4be981534f128c5948e8ba9892c20bd11a358833645a8c56cd6552c1b221ac6aea048b765d4b959418d5f4bca3a1b2b2989585510c4a4a0ef5d48a85f54b2b22c5250564439a6318b1474b929a24a14a8e9e229a0d353575435693cc31aac862c6cb66464868798dd10d3ad35594534366b29890f121aa6aea908a097517d312b08634ab11124a334444ed1e64858b0d92428691f595510c51413cc2acb0a2a3222faac8544c4b16a0a4a0a8ab2798e14341591627a8e12ac56490a1a1893ac868564d114a78b560f12c4a09ad21a625755356964c06ca4add8ce2f21dabe92132c49417ea88664c4b162eabca96799720f31b2a89214343ac29ac0a423160dd2446c97e33436575242a885f42a24756531279b160c4a3a65a3e1da3cd7952d61086886982a680b13c4ef216c590d49410d3054d24a1c288b2618b3bc7083154d0c5316929e2434a30be94d3c4cb0bc91f21add849452d1d2e4534f10baa9a86b8612514b1628e9720589894757d29a7890d62cf35a58f10d17210d10d5854d0a6aca58575484396684d6aea316624bcac2a5831470a9a1a2928534c111d384534929ea558564bc9651654c4f30c5316929720c51ea5d54d14d49430479a3a7885d4ac9e61753c4484ac9753ac70a9a86ad2bf81a66c8c69de5590d08683846095624a31ac59e2435bb3341412e4f30c31727789894124a19a2f486a9a78aea0ef1c2c58b91e21893cd0d565690d3122172434769823642e48689290d6eccd0b90989e6868438a310d364b49e2ba878810eb48a33cd0d565510f51da2c26590d0ab21a2622ea34d8d3c54d4856b)))
(k 8 13 0x22aa593d27627a4549a85d4ed22a4d5515ac1293ad65304eb1865658b52ca882c2c498358c3ac668609864f49dab2bf89d862d63504a8ad69284f56322a5e458c122339863ad4b1151631da4f54113d106a8ad60b2b1630d4b13114130c2eaa593d3ac8128d1115104a54b3d41b234d514758b09e9215644f5514ecf3032a7a894a624ed4d18b27613562cb99c2a8ad61ea62d4b09e9d64ec3acac9514941c2a58709752051113106f52c1952f29aab2759961595041c2c593b5456b5bc07a9356346eb16b583d46ea723053b08a96562c58455a765d5490c0ab20c558486a765d54d1690c31d6ac98b52d7f43c29a4758b025275b7631632c51a129c83ad295356508a94d3ac2cac59154243c51d58447462d4d07691562c3b475a3ab084756127215619a38529535595fc296658a488e9290ed22a474caa92b084d58311552c3d44550919d2facaab29c83ad2921a1962b862c868cd364ab5357f58d1f))))
(br 151
(k 9 13 0x4f4e10a8b860708d973d5162d6b0eb1091ea1412d6339062fa31a43d5129a3648b3542726653527a4941d6614928ce0b322c41a1ea89721b239490862d812c2928334a69c21b27a84d484afa72a820bea12728c598532243ce1544ab58c1492c21aa585392bd730c597a5f41aace8c59615ac92a7a169354057afa729562d26aa4aa6ac6bf8728af39470b161cacc8316c6999564d51720d91cad89212ac31ac58d549563534a481a26a98306a9ca3858b58c578b12c2214e10cd0c599a72a4a3ed4d11d525690eb2122fa2c66653d2e469459ab2384a68f562c109634509ea578ac94d16d2fab590958cd54e411529ac59c23ac3842fac1ac60e5189385cf15e43d8b2ac16b73c87b160ad424534e12bc60c3947790f1b2c5ac66a84f48e9c23bc2948a8cd27a75972a8abe0f51065788716d2c63d5830ab1161ea41b1605ac688b55a4af0c5ad6b19c222a30418134ab5ac6344d19b27a8b186345fb16b58c5a4a68ce556462c2d284a1a17e758d292518b4d45b49e9c21b25b4f506c47598d4256d3956303169e9b27a89e8cd21a70810e869316845985a48790628c5a45f10d2da5fb1672ab2a082f4314988ee22a3220c63145188b60cc5a4a409d61422d2568d90ac931674314315835b428498b22084ad243c8317ec59020a32d24c4af0d921eb195672816629ccd454192cea6a1b25a41b228d6b2845045ac5f0cd14653b161a35ad311a33ed3d04a8cd1aa448a3474e15456f)
(k 9 17 0x932f694810ab192117f4ec8b1266a83848eac62f69d9561d62766a8b91c328458c2b9f60cd24c1626a89c972095354b097e4589c83355d1f6bd96320d8b19c2ba9496323a17b4ecc19aa2525089d8eb3143ac4598314d6445748a94d23a0b922dab12558d5962c9704747597e15d17ac5ab29a89a8458ab4745b49a85a46c91692ab205890e728cd0668b12c24842dbae6a89a91d2221351e424ab492a484d522c22c1164897e31a4945ad35564585212ad5d4ec2ac335290812c48e860c8b16b20c2d5591b2458ab0acabec188358c519aa2e23325c494aba604494b5aa2d78182b59063ac2d655863559355633ec33a2c4c49515ad314f462cbe879b121cab583641b2459aa1ca55a4a0d96456b58c306728b917a2d46a85a8e562418358cd5316b5aba13d1894751109ab2262d6b0eb1aa2ad25544306aeac2a0ade0f557426aae8354ab0c5a4a7aab22b2585490579563ac3543ad290669ca55abaa6ac62da58416d3d5396553b1412b22c6625310c19594453b032260d615753b06a8b519aae866a1aa09c218b06258b58d41494f516127a24a13d3069291aa884f58b17214692814e5a8cd62c86ac2a09d6b782ac4194232c668625114ec15d4e48694d2c4344a684e4a6ab23355d354e10929562e427abf939059a7268857a4a6a9ea086a9a4f55d3ad5f43c28ce785ecb4a921462ba605c3534af1832ba5ec395c356c2fa5746c83655d33a5f58b5643549486a8ab60c3166a9292c2aca921295a4584d9169116c58354d92d22543eccd2ad4d58c0579aaacad6584384434c11ca0c49c23d4d16ac19a3645fb162b2364d50e11ea3352958c1aaac8c59f60af3556b5440d5334ef1ca1aa7aabaa686ac35494ac6668558ae857897312b19aac182d66a8778d92d6a6ac61deaeab2a480933847a9aa2e5833220ef4a40d92353522a5c8254e115e3d4d55653957d1f))))))))))))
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
(brp 97
(vacF 97)
(brp 85
(vacF 85)
(brp 73
(vacF 73)
(brp 61
(brp 119
(vacF 119)
(brp 113
(vacF 113)
(brp 117
(vacF 117)
(brp 111
(up
(br 167
(br 155
(k 9 15 0xc28c1594c48434a5264614e117530a30a628d388a985182b88c2aca86b4637a6dc515792d2d98484a88544ed2649a94d5d41592657d29a312534a2b96ab8c28624bcb96157356bcb66a6ad2c98b08b49c2075d895a5ab53433224ac4aa222a21aa292510d0b4a1af2b6acbae22a24d4a291504d8a755d7522a314668578cd224356578c149569534534615893845345451508ab2e67cd78aa0e90b497565d0d5144348a8cd534890d08b4b2eba951495717ec24ab0819a8a88924aa6ad2d9af61352ca3f8664d0aca10d4d492b121ba64c5e4a8a2abe94e0849b93029ab12594be83f86e86057d454a769c9900daa2a9a95175da31452a2d389a92513524ae9b3e538295a30cd67c579eeb885149a8fd21a578b491526c514b28b2ad22e28a94e70ac60af0ba9728a9fa2d28685a4af534242ba8be9252a2d9b2e0fd67c22a3f4b919f14d6ac9f1ac6cc4345949a9ba535ab26c7f57c352a28bab565443744358552c2f2a68cf8c09793f463aea4843f46e8c7115092942d7af6a8abe067d7944c62a8a5443b4928c548451492a12b081429a921152ba8cc837575332cba8a1354542941baba8f765d4567ca88ba85189b2ea8a822abeba6cf86e94d6bd7b06ea6a1814d50d52d7104d46296a0be1acfd1850d66443a46290d2e54571c6389291512513524a4e96a11544c86a8a3f49b0a2b263747e9a10d98fd5149a92567ca758d83)
(br 125
(k 9 14 0x9d2a25c94523616a5d47e9452422a45a94513a8e90d46c7f05d48765cc9aae1a55d429a8d9615a43644e95111b5a5b30fd19f5158351c2ea3f4a2a9628a909c309d1cc5a4a883f5510b921a5c4a6ad2d585149aae221ccbad60b914a64484a8ac1a8e1dc9f0439720c1b024d50d2842368e82ca90b025a4ba94510e4d50d2a44340b55158351c9f33c5a49088ea8a2968691b08ea8a1423745aa361453749aa1a678be815457076a291b47c514c18534fd1ac6248f91b65c2ea0d6b4983434a889d06b089205451dd670a596a29a1593150d5a4374a69b32d658418ab4a1a908cb88d0be951374a6b06225453dcaf05d5c30a28ae28a5d48772d970a693508e90e5c85d54b2d20c55a4f72ce51d0d63dab0871453845f54d047d4521c4349a84ea3eabb4e28a2744342e4a6ad2ab8ba9693ddcb64c1352e5570238e621a5142ea2750d28aab8aecb8cfa8e2fa28a28a4c8f9890b86b89ba1c2b49eeb5859d210b928e15c4d8cbb26a285855129608759ca3865caf3dd453740c53dd0d0af5154d60ca3)
(br 165
(k 9 15 0xba9512e44d823a5cb12b183b48e9721652e2c782e486b6a6456326c09d5447e97221a988d6d58be9890544b91ac7f08e972af99e2c213aa285448d2da2124845d4a295133cc51fa24a4749b2e58304e8d0b8247cd5aca304ba89a8d5b662e27e92e86b0a1350d59755c4fd434dd06ad0d2fab8a622ca584314cf05d54524ab68314869a2b0b4209d5b45c545424908fd31428a4ea3e0d59a55c4b29756d50d6158306299e18a3f426ab89832fa869ba2ea6aca89454c56329c0b947c2bc60a1ab288d88d9c2b485097923613686abe1212a25d47e97219e37a5d56d51415e6e97518286b063060cf2d26297917d26a9897224a5789d2ea62979262a28ba97b060b4eb296d2d2262708304504dd1b2b6b068691b29c23a49486ad210d28a2e56569c14e4345445cb96b2932172678474cf1851fa5c8c08fd1510c569cb91252eaa2adac187e88e8fd2e48d84da1aaf92ecb8d58cf86149aae2d5ac61360fd47c8694a0fd26a544a71366eb061752a25c8cf3561d22ca5f51f0609756d46ca1ac19311831d23566050d1514c56369cbd98e382185435650d9a62bc82744949ab32098a3ad385a99eba97218f2fa45979098aea5e49d5145f4708c51792fa4c8b28c1029cdd56456531182d3aea86b2e1820baa3a4d4b928a31ccf10928a7089a9755c57b55c18a384668895149a82756118f46ca2a3a1323465ed710a28aa205831970beb1e5ec990e1b1eb882354560ca7434f7)
(br 175
(k 8 12 0x2ea242312a89692e4484b4a1a13633d1b030a5caead184345cb12b184748a90d58dab10d2a246c4541b575454868fe2ea5a9212e4cf0a118a5c90d1812ca9091b5d4175565b35a417d1fad98b4b565c8b484749b6cd1b5459725c3564b8605212a229a18a8e8fd19930686b565786e8cd0af10e22a2ea5ed1d25cb91690b516918332e908ee578c088a975172bd92e8699eb38b48428b51fa5444e92e5cb0a0a5086aea58da725c9b0b4a1a13623ab482e55104eacec0a2a3125d4c0a9a35b560a6ac622aa884b94d59c6b60c2a410e20d1d2d48685b4b50baa2a2d50d2e4668dd33cc7)
(br 160
(k 8 14 0xa28732a2cb90e16a334869ee31c29abd86794d0d5a9a548fd0868fd6accb9c2b48374a719e51c375090d08b8a8ec78bdb0a868518e126a98a8a15e544334cf0990a8ad632ee1ae233d4706e85357b434af3dc5a4236cbad621a4d4678e124abd85146e8fd69d6307e9752d2b197b53434abd8e1434928fd5a46ccb18b09095ed451455456729dd708f90e0709726783c96b2a28f98e1467bb5e4183b5750ed13524a5b4b51b22da84ac63f416a24a54a1a020c9b2d50d10d3f57106e9520a5434fd535690264c197232e67a6a2d260cfd18316d424a3084ace5c4b184e8b9212b689a8fd5d4386c1963109236435935942c65b4cba1a4258f69c306bd89b08d16226d97495450dd1fa1fa1bad38ea14530a6e93233c374172ba9da3f5af54497)
(k 9 16 0x4f847c771ee5181825457b5c44c48a909157544cf29a16d58ca894d11521267bea15765ca383f4a28cb8eeeb86287d14a4694e03e945474a922a1528499ed3826d7b115182ab95156428ac985289b5eca31452ea31c7e8425452ea58da706394569ccf22209b2a2424b3a8a51b064b858ca89115c46789a9312a23860f758cbdbae0fd4d4a4945234262544a74457129a28a678aa11f32eab8a383b88d29d452c633da7029d155ec22a544a7182ab8c756465c2caab863aa265ca2b2632e6d43148f9315457b0d78a3b86b885799eb59464184345a99e32c638284cf0ee18e8f9460c7544708fd2249282f6d9a8e1dccb821a57af665cf70a3997086af67b95e26c26cb928a4357b10d6acb19b329c3b0528f242465cb59462b80af14a3857b3dd9f0a698929dab32e8d87e94d1570a30751ba5498e8f81727093e284518c533c2f664ca33ddaf18f32e51c2bc4943354d1d415e4082bd0d172a399ebd84392517b534a90bda8a4341752fad98daaf6578a5534146848af33cc508717231c29c1673748751caf3f43345a8c711b15e428a291d424e170c8316709296d2a23f4b915146c564d5a1ac786e8a8a3a28a2e4fd64c2d43f45aafa51415d0d2362da435c365c4347e9250dd1fa5d492ace05a8ea8683050d5f4a28be84d8c14352518ebd82f692a1a375635c42a2b383151d24a1ba47d0d28a46d971251450c52e51d1ba125234494a90ac9252e4c54359305a9752bc9891528a30a5d42e51528a28a31da54757b33c0c546c7e8528529fa86b1e31e5f431492b1214563c63adab188985394a14a3f8a29af2364db2616118ed586390d18a21a31d5928a10d6ad257ed7b0a290d3f418a8d97d05394a26d0d7041ba26d0d2fa31d596cd4d25d69))))))
(br 137
(br 83
(br 155
(k 8 12 0x7690d0a09495d418a3a89951416aa29590fd545351590b88ea26545434a564c13a14abe98a0ea384a29591b44e98a9a8b383baf2314ed051557264fd0a29672eaac8acaae86b0a2fa2f6544cd1410a0aca709fa197594ba95928a5050d5a433eba9810b4af2a28669752c22e25855107e8c55a59f5ec2eab49510bcb265a458869cdeaf22757b05e4fd18a5789d6ccc9991336674668b258551515670629516ccd18a88a8b46304590ba8cd14a3f57918a2ea869362c5575342f62e6b48bd97559c5d417568c5919d2f24db7aaba9a066b3ab88b896565c68c14643d7104d4a3674e166d6f07eb7eb185f4a11b35e41092657d19d534c555c6fc6cd4d212b3aa22f21fad0817969d512cebe8cc9815949904686d19ad884e932b88b29692e62a2ab8bc8b159d4d51515)
(k 9 15 0x14929a5848482e48d9615443f4212b39972c267a8a14559c4d9612f2a6bae0bd9c365cc989f8a2a12d9ace58c4a55725c2de2dea897908da8a43458ad6cb8a68579752daa28c508da8a588a2ac22a2535790b7aa217b5f4b690d5150959d9b04747e8d39832756f0d91694c45a57946cb0a924d411526c9a961274b484544545889b69d7b1675a51b534594c18b2a9a5a4292b29590992e28a833db12eab4b2e4c96130a534474a69522dc604ba9690b1212d484c8b8b625358531430adc8b137e5acfd59c29a3028ab4e5a40e66cc4e98a5ec7eace062ab2c991527e0578cd2c4cf5a5976744d4352674d899169c69dbf59469c548c51912c6275355bc19a5b5651da2faa484db5a5c415e5d5654d5974c46cc5c45953f22a5a597028c668a913a2e53129a4188a9a2d3af2a2ae62e658c2a24d59b033476a62a2ae61420b15157321a9fb2e1791fa2d45e49758c1da5347eac629a29abc83349b05aaca9aa62a2ae6d38a28fd0d38d392ea2a1a15e588514514832ea7685b44c8a916ea2a1a8485ed4510913a3345a812ed0af6a2a1a28a5d4ed585675041734d4a8a8a28251413ab1a9a544fd14d09d5142744697d5451505e5451faa69152c4b0886a6a678a896d2342c226d452e56316116d63cbc9833269aac630a5844c9315456f69c56426ab784e9324c55165c26c589610469fa2d43f49894d2c44d961515577345a47e89d22a1672d67e89d0235a72d2b68b49fab1a8a04eacea297b0a28fd69d63505a10fd05bca31412a25cb4e2e6cb865cbda1a34e72cc79b35e55726c454a69290b72a22d27ea8a1faa08b22a2b08514262b5aa2cb85b44ea82534b98678c2aa2b7b4e9aaea28a0c14d433ced1fa1352844d5310ed19a3f4b4af2cbade1da3f45e4ce9314d56b14d1da3f5575250f))
(br 103
(k 8 13 0xba9932f6665450b52a2af86c8b528a4d4a8ac6d785ec5aa1a4a4a295108d2e4770628b9474a082ea548fa26a5f4b915eb2a8a0ba98a23545182acae6151474545151ba27e86abe13f2825a95111513f435691692d6054b3698ade21a10d1752366eaca548c88b699310657a6ab9a8a43b2e1455345256b2c60b52545488a942af84342622854520d6b09758c35eb1842442a8a2828688a88eb5ad243c11528486b8e11d29a4d44488e0edaf57db70a2ad20a8942768cd21a28a4356915143d6b02e46290a15eaca8a085515495cc0c55a46ca3a4d44fd0d57d972dc11a4183b52905a4a291a578b096a142254a94342a25148d2e48703b4a911a2bc62a8a2c20bcad2549155342a41acc55142a42a54508d425414342d4ba8baa9a16a15e62a8a9485cd452a22a2424a091a5c92e16143418ab4915534a09511511155a4b90c50b897d306408628b921a4bb625e4335411c3162584315095cd452dd67)
(br 183
(k 9 12 0x1510a8a626248dad2cd82d2a2aca565730cd810ac49727eaa2af847487aa20949835a4265732bc51865caf2e628c875156705a49b474ba8fd05e462ae6be85cca92ea5b50f5145a44d83464fa2aaf85189f1155ed0f545570a89454546644d5750c2b4666cc9aa2b88b4867551454e125216a2a55f70d9737664ccd9060dd1ac16a358c557c271a90ed1ba388a5054ae22a27092965c4d48a88a8fd5455f1dc151515151451fa28a86ad22a2146a29ba2393e1150a13f551046b061ba5a5715141bab895f5649481f4d11d21fa448a8959284544ac8b8a8a2986290d145374544acabe358ae22a5147e935046ad2564b910d1fa5a42e2a2a2a5084d4b2aa238a23545374772bc1522d46b2f228a454ba94222a5a4c50b899b306a2a1a0793145a8cf94560cc9b8e66c444a28b916ad193e16a284358be13837460aea33a22abcb520a35645a4b8a8a3050d11c30a5a4514a8a2a3264559b5e4514514712ae8684e95128a2a2514dd1935a4545156747726d37)
(br 193
(k 9 13 0x27eb29636bc5ccb18ee0b4b369f89f9c3292b985a4a49516dce193f57c5a4a48a8abe05a9368d8b98b6ad2a2a7e4bb2e0ee11c5a4a2858d4d042abe0cd535735a44771c5441fab493522aaf97305a54521a23a7ecb828ab4ae614d5d4a88584a490970d6957c2d25d4a8abe5145a57365c22aaf84355f28a44b6e1796e152294584948548c52d2a292e14129a2d2a28398a64b85a8ee12e1454fce7ae605aad2a086e8c51faa8abe3595e060ad2a685347eabea884497318aa296eb382e4cba8a6045145159f5a42e42a2b2b8231437462ad23746288a972b29611651721bab4b5e0dd18ab4b3e35af61755342eacf98145435ebdaa222a434528b514d1fa4346e8de2256957c1422255f059d452845a459d453747716511226ab985290d5a45a45c9faaf97b14c5a4a28ee2b850844af607e9455ed692c6cf81fac0a9a16a3f5410dd13a1127eaa2af8152a29423745344b98ab38d6578b495128a1fa434d115128a5c88498a0bdaa25d4a2a9a58c0b93f487aa22c6a2a2a1fa434a29730fd57d6915cb7169022aa6b825e56967c33e43429a455c16dd6957c3347e86689d11c5444e9712123e84e95121262827460a9a5150d0c09bd2eaa68435695042e4b489d514382315b704b972305a70b96bd511ad7b086ad22a25a5451fa0dd5a47e85c844ad2a29411ad6326d37)
(k 9 15 0x1dc9b814d4355f21e3b8518851822d4366b99a33261b8a296529a304a88ee9b9361455cc2f66e8fd1dcaf0bea222a216967c37460aae0e1252b488e4fa6e22a1528684a4832e6578948b9b4eab85a5592ca57ca88434a107eaf22ea2750d26d574dc7716b27e1fa37557022aab93a2ae8691b57c16a4fca293a5a45251b5cc9b0b4abe4fcb995e438d98a293f282cd89b821ac2a6ebc843da72521324a5376cc3f45650d68d570abaa24fc4fcb4b3628255c11555d3754455cb49414fc5a51b6cd5f1751154dc9f9691574348d8b88990992e23b8594acb3264dd707e8c55c5695157325c544a29150a2ae657cab90e0dd1525a5452922a2af818a5c8dd152a8aae4b88a8455691fa22a132869fab48c511a2e5715157327e4b8515652a20375455c5652b2b988a96957d372bc5145c5510dd0c52c4314515695244541ba9a8c5515595cc2d2b99515ac45418a4593f434514850c52c4514a89baab9461453f4868b99594d44548693557c0628e9595455cc5ed6b10d3462c45148555c1fa4d56521aaf8ea1852da9f84553727e2f65a51b21426ea8a6a7085d50f26e57c515694a4b715d97)))))
(br 177
(br 155
(k 9 15 0x16916916a5142fb7e057d51454b90fd3343f43f5453856f0fe18a3f42d486ab20509fa8a9c226a2b2326a09152d4a88508c9a827e8b88c9915385455bc33ea28514994342e2a2a2a4a4f70a28fd5bc544a084353516e3f54571cb388696526a22a4347e9721693f5451ac71ca883352521a3754108691a24a52a8a3bb065781fc6b08692a2a5691823745298e073252628da894b028684955f1fa3b430a4944f162508124c09728684e0b9993252529452d28698e13a2d46e83f4928b567c314d0b26b48c11ac1c29a8b4a522be2650d18a5a8cd16912526a52a12ac8668929422121c257d69435410a512557c4caa216a3f4848e10af97226470aa22d24247e8e150424aa88c08948e15a4b518216284ab235b561fa1812d47ea6a1fa928d69811fa31d511691c24247ea820af13cd086fd0d22a7ea8a24a4d47e89a91524a3f5510fd2d2a08685ad1fa3441fa929af5a54510d83070a6a4943029a8c9a4aac8494c721e1c27eaa21f23743750d5042cae59710a53854503f5854d4a89410a51a23f45ca8ac1ade4d8629350cd54425c5a8d126aa2818a2d268a8abd8a292554421ac08dd4d418a8484553560422aa888a8dd4d479051525282bd8928c728aa8818ec9a12454a2a6a5287eb883444d4a51356fd5708aaa219d294c0a6ac997b1450a51ba9ab3e30a4947e85796718a3f551109504068b3ebd9511fa9287e9512254560c4541dca514517945445575334145295931413745451542421a528a8a2a5cb4e3a80aca1ac2a6a0ce94ab88c29812f6a8a2a848c28a8a2a5c8274a51fa1fa344dd05e5a75f41dc46ae28aa8a4c8b4867d415ec1652e4c2ad27ea521fa21a425450fd0cd31286b0a15128a504fd0ceb7e59cc4a1ab482757102759d624b2aa251515384a7)
(br 179
(k 8 15 0x175041b7e3f5450614679715445c467a8a19a32264d4521a14e6391b5342a467b5e418c190d094a3aa683449f8a50e631e94983424bcb666286e5255ec60c6cd8f5b5450b68dd29a475ad08d95e2945c9a2a892eb482e431c5b8e15bc1326385a96e67884831e64d6f2f2a2a1a494a70af1720b92345355129c2a25c97b10d2bccf25dd70970b91c2358b717b33c25c5bb06d7a8217119e18533a53b7e1d363cdfa3e1fa15e2dc67b4ab7a8a3266ac668a28674c494e8ab7e2f662525534384be8fd17524ad5a8203859169c0d15a5a51fac7a8a3120e11fac79852f621a4948ab12dfa9a070b4e5ed45057ae253467a4aa0bf6070b22584b92d214a1915e4d156419ebc9bf5f49f84947eb4ea08be82947ea1ad09150fd28a1fad8a3ea6b66b982947ea9a454384548a50bc94e7ea8a19a09760c3447eaf2a283f4a50a519a2e47ea8aa0b420cf504a68282668b929cfd5d50f)
(br 83
(k 9 15 0x18f0a6b262522e58f55d691b529a2a25147eb22584172c78c7a8a10d24ac8a9ab48b494d34216a2122943c8b5435910a28fd2d2868d38cf4957950428acf8a896169c23ab0aae28a544abad210d24a5eca8b225e54125dd714529a17533ced26a3f49294d5042fa8fa8a71cc716524a076aca4d5314247e86c8fd18e18a3648aa36a686288ab3a4c4989d333a3b88d2f218a26492972528628b92f2688b89793f54569c534b08df8b90b91fa68c5f5bf47d3506fcc55c4ac9910fd0b92951f0d9972bca8aabae61355c4948e126206ec18c28a513130a4dbae14d342c28c2bf6132c1898892af2ebb3e21a11d534d0b060b94244fca6a4ac48849a123abe89288e92528a26a3f4dd1455359d11d11d374929a1145534c51090605756c51d28a98ae60cf474474252d093f424c514514d384b6a1ab08515091723847e88e85289d1da848a6a4ace8e58d91c22e4594a28b93f50d0b52ea1ad5b5454c59169c0c09b221a4a5697ac3fb1e13119a8691d11d2ca4d4b69b226a5b47086e91aa2ade2da151644b694d3645b5450baa622daa28c896d365b30cd14a514294708cd534988fed39eea582827684ea6a4947eaf21c254430aba8869312649b5bc28a5d56f04da8a16f306a28fa0ba96a9aa6232660d0d31dc714d22a2e4455310c89793f45489d51422a708708b914a1152e4988aea882da669511726794d262a0812a2d4e119a678ce90d23464c644bca2a4c4b9515cd0234a510d302b29155343f5411612da1727ea8ad083346119e1351faa286689b26aa0972bab4e2625349a8b897951411524a4d4c2aa25c8cd0c8b4e16d2345c93163cc2993515cd1292f229a5849ab1e29a4d5a75d44a46cc5b5a7515a155d0f)
(k 9 15 0x11d21e4a4212be8a2887212b990f33cc18314a099e23ac1b5e16d7dcd7852ca096a23a6c88eb063581522d50d1023e85a95122a514b933c770cf16147c159252a2a3e4b87e8335615349f86791f515af03345a99e5bc8304199ed7a820571412d47e8d91dd5f0ed24a3f43f424a3156921eb08af90f4a420d1b53411d22a3f56920c1428a9250b9236c28d957c30ab7a1ea886bcb7906262b984da1ea2b8e5b85045157364c19ea094d67c26c8e8cf306d38535912f221226cc192edb82a45156f19e4182d46b2225cc60c3f9735a49b71c2d4152d58375091622d4971ac4442d45445a8d6d58a6816ab4b6ea094534ec1936d782be43ad62940a0a1ae3abe1824c4608a55ccaf864d0d295c743c435bc28a4e8fd0a5a1a3f5811750b493152d1d2d46b26c145274b713126a1c24d5452d4e902ea359365a8cd1693f42d286a820d616e678a51fa2da21e9a8fd5bd4511d19a2947eaa25c8ee29a29467c534a29596dc2523f454a8a41ad21fa1933329a8b49faa2ae60e1664c498514523a4d82a24c91d26c5145a8b920dc752d1f31c11126c31c3992e23805cabe5cc878ee4d8d6df82b88780cd5352957cb9b4e0972e4c71dccf1452121fa68c31cbeb7e21a5f54d0cf2f62fa535b31713f40ee26cc7295455cc64c21ab9a9ab4a3eab8578a8852a8a4b8db825260d9f31ea294d47c3b88e94510d30a5e4b095e052b22a692eeb827e534c52a24b86291d2ddaf5a40a52124b84b95e86a8225251421a4748732c47438ec1a8a63caf52cf7))))
(br 207
(br 171
(k 9 14 0x24a47429a8e9fa1f6534629290fb4745e4b6b3618ab89f62b2322a69715cc0872a45c9fabea3ea28564564bc9715142e2629790629c24751f535731794dd1502949294e668929355644d5310948cd9733f51f07e997295250cf0e662a8a11f5148719e5357308719e2c25bd9b3ec58465cbca52b4a3a4582756d16d11529a639294c419629c7309a94e5f4af8fb27463a3a6082924849299ab693516d26a708b68e126a3f48f85e48fb4e5c4709292754518516d0afac2c292552c2d41f64e8c76154916b1fa385450a29723046e85cd1f1a70e67d94e9aa3acc82de9aada3b44945356d33465cb68b68fd4954502a4b89baa291529a98866cb5ad23ec3f5452be2e6a683465ad9d5bc1726795f65d35475750539f64dc4d4b4a62384668be8534e119a9ba2a14a21cb69972d633c58494ad21c221c28a438e129c679f68e9ee0b4ada3151d066d6d5a5150c289498a8e8614beabe2fa5bcbcada92a96053a5216f27c5bc9b57d251da9b8bc9752e63842fa6e91518a2fa5cd6b252b6a8a18a18adf95f05c49d6753716d51c0a14543b4cf67426c6798a4c56f4d509)
(br 181
(k 7 11 0x4d47e85d470b2e32e3147b85cd971ee53af21691ba43c5398e2d23ecf7585450b48a2ae619a4d4708385454c50f1752d24c474a8a4d57316957c8765c2de4187309d06090e6e8ee2d25f51f1751825398e1ba5a41c2b48b49f68e9353dd4913128a5045b49a9753ec3f43ec2f2629974a51d5a547)
(br 175
(k 6 10 0x2962d2454baab22d28e8fd4d47e97224a4e91b52c2d2b6a8243b2e1061dc4948a90926c26a4948aab2748a68a494b47484b5e63814a8aa9a066b569292156416f4955942537)
(br 183
(k 8 14 0x19e37ad3818965cd394e31ccf05790929ce119711d51c47cc721dcb024af5b4226d0918e28aa3b06125252be98918972c624e590e24a304c70849975147ea6e0628224a76952947466d150f733a18a3f51d1b133a84a8aa3833c438e147465c5f445b7a11d2dac19eea2a92b48524a39415b49293516d31218e3154b0c29692eab6a8e4d51d09b95e16a334f70c52d28484756907daea3dcf960423abd82bc439ba3156d3454558451492821292b4e3748a82bc6ea8a34e5c5255ec9b1931ba4c48a88a8bc91f22ad390e14e2e46399e16947492a520fb2968e865d4b4948ab96b68212d2a8a52c514a59cb65c6941f6d297b514b49ee09b11c5a4a58fb29d4726e62819d424c519aa28d6a2a70832ece99e21e52c9b9f24c48a864d371ee11f31c274b69c13766e93122a304ba90926c35abc91f2624394ed397166c18ea583b579262878608dd4ddcb4d559)
(k 9 15 0x5e51553414e60cba8f753545212092b06424c086e9a2a2ac20c714550559137179534474a685c5454ddd3137252d982a45e4b69369485e54d11d1fa3152929c2bc3f48e96d4a51f66d6902daa0829ad998a9ba8ab084256d0628e91f647d852c20c54248f8fb5b428d7951447c7d9c732e12e28a3f4629f6e6812e3edd329c1295d4a29fa315df32ebca3ab4b06a3834253ac21691455e429a57909584c50d8a3a7e93551c18a8481fabc925684494c51971faa4a8a0cbb0ad89254744d4638a094923a062b4e9a9254257d0a392124a5783ec9d18a32e18a929212bdbd0c51a2848c75156d01a26b492a8a47451d09315b3092a3ac485148485aa3aa38de8629a1425a75b56160c30623a535470a6a8a9b95e3043149291d42410924ac1b4e0af212a2a6eb08bc8c2b4e23a314212a2af2a399756414e5051f1bd18242583051457a3e424750af33ca6a8e029caf5145765d6d5ed4b0aca8a212b08584a6b063b81464e97551442452583092a12664a290ea58908b692523aa5813a7d9793e46e83449d5354558452c514e105a9721756048489d14aa2a6a13a2e4ba91511546c04e98aa691547c5d4528d15e54526c236bd8a089ab56ba8bca8a39ab2538a2851492b062fa0a0b7a5a54560d6d52c2e43141ba9a8908cf3152522a5389a88d0cf314972bc18ab899d274baa8a17206ea3e679750cf314454ce96933270a8ad9ab2cb8515792622da4d426ad99c71dc8714916960c3f8a68e128a292306ba8d63b8a29830a29152925d4cd5349a8849c2ac9695e422aac96d4c4a7070a9a5049a86148a8a5564b09695151f26cc714d1830735836cc46d7b535452121810a69693149ab06a285157b1c284ac228a534b49970bca8a708c09094d5594dd73)))))
(br 217
(br 77
(br 171
(k 8 14 0xd111c2be3b973084abe5ccc70afa12534a2a6e17309d564a288a8b92d284a6e3fb7e0a94340ee444314baad286a6207712e8695f604bc9752d21792eaaf9691dcbea528e8a884a57527e3ba8a26a4c4a88a8a221a72be4b9725a45442755928a9b8fecb84b84354d18e25c41ad20c52f28a9310988c54553527e13131ca2a9ab984c43f14d179262d0b7e32e13165c7710929a468b969d4b0a6945262d0832e5cab2514534d3a62baa1e14d274a8860892aa2ac87094d19d2f2a8a8a08a9324a57d26a84a6e538a69311822e41824c8bca52cb82522e57514e2faf60b9604ba97b69c5ecbc98e22a3421724457521c4d434a8e975172ac93113f5149910d28a2354d5cc179534c9997434639611973261a56046c57566d295a5470b69454c4a682754d10e2e42626649d21221a60b4e1351fa294d08ee2e4c75cd1f)
(k 9 16 0x42428aa69a323ec8aca109614a68cd16a364a2ac253847450a5228a2625157521c131434e1252145595a729d970c51455d469ca288ea9ab28ba8a297953428a418d14a56910928ab0a8e12e32e0ba98534a8e9455a4b69f628a9ba8e05a94e25d1d30a23a515971454dc26ea68928c7236a284353724a848c28c7475691650c08d13154506389716ad394747469ca3a12b08438c08a2aeacb8c714d24a4243626049d514424c51a52128e8514a712e31c1f2a28c721ca6aead3adaa5b060c28b94242da584a712ec18a88c294e8fb4e185594b6929191057a8a31c2eabc99118528a5b5bf4a59b5a44a4a296d1452ca5b51f094a9a2e4b48c716d69ca752d4704e8cd53414ace857ad2062a36d7ac2a284954528e5082a2dbad251d094dd7b0e1090a6e21a43ab2094b62c09752fa5e4a8a3a22a3649a850463b8e2f622aa89254dc9fa122a215171cc727e8e863adac1823643b2e31c5445a450ab22d284a6e3f82a45a85a84ea521c734e8e8b56047731c24a849594dc6b57c29aac85a4d108765d450454c71b24854d28e08eb4ea69970cb85aab25350d18e585475d414d38484a6e1bf23aa6a8eb4b5606392146d4d14d51c172908869a7535752820d126411f295853845d4235a55943e56108d0af3ec0ee50aea1472347db4aa6a8ae78af88f828a46b4a0d15150929da716110957d371151452626a4df84690d18e2e559264b482354518e4dcb4a9aa3af626214547c23a60c7725c19a43c5a94521c315451fa4d48e9253eda50689ba4c50929da703a9422d24c4df94e3425145a45b4b4a8aba90ecb82d2a29615342e486828aba90ec189909d1825d40dd0d535df1450b9474284438bab2e86898a12d388f97531d47070890942ac828e5095e0a69a28d89d315450ac97d51460d2526a84a6ea5810d5a51b2be2eaa2b2e0dc94d59447569514b08b294d08729ab4961435474fd73))
(br 57
(k 9 18 0x164e12840a29d2a38a39ee37851cb9967514ac8a29592ce50a6e5789503f497504424aca6e3025049f89093f5845344dca698a4d470ab2b98534ba93f0b3a124ba8216e669355645049fa120c52649fa3a3843842425859d30a62a8ab9855d5906eaa255d090beace5cc69d7b515370cd2a213270a1e308989510ab93f5cd1d09baa24fce144425c2c2a291d26a16e4389a8b718a4fc750fd2642ca565153857315709a8fd22c4ea8a17955cb3899262a8a1e1672aeac8a89572c28483a8991c2a2a6e5c851d6d2a23f48782dcb099a3757314712521a125334868a221d4504fd452a251cc54245cd1d60c14aa289b87eae6668b3a3aa68bd82d5372dc19725d1d3f416d2c59721208ecd937315291372a251459cc71572ce849613856929caf84548e8e165c7b8a7098a1a1674a51d0314b945413286a6210d13a584994757351c18a57d212622ae57c538868a7252b4a3a16929c579c2a684256950455c21c65cb392e51cb91692beb0aa20539975ccc50388a11b42e65783e9624591a0abb2e2b87f02749910eb9a8e5c8cb8384a759c28e385670e15adb70a75ed69514cb09b93e51cb38514b691d2524d54732e0a2a8eba85351d3024fc27e53459102a29fa12523ad396913f4a4474a2975534c5087161535510c4a7e30aa2969385670b3a9a51c3f53f04754773ccb87e9471c21ba3859770c65d3f5157329cfb)
(br 67
(br 132
(k 7 10 0x1651414345cd1514b326326aba8a26ab59732be55ca91452c434415286942274b711c52daf36e2dd6b2be5cc1526e98e09ab5eb586eb2614a494be9355cd571dc51451c2daa2b4e1352bc514b4aeac7a96090a965149ab4e1721da9f8d15b54526aa3ae608692566d691452ea4949a98f52c26abe8b69352e44d5455cd5729c21ab48495694fc12ab4a8215f69cb0aa221a2745046e9a2d396927e4956d0fb5440af5cc52a1a3b4e151567)
(br 152
(k 7 10 0x2d206796edb85a43ed1b5459704a59b5a4544fb51d6b16d065ca926a86aea13f2ea31ca5a1ab4866ccf16916b5d4734d0ada31e69c4eaf253a1eab8ba85d545504a88544cf0992ea5446e94e8785f5150892b24fd0d5a5670a59725149a94555ca593a0b6a1aab886a966082a5696ac65ca5a3605929686a7e28a172868c719746c6396537433ca6a1a54846d4d18e28e8696e0c770c31dab10d2d621acb8c755d355d573)
(k 9 16 0xa588aaa20b495f2944aa1a5cc8aa9a15f2e6ab8b295f2e6a5a6a055d6927e949fa02965394aa69fa868b9a6a2a28a88685050d29c53459c7d94b545b50b495749421ab4a8218ea6ae617231c9485a5412ea86a8e66ada1150a522c5d49d5b42748aa6a13a3b551090a1a4942bea893f4548d09d15f454b711521a374296b497516e4948a9352d424a17352ca3a1a46a42578484a714b2bc16968427486aea538fe31c32e578c713eaf85a45d5472e46391b5441dc4343f8b49731f64354725421a418abaea5396e66830a8694d3345a95126a14e32eaf8abae65a5153855905445729451c7b97327e5442e6cba365389716e1ba19752ccb0cba965395e19752cb590f19330255c2dac1a965d5b50d615e16eba8cba7eb98ee086a7e2d48dae652c106b984959752caf0a5a361814fccc8869672bc65d755cccd33c27e22d731730a74354710d51cb991b29c5489710a0fe4f8c729427eb991b38424a012430a8ee1ace869062e601854720c2a46b4356725c0a710654b2e3854b2bd690cb94727c5ac255472e65b852c9f9fa2d4306a39732ea32e5451b3342963f8e116706856d52d4727e7e935294a70594b492529c46d6b09a95970c1524d47d302a5ae64fd970358b52e6928dd00aa7e8d65d4b99ba5850d23eb395e7d84e8668a50da23e29c9493ab691b087ad61da33567544664c096104948b66429c4ba7e24a57ada46c2c24e8b690a15e66aa24685a47da8e2d28d85784289d5d5732dc5b45b51513f3b42ae4e94b27e5a50d38459cb590f29612e51ca593f5a4fd2e545)))
(br 87
(br 162
(k 9 14 0xa394e0c51c2ac8628e15a59705a5c31bc1971522fad229d3719726e11a33cc08ba92565d6d06048d18aa3ac226e0cd38489040b2e92ad2a580ee4bad29fb06086862ab2538564b6a968fa8e29a30651cb2b6e9baf60f716951dc714720c71ccb8a71ee7dad616909719e29c33c708a7565c30a74fc37a24a475691c253a96cb837458ad25645944c8e152d370b92c223ab485c8fd11f234990c510d090b3a314a726e47c8d0a721a4dd6953429c5b99719d21ae199ea3ae609d12e3581472846b70c14e408248d608d70c425290c221484b865b8e197b29d4720c2ea869832525e42346e8c521a8492eb481ac8f8ee51c23e1ad4d25241823e5a446a1aa692925d410708314cf29a19e614a69c2e78708a3a9a33d7b0ec3624183843b1611ba1b94e19a25ccf07714e1fa60c971adc35cc18a20818a508dd60c6b0a6ae6102db99347c1fa31470ae60762749d3745f06ee193f09d64c5a8d61615cccd29c2046886699e5b9f636e18a1b4c08dd0b912e7e8d617b1b47083746b162508688a5424a70a08a760c60cc2979535474dd67)
(k 8 13 0x2d23f54d09b9faa88a889f9513f4534a8a2a21a12951cb99422a24fcb39472965c8a68b393f2e629aa39060e14349294d52ca73356d06eaa2494b38302a593f434929152d425215f284b9a6e929150e116e1754a4b514d4550d5a43341724dd2522a3742d2b397317b51c9b8cb94752d0d2344dc434cf2522e659c30236975142868b3a52a698a90ab215f534a38afa962963f42be59d4d0c532e57d4b484bc983312b39730d892565d4b27e19e2cea68628a54a5475a5d9053a3659c296bd8628a52a54d19a2d56905a54b2be5ccb3a9a90a1a1475a4a595f4a5a515f0b4acea686044a49ab62cba9621a2d65e5690549356c54b51c6d47451c53829c9aa8e4dd4b13524aa88db84544a4c551c7094e57c30a5b52915f4945d421a629754748aa8e5441c22dd85505670afb0a0c52bec2a523065f5250c1aa28aa6eb480baaceb4a3a595472be16551d4b0cd11a2ce4956930a3755148509))
(k 9 15 0x4340aeab9c22ae296a38b49ee8e9520e1132cb9470ee5c819a10a4caae51cb91452a214b15d5728e2967b9526783845c93a29a28a429610ac83caa25144299e5c8544b997b0b955ccf474534a89150a910a2749f97329aa282d2b5a8a5449f9571575cd1d3849507e90a04ea8a3650d1fa26e8a9c25096e2c2384306a39f655c2522755743c385371451fa13a5c88a93109ba2ac08a889a94b2c24e8f7514e126413aa289089d22a3f4b911b236a690d24aac8bda8a25227e8689f972b685cd7b14d5b54b09d21a46cdd17b2ce55d6133426ea289fa9a47c515611852ca0bcb2e5ed57306a2a9670b422520fe2d44e9215143f45a84e8fd2842d44e8fd26a52d572e44a4434572362e45447e8a952c534dd0a0ada51561335750b3ad2306175534a8ace7d93f0e39976c45858f2f6a5845865cbc9164fd4519746d730868b91ba24ab0ad219e26a7094d5cc5b4948a294d5cc92a96ab859cbcad209d5148dae615159c46c94a8e7d84fcb69732aed892552da5474a7)))))
(br 227
(br 67
(br 162
(k 9 14 0x5acb3859cc7ad665d4116f1475accbad22d61a12a2b59835045acc1ad2d782a267ad613128cb58cf2b2a391b09aac2109284869315acbaada3847e9510baada212a88fd51c694baa62b3a822ea544b585ad5132e4fd1b0e1ada5447e828d4160cb5a8eb4b360baa62cd84e818e35aa2c1ade16d0a33f4a8b6a4c56743c302b88694c8ae2c99752fa5289b19969c5190924a1514c4d09b528eba85d4de93f21298ae2cd8b6851ad2c1838646ca70af2dd8308516d34a545470b746d9b59c0ac96965d8530260d0d1833966d4cb8c2a8e8e865da505499a374beaa28dad67d88f9310baa8e4d851c98aea5f59707ead25858f0c08bab2e4243588688695e5d43750951d6d04d98151d6160c302868cb33a0af184549093747c86e9691ac1ba5a59d1691fa86a8e2fa2a4708cba6a98adea58b38b89592d2605bf0b3b1e6056f0d130221a10a2751d51cb70fb2624344749884da1a5b83756909d3ec988b4981434a965c212ba9491253ec454cba6202a54d51cb78af2d6fc9754356d0cb9812c24356f09d10d184274a96f41972b27da3a19e8691514acc8528604fb47465c65cb7b465ad0d5d45643265f55734a5d4c18cb5ac2b24c975295094d573)
(k 9 15 0x292545850ceabe2e6a6a2a16b5443ed57086b0aa58a6ae69a8534a093f3f45a8c18c74543f4869351514546b11516ab988a90d0fb21a538868fb26c3ec27e92a1ab982d2a0a1a455473356d0afa1a15f615412a22be8a8a894b11514a1da2ea86b02aba6a2962c25bd514945045458505a55f296a09754348a833cc98b9a2aab94b4d42965cd3f2a292ada848ba8ba85d50f4a4849da2129a8a5947057ca59732d56905295f61509504a6884a6a86833460aea15e2da66ad22d284859cc754525021a2e58912559d6966cb58535910c723613f1dc4da1acd96b57c336af9572ce8786391b21a10d5b547066d5743474a6ab9a2aac84d55729254429ab382eaac8c08bab2e9aaae5349fa1ab98c186391b0c71ad9d0175615974d5570acb2e9fa1a24a5aca6aceaf8ba8525a70ba9594d4b9175033d7565d3529a86aae1672e48daa27d859cb0aa24fc4fd0d16f2ce5ac544fb0c705498eb3abe3585350d5cc66c7d82faa8a2a2d44a45a9675d4b90a913632e5ad7534a86a8e1ab57cc999b0a4ad657cb99f628e534af97332e86851c9fa12b3a36b48b08fd2a2d8925434b48b918eb6892ac20a8b4eb68638b52d25456126d8314755c46c6382d492ad2374c18d6060dcb4956d1854d50d05a8a55b47e95136a8fade0b6afa2da4d4b93ec55d0d5cc06eade60c6b31d5f0604f9086aeaab8c29fad19512d215146cb9b621fa5445a4acae692b2ea5a3a09d18e5351d14729a868ab852d1b5a455ca5a1acb8212a3a1a0b95a42d253a928e843575534255152dc14a09552ca4a3a4556938429a668a50a58cb474b50b914b4346ead210d336a5a120cd1822a4848b5434296d196b4757505bd7351d155b42cea68528a58b795768cb5aea8e85f59b4555116b0a594e43cb585a90f6ac5cd115bc13a47476aae2ea2aec096a5c82eab7a9618929a5c5810c0ae2848d396f07d29666d975d5574340b71dd6f2d65ccc74d531))
(br 57
(k 9 14 0x1ab5ccc1a9a54457c57ce69a32d6ce8c195f5351514d1572a28aa6a2ce2845444344da823a860d5f21e9485bcfb524fd1512824356926a14ecd9731eeab9515345cd3f07baae4fca8a2a70ada1572a2929292820cd973615572be9a82ce9baa2046a2a30557115545352d2c0857d412ae51c2e68aa6a5445049a9c227e94ada8485a5370e107db0a605512beb385d4fb0e14dc24a4353716eafade18e0a694e51d691251ba31d5159c454454cd10d16715f435156fc4349a8afa2a8489485c89b65c544a694e92aaecd8cb98930221a21acb9f61972a24d5375bc32e0fe4d89f55c5b8c757da303a89a9323856f3b46691529a212454a698a3ec51ca6a1aba8928e09671754351508aa6a51d0955c50492846c86b56a6ad2b985cced13543457d155ad5908694e32e28e1c25c59743494b3615114d1fc22ab496ecdace2d23ec87ade27e5a428e628b7063aae9a8ea11529c34aab9814d49911538421aab91b535730578518b92dc5f16f32c6389a9732a25a42e2ba9512ae5a59b29d6b4c414e604fb02d44715917d3228494e7d83849b4dd6f0e193f29c1fa5396e05b93a425c336e3f84d865c9b3029b82dc7f0a89462625c94e8782385347f28e4d81d56d10d2124957110d24a4257529cfb55d9b0b394e60413a46c7f6fc1c25f55904cb22615a75bc1363149d1914243a49896d19143484b46052a6a4fc7e9322d234a5a50d5359b51c37427e3a83757527e5f49913f385572d2cbae61475cc2ce868af3eccb851d9b32e11b694cbad21a351d731091ee2bccb89f0e12364d4a73ed850b9ae22e28491b252bead610f29c5b4a896f16f4dc9b0204a1196578b713610f29c544b793651bda07c9852ce9b90f35ea89720a39735b4cbb8628edb85cd6d5bd6960d45)
(br 87
(k 9 15 0x10d614e124aa588eaa229659c52d1d14b4950915915929ab99511514dd151590b8a7e928b0a3a27e8a8495590ac9674353113f15f52d1d5d457c4d48e93152c4dd15604b5026e52cb996a17232e4099aac86288d425251ba0cf5641725bc8316757cb6aa2191564b9a9a3029ba2a2e652c15f4554d0b3a9a5cc9f94b5b4e114124a8481c253b2e18f33664cb999731417cb751d311970ceade0d6b3b560c494d2dd670a096eafb360e126eda8a0acec9824a848b5624ba94d5cd5943414e8d90d06295160caf8a22ce152a69470b72be5c85395f46ccf0b51514541a55bc81236434c538459c1b124a53b2ea5865ca74fc2dacd99719752d474a51d5a44a4a68534a4ad24fca8857c9baa25258138419b5a5472921675a54d2a28e9fa183169262b796e0b6ad2c1a8e306b38da85b5691692d62fa8e4fc36e5bacecd8a681fa5bb365ad410a896e59ca385b8a766c4a4538e10ee2623a4b75ad6920c183524b69ee65c695593065b4cb83748519aa89ee17d2049896eb793f05047760ccd88d96eb39f619160c5bc086c198f73ccb94e1710dc0fd2650d14d4c4b38dea3833c7e8e15bc21a2fa8e19e4c42d50d65cb75cc374988289291c2b481c2b498365c5c49a96d1c2b79ee18f2e665cc502b8b48a329c468eab693551d4b03265a50d565972ce0c9ab2e5864cc0aa2396cbae22b2326b89c2b78a684699d322212b79675445bcb0a6a0a38ea3856965d834dd45)
(br 193
(k 7 10 0xb7a2a1734d418e2755f4554d10d252296544e15b42da585511412a26c8a898e2825d48a9255a5090a4ae62c246c5456f2d2a58a6ad25d4b783eaa2af853814ca723ed8a966383f4baa521b15a5d91612d284a8e8e8a88314ce981322a8a6e146212b48b496d39e37985322475510a35a4fb1692c22ea2944c9915453751c13a425612365a57306394914d5d484ada1095b56111b18e4256952d45)
(k 9 16 0x5c4bab9653823a615512966389b8fe66c1695653765d5f0b6b0a5d4b485b5bf0b8b2223a5b55f2962b26053765da30a29094dc4dd691455b59314525251c29ab4a3e29a51cc48deae237a424ccafa3a651ccb9a35d46fca3b021512925391f1292a2b694764da70de9935c4605972ea9b8538a590947cc766d57011d212da91b614a769c5844d48e9a52a2ac9091dca296d64418e3b8a29091291c2a094e2daa3b0a24a5042da565410a653b2e30a5858f72c33a8a9350a898e3226c85c5255a50912921a1f29a8bea2a312584c8a4aac85a59d15931257cbe9852642d24fd5f384296639474a51d6ac54433a43585322ab8b703745b53f314868b88b693556463cb898ae594e1ba142c2aae26a2a26296d51d4b11d0af99111c2a2515712b23baae2dc2e24755711d544322a2975564a73ec18155c63a1219132eb88e15153768c5148e9590fa0b898a435450528cead25d50d5653701b2b8a8a5b48eaa221a21a2da9294e21a4953756428a5a4d2ae2ab9f609baea292df9415650f64d6f17d26e28ea2813ad2a8a1572a45ba1a8e865c9fa8a18a4d55909286051d4d5572924fd5f1472ea28a4355906294e18a434b0a8e8ea9a288a088a96914d3355911b14e27e6287c94d2d2baa8a2ae4dc18eac96104e94a9ab4e26a5049fabe848ea22a13f29aba91b514504a2855caca1a3b5354241b2ac94d0ba8c15bd5708114d326868b91610be5f4c9adea3a3a4c80eecba8a5b42748490d55c4d4a2b0a2925156909d13716e8d94553428a474a694e9f84244253555c515590a75351538573)))))
(br 247
(br 87
(k 9 17 0x8e8fd544a0ade514fb10929a2d24fd6d16d1516042924fd6d212c19a32f6b7abe3b8544fb2828f823a54423e4257b2c2a2ad228a2b25850d50418a8691d06798a3854552c4342a2564a498a8e80aac19811dc68ccda3ea2834a5a51d52459466aa2322604cd98516d1c254440b06a294e7dade7b80dd0ddc30435452b24259309486ee1ade1456fc5146797b1fab7ae60c9a8ab992e5384b868cc1a8a5ec515bf5cc5142dad18a290d6fd7316d60d4b47d4715128e52c24aa5892aa27d824a5048752ca3a1a29207eadea88b7a9252d6d38459430a5d492ad230a18a9085a50d18a92acaa585bc90b4a57c172b492121d5115f0b595f46c57d6f252628b4a3ea4a3a1525442d2a582d68dad216b46d215242ca3156f2425ed514742dea89734545ec09b1525d5291c2b4a9686a620869752524954b5ec4945d49297221aa0892a9616f3ec4b94764c24a5c9151152ea86ae6b488a8cd15f0c5474929724a45eca5a1a90ab2131326b7846d695ac21c8d8b49415bd9b12e19e21c494c9ad20e118aac8428e918a5d4d19415956f16546c35a64d473061cf694ba97b11f21a72d9322a375cf2625d44c57b11f21ac9b460675a92a4dd1faa0aca21a13a5b82c4cf3155925d731cb36a4c48d80a921c538fac9829d935657305ae072dc2647e8868991fad187e8b20a9264b88fd3749294eb79f61c23145ec70ab208d24aac892b065cc971250375c55cc285252a432ce121c11a5d462ae62d2c1a8ea5a8acb85452522a028cafa2aa89490c1abe68cb9a9a70b0212565c2d25d50d24ab794d065d7530a909690b7a425a52529aafab20358f728edbaf65cc73cb494b0b4ae668ca090d24abd8b994b1732964956960d971511fa0f930aa897b2d23a8d18435691ba4957b0e5b2ea8ae20aca1a6e91526414b21286ad2171545153856f51537)
(k 9 16 0x5345a5512e64fca384392928455ca396f34e2de929f62be0cbabe60d2552ca3860cc9a7ea0a1a13f5942be8aaa252409d57c364c5434183674d184eae69ba2aa6853455d1527455d3f11122aa8ada708768b509d15723657d4d27e8a8504b50baada3b44e8c98afb0aa8a4a092ad2604b515f2ea24ab49934850d09d17351c9fa2a5c8204b9aae24a9b8a685d56949450b3a2de65ca39d205459b55cb99932de929f614128ebd89f9475b44a57503ba962d26153727eafa1a66ab215f3ec2f6b29da27e64cb4aca16957d85504ba8b2860ac294a1a26e8a857d3f07726ea5864cc19f63155149409ba964fd0d4a4a88314baa6e8ab022a24fcb994b066d6f545b72be151252cdaae306455475b413729c8fb3626eaf8d196132610d5948a8528d9495910ba91566d6d5bc66cc295f16d2bea094b28ebd8264ed137434374b4a8226e9286290d455735650903e8c5544c19470a4ade1c253494894902ab8cb818547d8932ec9aae51c831290cb90e5359b3065ec975a42aed794d27e21a2ded382e5592925849929a16d5858351d7300d6a898e55cb9860cc72aec0b5e19d13a3154965d5f0a72425a42044eaae2aea68cb8624beb36abaa2185132b7869d572deb985a8d298532eb4b06a39f618547c2da86860a3e0b51b2c182ca5d4c2b62c1b5e4bb4e24a0a8a367d85cc8dad248472c7f43431260db147c8765c18549597086ade2da534be98547d9b55c68c16169ccbb6268d8351d4b47469c6385c4d392925d471291295ecd394b0948b69512e25cb4ecdaae212454454b90ac94d0b8a2aa3af652d7d0ac94b69cab8a5b2e1a777c5a4608e5aeacba8e868cb94d46d7311b14943c1c4709292822e6505653b40dc9a711d7316d30a7da8e0c71dc34243b2ea5a1a2a22a2b48564b496d51d7321e8a8b98cba961b152da71472ae52c485592ea1723ed512645449f8a493f594e10fb4a51d5bd31))
(k 9 14 0xc2af6af8dd26a2ca4d54710d24a4d44d5472bea588a93554417b3dd0d28e4544343f5512922be5cd4d385810b48bd969336deace0b4ade7b86055f6accda361693856f59d51038464cf73ecb49735bcafa9206d16ab7a9616f10e25c252b798f52ca70b494b5ecb9a3e2f6594a882f6538c55a5792d6b3a8e8e85445bade0e12522dd6f12951cb9a3e04e9c24a56f0b5afa5bcb48a6a52a394e2de5a42ca5d4cf1694a57b175534a8ace988314b48fd2a25056f063d752d25ec4a56f296538bda3ea38b594b0cf1474a56f3dc19e04759d5ed694a59b051c90af6cda9a0e166d512beb3ada19e47ce5929033652c9972c594c785eca7302cd9c24a56f2d67b82f6e791b2de2de64d6906e0cf5cc970cdaf629a9aa9653873cc9ae68fa8e2ca14d336bd99351c5945a4c29933427097d5bd370831e123612966cc9ada1c2a894e13764dcf0cd841a52a38e11932e63365cd4d2528f83ec4b97366c25d9333cb709494d51c21233ca3bf65ac2827094719eeb90625c29ca3a6e5cc534948384a6a1aa096b0dd19e20c384948a529d0966d7b59d45)))))))))
(vacT 111)))))
(vacT 61)))))
(vacT 100))
(vacT 151))))))),
(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(vacF 163)
(brp 171
(vacF 171)
(brp 131
(vacF 131)
(brp 115
(up
(br 151
(br 167
(br 99
(k 8 14 0x3b4a517a2a2708cf8a8b169a81da494d12946a831268a3a312868b18a097516ac48813b4a903b5512c65ca6a1752d2545ab01e4ed2a43b4b5169242544b90fa2944b3149305d45c982b18ac8990af172908908218473045cac60c118962cb5b3e1213045c98964cd58c99672c6d9ad2628e10d3b660e22bc5b4e10af3144b8d9acec98ca97d312b1aa24186e96d14b31423ad5aa21da2a2548e12ec24a3b5c12f2b6965544322b6aea093314a8886b66b4b2609aaea5a59f15171d6b05a9262ec2b43149a9620c52a49311c20db31353662eda758c3665a4a8b26b38ee0951423151d0872d432662d692ea5442ead5ac652810a265632a25d51d2e42a256858a62384830ed16a2c662c8730cef)
(br 207
(k 8 15 0x2a42a42f26295e868528bb15e6a83650d0469ab434c6b1229a4345d56d0b69ca7086a8b93bd4105d4b54348e8dd0789162ea478ba906628e114d17277a620af162419e21428690a35420c3a95a08343422cf106c8b5434ad1413543ac372ba98522c8f6ac2fa1e2c4a9a1e22b46cae246824cb93160b916c8f3053558c1632fa9aaf21e204598215e429e29a9155c4314bc81ca528af24c3048b3545cadaa588e8dd10d1bab89492da16d04b8b50852bd0d5d4c51deac82c65c4c521ac486a9de5b54d4840c1625970c518b32a2c65e57d474b9011662c5257d474564be858a9a929826282b49304194d25ca5172058d6d2d4a68a6925304534c52948b3bc5b48e85da9a709aa18d2945f46498a0c5b126286344294a77a9a11e3bd1d3c42845c8f30c6b12654654c2a82534a90568a930c22c3c94a08e24c468358836ccaf3141412b46ab1a06b0ee5d883214e143569)
(br 75
(k 9 15 0x2c608b23de75fc6ac22c585ab52c386ba84789352c1dc5daa2c18474be96d5459369c02147711ed391620d9359c1aa0c51ac930a8ad2484832bc5449a9721253149a9510a8a6a5c9d614b2d2d58b693570c163296dd8b498d332e1ada4d5e704d5636ec4d5c375d7f18b02e5652e2a88584efaa2c1b860a8b722c5ef64d670910b51422b4354789228e8b19351632d42a252d1d484b90a902b4ed18a47ac22c6544f10545615d415a23d634d49297275b4e318908624acb565b56918d315592caba8a8ad21b2bc9752d2a8b56116a5b1605858922c8f58dd73ce1b248431462422cbea3ab082948b09120d3558c16d60cb1916a58c696116d64c0d5294488b95b58305388f2fa458bb106b1aa2d3821521161186548b1870d8b5a4c505c9754746a82bc62cc8a3a6a8b9214306615652c6b0aa2b3b661652940d529432a6a8834745cad20a53545caa2d594b0b4b5658c1ab366b496314b2d258cd52948b5fc0a51632a28e91678858ca53545cb4e778bc8d91d633221a1525b462886ab2e1aea908315592ca5f41ca468f19162ea304c362c594929593120854343551507890a354c6a3a0c93152562dab090a1a1cb294be862972928788d597d0c5305b90beb666258d475935a4474429353466347897d0ba8d52fa4585c97d30d8b0b8a6a3b420d1d04990a1b29a97214a2e4d56ac5a44949a9e211620c5d9aa1253c4eb02eca5354634f147410ab297d07d8c5594bca6a68cb964d5105a9162f2c483148f05b18a1dc93047896619720bc88d18a529162e4d552d97)
(k 9 16 0x5fcb58b08b6ad6a8b861ab0ef152498c309a9822a2384910a897238463152478534ef165312d9916c58b4847ac652d7f2d6eb84c84181e2779161b24985b5211e241b4e1822a411630d8d0569823c4eb4d47091eb183c46a86b17e4589316d1c20be9823956d2c2bf869d3558c8f52c0bb20c548588a922c3547299970c2e47091ec983567791624d7f0ef10d1727088a8be995434a965d6904197e052a3a7882f4a13548b0b924c0b92fa489d62d25b45697d39426230c9a9420590d2388d791a5283949aafa23a525612b4c10ad1722624595247aa2f3848460c60dbf03c921284544d171c5f22c498c18534868c55a4a8b2652c6b1061a3316438869931aa62c931d718b3062b2324c51c24d5c31c73aed5886b263588311c0c526a4748682cab1a1a428ae21a12559ca71122a2102538a11e44d4868d52545f22c5d89088e9491a512162c70cb08ebb16d581c50d1aac998ab48b497d0e52cec18b287dcbd62dab068ad26346356d64d5109ab16a58d61690baa42ebb5641b6601acd55b4b2818a359aa2e43150d5a4b18b18544d511d29a6244957d3145043152529a86ad2e396764c54429d6329614e2a252cba972e1824475979544a5bbec186ac5cad252c36a0d6f39cb5a41a229c8b58ca58ae0a1075d692428694e4585856901421b9aa37e6cd0d5a45c98a071565351adc35fc2c6df89a95115a0c4ad25449ab7ed582b5bf52c3125356920df705caa222c15126a624a69e63048b29c1c2b49511652b2d298929a3856926a15aa8b560d526a568bd52c6b0385bb5a43c8b926a08694d5a5891c24d42f4634909aa3c5516ac8375d8b18caf))))
(br 177
(br 160
(k 8 15 0x15a2e45a8dd4e42d2869ca08515a23d3d08f3b427a1ca869323b44347295a61823d751692ea9e90d2e415a30c5c9da3741e263595052a9a31a619ca86b1210d5a4b28166b398e2e4ed1bad399f5d418921447a1a72ada548b38594ed1ca758395a70dd1da638264e53c4c30d7aca32a3553d2e5510e50638b504798eba9da5c85a85d4b916a15a1392a2d391e639da35e3c4e530cef05998e58486820cc721a1932faba9512e5ab02cd8b6bd0f14e3166ac2a45d49c9721392a4788e516a2c83c47298622dab6bc1d6568e517a0ed624b09392ea5c82e4eb1642f27588b6ac53b4e478c58a71d64341b26382f4a73c53116d05d4f1272418b32f48697242816d2d5750beb262facca72316a89726aa6a05b5391b26a84785988f69ce55343640f2c88af3953d0b90a898d16a568e523c5e42956b0831762da2c48b69cd54d46542da428b311e332588598ad634e5434e1)
(br 168
(k 9 15 0x17b17d2f62b8c70c19da30cb5b8e1165f46c4ed2d60c122c568b9186068868af28e8639dad582e4729322b46ab22499de16630c4597ec58314d106a9a56445f430c75b3ab0818e2e4c560c3946aafab69da0b93144b88b1ca4784716611e5f85c94eca8728d523a0c718a3551d1cd4f48ab7e11523a778a717eca9a20e6b2a3549a9723025b464875b061ca2e46aafadc8a69956a45f4475a51ca4d4cab1276831da510a35417a4585c9da9a8c688534a6543bdab08b29d1d08f1aa8aaf2c5b4e0569c2598709aa0609422a4933c40be2f6364671d6498304428ce4187f2e430c20c709aa1bf2f2419e22fa16110acaa7a4d4b969c106bc81d6df9067685e48310e6881322b4dd1dcc331c26213115ab590622c619820ed1724988b2a426a30cc10a522ceb0b905c9d6618759da22c7f1790c116c3b56b0ed23a2f4c331c8f6bc3945349e82b25346eb1660caf0608ad20c5343051d23cc76fcd106a8548a511a42a7a0bd585150645891724c8d515a3651d08e9723c4a713d031c9523c56a3a61b2a17a2b43c423c3c49910a2c831c428d531ad3b2229d1d5e46145c9bf2da37e8e85c8294a910a9e823cc347595078b2a0a531da562431c788d398930c648624c74c54d3b567)
(k 9 15 0x3b5950599723bc34e62d952d670a7a31605d932868284599166a9c205c9debca3a1ba17d655150bd2d69aa7216a3646085edb51ca694e119d3bc33ec597f17f3bc644bf90d2c21861ca4188b34ac59c237e2fe67ca15ed6b0c31723549c8584c098b2d4c682d48f1aa265150d513229cd938416a31c8f1727781b2c599d215356553d5642cac5811ed3a72b688e8628d3b125843124798b4d4b2986d88de85e9b71c2b082b2459c26a8be86a8be972bf82e4c3116cfa6abc8628b69654842feba8d3ada9c82e56d4c41723c5894d4ed52c384908c506ea1a31d8906288d484728395a76248f0a71ca6084d48e90a08a9c24ca1a23c312869390ad14a0e569d89242478868c50255ab31ad3b1234e18abd8ef4849930d950c496933ac18788c16d45f45785a4e1434e52ca1c26a84185a4e10578c7116b98ef564d504294e20cc52bc638d909308522ca94342a4538ef0a7314f108518b624cf87798e47b7e0991ba2157b08d14a1616249910a548ac9890d511edc8909691693128aac210663823ceb214c50458c730cef059969354478b498e70b2a688548c505298a18a6357d2c24786288331c4d41de639611e25485d4c71e29c9860528b34843bd3931c868624c53c5313b54d)))
(br 165
(br 197
(k 9 13 0x778d5af21deb88478a69deb485ecc69792eaac9712c2bf85388e877a4a1d63128eac23aa9a9bf6acbd8d58d5a9abcab218368cdf85d49fb06e1adabf86ad7114d5e44948ead22421cf725831ca09335430c8f4556d67df708f1d64741892a45446951d5248f0e1354604ba83557d2e21da4946ab72a8972b68c697503f97e22a2d4a092523ceb0a8a2a70825c6b11e29c598c49160fe21c4b8a71162ccc3475610475515ec6045a88a8a88e5634ba986d1831abd96d4d5411a5356604a88a89855d525565a7070a9a49405f5452517e8e81260fe3597e5c8eb1deb283444c95e30c598c48baa6a31abd8b35fc23a5c8be11d2e44597e0b930c0c5534f122cef5642a42bc3f89717e6288a9c20c314d5e5150ef49559054493116358bf1660fe17e4988b16661a3ab0b6e24a384494598a7474182395892420c13b45a4a8a3a19926a60a4a5c83848b11e25cd55b41cab681aadca2abc80e4aea5aada2ea5ea6a375411750a717d2da49972355255642a22da2f275a6a08f3ad250b492124c59a3a5c8d559597)
(k 8 13 0x6dc438af6cc47422c2f8af5b59f0af12e34e6fc8f09737e319971652c20c7474c51a75443045a823da731cb083b85f151494b95b4933ac5845841ca338b096d1fc8f30c1e22da2da98afa5347f0359d770caf7bc24a8e83148e91630c72825cc127e2bcb90af2f26aada02bcd54549aaf22f22da5e4d54955967c182628928c51a324a72ada1754e4182b6a4a5c8f105d4494b911eb698ab09d6bf8b08e526a38433e478a704b9ca30466423da731cb0862972618345970c369c18a34e47926638192d398ab08304ed2e4eb5b408f3956d29a05796a498789612fa61869cc311531c5cb82d1823cc3382a088a9355e5590ba9822c25949918a16d2c2d399718a478498ba951294b28b52ea4799d18a61b461662c25959d0594eb186478a7304594af05f08f08f30da70c365d5134424c598b096530ced4757b))
(br 159
(k 8 13 0x1661515ac874f467ce38a707db6621a3cc608d55b57f0b498d434798c11aa3861a535486b1a5a4c513d19d2cca6b16634bc9aa2e55159caf05689943410a7d8992bc0b5099454b6902b08ac9612d23650d1aa5985b5150ac96a62c534af354564604c5a9a10ab48254b314e6ca1a459c205a4b697524d8b15e092ad2438af59d51059a9215922c49afe05a94a2fc8b16620d8b05a966579aa1692a4aca1a1de5641bf62cbc821c57a4a5e5675a5513c51d0c585ab2a9e96524a27a2da92afe0528a959c24ab3942a88a6810a2958b53525314f10b3aa202bd8333662d67545250b3ac25453d2e4eb)
(br 179
(k 9 15 0x13d3858b2ea0e11f638692ad210d385410e50c115e0d52bc729c29e82bccc9c28a82e45acd52bc394c55b53956406551d2b2868d52bd2107f0e12f60e11a242ada86822c68ada5ecd502bcc55648e86aada60825dc31aa6dc62c31ceb18660860cc48e16dc3c4eb1aa3858b0c51c25b58370c18a788428ad32a868689aabd95ede821a928c35641fceb0579aa30ce1395690708c331c6a8dfab218e3c5314e46545e51d26232a1865e5313142f4768c30c995e62c61a1a3556d5d54d18307691524a75b160eb1864b91e07687f6fc24464a4a8e8e11c33261fcd990e11d6dc6e8cd90e6ccbd81c2428ad34418a2f58b494832bc08e91edfaf664c5d8928504ad64c62c34476af6df906758c49951315ac2cc3fb160e11822f48f0ba8c1474775ecc331c3165985992608511a5ec90b164185e88d2045049704f4a690a3758b18d29a375931ac31a2f2ac95e15a035916578c75342bc638d92cd8b3840a53058b04848b132bc8c1a4a57a3a6a817a354af4f40ed2853d06398d294c08294c5655253ac16b2f476a7a0a13b54d4c415e26461af22f27686c9713129286188715e538528528c35ec6c8c73451d3c421c548af10a2cc6a8594bc8c93ac594154c74c4ed05689914a2f464d7919275864cc527a0c724416962caf214bd565250ed24a24c32a908c925c3f83ec3ec92b162647f17c484e185e5210c58c1494bcad2db83f98e4386096117b3166398636a12132631d952f22d292b061f636ebcb361216547d8ca9755e57b2bd1d2e551)
(k 9 15 0x33e09aaf29c92131c316314ba972a89610478c70ad0d508b3953d0d518e8ab165b55109ca6a0e55a45846aaa29ea9270827a3498662c0c32e5cf65c3b49a8618ed31c4d4f16dc1813b4ba93531c78a929884e4b498662c33a7896121a21a2e5db05449a92626ae396117cbf95e26a4f41165e93d26a4f46e9251251e22395e418578d2a7a15e929a2a8b162721ba4d45e98e2e47890d30db7086b6e76c27ab49210b313d2e55162c4f44d4629e2434c365c65c5c98d0578850ef30472a7ab48868af45490865d3522a0af35478a7a9cb3eac831ca6a621a74d4cbab20539c221a6185e5595d54d45424a3545b486b3e2f62f61e262da510e10a384b367d3d5642da57857b8e0bd9a230c77ab224a30c694bda1a8e862cd504590a869c2cfa9a0d518e709310c1475495a41a75d4578c131c5c86380b52ccd55243554d5b4e114d2ca988e7864da721c6383c45c8c726431cc130c1166a8b917b15caf0c314a2ec578f10770c708b19518a3595e6a8b92cc31c7890e0c73454d67d594e573))))))
(br 135
(br 191
(k 8 15 0x15d2c62f21869896339458c1c230d5d2c69893b1790a7364c49693ad0d15917205aab29e9e2276948b693b0ba9da4d4b916d2769495a9c8061a96b69594d46882f2a6a62628d60c55349a876a7a5382da9c97526a769721d602e46191a5aa7a18a7684c4c51da30d4d26a3589a857a9a53a526083b48aa920ad5b4758af4f41522c64fc858d32d53d18a5c8b18a480af52cad38459aba0e12c6568618af2cd4d3943453d00a95349530d631d676a52888172182be94d1ad4b0b6a522d28689a9862945746085a8c126aa5834cb30d359d392e55914b1672962ce52c7f1ac2c25753f02bc6b5b54b314eb49424c0d3284468992ccb189716324c08d3745089522c6989329a4fcbd935296e189a94b62c4d48b12659875cb5b3e62c6b2bd590699722bc4b84a8b118a1ac17c3146b2bc166ac8a698a2729a94a45a760d60992bcbb12614d272b383b9622722722c457942345590af52c8b384d5)
(k 9 14 0x564a71590b91d65385348894e3558f0ac8364831669ea22cbac60a8a4a438a08ba87f4f563060863a4aa88888c158ca895d4949c94129ab69860ad18e09558cd5534355393840ae9ca186868c72b460a9a1ca88a621822a22a2528b518a9284282554d28292a1a222097545252e45046289c9c233670d51584eb59c60c29c71d3f04aa22cbac624a0af564272354af12670a7e24a0d5284d312a0ad18eae9c224a2da869d6a68139494b91aaac8a69393845b4709d6a0ace32e0868e515aa094d1acaf12e758758e115e41ace1fb26030cb36bda72b652c16d34ea59732b69c852c3b4598d54f48aac664d1124acb8166b1b8e9f8ce062d315d490aa20d558cb693150458c26258cad4346aa9a16350418245a760b9504305315d431a5d59f0d558ca48c32c40bb1726aa76525211351c230c494b91353c48685a8830832c45d8cf9632e427d0d1623745085450d2dac198b12a45a766aab2cb86a93b1c21c24ec45486ab25383859f2c63066dc2f26a90d67d3b1dd3f031cad182a88608ad53431c788c584191a1ac699aa0f15349c9860b6a729290d2e55908aac20255a533eaea826a86390d0359aa2b56d53414a3543551556431c17d2bc793556d4e4e105d4af2a23145450d1e2a6867c1e4439ba638b94e53159d6b))
(br 159
(br 121
(k 8 15 0xd3069a1a438c5022c455670574d5252204bf9163c98a5995e1822d4234629160c516ab69e216922c5aa1a15143418a5a8d91a6929722bd4f05495159c574a8af213e2bcc50ae96725c5988769c5cc699670832bc2ce2ced2aba5a4c5183544790c12545fa9e6a8578871690bf544a9062aba564b54345342bc214564a50b32d4875b40af5fca79426980c4a4a5c90e53d69544f147431a645c733e1155642d2c88bf0b9564575fc2d2e38a695d22acf88688695d1e42d5490d54555902e4b51ac4197eb585982d4b30b32bc70ccd89c9891615fdb322cc52da062916489a6b3a760869422b428410a2d457a4a5c9612521292d50d23454ada05097a7889297215286aa20911ac59c8302c54d3c40b12eaa6afe94858959159052acea88f2869162bc2525b4b895969c93314eb)
(br 181
(k 9 16 0x27210b244b485449513916a544534aead23c9666a827a5456916a6a9e229a2ce928464b390b2a2b39252a2364b49065d85a54d1ba077ada5a9621de4a91627c2fc933542a2c68a916a2d2544c68b542d0d1251253c467c859aa57a9e0c898b2f259c914940b498d3046c9de458458b52cc12a6c9990c6982364b4b16418af0bb0b117e15d2c4ef22c62c83244d5035539182ae833e5298215e2c4d55343062bacf9622ccb3a4a7882a2c68b53550d4ec16315e2bac596a9e82d4548af4f49ca2a05a99f5b5151690af67c6ca9a1662ec628af5742d45d8564a09612d46c9662ba57ace1662bc2bd5d2541dc16aae824450b1a2d51522c5796204c9b2598b198b2d4167364b316a458bb0585672d4af4f4d50644e55e4b484a9b2093166728d918b29e5655127a8882ccd318d2d22b4bb0ac93d2ccd93550d38410627c588af1632fd3903b9a63bd411411632c29c9da0b096a0d32d4c10d33558b0695612d408715ee1857b3e5aab2b3a7a16a364a884f4b51b26aa1a1835740b52ec8d18a12a2f4b38b134d4f494b9)
(br 191
(k 9 14 0x3ac9d83ad674f48a85d4c51ca17a2ba5a4c508d574ba98a2ba8cb522d21da5e4aeaea509d623a10b1ac5291d5a4284528458b395d24cc53acf10e51792c65743956904cb125a45a4ba95275875859c95384d9434ad5344ec0b52caaeace2c252ced2e407598aa6ada1d6ae831275ada4eced0e51da4c9e2058916284564993ac708c9967276384e50758e1574caa7a08b3ac9d9da94a7202d53d454e11d632a5741d4b3ac21de768c517502d58b24c69aba4f4b2a3a5c8264d918a1a63855d0eb14f5a42b2578e10d15a42b2509673ace504a8ad14e708eb3654d0709b22b2574b54f50d15d05a4c527a4345a95eac8574e521a16a9e9c2189434728ed3ad29444052ae2395693c42f22cc6297e2e43c4608b91b22d4694c69bb33648aceb08314af0c59a65b412a608b5314b915d1da5341693154d2c4f105a4af1726282bcb134d0d53c0c51a64aaba0315835746cb12a58312b6a963162ccae9672f24a9e217e86a3a31260c70c3c460b169e82e4868ce5f8142578d61425f89c8e52b47f01e2142948b962c6b24c129584ae894a9ad283c485624950632fcc5056ac2306ae94d0ad0b395a5c94d2525fa3275a4a0ef18a458d306731a5a4c516229a8c8a69493bc8b0598ae5d9793154d1ba52c3049509518a2165a8912c48b0d916a49a9e528c585d92e14f2765d84b84c966698ee16a3644646724cb90c592616631417e3bca116a4883bcb5166314a522c52c9e862ab20b31dc499722b2489a68e82d44b0b51a6b18574b193b2cc77019c7916a509932ce498454b3036966244bb04a8792ccd91632760da5256d0a511d1634f4790a12c4572d48b38415923aae9255a40da2d44988b14c792bcd5)
(br 51
(k 8 11 0x53492a9e13b3544943b8ef1667881d66c96953492a1ac185f8771deb18565b729e17e71ca793b58429e788ef15a15e5093b20c5f8b33554d1751de5b4e3a4ac5822cef0b92765f8644b0b8ea782fcacb6e2c6565c729ec582ba778bf4ec5e4b68acb8e63d4f1c2e1b2605458b3ac5997e10e17622c434bf3ad830eb1714f43655905d9723acbf02fcd9354788b93bd630304a51c26a82e4bf0d51e2458a5926488535631412a2ba9610b91165f8528b90b938559364161544ed14d43460c2dac194209524d8b494eb53da7)
(k 9 13 0x3168e89cab243814a2c48b1266a8b90936ec5e4b091642d8b444568eb21cdd94e27a1c22e55913d22a5357102e4c11aa9eadae3ac61a658414d22d630eb29a60cb082d51d1d6b1aea4a8634a50a094a5a8b91d658816a86886972888d50b51822e414a384d522d835654f04592a2d4354d910d27a1da4349eac65b4364498b553cb906092e1112d46c8929e216a6a9161aa2e4b347424c9488a862a5206c92656a1a27a5ca220c54a45ca720d32cc095644d916a459aa708a68f114d2c25459505e4c13c4868b9564444608634b0887544610ac9512c22a243b1231269454a9a4ab160955341ca2d4e144458462a72b19d6b38ae9630d51794348b0a71a710ea78b91e2304574b296a354c692a8eaea0b295d4ec57b0615e20c38457916b1815e6a8f1172368b52caa796210d4ec5789316112921a585111de71c8b1062bcd505c9de2e2585c769c10d1b253a223558b58c12a5d49567c5c8af08b1265a8d935411d2e48696a0b93bcd94454f5643147890d1aa0f11b4354d916a0b54346a95ea78578b69da15115156511434365252e4494316499726342d46c8a924a2b4314548ad15e49a1a1b26345a8af3551d0a90e54a46c9892b26e50d31a16a9488a8b5585111291729c82d46c9162bcd5385670b6922132354e1057a820d620d4d67c232a79b204f9aa5c8a70b930429a4e4830dd1dd9f0b395e0cf95eb394f4442e4c11ad591832c634e2454f06a8f122c41ace10d252928c105798214f5642bd67244d563411620cd51832c65853b15d24a5c8e1364950fd93)))))
(br 179
(br 121
(k 9 17 0xd905a9aa1512cc5a9e28e8598d302455d62c8b4ec5442945445648b31418aa5822cc5544a73c4eb0a88d33164ecb90435214c46351d27643b6e11d3c45b54b29e929794748693d6cccbad20789293146aa9a9c811e488eb3148caba11e23a23a549595ec4e4564aea7653cc515d46453c53c2a4a0a3aa582447598a4655d22d9908b03ad4d22c5a98a10d0c53c494a9a54aea11a1aa4187591d27a23a6a89da524583aca78b93145492660816a2f8ae94b24a16a9e91e5c9a6cf86993123a1512d2a09311511822d454a3ac584c43051d1ac871392d25742a59915d2f66082588b34d3b1191522821622d454916cc814e5054d29654aea023525294b90a5972434ad08312521a3c46b2f5513ac971511520a594aa789295d3acc5054a3a4341e4c52e42a429e29e7598aba86249894a18a5caa24782b4eb1151720c12b45e8b94751914d172544a782ba344b1534eb314830a0a3a4f42ba2a51d5d44742e45742f625bbe282624c89252ba315bf4758b10ea89660a8a822721421dc47a9e92817a2d59f5653d2e4d331c1692ba5447935448434c8c92a2421a64649562c930b48912326a89509521a6e9160409aa2f453ca095a8c82b2929620bd9cf574b4a9a4a98a2f653c24a1baae9752f6a69414642ba5ed3b0cf9b75a4bd86a9291cf2f6588795754d3141aa5c8bd141374628bd9d64c4a7aa2c5906062b86b492116a0913143143eab253c630f11214345c94f0a694f314b6890aa25ed8b24c4545447917b484830c502398ac585e88d14f314833ac2d48a93d09d94d29662a5205eada9e875a4a16a8e9e2169534a78a68a95b45349d98a14d314908bd5450d22ca70544793146e8484d51ba06ab16b5b9e2f42f4484d52828c822a3c95153433eaea7262ab21213542965348d152544f10a5951314c74740f1102bd8960e798aae91524241887169272574575cf22d3b2ccaf)
(br 71
(br 99
(k 8 15 0x1d658d390eb1c2a698a14d28221d1d0c13ac709420ed244608768c52328e85344e479314eb2b430454460a4a05ea7a4947f18a385392e41c2a891911d2d44449c82944a982c49520ed3045444644a9825283854b2725a98a08e92a6082d460862a9ec4862a62528574c50b524a609d61521392d42d4a958c3c9c2508b588c842aa29286083154b5d4ae8548c12baa8a221c24946283c8a918a76a725c92618a18a8e8628d5054a3a4c575154314568d51750b52c65d51129a8e8f223a4c438449429abd9c3574a094d34ebd925296ef84954d73d1d262c588e9cf0aea22355bf58d512cc2d4272b19212e4139294d117a0793b458c4a9212e47f5442c65a9512727080ad574c12a2a682549113930525464c3021d252d44f49297a29e58cad05ea7a14153c4e559494b90ed05698621d4d0ed18a888768c54e5310a59392d4868d5384d3)
(br 207
(k 9 15 0x13b0b92fa9e8a093d15908e8e15754b0971a69eafe282ba9aa11d1415640d342cc7bc6a7ad22b23ac6646085e49516621cd34ed5d14f1d60bfad25e57d282b6a96928315752d25742ba8e872a521a692a962960708c31726996aae8bea2a9e8ba8b496a16aae86844c95d43429661afa72a828881e3386bfad252cf115209522a315692b45988b2a4116488a53c5630c517a354294f15d42446188a9c26981691fd6d0992f26249498a34cc317b2da1622a58917b17f5b42b4588a96257d3ac08b2ccd50d2b1234c5fd69094b3aae8698852f2a595a7082824a4a7ac65695d4c4e51210b497b29469a761a51ca489214c429408b58c62919294ae9aa8e88c86988d25cc30c50ed098b4a628a59212c6b69192f6be9d660a9a05aafa354729c229a8c89e9250e524a94bf20e530c5f4eb0598a1394e123229a5aca08ed2a5a10a08d55b41da758b92a5750eb14a2c6394c685d4b91fd6d232788948ddafa094986cc9310aeb12b193b56c4545f52552c14b3c4c31d6362575630c6b1e3c5310574b598258d7d16318278a76a685ad4d0664b166c695a131aae91517d4955931539)
(k 9 14 0x163162619ca186276b09a62c610a5859334e758544c315d2d22c2a89d60759caa08394c31d6a6af63661d62d5a713d29a504534a0b76d7ac6888488a50b934ca885e4b59a7574a89863ac3ac3ad4d64d2509297227678830d290ac98a78b720e5264ba8ac94d3144ec759e25889d95958539054b122ba455610b19ca9482b29e89d9dab08768e12760c52d4282b1959394c34a40b130c9d98a2e4f14e41894f55d2d4a89392b45444e4ad16a7682c694a9a186a8875a827283b4394c3534a598a0a89da549392ba1634f4a09392d4b94443945a9590a596a8e81a6c5aba9d852d7502b4b924478aa2394eb495cf064d251cf4ecb197216a18a1b4464858a95a45a842c8c9aa4e5212948b060a3a4c415129aedb4e6cc2825c8ae9414c5cf58c62cd997b4ec2d22e5112c2534c9a9e4181b4a11620ed4e5211111632ba9c852d252c65745753910cb50d99975a49085b59b4e45342d4c69614e57f1110d99655b5392febd85ec6d1392d42bab0939485cf0ec2725a95102e54b49429a52d6d1634c4ac8a69632853931439490a322598618a39454872afa5443143b5515841623625757d3142d4358793b42fa68a2a0c52f6589ca9c85482d5632ba1cf2e4b0aa2768a88a90c496252d7d39511062a9603fb8662da71512ea52dcf3263588c94b0c5b9e64d51255253ac97)))
(br 181
(k 9 18 0x2bc638332ac9aa1aa9daf635246433e2c4d50f130c314608d51e257ab21b21a6384628c131c78a6231208734a6986098617b234354d32bd590b50439a642cc14c40b3264b506396a6980bdab2584b32bcb51b26a9c29e8698e50cfa169896d06996d4c4ad1c21591cf0af67d8b384d55042b4bd81c2359aa30462cbd86ab7e6bdc32bc1864681b22d48b354e10b91e20b3384628e197b18d33231a5ed593846b1066a95e069b16928fee785ec699820b96240b9325892b269a4a18a34c16645859b3216a2444188b2bce13559f4ed5d030d4d15d4f4c7062b4a2ba67d7b0af1a615e20c69af69d82bd191b2a79aa908638638f1172305cf02158b494608d513d1badb9933862f4c71e231a0d6e19932f66a85ecd518b4f417ac58c598d18d484bd9aa1ca314f1535cf02f637b86484d514d31c2f66a9e21aa13d29adb859b866398d242c5b7e5785ecc706997b31c78a9a22218e60b9e61ab209514a314364ac96d4344553d444364568254b331c17b574a6a824f4af354e10e19aa2da5d492843b8663a9e1b218621cc70628bd31c7898298aa206095e15a3042b460b3e2f57531c7880b32653d31c0853746298e0a695d67c504aeaf6634af3556d3841fc3326a8b967c1e23142e4788fe2a234cc72642d45c9826182e5611e2060dcf1ac574b293d2febd99f2cc2cc4186b0da2454d0b294d2ba628d3484d51512f664c60cc9b9e2f6df81022f4833143743544cb6a70b3e6395eac85f53d0628ad17a1266e95e1da2ea544dd30c2d4be8574b52ea6e8ed0c115e62b3e6382d46398278a6215e0af494b907090667c698c536e0c18f2598bd8c69c21a522cc51ac4195e6a8bd86d4b69aa2fa634c5534928698d795e1fc3159f574f14ed39)
(br 191
(k 9 14 0x14c379261624a46082cca50e11624ec533548b0950c517a4c83c4991721752a42d24e46b394ad30c16d5349d95a172929760bd9ca618619c21a758c1dab195d2d272a1a0c34a4788b90769632e458c72a5256a722c62c65d4534e530c16a2c5790e118a4c91688815d47499276458574c31d672a4a158b19250b18e525256a9a0f1172cfa7216229a4ec3ac70a724c91614d2c64e4991391631ca4e54d0b1574ad30c531fc16d6cd893062d24f44a48a8ae86b2cc2ba6aa429cab22fa63d4b0c51ca52cc98728ad24a162ae8ae96945490a1a06b2cc60c8b3554d05a53b3146994b10d14d27a4941ac599ca9488682d2a6a1a18a0da2d4e14a48b2151111d16a454e11a69e94d15d2969285a9150368d6728dd4e4990950e106d2543c8851220793145a5596ccc99c252c8b1ac1423583c8950795742646b2cc2c667d4d05a9c29e8c1a76458a66a8ae1294445b525052cae96a35821456ada928c14f43043155d15d4c4b6921075aba14244456ad24850d16d18278a9a092b125b5c92c20bc869a4ae489291d1210c11aa58ada629615a4474564394e1232e48608ad1aa6288cac2aea9a29b86169252ae9150df9a15b5251111aa0b95b5251632d24955908d1592ca6982d4d53855d4f42d26a9254ec15d2d25d4c131432a688bdaba728182acad25752516909295d132359ca1320ae969624eb2b5152428680d662aba31a14a2c5692ba929e22f665434cbd8368913855d04556956448a4a6aa9ac595e139564a68214609160760c52645730ca709e94d2967584c94b1721252e4c130c771692c6058cb130c5799f276ad83555d24aaca722d24841fcc305a490b4a62888ada8689287f3c44ec8e9aa1595a4b19952ba4841327898669a9a17224a654aeb1232a2d2ac95d5b53d14c97)
(br 41
(k 9 14 0x11d694474beaea33e31d5d11d163151305610ca97522a695630e15746fcb19b75451106656d5740954758b0c70fe70cc30624acb16e79d6a8a4a9e81992d472b3e888ba8698a91b2162354e544563031675b9e6dd250d91d60ed1aab19c331d11545410bc94f31c6a8638d548431476b3e3acc69ca3648a8639290956950d3646242623fa52729152b4394628858d331c949820858d92947092a6aac610b25c42dbf1bf70c60cc6831d63384182c59c32e661b9e1d634c7085886c95a1863ac7098e1c2948709aa4a83846995a98b3eae830d1103f92a4c4990e12c647410e3647f1d69895a0529d6609e209558cd5061b6e3ac1863f8d358c1bc3ac8373cc75454d16310e18e0e567d5b0e558c2f472ab2618304f116331ceb18d2ba67c17d6d4ba8c55748a94d58cc08c233e27a3b5630c118a0ed5d4628e558cc0831525564c3058cd55748a9c208d2baac8635592a2cd8314ed1ca455633ad991510b53042d4628568c53b4c715d1da314b94c5390eb2c60579aaae82e4eb16231c4399f495590c7031d5d0d518eb498a31a31d5177c494ae869b36cf831d9f12e18a43424a354d310d2c2c7ad231caf53c05888d2bcc53049282841c4ad5442b5190af12a1326098a09515e629266384456d0b162415288862dbd2b551434eb062a222ba4849906caa2568628a88254c14641823c96924262906638294c13c412a5281ad8d0f21b46395e6aa3a1ca14a1a64c98e0a895e4284a8a531c2a424c8516256a1a18e1620833146d18e579aa70a9a02bc830b49ca2c63acc5aa286929534ad05298e2e431d1d03c952152a8a1a1d62c4e544434c8580d3214c721c10a5e8214c7474106638af53c955445653949418ea884296115e22cd306392622c2a2ca98f08b60caf384d550593)
(k 7 12 0x1e231ceb1c222a1ca15e384d557434a5c8d52c231d25564116ef8f7b1631ca78b194f14f2945784a89092e2bc830d90a50f22f969106579aa3c48b4743145682bc529162b50d04a8a509522caf1766a8c7384494304c509901e48d2b42bc995843141e4ad2150d18e75a9a1392141ba2f5512ba4c8579aa0ed1ca8883ac852c231cad05d9722b4d51e41513adcf33e5f88e8d515149423a53c57aa2384830af23a3848b25541))))))
(br 99
(br 121
(k 7 9 0x23c23c9516252c474c11624a8b519f574b48962d45a4a8a1a5c90e2bc629512ba21d59169047574950c98ee6985c9deae96967c4948e88e8d518acb88ab060c560cc58548c565c8f52c9304d44384aa3acbaea34e2d2cbab20fa1de6645e4adaeaae82bc609625d56967c83)
(br 181
(k 7 10 0x1de34ca881de8ab3e608b69510c134c77b4e24a061a6a4c4c11f5970933124d4a8982d2935106545a70c10a49823547d65d75254284528af1251821a614a77a9ab486985b5251aa30593545590a90608a121c479862bc182a68418c34d563070a9a65c8aad258815e628bd5342eaa69da14d2945d8d335521)
(k 9 16 0x172092aba439631dc2ba62c44460ac6439861252644285093130421c5759f56460ca89630315832c6cf9511313bd752542ea6aa424985d4ad92167c0c121c758b95d43052158c8300c12a58926acf8a093524a545970a694243aea2ea2d45c814a9a9422e4c15645352105498a2e4ef0d50af3042bd151b50628ef57421d5169c21c75892972cbaea16965c30477857ad2172a8b7e10e3845c95169d590c14848309709294243892972384579a6c9820d9714a24c578d7ac21752c624c77b06a6830c4988362d250ac92110e1528887d5d49288765c568be08524a2b4a5142254770444a69252848692a29a9084449284c890975354a12945c9de4982e49315a2bc439a629a5041353ac5888c972cbaea32e2323bc3e8bc9424341dea6ad2545bf5643052120d930ed1632ea6a92515d1835449096315d0182b1b763ad7516329ac192a1aa9094b24c771753760b1172baac65440b95d4c1484830ad024a5e8ed30d75126484ef1930c15d49090643b4e33860cb1b76534b092514d64c2965d58b30614d30492b26fb8296548ba94b2c65a9d6384544060b06baa9a9094b2c65289a88695d44452d252425cb4e14a1515d4ac8baa96888a883057d2daa5a4acb8928c981693148ca9a60b3eae86293558c64c62cd9b3e19f32626a2e443ac6608d5aa2d386a89a982cbaea34e0a11622e4c164d590099244c55345c9829090614b65ca689a94b1351c2a688e8b51da8889a9194958b14d1c2b198617505c8ad62cb1b4eb080c12549097510ec5993284569635340b696a5c8bd21c04c926a59592d2c59932552534c8f)))
(br 207
(br 106
(k 9 15 0x1763c8d92945786d4d3983045a3242dab15e10b294c19a15ad4d4845c869d7506092122c5d96d5fc1826951d2da2c589058a2ab580f12c56d5ac116d38d32da2bd755040a517258b1214a18220c5c8af2c56b02945c962d582e5892fa60aea9a86c8488d90d9255891750459222ecbf0c117634cb152428442c4195e08b1067782f88317623d0b29521535630524beafeb185fcc4af2ac8294295791722445a91e1a622cbc8af3cd6d52c1355357917f0d31594d4a697d312654d3216bf8d620c20cf32bc16a2f45d8c55644a89095e0d35fc5e4f308b12e479228e8314bca962c61221267784089316269af29a97215e11ea6834caf11e1491a25a8d922c5dafe70aba0c52bc2549092622c16d2948b126778be9892b24859709713e2bcd30c59a665c3f04a8911ac14d78c6b25c3b89f0d198b1a2685d70cba924eca6bc62765f5b322c3ecbb126bf8294488b930465c2950b1724b80f2629222d4314a68a6a165285a9c2458608b524c2425c8e11222d4d323c56418a5f85797d2c5252ea4340bc9a2358830c88d66995e0bc9a220c5da165285d8b13854d5ac12222a5b48e90d182ac8e263cbc869a820c115e628ef0af34d4d3cd69)
(k 9 14 0x5651124a0c13b469ac60e51c234d4d1114748a8a58c7ba634a4658b495690e50c52c51908b4d4c112e2168888c99336642c9aa4a3cd5d0e526a49453429a60a22b185d46b1a68a83149a98212526a47450982368859111a64947992224a5aabad38a58494c15a5971351692ea0c5232608d32eaae8498b697d6043645e44387d3041f4c096aaea6a7981b95d5631195751d444604326be85a97514b3058b5a4342ba8665c135ed98bf8438c569cbe82c5a162cd3575252e4454384858d35740e5624a95a41b2b8979189356b186c90b57462469ad2ba85b4c0b2631242c698b15fc478534b590a1ca5fad25d5251752821b2a68314a692a1523145fdab2fc2d429a429caacad205f8b115e45a16624b6aba888578a908d5a418a5aaba79a1a16d4d4b48588588e50c55d55d05898a39569534a5822c579894d43149a97508d18a4d5b30a11722c4579a6ae815e4a8b54745650d5a4f30b886088f32ebe96d0304a55c423ce5534b10bf8b90af3cc30c5c91e58aba0c55b413223d8957415e7988f5a54b494f1))
(br 75
(br 71
(k 8 12 0x5c90a585d708565d690c32d43125451132e172929d608b0b095a4445c8c675b060758c642d5d1151aa65d69031472a9a75b0629a2b42da5a98615a758b95d4b108a86aabac5888b2e1d631aa88758b936634d5d69c1a6ae86991932e6cd69018abcb6634d5d14d5a5c35fc354ae96964d5905a45ab6662462a3a048a3a698b53542a417d30c5291662a2205c9d63182d4b49160c675b2e18f17d5fd6907131e489a692a960c3172b0853431485916528b905954b2e4d335521)
(k 9 16 0x6a8a124a1d6159364d3216262c1aba06c8eb5d4950889b23ad5954410d1aa54575242c798370c484355610a510e30c75a9a16218622cb08459b23ad75445630d9041a4a24a44457254908a88eb0458b91066c92a1aa90b4e0cc90d5a57524230658cb4bce1e22e4564d302e55d60cb19213142b26a9f6e386a92114d163354a517209a96a5c85446b242758c62ea0bd10258d752e49088734da70e59593064a88711158c5d4acad24859714d93062d1d1da5c8ae822a4d4c7b16358fb244908b484356905c92a6cbae48452c1065094a1b25c92165d753542d22d2eb95a1831d56ad595a46357524258d8b38e2d2c79aaa68306122d5b16ae815a698d60b934c7790b6ac5d58f17565d69035b16a5a4a306434ba81f64355d2d2485c371cc585286c97260c2e486a222d29292165d930eb0b930423a5c90d4442965c857495296c585d5512ba86a4a1b2296489210a597563458cd914d484a50ba95d2c66c9212e4d569c670ae9691161d921018cb9116a584592a484a712509288b2555d12158ca58ee1aa4347585887592aae8758b1242b1850a96135296484484d52840d9575352e5c307dd692ba8c85ca6a24a2962bcd510d2b4091574b4921354316a5a4a5c9a63581826a94a0d524406b62c48579354b934c499de0b9574b48868d5254909f63386a83e8b90d92d23ac92b4a464cb830cd916a9aaea1d618614a30cb51723ad630691de34c618b9574354788b95a4b10698ef3647586c8eb32ee186a8c11723bc1726c9a6ae834cb6b8665cebad2ac822c578b93552114d7f))
(br 87
(k 9 17 0x1a6465d7255955a490820c9110d485613545a45a4f106b2c60a15a4859752c6419aaa681adc31593860589aa2e5595a4ba81aab48d6a5b16928354928e12a2ae9630534eb122ae8354b0a9ab482da628e1575832c4116ae8c68624830509b510634cc51ad6935417d2056904198aae875b864355d3025f45a86a88690ab48d618a244b1494544d9a220a6afaae80d66aa9a434699b35a4b0b8eac8c18a8b1e10d2c2d58c15a45aaeac9818b564915441aa458284629aa2b4d35a429a6aa420534d5564ba9a6c98c19211aa0d515dc7057316ebac6b58366358c68eb25458aba2ea0c66cd595a41ad210ba9595a41ac3548692a1aa58abac985c8d552c18c0b4a324d5bf366ac9751ac26a3590b34a0d506b315595a40d3534ae9aa90834a4d55d0355591e25d54d5a46b7ddab10b0624c692a35493116eb93558c1256249ab5612534c9abaea5b16018a3590a45b260b5434a58b944409558c8b0ac9692ea458d652cd515c0d5244444608d51251aa6285c92235835460a6a1d6a69620d55349a92aae86a96106aa9a58806998a344b68d66a842dbf4354d5656902846b35521296e1afe0a6aba6a8dd172116a5864cc4ad2116ae94b2540c64598309309a9e243431916c98316319e20c622d6152ca708720cf3)
(br 255
(k 9 15 0xddb0665c7d865d752d252c7996b2fe1d993014a6a9ca0b92ea569b21692ea484b194a26a3b4b93048316914b494b598615d2ea0b49226aa965681aca53040ad21a6caea18236448ab24842a434ca88d6a59724982f4474c10a598214a58a4a7882fc58a223cd0d0bf034cbd2451d1c22ba2d27096231a5d49085648d29631a534ef0ef484c1294d522d8b0c9aa21aa1aa86850975495690508b93045a5111e64382f43948e9822ea52d253c42c43cd5107997528454ad24850d0bf2422c40c1244a14742c4e114b1225d4908bb0a117524277852cd11acc1294d522dc30609861c256852ca8982528a59520c152c588a58b12b45b0b10a12fc1caa595d2140b14d41832fcad4655d0b0b26a898275822d8310b0ad1724a8bd1ca8c90b60c29add8a6b263563661e2ebb86bfab2ae8c982f4712161d6c197e0d5172c9ab2a8817922d7f354395111512ba798c595d31e31234d7f4954b244232728728a90c314ad58b911d24a60aea18b64cd990b32e1e239435492982508728f118258ab218908896124ad9baec588e88e8e554470b1e3124957f17f08d17a79b2ea5ad21a62940a947476ac2083116528b9354c14848f)
(k 9 16 0x88961594eb64c22d6b08695a182458bb05c92621a459b23ad6314908b15a488b90bb1266c8585510ad1728c9d6ae8618c3116a69252445c8b09d629a3845cb261c2116488b91d6bf81226a8f15356906aa9ab1829a7793122c5b4eb0459222e42da4648f11675abac19620d93544748a85d88b4d4c10dd8609e65fd8b3561aa535630ef1814d42e5190488eb4d59164c08f232459220e5464eb60d5d0c115208e91e3548b18611e35472906488619b22c21da49488b26122799d6a88354e50b936423c5348e9aa60814a6aa9ac8ad25f830492b7669c384609352da42d7f0d524a0915e4172888d524ac1b4e0e13546c8b91d61aa3c4915fdab0354d96947883548b1c221a759ca1722ec588eb6641226a89a97260b2612569c344b6ad61b221a7586a88f3043cc9297a1793642f4869d65cb26a880d524a434d35ac79b1665c42ccb96d5fc32a2fc589aa4942dae1885b16bfb5608b284588474fb21ae1852860a3a2e48f02f45f8b1244528e1172df9b362d935a55908e8ed172b082fd8b11e1495fca69422c45ac191284ef0c1176b4a9a528575612fe5c9aa9086957d26a56415d3bc8b1a614ab682b25748b245355e45742b5150698ad2ca8e8618e11d68ab16b08a88d39ca2a42fe6a9615a43942e5513ad110b4afa34c30434c912e45a4a10b9024c43b42b49a60b9584b4aa218677815ab496534c2e53523d8b4954b)))))))))))
(vacT 115)))))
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
(vacF 91)
(brp 97
(vacF 97)
(brp 105
(up
(br 94
(br 155
(br 102
(k 8 13 0x8f0ce0d116a47826c611a2339fa282544b2af62a4b495923caf8284c9ad2163276d398f5ecaf8ce928478b2a9a14123c28247b3e2cab4a4a2c62c6d39773260d626c5dd9362c26c58942252252b28b79752d2a091e7e82d53d0acade58d252ee8390e2d215d354b2ab207f62c23c49abe13b23c2b2b28ac9622d246936b7a4a05d5973160d6c38ce1fc9b05dd752845dcc3b16498ba98b23d413cc05092633b761293547e85d54f05088f16d6f495930b7ab214d15f2de9294223d693cc9f)
(k 9 13 0x4a87d14c2544487d19c2d22f25a55d3ccbf11e1e6444574b18930f311eb7a4aac8c98b79e610e51c3f91e9e8ac8ac9e606764c67cac9e6bc8544b797e3220c2ac8ce50864c68ab216f19c6a89f1e69e8fa0ab12627c43a7a4793606312616229abc8a6c984391e12521c27c6a84997e13514cb164d4f18b14716f33e3582b6a0b3e5bc8723c16227d252ee0b4a4ab79472ee88857577035ad2a39aac985bc872ee13d21c5bd5d67c5dc5bd411a210e92ad283ab257823c9f047b7624a83aca0891427e8b7a0e23d411290bdaee9c89c9291412724a44b6ac16a56d396542d467432e509772fac5a82b492a0f16346089c975182b48b50ae9263cc2722348f16508f2dea09e65a85dd3914d272ae8baa9ec685dd3908d2d4a785dd071e6a0823c26d6f6fcafa4ab48d60c111e9c85a96949424a2dea0ad28390eac816a49ad24e4438af96f0d5282cf9631ac132d4856d812c69c8a68a92522c69c91ed7827c27c9b5a4ac8f1264608b5091182b4858d654e4950a0a0e4395e2644b85a89941c6085a8993cc25c3ccbd9632ac5791217b25258cc0a0e302799363585c4ac96a0872d48d1693544f8bd9635048f6753d3d42824c89c8d3a82b189a94153c0545bb264fd59441c41d69504870b0aba09a90e2985057519d6316909a8ce7e8f353cb10a0ac653c2640ce7e89a9e6a78d61322eae68a092a09ab263cd4f1ad790d50fd22a4c9425f82525055d41c5bc499e64442ba6a935364079b16a08d14e5695645946a8d104390758c7d4f4b9))
(br 131
(k 9 15 0x7a8495632b6ac85c4c0aba021d6f2bd592d26a88d16f1aa4486a96f16f4a49b3d41aa2ad6947460563302475691b24e42acb7ab23eb3a2b216ab493957cf50f5172b1857d690b958c4a56d0335255a42c6afabaac9aa2da564b7857cd7afa65cb7ac6b28584a92b206b1265a8a95a51d23c5bc10eb78b596f2355d4c53d0b48a919a47861ccfad25749b0873162ba8e87a8d52ca3165851d58c930fe0c591e2bc499ea3168e861d8b15eaead613d0cd345630689ea9c88e9630cd5fd5d56d4d17730e33e61d5d32e18b2d6364b4ab217e5ac0fe23d9f69c252ba9595dc322614b6a622845658b21d5d5bc2de585691693d44e55956c15e1753947e91d21d6f16f32e2c29e8b7ab247824c479220d64d8f51772bcd50ac93d3d45f4baa627885dc7f12e0b7aba5b4e527a438cb847b1e11d5e4508875dc932e5635040af5857511d2625b53d1a216f4f4baa821421423651d0af17b1ac43ab24f40d6578ac93627a4745a90e66abaa381aa3352557c13a9290e5dc23c047b16c39ea378872ee2bc19a67c4d89b1bd8b3d42daa0a62c391e2fc31a5a447b16578bb88f05e541139302b2b0e14162cbeaee7a8a0811e728bec597d4c4ab6fc6b05fd6315e5dd7d15f10eb0ab60de2623d49a87e8c0a6aae8b49750f53f5415dc7f0c0a7a0ce8de1fc57aee5654105a4b5282bea62a385b4b196a4d4689591590fd0ab15e2d24785098b21db13d5410b49ea564564870bc96923c5948708f15926ccd57d2517907f11e2e24396a1fa5f45dd75505315bd4b)
(br 163
(k 9 16 0x12a3786599327c4ec8f01aa5849519abf8669964f84a8584988e627ccd23dd706a84489132c798fe284ab11e7a81755dc7f5f53104d89f1aa23d7f2545781cc6a88f27c7999aa58354948de0be8fe799563262acaf14123a1e6c38334ac91d1aa2c28a936d98af23c6b15109e92a2c53b0534baad23f4953d427ccd18719319ab78b7a9e0950a6bf8399e65783cccd16f4ec5791eeb8478bf86693ebb86a88f0558fe23cf32bd4b03d4f31fc4987e8354a79561f8b08d51fabf95e3588e13153c24c5fc8f4ec13b2ea479ea4c423c9885fcd52c23cd5917926211ed98b495e11d5e498a9eba92a08926c2825bd694c427c4994209b27c688ed23ccd13b2b24c43348e93127c574932c5d709909e9151fa5c88f16d29e564d526c1a24c57f0a08e6e38d587eb4e64d4f24c6b03591e2ba5b4988354be8953d46f26c0fa6049888f3ccaf52c67047a7a45453d4d18f0ac93d2eab7b260eda3aba847ab2d3a220a113f2de4793169c23c9894f64c5bc29ee196f16f2c247b262824c426c2e48f475a75d45bd4b3f426247575047ac22b653d4d0ab34e2eeb788e9312d5756c44a49885c85caf24c575050ada11e7a85a9754c54b3f45842ea508f523a4c4ab11e0cd2627e9115bd6932c87)
(br 75
(k 8 12 0x2ca4e58b52cf31613f49298f32633a9e0a78ce5893d24c1eaaf82be8ea9a4fcb104a49f4c42fe379eaa5a3e31e27c47465abe21c57c57d7d13e0d5abebf8ce2c265a9ead87e8a5a9e4ecad832632cc5aea4954f21c316a582f262d415d4bfa9e4f58f08f0798d53d54b0929e64a85c93b13623a4ecf32c443abecb82e4cb89358c24aac8ac82995b4ecb115d0534ec564f535465c4ed5b4755f0929223642b65f843aa226217210ead997474a0aea7e8364951791724c4b12b22981ab2c68eaf24c414d5b21ccb53da70f12c213552c1daa5a72be93b0a79752b231b2621c5fc4eca0a224e4254444875d42ba9c8c106332e5f4d5565a705f47f2ac1114fc7f08e894a823faea2f24c4a795643829e258fe5f99601425c8ac9ead3ab69c8a096919769cb0a7e2ba5849c98b01cc910fe33eadaba5fa760b94549881ad8b3d54b3cd77)
(k 9 14 0xfd326a7816134ec59933f54f2be5ac9314f2824e45acaf8d3a9ebe85d54f5842ea988f534e94ab626a444334a7a4a5d40cb3f4b092553da709f9635744949e8b2aeaa894f64c62ca082bac5a8258c505516441353f5515d4172e584759d262e3a7ab5ade27222a475110c596f2f29faba464b4b162ba5a53113114d4f3f415d05ab4aacade9fa220acaba9fa72c984ed5d2722b22fcba8aea764c4a089d8ab3041429d93f04a8a1156c8975504fd5bd6b07a8b58fd53d791752824d4a116d1412967e9754c41e25d54b02e55d0b95653f69ca79611751794fc9a8bc9755045aca58558f13f4baa62b78fe2ba5044c4444baa962d6585415bc9cab665aee1692a29882ca479315bd3d14b2b218b2fab59a757c15964c9911e9fa7229e2caa093f27208f142a88b5a8214f5a4a8a62668475510b8a9e9888e85588f58c12a78a9ea0aea52cfd13d2a2564a085893d4ec564282b195927ab794b4c45642b25453f62c5acc988f5bd1d4442b2af94f2962b252cab16929e52d7d023d3f2b25d4cf94b2d2afa5216b5a4a58474531424e8a78475695acab0a5b3e4ec8f5bd2513d2a24e4ac91d2ee53cd3852cb1a822b29c834ea0af2a78a794b2c69f8fe2b2544b28acac624a444baa96094959284cd1793d541047b3a9e8a08a0af24954f5bccb65c87)))))
(br 118
(br 142
(k 8 13 0x8f2eea0865c872ee5aaea0b117e29d4f055af20ab21cc9504fd0cb1aa6683f45589153c5f9755bc3c8913cd4f292334a71611aa3165e57519a192a0866a92c384ed7929213b5f46a8bc8be8ab21cb167c505751491aa66aee0b0962c88d38588284872d49918114264aeaa3aba19728eba810e4796a9e82c4ba8fd5758b0bf27a0915749728e6a85dcbf0c5a821fa33410e4c8c92d55d5d49eade9f80a73f46590e6493d19a2de4fc10e2b66a92ed397ea885442ee55862ac264a762ca189264bcafa5854705892e2ba15b585495dcf30c3997524a78ba8baafa0b523c62ac2a3996069d7f2c2af96b5245e4c4975056d7f2c2a493d57c970bcaba33e2d6c387992ea4aee061cb1524a8abe3125e4284bcaea2f223d7f57417f5f57913e3144ec8f5854735521)
(br 122
(k 8 12 0xada725a83c881112284f315f2b69c96a0b521e56d39304870234a705a8ae6086d0fe3b88d2acf30234b52745dc469392ac304d55fc5bc1fcb799f31a5584e47710e5a996a582455d0ba91e2fa60426eae91e798af8594c491e9ba725a8b79370a396f23c9b93e1751f451c8f13e6a9829e85248f03255d4dd411962a453827c6aa7a19298949304cd03b93a14e55814b2ad770ab18923d471651495d45255d4dcb50bb89f2ac2caba8b289f57537304f313d29605a8c121d7d51ca79961772fe57d4929605396a6e54916552d8b0b698a948595632be56c2ca5dcb5575374e41e465853c25c53cbb93e62ab624c525472b457c4c853c7717517d5fc47a8e55852d89284c135521)
(br 152
(k 8 13 0xa58990e9524b51891322ee235353042babb94709b2645dd5d2c65accb94721d492c4628a585ad4915d52d7714d2d61e65389753c52c5889b12e2961513cd4f21cab62c5dc0873340cd32c60b3aa5aeeae9474a41220e953c26547304ab0749392c4950a709326c4c8264658e95dc52d4721c21c10ebb8a5a8e6595616551cb191e5a8544e9296334c55f4504ae9511511874f4c1141043956ae94f09d1322ba588c299ac8827c589326253d021c892525c5891895fd4b3f4162a08a093d5742d46296d52d110a793d2824394b28e2ca69d513a56f)
(k 9 15 0x6a8b515215a27a4e4b508711a609d214e2ac6a8538a116528e4796a08d1aaae846ada0933a56531521013ab089f9aa3baee0ce9b82b42caf22426292e10a5585595d29cb10ae96d2ca3544e4b16445dc2ba585772be7997f4845fc928888d51352c492b222ca5b4bf85fd652da79a42bc93d035eaea6e0ae2ac43a8e5b4b51651471654dcb54848f05bd632341fab18afa725884dd650bf8672c4d54847d0f30ce1254dcbf9772fc2d4bf94d15d2fe5345358d355212842c4b28c09515bca78b28b29614e4b785259321d770b897d09d5ec2fa09eb096ac0a42a39d24d8112b089f94127a534a5a5216511ebf93d2526083256f0548c962d612529294e14929a2a55f0798cb1d2a082c65b4b55042d4538a930e9e91eb781e65a8a718723d9d0a75944f977162d5847a8211e32458a4ac58524ba93f5dce95841d2c28cd8b1494a493a04fc9e9493058732eb687e8e918232c57469cb5a9232c2fc65a9617e2a453a7eba8e55dd2921c292a087e97b4a419c64c8714e0b0a424a48d0a13548f4ec0e95852153c35432d410b0b2632d295dd47054aa20b797d32a614f329a508a48c92d458aba2c25244856507e92964c2d4e79872d44f96f62c6283f94229227cb13cd5d5dc2fc4989f0b296f21c4d89313e928b2a42a7832e6a8fd1524d88f02ca5a91e7482c4b2a425442c5413f42825f96511e9290e021d872d48f1621aa4946724d634dccd))))
(br 121
(br 102
(k 9 15 0x2822d25451d2e4162564b29514f44948f3423a4c5ad65d5410cf9a1494ba98b29ea5ade13b29eb7a7e2da035936c58e9504282594504e95844e8475312825ca9e1261412ca4754f5bd3f61c4ec98959159454a492902de5caba9d93f2c25251d0a11d21523a5610b115e3d52908505096a2dab4aea3a4b0972a0aee43829e358a7962498252504b9234498a08d12c49b09b06915d4a422cb116a498fe16a2345042825c91a1592d4569aa4d81529491a2425242b25aaba6aa764782523559d5042b20933545ca42ae83559d2dea08fa11e2b21aa9e81aabf97b675210bb88f674b7a822b96a5782e5410b50b9504c90d116a15233a57a82468458b535e2c25bc94b3a4c4b121d4715d24a2ca57852cb792521c4d85bd2516a5796216a4942d44091e11e2baa395e0b515a479166a856cb529a51c534d114d61c35423c3fa9a16a4953d28eb48a693d28eae85dd5d1a214d5b52552c8d41c5645653d1775240c58c54ed295bc5655f22c15930e6a8b49592c464aba2b215f2deac9aa9e96a0a6a52468439626894f049b163545888d14d049b163156518b3556902d44f91a2ba5a4b15c4c789d821cdfb16a7aca2d213e5aab2b782b45a9aa1595bc3165656919cb1192afa4a17553c564ba9615bc5a4ae96f56c284b48675693f414210e5889f0c92923eb3aaeaee03f47f73d5d0a91720b14945954d5a54f1510c913e2c5755bd8b50537)
(br 142
(k 9 17 0x1410d118a2ad515bc5bc10e63cb92de2ac58ad20c52fc2d662ab2a8a9e1491512eaad93f57c09b5449dade1795bc0c568cbcadeae85c8c50c52ad5153ca769c0b562d590b78b956458a9e2d25442825a89e972b78bc85894f5bd3f21c29224a9eabe2be9f92ecb8c58af15132ec78544b4b1e67d5b13d19f0bf2ea5658b2f2a0ade17e09362c5ec2fc58b3e6aa9a1621f45a48f1729e8bd8b55255f41c1a753c4b93f2e40b79313f54f16f4fcb921c13f2e4fd2d24542d225d3f0fd2d25754d354504a6869c7710e9fb3e12a03c8faa6941355752c4534a48a4ab631602fe6aafad9af209b15e6a94262d4957d2161c29c31458843972ae86a864c5f45a9aaaeab20a1614c697d61c0f250aba5ac56cbf09b15e27c7d0af32e5a9aa2ad2152409d3146a86a824c9916a5fb3eae8ad8a706c93a2fa69cb09720fa2b662c973555d4853b17504396aac9610d517d2c4316b7aea5655d50409b47d5d1492ba3645749716a23e26c4b8bf69cd50aeaf22b28f810e688c52c410ed196b326ac9562b22f2274b117e23e4b9aacc85c8acaf26756f4fd77)
(br 122
(br 144
(k 7 14 0x5dc2758d0c10b52f23449d5f457c6ad7728e0b5172bba6eae84ecb5029d4b5dc24d5f0af51cab28e4eca59872f2564bbafa2b252d8b2e45dc9d98b18b2e41ab30261d8b5f4478c5a765aa6eb293229231651cbbaca0c59775f47eaca56445af22ee5249d93d5ac13630e19c4b89f284c115a28e2fa284992e55d35432c56c1aa5d5692b2a394b2e529)
(k 9 16 0x6c8b55949929a28e948574a394d5942ac5aa8264894812e558ad365410bb9829c9aa0bba8e949410929495749c8ae97d102a096a1fa6085a8a90cf96f5749f8ae0fa2da1f4b5504c921c1391a22d5ad2fa4e85a4d513ea6850475051cb55044f89b942694d92f62d45eccfafabb93205aa82558b932451c2746d0c51726c85bca128eb49aaae8132ae9562d231a26e6c9692acc50b49561772deae96b354c111506aaba6c8ae86d2fab497204daba24cc905dd5d0ae9b9325a8d604b915272ae89d2e41372de51d5d2acc90574d525c2649f14e6086496a4a83055d22a182c6969011e2e94757413e4793a4c85042de9b8faae9925a90eac818b5749c97216a2fa5c902a0863ca70fd2ca5056f4d45a44394705f4fd2e468aee948cf88718d2ba3164a5891a42bc2fabc8beabaacaee30e16ac58af25230253d8b2ee53cbe8b50c52fa2d46b704ab15d1292727e972b285f45596a147122ae972a093207eadaa093517f0b2a4ab4821d4119715c5bd7f125282b4b160bbacaaeb325584d4fd2e40b495629d4103f88712ebbaca7ea5264841dbf356282cb8156b28284ab5057716553ca711504c9fa455892925a57d09caca1873653517d50599067462aeeb28a3ad2948c38284c596d6254122a4a441c324874956f23418b2b45dc509724b841ca39724785757720e07d25c3bb2e30e2babba8e5bcab051c795749c95e6aa9632e1471372deb293219f5bcb5a825a8a39aa16a1652d6574b909bb024ecb523daf07d1472bc09b5943129b94713b5948f264a096a13e60b3a4c53d))
(br 152
(k 6 11 0xc3a9e1932fa5ad4f30ea8829d4f52c13a5394f5342642644f828e43a524aaea29e9a8bb94b15d2c429caf3146c84ec17d21c990c529d7d10eaea96bb9510628628a75f4b153c2da5a44cb0e2ea2d258af253d472e4fd)
(k 9 16 0x9285354714741c2ba1f4b15dcc516b16a17b47c4996f5740be8fa90969574a085f48f3262842ee5fdb334664d5d08f4f4b551c17f575472d667cb78b7aee839aa2be23e1925e49092ebb96f16f41c31618b2f24baeed58c9ade9b8bd92917f2f290a8e16a21cb68bf89b88767d5d4d43645a89d4f416a49868cb51775e57d16b14e2d56d0b54f40a76ac3645aa7ebb84e8bfa4221d47575152e414e928589fa0b112aa38565475e4c59aa14e1622d2aca8e628087126aeb167e80d2354bf3f42de7e84383127ebae63ca761d4b0932b637eb783f4872bec38468d569d5d4d4077355510870c3aca53a6a16226451cd510e1b23e89d565152e54f0ad83e92e1651aa29cb118a7eaee09514223cd518aa3826415c4391a2c54714e4dc2ba5aa6a18b32e13ac59935749eade56d3719f07d48577090959574ca8aea7a2f22d42423e88f5744f51cd50d50a69aa6159f08f05087d5dc62d375742d5954844dc08951c4396a47a7a7e81622c94e65c18b24d4f08f142b7809d2c456b1617e565935bd5d4dd2526c2420992fc5892ebb96f0cf92633ead8565295bd370338bd95e90a8e137574b582b96f14e15d2d26a91e2d27496a9e86a98518a1375753d0b2982050aee51d5d2d66aa427e8162b78af92ed39970acade126af82d45f8b15bc6ac2c45fadeafaba9ba4a2de17e062ab2b797f11a53b4e17e17ebc8ac8b798231456cb797eaea6e9a9220a097967d770c5a829b94717726e51d2115d0b52d674a7a0d954425c2dec482fc43adec9a6eaea6a15d14e948614a10fa9c815f2fe4caca15f574d523c2d6b2829c4baee1269babac5812e29d7715b4dca3aba5b4a148426e21d5d4f4fd2e53b)))))
(br 106
(br 163
(k 9 18 0x2ba1495d4d392950409096a504af6557709315a20e558334ad2422424f4359724d8504cd0a09895753d099484af14114d2baa593d5b452c20eaea420628b95752165494aee7a82d44f91e20e5581327e9212c4668af8ab0931564796a36e4fcc38c3aa2574b09320fa5848f96a5596f0bc95d2c4498ce1625bc5a93e19a15f1565a8994848f75c4845c8cd0de27a11e9096a20e16941c770ce588d64d81e458a420f211e55865abe5a9410ba9624f45e4ba96111e29a1625e55d284a8a424c82648f2be2fe136c98ae11e5589e11e32a534132ae82648f2d57f15c0f12645aafe162839563595e1692c264d2102fe64db52c25f450aba5a52119acaaee8e819cb9037a0e5589f11e296484c997b1216cc34ebd993252094a3ebdb9e2fe5a4c9a7e2fe6756f5742f65a4b9156a0832c770de0ab13c5fcc9a7e5bc8f2d49b1511a32f65fd2117f2de2fe64d790478cb68d5f0bf86693d64d3f2425a4bab2a5a8a68af94d5a40f223d7f4842eabf847883a52bd9321215d43565ed7f196af96aae8bda825781072bd5d265775643347493d17b48456474864d1d2ca90af20ce05315c156b78af1dc4f84f89319d9304e82d457126279362deb08674ac96d352bd98973c8f5753b011690b0ed98564908911ad931873463a4b799605c8911dcc50d1b0e2bd7f04c972132588264b15e4748ce4985795f1565342d2ac870d69534ae8c39cf14d32ae1a4235a654ae8d2a9a07361c179534cab0ee1b6630ed196f75d7f08e8fa3359327c2fe5a4b11960ab0f25a5213142fe15a2ad79484f51bd4f)
(br 131
(k 9 15 0xaea96908162d3ada34eaea822be18763c61d5f3a53d02ee5bd413956d0bba6e5044dc62d415bd5d0b4ad69e852c2d2c589e9412ad6f126df8126aea52bb95eac82bd3d1162be5dc45aba32e296b7a4a032eb4abe4a4b117e0ea5a93623c573342b64b88f09b1bc4982d2ac8a0aba52d6f0c7a822655b126578a598213d564a582ba90a964f4990509b2a09720bdabe5ad3d2822d24f49294152c574a08c5abe27ab592627a504a484b85049292e2ba96cb8304a0ab20d6067559312afabacfa7a2822d262d2552d6f2acf50bf2b22c65dd792d69083355b574a88a89691772d6908cd654197142bb96b1362bd892ee5f55b48458caeab24c8ab04984986f2d455a423345a4136bc96b484b1058d7f33e5f4a8af23565097eafa9230e5a4cb8bc855b16b785a4bf162ad85bcbf0b11975d41b2bab2a3a826d791772de5f8bbab24cac6a08a884845a9322ac2d42d4588faafb3a0afad216957d491325a8b923d3d0ab162162b58af18b058abe24ac7ac6316b59260af54415ebfaba04d88f61da758d5b5351d)
(br 155
(k 9 14 0xa797b0b10992e5bf13b0b91622654f63c9314f2764b863d3b29e5ec9f05dcb194f2761635f4ac9d25c89b1ea4b81723d55b0ae9722b92e1592e42bab19592c49b15d2c617553c9097553c9d96322c2c2909591d24c9722ba5ec29e4ecfd2e42ba5649491666962498ce2ada716f06b25c1770fc6b2bc15127a565950588af5652905fab25745749d4ed6f27c29e2e46b035ab24f56f2ac156b18acb2e2ee0b124a3343352927aaea7619d5e4ae8252b48b52bc4a4ca99a92ab2b78ae0cd2b22b24caee37e1723b8af58c2bc1383d45c98a3ba9e0cd172172df8af58c1221a7565211325c84c94d2c54f19c9364c2d4504ae8571d437e57c69cab1ac0c62ac4c95f6fcd39261d23349e95f14126ad38ae5c81d4b50b789357caf0af96f5749e972ac8b29631652d256457cb7963305250b199aa0813d2ac5cb7e33e6ad5f2f6358568c51322e49315f5bd5d3d42bc56cbd96f10c17d2e5a70c297958ca8b2e15919a348574b52756f15c1323385e4b567c934ec8f)
(k 9 14 0xe6224a09264c89e89ea8252cab14169c52c5fd3d57c2acca8a08a09623a490b4e07eb4e126bfa6aaf81c35fd5f56cb78ab2bd4f1292824e411e5bc65956a582d63589f3045ca7a0b58fa2d624c9957c24c55a9e909ea33e5a469c4fcfd2e4534b593f0a69faa08bf8ab34ecf8b78b7a7e2d2a7aea58858ca684d8d6ce80b2af96a5bc5c91e9e83154d05ecd5afe584b5a92afa428e82b22b8b793e18a2424ec5d54f1f45d457424d4f48453cbcab24c87ec9815caf14b11d6dc4e50f11d4fc126db90f0934fd4f13f5743f5fc5bc16f67d3b4747a812c992524ec1b737e9d8ae27e27e5c8f569c2b24c2b62b82b29493265412d3b5bcaf0bc8e9504a7849b2e0e95056f2ad6b04f8862ac2960995e49b2e40f2559ea2d6574a09290992725f84c8631e41faa0ade578ae65aee3b80c6ad89304d55f18c55972a7831432c9f56c52d1f1267a85c83865f54f56c2651f0a6a9e292af8ce5885fd5f4f457c5341a953d7f33eafab690a3a29e2ba53d7d27609947d9307eab615d5651f32d770244532ee505630a8922a78ae8de0ad2c490891284748908628e92445353c242a78e9090afa35aee18a0d65889b1ea3784ec504b914c2729d89b2eeaf8aead82642427ea9e5c926d38ac92127a26c17d5649daf22da4f54114122a4847ea9e5c84f8b90af8c647c2e45723c28224aaf94f2accb3d41775252127a2ac132ac92127a5c87e92123e091314532c51d65c97))))
(br 100
(br 142
(k 9 15 0x12158463c2ea48466afec386697569ca712e039a42b0a8e0b104aaea5590a2745a8b096f0b52c42deb58b521d8704aaf21f413a6c9325385a55f25d250544a385e54f4d4b9142c98544a694e2e41722856f4d56b09d8ee2762ad6f1f4214b901f4b92148708727653ad62be5343153b14cb10c590e2b414d5ad8b23e538a133431614e62a9e18a0973155d15b59577050b0e29d4d0a796164c574b09655fd47484fd0a905c89d3f45ab260b92d44fca69772756b0b502b5415bcab051c9d90aae97258a2215d67ca896903f9e213a558a103e9fa1422142bea8a6a4e9721564c4b096aba80fa55aee22c17953c0fac98a15dc7f2b64385a87e8b557407d2ea55b325856951cb10b087f53c0ee1fc57a9e16a2848713658547484cb0a08545975256b0c98955a4ae95151c0a758c4395f53454429a4babe55b1612119a63cafaa2151314bc95907310ed3a8e5c8ac8ac8cd5745d42ac43ab2a881522d487156ba9595056f1411750b5484ac8cd0342b194ea694162c6b05aaeabc85442bd47484c558507)
(k 9 14 0x1075642ea5495d2c453c53ccb14e90853c2c68f94e4dcad051c9b9164f8ba96529cc10af1612c652ca38ba96515c2c6c790e53a0e6684d8b91b22d61315d49887d564a589890ebb9962ba2dea5a0e3a4b516d1e20f241d5d2a214b2b208d574b532c5695e62a6a1210c39775fd3552c1d29a8a58e92d6b2aa214727c29aa0832d7914229d352c42ca5dc9b98a62d2108716228425d712bc4babe58853a9607712e498c496f2cac3ac6439d29a8629710cab8218a57c4c9d262d65484b953c1411f56515d4d44a4a08b5a6acf89a95129a504e90574b131416262b0a14e10e2eeb58fe25d651612ca5acaf0a79775945a8a38975fc9b4853b0b9051cb95757129a09b15a2859513e9b82c2b896a1122b43a42ee9db165c9375952116b14729a16b4fc9daca52ca74a409f5945a8a112929d6b504cd3f42b23e8a11d232a5341965894b61c9b93b0344bab1227c9916a5a5592bc27ec996b09f1622d454b2e14129a789290ad0b495a2824a4a59fa1fb16284a70574b491a15915d4ed6f2f64fb269b82bd5907f14ea68a695f52d073352506554141c595251252b44dc94a9a0fd29c5bcb515220e2de6592515c494a68a6ad61295a4cb27c5a420eae96a5342ac29c558fa1025a9faa090e17512e534535471751312d48732c14d5a433e5a541574f141c1e220e5ac27c7916916a43956ae85749f2d2a6982ac8949370a393729aae83c56b5045ac14eb5ad2949fa30429a53ca094e4a42d2534acb269ba4a0b51522b85bca391a578b5947087252a494e8399a0c5956a69250bb82ee94b2e4b85d4a68eea39560fd5dc1fc4d88b51c570fd0f11f49890e658a093516917729c2de538ae17729c234af21cf1028571504b90bba6a5942a47e862cfd16ab2a4a050ade62cfd16a5a5412ad0752cf5))
(k 8 12 0xc39fa5754b19730e21c8f0afb0e748a72353d28216a16a1372d451ccb21ce507d16a6282d45748d454b956418208f2d4874946285a925046ac61632d45cb2e51c8f4f4494a69d29d82d659421d875bc5750728e5a861d3d28e0812e2b7a967e8142a0ade51c628ae8cb98728ea0851d652ba52c8d2d4e54c451c27ed18fa0a708f51cb51b216b454b484796a364c556451c1f465851cb523d151b29ea3a15f14e2724f48518a7e861cb59fa4f4aea2a16a0ab454c509ba4a1371b4d10ab12529a9b932274e503156b454b95642d2628c28c53f42d6bb85328e067284749362da2f2ae92272829da732e09b15eb196f0ce9ba4a9d82c655afa51c5756f18a10e2bab7851c8b4a41162d5072ace509daba2d45bc22d29156728a394d314fd4c409f8faccaba0c2a7e5e4a3aba584b290a29a1592ad6916b454c509f83eaba5a85e4b52ca7e8a385aa7a1612d549454d1474b1)))))))
(vacT 105)))))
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
(brp 110
(up
(br 142
(br 113
(k 8 14 0x2ce2c2b68a595f0a728ea1828eeaa969aaea1a15dc6f8b51760beab25859f29c16aac9614d4b4a8a30e19730ec28b552ca68a69751560fb2eca70be86f9462d5990ac9615f5752c667a86908ca94d0f752c15627c5d94a4682ac2145346329d8750c2fd3505f8eeaf9b217e3443ec5f8d12bc294bb1750af2245d437c518a70f27a95a90810e6f94a1451c4294992bc16937c768e216937c7b9025684c859c7daea112ca87d995584af2f459807121cad37c106444acace29c53d472bccf05287f29c59c5385e8ab3ecaf2ec8506895f14e2da57dd513234e2f45acbe9672642642fcdf57d8d07b8cb26429ced0af14e68b4a5282f45531a0b5996578b30cb19e5687b97a42b2a10e28c528ab37c5795a33c598bd3d43445d88d8cea8e2fd7d2d2a292213e2ac0fa5e8b33dc5d85d8bd0a50fa3d40e6528c6c394e122264bf36551)
(br 162
(br 185
(k 8 13 0x2e20b3362b88d20df1326590628e1962ecf70669f65387682bc559767d96659ca39970ceb2e678675970ab294cd37c29c2c2cc96337c3b4a399e6891a0cb8a72ce6f99628e67952bd84f84b8af0af15646c63cb194d4fca732c1325a96b3dc1465384c96a3b4bf1710790af3ed5928e3b4cf31419921434e2ad6327e6594e1675c4344cc975564564ed33c2eaac8d985596f58c2accd90eb39bea1829c678bb0318bb664ba8c187965419ed59065a85bcc19be6acd18fb0fb16f356ca8d220ca95842fc2c2674ba8af72cd98768df20ccf05797565cab56535)
(k 9 16 0xb39632a21be344ca8bf21c5acb196760c3dc53b86b59672c62fcac9562de59c59dc317e67833c6fa86286b88a1ab20d11bece9b90cd0f25285f8cf2862cca9545750678bf5643dc539715ac33c628a897532c5fa9e14e2cc5189f10e20c18c439962fc65c564b3b86679be2e8578d11da53c12e53cd11da5f8b8857891344236548913b4cf0ce97559cb88a1ab21c1372ba8d3b3aa89be388d883dd9753cd58d197b46c3dccb97b67c15e67855ca32fc0af14ab1b8215e754dcbb20af17e1a8a5674910678cb46ca384b94720ca95440c517e66d6f5441967b95155c54454462a36b5a924c865c62ace524b086593f14627e4982fd3f1763794e05397eca87b8bf5c409129cbb0629ee544c18684cb98a544a732c5f956b5862825c558e215215e2ec55214cf17e1420ab29a33d7b2a2b3832aa89471bccb98a65a9e33a33a3e8b314716714e3dcab29a0d959ca38a395e1592ccf7334564a394f19d2b2cb99ebd82ac5acb328e156b399a106548564beb3a52aa26fad20cb8d113ed18ed0b88af314a1a9e658c18990ed3146897e17b31658c830bb89710ea19a20ba92ebd8c528604c96a2a4651972ac9326aa78438ac9752c25a8a93b4cf17b2e20679eebdb1626a1692ea6789965c15c5594a344b32866fa960ab10e10eb490a1972faa78a68b39972ac852bc5a462857aa2147156a88b498a2d25c451c43ac2548e2079584a888716a2fa4d4af26415c16a2bc55ab216a2cd4770c59ca896f2d2156acb2e2ce5bc545590a95a4bb214cf0b506310e0870671fd6714e5599a1662bc2d4d10af10615e598ab65ccf37cfb))
(br 141
(k 9 14 0x2a4628316d99895a4315850bf1f6bab5617a30e6287d858ad25a8bd95f3358d18505e9852a42d462a42c49750c50c519e166ba96ab6a8e0a95a41f662cb55b461d5f05fa421ee3ed693154b090ada2ea2a46686c9320c3a42365890c3a42b08314c6a9e3ed6924db30bdac20c553c6f8bf5a4b3837c7dada5ed830b0af62fc2fcc56358f0ba921624b082a4b69915d43ecd298ab4a8ea68c68635872fa16a0cb5c45eaf6176126d599705d8cf65d7d2a57553c1962fc53ccb952ba8658678bf2d42d4c505285e8cf6ccb55d46cadaa582c65b4936cc2f6b898304d8c561c7d8df6358f535310a513633c37c7d89b57c17e4098a32e28e654cb96f5b4294c38bf26c19e2fc55b4a2ccc55a455ca59872be2942be5a85f98ab4819a558bb17e4687b96b17e628b495f26da5365491692be5f433ced0af1767d82bcfb14e264b584cabe5f42e25b58d18933a6f89929ed3afa1672fc62cb39beaf94ada87b8fb05499e2eced0bf1ee0ab364af97d0b395a625210c4996b49be52991694204204768932a4264d904694e6682a448911754c6848876876baa548aa1112c2be86f8cf3eccd25415e2d65bd912ec222b799e196197444cf1beb482ec558b30bb3b4cf0972ce6fabe42b2a0912cc29e528a396737c2a4a732c5e9ea0bb3b414f156309962fca508912e15e7d8a72f432a53c7699614e0bd2bcfb2ec2b44c8af33c850264bf53c688cf09914a6f85294e6c8364df14e0af14e52893344112679f666815ebe9471da678ab0ed2ec3b463d612147a8294df29e5ac768fb5b429ca78529be3b42ecfb20ca95d551)
(br 85
(br 168
(k 8 15 0xe396337c14ec39070af2c630ece9eeb58675b510a1912ce3ed89694baab217e3ec2fc59ccd37d110c38a72fc628bb0a73653501324884c9b2c68c3837d6757ccd1322a5d524214eb58754911b268850c599b210a90858cb30fab49bed294a1a5176428668678bb215116542bc364306c3ad629ccb19e7a85acb1b1227a2ecb59a524461cd94d59909714e09910eb384ca0e0cd2d25694e5f8538fb0a74d429d1133c0a5344b304894e5f86d4ba8daa2243811a6ca225399a6f86f8538294cd37d690bb61cf762c081152668c507bb8642b2a0df2041465a5950bb5d48544457cc3a6ab0826426468b4a5287b88714a29c2b4bb19e2fd350cf14e7a825c7ba9e3ec1ee658bf37c20e2c67b99633c5f9325485ac5d9523125d45d94a90815a6f8ceb6a29c2d26f94f14eba94a15a1be1be34453b36ba8408519a21c5b525429cc53357d)
(k 9 15 0x52936658cf52c19eb7a8614b0d1a96cc8fe1963449b56417b62d4b286b08a19590cb52d351430c19a72c2bea9e0b51be60ccb17e33ccba9e988a18b35854b1314fca695218a37ca594f0af98953d6109b18aa486f83165ad8d53c9eac2534a95a4634ba8ba8b09ee5a8d1143159292cb82357b3dcdf0b095929abd8acabe0a529c5c4b095914e6f8b38a75d54358c56452416762d5f37c53b1a2e24c419d6d4baabeacb329f814ed29613141c4498851492c6584a594d5cc56837c6714f3dc815ec21c8386f97527e2d4ad0870fb19c2ce6fa7e40abeb499a29626a56450ca694eb18538b50a72fc0a550ca737d3f04d9be2d252cb33dc067a8656563292338af95918a33c286539be9f8b186fa967bade14358c1975d54f2daa581be52ae20a54455f4f41eeba8c395f2961ee29d7558d3505a4a70b3122224df29458c29d3f0a79364d4f72d40ce4fd5f29668ab2cc9b21be2ea17562d5916b0c51590f75ac856356153c32ab08a7853ac61a52eaccab2d0a862ea3dcc385ecaf2c65d55953521))
(k 8 11 0xc194e32a1872d4bb3dc29c769768387116a0b52ecad02d46894a27d8328c1363657509b09b14a51aa24c97e14960caf8a189b2c45984d93e13613126c6310e5f857d590bf166a89a26f82656b0b50b51f42d4c50b598a264af0632d61325acaf29c132629ee6584285acb11325a8234b58b3abe50cb1334df0a718a28c6f8b5ace4d46294e166314ed2a466857cb6ad253c2cd4b26a5a97e0a79767b85a87d1513140c6548b529c3144c9ee65815a908a90518a72c44c96a65826c51aea2cc0e626cb327ccd37c5d46286285f4c3aa29a9520c621c6296a334bf20561)))))
(br 137
(br 103
(k 9 14 0xa89475b41522ad512729a8b09ca558559525ccbe8629aa3895e3645798a578a343cbd898afa3656717f2e65f54751432a4c5511474f459c59c7a9461a54d462ae615e15eb3a1ea293228e4e459c5ad612b22d651c62b5660ca3821d97564b1a6ab98ac9395f4163315955a5452d4564146588b35149e8a68b39462445aafa5354506aa720b32ce518d95148d5b4af825c59a7a1755645ac32a469965ed690b31472457d5155134415f2ec5f49a8bb24415f2de42b2a2be9a96d2a55116a1675842de59cb59462ce31459952a88518b52b2176a8afa18a16762d6108d079315595cd453b42a29a8a28ab0b51450e52ea58c4ba6a50b5e28e2d4578388558b528a3e92e628a28b68c48b53153959d7d05f54d4e41712facbb5e37a2e26548559c2bc5a98aa2ad2a780a125d4f2e61da12e43857966b3a8a11b25c25c2bc4bac6b385351b07692ea2952bd8598e313f2c62d4ab23619a1ea5f4b55141ea9c98d1b20a38932bc911b214666a8a4682d5750b38ed28ee294d059ac24e4a691aa2952b68cc8bb8b51b21da54aea29ab4abe0569ea488a914d2ea8d84b9670cd1b27a9560af1f451cb306c8cd1525989708312e5d8af16b2ad67515511772ea17d2ea55aa20b55dc17365caf0af1520b9b2e578da3e8b52ac16ab18af3553905fac6544a79070664a15cc156578b55ad9704bb06106b597351d454d541)
(k 9 15 0xfe60cb096a4ca8a14555c9f05a5735143f8a68585512729a8b58b51621592a2b7956a2b3a15635402ad975cd594d45ad7b514a11451562821712c4614bd97d2645596b5147f1452c61453456928257c2ec55aa243ace12e05aafaa28fe62a0e03eb3a3a4992ce16b5449a9691690e5272be93565c16aafa72504989632d6b38b396b41c7f068aa24f56f2ac14f61c5356718a9c9aa1675351b0a8b2a1fc5aca116b314294b58a08b9ad6ac84ba9ecb8b89730a08b5654b5ab253c25c15d6b294344a79412d637ace2fe60c504b5b360de21c2b96b5cd47514af055d451da2c6a09262444ea8a364838a32aea29a23b42823888395728c7f5b40e23544ca7aaf80a5514d12d6518ed15f2ea06f2754509cb4a10229443a8a688294a293a768e2031a7a14aa293a30a5143f9224caa216a5442d6a896350416b2de48aa22c65353915112ea29329a858d412721264b96b2de02ac91264274519daa881aa9e86a8ab4d56318357d4161c5449c9855ec615510d53447686c8a8939274994f40af93aa096f1daa8a6a2c62823455116f30624d7b515370ed29a08d354768994f4132be86896b5b43b4b5aa2a2aae59829aa78994e45d453caca725bc132529595453506329e2643b45aa0e1852e25a54f1da9b82949955d453140a29355056324cc18be8a08ed564a696f5dc049a6a4e8579563b55161c46c3b5452deaba625f8265510ed1452648702ea4caa2c384c89355d3114129e1422a29889893915f504a790ec38b496b13161c1a25acc39315449a8de17a2d48351c16a2bea0b3a9b853c15aa8a823445aada0935054d14119b2d6196a0ada4dc14a2ac4c9a232d51515672bce3))
(br 122
(k 9 15 0x29c14eb696f0a75f4ab051d6b2bcd5028ebead653caf0ab087156b994ea28264a88a88c65385395127c054962b884c5352864cad6a282ce2b95e25cd543c59ca38a29473440fe51d6753c5140de294294ab2345496614d4e4a8ace0a694529e31af65453129d1b0b194e0b521ca30cd16a5985f4b51665c44389716b59cb50872cd4305185395eb5a6a5454505b48d16d2d69aa725142b2a88544358932ee59d451352da544baa72b595e6a8518af85f420d6d2bd4115a488505511670a0ada468245414d4af4e45442ea5acbeaa2a086ca6a2be5b42eab5aa213229d3516a9c9568f821c53aa21432d4ab14f354286564b52a216d2d4ed0b89592d476a9628616ab58ed5f545484cf05449c9a24e8a88a8a7217d544b1846a724d4cf0beaa253414e5f443aa2a099a55828e488bd9a2578b326a26a544ba8469352bc2da564a689d234b34e4d50cc9872a25584c4a88ab5bc678558b33557502accb03895e668678ab355590ab0ab3346784a8ad1562ccd55457d05999a33c0ab564b5af617d65cb3ada578c1854865d6750d7d5d40d565d7d54545484544544545754c42c665a6a2ea4f4588be8aca7a6693a1972c4264cb1632c57d30a166a185acb55b4a899e16a264589a2a285f4ac99a9b89c9632d610e51825c514a88ee468c38af899275352ccd543c2ce658cd09b156544544b38a8aea65a6214a2cc55829cc194a658d50469a22ce65ada9c85495119a1960b390e659da9ca9a2ce5ac5c4b996b026c632c46a8658b316a2a4990b391a31a25956beaf61da51c34ec194732ebe9735b419714e668558a73457d5454546cdf0569962a2059d5f294cb0afa9e5acbd4e45ac132be996a295e05aca95d57d2722ce2a29898732ca70bea8a14f28eba97a17d2f417ac386f8ba94ebe9960578ad37c244a75f4cf5445d41e421ccb5f416a2ce62cdf5f4cf50c30e53861d6732c544a28768df16a55d4b33d6d484e3)
(br 152
(br 141
(k 9 14 0x30e5696b1ad2d6d887b8a95d4126538438cf6355718714a14aca8538df5ad490295c518a5a87b8bf2eaa08df52c04396a678679bea5867aae14aa89dab68a88bd9510a90b395e3357b163545a52546546682ce43b1254824d835b4e514115e312132c19ab2a45ec5ecc1ac61f6b69362aea8aea04db0e538bea9e3b4c55340af2ec67aea0bb1a3176bea9eb883dd4f19559ccb19529ca7ace5f8bb85fac667afa0a795e294cb17e19a67ae20bf2ae52865d410a55cd7114f32e052b2a5acbf1beb3afa5485f4cb32e2fc15660ccb17e17d69c5cd7130652ac64daf61756842d6ca82ea52b2a5ac76b1ab98362c685ed4f1dad0ac615613214e5597eb3afa628b585ad7733c1765acc7ae6dc863c5d96b2ac5accf504b88cb17e2ec3ca96336ab99e5ac5ac5d956d88b195767417733d9b282bab423721be558e29772825acab99e5c59714107699653832c5da825ac7d95e2825f83ed4b2c65accf60d6d05799e2ec19e14a14aa79ee14a53ac65ad7d54545)
(k 9 15 0x13a664a5046a9250ca3b0e5394b057b1a0a72de658cf58d411be72ada0ab2542865394a2c64d85ecb697d6942aeb6aea668695594e53d0cf30e17e4e8ab061d6305f8cf55c6454b6656d0cb17e0b552caf05da8219628c5fa962deab90eba9ca16313a52d990ab05056329ca55d4d94d410eb698702ec8565432c5f8bb29cca98710e54a6a5b4baaa23340a718ccb17e21c28c4399e72821d512ae5c4a684f8544a688715e295514d58704faa2b5932043ade9a89b2d4bf16d10e5f42ea52ae2534162294632fcdf2742e25f45d56333c21c578126d39325f8bb0398af59c2955732c65c31410e67a86b396aca82bc991510c590e5dd572ecfb15705a9462a24c9712fc59cab8a70a7264cb05f56332a488af33d6b0a51620a72ce3197e0c65bc1672c6d38c6539961632a42c65457d24426a5a90e679bea2a1e14b2a27282fc32c518bb61d514d41572967295129466aea0a8b2a0873ec53a9a5d8c5024cad16b28c76ada0ed5b4a88499591da31853976a6814eb5aa29a97e1511dab68544ab8872fc5da6ab78534bb1be0c553432a69d514d4bf0c53357d27429658cc38c630e58ca897615125462afa29e61c2c6be96b17b1b2316b5810e659223645dadec3aa29a9568f81e44da962c6a18c389d2c65295118a17629e3b4bf0af1ee176c783dc850f737d592ac0af1765592abe8bb8a885d89d50c548af5d4e35342da5c4cf0b38a5544b8975065d675c4b565414e6585799eb585bccb89b5d417e52aa26f837c33d4f5c465cd08c19dab6a961512da2a2d29762a25b4b897515e679f60a515621d6714717b6354d2da0e68c5294e929ab8ae60f72ce5d8bf03dd512ce5d87697e0cd15e5382bd672d4cf28c152b3859d990ab544cd17b16750c545970af2a2b599e6f82eaca96b59c29c7b87bade2ced0a861636c4152d8b425bd6d0a90e92955132d7d51521))
(br 102
(br 162
(k 9 14 0x1562f6224af04fad60ab5cca717328e162294b529e29caf32c53cb597316a5f8be8579513eccf14f17d2e6a18b897d5b40a55cc15d472345ac52ada26e11a33d472a4af0b39565f4528b887494a9baa26f8678df0bb3ec6884384f99610e6f8b684198a14ea199ecf8146214cf2d433cfb18334419e5356d2866f9022d216732c4f8cf5c419e32c7d1663ed6d0654b58c665832e3194e6f8b78b321c32aac96b08720e4099ea18b58bb17e1964f85196b33cc55cd0f1670b5a42be9750cf18b17d53c469beb887d85f8a758c4dcbb8a75842142accb0b39565f831ac65acb09671672c2539566f85385056b2cc2ccfb33c8d05595e30651c5394d37c5f87d8b31632c2539470fb55ccf2a57b0b317e29414a6f9f607b156678fb14a1835ac33d9714a9095205594737c156a0973316678fa0cbad6909661be5c5670598af024d4f2bc19ca79563899e14f65c60ccbace51cdf3ec8d5b414e685851a15b430633c19e7db4246833cfb53468420449b66caac217d2d6558cf524c50df16b28e678b68b59ee1262ac5294e19d5b54750403dae226ca537c1a229c9314a5fa6e10e0f720c6305397e1667b92626e14a204b597f11a7b8a72ac1f458c4f06747114637268d4d2356d33d7d5451b)
(k 8 12 0x870ad1764e8126d88ad14a5d4711632de5d4a946c196538558a5055b162cc8d37ca7837c9d0569564882fd4f1be40aa22d20632ac5f8599be0a72accf2442fc528ad17640a82888a88af17714e51c51c4098a8d8ca8658cf2d2a788d9f62b26f8c616953c2a2678af14e7d9761692a22a2be9562a21763dc810bb33c2fcb68b6aa249a36a0a9a19e0a55c4b09be17d2e24e8499755856d0850cb65467813e598b12749b9be26e7dab202ad950df1f652abec68af8af9a54fc32aafaae615991b526e6f941294be85f4a726e19e7d82acd937d9530aa881411572a259cdf274755d455c4390714e2a255cdf1431f6b7840871167504ab2956d0684ba94e5585399e0e90a896d2ea6cace5585285395633cb337d634453d))
(br 162
(br 135
(k 8 12 0x10e27c0ac90ab996f27c6312627e5c40c624cc50992d5951612b25445d9da344bf0589a26f8152b994e14e15965d7129a58850c6294e4c99613e21c5344390a1324d45449a90e0a31325a9265f85d80c6cbad6132538e614d306bb8a70b9ad60995459559c5732c15159c711514841ecca8b3afa259590b5aee29d3501ad350498e259cb18fa2d56b087344d533caf04b8af3ec688bf04b9962fcdf02a46289b15ccb07f18a26cbf2641972eeac89cace4b8a70ed1715ac3a5513b4688b5132ca97e0a8acec1859c5395eb882645a8ee41c264a7654cb0689631365a82c65a94e6582c8e92fcdf18c13629cb50b3a865b4c19761be5bcb18975f4b39710df13e26595306a885a8df4d4bf21ca5)
(br 144
(k 9 13 0x29e3ec32c5f9be14e2d62d4a79ee0a9286544cb37c2725389b8a737cbf2ac29cb594f1f60972ce53c5a9aa15129eca97116a7497e1635ac2fc8389f14eca94f32c2a25f8b107329e659be3186f8a78fb2ec0bab2a32ab194f3dd43175544cb04e874afa5d5512fc870fb052ace53ccb1672966786745359529c4dcb3a9e2de318ab32c6a8564b5afa679be19e274529f61be5ac5385cc631672accb0fb2ec14eb594b12651ccf2a57b0fb29e16737ca797e2d4296528b529e5ac1be5596b16760ca6afa658284468b55aca5859cdf1f62d57d33d6d053cbf4dcb5832c32c5d4a529d6b0b113e5aae61672ac24d4d0cb93e2ad7316b055ab224c8533cfb31411a6299b05294e2d651cdf1f6be80a55c54f2fc3ecc54dd512bc16a37ca594f14e5cccb037ca78b535474b2a1beb897e19629a21cbf0748b5020537654c52fc5cccb18c2b2544a797e16a51ca599652bb21be021c835cd952a253ca5996cb8418a706313e60c53ae63b4a78306428a529cfb2ec9b)
(k 9 16 0x18a658558b5043a9ecb8d11660976ccc5825c538c61bc43ac65ccbb3dc126538628d14dcbf0cb02d4538c616d204ab32d9717e28e9f82ac5390208d58cb98de16aa39a26f85ccb10d29771ee5d9560ab23466cb994e1972ac7d9735dccf0b199e59c544468c52e67b833cb51f6169356b38f726ebd84697716760d6d068a6ea8859cb999615659cd118a0a9284a88c533d975f44b08719e14d59ca78bf05a94f5dc5399e62814e26468a6e1a2265672fc53c558338a73eccf5ec17eb585d8488359522d4cf17ea0819e4b94d0bb59c438e228cfb5b409959d6b33627e5ec5acf72ce53d690b5b2e2da53cf75040d5244f75f43162ccb39a231537544930a79952d6b3849a6e0f70c629c991566584987b91a6a8d58a73442e67b9772ce0fb2ecbb8b39562fab8b42b68534ca96b59c63ca79ee0792fc2fe6ad7d31e59cd14dd511bc1be2d4b309b14d18329a49899544d118a2e25a460c25c99504a59961512c2a08b494125c166b68c552ccf51caf0972ce0673ec5a4b38b39566595e1c90f26a837d690cb176a086aae2318cb8cea825240f22d4d55c43ecce96760c870c79732eee282eda75f4b5b2e0d668d834e41c1342a092217e4d8b53545cca49693421f668c6845fb4e60d415d4ab5b409b3dc26ca732c17eb18a71524c80fe689be15e29c5fca79ee658b3829d632ce53d372fcab5ec5b4b58bf16b14f0bf69c32c5fb06bea722d665429e578684a7364ab5a4c50df0d51d2675630599a21562644d8a931e344bf5c410a2a4df1b553c2ec538bf5ac5ec59cc7aea16b674c29aa3a5955a462c5582a4b19d265838821d9d2d6358e92fc1ac7497616d58ca38c58995acb350432c13206169c8725c2646896b55cbf14f13214f2d65d8d1244f70559662fc2cc749222a4df0870c50f2ba86298b0c55249929d7d544a5)))
(k 9 14 0xbf234679be5ac5a459cc58e313a48a8207d9564dcbd1aa17b37c5393a17b6144b8b596f2fa635b515f2d63ec294be8d56342cea08fb5ed952442cebd85ed5f37cb583455f19e7da729e82549113a1be6a867c5a85ec5a956c58679772be142a09aa9c85ac9115f5ed514d51f0b50b39a22d4d50a72749ba1e13a19e2c41ee468489675445ed5f354df0559612143142e655976b39f690862c62aa21522365aa822363ec8f8c54e409757d1b1aa176ac951484222a88b50275674448f8fb4e410e6f8bb4840658bb47c5095a10e2ec7d8a15d42f4af85d8cb65d3946c196538bf444e55b432232cdf0912ae2a27483f98a2d4bf02ae499325f8bb01eec5af6365510bf18a32c6c8b54e4ab1910c8922a88be9910bf1762ac910cb1565aa726aa3e9a833cb395118a8885f4a913927457cd50354bd8c55f4b682457b18a5b4934e51b0930e306296d2fc930c551d871471bc3e9aa46c29c3557528ebd848849855ab2584bb624b6ad231a2eed597557d2153413758ce509b9475ec528c29632d648aa22ea32e60d7d15609d16abe98a10e17d2ed873ec61c43b169c82fc5d8cf89116abe98b1764b9562da33e10e5a8aa2fa32eb695f2b24b9aa9c85d819e2ed7b25cab0cf18515f5f4913555147d352bd4f))))))))
(vacT 110))
(vacT 124))))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
