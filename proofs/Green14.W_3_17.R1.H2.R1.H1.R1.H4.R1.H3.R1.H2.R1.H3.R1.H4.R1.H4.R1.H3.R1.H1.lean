import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H1`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, true)] (rootT 1) :=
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
(brp 181
(vacF 181)
(brp 193
(vacF 193)
(up
(br 205
(br 37
(br 65
(br 119
(k 7 8 0x484504cd5449f99a2d56d2ea2a22a2ba93f424ed0a595747c50455d7d1415b5093d4afa42334ab8a69513c47181a2a890916aaf98e8e8438c7084b3eaf865d695cc33eb493f296bb8b697d27e27e4a54d16131631d5155d25)
(br 112
(k 8 11 0x2c28ea965a411d52c86b021412f2a691d5a4cd09514a0c72268e90aa885a50d424132a582d48489952c86ab20d115e638e353431c5bc51b625e48487b8c752c5343755957d514545857331c31d672ae1a252c63a1a295730b7505ab16f0df2de3b86f8fb2e6ab8b396f2dc8b0df1a23ec2b5415442de6382b4871ba475970d13625e46cc31cd15cc294569f617333486a82b395e1795cca58dd23a7b87b9a717165c2144c8a51022b5670f752c374b68a521a2b494aae0f718e2959f05098e59cabb1632e06d15a1d4a310a295672bd7342545)
(br 98
(k 8 16 0x28a7d95e28c5ec51425d0955c29aab96f3dc4a5752a228a7b8972ce52823aa58a8ace4b8b71ee5c85bcab9295141712ea4ba52a5a12c58212b48a6a422d4a28a359c5bca59ee5780815149759cb7a266f8f5034ea59724b8b7025cb3ae6a2921296544a3052cb0a8a5c9092d4ed016f15d695156702d44291628c5755c42410215ce1a8ab3894951172af8545a71020b69452c25f5a72ee848ba2125aa964b9d60b90812d497028a4b962a690a131212b390d0a51ea4b8f728cf1)
(k 9 15 0x2822bc7d8af97b12128a16a484a295e5ed6717b3dcdf1ea242514a885dc8717559d3f3b40f525c5296a12e5c8428a52bcf1059cdf2e45dcb38b39be94815e5d567474928a6a0e7884fca0b0a1253b57514b29215a1a257a9a63892852a3a3ac4845d5093b5290428ad3348a9c6af85a8bf0424ad16ab381f4ad27c1be504ad15e424a131c0cd59d452424252519a4543dc84a8a6f8849da5c8b782d5250f7294df0ad17276a5215a22c6383b83348a96737c928fb55c63aea71ada1722b457c638334b90c72b452ace7582b85c8b39e24b8f70ba91524a3d4ad31d8b052ace65c7b95ea88fe0ed1eebb8f508493e638b395716a3d42cebaaee718a28a2a1294838d1d0928f552c3d5415d447492ad224a0b538d1d21a608434a50c72f6434a133421a3d52924a252a58638ed21aa0a1206ea96ac871a9a8aabe04fced2d44742d4ed5d4b4a521462ea5a84c4df1eeb491543410d2d457aee15eb38f75142d2514a314a78a860c138ca283c4af2261662b814a579d61b4494849411e25190eb38334458ee18243aae28a3c4f70af1661ba5089908a90957c27c4c8f228a424d10a0ace8995a63aa23884945455f2826387a96a0b54742d4f52626080a28ea8691d25c7196a042567434970ee212544424872266395a334df086a7e15f2de638639465ed510af90e3352104256728c59d3115a18b226b392e0c72d431c792de2c29f863a1216a25c8b5cd453b4b7))))
(br 81
(k 9 15 0x1520f72cce11090c5152bb8eb03b4951127597e2a259c4347510210a0ed254790ea5b87690914559ca898a8992e1575445b9071ee0b72d455c5b9da3443dcab9070ab8ae3dca908696715c7b907384254a096e4c8f220e3dc55d51015d4559c424a09ee41ce105cca890959c5714d22a7b95228a19ab488e84a8b3515732dc8505a8df24aa18929410b79dab996e145344768668d90b71eea2a82709122f8788dd2ee3b4c523a3b4449d62bace08e7b8204789ea1e27592e0a912a145252ed9bf59c57058579282425733dc344b717c2a2424ed0849da2f678aee0b0aa26fc584810c515125cf159c5b9d65f83b4790ed282345511972ce1da5faae2dce31250e15bc212629253c43b470a52838fe29252c5bd672ae5cccb514b08848eb1ee3d459c988d114276a522ea71814138c40ace23957125167504be892a96cb80e359c47296568fea88ab94b14d59c17c2388496f11d450a0aeaa6ace52d6d0a115a2cc10a42492868a8a4756711d511452e64344fd452a2b3838d454c48695a0855d469cc8a8a4549290d28438c8689f9da59b2e548878ab8a5a0e10a374b090959c7f084ad2282b79452a24fc282b48579092dea286e9092c221456aa24fd6711c4544a486ada29646c55d0d0b98ad59cab94b4254565ce101d4ed10a38cb30a09093d410a329da508214ed16a6896e20e2cc1a26e876b3e25c47425d751822bd4b27ebb832e429251972ee584ed51422a6894124ab493f5cc45492876dab15ea28578e39be1ea1bea2bb6ba83b443ce31e24283b4a09c66e9615449facea190e38e1664247a8869c23ac62b2e0ed2823ad0f01747690a5850f17c598c559c29610a2f94210f59c1c23b54b21acb966438b98bf0b34348d96e057102434b33dc8b)
(br 101
(k 9 17 0x719d62a42125697e2bca10dd20e3dc0e31da428b51644948e9525b86e97e4c8515090929454248a8b39432ae1093b46eabe429be0df2b4434bb945374af0b99da4549290d30455c5056f0a2951505670a18b72d5730524b52a28e88492111d604a8b0a1ea21276884a1a0b54fcab94d2a28eaea16a5452557c990df1432d450cc115e5290e0505292bc9285790a1be21aa0877a4a4394a0708f23048707aa9a4346e8514a89c2374470f51514755f2bc2a42a4dd1da28a50492951364b310d076a8a4347910d2bcb72647708a9255a4b983ad751ea3748692557c5147686c945504514a193f1829289f8af9433045790ebb8548c514d5445f4a8a123b46f84c4868c537c3d4a88c11d6928ee1be3843f90eab857a0e4f833ebd979282a18a09790a08ef67d591455857302f6ac96167d4303b4853146e9092da585451decfae61612f2ba9812da0ba94d4fcef67c0c55d54d0ed29a475513ac16a424c544d5f69c2b24757b08a862a8aacae6151282ba96d0c08ba8a55451d46c928ba850a3a3d492a522865050d57d97037c6eb2e3f8929af05f5092a51f1093bd9f08110e2ea42423a3b5cf17d65d5115c65c37c928604f12fa84aa2d39d6ab816a6f85a9e23747f16e1592128691d22a544a288710d23a788869ba578624629be898928494b68ed544b90768c5544f10c503c98a2dc850c547c69c1da5c8ad0a91023eb8655d09514eb59c55ca690d1da0769e29f89fa8228631454a8a24818aa29572d43aca92044fcb685f4eb1da629431de5c824ab48f53bc768769e21d8534abaea4248a88488a91d3ac868f710d23a788dd5a40da204c516e1522f655d751574247b8fa28450c5b912a28ae0aba3a4553f06e9523c48aa9a5151b5dc97)
(br 89
(k 8 12 0x3c8a58fb10a7b83344c84096a708b606d434295452641d4ad3844283b55116e115264e131c409da38c868214e31da388569c22dccd1752da13f5d54316129252c4749915a7096a102434638494cd2627184545a91d2de4c84a8b506d514ad38442459cafa7e5442da205292a2ab96f11d2a2424c73b4a921c2bc3655708695e2a4152408549c64290e0a69b2434993dc3b46c90d1725b91605499a3d48118e1f68682d40fb294853347116e14a334a938c28a548294cd0afa1a5782bd4523a549f66e8a682654d4542de4ca8a15116a2a28a93222d5f2d21ea2d432eb99672de2bd455042ae5bc9f8af4345a8a2a3a7d9c209f2144582a84ca7e1c24c48b2d46384a44593f2a210e63a3a44ca93b477)
(k 9 17 0x5a8772824c96e18214b3bc7093210d61444c6693121aba9451794545141f4cd494a90ed28223a4548694126416f4354510a454929525b90e09f94b2becf8ee11b14d5d44755157c9f9733bc5cc29a4548ea3629a5050d57cb70531d615f62cef06c89712119a5c90d5644fcb78b923662d510cd2364355f2dc1c26f8b69de38c08517c17d4b62c75ade0b51c23bd595cc172172ac99a0df1c65bccd494242ba9253b44fca0a1a2d2544a194b27e8eabe43b2e0b51fc708a918a02f3ec15e2d25450f3845f0a8a1e7190a05782bce15cd4516f15e869f64fc3acbf2dc10a878484b79513143850f2bc2942944753f6243347683ca8a534a08a2a7e989d63b8434bc90f534b085aa8224a24aac93119111538486a9a21aa0ad224a5856f0b7052a1ed38a685ba3a3b59111d1ea4544550f385510950769423445f902282424d585bade9882a4509da12a23e5848493221e429c2b9a8a10f1d6508b90869da5f851484ae621ac49f69f90e16e16ea28314df16a3d4758ee0b71827697e4bace1da494868869c61de214152429da0a12a4df15c47c6284a4853bca28b9334868c50a916a2e44c9da21a7d83bcb6a52314b7a4a3b83bd1f25d9f16e1b20e11de5a8cd05f474b694d24a4a4ef1c65490a0e30be5487097208128a434fb314df0c517e19a548b90fb0b53b47a8a89de4a96e17e3d4424769253bc9762c1de65da70cb9a339eb784549295222a708ef38c770a28a912e6285c8a918a4c83b59118a18a7d90a2b8a89150989f6a296e7582dc549da1f65f49485b9da1f67090d25419f12921a9899a294df1ea18211d2142154511d494a93b4214e128416e6f84288e96a709720a29528685348699a7d8f50c104a8aa549da1722c4548af96d21a948a5494e321d570314995e42e4df07097207f2e454a962f829a55ca198aa286f89916e8682556f2ae8e9f619a4845b4f513f474ef3dc8b)))))
(br 13
(br 65
(k 9 16 0x1f63dcab99a0b725455c9913e5a81323f85aaae2b8f722c2e42ea54567055c8525450ad22aeb996e6f85a8b783b5451fc5bca18425451412dea8ace6f96e16a37c2d4608254cd2126f96eab8197565455bca582d4fb1beab9eec58778e107796a37c5716f51c3c4474a68ad384779ee41d9f0c518e23419a468c504699a2b42345ba3a0c5564545692be8a9720468713354517d51d692be4fca68b9a8a8a9020a393f28a4089f31417cb707716e1692f6a394d28a7b91a869be3d417b18e7aaa214d214c53c419a15aa28b52040f2a291510a34843463a2a1ee51d4515f5349f08a8822526691a7095e0a695a8a82862128695a2e4df0713c4970568df474778e1084915184514792dcc70154ad0aba2a3d42b54529c790514a8a824247d95a0baa865143895a2e4df1b4cd12512a454454769255b412a6f8ed4c431c12a494ad37c76a3a0f14948aa122ae2ae789ea608608a296f18e5b89fa8628652cb785ba7eaf8b985157559cf10a7143514af853ada27e5c8a1a6214b57c5149f96e1735149f94b50d1d37c3167885a55f31cef11d28a2642e68a91d3dc4748a840a965042b545424e12d45143d55f02d4afa1a2e465c3b8124431b4a8a8a6f8f123415a2354516a5b88a85c8812d46382a86d1290490e2cb91aa29c25790e17b3b4b485149f9da2d2524a09c25a85083b56f27e4682825a90914eb496f16f544e116e6682d56702822d49514eb396f5a4e131c578b98a28b508aade2b2b994ecb815ab48b493f2d55f0cba8a2d5732dc6388a8af96129a9f8b4a820b918ebd82bc56a2a315695442bc1095eca895e468c50af0a116a2346105f214b75156737d13)
(br 101
(br 137
(k 7 10 0xa916f51caf9070a8945152b78b7a8e57c838b60df2144fcb515e1be4fd7315928a2d2a8ade2123045a4b793f2d55f21c1415a4215972a45ba8a0af37c375411daa8ace0514a743ca48bcad2cbade1be1ba37ca91da2dc454e15cc2823b5750d93d44fcb557c77)
(br 117
(k 8 13 0x282b382bc24a504a916c8d10f15e4c96e1151e49f8234532bc5bd4716128a2ceb78b790f2be2996e3f85bcaf1421ea2d55f2ae0a290a3043bcb52642b41028490a304a116c870ed1ea4541dd572be1251ea5d48aade23e5bc92aae0f522ab7a8e2d93e12953465d4b28e2ce57ca39572c2a884a55f0f12be505670a89451f55742414d2a2d399757c424535750494f1102849615442da16170d513441da5b96d08491f70d510ed65c79515670baa525142a4f10629312ce788494a2ac24248169c2a43c821d514245755c5325c28224a505691610b90b915e78b5612e2c28792523a548af3c5c35442123b4790e12da68a8a1725141dd970408b9504b74fd6712911538c2faa294d0bd29a5f51517518a5f52543d571891521325b8a15bc121534ed0b530a3151d57c8b)
(k 9 15 0x508a916a458f705e4f722c5ccdf2e408b2a411a2148b37d450539be5e5153840fe4c89f0aba1e52ca7042a8a55c4f8a7296459ea0709323b85148a9c250ca70848f2304384a927c1ea5cc52ca755c0e15a57f2de52d471ee45b3e1512be568b51692be4fc2e6b6a8a2e68a91d23416725c45ae652c59d5f3141412350d045a12628a29ea18a2148688d454e101c4ba8fabe94d03e8c55f4af86295f534f523a2be2120e220445877514c5434f10d11732de59d9707f2e657d1b0469411dc14551d732be59c97434dd2bc1e24945a83f9431c24244948eaa26fad216a684579750dd212dbada50ca89be2a278a8a28a2d42d569012e5c8af515513c53f02d5410dd1eabe88e1f70feb6b3eb787b87692530417ea29291fc23ab48f1544454e116eab89f96f0baa122eaa69492864fd9f084ac25245bccfab25a8848e11e2ab84257511d2d41e28e90949446cb7a2ab48cf8af2de65c2fccf96f15e3f94316e212214579c2a2ae615733e8e81fcab9212a22dced21a0f125242a3aba8ac85049fa127682f2aca7e252a4a3a5a8435090c113f2d51d494304504a49292d4f557c87)))
(br 89
(k 9 13 0x1025087b9512341e43dcba96a0b528a709524c810d254e11e44249287b947214cd0848f7234af871115384b527c22a214929522821ba7d88d9213b49292a11546c5c870a52508fe0868d243ca71ee0ee4287082d4e11723b8f72648b028a4ca1a31c7711b18e3f857d1528a1471733dc7f0811dcad02de7d9735148a8ee22c99384af14514128a18e848d12b42dea28a918e4c8848848a92046390a2be28a454a90a28fb24a5687d90a669c609fa3a2ea2ce5cd095b41674fd7550cb52ea234a190a1c45b9510a28b746c848af9432a21432a22390242a7e6681c545094ae62ce5bd412a2848a88a8838a8a2b8b094543463a3a549da18123a434cd0a493f474c296a2ae7a85bd792122cea084249face2e25b5573ec4242b4b7ace46cb519a218124ad16f1724c95e0e245ae6a2884828a8d8e22e25649929ab98544a68c75e55f454e121c0a8ada7690a28e1c22d96a2bc5a41415d55f15f2c27096a08e578c721c384384214639baa085485493f2d4ed1dd13)
(br 69
(k 9 19 0x19a7696e1611eaab85cd1d29a7b9de38c0ef46ccd19711d3bd091ea2ae43c3644f0cd08f8ca434710a28ba2d4868fa2d96e2ae0ca4956902d96e3e83d484b2e3bca18d26094e0991522d50f1be2a243cb78af85ca1e4c8ae16a142868549c60e11323bcb514212a1da37ca11a2548aeab82c2d99be0e31dab69511c219a3d422a6f9c2d9aae2a211512a708cd09299aa58a2973424df08e94b292549433059729c1c25b47f28614e0855e56919735ea5b665cd4706f88e95117a434992e4a59ee2f8214e10e12e6a38cb9ee18a08521ab3a1e086abe909be11a314f11dc3c431432e66a8a6f94e5782de214df0ab8ca434c111d2a4ed1ee3d470a525083c4a88e1264264df2e40f523a4346d22a214990e123a549a20851be3b43b50d06092128a768f51c2949423c437c9284288e90d22a368b526422a4748538443c2d96e5c8ee05a9455cc8785148696f16c879c25b82dcb524a2861255a5973c47a9820495140792dccd0da0a894d24ab4a2a366142435975148d16c23a286a2b2e11d65d5752c2b2544a2a2a49476a1e6f94e30a19a475250cd5d4545450514a959caf87f3c4bf0b6b2e6dc4fc495695cc2427685ba3a23a92abe7785a5970549be1452a50f59c2623854b0e10429c23d50f6cd571410e152d6f10d027c86aae66ab2152708b4a3aaf9c64380c53c4971c6a38514929420812fc5c9972dc2fe508e351d6f04c8a9142878508428992e47716e27e5444b8768ee1323f8b72fc28a5350f15121ecb9c6b38474a6a5229a4945a9c61522843b85e85b9da314bf0770e38b52ceb697d2ead982a47765ce343d5702dcef3144a8e30a09215d412a548a112e2dd4d3b408d38d514542a238c9face25c2d4baaae2dd1d57ceb)
(k 6 12 0x1d60c12645b8468545975bd1329c21437c2dc7798e3049907690a10a3d486915304a10cd182538909131c24c465ca88f123614e2b5670fa768ab96f434550f1215450a70ad34515197197335252a487)))))
(br 117
(k 9 17 0x11a504b70ba9422242dc569c2438167585510a2ace8493f15c1e41e5612960b395a285472ae8483446cace4c4571972f6142a3a521512125ed6710e51cf117c2de5b898aae125296cb8a096e4385e5672822ee3c9512963f9c65183b47927e05ba8a2f2494e329445492942b494b1e24284749291a608b68ef2d4870468a91dc0a165d6f2ee084a622baae2d93e0549e2b384c48faae2a24256715c0da2a567079212948a28a08ed1e484859d09544b91090ed24a5c83e8bd18a549e22992e02a468a8ab38ae08ea38314f10315752a2bd80ed424715159715c970b3aa23848728ccb056aa216a7085f83eda724a568ee12a25c5f8ba868a124fcb515c0fb5b4c1059c7f5b5750fb1672ae49561296a89c62ee25c0c55a4b096d2ea5a877982a384956955d290770a2ace212a894b18a4b9720ba94625cc509f12e7783b47a87692e8494d04b87f28d1d15712e92aa27881a24942cebd96f504a595a16711c7f5442644f8a13842b4509de63906157152988871672ae584b7179212314a08bf8b72de7da8e16e12a28c528a90b732c16f32c5b8855a4294fb3156707d0ee4c47daae2b817e4c4b4ada38477aae11d18a3ed7f2aea3a5214d32e065c9732c518a55142a452a9a6280a520c5728c4b8b088e8ed424a95456708eac25a40cb474a6952b386587f5bd473c432e1dc990628ed04294ab6a8a0b7424b0aa2b385856d1c21151da32c4c91a334584848992dd511deab832e8f9095147a8b68cd455472e48b)
(br 137
(k 8 11 0x2ce131544a2ade05150d59ca921c16e384c712e14a2e45155115131c45412eb3866ae63096e6f8a08b50539c22de6fad2159060b485a9da364a70ac0f21c29f876aa23b8b65980fa5048486e54810d454e12a4234df16c2a4609322d422a5494522aa88f24694e1412a45eca29be4f8b71dc10a2e6a28b537c6090e2ee4345fd472f62ea1beb48315ab05a98a2dd7b5642f6d397921ab0ae60df1ea9485345b45497b514df434151234df2e56725ccb)
(br 67
(br 69
(k 8 12 0x1721521f415cb791aa2827d4515713e5bd25334529723447b8a705c865234cb47419a474a75a4b39430a191ab99725bc8da2a50c54a8a369310b7475692ea23a0a62ea5396e5d4a70ee254a955c2dca18a95ccb7a1a0b565c7b849569236b99de08528c548c105faae0a74a45c96f65c9f1672de08551484ae6658292388b394332c6506513f50d290b346c264b92d4514484585452125b8a08a3945474a91732cea1a1a76851ca694b4745850914514523ab4b2e29a49414747492ad2b99de1de14611a28ccb59cb7aa20429612d486ace3dc658a28a2ab25a48f88eac2b9a867887a8428b547416ab697214d454768ab96f11516ab4a3a8d8848ac94d4550d086967684a082d47110a264ed14a2de5cd1d16f1a71db3565bd671ee65d736b429c434369964f8669610a519a8687a90d53571514e1)
(k 9 15 0xa90a91825686f8c11525083bcc122422aa891b384145334989523842a46096e8681545b81b50d37d6918e3c43c5451c497050c7795a2e49702489e538f206e9321de374a131c27c6d05c9be304791451e216f505612ae1de37d690ef0ef4c4a1a965a8560b395a55c55cdf0f72dcb505a89e16a6f8b7334fb20c212ab9072ce0e117d0d10728438c708718b506face38eab96f434a72dc2523c41ba3c470aae5bd0d29c04fa8a4691b1942ae504b9a123750d086952788be24a2245150d08aa36709c6cb81beb4b2e29c212b48849615445442b4538f214e285095156729628614ed39070e128a49429d6d5bd9f0cd2a222a544d11e210d29c14ea2a8228a454a89a2708838a8975296cb9dac587a91503c9da3456d0c119a769123dcb68e12dc2345e8cd1691ee5496d14523670b2e08a9a24959927e5d47ba86bb876065c5f55cd108697a0ab96f4345f2a46394211516a0ed1e25a8e206a3c4868ea54851ccbaae688ab9291e2544bd29c2b28c2aea88b49453845b8424b0aae4fca38fe10d65c1ba4751b1c63f95223a2367696a32e6fc56412915575296b6aee2da5456f084952055212baada5455704250d28a4c4a90f2197286868c728c428264f7071049214a946cdd05dd592e25845aa3631c5b85448a95223a5a93221221243541151212a594670856598848ac95129a8a84948d054545234474e12b4a190a08d2862e4df03d492972468ef2867892e10d2967b8bb86facea188691b2dc4fc5a49f88ea36bb9de5a8278a888d37c0e31dab6a3a2d25ccef16cc11452ce55c5156f078ace5bd510b7ace2deb48a29155cce107a909544212b688d87690d42545145454e165c5a4cf93f13f13f47414e7193f455770a894537c9f97759d4328ccb))
(k 9 13 0xed1e255cbf1c63f81ea434a71c6cb8b651855cb78d92dca18ab92e0429da5b97e3dc0a1474668b93dc5f9de08a9455bc8494b65cd38304514848b92dced1deab94e4581de3bd091ee2b91b0a2a1246c5325ccb0a55b4708b696a18e6c8a29da534e116e8d8fe145364772cc2862dc970239c22dc3c47b8e12121d8fe518a28788ef2c29f9571f631c830a902384c5092fc8d8fe1972a45b8e116ca30384a91824c8384a910d1e48d0709252a46083bcf517210d2a4519c22d93e0b91431deba83bd4b424570b90f1314534ba9de2dd1b25ccb0dd770a902a460932538538992dc77086adea29c23dcba96a1ee474514e12a49910a16e2522b8b907b95a4685b8fb2542dc718f7172428fe02ba8a1c2868f233415a5b4e12d49f2cc1e41da708f51e4609320ed28a4348a8f24694e0708862b8b9092952468852cc3c455c8d90d1e23c8a2886886a8270855c8512528a3ea12548849824f9961be16e3dc2984355737c2b0990b51422ce1fc952dc3dc9f3ec830b49453dc28a7bada20eb78b68e155c424b49614757329655d4d179514e117f2e655c7bada3f85a4788dd0f1236435df51c515411a23d470a9a3bea39ee1094a5075ec3c4a38869613dd430838b71e42dd092363851b1c62ea5147f424572ae1ea384849452ea768cd46cb71792822c2849eeed8b683851b1c62383b52910946ca10b71322da76ade5b4b494550455d094c4a186e112234384849431e4a75dc3dc504928214b0ada544a19da668a294b2863dc2826e9611c6a887b96f2ae8d9c20a755c55c3845b9975cd450dbacea094b4258b28c5f))))))
(br 217
(br 37
(br 65
(br 185
(k 8 13 0x12e5d49fa8a1e21455d46085a8c14fced6c416e5a8cd0b38b719aa28c13b459c628cd3c57907f1e255c57a4a0b290aa28608cd16e182334854a4514c09692d42dccd5e4265093842d4608970b528a5b9da16a1de31545092a86b38f73c48b18e14b1574249a855ce1294b507890e3dc5b98216e28a434b51e23f83849aa124945a8689e21c25095e1e23844fc5796e0b296d4254b22a1592144ca8a5a4f710921aab91614503ca8a17278ac63dc60838545424991452d21a27b85357b58c6092a63b7e1ba304ab82dc7f07f15e2dd7b070a1253492aae24a3b54533419f5dccba8a4fc11d19abca8a77851494aae708a287792e32eabb4e5a88e83e97951427c668a55341724b88515e629353c41de454454e152c3347891553415a2c65dcb73b46e847c951421772ae5b8a12ca849de0b7254508993854531da3)
(br 180
(k 8 14 0x5a8f15e419727e669de3c457a4a05ba2a0ef2dd572ce57c7890a8e90d5e42ae28ab390a2dd090572ae2dd2522c21a514a515716e3dc8b10d0e12a210aa28c7454d10305670c13dc4355729423a454eb1453846e90d2850904a9e23e418eb39573ac58cef495bf06395a2d45285c8a51fc0a52d52518e0e32d463a3a7782625698e6e88e82b442ace578f705a90a639c224a0852951d21a78a9e09295a2dd9705b15e15e15e388ef21c5baee0389891822045149494d2b4a88ee15a624b72bc334868bba4a9face0af21a568b73dcfb02123a95a2d4434434544a295731cad2dc59c435c119729e425593149718b0acb8e53ca597b31c18a5c8e365c10d2b4454869252e47f1c23155727c0bea12929152b46e83f94d1c266825d130850da9498a5085144a4a298a4b8a68708c524a5c8e321aab84949883b1c63b88487f25d670c514f2a25149fa12374f7294df)
(br 165
(k 8 16 0xaba422ae92834e5692e05f5a72ae56a122d414a5d5574942145a8c58a88b50c5424971513dc7f474df04d4eb0da2d5a72ee8492e21c839da22a604e12e458cbd857837c77aca5649765c2bc2d54f5dc11269cad1592ee69c8518132e31665d0937cf7062aea1752f23e8c559425c2d4990bea125e4ad1e42d445837d912ee2b89a8c51c25c94a0b518a6f979605575141d62c65ecc59be62825d6507a8b29753628e92eafb2e084975314df1ea24a7788e94d385571ee5dd2914f2c626a315570a8a3a7b85657b2ee839e21af62c3166055f2da55c10a2b46092a16a3dc60932bd9636fc3443d55f0afa0e55c7f04c96a7085885e4951325a86696328a5d4ad3bda305a8cd2e4608bc87f0e2569be5dc12a7a8e115e17d2eea28f124234e2bd511e42643d47792e2bcd153cc7)
(k 9 14 0x5145a8a29512bd4f03264395e3dc5ba8a1de9faee29e50c1fc1812f256885294af51416e51478b26a88a19514fd670bda9e14a3b5672ae2a25842ce8eab253453d7750c49412e22d63474ef0a6af65d4bba6a1be2bc64cf703acb51822849295a214af50c778b75dcbd85347f28606f95ea186f9c215e5b8579092b545057a3a37492aa215e15a3fa7eb39f6c88cf9670af17753cbd81be56a125ed67514a88514af04b95a28a579be0ad15ea893531c3ec294df334dd1632ce02d4a8b4eb181e4b916aa792e658779432ae14aa8982097116528638a79672ae2947f2e409758ca2a864d4b5264f15f455c3b47aa7e10d55c65c5b9c64a4b2a3a9f96a0c753c32e9a90d55c58449486a529f88390d0c753c172cbaae25223a3b5654fcb55d433e37d2921a534928458df24aab8b08d18fb6643b4869bf1f6c0a7e6683ad9706145aab214a43466aca0b525c50ada949254fca7a120df1755e54d0cf8eb18eba97b29a302aba6a2ce4b8cd10e2dcdf1c22ae604c70b395737d0d0c5979182ab8c716e59ce3565150565855ec2ce5c90d18a3bd750d1ac610d2faba98b302ac8768b39775d56150c20463a9255c16737cb195e6042ce294df1de8e8c099a12e584b38c73ad4d4844240ad53dc31661da1352b4df6041d6424ad1662bcd131c13522abe9d633426a454ad19a18a1975d45295a3351d37c26a6145693f424ed2e43ac0cd14a6fa2a495571851153442b58131ce35455f))))
(br 101
(br 75
(k 9 16 0x21aa194d11223a3d47d08e93521a21e46d451f43b83d49a9de2a22ea4755f3ac3d4869e24c88a94d05a9ea3e90d15a68af20f5172af84d4b93c45148dae6768cb9731e21635f41351da5cb2eaf87a9e2a88b38b38314f158d7d078aceb48508b72ce314b685496e3e877142bb8628b71521dd6507737a2e476afab9a8a848435672d228a5257311d2a2af89a91b28a0cca6a525572a2af9da2ae0c53c4769355cc2d4a69291e24350f14d1512368e93521a2a276abebc8b98af95754456426a2845bab25b465ccc87759573515097dc2ea212a8abe5cc454868dd0f514aa68594948a12f2b981f4d1252be90f5143b4af88a8f53455158c2e6ac9512becb81e2b1915236a69490f1078afa43c3bac60af212cf8778d8c1e69d630ef46d73515770a291b1e2a684d4ad42486851494ada434b51ba1972525455f0b91454248dae676aaed180a8ada8796965d5710f0568b51fc514a88c4a9a564c55a56708114a55c59d690b3b4e87ac632e11d65cb1a8609098a948b19574348da9a0ed2e423acba36a8abe6f8205451452f655d1b0ab97716a59ced11f26a1ea3c8b505a8fa68afa78832e8eaea1655d52114d58c1da8d97d0ba97d6bcc2b4e3143c5675455f1451e20ad2e5150c50ad0ef6851b0c50b53bcb91e28e81f43b8895142846293146cdd5a54f)
(k 8 13 0x424ad2fca10751ba1e443d071ee1b21252a55f10d43cb717e4c8af8ba88484d4812155f37c1be4952110d1ba8495e5cc608524a28da204b51612bd7317e10d29a6052107f15e37d630ba9812129a94955c182768dd5455f2642ae758f70435690dc4346d30413565cb38b66f8af294870df0fa21429443c850fa548878fe1211214355f02a24359737d5f2e615f2e638982ab857c4d55730457aee43857a0e4f82becb94f057a4a424a7aee0c11be53c21ac8aca5149a8f55f5091e44258115f2e643c60b2eab93e08621e3c85a837d5f2e66090e2bc1e417251471ada5a9120af5145c8439c64294a17e1572fd7d09287b8c147484aae1da3646e8849c21da2bcb71eea2ae60e110c849511212a2578948a89e23f8a8890ace29aab9be10d1da90b420fe2bcb757c3d428a304f55346e8ab89097553437d454350f26477))
(br 89
(k 8 13 0x28a20ea595f145374991122142bc84957173296296215090868e20f22145b3ecf727c59cb98ed0cbabecf8af97321eab821a6e95e0b3ac63dd7329663b7e1c224a3889f840929384b515f28a5cc993841772054b424a904248aad22c25a9c2578b726a53557385731351c2a595f17347c5d45350f2beb398eed8132868b09c2579f643843ca294b5b41b22d418ea2ae6708a89c64c87a89f9752a28790a28a549c62bd251732a2152a58f502b5455cce14241022d857c878864c82ce4247d1c2ab8864c85153f21ca909f90a27c5499a10e04d49955d734244295131ced02b89f9672a2718b609943429a544ad145264e110a579f63b838d57057d5738c5c828a549c64390a3dc4340ae21cb50ed43c514af59c57c628f51c214a3b4709523655710d3dc991211b200fa76a8ab98ae14d2be3e895434a92dc8b)
(br 69
(k 9 17 0x628950df2423ac5a8a918530258ca8abe514df1ea3c47598a3b816a36a3a3b43d4c108eac22ea4fd5f28a28ab990a7785cc4350f15ebf82e48697e2a23b8ef57cb70b9a8657c57d510afa865cc9f8ee3bc1f6be96d0ed12537c1da6f8be27e77a96076a7e2bd652920b567c5b8c115eacae609f9de2e471a4a1c68a88d89f951424ed090a9e1691dd3f26a86abe43837d0d0a79be264b90f50484b9252428c15b41594257309fa12af9da1495cca78b497527eafa3a7792ecb810a1c2435292a4a10e12e40852c25cce12e4214669522b82a4a110f314152768eb1c21d65cc768e13147aa5204d4df1dacb94286814b3149aa1217d23aa5a8a544669be3acb91dc34e7582e66692a2a43ac5c932304ed2fc5145c8a511b17257d810b9a3a3d492945684b28424bc8c55ccc5a5214514524a4d57d5cc5149a85c9da4954b165062a92594baa3a4949aabecb9de14a4343348697e0bc9425b5151da19a9290d57c07768d630428be3125e4988eecb82d46fb2e1452a46090ec5a1e71aae14216a2a43847890a8785cc5b2be1521522e48543c8714517205490e4c84b855d3f28ab996e7683b49718a7897e03b1fc314af0408509be3c5251451c214a6fa1a13f584ed21c0e117c629322b9f615f11516a2a476a1e4284c9610669f66f9570851ea29458a1e439c60a526225d450cd0cd2e410d5a4970c0945484b49513ec8798a6f81733144aa8a544fb0851522d50f3842a25b8b993126428a4fc84ae65482ae60ae6508973b412a548534a88fe2a49918a0551524a8c5214f1043d431c2544a516a21a4758910f4c4e31dd6705a57f25c145475790628b714aa2a12b98b291b132a58b985d47d1be5e422abcae611d22a5c8d162d4b17c17918a8eae60c54254b084ae652c990a5aae6f8ee27e14d3142944a84ab425b51d1452d286a9e28a4d417c4aa3aa5831484a8a434292b494b0691322dd45475733ecf7)
(k 9 13 0x58c2faa88f1252af85b4508ed2e458d2952c0af51494a9615e7d89284fcfb5143d45aa524385a456a2a2129a8ed52c2b4b4a8a5c8909452125a4484848b51212122a45aa964ca524baee12514518a3c47f2a429a788b90544ad4941931dd45474fb2bc1431daaf97214a3d45a88e90a7892eb381e2c0929125294569520509252a54b10e15f17e2b83e4f84d4549e259c2e4a88f12ced384a4bf18a2e4b384a4528b53bcb390a37c5725d5706f9155a42a44f8a512e0bea12568c10ad37d510d12a22a276a9215a37c76a9aaf8305991422bca89751a758c28a1522d48aaea544971822bd7b05aaf23b4508ba89f15e92aeea598e1891d64c83f82d47f08516a1dd5f264b70c718218229e1dcc72842641dcc710a07d10a638fe1327094a58c68a4a3454529253d7732e1630815d54d28a545670bc92512557c770a79323b49297eab95211557c1824555f2643848a8a295f434929525b90e0544bab56b382a46faae0ad53c474ac94f37cc727d5f0a515a0604872b4eb0928fb21c494868dd14d21a3747f264a52a4bf1ace3)))))
(br 13
(br 65
(br 175
(k 8 14 0x928a68cd4844946ea120f50b533415a6690e424ef08715e70884850c4b94d2dc5d4a895ab19da143334708668e121cdf0bd8569da2bc2bce159c2f2cc9852f61be3b477afadb8b18609215d42ed5169d4f31c17347515056a1253ca5b2e58ca893f49419753c9fada18e6686695111abea2a12e14f25d6708a88519aa798e8e9be1253340c55d456a6a4fd093b4b90f50cd1ea4383351d0a116a2d25d46695a929be0b4a3a5a90938427e5a8474b5226ba82dc953344fd09109484ed4a40cd2c6a1859caf226a682cec5ad255d3f0bd8d598b5a5670848cd2b42b46697263a9e6f825cc116a4fc909da16533418ea6a2a70a1a14f31c21c5b8c71168a85886395a66826466aae31cc11492d4e3)
(br 190
(k 9 16 0x15e69c0993bcc703dd696fc2d437d695e59713569d8b06f99a3d42f27a8a89351451e2cba1243aae18e3dd4314316d38615e24a5b48ab2ecf825cb569d4b050c62b3e37ad59c365cd3837d975b43865d4d5b2e1ab21da7595450609ea3346f860878a123348755d731691315d4262b49756ac2bc15eac8334df44d691135d54d2ae1e237c0af424459be38c78b7e37a1962ddab34e05798ae19575cdb105bb5655d79515670425590b915e929be15e0aa638e30cd0c5425a73741a325ccb14326a544c105a9ea14e848689724c9e21a32f23c4f72ce12550c9a95114d2a2df8f516a494b2a862dca295168cc71572ce2dce30a894d28ad18df69daf19f1be0df5149aaae0c08f12d5430cd53416a928cd1be26237d09515a75cc31c628d125205a9323046f98e41d9f053b4620e77c12e375430df4c46294ed8b4ea5ac604f95a2645505698ed38af05c8a737c778a187f1de5699a0af18e6f8990df1322f426559375150509762bc31c990c719a2bcad08d18a4d408d5a50d28a578314792e4314345451972ae9a9252b4df4242aeb483c91331c5a50d3042bc18ab195725c544545a512515765ca8aea1eaa29321ea2ae65d251514d4c13c54f)
(br 180
(k 9 14 0x31cb9b5e53c638629632f6db862aae0665c35cd45252cb9be23a14f32e8ea8a7782545398e4a419a388dd10a2b545157434e106fa9e4fcb19c60b2a9e29e29eb28b54c50d1312a28a82e478a9618b2c26f909544614ba8c5acaa7a3a21a1725b54f0f115e8e8628851e23bd09495890b291521c42430a6250d10d28a8ab625e5670fb0515d759caf5ec514514386a29bed88315611e28e86fa8a594af0a29be43a125e573037c78aea31dab3121456b4c4af618e053a8abab86c9a9ea3862ca8832eceae662cbda8a2c65ec51c65d455ccdf1f6e68514c4a1a1de2ce7d8578a737d1d08514518e6fa2adf818e38c8545418e718ba9e28e8314668955d50d53c58c62cb98204b999a4759710d2522e4428c759cdf063a1225229ecb99a77a4aac829e62846a2a514429be31c314f11210df4541674a49fb169299a0f1494538fb0c153c37c929630b39be55d8b29e668434df18e3c4af4742f253ce30334bcace5b85398a6fa26094aca668c506f92a435450d114e52d153854d)
(k 9 16 0xf1316a783dd4f5ec2ca06ea1a3c4af19aa69514841fc6f93f0df16e214af5156705d55159c54561098aea23a58cba87aaaea889a8b3963475616242c68e8b38850ed21a4ca8a06f55153d7b4d5590514ed1752f49914e2bc928428af47455cf55340fe4fc2e47084c90e5d84390937c544908b50df1ba2145ba8a57ace1352eabd8a6857aca9082b4af176a2a9e7db222f619f37cbda1a0ac9792ca5a99f69c67c5ec3fb4ea6ac6149161252b296a67d3f094a9a0f14d424a29cf119a37d4d15c19a8685aa523c45f03029a85ba12334df0cd3850d1253c48755c1c2d897909fb225e56113555c1be6696715e3460e11beb39470cd69d7966469cdf96762c6a4708ef13169cdf86f8af27eb3b221b1332e18bc8ed212d5b2eb28668b18af226494f90bcb2e346cc82e85ba4a37e59cbc8ed24a42b22de84346e9be2144c9254540df6fcbc92559ca3843b4ec2ab20ad0ad11a6044095e6f8374d19a23b4790bb1be44c5790a1da3025e4df3342bc3d49910a78a9aa2ae62ea1595e44d4778c55d5450cd3c455c36e55d4d1ad1973b428a545b7535595e418aab8cb9a715722aa7ab2ba82bcc7084981624b5242cb9b734e5c8578f75156d1210870ae25c539a7125484b908e96a42490a5211524a7a8cd1be1327085447f1de3854f15e6385a8578e12146fc55c7b99a31cad0c734e6fa8ab2b160f73ec6f8788838c712edb868d590df5b5472bc1721ee7888e91531d5953d7b07b94722c6f828aac86facacb86296d3dc1bea28f110970c70d9751caf1150f155c0af384b91253c49496a15e24a5a87099a32e344df514875cc3120ef1c2d1b6e6382b8c72e67b86385714e838b982d4638f168c1e2a69356c5810788b918e5394f625a758d4b))))
(br 89
(k 9 15 0x1ee31c514ab8cd2fc16322c4faf2424928928d12124fcbf5a41fc4545a8f521c22a2d4e122c3d450c3654911b534ad18a3d48a8cd5445445344ca2aac9c20cd16a3d55718e71af20c738c57a4a13527e5b454aea15231d5124208516e31d510c72f6b1843a366682a5511812d49082dd1b3348b3b55f01fc53a8a21d090cd1452127b82b9ea05399a26a7aaf22f9b22bc0fe08d4345a8ad21c45a8a29a8a8f711621c73caf51467d6918b10eab8abac614d35e65cf70a294d22c4f88755d1b5e428a508991162bc51ca293521d0938411646c9f821c45a9a70859d4509fa8a43a125483f83f870aae2f93f07f1674fc4241324597d4348daae4396a0fe10a4248daae11b21243a7e669dab9831c5485399a7182bc6390e6e85c8a28b515289831cb7094aea58c85334ed43c09fae657cb38fe238b38b38fe3dc5701fca957c2eaa28534769252b2a2aa2b3846c7f51c11b1fd7f04754919a8d8474669c25b45ba8ab99ee2f85655f2bcfb)
(br 93
(k 9 17 0x6643c1f6b99ee57c838a78428b93dc638b60eb29e3880ed1ba3ca6a14f5149a8b52345b8fa14f1f4578eb0af1d653d671c4cb17921253c9a85cc7d26a5e82855f3b4ef0204851c40f159d4f1512c62ce849d66589a88e889172514b529e3b4ef16c97011a59c65214132ab8972ce3897e2ce26a3857332c0aa3e89a8879c2368a897a1ee3eca793e0b9a6a2dd57254214434789a21f64a8b39572fca917c32c4341e4514878aa2a4ed04aace758e12640953ed9704b99643d6720e3883ed672be2becf89a8dd43c5f0ec43c2143b4848991645ccab84cace3897e0f75cc5f8be2182c6544ed2645c89f1ba07690a5497e08494f25cab878abecb85159711a59c7b8b71c2b99962d90e095142b989703892a1d65497e07d96e4a85b9420ed1e24c4708b95cc151215673ec879322f82be5cc9914f2a26590e0b517c264514a890e2844b9da5f90a05cc7d264508ae53c58c545091c353c9732d6704ba9e2fc2f8384991731c26590eab8264d10515733b4708eb32cb718e2d857c5f0a89452a4848cd3ec57c65d731252123b56732c212768dd12e19a2dca120e2ce32e59cfb13141c951c41e228a70a1a11d3c47592a24a1b41974d4f12122a857d5127e484953b443ca797a4c8763f8788bf2e625c484788ab97e28a3b45aa1e2b8c712529e3ec3742e6a29da4b82fc8d2a42dc6094224a3b42dcfb2543b1572ea3dc9a84941daba90a2dd7317521225d675142846e855c4bb2e5eced54459c5945f4b3996a28b90c14343b4669e2a786e86e90e2ae3dc9f03343ea8a2e48516e508ae1251da4298e2d8ee08e85a97233416e1dd454257310923a1965cabe7682645c8be21e57c1da2d54514f4d49732c132b397e78810e2f87757c43428a428773b50f38409758c2fae60ed25d5f3bc8b)
(br 69
(br 135
(k 8 12 0xeb1dd9717e4b82fe7596332c21cbf2dc29a16a4942d4509da1428a9c63461423158b1915b476aca5f597514eb09916e2843b4594a2935434a93840ee5a85a8c110e2c4e33d557062932196578bf1420b916a4c8a915e152384b51722bc991422b87a90e2c83157924a37c7a9621ea145252b6894a9abc82a45f0eb15e1ea2f8ae14d514948b91dd251290a9514ed215670bd16a08d18a6f9722ce578434df18a28a768b538414529ab39e22dc2dcc13d4a7)
(br 165
(k 8 14 0x988c55d46857d06291524a2baf22ea5941de92af2948475692f25d4be85157926276a3601de6697d2da928ac9092425b45a9da4548765c1093b42d4e121d5757c29e358142385b71be236494609de43b2e27e3647a8b69be08ead20c5594aca8a6f88d8f13059729c17e604778d114ea28438e10be948384a10df182538ef65d5708ea9e23a3443451517c14d3351b3bcf762c1da3bc971ee1e2334a71c23c51d26a4944945151d37c8a83bccd0573d429ce155c33a4c5b12f2a38668bd1ea454f717c2da769351ea37d9f29c5b4be94509722a37d590ef9de3846facacb88485ca2a7b85949a86fa8a8491551c09aaea8491b3b416a2f88a94e70aae4381653149a9be23a334e165c6742841dcc565cbca8e57ae6035a9e1dc1824fced13f3c4514334d937ca769d63)
(br 185
(k 8 14 0x5e42ae5f83355729ced1ee3c438e9f8b090926aab9de0a39652d53f08a9beb48214c508d1970ee629bea295e14d46c2fccf8af898aca5aa7e0cd4343d44d5093b41dc5349a91529ce155c29a5845a85aa12868668ef1e29285c9431472ae534e14556907d0d62127784c9961966896a2840e13446b1de5484c8922146b0ee2ce2b9720b567c6f8b729c330264a116e3b83b4669be538ef1c3594acb2e1bee39472ce1be3855732c5b0ed1e25fa8a4383b45b4a691524a6685a92522a4d51d09522a2d4539c23d55704349299a29a4d51d55c7a86fa2aba85357924a29a6f86f90a24ab0ad20df1c24d4a71321c23bc9a97223a29a7086f99a548bf5145f027e534a29da286314f11c2b385e54521a2fadfaae2b85355746c1dc514a7077a9a4d55701b28e9155e5431571b2a68948ef1be5e41962b85c8f51acd15149769d63)
(k 9 14 0xb38545672fcb18a8826ac58a3a1abfac22862a56714d10d14534a5d51d50c548ef58c9716714f07694318aa2ace0a2b425a92128a5394f1291dda714329e535671a76bd6325c5fafa0cb96721c5ba4a0df2ae438f716e8a8384a943410d38c1d633579212c5aae29e19a19a4948718a18a5b9d60852a4629e2b397e11d5e46f8af090a9a2e437d150eb1e22e51d2c418aa68a2a1a2ce30a2fd7916a8eac206295ea681acdf1d68a8758f10f153c1dcdf474850d685d1b4688358a10e28a87785e8fa2843ac6f98a8e82345b9be3c50d424975a416a4848a9512e430a5953f22a4d43655142429a454a88d6758314c2a3a3b48684749a9e23b47713f3bc2d25449f99a27e524495513b49a8708e345416aac84256953c9f9354348765c53c57862c6b4fc18a578a916a364cb1750a915ea8835a7e4c86f8af27e3b816d2e51516916a868ed1ac5a43355127e4090e22a08d4250d11d3c47688a87691d22aa89d64bace2123bc6681ddc735e5e56318b32e3342d4e117c22a23a454a911d26a454b515ceb04f9c622a7590d1354242ca4544a9352a4e121d570a91b221a2d8768868b61973acb18ae658768cd0eb27e58c573bc2bc772dd5f))))
(br 101
(k 9 12 0x838a39073b4928152a28f1236b994e0d1152bc8ed02d54526a3ea121671f455ca73d41091f4468e21735fcf72bc971251be2e643caf9320e118a3c83e8e12a45781e45f2262bc8d29c1522157924a10f55ceb087ae657d1315e4f8234af0d24b8ee02bae62ce8795f2bc3acbf1791da17a59c284694247a92e3f85444caae0dd24a548c116314b1e2a891a0fa3848929c1d6b38769512ce1322a450a8a1522f8af9472c67596e3f842457cf54255129ab38788b3972a791f55c5cafa534a8ace26a52cb99ee1c4a91f5091ea3e9972be59cb953c8f88917eab85455f65c424abace758ae2fe57c2e6ab8f70779ee5cac68d92e14529651c8dae657c53c75aae4f8a59570868b555c4babe15f55c7b94767cb382a24bb8610a3056d2a24d47a8e170c5147897d236a5aae1093d424aa59512927682e5514d486abecb87b8cf97537c1452e4539be14e10d425971ee59cb515c22a3c54d1351c2a58435751ee0b7142ac965424b3a8ae18514a4b2e3dc3855746d7321c5b)
(k 9 14 0xad1252842b44a88a942af8608d3aa21af69d6352c2144fc1fc9f9524382525e8929453b4a91822b5572fc2841eaa886fa9a24a534315453ed671f751caf03ca8a1522d4609253c43b45a8509820a895757ca5aea5698e2d22d25fc9f9f652d4727c5d4a885fb4e2ea425570f92fa23a454a3aea34e51d5115ebd83b45a95168cd3ac617d454908a8ace11d2545a8a8ace2ce2e4508b521458c849512f259ca8a3a2a259d15212ba95a638285750a698a3b52121294abe063a2a0e2214b55e451ca288a8c72b5090bcaea17262859cc7454df5a415ea296129a5449a9091692be55c58c4256964c3b484ace429e24b85089907a8cd55c545132c65382a4f10a693155c5e56728e53d6903b4a959c262494a916eab97e0df59ca79f609895226a38ec98609352d25d58b29d570a894d2a56743c11521426a76982508215150f53049915114d4549a9252a55f21c1d6ab855ca39672a415a2a86091528414d5a4a89c254abe63811524a548b53ad570df31c9f1ace3))))))
(br 65
(br 165
(k 8 14 0x778ed0f21de668768d112e284538454ad53cf50a738469cbd858c951692da58ca895a285bf3ac6fc0d39575f4ad42455ccba4a2fa5d5a72f665d4f0be8e9be11d24a6689896118b4d5093b42d432d15384b908b0a79be5386f8cd14e5681dc2188b27c5396a08b2d422d8106596a29c7905a93219a1fc5a9be214a515c15a0f222ced2d4668eb17508490eb98a789714ebd96337cb905502a90a264d108514e2ea568f263a8a2ee3ac6f8f72f62c63ac5398a0cd3043046694a18e334ad14e7788e85699a14ea282954514e59509385290c7022cb910e17c992d41827d8c51164f84288b29455c6388b29cf1)
(br 180
(k 8 15 0x6387792e1e215c7082f218a8492eb395716751ceb22c1451c68a9a21673ac78a4a1452d4a88d11512845398e374434b998b0f1316a8856a8a84b7e2f24344a4beb2e09294d31daf0c714e6bd9f58c454a28a39514245444a470a9ae08434873125353f10d28a0d64c4c4b7eac8538a517d2b4c4a4ab38be94d0eb51c73418e29d676fd595ec24aa194d0d5b125953119aa195709890ea394d434494b69472e432eb28cb863a1249431dbf5640a521591535455ccdf0758bb5dc17d7b14529a51c214758ad1fc3ad3f04a8be21cdf59cfb0b50a116a294cd06e92e0788ae4b8e32d4294509766585283125ca122d463b8203c94e2d50d1721722d4c756422c5c8b514a929be16a1e231c9f0b928437c23a6f97212e788e329485097086b8210a929be1be3bc0e26f8f71acc72b54f)
(k 9 14 0x758545671670f75d4a8a9e9081eebba8e64cc583dd7753c10a2b45b8fe2f66facea2828a494eb59c0ae5d84f9d6bba7e17525452a3a49499052a9e428ba8b519621a2b2a297218e2d4a294ea184945ea9a2c6132aca3a77830aa88a759cc085daee0264a68ae5da9e29d7b2342eeb08a7aa20bd4249294d21aaba6a16d4245dceb0428f15ec2549a9d6495510a6ace1652e54f4842d42ce5d87691d17b2c28696a4c8ad05f0bb53c7590a0b527eb38acaf66fa8a7db2217750c53d5105da9e5ec37c424ad59d451150a7132849210ab96337ce30baa2a58c2c6a1a4242421c66aa2638638539be0ba98ed385d4c7154ad514dd1452c207691d28a4caa2a7850c62a8ab382f2a89356fc16a4b88e94d2ea5149a9512654f55c0c750ca89821ee28aa78c71451ea3085d8f222c2947a8ef14f4d43b54525c4d44b96a4cac678afa0b398e1fcdf0708c75357b03c49ab7e2f9090668f1534a48ba87a9824245da6a43aae24a474584a696543417643a529f84247698e08731c7096a2643dc8985f2141093449f90e2ce4249fa266f813516e849be4b83c85c8b715a8498e1fc3b055c570ba96a424df21ccb0850639da384992ec45a8a13524a788df09a8c525c570691c226a3848731c07f50c30478a9a078932be8a68e11bec8a8ad39160a294d26a5ec576fcbb58d73)))
(br 89
(k 8 15 0xa919a31c4945a8689090e34947f13e22c1c6929091165fad206d26431c142708b746c7f0ee13f424929672feba8f38ae644cc8b75151b1fc14d28a6385b94d46c7f6fc5383847716e15c8b58c2ea58c1fd1b55c27c3f8d13dc5f0b6a12054a1aa28b522a2d258c21a2b54529aab8668e2a69322b5452925851b5e40c75a54727e1962b545424e1055d632ea4fc8d96a23631ccd13f1574d5090b29674fc2648d9092a4668c719710a32c384689325da8a7690eb983b87b8bb9a71dc1ddbf14eb188b0a521229c2d46384c8cb15abc846d152524d5093840ae84822cbea525a84299a2c646ca889931ced21c14e3dc3f8ae16a5c8bea584346388b163116544b93b40991dd630132cbaae538be21ce343c0ee2dc5b02647911a214f70ee2ce2dc23a8d8b92ce428fe2f88b0f70f715c1524c8b710a2ed770a38b71fc27e2b976b985483b4992ed6721cfb)
(br 93
(k 9 16 0x4c9eea796321e2b83b47597e0b5584fb1510548955145c97e428b38bb9351420a514242885344508b926a4c8beb984283c4769724c97eab81ac851321423bc4cae663812a285730a8ace7d8be5b8b996341c7f05ccfb2dc1f610929e3e8fb214dd0b98fa1da514a68dd1c409f949385731ac7d90a6884a853ced1ba388768dd214bf2a44a46385cccb38424a609e20a29671c4fb374a50fb0c4ace4fc424549355cc44c59d45172879da29a1da49551092aae53c2fd632c29a9e20b914521265ae60be879c24c90e0868f12fccb90e2d20ed1161773c52521cbf0438ed24a22cbf08b32d0f55c1f61ba5f90e31d4f05f34215727ebb8a293f65c8720e31c1de7b9970870e11de7ba3631c45858463a9ad08aba3ebc8a693f16d5152510d29a3741c24c825545214873ed7327c0f11f51d1723ac1513c49902dcef514b55e42a22fc9a9e226a5150f08717207d02b8facba2621c32c8d972a2ae6768788b9a7e4d41a24356904c8d62fcb3afa0b710a68ae6a2a122a24d48f9af1a72fc3c4ef0b51ba3b42dc778bb9a71de2dd632361de31d0951414521ced5357308fa3a3ac8683ad1516917214a2d44a9e25451d21abc80ae758b92fc77821ccb65ced55c37013555cb3ae67690e3bc1e2358ef58c8b1450bf1a247d1d11f4d42d447d3532c32c0469352a2359722fc9915126a659e2be81e24682945aaee584a29de6586e8514b08c7474ef2156953c97)
(br 69
(k 9 16 0x16e5f85157321e52ca73b47b8538f73c415716cb70b925c29a4749916e7b84a45caae52ca73bc0c129da71656dc24a778a765c25c70814e929be1dc8d9da384384cb65d4b21e2fd571791f610f4542127d90f2ea869be09743ced14508790a585430cb544f159c514494a299a4d406b234b92368a94526acb9670a29422e4770951ac234cb4340b7514cd1453d433e4fd45494ef066b020cd5647aaea0a72d4548cd5145b451d2910d4d45f4c29592c2322615cd16730abaa8a849da0b945428a7685ba1a548b68b71325a85b99a708a28514ef56443492ad22623d49294d2c228a54ace4d4f15cc87028a544a69355fda725c17921a424f135e4b81455e49769c584575cd6716708694518a1be3c4b95ccd794b69c7716e16e14d26ab9aae77819aa28b93bc28ab99da14525c21ca93c4bf05cc28ab99612dd572ce2b816a788ef30419d262be9735146c82ba1e6fb4e53ac60a897508d59c3d49908d32e0d65290a8e92e16328a544975f438465ccb0ee1725841453143151d17a658629be8486f83bd1d3c48525c1726897eb48868a6a36242364b3aa20529eebf98b052aca614c5ace0df475910b3a12bea8a2120a51527b96737c474855a4fb1651752fa5b4515792e48d823a5f46b3dcab8970f712e55cef14ec5818a6f8a769d6352d4f0bf28e0c08ee2dcb497d59cfb13143c196b38b387743c2d45b9f62b815d6728e0854542dd255a4564a895728a18b55d3543cb90cb95706291d5fd475a432eab85fac687a520a293529ab192e16925d4712523a53410e5497e14d2150f0a294d10a7682151d5e45150925d673c4eb)
(k 9 15 0x3f84388555c212ab9632ce1da5e459d092649704393211f2f262d572ce4bafa1512b451c9f0850a8a2a10a2b4b55e45145e88a91d2b5090ad23a2d4629be4b8454851454244fc27e3face55d252fd6903b577304a88bbac60b92144c9510568b91e4b19513b42647684557b5d4b19515e407615d77316848cf82e4792a2bd9be4b831ced21217231d771af37cc593ea585494508759c37c788b927cfb17716327e3041da494eb16709917749557294a92fc29e5483eca51323b80df16a3f91ab496e0879da1f4ed1a23ec3e90a37ca90d11f63046f94a16953cb390f0549da5f8fb2b44345142ce5497ebe8fb1772ce1312a55743c990a91a237c59cfb2dc870608c71524c88d2ce0fb0c5aae87952054aae879824394e2d9c603b486af24c8f217324a5490f1f451c850d11da0ed26a3ea122365285342a5455cd1325c14543c790ad18a548a585157321e3c91a28a38c0a54948495230452ceb55c6f842a1e4f8424898924b8ee21e16a16a4686f8f121a514424a91824c94e0a721ebb85dd4b2e6a388691f09890d2a457236ab93e0fa0468da1f4b954444cc12122125642a4a88eb59ca595717b2d2544b388f9e2a7b860a944c2dc7782a54526acb8aa07d53cf707d16729ea28a79e2a881b4710711d4be9771775ccb3a8a2fea88b989aafaab82a57752c7d4245703c54728a52d7717d03e91aa885c85a8fa778474a68fa29478952a7a364b8be88d16e6bc1e29a8e1236a58ab8abb5e11b21216a929de1e22e5351c2a5aee16eb384d51510a0f51e277855d094d45b92e26a6084356d16e3bcb55cc8716ccb)))))))
(br 229
(br 37
(br 81
(k 9 14 0x2a228a5d45451d53c5444749750c32e5b5450d11bea88bf0cb86f92562d5155c9f8315772ae65ca292e2fcbbb262124c56514ab8862acaa29ba14a12e628e1434544bb9891c28eb16a783dcbbade53c3c47592ea1ad21af1091ea4bb2e31c32e4b84b8bf54465c7bad2c987694526a5b4495430bf4fd7705f906b7a8209750cbb8608c58c72ee182b09590e1189605513b418e65d454356f17732e32ec98768dd1c237d8b55d0f165059acaa28b2a3620e25d7f0419be17e17c5e492b3eab8c707691d67d075bc41c5b47f2fe65c071b32cf8af1e24389750c1064389718ea7aeea58424929412925d56d15aa29ea212434f713f2d2152a2850d45152688628a9424dd0c50b2a3a2044344093231d7908691d5148a9a210d5a45854550455c9f94b15715e1653dcd38cbaae31d8b515093840c73049fb020c721c89aea1ea2b28993f062aae0c52643157518eac8cb8a917717534ac5b5e31489aca3ca8a10d55ca589fac231c18b55c65c9716e31d5904bb2e31d650e78ae31cc98b75dd45424ed0a59496242bc848ed23a9a88e9251da335433c573)
(br 101
(k 9 15 0x2864d577177286768a18a2a6a86865cbba9e32e2dc5f9775bc1ba434bb92ea19570ac98925cab87bafe28a50d7758d690529ee41c5f8869451de4d44fcb7b4650d7714308395a435790bf106076af25d48696d69cbb92ec881524bbae05292e5497ec4ac6a0855c55c772644f8970972ae5dcdd43c15e3ac6c89a9524c8769425b89f20e3f82bcb720e41843c3b492a7e5a4a895727c2a4848af1b218283871a3a43492a7e1ea2e457ac60b53b486adebb82e57715158d572642a46f8d916a2bca51dc2ee2de46c86b2e57821a6ac92a120851fd2165cdf08e93538c928f51e226a50d0d3043c42dc92a861092ea3688316e868b314a5a90e12921a21ac485c99f21ac2b4634646cd5aee2a22a2cc8ed8eb2262a25954f5d45fca7875aa2d59430ed23a3c41529291d4a45b43c4a88b524a768a8a3a5c81dcdf1353c4bfa1ab1b4e2da2a28e8545093b43d41bea1957474484ed4a421ccf9131213b50d14f2ee8db2e4babe226424928af0ed5bc10e3b4b515e5c8548c11c21752da5a9da9482a5691b255c364e105657512e5a9da8686154118a16325caba6a16a13525cb93b44fcb4a3a788b187b8384af1b225ced91365cab8898778a158da756416368d5706e925564abb2e0d6b22b191369d7116f09716f2bc89b2e21ed3aca1cf0c0a6a2c6425a52da65da315e2b839eac957424878f769d7751573)
(br 65
(br 75
(k 8 15 0x2e61de5dc2853524ab197757d4f0768dd18b2b55f5444949a8154b55449a9152ee494ad3ac53c3fa3aa58a883d4545352b45aa12a098e0b111d1da5a90a16a6f88e88eae63b4b71572ee5cc5b8504ad16e9a81dab996e2b4ef31c40a8a0a29252b509055d095dcf514a10924a5056d3ac58c5155928218a5dd4b0b5182af9da16e15f16e568a54742dced145296629be94814ab68bc9431fcad18a1a74d40b494b174c516e9284255f4d432eafa2ab685b8c498b3145445b8c49853155f17530aa5a3a6f85681329a8aa0a8aea4c9452e6628a293f2dd0907f18a5a9da5c82b255cc516e16369cab93f57c0fe8483fa8aa09be1352daa29410a0a122d49f92157ced4342d47690d0b489aae61452aeb9aee53d1d21429e8e8ed304f1)
(k 9 17 0x29456a8a2e4af0a09090f24fc5795a37ccd06f9354549288e85bc9f8af5944d5712b450c9a9bea28b92d46080812c27595e568991431932641432b5453ac788ef2d450c9f94f30421214c768fb334af9932e652c7f0fb5bc9f8b32d41f6b79691c66082b48e9d6578eebb8cb8a290d166cf9731091be304789771d6b7853cbba963ecb9b4e0e11de2cd1d052cb91fc314b537c2c45a90a2b837c608f11c47090eab823a4c96a2144241731fc532965a8c110d1827d8c9838462ad25056f2966f93e0e118a21a7d9411beb797708495a37428a4756f37d970ba8a89452e6568c11947894a579ee1632de15e3c54b67c9083c54328215ea596a8382ae514850fe10d2b56937c6082d4bbade21aab855c909be13f2927a8e12124348996aaf816cb55cc9905cced0ba9da5147190d2d47f1824a96e2de55ca585a84555124a568dd57c53c1c6a79732ae29ea5abe15f0f2568855447f0b938444c304a28fa14f0cd5455f2966f8a297303168aaa24d581252afa121d64a5250b19752127a92521a0a2ac6a893544d412842be15a689255441deb98569a21de5452551467cb99632eea583bcb52a21de544cd16528a4948993521541089a3a3b423a454a2af24c48682a87f4d47795a0ad21a9a982a792a16a3b48682eed5892a420848c169d3524ab1a9e22a1ba2ea8e8f215a455815455f0bb86e9813843b4788dd4d5455cc16a26a8495a13558ca28f14354112528a1d65145c8e13b46e8c085c87d1fc604e14754b264c7))
(k 9 13 0xf10b952d7f14f2963c452c792a2af8a78ef18aa59452865b529092915214504af95a3b4b909923a78ac61323b54b2de43c7f14b2bc4d4b787d90f514870504a5932948848af9695b41fcaf95a5c92ebb87795f05c8afb465dc57129296d399325c3c48755c5dc0ad2a5d758cab84d48aa9e2843b4568a15042c645469d812b41795d4ad0ba95a688a114a8eaa2af84b8d78544ad25d5f13e2bc5fcbb8fea598e0758fe28257d6f21c2eea7853d5f0b6a9ebba9614a87868cc5abe0993bc3baee2d98e00f87f21ca915f06ad4f2b252d5f5d457ca5aa26393e2be07d1fc57cb190e5085445447f13f2a23babe4c96e7183dc9910a2241e44247d85447915e4c8853dc1c22da0e4f85c9451da070abe5cc57d0d28aab8f776c38443471b2e7d88654832e3dcb795a2d243c3890a218388b713ccd10d0a290d2de28a5bc86892cb907384af08796e52c1412a2b194b2eed7abe6390e05487915e31cad2042d4838408c72b45b82046395a2dca921c334578b52245bc5787698e4a45c8a19632a22a45a851563296639c6428a290f071945374514a895738410ced2a414b424ed1c65a8a282ee3ca8a50d0d36421eb18708d91baaf83849aa8a1c2a0ae623a3b54b31c991dcb3))))
(br 185
(k 9 16 0x538425452927b8598849452dc424f720eb7838477a8a32e3853503b50d14e3c535625570f123a31c7a85d8a34fc2cc12e1fd4527e5d8a304c8fe20cc742464c14526aab90f0fec98ae1292f229d5762c5f5dc18e2ee2b8533bc212528a293513528a509de0868e155c639322dc839da3f818e55ce11ba3b8a08f508498e6e82b54528241ce106696e41c639da3f96612e3dcab8df18e1be3f82183b428ab79be5b9a71fc1ea2e5a725c1b07b8c70952dc2dc9a93225d4527e18e41c4ba825d906b1865ca199614332c3596a3342dc9a850996518474e11960cb65cdd12a5d8778778cb5dcab828cb1a863bc5db4e0bb25c5187f2ae165475751712ca9f82cc9938465ab21962cd6505d9f6e38518cb5dd0965c57071c37d631ee30543212358bb1de6386f8c712e2cc5d86f88a9c23bc7914522a7b832c5da6a37c77a125c8848669455047d817d970b68a2a6a4259732c26acb85bd432ae31c5b90614321265946e396337c27e8e9311820a39522d51d5d44fc56416e5b5b15dc791812a5450a315727e2ca5dd452dc55cb7b2e849da19a2ae8a84c8cb16f18ed5a8a1662ed630a34fc1fc514b716f2aecba1270a1a24a2c28e9970cb3bc12e31c83146a186257517530465d090769821a3196b79975d465cb78fb4255911d5842ee55c8358d353c4870a4ad243c1721976745725c87804bacae1b2eba9bea293f05b9be13c4b90631c00fa284973b535152a2b2e28a5b8c72ed13)
(br 165
(k 9 14 0x24a2857701895b54353cd7b4e1de5b469d7521218e286a2a9ebb8a1823aa18ef21450cad31c1328a9251da5cafe4b82e415aa798ed387711551c4942eaa798e1432b545092a8694aee5bc9f1772de0609755dd9705d415260b3eb7b2e4394e14353c6082a48e9a21825298158cb7829e63afe15a4fc18ea18ef2dabaaee4f8d6718b69790f114e25d4f0c12ea25ceb07096a9a96d2f22b4792861974d4a198228610ecb9d617d6f0788c10b513ca70fe25c6384b8c709919932e4286399712e568f21a73aca28f14247ba9ebb8668908b569c69c4f1be132284538282569352542ee75932da84d44d54369cbbb0263867cc71ee0b928aa78484a29d6a1b4e5dc9758c8308491b0a2a1231c8d90ecf8a710e364ba851457172848f7236cb8c70852363f8b78c71eea1aee18e038d6526a3faeed786bc848771fda70d783fafe7bb7e1523641c4b518e53ac65985e4b691b05398246d6f17f0b6b2e41c4d4a28e12daabb022fb3e1793c48d84bafea7817ca714f1fc4d46296529e34438d6d12ecb853a86bb80f12decb8be438970cbade5dc833aca3)
(br 160
(k 8 16 0xad25c53aea6659718eb88baacaa28386cb92e31cdbaa20831f621a3749714ecb8b298931d69031c7891b5d432e7d91f18b5d56504b98eb6aa212e12e5d47dadaa2865d1f0c58fb514dd0848f720c51a1a4956964d4f1651de32e50c1c250d6543450cb6a4ab490f053d971de4b83dd973ec1350f765dab53cc5b5e43d450b29251f64356d05d9f629ce11452ea584b298b3bd3f5dc41c3ed770839061f643d773163e85f94332c5a45b4c293532e8497531619a5a4bf19914319aba8598a3176a8a1e438a385689931c5f9d6b782ca7085e4c598e9a88e14e09914eda98ea182ea638f713241c7f0a8976438638a29712eac88ba96509910a5d492b6ac597720daf03faee29cbf0869352fc5381dcc72ee132539668786bdd70ad0f12f5a72ee5b418b4d4374868f150dd71de34e286c89773163bdaf20c6bc868495af3bcbb25d63)
(br 180
(k 9 15 0x8492ea384b8e18e318e3fa9e1975149283eda55844247da8e32ea481a5625af1fd4f5dc384c49772a217e5e4cb90e17951418ea8a4a2625e47da3a75ade1972daa2816e418a74243ac78a4a1767daa212531221249565545570abb122123ed5910f1f6bba7e17e25c8718e3dcbb14e21a31c31c8509718e5690617e1ee1a220ce11651a231d516bc6294617567c1516bd57594bbbc618a614ba814ebab2e0dd514f75c414ecb8ef1c52ae544cbb5e1ee29cc5595c353d8b041887424b684947db161f675aa21ba474b6a9216d0eb31c78aa2ab8638438f718e25c5145dd1b08e9453bcc7214bb0fb31647c7098e2ee31d4521ab28638638f12155905aa1a3c463b1241821a315091453ac970f12fca353c4746e90d16f29e19753dc320d4764c24a28a4388a9252da758a292543c7dade08a92e3ec929d6bf85d4eb1066bc10cfb5dc08728c5dc6b25c18ee1886863a2a494a2b265dc8353d430a9063aeed294f14524a316b2aa22ae4fc2ed4f2fc538638a70a72cc5ba1e12523aeb9572ee0ef2daa283dd092f21de3c5255442154f2ec970928dd21adb8a794328acf8ab8b72fcbb87095105d9c237cb719f29e24a29d7750dd7092b160c71eea7aca5ddaf20d63)
(k 8 14 0xb28f721c3dd9353c15c5e4a78b2aa24fc474a29713c486b262ca53c5a9da2143444a8bf594c490e16e21446cb090e598bc8908a75947890d20d8b55c15128a5b8f714ec594728628e2dceb5bc21a4953f10e1dc53aca584b78b703165d90e20c7596eaba8a08768d470f72aea7816a9f90613e75a86bb858432e75aa2b784fd5929ebb8a294358c2eeb089f94521a4d43168eaa2ac84944948350c514ef2a2b192e29e4949a853c5396f47476aa25f8bf8b6853aa251ca185b9d6b7864d4509f9d6a189f8b726a51c67ca296f50d6113f0cb9432d45d8a190a2dd455657709f1063dc0ed2c24c90e5da9e7db2212e3ac16ea2851492b4ab09595dc5d4d285e59132e1793461d6c88a54d57534aa281da4958b21c75aa2b78bb8bc97713528a75b2610e13119a5f87d8be3f82fb2ec5aae1c60bb8a718e2dda55142e5512cd630eb0eb052981625512cab786381dcc737e18e5396625d6350d0f))))))
(br 175
(br 89
(k 7 9 0xcb95e67c59c534a0aee67d7b1411790b555c8b1b231d490b2ad236541664132454572d44287699a4548716e9f83645790238c0873d469ce16fcc75458b06c9ea2a222c4d579107504e10c70b52a22a46390e13f55c8b3b563)
(br 65
(k 9 15 0x3022eaa7b2e32ecf82a25c92e32e41d9f29e5ddab0ab8a1aeabb8694b7aee16d33e53cb917738c2ee9f99f4a57565d3529e4fc664b7a825442f2ba9152a271869dad31c484505094a42eeab94127e53d0d6145bca595129e67d7d68c29ecf82d50d2da1af6657929ed3ac613f07a96a1be1c47799aab8ae2ce2d4df1de8e8af1ea11d69c8a9671fc544c537cb9058c9fb4e6f9692ae8692e1be3bc768f5092ad255ccd1571c28a8578ef4841c45c8f51c23bcb521c212335570e15a425c568e30cd2128696a5b8504a69511e4484849a235613529ac09212a2d396753c24a3ae55d656bc494a4941614a69be63b160cb95ec084d46e96965d750a194165c15ecb94d5dc0b965c9718e5dceb0baace65c4d48a863a9a4358153dab0a1a42424a088494d55c3aca785dd2150ca0843494a424554d5d453d5168c0df60521066a828691d22acc871859d4f37c454a69c2d5ad20b5525570929415a4b795742418131cf50568a52fa25d1523a23a92ad218ea6aa2c5831d6912e4841724ba2a14d334535212bc1915dd4d2822cea7aea29e69c434b7a82848a7818e7ab0a18ea6b16a8af619931ccf9770a694f31cbbb560df5a471c5351f29e6395762c50c5d54129e54433462d21535a758c530a795125cbb8b702dcdf5a4504b562d13)
(k 9 13 0x5049a91d0b1a9a474852a22422a22b5152e41be8e8ed2821633c490a9a9494a254768851ea1ea409151212122d41248509a9155f4769724baee3460f114d4a5a31af69c9713eab8688a094f284408d190e075142454852125442842a4848ba9094d57d17f17f69cd79a3544ad25c4f98e055236304a51421c23aca91670f523acc97568ca88ee2d83355705699a3ac7f2fc21c604b495115121c9fb165b85a8df0552a21e48d98e4f9c618a3c4768bf0d794d58c3acc2aa2778908f11da10a778a621a3647791b2dc3bc4956f2d2a09432921151da4758b544870ed11b3bc474848a89692e437d0d14c9727ecb8604a7b560868cd504474668e1535690cd23a3b45b8975449fb16b3867c65c9493f5b45bd1d68cb18708384e316e3bc2f07690e2e469d092525f8438be0aa26a4094d12e29b16ab91604fd092d4428d926416e4c95e0568c524a3b4b720e5082bd6720e0eb2c6568708ed46c6c96e4c8fe09095a6f8908851ea578c12ce6053f29e524475432d4282bbac60ed1ba4290d0dd0759213b46e90aba857a4a508a521c212484df15e0e23bcc106ca7e43cd59692f60f14fcd590ebb90727c16976dab1a306ead2d5963236bb86ad5127e2263b50d075a865243bc7aa7e9491b65c17733e9f8a6aea53ca8b560b2a7ecc89f9cf29ebab462ee29a544eb5ec282545af1af76c212c896d29a5fca88a626a5354f58da725ccb)))
(br 190
(br 165
(k 7 12 0x5ec5448aa9e17ebd8a7afe4bb4e19f74cbf94f5dcab8ab85b467cef5dcab90e10e1fc528b51be2ee6393e71834e67d8b55c5fcc58df3dc8b075d4f3dc838c596f55cbb81de4d58b55c2c663a0e5dd9f17b15a1d6a792e41cb78f750ca798b55c639070c7544a18e21c115162cbba9e41c5f8fe053c9737cbba120eb1dcb51ee3c4c569c8304258b55c839770bb97f25c53d570f12ee838fe2ea18a848d392e106638769091353c5075eca3)
(br 125
(k 7 8 0xe196ebf85dc5b96565cbb95e41af61522d4bb8315690549be4597b3dd4f0a28a7b2e65d752d25154370c0f12bc835ed670b30a79971354d292514a8b0211628a21d0918252b2616616e4185b8cd18210937c778c12948b62d57)
(br 135
(k 7 10 0x5dcb6931175116d1a62a2aca1d618a899311daa8834ebda9a2daa2ace0cb1166f852a4a0dd37c76aa212ed3aa25b49a8b7514172d392e658b716616e59c8b505630f50c516e4d4a8b6a28a2e47599725d570578cf96307d69c9713e658b307690d2dc4b8788df2c63b56722d43)
(k 9 19 0xcb8f71970eec997708726a1462b459aa22dc10e2dc5f166c58ef55cb383f8ab916b185a85ab4e314ab8d381356bd4158cc72ae568b19511e24c837ca116e2542a437cc51dc58cab9de45853c568f2356326a7a260eb53cb38f503d4c55ec7907aa9e59c2ce78b5e3f8d65181dabbbb61975dd7b1a308759cbb859da732e3ae65da31972ce6faf6a189a8dd2ce68c14323ea291b65cbb9675ed4f018a789eecf9af1df05a9e2375430568b51723f8a7a86282282295513bdaf69d6332c970715a365c1de3156332eab9671670a19d6bdb4e1162ea5448a8c153c6f9415ec2ee3759f0dd69d6325c2de6395732e50c71089a8a1be848579153741e4529e29a87685ec9a99753ca8855cb3bd62de53cbbb2e4d42bd7b5150909713217b59c294f72ae6f8a29468a8ab8519be5a84b8a79672ae14f4257b28cf131425cb19512de13132eb785157b286b395737c55ce32dc2f6a79573bdd702d2d29353dccb8544cba9e37c77aaec59ab0cba8a544b48cb9350a5302a88b755d930789ee1deab81be4b8fe1eea18459ded386f9511de16e2643054f1be9a98eb1b5e32e32265c988644d11dae3aa229a0ed5ec5ecc508492562d6d5156706453567c53465c65c78aa23bc9aa124958b55c2a2d38e3ade15eb386f8ed0ed5458b33ea18cb847c3faa22d23c4c51754d59306f85c5451824bb2e2a20dd5c545086a86315693dc544545973823bd572cec5865c5d56725c55cb398e0f54248ab8230418b315d72ce14a3d55732e518514abb42544f15ed4f70c8317720e0f15ed670534ef2f6d385d5351de3045ed7753cb392e1d62ce5dd450ed5256f0609da2c6929090e30608ef25c830a513542418a4d4a51d64b946a788b55cbf))))
(br 160
(br 187
(k 7 11 0x42469c7198b52c28c2d4528a35d457a1e16d19a928b69ea4341672d5755d4418689462854506392e28d093b4b70973b486ac258c2deb284b90f1f6a2b2e109374424ed0659ba3c50d5ec4390d4fc8484fc8716e7d8514b4a7e878d396f1c662d4b5b4a916309752d4304b9ea2d42fc21d4b38cb185ec971636bccb17b29658c833bc21eb788796110d0af65c5d4a553d450ed2da1ba52a961612f2cc99358d35)
(k 9 15 0x1c22f6b194f16321a7b90703856d2f6a28f10c58c595a5eccd545671632de5ec29e5bd932f67b85b46c8ed5bd07070d8b5bc514b48518af1ee25d9353d971752121ba3b4bd87683b498b16bd96e316b68bd85e4bd95e332c590643ce15143163358518b5ec44c7a9456643745c8a51ea335095456759428ac58c98868f52cac5ade08998b59d451d738686b165d4a796f2a5970b4b165d54318b32e778334948f521a5b86ca0e0c71ba2b54516e28a548b48e184245689770c7f08f90970cb75158b59c08696562d67514a7b2eb683b8ef16514f25d9710928a0418972bc20c7da12a2b160a95154f0eba8a5d56359c12e869eebdb4210d5bc0c599120daf58c0a343d6f71c20cbda9653cc708790d5bc5d4a886e8b921a4b97b53d97029ebd99332e6ea1213558c5856f434f704d4b695162d4b2c6838cb86e8515995e465d8517528ac8b5605ba8acb8788f50b712e3d5d71f643d510a6ad22d4425c31f619a879c2c58d68a28fb3863d55110921a7096d16d0dd2a45b92ec9aceb886ad452a22ea30aa884b9515b59301e4831fcb68418bf25c83a960a3106a5af619f5ece399719f38e65dc310732e8784190752c5fade10e06649a98ea2af25d42f663bae52c8317e22c3d45a8ed0b697b31cad0868ee2fc8b0a197b08e9a82f2a8b5e2fc7f1de41826a434549515e4a1b321de50ca8b226592eb185ec5ecb1ada548356664b190610e87a8a2de14656a12708b1a860a932c3b47a8f128c51431c31d4512e6e863a4a15a25ced20c29a7a8ed43d5159da7))
(br 187
(k 9 14 0x34658ccb11d29a3bc514ab94d4d48316326ad789a97e05a9069a89aa9e2f6a18438578d61522dcb309a8b72bc2dc7b8af2d483514106bd8b28a1ac29f857a9e16620c2dc8755da53ec5ec424a78a7af6d58bd8a28f70f728c2bd4f1452dc832861ba2dca78b524a3c4cb11d3aca91450494eb14aa69e219753cdd3149775c53c5b8a7b2e50daf0b718b32e106628b764cbd9433ed690988eb644595af01da495a162cc9894ac2b69974fc2c26156316e12e2dc628768c559d970af17527e2bca316e0b7644b4b2617527e2bccbb722ea594cb8af645a35b41a35bcb28fb5d4d58af2c69aa8a0ed19a28a5b8c55941dab2af61572de304b49750ed1ea27e5d4cba8ad197b6e56d26aa48614a90519d662862aca2f6d58fb16d2c66ac9aa4aa6a1e18e3b63ecbf94f69ccf85b4ef0a78fe5f83f8b698e4f9c60d3a6a3bd8502b47f157295352863bc57b165b4bd8279f64180fed3ada5ec5ec62bb60f52f27692515e425351352da5ed4f28d4b)
(br 184
(k 9 17 0x2dcbda8653c21cc29932f6ab8a2963157058c83295434347a8a197b02b4f753c31664cad59d4510d1ba1991354245ba8ac997b55cfb64442415128cf718ea79670e12a2b182cea6a2a28a868a28a88a8b16b396351515167163316a1957434df15110d1672f66ea8a848a28a28c70c598aa6a2a17b31c3dc63a8a6e8bd8e128686a9e16e19a2b4a7aa232e58d43494831251671e26282f663a2a494ad01728f909314df1433c50d0a293137c2048d90d18e083294a353c849ba4b85b95729e5ecbf16707ba9e2a2b3b160b75fd43029e529067baf67dad22de5fcbd81ea3f8e10b54d4830833165ec7a82dac8a9e5ecbf9d64bb4e1911a71815b46694d3ad7b55c3445c8c50628ef514a897b26a3165bd1520cf71630d12123c4a341d4b0ab9435b486859d45071aa28a8a88cb8578a359d453741462645ba8a869a20d616725ccb08698a458ab94b0a8a263356728cdf0132a293f62cc9ace2dc22c43aae7d82c6a18b751450ccd0b399351469c63ac6a683acc592e67d6d4950f)
(br 178
(k 9 15 0x484a2864d8b3dca18c582ea42597514a68a29095459359c0b6a6a514eb29ec98598830a89da1dac088694a45b16ab85797b057a422d4a2831664d0d23a459eea793f1793025ec28a544b30b50cd254528c120c21a5987d18a1c24749907694d3846692a26a52916c5aaed284b88318b5bc5441c22dca8b5ec596f55c0df5bcd78545af55d8b1ab14337e5458b326a78326eb8e0b5e41ac67b8b7a0e19353c24a514cd29e0e314f70db90e32de98a3a17b514dd20c62c18a2a54f2865ecdf1d64b8474a298b53c9f97b2867db2eb481ac41b4631c1063b84b97ed38af0eb5bc29e12e20c45b22d3ac61062fc3bc0fe418a32f6d398e0d6384b51f637cef1ba37c66aea12e37d0904b9de609060d647c629460d78be2fc7f39e3bc8b55c3bc2e4688be2f22b4df8708df474d38d3935424779067b863a0ec5a961ab326b38bf9932965ec6e95e14512ecb826271b2e18ac997b55ceb05450732eb78c9ace8986e8ed1070929dab386e8ed1c2ab94b28c28c59cc70a894627d5707f286439c6062a8a2dce112e19717eab9675b41da37d454348b62c1bea290d18b55c838c758d0f)
(k 8 14 0x14a58cef2ce12ea185b45d59155c514baace7d8514bdb1628a3ad7f0f720eb196d06094524a779c12da39ec097b5e58b55d4b16316331c64cb1aae15e6c492ace8783dd7f08e88b3dc9290762cc08b186face12e7b828d4f14523ab38eb20e62af603f8b1b26e1963316bd9be0fe71ace18b32671866a52ab9075b429462862cc997b59c7ba8a08317b52cd10c737d153844348a88aa8a3846686fd7b35658d6720ea1ad20df5a4878bd8ef52ca787891507dafe22a10a454e16442f642b26b48c297b1f64950f59c2f67d94b2c60976ac5fc31d4f5ecc984b883166b1ad27b82bca58f134452d2541dad1572fe152b19670b6aae0bab1659d57644fb18b08b06b17b20cc717f38d6d0eb0bd9a23ec92b161d63ed7f58422d6352c1165ecc9ada326ab8ba97b59c1162cced0b34956343da7)))))))))))))
(vacT 103))))))
(vacT 100))
(vacT 151))))))),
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
(vacF 157)
(up
(br 172
(br 92
(br 134
(k 9 16 0x2ba42cb18275512c6a085453555c55c9095d0c5ace58cabaa29b84e9692c618b544b196950416d5ec9b0c8aa22d53555c28230d51031d735452522206890630a5f499545574dc12951d5d2a2494af6fc574b482ba479a619523d0b50405e4af3557515d4448f0484af1a2478c53cd4702d4af17e10a575252223a5930b50f12d27485a5674948891e09d2d4574c526a2b6699e69b8cb8cb98a18565cd30991aa23d47065cbcaea2749f1970c518a60472b2a5d4ae9a69491e9b8332cb9e23ec11ecb96a9aaaecf8ba8ca8bd16e6c8f1057ad216e34c79aba9e86c9111aa2523cc7497d2ea5a86152939469a4ab482fa624c51a6928cf9e6ae816a698c5355211216546cb7a5740855c4a70f12ba479a6252264e5197176cf826aca9761a6478bf14eb1aae9b8bba9607d9aa5d474ad255c0d11863546c96ebd82bcd55b43cc6a98aae8574c299527412917abd8c52bcd51e690a8ebf816ac19e655c5b85b8f32ae5fc1626a8e92eae098934c0d12d51105a8991b2c29652ea7484a5692ea6aa1616e1e43cc5bad26285d4f305a4ba8f25a9413556d0888e964c5956b0f318b306b59755a46c8594c2b262eacd96b55d514fc11a5d44fcb726a2d6504bd15d2a24c9aa05eace60d511792b6183574b491a15721c5eada1a72f44caa2a58949710cb97aa89811b29aa4a04d9514954b27a0d313aa884d9e22d5413a50f0655474842d46c9694f45a4729215b455cb186143446aa8e90858cf150437e29d634f57b1215b49b092975364132ca8c339417a13a614ba932a3a425b83956905eaeaa584c85d55765c132bc8ba899655472969093f3140f33246aaea0e95c45e9b217552c2ea214a755c1d25d59558cf14d52f)
(br 158
(k 9 14 0x36630cb18ae9a226c468d35a4b195ebf8bd8cbad62f60b52d2bdafeb1a5e088b2e32a4d4aeafeb1a1e14e05b9b243d7f3441aa5b4b5b065845b4858d35fcb196a9f89f84dd692a243d5b13718924ab4816a97b2a9cae612f2d435488a82b1816d4e5954fc4bc9c9515cc67c87ab60b56544bd4158cb374c2c6b588889aafe5850f1a72c65fd37060a6a2f65acb69895a429c6dd6b0a75ed514bc05b982b59ca16b4445b52f2d42feb496b1892daae9513553f62c30a4dc4bd5127459434d6b34a30214a2341327798e2d669b7612f31c9d58cb486986986d23452a725a83c49cac624a5ac5ad2f5444bcb585a5412d6b193f13a6c97a087a82a884fcb1a725a84bd9527e3cc5e9b26a9d211a2dc08326461aa213a5b98e0b758c9f84bc9c90a3a5513642ba15eb59e65842f6614854e4d30166429613448d16b42c1955751116b3a49c867c8f1322bcf334cb508d1a62bc608468b70579a5252df9a6ae82f4b709d1613048d17f08f2fe879a69c81e66c862c7f31d2f04e9b231cbf10b0d32f434e428c72750f54525026413a4caa2e7a4a4e459162618b485ed2930c6c96e24a8584c92516b15d4e415e0ba5f47f6fcad847b2e9297a15e17d3025ec8f4952934ce50d31b22820f32d42f4e518292ad2059af61e665d6933e928bdad69c85d85a89921415e2c57b2d25b89482bc4c96aca8b11e669aba1a62bc0ccad25790f5046e4992155135567)
(br 146
(br 174
(k 8 14 0x16a199735a10c98629c166ccfa52bf862ae619f2bc5f833ec4b06bf8df9793061ad352c59356fd29306bfa1e2fe2fe67d2916d69d5752cb3951019f2bcbfa522fcbb0cf93a15e3424ea5215e67c67d7d34a5eb7e17b2bc66457a1ec1ace16d2ce05f982d4afe948be8b3b42d3aae9c85dc5dcabaf207f685672fc1352e234cd3af25d8bc83f97a07f2745f8d305e5b3316b391e94b7e6ad9f0bc98b33e664704c5a32f3862cc99a63941933165abce70c64cd4aae949a76fc5dc27435535067cb48d6578b716623cc54a42744d4af1b234cbd0bf3cdab5fd37)
(k 9 15 0x26c7f05854b6949d1a510f25ea58b48c51a69b89799f21e34d415d4d914108f0a11fc17f244af0bf2845ccad99726d694dc1864d8d318aa582b665c9b18aa5b5a72859c2ae4e8d915e31d372fc04e8fe4a8e965caba1e2f65acb398b35609d12e6484289d31c6c85e4d91ca274c31fc316b38c2864b7a4e8bc89d364a74bd510b9985274a8aae2a22bd370b72a2b3855cb38fe6397e26a234b38578cba6e59cc567c18e69d770364b73a469b2e1a6b3a1e06293acb8cb8699974dd6908d6b41665789d09b8d61fcd30b11d2cbb9abfa725e81e616272aceb48ba8c10cfaf211e4bd97394252cf8c319702e88f315293063cc67cd12d417f4a45eb8217f4a5b332e30c65c30447a5260d9f395694dc0d11a6c0869aea5a85fc5792f31433eab9a66083445ea1e55c55c9798a19f55cd33954b1670b389d5ecc490b2fc19515edb96731455c34ce91f6cb89498342cc4afe2f608f2ce264589ca2ce5e98a1574a4bf98342d9f074aae1a660d6743d395f419721c5e8cf99718294aea31605eaf6dc99306397a3cdc32d2b3826c614c369cccaaea887285e8b3afa18359d8b0c1ace5aad20af08717a87ace0dc8e513ac5ace97aa2a088795732e3ccc18c117a3063cc5ead20d398b67c9b1a618ac180d64d8c569418a2fd7d316b497a7285e866c6198569ccc98b4bd5152c33e5a4c50c55fc19f1866291e2fc2facf9a533257ace0d51671ad2917a1a260c67ccc98359c8743c10eca99f03698a34c704694ca9a24ea52151274698e52f5574e56d))
(br 154
(k 8 13 0x5a81f42d65e4c12d5a721c4e5290b52d6798b190f0d4aee61487aea10f32a5ada921ecb861ab6ba9e22e655c878638af14e1fcb5b165e4ba9b21d223c358fb14e42a5ea88ad8bab2e18a5385acb99634bc6142cda75dd4104bc9709b142639d230a2443691e61a7218a1666c865d392b609d3146c94eb5813a285574e44e50705ac9798e788b1951364e930c5d45d56314b0c74e57716316b5452f0b5b0a87a820a755c4dd513edbd2f41972fe5dd7552c06190e728fb6645ac61878b2a3ec314618cc9f6d085aa52baaae12f2d4ca941157129285c1069aae56cb5897a82598948bd12f6541865ead6628fb4e56d04a4d51e6a5963043c5fa526a96b1a72e2609075dc67c1653157f322f2817e5fc9379c354bb035462ae65fd296fdc11f6ab85d52902f25dae662cbfb3e838f305dae62e65f8315655fd574dd5d)
(k 9 14 0x1835fcbc862aae15e65416767c579a62f2779e615e17c59d7d2f54717f2ae51c5ccc59670d35fcabb2a1de798778bb69d370f330626426c2d45fb0608f2fc359320d65e82fd3f1734dcab9e6e08ab97f3067d8a885797a16e15e62b063cd674e427ec1a2226e176b38b38c283657562c2dd674fd830910d316760c6d1852d4991671671663658328e5e89f9370d3166a3812677aeec59673cd4106085d5772fed58d61755dcb397f2ae498bb10f52c55c4c82ed732fe2feab8cfac6e08fb0b6b0634c15e468d32ed674e418a2445a4c116ac18488b69822ea5a8d324c34c629769f85a57719515716a9f9662fe03c96a2c42dd215fdc10d29224845aaf20f22545886b2da315672bc2d4d351d291a327228283957062a72bf92f04a569272bf8ba97f2727792f1f435430d3923218b5d49c86c9691362442d6b4b0a6aa822644e42ea778b732641c30d2f5057d2f430c2f468a0e1755dc978978b12f4d503f8b52ae14a4fd9521c2ce688c560c0b38d66aa823142ce7897530cbd4e43042f4d54656d0ef17a26e26460ca397aba85cca3850aeee08bbb160bd34d6741c5a443d7516909317f51cb705b91e2fcc155d29064c60a522f55746455c2dc17e5fd571574dcc191e166bb9732fe9b87917e21ca170421c949833ec23c5b85a8a12642fa4c8af2f42fa4c9626285f9290618af26423cb116e2fc7f2f42ec698b74a5bf05895e13f5a46c8af2dd8359d39574e5)))))
(br 87
(br 159
(br 106
(k 9 15 0x18a0d1314b3a72a682726896b534e505044972417c629671e40f320c5fa52608374d298a18ab3a72ae85e85f89b2641323c9c9575150bc97e2c4234b3a9a3cc948ae70c2fd8b78c17926c689672c41325059316b22cb397e255c917f2d63441a28ca9a2ba7998ac68574a090d2542ba5049b1413bcb108d0bca9a3cd891de2d63cc6cc498bb116bf967574bf05e98a5fcbc9673cc4e4799953148596d5fd29574116bf9a52da18a59c314d12d69ca9a17f2da1a679aba868b682ba5ad4d30649b168ab3e0d317c0628b15752911551d7f179179444798bc8e09b35757f60c9b70c910778950bd12a3ea9a27a5b4bf8bd07912a59c9782147912a5b97f1512ce368cf8c1a8e544c4922a69a20a1166b68ca9514354110b07d10b62cb396217f4a49c98a0bb2fc16e34c9116b16e2b8bb2545f0628bf60c2c4c58955340bb96e4a8bf6ec2fd7f4a4314598951367992613960c12a28448afe17f31460d674e5292d60c570460da55343bc6289b3cc79575690dd1a218b306a88b70688be17f5744c966858418d31267792a0bb17c177574a68aeafe859511a659822c571a6778f208b12620cef2c50f0d11421e6598ef06546317ab6a5e1ba21626c6eb2a0aeafe858ef1364c8136ae93d3bcf30a396e26c32aa38bf8f3574b34a479016e3e90d24460c5e494afe2dd4726cb1060cf31956249b0509e67790b2fcb5)
(k 8 14 0x1612d426d2926e4c82653721abf96b09e96a9c8b73943cc5b97a05a9692dc1363f96909b2d4f3434c91821514bc608b709b9612528892f13717a4a4b72d42722ce2dd4d4dc4bcf105a96957416aaea721791b45b85b922a6a527280910f2b4a9a2d4b096e16916e7289496a88a1a6887884695d17a9b8aea520bf9674a55d1372d6a88f104e91962cb0b1a15d1a2bf967305371e2060c8d3055d1a294b3e2fe2fe60cc117f2dc14a2c4c11e6788c198b0d6ababfa52b4a9a0b52dc4280f3244816345c47985ad711e6b696ab0a2a08d5345745a96e14d1922c55d1671625a9e61ca2d25d4b54450d3141e6264b521e3042d67989914113214e2642ba4c9222d41264d9a23151162c9d15d060d89232bfb3e06095d3148cafe183535936345aa6e0bd5b4c489904caa22d51102f4b52bab68c5167544f3434dd))
(br 151
(br 163
(k 7 8 0x4dcc54857519537eb48ba8b4b122965a56d5fca8853589455932daca9415a429ac9aa2b38504e50ca8d13142fe59d953554d14d2829e8ba8ca8b50bd5056914d14ec29e63457f68c5a8d15fc1aa62aceca8654c55e5214357b)
(k 9 15 0x2da4549e93506fd4d21ab493909ead21aa31d395b418e9ca6ab984d85a5251a25e4930bd16d2f2a6b7e11e2f223d356ad4b19508a97a534c50b5b8e0e519518a499ab7dc8f1b92e210acaa6e9aac61ab09a9762fbbe29a29a29ab181acbd1251a2a6beedf89ab56478628494bca9a264ca8d61e25da0ebdb3e0bd06892577cbca9a136135222bc92617b2f25a4bd1511ad31abd8755515e54d6fc2fc275151ca35431230d4d314bf24c2f4a68344bca9a494c50bd29a9a8d6d5b16a589a8990a893d79d95059492b16a88a8a6a1e23f8bb2f56b0dd26a22a4f499068aa21362842d4c51a22f6624dd18c18b4f57b16e0d54f48a8e55449965426c628585952825adb533e2a2618839372ecbd0c497e33e62c62d8935630d95535636dc26ab19c306a90d29a4f4f78a6ac6bd853563062b2a3ecb5a729abce10d1f679cb1af6024af7af6a69375ccb194b3142725a867c7558b52c9baf2296928fb4d5ab16521a1215ec1b5316bda7ab1b2a0c59691e2b1af65b44549aa9606b314bea725e85b59310d5ec072a4a30da131af0b16bd8e197b5b42d2604912f6c4a960f117b23cc510d2fa3c4c318934563535bf5fc2f43248d0bd1792c6a698a2fe54429ab493926e1aa374c6aa2c98644bd0b59412f4a6b6ebd9760688d518958d4d27a36e372126f7b9e18ec99b308ab26cdaa2ca8535a127a0c4ad29b8c704e9ad29c49b166cd51495d315127a4345444f4628688c51e22d2634d5544636542da9e93918531a65420cc70830b492162c6b35478aa25e808a8d518eb6b16e1ad20c598a3458958c0344d518ee1ad21891211acd10c70d692b6ec5aa21e26340d568525046a1a728f15a49c818a37464a1a355a148412562c18a2f58b654c73361256d4d51953c5515ed4d6fd67))
(br 155
(k 9 16 0x654b982ba34461b1a4846720ebb88f2ce2223544d4c486a92a1aa304bf634366a383564d529354a6b1a0dd98b4a45ebce0b1a7aca9350358bf16623d0b4a4d52d55d04949e8c6c18bd0674beaee85bce635390a698a27a43462cc4a9ad186cd39232072b569c8a38cea166aa525c462472a9aae8129314c1aee8586845eaee6cd191a61836cdb73863726ccc4817e948704aeb3a5f5b33143146a8bd464c4aeed5a4ab4814765418a5e83569498aa3b66624d55741a2574c51a686a42bf8c68caaea624394baa2241c2fe11e5fdb3444ba98927a0c5394608b99673454d06998321c628478d318a948bd05c46b3145fc628d51ac688831ec47a166086ccc530611a3550b0488b12f4fb29a2ce60d7d395255a42fe2c4c504698a5d45ea3218e9a85cd9526a07b11e859354a40994f595045a8e1769a8c98a11ac7b11e85a52bf8315a50e7993346b9a166242fe488c74d54d3540c51aad697d5fc6859309a979354911a23767746b1ecc55fc0b498abfb6a5e57107f1765eaee59d250b183c8469694a43425e4794d5732eca3a0eae82fe458bf9754a4132bf97534cc49aa2fe6250d48424ac18dd29a1a52340cca0eb99676cd7d059d7d1ac1ada52f42ee176b99672fe94aba17d326b996715b6254d314314344574ca97d17d534c55fc14d2842d4534b3704d517f3441ac1a23ca9a628f623d0b4e59f13d1cf20e60d7310756c1aa18a2f5390bcbaec98f63065750709a9266acc1ac608f4f4534ba93541d5b67c2d2a693d2baa385b90739e27213918b5d5293555d06aaba9a80c51aa72a525c59d18318a5e8638c9b3e16e16ee799f6ac2d45a4c15c40f63597aae82f472b3a17d6ac07b64d9d4a4c54e5255dcef)
(br 163
(br 223
(k 9 15 0x17b06b1ba26cb5242ae8b494b22a32a908ae8ae91517b485ef70cbd04d8b14f46552129603144d8f623d9b5ec6cc675ab32a18566d7b484332674b68f2b481ad6d19d18a2ddb370d5d4a40d52faae969242ca85a4bda7a2ba9097a0bd9aaaea528388a8a8a1a01855ecb56550d5a42dcbf8bb9931795ec5a4654c296a1362ddc35fcd50d54342745ecb316934a2746b16272aba94a220c521abd9732fe06eaf6908b38b711ebd973314648bd5a4a88a88315212a2bd94eca81295ece569435414a4a4c50488d62545f4bd8f26a9824341aa435c32fa2c45cc58a5272ad20c55ccb38bd96717b2e664c7916e86aa2169302bf8654d2af66045f5515cc34c32ae7af6336a8ace909a23020d50d54357b18ea8af2195314ce90d1aa0c533a4359335670d691ab29633a655c3484057355c12f217f4a4376948bf9852f26a8ae0cab5abfb86628618d103148f6ecb70bc98523c1e4498b35fcd54357b0dd8d367c5b8628cd9b530a484d51b570c1aa66db534267d0d5ed675754d)
(br 119
(k 8 13 0x1bb3466a8638bd95135583073c4a57b1295dd5d354574354a6afa8a94214116a1212dae7890aee5a55d3541bb4a4a6ad272b3a05ed732c290a9a4542d216edaaf65a4ba9614854d22aca8909c70d514d20e948f35ec41d77574c514d5e42faae94b14d0a116eaeaf633a14d4a4c50358f329a6ab46b48142cda5268cca84a9e618aa6862a2a9084a43265ed4d17b4a4d50d54455d03555d484c08b4b26079929574d527abdb662b84849e91568c2f66a864cd56743547998aae835494aba455b323d7f)
(k 9 15 0x2f64447b0624b696a4d9e617b574bc834a5a4c5574bdb26193574c106aaba29ab48ca95d22ac9a2222a0b311614d5d2f2628d33cd670d18a68f35b49b08b0f368cc506d4beaba6a8ae921434dd821a88b76618a697d06a8c53cc88a1ad1af61752d2ddab60c522a2f66aaba3cc19b4a44354d1e6aea22b391e068921654bca9a4f41834a4c51ca37433a5e49b07d0b31843589334c59c5e8469691a222d29314d55750702fa3c4c51caa6867cd54f41caa68f3435690798d529ab4a2a0b7434b2833eb4981534b29a29082fa6aa426057900b74346eb86d999f068a9a0d11ba6a8f34357b30290b2a24227a1b44f46896a0f32d5991895f442c3cd7b10b5f5213544f414d314d5484f1066d7b314356b484d8378d13145baf60b5162cd9695b4d50c516e72a5202545898a539e618a42c5b9aa868868c5068a1a375110bd92165405bb36da9ad5ed4d0cd9955ed29354594598994347899234c3751110b1a626c26cf30cdaf6949aad984d85898a34c6e89b3225f595085a1a1a342db52faa684d84dada5ed290c89693325f49b1a6799aa072936434d11a63746aa22cf8ae0b105f593346b48d19955ed4d314394889a235664c296b690b2d49097b3541823557b064cd56d4355295a5b308a84597d534c51292fa60830d0d4441e65a83ccddb122f22cd6d14c24262858a16459aacf91e0629e6305151ca3741e6628b51ca7882dcbd98a119344304c5395290c918a0a68f214d23cb1314f30d11ba88a1a0dd6542daca97a32a6b5833563146e8b162485a9a32a32ab6a5234603db7618a35b2abd8ca8f317ab686d468dad5350b7bc0d44799514d66c2f22c5291e6b6826c629e622a34c4da9ac481624587b5350b67c374c188a8ce8c5484bc97a09d2da4d8d33cc2dc2745886b5b42422749b06f1acc54a5b3355c35757f)))
(br 179
(br 158
(k 8 14 0xae93a17d2d29296b041c47b065f8a118312659963574d50c70c318e6e82f417a2755d5ecca9aa46ada1ca3042f656cd518e508df81a573d5d2f6585832b65a8608b531cd12dc079b3e92ba629c386f799b2d6ad81692ba6aa5250862d2906b2f4a69a23e42cc2dc3545ea0e94839569272a6af611120eae915655bf34c3543687f18331c1f22f4cab164346a8a68bd5a4634a698305e96e16ee7b2a638929071e21ec479072d62ccd51ba31d8316b32a4e4bd18b2d266ccaa9abdb7e0d9aba504d518e0d160ccd91e18b3550743d51)
(br 156
(k 8 12 0x24a629bb3a605a9aa468b59252ba694c560c64cb581e2c9ada17d332ae9252d662b0656d7f0468d3574354a68132598f2469aa31d5d3748a81a65986b1626a8d14950f14d2520b597656c929aa1aa6e91a2ba2f42faae82f46b17e92a521b34a5d305b529494a6ab662b3e17d31a575991e2e79630bea4a2fa31cdd5ec1992d26aaba2d29298ac1823c5ec6b04ea0e23cb15f4bd17b0a5162574c50bf18a1a611ebd8b4846969694c55742dc6941e569314d1354107315a531234a6357b5f41426a8528bd19f5ac16245aba629e2a68b48342bd98aa68698c517e7282f62f620ebeb3e628d36ec67c6457b275254a5bf)
(k 9 16 0x1952a25ecae8386bd9a557469418e1f622c916958b21aa8b06070d5d2f25ecd503598a948f641c1e270d5d5ac1e6b48c4a4a5e5d32b6cf806a8bb192ae96b60c5395b5ec8d053ad25acae9a60d2aba5e4b5b860f15adb70f121acdaa2878c996316922a58cc69211633143ed6d60cbd83c56356d7f0b72fe60c6558b060cc56d46198906a8d61a130cdaada122c48618d0861b3ab68dab1262b16e1834cd101fc6991ec5a4acf8d28489a5063569624625b534a629a2189121464d50bea425bb2ab18648e51aa344d28bf96b19f66c22ac4b1669867c70d8b18e5e8dd32a1828aa3218b2fa18e2fa66c8f2dc5a4bf88d305190c6afa5a473dc362418d6d4e197d67c242e796360da53155d0cdb6e19133aae8e7a1a3c5830e7b1a0991aa3246b0d4b6a17a2dc72b3a0d1794638fb63441c478b71caae98a16930cc48638d53521ca4459d5749170c062a4a41995254242634c55ac6546a8f141db762d510794c1634344f10b70d514a2f4d10de9aa31d250928c31a28697d04a8b14942dcfb1a2949ca3c5690c702fd074a4c5068529314c591a67cbe9a5274342948c7305250c8b4216e23cb118e6943865d8d30e198a35a526a80d35f5112742c4d29aa3c41ac4a816247ad25f4bf4a4e5078b6a16ed099f4355d08320e0bd31c2f49d6d4788b5b361250b762cc70c58c7494d51e208f0a11a25bb2286b5aa8804e992235a132a948388853c4c519b3428680dd7059504989d0fa628d316eda810aca8996d4d099f34ac2aba19534a358c495d33e69493344d54857b6fc67cc185e8698b75b4e50c92223cd0d0d5062c6aad6b69ca09118e64cbd17b10f62c798c72752508f16e444c98f34355119558c37e60d11067d9516960cd51ba838f357541)))
(k 9 13 0x5ec4d43823155d2d26ab3e31a5ec29a2d2929de33eb6b06a585a4cf98aad835460c78aba4856b05a4d513a928b6b066fd4b70c634355692421aa4f49ab3e14e0c54e4a693d60d630bda9a0929aa368aea42c1a96398b48b6a420c51ca4998358c2d2b5a7a18131a5a49097a24231a498c69812424e89a9e2a6833eae9752d29283555d4858352d8b03066359d2f2a69aa62c132ca9290da97d6745990d0e51821bf376ae9aa47a9a17b1de6a8355156541aa9488698b654c1aba9eac6272434e18382a6aea5ec3546ea72cf821a68a7a5356356c5b43948ab064d4354163674c59aa324ef57467cf1871cc59dec1a4a0d53bc9a8598a70345295ec9b039b3a778aea6ae38728dd0ef2f66a9070bd0d6af63029a97d4a4c1a4ac5b7ea5a1e22a5acae8304099635b9354949611cc4d46a98eb182f5690bd574354888ae8dd41d6350441c574730bd31c4a424a948f13146a8b306131d5b0e08c56e479ad69c82bace9bb71c26a60d8b312bf8ae9390d118a949ca15d4a4d518e8885e8d5072af26452949422a4d579037e3ca5260cd557418ac19c15a4cfa525f4d598b4957f03db5618e354305794543541e44ab561aa3da4a799de1e61bf3063cd5d242c5824adc95d126df95b06755d09b395410c5aba1225ece54958335460c729353c50752d77))))))
(br 135
(k 9 15 0x539972d25d426acf9975e42725a59703757b2345ec9b69d9514d2425a427450a72df88890716125236494a2241c60a7a4d44a47890d0be8f16fd95356a6afe13d2f432a6953d0dd31c94a22cb826acf84d8bcaa2d392609e9415ec4f43164ea2aa8b4e53a5eb181fc24aa889b29d8b14d17a11a53af61795b42746093529c29a252778949754d5256ac0e55f52521a0fe5e826c779ca3c45ed0d53412230525060a4a29a304e55ec08f16672a4a4e5354a5bf5fc0b51a22843bcc14a45e87797b2652509d0c10ef3945aa5288aee2fa43433a5f52569c0e5504bca5e11e1b2868c73169297a1692ea1ca3044c9755dcc58deaf692a52cba962f61395b420e5088f4d59f14e15d26415d274728d32c686a9a4e57f0a09391ba434990bb2f5771151355448689290d1755049c93209d4bc2d2928e55049c97acbad632e1bf5345445b9972645e9661ca45579068a4a24a0d634c992ea32ea49ca47826a6eb3a494bcac208f4d4f10b505ed5d3249c865d393445a865cd32ea5ea4a13637ea484da9a33a2dc37e3588f32e59a6a72a52ab83589294e0cca729299565c3745e8c11394945a8e50dd1fd6d12f1074f40fe4c97117a928f1017a47b2e2ed251ba63872a1aa883944e4cf8ab85ea72cd98b495d312521a04ea4a6548f4f59734d67)
(br 151
(br 166
(k 9 14 0x29c3c5575ec322cf9b758c33eb1ba619f2feb19760c111ebf9b71b758dab0312bca96c5811ebda9617b68cbcae6cf96305e59f5cc3c4beaf6ab82a292af61694958b59dfb0c52a21b22746085e5732ecb1bf609d1cad0951494abaf62fe41c2f24e94eb98e097b2a2b1bce2ce092b4aab8bcaeab98694be98a3bc17ebeaa2b1ba619524a3c573092af65d4b194b31409d2fac599158d516ada70779351263866ac7f078b12db8a88a8ad20c167d6d62c69cd198e3c45398224a4e97f0f10994348688f1e24684798a499cabda961ca2746383eea8b2a394f155c694c68869a5644274a8b2a07f18eb486dc9314e13a3c4638fea8b16b388684c93a09d21abda4233e4dc274c705d87f67cf14e421acf8c7356b482757d060a6a9b8f155d730d294a3143bc5b9ca09e538544c692162c9d1e21b223d0d234274d397d21a31c3147298b18e4794a0274c518e3f91e5e88683150d484d28274be9a51fc5397a4cb2ab1b7e11552cba88a86fccf9ca1a3454c71bf3464eafa3c45e4192644caa2a3569093a16211a2c4b713272a1abd865569242b383c46850d5ec39e4557b2aed197517b078af65d5210c75a5ab5cd47)
(br 94
(k 8 15 0x628315150c097552d2527a4e8544a59574d4f11752428686294b62cb196b2ae59c5acb198b1752ce62cbf39427426a788e51a4394b3a726291e1632d4544529b218a544f13a4394a88f10e50e53bc628c584ea6e3c55114422aa588a8e555c1ca62a722725ac2fc9d545a30c52a25f486a424c8fe15733eb98628c5aa2b38609350c526a5a48b12526a3f85c53567cd389aafe26a315736ac2965ccaba6a5b49e89a8a5a4a4f49d13526e3c42969291e608274aba6a4f418a4ca72728bd96b14b2d659d8b545bf1ac4d44549a87300f64ca2a4d49298a4b87897f11a3f93a13a5d45948a89caea2749298a4d427a4caa26c85455712e6094e09e90d58c4e9361ca3056d1ab09eb4eb196b0f15ed510b1a6e0c14dc4e8c721aba8749e241d3500fc7b29c26e358a71fc2a235826e9a916748de629760e55041755ed2143439463a7a10d2c24c85857517f3022fabd9512659545547)
(k 9 15 0xc50608c52746ea6a3484949d0c54d4c9023c344712746c94e304494bb23459c182d198b29c26a3159f6ac5d8545251ba43478b4e2a255cb492165ca50a89ba2d218e1924eaa29284957b05d5474859743452c62c62d5131c664b197524a868628dd16218a46ac28a8a21573044d4b689b04ea4a6496a1928a8b68b194b4d50d0b511516a3056d0ba9392853503058b2ce4e85098ea89ba0b13bca893508d29654477b4e0bf27426a4796aca9ca4386e8b996705ab4ab19514f49281ca62a968686e830ab19de2d6a8a7a1b21cabd9754345d1392a214b2e6d1a2a0c71ca3154b49445490a1abe811e728c55f45444dcc53742d432e5a8dd4e53d1150c54850d5941cab99670ef58c58c694c2ace0fe72aa2316be98d5ecba9572e65e49ea2a15118b52c9d0bd8ba98aa5afa2a29ea4a2c60e552c9eaf65d50d69c634544dd0bea8e0c72746eaa28a82ce5ac9d5443957d4946644e86e86ca2ab193916b2cea8a7a0394b316a16e4eaf6a382d4c493631563062ac609d5ed474850d6545ec5eca8a7a068cd598e5ec9d5452505fcc56aca88868bfafa151374beb2aa38664b189d182bd9514f5155c499)))
(br 119
(k 8 12 0xad9630948c1524a083d8b70b731539063a722ea4e8c14a4728315ab27460a52bfa969286396109293aa584c8b08c72f53945431c31d6109b0fe29cf12e212519f5fd4b16e94a6abb82dc274f12a2bd86549d1e25852105ead29e8314bfa9a5845e85345ec8f3045e98e8a8bd81622dd291e2bda9a72a8e1251ca1ca684cba7216a39460aba92892a6acfaee19f18e9c9212d218a33ed38fe15173d475cc4d41755353967d5b19f0e96545b8bd34e0614beb3e478b74e4e505d4bd3a53558d37)
(br 191
(br 95
(k 8 14 0x2f623c4da4a2da468abafa1a52917d2f44dc6ad7d5341a133a6552955d35314534dd07f19917768ce199b55c16770cbd8fe2fa66431418ace9994952955dbf356ae8654c517a5f51504a4ad9633153902755d0c54e4b4b7e9b84d52913219926a94b7e04e932df9baab96a024a4ea6e4354d6245842c6a693959cabaf61575345ea6a6c807f59d7b17b09d29662a520b153404ea6a3fb7eab826a3faae9ba4a1bf59c2c6dfaae9c91e1692ae16959d8b2c639e55c936fcd595b0574b19571449d16226a5349335656d292dce5)
(br 55
(k 8 14 0x34e67d5b35624a4545a85b4b53744948a98a2aeca88a88aa1a528a22b66ac5a4a584e9371e22ed570d58c15a4e794b62cb1b7e0baa8e869372c218b2748a8c51ca18a39537115434434f12c42d29b8f116922a58d0d294515340e51adbf2b61675ec55d3513526e8c8d33042fa9c8dfaae2720c51fce51822ba4e4b49765d5374941227889d1371e2ab8bd93556c5394741c24a9c8baaf61614e4c68adaea305353a4bd02da9c93a928534b705748d0da3c8e94e41e41663c82cc7919f2ae358f623d2515741c5f41fc2fa665bf55c6b4e49d0ada0e3a42ea55cb1a0e3a54d3c44449a8e90275bf55c6fd37494b53140c51363f8628b36dc19d70c792fade99931525182366478d6abb7e6ac1a22c4d1a9a1692925d57b44427a5d57b3054739529)
(k 9 15 0x1b30b1086929444b551c4e413218a395294447488a8d1ad2a6a8e4b88682f55d22a1ca3a4608bd1155356951c67026a1cda30d64e98a066d390ecc534c2da4d5a30e526acd92622a4d45e97d29ab184e55d15d4948a84e419534c62a6e929351acbd1a32fa0d331434d353c46d4beac6a686284d5a3031539274729356cc3957b1ad296fc4d417adfac666c5b413a94833a6f4437cd37494a49150bd04e5bd315294d5b365c3c416e5352917a728b0a2aa3aae01ad37394bd09d1b25387292917a4a85f40d694a6aab829d5d0e55a53709d2eaa598a17a04e92952c2754d55c574baa6e6284a4b10b48690a2234b109b94d55c9b2f4e523c16255d5d3020d99a6c097509b6d4c499f2ea664c55753727a2f665d4b2642d4264589ca16721a6c94e24a4d45884556115731a58d37157524990e1aba5a426a47aae9483946cad257423d572ea37e55d63534c52dc27a2644a94d36423c62d4d0b14a4e517522a3645d455ce522a4c85a48696a16255c2c569395291150929792c4e51b2a698a22a5745a821abd9caa68bd99709d464993751102f52514d2c6728a76746e8fb05e94d23c2f5611e20ca99d332395a304e91e2ddbd1e41bd2fa4e8a697d394ccb7e35a5262805eb66698d6ce8fb08f16e2ba4c94d12917a534b10ae872a522fa634bd6cca68d662a6e06fd295742f6635bf2b6a685a4be97a37a1ca2746b4a525314264dd59d390529b227218ab39152961354dc9488f332ab9160948bd315390bd2d459c9b9b2b18bd8bd1ba0bba6e9291529a6284dcbd252535355d42d48a85a9152643144a915534d33a47f)))
(br 95
(k 9 14 0x16b2f658c0b75458b0b75ecb1a9a2529c89482dd0d2c62754d6dd6705e9ca22a49418a395392f43747287298a1513147297aa693a14d3146649c9814946649a9632d42f64784d4a491e26a534b71fce54a55716704f5a74e56305449aa0eb99672c6db89a8bd16524a4d45454d3641364d4d1a9a2f5515cc494c68b11bab3963274026ade896cd9a323c5b8fe72aae9b80b5242b1883aa2ca92569dd30d91632ba6349093a3958b5349cb7e09c9ca4781924e8869caa683249d1164c8a69394a4b71fd6706e86296d2f5390bd4d40caa729a98a2ce1772f662a72928469352d413529a499732dc479ca94aae2e60a8a9a5dcb996312622cb71fc0d95ccb18fe33830292b660d991a538e532a5742a23959d644c2995312a68caa6a575bf5cc18adfb4604d93a628634c49852e66285a9d23f84c9291515349366d574ddcf0c4a7258c4344949c8928c693a628b48314b12d29282f4c54e4e523d671291295349b813a47a529a82754d0c8979495371fc39417a478992741fc4d4e9125264274729355353701993147f4949a93a0c526a3f9ca94b7eab82ea9298a2ba4e44d44d492a52ab84d5250ab9672c6948b389497d55cb5a9a6292609b2f64d53956c9d41d9f)
(k 8 13 0x69ad2574394629950bd87f1a6dfad218a908608e50c52c45eabaa682face93a17b234574c539431d254e42342d25a85e8748c12d4a134d3d0b6a4a45424a26c9d1a6a685359b4d418a5b5391714d42f2bea9a3f89291513506296d4e47f2f434c2f47f58c728c11a60fe5eafa1672f258cc51ca78a9a18a0c52c45b49a96a3fa52df8438bea2a0ce97d6cd4b4945acba98908717a788d1a529ab2eab84554b039529444baad241c0c54344349910d1bb2ea72a5288886869a2a74830a5097d315075ec29a182dd9075a42528894d18aaeace2ba29a4a4e522aaba8e11129a16a92831d25574908ae98929a9cace14d3144f46297524ab493556c0c54450d27a0c15d53558c314698a69251fc18aa68bc8d34949ab7e1ca3042e25e5b34959755d37))))))))
(br 177
(br 97
(br 173
(k 9 15 0x14d272bd81ecc72dc18e31225af64785b88f6bc5ec5ed114dc8385c92906257d534bb8535571162721954a54d27a3fb4eb3869c478b74e469d574dc15e4782751509d0fd1953025ece54a54d08f4d5576bcbf0bb89ea6e535070d387eaee9489ea6e1374d4a494d0c89895343a5354a5572fc53453434d4174c4f43f5291da9cb121a532ad3a8218e31286b2a61cc49751896e529535bb072d893b45b48aa722e21bb654b8b322da1cb655754a5350749e22da312396caaea94a9aab888989272076b129cb4e03a5955c53555d3709c857529534c51392827e85a94d17a9ea0e47b3e2226243f43f57d5342723f418d3947f78c67c7eba647b4e1891e20e559c74d9123d7d0f12c29c8cc83c4be91e74a6aab811e7ea8229a584c29654e41613f45f4b523d3d41d8f16105fa724c97d29a0394bf78c312ca8e52eae5a9a05f98a74a6a9483226257d19537667cdf87297572d2953414d30a58b123a4252a6b769c8534cab963325f4654d8a52ba83c54d0de96a948bd3a53523c2fc9e8376ba8bf27a37b4e8389c830a94b7ea68a68dfa724787e83c51921a2f63f5295345753927af18574baa724f44644e4f121a1b95ecab8ae98732a7ea52a6b76b3afe2ea4f422a3f9d205e8ed4e4bab2e27ad38ce13d2ea888df9a74e46ec4549eb4e7491e18e2bcd396e1395d48a813a2bd6126e2e4930de26c6396e272bfaee1e25841b4458c11222d4ed1610f111ea09fa2c22f44dc5fd7d2d53d41cef)
(br 93
(k 9 13 0xb914d29c1674e4b955c4dc534a48aba525893d04da520dfbc66ed4d13905f0eea68aeb383a49e87493d4a54909abc633ee5aae9b8febf80f65fc4a9fab3841c2fb5e20e0f641c5f67d372bc1da2f5650314b29fa13a4dd1529c654b293717d3905e88729c29d374d417d294fd26a4545c4b68b8a7ab3818e7e9324d45e9421da3249a89905f2f40ee6089a8dd18ed5ae2748d39152ca4d429cbd08a96529c4d93262aa20b5654435650fd21a5285c89d0a54343f18e648ca2e5650fd2ea4a8b50ad61ccf8ee29c67d374d40a92d23e95a2e40fa568b91dce521c18e7e853a1a07d2b4e52643f49b96914e41c13629cf113a17d5ecd7a6e4345f2f54118906eace28426cc50c51cac4afa0773140a13f4a509b14229d3508d61c6ad951dc5398a3943b05096709b1423b94a242628e569cf101bcfd1b22b4fd15274af63b8990c91b21d22b4a90a7142374fd17c1916dccf8ee29c17c3b9bf11ad79361d86c8c915a264624568e90ad1163f8ee3223125859508d322704cab424f43256d26da74340670feca83fa7ad78284fd15a0fd294f107d142435751dcc75352f)
(br 83
(br 61
(k 8 13 0x18a5f418a948f213d23c1fce781727e9d31fda759c59ca684853926a47aaec78a684ba7a1291baa685986eace9e94b1e41cc55c8f0a593a3647f2557f195292504a6869c9d14d282c790e399a729a6748687892921acb88708763d3d13d0b6b76a6a4234e1824d57f0fd65d4b02a49d15ea69110ed29a60832a4a5a731ea686ca824f4fd59d0f1152ca1852fa7e9152ca9c817adfb762c232ab9b6663d3509ab1e17d2ea5b53969d4b27a1676fc04eafa7e826595455d369c37e32a25dd323c655a763c1e2c296111569dab54432ad998f38e1b21b25287eaead3a8211518a2643446c4c54e49d05fdbb35639865462b1218a254d9275610a108f12e54431e3659514a3c98a78863cbf8d48ba915356c4b4e548c88953641cc3246c8991fc4b93a2bd0d5352f)
(br 77
(k 7 13 0x88a1e3bc52c21e4ca2214b43cfd29abf82727e97e43c18a5e4a6a1e5fc13aa697eba822a534992fc87a42ab8a894126a4f4a68f26c8768bd2f213261d0d18a548264d90b92225fc9d0628b921a6c8a63f8314a90ad2749b8528bc90d4542644555109d534c569c4312e978282b28a53f41a67eb160863e84855112f534c541c2e4b7)
(br 125
(k 4 5 0x59c9b813c3b2dc5fc9d07629a3997eab88f)
(k 9 17 0x2228695769c2c42746ca6e534a58ab93d1ef3c627ac58a6b3afe19518a398c7a0e4dcaf05ea9614d5d409d61d4d4849ea0e778a68398971829e84c92929a3c834c60a9a1724a51169c534504a69620e62fe3fa7a5b88a8242be93a1fa2f4484c537e94a9a4d5570a08875d43152118f2fe65d3d41d0f01fa3149a9e2278434af17c930fe2e20489fa2647f1fa5a58924259caf12e61d4d0fd5042824f459d511fcb905789773cf114c5d4a093d0bd025d4d2ea2f539314f10314548cab124c8278ca8fe7ea9a5050d02f42fea698a14d17acaa2a4f47f10c9d69c50409d1fda755d3704f49562c27a4349917a27aa6b0e2720bd5d54129a4f5a70b2a724d42fa2f49aa725955727a1952fa594991952f5510ca93d62c2f4f11891953f4b4a1aa6b7e09704e93d2640864e9fa3fb4ed58e6978a683049514d315670b38e99152c290a724d55718712e55c2eaab829aab9a6b391ebf81cd0706e59cab81747316731e27873cdf89e26a4385b8e6ab93a0c541cb384c94d55cd92fc504a48485872fea693d1495dcef0ed2525941da375972feba84b8a9094b4e10ec797f5d431418a4e8a92dc60a4237669cbfacea68608cbaae5353516702744a9a6364fd5d5410ef0dd88897565cb39a64783f59530a5943e88f41c13c608730fd65cb70beb3a5341faa6a1a59d7f4f50f1152ca1b22e42a46c98a9a83f49a8da3c45b85e4b0a2a4c8548be9652640a95f5652f4c54e459c4549a89e8fd1e2b382789727a4d49709e3f4455a76ac13c4e8374991cdbf62c590fd0da264789421da4548f09a9523641cc3793a62aa201326eb4e2f4ca9fa2dc9d0b29fa2f4a90fd3654103793525c6244f0d597f0629ba9c93abe85486289517a6c843c18ae99ab485891353649d58430a654fd0c59fa23d3500fa2c53925c8f15a629e207336410c32ac487d26456952132364654bf9ab6249d4354d4bc3b))))
(br 73
(br 148
(k 8 12 0x395a75345aace16d0b69dab3b4eab89b96706454d26aab9672fdaf09ea0e18a0314fd5f53929a4d5572fc52c34d4d16ab69491ca4e8d35345b4bea6a1755245b53565d571410e92729e90d2ba0caaea5f5574d5370d304ea9a574c541c8f67c3949a829a72aae5f82fd35292534e929626a394175655352caab93d296cb817eaea9ad5afe09eb0e1754d57752416532a9e8594b15dcfd5042da62434da759c4f49099109b72cd396761d4d14d13567c53521023cfd5fd4b79c58469ca6afed582d2594fd52c9e8296ba9da4d4175305114f54905d4b2962162394b29954f45d4953f54165d0f)
(br 166
(br 223
(k 8 14 0x7e962628ed0a50af21e55cb3b1272818274aae1da15a728c159c4849e8e929626c9934c2f6c08d91cd624544c4ace22a3145fc779672a45b4bf85f97f55c685674e459d195f49d07488f2fac286bcb311e26d8b0c296708f1363258b4bc878152c5a5e779da04d4b69829789b2ae43cb30ee6e98e12123c1822bd7f0c5052a727291eb38ef14b0fd15a3953d2428784e4a50fd1362422a47711e2bcc527a18a18ade8ed0a118a23d894d41de2bc8f18a72a5e78823d7f04797f5a4c4823d8f31669d5159c1fa648d91d21fa145690d91ca5faf621e3f57f30a17b3d63757f694b69670549ca3f48aafa2ce1fc63831d8b26d69624624be84c8fd62c2a464ada59d214bd0d)
(k 9 16 0x242c48d90fd3c58b05798a34c8f2fe11e87869cc79353243f4639d24e408f63d910908be23c3fb16ed86259f1a117130a6259f04e8f10af23d8b09d5858f7dc2facfb8e1ca315a76c417b62cfd0c4b125ede93722f6d6b16585b735e2fa0dd544274508f111e7eb165858f17505fb167282fa7e8bdaa2c5991295a750430a1896159f03947f15e47b1efb8869af090afa2426250d6142fd6107e90776c2c2748484f16e4b4bdec58c76dc2f6dd8bd8e91f76258b69d954bc33e478654b29fa77862c9d1e232ab0b1e18a3f4748bf5fc35e5fc8f1e2ab8789c129209b1427e8b29153bd9105757f26d4b062b0e63d2143c604b485c4bdb6a0e932a529151cabe8394a53c4654bf97b435910394b4b3a7057d08f2fe86ada2f65a448486b2a32a684d5a6a08f6ec3146cb2a8aac297bce59c2ce588cf9a7132c482c4c51a257833eab9676441d24858731e1cab391a18a879a630e59c394699da6080fd2c43c98a578c7982b082859112f18ab69671671ba31499090b1e34e63cc2a5e31e614c8aae59d392320fd1216246ca0e0b89fa4d4d90d58e52446299519522a1223152169d894bd8b06cb1e12a24262ace30e1a741c47ace87831e878c3a42c48d94bd6127455cb38d307e8c52745b5572cec7824262a0e578629de13d242c385d490b4ec78728c559d0f18b0c526a615d11ca33e59c3948f0e51fa3149ab16de89c8a90fd21e644c69691cac394129459c47859def169242c7b1631259da76552f3c407f15e2748f047b1e3dace1fb67c2758f0a91b22bc63cbf16d59d8b05f8a915a13a478fe3125b49b69d2f435d3))
(br 76
(k 9 14 0x25e43c2bc978c14dc26c629195745048884bd7d594e50da94a614ca8c518b30a88a5ea895d0b2a5e1915f42e4beacaab85fcc29795f4b2a965753901945289543c5944a8a54bcc703e8a52ca638bbafabc818f65448b2216e5946257d6ad2f62d413f4674ca8dd15117915723d395f4a489c8bfa9252d6119517d4e42fa978caaf64855118d0485e75dd950c11895ddbf524aea6e8a8a88394ca9fa1652a417ed58b2b222ca625793f52f5050d0a08ba5f419731cfd1cab285f43a874aca5a8b29fa0fd434be9ca2fa348504fd1ca3eb520dd2fab89650b5823cb5594d320e88b0209b1a65a8fd1411f2594e52e44bc34eb8843cc7594beb0e5ac5ac2a29796b2ca1fa2e5755c44ddcb0c3aa21fad287e8a91deba823d2f395a7504a508aaa22723f42d46ea0e30e6fd2f2ff09826e5a9de5fc545bf1cc3f420e6eaa2c887e8b50d394a33e75c3f43f58b63c2a4a8b4ea0a5ed595d0a89fa3c42c231cb321a21a509b20c713a599673750f6553d)
(br 58
(k 9 15 0xa89fa4544549e9f22ea2ea9c83952f20e5ad3d3b432e67d57061dd355c3046e8e511e2b45caa297a6a27a16d2d49a841dab5d4ed15a18e6e8e505498e3c4fd50457426e8aaa252414b2bada97d2ea908bf8a59675f4dc98ab695d2ea9c85457d2d69e9da1ca2c24dd1527a7c8be9a915d2e430eae8fd5b43a49c87eada4f4a50d58978bf5b4fd0fd4f4aeb4a0cc8a916e5aa7a0779728796d12f6ac18e7790f65ced1791790e92f209d2547d6adbd0791524bd6d3f57516707f4bc2f287823d8b4bcfd3954169c1fa2da65ced4e41bb584b6b4265cbaa6a4f417e74883a4221e9e9670908788fd4f4ed0448a915a2e5b918b2f2408dfb129aa5ea881da4d48f27a9c84f5352dc2fc2945482fd351cc17e4591a9b84dcbf1153bd773a43b50752427a0f14dd350f1152869d24e443c9e8bf3f44f4254648d91522fc9e85a8a93a4fd41c3327e8e521a1ba4347eb1e4d436472a1e1a75b4b08869355e5e700fd435b775c1fabd9ad69c3f49e90d1ba2fa9ab1ec589a90d5843f49aaf2d5a5ea0b2a067d352caa487e98f2eea09d22ae9094b09b94b2f29a86d4d39fa26e8a9355441b55e4fd26a595414bc16d27a3754141ca5841c1d2ba90d585415dc4d47e97903f53d2f2528ca9794d55105aa7a1ba2b423d8f4d416536ad78c78e7b4ecab163ae69d793f41bd5e4fd435414bdab067c61d2f2345ca6a0cf9774d4e91a730e9ea9220e3f42fd5707e94a1729a831ca526ad5861d352352f18f08f4bcc15441fa3b46ea0e0dd2d4868b698b3f52f1655dc41c5e4b08ba9351352d23658f1fa0ef655a762d2f6ad4174c2921faa088395726ac791e0ed1fa4f4e9141242839de27a4850f65d71)
(k 9 15 0x594a595d069cbf35e65d370c29653f43249ba2a97aa2087ac20e96553745476a922ca3b43a4b2a1a2ea3b4ca89790d15ab282c4c71e225e8694a7ea822c22c269d871514dcb38645414bc33e3f48f13713a7787890d43d970ca96514aa082e5a711e8785282d4434a5654b2a8297b569e87689bb4e2ca8399535e172d390f0e53051105c9ca59417272b4e1caca9da0b932ac398f4d52f06e8c14dc3bc9aaee22241d0f52469cb38fd20e1650fd65472b1e1cad3a5e20ebb89783f5751945442a4fd25417223d2f39591097b0e63c4bc3f50765421a3f41363f48f4f4b510d1fa4a8979cad3a1ea085f89a92f61c26a76b1e2a25242e5355c4272be80f139539292b69da0be9ca9c9fa2725249ba2ad3aae05f93563d5706454163d0714126a52d0f16d26a2725b49aa960479cab68b29791951cab69fa17265472a6aa08c398f1952da455a75452f79c0ba9da37411e5a8953f4b2a828383f4868e526a0c79fa3bd7526ab0a82bb87e93516516532adb9c7023d953b58f01727692a9e91569d5105d4ca9facf9b717503f58b4d59519521a5949aae2c78a89750bc87d5d4ca9fa17d3f45f45ca7a77b4ea0a5ed58a0872ada4d45049ab2a1492825a860a6ab8855c9a91ec784e4639da2ee7e8e50b50479a74dc839da39549137544ef65c87)))))
(br 63
(br 223
(k 9 14 0x16709d62cbe9373b462c9ba6a97aa226e4e5490bea7218e08f4bc74afa9a94906e8ad454768a8a6a9baae2da4f47c8a895d2923247cb2a22a4e44e56d2bac48ae8729a132a11e62a72047a2a52caea724f4b15f5a70454bf9675f44bc6eaca9c85953952c5f4aea7a14b43c4f474a6e59c13a27a9bb2a5f45c8c918b26eb2a5ea8817f5dcc4a6e8a8e527aa49320fd02e5794d4b4a5e1772ce23d7d4e54b05953712f1d226c2c44691e13a234b388f0e65fafa9c81d25ccbfa72be9374d557074aae59c5b49e811a5c8dd13ac59374d44dd6509b0b9272479790b92725b4c51d2bea5ea897a0594c53f43f49c9890fd0b92feae98ab3a965240b997ebc97f1b518ab385f4ca98a09b314ed5b43a5654e4a4823cbf1d29aaae9485f48684d88f52d7f0c698a31a624e517a11e0c51ba9cafa4e8374af31c5a4624d28bfad2d084796934ea8a1a2ba32a5a4952fa5a4b695e2a4c483c848aba2a49c9216141fa2fc4795e27454b2a62825454b1263437abd8d4b826257d1955a4e54a5670c48589da7286c87dcb3ae60d9655cd6242ce728c50b39ba3122f44c89b315395f49d1952da31a242c28ca969625b51ab5f426cb3b166386486c98b26c478ad1d234e11569cb3ae622abe869cbf2fe674c29676958917b2da0bf5ccbe9676245f44d8dd655210ca8e92a4528ad5a50d4bc2f66bc3f5a723c17e5fcb39ca0b123c4e44e44c989234bf1364e8c75f42423a45891e2ce195274b484d9ca628e92fd2955d4d)
(br 233
(k 9 15 0xd39de34e3a45c49a91ecfa6e43c0e697967cc7afa18f5f4bca2a0c7624beada31e4bd654e42e2cf9775242e45e82fcb95c417e4bd711612f5b10c7ae27da6aab83ed8f13d59c18969cc597e3bd3716743c17d26adb97162c395a717d30a18969d1526abc98f0728c569c5f42e447b1e5e9da0b098ac78454992da22a62b4e18f34e31e1dad38ea258455a709d322db936c5b2a97aa216109e9750fd1cac8b3e4783f4ba91e5face11e2dc27247b3e0ed16a8882eeba9da9c9de9b839447a2208f2b44d9fa878be96d1995d59f2ce6393709d1722b44789e90d1bab39b762c1ab32abe9fa4f41ca4e48f0549ca7eada0fd6ac87aead38b39af31e0ad16a7784d59f4dc59d8b6540b53b4728a62fc5d45a936d390e16a13aa88d909d11e7e8d38b526c36462c479fa3685b88f2cebaae21360d93a44e88f0ac31659cc726e1fa4e4b48e55f42d25f4b69ca4d4b91b41f4b387291e0c75e4b39faba97a26e4345942944e88f4f4868a20e516a9e90d2e418e434be9fac493297a8213621e62834d691572ce9c8cf96710f2ced3b127284bcc558411eb38d388f4bc59c644b38b38dd18f2ce62a5e9c8644bf21e18a978c7acec4afa16e0548d9625950bf15a23c4b4bd8b27401cac49fa3a5a731e4787b59c2cec5809b3f42b0965f8654d8b121367e96d1dda70e523d2f4354d)
(k 9 15 0x5f42722657d5fc14169cbf9de14d52c8f43c5940c298abe9fa595390b91390be972bc97a18f3125e5f75c53518f06e4f1b2a5958b05c89e93ac5b1efb82fa5e9da1ef62c18e5caca3169ab2adb872817247b169eb4ea88c485f09d2fc2f6478da8c09516bc2c247b1efb82fd8b18edb8868c491e1895eca897ed3b2a0be91e0b11927e899434bf04e8459322dcbf16123cc56c54d17d1ca17e2f647b5e2f6c7866486af25ccc59a905f88f0a6c5b1e15117a3f4c713d29aa88fd62cba97e32a664770e523daf7dc34a4d57b0a690d5ed912f22fa1ca7787e8b72fc2988b62db70e50b98ee7e85c9512f22a2394ba91efb87285f49d1732fa5e50d3f41ca29a6549e93ac5aa25f847831663afa7e8ba9511ca2e53d3bda75052f16b2960e90b514a2ea252e095a2ea5e9faa085b4bab4e2a21caa091ec7ace5fc1753b59f0628dd5d49ea223c634e778bb9b91324a57f3a44e44445d5393bd4108ab4ea8a6e2e22e44f5290d3a7a26a18a94a960c495a8680b16b57531256a52a09fa8780e95d4ed4a467cb298f4e42e418aba82d57f3a5294d409aaea76bc63e61954d5e35fd3755d97)))
(k 8 13 0x31d6b0674dcbf87ea0e18e1828aae24d59f2a20baa7a4d59f5044a417a252729faa088688693925d8f59c838b28b89654542cec79fa3122e44a575094afe74a6aab91e04a46eaeaa481167eaea4349aa82589210315292f20baa5247a827ea962e25949482d4394ad142948990a53654116511e8385c5a725288a7a8789e93912e272ab90715728252d910ca8ba8e94a55727a52d7f16d27a1faa08a493d16726ea0b2a282b884dd4164416d3b47e93555ca58839391ca3f5414a59f0e78b894167c9aa6e5fcef0504ed41c5049e9fa09527a7eb2a27a1074f42844a9fa435412642925892105c89b3f488a7ab8827a76a0e27a888a582c49b504fd4a50f15d97))))))
(br 158
(br 104
(k 7 12 0x306595692425742142d4c10b696609b2d416ac197d484af15123c778bf60cbe9826aac22ca5f460c8f17f2cc2da2dcb34fc252d697d59d391652c21b22fa2feb29952d5810c0b06594bea7217f2d46a85ba7e306b3aba888858d305bb5e3e90d053ac259ad62da0b29615ed992da1732c2bd853adab4a821ca14ac58c185792629c6391e1aa394b35452f)
(br 108
(k 7 10 0x16a6a93505face1992a26aa5ea081deae8b49611de5a9aa77aea978ad1d258417ebd8ef0b7544d550416e5d47d14e2d44fc5b84fd0d2ce538c688b062ba19162c8694e7793f25e43cb396a16a5aca50b525e5ad350b55057104aaba20e4bcb293529c1aad896112f1aab384a8fa13620c26c4e96e2fce902dca74bcb3504bd)
(k 9 14 0x498c131659c0c64984992a1065895e10f11abd8c115ec19953f49a9661672bcbb57423c5d8bf046982878948bb3f4ed07e9510932fcc112e17e2ba908b39fa5d82ced0aba544544caa1e11a16b655511de42d2115109f96760cb2aba7e95e4c84c85e96b32a57859d750bd4bc1832dd2f2d63bd690ba92f2dd0f3954108592f1d43326e4a093f60cca92606363c26c4089327e42d8308f2162b642c9b126ca8f21364fcbb08f05f6a4852c2ae96910725e4d83d8ae9411d49482bd392d246ada2c24e4b48909322c25cc6c4b29a9575293f49a9661d2136574a12ce1412ba15e4fc9362cb38bb5b4bf2d42725848f0d7aea1293f5756bd652e2ae860c4e4beb3e5848f17e76819f35eba91e2dce91754454109c9da2ea4e4a92163f42725e8b505747b60cfd2bc1fc7e90b2fd670b88d39953bc5bb2e07796a26a608b761d610ae8d396a0a569cba9dac1861cb50a534e7695d5c4fd0c889924c5997560cbe9da5043bc1522ea2a92626c8f1972fa3d96a88a1e5ac19561ca10a12945e81523c5bd1faca8ca9854d4ed19917a16ab48778be97517a9a9e214a1d29aaa2a0a5e6384d4fd21a17d2c22ce2ea5850f17d2c2bf91e33e63cbf96716d6e4b0a0ead96a2fe19f23c2cc538be97123d670ad9d2778b8a1e4c82b6479615f4b890f0478be9616555b41cb561c2643f45aa7eb582fe9b99f30e7e89f8bd5ac0af6bcbfa6e2d69faca5c55d012e2f56941c17a362c3a0e5ad9f23c65462d071752c2b395e15a2d4c7849b0e7786a8c7ac21aa8882d421c5e9cad89610b51ca2f57541d0f504d3)))
(br 154
(k 8 14 0x5d4d317ed38b704e4e92d6cf8b72eaa094b01762a4bf3b4e91750d599717aba8638b73bc3645a97e748d5505371610ba95d2cc5e8b897f17f2eabc8bfaba7ea965450f03656529c5c453af21cd5d429c871812f25e9da06a579624b081cd6fd8b625bd69cc281e24398eca86397a15a17a189654b88bd5ecc505c4fd17a2b58b0bd5e4d929d510bc8fa5b478856aa21361cc544bab4e7690d15143c9310d2ec2145d8498bb5d40bd1fc830ed17abcaa2d598e0a72ea5e8ad3646aa829782724a4c723c1dab69712d62e25b4fb2fc23c5f89490f17e568cb94e32eb5816b67c8f31c628d53b417e655a132e7daea0b51363ed7f073478b0e5acb50c298e768fb23c654136544c71523042721b4ba95126c509767682345697d1fcfb2fce90c98648d095131587062aa2ca94e2d42f42ead38b0975655a1185544ed4bd57)
(br 160
(k 8 13 0xb70df92656cd313f0d359d4b10f04d95e2ec9104db1243c779b24a835e5788f5ec11e59caf2ca2ec912c4126c58a109311e5a87d9b22ecb397e2ea52c2eac59b20d32c45f92f35421c2a2838bf25e478fb2b42b49c8d30c79872c44bd4b2ee6aafa16216718f2ce4290e0fe58a0e0b12b49782cec1afa2f6d3a7268b1e4fcb390f25e13f2c42dc7913f2ce2b4bf60cca82cc579622fcbd3556d0c1a7e5dc62cb996d5d4b38778af0fe58823cb39a25faf617e5a8509b29c8d78bb9de13611e698698bf3bd9f04a95e2cc4d8d343d07574e50e51391ca2fd6d2ca0748b32d5752ca1deae99217606d2ec25e23cbf2d4489366a8152b396523c59cb6859cc191e43d752ca8882b49caca2da59c1ec498bb356d382cc9b1dec184797abaa5e09b0be9372a49c9deba9d2639da0b598e2d443c62469b2a788b2aa2748342479a630634d3f2a288817aca9e2195624639520d55a56d4bd0d)
(br 156
(k 9 15 0x1364784d89333ebc8bb2fc644b14dc0f2484af15116e5face0af18ac18b10c18b55b45b97e9f855cd118332a6a8bd1371322962fd2917a30652c58ada0c396aa59575f56503425957b264689621a64382d47d96711e284d517a5faba728655a70bf0af60cd517a0c529c6a8b38bf1aa5aa521e515a314b50b55e47d856c4cb2a60d9905a557654a59836d43a42fe5e45fa42ab93f29694aca12934c5e85e92931425e6a8870d5222c18b393f2969496a02fd8917eab8a1654d512f162888ad93f4a5790d51212965a9195949906aaae7db0a0d518e97817a9798a32a18a31c5fa525a8fb19114e18e3f824cc72fc35463a5e4caae183264314a70a761d4b5f41792ca5f8b14dcbf8cf9835dc354698354a11f65f8874fc6fc67cd2ab60c71aa88b060c19aa5f8b1624beaceae9fa2962c42da545834bc5f4b695127e5d8498830b39322343ec749361fa2043c9265d83695d04cafa5d4ae9262ae4789795712623d652d4bf026cb08c69789489b1323f8978748489624796616d2ea59477a9612e588b68624b297d12ea5b0609b2a4b0b2a2f52f29cc51571795945b447860ca889b5b52f2cc2babd82a460adaab97e68859cb699555c59c1322f4a52ca5b5572fc1752ca7489318abb9de2da17ab28b69752caa58ca9655452f31ced)
(k 9 14 0x1952f232e86aca086b2a5f4b5029cc55f4394395951a2b2afe05dafeb297e9485e4c52ba062cc8b0e9798f5945f4315712caae9fa2ea21e0a75fcb38bf2f261cfd58418e7e8c50599fabf8624c10af34c1a64787f14e2fcfd59d5d2ca94a960af17e0d9444b8b067e8ab81aab496d55d0d0a90568c15d56d3b416aca8fb1667690b2f23ec34c5e8c7995314a70d305a98a34db50588bf29c5e5ab625855842ea4399f2ce60c2d4bf5b4644376bb9af55cc98be2dd791f6b29fa069a1a888c516e0c51a65b42fc4a8b16249118343c26c698bf2d4d519531652cb39e71672961a7312b399329dbf0bf97e2cc5bb56087162578bf03c8be162578b717e6a85785894e6285f982c19faaea529f830a5f5932c2c18b0a421762aeb288694e1575f4b28d3b12df97e0fb5f4b295d0c19653f5213bc31e7e9612ca6245f4d28d52ca88a9617a2ca614c90c90d55f45acca8cab22615652643241423198a0c39925f5851a9594990608a929c2dabe9612ec304d516d2ca5f4c73b5114bd51))))))
(br 151
(k 9 15 0x1512425e4a48abb120baa7230e908e5524a38b096762cb097d1ba408728a96e5513b42f29c8cbaae9a8b49671872a25d54750461ca885e5950c75242e5250e50b523d7d17262a72ab8a89a1139242c4a9614b2c29c94927a588a89493240a75ecc585ece565d4b0c759d4169c0274a758463b0e67d490cb86e8cb9dacaaa219f6542a2c5b2ea4ad60d8b1665c505a770c2e463b0eb38a88d09754d432ebe8c752461c7285c97d5442ea394ed525a7072a922a21daa4a2232e9ab2aab879c72b0e0e52e462d0d65c36662ca719d3165059769d4b21c26a374c11fa1353047e94752c1923045ecc3a969a93d28e8a92106e8c506eb325aca5b164e812e274c93f4332b597b2ae929720d1a8e2ed872d659cc598ea8ae20be83f48f61c72afa584c54e4baaae4f41babe8c72ea2e203591ec79975f4c50cb9a318abe85d9c758461ccb8728a96e4bcb16b58314a098b2e463acea88395511870feb2825c4e9752e4b48beafe5383165caca1725a472861c7289d4e4a898abeb2ea581fa17272ad21ca2e4baaa2a083957d2ea9ea8e5e85b8929153042965798a2ce15e52cab85ed671fdbf1570bdb7ea59260deaf6b494951ce50b9a725445e54b0d09ca2a29c9492f2ab82e6ba94b624bcb164e89096917f2d2a583151551d61047af606091ebd9872ae18b3b46eace2ce2bc59c2f48f5447f6fc14259c772ec182325152cea398e0c93f45a45a5bf1fc18a5483152107b454c92d25d8b48b48b4b7ebdace15e13a3942d2d09796fd7f072b7ec59750fd61d4b17b0bc9fa394baa9615e0ba9922f4a13f4624a90d1152294e55a5474354d)
(br 163
(k 8 14 0x6b5db23d7508f6ed9f19203798abcafe94815262a5231d4d0172228c93f5295745343c58f5444540478e53f569504bd1690cf9695f4b090d4554d16905d4ad5a4f10b743467c1fd7f0579425ab527146148f3321872eabfaf22dc5fc5799206647f2f6bface07f15ebe9071bb17d5e4a691ecfad20be8fe1165348f67d57314fd4a4b1073d7b5c41de7ea8221a0e5435793121694343059f2bc3f418ab0a2a3c41cab4975062ad2324315793f50d5fc376c38be88f2f23c57b17d1e2bf9dea6a960fd5c43045fca911ea681faca8ea2f45d467cb52fe94aba16131e5fd7117d2c2a6a2a16741c15a728c10c117a639611e2a682eacf96a5fd295a53d)
(br 171
(k 9 15 0x2ea48472888a2a0deafa24a3152966cb49150fe3f4b10c522a32a68cfd485bf08c9e22ea94ab6a684a57d09498a6154d10e062b2e4a57d092afa62472af21ca56cc28628e5734394fd534b102845898ac48ca9da5348aa429c8cb860b324a41cad98ad872b9aa69629a82724d57d2f4c483f837669acebe8bc9a33c54d05a9351cac4869ad22e5251ca4d49097acb97117129a06291a3954d2e278ab6a58584ad0bd09d67c69c628f159c18a5ea429c8bc96714e31418a7e8b395a78a9a2325d49083c55b15b2c4455215f441c788be8f167c2fa6294d0928e521ca69e2b38628315951f67694d22a90a721ca65c17a729629a91ec7812966d4d1badf8534bd252252535bf04d5716ec22d672ea47818a3c4bd17b535bf0b8b2ecf8cbaea3f96226a37e65c6fcd31720e533adf8614b165d3926abe9611793123425e40c51cab493934cc4b7e478495a137e78a9a1155f478ae2a5afe18a1791db30e5e57d315291ba342272394f10629525d5291baa6863d2516a5940f13f4c913a2b45ea9a3946e86e8e519531a172305294d4a8894a9aba90e0a6ace2e5a733608f0bfb3a314a766cbbbce07291e2f278a9a13a304bd6fc09d5f49a97acba960b514aca8c122a1826e86e8f10bd8bd99b3126550716e62a52a6a42878395352a233e9c83b45ea72545a70568b73940c532a9c94b26a21c18a9c9512f41fc1916f5792d2488e9b3ea69ca4785e462a725c4a488a9250bfa966288a8c567d4d0fd24a4d4b8b321cd18a9c8dfa920d3b7abc9812725242f2d085e47f6fd9f534e50dd322a893abe8292ca8c798a5397f0caaea4e4a4aeeb082924598a5d415b315755349a86f4d298a1fa4859f08d1951772ce9286559f534c54e4315490336478ad4e4ba98a9a93a0ad5d41024ea72524b54a4bf)
(br 179
(k 9 15 0x37263c5f9111f2594088972cf98f69c7883f4af03d99915e928629fa17ebbb3e94ab634e3c46ec67d894a41252f57d17b3360af6ed9f17e94ad21a72e4889950ed0ed13a3042e45b8c12d5296255d078b1e14a10f17e5ca4ab8aa29e82ea394fd20e2dcbb083832ac39fa4455d1294e59f56c5d47e97b0ad04957b2ead38f60fd62c1e443b66478d9a0e32e3956b43c1fa7885acd9b0e1ca1fab5b86dc8dd0f131665dcf63d515040f9624a0a4a4e44f413a29d2565d0f17d2825f8be96519767c872fe1a75049097f072a8231c2fe2fc478c56fccbafa13d32ebe8d3a8278a7218e69c5f856da719f37e272d3afa5948f17d5fd252f413d23cfd5c54b10d19b17a948dd18e1fa17a3146ea0e2dc1bf73d293148c965684c8af60f1684639295d5211bf13a6f423d872f6046ab66281fcad01ac7f2bcbf91e729e22ca5d4cf8cf83b4bcb3e61d9b17d1756e57b3152902f5bf2bc2b63a83c55b2959f31d3908684358710d1073c57b0c715211e2dd1962caf6fc1c33c46e8c730ecd97b43c1fa7890d63d510dda1e069926078b3e588fe0728fecfb16478b774c6385fc83b0e67c638162479e24a4638fe19f2bc5fd870838fd1ca5788f34c5b8c70b72fe31c2b4628fd67c7f62c18a394529e205b95e34da143415e62a5225208f394a897e3c5b90af1254a41ca479e2588568a531d7b6fd690d397543c2f63f43c5695fc17f242868c72bc7b151078ad24e43c98a33e5a40c52bd7b1ace518e18a2b4538688489ca234af17a698484c515a19b5e4c597a3f91edf8578789a767d5b52d4d)
(k 8 13 0xcf9212ea30443a920f167467c50869c531292dcb117e9cab614213509d5f53924a5e97139e04eafa9c89ca4a5c57f52c2fc2f45ca7a0bf27ac7aa216531ea68c7a7a9084942ea7788f0b53bd8731e67d790a6b0e045a9a7889a91e4795ea69774a59f315392c412967c57a722a24e58f2fc2fa16a2f52961d3d56d070bb8a72ec0b2b2ac3a9a0ba9827683b48f16eca94d525210fd0b91caa08548c90b919292b161694942825f4b92d29c9212f417a5c5bb01fa338d6d589c92517a4459769d7705989d1f224a64b121fa4e57d0b50ae9793568a8c54447eae23425e453823df708f21a2f23cb3624a4e5a76ac2d24e4bc9893c4394324fd15286b7ea68bb87e84ea7213aa68fe304304a72f57f52d0f))))))))))))))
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
(vacF 135)
(brp 125
(up
(br 142
(br 162
(br 180
(br 163
(k 8 13 0x37c2442449b2dcb303caee7c8146614790951026156f0bc91661422cc2b564296e75812a29c5b9421d6628b928c0ba4a85995a548c89e930259cb530c05359d30a4a9125b8b516603c96612a614892dc306a69de5184a865cc292a0b7214b92246284a8a32cc5a9be6a86cc8b0f25695ab385696e5cc5cc8b2145e4ce8e24ab3221222dc108f08b214b09f21a50b746ca895615a5bcb30950b990e5bc6dcb7af2429165485b8ad18a15a2dc951c12d4f70214549422f25344592a5b85495a758458b315670c66d6f02f94f2442ac9510a1522b46a912bd8614b0b2ac1843ae66f99e0cf6ac7b8568ab14e59d9908716e2b44d8a314e16e0652dc8915614e13623c5396e2ac796646642f65b9f2a890a16e2e6614d29ee33a66d515bccd)
(k 9 14 0xa7214a909110a1b45495a354bb077aee1be29d671ee6283665796f59cc30cd053ccb9766295e0fe1772e61bcc506b30caf59c1be6282856730ca701bcbb1be2e54f0509762e4598cd5ccf70cdb2e1de29c1f264c6695614e31976bb85bc244d52ec2bc5d8b30f2628b799a2e4f708518a30c06f314bb17218a322584ceade6195e0cd1725786a8c52cc558a737d67684810bb9aa314314758cf166224ad0a311233465cc5204322322614b0979655b730c1ab26d4d0bb3260cd21c86b5615a2a466bce32619e26c5db5657aee5bc3542fe5dcb79aa448568b9142254cf0e5ade66ce39772cc136245af1ab5dc356448b327c5cb667b9975cc16a568654a916a6184a8ad16a6a81a4599221ed731862b45a9714245dcb98a31863c98a0628f2b0851aee5c8628ad1020af714d99975cc3147587b1ab5cc2248695a0bb3151b5dc33a644568c212a29c674c515af489487938243415e2ed9d3e57932aa690a19b0c59ab674c9b4211630dc56556f59cb70848bfaa20af5bc54485212585b72dc424538dd336cb85584488d9c65bccb96e29c1ba2b4438b72ec5e4b99970bb16e65d99334af5dc5445081c5772dc5445b9772cc2c2b799a052577244668bb9465b8b90b915a5d9aa04394635456976334dd3dd6b))
(br 200
(k 8 13 0x16e68aca5ccb88eb2ee6146e9321512c2274b30b533cb9067ace59529051c5bac26885b99e28e59c5b9aa84851ceb16e5342f25d84e8948ab51c2745c8792dcb3354354b09792ca5cc10a4a81d6bc94d2547917112a594b52dc2145a9da0b39612de6a88d37c758b551ccf22c5c416a67ac21612a267b72068a9a33c4888d0f219e2b485535e90d9b7aedace1a2b2a522ce1a25d8eb0f4ace59813a2b45aac2b8833cb5594b71734d41d633d6f17f594b98b985badeb0a8e848b8876816eec9d66f5470d516a2b57130ab38b88b3b0609116a67866d7f3ad475840b396ec999e0b759ca39d614e29e5cdb52ce51cdd5959970c0dd264a69862de1ba578b73445c8bc8438b705c96e578f215a2850933d0d)
(br 165
(k 7 10 0x19e15a6845c9ee0df71c61a8ec083dd815dc31468da15c5571715bc0af5dc33c599eea487e8ad0c515a30d355c419e3ad8b2eec094d59430c3743ddb320429ced029cc313609b13e6f8cf3ad8302a59d1b914ec28d89a36646658160db351d61)
(br 210
(k 9 16 0x2dcb59995941fab38d0aca5dc0cd1da2b4890ed265670650ed224264ce8f2abb324a4a68668b78b78c533ab3932534f96045cc3147c86f8c31760c5284b71aa3747b8a76156b0b796e1ba7bacaa481c46a8f227c768869675bc085664318c98f6bb82157759c2d44c8b98f2b28264428a915ab38332ec9322b43263d8bb5dd5702a4790da4c85d90a2b5653b45dcb997b1522d429c796642150959cb78bb99f186ab8d997b53d470428f29a99e0f22b451cca93a32a4584e8a1076885664848a97742dc284cf18a15e68916b3866833468ace51c8b594eb1953420cd18a5b8cc99ebb84287159c33462ad67caf218a2b4c9851d7f306b285e4af17929c2b415abcb2a534b70678f95e5470568a75e4ed59c15a39a5e5952dcc18c097f2f2a3ade1493324687b8a7199654c69ba0d118a4c829cc519a429f2b5aa20a95e48494907e8d559c1ba534bb186a7861862b36ab8de176524539991671ee1ee2f2abade2a24f9661327cad6142334628b79673ac7c94d16f2ce3ac7c94d6ac30c678f929a5387e9672ca535772dc1ba4c8ad0793f40b533c6ea9e55cd54d571)
(k 9 16 0x3325e42d66e9a22e48716b0b7966bc94929c59ceb0b90848b9314b33dc0af3ac1dc4394714e7c96a16b55c4394708d8af3e4544b894920430acca8e66851d0916b2525241bd6f1725994d3148d37c3ac316b588528e7c94d0c51aa1d62de6ad772048d8598bb9f25bc2de629d6a3ac208b3ac51c08b225473ac13622d473e4cd07c98a2ee1772247cace8d8758f90b09125e4cd51c796e41792922056f17951cc50a71a20992c24e98a7c96a0a894659889059c7f28e758408b5a36302a39f2629425b8b08bbaae59c5bc2a42bc548f2dc85c4688a9584584b8ace5a8a10488a916abba362f20318e2848a92f25a8435791723295a5b83325bd792a2b3822d830a916abb822cb73ac08b2dceb54461467d7f30214e2cd776cd6151ccf07c8c30f91775ad6729ac08b287cad6a487158106544a99e3e5790c0b8a614caa925c5570c28c299e3e5792e2b385c4c503c96e356d9af24a54d2842f2bb8f719301c442af23c92929267aca19f1e451c334a38f267833e5daee2dc37c5ba8e7cac20b70c53e561252a6b9a15e1da438d507b857ace50961028cc51aa334b71614d4792cc0f222ca9050932214569762f26645e5672ca332152c0879585470792c2181654b8aae2bd350af0bb55c5e4cc97113264cbbaf2604b8ace2e25dd570b918a2bc3345c8c521abbac23c8668a910a2645e4c097159c14e4397755c62c578578a95dd61194b733c2dc2f25bace2c20af2cc79314089584b885dd572c226c652dccd3e5b906a8d15dc4a42b5992f25245e4b29611a222d471614d45c42361e47b5dc15e5dd792e2b384c8a70875dc3163c8a922d6107b13222c2bc4c857aee55aca5b99e19d04296ebc97159c5e44a85b8cf314ceaae28e1163145789b2dc31626cb727437c578b710e68ac27c96a3325aca681662a45d8cd75415e21d6719a68b3233219eb3a121772bc4d4cf3e5610b58d121c19ab08d52cd4937573)))))
(br 168
(br 106
(k 8 13 0xc78cd30c14738cbd19a31e332b59767b82fee2ade59ca3b560916645eb22d28c89222b4bb10a22c3164399add851851b8a2ec30c30d6f16151dab04d8ad2ec4a8a36458f2dc10e5bc5bc56b162de51c9b2dc0b7254852e25c9be0d28f216f5ad912dc51c5bc5699a32e28c2547919a2de7e9be2ed692cc2cec79470b316728e0b759db5316c8af21ee59c30c598bb20412a4285d8f22e2448b32dc6542c2ca9a57a41e5d551d6953418f0332d288731e488ad5acb7b225d9ee6e822cc896e2b4332ab8b715f4d4bb02d2c6972428254b715a489be2ce15a285570691222245c4790429de2b5692dc5241562b56966547334cf)
(br 154
(k 6 7 0x913742b4cf0cf2e5912be629226ead615728cb91875ad3118a4eb1638c7c8eb0851e45eb7217ac8833ca937561)
(br 178
(k 7 10 0x5c9861d6534d10688cf2b45e85d9ba16930c6ea362ac5691131a6792a548b585b97a2a5891328d811a628922656f0519ba645614244244485e94e0bd225910f22c246c559525d9ba0df2545d85c82dc892b5990479da2ac2d23c8ab444a39672a4cf214214a69610b09526882b58f0b7ad288ae215a3742dcd28ad04a95a214dd224b4b320951692a446a220b7224fd0b718b2ac850fd187235b5524cd)
(k 9 14 0x374224fd17913a7782b4889223f48709d2e41bab58a38f70c33f54d1bab3b220cf1bad782f6c896ea6abe04247f2dcc30dd31a67ad28d813a21caf344b48c699e2f2524c395f0dd5a4cd38c32e3dcabad20b76f41fa625bd644c38cb8b90b93f56959c15730e6acb75343122e4b70cd4456957c19a2cd6904e986988669f214e19a7b9bab5b161ba30c3e463cdd13a518fd19731660c619d613119e374af05b9f24c46eb1603c99a5b8bc99e75b3657c15a6c5cb37a15a4e815a4e9d68485b82dcc34c4fd64430c5e830db9136374a90c342430cfd18f16b35666d790b759ccd5a56f05384395e1872deb596f2ce718ab29c2dec78539915acf705e91b13eb58ab222579766e85842dc890b71ec55ad215e2ac2acbb3745ac558bb14e1020a755cbd840ad2328792dcf933459cab97b1572223b58b056ac211e2bc4a8ad46c2bce31545c8548ad05695e1915ec254569495a4abb165b8b496f51c89057c62d692ce4a96e15276b1a6790aca837c51a8e2dc0b763451b4ab595f0a114d16e578df59c2ec618cf55c0ba4a82f4b698d292ca9220b387b19e5b95e16e33cdf215690cf1ee59c33cb716716e166b59561f25c85b8a70d596e7580f2d58a72dcf92758b051cf9274b487156919e428754409221d65a47c8a333416ee296b18f3e46e8cf2159d033c5995e37433d8b09d3ad9b02dca393a758dd61c122334c596e5ac59cc58c596d2045cb1e0791bc519be19e3e475af2b4b2a0a316b3565796e1221e4c30a30ad5a4b30a71ee2bcdd16b03c95e2d24d96e7c84c885122678244b707919a6f851cdf03cb565b93a75b4ab78c3875a8e16b28e3f82dcf928c09d28d473ac7908512218f214f91d6dc86b4c18bd2443c8204cd15719e1672ecab9f242b8a045902668ab8cf059caf2ecf92145ac5e98f07920491655690790f7204dd584c5))))
(br 180
(br 90
(k 9 15 0x1be30c1662bcf70b787b9732c2c6b8a19a2bc53929694b2b1e4085dccba36585110bb18633c5acab1c62e433e366445ab6541ee55cb3b1e5ad8d5854f17714e0e223c6a9773dc6545bc694caabed581565858b6546aaee2ca116585ab1615cdb316f08d8d555d9508b57c2bc5585599e35577714b70c1b4a33ab28d28389a51fab286ab2a2a8bd9a52f2654c18cc8bbb3a654d2aca518655832cab9ad616e354478b79870b755d1b14e05b97767453961124af0af9b72dcc38c6862b4aab91688a9215f69415e2dd5f6cc2be525a51c1292b29615ac29cb08d563d3d1d511b2de60428d6b2ee0810e2c48bb98f2d6d9ac2189332b7a62e28a48a4894949355d50f91162922f42f5293dc17ab082045eb3694a1233c598a366c6259f0a35846754917a8db8ab693d05e4b730c6a85e45692a17922ca933c16d1e45c85c8795cc40b3211e27c5b8a72f437c5b8b31ba2da6cccf2a56101732159922ccf17a988b08e31aa2da518b08d55cd4965433c6242d6f4b9ab78e31990678c35bca94c40cf1aacdb323365ad6f0b719e8da9216e6246285cc6290a1c4cf17a17a6aa52d286785ccc8baa33aa4ade1896cc61d4946c33d9959547)
(k 9 15 0xc51862043158f05192a1be16e16e5e9d633cc502cc4a9465b8cf0c515a166cc86d37cd551caf8c78c79aa3aac282dc5e8c316609115aeaada6a82cca30b32441be598cf434c551c15ac78679aa0f633cc553d610c795f12ac285eaca9e84283892a1462bc598b79612ac2be5ac599572dcc394746cc50b7026c892dc628b337c2dc619460d996b244589ee1125b9766aa920948dd51ca498d18d292618578a78b70ab116a399e2f48565428e236c79860a751cbd0116a3a1a678bd21409491b2148b51c8882dd1b1724a4c3255850b71470b7194ad086a8e0ab25456a22678bd029c852ec679bab295203ad4715e534152a48b9252c292a0ea29a53cab9472f4568b9594c3044a92095112a3a9a2ec224534b31472e4df354fd0a3957594cc832a448c516b6154f026d856cd47584204b08c2a8e9e8585470f72054d0868ab61438d650c29a5434cca8e52c0bd0ad1462ac81654c2a9e17a61419e26d9530ad9a8eb08849990b719e2ecd50a394e1775ac4095e718224225091476ac2d66f8a7366c3b2a2d651d85585490718d08a762c714ea82dc578a76cd95585870678bb35471b56a690a16b434b08c39770f92b4bb5c4890f26ab1623c2247cac25b82ec2dcf70c52ad8b1c62ce5ed612054d1d91a166429c7b842b32b586cd9530ab08bb8f714e71a920d52ca2bd110ab9be1c6354f72054b1951ee35412a162b2956355990bd30a1aa448a90df04594e2b44d9852145247c98531416e5e9aad9ac216110ac282dc67ac26a8c298a0b71366f8a76550d51dbd0d58675655ec615a52c2a38b28c296557c109224d530a2221cd6856b5957b0e396e55c604d09ee19b306458f72126054769549051cad6142e665c64cc199731e30da919d62cc08e22b5650b33553d5bccd))
(k 9 19 0x4f418b6f4cf13a1ee275492eeb783e4c51860e2b36678cc9873e48f0a49d63e49d58408b5847192933c19edf8af14238ceb033d6151c9a9f2a585acaf99f0b096b3dc2d6598cf51d7b5245854f05b9f24f470c3dc694af96eb7a92c689e8b594d2c2a4b021712c22d4f90b70b54447685088d1872363dcb523c5dc274611aa5da923725946954d02d5112c2dca7a34a2d4b0a92c0832a615cf29eb0823c5db0a6346a86ab4a0bb614d291a2c263429c354b0b6a255952d42c2a39112d66ea92ccaae1713e42bcd98bb83758713a538af44429ced5240ed6e45aaca16151cf9292c0888863ca90c09b351d85076b7237444aca355610b2a223b5496654b334534a48a48112a3af6a696e04e82849d61cd2a62534c30618d52ee4a8a7614d289d0c32844c44e8a72ee5aa922e29a9650d50d56954d2dc2745c8534b3354df55c2da2daa398609d2da594a69865385c8d537d4b3f419ea78b2a7a0b5965685475240c52ca598cf51c9eb022ca51c0bd5dcb50c32ee19e5a8e69993ad950cab3e5dc2f4cc9d6c485a8dd1d6b686e8b719130e75a86b082d46e8679d6a398502d4618bd12a7596eafa7a1ba594d28314eb023d5f2ca618af97733cb52dc2ee5a834a61af661c759775954705a9772cc2ee5785d9ee6ead6a4ade19b33c7582cccf14e6e8bc8bbada0cf5cc3ac23ccf66d9509d08d99e5a8d52dc166628a11aa375a10dd5ad4929e2921812cc6e92a30eb285958930218951cc7ac25aa7a1b92e2868d54d5570579a2314618cf04094e18a354c88dd079614b31473527585a8d50a95b4b299eb08598d50618eb166b2902a48618c519e05688f5c4cf3553552d09))))
(br 134
(br 103
(br 162
(br 108
(k 6 12 0x1592ac85172bb8548ad15612abb8576dc2841763894d2c2468604451c4bb9425a4b099a0d294d2eca114e2e4851472b5a104a88d37c29a5d8bc97229c850672b58b01595dc9f1e46188b25453cad14d21499)
(br 102
(k 8 11 0x6a3c82bd95195610a3ac2a084584795a2542b58108b0ad504a902dd6512a5b8832947105b952b0815e4aae612aa090a3caf23462ca429610a716650483342529611a1106a382bc428f232ad28b38bbac2a096e448a38505612dc52952cc8374890852842c2cc98110e12a295791663c82149514a28418a3c96eb9834659d992f22e659cc5b3a388c5ac215e2ac438df2f242a82ac85688b010656b4251cbcb562ee62c5dd614fd6f15905d88b0a52bc8904a96e2942ad47147564796642cad99473422eeacb560692b53f21569)
(br 84
(k 8 12 0x5b8c095a264336c58c0aee15ab49650770ce22c5b85d02045f23479584b31652ce16e59d61116569c60f25b967584a396f5845dd652cea0b722ae684c08ce967302b296d0214dd11a2084288d1e5616642142b595165295696940b72aec58960a72cc214c596e2f85588b53c156b385588b2dcaf37c664848c896b55c504d0ace0b390aa0ada18b214505675946644d44a8ad6e5810ad08f1e41862cd470e327e22c694b6b327691a1762bcdd5842b46e8a50bbb42594855a487011e438da3c8950ca342b485dcc6ace4c83aac216e6043a82085d28e2049a84a88f2dc652b45949a8d0ad22ca174650352ca2bc5cc5b96d15e9a8f208b51c2ec55aee0c6a78578ad59d4121579)
(k 9 13 0x264b391a0995dcb38b72945841fc3b8b710eb395a05cace55c5f0cc96919c5e5092aea784244c8ce212418534ac9422b47713ebb82b509059cd11ac9921c850769322143b82949959c179214a5132ab83b418c85284b705085590a27c4c8ce10ab395753c1773b49903b90a20c4c8b7294871e41020da52aee0b895a408568e25e5670ad14a5b82857716e15a2dd6721c675592da5850920cd99650896842ce55ab2b48b28675775645a4a095959c1323288d5848716116126459cb28b2b22585091b32ca112295a15a5a50bb14a2b2264650b914a55af20254b7225691321ab59c1eccdaee5e559534850528ab0f62057702e65994d375590ac9ba9a83b887294990872ca142a684394d2f25b44194a2125e57710eb294d2c29a839ebc8d5a9abb8438ab29a5e5675648505588b1061691064aa9a528b9052b2250567694439610b914abc8508952b25e54d2140f6389610bb967564106bb9615a54d314b71e4af05047516e284b49672b414259cad64421cb391a15a294af0a509911a6291616e1672b22b2b996f2844695e15e16e2950914e41832e14ab394257859caf16729cc50a111a1792b259cccb8a6c5412d25c9160a52bc5b8a7a8e29cab214df))))
(k 9 16 0x8892927a5042824f4750dd2958509f8ad5dc25414aabb1a989411ba58595088aee11153d8b34216e28e5dc46c9f90e569111f4c0aca0abaca295810a10a52cac0ab228e1aac69615a45ec14a2a4c5aaeb68316ab95230aacb1a0f269429e51c8561429e51dab0af4fd655a53117728e0acaee2dc8963417714eacb1a9f8af8bb8c5aca4fd6b0c290a0cd94abb96716e6aab229e30cbb8458cb99b4fc6d04296f664d5906a3ad2a099a0a55a45485aca3857ab2cf9650ad142c68294af176b4a7e0ab1662bd770b2aeea383f8ca830d77594295855ec2dcb08528bb9aaacb1ab785ccb5b3e0d5142ac8a56353f0a394e1775acca9472b42b25ac852842ce2b45394720c3342bc792dca55a5412ae0cd3121a55a55f1b32dd8d0da5a43c8bb053ad26682ac7113257ab255ca517b30255c3023889929451cab851d692ae5399ab2a7a15a2cc2cc53843b226fa6a8486345dc5698d5a59506dd694fd650285472aed2856ad2a68538ad0abb025a4c692a31a62cd54f41663c8598b6b32508a705c499665a54d4d9))
(br 111
(br 102
(k 8 12 0xa15642deac95f0c08f6ab9612cc3722cad2ac22deaca7e18b594ac8585a118d09b355596f4316b28b28e51aaacadeb482d658462c57af29f8ca14a5c40f6598b7a7eac94215a2dc539610ad3945844da7e1591ec15e3d8b739429ca396b2c29fade11256416e44b322d651d3f215695142de5155906356f56429d091592ca63454a8a528558b714529614e31b32448a916f14e52d092958509b8a72ac3625ac356c596ecb82dcaf59d7302bcb72242dc1fc5b8a7424a52b436e22cb70cd9361ca42841a125285ccab2cd475a42da57cb390e5a4a52b2cb8529592ce5aca704398f13655a8e9fa822d220429c504b49522bc8701595bca729ecb95e3d8152b4b2e1b22d2ac94e09b30e215691694fd472ac14729c634b28af50d69054acaa284d8b295962d572dd31)
(k 9 14 0xad09b1672b2c5a7e2d6204b351428a59455a8e07315cc594e9882843164a94a2b828eb483164a8b995f28e4dad2a09574248915729a13f296534795b41695653d16928ea69b22de3799f2c251c7909bb16ac9615bc5654717c16f564bda8e399ca2b251c5685b82556951d411574d5092cc0871562dd695645a4c689f9462dc59a820a3a7eb694b26a7e8d92e4d508496603d94213a1b48d09b0399662846d07b2156906f28ed29b215716eac840859c9b8a72bc7b5a4e55340a34fc1ec67442ab215e2dc51b16b49ca2b251c6154b010ac2ab29b9430528a1655475a414e59cb594728c13ec38538af59ca3ad29fa1294830aaca125e41222d664d091724696630258462cb38bda8eac979534584b98ac973284bc8bc9816953f0684d98f6294af059cb79831bda11675653703db2a534529432dc19d424a508b30614a5093e2dd4704f87b1cc32e9f8b714a4d8408a52bca75a5453141815653d2963221361325845f26e46a8a21255c2ac5b8a35141094dd59109136322a2aae59b262f628eab94b02b48514ac8815e489816455951415ebc9893f54d066c28acd98a2ad4726c1ac5595e28214726cc0a8a06565caf21d3f015a3796114a72b2a0ad39454aca1594dca38ac821d09294af0152c59662b4e51aa0913945494a5ba7a03d90a16716e3d8b3244c516532a528b28b0859a8eca8bd8af56414a2b53d2ca564a5b16728b0995296594b695294810e22cad112112529ca16e2cc5794b0af1ac2dc5287b11242922a682ac5295e0ab15ecb90e19326c5190229a528ab684ac8205a12b229a52b229b82b8729095bca1820c4d90a2b5912dc26c26c4297214a598ab09b2dc2e4428428ad2dd9151d455a4d1))
(br 91
(br 180
(k 9 14 0x1d45c851d6529a514ad0af13d28a51ca92541ec12a14c7f2cc0a92cc7f14e568b939410a28e282ca93d2a4a5028c554f433aa093d2a4534fd5941525284247f1765681fca31520f226e5191234228c578f61121e54d2154505bc910a9212122b08fe10e0f2488ea598b78af2129e94510a4a442442b563f85dc57885244571ec2a44288311651c62424442a9a2b84294513d3221b351d29424a68fe529ca68844818762c9b10aa694604ab2aa3943056a865d85982949b2ed414242ec2ae5358b0835dc5d94a1461462b966729aa28e2b42ee186dbac21062ee5b4c2b6ea3b7a1852bc3f82258b2b41fc5948951c851652ee65466cb690626d7730aa38578b0b16b98af8b32122bc584848af224c35bc1e4458ad18b1162ee7285849b912294af5bc05684da8e338af22428ebb8a71763cb320568e24dc20d472241023c88b15e0811e457aee52b5642a8a2120acb564d828edf99b372ce8ad424b0ade09b2b20e28494a584584ac9aadea7a37a08912abb80ca579122ee3c936b786d4c78b2b4a448a394514728a5384188715ea18f242a62668518af10a166a394319d28619551cb33941c40a3564b28e2848ad00515dc538ce1fc91116728a32cc2e658479060cb7922bb9ca16130c429462ee13e2121e56f1c416f15d774dcaf1ed4506902bd7728e35651d616f4790af21430cbb8b083f95e02792225457b0629d771ece5534c5)
(k 9 16 0x51ca18c28c684e96616c354915dd4105ed5964d3d062cb3091066c7b18662cc1abe7eaee316c9a821416353115904196118c57936cc8c29952ca2ad091fa072b22c286eccdade65d772cc57c5dd470fe52a8219a988578e52b2a6af60c8ab23f54d6051b06aa1207913a302564c4b16c98594ca9892d6c59852cd3d02ece5302c49592f22754d0d8879614b28548b89651e5a54c5570bb1812c2548579612742744a84e8a22844c9664c42e66049d1325654d1ab2f20b29a51e57906ac50a9a2eece8f2ac8ce85dc4d8f2bc971424a505e54d14e173275771e4b33140c515a8482144d8a95043294ac985485794a14a165664aca8244aee08508526452b2210a3147903563c90ac8ab2a69a205bd9d15e21577564564b79664c40a95dc891470af5cc5dcb096f2cc988f2dc80278af68c42aee61489262cc97901a26557730a21489262cc810a529315cd791e5a502bd772240c2ace4285957758489664166b98b09521a5790a50cc9ab2de3c8af0b795e44aee0af5cd935654133545))
(br 87
(k 9 15 0x1462be7e8852c25a459d45042ad22825654b0851972ee2362b5672954521ccd0ab052a8a0a50d6a2956b38312215655a45dc5dca51675654521cd10428c55dc4fcb48c515a18a040a8a5a48515a3bace29c6f0b3a8a19a1065685dcdd2156906e8769f90e0b38fe2453f2f60c55343f4668c50a6a6e21c8511ec78a686694d21559222b483f4374628b911253485132bb8224810852944c8b997b6fca094d2f24289956567081050ad2594669675ecac85a4a526a565934dd452ac4d411214a72ad2a694f0c89695341125588d050aee1bab38a68bbace9b8ded08424c0979366b29691695342d26e89915a10a264ab0504d09912147e9ba37ace52935515832ec1772655927a1415bd1b17b05688912272a9a2cea78a08438a7112a6b1e31653c5dc0ad6cc11237b42b39caa6902109112c494d56488ad232e5bc444408a11ac66860d7707b16611a3345096910d9721c614bb9351650e55349ab065bd371591595049893529a252584b69310de132ac9ca53a96167142bb84a89f1671ad6903144aace3356916916959ca69422341792d2eaaee109152d297929a0bc9bb29ac1b7a5bd6959c28c5340f6b488959cad4dc6f68462c4380d65bc993746cd4d59c2de59c6eb3a2645fd4d4dc091344509323357756409915a21c509597557719729c2eeac9654dd35514c3)
(k 9 14 0x52881515a13f459ca69572b42b44290904195a106314855a4ab13e0b78a693ec189222c6683c88918a1fa6e88b01e53115a5299a319360854fc4e828c42a9ac38ab93f0b389d514ab9fa28c34a5346cada2124e89f2158b0a693d5a415666a7e33e10a33455aee0de28c428ab59d4568427e514a69ca2ae29a4f90a4c8be0b389d306a29462122ae59d452141772cea095705694a9ead20215775a4571612b2c5a7e2d210a2b4a504297767d59514cd21c1852654127a12a27a534e50424a356415a72a9ac58a698ab485a4564b4a9a0d95b4aca62728424a11fa3753513519a5a4534c38b494d30e2f94611256816653587594b49fac584e8fd21229a729321694a43954d19a62a9613769c4dd6f2d606e9fad587e9695ed6703357b2d659c7f6cc2d22e8b096b2759f09d2d22d272aee09d20459cb4ad63425ac17cd927450a9a4c427427509374a315ac586e859ca0a9a7286e8b34241832ee6cd470eab085354759cb593a4c828e5650928c1792754d2d23d8b33154530c2ca295690a30acb2210eb490aa28bd05f02556961c17d3f14b09555c9fb165e9b21b361c61d4b1652c25dd3f0a2941296bb89894b1872965dd6928a439062965942953d051c8b6645e49d1694fd456841c44fcab10a2822c4568e61bd55ca594113115a6ad4521d8b334e3)))))
(br 141
(br 158
(br 103
(k 8 12 0xc9ad61dab99810354890cd6356b54417b6cd8b28a29a528b482cd7b302668559aaac86942bcb35656f28a5bcb498d2c25a85458b16a11aa29ba1562a42845bcb3564235493356b3dc62c6942d5a52c2a290e16a578a28b50bb0b647b16db81aa438af545970c5b5eb982cc5d91e22c0488f6255591165a95eb796e08f69407b1dcb31762f82d48b0bb12a2cc458a28b519a478bec5871d6b159284b516638e5bb360bb71d8b0cdb1667c8f1892d23125a47b0a92d65a4950b4b16b2b2e4386c8cd1522b44c8b55acbd8ee15232e668b521c3545aad20d91dc2d4548672cc62d4d19721d9130d570b491e22c19a2d5cd0cd11c564952ac1c12cd6b2f60abb361aab597b2b2598848b8a8a614525692d59f17c5a428a5a4a90cbb3e59ad60335812d271b36ab90e16928a5a82844c96a6c829ad2af6614284548ad604cd30d47)
(br 111
(k 8 10 0x4a8a50ab16e2949b5a4052906c596e28e62c51db32ce599ca6881692ca4d8ab294b50a298d292488ab1364884d93a2254d1221e4564b55a415d391932d2a294a5b8645452d233eb78b50d9a8e59c7314716a4d9666a8b996b2ce14d3dc9b9671ec60c61c7b8cba8e318b79731ec9b0b0ad64dcb99672cc21c7b9732d65ecf75644fc98a2226e21c564f71972f62b94a0a56146054d27ea3956057af6548b528a29a2d42d5ab52450459d7b28a2d5592dccd)
(k 9 14 0x334b48d116b19305c5452a26ead643865d452acbb0a29ba5342545a85aab2b4986b38c18bb062d452ecc319b1832ec0b35458f2b261ade1671fca6af69b8c59450a29365d85442ecfd62c38d8b28c5d8b69572745f53431aa482858d39430aac9495142b25aa7216f564a49450a6b0e1c6ab83798d5bd8b5a4a505bccbb1626ca312927226c9d2cc564b38bb0ac8f22125a9416141ab6042ed596954d06344dadeaca621470b5b16b78f2504b3334394a28a51360fe5bc4d82f65aab2514a564c584d517a294a4ade55cb50d52ec9b0950b517a3d8a52bc26c55c5889b0d58b51fd092943f48962d690fd19a1fa59c66b2a294089544911fa6a8bd8bd95762ce5534d104a8fe1835256f0a2922448c59690a29691692446751c3f44dcb384e8a213a684793947f2cc0891425d8275a51fd670c59ca2ed5700febd966728cd51d4d0255595bc1915bcb4aa2cb987065d8b1323f826d8b2ed574c4c32dc18b1bc4397a1691cc294d527c3446695e1691366c82d45288f26c057ab2c9ade0be28a57ad63d85acb992255c5a8a88b597330258559144873342a2c98579455ac5ad57344b309c95929414ab685a57362d4d04385145ab4a4dab2524cd0b99ca2944d85ed592a2c982f8af0599ca2bca2ac21220f65a936b48488cd17317362ce5534d12dc72c55865cab0374914e45a8294d51bab48aca8ad9ae6316ab8604a29690d98af1dccbb1a528439662a210ec586bc6f18b32e43a8a6ead65d9ee0b527e6a8d1029a28a529eeb98d197355c9b0cd09b60c872dc4dc5cc03323cb519ab5b6655c1ee16a5b8a68a296ec1ae655c9b2ecef)))
(br 162
(br 91
(br 102
(k 8 12 0x43aeeac96b1612b29b85dd610598c52944aab2b98bb8ac9573e42c25798b13116459cb8b562f25c420c628955657766c2b426c988c18bb3e45907b136d58ac8a90a908512221cf914abcaeeb996a0951c42544494933c988a909b3e43e4ac85844d9f2b996a159254448b30b31672c25c4449f29b80e25792a26c628c58c52cd731e5b90a9059152529310ac892204548953e415615e458a521423c548b35842a45cc59af2cb9471122ecf91cd09530aa6ab22c8b99472ced58ac8890ae0f927466415d592f24a8e21f25e40ae4a8c5564a55dc7919b2d659c5357b2ae4389b5cddf1611f2535c51736ac2c2448f915229aacaeed18664ac94a274ed16108b0d2bc86794d564a486ad951612b22a2bcb8a2c2a69f2428cad28cb864d975cc2ca614851b75856b2b251c2f6a3b560793322a4274f90cab32152664f9225610cc8af2a41a454af2b28664d298d25426c51b1639e3567b9062bd595dd41)
(k 9 15 0xb3274a68ad0a50b999d0feb49590a3ab25a4bbb224a85a4a5166176bb95a6880bb26c9109b2d4f90bbb3659ca51661292aebbb0a5c4a4912141254316b39572844d9f22a21a5322bb8c359c2e25e591292ab9664e84e82ece50b48952249120c5a95a33ab49913225a58b22c951832842547baeea392a12a529462ec7916912a2845a4bb05dd792545096928c85055d8b322bc8d08948b49f2c5b3a48812a449225682844a8f2177356c59f23569c8342c8ace9493aa69aa0b50b328c52aee07f5cc244a519e2ccad07916609b6ac948b08af136bb9f24e817728d61177565370d59935dd730615392521772157959c5e4146bb8b395ecdab22eeb68734bc83cb3aacae6508ac9391f2274214a10d6985564948585732747969428c5083289f14212a289221363c8458b3857aee3d8b98af1467c90ab4a9a628528b30b50ac96ac28584b998b161132bb8be2c259466d6b2e619b5dcc8aae43952678b98c18bb26c214644a91362825187962c10a294a09461065d8a0952bb9a2152224508c893a08953455d31166c582847b314c33b415e26cbb826eca92a1d4895a41223a89b2cc2bc62c790af0af6448905dca3ad259cab92abca9a16653412a2a45caceb4853459ace5ed91059ad6a09862e6282bc96914d2ca524b491217959c69450941292176b48ce55ca51292922ee2d67194622cb3354fd))
(br 111
(k 8 12 0x5ecb99672cd6529a3989b5a45a5a1604bc969142528b9ab214233c1cca89665a56b0a6aca5a45a4a52b29b80d665caf1ed670c193e33d4731416a4382143697214a5a8c60f93265a8b487b9472949f98a4f8234b933c53c51cb388715a5a8b394f2e65ac21c4595a2ce10e2156b0cf27e5a5475b4b92ac09d1bccf9670c29975acb38e626d472ccd50468ce2d4a504394acb8d28b896160d4718c60cb98f632e564b5852ace1ee59c7b2bc04095922cf72bccf07b26e51cb396614a5ac2b2b996b3dc5ed370438af65c564d0a3eb38535a72b24fd472accd)
(br 103
(br 163
(k 7 12 0x17916a0b521cb30bb99a558c19160618ab1166c9aa043979284c315622c5999ad083b45695222c644ac96627c558871168f85659d3445c47c9b92f25a494ada5a81562cd775e47c82aca1166ac99a3683659105ecd9644cdaf261429a558b337410e5988b16a769320458e22ccb502eeac9563b88b334c5)
(k 9 15 0x60cb98a5b4266c36ab98c0a96179594b497153ca5050446971375b517166d6b18329e30a5e4a8ad65cc332da8a5b02b29da0c50508b32ec489da4f86e8cd0cd5642e86c902166768f61931c43c6db97b32665d6b06354f17ca52b255864c7c9760af38c508811711652dacc8598a95a4a5374204528f92b2095564bc8f9144d188533464c594b09520671222945496666829ed981db2ec98cd2eced21c354684c69ba34a668694b9979335590bcac2326b48284cd0cd3144cab22e8598bb15a16a1e44898a176244549ba7c8d92f2564535a30509762ac6c90a14d1ec59b362c25c4bc9595cccd204314568b895e3325d9ba335b53021a5674079615a51665e4cd564326b58c9956a78bc8d92e21935cd592d25b54d2942c2598948992d430ca9048a9a5842848515a5d9da3baee1522d41865dc670b5076ad65cc2a44882a4993b59b17c644c31dcb31912e63225ccdd0528a115a5cd6b1dcbb0cdb3e16529a7699b62c8b16b1992b25a8c899b2a41e4568a51592f25c4a116a1422a4528b3234cd23c14a2b4cd0dd2a462ca59a32e666d770cd84aab22e8c094d19766c2a5a529461434a65da10a9112c58ad132cc9da468ac85a8a93b59121d571770cd2eeb08a797f2f65dd650b2b7e335730c51ba3343745694d53c2ec56aaed08628dd19a1163354d0c0857a9a45a96017db35dc870ee3165b48b0b8b1a5dcab53c34a438b3042b365e48b55ca5046a9e5dc544bb059951234c505f1492d250951374102234af1492ee5e4ab0812f211aa49762cccd5ac2aca681c4bb95e2eea698a05791a2445298a23c2fe5eca5b42156bb9422cccd564f7))
(k 9 18 0x17f0628cebb85dcb594d374528694cdb2e34a5057714f14b65c6956729416625442aee112b3ab266853cb994a2d65cccd08d0529ba378409562d660c55811a4282886511ac98a127cc519a3b8d09932cad99975ac7c87c94a5342d62d6295b32b21d88301d8ee4299a43aee0de03b2959719332e1c336e6e85dc2148d374876956b010a529bac9814a5ad9320d972ad67052ace5dc2ced0b069b9762d61b32046cc2856b2b221cbb5dc29a2d665cbd9ba1b8565a16441122a5a15a5671970dd19a5da6e6195e16a16929453c3756b334af05a4c5ada274b527c08b1ccbb8ab8204af5acbb8f611a28ea896b27cc516b2ee1025dc513442b2204af0b99471ccbd9561d230aac97921ccd2cc5945346ead20c519ab28a6ac2b982d2d985a5b331637a9e55da10b48b49163342ac17c66b66b2ae60b29696cd771b362d4f2ae52804d90e6696906a8c55dd4d6cc55ae6ac86a8cd32e14134ac685084399abb94a10e598378875a41bc2bca88f58c2995342d990e2ade90d090e1392d25c48729430aa798b2ee6cc6f6d4292234771b732e234bb90e319bab59767b8ac8ed0bb98a17c26c11a1e5a555c53cab8d29731412f25cd3f5dc77334a50b494d53c316ab8fe5dc18a508bb99730629ab999a3b9021772345289d1da3782eea798a4f85c8bb9a20a52d4d517329e5dc53c534528a69592d2c9aee3b8529594dcc52acef))))
(br 166
(k 9 15 0x18d0c699a365770e55b40678f7565a50f75cc5b99a3f428c5594f2ee30ce55eca8862cbb0cd2cc6187e8569ca2921e4cd2dc0568a56958d33415ad29b267aae15e2f65a45ecaf4dc3642ec599ca544669ee16953c2ec1be2bd6953d370d90338f73658d1fa0e53dc678af5a5772947685b41fcf9312728c19fa0d5a6ec58f382243d9a257aee0d5a6ec58f38f75dce55a40bdabe6acc1a6ec5aa25ba820bb87b8872acef16617b2ce62cb337c618645612be2eeb986a8d1059ace57cc315f50413a1fcc331615f27451aeed2af60c35ec57cb9b020bb57c2e651891315771890599ee5ddb330e3661164298957cb3b16b496e72851cc585d84a9cab496e15e59c142af97b0951cab496e619fa94862d692f614ab3814ab99767b8a799e1764dc5a41762c5695ccf72ce13a5ecb383cad22be5058319e2ec366c69eeb49222ce5eca32dc316b3862d732ce30d8f0b48c361c5b97b6cd6d1870c3176294569762c4559eeb496d2cea787b96d2e65ec1465baceac9aa0b730c1465b9a233ced0a115a176058b165b5692f65b9aa0951325b8b304a8a52dc5d8b362c6ad4f3441fc18b1fd6957c518b4ace619ca13e3bc14a63c2ac61ab257ace0c9a9e5d814ab497657852967167564df4dc09f62d692b25b42ac564528dd1662acc99360bb14a4fb162bd7316d193072b26c4ad2a79ee2e619ebd81ec528fe17328cbd8f2d2862d6707f57c2bc4d8a519ebd94208504587f356c5b8e61d5f061cf91661ec559362bd731590b362d675a4b731539)
(k 9 15 0x1693565b86689b9765a4618c596ea882be5b8c35249f94b4a454452ca89571572f65bc645512dcc34c428e2dcb30df1769f816927e55a8e6f85c8cd2ac5d94a10e5dcb33dc618166b0b62186c68bb99714a11e65cf95ec10ae39471472b462c418f396f57d775a4b75043dc438bb16e30c2dc6f8c360c166a58bb29e30c5bb2e9c84e4b71ee55c33461a9216630d4b4c40bb8c35bce52723144e4ab94a2a2335312dc4c44c4b73bc152428c50af94b2945ba720a594f21d972d428456531152504cd33ced14929e51ca882ee5a4a5504a7967085544a495e2d20b2a48a4a522ee0bbabe728bb9661ca52ad2a08334c3a92545312dcfd5b42ae5283d8ab90e5985e89c85dca30568fe618cd504b307931a5dc4e4ad051a826694a05a986a49574c4b715916953c282524a52625b84fc5f13f5dcab89894153cbb3bc19ad98a79561492822d4a518a334b737c4fc53c28c5ead6a88b10429762d62950919a4c4a5aee2a25049ca6e0d2ada2d6c5a72b38a08a8a6215f294b5a72282bb85a44ca62ab85eccd16aa399e2d2040976c7aa20bb2a44c96919aa08146b58a55b431ab5b169c9ee6e8678dd05ed8b2a45ec33c51b322b23a58d33417b2ccb7395410cd0cf19aa8a6227e166618dd06345a94b21d9733d393b419a5785d85ed8b2dd49149296948b593f05d94a5ad7726e16f186b484d8b32de5a5772dd413f565))))
(br 136
(br 154
(k 8 11 0xaf9651163f4b68604ad2da4dc539b2045b7a5c9990cf0f217ad2814ec09654f46658d2d4d90bb1721911425c986316149332bb9aa5b8df3f557055cb5b26c583558d0a10a91b2d295a67816130c678ca568bd3ac0c390e30a594b8a6e57a9e32e4dc5ac13ab5aae538cf62cdd5443742da5cc6046eacaa586bd4b62d650dd57d510559ba2cd8721c2daaf89d2a25b8b58c9aa2342a594e31a06eb16b5985544c083758b5942844e8274a73756d55d39)
(br 158
(k 9 15 0x16a302c89491a126230ca71de2da5845a96f06aada5bd912e616f1aa5b86c8c5b0267b360950a9295810b55249d6f46044c4334871372c26194e37c2ca6058b1654dcb096ec38678dd0bd19e374625590b79d6c08549493346cb7226c2d657cbd96f334cf06f89d5bc2dce33ac18762cc315e09162cb799e6eb2a18b57c38c033b6a66ab26eace0669ba33d8b302b7b0a4a8284cf1ba6aaa2062cab15eac9a22de15e558a39674a4cf17116f2c2ac82a5955242e2a49590a75bca50ac99e6a8b09650df3a42c218b29cb39472ada5565813345c4b28a499a354fd056462cb3ac25a8b39aac69650eb05496ab098b604d90614cd19e30a33c5eade4a82ac67b162ecd55453f04c47592a618a509faca294d10b28f267826e274a52ec21c4e85d9c62b29b95e0e32bccf3742ce57cb9ab22b29b830c5b8cf55c5ccb58579875954905397b2be4dcaf0b396b33c59c539569fab2c596a0abae6c685ad9530aa88d59871bab28598598bb6141e4cf1bab68614df1862ec2d45996e16a31aaf97333d5935539)
(k 9 13 0x5243c85bd690a70bb99e9f8af524cd0cf09b95e2b4bb08d1460955a451b6a28e0f628cc329c4082ac9533c5699aa884dcbb18608762c6d4b39c60bb16ac5a6e578538c696938c2945a9aa67a720c294219955ca716ea485c8614cf2142cc5c98aa8814e678dd29462a7204fca75245b99a0b323419e54816e75b3266b4a375510cf05391a2ae61cb38a72d4b926e9caca76819a2ec5ead2a89290b49a29c82f45ca8e52c15e66a924a42ed392942ae598a48a4a720cd116a49512ccb7354186b4816e30d691bea394f4c42dc618cd38c6a8c361c3545d91614eeeaded68a5334618598d596e6aad231629c57a7ea48538b499a2dc5c8bd01a5692926685c9864a8558b316e374d554414ea49512ae1512ae4a986057294544b31512dcd54e5850c39be30c29cb33acb714e30d9906eb1630d8755c5793f0b30668c32b569099375510b718694852815653b0e19a15e5da6e14a2cca8866ad25bb161372bd4f029d875a49f86a4da8c35a4af5dd49594fd)))
(br 132
(br 154
(k 8 11 0xad33c3142a255cb31573acc30b305696e29ccf07bb225699e29d512ee55b160b695751c292c18aba8e5b9661592bec68614df52c13a2b4b70b72d5572942ae5dcb314b2ae3156d15729615f245512b4cf3542eeac82b4629bd17ab886ac2ed7b57c2f462ae275aa20b55c5574dc2d45d8a902845390e19752d792d46a99e1860572d4c51aa59816e5a98614a28e28e5b9666a82645b9712d4c52742ee618c29a12ee10e5099e2cc5c42ee14264d9133d6d53c19eb59855442e66458d05a8a1322678b35b5572b545)
(br 158
(br 94
(k 8 12 0x16b05bb0ab381d6578b759d372c214e2dc605372c2ab8538af13e2ac94861cc09a55940a721cc589f28c62caf96b23c5796ab0a7e11e13f30a479660c596630c8f29c4dc294ad0c323caf0b2b161a531aac94a6147596eb784f85bb122d62dc2dc204488b7695891ad04094e2bd8916e72ac21ee51cb38d282cc579ee2dcb5624564a39869486b5611675458f17b30aaf9472b2358b70b718751c9f0a71762dc2be51c5b92a1472be48881295a50afb4a2dc51cabb6a5ab129b82d4af0a718f14a5795a2b267c3998b15e1565ac579760c5ab25394730c8f0b296a16ad28225650813a4b099a3acb75bd69)
(br 110
(k 7 11 0xc48a290e2de2ac5848715a66ae65ac2946f15614526c5ad8b27c5ccb590e28a294514c5aca518ad2ec095274b49854dcb296128ca298628a2b452976538b58a51a226e7585844eb0e2de584b49594dc514c78a29615ac264584735656730c28a28ac19371565282ce54414ab3b4237a8a5697657830d6f14e16a2a4579561862b2578b55142ac544c88a5167685452b4cf)
(k 9 14 0x9b827e4c8a517ca70275576442dc4c8f22ae1e4a0b0a2ae23c5685695e03f86f274b30792545696e7583d829c7503c85d23cb72c42bc5383426acb798f1bcaf59c5b95ab49860a515e0a52cc579be14a5b8c4961145910bb0d0ac25649f9461472ccdf16e3c843828c951622b4c317632e58410256ace34263c529594dcaf05190e129156cb8ac8a515a9b9672bc15c4dcab2ccdf03aade15c2de4a4b0b1e6045bd891fc28a4a4b78e22de56894b125281d491071294569665bad26884fc5294e26e5bc35623cb7166b482ce4dd592bc0ea508ad13a0abab2b791e5b9d6618b9867d6f2ae5ccc0a7e2c2ab969157624872cc0b9a8e61d3f2acef05a4f71ec5a4758aca7e4395e1393122b84084a45711e205891372c260c55c9bb1231e189564b98ad2bcb2ade3dad25b9a20a385f2ac2b25256f2c24096616758411a408afa522ad6b081043ace948ab51cad0d1156062c712444588734454a521420a12cab796116421c528c496928456a5210e539025b862d6515f6cc634b48d9a5262cb783daae5b81eec58eb186b795f0c315f1ed575644a4c5843b2e2c22c2cf82cc4762cf716f55d6b17b2ae5bd4723ccf2d45449f85647147bad657d690a74fcab157044b42b485a5c50558c096b23c2b48115eca96a30e3025a8604c796ad2aca9fac230a5847140a56958330a565bd5a5370e0ab231a1d2b2a9228259456b0a0c58af705592a213714eac8b7524505852cc2ca6c8c58bb15e5aa7e1850ad2c272b8a15a2dca502dc812944a8ce9a23955918b0d498b394a48e23a5655a42945b8a115a204654529850b52ca6158b0b2a92614c323ccf5bccd)))
(br 162
(br 110
(k 9 14 0x5296f2b25d8c35dc2fe60cc351c5bc28d5114a0a8946439a2171173316b294a16b306528b590e1021024d8c197321c630b49022ad6b32a2d6d09591bc3665ad7316b60c87125bf0d98de32a634811a129e1361852e6d2aeeac8c65085a5951492e262d6b0d117b61559544bb3dc0812b45282ee59c876cc3422f88760c306439564297609928cc329c02cb2a295371ec294b39665ccb584dc7b81aca559c7b0b394a5ccb590e2acd10ab0285771dcb38875ac16b5cd672942749b81ad67156528559491a2ac85589f10e1a22eec99516d421c52aceb590a0b3b065ac6f14a569762d259cbb8a71672b421c65c1ada5282b3ad616f4dcbb80f25bc991cc26e29cb793232aceac9865782ee578bb5642ce5aa8e15e0c8aced997652831ad99975dd6b16b0af102acb820af564d1674c68579651020832ec618af565990ac85714a578a3961147594b584cab25a820ca510a10256976438a979c29c5dc5dcad2ec2d42ce5d94a16b2d4578a52645acb09512b487064cb515eb89651c5d11c52ce234614b29711525242925d8af20c0c65085f2aca50538a552468ab21672d454a8e053b2659cb50b394a10e2ee21c832b40be544f70a15dc1dc5dc8759c852ec81694244104438a52042bc2d4548af5bc9908d14a13227c439672d4d52cccf)
(br 98
(k 9 13 0x34237947594684bbac229434264d6f1cd5fc19ec9ae629666c9b9a50b30b319edc9a564c15ed2acebbab219e1ee598ac96f564b597155c53853ace6f89cae6159254a484fc598b2061ace5dd71125a11492e21c4a56958d050b420b511a598bc9610b715ecd9d6ca82dcb58a56142d674ae22d616a5bc599a52e65bac2d68b58a50a1292d685a9a55c414a2dd572d659cd2b42c693a08d6742845e4b096934416e758a38b72cce565431ac288d0d11ca0bacead2d08615512c20d23065dd6f10a2d435430637873295b309110a2841bc50b06d08418a313e2ee2dcab0509ee39ad6b4b5a11a1695ac234b4a8e2dc690e23425a45a45bad6d68468dc9a55acd08b7635712b42ccbb829cb366c5dcb389d15ad28948f70b3af22cd775a430c1a2bb9712b46b4b89655ccb70f716e16e6784e8df19e2cd730df09f2cc5b85699ed2ad62d219d5a52905588d16ed0965344342b09693943423ad832ee32eb981e49fb7a5dc758cf6957151d6d)
(k 9 15 0x137234568468ad29c15e5a8b68a31be468322ca8b5b5ab096d2745b8166a38af6445b8a50bb14a1762956f0af1ad692b4d108d15a11a644af0bb9572da13a5b54728c568409592bc16f6443892a2b4b73ac11ab38bbad65645383223c941274b72cc1832d65dc59ca8b5a2a25ac5bb2a5795ab49861cd2cc2cc9500ae4589f37c5d9660ab2d45d810e5294703baee59d592d45d96667b3a14112a524b70b8b0a27c0f24489b2dc6f94a1612ed3f02e64a99d39a3c817328e4a912288ce8c31e59118d2dea096e0d0ac25c48d28251c2e65b8a528ec89be5993a0bb05daee5b9120891765b94a0c89b31cc4da8e47c6f0544472ce3992a378775bc51c9f37c274b72cc1bd2de59d692ee234a09061bf15764d6b28e2dcb396a0871772de418c606b2de41ace5d99e5685ac5697604589f20c4e881059da151cb789f234df0d2941079644bb93a5b9660da08d2d4b304091a08116e419220468912d2389061b4b52b4cf5b4d5)))
(k 9 15 0x30c1865a8e914e09b2ec5390a17616a6785a94eb09022d6294428748f75a461c678af0bb1327b8a7694214518c321c16a249665582957b2d20bb1662949f0a51326796a0b5204a335430c14a2a44488731ebd95914a14ab490a28cbb19e15e2645198619a28d472ac07d3dc5bcb48a32ce529766aa820a730c2c2b58a502d5935cd5931655843859cab99e5a8468a528cd54e40873ad4b0b30bd9665dd6f524ab9510eb14a9c82dc5d8b5354628529412523548d63410e18653a9608d3153f02de539664fc29d4716eb08d5504bd02ccbbadece8b793f2eeb08599aa1563556905590a27eb080c25592a05bd695dcb32dcd5504cd05b85d8b75bc8505944691eb782dcb310a55b3a32a4fc16aa38b77340cd564a70d09663ad4716ed296958408f5bcb33542964e815aa39be17a5b85b89fa8e4e8ac8cb96e51c8f5bc16e56851d3f29c1775bcb714729cb358428e1775a4b796e599aaa0855cb70378b727456b0a09d3146aa7e3ad395b4e5))))
(br 162
(br 91
(br 183
(k 7 13 0x15e2143c8a93f4628654d092a1852bc408ad3341fa408ad5dc8919306a93a3342b4cd9cabb9661fa05599a2ecaf032ee599a3f569326c5ae60bbab25245dda52f2655ab1ee395693344e9022e2504315692b4a50dc854b4a5a5652829882747915e0af3f41c4895a433412a389ca274a8a622ccc3)
(k 9 16 0x1364299a19a0ad19a679696d415e989693956505a4e5332e586298b6ac1bd5347b0c5b8219aac84484e8f6b0b562acaf5dc2945985dc4595e1656bcb497762ccd0a6b166a82d24099d5640f2d29695340671e4b49365998a7b8274ed1fa1fa3b40895a4fd16a274306458a69772accd2bc19a2b23c96969450a9a2e4af31429ad9810e668fd2bc39e3345f274ab06acaf0cd16a3b5cf33cc9916c5ae62d20df6cc830cf26414a45833d29172418328b91ecaf1561412bc176a0b6e0cd5047289d06889514c2395eef8ab5dc15e5284395115e67b16568d299116610622cc187b0872cc644d294ac98644671ca1120f620c5594a57aee15e2147297304e9aa395911391770c54e4856954d0a696d714285ad0fd18a5c83d84a99a314855a48104395e3562256905087b112578c88d9b0a634d082744a89917d8b1fd4d16661ace17319c3f829ad5ace418225830274d5a9ae7ae62a22743344e966bd9360d0ace5b4b4b065cc59cc187f6ac87020cb6a82294598ab1e44e865d991ca2ce584584b38d28b3965505b3346cc8e56dc274a08a56ac675dc2fe18ab98fe61a8e19e30c1991faca95929a14a5dca6936e586553129a61b162b22d42cdb93145dc19a458a933c19a539771e41caa68ad1fa0915dc7b1522745984e9365083344e94a08722ccf2d59b0de9662942622cccd13114a7e8b887bae65b54d1642a44e8568549593344e8ca2d5c50cd06689d66cbd93609b72c22d9b62c62cc329c5c43343346a832a44b164ebbacc86283324497917929485346669eebbb4a1fa1993b4cf13a14a5dca68b314713627459b366a8b994d166274c364557))
(br 83
(k 8 12 0x1692ee1fad08ad0529bec5851c14d164f72942f65cc7e8e65995608908951c57ab25a4a494a6f8b321ccd0598e626c5784589d11a5a41425296904eb4a52cb4a9a3d9be6281a555c872ee0a53421ca5458b5bc26462ae631b9616713a2645f2ac2b20cd565ab5dc335a702f8871fc204af59db32ec1ba0c59165a9da14a23c4299a2f8ab833e55cb52148b1575448709a8811ec1ec60ca515a15a40ace5799e0f22e45a58b0af1ec6845bca89694c4524b308d12a2eea48f66c83344a8f255ca15b4b8a625a58b09d524102b395e388669472ae52415153467aaec58af23c070d69685672bc1672049a95e389412b404a9fa3c8e56846e858468d575cd350dd5645cc1fa6c89d13c5ccb38dd1fd47264c3)
(br 179
(k 8 12 0xae6e94a564374568812b2438272d296920420559314374378b986fd7319c439565d86ad771a532a6454d06eb562d24e5a52f24095a265a104099a3145a8a6932ac8694b49021021baacb86439860294836cc670ee5d821ca114a2a44c916d58cd1766a8598bb3747682a4990a13348b15a0ad2e615a4299a0ab2a4204bb374768cecc829a5d8ce18b3543546e932ac8cb97b15666c2ac61b6ea3aa21725a4214cd01dcab3744081dc4186b204ad1325285ecd58d62cc0ab5cc40a9a15615622c813341ec559ba42ab25799e05cd4d3346718b2e64385645290e0469292d23b8f662864c87334af0664cd14a3382accd2bc438508a51523148b33c0c56cc7b0af1bc5582b2628cd2bc326534a890213ade8736cc772ccdf)
(k 9 16 0xd98c359430c57ab20cf37cb696960c18b664578c99cab296904299a3b41862ed8b375595cc60cb88544cf1ba1cac9aca5a54f0c5029498af6558508c51b364c9f2ec1065d8a68990a519a5695e0cd6cc14256a6a176ac8ed664cf0ef19e13e4e80ad2ec598ce67b3239433c4d4b495914a33c750c31692b2628cf28433c5db262e6224b49862ac710ae15615ca52b26695e3b819c59b323940cf4d5992e65780cd15a5d99e338b48335595ccaf6ac33476857ab2cf90ebb8136c58c615a2a468c7730c37a13a758ae10e3229a8439161722759919b2f65655126cdf04698a0a9336479da15a5dcc682cccd0b31326eab216a2a456a6a19b23c598564a11722cc8b3b59917119b2f6acaa267aae04594a628b514d07b31467ca599a0b49590af5bc5a54f294cd1725582d4d504e94a1161ec2d23794aa698a14a0da1732de3394a558294ab21ccd26cdf0ab97717321c6e95934415e60d4b046ab2b78ab2e65dc5449f3142b25dd6f334b30cb90e1692eecb81ba314528cd6849aa9ebd83346e94d565732ac2b2b780dd1bcbba9e5589b5ec56455ae6318bb96d2ca29a1bab285e49caca528df8a10c590e2bccd565736ccbb3dc2ee6285a4584ab93a13a2b4e52a2368c530c306a68529292e61912545288d2526ab7a29a5a46683354f5ecb99562e62f65cc558ce0b998a45b7a0d11aa2e6668ce0873ac5993acc8b085c8c52d22cc55af6a89366f85584e8a107f544c327c18a2a56d29a3b41aa2fe479860b960cb49712e645b561662ac3547694210e2cc55859906668374a10ab0ad20ccd19c1522cccd0993b48b66466c2ac59af60c527c478ab5fd5133d47))))
(br 154
(k 9 14 0x1772da0c316e5a9a552430d810dc8b5322c683d887604678595812b2c582745a9865b45b4d9664b90cd9162dc66d472ca3022d42f456b4a6c8b9965047966dc861b220b730da53956106f93633c5d8c305db1a166b09ca0bba925b9fa6a85d86193230253cad1fa18d2b43acfd2e419729a618b757c3e46ead60dd5ad570f719e57c3dce18538bd0fd1b2988f961d6b2ac3a436429d412b40b75ad313f4b962c091644cf634bd8d95ac5ed570c390e3dc352c38cf32eaf833d6b55d8b0cf0326c393e5d9baa78b33541ad2b5b906a8b32745687597ad2815762cd52745eb22b0aa20b696aab8c38a78539866e8cf0768b533c75972cc83145ba9a05796e629f215e14e3dcbb37415e5b99e056a82679571d65c815f30da553416e2d4c53e42aeb996d3749d62c14e13a2dcc53e42ec619d616a2a256855c8b3b4cf5841765acb9b0e15f2946796e3dc5943e4a696e30c67aae04d8a155cafb8a061aaec294d1cd6d0b696b1ba19361c9f2ec294a69be2da55ccf53c1bacc8534c2b1a375510c298b2fe6e94d3dd5935539)
(k 9 16 0x14b2a2618ab1690c896ea8830ca752d6f0b597330c5585b8ab176374599aa9c830d69292948668988c50a50b5664cf4e41955ad5131252c2dc8b16630d572a21862cc57a965c817acaaa2312a5ade0b91aa528c328e31e28e5c85b85b8c351d615a42de568d55454105b9863e45294b15e2dca8a623ac63d692e437230aca98a2d2614c35842dc2dc4396630cd54e4e51ba0b7aaea481915ad8b2decaaa21ca5bc29c6fb16a586245584c49d30d8b16e1ca2945a9720a52dc2cc5b852b2ac28dd355392527eada14f16b5bd6903dcc3b1655aa20b495a61866866856986a8ade7287284287b99a31618b186568bd2e4e55a40ac976429470e9334ab16f316354e5545410c3814a578c362ce52b2a5a523164c45285845c9696042958b2625680b523cc32cc5c85b9aab682a56d16a0af59cc38a716b31ea88f762c14a2aeac855cc390e2ae7bb165d9aa6e82958b0408b72e4d10b497214e2dd8b30c614c58dd354fd075916394c3855ca905a99e3ad9930e2827297276a72b28186538b759c14ac38f752cc0829cbb072986768654bc97730cb755c18a4d86295e1672ae319762ae065614a52dc1cac383956d2ce539570c28abb2a2f96e61a720b3b7a669511fa604c382ec8516730e3dc910db9671fcb48b38a5364c50b398730c29c29d672ec5b9fa9c9560b396ea88b38b383dd9330e528b3b1e2dcabada1ee30cb3831a55cf72ec810b39572ec6794a2e659c136275a517630ccdaae2ce57dab2dd8b066d8d59c7b82cc5db4a635575653935418f395695843ac30e61b1a18630e30d653f4ac816e4a9861830855cca385d8a763d770b70b708b584b998ac082ce2dc8b1766885b98a30d8b39569030c62b16b29590b6b0e2dc5a4316489aa7bae618d30630c30dcf62cb681cad9983605b730eaf864d85312634382624c50bb16e30ce55a418ab49875b45a55959d394a54d)))))))))
(vacT 125)))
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
(up
(br 183
(br 172
(k 9 16 0xb7186304e516d26a7885385a8c494e459e612530c30c5f4b6ba22dac491621a3c4de823c3b91630cc581d670e110d1e2a886a9ca1e23d48f079b7a544a728c18a4d4c4aba3643122fcf315d26a1e23b9aa494d315d15d3d43cc574be9e2439820c49951a4a112527c688ca9791976842c4d1734304439928481323f8928c11aa458a35e43045190e72b3e1ea45430484860951674bd0385356455d0ceaa2424dd05e5b5544365094342a24243ecb771c695f716524acb90624a16572d970609ea2ca928dd1ca698c496ed08458eb14639420d5133249472946cb87f1a61ca4946a8c108b65c2fc6e9a63b8594c4b961ea6994e1651aa6248b072d975e4ae9465b98a062a6a4358904f8b14d42c44d58965cc11510a3332cb84d4b693e1762848f34cd53c59305f97a34243478b2237a34cc6a9e1ea3845f8f58e110d24a684d371c4941aa305eb4d54f03558d0d3435eb5e59f18d21a5c4b2989098aca2ccc4b6e64c21a1e2e6b1a0e5212c68c4a1abcb96cbad62fa186dc8424bca2a31a9a88aada322aeba22d61ed65465d096dcc98c999532ee1aca1c764c109454dd072b2a8697d6dd891152ba18a728fb82fd9505fbeec9ada38ec886e5935fc394cc8ae98d33278ace6a83456d191352ae915305bf5ec0e53556d2ca29c3945f43556d12934c729ea1924850d15121a35472a2aca8355151b266465d511827d8e685fcce8daace7a8dd5945445b82948316e27c479aa8682cc625672dc17f32e59c8b2dd0d1820a520c5b9aa8aa1231214e18234c7297e0d35edf75b41a64c822a5b90223c94b421aa304699e20dfaf6d49c11aa072b86bd98d714ce9893156757416e73c11e439cf2c26082d51918a849d62da0915f45f529302599ca0e52fa8c8948ae9cf212479a60cc8c128dcf5b4f54959b)
(br 144
(k 8 11 0xc4ada0b519a8eac20d14345c8cd1b2b29e605ba3ab086c853c83334629ea3b4a3594d506e91d2b428c5e46495a768354a92f2868a7294354911721da669e6a8837430a5997d2ba7695a23a0854342cced2a45948e8af989434b50b30d620ccd3cc2a28e97d2ba15d335c108316e5e9aa848b28624be88c8b718ab29aa5b4f50b908d0ae96e5b56543420c264bf354f302945a91a478d505948f0ee3797608d18acb95f22c594b085297e3145eccb8c329ca33b4c1)
(br 179
(k 9 16 0x848342dfada05f45f9862d5b1212654e51e6b2a520e5222df9951820949caca8ed0b7425654c4624be81dcfd9a9684be98930c192c48d0b4a654c8b7eae836a37ab286dcd1655090bd8758e11e2c491e0c15ec212d49af624d15751d0f51e2354c6ad23a6b0b4a18d162b4ada1093ac5f4f14641aa2c4b2a32688b29712da5286dcdea12cba4a32a1ca37a1b13d4b7425652d20ed14adfada32232247aba988b69652ba0f55a4ae99922c22c3545a8bf0aea4a30ccd23cd308304591e20cd51c1495090e0995166928e08bd9c12cd5d0b3594e50d50bdaba768f505756d2cc619251827886556518938216259aba728ee072a4a8c82845f9e60e5704cba4a698aeada438424d30669a67a8e10cc8c55b4ed29d2966c6bcd28625a966c1a60b6afa6545d9aa728be8c52da34cf15a52517d32a3520c48b1186cc8c16fd9b32eb683840b739478bc6c4b5e0d51cac4b36aea5223a34a195182645bf66ccbada34266d5d4c55b0608b2a123360b718a609096255d4745e423a5c4f50bb1467882546aafa72ad218f1aa66da55843d5654943122fa2fae0a4ab48b48f15b41aa3959b2fa0789462f24a9aa12a72b12ae8ae8d499d18a72837ac4991424f559529060a3a0f15e4394ed5b4312424e50bd96d18a609dab287a98503d4a31ca34c84af6cd834a69b2210966d7b5955d4c5c3)
(k 9 14 0x42823cd32be84a4a15f23d5d034da523d3132e14f5a411e69aba438252355251295749a9ca0c31729a9da3ac1da698284bc8b33cd0906a9294949a84a8a1146ae9ca2b85e4728f35a43ac60a6a1e62f2af935574872fc0e51ea92ad24d4189314afaf256c2cc34d792fc4d4c4a9eae80949ca685791922327aa4ab48424609e22127aa6a0c92f269835472af2c486855b4d4afaba3b823257d25262b4875a6a2be2b69aaba4396221a26a4355d26a3257b24a10e3259b3ac6a8dd10d08a90d30410e869521fc6b16634cf302a4ad1aaa885d88b3042caa88618d54d5093b424a4d55d1253641529a99b4541aa3855d0b29aa434d91da1aa1352bab599319cf166433665c5bada21a3d5310d51e28c8262575651867687a9aa14278a6a6081aabe8688ed5950d0d51d610d33a5e58938464a2a1661dacc8654f162464a6aa894615d1ea1a6b2a622d64241aa619da0d3332b296d3d5291712ca15d67c1e269b2632e252364f566d8d0d311a2dacd96521464c5b59b584166788ca9652ba7aa129281093550d0c34557d0c91aaca8cd8c9b4a32565544cd0848332b599a424f54a43d53122a109354424e105b8ad192848574f5192bd9d62ba34c8482ba2a91e609e29a84184d4b30b312a698c13c5252c591))))
(br 225
(br 81
(br 120
(k 8 11 0xae9ea14a768768cd544574b39ca0c526acfa1218a27c374574a118a4c48d16c08491a2c47d3741f4d118a1d86a8c315219c4c4bc90d03e8a130d9154457457423a9a97a2d4a10beace1f48695d345090a12625e45e4950a12ba4c44aace728be1916fc26a848c8aa2c789ab3e08d1352da588cfa3a508624bea1216230c793147f029ac4ace13542460ae2cf83146856d59d8f73c5e4c49911a15b48e94d6fd6738e342534be8dfb22d7af6358868619da4e49aada5f4ae9aa47430cae8cd15d2c4548ce0d526a3155910d26ac8aa233e1351eac89675ec23a57495189302ad95173c2c4644c49594d5973046444348eb2a042b22565351794948eb3a19a182314668f526a3085649a96accafa1593142d6ad97b4d55d4248f)
(k 9 15 0xbd99f0b2b5e65ca8a121154245a9350bd8de474ae9352544e4315351ea2a28eb327089a96524a0fa5e4b299b2ce768179665674742f654430c4698a9089a9651656bd9117b59ced23d610e10790ce2dc72a322345a8b723a448ad59c2ba6e8ad16e3e8574c3038495116618e515c5b91d28424262859d1d1422fa5745348d314339c21395b4be82345718ab280f22c4848ae62884a32bc9ea4785e4528a11ca8c83385096715c59c992341093b4573145b97e3222ce4699f16733e424c500f55755b67cc7b12e78109595212349a82346651959c4248caf27a82da8cace72af6359aa19916e16ea8811aa89a2848be3142d4bc8d119a0ce1bc3fa125f8538d6151294668528d5312264ac8be314544ac8c52fce5099065d652a4b68b28d511a2f2c8aa2314a515126a2f6314a8935234234629aa2ca65c1aa2b5915446942418f3265e5510a514ebda4234a5ecc7ace8e9da0c9099284b711e11516c32e4586f3148e94e70a1a16559c2349a90916e2f8624bd8c542432e4fd6d0b5212be9ea18f59c2f8468c52fcd53cc2727a90d061a0e65c645094d4e10cbafa1824856d063ccba4231eb3ada2f62ceae8d29975f417e584c89162ce2fcc15b59b23433ac097d2ce67c37eb6961212bd9971914d4c31990bf5ecbc9aa7684645f57b31eb38091624bd97d31e6884395ab38be17b3125f56731e18f5ec1fd9f5e4bf39529))
(br 69
(br 179
(k 9 16 0xc0873b120b1384624b29ca39c7f0e107a8e1192aeb125946a96e0ce38257435461b4a6247711116e3547697e0f523c284f31aa2f9a62da494494ed23a165312d781da595096bc8f5f41eac48bc8c517d12a2dc588c54e43b42646291e17d215942fadb860925242454c520eac9aa1ce14e79866a4a12131492ab22f2212334f30768e5594b898298a1a1891896fd6d0424629e6868f519a395650bc9095957d4a5970474589c2ae8768c111d3cc47414a6298234d2523a738d991d21265ced0464c49868491d1627a91ebe80508b1254e15758917d65c1b35753923a2fa2648ea323142ba4c94d18a69af26a8ae8c2a9a2b2cb85487098abca1a0628e71da928f55f43025f4c4932394d086cd7d192628629073855d4a59f16522a23a3b4b68b296d15965c5b9aa2da1596fd9716e869616140709aa4355b252ae8fb1038ae9121ba535593541dc62909434484594f54a5bf059494c0681dbf4fd891a1312694d9afacd84743b42128a94d23a70afa4783d492ada1254e57d2c25c862847462b66057314d35e4315973543540b519a83ada7a8e50e516d3b5254a58f)
(k 9 13 0xb495d53c0c9574a6b12ad84e447afa4346ab0a4e4728f54948e90d0d51ca4354d1c25f464b126cc6995f5757917d2b62ba60476a5229a434494a69821aa1da6995f57449457d5d1da24a73a52bc97e17d15f6055d18130ab48ae8a6afa4a486ae26685e94d21a1864346a8b092908d3549139c30c544234c12e4544595351aa849da16ea78a716e3ec5b48c8b723c570aebaa5b46d15d2c224a94b420d51bab684c4ed54470a0e66833422a3b88f354839c217e34c454a9115304e72c25b4bc95d29a868534d3354355153cc1aa2dd5d19a304f52c591086af21155b4314ce88f21ac28728e15e5a30385f75e4334614bc9aa3023952908f16e2fc53a1ad1ad6165604be873d0d1aa41c2e4bf6fd895b4beafa70989594be9154641eae7adae986a9811eadfb221653426984796ec2b36094ae259421a69af2eb9c709a97d4a435486bee699895e4d9b3e1a13de698868db8d56d4c55f4b697981c5f5b353c0c55b4574d331483af218a5b5853542dabca522f23542a2bc9852650d6fd9303956d30abc8bc8c511e3ed7d179179605290d51e66045ba1a17d1d14357110d2fabcb3e04c9e6868e509c96a304668e54a48765d59023cc10c50a12f2312628d3244d539c1862948f062ada0a721c628628a72950d0b2ac2152be91e608848508d318a295790a15f4d53b45b811e60afa4a432ec2834ccbaca4757909923a2dd7d354f515f33e0d51728c8a96bc11a34cb906b14215c4c91d2be5a8be1620d5574b690d2e422a5086a9726086e9523b8cb85851d63ca73cd21))
(br 105
(k 9 13 0x31e33865d5f0ae98a1f59f1dc15a3d4b90f54a4a71592420508ae8e9353842f25089c9792b454463d3918f4257d242254ad19a33663cb5584ed11d2ba2b4aca124d4d5063d2119a849355f4f507a9251253343350926a509e24784f86f10e19a24221c669da2c21bc9a8d53c418f1bde526a7a91e03048f2ca439da5f9762b46aace1aa908870e11ca588374314929e24882d4a118a354a118a2b5213d49f0e52c46a9211c23d5291aa5087a9252e56b2dc3847a81b4f51ce5c8484ed19a37470a1a538354b705c96e43816a4f94229c43ab216e29c2527a95a08d1225685a93e6aa422f86a94d1093b45946a9ea1da3c42fa849ea4382e4e70b93c45f4424d53d42fa7a90eac86a97d05b96a354e11990d5424ed0c5085212509e26686286a9612e42b45957d18a18a4e4474ad5842b4509aa768584c53c45f41bdcf027d6515a6a8b2afa849ea9091e2d859c4396e1e62b49f06196512a4b8cd9892dc25c4a4f51ca5090e16e21c4f8c32555906e9e63b42ca5c85b96d4a4f548437430ce505a96e708314c33c4b11dc16a8e9350b0ab2484bd05cab2484c509aab215a669c22421212b56119a2c242421256a423357d3b424a4d55d19a47426acf98f5f4f51351352e421cbd1520f22541322f4be89f3d55908712a669827891e16d3d48e8cd0f524a12565c272424ed1eac791ebe89291d0b919a62824259ced63c8f58459c3156d0cd2da5f4f50e71ea92a520c51a43ccb91c23344381e6c797b4851d434a714c354568594628d559c2e45692a1da2e4628af9ea3552106a9e22f2729621ba314374ac9ea4f8ee21a1ba3348e90e2124b82b5291aa728b28cfa3a354ed2fc4b)
(br 97
(k 9 13 0x33e4f89524259c394838ad21c3b47886a8b39da2546689a9251aa344f117b0fe26acb9eacc835559242a891e0e11da5c876a5224a474b2860ace4a59707896163cb399f0a91352da262545073c42e29a9652da94b2e0c148414260ab2af90e2121ea2428496a2122f6df99719767ccd04a8ee6081ea8c8e11191c2cc878aa2668508909da2fa584e707a935284528b13c4c119c8f0788ee1bc12168d5f32e59c65cb3af63381bc7a9820c1484b39da06a942ac8cc9620ed5b48ea427891e4b8761c226a909592ce3d5092d44b839d972be6085e492b4659c73c92b3626ac78304669da0cd254e123d610d916a5443b5090ed09a9ce3d47692e609722ba5345f4bda6a1ea3b49a8f22c49723c424664cd4943343c866a125450719f1351ca475970cd0a114a338b123c4f89a8e510e2c497304f106695219a508669111e44d4334b39353b4c10494ae8cd284629e226a76a122ce15a1322b47f1dc12acf92e72a522982f2af83f8a91840991672b5291fce5076abe608ae839c8f1352647f2beccb3e0fe062460ada3391e212394394ad1fd6b060ada212304ccaf23325458557da31790ed0c53c5511ca1e23a659c5446723dcf0585af0a89da3c48f4855f14e0b095a768f10b39da3c4728ce3fb1e1e22fc29a7683f9ea6683946aaba1aa5e4710989e2a685e4bea12394644cc97d304f55642f26a8212568c1584948d53b4304e71e29080789caae96529a3fb5e18923a534609e22da575290848f123cd56fd675ec6b)
(k 9 14 0x13f26a31ea89b316533e4745a8cd1fc68c484162bcb3e3b99331e0bcabecf98f0b29894342f2614b696557cd568cbf0548de73d6725c424d092914d17ebc85486097e2a25748499ac88608a92a21825b4b5212908614bcb4607f68d6b1b30fec9ab24f85e4c8b7e16719d8f12e5381528e8d51e41522dc873941324f8b705c9322dc875645445ba420b915ab28374a5354438868dd1421ba43ab20ad3946e8f1182588a8a423b8668ed1aa384234438b12ce7a81aa9a9e233e564e10b2a72272574d53d4790b113225c152908cd3b456427ccd03e899464b13c4c11591213b4564f10b29da43aa24784c8a793e19c4386f06aab2a88e50cd3b48e8cd1aa7886a9c20ae23a4c5071674e4379ea12a494f12e46a89c8cd38437eb389f1672723545892a7a8ce12e0a9484669da1ea21c588cd16719c3d46f3c4c104a8d5564132ac9c224276aa2478548b90438ce1bcc108712e2cac8aa217221c1da5c8d5544609ce0cd4a4869ca5f86611d3544289906f3b46686a9e22ca08f2ce4b87695d1dcd516d2f25ad073d42da6a8929da1914946a9e209f334494b91620b1464484b391a6a9ea3385b4bd91a23a548c8a6a10e35427c439727384d4b90b2a6a13225d19354f51192f65b4b09671192c45349a97d2f2ac9e26085b4bc94f5646a8c98ac86aa424c9ce3441bc6a96519a0a95942a4ad1aa909daa884391916b4d4294355192da0b13c4be8594c4b7e5aca519abdace0fe0ee6cc41c4c94f1fd932ce07708d232355676fd7b564e51acbb)))))
(br 43
(br 207
(br 148
(k 7 13 0x2d2589091893cc0f12c43b462946b8858ca10728c56748d565350394d31c25f4242394c5655590ac97d4253543432eb385f8b15c44645486a9672fe1ca31458b3a4681ca8cacebe86997f18a9f9632be142699e23ac314e53356917f2fa16a738eb0cbafe72ab21ca1622a412a6645898639d7d1f4868549dabca4a0e534c3c4728e162466c376d9afab385085c8a134c146d286ab122cebe98a0e574c384c499968d5f5e55d)
(k 9 15 0x2b266a4a2d24d51d09a92556c3b492af2ae8574ac9353cc9281629a8aa17957525115564990a919915258cc511523a3349a89294d163212468e9909146ae98a758d31631a62128a8b38b14749a9c218d574909091791c257ccb851b1a425393b42b22c52519a212519ea47afa3224e4212c8ba60d35fc22c7292ab3864458a120e50f524ad9aceacb2e21234c908424e118a0bb74cdd9a6ae8849eabc82c666d591b35a57f2ba0b4ac6e98bfb8232eb3b0a084b22e98708d359cce8b386cd675649ab2ebe81b28c8e11a6a691d1391b28ca9a34c928ed64456484921062a9a9c9ea34a57cbe8394849c211e698c56cd5d5e5b502228c8c55a525062a4a9c85ad9d2fa9a8be95b2f2aeb326a82c5711630b1b1a46ab2171314c48bf87a8a918abca7e0b34946288f0b5b1a624bc9aa6985658d3025e4e5534312322698b3a12c68588b896b424c0ab612518a6995f5e55d19715d6046344d46290710932e58d256cd7113523a12534c3353f5357f15f1a6354a68534bf96228d2515f12a8eaf2da82f262a721712c465cb18212cb9636348d2baaca6a1715a4ae9354946346995d2624d51d6644d4cb89ab225745a4a689a9395fcae98a04955f58c24a588d519a848929a6c8ba61a61a63cdb31390d32128cb1a27234d9759cce81b34247298a34d5d1592ba534f55e57d3c422238431a5f8b91b22c5355c438434cbc97e1a64d4709621ba598da9970d50f158d8d2f2628af93537e1d62bec48e717f2fa6ab2e135744355bb635c50d322a22a9a85e4d514670b220c54541c2da8cc82cca31768a92165cd5235591910729a2c4872af21793ac5e4588bc94670a2aa683443b4b917ebc9851852ce0b31728499956c2c45caf26985f4b11665e45184c8b118928ceb0ac97d2c4cd0b317d4946a972628ac8c512a2845f4bc9622e25f4bc9a515b2cc5f4c528ce15750d))
(br 144
(k 8 16 0x549da0be865d654a4d33d4b703149114a0b35eccb98a16acd834c62ac2b292217b32e5f4c796a6182d4c3116314a523c1615b59928ced046b320788314d31da9491ee7ada574f522a375390d305a91a34cae91d2e41512644588d2ec5a94a1992cca88598bb234628509a61095440f265c9114a424c528ced0695975f4ae8bf8ccb465f43b4ae828c8d335090cd2c5653d4534ae80b247877284598b134cf13543eed981792d4832fda332e2c21ea335291aa21a3b457ccb9165b59919705c8d547486af216d2d4ed34c5f4768594b947432a564b51aa0a93446a8cd5950d4257f02fc9934c4741dab29aacc8cc9e20bd9aa2c4a31522d4354b91653350d02e4539a6ae8698698cd5950d0f516a6643345c9a6b6a52df82da474b96645945a8b29721592cac09973350d0aead614627c29ac890632259af62ca5357f354334b68cd9da06aa12335652da868cd97b5752973cf3)
(br 172
(br 106
(br 191
(k 8 12 0x2644685b1a65a96614f0dd1665a94a30c4a97634c669250cd424b30f52ec6186b27c34c1391e4bb1a6166669c20794e430c92909334f5068ada534664848d34d4f123c0f13d4bb0c334c5f8798e51ac7d92e37a6641ca2f8cb8b523c332df8b61ca35b7607091ecbb261ca654bc82cd1526a3d4bc866c6e9665e50d4257b28c0d6db9bf13516eeb8234b519a2e45b97929a3d5a3115062b7a664b31ea5359b1151b22f22f2e083d477754b38c56d44347a96d26a949976cc8b)
(k 9 17 0xd2b0a07d92230cd28f56356d15d043495714d985ab7ec6af21b737e6248316e0c3116c69b72f2af8f28fb322625cf5ac1ca34dbf0e59a23ec4a55d73c0dab1a4348ab7eb386f58d1460d116a30ce51a6dfada5858901ce479a6df8ae9091f69fb0a5f59b10d1bd18a4358504356b2f24a814245a1a66b1a5f427c478334be91e0be4f98609f8e52c56d199614bc83954f5f483066ada0b5186365bf614162698b55e4be966dd8bc99934a37a6dcd299921ac28598a11652c44ab1a1b7332d9afab382346e8cd1ea5e48311e2a2424ed8468c57ac0cc896f59cb635cf2cc0c359c951421a253cb5862b0a5f4bc9061c22fa7a91e16a31a5f4d12cdbb0dface18d344619255b4beb3651b2e10634c1a6b58694e52a234cccada18a34acbb0a1c2146629b30f165c2e43c4b117e69af2df865cdf8f134ab6865ca118a23c7db0a11e20c51878b2e2fcebaf29f8be9790be9796ec21abc946cb8be96d0bf1623c57918ad9a9ec98e6828cd11865759b19932ab39611b32ba634d1866d0d36668cccaa2336cbb222da574bc8bca9a22a57484aa23448495d0b51e2b6884b0a59828d6d3142da336634c8aba535390c54556708aada574322a8a9abcb6a31a574b6a52166070932294bb16a4182cce128c10928cae8cd1a6708b523d0d0f526a435996fc1f720d0d05f8a113edfaf2878be9352ba1a625d0d1150d1b1a6550d5e4b084f9bf1bf4d58557d7b))
(k 9 16 0xdd8629090849c28a8cc9eacb83146ea6a18a39e758d9495611251250d12d63cc5a466a4a4d56d09a98a3d44d56557599070a2abe972139051a72b69ca0cc8cc94acb95d4e4f50698d11627a8ae97131472a9a326212bd98106e9863ec84afe5441ca2d452ada3ecb1b1a27233a4687a8e516ab68c48e5375974d4f10bfb3a17d6742fa4a8ce98a3e85f99a5b8d19932fa59d5d16d1c217f4e48495d3145fce54d4334629bf17d0cdafa3357f3942fa6285f499394e7494394b28272db999146bf82649cacac691a24a634cd0335bb36666d7f5f42f66689ca7e0469a29c85aa4accada7aa5219b326758728bdb1266ca519b38416a388b11723343347f0cd34c22c5457922a254cb91632665ca314e7585899a16226509314f315113e0d3334729621795458944417d314eb1a60c50c516646b362be314cb8cd2c4e506c91634c729ce928424eb02ea12334e5052afe4fcb6822d1517b2ce84b2e1162dae793f6343ed5166c085132dc97d3946c8629793ad651b739e0a32cd7f13f0d118a2cca365d892dd0d))
(br 200
(k 9 16 0x3c414a789293b42dd0d0ae8d13c42e5293d416e86a2a1421b215d29a4c9a6598b904ca9a23234d392ba5d8534ae9c25b9aa1ba15d2e59b29e1723746cc425d362461b1e4385fcc7afa5848684957f32e63d631252fa594aeb3216524a534aeb665ac20c534ae91524a59b369f92a1c21dab0876a521092a26888f14278837519142142254479c26a822a708d966c56c41dbb109376bf86656d109464a888a9c2cdb9e16d42470aa22129a9aa1da26a3b5094a45b429476a6a788788d909a9aa26509435971351da14a1da70aa21152346e8a509a932224ae8b086b2a2469aa84af6598df8b68869cf65d6b0b8b9e39ec784e49aadadfaf637ec993f17d10d63c65c76ad632e63c3547690d6fd7b0688ed6fca7b26a89760f54a415d212c49c2868344831421092cc509ea6a96e5184a4eb1090848a9594851512950d054a1a8a816ea6911434d9014a5d906738f31a66a86a93121a6e826414686952355510bc97d2a44d47916d2f6b18cd89ab3231ebeaa234d3909a9392a4132519aa849da5f83557d2ca16935478a9a584212b290d1da94894834c75a52354891611d65482244096678a4a0b0ad242525574222355250598574b31f66ab6aa69b20a527c21294aca5353111908f584142929e20b197e28469a4a9480b25091e14228ce108915125519354c333426a4e4668454928cd65c8f5f4b081a24d5093d5290574e1454465390ae9ea212574e128c2ba3b8b3212698a69251f6574cd3542ba668548b94541aa798e14250d0295b55348689495d3d40551f4d51f6434354d310d425351092c60ae97628c8d26a34ca116313f15d34c1b466b1ed98af8d35fcb313f255253c4b1)
(br 179
(br 205
(k 9 14 0x1da9499921a1291aa668949626989891939431a664ed34d290d14e40f5355390b30cd3d5295944354d0848d31e29c8519090e579c31a729092cd295757b11d1da2129285353915d664d51314358511d069b7a39484999354534575091a678839469a9a8681666aaba2da7a90d4a5890cbbb62726a87a8ed4a45344e4b09da31a3b4788d9494d303b56d24a534f121a2fa949ca1d35f4b0894ad28483d6b6b7e2b66d4ebc2e2e237e4956d79d9963c5b432ab690d4a4354b090d0929ea1ea3b5394a412579cb76648b0664ed4e46692516519521aa6bb21393b4589ce698cc8d125221a5f45f5296c44c494b2a16d34494a4a728b28b2ac217d4949c9610b35948d161272494a71992fa7a81eab2af65f45f49298a385294257f16103b4cea4a474a6b424a443494acabf95d1650cba72664d52c234a86b0a11d29a76c20c51abae38599951f6db8744ccaba5943c54d0869291aa4592a29a35494946df9976253f)
(k 9 15 0x534b29b31a132a5949c821a728d36554d0d0ada5952913914d2ca664d5163332788a68a333286b4adf8079b7eccaca9c81e2d0ada5c4b28dfa1a98873d0d1890cd2e43943b4f16fd6d039e61b3276ad6654cd0d50b1146929e29485ecc48948f16fd6b4e42724759906ea1236472925434434668669ca94acadc97d65c332b09390f10b51463553906a9e218a76a52b68788d55340da9aab6a72262b1961131131434b0bb62725845852574cd9b4a11d4943768eac20728d36fd2531294ad212927212ad299932ee9849472a720c51ba9c8bc90941d890788f55e4cb9aa475b30a6939252729996ed7d63c5345f4494b294d684cab6e312342655bf08f09629c4a466494b7e71cdb9661896fcbb7ad630868d5594b08685b53321955b4b2a5214d655eb6fc069a1a98939332df9616957b04b9ca34c2c21662ec494b13c5a1059ac2435650b29762ca5f4b34a46f0d329c19d4952929a1e22f286b4adfb660d50d52dda51c20f1684ca86aa7e23a4946a8cd66472ada0f52c4768d517937e8e8948d54fc4a4589651aa729461395b49284a56d31a23a5b5a573c40e3556d1292c25f4e158c0a69a25f56d18a519291aa729860f51ba2fabc85a8a717e76a7234a5e4335955343c49f8e7494d36ed7f))
(k 8 14 0x4f90a2dc3d47691e0b723c4f8a618f29c16163c8f16227d111ac14d4649491e1513c494a0e1292a2508a894a27cd530c1992c46e847b1ab698516d05b605cf06a88f6153f078ada5942ca3b4cab9e4fd6d635290b90b29aa2d63650d6346eaa25f59708687691e8882a25845b23c359aa0e55b50763c0f11ca9293116c2c2478888b71fcfb5fcb317109491a3c472ada1ca1993c47f2a2385070589ca364758be96125270a221ca5842355104a56d30a5f59912a395190b697d2cce1354332364b0872b02e7865ce511e29d3f2dc8306a8ed2ba948618ed4c465c86961494664b099721a0d296d494eb2ba2da65ced1c294a7e0bfad29494d1aa25276835986728384a7078b1e618ed544a3))))))
(br 71
(br 120
(k 9 18 0xc1212c6862b3a9281669298a6255d0aea4a9c86ccc5232a686cd712ba31a5c55b0b1afabfa6a0f53040b13d45298229a4a4534b0a32252544aeada6a8ce0ae8c366460ada4c4a894d41c65c574a6a0ecf99a1093d45285348d41c166cd8a692927c16d4a4a129a142c78a516661a4a16d4a4b09512ba53429461a326a8948ed26a08d19cd50668d55348686a8c34d55115d26a0ed2ba3488d26a354b31351ea11a6a97a8485c4ae97b2c24685352526a54982518534ae9ea4342c6b68ae8b198f334868a55c4294868952babe94d494534d503e95d354868634428bd5c48686aaba848be98d2ba60a6a58b2223a32e9f8588edb666d4df99563c6ccdfafeb184e4c4b2e9f82fe63dbb366f78d9b2e0b1182c6b7e322655cf6645845345f53958c694c111d4257b2344348e8b5058ada92952013230cbd3d452982a691d1292c233a5b4a6a7e5f4162bea1216d4a4334d5161475994951901a2cca5227208519acca5276ada028daf3b458a7221262458a52ae90d0a512a2c4668bfa7e2c25c4b495d42419a948c31ce1466ab321712c56349428c528cd1620b14e4c4ac62fe6253f534c5053539314534f515d29a6a87a8608b9494870625390914a45caba4343b46a95d494950619312ba338b3334d359c5b48691d0da96a5347a8a69aab187a88e94d354d34845e42f6635291c4304698b16a40c30fa3348d17a2c427eda94a6283881acd1242529aaa681aa619a617a6081022c5bf0ceb46655cf30c5a8d16642c484afa0b3b1a9c82f4d34c458aba31a68c588b18d3162da97d534f515d162304304b517f20e162272d485fcc31c5d11631827397a16d32e2d4a695d5ec2da6094d5fc34cb1852982c68bf99733ec498a2ba63418234d8d5b468c8495d5ec16d665970b6b3ac6afe6aa6a43559)
(br 112
(k 9 15 0xd50d54e4bb1392d44e48a8a90d52d4e709a96a838b49990d308e95230a84aa25757d0d523a57498a1a17d4345f4c69514746646644ab1a8cac216d2c2768588d54352914d67ccd08a9762a44245748a90917f1b5e30f522ad082b48329c186768f541ca3058a1a574a68bea2a119534af92920e574d53359108691622a5d8a908a9762a5690f522a2c23551d2d416a4550911622a354455970831aa475bb1095ec6719b33223a84a0e5184e45f5074e4ed1aab694d1692128e90d0ed0991462ecd51ea33e66cbd98a0bdb5e366cfafa5aaba29a63c27284afa435151e40c6ac28e96a079474948d305f4c4b324fd1d2525aaba17b2fa3d46aaba0574c51aade8d35f54d4e45f5152542fa68418f424a78f22342ba5a9696356147498863434d195f54d0b6a1a19b35ec697b2faaea5266ace1ea3348a90d11519a5348696205aa729496129a3d467d1530c454e70b30598f24c8b70b12ec26a6745e4c299957458abe5a8c297b0ae8ceaf8aea0e668a335559)
(br 118
(k 9 13 0x574848bc97f4e423a438c334c2f2aeabe1a55c53517d0beaa24c4b91512628485751d262cc8ae8618c111a41c6aada9484a55d29acf99a03acad2a46aaa24d4a895d2e4a89315949a9d6294c10a88d366c22ce7186172294d54e430aa89312ba594332b28ad16630c6aa6a848285511390aea72bd884aa2468b28849861226aa6a1992125459b109594a928c5f408923454a0ecc909057cc35b529335910cd12939e8391d15d1396942ba9c8aea3abe841c8eb3219a574304aeb42948bea72b691a0794e484961083ada5848d1ce0cc97b6853929ab28b0a3a54815d30579534b085f55d4a41824e4f517d2c23549115d2ca849320956949282bad7a7233e92afa1ea182335254a5a134c6348496127219f4e4272cbb1a2f6b08b08aea524e5095f41313058d06aada5945ac67ddb5f4b0a722724a5096e4152668b0aba06f31abe8be98f58539694c559c1392a2529522f22a49c9a61ce1516bccbaca0bf99332eb295a8eb7217b594a8a1219918ab28c798634a17f326e581a44c9224b8c3594c10545794746185aa1256ac21a62a411a5185498252857cbdaca584ae86911d0d256a1286837a7a861abe1861827398ab684aaba9480cd2122daf6468c50a116a1863348d18a1420d2569a61d8544a515a07734c4e4ae96157cb51545444a43c909314a335521)
(br 122
(k 8 14 0x3cab25745889299a0c12dc62ace334ac8608cd4658d15929a588644c14d44942c5354257d0bf80f22d48d0c530d6d4e416a46a12ac8b108c8b7494be99a948ac95d19a47416a23a60a420c1494acb1a3342b2438cd04c95f5942ca5e9822b5214249aafa17a314568b2a722da5f46296a18d4e559056aca5b5210b69652b431a31a2b450b22b88cc98d5b5253352934c041b2262535159464a314d26a5743156709f94634c5347956539034cbd1a52d26455d5948ea422ca5641a6b2a4253431a5ed592d28c99a1a61792ba5889a95d67cb111959cacb1a608cd08b4847546698d0b71a6928ac8afaca909354257d0b6ab259c5ac619951652b2186b6b1a6686993506753518a518cd59509046b3a1a6694bd08d335214a45749a8ae846946c884755d2124e56704696d2ba9c846a12ac85948d4842b2af8b72ba41ccd664d5)
(k 9 17 0x4a4c526a18a4d46184744c83ea7262916cc86293524218a4d48b13901b48d0acc530d630588908b1332544c516c18a2553522a2948e9165486a82d5251aa4a8871390793142e45a9aaac82e4d5484d308d2da4d42bab3869a428e89a846aba16d6251d35415a2f42345eab29a8cd9712ce5e4aca4a2f61932f6b2a428eac233e4d44d4cf95d2445fd1d12526a475970ac96765c18ab38a895d485af1392b25348e859cd4b1a12abc9973149ab3e4182420da4748710c564908ce22d9730c34221d251aa1aa495590aea3a909a6be8628b915d061b1a575594d42fa628bf1b318131a8c8c508734d670589a510ecbab292a52608b097d0234424b15f5912b41094d48c8a92b5912b259d7d03688d565290ad5852506ccb68b732e928b2925585674744d4af84c85b8d2064c6720c35aca468468a928c58b220b294d2a49906bcb757484a3ab3a1a045a3a4a46192e08b29a4e49a95d5f424abfa52738ae9290c12ba739621391252ba29a4e4aeb3e272d7b1a08b574b10b124a366574cb98f475095f40d7b128e8b1574b88595094c4a6a1a24a2d22fe39e4584b8b52a5092ba8eac2b38ae85757b4a4b08bf99f45408d5fcbcada57465d7d4941826cd9f2fea68624468b12c68a822cb74250d564c518d2a25741bd332424569675f519046ab2332b3ada0c69092c6b3afa5845f42356329aac98a9281cf35e5eca91092ba62ac2b3a3a2122c6425672a210929454b228a82a5892ba0c4ac2534a9084ac2574a698ab38af8a6925235910b52a2aca1a68819c8d0bf99f534a89652ba47418aa68c1332594ae91d2c57d054a22594654ae97b1192badda3ab08b08b11514742c4b90b113e1a52fa2d4a9475990c50b72c44fab2868ca95d1912c6169634b0a322a4628b749529334eb)))))
(br 29
(br 267
(br 134
(k 9 13 0x15a2dc60858ae298b22484354c0ab2cb8ac84a92119d7f0264ebafe5bb2616ecd9161bb1fc67cbdace15b28468c52916bf8d614621c2c4e71af3366cc5ecc78ce21d67011a518fe33a9e2dc8315924217223a234a90431a66084a8872d42d55905495a3545b85c8b734c18a76982909260e55e43759119f1975ac65d9b0528a95942ba294c55e5b359c4248a8508c516e72ab20c11527686985c952798b74848b1dc312ae94d08737eac819d6705b90624c69b7633659c871893226054d06a8a542418228ca510e768d91ce90aca12164c5f4c0ac22b2b68146528ce39c66c876142b45188331e346af8c98a6af65f4d2932c8aa21462c4568930ad15228c5b9d60b11dc7384a88b19cb901e46728c2dc831265283cc459522dc875e4bf0848e719a698a30439025487991a0b52342b4e116e41848417a438e15442dc70a12518a890914d59c909522626242945896e1a559535304990e10cd98f3665eca91c2b386c85458f2fa2cad2952182698b74851d0664d9afe65c5e4cbb1eb388a9090a316ca6ab214a2e521314a7)
(k 9 13 0x59d39242769350645654fc73a4a1ce3b44548e9e64d43841e4f51ce6984851d19b3cc9aaa20cd24259cf30bf0672c45b9d62ce2ca9c9da848d79211dac0862b7626ad28b390e485650fb18a4855111d1dabcac21592d459c66aca2dceb0670fe73a4a1622422724856d23459c58aba334f509c92559c669da0aeaf2cf865cbdaca13f2d57959c5b839c7a9822625e4f34851d664b905091628c5b84759717e2f22ce5e4931670e15e48b41c5187d96e278bc8a105e5091325297e1675ec2f6d7afa17ecc8322bd8b76bcb3ad62f21bb35ebe94259d9728c6cc5e5b51b323acc8b71675ac7381f450870ace418fb65c8b19c2fc618b116e22c2fc368790ae8e11ca5889a83cafa509162dcd30b295126a7696d179574b085882c45bb5e6ed6b09ab3e14261b2e3666ec57ccb93567c53cbc8f51cac48c32957d3042fc1169c91d16b575671790be94270828471375592425a8ee6a832e60a3a16a11d1da799252e45c4c497932e29a57559304770bc94a32e624468d559d0716b0669423f86a97d23a3045882c59721c830c529a624588b395118a4c48d41ca30cb8bc997564355211dc66857d7913523a4959721c2fa4949a8c541ca330cf1))
(br 189
(k 8 12 0x1829a8d186a90d6fd8519710d29a3323c5cd060999315a56fd6d1a358410d355a332e146146789290bf32e28c53a1adfaf21992b2da8b691d5e46554d0868f13942725656d23accb4a16b212da94d73c179475611a13125e44c5a55742f2868f110d3054d6bd671791ce3d45f4b8b2e1da39c7ab3a0a75e5bf75c43579252df97e6bccb9a61a217e30ce71793b55101dcd54345851d021adf9263b8bf14e768f54242ce1e276ada189162334f31da39c6aa1a1516bc53997475994843aed19ef1511a6cb9b303045f8b120ed1baeaf8b384d4b69eacb841b66e7859c668d33326a8498a33c45b5290669062122646656732e518d30d3152498848d329d0d6fc624b095d15d22a9082555d0d52ba8aaf20953666a8a88d34354d6bd91)
(br 209
(k 8 13 0x4582b45f9075c47f0d2ab221a322cf8376e6b1acc9a52a2b888686643d58d7346fda55642dc569894841827890d27e354c4b22b6b2e10d304668868c52fc434b68df91a0e524233e608ee6a9260b912567c871060c121d3524a43559242498cc89a96d4a486916cb88382b4e516d3b52919715a3cd0d1e23f89084596207724c19c83354b75ac24a10eaeaf22f23d5911690a8b4a2523b579644bf10d0bf30a182c491a10e3c47a8575b35e4b109a94a2da6144b8e23d420c3847291612a25c935e4d55642ba5b5890d52da2c46947a95d32e8eaf22c2665854855f)
(k 9 14 0x30c588aeafa21a6658518917d4e4674caa9a31231224c519c23125babab38a68afaba2faa899948420ede9092a232a6149aa6236a2a28692915d6246f4d2ae2e7b2220e07722c4b83c50d1ea394839624757917d10d4c4252354be92628ce10609095f49485c52523acca3209725225239c2d48492e628e120c1aa0a531454a1abc886873a4a0c48e75f4c55752922db359c252468c308b39c2bac897907292628c3947f14d73d672544a4624645354353118d070aba4947aace2fa0d521add8519eac6b2217d49486af2ccad62d65c4c097921234c23ac4834462b1238469a9a4d44d4589891c2b8a1a26a0d79a52558957529063486a6a495712d20872f2d79915759956d9f02e54f5646688aa422fa4948e8a7adab384e57d26a4759f1290e743439c58b220f34345cab22fa10d24a5891d5c42b2928315594348eaf2cf85c5952da09292167d5906ab3e9cafab39160c34946a8ed0dcb0a0c5494ca8e88f153d7d5641862cec68cf962be95112518acf9c130abe851a1aac91d5e42cec680cd495814a5a1053d99634c2ab20bc90d664b3a9ebeada0629352628490621a698a892110e20e494f1029ca56644d4665254252930c1827890d475716ec0ed4857d1311cf59c4c4ccb222fa90ada35e64464454521734252484ed21a4949a89a962cc89a91d1bb2426950d4c57156c16acc8cd2520b14a41b2dd9aa5b89490d12930a1ca10e7885a8a7435892342b2728f114e5882b4418ce6a9460b69712b2468708e52c5291ce1ce2dc59c909592341ba3b9628685196733e6a9161512428685c98d0b69512b2869356248d0b70608b5564908ee6a9262da2a2be83042847121c494a33c46a833263490ada768519ea3941463c59118d565354a4c35ad97))))
(k 9 14 0x9aaf6494159334bca4a1da7a9351da315970ed5ed6d1911255a4c8ab65e59f15f68d5d09f9255e459d891215ed1d0cf8d62b26188a93524a5885651526ac491d0c12b62fc6986b39d7d18923a26a4757b584b90538c5484b385a8c31213156d0bdace314e50b10c556417a2e539645351672f218a65cc306695965ceb0c898659ced1972ce73a4a2f25b416d2d58d13edf8b69252c4be828c5f0cd41c5398626a24268d6d624f54a42a451827c5190e1621ea3158909ab3e8e92e418bc9673226241822147990e28c125465793125f4c559ca792ecf848492935664a889a925305916bca7b4609730451af6358928629827d81624186297b1ac9f0c526a186cb8df86fcd79eab38664f5212c8af651a0e7880933356713c28c5f09716e2e40ce4a89f14609519c51ace2c8588fa314830bcb5e67c628338b90cd17207e2ddb359c5ac67d7d0b916228c59ccf92abc8fa3148305a93232e518be4585c8d191630c5b85b9267d85e47aa521a357d6b2ce0b522c5ac9f1ce28c17918ab3b6657c9767c3642fc831261676fc3d5af28d7b1acd5)))))))
(vacT 157))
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
(vacF 135)
(brp 125
(vacF 125)
(brp 110
(vacF 110)
(brp 155
(up
(br 70
(br 111
(br 97
(k 9 14 0x1392b2434c09cab293d02deaca1a1912f6b0a1226a8a1ca2a24e53d1475142b2a2a1a16a3024e4a8a52544a0939395651472c6a28565454342709c911282728a89394f4a290d1dd85066951314568ac9472225984095917b51cc1859cd69662b232aa38a12cec597b6859d42466a8a11b21233559059a36a3a7a28e28451ce51520752a42b251ca596672a522b21a1312a3a129e8448a91722b4ac8b29733165bdbf32eac859a8e16f2c659d8b044a8ebdb42cea8a86ad21392d260ce50b4983394812a230255d5905685998ad08b3ab2102c18508b38a11362f8bd9872cd4746c5a4b28a28d960c14b3956916951418a8d8b49813947f14529660436e59dbd1b261d6960da116905c54b62d455645a4a58322bd9672e6b495951494a8e86a9a0e61710b8b2a2de5c55962cc5514eb0b0a8a37e2d2624b0b06a6862cb31422bd5114d18b1452d255c7f6fc16360d3d061d692bec19bf5346f68415e31474aa2132644b2a1a0b89a1604c3828486b4284ad29e8b48a2ae661c5a4c4951322bd8364c5187173624d496612a5c4e96054d51c59418b5bd512c258d3d44515)
(br 98
(k 9 14 0x51c274a51452ce545151092c2109544a529c454eb0c58d621aa6911059d4d2a2a3a2a294a30af0a684ea8aa88a329414a51d093ac29a4e4490a5544b0a2a4d8151454528a69d6a38a69ee41829a274a2aa2528534a12a25851508aa8e7593621a2a252827457a8a544b0820c35ace5854d4542f6a6862d4d454eb28c2d27290922a5144348aade21a0d1424c0a8a3a89c8688a55144e54d14d455670ed22a1656747694d22a2b8a294d0f23168a94aa8966378b98a6b3e3ac1ca5a54d44c5448490d5644348aa2202c90915c8329422a1453356f10c29a8a9093dc0b2424a50492725a4810a8902379633dccb95f2ce28ab7ab216929ab3886915204244b48a4945424a55cc772bc0acad2a291529aee85084e84e946a88949692126694a0428c1a12b494d5146045cd4d4550d26c06f44c32ec2ab2604e50b3a72a68bd9733022e6ac82959d1da84a8a195544a28c0a9a8a8425291935345645c8b8a12a2a1a598b489c9510c1981395115945945a4c08a55150d1572722f6a887294530286a9a1395345349c94a4451529c7b026d1b15104e90626d93425450b99471592c25a452a12a2864cc0a8a8696613a1472cc6c8a546c5146ca1aa6833452aa2169302c99612a2335450d1ae65854d4549f)
(k 9 16 0x8a94ec59450a522a4f93610d5a42be9e961454ab02c8f922a4d819c4550d26c2d4222c58454794349b27c444868a88a894a51cb0a2a5597210930e3b82ae84a262122b2a58962b81dccd857294515595bc4e4a296930e5445150905450915ca560c22a848a29092bca885a936a38c296961ca2ac662cb98a296916ad9873cac88495111d8b28a4f4cab3e32ac384344762dcb0a2a2acdade2a214a615451690b49736754522a84a8e2d2544282545bd2deb182c69e94d1e44e4a493a898b4a8a1695148aa12c18de0848be4e8849590be1092741ac7962c0792a2888d6b18ae559666a85182953d29a5587c8b1037a7a5947e94d26c534a71112ad8b05ca7a514a685a94628a534ab59c0f61521e4ab5a50d04e84258b1fc5f10931658c1fa1a9631fc571092c653844d4d2225949e8889453f43128489b4347b0594fd0754358928a16a2a44e8570fd2122745ab12c189e85ecc4ad25950d28aa38a28b49452a24253d1fa28a0a31522b8755a50d5bc6f2ccd107d0a522a4185a53d151454a688a94222a4d95e28c102a88604a8a7a889451592de28aa3a36102444444a393614760489ac28a9092cc5941476054d14a9e8294a109f2cd4502b238ad2654a5424604b494d1814f45ec7e969146a88b88b32ca59c534b29d2a3a2a0830671424da7a5942a27e8c09854f4b30748a354515444ab0a69452cc534a295e0af29c424a113d2a2534164a59096f41814f4a29411c420cfd5bcb304f5152bc3029e94d296594b33a4a50c0a7a5140e964ca5425590a114e30a514b33b41735a5651710b36153d151455111eccd)))
(br 119
(k 8 13 0xa291503e96a3342851527c222334e50d111218a52863224768a50f62c2c79593ac564b894a62a12a28528eb0f69e81ecd10a550462d4f53427c4f453c9f60c3183d8a53340d92d2a7961534c5454bb029e2d54527ab483145d0d12054d053d93142a293d2951b13d4442b4688ce82eecea8e5dcc9973675592c28385a59d2e25298a4f5090b1a7a5342724f4b53544e418b5a54f534b098a8a9561974e42d2b2a2251428c47858d072d42e2838314a15dc11e33a62b7e33a50ad2a2a1218f2225e8664b199aa28d493905489d60c2c2479761d6a3b0e2ca0d6b49a93954d084ad257cb181095ed612ae57cb191ed781815a5472aec39633a53d454c3)
(br 123
(k 7 11 0x5045786a8d128c2f45a85a8a73351514513d1ec09b5a5450cd4f4a5068ae632662d4f534062aa2285455a50905a4c4a9a628c3909042569204b286f53d8f16531628453c8498a52a2a5d8588b50b561c515410ab99d2d4c08b9aaeac9511595a53d42429a162caa2a0ac8acaa2cea8a8498a28a13616a1635fca54253d2ca0604b496a5153d42487344b3)
(br 113
(k 6 9 0x166a296a28abb96f2c659a824442d4a894d29e8a82cc8a96a14a2cca6a826686694d0a89635056714d284334524c29fa19a364544b34f51128a15144459cd9454a7)
(br 97
(br 131
(k 8 12 0x9c9da30e15e14e30e5098a9c9515340b55bd090cd0cd316c39630c4a8e19a18351cc796ad2a12b48a696305aa1258d5f4e411118331eb099a4a8d50d91467aaa29e8614af863c8130a2de58d111851692262f647b2aa399aa8861c32abdaa2c18bd8c7ad2544a70c197b54436ec197b5a5475345a45ed4d2c62c65bd5f1ad0c3ad2316b7b1e16f0a35c58b445514f515040862ab2cb8425512e2544c51422a258caf1bcac85845454d45462902067274ed29c2d28497717768c2d2534ac95e066b3257b9eb9819d3145a8d5425692cabda8e0a8b725a58f34232a5a4ac97104eab25c5bf062ab25085845693d33ac78674d55642a4ed545095bd45)
(k 9 15 0x43462ad23ac2e6a28b4a1acb821259b4214568ceb5bc1295a4a6945434244b498128a8a859b1e0ad5142842b4ac87b5a459a1a4556f04348a9d2238fe15a5d8de0d6ace2ed451694f4316b38bb5342d4166b38a1515091451455dc1aa848e528ab48c18bb5350d14d14628a534cd0598a691ec78a3545152043346042ee2d2bfb665ed452cc3465a5455341662f97f3065ccbb88702f951354792cc28ceb6740b52cca2ad23ad3d424514514548e55a428a52d590a28a28ea848a289211e354e55a4b304a577296b4828c47ad2a2a9a868354cd0d51d2265510589d2354654a296930230274ac29e8748584b8aa2d483c83aad998961ce914623d695351551c28e1fcb321a1872b258d854f461458d3d455110e519a364a483b56715918159d0d19aa2852d1127a11ea281ca51a8a152394af0af1590e5204a30e54458b434564a89492225049e82b2ce98aa28514a921210928caf063c2857f0a367509514c54347b5a40fe4a83b41572c63d8fe72a22b281fc5791ea28594a09ca1ca2a56901247f13a47a8a8696606f3222ce55ccfad22d22ca2d2d08de204695594e4e515928ea88729590594a918ac38548d90922cebb94b395690a58af5a45dcb3ab2a2a1aa681249d14d3645344e85a54d2de8694614527402aad2509512aebd9761392f43a65ed9f2dec58be4785c4b4a9a8685e90d03db46a6892518508a69392a22758b04913a628544a69570cd5a58b0729515a4c523c1614f5b92645d63c1512ca55d8b2ec5790d05f1426c829a50b425190214d2a2628b78c515e8681516254d2bcb08c523c2a2284d4a9a4f49951c2a2c282e228d6f544b09634f511454a7))
(k 6 9 0xa89651fca28258848ed1fcc50a29a24381516b4a38508f95354f45435aa88ac8a535a5c456864d772feac8b49511bd9d51d45424af))))))
(br 90
(br 138
(k 9 14 0x312abb3a1635e4b087186b5791c62c4af594102ca8c2b5aa78655092caab97a2d214a63c37c2f44095e58d696542ca3c89d55c31d4b3f42f24e4314c09f2ca835591167604b8b5a29e2ee675690f75e40b327d4716e63d610b99f22eeb38d9ac6ceaf218e418d15cc51ad22dc791020e951d813ba1522047cb3ab0b2a17359c0b72bcb1aee15e30c664d58af52d8f5a5ad1612f21d22a4b08388e95e5cd1693325e495075d7314663c5baf25a59d59403991e8d96e2c22d2daa8e0ca528748748a55dc539c56b57133545057d4f5e438c598a318a654f9584b8818a64557296b8a120bb31e6556129657d7967411e254d9171424bd02c6a78d65cd792ae7ea6a05c93a2bc31263a12c082cec485e8d10d16250919530274adeb081722bd8116704097af48409b5705096256906390931e172ca818eca9d25a57159c18f2a4b8b2ab0a8a0a9584b486c8e914e1d25bae2b186dc7489960414ed9ac218e0a74247bb16c4827430d636051106c8d899d425814d5570b7973356ca8caa122c6b886ad8b02bd096ccb1b5a5c56957d3d)
(br 154
(k 8 16 0x31cc08d914ebc96153c0c73ac694a55e415a584b714e6ca8205fcbbb3acc9b2055b3a6cb02ac81fac9a9e0c71862857752c332c28c2966aba2218504787d2deac95764d9d02eb3a3a4bd05bcab96e3024c98e9e81dd6314b2c655cc305698a2f4af0b19592ae4d89e8ad23c2be55cad30c0399bd1361dd6f2755905689d5e42755958c5bd57314b705e4c0985302ce979316acb56b195709d17ab794705b8e95bc2b2ce98558d3d31ceb0b999f31c618705855049ea0e2ee04d88731c53b2630c31c619d6b78274c31eea58c987693d31c124a758c302638a70c365c2e2c28ce98532229d935bd572cd09)
(br 158
(k 9 17 0xa29630c7111605570514df26c66c774a095611b654a08f6638b784cac616f15e2e6645631ec5598e84ab231228ab3963065573312638b996f694b8858d956045c4d5a8a03d8af5bc345633dc15e264a48f663a12ac94a1493f42caab8578b98caac659cc71beaca7216315e63b0232a33a284b1967564a49715141592bebf8578479363d98e8481aa2c9be4a45382b251cc337c5395927228e619be2ec718a71bc7bb9e07913930c564cd37c7b9362b251c4e45659146c2c6c08aca728898e1860b199b2e63d8995642b252471159264ed31d092cd850df2c21592c66f82498e558578c730c18e5c46c56551431263cbfb9a312675415647b0a29890c5a82316614b39beacb5614626c6f8b11cca50ad0a395919a438962ac20462494a8e36663d5930c18923c74ab260cc715f0c70baac94108f1462bc5b8c18ab0ab2bcc76247494a1593445d85bd5f15916e579861892dc32657c57c53b7ece8d5967326c4ab2638f68485b8df0ac98e32e64cdf2cc2dc0d629cab18b19f51d8331c2b23e8a13126f94a89ad228e23c5a4b1879163274b706f16631c5b9be0d68fa1e49b0a4ab26b4c49420a08afb126548f0ee1cd6f28e618c482de2b91eac856a8e2b22b2b794730caf0b705b91e619de2d209120c21ca15641ec2be5fc5fcc5b7eb196717609b2bedf83d99b64cb3adeac8b39da4784d8bb16f2d259d472dcc7424eb0a2a720c30e92dc66ade0d6adeca97b515611612ca18b2dd6f57c30e39457862d5f424b714563c28217b36a61b1284a8eb48528c3061a7216eb4abe16e16eb08c5ad2a097158d07)
(k 9 14 0x2d2528b49572ccc75251115706257955ca5949294c782f25295729263a229c84186391e063b3a549b51b50fa2ccc59a23c876ac604d9fa334748b35dc0a5166639fab4a361ca0990eb176c5aae524fd076aee1da5996946d390569ca2d22ee5a4c73f420e7682cd690af31cfd4e51102cc5b95a728cd0df2ae524fd1d602dcc73f54141d2959431411e20c68a8e5985e461579272525951772f2ac966057aee6a96118a7cb3a1412925c42ee71ab27c85ccbf977564a56b49d17117917967559068af236a1d2e6ae21c614263ab2bb84185084d8b7165593322b25c549152c286884193e5984f8c19470a3af2ac9be7c99a2f2564c28ac8b3aee614c714732e59451cb298e599da0c78a55e4a4b0a0e52925b98558431c5dcc996616f2dc57985654c519531ceb564a0830c5b8a559cb1971053ace0c35bc538b79d65bac22ce2cc18ebb97f17765c2dc63ade75ab2d68c29612e20b32ce4886a8b496763c8165416e1ca524c51aacab3a2d220e59c7596e1973062dcb3ad22ee2dc75ac2c7b5a56804cac2ca84c947136ac96e75811e21d6f2dc5850730c584ac8585070c29365296e1993225e4c2ab2c9823ceb1592f25fc295952cd6731ced42545))))
(br 80
(br 166
(br 180
(k 9 16 0x176c391b0c52bc28a8d832271b661b36451b0a3b22c38e5831483316d9b568a90d31c3340ab455870d5a1a35613e26db31568aa36638fa086828e41b668ab0e54462c455871156ac11520c42907454628e6c3820cc5a2a3155115ed9889b0637822a4290761cab31ca70514951aa3150d17928e2dc60c52c539772045b8ca97f29e5dd476cc6845babe8a86a90d0950bb9ad2557b15e14e0d4b5abb84097729d0702f48f29c6b0d093e315476cd1561c31e2f657c5798718a2f4c7b2a0d2bd2755b331ec5a2aa88bc9890315b10c55e58314915e3154727d1b30c41c30caf06a98e0d59aa638bd46c8694a06c9c66a8578d530c356654a29fa0bb62c57a1a20e6a98e5ba8213e2dca88629ca0bcb3e214c8b0629c3423665793e18e2bc6290ac3828e4f8812bc5b8102ceb5a704c509f31dab18b0c328e4a82b8a5205510578a3314156a38b714a58885395151a114a2dc35462a8e29c15e3f59114726c51cc718b215870ac98e2bc18326c7915e5b87b6ac12a224b310a0518f62dc6f10a629ca8683145b8c76fc618354c309b1b12f2a291320452862862b0244cc596ec18c48c38f260c5e4c39832943158151c3145b8294c716e14a2dc62b064d8c09591edab46cdf)
(k 9 13 0x5794e13aaf81b2538bb1caab859d912e236464cd09ab56545434a887e86f9ca2be5c41861866fabe2f6b8a6a1955ec18ec48c359d41544564bc830d576541beac8bb6ac3026f9ca2f20f518ac497959d514e51314116e0f5264d919a28a51c5d98130e55c1c1346bca8a5445d95e6180a5515855e459c204430d2ace545471766186055f2b217b316afa725c45c4c8a8aa78514a894aa098e1762f24c87d30e0c55e4ed151504ef1a128ea28cd3065449eae227a272d59455cc6045e4d29810c0b82c18e509f03db025bb569c862cc0b566155157c54416630d8b2b29c8c58af18660cbca8ab39be8d8b397b0c986f8a7544c3ace34233a528d8aa2af8674991be30c186cf8c9aa261ca755c1ab51437c63aa261d6719f57c2dc264618a763cc3aaefaaf209cb2a3821b23064fb3a6f94f19d17a11b2ddf50a5194654d593abcabe0c31871ca53ae604e97aca8618b77057955d810d895e5e46051b30e23661d570618df132d497954453c60437d1b30e545a9695710b895731c05446f6a4a9037b166c98e538a29870bc863d7962ca755ca895f30c2a2c19470bc971364b70c39713642e24e862c95544e931c2a2c194730cdf64515))
(br 158
(br 97
(k 8 12 0xf2604564a2a124e4b195914e6055127214746d45063d6f55cac8b78b730629d630a709537c578c728ab3a12c2814ec595f2f40bd1c49cb4a4a8d88af15a3354507919a19a5148915e6aad204a96e769d6212c88cd28a204a93b47a8d55bc354a2ad20668d5544b485e8cd4241aaa88748a2b3a84b46b7ab206949526ab79694240ce3e9cf18ea8abe15928262c951ea5145a4c2951302c18445513025c436432a4a8af62cbf9815656f58d0706ab422e2b18ca9812d2ab816284ad2af81322bda96546a4c889ab023226058f07b2fe2223869ab161aa578996556f06ab06b4854862d8f5a44cae215e0c713a9a8af70d5f54515)
(k 9 17 0xac94a8480ad29509334b31150454b73645784549908894a454cd29d870544a558c61d691592d26151b504769c60b49812b2625092dc668af3ac4549a87e8f51812e29a8b8a2a5b82aca515e28c22a2240f2579562f8771712d214a4556f28e4183f44e94522ab794726cb71830b8b226149493a2a20a89fa364b48d65bd63169272ac8f20acb662d2455831bcaf2ccd505694a45404912c890a52b48315915f45442585052ae2565690ed28ec196618b195212c9985564888c289b2d212a20cca87f424a51712228a9562e2302ac8ac8b894ac2814e4194a2b2888ac9dab98f6669be2a210d61458d071571322bcb39394546f07eac62262648a8a4899295512ac30220e615513f455d1515129230a5a42c6a8a0e0af544a3a2a3789f29d8707f05bcb33f4528de1472949f0b316e2943f426595316625510eb5656f0c5abe564a3ad25c44b0b79732e257d151364fb960899fa2c644c952cc079294af91526c5bcb32dc5449f60c03649929d632a246ca51392a206b58d0d14746cb3062c6b544afa2a559be07e89958c5651b20ea89850b72b218b2c67e94a19ac28c19aab4a8218528a254b496618534a388990c8985342ac969514a50a5066d8b2dceb15f052ade58cb4ab28397a159294cd0abb0257c60c3064ab42b48528810bf97a295950529815bd3554515424c7))
(br 154
(k 8 15 0x6f98a35441c1956458f454c31b2a88848614bcaa28aabe1155e4c0ac610a35559061abe58ca2830d0710757cb1aa256815130ca945472824436957146618ac957023c5d45451aa263a1202925e45bd5930d075451316f18eac9792ae544bd063aa2564c542455c5e4c0a8a1860a930c6fb321451e5790ca8bd1862e88f31d6f18358c70c605ab322afa12a8a2a4e81be41d13544ab9450a0ac630aab85980cab2244986b7a0ea8a1256b3a024436a12514c32cc15f32aa89450b7959544a293a61a0e768578455793642dea8858caf96641c8aaf2013252aa2ca85dcc2ac645483af2378b195653857d152eea782eebcac6a098e0b358c31c59a222f206b5e45bcaf98ea8a2a6f9fa0c0aae58d450d29660b314acc8c2ac6a28628664748d953cc70b19b2664749868aae20674c72942c6605a10c0b3a342caade59a121860a09a16744c98e52864cca852b42638bb058da15bcc32cd455650d)
(br 162
(k 9 14 0x30c14a6f8314a553ca095a16e2cc2eebf98637c37ca095ace85e4a517756430651cc294a6f82bd7730ccd0b7179169504c73f4294618b33b43e49c991055cb18a9654c319137d9d1470528ba51d952f20af6545c4bc94a33aa39be1511855bd51332ca9712f2c78cea8e6199a179264364654c729c644c29631692f258da1066b0aca9be7ea2a05b92a13930d854546280b718d690a52ee684c7b0a6295a0a8b5ac29950c2861b22ca85bcb1991545ad454ac86c8bb3942dc14a5259515118f5a5ad314ad67437c5d80fe614ad2dc5d9d62b21b92b2d29953ba19555cacb2e2ed790c89632ee7587109d2ce2ecad614c33b5090424c55a45a4a31322ce2745a55905985dad2615095bcb70c295a2b2bf8b1b2a0ad684cb868462a12b7828eec99d2b4895a42d25c4e9454504ca8992ccaf18114716eb88504e910a26559085302b48332a78c35c429c35a5ba1230d694541bc6182ec4cab25a509163504b314f1992d22d22bcb75042826849919d16f265592d28494a63859d950b3981454172cc94ab8832265d6f6841095bcb898164ca55642dcc09711591323f4b3066912264684b78c54245c94ac28d68b38c5654d08c299718532e4246e4b18c7212cabb236630aa39a16c46545bcb1ab21951cabda8ece8e631659c2dcacb0a1ca42457963674a705288531c254c36456937d0d)
(k 9 15 0x1572d21572d263b165dc62cb185bd8b0b9132b1bea14e58cb3027cc729c624df5a55105cc544a494e306a794a638528d537d3944494837d63185424042b3aaca1261c12a848424df55c2bc295091fa30c6fa8ecaad2084adeac831c61ace1aa728638a50a515e394d504498e7eb5228ecead22be56416f2955f2b2848294b9947334354669860b72146a8b38af294c75a5855050d14b14f2c619555ca79ad614fd017a30cc793a2059555d9d06195f53c29ca5b3a0af31ca78a79be7ead204cbba7e8b39790bd1fab489c8778c3424bc8bd1fa5b8b89792c62e2a7a22d6852888b0a139614644205e518a3624e58527422261881335ad1850a72f42946b18551c409faca86056f1676cc19a6f9092d209d37c274eba125b8c304e96919a6f831cbd42461b66af884b1e06c58f62cb198130c4c8669beb88362b89860c33347e9be0fd14a60cdf1865c453ac688830ca91ad4e4748bc8c3204c0b6618359d4731e8483a4df0e508131d091850c72a4c0986f08bcb220ab31c314af98614712463c3bcb788128e5b851d812d259c8f175092f4102638bd3f45a429c2c9860812242c8e937c1672d25e840b5a6145d424cd6559d54515)))))
(br 160
(k 8 14 0x2720a398e07e98931d474f58707e96e0d9564166bc85e5933653531d630b1aca5353906c96e3345a4c30a6ace26a5a5631652d2a398ea8a265142d25e8cd2ee0cd1cabb9c517b0bb1ca60d692a2c7a9a0df16e5985b8bb0b193ace81862dd8f5e459a9a6a85b9472b2294748c2ae65ecf716e51c4f96666a8a173564565634f45ccaf97707f1765b8b4a8e7ea3616116ed28584b3334334a5062d512b2c29632c20c7966b08c595ab49ca18618515ace9aaa28ac817a4f5935656f0ca830d8b6156f0bd5c5510ad17a2e25285eaeeb1a6a848a2844ad25345382954f0345732ceac97130a5354513558c3165ccc98a717314ecb9895641ca59864dcb1bd1722bd9531252a8eb49be0c9af2594acac61652cca68595990a91a229c4caf217964c1dd77564a551414a3f8bb2b20c9b6e44864cc1b6e2bca551d6931d0d)
(br 180
(br 134
(k 8 13 0x11118a2441122a4bd14d28a4a8a289518a28abbace07b2044a99a57810aa3834453a8e564cd1471a2214b70a71a2b3a8a052b22688294c4ab219a2f5472be848a74f410aac8a72960cd16ec387915e32a84a8e94853d4702ec9114a314d119353d1b14e06297660da114e3262dd4761d4d31c14709b2bcd109515ac0b4251cc314e2366385795918762cb7534342b984d8a718ec5826ca516eaf8316af973312df8b9b2eac8345a12b2a3a7a31658c19ab196732eac8578c18853954d0e5066b16604acaca6154b05282bca5112caa12a3a5219768465d590688b92bca7a8e0ad172618a518e2dc58c7299a39856856881344294b902b49b34451cc764c2b45cace1362bcb76442dc66858ca7b264182e25294d75c59c428b768465d5962ca7514df)
(br 158
(k 8 11 0x16722a29ce516f544b38af19ac7857a8e0294b29fa63a2634251d150b3b425446688991515ea3986c38638a51ca2cc11e7786a8a531d1b0b196e2c65785798630230e58c8f3bc2ce8d8af30e63a2a688565932c628e564c314a306122a28c9967564d50d10d12c43426249115f15e15c5392a5b8c5810c7b9664d88d95131ca50c38c49a1372c997b18760d8151d1537c06d59d2cca51d2ac86c8479a21a21c47494a3351515a0ad2c6584d105b9472b2294d137c3342ccad0c7aa22e9867282948ab121633165babe302193454cfb126a54703bce517412ad2b123a5592f509)
(k 9 15 0xdf29e66a968885b8df17a9c82cca715e29251ca898e0cd166548524b3294df08502f551444a398e14a1666a8cd37d853f42f259cc185daee2cc64c688b7186628688c33951b03346a98b3446fc5b98f61c7ba0e94a9a0d12c45286fb3a18619159cd12540955dc4d8f230ca798a1a237c619ca18618637cd518a568fd0a31762945b8478a51662dce503f8bb10ac7859a8e0c2528b73150919aa281eebc8102caa2218f615ad53cbd0911022a462cc79870c59872c6618df6744244d961655db063b1632662d4f212518c284285bac2445cd062b2a0c530a8494f6bc655792ced68c58c79222058b15e448a518aca84ab5258d09674bd0d115e31c222204664a562cdf3f5510a50d12a2294c7057b3216e14a255a158c35468895544df0a71be3445b830c3a4af0f2cc853d7b306a88b99eea38254cc95130c29cf763ccd5143bc63826c639eecf9870c75ec31c062a8e294c746c7b8fac981736fda128e544c71ca0cd63c529ee538a88b39872bc0cfae65ecc1a36518a908f394ef05b90761c14a2e6294c56251b0a522665451da9544c73442542543e9a23543262ccd117b30661c5799aa38c198118762cb70d9136334312598a731c4294a6f815e4a8be6a44084a8af0e523661da910714e61dbf08133436ebc8a5b16a8b1e30667437cb311e306838254e92bc19a2bca8b1e364c551cc353515)))
(br 200
(k 9 17 0x59581534b1a7a3022c20acae65ed815353d13d58c5942b286a9a4d54b3941be9e88d967534fd06ab0a2c2193099295630e55bd594f4326ac94b4d5091610bd53c29e38d6552c51c2dca79932ce30d7b296a6816e16eceade5ed612be58d3d4541aa598294c71860bd14f2945998e9aa2610730a728186bd8c75bc18e83abe9aa1214f60cb398b2ca18b34410762cceb1e61ade0579beb39650c1987316a6b5213d14661b166756f29e5e4b296763db10b19a217214a316a689d28e689be053b1eb79632be61af617a316b39651892f20fa355092944d4748c198b0d159d4d17a4f5a931c0792dcd113514a6f9fa8aaa233a16e1be31cd52cc7e859c5bb1e0b3264d95340e9294df1861a230c74b5a1862942ce5445b9a2354344a55e46ca9a18e1b26f9fa31e36452a7a8a830c9504a9aa598e90d099516eb0863ccaade58d510c309b0792ccd55659d1071662dc2eca51b256816618b30d8f32ab7aa21ca2b5610b35653d4242e45994d0b314a5645654d34413614e2eea3b9eac868859852a8eac96e1be2c653820c9d3456731c3945355915e59cc343545)
(br 210
(br 50
(k 8 13 0xa2886886a8a4257f1fa3946f90d21221a53a8a18e56459d894f458ca2862cd928aa8a6a1be27a2927e9451450c4ace9ea1a5389ea52c2829d391093bc1fa13286a8a4d4c75dca5014a26ccd37d4527a7c831cb79514f452c2b5514d47e94541c18e63d5126a32aa28774c7b6216e2c2a38a5514cd09d32618631ca5af26045b831c5b9d229c5e45b932a298943459426abc8df514fd0c0ace57cc4830d6f2be59c14eb395f31d5104eb2a6249a8a75853d4543dc7c86f49d624624a48a390d1654f5812b28d8c09591ca5fd4b053b161136a45298ea885ed652ce18a3f5c50d114e37cb7030d7b1fab296763c5ccbb9675653906fae2584a88629f24e4315595154d)
(k 9 15 0x3e452ae2a7b0a59ca885b951584d51ea30a585351510c09392cec297151515151084ab2a2841c28d1530c41c528a731c30c5b8c71f4161394a898631c6a9669ab3a02dca7186a2a2a66813a2a2638e544d392965142cc344a78c3314344619ca2ce3343446198aa2a361a2354528b74e46caca33a5ec6c839451b16b28df8d95cd8114f0ee1a251ae21812f672830da329e5187c9a9655614554d031d39252b2819a31d6552c34463a8abc9fa0e52dc2722ceb083eb2a8a82dcaca725454d0a39592ca6f96668829ca50991a2614fd31c17cb38f51a92a28a98605ccc3a2aca96529ab08b294d60429463ca68a559caf86c98f69d5111b18558c5355128aac99a9e82cd3527a1a2a6852d3527a04c94e09929d79171424a5166a2836581252a698e8685d8315152742f25944e551454bd05f1c63154d21a14d2ca8a8ef052aa24346698e3e826a454a693d2926c94538c26a528a2a1a13a2725e8594a8959294cd41c4546690d444c729c1463125e4af14e8a8594fd062a9a294bc8b321aa28584890954e51531c27a728bca8a2725349ea2a779a2086a8a21a514a72cc6fc46c9cace2043649cb1e54451559057a36a3a9a0f54e46694541c29a4f5bf14d0bb15e2f8a28a75444e4b09512058f060cb798ea893d4442246ca8e8a9860e55341066684e84a99acaa8a0b32742ccd11b21855646c99a9e858d352ca0b2966bca8a312a6a1a2a25643347e90d6144349e8acb260cd2a2528d5614b344413ab381fa514953446c89d2dc2548d9510891612ce9c93a638224bc8792744a98604a8a55e4b0a8a302a68a28a7544cd454df0b32a22a2564b098a4d4728625512f28a8355350a34559d15117930218e365514d4bd19a13a1f4528584d11b2294e50b095967c5857b1b25e8a884aab266a7a2f25150d42451))
(k 9 17 0x5842c653c688bb186bdaa20ac9613547296654431c618d09612a2564b3674354e9159186ac9812c2454a88a51f2ca8ac820e8496eb09710848a7295516b4c5514186a28ca96528e222d3830d4714f2945ba8a8a99a4d414558d7909aaf2615513f429e5645b9935140b7564b28a7132a296615926ac291537d0d03347cac2a28598a558c4e4425612e2af89c9071f2ac86b5810b1b2635229515654b8aa29e84c8629760a8a2a62862a9e272514a885e561454d13bc16ea28fd0b71a116e388acb529c8bc91314ea898e03957330e5ed391b25451b0b70c095157cb29613451537c152314a88d54e46c9451ca08f3d4598e518a8d817b4e58f1b25e56504e8a763d613525451530d4d0fd28a5244f4f90a59514d42a2b79394f47e94541c59413562d6554431d450b0b2a16532aa38a896163d4533461430e664c0a6ab295f4340d486c4c363d6f62d5117130aafa7a8a8a28619470c5963675a70654c363c5ba8a8a8bc9391795141a937d1508a96537cb3544fd031ea8ade514c330e15128a4a8618d9394514fd0fd1b2514d52cc7c8b095f1a918b63d514553d05ba8a0a7514b311537d0d1e5b9)))))))))
(vacT 155)))))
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
(brp 103
(up
(br 120
(br 146
(k 9 13 0x53450c9f87115e1691dc4a982af8a0842a7e778b0831d5159c9f8a6aae0c49da9f89f8cd5343154b13555d773ac0cd29a9fabe2eaa58334c895f535513d409a8fabe8cd52c334335614fc5a428ccd545090214870ee10d5a4215675353f05a45a57721c5a4c757cb0a9615f1deb496126aab82be6395716118eb391232e55c9f0528bb1a2af99708d18221567645514744340af5dcab8f615e43577584b39576941d6abb2e628ab8538f67785e53f0c70af5dc5183ed772e242ace2f2b5a862865ac3b42c2448c5322518b58a50a525c2546890e42ace179535575454504298a18253859ced23a548628539da3343d43b4a919a23b4e0f529c578a914ac885281f4a512e2ec57b3a47466aa275c25c53b4e16b54453aae41d8b08d59c14a308af0a722c4289750c890c51452823d85047b0a195f504b09574d4552be3144592a3d8ef1f57d1432be668a594326a57d1d2d42a4578578cd29cab8578b925c504a69450b950c9914d16950cc143563)
(br 142
(k 9 15 0xb496a296b095129a1522a28484a87d5e5750539da29617b564a8a12528424bc94a1513b4544fb2f24aaea3881ea2d4a766c4b8ab9472861ea4b9a22540be18e35943344254234a19352242a4b529d4b0abaa25f94616a286545670b555c51cb38b09672ee12e3ec5550c2a2535630bba7e179295512c6ac9de28e545356442ee9f8a696155c254a914517b27e14a2d44aa8aac8a2ac2a185e4b39a529455c9514abd8891091f67baea1daa2aa2cd8a282fc7daae9a82d5592c251425d6350c1095eca51750a714abd8f7255515f412a2957517750c16ab187b97b565350bb90e3443b8a72a54b14b17b16a21a2d53f17750d5903457b2946457527ea881c6bbab2584295514d40c7344a51eaa6abe4c8152b48abab2544fb26a0a5a6a50cb514b2d2544fb38c2ae9a97e0ba9612d5431520cbab255d4b4d4a73042aeba871ab25842a2694a2b2212a2fc8b0ef1520832beba9451524a96abc85a8bf152768ab8a28c5a6a5ca1205f1522a22545c8a90dd4701fcb917e255910b3835aea4a96a55c870a8972254f73ec85)
(k 9 14 0xa19492a218a484eb1432e43142a5414242f25ac849412525e8a082644ba5210750c77a82b182825aa8617750c62ab257d4b0c711a0bdad6389462d660aa2be9ea1d62424c4484529d66288d8428ca2821de5453103d94e7db0a13150446c909f65299a18e17b50462a1e7aa9a059d9d5ec8d29a0d629c2123881c4eb1b57d29a628a88bf33410e4595104b98a2fd093b430a50ced1524c8a6877951334314314b51527690aa285654b32e57cab8b18544a516316a43a620839975456b3d5bb0a50bbad67a84c8852e44f07d8c55dc4b86bc629da2facbaae758628b587d8bf33aab963026451b0265d9d52caf97a15752c2be52c992e4065264428a3544bf0851752c65dd4b314ed0294a70c88aa5c93228c60865d571725a829d632d657cf5038a9628cc55f50917d163182ab857963514132be85d9412c62aeb597aa8a3e9a82ae62a6215e2a4afa8217729d4d0c521233412e6294129a988e209aa9a21e578cd514a188d16a538a512a2fc629354c43449a8c517e8494627e53412a989092a42eaac8d282e4835d53105d4552e4578ce94aa2a860baa622ea32229d9717e84aae14a424578a0972b18ba9712b2504b0832eba90955cb0b22a2a6a4c814a53aae04aa8ebe8a1aea19755d354c4b094d3050d)))
(br 113
(br 96
(k 8 14 0x16a1f57929e2d4a694a14a474abb0233e262abb2e06b31d431150c754410e5189298ea18e21152d49291a1253ac53ccd2a4302438bb87a96e5a8624b73ac1152848699aab80e2a78a8a4a7a8eb0ba9513b49285a8a553d1d31d5f03ac8b131179179494eb55c2a455d350a926a75aee3b87695f58c92979534a585442b55f1c428456952ab94316b1513b56721c5ac5a8508b53d42645aa266382aeb590e16d2625499a2ce7a8a49350d3af259c2b5315451329d0f14b2a214b474ba94a08d1252a2594a955c55cbba1e0cb952aba42668484ed1512968e85455716e929d67d8a780e2d090e31cb6843850c870eebb87d979316585573345445b9d69282545a96e15f21c5388d18ea7810eafb3e4fc638b74951d051cb74748985a82a4a199a474950a1a6229ea694a19a53d255dc0a557d4f2866385a8af99a53ca69251254756143569)
(br 102
(k 9 15 0x52451ca5a8a2ee52cafaae29650477823abe6380c752c8794e0da18e5387f544af92a175434a88a7a2a508a08a0abe2c6a18b283f95753d512942d2a097522a2d2929528882d45395f16c3b82e47927e46c370fe2f454ad258cab9510fb2be8d8b505d55f1debb9510afa7eaba4ab085487f3742a253ca71752a2a0855d6b0af8afad62aac62d6a8a4a2821635045aabe8d98e3d85159b21e52c928a394b0fe13128ea58bf22c29ca3a7eb6829d4b21e51c4593f50c08914e23b362fc31ca3a96a894610f0a59452a25846d1f45d4a18b088e94565cabaa27d843c3eac614b65d514948711b27e2d2779430470fa52c7daa2a383682a8a89464fd4310f07daae43c5b27e0aa4fc372a47794e56829e2d44728614311cfb296a38494a7aa23bca18a894352c8785989294a023966928e216b2a29283f8ef4a57557cc70c701f4372b459abe03695a2cd972d62be5d4a88aa3f8a8887aca53c2b4fb116a18ef21c85)
(k 9 15 0x16e2623d4b30bd125474b908eabe07f53d4b21e5281ba38aa228626a50ca51664c8434952dc4747a84d54b21e5288e9722dc855142145e8b711d2e5210438a52264c857c4cb5e52d4f24a24a14a1c4371251324384c85eabe0710fe264a552d4f09916e89aa219b18b52cb5aa223a5655f46d150d124a15a31ca3a9643c43c5f863a962dc14e3744290e18e21ca51ea3ca8a50ca79675d4a2957011d672ae50d9b5a45f8459510872ee7a8a50a8ad689a1e0a190e29d650ad1ea10e52a9ea5a2a29607f52c42a6243d2128c14605298e2dc9fa4a52c7d90f21545059cfb474544468b73b431c5ba4a9083f88b15a2dc11c15a238fe68814aabaa22dd2502f44caa263a9e8a9d61632ea2a22aebaa6a21e8a95a0ea1af296baa6a21e8a8852f423626a214555ac3c9ba13231c264770a3aca27c2824c84394686a8a21a46c358a592aa794a08734421c63a821a214a5a45acb3a8aa0b360b2a1a45452ad2af8539510a294e768a50a094558c59cb195f5448743d1301f6505512ea56a6a0a5aea14b65d5127e56a4a0ad4d45b44ca4a27e27e52c55ca59f692aea2ce53ca5a42282296baa8a7684c94f24a14b2b4d1454eb2a42d24fcb7031d692dd450b1aea16ea2a6a14f2ce236bb94b2faa288d93f24a0bba7e51cb743445ad228613511c850fe26a3bc5a49f94e1fcad051cafaf2b48a291b3ecb75d51d0af91d49426a3e8ed5d44749901fd1d31c850a18ef29cad2e422c15a9f88b60422c878b708d16e3bc4ca82a28bb889a7e53c4fc6389fa26a094b21eba9ea2be43ca584758128a9f83b91627e2c64fc2b45bada4d477a8aa08cd9692be07d96eb493f2be52c52cb195f4d51d0b494b0fa638b70fb55c9fa4a43d753ac21a3b8c703f98e428a3294b5)))
(br 117
(br 99
(k 7 11 0xe2528cd5445b8ef03bd251f45285097a4b8a385a8d124a298770d111d9b05e8e216a779060713445081da429a222a3885ca6a3583f82f4428feba8454a11da3347120c1324245aa3a16a425353bd5f15f16a3b466b5e57d750f51da8482d4106b199a92ad21de2dc928fa172768cd6bc1095b56766c1de4289920d450bd1ea3b42dccd545410a78fe3043885a8a9071132508ee0d11423884291d24a284a91ad4b)
(br 148
(k 8 12 0x9f8b712ecbabe58c29aaf8a69f63bc282af94b25c2a45b90ebb8a28b50688952a48705f2dd570b5035881142548ef5dc254c88c5534a4abe0c52ead1a7e5b8514a08a6abe52d7725c514314668975a43bc62b36152a587dafe0fb56451428ca1424304fb16e25d1d5a57b51ddf0b28a593f16aaf90e2965d4a28344509523bc875dc04757c2fac64fcb704fd1d29a4255f05490ea5aaec586680d6a59415d402a98a4ba423054d3b428252ca3a127a818aa5a121612ae9f862a96baa4a09291a1c56d1472a4778ac96521e55c1323b86b52cc5515a7)
(k 9 15 0x4598a25521021490aea5448495a314ed0568a898a87a6a0a0ac605490e7da7ebb827e568c529ed286f53f624314baaa2b39571631415d48487d9752ce3153f2a252da713f09fb36b480ef2da544ad21d3f3eca5b169281fc2b53521c21e5dc470952622b4fb1de5b89f813c9f95a7d86443ec954d427e7d9de438a08af0ad28e7d93f21e5bbbe1f60a0aa23bc1b5352b48703687d1da4c82d43f90627e1fcfb0a5302a595a3bb4e0b3957544296504ad4d45dcef21c27e5dcabb360bb9de2b55724a7d96ec582645192e08916a4c852d752b4871972ce2ce298ef0be39e55cfb2dc4254b17c358c50ad18a7d8224ad1464fc4708927e5dccb95a548a59634d43ecef21c2b4cd90f0beace7d96e08d0548e262ad252c9777c15aba84c83bc9a96a569061424b85a8851322c259cab97f141424ad3ec15159c8712e878358425970f23ba96d3818a298ef1064b824a56952336a089aa963bc152b381c5774fcab9f64382b5090a1504494fb2dd8b2054508d18a1fc4c4c584291a31458c2954b2be0fa1e47f18a41853d1308497a52822a4958b2145445b4a293524a8495a4685e87d0bd28a429253146b02ae8495157d3528a2b4ef25c19a77859492a12282669151512824d4544a395724a1e5095f43b492ac212e43c3b45697b0892f6669f6a28a608491557caf10a2f8849250cd5044248aabe24a26a495093ed8b2dc2d43c8a290925c2d4212769323344d44c47f2b54b1dcb9)))
(br 118
(br 102
(k 8 13 0x15f286544b321c851461462145b842a6210a30a47d413bc1dc0b69511c4b321487205450779312dcb91750b758c59d450b19572ea4096643858cbaaf62d4b7182af82cc5c8a15b45148d1522dd0f1570a321c2eaa18a929d4b4a40b758ca89662a25dd9b08516e418282b19512cc77829a4a8b195121cef2dd5f05990a0aa51a9616e0aa25260438ac6598a743cc70c705eccba8ab5b360ab8e24385047131c0be584bd92a2e431cbd9665babe05f2ee53855c2a5451c4871452a25d45455f05a97b112a28bda9aab96e7d81c463abe29c31d5152d1b)
(k 9 16 0x5a8c723614b215510fb29690828c850bb14629c790a18b73025696aa282dcc709a9164a48683f8ef055d6343c83a6a0fe132629594a57506290d0554d4991751de504ad514b52e431c2ed4505d456abe8691b18e6082a5451351af2ae4fcb50c71528696118e27e8d96aba8a798548418263aa2af82dd2108d932a2826aab94515a86855d511575151b2a428a459750ab9322b50d2365a9f605d57750d291521652a465d5146c16aba8c114663a964382b4095264568fe1e5752d4b94743169a8d10c5ad65984582e45ba825240b72bed7a8252d295d4b51992c60b39772dcc729692851858cc516e0bc90ebaada5aa1ea280aa545812eaa59827a89a89f96a43c2f6af82e5411412924d50f2d426a86982ba812e29d7b46c5caa20a30bf0b31062dcbb2145b45b9352d42d659d9b0b38a75846e8ad25c42825cad19b46c872a5410cd92e1522d4b2b0632eb584b8a916eb18584428b925c2a4ad59d0f5151313111b18ea882346294618a4c8b38972b54518b0b9604cb8b185651b18558463a424d54f02b4b55b46142d559474b2a7e2420c546ca90265752e4c75455f029ca30a3152cb8538538c528c548f2a2816aac9612c66285d56157d290b09452a4a88971572ee65c6294e8d826a459322b41fc4d44c98aba972a5842842b3e5ec2145ba8a14211b5d4a593567c46c86af616e2d60fe21d6766c21c97296a29521770b75ac14ea295159d9b0548d205529c6d0a2aceba92e09716ea297e17e21c838b28cf97b53ca752ca304085486a194a316e1020832beb18cd8835144d454a962f83b83a9520835149f96329657c8121cad05f07f0a926a4290e5982daa5a0e11a3bc3f85b48d0fe4095a5c96a16a2beba85b8a30e2a281e451b1653d5101f43c9725b87158cc750509))
(br 110
(k 9 15 0x4d49090901f67b8da578c50af14a5485449f9f6504424b582a93f3ecaf0fb36427e57952568548cd15e0a59a2578bb21c29a66c32e2fa96504af3dc8508714e2621acf728c2a41f64397613f3eccd2cc21c899523145f90a01fd4f1841c4fb334ad04d4a73d46694640a8a14e2123889a8a09091c4a302955f53c454d10ba99a51429489aa2a090a14129e4d441b5e12134451d09282cd8a78d152cf731c28253cf712e0a290951d692c255d9b17e11514a4b8a69450bda8aa0b3629e29d4b2a428253cf714f2125045292e3456b5048fa8a4749890966c5f81ee2f8a753c84a96a88c52be0d92a2334aba9e0fe51cbd8a74241762bc3f97b54454a6212119aa78a8a62a682a2cb8f714e57854471334614ba9652a51d16929e5942b4388a95ec2a4c51090548ad53ccd0a79ee4fcaf1573065ac87545453ed1b08494f28c5d4ac90926453c1a2cd89729e51ad212e42466a820af29e5485d8cd1452ca5d4a91c40a51c4cd4440d150d45059d452bc5293114128a84952364993ed0d)
(br 119
(k 9 16 0x31d251ea2e4b519a46d7511b3641c45c935425af1252fd630f51614953f0669352e43064383345c8a516b14a7ab5eb194f31d510d796a0b70b52b5af12e47cf50b59122fc8f99a2d620c4b85f865d6b2c653c8333452a4aa289f95713f3168482a24fccd13f2d51d0bb862d0955cb54d4b9022c9299a425572429482eea094f33421ca782d4975dc2a2b1aae0b51b2bc9092dd1d46c4745a8f519a2142d429ab18b53d45245d54d0a6b16a8a3a282282494b714a2d45c8a13344b08e975484504a6ac61636bc3d54d544871750a690a23a4cac614d2ee5d51d46ca8a9e63abe0215570a54851b3349a8438a78c5aae544b90b70bb8be2ee2d4b714eab8484a89753dd4f46d1d04fd090bba7e544cd585250669ee0cd3dd8b055c9f84f2b47716e23a08e13c8e99a7baee0b690a5a82dcb54740b52145c9ee51c1eeb58bb2dccd17c55c0892d4850668fe569eea7823a428be93f2b4b502eeb5a365443f8f727e568b713f14a5aca090a6690ea29f60a7a4266810a2b5092d458ccd5145142ee9f95719713f5dd4509faee5842dcab90a948b58b1a861512dc538fa284c733414a6394f1294fc2b5454252504fca290a5c91b04296146c27e51c852e48b0cd90e31ca70c5abe0ad29462ac60b925d4507718a9f863a8e848a888daae5144a45dc8751cfb0c72c20cd4fca2a52928214830852e40e22149717e0a75ecb08c51a412ecb8bd94a315a146c1ec2155f31d4f47569)
(k 8 14 0x11d5a51316110a52c0f25b885504cd51429e2d51d029c5fa8a66a8252d1b0a29660b75151b02f4b714a59853d0d2b45144251d17905f4250d66c0fa8692eb48a690902fa368ea967b89a85148d15757c9aa1a2944944954502357b08515a2a4538538f762d51514afa3624a5140a750c9f9472ae4856528a54aee53c7b028e5157714f5ac9f981594a90ba93f5dd432b50d334fb05b9662da234214b766c29c9715a08d29c598ad52c16b2cd5129a2a2cd8970b308e8cd62d5106b1252cc5b8a558d5f14e2862dc504a4ada5441e4528c097569d4d43c1e40e253b022954b31cf5))))))))
(vacT 103))
(vacT 73))))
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
(brp 181
(up
(br 65
(br 120
(k 8 12 0x4841312828497a083a82b1831d09544ab9495f4f50628995f4314c29da1da90a8a07aafa31c17b53d4714753d932f663864cceb225f5572f55109958c0c75445bc31d51674bd04f9962e4628c8932768315970c551c1572646397a315515f5094d4424a29630b1a862aec5a9e58ca29de3143d4848315095148d5f45a418b18b53db5102b8aa220e29cef334514669da9285382ae51d0928cc50b790e3342e4c713f59c2eab4a8ea185c8b19450bab22abade28a425474d50d)
(br 110
(k 8 15 0x21203851521ca31762ca454cd5bc10e0cb90e55cb3aa24fca345490814ea8aca4549099a7182ea9a9431c24fca317610e90855ca31be8485a4a51be2865ec7094666a1a2bc3345788a9ea13e12a27ccd1322bc7f084a822628a810a578ba9652da569313d41092857d1328aaa2388b285a4b9aca66909151454e106455121c57a6a6382bc6f85790a908578bb4245946682bd712ca56515064cc74d462a2611a3167083b98a84ae613e18e4290d17105791a2b4509855b42bc428a318e70951425410af0578cd2de708ad234b29752e25bc424e1286cb90e0ad15e8a94e1090e121cbd8a728c314df15ea3814e519c250cc75a408728c63aa2314234cd02648719a19629d9d54457a2a0af18e2a8234af19a294a348428c14615a6f91ab682b4cbada67551171315095f545)
(br 112
(k 7 10 0x2c62a2425651ea0b28a55a5990ad14eb2ad25056305bd850a318e32d655050943458c719510c73225cd5717631c51a1a84a6a16e58c21c5394631c51ccd664b18f221a2b428e2dc63a1ab482b4509da15a28e2dca318e86a822da31462c639da10e10e518bb18e86ae684a8a10d4d421c638408c710a5782ed0d2da31d0951409531c28ce30b718ea299a0a15cccea1258d452b286ad22b20c74353557d15)
(br 118
(k 8 13 0xb744c66ac6ba827c2544f881334c7226a883c8638cd49416a9a85b8770ae42a26a284345c8812d42ee62d6d2ca15c4391a2dcba98b18eb2a6aa295128c51c51d6f2f631c5b49a8c98c77c465cbb98b18eb2a8a16662cceaa24f85b8870868ad16ea294626a2145b976334a142441cc08c112924a66819ac5ace9f862d255441852ea50a8253ca88b79514d5090a8a9e30a66a42af82d4b919a304fb0b516d2ca8482ce5a97219a928ba99f44c2c25a8659420c551c5b88728c638869352650951573)
(k 9 16 0xb519a24a0c74d45b50d0f52da1af44d352d545014e3898ea899aa0831653c4f8a315a668a549428c334c745422a2d5130bd2e4b75a41670ad5454f0beaa27aa2a09f959454b91ea44cb509a9ea44cc114f063a4a428c115a66abe0a716e578b922613e5cc65c2b4b75a50905844291a5785688d2e614e5ba2666842909046973514b5065cb796a305132a208716e5cd450b72e429eaf8a32e663a1256a6a26a4fc5e4c59670c72aeb6ab215721c2862fa9aaea4fcb9046afa19d4d4ad19a5b463a8ab9821231ca89465ccad0a293128c63afa0a7b1647d5926251408d29db51722b5513356945459c2b4c707927e304b7175157305351812425a40c15a51f1814d54f28a52814eb194527e0fe3149aaea5a8c097555cb38c75642b4b1ad25cd150a39655d5212e4282b497522a16aa28c144c2ae9a826a514a31825085b85b94522cb92340f25b8529152eaaf853cc71732deab9474d4ad04596f14f15c5baae51cc54245cc2b2504ba98e55d5f04394e514458a309528a5696e1630b7aea5bb8e3025ed671692de29ebda8ea199a869be14505696a191284c74253519a28a27e544ab865cb551429e5098e8489f9692a21632ee53d692827184fd692ae948a88b4a9e2eaa098e0638fe2d4ad0c72154533525014eb997d55d2928a2ea179495452d46082f292ac6514a88a884299a24a608a88a29852daa097d2e68494229cc73d4ef)))))
(br 69
(br 135
(k 8 14 0x1892623b90e1350e10a51c22c867c98ade146a29514d45f05a91a2f45148a9c25794ecb81ea2f8ae16e65c1c22e4a2b9e13121ae78a2b3a4347093165cc5a6ad98be39e14a2e44c4a29a12ea7198b68d6329c11521a989523d426a3d486a6260846829cd7a6a869be16e2e4ed062d155b4514ed1150c0a6aa2a1a7090eab8ba878aa255c1da15c8551438c7a87094ec58a28a28f55f45e82523bada7095e2861ea26278a7e0ed262454e31753c4b0aa23365cc584a896d1fc332eda8609910adc8b16cd4521d67)
(k 9 17 0x564614ce885515150ef4941526f851c53a8a2dce143414ea28ef05ca8a10e29d25544f116919721aa285a82dd0d5a42ea614ed24a14229ccba364354571c5d47a92528a384b6b3e0b495128a2f8ef21c39e5159729c5149facec5a821352e47786589a9512e48713521a7b83345ea2a1de3c5250e116e051a8e2dce15150d5a407753d510708f71e286ad21ea0a121cc59da0b73351b0b71de9283163c50965c2c2439c230a60cbc98b16e9aa1aa28768bd19ab1a82d78a488d88d90a2ceb0a8a11551d3503bc5755c3d4869eecf835e59d4570c16a515674fc37c5b4a285d5af4d5c3236ab81356bd9908a9bec9a8a14559d3f1352da56464d45086b2e3b45755ddb16721a0fe0ee29ca9029cdf1eaaba6a3bc5713528aba8a12d2684a28b4b068689a8e1455c3076a6243477a36e388684d4868e1514a4b2e21a29223e9a9da26ae1876a36abb3e4385c898877a525853f167504a48778b70a49615b45b8ef1ea7b826acb8be08565cef21c152cb8ef1c22dc9a96129c4345bacea2b16b98b60a91da3c45ba1a1e22145b9720c5a8a146a09da3c50907690d2dc1de928292b69da3bd7355c3b478ace6697e29e5049a849486ab24d48aade35ea88ba9150a79e238d255a426a5a8df07791f214cd09a9da37d09026a8697238d590ed26a5448a9c242438d631dc1094d50d19a10d334e302fc9f23e6689a951424ed1492a223e5b5353848755c3029085b49296a4546ca7e22aa8ace10d33437c26a768ef1724ca122bc45426aab969434e12dd5f))
(br 81
(br 135
(k 7 12 0xbf5dc9f99a544315cf514f50baa8a18b3353f5dc17a7895e2a289ace2b81ba57ace0b69baa2815e6ea8aa89430cd0792a22bcdd0c115e5d42bc70aa29ab2e55c5f29c1513845288a9351ba3d4544e144c3745695e50c6b31c5b8076a28076a2aee719576bc5d45455717c5385449f9450ec5149f85149297566c62db735ea888e2a21750ece31fc6bd4359c87)
(br 185
(k 8 13 0x1c24342ae2f96721c44c14e3dc8d5b431c514a738429caba6ae784d4c591b55c5948a9255a429c2b91b0e13dc212cf91b17521246c53aae11a7b90ea2b2e08d9da384a712908d17521d0d1451da8d8be5b83347a9094fc2865b4cd0ba90a7a91308d10a1b4638b690210e9aa12a285d53119a2868a93f1352b44695e3348682346695e89816ec5a1a3b44d4ad07b8d662a12a29be24a4d406b3149aa12335453c421a4553f0315094356926a18a2da8a85853f18e10e84a1a05f2dd1b514e111c10959c7f0848cd5dd3f0b699a2da8493555cbf)
(k 9 15 0x514a49ee0f519a2948d544438668a510e5488a9454d44247a8870f528a659e20df2a42ccb70689ba18b37d1524aa886e83754545414765c638b75150d3856906d43dc84b0a5950d24ab48868ed1135d47b82a56708718e684ad08732c5b85b8c72cd090b705f0f718e2dcb33851b51414f17526a898d62ccc70cb19a78821c63ace2cc44c43af22dc2dc2ccc762d45545410848f5264584a491a0b3a8a585091fc3d43164c4b6aa28a8db8ce9af544a4a8a4384383750919a0a71a227cdd0891612350d17c424b7885286689ba2d46690ea2843437c70a8aa38708cd2fa3168986e95e10a424514dd21d5145492ad206e8ad42466a8a494109435692a20b54351b0bcaa210d44cc597765c3b4428af59c4341ea598a115a84b8e15137a0ae46c852344c89f6754517c0dd1da2d5b7514b487a85b4cb9ba32e76a8a84865ced1ba8d871c65d8b2de5e5454344fca8a4a43a822ee2ee599130769523845b816ea3a8a4943dc8da823c4850e11e24488682b46e87b8b72c286a8a495690a2a1249416e84a1a0a71eea2a36a08538f524a7891a2f8a08a28929e2a886896e0a74340be2ea53a82768f12a4236435451150a114e435455a4e121c5b66c514594ba840a8a2dd4115118a28a5449aaae78823455d5116e2f8424424ed504788b6aae2dc7f33455c21aab97726a7894a03b5416dcb744cbf)))
(br 101
(br 63
(k 7 11 0x990788ef264b502d57516cdf10f132194b98a29353c4af0990869e21e22a24c8a13b4bb02da9e1ee5143b55121cdf1352bcb9055d9b0cb90e10eababe4f82f4629de28a214ed057ca2a8a4a48696f5d45b21cdf28428a788a89455045059b0dd2fc2dc24ab0a7e5045dc5b8c5515730df13529e544ed1baaf9328480814248795a9a821c264bb424ed0811c66e8b18264a951428a438bb1528488788d2be6ca1a21a21a2e5730b18af2650f454e1)
(k 9 15 0xcb95e5450714e878a62a22bc3d43847a82ae71952a88c11e2468f210915e239570d915e879021522bc10d5d49a94524a5488e1e22bd0f1f45145bc578f151c8390a21842477aee1baa781523647891a3c8789125382f6bb854a26b782a4376bcb9a8e0544a944d0f12522acfa0e2d82be768e1264528197425572426f89a8f53045a8142b99821e2578cb95f16a6f88e1da4948697e2582780cab9a8a1ea788dd2bc530b995f4d415a2e48d0b9a8a9a90a08d3b4424e10a291a22a7089090928a212b99da4c8544a29c2529761da09a9da46a1a10d4c4928f53c4c115f053a627885388e10d1b45e91a2dc7796a2d90e1822bc2e457a4221a6c82debb8531251ba14caf0709132a46086e95e2193e15e3dc2263049f19b0df15c9295e2183b2342bc3757b16e385452a24954115124215e5aabe27e0b7384278f71bea2ae64c88e0ed21a608a917614a10a848865f84682a49f15e2582d45494e1b2278bb1291ba578a60434d928a2c644cb529c14e6e95e46821a6c8c128a3c8af17e4c8434d91822bc9f10d0f05d85b952a285d9720b490e9f843a8a8683b46f9721ea9482d45b8a966c1eecf843aaeb990f5142d4549410df04391a7ba8a868ae2a20f75ccb4a8a0f714ea295f27ecf88486face07796a2ed452a23053115f15f4d45b85d9c28690e2ae59c5153153dc312926a16ea28bb8b92261da44d5f2cc1c25dcb195a3b5790ad2fa3b42ea409ba988304ed05294e21caf9be16526a5145b9522ece14356f16c77))
(br 113
(k 7 11 0xa29322a2428b91c222a304a114a2a55f12503728a14526a4ca625497e4384c55716a51c2a45c91337c1ea21c34260ccfaea5454f2aeaf98e4f87d88691566c7d90e9896926a5148a90e1dce10a515126a454a29c23f8708264770fe7d8ababe58cb50a890e1fc10d1b0b08928a29f62187f21cad02343fada7d8ba96d57c853340ee21d5f31cb3)
(br 93
(k 9 16 0x10a6e810a7d8ef2945c8a284a8bf3b40bf434f1084972768af2646eace1c22844a96e02855f1ad4f31c1513c53522a3742d42a24a99a165545093b5071fc02bd45214dd1de2fc5c91a20e0dd5143848798e11528a70972428c129412918e334ef4948a90d14526a454e1135059c8d3ec87a8a434dd0e10aca12304424668e15bd7729e76942071182434a51da1752cab79612fa4094521a388c116e1253ecef334951dc0854fc5796f71c5bcbb94f05f99a1e23bcb915d570a49412e62d84254526a434fb3dc638989090768f11ba878be21e57a0e4f8b98594a2a3615746c2ce5dc549090a946d65514853ec0d14556d043c52a8a21e8a9322dd0d19a14a27c0c71dc3e95227c1dca5214dd384095264b50b90b923466a4a1353045842ea98a864d4994341723445fa1aa29e20b5242988b715f2a22dccd087a0e0bf10c4245b214234c127c1ba2ce5fa12548a88544fb2cc5f8a291b16a5c81727d90f514e115126a2be5f8b3424993b487)
(k 9 15 0x438236a290d21d311311655440feb2a820811dc11cb288521d45424898ac8fb0d65cc5142ca544873ecb9a3657caf0a28438a91651fcad2048683ecb9b2e57d1b334132132239732be3b87f10e638af816517c7f1352ca43a8215721c2d8ba89a90e3fae68488d9132be135264b913f28a7a81c44293e21c0872b48d132b9a125a8424770fe1ea4398e2be41c2ca4947f07f10e5496e0811750fb2e650d6521c9515f13f2a227eaf9732048d93e4299a768b19510895142825150d16a11a2d5155a45b443427d1b16131631cbb8b6a28668a922a16e112568568c70ee29c5b8b6a2ad2cd819ab290d22a9f86386690918e86ad21522bc10e2bd092b4638b708718e2dd1b51409955c9f8ee1fc264f75149f9570f72aec591b2d451416e3fb1646ccd09931c5b5cc0dd46d45081043a8a769350b2ad24d45bc4387f5150d2a451455d352d428a40821d4116f5150d334fb04a56327eb69511630815453504ca6a8aabe7080868b67b90712c0b65389a90d10d16cf717c9f09293528a0a90a93345b8b6b79022c626a38416ea09ea2d98e15f132708709f6868ee35e5cc5f815aa291524a16e869420fb3dc9517c0cd2145ba8211526a70abe2fd631fcd9))))))))
(vacT 181))
(vacT 103))))))
(vacT 100))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
