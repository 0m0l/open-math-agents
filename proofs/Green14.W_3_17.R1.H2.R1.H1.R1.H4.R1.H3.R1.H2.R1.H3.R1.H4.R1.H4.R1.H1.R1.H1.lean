import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, true)] (rootT 1) :=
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
(brp 166
(vacF 166)
(brp 112
(vacF 112)
(up
(br 148
(br 162
(br 117
(k 8 15 0x3f4af07e8ed19a5b4772fc87aee0bf19a32e7d90f5642fc2650933a4691d19ad296d1fa17ebb8d190f212cbaca5b8c707e8b331c176b496e17d1692dcd3b4a1913163b44ea4a18e69d1d5ecb692e0fd19a3157716e5f83157743d630ddade2fa578ef18334e2fa36224abea3a2fa475651fa27423e2bcc55659725c13a11d5a4a965c5d4b19fa438274ba9de2ea2fe6142cc5087d645633f4c752c09f3f40925bd9d424ba8cd0d59a136616e33a628fd6b57f0848a519a76cbcb3a2f2baaf618a3bcba8578971427eb068ead232217f2f6b492e0ce95e6284e9753bd4b0b50b7314769f6aca8e11a18b424cbafa1523bc3f45f8ef18a2e45193a0234bf1dd7b1792fa5c4c51de848cb96f5d54b1970bea4a5dcbaada17e65cc543d57)
(k 9 16 0x2dc7eace0da0a0ace55c973f411a5b8ad2a423458ca5afe669da07eace2ce639e20fd2bc0ee57a8e7485494714b31cdf05cc8d1fa31c21c24cc7116769aa0fd2bc2dc7e98e749660b518a275750f149423e468b99fa6acbd947282b3963062a962f6b9ab27682fd673c4d50cb98317b5056728e04eb2ebd96352cdf1630c52b258ced1fa7492ec282347e92e33431c5785b48d1fa4ba8208d2bd4b0628a55f45682b4c51fa6a9e21aa13a1e45d4f14940f6668cb07913a6a94a77821e5cd7f31c46c639520b6aeabf99a0b1b4a629970a32da2dc5b4cb5d42ea548790cb275251fa1915d45ed630c55642ea5b8fd17531567087ace5256d354970d519930a3223ed754943ecb790f0baa82bd8c5b4a5b82965cd25274639de3323226646e567292879415b4893b425c5297f2963ec3147e9656ac5ec2fcc51fab191b012e3e86d5f4c519a1f60c559c9709711f1dca53f4af3a577087852ca3334df0524b896a3c57d16316e3bccd3a42d4614bc96d4242d47904e96d524ad036b0218e2c65ab0a749da9882fa14e56af66286388d0ad3147e9aa08d494638a58a594722c2941ec56916cc8b994b28eba99a07d31c6681e4c7224d53bc5bc0bf12e8fac65bc30647d632de63b6e07e9621253425d444b06112c590ea5b2e30667415e58c84b06b686f45796360cb79fa06b12e579752360fe2fd095ec2a44946a8d68812e2628891962365c92e43d9759c60c28462af65b4152568a16441362258311b0d54257b2ac0be225970cba12bd96f52c1fa3157930a65cb697b1c33665ed6725d4737d69))
(br 164
(k 8 13 0x2be6158118155c0c12d585187315210eb16b2b25dc26e5cd5926ca5b2e2b27784996e1ec3fa1e3ac898b990f296acaf607db0e9094110730a2d65a8c50bb2de65d7743d6d5d41755dd572367a855ca5861d573a4a51575d452c7497559430a2eeb2abe30e066b3a6a4cbaeeb2a961115f5573ac46cf506fa1e0529deb98af9d637d215b4fd075a962ca58835e6097355c1822be528c537c18eaf8c53ad4b6041d6ab82f669d8557c17e75acaa59fa0c561418a2dd8557c354614b31852da609da0a12e6839de0952dc16541cc2af60c52dc838c75bc2caec87dac2c3abe0c561c1dcc752ceb4851d)
(br 163
(k 9 15 0x2ae06b4b76947796d58452c52cbdaee5cc838b98fb2f652d85565751672ae1e23341d6468cd13284ab226217330a76ab2ba855d735b4f502a5872e6ab8abada078a4255d731f606f9363157b52d5914b30a5b477ac205e57534a61ccd3bc182182d28bc9675d4a50c117932259d752d459cd51850c28f212e54baa04b89f1c452952425a516a629be2da1a161cc1ac218237a60c712a4c512ac28cd16a05498a3359d182d2832c5094a2d41622125e57b2dc15222cb73bc955d4eb5a51d05ed59614b685d56f4c42944b825c9b6cc33abd8c530e16e26d974c430e2a5971851aa136baaf608b2a45a98a8e8cb97b2eaac82eadc88912e304315095ec2ac5d462b0ec1adab48ac8b7a1218a17561559484ed1d2868bb8bbada0b694a0cd116b691d354ef0c530e0a526c5684b98ac284bace17b183294ab30e2f63bec192eb69be2ea0b730e2bc930c2b565d43863bb0e4b8c096d12e3025b58722cc50578c56142da5ddd316d5ed75284eb5a4fd)
(br 160
(k 8 12 0x2d4ed5bc19a758b68d130a2a42dab7a1276aea1d621286ad22ee5b416733475aee5b57505b4ed41c5d4eb4244247ea362da3ac2ea62d6d49415eb681d452b0a595094356957c5d45d41da435096155f01fa674eb5dd25197435690eb0778e933430e3bccd1d629cfd5dc33486a12b2a9604eafa3352517d1ad2eeba9da1915dc7597d2ea1fcb714e7a87496543433452952ba8f11915dc16abe8df17d19a78ad292af634a1d23ad6502e4ed5e42a5915d55f06a9da37c7585caea1aa33e62c6fa4ab4ada1ea5d45d46a8f514abb8294df5a452c5f8a58bf644b698b3ac1f43d5712da5945e4b69af2be2ea62c5d452b225a4a117e758295653a5073f563)
(k 9 15 0x5d99ab285d56515f5a56306755f0eb5f569425251ea2ae2ca4356310d5a421a21292ade14e275571730929d6594b4aae2ea5948686b5755e4424b48b14945dc494eb68d6f2dd9718517f30ab18cb96f68c33433a668628b53b5753d405bcb75d4c298e274ed0b489d18165d852ea5bcdf43437cab97518b32e5bd694955f0849754946092130211a2ee62ccd5a4ef56406f98e29d630b18c55f4ba9d614ece8c12ea778688cd5f4af8c537c37c568cd3bd0917d19a3f5630848778bf3342ea549fabb82d50917210225418ade9523e85c9fabe9d69280d6afac6212cb8c19972ea18560cbaaf658d3743465c12557d9108f8c560cbe89b2ea5a8d524a43b2e55cdf0c290e31c30a6384389292ecbafa1be2124b8c760ceb475690c28eb42409737c75875afa84a4a17d18737d091d28683ac973025a461d8314e14e1af33a315871dcdf18e29d835ec30431d690bab0a768c38c192e31ceb57d1d5842de5dcc299757c7781464aa122d4c50eb10916a3349898502648d424669d6be9ea1755a432e4b8274bc92eaf97b614097425850a11772d44eaea768e94343d4d29850c10ed29c354ba98537c9b0ba92e31c65c63b0a32e31d6957c0df1d68492e29cc54745cc2fe62da12eebd86f85dc758f637ccd0769363bc75982ba8614df0ab982778628bd91a75a1230a5ec2d4c508d19a75837c6091a33a62ccd3bd69495590c29fa0f52a47e8c104fb1630e3e91f334ef01ad7b08765d1d10d065d7d4752101b45c8a365c9742425c0eec3ac67eb0a09712531624a438c5474acb2e316ab8b1a6eb49be15f0c7615630cd24209b132638973f5773a404b8af2648d424668cb98b1971deba85a99d2124682cc5f9523bccd4945e4c8843b16604494bc98b5d460861c4397e19135e5998eb19fa0c555c30e8f8408628951259725c152334608c382f8cb166cb85f8cb27c8d57c7e90e1852a45bcc197b3f4c7474eb5954b)))))
(br 175
(br 160
(br 186
(k 9 15 0x644c3892b421d661d7914f07a8ed66567053cbb94a7ead20b72ce424ad19a2ce424ed1fa7583543ecb3ac22ec35a5dd6714263a126e8bb8bc99158c37476a1283b562d237458c5850941c24a3f4f11de07d142bb867d592c6425073b46e9760c70fd1b2334d53d44d441cfd3c4424839de04ba1e4257710f23633454b425dd7b2c65985c9091fa345073b417659c4ba12274668fd2366e9262125dc7a8685632ee425370dd0a52da7e86e9093b5891771bac8846c599773b46eb0a3fba630a1e24254b0ed46c35413a3c5852da4b86a8ed19f3565b49716e83a1e0cd3f4b6ad2cb86150924a41c684c29ea0cd212b09730b1a0ebcb560f1494664334849aa35a07d27ccd3c49b9ea1092b4b6a6a18543c9b85998e3c48d84dc8d8da2d4758c7424ed7044947a96d0a105a8c72da838eb5e4599da5c85e4fd0cd2da92ad21091d643c8716d2dc425373ed831771fa3b43650706389b1b2848fd3743d4eb0d90b696a2a468467cbbb0a669da374759661da3f456410e26cd09dab196d41c6aceb30abc83b4b73ed6f)
(k 9 15 0x529be3c45645645b9d20df27cac96f334548c39e2b480c75bc2963bb2e60ca516925cdf1da32e5bcbd969375090bda363acbb8dd1d64383ac7914a63a961d637486ac619a2366e9b209f2de6682bccd375691851d6063a3e44ccd37431644ccd3d5510a89770b73ac31d073b408d18e59caf156368cd37417b614b49be3b50d42416f5dcf51072d2b183556944c3a418e5a5633750d0b18c898b32ebb9661a93a5690af12e31cdd46cfd5943f43167690d4240b29bacc9793f40b762ceb43c31675a12b18bb8c721a0c2a1a4ba12a586c97b23e10e2e413a8f98e4dc5ecbc9836bceb09d04eab287913062ceb2b43aced425850fd08d1727591302b45cb1675a123165e4c2ab283aa29a8bb86957730aa58d286c9fa322066bb2bcb4abbac61be0a562cb0862d9d564a7b5634a6245e59d58d69013a4baf631d4f07693aac87884f96f3347ead21fa3643f4b4ac6565075452502e5850a13d49a8d68bb3743d426d8b41d091fa0dd20e848fd58c0ee7e83ac8732e30647ccb92e84a9614a2d4b78294fd06694a32e5bcd51631725a9be86865d6f2c6365255a56d))
(br 164
(k 9 16 0xbb8408c293a31d6d3b46d42cc508973ac3aca78bd94f25cc0b0a17e05694a1f4c73ac1aa31ca50ad3354f59414a7d8cc9875a56d3f418e7597706e9b218b3acbb96acc8ac96d30431ccb96f09d18ec586e81acc73ad4f544182768fd1b2898438c70f155c62cb68c58fd6043b4758f113a3646e8fd66427441cc71e2608c08c70a541dab5bc1ba7a87887d98562ceb5450f4d416e31ced09b16e6c85f431d831f415126cc71ac5b9be1b234a315211890d959425c5ed5716133a2fed28d285525cc76bd513743b22c4b710e2a2062dab2dc7361cabac210e1963f43145f93216a43b0e13518aa896e0bf3ed57274284d597f060aae4841eac597f1355ec5ecbfacaa8b5e639d609d3ac6f8c715705b982354fb16231c2ae4e8ab23631d8133434ec3823e4b8fb35463aae46cfd11b13a09716ecb8c58c5162b7bae09d2dcfb4858517d2ca1875f4c0985284b78b31832f26ad9d3325f45daf62fae182ed7b356da8b089d17f2f65e45f4bd979664c198ef385f5ab2f63125edb105f97b3f57925c5846a8bc9a912e638ab61c33ad49795bc0bf98e7594a18e7a830e5e5ab3ad356055141c3742d4b28c51c530ab0830ec59a95945a8284fd1825298e7586285098e09b1426399a2ac11265cc385b97d6ac6596a334d53bc2b44a8d52de14a16e694b51aa2c84b8544c70d565c430b51fc5b844ade3e81b45a90e2a2ab82545aafa638d623662c2d4b7b0e2deab8b7314df5a51d)
(br 168
(br 138
(k 9 15 0x62cb28a12fa2c653c43c5a463b06ac96330222d6f0fe4d83f56f0fe5f87e82949d0994749b11d09d3f4b90b917d33a12525c6394a4d8565850cd23a2947eb3a5fb162c89b89d212564664638ceafac18644c599756430a5d5ad1fa5f42b46689d675815bca105f8605376fc1dd971fc2f63bade23661c5bcb70c5b125f4ce9814dd83314644c58c08fd2fc5a47ea9e0fd354848b93023b83f4b91a30ee2fd6f55c1fc4e8fd1590cea3a565b505e54f35ed5b02ba98e0ad1a44ea6e359be05998e3d8af0cd18e568c10ceaca5f4fd14f2b2ba9ea05bb8e8e9591975e42b24c88d1b50b76747ead2c586059d15934e53d790bf2b226455da747c474b195930253cc519d30a356bcade0fd362da8c48fd362be8569891fac28668d38b74259d17d34e33a5f4b71bf23a5f4aca0ebf80ba628bf62417e8e98519ad88294c297e7e91ac593a1322b40c2b166049716e9a83164b8b72dec8aca097595a73f42cc2845991f1324b827c9d10923e4ba0ebe9720f62965ec7f0892ca20ebd8b90b71fa2b56917d2ca70425cc0b3a38a3028e9592fadaafe3165658509915a1fa35a9ee18ce8a911f1663f824ca10358fe568b33f4a51ab3065bc60436a5a51d1876059d0bfb56356da96f5e46b166ba98e1892f22fed9b0253c2fe69de70bf6fcb7ac60970d6b12674b71746246fd9d0d66f86e97d0be8972e45f5092349918917f2d2ce95ac5a6e758668c28b29854d469dad1652f66457d2e44dc63863b0e5e5810b904b9723348b09a89a9fa5f44b9721aa2accd2fc4d461c9b8ee41c5f4972956301b4972e49b86688716e07911a4b8872e58b1571fa5f58144c61431d3505c98118e56861c614972e4639fa26e21c639813356503ac972e4d38cd18e6057d53c2f6644d518e18e3ad85037c491824683146e9762bc638dabe8be8558b7089302284c7614cd564e9)
(br 142
(br 180
(k 7 12 0x3f432e54837d1b156cebaa3166640daeab821fa334cc8a13f4e099919ae28368957559d3542dceaa4a0df46c5583c49709b15a6394a06d2b45084b93e24c4b8da4843744b90227831cef2de2ecb73542a525694374778cc8c52fa5bc0fa6389716e61d8b37c62c5fc598d28cd1fac598e75aca0c73bc1f4b39e2052b3a65cc1b8253d7d0f11ba31c59cdf0df2dd1b1d50dd1bebd8fe99d322d598358575)
(br 215
(k 8 18 0x2fd672ae2dc25c529e223e65c4d44a92e26a2548716e4e8664bd94a03587f294ad2eae081f44a8891ec498870ad1adab0264498a53f4ba96614a03f294ad1ad7f31c55c4b84d44a93a46c4d490895354b702d6d297d6644aafe34a24d3526c7d1322244a8a116e47d913323b8438b09672fe359d626a6c98e10e1dc10e31c7d2cec18ba8274c098e4d8d66f98204987327c0d53044e93e21c6cbce2782f27e97b3542ec0de3169a9aa7e9da18a0c560c7303e9795f44d44ab164e9d64b8cc9790448a5664549b23441422b44a88911c1cc449663ce70cb182549f126225ab1aceb0e9b5262c0da24a44b5236a5e4c0aea0c098b0fc4c9262eca56acb1835b867784a89d1260971746d0ad304ed31d070758cd2fc0731764b93e2f66a8ab41c12ecb821cad12e2ad672ae6f8166528b38b35d4ad13235a2ec1549082ec55255d51a24d83223c96b3053531cdd)
(k 9 13 0x355ab25ce18ab0e631c31c7b06a89e1d51face87eaca386d298e3565f8d609d5f413ad5ac20811363589317b306bf84982b49f17d284528d6d598e5bc4b0c89812f66087593a18e34e548448873347eb3a33265c585c3024c4b98e758dd2957d0598c158455826444b5263aca3084946293a0971b44d44e8c53ad612340d53f49718e5c821d870baa424b8c386f8608cd1764389762cbaaae0c898b1ac3f85bda7754c3b223bb8e53c1ad7f0c147cc703593e05db0e69d611e24b84e862c9d16f176b09125b82056526a2742747891a34665c5958b3ec871ab30662c77869cb7b225843d452b168f87a82f235b56ba823ed3ac2b2afe639d60448c5584eb1ab0b1b0619d5fc6b45298126dab31c31c31660cc72ac2fe6396130662c9f61c6b03b8a906d34a6c98e33a364fd16513a3161124b8b30f6639d68f860c60d912f262cc703549f1ac112638fd1dc31cab61c3f413a234533ac972ec1cc5d4b284e91a2e48709b0e62cc316759125b8c71911da3f4644d91dd6f41dcb)))
(k 9 16 0x3acc28584639d68486e8c70c7182d798519717b34631c4eb0aac8508509ba3ad095d4ed0c294a31418725cb918e69d650d796910735e5a5915940c394a264772d22e5b5615632ea35e5a4316624a5061cb3b52b89aa1a95c4c4b4ec28b480c525cb93acb4b6a09718e528b90c7172d3b0ab2a9e7e8c884dd8318ea7971063b5a1e95c43f5a95958b015937c972759d0b918e2742346fac63d4fd0c59a358c2ac849a918e2dd6506397b2dc4eab26687e83f44e9632e47a82ec9d564970cd1ea1aa4dc63ab2609dac2837d092b233a09b18ea78ceac6b885bc6396eac99a2ca6140a524cc76d431d4f3f5691650cd6142b46689713a3650918533a1b25a4c2b121deb28614668b96b4304c2aca624ed58c19a7788786098e76ab283a4a1ab0fd2e4eb024c438973546d062b3a2fa5bc5c8a55e4eb42413a304dd1d2898639b32f6ac83b5811ea2758721c5b8970b718b25d9709710e30e172c598e8f8294ad0c70972959d42412e16171c8718ec5865d8b2feac8c397f2de07ab0e55c870528f561ccb92e31d8b47c13ac58ab26e899ba12e17689981062cf547c8498131c0d621c67476ab26a8c59593750f0ac8d5b0262c5cb923166285c981584eb41dcb08726e25c638568c729455c3f4c747c2943b4f51371be898529810ab18e7ea3e6082ca63b1626e899ba13a1e22f64eb9e2a41ba1722acc5a267e98121231624c62d1f3ac9708fb160d62850931d076bc3f46389d1a90fd295630ed3d43164eab21e22e42745cb1604389508d1e4d51bac59ea08716e31c5cb8e12ebfac6050982768dd1252f24eab287818e2acdd3043bc264b08c115a7593a1aa31c0ee2fcd518ea7846b16604fd47c182768e91be1ba878c58b93f5130d506f94a3827595a09737c7d8ef0ad3ac9d06392e15a2e4eb3b50961535)))
(br 165
(br 154
(k 8 12 0x1150c29beb783d4748dd2bc77aee1fa2125bd7707eadec291561c0768fd5e4c0b06bb85dd8117722abc8e198b56597055aee302564d5855a12cbbce0bcb325f58318b24d8725c0b51fab7b0a4542fc3bcd7b560eb424ba8fd0eb605831c70ee62cd58bf5bd770c39816fcc58d18d1b8217ec5adeab8758dd1093bc08625d851ba3acdf65c871af1d61c13047586bd7710d14a455c15e5830fd4347e982bc8baab2605770dd6bc3a5156ac604bc92506c8e922a3ac6b53c1ac7497b1662f2d7afe35e60c1da2f292aee455ab1dc9308ab7e6ac7f08a925644c29795bcc7)
(k 9 14 0x2ea15631cdd03149d25c639d63541791824b8c75f4e907586e8eb2bc5a4c289d1d66f8c28eb2d21d66150925d971850c597e32e6f90e2124baae0dd2d2d596f23e14f37c6148a9323f98e08f96f61411f234873ad8702cc759692fd6f0eb2d28faae2ea1d65a57d0ad1691664d8b49526698eb0a3a08f9aac28c59854745f5150df18e1da454c15b45bcbb85c8d52eed3859853db5322bb85f8af1de37d851634558717711b2fa35484b2e18b65cc1985182354ed1d68fb0e08d8b906ab0a3b9becbb4e4b85b43f4768cd3ad1f0528d6778d381ddeb1d41dcb499aa784348e92a26c3167e90d1d41fccd6bcc7053d691826f8305a146c638d534e7047db0a21a2fd773b416947c7798e7590eb282ca314eb03b56523ac0b0ac385b4acb0a3745bd1d55c5946bd1d0dd187614b4a1a63ac2908c897d18265c37c37d09182b783b4cd1592da6c82cab79d257860cd58e677aee34e5ec0ed1b2bbab2584b4b5660c434c58849153545c870cc59beb486c8e90d2975614b49beacb2e4b83b4779750ed1de345590f15a57716f316ab860915060a1218290915564316396b79be156316449deb4b2e4385a45a4c113a58c6b074ab22ee1a24dad22ee4541b2bb915564b08c497d31653cac91d5a46b6ac5fcb48b19666bc58de72ea1896bcb08bb9692c24d8788ed1d23bb564986157515e169644bc8748f5614c12c65dd6f31d25))
(k 9 15 0x5dc7882d6c2b2eba8ba85d59743cb691f5c4564564b691f664304f102e5a35bd755841bec296f0c732e5bceb0b917d1fa3b4f143c1da4e8b9063b661323f460b1675a3ec086a8c731618b61416ec597d1f675b2e0a130416ec58c53ad6f42404e942be9be62c2da5c86299d37c6cb0210931c5b4849aa2ee6056f5c42645bccb99137c74ab28a8b286898b17522a5a5650568cd5a5091ea9283acc59974246045c40cb98ab899137d7d425154d41becb8cbade0b70dd5cd751632ea2ea2dcc0b2ec2a1a1d633a615570b516f30286ac69a8c29632de20e684305970cb9b23b56f5d40ed7045c8fb21acbb46ba9630be9da37d6f48421a5f4ce97565cb7ad292ab29b8b08ba91f11f584b2ad258c31c6c826cc75ec30a74ad219721a3f837c97315754543060c560dad5d46ac5d583434374b48c3b068e81aa37cc0a1a455852da0d4ba6d08d48688778dd1d65098ed584345090e4dc4bb2ebaab221a2da7e87e8435150970ee7e9d23bc8b0c5875ac65a4c76fc1d25791b17718ed58498ab0ab2c25dc7761c4dc63861ce91dd631870ad65c3a4608d562c4346f912b499a1851fa748df1d6236768c287e9d6c385dc75b56baaceb2a421755642eed598512e56460c32e6f84b8c13b5590ed5957548431cc291558c2ec3bc6f8af78417d6857b0df386cbaea58c322b38b39970df2cec590e1be4b8625a52ea6843bcd131dab5a52517d3021be1d663af25643821ab284be8d61fcdf0bc92e31ceb5d40c73ac6ca3e1d63f46ca2a0c39fac28c39d60eb61d155e4302454d8b0e22a9b9ab5c5634d54f)))))
(br 184
(br 110
(br 154
(k 9 13 0x5641d6c59592643ac35456a9e5651f0870c58c76f41b463b52a796344431d1318b29e13718ea79136f4ac818e87ad614f30e638dea6e899ea0fa10f65d312b244c75aea60829d3718e2642aee68a58b78c755c58486ac64c94969456413a5851121a29655caca1e4b88790d32d75031c9929408f98ec58a1304f50c113718e4cab2a89b22c618b6fcba8c52faa78ab8b58bb13ab18af31631ce92eaa7826eb1aae52c2ea6f8d51b10f274a9e34b5229e58c5bd572ea52c13a3c8c1265310b1a9e18a31d57296b68748a5932aca2a2a252c5454f18b29eb1855ca0ac62fa0b1afa438dea78a752c5bd571562ae3a90f11328253c53cc5a96a88fade85d54f52cab951544ab963275b506a89d0a890e50a9e4b8b10ba87257d55ca5a9e13a434c58b118eb18d20d518e4354f0c71575cc31c53b16b18fad4818731625cc7156a8a2604e8c7352c3aa221aa5a9e13a2ac4347714f1322e653c7d2ea63ac6528544b195610e0aba1e4398223e4b8b195e6a8be9870c3aa255d1f01f44088762cb197f544a5a1e639ea7e831c5d97758c5187e8612bc3f4bf8538af3ec9d04bb2e18a5d5470ad1469baa22e6579751995f4b992e5bc36287aee21e21eb7825d0f1cd57028d0f1e413a8794a2a21e4ba89d44d371751752244e83eafa35e55cbf9375441364e88943cc70fc1e44dd631970ad28c3f4c591aa89750cbaa22bc3c865cbb9573f46a8ad274fb1732de0f25d43f4a121ebb85797551dab21c4dc4b86caea2d606d28cfd1b2a88309132d60a3544879733f4af1b10c89fa44dd502f86b204329b24e84b97326e2a217e29d7d45429cab8519635f45f8b2ae68f85dcab96f64427411c6b14e4f83adcd18eb28cb43c7926545)
(br 98
(k 8 13 0x1471972da275590baa8e9882955121a52484aca16f16d2c66a861d4f06a8ab295852da9097d544354be84eadaa49fa2ea5a45f54f2960d5156b68990995640b192e9b932355095445a4a595729e98a2a0f23f40ee2124f8ca25c3b8d90fa4f84247725c730df15e1090e23b92e6a94a1512122e9610f20da1e4d52345846a84b8a716706125d7d3f49d0fb0af1bea38be86a8e954427d974dc2fc1ccdf1dc538a212e2fc2744b95e0b105dac625ca88ba7e94e5584e84dd7513a6c858c53a3e2fc12e40a1e3c85384bafa34a29d6742437205925d85292be85189d17e29d370cb8a734627c970bf14e4e8a343d5126545)
(br 126
(k 9 15 0x539852bc4c88994f5d4a516915614f52c2658731c1f453cb199a5b4655942ead48c59cb30ab68b2835aceb19aa2da53cba84e8668d48f56148d102265b514f0af20e62d6d040942234f525d151772da274284970528d49aaba82bcd55947d52429453cc5aea59429e62d752da1672da639ea2ce2f662cc75955105a4a718ec584b9aa18b58c2d2748de9992d2c5a9eb283163ed4f2eede815162c7db7aa794a0a72c4cd5d51b05a4b694ada8d48cd2da18758d991a919ab4aca86a8207d12e4e8c71852fab181aad4b0e19a2958553c2fa61d1517d30e52ada90843c8d1f62ea5dcb38bf1dc2921c91b4a493a8f83e9671f68d8528b12ce2350d29c46c3c87d52c4346f0544b1936d7a1e59ca519109362c58c1fd676ac2ce3c94629659d7f274c707d2ce44c8f8a498b197164b3a364342cc53855d1b52459caf234588539671676ac53ca89675fc29c61274970fb07d94b27c5797351c5d45f83e95e3b8d794b2e62961915fd0f1f45cc87ace638a21672c64e8184b494e2fd1b050ad225d5104e98e1672d23eca707d2fe59cc746c86aea5241fc274972bcab0d39672342351b0a596746cb18f20975f487aa212e2ce5f83622399130ab38b3ac6be8d3a962ee15e5f56743dab0d586b2deb385d4cb99159c59ccb8cb8aac594976c51ccb850ace51ad21672d62d6cf859d7555ca70cba9e1ab6f5672bc5acab8645ab30662d6743cfb21c17ed797714f0a723e1acb7acebe8cb96743c2bcfb14714711f5dc5f21e32e43ca3aa2068c6153c29d5146c3c92e07b1ea43ca709d0f243c6b14121eb7ace518538df0c7284a884e8a743c58ca88518a88a731c4ea1eda83a57d142594878598e955c5f4da98521ea892e30a5f43563b86b75c6acb190f5bd6769c36423e59d91292167114329b24e8cc96308f94e2fc4b8be5f487835ace3c859cb19652f651c792bd7326545)
(k 9 15 0x5a54114f5d47a83053159417551d314540a7a62bea2a09d6646c83ed614254507a884860a628aafa109504a4aca3a8334899095042923c88d9b230451d094c43a46a853a9214a65c7daea14a4244e8d12ac3646f8c7265450d5182262b29be29c5d89718e3354513a28e0ea989455d50d0beab230e5f44c97529e52d31099176345454541463044ba62524a0863897514f526d7b0d914142490898a2a1f61dc5784998323e2ec970ad29c4243c84e8ad1aa7d90ea28504a49b2282849211312b28a88484257f1f6388274fb5841675f50907d90e579492b5451fc29655d312c6296908a58519f6a284c4c197712ea586a9975158b29241c9b5b40c70b22adb53342941cd69c61ca353cb196d334651aa33a264ba859d132ea66a821b133a468cd2ea2950905bd8b2feda98505d2fa1e468932274651af14962cb3b0ade8388ab132da84cb5252aea05d37c1cd69d7d09d4dc9902bcfb23e3883c93232b6204696647db50579752cade84dca5614b6ace16d30ab39f6568b58fb35643c0da43899234d507307d95e2fc4b8c76ace9514212ba98b175132508565071327485689914b47cba8b304e9462b41324b9bec584c8578e662ce91fc47c9b8b310928a4c8888da41c1329b90712e17e21c4089737d8b1593a48d45419a8985f46c4baa26668d55143543554517d18b5d45f446a8a568ba94a848c108f9462846c48d14b30e234ad0a1305153d551))))
(br 117
(br 126
(k 8 14 0x31c2fc63ace55cb1a8a54490817214225cc598e92a9e2de24a2bcc5b0e25cc71e2a785f8c398e3c5635442b450a9217e2b46283145c85ca9e4b96317e8f825d672c607f2ced59632debb8d796731d255156914924a2f69a853cc5a6a2de9092554451c439570ab90e5bc9d0438b759c2fc5b84e85fb22d1aae92a8a7d825ce796327415a284c7062cb905c8b3594ba98e52aa217e2de5d4c597231d354442fc1872fc9d0ad1325d42cc1fc4e8d6c598ea8825c6393aa2a2a17216661c5c98e1326a4ce96d0b931461c69cc762d514854b0b7b9e31c0c759d8b2f65b5510bf0bf25c5dcb398b31d4f0284c76acb48f120e116274bf58d41)
(br 146
(k 8 12 0x177514a88a294159cfb05aa821a32bcb3a1231d8b11558d510585a12debd8bdb2e2f6849b918ec58e4b0a665515153705dd69175504bf0b72f68782b4b717731658cef0b1b165940f2ccb5a32e2ed755ec294498c59995bccb85ecc5b4631dad176a8a6e668cb8848b4ac665c1974249091a32e66ab29b89b89d07717e66a8218b2c678831443baa9b82dc6fade5ed8b07f176b1a6e6688794118e2b22f6c59634dc9d5459d13516322a18e2eccbad2a783d44e8b90c75a45ec779e2b1a8209716e55cc515731653c19953cb79a7685375ec55cb19833567782aedc8862ce55d0965d455f40c559cb1a8a28a0c565c5daae7d8bb97b5056d)
(k 9 15 0x2943f8df16e0612bc5f9e227426e3587d8a3a96bf9972dea8b1659d372b5ad0df13a17e2dcab95a15a265ab0ad32e4c4d48992357d14b5b42645b84b94752c62cc78a5028c57aa2c58b796529ecb84c8ad2c24eb5a9ba422fa1b16ac56ad252d1f0992c232e1376c4ba9575457d09716e2aeb0ada878b18544b197e368f11971635b50f2ea66831d4b0d916d16d2ce1724dc63ac6d6817562d512b42e48d295090a88ef5f4f119aa08b6a9205695ea589900a352cb3b62b68ad6b468a121971a24696d19a87a8a7a8b085bcb1b02544132628bf4253710f3c421e52ccb0359326293a0751f44eaae58cc08c094543c608a291a3025147d2cc17521226981264b097207889d6742d43e89d5d4b08a29512650f15713a6ac6748d424c5054aa2182789450f1212469eabe81b4b928a332514388c106096632c872d4514b089d3156d1511872ae7d82758115152d111371c13025d55119730aab862cc09755444dccbaaece8cb94b2c6b6a1256a6a17d2742b216eb1957275510be9325b545009362d51334c70cd15aa2ad20628992fc578ee15a3348715126a1e46885098b25c9d05f95a3342b56d0ad2bc4ea8a09915a548578990ad2944e8d11fcc752c5ec5e461462c5a5852f256b5a3165d4569791d26680d6849812fc508294c0b465fcb48a362cc0a125e4ad1b12f266b3a18b1ea6059d062b6a316ceaea08d424c093219a314469d2beaa20599323a40ee4c98abe8c0963151212604ad0c515728c9d675350316615512b5ad0e915a6686147a981264bd8e95f5454dd15)))
(br 116
(k 9 14 0x1e2294aca4a16e2bc6144c4b48b76acbb828e578b56ac2ce57aeed698a28a2622a218a2dd69515ad0a3a62cea2a22a9a95a05ab0a1363bc5b82a2388dac29aa04b95ed5865d6909896ad5a3e62a8a2822d2a78182cb9ab2d55928a9283f837c458971452aebc94a2d44098a14a36ac08c0951182ac931235155f44c4bb85a4bb95e524b71de14a5a5511572c61692eec5a8a18b514ab9412dc504ab9590b4ac62bd455ec2d2578b48c73c551494514ab95915924a2962fc8393628e514b75ec1812c65798b12523431c4696e9b9695451533409762d6928251c22a304df165282494ac95e28e25c3025a8a29e24546098e2fc9b5ec0af51d692421152d2cb84491512e57a8a304b70b9b0a1590cb92ea2b0a5dcf116519f2f615ea2a9e2b2b982945a87f2bc63a968aa6a868b98b998b52cab92528252418926c4c98e04c8f11dd4b4d492862cb3ad218ea5aa20f1294352928a55a483a82b18a4819730eb2a8eb48b29695454144c2bc2a2524f121ac28928468c515126a52462a96c292e1215949a94924a6082d5411516142a25058b292315650bf12e92ad20bf2a24b828456b16264c71255a462a2aa78628cd14b1513220af59dab1dca506c5675cca5852d811e2544a525c1ab5045fd732bc2ce55cb1ae68f8cc8af2c6928a5a36bb86ad9735646d972c4a589291b5dc12e5ccaf1bea38284b30b90ea4b98e32e31c12e51caf18e8d846cb18da3c457a1a2ce58c356b39620578bf6e5ab5dc25cc7495bb09b1425245986292e5b85594b17728e2dc6f0c75cc15e37c772940a518ad581d46298b6aca58faa78628756c49747d6915706f31625c2945695e3156906289925c62cc752d15514fd)
(br 111
(br 138
(k 8 12 0xbeb2e5bc5d426c674a162cb6825c9d0a558cc096d315511512d658c18aa896355d450d5084afa4c84c4b6af655c55cbdab2a385795716d15a2da62a120fd55d63197063a6a2c67ea3e30a2bc62a8eeba8ab98b78335870a12dc6389762c2a2c3825d9718a3f862a3ea7825d9751453ca29311512ea28a604fd284658ce89889884ba9ebd9835d49b0d5ae661c5148692e62a8eb48a796528e181314b18ba98105d5971fd751422fc62b06be8ad53c15aa7a8e9a8628a518b6d4c2867459052b164d852851a12604c51424e81362cb1630a674a1335ad22665d9d29e6f47714a37a4688994618b6756930256aa22ae11a2ae4e90907f58d7b1651792c6be8c89812b5350990dc91a75d8b1ad2fa604c5544212bd8668ad5456951537)
(k 9 15 0x1750a486046b53d7d4d426aa5a1a6845cc564b698152c6a8ad13aa89971092b44e98a2853528a58ca8b0628a58d6f0fe9284d545163302849214353718715730eb985156f16f1214345cb0ea5867cb195160c514515351454356f10d1fd371dc1dc0fe8f9de07728e1fd3715111f21adaa9643c23e51d4b30e21a9b90f6049b31c5b45cc2c6a8afa1725856d3144244257d0c523433a132be98a2849d4d4514ab9512ea92851452865d35604b5047d455cca094b424294ba98730228ecba42868515670e79575157315110d1512928fa9e0b913a315bd2eaa2a967e92e1514dca78be8ad4d429651d35434c16140f26a8b514a05ca82b195729ebe85659729e16231c3f94a6681974dca398a47ca516710f0cb9672350931416718e5494a92afa2ce5bc8782c46387f29525335450b79451dc0fe4d98e0c7172b194f058d67494664a896347d451ec28e47d4f16728ea292e7e8a38354bab2eac8bd8b7052ac662c579faa082d4638cd294ac859dab32ea7a4a0af2ea42597025d0965cc505b8c72b419a2d49b12e315755ec62c59caf0af2cecc8bd9675d423e60d6758cfd5150d5a45a41734247321e628b781e43e9363025cafa145212be98a28a44cba8a38c394752d092b535063969424a782da5eda71723f9691675bc5ccb585b8c559cb7b2ea295905ec9b26a6398752c5ec5a4a297565c274848c12945bcba9875ad4743531))
(k 9 14 0x5141dcfd21a2ee5a4988264264fd2cc988ee5f82ee8d99a5b49a8bb846cb3aee32e59d69514fd04d4ba8c56047ea96262a383f84c8bb13abb93107eaeab4a8a8694e1352a29b91b0a31412921b4c75b4ba94514b13e14b29ca315128a5d4a496e2925450733411558c31658ca718e29e25d7752d45031cc12c6bba6a2965bcb190728aa09fa1072eeb684d96d14508b2dca889b2cc8399a1512ae14aa5a6a1732cd450c71b214abb8568cd615414245444b8a5aee41c5cc28462877136c28a897718e8794b5fc5ccb92cd45031c5788d2cd0f12e1632bc6389741d413f41572e652cfd2da9a949304d53d443414a7e94521aba83f4658c543d350538bf544b1829c5f85fa8a7e87ea1abaad20a53f50707ea821fa0fd59d0d51453c3227ea8a2ea6754149415e1fcad0a79455f52507da8a314928928638c52eea292e7e8605450468ad53c848a50c514aa2a4a86ad20fa3d4052b3a468fd5452541cd11410b493654409b29425d695f4c5514504a79450b4a82514a793629e628d696904ea120a52344eac6ceaa292843cabaee2a283843d772740c517e5289761483afa9a8a28a293620e514d10971632928397e7e9aa78811656ad23d44e82e6a29075a4fd0b1a8211a2b47e89d62c514116294a95a4c54940a131ca2a421630f1514abae61635dc608675751762843058b5a465c5da0e9b855d3709bad2a8855ca51972eeb4a8a7da4a668495451633340c7335255a44843f45156d2d4494cd13a06b26c4dc50926638928cd13a121494c75dc484a285a8cd18e92ad25284585b54b21c2924d51124226e928d61875b4be9755249aa2248453cab969494a10cd2d2449821fa5b42dab196a334504a481f450ac65b55131d07354ef)))))
(br 193
(br 162
(br 76
(k 8 12 0x67423e4b87e88d1665783f4970fd2cebb9e26a852cb99fa21a4c4f12eabda12274a884f29c5f9f66c86393704d8be2e54705f8fd112468a30a11fa5c92e2c62c66044d44d8b7595372e68a9be18a2dcb994116132254535057aca0f22d5351bece8c8973115594a09fa0fd5dc2dd41022c615e4b0a6a8687e8c716e26a3f4972621fa8aafa74831d7d19d1ea274928fd04e8a54947e97ea082a2b395e0af59c8716f2dcfb0548bba6a12e628fd59431d6304b98a31d6152c4d44b8b743ceb05194e31c6f85f8df09d1b22bc8903c9091aca32342ca0795951b2eaa483c90f584c50578a32ce7d8cb8b184e8c75bda70cb14e25ca35f437c2bcfb18e25d1d0d13326154154414eb58bb8d65bc638584a493a2a26c91209d5ac29c14eb0a1e47c7928c17533231c795944dcbbac2b9a6a236175197594b3a1e3d2beaa25cc234868a316546d413f4dd)
(br 58
(br 154
(k 6 8 0x5dcb984ba9618e2fc3f4b736444c2b4a52e61635e457973454df03c98e22c6f84dc8b09b941225632d4789d21daba8ad16547c7ea82076aea14710eb695a84a96179302bb99743ceb)
(k 9 15 0x2cd675e4b696143c08d25cb3af665c77a6e16625d4b04b9be3c56905453721e6f87e8b73a417321ebc9813d40792dccd14b2e6638973a4484849debb877a6218b0e1ae6cb8cc886b2e9b9be16e3f4434c70cd0ad3f5490fd314e95a428c668fd0b72ee65d690548ef1fa4387798ea58b689716f2dd0f3ad6502bc638f23358504d91a17e26c2ce4b97b19668ad24c4f11de10e1492dc7799a1632dcb50b70da54424ab49fa4b83bc5bb521c4c73a42a24686d2261725285b43147eb9a5e49715112e1ad3150928c5d47e8a5495691512f22a2518b19512e43f4b68b68fd2a262ca324ab4a2a6f878843c7dade5b815e425652ea5a428c9292ea5b2e14b31c4bb4e21e31c90890a4a0af3ed0959c3626bc47c8487eb625e4975a4a78fb296a39d6be87d8c08791fa3023f4975dc2a265c5458143ceb0b696352c1e4a89f6988524c51362dcb6951226b092e2c628c524b68f22c64245a9660b998a5ed6125d770b68c752c6050f3ac1675cca5b623a4c0951027463b622b54b1f6b6a62d68b396d0bbaf25b4604b58bb8c70d9b5658db90c56957959cb0a1e17929eb19610598c721225ca4b4e14e37c5249765c2924e9095dd6d52c2ce58cbf92e2cd3768431c548cd1670d524a18ab38e92e65b497614212484c09495b4ba9630fd23e42463ace758d69490a718e5688d8972c6544e94c57d3b43b47e8d91f62e43a40f26a8e90468a916eb39612da7692e0b695128c5c9be12e7494ac284b90d07892e6887d8689121fa28cb692e408a506c8ed5b4334639de12e29cfd72d7705b4b59632fad89da364334e94c459cb685b9512ce4086d0cd29412e928ad1472ce494b7063ada77825d252a47917524a31cd117712e59cfd3ac21a3f421acb8fd5cc9281b48696a334890a91363f4a506aada1b424a4d8a13f49737c59c668b39fa7583f50d0da74856831c539362bc4b85391abd866aa217b344d690d3f4f15a541))
(br 67
(br 180
(k 8 13 0x758df13e1262ec2eeb28569255f4b79d237c4946f8be9d2cb96e1ad38adb96732e2b4929495f4eb047c8691a6f4af19728eba889997424b19beb68568dd19a1ba3356506f8f1354568cd1babe80fa59c891526f8f116717631ccb9d68eaa22ee59ca082b5651542b46f24a197594638468ad45451cb399717e8e8bb94b494eb1aa09b15aa396708b1625192537c15e5456f37425c68832e56a3a758d53c4fd0cd03346f9123ad412fa928c72120896bc5cd970890fb3ad47474ef)
(k 9 15 0x11222a6f9771e24c56b2124845d8d10f226c29c4daa213a1e5351492ce504fd37470c11f5959752c879d604b8bf50567074a82b18a589d2e631c988eb3bc0eb69c3165e54b21ebbaca0bb9a73ad7958c3c43c4508595775049710d375673f458ca583c85b961302b98c0a961fa6050f5dc35e3c46e973585474d451c17e2b4eb26212ebe9e21d2030b5e4b8b397e6e8675671422b4ba9253ad411a706ab0a282468a359d0f545ab0eb1474d42c6d39470dd59cfd0bf2965ccef0fd14221e758b9a2a26a2847e9ba3085091526226a2a27e9ba32e19752c878be7594607d302638df0df5b45bc5f9730e91da9b96e1d637ca90b70cfae66dc2bc6fa96cb83ac6ea823c4b994b51c2f28aa6e9a82fc6dc63a96759de3b82a4c09613b423e6a84d9be2e652ca48459511fa524ed2cd8510921e52c2bc8494b21e328b39e27586fa2a0ad1e225ca89da1e2674569d69885f4fd322584614a09910dc9495bcb1afaa88a49212c654434486a12b69ba46bda2c20893546f8f515a3c535115151212768f55b44745689d1e21beba96105f97565c4e9811a2a59da08d16a2749737d6d1375449b03c8df13ac5828243d77166768df5d4b70b39633b46f86a8df52c789fa3bcb907696e0f2274ef0bb95e0a916aba9da59811d54410cfd16a70caf0b68b71fa57b6e2a287ace15a3f42bcd39751972756d2c2a59d60a8b6e769751d62d62bce94c40a4ada5859f29c2c2518584388ad235510a8b2e5dcb39fa1652d65459726e5dd352bc16515eb3aa21771e4b5a6a3f50f374fb))
(br 40
(br 178
(k 7 12 0x6387d8a34dcdd0e915ab487d93709b9795d5b732e35e9b9775241ba518c73457b0972925dd6d26c16f1be5f8af59c1d6a590f2d24b8364a315a538879810e95a4544b09ba9b98a0a5b6e668b997731c539373bc2041723d93635e43c9302ea6891b52c345675e4a792e7e85d4425695cd0d1fa2b4d78448668fd28cbf16f3ec4b87d8bf2d687b6e1d6b3815ed5ae643c6dcbd96f3ed7711b21a16a2b46690d5a4435154dcb7)
(k 9 18 0xdd2d20f24a80c72756d374810b322c5b4890af16e0af1dc5ba8e31dcf0ef15e1f6a38c716e03caf6b0a6e24ab48fa2da4b8b48fb16112e5b4b498a097116bc9fab383f5691692424256d08b12a20420451cfd275510dd1de5442d24c5512dc212544c51e21563744e94b2e657a8e2d21baa88ef4dc4901aa3c89d0df6bd5137451ceb09b11b1f62dc87aa216e3ed214c42d43bc6f9aa33431ccb8a73c41e45aa4ab48fa14e424b58de9992eaa7843cc716e1de9bac616e65c32e6f8929de9b83bc748df65cb686ad851a27ea8eb496215111b5a4df0a7a8e75b0204daf62f2628788f51d637d5158c1be1d2bc98a0d55e4928fa2f2494fd5a430a6285187124a3f4eb5b497056ad24c4758d51d237c7589d236425a51851d637d6304e9d6c0874a620b53ec6f86f91b5e4849255a46e98a0d5b7abc85a4c50df1ba4e8f602944eb7abc94f25c5b916204fd59d7d0dd1d60971fa758b7262518cc90d2620794c426c584c51fa4bb0a5c83147e9615cc3f54b1511fa87b560bb1465b82a23b9465f8518cd29cfb0b509baa2524c88a88c5584970b50ef1492dc891493022e643cb6ac24baee0b098a31d4b1f62dc879d6296644b98e94c5ad0cd16a0d598ab39510d524ab192e0df18e4d829c7d544dd04b98a31c25c929fa2dceb0ad1213a5315f4584b78424638b952c7dada0274b95ed3704493a7d96e05d4dd29ca31be12158c52d6d2c24b98a14b26ebb9de1660879915e5672924b9fad09da2d231c5a4df06e9697544e8be81f54714e2f235ab0aceb48e2a8837cbf15e2e61255a4df25c2bc4f84d86b0e66fa8e04a9466e8d929cc505adaf2ceb494b01e2285855e56729653c971850c2b9a5e56951cfd16b01f4c0b5e638b5979162605475a451ceb3bd1d))
(k 8 13 0x9737c7886f9523142ce638973f40be6f8239514dc4b89b8dd1522a27e98e1aa374548f10af1e22a24d8c53a4778eef6817c9709704092e6f8f126c538748a731428e176bb94a4c4539de5c8a88e91fa2a21fabe9ba2627884dc1bae1a8e5785ccdd70cdbaca1ba54487ada4b86c87e9ba53b2e09718e29c6e9ea17d2a2638cd16a748989773c49b05394a4c4ef5fc3bc2bc0dcef4dc2bc5dc5797e3bc7702b42793a2ecdd03d9fa6c94e7d81ba3a5a53146398b14eb58d10df2a451cb398aa882ce638a713e25c811167e8b398f0f12a40b331c5390214e4b9fa1d23c4c55ec1e23a4c50f12a41be4b8a72e40af1dc4598a12e29cfd15237c9f65c364638668b53a40a5544c73c45cc3e8c717b2a26853719f51cdf26c47c4dc53a4a28e29d1d3bd69)))))
(br 164
(k 9 15 0xc09da3f41d637466aea06698e2ad650d530e16f5dd755b4fd4440eb3643acfd5940c7304c3b0218714e609fab683ad815851d0295b52ea594b684389708735412e638971ba5bc730975ed6d2ad113027e81aa31cef2d4608284c707d354fd031ceb1aa7e84586ab0e7790e0334c126c2fcfd37c6e83e81f54722c355873bcab475691691fa3d40c55a4df0c53751d46c05dd6f594eb04ba965bc52cb4bc20a55943ac6eade5f4b4b0e5d56d16d0334c714ea5acaa79fa14f5d42ea758cd16f4c56517509d3ed6d3b418a2d6d2b0e0d561cb7ae60df1d6b2837475b125ed611e113161d6d52c1d63bc584b294ec39f61873ac6a8c39de2ca62c629beb4a3a90829c4b8c73747682cab68b2a9e7e85d4b2a9e30ab69313b5210cd0518c73356d1d618b5a4c283ad4b2d23e85f4c49ba3ac973f51101f4dd30a26e52a9e44cc08f52629a8528cd17e16d2fa2a831cc11aad28608d932c5949719ac381bed2b5e1aa595870dd2ac2acb08d532c694975a4354374af14e604fb0154d51d66f84844e8fd37cb490e0d9374a7026c3bacad796931c0b0b5ec38ee29ccb16f2c2c08d396916965c594585af262c386bd652da4c54f25d4b47551)
(br 160
(br 76
(k 7 14 0x5d5090f10ba8970975f563424f502a275a12568eb1be3c436511212b194b1635459d04c4b53aca88f10b19d684afa151364dd4d42ee759510152235632759d0a7967664baafa788d949408d5ecdd17726278a1a1ba5dcb78eb0839ba3a4bc8eb594928a88eb15153c31c5dc8696720e308374a72ce88ac6528839771d62c65452526a2f20af18e6eaca3e859c4bafa20e3ad65135544a56a416eb194b3d4fd)
(br 58
(k 9 15 0xbd87dada0dd2ea5b5131092da2dada8578f16150d5a41695ec9aa262d2b6862d7506eb0a8685ecdd59509584a7815e5d54f0cd1ba434434d491b3f57710d1ba84aca10d5ec929891fab48bd8ef5840dd274c39fa10d1fa6f8dd5a412e31c539fa12e3bc2d47e90e29d255d421a6149ab2e30a3b49a8f210d23425c538dd26c77b5a84adaa581353ad7d3c4352be9893f4b689a96542417d15a759e23345b5091dc19aba8234d91e27a8768df1e29a83b4b30b2b165e4b6a0e7e85d5770fd0c5afa624bc9e283a4a0dd3f50d083b625d4b3861d0726226a2d486b5a30eb5ada84b8212e2c25d57706c97e3165e4b0b5e8385a9652ce585091671772dc494a91752ee3c4538a54d42ca839fa878789090dd3f50d6ac26c778778ba9892c29a9e22ea3d486935424b90528f12ca46cfd16d0b514a0b514a6fadada8c5aca8686f8eb10d3c46c82ac78ace2dc5385fa0e7ea4ab4ac613506d594baa262da5d4c4965424424668c5ada316b784e86d15e12e78acec283166156f2dc25d671851751ea3756d16d59d0905d56f2dcb3a1e75859cb29ea07593a365252de354c597d386de9653f46eada1b75ac1fab298559d130c5ade5ac30eb6ace84862cbc9ea5b4b28548d91fa1d66247e9a21fad6a4ab1a0e19a1135d4664cbaca7e87e85c8d55b5255a551)
(k 9 16 0x255090da17d3c4669ea49419a2746c8b49072d52509d1e28686c8638d91e45a9ea4d82d23d9be04d92e6f9071e2929521691072d5253bc5bc1b2ba8a90df42478a962ee375630748dd41d514d40a744c354baadab485dd650dd2d21ba2946aaeab6a960d50a55a46eada1671ea6e96944d5109b13a0dd26c4e94eb19fa16d084ada4d5611fab78778929352da758d51da5a8dd16d1de66aea0ef494868b08eb1724c5353c45b4868b690d1bab29354242ea4457706516735462cc4a6a6e8c382a4bf142235253ac2fc274274549e22d4b2a1e5b5073f5630759de0758df4d47796a0eb494a95d413558d313c44d47781aa4b8dd5b4a30ef2d41eab68ef0f14d4eb424166bb8b19651755b4dd0568a11ac5989d24a759faa5819a6a86aada1aa3342d56d5d45dcc3907075a965bc83b1665d653f43f46a86eada02d4af5b4849be3a478b0a5950d0eb2da0df5b475a961be1de2e4b696a3c41563e8c5b52156b69fa335634956907a8b296d2ea7692e16d4244d4668baa126385b5651aa1131f4b1a6a3d4fd3744944d434ec5a4a59c9d09a8ad444c71252ea789d61ea13527409d494bf26a3d56f3ac2a43b47a9650758f562d6f68c3ad3543c142519631651ea469fa8382c66a8e0aca7e859466ac61723556d4956954487)))
(br 168
(br 142
(k 9 14 0x12e146364639670d52fc5846a92ec3825c1acbf3ac4d5313c41aa3b8a73ec37c30e518d912e29c639ba4549881e23bb0e51c639d6a585f81dc5196120437c578a303c936909aa31d870a51aa1752ce3d4eb1ad4c5873c43c46f863baa3ac31ca38a72cee1902224538c516517932eba8fa59d870315a52dab397e0d2ace51c2fa6ab0e6f84a8f118e7592eb48355690d51e23043556f61c374b494e0a75d46aa8e7d8988d79361be2bcc50df34e1613ac98b0e4b86c8a31210e2315312d25384c4d7b0e2de5846fb46a385a4598d630e6042ca5d46b5616bc989691f49b31d4b14431c5f8b199729e4b8584811aa06126cc761c2ea58c2fd6f2ce7583ad351ea989e218e51cb383ac7d2cee18788b69aaba8d51de29ccb2ce595870928df59cbf0dd12a3545d85b4d512aa385b46e9253544aace4bad21ba0eb274b4a8e53cc08b29251aa1aab4ace7d8598284598fb3ac98b020eb2d26bca78d7966638a71f446c37c6aada1e23ad6965c5a45f86a8d11ba6386e96937c9b52c870d91be1121475e461c639971fa3e8d28b6a4ab39beb48fb0112369aab483d4d94c4f10b196f2c2c38fb0d926c1ea4d4c119a1ea5184b9b2388c5374ab)
(br 154
(k 8 14 0x3546e8df29e58c988f561c3b4778f50f5375372963c4c7098b0e3c47d82fcc5ade65d4b3ac13a0fab193116b2de7a9ba3c416161d630274b771c1f4c093141d6f3ac6fa1e29e30e21e61c7d302b5817ec59d631689ade063b16d7ac67e83ac6fa2a1de4c47d9d6364890eb1f64c4a31e24e843c4495a2c61466f8d926221e52c7d9d64eb3a04e979454df0fb08a97231dc10c528ceb1d23c57d0b79d605397231d6553c43cc3ac67e87e831cfd13a528538c72fa5bd313749914b06ca9e9b88798b0c736e61d7d1bd0dd29429484b5a1f4c0a6eb18c38899810dd62c98a1eb582dca586ea6ec58748a38b732d7f04257d296659376156f02fede8b943d6318517b3b46c8e944d611d410f354839311f43646f8fb27422a304df1d256861d632267e831d131130fd58ca52621fa364f5374ab)
(k 9 15 0x15631c31d1b06e8849e930a5e4ba9d6be82ad0f594f50c2ada18261c7daca768614be96d16714b30eb18c2a9e5b5653f45b418e759092da4c46147596d1091b49890eb284dc7da9e5b426e6ea12ba9da9084dca518e2acb681f49b3042544d88d33416918e25cd55b46bc316438c712e5a56d37477852cc710e25ceb6b57501d6a5b525a46d169665650758b6946b497d614fd4442da16625cb3b163c5850c10c15b4668a341c2dc4bac65b45c96743c7d94b3ac0d1176b08f13ac16d59c3c45cac6878b1a6e83b721d62c6b48608eb0c59693545c8c28eb69c9714ea58c28b39a732e7581da839aa2ad630dca0e6156d43c3643041f4528b9484b48d90df15e66ac653d3759459cb494b10f0cd5a5630eb53c156548585696156d444424b18b396f0689e23b56343c2e4518d94dc2ce2123f49737c788e961437c7ead22de69c386c583445c8a543cb4ac6838b4b2e18b3ec294c5a1e37ab4ace75b129284d86388712e7e8598b4a6262c0eea598e18b52cb93ac6a84dcb4b166f8b4831d8b15ea58c08c74dce916f09758c2b446a6e1fab48b78a38c71fa65d4b16f316b49d61812b47e9d211a1665d42d66388712ec59ea11a3150912135a989bac486388712e26e0dd43c7eac630ab69be2c631ce90c596f43c6385c98b18ea59693ad110c789717eb682d658d8b1644249b8ba98b2c6b494213212ac08d617b4dc7e8b1a1e25cb496d314df04b9753f4f504e8c73f4424990839422542ea5987731c5d47e8992e49708d0ce8c5222b69632ea4e996604eb18b2d658c4c4375630d8a62b492e1722d298996604e95f515)))
(k 9 17 0x5f42dcaf0c39975f4eb0c29d61d618e77afa1de78a3a435691890c3a425a4314c2b125d40b518a758ba8d518a6fad2b683146a9755a4ef4756126a098afaba9371351fa199594b0b0e23a4c4182c3a6a788b098917530a374c08604df455354dd6309b96d0c50dca3a3157561d610b0b0e434438ba88ab0e1deb1a6eb2a42a78b4818a3bb0e0dd69ca70a92d263af61854247896916a1a730e84acac48615d516a16a2a475aea60414737c6eb62b4ada0b4afa8685ed852da35437c5398a8e85b4df1d230a19abb9da10d2d26f821ccba3a758758b31827695212e37c5388683ba3a354539321773b4688d51d64391a2ee25c3b53714e628bb9de13623662c5f1662c65b4c594f0b30d6d784d9de638a70335af2cc5698e758d50eb2d26f8a70d53167790e7eaca90862c3166fada0c53166fa3a212474a705d4be9beb691d1d643b2e3121bebe814a5d468afa7798958c66a6e06aada889750eb2da3f5895dc0c51fa26cbd92e3ada70e9169136314d51721b25386096922a3ac8765c314578ef0b69aa3f45c92e0d53bc7590e1b23447794ebb8ba87798953c7a8c48528c13bd634dd650df18a36418ab18608b312e84a6e1da3bca71d6b0a4a07598a3bd6304e8c709d17231463a2a758668c70b918e5a89098a768609deb6818e75a2a0eb18ad8a3a3bd694c41d618136e639771893029bb621d69286bd371fa3ad4f09d1870df4dcb529e43413ad68639fac48848eb35a14e7e90d2e42eec08fd0b921ced5e563065d8b6243ac77a6206390e75b020df1dc538970df2ac2d4778df09d3ac8742425c638e199721d155b41ba3a51530e0dd1d66c9bd11d1ba8ab321be3ad0906388e94f3f5870374ab665971154dd891090d91873f57730a3ac07731ceb45579063b0e62c9b97707798b31ceb605654d54b)))))
(br 85
(br 119
(k 8 14 0x5488b51c1fa5a87f1522ec7706f07f28a8f84e83592113aa383ba3e6a98e29c58c515212122f658cbaa4a14549490912bb88f8528639522d4a518a3556d0870d11fc5395a928a280fe1acc726c4594714e529fa0d651c65c58ca798e30e0f62257b1915ad4737d1d5a428ea4852d6348423e63851d4b2d47ea6a3d45a4a595126e10ecb8bb14e9298205aafa9a85a8a799762d1d1ea2753108ea9251c2b29291d5a40bb152275870b489d6fcc75ac1aa6091d1fa2754754507)
(br 116
(k 8 13 0x4a99a3754524a0ad3348a9251fc4541635a5414349286389711516a33463a3628e524c11450cd494795ec11f28e66a8a30e5ecb494b2c60f21fc4bb168a9255449b00af5256930a1cc47d775f5450af15a8a925314113374c70a5a1a788b185444ca62182ac9ba147296b29512b5151310c716a568309ba1853c50d515351490b4a9226a5055144c09b5949a98e13531cb3aa218e15e3b969505631511992922f260420569292398a8b222ce58d8512e4d5792d2525775f45dc435695045cc292a89ba18e51d6905d9323142946687d18a579495dd65514fd)
(br 111
(br 163
(k 9 12 0x30e4dda30a92a21351fab996b11dcf02195a1672d6c89ba3f83f4a106088e3f4dd5ec0cb94f74c7b5ec2ca584b69ba14f594acb0a12e5c84c54b445a30a2b0a28a21aaca2a0fd1e4b913122a88871d8f0970f6cb9bf5a57326c0b3ad2218fe1bc142548f60b489d4545acbd9ba3f86f15113a3d88e21c14565cb39875cc1731ec2d2b98fecba9611d1ba454514aca1acb94f2a20b55a4868dd59d7b25ccb11d3863f416d4d4a28fd63c26a988c39c35a4989591bae7969386a2b2eb98515351fa1fc3f5691875cd6b17d23a2d2b58fd05a8954748a8791fa4b874c7eb5270c224aca1a1811351e49b1523f5df0bc975515370a91fa475670dd7b16d26a514c399716928a196374a3172a283f56926a515c365cc3ae630e3f43f49ab8613128a284a926a1824d8fd5cd4b09b15226d0d0d54744d0b4a3a4558126a16770d6b1fa09b2a22c82950d26a26ca90732547e92e0fe0fe674b6a120b515a3f8896441fc7e8e612e224c10dd7b7745f)
(k 9 14 0x58c5acb184712116a4d47e9368f81faa487eaa2238a48b91492a2b4936b78a28434a8925284a90a2941374fd0c5ada544475311fa28a6e8feb38b48dd0f61151fd510519ba305350fd31622c5145cd3506ea967e8a947c296545110a91fab488622a13114b5a5912b4a79514544d4b51fa164b908d9091b4224593747f17c30ec585a54128ab98275110b5222988c108eade0e5886ba821982425735a54b26d9717329e15123a514cb59c0b48c2a2ae654418488aca5b4b4898876ce590eb4ae64d88e9452d20f686996a58212368592e446cb689d1ba6585a54529213a2625485952c2d2528dd13aa79363fb2e060ad25f58b04d959515730a88a91fa2f80be5151d2fab9936a581c551163296658fd17208e91553d690fd52cb9936c38474c5aa22a47eace8f92e0b49416bc515732960fab794f1fc0a8a965058522a308b19731870b1b6e3fb16b4a3e1aa4348a8fd028d3122a9a8fd0fe22a544544fd5a4ad03f96b5445bc71c8f9455ad351412a22925456d0a32d2a29fa6e84744d4a29ba29e8a8c215158ca596f29e88861d6331629ebd8a29495cd6926c6b31c22a9a8c59675445282e68689d564a4828a4948aac659c7f545bf0b28594ad545151351366e82b46e8d62a25644772d6f06e8a7a2a0d2564d0ad23f8312b4ae61512ca564475bc4d43344e8ac94f4349b0fa2e4164dd1fc5f65d37))
(k 9 15 0xa080fac58c10a56455144c10d5054b11507d61cb297d2d236a2214a355415445f43054b1472d65f5511a7485495b41854441f5650a55f49aaa210e2ca2ce5d96f31c2949a94ea0ac61e912ea8831c4b96714976c59c5889728d7d058b6213eb5acab4851d130a32d286a82a28a387709ab0e5dcbf0b683d99a928ac9350c513aa2a1a1495b45dc4096913aa29fa5383f81b5870fe3b84e98721c5146293515126a14559cfd21c2f653d3715126a53d871510fd5ed670a29fa4d5771dcaf0fd0a293514a4c8fe0fd21c4a89b3342a2b688da8a5d8c107ea924d45149aac203fad6a28a29873f551274a7374fb020497112294a48fe3143683d8a3334514a3951115135292bba961635dc51a827e818a2b29894e1fa1fc4d98ea5a3a13e31c47c771075fc3643641ac2ea524a28d63b98e3c93628a4246ca6a28a364c514b0b98c72cd4514b544a484b907504fd35423e26c9701b4811acc713709b31c7f03643f8e2a88304d94d429c3f9360a128a2d658d35544545412927e8ee0cd0cd0c7364715441313048492e4d88988f9b29a8544a4a6a7eafe0c713e2bc4b9971412fa52d1f09715e3faa20b791f3055128a9a85149aaa2504a49fa519ba7a89284b9ea32e2a4514c54347e8928494a51453150d17524a18e29cbe991514514973f56912541c1754d50d1511594d51d0a09fa4342d51d5a4159434668fd5d41fa33541494435355dcd910712e28a4948e83047912e4daa228a494c5026ca5514a483457d28aa09fa10e2ec62cbb87d18a2b283ade51d35354f1))))
(br 76
(br 220
(br 110
(k 8 13 0x9894916129206d424254869b214e3ca8a1824243f8a29491841f6ac8a7a625242fa538c75147926d7b04a90f28c594ba8b0959514d903cab28a8173435592faa2a12628694ba831d7556443d613642ae989594542bc58cc29912ea1634c57d0b0975364a728e5bc4f86b28c51c9b95e2f85796f16f2e65aca318e878f2a2a6a043da531c8da621755644c4ba9829a816f11cc71aac38354c13ed1d0be90f17b2b27d8f244cb5a8a07f18a2343692e18e3ad870b5a8a35463a1e2c65f4595454dd155441635453529226a7a843c790b9aca4b818eb79672d687851daf5f551514fd)
(k 9 17 0x1bec5a2aba842551494a281d6c0843ceb514b52a21315450905e55129e5ccdf18b1870894dca2ac675a2a9a8758c0816e879d6a29252d451498a421725145cca8a6226ec0a2ab282ee175314eb2a24c565514544545310a8acaa2a2a1514c43a4454df14b21e758fb5142ea5bcb5aa284a6a1614d4928484879d61d66fa8a05a8eb20eac9614d4929513c42965452526a30a17647d772a2a29aa46b3a08d25c37c152879093acc50758df5145485c8f10b91311d6c083b87f32c6d2d42126f9612ae705812625142aeba963424eb2b4304839aa9a87897528a3a41e22e45d96a01ac7932e31d67514ad1211523047d3ad250789091826a8b29592625240a911a57a964dc4d459d9743d453acf509a8a9254594ab8bca9e6f8a29d2065d99564c096a087b02424acaa20a892a0b262b9a6154537c7a8544ac97255c2e54b165181545373ac8d4557d063a960c723635446cb952d2102e565031d6552d253ac83831c4b97237d155440c73ad651756a47aa921d64543e84b9151652ea58ceb0eb22c2ca2ca296b7b1658ceb544b90b9a2a172758d91e2c08a59ea9a8172be9aa234b385f4e95dc3547d8e92cc16721cfb24a758548b994b2c69a9812a28aa8a7e8758c285f9d64c49706154f28eb09310d55458703545c9be3c5590909aaa481fa424df2e478a8e14723e32e55c47c62a8e8a9bea2ae61aa3c459418a4bb0a09b31d3137c32e4386f87715ea38a88a10c895a3b8548fd2ccc70e61312bc639e275a960af16721c1e4b70a2ace564a39570a895a2fc773c455c733acfb4741591cc13cc3aee3049894e28a26a5150914b484594fd14b3041452eab9ab253d15018a84acab98514c3b2e5ad4729e2b2a5a626f85857730a514989353c4173565151fa2ee789213a50d))
(br 229
(br 178
(k 9 17 0x15e37d450eb09b9d66389b97337d15075a8a3bc5c8f52d42ee315452425441acb58e6212514364a29211debb95115141cd50545314549087488a9be26e31c5b9d6a295ace8b79632365143ac46c47c53b1e31c69d1f14ea891b61d4f2de46c538b90eec388f8a731d6308db522de31d255dc2ee8da8aa58a28408b93acfb0504d53d42ae359be8780fa63883a822e5632920e91a28aa8ab99fa14b29c5040b74c57321e4dd4529e32e6a460a966f852cc728a177504fd145484e943428a6f8ef0754628fd18ec29be191514c38b7ac215147cc73ad4b05447e8ee2aeb08ab97f514eb3ed1d0aca2a424608262ba8d4a8a6c829d45424c5030e31d572962de31d636942946383c94eba9b216b29c63828ca70fb2964dcaf18e1462bc63a1e3ca8a10f30e988b9ab28aa6a0cc94a3d4236c89996a5412ae2365bd4916f2e6236d482e68791b25d49514fd11d03994a6c8b59820fe29c23e29d871454dd5718752c644c3ac607eb22b19455bda70d518b2d65bcbf98e1f643d450d91829bab211b65c3b9571871fa344a710718755c6b0a70fd61ca08438a718e61d4b47ca3544dd)
(br 172
(k 8 13 0x1d66287797923e4c462a6a0c552c6fa2a0f118537c3145f9d69a8344628bf3ad2504dceb314a8865cc0a9643cb99816ad635dc6f83b9d65ac47da3514a8a6a0bb9d68489b8d54842ee75a8a9291ace8212c28bf9750fb5acb7aa2a282de31da50b5a1eba9b214e2ea9b8c71822de5acbf93aa882265ad9d27433ac88cb1e5454d45cc614d194f52d153741b2a289b8b762436465c5b8cb96f4dcdf3141852dea28a59634248a9be14b454e9098ae63ecd91313c53543428a2de53c2ea758dd55da53ec65cb787896f6fc34a90a922de65c628b7515731970df47cc08d11ab17365c4356f4d46145fcc092e29cc50538c75d431ccb9755bd5152d1d)
(k 9 13 0x2ea33a8a92554511077ac22e619725c53a962dd4504c5873c416eb785d5a555cfb0c8ade65c58cba92e1e253a96a8a3a28a26ea786043745a8cb5bd752c2ab86598137453a9e4257555c62d630fd06eb228eadea8a6a2c252430216a43579086af25d54558c524baaae2ae0fb3ac78b025bc5c88684dcb79d63750f515614d577087a8a524ba8a4a2215161c0a715ea89ba7d8d283755751573474524645512c230e78813a3c5315441ba538b7514fb0c0a8a098b2232cdf13128a6eaa21be3d45d4dd5250f0aba8a525734d56b0dd0f50a94754b01b24e8fd58d4b0b510f2e665d571ab53d754d41a94d48ea9e494494c28dd52d610af0b193ace8604eb1d22c65ac4eb3a2c65ac5d5313751508921258ceb1e23649d03a4892b4424c0865ac64eb3a18b274b78a53753516b2de30a26a6154b58cfd0c72c214a5d4eb262c38973c41826e8ab9d67d83acc52c635a6956f0cba62baa968eaa21ea2c24dc7e8529313024ea6a34a1573ac6e9f62de58573029db55bcb0a968ea92c4846ca79455ac4949a909177515610294fd5e40cc90d5dcfd5e53516f2f22ee3acfd5141d69a8f50d5a6ace8365893742e66e8eb2ee7eaeab183f4929d624a26a424dd02952558ca29fab784d4849453756b54541)))
(br 126
(k 8 12 0x17552c53c172758d5063a9e18eb19d2a5a4214a23a614f1037d1524ab1a1e23a0b9302c29725ca9e474c0b120c714ea78359d6d4aca1152fc638a758d4b54414b1bab2a9e3d40df55cb2b0a41d1d52417743d7905459d1eabc85e55725c0eb3ed572e6c08758639775e46eacebe8614f12e61d6a38614c09be0bf12e58d7916f604eb5f51d0bba361d6a590f06a50f6bd511a110f5dd491570fe27cb990f5e56551416f24a43d635d4684839775945bc176b18eb1772a23ac5559458ca8a4ad483acbbaca2a2b396f10714e1dc29c3b9ad1b45490d58ca503bac67a8274baace58cb286c8dd68458cb3aee0ee2fceb51541)
(br 119
(k 5 8 0xac87f595632ea4257d55d370f1504a8a4a1475cca78c28c39d6ab9631af5451d)
(br 168
(k 8 13 0xac861cc74c4564c11314243ac5f4565851d29b825cdf1e26a86650f1e90f234563664a49855f41be9bab23322cec296f504dd514624c28848c70468b1b12444ac93ace9d63a52502c92e61c2fab19472ca9b82f22747f0d6ab84dc7f58cb7a1e26e52c6389b88d18a4e89b8c71632224eb3a1632129b91f08d1312754b18ebe825c5fafa2fa4dc638fe13a2caa291a6e9d60c72b2be94b05f5632ca6f8bb4dce945447c3b86b04e9a5294ba8c54c40ee9888712512e4e961077166639d60c89021cc639d63041be3648112e35463b0e1616bc8aa966e8295313c51d)
(k 9 14 0x8691d3642fa475453ac28ac28a294b2ea98821c6587752d1d37c454494ad0ba9635643c54114f2c698a1a0d7a96454df474524524d90baa62564a0a1229630452d59454dd08e9b2165282929150b0975262a5a3a758a083ac47c35b0a34a13a1ad754c54b474df2a5890a29aa3d427c6384554537cad0ac9e2145296639d226228a4dd151826fa1a0a394537c78ae60d929c1825bc7737d4b1f68e8a593129229652487acad285256523a435753644c4ac8baa828485187f2fa1e41e5a11a2a2852d5928a8a9ba28241c474b28f53642ca5151524a26228a28aa0a4a2ca55d155f431d1d3ac28a51ca5a6212e1311dd4b474df2a42ae26e41d6528a4f83584dc6b1fc22a5146b08aa123f8ee6f821a2e4771fc48437c6ea8a2968a8d65f8a28564a494128a1dc7f65c1453c4532ec352435852fa5145649898128ab29572cea392e1412b2bb88691d22a6c8848790793644e9ba5391abd829d4b2ae1bea384254724a0b947437d0d48565075a4a3743ac6ea3ab0809737d151152ea25d21212b98fb17d53c0fe6f85f8df1dc10c3b8bf25c53a961be2ea92a6eac84c46ea3aa483f9571ba2fa3b80fa5f4eb25d0f05ec7f1372fa2debd8ee25ceb08b3a4bf03644e9ba7d94e2ae0fe9b8d292e175212b983fa6e2964ba8e0398e22ea5645925c4d89b8468a325c470aca125f47765cdf514c5))))))
(br 211
(br 67
(br 126
(k 9 15 0x598c11aa768638bf3ad4b03ada10eb17237d8952d250c78bf12eb68f516d2ca2da5958b04ea2a4457561c0bf3ad1d30a788be88aade5d4c283e8b32ea1d68e8608dd26c2e46b6bc598eb62d6511124a5d4645cb0dd0bf3ad1530ab6a960b963cc498507a96d3742aec596f37d1516d0b2ada6ea2287aa21ea17d5446845d57752d6d04bb0e2ea3d5891115dc3d43a4c13023742cc4d8bf25d7d55c43c2ee768df1baa5acaa483ed790c296343c758baa9651c2ce7d94b21ebb9da474236c58abb221d62eea4a961773b46f8dd43d650d597e25c59cb79631668784e9f60b7b22b28ba99955c3ad672dac082cd0f1ba29e55c9754460428cd592ea4afaa28b396316352c5bc5456d1ea2da5bd450c718b54458c5157d2de8daca2da1eac48b196f664a4aea6e8ba8599675940eeb196f2ce929d618b54413a2d50f58d070b2887acea283b46e8eb352b2871cddade65d6d52c1f4a286a83ba4a594a2af221e6ac5f98959d635dd41)
(br 168
(k 9 13 0xbb58c14eb795770c18b6bd5707158c9706898b55c6b468ac619a11a4449d5bcbf0c72220a3176408d547422a4e9650f52126a91a1131a22ed5714f35663936c3826276a8a4944c51d07a8d5474c2b0e18519a3554523a18555c61d6f3d57d3c437c789aa5154f0c759ced1ea4b96f16d2044aa122742746d3166e8b7a0e2ea06f17ed1ade0bf6ad6731622217e31d2558ceb50461c29c75aae0a755cb3b662ce61c0a3374a755d8b1211d61af5f5451794943a51558d3716502edd35d58f0ba8f163da30d11762fc1466e94ec58514acb3a18141d790eb1ba98863cbe9ba16d28a5f9d61795b4c0a0e17d3753168d6f05d9ba3ac98820eedba62edb30c29da564a08568a29ba1856f4839dab2b56b382b45148a9be3f8a70ad1da368929151da838235253c56343c0cb8d129ca321e2de62cc73745246152503c99737418e28d754c51d37c2b262ccb9424b8cb98b2ccc0b0a21e31c519ba0a73d5313b4304f10548c10a123a32e548eee0865c8fb164747891a1965184756131665d113ad4b)
(k 9 17 0xc112e41c788b29d60435652ae98ae61651824d87752cdf0f5052ca49be8e96a1da12537cb55d44348e8a5a4a3d4f11732962d42d56124a15751d311751eaa0a120b9aae04356f37d735654713152d150b09495dc8389290d23a3d4f122a30a29e8684e84a8b552d1d24a6f824ab28b29255854b0c08d159498a8e24aa09d654b1211d594475811472921f6a7aea03fab29b8988334eb20e92a82b181e4cd07db569287d9d64c5453bc5d40b294653a96849210bb8a4ae662cb39465d443cd551428a3c8a094b0a35150918219a304849aa7a82d5751313344c428d414244c4bb89721e3165dc599312e45d4fb51421aa5973262538514dd43c4b9462e428a6e9313ec7f098b021462d4aba120b54344945a93a9087d98b1991f6a4a8a4682cd7730a41c6095276831c86aca1366a925173296292514316a5b2e51c976145d40a15bcc39752ce58d414249085d597514dd0a30b196a5c83357510951430a5d50928a3a831c771722c68696a4d82d50d23a54a622e631642557065d5716f564a2ae6a396317d53d1537c152584638928fb11524a3448d1252a49d52c2fca59631ba3d417654aeaa0846865c3b97552cc590f28c2fccc855d772ce849753ed453ac5cc505631772c65cd453bd6d)))
(br 160
(k 9 16 0x614df1da49429c25cdf5142c6789851ea2c6365250789093b575061567424274d48a549486952c4828a335ab2de5f8c29be28a424424dd0972627894e0971bad093117d28a5d57730a342cc9753345a8748df51429d095941ba53853adeb086e825d312eed5ac64d818b3adbd30a295250df4341a244c8496628a1a2b19d6614ed2a57b1250eb07f0c2a4a41ca93b46a8dd5d41d63549d2c60eb28c2fcfb72462c6896321abca8a0519ba538768dd1d6638cb8518cb96f1dc5ca620ee758ba91332e6e9be2de83a12b68b2831cbe9ea17b3346cacac581426f8a7425750f50971bab283c58f2f62c66acbd8d162ccca8a1da3357506b58931eba98b494eb06e8cd594b687689d1bab383acad2da3346a8dd1133120b914e3c8cd5641fcb785194e31d093b57507a8dd3ac6a814e4e99628c2a45d1aa768e91b43547496f0a70ed24ad6ace78b0a05496d16d5bca3aea76858cb396d25c58cb398e7a8b696f18b312b1a4a83aa22e6052ac67a94542453c126758a515254418e498a73c56317707718e75a8a929de17e2de58cb38b18ee638a707f14e2c6638638a729452c52cba91b59417e29d4559c975dc16f5d4a92ce25c25c3b98e7587a886ada2a206d12e28ca718b29e63a36b2861cc498e62c58d1b5d4dd0b7aa20879265bcc709b1265f82e94e1dd6341cfd)
(br 162
(k 9 15 0x9b61425c59b1e18e32e4b8ef5dc2c2a59370a70b0a965cc976140b31fc973ac5e46154b4c42da988b6a9260427484ac21632c2d68bc96f614b697e5d4791fa17e5d48db02dc83b8a709712529c63a9632e9b83f9371461666399707f16665c4d92e87b42bb8bc8b08b68ef5d4788d5b1ec286f8c73ac2c24b95114b3ac185315732da98b5aa39da11b2fc53862d79163332bb9752920a31726f8f51d298ae60c0aee5ec4b97e08db027e98e37c53a960a88c51fceb0bda2a6f8758a53bc53a6e1512626f82fd370590fa24c973ac53a1eb2813a29d855cc2ee86915212a58a58df1e222ab991a13a2ea76837d8514e9baa20544eb4dcb99be29c1091e21e45ab0a1a2bb92e3aced0f10b992e6fa1a62819a52ae60cd3ac52a6e77ab21570fe7583ad810cd2947703fa6e09b1423ac8d262238424ba8da4c4468ee6f85991508b2c618a2a4598fd14ab39772a23b8758b1aa22ee3b97b4dcbf0ef0b33b4a705649897962cc09491e25d57309294e2c6b68fd52c2ce7ea1e6386f8e902482c9fa468389461d63b4196519becb8748849d617e3a4ed6ac7f10f0f11465f9260ee26c26cdf1e2a387e8494cb3b4a725d7d)
(k 9 15 0x17b17b25cba825c624baa1a6f8e95cd47062d895b41663f9d63a41b2c49751aa4da9629628e5b4b7aea296624a3a1a0408ee4dd4f14f2e6a383a50d18a12e18e758df14e7ea96b2843573053b0aa5829c14e2e4a31fd4b5b41375d4ed0df32e5dd752c69b8c297718558414622d853554b434c51753bd594841635945f4242be8bc95ab2aae185484848c113a37a6656319718a13a77aeaaca6e2da42431c4bb3226e2c663b1229c6145b4c158429c37c5385391ab6812e6fa124549b0df14e62ab2a5a4a30e1155d4c0afa0df22abe8539b931204ba1227460981614484c53b56d086aea34a46865d750e94549b16d2ea62ab2a58b391517509b4555902e4df1ea3a5730638f2424609bab28769750c70b937d1506e94e37d0d5b5474c414e18b6b4c75f42ea0de25c7131d8710f0549e22046e8cd5f4f50cd1825b4ed1872fa0ac9be2fc53a6e43c5657d5d45f4a59fa1d6b2a420a712edc85cb7a2747e8a558cc2b1230a37c75aca0ed41cc289d56462cac98917525c53a9604b975624609593b40a96f5890c1594ad083ab24ea6e928ce86f8fd5d4262a5ade025c9d26e758e91beceac617531c6a85397531631c3746a8e925d4b0bf1be29d3706fa6e31c6aa1eb286e8d50639d635474a96ac826c5189d3746f85d4df1d2c08838a732c18e758d51d20e958c5b54741c262758df5d4975f51554418e2745aa4230e5dccb860ab2604b6aea5942fa8d9ea0b28eec394f0ed0973756d3f549))))
(br 168
(k 9 14 0x2ca5ac8389291d07ea0e6a9313c458cc085688e8bc98b494cd050997304d55a458c27a0e1f652cc38c14c4ef0b19652d65f48e9aa3c42ccc71371672c62b2b7a1e8387a93518e5b446cfb13515a78a62768608b582547f05697eb7b168a84d5311faa5865d250d509528ad684aa2609762ca594565d1d19730e5bcb196b0b591a25c5089515ac5a2a14b1ec2346a8508ea4b8ad3f56937c5bcb387911d11d255810bf1673ec31665d5728e0fb5945a55959c7351418b3ed572c62d2b38668549dab083f456a2a30e316cba9622a3b50f5bc810ba87e8ad455872ce25c0ee15a88b0ea598e056ade59d1d11d5d40bf21eb3854aaec797d28ea287ea6a0d117ed595729658c52d89494f1065c4aaca4247a9da2fa3340f2569daa28568608ad3b5351752ce316316baaae316b1a4a11a2ca668c49812b5154dceb0b58b5ade3ed9115936628a6cd6709b9a2a796b0e19aa5156d11d22a5b441c6aa1e4dd6f63c2de5b45bcd543c3acb394f1a29b8b68304d5475691452da4d4608a29692da454d51131a253cb7aeaac8345751571310fab796743c55cba9f62ae5bc23e4fa9eb4aca15728a7d86fd6d18e87ad6c5814640ade2d658cc708aa622c28ead23ec4547a9094dd890db937316a7814f74d7563c6bc931422ec8f99725c23ab48539976f47d62d5713717e21e35eda8d792e1fa5fb161af55c83b1eb183d4d518e20e62ccbada22a68ad60a3b7ad593705fa0e4c49bb4665d6f5f42ca668bb13128c2d639ac226a5942b5154dc5bca798905096515a7e8185352d22fa5b5111c5b3051a6e3462ec9726cc70455cb5b43f4f52121ea58c8a96d212b291d09a95e212ba84d8bb4758f0fd0f523a425af0c5ada475155f4d561cdd)
(br 162
(k 9 14 0x2ae2bcb59632ee2ee2cc2bcc58e94c57317728e5bc3345690d3a451c2d48905f17e3f9beb482b4790cd1762d4549da3acfb02ce5695e75846d6937c23ab38595c35a4df0972627685a54909715a579d2b98bb8409d60ad2bcab9d27d84256f05f5bd2ca424eb1153a5574dcb765c0da524a315a1971b458ccd19d4542e6cba4a6f8cc85195e1ba1b5092c614b2aecb8bb494eb0b9a2a0fb15e424a337411f316a590f28c7d9d6b285257307952c59c508a743c58c848792e428eba9f6768bb8dd21216f5f5692921f65a4b717717752cb48fb26cd55b41e40f25d5ab4940f265d251634742e68e8f6b4845963212988424baa961371e5633acef0b51f61aa1aa3a4b90d51d2d592e31616562ccbaae31611f2b4a3356b78ac979356b19d614b3b47d8604eb10937cad1732fa2b4e94c42f2c7965302179322664c0ae66f8d517d15a74a2a05bcb597528c5f2fa16f1f4518ad43c793753505f9d61be3ac25c759463c54b0df43c2a459ceb3ec2cc8a855cfb29675b0218b14b65d652ae1bab583750f296bba920c0bd265c6dca394b14732ea79620e91baa792e06f9974948d8e63625e41d656a4ade87892553d675f458c6acc5ace65c2decb875acec78b3a8e8e8605b71495dcb78d790f16e29643d772dec587d94b18b2d65196f65d655a4fd)
(k 9 15 0x9896f37c5bc409d62125d44545651d2ea6fae63a43f4ba9093ec111305750d518e8a9ba1315bcf11650eb4942ecc09632129a81573b56565c3345ccb19de928ba8f116342535565370304baa6a565572c61363f455c8aa6ac383bd6126a4c4f11212ae7d83bd650abaca9295915722a9aa6e0ef18b5651d11d2b21fa2ee61cc59de37d654842d4788ef22a988234569a20fe6f862cfd3a40fe9b9de92ad2a78b68b497332e17518255d735b4778c09692da2ea77ac28e8304ba9be3b4778868c4a3ab08b58748ef53c564bb8e91de475730eb19a3a477a6eb2a420b761c2ca5b5731e21ab3464d8b761d6f16f1e2ab88e85c8c745417312ecb96b37d0d1e2b4a6217316d302b7a2a11d2122124c4df1d2b98fb1093c5574d54710d1da1027586f86faca928474929d60b50b54c454a3a6f8b29313b58905a4b50d53041aa3c86a8c165c68ab28e8c58db9776b44248a97734416a25c60ad2c59be3b475b2e928434604ed2d48aa62b685b53103fad23042d2bbb5629c334608d510919a78b2e929de0eb2628491511d1e21028ab2e0ed1aa60859856a628481f5593c48a8f21463045a80d65bc8e98e6093137c2b412a2b51131c789d6c0a6a1d66043545cac6181615a10b947431c868d51020a626c5c8a728d8b0bb98e43465c305ab62c3565d4b19be344758759e2b4a4a28e302b28ba8304d562cb196f5e5353f54b0ab94b4747888785dd871e243c6f4cc8f15f55716d2de2ae5b57d187594bba967e83058b2ee31653c98b0e098916cbade30a028d8b3ad4b594fd065d4b594b98a59732d41debe9aa8ea421772d6624be9653f453cac9da3d46aca38cb0759fa1aa31cc11e23ea6aba8236ba8b59a13546a429eda99a5b57d07d29e2ee66aca7e80d29ab62cb799737cb514b2de6aafa1be1fa3bcc75951d5a549)))))))))))))
(vacT 97))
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
(brp 135
(vacF 135)
(brp 110
(up
(br 103
(br 132
(br 98
(k 8 15 0x25cbf14e20d8b0d2961514a4aee2a25241fc524b09511ed47139312584a88a881e54f4e4a2b4a28a5187b186ab861a8e0f228d4f37c28aa383c865946a785299729e30d571c4544ac82a4794e415231a8ab192e29e524244788c754459c1e54f17a29ea4a721391b437d495148304c92e2a41c4619465fafa1474c4a48152b6aae0c72f486ab2525390ba8915641a92ceb28d4afa9c9522c22eaaca1a2ea6ad8505f5772646fa92a2ae60b51212949709718e2d48305092e2441225289f4e4a49862a22da59418e548b51752da5f50d6945b5634e4a48a49752a290926af8be9511893425f4b0854a725456d1510a72ee9caca5d420c59848491132519aa3c41852ead094216d2a4c284c8d09bd3825d4df5257d5154b)
(br 168
(k 8 14 0x2ca2eab78ba96d18b594c2a36166166519aa1465941065d8a92947a8242ba8a31d4b28468a717552c989852aeb296325ca546c284242524a504b86a54aea17e4c84c82d8bf2da1764190256a8a1761f4599aa15a26425c5999b29410625ccd95a12e66ca51c41f4294973365498ebe82de439632f6614851aa29421cc59850992b2c884c8a1152bea8a0812922f57d0a166c5485e8c7152615a55d4f101462ec4baea5151b28416f46c638b795a355850da16546cbd2442c6c58285b15b4ce98d03a9462145d8a595a2957504284194f295756b45d47a97a40829625ca55d4b2830666d752c6ea8cd89715a33625d755b5452a541040921294508b18a4b2a568488990c30a91672b4bb31c1f4c58a146c21cd29753c5d50638d559417a2a47d2cebaa7216735415a484811425d81eab595a2ecc720d5f)
(br 84
(k 9 14 0xb2890aea1412deba94202f6cca82ba8316b995f5953d58567204242b08b795f03eaf6b2a824e50d04f4bab0aa09493c485046d654e49082cc990c762440a7a2ca1c541065d732cc8f85b4cbaea57d1b21aa09420bf2eaa493d1632de52c58d6d14b2decba820d614123ebba362ae57d0d4e57d0c4a7a48431d3916f2c610231d755056721c2ec598524a08f62ccb3ada1652beb3ac2081132b093d08714e9c821c538ae10e2eabb8a72054146c282525751572be9e9e22da2ae9c85853930a57cb1a82868be5a81025ed752bea485991b0b32ce63a7a14b29eba85f54b59434aa7a1a15729ebe853d7d6242ce49abe63a72057cb3a1a42b0a10a2f6ce9395942c628cf109312e28d1b051af657cc75d54129455ca399b0b31f42fc5957364c2ca58d1f16666c146388990c72369c8fabe81262ccad1763482cd751f4a10b0a820696f42cc3587714e2fd7d2b4a3844c570ee29d7359c29240862c8385acb35245f177285b90c18d89911a45fa72be862da1056b423ca960ad66ca58638f62ec6dc838e220e29cb384097eb18569be2ce2ea62d7333652cb35056d0b58c625c66c5b54b14640810256b360815b4b2a9609917c29c8728c4b96a12626443821d73434296cd84515c504a48a310e409662ce0771f44e5675ccbb65d45)
(k 9 15 0x19c1ddaf17d2fc29428a529aa041a8a3b95ab38a4a0e5d853ca71661572ce568a5142619be05f4b0a8a594a58bf2057705f4b0902568be97ea7820486a8a8981c49097e2b2584b2a96619461735ac1d43e946081214bb0a10439023d4a318e5e82ea2924c450a8ae28b3aee28a524f52045045f5911d52fabba3617d1e4b598e568204488ea2053d28e564a48a49775145650d284514b08245891892ca40a36a59670911461c52ea408ea12233640ace08718d5148117546c86942a0810e2b8e21962b491086a722b47910716128252452ca4a622b483b8a06a41ca49ea16f505772057d2d41452cc51486881186518bb2840cc9495f4a0a8a408a2a36145524d52b48d5b452c5d8694b512612e618bb56431c16a4094259d3d0c7167584a5a420bb2845945d4b398e52831d752b42844b88121a5bc6390e59c284b392e618b69671425d8b38a10c696f21cb1a1a4196aa081dcb50ba96a294f1018625c770d6cc94a2b4c704384398627c264529065aa1a9c8284ad05d5393c421ca109c85b5412848712e8696a0810ee28456850a365a82647731c9304b96a1322d4c720c07737ca50cb2d431c4e5672b4c30b1a824fca4841c4b95ac58528911f418e9c92159c46ca12ec7f02ce568a137c4b9862fc10aca840aca1412b248921354bb2355f))))
(br 156
(k 9 14 0x3125f4d2ac617757d1b0c509718a4998e09528cd547c2ec788d54843145f4176bb89092e31d5f6a51b5d43145d49718a47c93146638e30a3043b2e7d85e8a90876251f46d6d16331a049abe2ec51a3616ab1afa05198a20d7d28233258d5f5b50d1752ca0875951b12e18b6648d9a95f4789412cab18bea9e2ca58c58d9f1632cab98518b346ca95ec2cacc828cba94920e54ba22365d4838bea42524868d2236435415b4152b994f1631592ca5257364c5d4b1ace236be98aa284485a8a31e44b8b1862cb1afa9091a025497242518f2628316b29225b4beaa22be16357c888fe26a11f5d4b1abe296a88e263858d452ea57cf10b694a5142541beaf912ba816abe85aa824b852ae618eafac68681762d5975ac3145fcbbada1a75f4bb94158c9705dd7d14ec59750c4ada584b297d31416518a48adaa8a9604843892e31d751a9534a500a6528e26397758c31c18e5292e0528e263a9a1226a462d7d5dd6d57d1b30c434a296523616a21a2ee6458b2925285291a08d8c72945aa422f4915b40f27880ae518c71e47894a16525462411b755895b521244c506396d694b2aa298804395a2cd734d4d52be2d457c0f2b9824c4bac60ad30c49b32af8e26382ce5d43f98eaf945484f5)
(br 144
(k 8 13 0x52cc305848d5ed4505a98547431cb18afa361632eaaf986a6b12448ca99b5d48d9632fa535452a21465458908714a5b4214528428a5624c71950a59431a4b688d951624875845d45d5672a25846840e2be9751a4b0b72a2a3a5482945f8f2058d452357b06a922316674988c31e55117517b2ce58c8350d7d0b5175694a89f614a2340e35b5991e40a769c6357750d630a319d354244614628a51e4c75454b0b6b3218e3c5752a233258c32ea78a15d45d4126a79aabb8ba94b2c6c29514741262ccc73d40a531ca89be0bb16a31463aea52c58c61575534a89aa61abeac8a78f51860f5186af8be95f234ba8a919c57c0469aabeaf657d590be94a57d990ad33ab68be94f0b515a7a8c35d47916f1aa4c4ba8b78ba8514ad2ea3c8a95f4af94a1750ba95a3cafa2faaf9ea1751e4514ba90231cc354549)
(br 162
(k 8 14 0x3365f4b09a11c15d4bd82b90ac8baa634c28cb8d232ed081912cd51236cd883ae62fd6d505130be98a2ca9a862ac254446c2ce5da260d13ed510cbae659cb097b66cb196625c5f8594850b99072ce25d6d534a5504a96a44d410e2c248a6aa080f22ca68afaa88b50794d499068aa2684898a5025d975d4a88595752d658c59c5d56565ca885d5675ed13504a96641862ccb19512341e40f28998a54431410e5a879122a184caa2e08da0c3664599630995442965ccc7176a19a21860c35ccc517319b2e64387d8b1ae652a86868284c304489958c284c32d458c8f9511632e6899221751867d8644d52eaa582d44c8a12ea438284bb16a898f506a94631cc35cc794d559050c5494aba85d4871e44d42965484d4871e5990c51975953f0438a95f55147549)
(k 9 13 0xb69591774d426ac487914b3321425f50d17d31d59474a488d8226afa7acc85055f2861e5592925285b48905bd3535463ab2524c3071ab2504a49ea19946c5f410e5f55746c1575cd0d4d43445d857c9ab5259ca190eb0a3a10d534a3824c7f27a474b0abe1c617712eb6865cbd8972959905aada12e52b128da828995213108714a8e9132640bb2551d0c295f10e3c8d131c1428e91338d59031d4b0d518eafa3aa4832a595310b314689831cd10c74d431c629356251d2642965b4c30a317d2be5da3a18657c166e18d129c598b28852954b0a51a2afa3a6388e8bd22671ab24884d42fc5b4ba96546d4144c1664c858d952ca488be97521c5296d04cb865d4528b697552c16668abe63a3a54aa202ec519528da82544a48a093d26a524a898614d0875449906293558c0b56655747c9f951564a4a622a24d46389a84d5610c7544996645d4b182648714aa89521122642f655cc6a3629e52c6d54358d610ca97526a548a102a499694a5186a8b1213d0b52eaa585aa7eaf835a5a8c758c2d53f50c12229c46b4a2d4685750a116aa58264a716a16a5dac69a8d29750619422653554559474f1)))))
(br 99
(br 67
(br 84
(k 9 15 0x17554461c59d5f5352108daea58ca8a8231254451a7224246c2eca18d15442ce8d84b886a9a59c8f89c85d5392a2a6b824f56d28652a8a1411674e5c13561ab5dc58cb3b0a10aca80a69436248561ca8b2ab68c89672faa69492a2e0859d5f286312a49516ac191534a490acaaea0ad54545484eb0306a68e5b32c4aea2d6a2860d751675940ee28c9eb1215f534a7b42528b69511e459d6b4e42ce0b6ae657d4d28ae08a34e51f16d08102159165450d4f62430e59d8b1672d6a7b725f4b6aa20e362ca18a885987d286ba8518ad0fabe902a48d0838afa3445f56b515213d4584b296d0e914a28e57d0d1664b85150d66c594b68a299b50d931391572c25ad3d1635041468f90d1452c6524a79765ad6d055c972dea493927aafafa2862ca7483c8a525cb585acb30b5a8a74b3614730628e53d6b176ba8c3aca5b453cb689b94f46d7d0a794a1d2a28d5acaa08faa88ba9651950a52d6aba7a5044849c93d145684c38b5a82b685d4b5a8a1323222545d654c49651452ca5ac52a82a885a96514120c2d6dc856b2a35a862425049e8b282ea595896a53d4e55f59d0905bd89286b083e9432ce5ad510909611754d426a8694929e47d89286248a786556150d670418bb18326c7d025d472c64d96b2ce358cda86a8b0e0c1524b082559537215a2cc8102c94a4caa20a496166da762470ccd8418936e45259550d7d1492da1611ec5b4b0b3660d7d0be9872de66da70bf382c19755454b165090a9e5249eb5214b584182909095242cd3d5f42eab093d59c2b4d782fd8b29ee582d6358cd9832d6599756bc62dcb6255157d1d)
(br 77
(k 8 13 0x272272599090f214a8684242747916a304bf4c4435732623a47b4e4b52cc295310b514a86b6a30cbb1822123a5471091d2d592e21a3a59b052a423054d6244e44e4b321204ba7a8494f29a564e91212725350d57c5bc484b1b5e28aa7a861732c627248460852a12598e91652b22b25949c92e5cca6a62c484e48496630e0e25f8b518298ada30e5ccb78b1b5e30ea7a86c981c4b50449e24e40c2ba8674843a51b0b695f2f4568b54243704e50d10d5d4b515a3c80f2a48894842243c96d4e421a5249eabe50d092943c43c89d195484d11d41653a44097a06b214ad07d2624c8748499326081b4788852644d0254b2885045274613a417a0d64e8ad424812ec19d1c4552ea594810c2849390851e24c94a099474d117d10961cb78aca9630ea785d8a491b0d529a9094a264608fa0acadea59652da0cb5bc2fc52aca5b58709915a2745349c94abea62132444e91e551)
(br 56
(k 8 13 0x52ca2a422ce8d96321228e52ca0aea2129e81e4a52ea8887487a94f4e44f495102568a30f11675d45d49eb065283544a9660612542ca5f461164a52650905d4c594a27d590ba96f27c2ceac94ad58295092961e4a34842dab383a4599221e4ba98631659cc29753ad115445644e4ba8a330ca287896316330e28d3928a8f9514d4484294ba9d62427a858cf1264a8828d9b145242304baae60c15f4a891152d590a6a42748528cd8c99675ccc3b5628a5945d4a2965544a315119b64c624c397559d3d4254309c89ca42544eb1ea4244e44e4aca42185504a8a122b211b2945aa722b2849ea2585a85d5412a284847ca894a2b4f51dc1752a2ac94a242758565213d4564a896505a8a55942ecb3aeaa0a12d585a860cc49874e4baace2cea1a7a2a22a23165b45d5674e4eb4455f)
(k 9 14 0x8e8790792b25a8ac8b593e7885d85d4b51463ca8a2b21e5510f10b529a908a2975187544b996f06557d5ad47484a29516bc57c8e94547d490e31765cc52d4f23e2a258d6756428a909d216161c2956318930eb7817520cb997629563173565930ba96f504cd86bd6b12666cb694f61d511b932a57c1824984a95a2742f4a320c0f65d96f32c32c654b52cd674254316b10958c5f5450b3a8acd8b09591752faa29632de378908a49672b24348fa8a32a0d62cd6742573061222a584c8792b217552cf113a16347c528792ea58ceb44453d1b4e42c6a69492b2292196acb5608556416661a9a5259548425c2ce568d60d624c27a569765f82d44b05a8963c96b17665a12af84e4448792d428aa488911b4e4a521215a34406b245390f2528961494242d45257308516732d5f485952221092fc4e4a095f59d3d5b40f27889d0c98569c63c96b5142e65acb1a3e9ca6a14a11b2945d8fa189272504b5ace2ce9895a14a274688124b39021672d6848e9244ad1ac102264424a494b50c3125bc4d4c4ad32c244b589c8a4902528d12cc2124449d1660922743c8269325684244290215a3c899294bf5447f))))
(br 97
(k 9 17 0x4b88493912e3a57d059a12c38b697552c1392949313a2ea28c9505f4a5424748eac182b23a4c396762d215342549097a0bba72c48425652eaa08305212a2564848792949313e11f2945a8bb25dc1059cac8d6528a586bd8b544a793e1a92cea09512b24bb56025452926598bb1091ac166398599261592123593e8fa72bf82956d0272849592942945a8ea8f92e1392a2272544aca4228254509294930528b559cbb1dc2ec4b81dcbb126b3a7aaf829c568e95f43a43a49752c13a294568e94dd950488d65e874a9a1392925281eca71e4424b99516541c456844897296ba97a0bea72e18c59750f25fd4b1215cd4d5b46acbf8504a688fa72544a51763b8b3089151282849391490be9516ac9b9674842ea3884906149513aa8ace848d61225989c8849395f431653cb6a72b3a3e5681f44e44494d434a50432b40a4a12484a89751e4b595a3584889d2ccdf109091212568b31092d4e957c7f15910d4e42628497a0748fe348204e92f49707913904b94a86a42a68788aca722e62c29ba121e216f13aac9494840fe4b9494245f4ba8425752fac193d4e55f1211612b28493915a1635049e9492b24e4b513a21a242a594d12e528569a2c484e4a68d616a25c2ea358f2d689093912e528d15b4750810529664c488a725641752723055f29a3e8a6a623c862c59a6e1e41d4972be8483c8bb3a55126c0fe9c8176af85d57f1465ea72515a90791492b2608b58b98b194f29ac385d44eada5655f47d390c10f2788ea1820c15655f54535)
(br 73
(br 175
(k 8 12 0x17506850d5fc88a7204d8ea59ca890a3552116328262416a346acac652b6a29454ac6304bab129c8628c298b58cbaa9a139534acace149272b685289b166a68ea42a4216a175182599630b694a2ceba8e29c8c4aa2889d6062ccc8e22a58905fc851fc294716d53915116709d14a3a8bf982b68a88a4982bea421752ca544214ba98d17aa6a728d9ea0a954416b30454aea060b1275aa25988d83c8608852a5513d41593125aaea13d564f115214a62454aa2b185f54b2860528ea428c298d305492a290a3a14127ab19570a51d4b3834eb2b0aa886293d1391494dc9e94f1ab1f57d13d1362742fad593d2d40d2a723b89b264a51d59f13d2d627a5284c8e95446acc18bb05f87127a4c94a4b85049c93d2a2b5b360f514a595511a10a53ac3054f2ee9cacec485ac9c88eb565b4b2a9e23a615510b68ea5454146d09)
(br 166
(k 7 12 0x1510a30650ea154a70c126d3105b4a947ceb04e51b2a4609ea0792a47495109d0bf10a4d9874c4759762a20c1ada9c8b3aa27a8429750852eab691f2a2759a22b22f65b426c6286298952d630a961d39042ac6788565450a918a9caea544544ba9890b6a965ec62d671c162d4b28261c9e8c558ca7a728d85d59b16d2a250d7d1892a22a2aca962ce5b4a195115762587484a5)
(k 9 14 0x30e9cada2dacd852909182098a369c90926c74aa228a2964dc14aa8a42a48cd96709b8f21d248aa28498a1d21ea26d392a29a8b18ab96361c10d3149aab29b88d8a2a3a102624eb0b558d3117531427ab1a86da85291d01e5391525298a4bafa14366c2b2629354dca5829497312272424a5634294425495d4a49591e4b5a8a628a2a86be86629e1315154311d4d4e305291d46cc488113930e0da8f246c40a8a9b98a2620a55f4c3ac6a1ace14a1361fc548a50bf14a52cb32c68e8b297d2d61221cc3e9ad1490772a4a525c095754d69852946b56b6240a558cb5afa59c0a31c44dacac3a628485f5091372624744dd4f2442ca2cc53ac603bacad58a753ca509b8fa4da36a89320b2aa24d84c9d61127a82549b4243ac58cac94314f20c4da125d81f4a782a462b5e2fc73424152a894f272504ac9eab5827a4c92162454490ab20995444d8c54e41364ca1217548427a358a34e44c8ba96527a26d412a4a52f4212ba818a9caea4d4a8ac62a25d56717d26e314a19515f49a8ba93552da70a19752a2be82d4c526a9bb2aac85a8c117e5445445258361c272c1a96b68475752725445d49a884aa23885a8791fc5445651d1d62b2524a8a1262850d090bd17e27a5aac632a52cbe99b56429c424a896d27a5e858c84b6a46cb50dc52c2fa9c93127a54563137336544a5ab23c936d68a88544beb5e32a544598a327acd8654519511515d4c561d09175109242c38f12a215161d834744d4389eab585382424d9515d48e8f52ccd105f8bd4e43c8ab85f94b564788b52424244eab22824c56362448413152ca7b069cada4d890939090a920f29caea628ba94b14914b5652150c0992eac18e2314264caa621321755f4a0a728d88485908d90a274996255129475)))
(br 61
(br 94
(k 7 11 0x565751e2a08aca420c55fc51a722721654e491078ac64e4908a894a4da6214a1755644c93944418ab195104494a6556d1392b2baa4275809b30559484136608a7a36545393d42e6052aca3d5515f5311591591512b29baea5b42b25d49b2da10224474aa2bea420a52a44d8be9652eabe93754426d595fc51a7214a0f526c5484d94a3087a946a083acbaaa216314ab39522622949b1672a232214a5657358d434f509)
(k 9 16 0x5b4eb1364342fa7594f47c791512ec3ac5f54f0aca4253c9c86098352c305516b40bea8647ceb5d4790a18c52a2be973306b58ea0a889d15253da54e4788275592929085f4b2a72565450549392928f8ac94929e90aea1e209ca367a9520a9272524971391591754e5455cc11b4e5454dcc509c9451635f45d5935cc58d4b5b458c51573296a183aca9272565510fc0f2215591212eaa48314baada54539079086a724249b07d1632da989675440e284879272524c525c2a253c5240795b4a88d69ca9614b2c69886b25c9b1390a88f2ba98ac18292544acaeabe8ac81fc62aaea4850d094f573088ab24f452484aa29bb2a13d10d2ea4d95118a9c8f10d59512c65d5592921365d462a722244f94f4854d1d4a50d10a8a9e21a4d5ad1350a3314791570c526a514832a2b589c9510b28a5a9a9c82d471514a88f24da622ea58c2a4a1afa28aa59113ac1fc544b095258c2ea18aa894537c28a629511365984d95118a2a5635f45d458ca297509b152598cc8c560d7d18316f2ea6f8b32c6a8a968e85a84e54f23a4f4a909eaea5249c8ba886a6e4daf603cab252454a8a1652ce53d1b17358d393145d45254550c5f4a28a29312cea79110b1897306be85bcc1aca5d41e454b4aa5a3aa894a2a258c2a45149e8e2cd8418a914728a5256f29e58c8314a16a2ce26c3e94a54af60bba1a9c9311462a53928e4c4a294937c0c25296b2ccb198a0cdad6a28ba8ea2922a4c507f14f2c6378c196325ca55457d13d13d2724d8b186f9631662944f49c9491d453936bd821a695594e414a5ad391652c2564b3a1a35659d855145ed493142b24c5631652b22eeb396b515435cc1834e49b0538f216628a86936bd8292baa720a71e5453141834e475aea1671e5455453742499))
(br 79
(br 181
(k 7 11 0xbd2be7a9060af9ea41b0e0a1a42515951592f5770bf23e262849455bc8f8524f528a2be84afa07a97a2656f2bea89061062fcaf9c6398418e3057cc39be8e88f9474249912c6545454705d4751c44c87f19520daf0bd1325f89c95157d4f)
(br 193
(k 8 9 0x1224f55f2a23888e851873424c512105a8ea8483e9315449b11f0a947453c39a128495127a594af8d6549353adc305447d4244c475a9a2ea3ea72bf93d4248eabe5d82a498aca10d1d56d165265452ea4e53501cd6f23a4caa22a2c591f4842a2909ea2a44d89954426d214745245f49b3a4baa7a1522b5514255f1e41895d49c90959461c485755b44e426c62ceb5bcb2aa206b2a4ca921272be835aa221a718964848e88eb12a8853d393128491d545c314f52d7f09c96f4253d57ca5)
(br 205
(k 7 9 0xaca3e24211162d513ac5bca889928e258a35d450d3d42426a8f85b4afa427a9512869e95114650d3d2a228cbd1475449caea4f499425ad1092a238c4d82be8f9d62be28aa8a124c89088f9d61434f451a123a82be28eb695747ceb0a29067aa9a3c8a28baab254454471abe07f1367585193d4247502a4ac889485752a22722b5092f4a5)
(k 9 14 0x2965445446b6ac20c4849cafa8f852d1d21a718338c12122f6a88356bd8c10831d626d515f49b85447f23e38d5f1342b259471a6a26c2965fc9baca5d5510545ab37c388cb136af8f24c875951064d1f3ac7a8f226c28a2ee90b5615f6ac57cc998b47c71aea17f565512954d04dcbf9876acc5aa215156443539152718758b69511e426ca88e32954d0e32be03ea9e3ac4daca1d6baaa2098aca5d5511e4990eb1ea1223d423eaf9d66085bd5f4241524247a8eb57d5117314d5441775654b50c2de4849c95120c544cb11d38d5f1e457c57cb6a9e0ab96f62d5f3acbb06ac6b0c529e544bb14b2de7185bd09242544cb57c544225092f42ead5951534a50cdcb1210df47457cf502c2c3aea9082651d212245510afaea10913a4c891545ad0b6a9e55c4d4b68265515958715721247c9baf611f55c6ac71aa25d55f1e41bc3385b1365db2a07f1e42be3f9470ae4d8e30eb136242af94d28e4d8242af95a29a609d63c8d60af952718e606f2447585455f26cbb5fc2ca9c826caf8995451d17527213a3044c8b2a86a89d6888a797f0af89a1e4548534793d4848e62ec18b5455f29651c1cdad17d2961511ac718bfa3eaf8f22be5d9d60f22a2514bb1392a28892203c95a758bb07921265848457ca6902a493904297e5486a15f17aa8939444a50cc26c1e4528a5861dcb5446b6ac20c528ac921272bea3e21a5448e9c611f28e8482ea8e90954423eaf89b4e5ad08eabe1c69a89b1652be5d43eaa23c9320afa3e758545ab21a0f557c4e4a2a6a2a51f1e42fe55cc3a3e0791c4cb1362bea88e32954d12db3))))
(k 9 14 0xa48628ea122af81225198a1511be4845998a3a85689d09113a5dabe848519350e27a8a891d0a7146848eb0a31661062cc3f8518fa84829256498ade8484d4305750da5987f544eb15123a14e28e51a123ac7970c4e4a88eb05d53518ab18b18b19222c62cc731d6a8a3a2a251c4f4a8a860ea2d4398fe2c64c44a859851d7554549315096b407f58c59a3a6893215928c20c60ca3424106264a93ac2b45183d48318a1bb5a0970ad245091d65d97a1ab5345bc5387f1cc1c62beb79667589c9512b22a2cd8baab2628ab94f2a4a1859509544272628a92a24cb960fe21262850d091525e81cd510a8a8a4f4a49521372c68498a4cb2a2721395dc62d511528d850c54afa079314a18a95cd215343ac5d85445489ca427589c94d58cb30ee1764babe198bd89929e29a59871abe0a8a8ea682ca544b3966a393254821aa69392be358484cb0a91325185484ca1259a8e6282b44c9c63f8961670d62ec971660f52629c8b196714f57c5d86b16628d095440fa1aca30772ec0d6428544c39634854d0759630e6219325995229258c1a926549514534849890755252103caca2c65d54d28a15f5fc5191153d391490994749c84884b8a7a8e4ca122ea2ea848c3a3ac4911544c560ca5))))))
(br 111
(br 97
(br 175
(k 9 13 0x2122748d88d9511660d52c23991b25d8709727246ca8ace0731dc13a44c848de16a3b8488ce4d85d5212c62ea4f50911b44c974dc1495b4a8b960339222d47726dcb1d62cd370304b32125447755c5655135262c868770b52fc3a4564c596d2859772c875bc25c5451b0b090d1423b8b305aac25b42d4908ee5351b2cec389c89c96a544545214dc31a4849b0e92fc634525212a23b82049b0872fc5d45d5212125447755c16a274339660b51dc2746726d375bc4318b09091d2d48497e16a11d5249c9093542da9ca1a3b85442745aa7243ace09b1dc4eaae2425449c8a89632cc5ec2a2909ea58c27d0960d371ac504ba8c697510913abea7213a2055108485a89d434bf29ed588691b11b13a4d9510ba9094342ea5f5392a28d92ecb8908b515127416a9ca1a2721664e44eaa218b4e54d46d670849512044249d55c236a887a9752c62fa5d50d4e45f4544acaea90821a9c9412924f4a51751a530a1cd3d2b5094dc7f)
(br 166
(k 6 9 0x2ea09a93aaca8a0518f2628c3a6a46c122518be9593149129460a1a9c85282b2a3af614ab69360f20a10971e4b3aeab985187961cc54841e48d827537040afa2755744d51)
(br 193
(k 8 15 0x424ba8ba9612ca5b4b7a92272a7842490ade2ca5bcb69aa26a5b49ca1a2da5851b52c0a35bc8103c92152428d09355510b31412a23bace1212a2c38b096d52c0c52a25d5612da5154b19761c672e6a385ed7d175282b189c921296b688d89d2eaa88629352a244d610629872ce5a85b4544b6b0e59c77136908204c52cea389094513924246c52545314274b1a6a8f8c64b85950d1611d4508515632ca5841221e47709b19c4246d242524a2afa59c63139242614b08ea46af62ca16f62c912ea13a525451752de59d215444840795d54f4e459ca884891a28452484b2aa298a21a9aa6e121584b789d1612824e50d14214924252d090b3b165253928a16a484cb9130f24dada12e2fc2fd4119752c175424a49d60ad204524d548451b0ea88a485d54f2c6514584b6975435394d487)
(k 9 16 0x1095bc9caca28eb09632ae2ce5bcb185149c96f70c424bf5f4514292a28ac96b35440aae28aa3ae61475d455c51a1223e2d4cba72c3ada1592da5d45650d4e45cd454d45d4b798b1af17ebe84081e5492126ab0ea88ac8a08212ac94f315216149c8b09394f4564848d0a7216f1472c25bd7b32e8493616329e65d393157d1ab10d13a205891371674e4b098aba860828d41262848a5a420518ee8fa721aa46d3d5b45644b8b08b3b0a9e8b39610f25651d18717d2b251d4b5b413aac84dc79102849395d5511752722723a84089d28421a52450a1223e65d3924218b292cb91351417e52ccb0fa1acb18bf5f425d6718c46c5f85f9752224e8f23f8a283c8811d41e4cb9424dada2ce51cb196f1af16f2fd7d00f2758911463b89d5bc28d4761c2b4608a113a2ea524c5b2e1855b4565752ca3ca96a890ed38ac949149424564b08b6a9290832e3f862a3e4b88489d51c524875145240d5316a493aa88a88544bd9aa5b5494842c2a38b697b52420412a4888130a6a89d5450961c2eaac8baa7a52452474a8a2b2584a498a1474256d0ab83a59751c9709d18542474b0e16f20413ab78f25faa2be89a90905d4c55652110913aa88565452922f6514a4a1215959c564b09362cebda4204a985424a48e92b44f8484791d2244a5544634dd95))))
(br 96
(k 9 15 0x3b9c675ace25cbf20c5442758328e13129e4d4ac8d652486a6e51cb52645bc4b89896d29e24265c970f54dca3afa589360e3474212629432a24d418a3b911634136236a78ee15146d3d5ec9929c084a8e44c3b966c18970899661371dc9b12e12e26c89a9a5884d447137226338cf84d53744c770cba1a21aa388489a97544c86a6e4d89711d21226c15152c410be26c77222539323d8264af8a88c60a8932c385bc992a2a3b5a4d83b84253726cbf099055c4b264c1a123d44dcaf9d607525c5088d10d265ad060d0961c2ae25d1d1d6afa7e598de109314286909575f444d511092224e85d432eab9592be9ea120afa7ab784d4731362455144d370212c3b062925648489965c731470e641884939121284474a38995449b35428e52d6126a4e423ab08bea7216f2aeb2a624c82ae9c9654245f51d57ca6a1a4f84f4f504e866d4729e5350d26d8915724216a9cada059d6129a565754854314715732ed78a70cbade51cb595766c3a49897ea886a94d135175222b6875975545a717527219738d4960c2de60d970539c612125c869315f41ea35521545a718c60c545a717551d3f52c131167425b320c274eb08f90d594272544f51514c5b3167151272525752dacd87189b23a3ad831e413d55cb3b6616f5459b09aaa2c1a261312fc29250ca8ade51c4c4a71352fc8315110d2ae9a94332d6b15116a0a4a7250d09151286286a4a3a16d2ca4d9492a29894d6345845251d2629085d49a93a10a594e33ac6361c65c2a4b094e04c56f18cb594d61cb3852c9094765c9f0a926a539060a728ea193532c28e55ca6a1a1312725350d2363c84c47a9592d4908272989592d421a3ba422f8c614d55d1326d7305351b26cb3827ac193626a544cb0cb0909425449b1dc296869492a23a4bf09b55c20ca888e9091361a9424cb72c75b2eb782ce4e9d62ae4f8318c395744c9b1ac4e4b39431672b45088991d2fce357c87)
(br 101
(k 9 17 0x2ce1d4a2827e488795340f290891272af96216f4249c95f051d453144da9a05256f2048694511359c718eec194a28a23e2de524a69392a23ac4360c718eec380fe898204c52a2b192eb38425130f2336b786293547d5713f0eb5442954551c9908e90929c2a2294b316a3a85d4a898a2421e4b15342ea4257b0a4a121e4c504e96629d5109a93a212868314a532ea2a9623a3d42744d96314ea2886a721670ee62a12b99323d853c7583a4988992d4568989624d858844d6f15ca30132a888d3acbf59c7705d49d089514eb15114517528a5a8be4da8e1392443687913a16a0a7a966292218a5ec5a8a799514f2b2a6a423c94a0629223985f945296a789b2c42624749111b13aa28a28f518728a27436a629c859ca2aa250c146a59492e662a124c94e318428911211d6b789d21a38c60c1fc2742654560da710d1735159725c26c57d1308990926427a848eab784d90d10910d1fc2264e87905992e848ae4c8b790d1d5971c6ab8204a287913aa885ccc3879534a7a42a3818ad3a961024349b13a5393e28a1852ea4d5511515149d090ada57c1c6ab92128aa894a2120b7a12a18a2a3ea48a2a6a0aa16d46c849512445445d4e31e52109d121212275430852849f12109d09b26a53a623b823ecc93a24413a4c9495442ea5f479112908b395116728626ca723e0504a4951215756ac2cebe96b2e652ca314928a545951fd09204ad0e92361326549d0a52ea5145154926a9c87a838ca32beba8b785d4e35b4af8f22725151b484b109d15f2da8d90d26a1411435848114323e4e84093946c4750d5d4434b0844aea5644347913946d210a12fa2ce9c8b3a864d5452d487)
(br 106
(k 8 12 0x13907905647954450a42514a526c14a1320f29094547549151242ac80f2a794a9c83b8544972ce31818ca2b2a14b1dc584a892ec19221754e4544594baa724a861c6b06b15ca3a924ca125180eeacabe0a48f24391315f2948327211d21c2955911d4d4a304e864d990aba3a3caea28e90ab20a5485492724d96a2a260c23ea791314f226518908a892147460d0925d8706290d26d370c194609709728d1f1c652ace06759c59ca304ea6e4d8de14529416a54457d2161c57c2755159c8309c96a484ab8319091ac9b21cbf0f527206294312c994242a28e81b499425ad0a2951524849390c5264a504caa25149c862cb1b0651d094fc51484a2602486d4247a93221223a424992becb8474849321eaaf8eeab884884b064b8e6099212429361094dd1327cb3)
(br 95
(k 9 15 0x60d6f3ac3069f85bcb3146a8a2614a28d6713613f07f44c1ccb787f294b30bd87f12ccd9461492a256498ade4daae06b3ac1328488494a145306b7a265981adab10d28ab782cd1360c9b4dc23eab95f0549451345153f1ac1675447f0aba26548868a8a62398588a91ace30a0a1247489859575272758434a54845a82725288f90d2d459cd393d514a95b414f484505452a5511874d413f2d63582422d51d2c64256b5bc4e4e361c2a44089d2d62a22a4e359d5f20c2224e8988a70d64085cd5716f16f60d870b51d414a548b55f50d26c870b18a59732c6b695f1632bea885146b60c274424bd8be94f4e50d6ac2da5444da6212128a4385a9368e8264438921249910e28c3984c936be84c8875450909d21213a25d4508729e9089b16a5294ed385457524251498853453d394342a23f93a18a16347cb7952545450a78f25149f95113a51853d392a2514e32941528688115128a43825d452fa1452a4a890ed383154527a5459509fb56af84e8a893228a528bea9e51a122124e4baada54454b4e53454454b062424e44c54510928ac1afa35627471abe75ace18a0b521c4245ab06212538a8898949484262152a09492a27589b4256f2040a4aeaa89d64c44e51f2264249d1390a694a908484a911a8482ca5048d42415ca528c242132be90e0a32424694e4da1a04393a2a5510a54e416d21ca9484e361c0994242a289909314514338a290a14e4c8a29212350d26c514514c50545452925285bd8b30a5d55f01fd7b18aa2932848bd8b38d596f29575484eb4dc63)
(k 9 15 0x2a4242528a94dc16a9c96f075484849510c1a9e0ba8f252a129b8ee12114551ca51212c49704c8ee09742426c7903ca722b24e5092944e45849c9754244d9328682ce8495125c26c3bae60975f54b514a30910911524c85d4a51e425c69c9cae6132294a2a9616ac3ac609914ac3814a3b8f25157d53c14524439b16296a7946149424ac85a84c88d4257d052a72484265091d42724688115203d244a2932a89365382c24e4c1a12139424399320ee52a1a33618cc181524ca12bea8a0544811dd8707f2deab88688151c44c8495113928a2728494a9b93611a4244d8424428fa0bea12a28812a27589b2643ad3f1572ce514514a68214995453744c13284812c571512424095252966378424ac9455d4b185449b2c6b78c49592a2584baab258cb296f28a58458551265a711b28a272544a796329ccb8a8a8ec18285455342124e4a70b094529d6322610914e5d54529a4348d80f24ba1a147425611d451ca126d7304e5092ea8685d4550a493260c39a12a28d58a6949163514a7b0665c1024c8a8a9aab8a894523621a84a8e4d84e4ac949514ba95109928e59d092cc2942629c9452a24d85242c8a926452a1253afa2425145d4544b08a8ac6ca84c8ee2350904d4990f4514565094341515149c9092657504ca122a25494a4d85296308692226c1224c94a848a688497556424484899152a8a2659a6e3d8435211212fa5449fa8a139048a72c3a1a988a494505bd5f132409455451d0ba95155c0b33a44c8a95453744c30628c53b0e57c57c55d610a5ab2908132c3aca9885b4bab0e57c264b595f306bea728682922a4a3932bea8a09b0e6ba82a24caea0c6b7961515374249f))))))
(br 131
(br 101
(k 8 12 0x514a684249c97613a3fabe4d41021fc3064392e5d8c354413a13a204bb132a883544e976848f16745d41d45d5095453d26a788a89aa2922a22a25d4c4abe544814253d26ab786bd512fa614ba96f544870acaf65449929aa294204e932a2939084a8a0bd4257d30eb685643f90e16a10e4e8c34e55f1470ae2ec4242ed4104b976af90e0a51d6418970164a515a5d90e30cbf0a089910957cad0eb0a2b665ac872fc7f5456704ca8a2725143048d5b45242925650923aa59630564f15d4b6a725355f26a8f85446098926426a2e6c2a8a304514f156414b2e6c2a8a848789614e4c5)
(br 117
(k 9 14 0x21216a4e45d4be951425611513c46ad3716f3061632ca5ec57dbf1fc13ac48c48feb78c617b18c09d1fcc3abedf8afb5615f4fcb189760c6b62c2decd8a88a893f424322a8a8a2724fd831ac1415445ed9b0bda8a545bf1fc6546555916d5156f1512c64fc9c8a694613a4bb0631ace15228a5349b16f28c2049a94d08d2a2584565bf2dea285b5bf3069c8c6628a4963051a922daa0a961632b2baa7253427c386b690e0a362cb78322caaf65b5631410264a9424ba89d66d6718d4547c4dc2f4b392e14d62cd5abe7896302050958c5d5394dca28a893918a2725e9450a8ab2a692e498d78848f157c58c46a6e0274a509d2355157c3c4a289d54509272b383c42353713a5150958c971450629654249c8aca8a4689b8549390b2c58a892e534a0b064e56714529a6294a5f8c607889d29aa893957c2c2274a6abe15f286b09654fd8727c544a689e94d2ea4e55f1452be5357d0ac939254af965544b19452725f8c4ace2c85455f2ee26eb18a29632b24e58b05445a93970cafb6660d671ac26ea89410b695f2caa0a122ee102b7a922be4dd391f45bc5a859cb1906d785d53f2fa5bd5f50c872ec0a1292af90e13d5642ea5955f504a6ac626a26a4394d51417557c629e251418aaf97b4dd390488bb13aaf85095f26eb786089d09d57c9f010961d832deb39465f8314f118704e942b183c44e942af9260f118c4389d0508c621d630874dc3c49b89d57cbb0a526e274564a151c97544c3)
(k 9 14 0x1632443c94d2ec29a9c96f28c60819d510c113a23462ade2de30573054491146b785349d182b1b0e3782caa88c526a5349113d5eca2a6e29a1e22da47c9d57c33eafa6e0c65342be56479274474b698207508e91a31982368424b0abe13a5b4a68ce2dac392228d5109114613a5454d5149f0a8ace5dc5b42555116ab79631450534ca89d67c5d44eadea2a6ab989c96f16f4d458c1423a4915bd514dc0f54e4a8982274b799f1630ad13a285512724888f89b13d58ca48b3a725aabe4389e826c5b4b2abe84a8253429a5d85648e8c6508a70a10c195f2757b1b42127894603a46329a21cbb3549b922a882d4b097b27418aba9e22a20b54f4baabe5ed374e4204b18b997b2c62ed3713a09d5cc59d6d167544870bd9735642b29aa3ea6a8a4b80b52756d4e42da4eaa22c61596345297b5441462a55129a62a26021c9517a788a88bd58ca8b162b262a6eba9650a31512beba851adaa088f82d55f59435432a4ea3eb6a9209b96f57cb096a28c32aa896f09b2de30d5f5ec2a42ed7b16a7482d5611461a530a5ecbaabe0c328d513c5674f5091750a3544a48564a498226a5a9aa05a8a918abea9610216552ca32ce1522658d54561474152348a316f2c64d864d732de2ce47d6d04cacea890e152274544a515126c23ee0862c54ac6282b3aa22a29a90ed385189b09b27c54440935136498549590b395230a34559292bd8b096b4d40a958cb7a6e18b1d2b196b1865bd7d5446316b185102344549672de5ad5121d950549463142b22a4c544c28c4e98626d4d514bf)))
(br 95
(br 97
(k 9 13 0xf2204c5294d53c45243143c9513c40f226a6aa3e08914a33a1a9c8bd83cada102a884485457d5645d4b697d17b2dab9a92ca89c97a09b18aba83157b2da3c9515352101e23cacea88bd95151420429c4bb1e18a18a338971c5830b296d544bd424a302b290aa2ba80f251a4223e9cada06a9452356d1452ea2ea88aa24396759d7d292a289c85257d5156d04c4a728c2fab6a8a4d88483ca22a8828d39137514a49514d5830565750a49aa2b5455ec2eaa4ada2ea28c6aa9217d1e5594842945b4794443545689510284aa20a315aa29514d5951452720518ea5b4c4a424349b2a2226545355344240fe47c9717526a4399623e292849213555f2742964e5751392922424e4770c4b5643b0e32a565370af96d1c45b4af8f21d21e4757542bea594914921c524ac96d0ea514b785bca28fe4d44d90eab8515350c6ab25bcb2abe9bb7e1952745185dc812b43a425c1e4388eabd96d26c0f26584d89d079272568fe08faee9c93d1092b28e8e2af81e4a31d262afa0a315abe8a7814a3faee9cabe1d228cc559cb5)
(br 67
(br 154
(k 6 9 0x5d8ac9454c4608ac9450b1aee61c32a3aaae75a3e0c5a7aac85a8ee2a54b03c8ea6a5575d40f12dec39d63365ac5ad8755d511955151d0b51d6262166548c15440a92cd3751513)
(br 168
(k 8 14 0x2ea2649d1827581d22a4a55141021e4ad18275a420d513a214630ba9324b812a2b4bb20433660c852d615c10a39965204a92cc264635bd07890ad587111a6a8a9145264970a909513a4c941075aea634a282a54512a11d95204ad16f1750e392a6cd374f4b2b12b384dca50b09451cca9159274e9424132cc82146092eac82a4609654dd891091575bc12eb18be9752caab82a460b36b7a6e10225d452cd130bb1521e23549704c8429652a5872ae12660c970a91822cb1619b12e1023555f55cb30a29752b42b4c4b222a41653ac9095a2de32a789651c6c4b0e2421753c4719d6aface8e85b4b7aae4842649504c90959cb587889d0e35b4b7b0e1875aca7afaca8718c159409769d7d51531)
(k 9 14 0x121030eb3963535212ca4f4eb14127a89853d612924f51d02cea7a3ab082eaa7a1a595390eb09b96f2cd574f41e24dd7527aa0a1209d5bc2cd37059a6e2122a44c8c104cab253cab96a8689d5f41832d4b78b7b1a2c6584b7a42bba824e4a48a48b6b29612924f4b514b3ac1a2b08a4ade90b0e0812cc564b294d435370ba99527ad99e24e4991125a8c113a534932de16f2959b55c5f0b19573c49c82946890a908ea4d8428ad0a4a121495cd216545142ce539022243896a16656a129e83c89d4441961743896a10d28a428c118409d2de42a42425951454f42623ad394449b05f4292d394d205451c6568524e329a43429a40a8a42884848484a9253ca690aca8157214b35d41572145a966b085996751471a7a5488e931027486aae528eb4e421ab28d54242a49c9490ad1aa8481c656952dc98351430a514772c20c390aa4b2a9091ab686ad0d0b6a725a8468c3963654534bab569085849c82159518b2c259dab5346ac3c54d5d521139444eb01616a4a92cd3d1755051313f2ca0e32cd491592c22c2548584d521a38cc15d413f2ced5ab218b5653d3c461cac86ad5952ca4a428e89b8ba9412ca8689e83556d30a4f4a4b0e2925949eaaedf8908b086aaca5d5390b290a35427454a3ea4861d852caa093d6a4484a493d13927a2aea4ae613924255c9e9265ad895f45045853d31a0a79592da4f4b51833ada51aa5953914f485674255f)))
(br 73
(k 9 14 0x6294d21a3a44c82ed574c416a28c2fa868971e41a25251f0afada8693a9c84e8a354409757d4d0b3abe2be6454d3545642146aabe869374841d24b818d3928c4c89b95718c4289b1e4996d41d22646325c56af60a3534a4ada545450bd97d434a28f12a21511e45445454d28c5682a24ea9a74a429894a079544788b50564973c45aabe08928c5244496a0b6a7e25d770585352d58760c13f2d6ab8bba42608ac8890f2484b557c73057cc1176ab9368e8157304a2a1a44858ca28428c113aa897725c2c63058d28a9b82a2baa6e17a182a6afa1822745a8608b5624a886092eafaaeac85a8f109d14626d5117d0a8afaab8a88c54dd45265130ac8628ad51567079097205510a726e2a2409670774c428a4fcc505aada2f84e8c28815141e440946a88c6c185285a93607f0e25189d0a313a5289b5449909916d2d4544629465e8595770a4b1a4fcab9216a44fc90ace5442c2524a893a2d41c49087307f16a48567121544977dc13a2d4b39512042d44e93216a748ab93727a274585213058905d8fe2745a8a4951484ad57d09)
(br 49
(br 155
(k 7 9 0x484534ac9654342144d82149b1d290a8a15915218960ca2a1a4da262b257c57c5f06291aa295130627a6155f295630435751615158353c544af99d145314564a09451592be5145f139282bea1a4da1215142428a425132647f1632be2ea908d6c581452145444695a3f8c48bb056975545ab25d0959c28a0a95150926426cc1314eb)
(br 179
(k 9 14 0x9d23e1522f65449f9322b84c8909512742224e8a913f264571fc27e534991dc5f4a89411761512c68eb5617d514a0a3e4b84e599145282ba9513560795144ea3e0812a44e84e92e0a91452749910a3f8514235215bca315c1514748f9323bb3627211d5449c826458c4e91a314b6a3ea292e13927e5448e9323bb0627e544a2828d512422723c43c44ea9a545311525d49f8c52a2a685cd7b2a2ca9835158b05490630e32a5d98325c1965d86593a2d4a758c23a2a55116d1aa44471861cb188d5f428d6d435390418970670fe25cbb57c47c53b0e908a88c19515054553c4e41e2a8a3a2a24e51114d29e4e4a2a427594a0a913f19c4b8a720c1524186548d2ed6309d04b8812a483090945234bb53c51461d512be121654af88d27a12c830bd983514a89461061325386295117660c9758c2f41456ac4697612e19ca360c2a2c2abea794a2824f44fc90abe0a323428cbd5b42eccd8a2b06a88be0852ecd58a88a8aea4f4f113a17d2654509913a13ad58a294147c2d45489d09925c1524284e9323f8a315d9b0c52a213d3c44e84c8a5514971451453c44e88e8c5234274991dd833ad09)
(k 9 15 0x5454b09d2c67585282c64dabe8e85f4b9ac60a894ab189b57d0915f3acbb0c4ac609e94158d752723a826c89ae6584c4939314bdac657c52ca49892beedafa0b189d1fd090bf98a4c4c5a3a44d516ac2968eb060eb0af8ea545ab1fc2345f4b696ac18c9851563084911315835f42be628e9544bb53c14543428cb19450a35451d26c21a4d86089d0e62484349884c98ab194f0e621a2749b5f413a4daa28485685689918a13aa8a8a13a908b5294a769c26c2be5458b15126d092623ac2947591d15127e57d092ec2ea18a6a8a795f5f431474963585090359aa2a24c4f147489b0618b19553c5194a1cc0a6b1690abe316b18f13ad1f0b50b50b69632ca86936988608f11460a952c9f9492d428d2147426c46858cb0afabd85e89d11ab684c98a17b1467889d5450929c28c908519210518e6988a893915f4854f2941cc396af8518b52f6c1a9e84828d3144c1c6b6862ac21322da8f813a4f899545315bceb1dd87)))
(br 79
(k 9 13 0xd6d58a7909226c18418cd94d3063985d8b528a5349b18353ca711f1c6146434a8b0614629a908b51369888f92115123e484973ac584a885ad215243ac991210c1b4a4849757d1d089029d3f5841d6c1ade4c96b0bea3e5bc5d8cb0eb1764849757d0961c306a789c8564a54857527e1412a50905146726c2a42fa12145292bd8a5a6a26ceb2640f23054b14b3c43ad390eb14a26d211d426c8f84d8a548489a9a0908e68e8bb2260e62ed0911d22613a7590917b2121e2758d597b30e5bd216a447cb78bb5f467090a3a44c75890a1230e5ec1d684a724fda91212722ed7d25d5f5dc3ac13aaf94a22671823ec59a357c25b9626c26c529512928891d2420ee4f54d2ec57c2a51338c322524eb04c95f425c308d18a2a4a547db3060a620c52da545312942941cc52a3e4fceb04d8a32650966c0e627a5456f44c2645f56f2be8482144497a1c6544548bb57ca55ad570afa72484a894505d89b544564564cc9512654544c18a544990a91824d8bb42537)
(k 9 18 0x5eca347c718ce059af64c8ba9ab0518cebd963295670a6afa2fa4d83fb7e0a694657ca50a53ad1f55c1363fa6e2263ac0ea38c675dc2e63f91f55c1c63fa6e084975504b982f5412e63f83f85da263567596f1a94255f5dc2264255f55c5bc2cc53aae09944c265091fd370cdcb051452ace4189b0bb0b32942bea78afaf60a5176a6ac629aa2aee4dc26c5d8730c5294a719c5cc3c4b0abe5f471a422faa28bf88d29d772a21452a44e8bd857d4f2a29084ca8a52ace2a24845443ac71932a2a6e3f89b94d075a1247551053aa223a2944d95f52429475a9a90b0e0bb6a4719450e30e3176535871dc2b2514a5176b38304548e653a7e13613d534bb0af91a1361cc1d24d9769e84d896e982cc7f17629dbf0a70548b5294b31453ad1f55db305489d20c598a301325488516a418b314529a51b1636e4fd772941a569cafa3a13627a5e95f4242cdbf0629313ac474a2931212bb81324d8a31e4474a29a223ade1668faae071aee2de8994a2de23eab9d63b8304424a2a1a4d8e30759091363f826452a122a2514afa26b79669b813a5293f2a29884ca3a13d4fc4ca1253b3614a0a55ec38ceb28a28a34a8e90928c4e49b5dc2bebb85ccafaee9f82a45a8a32942645d8a79468481664c56f544544a6a7e75b0e3b850577084ace5dd6f0a8a3a1762950961c1cd3f29c15153ca50a89455bd130a495161c1cc4349b5bd094dd83))))))
(br 83
(br 113
(k 7 10 0x1d45a8de16a319963045b4a88a8aca2922925da8a1829a90e28a2342eca2aa2132a293f2a25d559292a194a0b51512725497a14b28c2a5513040ba8519421463eaa25497a0875644dc3196d2fa54982909ea08728c4d45296a187524bb0439461510f261c872ecd10524873d4a1867c4386352d353051d)
(br 101
(br 165
(k 8 13 0xb694684a1a1755b46295146c61407510a5dca34257526a788624a491128ab688d94559428c3147314a9890d0a32349a90e2624f851862a9e47451a1a90963314a8a124fc2945b4b998a4d53118d8716d28aa3826c9a85b539292514c57557760c46c908869212a2ac89a88691b1d428a4d88698abe9514e54d0acaca4d46849f8685094356d05145a8feb685b4ac96a2da5354550c2fe84ada9894929a0e63c5593142ea5151d4d4a10b513103f8f64fd59292788315852ea1612626857f087175435c15b5091d4182c485d5451e210e90a9209d5d421ca6a4216a314f114d5155917f14603a8810f251ada4c43e9360ea1e4598a517a264b198a84afa11d264ac85f4b0a42a484e86149f97518c4c4c328d09545a7)
(k 9 13 0x2ae5bd512ce50c67cb79670609860fe235b355d7d03fa124fc4fd675041095449a97a2344c81cc4d8f23154f0c559c4d94760c0c5264791eca49e23045250927208128cbd09b18aa6986be83d93514d26c46a824b82925a89912e52851428ab3a72be83789f16b55d3521c4d9e2545311ea16a2a26082c2ab93f135544a293209f9824382d887265593c51d2de55c518a4b2a438bd0730a33c5672ae5bc875444fc2ea43a8aa181cd7d31427ab795726d0966c18a167274f516d29a98850c62b2a286438aca9aa2a422ea16650c629674844fc524b390e2654515728a10e26460ab24fcf147413d2d4142a2946274871612f44c49b1752de2ceb09652b25d4d38408bba92ca90e2654550c2f430631a8a09730cf13150904399b0c627246ada3064d8c546d7315116124211d54499664484534f114d2ea4d4474f10439e2a8932c480f55b4baa420c35456f274062b2a90951475611313c54911b17526a18a5956310d13a2ea3154d5b4c305a93611b5340c359cb6a9a8698a544b2a623d53908702044cac23c44eaa2318584a8a862da5953121a4d826c585831bc2449089909958c6314930cc542587))
(k 9 17 0x8729a50c568d989c96f292c193608527c2145694a28a55c55d5126c2d42b25a9511e4488a295110213650ca88f24289c95a43a620a89363183c82a9525445d4a28c3aa2428544a29525690e8e8b18790b6951624a297529a2f6544514ba95160ca6a724e82a2b19772ce55c971631090f262a6e5d85d49d05b4bab064e8c54e5111450fb2226543ec9b0fb5449a93a12113a0f22753152409d5b4a88b69515349a8f21215b49a8d212a5b4b294526a48a7211a17359cc38bd8a2aa29b8d628a52531424bb2b40b3ac2a285b54548448589224087274789420908c64e94d2a24884e8b984ea96909121732969083152126a7884384e8d12a2a6a8a3cab2052d7547d451e212a0c5b124e9ea314a2826c1e4c55cc584b68f561d754854910d23628a4d47909a9625e89d0b12a21872ae52c515492eab695121c1215b4c51592ea314a896d1e4448ead384d49d13128aa5b1e28a5d52113a5dc670a5ada5845cd7767c5147895117715159d1b25c0f22756d2ca17d292629654c47a9772a2c3b060c52a24d4911672244d4bb1513441d4b68a298a4d418a3456d46ca88f2a6a722ca55c28ab998730652c3a8bd5ec2923c83191210e1d481060d4b1315ccc38c64e8a1052d75204bd5b452c33aac93a2442f44e9020b6a9630e3c56718ca154412a234490ba94518c6d0296c18c69c846c8694512521244236908f262a1251809d485751d44e4889495942429b9ea0a8a36424a490d59413aa89313d49b0ac9e247c4e4a6a1a4dd35304c3)))
(k 9 14 0x68887514182a4810ebaa8a4245e85057546c7f17d0564b33048d084a82534354a6a4221a16a8da7238abe16a0a316a6a857ca6ada2eaac9634353909d2c61622d44e83c89d28487175535454d42722c65643a9d25a829a5f5451e41e549086922031a9a6a8f20d2a9a5156716d52d1b4e40c6a39451672cac18bd424a3314c30bd0f20b54e4a094d0a796d4e4424b6a8230816a295395644e4a6986bf81a24395a2f45a85a9863fabe0b32645296d09096613a52abe4682f5750a69aa4345b4a696529261b0e514524ac94d0a495929a61942a58a68791862955f0989496b4cb8a507129a264a30a31e57d3141aa5a89d0ca8a355cf103c9aa3ad3928a9a9960c50794d4504909352d45244845953957ca689c9594d4c105b4afab2848c10baab29083885b58716d424a31829ca1a2422daa08af8a352c212af8a315f5042d4518c152c8714b26aabade29a2424e55712e61d7d62c5f452ca311aa482b46090e25d5f19509715721d392de9a93a109332c580f2be90ea4975065cab93ad48a14d462a8a6185ecc3a421592da3fa8a1220fe4e831587296518ac93909d1d64c91aab85bc9d182145275951ab0525434858713555c4b0f113a2ca6091a13961c3f8ab8386b5aaec3a6a28a52d4328c8704244b57cb28c18515652daa7853cb68eb4e490abecb82ca4395f234514525096555704e9662943c4bd15c9732c9f))))))))
(vacT 110)))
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
(brp 97
(brp 166
(up
(br 180
(br 112
(k 9 13 0xc08c0b121be31c6b14e0f68d8a331ca38a73640c76ac94a82669511ba0cb14e302644ad43462c62d3718b14e61d2933426c14e2bd0d236469fa0c715a4a4cd1fa0cb15a5482bca73f50d15429cab8b718e29d8b2523122c6c7a1a54861d3718b4a4cd25565055a920a71ec1164f8da8698a14718e314458af6acb188e8fd5442c6bb86acaf2a2a39370810668f24a8d121a28c1608f95ed591b18a11b6ccbda6e54429ed587eaa221a3f462a36a393e0569a25489505390225443c793140a396e59c638f24a88689531456a3a10d29c598d13f5bd51413e45829c35857a0e22ca105b9b237c9b05d88b15e5b8a39be4f9021be15118aa393e3225fcc787489b1bec3a6e021ca1166c893e8d8b1821c598a73f587051caf37c5383a46595e37c53b0ec482e6d5a8e5dc2bc458cb1bec385094f46c9f4348d028a5093ed897918b36a5e427d9d2da408b68bc8a1194a93342dc868c70a726e4346045b98ec386f90714e2dd6303445391331d8b03f98314ec5a6e1a25e5455441366f837d910df62d890a327d1b25515)
(br 111
(br 143
(k 8 11 0x5447f0cd2a24d8ef12909b434fd0c08b743459c4349491b51cc597326c77814d8b2e63f98e52b4a2e621a4a5630c730e30e34a94aaec5aca0b758c08b6f48db0631eb9a8e1bd18b58d6d0a554415ede9511b758cfd59d451732c60c8b0e4d88691ab684358718718758c9b0a290d316458c395e509fa2c655d511632ae5ba2a16715151d45060c9751cc3a361fa29e5b47718b3565ccc3822dc31dd670af0acb564ba8e0fd5ccb74345b4b38434970fd2dd8b4a4c5)
(k 9 14 0x3151d2fa4358728a12928ad98948d528a2357b59c3f4868b19733543555715128a3f4aface438152c38f21521aa4d9820d53f55131c514a89874dc495612523547eb2231421aa786a8fd0c54a51d61c4d83f454a3a53cb98608a92a21aa374fd59c8708e9252b461c8e82a50d23aba91526c0ea3548a981284fd31dab1362a47797552c316baac61de152e08ba8cd1de44abe0c896d434645c111d6bd5f6dc18211662c8db8eaf96e23a10d5b48910d10d2c2b68c75cc584628c71528696135e3146b10d11b252c89612256361c142a286398b58c8e96d4941fa254bf15aa295212510c544afac22da908434a524ac483987e8c10da2a4871ac8d06c9211cc6a91b1453863b98a12521a31d6d28a5bace08db666282a51b5ec2955115f062ace608c522a334baabee1844b6e22a28ad0af618a22a2a51b2ea5ecb9b3e89a6ec18c58a7a6e51459d0d16716eb184dd7b13762d510c5ace2f653d3746c28ac798b137167435730c598e316db863aae252b3ac618b31c59d4526ea88638a28a518ab393746dbf0ba92557cb983f55124a26c52b162c657cb704354f1a56bcc598edb8bd9790d28a546d8f0639292945848d92a38629494a4ac88af8cd3864a47e8c514a1b1282ba8c514a5fb16b3b563f816d53c9717921aa587793709b1fa1363bc8918aa7b0e175354a290d0d6b3b660d4a1aa78624434639faa7b0e31e25cbeaced5831c26cab296e39672f261d0d5b46445d56d30e2da584c50ef1df1debaaf259d1d0a8b2267cb68c890d1c336eb3b6231e6dcd9af2a2b0619d2da5e4354bc9820ab17c4ba36ef80d5674bca3a3c8c13bc15eb691b23a5145e49707f15255ace19f2f2a2a6e30221a5f58718e2f231446c869425f4374869451aa3f462ace4b88a99119a9ba9ebd85b57535661c908bd97518337eb6857975514c3a1a1bd2eaa283044ab5a182529874351d5cd47))
(br 116
(k 8 13 0xb282cea798a2a2668508810af15e62c63b5658d4f5c4fd5145e41e26a893235612ee5b84998e18e4f99a167514529faa08c144c69460452aca136788b728a2ce6d4234c081dd8728e52aca11615e25c45942a29fa868294628b75dc1e26286a44347894ada85295e31c933066a8c587ea1ab2ac6335870f13160aa12e528bb3543165eda11770c559dab6942ee61d8b18b30e86acaa7a4215f2bc21ac0857dad3358717b18e12e156435a904ba1a5f58158c4342fc4f9d610d25cbb18e18a18e7e95ea7b9a18e2b46289b8d52944a8356e099a408579874357945418ec58af1820af1821fd770c115e126758578cd1fd372ae22a4846086092626c3f92e528484af0ef3046382549304aa6e2ac7f33434a6aca88c75c5451e45dc304a8a6e2be0fa6295e19a18aa284a8893546090d2dc1e2b1866895544c72ed25)
(br 117
(k 9 15 0x5e41e440853dab2a251da5484c519a0c51e40f2628cd2a412e43d672ee4a8c5ace58cbbaf6544669a56ac314568cd60c79176408d149425c0c5b665ed4b2bc5ec7e8b098ab19755dc0a115a408a52bc3f46e847cc512a2887325c2ee1fc2946b49431462d511fa8f97e0dd2bc62a1eb385ecc18c1862a9e5ecbf92ee1809f6ad7f0b75ec7f3ec2da6ccbd95ea5a8ea2822a5b92525452853cb39835d4a89fa14f306a398b0a7aea2cea892ee183f412a8eb16b28568b74543169085b4bdb168e8c59472f68abb618b474295151bd871512f22f2ba8a09792b460862cbd8d61632b47f4954b0294fd19a90830eb2b168e8568b314f2f2be8bd8af0cd14a2b44aaa2c5a2aaf98e0d998aa28342bd8528bb2a4af0ef3045fc6757b033abdb1e59dd314b6fd8b545250a515a0bc99abdaea2f62f62ec52dbf352c5aa20a5302568c096ec3a2a9b831e9b98a1753f417eb390728e25c29e62ca5302c398a9081f452aea152a2a3a0bba421ab314a918e528bd9512c65d864545345253c4152b68bb860a6ebd8a39ad0b6a0e0ea1cc28c93102de97501e42a97525d071f4a9060d7728ebf99d30e62c0a91bc5892e28c46a0e788b698b484c50658bf2a428e2fcc389716330e8395230e9098a0c3a0e5d4a9242304954745d41dcc108390e31c4949f28427c21e57c9b9261fca396e5981fcb72fccd0c890714219119461d6d2fc2dac397916d2f28398a548bf9916b418a12ec599161d213f529)
(br 120
(k 8 15 0x484a28544bb14a3052508695207d3f48e94a08d3f4668a52a2a292503d89728a14e468a295286852a4a41cc53642ce5e47528a1632b2bd8ac8971160f622c5789753d21167136a298a2b20af18e18eb188b694a504b95e14a6046f4baab25398a0c8952234fd04bac60a718edf8970d09026b4dface57af6a2a1a06b29414e468ad0a515ac8a8a929a21161462944d97e2bc2bc8720e14a26cc711d08759c2b44d98e41dab08915a26c3223e85298a0908ee5289b1ad6305791a3f44d8c544c0af4957708b2ea54537022cbf314bd8a315a294bf12e31d5115eb3a8a0bcb5ac39212ce8eb060518ee4b94f07d2b25dc5648d0772949f097137334ac824a2a897224c726c2bcd12ec09f5ecaf8a54dcaf1de41cad025c9f57c2b4529de3f4bf052ac65641de92a8a6889b08389714ab195913712ea298a498579511fa14f28a5798a1792b44748b18e304ef51cd5)
(k 9 13 0x31c5b45c4af3548d80c729462ada06394ada8c558d870d518a0c598e528c50a5354a353d210af18b2ce18ec3ac6146a78579b10af16721ca534a594ba94e1872945d4a131d630c789f28d4f6a42825286a457b6ac386d4c39a529430e538af31563061c7d1ac4f9820d898712e539020539776c5830d4b0ea3942baada86817758cbaa1a11a688d621a51c9f51430414528c6690e3050f15128a0792eea284a88d9613152128c5d4a8987242668434951fa6094e28a3342425156726e3f829d213140a55b50d0a1514fd2bc0fea390f30e0baa1aac852ada17f1a151cb39751fd4529c2eabb87f30e19a314a72ae5f9b27d820e5498a05597358ca8a8a7e8c18a3aa25d410724c40887284fd057ca124c18b284932952106b0c894f28461d8b484c13540ba97629d7761c2ecc1855ca72e22e25d98216160d6319d1fc538bb2e2c597b31ea8a4a14e1fc28ad886ab0e494a1095157544c39f62e625262c4a8c75d433abd98b5442ca9496161d7947430e508fb1290a798b61cd51f42ed25484163255a518b18731694aca5151f334ef))))))
(br 125
(br 83
(k 9 13 0x1512ca5d4b6844a8a0ee21c3f9762f65b4a897528ac088d9453f42a24483987f0f64e8529252ea7883d9511a35d5453bc12aa284aaa217b0ee1cc3d92a5184e9512ce90a8a13a518a583f8c18f6a2a366286085d5452ec2ee61cc52f617b46c4e9463058143418a4d45293a2da60859caba8a5b5514940274c398aa5a1ab6859cab93a5442ce60cbd9770d1b22abae28d85d4bcace86a8a7e9b2086b026c8fd0c593aab862d4b28e5dcb383f4668ad59c435772bc16e4f8ab8fd0f24a4bc8d92041a1605572549d5143142aec58aba8a8f8b09454755138446c46c12a4d99aba8c59871b22364747908eace55cbb5445dc1e45449516113a629460f2294ba8af13a56a4215a274364990a88af19a5685dcb395e364990e12a226a5b5751572ea59ca89b26a4a31e40feb38bda6e5dc2a2c597b55cbb5142364344e92a6087085f5210baa4213a304baa9686ada0b3b5655c274ba85dd732bdcf05ed57644c596746d71167545453f4dd)
(br 91
(k 8 12 0x3341790ed46cbe937254cd55c10d5b4d523a21e46ccd5d40c593a8eaae4348d9fa24a1d626ab083151d24ac593a24a5648e9aa0bb5ecab95921e605371310ad07f254629c23551b54404aa36669da17b09d605292c261c176b0ace758b09813a5210b395e2ec2a22a91b1512ee46ca3074ace579fa1c218a748628bf1da344254e128c25459c9b98a3b4bb1e426c4a9750abb165d55104a9c28d8af33417c3f88913e05f13c4487b3bc5e4a11362b46290d2042b49f1672ae4a9c22f60c51641647f59c5ecd1aae51ceb27545)
(k 9 19 0xad01ccc891f2b49d1fc3c41fa6c8d12748d85448d85dc731a246dd35ec146688cd1fac592609d2a2518518d624c07eb166c93a3168d8fe8f97e187061ca370c375441b251a962ee0fe1ba8a15730415a604aba8a61c5f5512742b430663d512751d3bd4715e3062eabb97b30e3021e2335752963166055102f2604b898a33474af64d45ed5124c17b1e4dd1e23a5830e92ed452bc514514acaa277a6e0c11212a2518bb61c3743c4434559ba2c274af62c2a88ba821ac8b7e6757b0d997d5ec694dc97d34ab89ad36678dcf0a88c51c23f5a56fd8507591a1427e8374fd385916ac2340793ac8d3141e4e160d4511d21a10d1566e8789293ad2161c306a89874dc19a3c5831251ab0d58c50edb347d450fd09491a514314fd3a421a5148d375215dcaf0790ab95aa8861d8528e60d750bdaa22ea544fd2ec156909827787e8cd0868d536466aea11f514908514ad132234eb2bc0813acaf2ea0fd1fc3147e8e92bcbaa8a0d288fb22a291d6ac5143ad1d60d5159c545570f11b20cd475570629462bc36493057a522ad1f4844845851d545872fc7718707e9ba2550f0a29ba1352da3f47916730e55d5143ca31210c5942a89750b3aa246c2ae1fcad236c08568f23f4bf07915f12abaa1e66854490b0e1fc1fa544d515a1fa2641572ce8e9fa6a9e215a2ea514514ba8ba7e9d65f8bb87f0758b0a3aa8810c3995a2652161cef09a8e11fabb9510fd0fd0fe26d752a2b686a8990bbb221fac1aeaa2a1e4e81ab57cfd26aba8db860486b4a2fa9a8fd6ad450eb1ba3854b0344fd6ac0cab28788ea1d692aa21836dc0eb2ee374fd694a8b5638634a1a262d516acb98fe1c3316a89750bb1a2362708508d11ba7eb56d9a8ab385dd4515f545370fd0a89fa0fd4a486a42b285185956d2ee53c789fa3a8a894b4d5872bc87)))
(br 191
(br 168
(k 9 14 0x2f22f26684e98a08161cdd2261673ac7085d4d91e25e4be9ea3750f025d8705848961cc70bc99162cc09faaf825c5babe4dc63a260b0a265655f06a4ceb7ec3ac62f69ba1e9a8be831db72f69b8322bcace878a3a3ea2862c688c595931d5f02b56d2b263a9618b57cbc82f24b8bf69cce9a35c537026a5babec58a58acabe638d48d197930eb895f4dce11aa18b31c18b31d3557c604b2861c992f2b8a6e74a2a0ea8f24a8d10b38b3af26881a23d58959ca3b0e788384c71563544e8d499d312d398e3c4255612a45d418e75af2e0869430e75aca3d4a90c10c7156ea8604eb2746692af485b84b9d61e27e8564a52f213a3547eb522f260d7531cd157c2be5b4ac98e2daa38585e71752da62cc1858cacb12604bab4e584c70639b95b47896151da31611d551cc48c4862ac231631d5f06394a3d46aadaf4b0ea5a3a1ea1a28e868a8a18325c528a70971565d8a28c7345630c72b25141e231c6ab22b1a1e10758c3bd1d0d55641e2838b73645650f0eab56294689c31911763126457b3a46c8ed19a27468b56ac87886b1260f21a278b568e85d8cd13a29468871dab37ec585d8d169d6331d5f0365ab1a260c3c4a769c70c62dbf0e18d15648e862dbf1fc694d5926af868836aeaab258dbf624284538e91632da312674c8ab2df8c58e96ada731d4b1450768e91a2ac8644ce98559c60d61515b74dd25)
(br 162
(k 9 16 0x2f29a83c5355842f2a59735b41fab39471472c2a59730d19b35e5375ec0e1b46a3ae643ca58bd9354dd810c0ada1d63c5612ced28b386947eace2ce2fcd69bf59ca38b39472bd7b26ac89e235218131415e868e95ec9aab213a68c3c5255857303598e69c1e29287e9dab3a1e1a268c929351faa5b5603f4c759ca39356440f167559322b98b0a963664d50f0584b8ae652c498bb69c3f4878b759c52c6c8b98fd0b0971314b76ac7899f51c9b9160c5152234569c214752c9b9d60c218a2b4791fa7485c5a51610c55644dd675ec565351673f4f12bc31c31d4b16e17321e5b9291a25e4e10471363845b8b985676831c4ba962dc879d617918421ec78f213552cb99da3644dceb28c0e11b2b8867cd0a96bcada59cfd275bd0b387e9a278852d793222ecc09da1733d425c5ccb73b45ec7e9e2898b9a3a34626abca1eba8c88a59733228f90f10d1da356b98d3a961a36b50f5841c2a582a5a743c614bd9256443b468b5294837ebe8315ab23e6fd7321ed98b9af63466fd3556563)
(k 9 14 0x1d6262d0b0e1676cce5af22f24c4b8b0630e21aaf81e2628fd5e5676ac4dc75831ce91aa43cc117307593a3545e41ace106b304c757dab01ea3858b29ebcabe5b45b4a798b5c5871792e24dcc582f21ac4a8d116663abe4dceb5d51503f5a561c4344a50712931ccd10d365810ed1b2ba85ec6a9d238515074a1a0c717e5dd0d6242bc63b4a748f51aa3b5293f57318b21a0ed4a46caea0e91c23b5a510d624fd10d1b21c236475ab28a8595bf08e98e41c37e8f8dfa2a4eb160c39fa748609da3650d07e8cd3a47585d87ea3e434ed4a58157c2c24358122a10d0c768494b021c28a94e1d613129c3f470aeed1818a9490d604142315293f4ed6ac4958303f4b306e89b3f46b31c18e434ed0e11ba10d604ed69c624c092961ca76fd0f0c0bce0c0936638bb18129dbf10d03bdb517d3d5bd1a730ac0bce07ab126158713143c29462a1adfb420bf1764b8af8a53449312e0d14949b31c5d4c29a318934a92a0e1252fa4b97329c12e31c9314e87b560a7b220eb21e629351fabeb7a26221e4949ab12d297560cf158c2bc7e8778af60c1ac8a9ab15e3bc3f4518eb1de2bd1f61c1b25f81fa5f90f57c69c7f6ac69d830434fd22a3ad5f47c971a32f261c70c970668772ea3f87897519abd95e3bd470baab29b8187434669c23b477b02054a1a768ef5d4604182acaf65d4365351de7884349b9c28a8c590d18b1e221ac092958cfd29c18368cbc8608cd3b4758ef5d43ac768759821353d4d92c65b4af8f547cc297523a66b023122f64d9350a73bc474869356042f2434c1abe5ec77aea7888686158147c2ea6143b9422cd1d18721a5d4bcada0a510d0eed591f6042cc3f8748e126d2958cfd0bb9755e43042bcbd9871825d5790af30e305895b40a526cf51d24d4274e15651531d4b)))
(br 213
(br 165
(k 9 17 0x73c6247f2f257c135514909d2374af018a6f8e94a486aca11d6455f020486a42b28d518a3c56161c2a23849a94611d37c5f9fa06b09b3544a9be37498a421a715e62dc735e07e95f0fe4e87e99a768578a90fe7897ebb90e11f3d437c7ea3a35e1fa5faee0fe3f4474768e919123a7e83f4ed1d2364930548fd04b274df1da3a4365251fcbf69c971651e21c2b083f438585434384d28314e1675450e11463041c2869215958b03446caf262862aca8daee1fa46c5c4b9862925584c58ce98b1612e6629a2788a887a8b8985514fd2c26e8585510908f12a2518a931458cfd3b42a23656113113119a3c8ce8b09853149893a62d450b093a869c2d394e2e228ab284346aaca565850a290d22a70825d1f0ee1855147894e628a2acab98181315211215cd590b2aa215118a909be3c51d1a51813063226057338545585471830fe62c5cc5c5511515846b2ee13e12627d5f0a91fc1fc5444f15121e3583c49312c9b1612ea5dcb987f060aca2c22c2c18b29792c24d58b5449b0bdaf09d1151842947f0f52fa2be5e4752a23d83d452936454708fd05c5af62cb1aa20f5604be8c197d1ecd79793161c2b0abe3582849f1512c24383f48ab122c6a893619f58ca898b1fc6041ea7e92122ac8961316af8a68f88687e9510bc9fa4d4a89ea6c8a893516505d58cfd3743f49a862d511fa5dc9a83584b8a613c9b28ced0bbb164745144e9150c24c8b09651615cc58486b0e62cbb9467094e1be3c47688e92522a59437cbe8dd1e25293624a4553517306850d26c5391f30a38e6ec7491f645633f42c28e98106756547498b0e564306db9a758d51060db730e5d47a9352424543c936093284fd0df1ea548ba97d1fdc70a922a1427ea3ec8860cc09be374acac25dd5f1dcc7)
(br 175
(br 168
(k 8 12 0xd38c3b0256461cb19591632b2d385647aa2a4d57d15946d910605af0c093a6286fa4a2f66aa3ab08c88366bc9832eac8836663b6a0bb3146aac23c5874756717d0c49d63d2384c0b5e35868d91312f49816bc709363122fc3645f1153acb703adc12c27551f11d22a4bb4e11d2fc5b8c712e09ab025e4b090e6e5db3aa3d4c097d3a64ba3ec3836a6951d1da48492b223d26a5652b2b384e8f126a0891e269cf793e1b25b8bb61c3ac354f50d498934e5e44a93a3551d25c1aa3d51d0d548426c52893454604bd9794d411d26a4f8d61ea3a49312cc741d8b)
(k 9 14 0x579c237c3f4971b21150a93d4d90a117e7e96e0a138453c33452875694334f50df4549b31c1a962d7d2c22c214a3158b3ac3223b8b0b523354f0c89890d2b1675aca8e83c57716e62c3a478a0e30e316f483b9da30e22d0d0df29e788df1dc8394a16e41cc569462c6bc6698b5856510d455814841592fcf10bf3f43f4ac9812dc29ec098e31617ebb8c597329ec08c594f322ac83ac6c98e3548d870a1abca2a0cd23ac388e9592dc2dc3024e99a475074857b0f50949ea4749a942434564c09a708e97ec387a863a3a83af210d16eac91d15912ed3813e638f109f3344b8a93d5075ccbb84858759c34ebc8d521a1674346a8c39c334e2ce868f11dc07530ed4a1a1fa26c75942352b398e90859c972ee0fe2ec5098e8da9eba8564d499d5f42ea3a4ce91f31c7882ea3bb8e25c4846c8fd5dd0d62422ae0883b9a34eceb0212e1d6302d787596ee386c92122a494638f1302242605651a904b9e24547e8c7125485e95f50762c1a51a96dcd3b1262c31669d0d604c753c2fc8788f8d50ba8d54847ea523162fa6a8549214a5c72dc2421a2284fd21e4947088692ad292514a3d4d39523584e8d91e234e1fda50909424357526c2424948697d71cd38ee6389083f4bb3546c87a9e208790e358605ad2425091f274604494f12ea484344fd31d0764563))
(br 185
(k 9 16 0x315312ce604312d3ab231621aba851cdf1a337e14737c748e169d7b5651518b0d08f4afad798e0d91fc2ca869250fe0a91c23f478a1a3b98e13a1e25851d22a1da9294ed38638e11fa5ec1e24557b1c21412bc539facf843821e7093a0c5494f129c0f125d7b18e3647e976d3a0e0bdb62505750584ba9a20d898a4b97624a53af67886fda9252504fd59c1fa4d59f0629fa4542ecf16246c4638fd61421a7e8d934e1da6147a93531d815dd6303f4e959498834a3b852b122dc7e9be3c51d076831ced1e2d2ab24558106f98a47451cd3ab2ba859cb09be3c41e2538b70c49856fcd196751d5906fa1a2ce78a62bd86c58506752530ab382342fc3b98a78a0ebd8748dd1da0ed2a441cc569d890bf14e1916a4669ba1895dce90a118a2fc539da7eac69083b4b083a46eaf62747e8fe5f8bc8668971c2c59312f2bd8b89593147e8f232262d630668a121e708fd274a70ed1751a22744944946a9e24b936132708c598516313a8697923e7e98e26a0fd3624c85498a3c58506690f16e3f42dcc56cc2fa3345b8c768cb09256943aa43c5bb463b5351e41421fc6684c8c543c5b9c23167693a0d13c42e27e9ba18a11207d25cc517d4d47e8ee1fa5f9d20439422dc6698b47c47c5b8c0a1a3b9c257aee0993a43c433a688d91ea644a905798b3a46c8ba9da5baf633a0b712ec59790579d2364788dd675b30c59853b4564b0a4ad298a099179474474c596e3f8c598e43c179322d9b625043668fb7e579c230a06e9cf6c44bae221aa0b16068b6669d412f23b5913f567047c869c23c591060d612525c4c09c23c47eb621b1352565850a92ea15278b227684b8c70c529c8f83647096e4587093a1cf29c8f9bf2bda351d45)
(br 135
(k 8 12 0x6b4c08bd97d3026943d2c197d3024a5af1f41c2514c0b4e1c2bba1a0a7302d385ecd29896f47098141c2bc5b87f12ebb98a35e10e2dc5f5075dc5381af2fa238d6e3850a0e29cc76143f4709af09703c89d3847e8a08c253b4e2dc13a6c85295238431c3852928498a0ec8829cacaf633a614c8a4a614d29521852e278921314708d88be86a8f5645413f5631870deaf22c65dd4130e7eaea3623b4539a503c94e03c9a51aca331ce10a715228c314d5060d41322264a73846e9faa287a9bd2b20fd58c5d8f5354b083f46e92e2ec3227e8bb29d450ac9e25841b36a5831cf2c237585515c30709cf0d56e46ea8a2f264434a6449714ee78bc975322dc9e2306614bcac2d382e2a09a560c504385a561418334ef487eb5a4eb2261cc754567)
(k 9 14 0x16112128ab38515670c758daf1512ce0c52a2a290d182b192e24218a3f5450a8a8a4346684e8468fd2bd2158cbf0624fd5d45d5652c259c0c759d1d5445841a5315a919a2f6314668314c5b52334fd5c54f1611a55ec6a8ba89d31415e31c538a353cfd59d2161c17514a6898e0d10af0fe31d7b05787f4955159c0d5152b3af62cea893551dc3147029cfd1daa283b46aaf237a62c68a4aa8ace0a511a26d25312063ace6bd255456325c12e0a5494a91fab18928ed14a1da544a909d28a2c4529fab397e2c25ec5ecba87f18eb3863b5e28a0ed17b4954559cbb859d2521a20ed7ac64b84c466af65644954509b092af63ac9710d1675ed2521a514c50e918a434fd2bd632a25fafa06f4c5af6b396129c19a11660466ae2a784682fd4f2626286454f191474fd59d21063acea8b0e7886957117b1791427eaea2ee17b5dcbf1711255ec9751419d322de9a931c7a48f9a90c8b66c38bf62c1d23846e95e0a51751e28998ed786383551f1b22f647ca8b7a3f429c8f9dae192e1da1e24357b06ea3ea886e9fa5fa8ab386bcfd1e21451451e2bd85158331e31d516bc3c4a8859ceb1e22e274a8a5fa4a17b0c8ace29cfd2fd0d58d41)))))
(br 224
(br 168
(k 9 17 0x3a4bdace09759c83abe52c17629da720e1be2f66ea8ebe822ac8af607730a17523ab6b0658d4b0cd1ea18359d6d2c6a086059130aafb4e0c894a68d632ae03d4a558c8ab2222ab697960c4557b5f450438671cb3b06179294b3a3abd9636fc6c439ebcb028fabe1661ba3b474b5e3067787a91514a69c1adb747c53a960930feaf86bda752c58c34ed78ef52d831672ae1d2af8d789752d1f12c09b47c53a9659ca362cc707f28e59c57d210ad19a454c70af98a59ced1ea2ca0bdabed38b1b6e55d8b30a59cdd46c2c6a08b383f5675b4614c886bd075f4b3841c36ada645a758d0f0295911c9352c2ac64742f6d38c8b461bf5ec3a4908df2358b5655f3546040c097531d1d57c30a92ac6c88b194b18157c0c758d253a58b064563494c58b8985504644c297531c5d5b959c60415ade8d198b1753ad5f475793c41a35ecafa2a2f60bb284a306f94a314284604c528c1bf2fd652be46a2ac58d18b297b2be59cba8345b106b5945395f2ae59cbab52c59ea1155ec4555f0e955c3b4668dd59d130295792e2928cd56537)
(br 186
(k 8 14 0xd38c7af6282c5af217929e5057b14163da111d14a0bba96519da13768ca08668fd18ab29ba1792c6302335653b41aa315a13c426e3b90f3acbb7ec3d433eaf9672e62be4dcb3a1e1e243c9baaebc8af96326e2be4355f21e4dd7b11d5cd791a72fa4dd4f0b1a36a0854a6e30478abe70c504ab90f63cbe869cabac624255d5f21e4dd9168da10fd1732dcb3857da723629e9bb122e62ce3f5411376244dc8e94f5e58f0d39675cc1ea3b47596e31477a6ec5acae98bd83663bce7b4eb98bd8c51de9b8c58c5b4e4dcbba96b282823bc1bac494173da712121a18ea494167d7308e97922a6390d52d6d06c51d31c624bca363ac71c788438b73350f04dd793126f8eb4545b43acbba9e90abe30a62c57c76469cdba9641d8b14b2beb6b620fd16ec58cd504352af97d34ea7ac6c1859d7b0abb227883228aaf69b82f26aa3a3623b5210b695937d155cc5e41d63c51d191455b152d47)
(br 177
(k 9 15 0x2951d015a63aca6f935434284f512915f21e869353b443c8d8af97347415f62d6518b3d52933434ac898130a302c589285ddbd34ac8981076b4ac2af61b1614c098a07794ada8879733d443cb398a2e223ac2b4ad08624f51356045c4c099a1b55ec9a87a84d9aa59c9a98e2ce2fca59d608d59c9aa1ede86698110733e4d46d10d26a6385f93510757ceb094b0a6445298143da560cf10d287096d6c50d1cd29e1e24349ab62c48368a91aa3d418ed290706394a2dad49aa16629cf560c69c31cbba1a62c62c5fa36b2a8217d296c5829454a82b687ab22165504bf2965cd8b1835b46fd850a51e23b43c4509aac8b4a08b3d45cc354f51c2c297d0708df1aac8985595b14a40c55ccc59854a431669cbba9643d8310d1da14e5dd4b595813f46c4a78cd0c496d68cc88afa9e614a50b995f372c4894ada36253d853142e61de26caf97b0bdb42f2b16be8de8a50bb23ef2b2211d19ad88afa9ec29aa1aa3a431ced0d502cccd316639d63a43346a8c73b55f0c705298b31c629d63a446c868c514e76a961d63550f59437ac48ea82ac4b89b6443150f0f118a62d4b6f466b0692a421773a46f85dce91be8691b1912fa564b98df35515)
(k 9 14 0x5cc9490d1e21475ccbb9656f41be22a70a6e23e67c1c731c9bb7e34e8fb161be09b3343851531c90b06afa3620e5f43a50d25229e564d518319130a624ce8d099d73c644b9b7ab39e21be37457d0d07515f2e652a522ee53c1423b46e8ef61559354c10c709bb062e6a39be3d51504c43559159cf128222a3d41c237d15594b3a6e16e3024553718e59c302768dd0af19a789261be3c4c085f45b9be8a8feafa36bd851c5d9aa4dc22a3f47a8dd5cc2423586e8a547d5f17321e454af86f8ef484d507eb162cac0a520f545453a6e13609b1aca398e3bc539e26080b718e8a9c23755f0e14dc2fc6a8cd3c51b55c60c2b55726e1fa455471e226e2be2a43ad7714e2caa3a420ad31c2b25e50d26e708e94547895e37a18e6fc31c9bb0629c316ab99a948f547c5b50d0248c714a6fa3ac088e8cd2da6143bca502aa1a31d254845e41428e90d5b431c8e8758e94a486aca7e8aca2a6088a82ee639c23c5570f51ba18e3f447cbb99a70aca070b16ab97709303b49b62d1f31d5f46d4b))))
(br 246
(br 59
(br 193
(k 8 13 0x6f8ed4358108e96d604cd063abe7884d581078a1ac38bcaea6c8759351ea2c2668a79415d43a46a88398126a2c2cf8da1d259c8698e125314eb3c56305ccd96944dd9f17b70c9b97367cdf852df10a5adad18b2af69b94b6f5b703154b51c5cd6773caf0505af31c644b6b4e18a2a45baceb1837d6d23a1da86aeaa28b182bc35563644629753c429e6057b16d29eba8c299158d5f0694af73c3b5751750c88af302d297573ccfa8ab98639470a728e6286f8af14e468a39dea5a4229657c57c5b45d5734349bb1232229e9b8a29875cd71075aea11328a385375ec5b54b5e5151890c2a9658c9b9790538df20e3754118eb3b4e3de44cc0861d612daa38c0979262a595f68c1c359d410c3ac2af82dad39aa5854b1671612cedb94b30e9bb5228a1da4542cea2a4a548514f516d167515256140b39e2a2a4a28a8e8afa2a375ad14b2be59d2164551)
(br 195
(k 8 13 0x6298119a788539fa0638df15e29c374bb3f478ac6869510c71e21aa3c5a70bc9733f478a521fa5848686a9e2b18604c496d6fc25486a8ea58b69791912ce5e4c71e22f25b5a71655855147457c2f25c4c89aa5f46ccc09734a4fd17313257c6a9b218e3ac26a638748e12be3126ea1a5f40a518a594e95cd293f56316d10d23a6f8eb1da3bc7a9822be5b4c299ac085cc628811632cac2a5218e5b50d3f54b1611411ad1792cad39614749a98e2da474d55451f1730eb20eb68868c553c0709fab9ac64743846f8eb5b58916d54457ca59735e515)
(k 9 16 0x2ae52c0d51e290aea54426e2dd752a23f8abb7e0c752caba3ed1858435e83b0a2fa4a4db878aaec8ba60beb12b69856fc55cbe8c2863afadba3e23e1e2c484a55f29647d851151074a46dc83a3ebeb3e3125f40df52d810c721ac4ada1af2ec25c759af1e921a6b55f74d9169d6301e290a9e5057528a0f126ec48f4b0aa885459158d670d999f64451d4b191312ab869da526a55d810a3a962ce6fc070b02e7a8ed1829dcf366cfa8a57823ed39370b6b626054752cc10ed28226a3bd7909a8c53b46e8ef29c242334c089aa8a769412ec1916ccd39daa3aea0fd1ba3848698e59c69cb38b703bd216144848ab12252c0b7e3f8454e11ba59c7894e1912ca6840fdbf31c18ed0b5e10d31c83b3e31221a74ce5b22605a72ec15f2fad7b626fc4a46154568c0e11aa374c768d070df59d1f58d731910a0937296d0b9e68c4dd9f14b1de2ceb19790ed1babab4e28a0c0aa2d38ba857975484ab9636858505cc4b95f59db30ba951342f78b3b66d785d5b31564ddb76441af494b392e2ac35eb19c335e4b8ab684a8afa17535e545672c6a08e78685756bc6bcbcb3e39a58c928c12f2d3ae61a133e69cd7a8a545377ecbb09ba520d09a355d2121a1212e657ca0b42b38b995f41d8507a8c53c48693722a2ce4dcc115e1e258486ac62ae4dd516242524355f15f41c1dab98a0b9e2a2684f1b6e2c6d7ace22622aa2a6e1da374515511511a358d2113745557645d31670d0ace2e6838a74841fd4b12122a1c23c46f8b335e342b38668df17631d575cc69d5f58c31c2be52c930c716653b4e2e64856730415f615a3545bf05e50d346a286a8c51ba5cca5a4214b0a51aab9a42454c10d39ad33ebc8bea9eba8614bca964dd5151d7b)))
(br 70
(br 168
(k 8 13 0x159302af8c39835941be3a47a9aa1c237d1b28a14e78ac608d8f158d8928a60430eb88514d558da911f0e94955961461461d710c3ae226eb2a96185312b297d55c30a6457d1b3644d89ad74cdfaf66055f0d89bf2fca08f107596e6c4d4ba647d570972f683abe52c3a48f89d1e2c3ac6c5852cacb162e22045d86d1a26a81be5fb4e18f43cc5aae51d455b4314b69351475142caaf861c53acaa58f14744dcaf8f1495611371e20d4b06614dc97b3128795f6c41aa62cc7b723a5250f50f11853d4748de28a6e8c598947d4111f09d4c43c51d61d67)
(br 177
(k 8 16 0x1be46c4e89309d0eb2fc6fa3e061d6721a314f13441522bd4519a252296869fa708362b89893f4909ba538454e11de3c4454274b08f13ac2c2c18a743c11526a6146b23e2edaf10d1aa2a59130a62c6b18b47cdf3f58706e8e92fc7887e8f11aa8783f84e94525260454a3e6faae06e8a11666a83750f514fd59c870314a73c43ac788df06a9e23ac6fb7a10f23eab8b697b69da35143064348f9be3d474a2a1d60a768429d833c52125c3160be59cb08c524c5d9d63444748f81aaafafa585213bc4847e9153a42fc1bd3f4c0aae8f98337cb710f0928cd60da5029d7b3127a8c56c41ad14a355910e1615293f45f4628a11c23551507894e2be8f8584948f16146a466991354b2b621a960d2548507)
(k 9 17 0xb995f69c315470a70b757c594afa6e8d818262d895ccb6821a3154714e41d731714ddbd1252e62ce8785f9073022dd5f0d522ade86a92560cd28498bb16ed0ace176838be8b28d55cd4714e578b38bb1672dc2b2b9a8e60a422be18b29eaf8f159c29ebea8e1e23847a8cd0e14553746d7b09896d0bf18246d8311b1e253b4e10d6048aa6e0b6b02b982f68eaca23e4348aadad1821a8eaca4c44556d6c54752c2da53d831654dc5b85c4ac96d63c5858351c18ab99411e2b3848437cb9b7a1024345ccd2a422e6deaf6b38346e78e7b025ed7311f0519c253a96a38b297328e1be385bd4dcaf17116552cb097b0b0985306a5a8e59c15e7083166fae25857b2ce9ba36a2814e78a9e2e2624c58c4a2a1aa62d210f126e4d58168c3c5250b3a6e1b5514a38a39aab98da8909aa4d413629d8b4545c46c9213149d6f42967a95f1c22fa3149b94b3c51b55c1ea7e8b093119a5c4f11472ca1c23655f6042da19aa7ae28a8c591b09d26e0eb2dc6f8e9335810b3a3a14e879e223e4a43d4b2a3a7e8b683154f5c51555c21a4b8a72c221a2da57c8e8a73342ca86935365810af14e788615812364342e668a3a7e8b683ad6d5c51552d87)))
(k 9 14 0x5d49b89b9752a26bc4dcb698a0c0a8a87870a6ebcaae11d5442fc3c44c51b29ca391d16d47d570c48e11fa51d1b53d8708a9454dc3147eb0e046da12caa2b4a61c31e1ea8fa8223ac38759874dd5159c5d43149aafa2f24d438653925544f10275155e4d122a3ac6f9255443a6bcb124d53755d8b04dd45584b684dd4530ea78315cf16e1d6375b118ee19b7087b226bc315a573c0dea096ea888e93161d6760c1712cea2a3628e59c7ea4207e94e2fd1b1672c2a8b0e28e316615570c559c24aab9471251da14a3b4a90813f5676440c51ea53a36545873c429c2dc2dd7534e226a8acea08645130629e23851b04d5130f54958b302a8819abc87a8e15943846faa2c599f070ae2a7a2a22614e4948695e1c28d87a8c504ab5a759a71a334551515375ec3c423e4949d11f354254ed1c2d28f51b2c080a72fc9b2749a9e217651c3350f0f14749aaeaab826e51cdf5d417962c0f23f94723e6f93aaba2a14a254615cf0c794e2dc3145b87f16751caf182bd82dcb68c5275570a39be3b5754842dca399f14755c34ab399f19f06e94e51d7b4dcaf0bcb4e68ccf8d79ad74c5d8d3a8e28eb68bca6abaa8ab981dabca6a1873b4c51fa17927425466b0e7086bc4dcbf5ec61c5ec3027096d61d0d0bdb4e2a2c3a6233e61cc7af253bce26a5442e6c095130e6f8870bd89b04dae662d371acc72e25b4b29872f63158b1652da86846d5730ebc94edf811b314a897e61c9709b0a88d6d798e1ea13622a359c29b8c5870b3e16d4349898b69c1c25b50d262c38b096d71ca760c2da539372f232234ab08bdab214eb6a1a0ed1ba0f27094e9884db5ea38538a38a754430eb6821c4bb16a8862d513127a8ed26c26c538a395730e4b98a03750d61d6d06f9363145f8a7594fd47d4b)))
(br 81
(br 165
(k 9 15 0xc51fa62ced1c2948c598709291562c5d5315cda109298731426ec7987434949811a23b47098773d8b59417b55cc39da09d73cbb95730e70af20bf5ed652c25e49487922a3c47eaf26849d17b1fa6091b0d1b4e34ec7aa253bce19d14517b3457955c2ae62d790dea6e1dc5783849a8c14dc6b17931653ae6ac861c7707731c30e6394521a62ca75b5bf02fc2fcc525c638bc90d18a544770a8936302bda6e1ea2a27094eb28364e109d1c23151d18133415ebda8ab081a730e3997e4b84d98e1d61d6c399f36e5dc31dc71dc21a6e88689d384a75b58307702f9c21dc75a6e04ebbe2f93737c5ec2e6385af26cc70435b12f261cbb9c22ea4d4f1098a425d4869da53a8e187584515650b2a42455890c0acaa88252435812e62f25cd45594fd06395e274a88628e598b18b25cdf1da3ad875b51f0316b995137c3b8a897e9b84d831d731dc6b05d4c38c5a366c8d13d418a468928c52743165e57524a3d45ecc5344f1062d6d61c4a4bc8549424c446cc555c5948daee7685148aa6e5dc0c5514c5aae22a9b9772741fa86b0e544e129c362c88a8ac2262474b68538af63da32ee23a6049b81c2e79896c44c57563c6242da384a70eee788eb0213673dbd30ed19af5cc1dc68cc79cf18f70ca726ebda8e0a8af25b42522ac7714e2da3f4a898ee5b0e0be1573b4a718ec586084e8d518e62dbd18b1891fa63b0e30e3b45b4fd51d7347e03)
(br 185
(k 9 12 0x1ba2ce314b69da5d8cf876ab2e99830c10a393737d754542b24c4a716e2b22ce6f8dd2bc2da62ced3042ca988539832c25951d08f9be18a76adac38c38f1095187314ed6040c551cdf0b39be3751d3021a7316769a356437c76adabaa4206b1362dc5ed3737c14e2dcbbb16768df9592f28a90f29c5dcb3b0623aa39c207ecc1bbebbb3e1bf59c6fd475ec60cbd925242539835dc1c2374a74dc68c63cd19776946b4d1af6a3b9e57860d6728e67c37eb39770e13065dc8fb3e26e6fca3af6578474a75dcb38b72bc6383c9b143c2dc60cc5a6e6f859cbbb167693ade85e58f3165ec2f2538bb1795943725e4a7392bd8768c092ee79b1352c1adad38bda6e1b12f2e78bc9592dac799151d7551422a2047f0d551c8f8b68e11b214a35494a4226a78b0e149365212f22a4669da3c43446c8d51ba5d8768f11ba26e3c47f0d51ba5d93574c18a5e4ed1e2a3aea1812544745d9475149a85085398a8a83c8a50c714526a3fb7e1a70be8aa8e26a2e24d49b16e8f9be34a5d426ac59755140a762c639362dd213b409294ebd9360a72343f87b3149a9e24e83646a9ea0c723e4849b26a2a4ed30557)
(k 9 14 0x67d370bc97e013a3d9c28a94e9b829d451e237a6a4c0a6e87aae0b6a3e595211fb34e4dc4c4f110f26e2a23149a9e25388da3eab81e28eaa246c1e2b89654854761c14e7885b58748426e43cc5262ba89ba8a17519a3c494b0e05b97e49a1eabaee06eaca1e29098931e47d4137e3727a476b0e1b118e29d2530e9baa228269415125d4170c226495514dd4559c3c41fac3a4226e2e2cf8b2b4aa28bc82fcfd3124dc9aba6baa9e2a24849a86c88f97d5445452161c26c3143f9352fc18ae198726a539e217622a538709130e11be8a9255440c55e4e11bec49354dd5762c28ab3890aae35e14e5faa229e564b68909512ad4703f4a717e8d8c5aa20ee29ca894748587055d7921adf8515574943d4768568a52a42bc8d031c6b3443d4a73f56717548425d1b59c605570bf0629a2b3a52544434b385392e0c5564a28d52ad475f429c2624747a94e8d8262b392651d212a2c39e236e14e5dd1b0c5a2634e342695d335e15625cbb5156750422a2ce758f562c684bc8cd53cbb8592f2434358772bc5dcd18ce98b6dc3ac68b1e5fa8a28a4545148a9d61a231c334bf3c49303c9b2344274a89570b893a5951538424a2ea545451ea688cd3c4a71450b73ac6e85c4b2a2a7097621a29e5e4c8ae259d474dd7b0c0af61c251561069cbda825f49ba8a086ada3c4b2b0e90a9e2a251461d6d51c3c414a355910a78c5262789a90c51fa6eb0e908c58bca3a30e98aa216e39e0f143454b7aa08684d29a7504386a09372bc8daf61a543c386d897b4dc6946dda73626a5415454559d83)))
(br 168
(k 8 10 0xc55b4be82c2e1a8e4dd4b23ab09371e22fa3c5575f4bf1cc7893714ea5b0e2fa17d6058757c13a929411b13d2c28e19b126e55d8f0d526ec3ace08fac2c386e5875f426edfb022824dcaf86a4dca3a1be29d2161d670bf0bf14ec38f1092aca9b8f497d302afaae04e8fd47c3c4a761c1fd3752d8b06c53762cb886faae05f08e5786a8c395f3ac354ac9d25b92608d9b27a8b098b3841b4322b3b1618736466aae7894e0dd31669ca70538b71bc87ace28a605372ec30ebe8f10d552c59d3751d7b)
(k 9 17 0x62d3703f98762c8fabe1a75ccaf97704eae65f48da8e1a557c3a5730c5837d6d5cd1f22a302302d9abedf829c98853a1ad29851aad998b59c62ca7abed08b386fa1a3541a74a48d9a3316af92619a302748b09d60cd3a46f8d55cd1f14eb28302d9ac25cc3556551d8748426e4983f4dd16726e7894e0a73c49ba8e10f29c758d514737c37cc10a7ae2c38afa368a8d29b11671761262ecb720e18524a7894ed082ed731872ee62cc0abeb28c38ac931302b9a8e90af606a97e23822a4957321e3029b9325385ccef2dc3542e662d151769b826a6f8e15cc18a8aa6e4eb7a1814542ec669aa1fa4852911d21e7888a9211760cd14ea39e218b45537037cb28f5335811e21915946aa42948aa1aa3644dc949a734662c9317619a5cd1f22c1b23125c4fd47c1bac2a4218b3ac6a86a53537d15275870df0748d913a354b71e2498779760d5252b98f151c0df61cd51a32e694a3e608c583f429410cf518a78b0e4dca716e2fd1b55c3bc594df06c8e63b8354948f121d5709d2361e22748da6e3f862ca909091562c790e12bc1b2454991963f49d0f11fa8d94e0a915e2748d8948fd1811d93f42748a8d54858b0c5abe5851b21c3bb0e129236d182ca9489d14ec587a8e114e8db0eaba3e1815cc04f264a70fd1aade84857b2bc21c55cbd8d922a3b98246da304dc7f09e538908f12bc37cc1236d882c2778e629c9b86247e94e3026fa36c3a8ea58b897b28e3022e6ab93711c06b17cb390f26459cfd29c28e47d731472ce6f8a39d65b825247ce7ae652d770a0af61be90ace2ce1a35ed731772f61cd4b51c5eca3a6e578191316b9aae4dc470879c2538644c5aae282bd96e2ce2dc37e2ed8f316ab9161614dc5cc5f57b51c5ccbdace57b7a17b2eebe8bba9659c2e237cb0af659c2ce578bb3853746d45))))))))))
(vacT 166))
(vacT 97))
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
(brp 97
(vacF 97)
(brp 137
(vacF 137)
(brp 122
(vacF 122)
(brp 132
(up
(br 111
(br 110
(br 178
(k 8 13 0x47c47cc59462ac24459cbf0ac922294d12bc15920d972cea18c1059a8a0992cc57a8214aaf88f86895e27c63814a51ccf2bc3445298e558b885592a294b3544710830524af20c4b851cbeb16564a38d6a487d95f2f69c95660859caf04b8c6518ab2fc1872656b30628e4f8cf157055b2e4bb1615e50455ca39432a24c82643ab2e51c9f19ed98544c19430d64b8ab19eb1966468264af02deac8a55a4ab1490fb17c4f9823065f9122cc0b7ada57d4914b2be9c859aa2d6828e55c992cc318c71e418c438ac8a8a8e558639572fcd11ac0b4922579a21472de60c6f0992acb31d49b02946314b2e64c8a38a55c54505f55914a4889915f16b2be2649f09918d60caf8c64aa721462cc294af0af3163782fa295692bc5cca318c0f718c6795e2fa564a3936306564a38a397333ca32440492bc6f16b2b251c9f30418ca386f0c192ec580c65289f2b24b94753c99524c5)
(k 9 14 0x315751612da156af851860cbf23412e5189f19e62a9e1666f44f8af8cf132294c5136abafa2da2da5ec9b185122634634be93262ab202ad7d5ec5acb7ada26cbf071136638a196d06d31a214a193259a8228e0a396f1d4b38816554304895618c5f48d0af17eaf832aa396659c64cc750c6141d57514a063654af92262ab29082cc5182cdb32fc8116b13615a2cc5190268809b264b31464084d810e57cbf274813457d0c52644e997028c9d2fdab1b52357d04d95a31459a8e16631c2cc6291ab584681e4d128caf5c418c6781066798a2fc21aa7951286559222f65a4678bd8ab63415e28cc565c314c59b315ea8815e598a3062a1a4db3605991a26d972ad475f45a44d97b0b495e628ab0c732e59c2cc558c7655435cc27c2d2b395e15e4d8be9512ad5f56455c0992fc6091a0a330a318cf31427caf9970cf30a6289b55c3444caa2be8615bf2ce3566cccc84d88d18adc82bc8d08d30a6299ebe8244af19726c234ab57d594e515059ade1f6a382ac319a235828c3b89f2ce14620caf33c5ac4d82bc358a359c631565f8518a39561bc33c811491475ac992cc8d13f14706b322be8519691f6d09a20a3204a48b595e2ce5f819eb8a7e598b49910a39972cc5fae20cf2cc60cbf684d12356d01f4910a0922204ad33c2de30647ca359cbf1224f95e678c71412d25c4bf0992e227c2644f88533cb32de58ca79475c4615592ac06b2ad6b17e2bc598e63883e8b30ac9713444c8d64d82ac518af33c0a24f8cf16b2e25f4a49320c588e25d71344b30559661575f455a3e1a23597e46aa213659c59d7115619725cb318ea184dc2e67b906578b389728c2d659cb094626c2fa0d625da128c6360c14a2348333c1462cc4fab22a229451c52b4210aac92a16168433ec994b12e5cd59097296bea9216b2cc2fa3989b28c0e62e63193a184a55c49931545))
(br 95
(br 183
(k 8 13 0x57c5459526a1955f49aada0b48c666d4559c57c504a8b2a4d5370870868c69b81492a255ad2638a893f2825a4544a09352921b2292b4adac396e0c62dd3726def05a4b360c20c631561352525b8c7046b3a2e6364b70ceab2294c72ac10d13a528c12dc31455caca1a9b8c64d860c512521692bec18515852d2b596e0b3ad2c18c61512be3889b015d692ccb72ac7316926a14b26d6b2fa55c18c9b57c5b8b6a6a8691f0b6b06b390ee38af97b2da2ae4581ccb297b514b327e62ace26e31c64446b3a2b4b6aa21455a4a095109495f22c4daae61c326bd9512be17b5145650d26c45a6e318545451454dcab0b49572942cd6d0418b3057dc157c94965694b6ad244a8286855cb2969545150c886ca824e9691730ab3648d0b49564a4ad514b762c544a089f9512826c86952926a28252cb327ed884dd59052b264fd416344fc224be86b4beaa22cc4db229b94b51563)
(k 9 15 0x5585695f1c4434439361464684dc5f15e26c4dc46956598ab9372725241634dc4395718cb5a6a608568c1063aa28a8235692fa45411a26d690ce97d5451557c870d995f25c15957cb8a9e504a8ace32a282d09591155f53718dab1ac54426d5f14f2be544a506d0f213652a6a0a526c2c6488a34d4c7028cb495e58cb3062ad257cc70b32be28c35ace26c136e58a893517c2a24d5b31635ec4d9669b8de09b3147d82949f94f28c31a3643593628c9761c05d25c6b59c434a283158d33a4690d26db305a50d2ce4688692557c2944598ad084695115128a6295f5f414ab89511791161724dac69aa6e31813f2349a9512ac4fca8b1a16d504a49515a587035936638504af91a0976ccb5aa2b390e0b9a822a2e395f1cc10d5a45a53f6dcaf93762c0b3364ab58c14609b166408975a5511632ce5b49a8af8b34354101a162d672c6c884d9635f412e52a824e8b18458a359cb991aa285e5bb0629253cb682dc2dca561459a8a2da2ae2fa3198a5454b0a296e2ca5c55104a5672dc2f65b8a2aa252b0a17b2dca88b99362bcb35051f))
(br 125
(br 154
(k 7 13 0x14f0bc99153d832ae0572be55cb905c4af8e6be98a0a88b71e413239afa62864c504be99169d6d60d4f2a255cb925d8502d6a4b3e2964db0655c5c4c18ab51cb30a5865d912faab85f67c0d9a8ab2ae657cab84b88d20c2ae3c8912b48704594a12e0c627cab2b41652fac992e0c8b2e191594bab66c995f0b6829b4e4b94760c8b08d2acb953ccf)
(br 146
(k 8 13 0x31457c9f1565441435a4a8b0ed98971663985649f09f50c6784b826eb7ab225233d4b27c5bcab9666295f67c0b71562cd6f2aeac833c9f04f98a458a31832cd4b057d612343dcb395731e19565caf971294c54fc2942cd6d04599e6145b456ad25b819ebe8beb06368952e262a8a0b927c598234c899e0ad12ecb9652e2b496e27e08b224cd15aca9715a455cb363c2cd595458b0b70ab99e568a897d0a52a24686796e5c90e0633064a54b0b094b28ab79660b7a8a5ed592ae5459305655f0c1166b6a96172a29516142a250cb715726eac8a28db98759457c5590d564bebb22962f69b82de7bb2a61caf8ab50ca50c3a8652c5645698d4dd2902d94a25c50d930b70c62ac64d830bc0ee2dc33b96b78528b112e0c119cab10e21b2eb48438c50b698b55c1713146f36632a318ab5ccf70b48e599b156d098f3dd6f4fc9b)
(k 9 15 0x334a4939294952dc2ac294b72e40b4b065bcab96ec596615605ba825c92e09d1622e5410b72acb35b41475449712916d1472b444ad21462545688730a15ab494a1561564684884894120c4395a6796e09b2945c4b70970a526c5b84b92e5449b16ed6ad216ea08b0971234594b88871f4b72a22a2a08204cf1572ce9f91ac683e88d08733c33c4daf615a29e55c975457d14109b0be46859c9fa8208126cb38cb8a3ace5bad22349717d2d615622cb701754f0be558438b722c8d33d6d2e42525645c4b295927c16b27c7319b13e2e65bc6326d3f08b33c8d0a304f8d992e39b0a14a0da524a79060a494a4591a67afa1474a428c1831b4b892e5c814a678a31b4915f406914a4d8de33c5c4b713e56ad262825c8d05648d16e2cec192e16e4e82dd9726e59c4f62c2ae4dc4b98b13712ea891a12a12e4689d2dc5f1692fa0a3b66a897b23416b5bc9914727cc51cc13f51cc18d11d4948a897b144b784293e1832e65ed4726e55814a65c9d60c3447515628e9496e4d966a2826d9111a0c896b5e55765457c3142ac60c9f30425cc68ab2f667a9e0628b316edeb2e57d575f465c614294cf2dc6146548d2fa634c55642ac67816d684b4a8ebd9660f712e59d690b7ad22d22ca55af61474fd6d2be4d85bc4fd4b5b4af9650cf5ec8d2e426c136bd8915bc33cb095f4e420caf8a396f2e665cc195f26c30657c9b6cc29433cc199777c60c67b56c5ad25ba821822cc12e3e8ad2dc1822e56d2ea1652e4608b36346d16d2be16f5b4c10a595927cc516e48832ea5b0a64c62cb3a7e518c28a396629651cc105296e2aca399ebd82e54316615a2865b4af97206f28e448a395f1acc126c2246789718317526c26c59b66a396e2de15a25d3f1872ce2dd430aca6ea584f8528972ea5b49b0e659d47315694a50d)))
(br 155
(br 70
(k 9 15 0x24a1572c6b8a6a2c229e868628358b198ab89594d409d5bcb0b065f4528c197d344c516f2b2cb8b096719f5bccb9475ed451831452b2b78c1835a8abda4a17155c33eb798d565352cda106297126c57860c94ade136b893e29218b5144d90d5c49496e0b751415ea895910626c7d159434ab0ab9632b29a982197564545250c1ade2c61d4b71512c60a35f4b734413e2bd7115652a8a066c9927c55ade2b2a88b8aae58d352cd930598892ceca86e4c50cb967564a7b4a3957d19718b57c0c52ce52b2aa8865cab53d8d04d84d92e6282ac94ade59b3a18332ed08598af18aca8629675c418aca8598b998a59d716b42ad9d06898a0fa674b384d8830c66294a13e0d128d7b2cd7d51416ea095f15f057ccb9711b4c5166ac8af8e55f42fac194f2bed2a4a0b765caf85ccb78e565cafab22bea08449a505bb6615e55af60b312e59d29315476550d5a4171634bead20654b765c26d5f5a55705c8c55f4aba720b315a58c4daae17d314578ad53d350ab0a52cc9a82957126a5b8705712c262a8a37a4d40b320462b2a1663142cca528eb8b5a3162cc13259b6a1325c409b1463cae2da9613157d54515)
(k 8 13 0x1ac9b0b3136a88306c89669a8272c196628c30ea38f70929455a428a5445158caf92960c9b31406557151cacb4a65cd995f20c65cb30d6be8564afb5a1062cd9714a21a94ad262833e53d975c460c41abe9a93e094b16ab95f0a28518752523e93630e59b0613a434434750d9b0e94a8e5b84d4b906b14a28c4d98a03c8753149b1350a294f26a62b063595a0a295e4186c86cb562ae1ad9526c9d15915f4d42c65a4c53dc2b253cab95f26d9743463068afa29460cb78b90b928e0f70c12de35afa29415aa28daa1aa3ad2bd9362b257c2c6a28bda92c185a55929215aa2ade21a2e415a2754501d5952b2b4a1a4da8e5b85685f4c889b1f4a530a0612945c4d699d2fa56ad20b32dc16652ae219aaca4a1472b46685a47113609b6754716eb8858cb30da9471f4d1136bea2aa88869630a89631061acb91632be5444e87926d1503e972608b196607d1065c8b196626ca54d4ab))
(k 9 13 0x1824fc2b2388494a294a5649a91a28a1122c56926d970b311f61c234304598b917d1430fa1b5251254356926d9725c33c17d2a23591a5c84d4be8b6ad26082d236ada294a89724d9ee136197166b485991ab695104db429aa8e166166b68678a88d614a4fc9b0d923e5c865c3991a26c14a4d98e1ca12a4680c2399125696e59a8a28e58ca791f14709f969584b717c35816eb491207b96eb498d4fc9b16d2f6a386b14717c8d05d10a28e9f8a526c32ea198b5a49faca57cb72e42f6a3826d6916d67c6d17b2c65b4a198e59a1a05f2e44d9430d906847371cb1ade1b22759718e19726c5b5a151cb30b1a1a2c65999e9a838835a6a1b320c1ab326b397320d1f2dc1ac5b97d0b18a554420cb751486858d0d4d4cf0b495623e09f9eeb98b996951cafa1a5b93614b5b4a89431450a2a7ea896e58cb38b3a7e2ce58d295b4136a59634d58319f11f6cc57816ea296d15ed9acea382345686d17c3984689b10a258c198b08d26a16d51c6d2bc9f10d3064a451c9b0595732cea290d62cb765cb3036ada15a1712b4c2aa20b711a1ad6723e06b234b35b545028a46aca544b19669a8a58b8ac62ce57c2dcafb0a488b38b6a7e518b6852ac64fd8d0f714a59c50cb69952fa468438ab0f75b4af93628e59caf8cf2dd69434b925d41)))))
(br 114
(br 103
(br 154
(k 8 12 0xa4b5e2c6478a48ab94923cad05b4a79635f458d512b459817d5dcb18face85f4b6a929288b2de438f2265912b259819167459aeebe95a5aa960b1b1a4b88f1632c62f4a4afa6345acb191ed782dc4887941c5b2c6558a896325d8b2b45b456865cb78fa2b414b37acf96f1e56d2d4b35042f42e65a8519320bb15628c991732d57d0bb92e28cbd1f4f10872c62e660cbb96352c55c5b45bd6b2442c64694a2965bc52d570ab1265bd071ad8b0ce97d2345685e8af9572d656838a9e2aeb192217508d15abeaae5bc8723c5ec5dd6f17d08b21d4b2ccbf)
(k 9 16 0x58a9eb485f414abe8932fd655242d25953f4a421a5d4a516d2eab5a8204b95aa08f104988f2b42b4ab0ad25c18b25cbe95a28d572fc0b695a4ba820cd294504ad2fc715445241022657d17d17d5dc25d632aca8a962c628e21cbe8a3ad26856d17d435410a3ada5445ec0be3b94715928e24c17cab5b479504b31290ac97d434b6a725242f6a29e214a51c5ec1075f48103592eac94710eb696a1475b4a8966a59a21592fa838599570ce98d29eacaceb494114f2a25145f49315129eac8519a562cab8b32c62c655da11575f49318b16621d5952c41cb38b494b5dc388b316b58c43a82b68418ab9262ccb1af617620c458488a512e22c8715631609729455aee17d2b4528e20bb2948769424c47cbb1162ad6357cbf2342ee3425bd6d0e29282cc8d2ee3165dd6d524ac8599630b32c6b6a8a2da12e568712caa88be9592ea5945696d1390c6ad2079614c6a1a9489caca9f8c68b10ac8fab68ad5240ad5f4b288aadaab8b18ab0930dc36e5dd0d02dad624d6721d3f12530a564be8ceacaa88d998b18b5b5492fd5f16316a2ac1224b8b996abe824497156b68204b54345dcb197a0795846155f0ab16765c635515141024988f1061261064895e0b10f28f88f08759cb192e07923cab5b4ad0b288694a0c2568f25982c6bd95a2de59cb18c596323c58cb3a7e28a21cb1ad6b680ceb592209a0e217cb18875b45991a33565032ad2ac2097116c6abe5b421d652042ded296d2b22f65a55f17759479434bf504b7))
(br 95
(br 154
(k 8 13 0x10e5997a0ad64455cb5ada2c65dc5f55769c21c5b85456b2ee8395611520e47883ad65e8635512ea08912ed68a55dc6445f48f1572fac5a2aaf92616a5445acb18bb9732c6d3a8a26e45415a528895dc13a2254541c2248a907234ab0b1aee4555f2ec15a838569660c6d38c589d2ee193116c58c62825b8a886cab218b5eca28d952c51441c911b2a091a558b69772ae20e5dc634599774dc78ab216e41d4108ab3aa897a0b72945dcb996d1652a25b58b41c644a8862d9b22c544ab4555f5bc2de5b57714141c2daa58a5a9258c5acb796354441cbbb163582956f057d07634ceaa219d36a46aca15a2f6839155f4e9043ad60b697317c5ba8abb9f62d626ea89632f65dcc396f14a2345eaca54430eb6ac6a082d4870871563c821d7d2954b2cd83)
(br 91
(k 9 16 0x10a25255c971252b25245b54508512a15a214ab0811225e85d4be90243aa2b48c389492e21a54418b2f5b91560c7ba6c3b2ab6a7e0875445585e8b3a7eb6a0ea08435773165b4b18a09391d20874fc9ca1a4b89f97d16d2eaa094941c12e2b55103891a2ae365914fd1557c9304590d57c2cc5196b5b4a482749751412e4889d54425c5996d1cc598812d21663b8950afb1658d650b192ebeaa20b359c9b8b6ad2a284a49716d41c31a10266aca2d28694aa08a49512c62ca16662d6d21aa0858cd957d3f15c544a48254b2aa24a4a485990d4fd6916b05b5875ad070591664353f50427e5447492e4544fca4a0eaf926c18388a314a28a21ca89663165ec499911652da2fa5b5154e42a2634a512e5b54957c2a257cbbaca2cea280ad1cd7b4a45e8872cc8385456715157c975051f0b113a05156d2a2c890d2cc8a916292145122c28b6a0ea082c5832b2504525a52be545691cc14a254569062925147d9561b2598a29492be1b23a45b51f21aa08e6bb823cd909494a2ac3090608a922234429562ae5042ac58ad25142ac308b12448319c514af8a49452a24a4b322a458b69511512ca56494b4a2cc5255f0ab0ab2942ad0704e8d92ac5152917a59a8239b1613f57c62c5989f8b55b41664fd6d5154158d6f)
(br 70
(k 9 16 0x2ad7f674322b48634ce96f15eb48b4a0e9bb2a1695f4102c692a36662d9d59415a5293f20e17d2b421c55b3ab4a8a048856ad2ca9656b41957d45410e5642dea2aee2aed096617a2ec2ad6f4fc4fc24ca88b36cc5bc156a295141c28caba2abe8498870af0d92ad6f564564be9770d2a92c18bb956d0a96059b66b19572ce5bc5798b63d51292306306a294f0c1adea49515f410ea5806f21d6760c58cab514a781663c95a224a7a92d085596f29e29e8a82ccbd156a8ab2b48c18bb0ab2cc2cc5585591e2ec6c4c6951156372a2ad6838438ab15e0ad18c598ab5bc2cc86b060ee2a2334632ce09125c60d072f4934fd415b42966d456aee21a0b32c6b3a8a52c495375a413a449070a311e2cd152f45a45ad57282282514a59870b4a8a2d25954159caba524989b8a29592d252c9baee2fa2c65cd6505d9834dd452945dcab8544a314a9ba2a14b169544a488fa8a41a0e3181ac568d92c62c62cd871dc524a28294730b9afa5649d52d0714f115166be8505692925442b4cea8a52a6e55af627e5a4be812e579265f420ebe85a54116912255da12948702d46ca824e5771415a45050769429429495141434ceac6b28654b78d2b429f825da520eac89faa218d2fa5683a4869262ec975a52509c95722452424c5d92eb48d09a317621ac196f4fc23c58c9f96f04e922d096950447d4941d6d0abb42296342a7ad2102a884e8d0aae5b53905d90e1566356316d275594555f)
(k 8 15 0x14f5a406d5f4294cd59549020cc3b1a528c696913f24c4fd6b5b5410932ca948454c29260d92745102456d50430a334a5041cb6b7269d452b57d21c31a514e916516b3669f97d17d45428ca50654be95ab490e2ca5b5b33169f8a52fa28c6c8a79832be2ca62cbeac6b492ec38ce8ac8a52fac2833a358e92b45ead2040b3ab48478a513abea2a9b8b4852b222d215a2d2b68a5645950a5594614b484e8a54557d55c0e62bc932de2c61123649302f640889654ad17d2b26449d1ad9d056a8a594e919516357d1f057c9315660c730be95a28a4e8b49415b59162d0718d51))))
(k 9 15 0x2a204aa8a1512f45052962d672ae1512ae356a38a8945106525b321c28a544c892959cabb16b4828d4713555c50c2e5650831431f4b680e22b92a28e5ca1aa092507d525690950c89a2141254282c8972c697d1f44e810643ace584ab95a1a12d2645830873065689d0594871f4b95b5455dc2a252424d5709315aa289707528c8717b09730e5bd690568e192925d671392ca5ed975145bc4b89355c282544b292ec1ace5ccab96f17d8b0bda8e5bca4851d2906710a25c5196f504595495a44d55707910e4a44689515a0d1234a305b5911e49493aa2aee5984e4ab860cb5b26614aba8a14928a5dad243825459ab255c5042de57d87524abaca2ae9a8cb85689d2ac65c56b2a13a94a8ac5851c5dad204a8b315d69504ab825cb7ad2734da97d0b916686ad25bd4106695f5a5492aeb2935025c2d97628c5ab1a12a2cc8d15a275455dca52dc18c09d122c182745687d2942144e8732cd6f2dc8382ec57cb6a3e2a25f44896d15ac18be96d15a57c9a90e388bb82daa2ace30a5dd5f47cb185692917a5d8488b695f26abb85b55f16916d515676cc644b696758d832dc975042bc60c5b4c8a0e9a82ce122205975a448975102cb840976bb88689d2942bc418bb4fc17a5b5670578b6b36b7a3e8396e2fa16d25cb70b341d355040e2bb89f83b88706f2d24b93f1c4af0abb46272524389571442daa09495a4c28a08634ce9351f57730a2725650d29413a488872c62da2c6b29769f96e14121c5dc5b4b1a82494b726a83abe5a8a184d4972bc08712e568ab514156438af4d5073c4cb)))
(br 123
(br 91
(k 8 16 0xb284d84db4a0ad5dcb798720c3045dc895d569028d7b34a25c5dcc397b20c25d6d17705b0bd12a2e497116d9aeab4a8e146634aba720b51465c4438b88bd3044b8d2ab2b48b898b0ad33c4baa29294916b28e5dc2b45e8bb856b22528cf55d350b50b48b5204a39731612ea56aee065d7321db331608d564b896d2c2d29691c45b4b497d7745f4b6aeabb98525c2744a41f440b1a5f4ab82ac8d2faacaee0972b5692942e42d23884897d18ad285b4b517d294871f421c25c62b4a468ba84889720c5d841893204ad33d4505aa0e58c1632357129458c9719e1635cc2ca58d731f4c285849711a2ac7d93a17719ea397330abe8b984d91a30a5649d67451c4b99d23e17325cfb5b54505dc975a44fc3662bc5cada09b2d461c64d7725d435a5470438bd169654890872945a45a4c6aee4b8cf5643422ee5ecb9906b485cd6925c204cf09717331e6cd6d4fd6143541)
(br 103
(k 9 14 0x2b45799d11e316344b517ca78af6949084785d8ad2e62ac7d58d4506ea8a8a819158cb51462bd4129e86815a558af2c6c582d4b28af435411490b19762bd4507129258d8b21a6e8ab9490b5156d28ad145252524a08e209f15a2e94721cfb5b40991f4529963ec2ac5fc564a38a51f42454b2d63589762caf1766e87d8dd2b43c43c44b8408b5855ade359bace8ac9711e2bc85c8ab3ec631632821767882f56505597625d8b0689492ec62c2656515e5e8fa6e80872b5a55142b5253ec8d5442b2495690b699725c2bca491aa285288312128c1731dc4195625c5193212e15e4189f083242519226e8b884694f63434ab494b5f42b2528a315e0716942ad633742e2b9b1a146294106588d5977294524688fabc812e529062ad635f5453c42940be972a2aee28a18d4f25c4e4a482946d052aeea292e558a294729255c28a524a894b2ae25b160a5156a2a9e459f66283e89709705bcaba9258ca8b6a3eafa07d2a2558970489060fa55ac66285a8b195617a2ac5a85592e3e8be84b8d92ad790970c5ade4896312518b2f2be96a568b18a29632acc552c0b11462bc5a9022c64b8fa2c686a8212e08b5f49102458b5ac2a25589710616b2f6be9932a235a9e09f126b6a96046b225f49355cad3ed35)
(br 99
(k 9 14 0x52812644ad2b6824d6914aa184d9070ee9a821a5290726c10d26ca509b41d352ac24ab49570b4a1a4948a92612620c264ad0868ad2645e88726d350791474a4514a51712b22fa2b41acac9714942951526d511a12fa1a12fabda8a52429547125564455513145bca7832683adeac96301ad7f26c5f4ac98a52a6a55a6e04daf65442a23e94abe8ba862afa05594ab4907544ad0a51072c618241c49058c9b3045ad075f47d17a9a85f5450b4a9e514c516950c9a8136b88ab33414ab895aa8a4a7885585797f2c61375658b0fc29418b2feb58d6558ad1cc66cb99412925145045258b15928286ada15629424c1acab1cc1542ac6b0558a51f474a8ec8aa24d865521292594a08a494126c0e621c4db2a2645c4caa8a0b49264dacaa885a4831591b3594870654b8ad25048330e49b26a181d44c9060ea9b82b24e5775949113a4844c93728c13e4889d2ec0ea264a30752bc5d90637851c990fa2ec28a5449509caca514a88fab5854499294ab314dd)
(br 93
(br 160
(k 8 13 0x2d217b2545a8e216d2a22f65446b6740e22355147c12a1735a54921c25c4689b2f54324417c5cc8d1b554421c5d449b2654543204172528a79ba02f8c605f5a46f2941bc64c2f8af2e6319ba4d831ea796324458cb90c6b422bcc182c64bad22c66e93f6cc49936b68b5810e1bdaf5dc64cdd58c27c4b8c99af17d772f65c4930832b23265dcb99976cc5ecb797330e58da118c6856b5a5434342e45a44a8408952e26eaf62e65c42dab481f58317318cdd5ec9b19116d30ab885bca50b194a4b96b25429e46902a8a8a1f63a48687d895196bb83ecbe8be08312e28c9b64c27585294156b795141d35)
(br 155
(k 8 13 0xde264204b98c6a281832e2d49bad08b4afaa483057d1713062e223d635145a54923431a0bd2ad7d5a4055af6d0a4ab08318ab0c10ab08d17ad2ad29296356417b1bd830dd2fa2e258cac91a5585cd5909753c25d6318d4502ad7d375493142ac498b897d53c1715a4a505a56f675590bf97158c31e5f457ae2564dd31e60cdd35a564be8acb3ab4a8a2fe58d1523463c528b49152c64688aafa30aacb22a88c2864c8d0a294ab796354416abc97d0bfa2a16326c56b0ab8a9e0318ab16ac98c15bc0c5136c994a3056356535)
(k 9 15 0x272ac8b596f54458c6155116f2ee25d495f458c5c54f2a2c382d24d8c51565cd7d05ccbbab2c88ca929156b498d0b898a15618ab9a0e14f2c66292ebe91a1061c44b8b896b08312ea890e2865442a2439295a4be8de17b2346295656a8a16b5c426ca18b898aa29351455845140c608d314ab5c443ad2a785ad8d062cb1b3a2b4c6ad2b886945a56310e46b2aa8a4a0b4993565430b19229c8be829ebe96931432ab499350d590b59632f6ca85acb19225ed7d050d9520463cbfab22feb8ad2a8a2a0635ccbe851821c51ae6635594e45c551292b68a19732fa17a30e5f4ac8ac92e204915442e6ac8b1aa29c830e3198326ca78ab050c631264d8b617350c50c8d14326c87525651432a2031a86ca9713062de58d95306318bd96d2acb8b7e1491a2d0971102d4860cc597b2d663db908d286b88345952e22ad59545690438ab0ab56431e17c63654b8b7e366314b58b588714a205650c55c5a95cc1f462ca78558fa4685c4524911a246ada09764456825d1f0fa46aa217312eb88a797306f13e2ac9d524c55f545374564a884d826ca78c6d28ab1432a2234875240932d6b295950c2d6a795914f5b53943416b5dc2945eb660cd17ad2ab2b480bd654acad244aa216b5cc376bb9b35a42da4dac22d66cd514fd2504681bd4f314a194a33e5cc5849d08723426cc515a2d65cd6d08115aa8a7e08126c5f49f0b28e255867d4f1365dc4f8ab5c42745584d852a9ee5817c26d512eed297d2043062fa379365dd7318c26c12ab5aa20be5454321cdd026cc55cc08b5ccbbb6624d43021c559bab29712ee3065445c4c55f54f25d4516b14519116d2a25149753d850594a55f5774d4fb)))
(k 9 12 0xb29592525a48a8c60ad41c4b8b4ab2b680cd5a4b2a525285fd152ee17a5c45dc872c6b4ab2a1841c4b8ee9a81c4a512e2b46c8838448a55a45a441d7d0772d2acada16925c6caa24d8294be84e95eb981cd4525c5a44b8a5364c50c192e5ec5a8528ad2ee1775f4a892ebf8d94d4ab05585aa1a5283797d1a1048b424ba1ab68102b4b2a0bd1725dd6925d430c196325d510518d92ac1dc30e478bd53ca1851aee58c974d5410a8a0e2a2136315075f426c388bda0e4fc9b17750c628de2a212e6295656858c564b197d17abb92e2de5acbf8c541d350839512fa4d84b9510378972b44eae26282f2b4b4227e15a23c578a35a56b50c13ab8a6a929e21830ea378ab00eab996a378af3a40b532eb9a828685642bd414356d07d1651d24d84b95e0e229431e9f8a525cab15aa88565732d6115634b6a825245cd656fc504a48ea2b215eb5aa243818ca51692e62c6a094916f2f65cd656fc17ab98655652daa09491d42b4528bd9872bd511bd430a31732bc2d62949d0a5163264970b28752a2428a52bcab0558a525c2ca5cc910916949089928c25c528524a8b061d4912bc6f314dd)))))
(br 120
(br 146
(k 8 14 0x2749726a05a54b57d790b8a8a52cc526a2ce0af5ad7126a3155141ccb16920e27e53c5f410266936b4abe2ae52c9f836a8a058971122568dab498a30a30a2d25e452902314ad041cb4ace409850839692049b33414ac293f0c28bc985634632b4674b3912b49070a791e528af08914a4d99ab8aa20318932ee5bd5703498a3ec31a839711572f628d8567551275352fc09bad2d08498a55c49b15f28a14a3057131455c2be5ad07545351a10872be2a2514ab2942e262ad614a286438ab2ec2243364d8ab2956f2b42d2112294b8aa24d85bc136449262ad6950ccd0b48bb53c0b1a0e29571315455f4c7046ad22d216b5c45c54563411a12ecfad20a33454b1791635c5455f4c504684499ab8aa231a0c118abe88d55c635514d4cf)
(br 154
(k 9 15 0x4eaee2be564a882b8bb2debf8a898a839960d63220d65bd8555cbb858c5bd576d42deabae6608a8a0e2ae58c5ccb1b065dc9716f18b56430a41d7b54410712e45834971544c51072ae2ae518971512de2dea4afec582925297755ca89f6c68a89592e22a255d911511acb99831cc55c9761416f5457f41c5bd776741851acb7aae2debb8c585dc772ae629821632d4ab92e17f544b7a0ebe93a2c62a258d8316f41cbd2fc0e226c9716212651c8f0608b112e5f843936358a88528e22a25c56331413e6a49718241c15658cb893609757c57d6b41d510971632ae6acc897326c2be4baee0a51ac2c6b8949314c116f18b545075f47d058c58cc52ec4d88f25c6097a638322c998555cbb8b7ae62ae23c4888b146da8545912c65dc970b59632ae488970b512224c4590e5e84b858cb790e25cbd0a882c5b51632d655d735f41c4abb1ad7825cbeaee0beaee4b8e2162145155910cbaae5bd7321c2e6bb95758d9d1f4cb0544b894a1572a22e25454f1b455ca8b1a3eafa15f6343a252891041841aee3e95ebe84697d5445dcc6ab23885dc639562442e2be8a897b12222d9d29563314cf)
(k 9 16 0x31c5f94a06b2fc639ba0c715e2ed7d05f8d66e85a4c717656a0e0b1a0e344b382ac49963146be96a2bccf23425c2fa4b86e8ad2bc12e2b49f41ccb059ca52b45c40e25597164c5c567374294bd85189f13634ab88a212e3a8d2956be98e14a27cb48528915ec14a3c86d0e22ac0e224569037ace58d854a412e22c378f2185712b45f4ac9950790e24b9710ab5ccdd2fc24428c5c41e54f2948d03c92e22c51cbb94f0c65189f053d711e4a51f4057b3a468d2b1aac809f294558daac8744a504b8af2ee529731f455c8d5257d1c420c518a78832942ce6ac20d77295b31711731ab2ee5cd491a25c57d1f57904b91a0c2afa9c94f2e2122bd94a04197b1b57d2c56333cc504b97e18525c1363449731ca506792e51cc50e098a18325c171294b598e32c678af72d8d1f42bc15932a5f497614b88812fc08126cc7028c632042051f2fc950970e22bc614688bb29e31873136408af0712e2264ca8cf59cb89831412e2a78c64b97e30a102be8c2ab21563449b31ca506397d0af18c28c528935c458ccf1e412aac8e2629ba12e16315e6e853da509758c5798a6791a05f58525c31e4b8bb41c21ccd8972bccb1711072ae30a306438ab5047115716b2de69d070be8458bb254991372d220e4fdc12f219d316b4957524816540ba99559c8170459cb7863dbd31a674beb06c2a821852f2c1ae23197e0795c416b635c130a1320976cc87156be8e20ab132528528ab09721d7d26cc72b5510bb84b8b39ba579963365cc1c42deb499b1bc5acab2b459c2ac4cab212631aa89675c4dd31d43)))
(br 116
(br 95
(br 154
(k 9 14 0xc9aae30ac396a15e21cb318e15a544bd95f296838a894b2f615aa2857d8d0bd5e45c56b5f55f2c65c58d2f25696a2e258cbb8b59632eea095f15f1dcc71592e20f259861c5babe8a9b217153c4dd632ae2c6af8ab8af9712b45e9722ca55cfb0a50af1872eed996357c5e91a4b9262c621c5dcb198b57c4d82cc87136a08468598894345c4ad16b15a24a64c4db963585b99b5ccb518b0ad17a2d4a59412cc5c457d59454d918b2ee72c5dd9b17a282b582395f21c5595eb78b79510bb9071e424ca52d648864537514bd8b59632be0ee41c53c6354921c5bb9606754158ca591a29e52cbd25c17aa59455cc10e4b863099122498bb8a5ae24495a5a8505632ca5ac2b4b8a2a141594bc8b18b75c4d6aee6c8be85ad4929e09957c2b4b5a82a8b8209b2c6afafe63b062f6564b78ac82d463b265dd6350417757c7720e22a5dc6f15f1f6438be98a0a895f25cb1b0a2be8a8a2a0e16a22457c5f5dc632b4bb)
(br 168
(k 8 13 0xc68850c72f4b884889918ea484c8af0be97116e2de83a6e1c11e444ad2057b0a5c463504ad1910b35f42c65bd7d2b25c5370b782b59d59d855049d0b5afa2fa4c9412b22822ca5ac992e28d8498891323562e2b489b21c264ac8d5ae23192e2fa05dacec2a825c4ad375450dd17d7444e8244dd17d2755915a09d18e6e93204eb6abe8be863b562b4dd0ad10a1ba44ad22fa468995c4132c28cb11626c318971264c824c9709718d5f04b9c130a4cb06be8568ce9ba23426c46846879132daafab88da8a86542f559644b882f44e88d5c42f46688d565a505eb3a08d0f22259d14f635715a525)
(k 9 16 0x13259417a55ca7ad2565250a495a2e65a4dd1490915f44b96918509d1baa48c6c1812e5dd495f4524dd2ca4ca8a0c7122a483c82e2b38f2578851222642d6b89691715f4ad1590c2afa375711371711324ba924ea8a29617d6142b44cae2a29394545c45ea4a125564102b484fcb79125aa8252450424c224632d45f458cbb8c55c4126bb91520eca85c5411f620eca90e0792b45bc9f9072b2b99564ea8a5bb4a13913715ea0a1a17d52c9ca2a1a12b25954b0b4926a7a4a52422aa584e94a3740d62ac499ba13e2ad6931c19a3651517d17d1026ea8a839360495242b42925c4a520e2925c4ad0dabe8ca8ac93a31983132be91b2e209910a5584889913637ae66ea8a17d514122b9969296aca2a2fa594ac82e236afa2f569494c5055b161b22445e8a4956bb85042e64e94aa290722a8f85154126e03162a8c65a86eb48b322a4996ebd858d6931a4e411a43a922964fc5dd5917d30a1a12e2c698534a5f54f06857d19a5285f5ab3064ba6e2de9fad29282d29b85a5652969095e17d24c12e928cea82b493f2d456430a52822c895a44ba8212e9c85dd6f4fcb709ca7e23429e929415a49b434316d29ab18d2fa19a26cc75ec30a6646ac975f54b02dd6f356c6a7e1592f28685dcbfab25e58d2ca08d4357d4e4434b897914b18717121ad0a9eb48a596f565254555f)))
(br 99
(k 9 12 0x1712de594126565250568ee9aaee12660c4e4bb04997d4956909aa9e5258525c5dd0716917b56434aaca860972dcb2a720d61775f45b8ee9aa2a16e1062a92616e4dad22cc16eb489b1432d6599561691265c455ad25da86126af92e0ab30a4e859c970792acad0b709b2cd7b0b320e2e261497545451070872c62cc610b320e3b8389071912e62dc2e6b7a0e21a2b4b31dcb504395a0fa26cbb11e4ba6aa080935c50722a5b85985985990e2dc57ca089924c770bb5fd350bb0bb544434792be499470872ecb70b8a8a1269298a1512c6d5858d832cc544b19760bd544b195724d3525c2deaf95903092e454c515126a20e25c5149a90d2ccb705c545274be98a3c82ee4547d4d4a884188a9631dcb70bb8a295141c8a8fa6297655a6e0a095926d5f04db2a5054309b0a88e2be8a88c55c4156628b3a861565c4acaa25d85f4ac9692e250d51055ae6156be98ab5a8a09b2860993156b5141764d8b497f2cea182acaf93a264c556435abe8568bb6142b42745d8ad6ad71545151412be05da8261caf92a5c5510b4ab2524122558bd5442cc5a8f2043afac18932ec9b0264b35245cca4971514c5594dd)
(k 8 13 0x2a23144b8bb8be8a797317d5dcc525d4505bd692aeac8594b88bd0892be66ad2a18b48b495725d510b8ae612ebb96915a28229460c4385dc952ac9717712e294ad2ec1735bcab14a21c5f4d5855c9b64585052479655a52f65bc448695bd59cabae2183614b88448b3585415dc9d5142be60ca394a12e2b424d575dc1732fabb8ad514a89769a96e19721a27413a2957712e3b95e09d2bc2746c96e0bea9ecb96717130a5b836a6a2f415c5a4a19632ed0d25d410bd0c28972de9a89d17712ea5859c715049c94a4fc9293557caf04592e2e657949135282504a49392ae528975dc2e2594b7a4a505690b7aee5653f57cb72d40af9762ac7118a4b84f85447115150c870a0abe584545150295512fa4b97359587057d7d314a1aee13220c48897048aa250c87017643ae6a195118c484106a294a25cc559caf374cb)))
(k 8 14 0x4c97125c5582c2b684dabe1652b2bb8ac9825a47357c4da9612e32a564628ab936b4aa29286944e96723425cb48569666285c432a5c58b59d3f2d2a8832640aee06f60c558ad2cc24cb58ab4fd6d51455c12ec1860d9317c3064ba9655d774d4bf0a5a4a15a16712ec5a4aa882ce25cb6b4a2e456a8a4682345696d62c52c2b59753cb98468468ad64c0bc96a92926a5aee1752a25c8ad51c14a59aae9a99e0a49595dc438316319462d4970be8c55dc204628be84397159d5125d450bd812ea7977694598bbaf621d452342d643821cad59c08729ecb91ab2aa2679766e8b7)))))))
(vacT 132)))))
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
(up
(br 172
(br 91
(k 9 16 0x4845a90d5ac28abb96f4942da26cc5862d6d6356f37c5bc67886af23565bcb4824d575343a5514940b4a7a86ade6f89e858d694944fd1508a93f26c679be16349450c5dc22c4db469fa2a7796aaf820d0d2be34a5d4832925d4b98238832ea5eb7213621a9fb2a27eaf9121123a411237c74a1a3189290d1beaf94a3165cc4596312557c4188f33c4345a4a884356f2cc5293f3a44fcef0b383a88716957d0d5bc8f9be5f86c8514791d231c6c8a388f84da36136a39722926c9be59837c728f236446c65cdf57c7494a04a9726f85dcb18f2728d933cab50443492828d6f3942d4a081635a4bb91249a4a778c98b48b355caf855886b26b794d1291565354737d37059859aee32c67a4a5041123046790606c896c596315607758c518ab33cb3030469460b1a5858b2c6b797e6f850d1528a14a454b50a2aee13a2245998e928598a50478a558c9f9b2a09d287814547c9508fa8a57ca520c47846cba96919c7b92617b20cba95f15f2de9281e52517b2be8d85445c5694945ccafa3644a9a32e23c332ab9512d23c9661452d2a688d95729a21ab496f18c5594a2f65bcb985bc832be929824d85ccb39475a427a5356d34aab819e6face0b5a8a435c755c830d2aaea486855729a24a2156957c32ea290d29aba90e06648d55d3d16f50406f902cc8791ee46ccf51427a0cf32e9eb325d4d2aae09b495510b88b319e8d8d296737e6ad73515850bd9514f4a28c697328a5050f1990ccaf6a0975435930b297b4f4a283dcb69729283dd3d0b2985214c6a8286ad2157544235452ea24abd826d573dcb4a9ac583dcb7829a448a53bc598cf0528b991268c9b1727ba3643d450afad28680cf664c596f5045bd3729ab49570e505348926c1de4194a2acf7515255dcfb)
(br 119
(k 9 17 0xa109294729a50a9657c4fc52c9f9692c45c9f64d853cb5941284e30a292514a24a294bca2a5082825d4892844785a48914b4549b2d4c707ba4a53c5dcb493f504514b196927e169294bb93f57c24a45452aee4fd4b2d42c45a9e26585dce32fc21c839411e205294d22a5883dd2526e6094222a5a9be08b14f52ca09420bbabe8a96a71816b2845ad7955ce32fc9f05c93609f90e14a5a48a9ee4d8a32d4282a58af8afa2a5a9c608753c92843a8228a58cb493f03dd7727e4388aae2a595f2d420e588b53c4cb04393f062d5f14abc845942ab9c65f8c616a27c4945a97e24a5cc2d4f10a78c5a4a508a396aa5853d572fca31f60b6985454292a28a29ee53d7924a043b167b95728e11524a5e55757cb514d16a53cf10bc9422f2ab97e14b2be929473edb315707daae41d9f04fd152d47d8f70bf41d8b024a7ba96504a114b27a494b51f62fc8766c504788bf5ac8b031c45a2aa78bc97729e0ba2458b494a08a584fad25145dcf72c622c3caf218e23c43b1611631c4fabe8a8a583ca8a5d51f045a969096a0b55149e94f3c416a2c4bba4a7d816a8aaf25f9066789b82aeaf96a14a5dd3727c125285411f61f65c8495413361255dcababe169116929f65a99e2ea0a54942d258ccf14a5aa823c424a4485a89285d54f5dc9494252a6e63853455c63a2aaf9410a689b55c63921063a9e16a53d5f4545e49b85455f2825a4c7494a10224c749455d153a40c5a7e8d96b55cfb2fc93)
(br 77
(k 9 13 0x5a49f8bd824d3f166b691f55c2bc5a8494a1055966a082acb315f454b531c4988913a639570c72d44955110710d22a47cb51ab2de6ad512de5a4c715155d2557cbf15f2a27d9d21163ec14a5a9411f6a28a89074f4f10b991b18c5e8319412e67889f96949486850c8767c10e44892a9a408aba36498c296927e5344fcab90e319f64dc17922c21c57a4a318bb93f06caf2494578c65a85a9252ac28abc94f3c42d24382d2ca96a2aca527ea09960fa11217aa59370a597b5ccab49414b26e49ad223e10e2ad6d294245152d4c73dc2ccaf8b794d086969169494a6a969494207711532eb68831d457c9ba525a827ea595f2d44fca68b13ec5f8112304a117ea582c48faae51cfb12c2d24493f05894a1126093f52c162224a527e454b515723e5f87b89fa1a51c8f9f6cd90e021ad24549f96a2ea2fc27a545693ec8faae14a4fc4fd4b0929622d2304b916927e5a9f67b8c61b24344548716922a166454c726eb78598c122a5351f05296927ea082f6a2a3e2ea869f608d5345ed0d52d4705a4a529a4fc2954112529aa5ada5ecf72acdf)
(br 161
(k 8 16 0x31c24abb9c619721c598c737c2ee4390718e37c3dc18e3dd150f74354f0c71ee6f8638870498cb68432c639062bcf7494a1010257a4a7186789331c65c8705285dc8333d25083083196b9a2a7b96aa581ee31d771a11932ee5a8ab0bbabe2ad8d58c106685472e6ea99e2f418d950cc99d31a6795f32a5a837c748e255ad286831cbbb320bb99ece833da11972f2bbb4aa58106638ab64d510c71be17333c5e9ee177316ce8bb98b664b5063ae655ad292a820cf0b5282718df0a08df38c8759c24c21cdf31c83a1e0bb19ea786793f0cf19619e4fcb55e433c7b8cb5ad4505dad65053d3c413f2e65d90e17721a439ee00e252956cb90e3dca39be05d90e2ad670458f75a41727ba8a5452504fd770b9156c6ad25d50d33cfb)
(br 70
(k 9 14 0xa5a9e17733c1422cccf43d4114117752c3465bca133c142d096f2fd250b493f31aa085dcce98b49453c5a98b4554b1676549e96a504a585dd9f4950f38c2fea798b020ca1196b9a4a1424948fa827b8c68b796950459c584c6aae8780cf65c59b1692a966f887833c5fade17e2cd5731a13f6650f4f4a6819ea5b32929f603dcb6a968aa9e055a8a1852ad214dca59be059b3a6158b0bf1ee4dcbea7a30a8f9f61851855151b50409f15e71a6e33c559410b324226eb488624234a3165fd9d30a5b56952d2554429a5f85351b14d2aca799e0af51c2bc4946714f2824956704e91b24ca8aae41cbf3a40ab2bccb020e92a9650461177093176a69f65f82da508bb90f2cd4129e679ca19609e9f653ca133cf10a78514933eca11760a695e418a094b23c22a479070ee559967b80c5ade418a359cbf11f0b388e15e3b96628ccf05447baaec593e041a1e504b999e47c3eca5a8e05294247c833dcab37d7b10f059d2137c7da9a0df1f62c96116716737c27e4297b2de7d9416345056920e5453d0bdac655c2debb8284cf17e5ed0752c65c59b165ecdf15738c72865caf0a6b56304b19c6395770c29c63a465cb7855a0e72a96b48bd862cbdad221883a96a882cd8b2ce90a4a12529e22ca11a30b32ce9285a8bf99530a929d25f85dc7709f2d627e346615630d1a7ee096aab8c595732e53cb590e7182842fc59b16ab82d4cf59cdf4555f)
(k 9 14 0x2fc494cf020c4549f956508b365c2fc638b30454bf2d2639372ad6f02c47702d5672bc6390618e559422cccf37c50431aa08c7434a681266396f5a52512516a53c116a78c29a32de9297e8a9d227a0ceaee316b7ad292828253d772ce578558b337c2d22d2665574f416f5dd8d0ceaee634c2ad2a099e86824abb96b1dc5e46f96b55c1563b8a590eb781632d4cf55da3454e3055b1a684c2867a7a504f10fb24230aa08494364ab17ea08558bf1467d89e9e2dc83dc6f9f65049090763429a7d8f12828f833c409423ec6f8156a7a2a16908f364ab0af285253dc33a2ac5f98b4950752c1852daa7a2a1ee37d250afb0a638b321c5e8cf5043dc49a6e1854f42852129e18e3652503dc63a9e8a8598d94954b11b504ab0af94b26e53ca091649453c5048b04189d31ca5a4a74857d6714a156454a10c72cc8f9be5f86085f8c119e55821cbf19e5985f54d47c0cf364ab1762fc59850a96929f627a534f11c551))))))
(br 167
(br 82
(k 9 14 0x1e2a887e98516516b634b896749431a6154b17158d0d50448417128455a8a2faa8a964dc17d34a488ab514fb1372fa27ca585f4d09e28f82854d14b5151521a1fa1452ea7d8fd19e508f127c3f48690a8d8a88f147d411e5790a698e1e22d43c45aabe2eea58b295128217128446a9a9b93e29628a7d99e1ee067534df03b94228a7b84a8a69426f91a559b205aabe9089285fa425e54d0bf0fb50c1265f9dea2852d150f11714dca58ab495510a6ac60d95dd4b2a20bf5442ee5f9dea2a82748509650f115637d4d1d2658bf18e2ec5f8bb6342ecc721c2d45f99e162679de38c5f95f5ac3bd71634daabe5a822483284cf3c4342594cf52c59c38ce92fc630b51422fc17e31ca13bc2fc579d24982c8718d21365686f9b255a4a0c6a4ab88b10e3072aee1264494214d28a318ab1642ee6344084db42929d25f88f1422c45699e5c42e22acf718ea8863cbbb32928508e91262ad2152c31c5d8a68494a111e2fc8d136558749269ba2a0c714b19e2ad475dc63a8618e2fcfd0bb26c0bf18cdf0633dc8909b17e74a820c71562d5430559ee4da4a86ad210e0d0aae7da8a5445b4bd9751fa31a2dabaa9a0870509de678ab52c9ba8a8d87e94d48549)
(br 73
(k 9 16 0xe3074a420c20e523c74a4ab497d074a4a47d412fc0bf5ec77a4a9b8a28bc94946cfb026cbb3ec578ab142141364a4857ce94941d2b4a425f8be137296a283f45da361ee31c778fd5154129205d9367b85d89f04d9712d45e95f31c2ce4189b1de684af97e92ad20a49fa2ed4123e5a42821cab497e2be9ba4aa69120772ae4682056113631d510d93f429a24243b0e55c639de2422a216916a485672bc684b8aa25a4b09d2909791715f42d292b423b8584812e2684204d089b1fa5c90ec38484a89d26397eaf855857ca89d23f4bf02e5870fd55cbf15e71a9615f2a25f8a88fd15e7184d850aa27b82fce91693525e4a10a89425e4fd02185c443284bf1623c9de9ba2a169292468a897e055a965783f450855ad2439372fce31f660854477aae0ef2d55f0284875dcab815aa8a2a142929ee1255a4a49caa588694715f46c106a18ab12521a509ee11b524e5031d2557c5f9dea085dd750bb8853bc1c4428b929a46a8a47c50d0d3eccf)
(k 9 14 0x24a1723641dcb391a5dca1a8212521a242494d0aae31d690cf504bf1152ceaf823c51a820ab33d453ec28a3f5410bb1be0c692ad21760a13bc5c4a121c2e2a89567b8a89692fd4b0a30458832fc5d93e169544ab4dd1506fa4260815a2928d8b92d2a299e17126ebc87b8ef5a42fc559691791a43bce9545155f428a7d8664a8942678ab494494bf1f6b4832e68569494a4abe17a2fc2ec868f75a5415ac5d12105198e2bc22ab08a6ad209b60d711492c49f14d11a22aa89569b82ac5189b05599e26d1f514fb07e93e10ea2826c875a420c11aa290d2accf505470b68b6a3e4354114b1375152529213e2fc5c432c57c5f8b52ec32c5d8df65c2fcafad64385a8a10cb3bc6f8748a12ce5f8c692ad226e176d091f28e15f1c63bcbf26e15f17e5e4bb28e78b6660c2ec7e8a0826d5f1de5f85dad29083bd69494bc9e20bf15aa29f6d98af8fd242c190e1411e21622ec57a928d8a087b8ef0bb2fc50ad292857c2ed690d0abe5a46d2fd2118d4d0bb0284872ee7795138c37c718c717618e1c61c45a49b09b60c872c2bd8b92a20b39165dad22d4116748df484632fd5f0c7028c8731ca104d81ccef13643b0623e2da544e318cbf52c0df1c6b49790be98d57c5e54d22c32e6f936d98bb1712a21873bd7960c07b90626d692f2638578a338c3bc4d97e2d4874dd150bf0a117e458a89492422fc2d2929e23ec830fb0284ef11ea58fb17e458a5946c183bd25072a8623477a821462a2b38b4aae5f8494c71162a2b3abe1767dad60518fa22d4b06fabe2faa596a020d69494a13c42b4508a30a89e2b38bd8a88ef5a478aae5f88d90d3ec6333c81)))
(br 162
(br 125
(k 9 20 0x224ad2ec5445697e2cc59cab8bc8bbad25c54311a678504ad06953f5dcbf2d27781de74ae25b459cb986f8bf26c77af22ee2967781567b9772e2a6936b494a16a0be5d8b385bc9b5dcbf14d2ee27e29aab97e498b31510499de544bf09b37c5990e0508b55e41eebbad2a182c255cb495a4988b16a7795133c8105c53f2d2a88a88b533c2865dc46976286679ee0ad17e498a33bd6b0c5977224504b909b5a42f662cb4893306a68cf17114158429a4a97130ab49127787b8890895a421cb305aac26785e4b4af617b5a4ab9eea69020891ab0b319ecc9691445a4bcade0f733cb962d732dc1065dc55c870cf16d21c6644e8e55dcad0875ccb70518b75cc409fa01c43c89d2ec87156b38b750d0f02957d55c176c18cf1661852f6d097d55c24c559eeb589faca17e17e534beada2ae7e8cf14d0b9126678a317e778346be8d20a69eeb98f22e4b75e452c6c85ecb9b662e61932dd8326c16eb993762c5b45b85c8ab3dc2dcef5dd650dbb161b92dc7785e455b822f262d9933d775ad4105357b2ac0cf5dc5b98b714d097d18cb585b4bb9935b4bf9972ce2b8cb9675d424cd096b62cd917b3a45b85b96b525f10df1fa3bc1165dcef33c2cec59772ddd70a529a0b51562dc8b33da309b0df4fc598a588d33cb95c42dc2dd851472fa3654d0499672fc51cdf4fc51c0b597d2355724d8b1562ca2d65d48921ccf5451b026c812fc614ba9991ee5bc614409ad584a496e03c90e0ab9ee5b8ef17ebb83c5952cec2af208755d492941be558a48bbaca2245dd831565b85c90e5988d9992da05f46755c933bc19c498cc9792925d4df2dc316ab84497b51d5133c2dc51cbeaa20bf166409b236e6ac3f477b4e2dcb282e64d9762e65b8ab3dd795351f)
(br 160
(k 9 14 0x5a4cf8748df033d8b0bbad2b69ca32e7495a5b837c813f431c57824cc73a46f8c28a505d8da29455a9a7b8728df14d3dc8d1772ce3dc31c7b9363656d039912599be39453426cbf3a417c678b30b337cad18b07ba9a2cd7b32eb98678558bf664d92dc18b664891720f12245c95a12a2dc58cc5967664d9544584b68b8843929674b6ad22ee2d628d731772fd3f0b698f342c185f9261832fcb75346845b8508bf2ee1062fd635accf0a596a20c16d52cb993715c4dd8b0b520ca10bb8932fc0ae5f96e7494a77a4a0ef17e9f85f99e17317130aa58e55b42f2225770c753467ac62ac6394a534678b9171364372b899930a44aa2508e099908d16e39471840a96d08b9ad624c58ca596a7799e1569f8252778af28455a9a3e8a585b48d33c5f84689b0cf28e5b9be0b12dce52cc30a17e9faa20c75dc5f93f3bce946c5dcb098502e4df1eeb29852c2468b996710261472ada30a1b21b2a68ab1991d2c2ace30a33d4754420c0b528ccf29aa58534a52ee1472ee5199eb99de1d21a12e46c9be0c62045285799e5a8294e512937cbf2dd1f)
(br 146
(k 9 12 0x749365b40caac2b3a9a5c5510812e22debb8df1772e67296e20e31c5ad770c7126508b89d27783bcd2aee14a5ec332529833bd691831425e4498bb8f763c1ab1eecead252a9a1de0f72ee6c95616d5e42947b8ef7745b5cd6645b4bd89339569285a152c5a45f8a893e1633bc5b90e2a22dcab08d2d215aa88bb9690e92942f25f96963cef05a4a537c2c6c18933bcb75c42d2778b08729ab5a57b0a50af24c5b8ab14217ed588d5454d4dc664b182cd7738c5a4e509d0b558c2d2b69ca0448b35cda53a4b706face16b3a4c70498e51beb196ea1a1e0578f75a4cb0af1572c21022954d3dc18e418bf58c9b0dc9715a426c2bc568c7136b490218d2c2ca89b36551062d4d20cb985aca69ee2bccb0498b497168455a9a1692e66849b294c70ce9a15a46c97933d430b99025ac2d6b994b21c4f82d2bbb0624cbf05296b3dc534b4926638a8852cb117e45862dab32ebb971177294b5ad25e4830bf24ccf3bcf1)
(k 9 13 0x2dcb396f2523bc5794720e0a520e779962dabe971454839ee508498cf20e5fa9616538c7b859462d4d2fcef4dc2e65d8fd1de51c2c6294ef484f102fcef24278831c27c468ab2a2658438ab13e5ccbb1752c667a0e0e92dc16f3a4c71c61e267a863f50f1f56b02bd9952c4dc9f8578ad43cb71710c752d431692864dce308d15e1492356d17150c2e2a196d5e426d3716e7b88385f50714a5a49b17d171252b59691711a514a33c56a52bca86788909492e25acbe860d610c718f72cc1ae22c64199e60cb6822ca35940c6528678790bb9ee319065b5715e54b060c499b212622ce95c40bf16e74ae2525951630831572c65ba2a16e21ca55e5371b92fa30a5c4b1b2a5ad693bcb50ab0ab1fa17d2e2a497929585047c59b42b694333c2ac9497903b9b24a4a153416eb79631612e2b3ad21de2d22d2545711692a2a6942236172a891a17e2d2468b485a48d60c75046b162d252ae228ea696e1365a422a2cd475445b8594a8a2acb81b5692f27e8545492d226c17c4d9b2529569b819ecc92955cb38418b3044966568679975ccb70b31562e6664670b3156b19fa2f22c65c8ba8e55a54343cdf))))
(br 177
(br 160
(k 9 17 0x26ec58c39675b418ea186f8718e50b737c6394ab48b48e516f37c57c59d4338cb305f452a86b386f96e67a7a0df0d959caf86c9675b48d17d30e21c1d24998ea18728e90e91be224811b25ba9a1b2142055b42b79666f8cc8891022ac2acd938cfd1af2de62c2adb705cb1a0cf2de6f8ef62d710778e56642f24ddab6357708916619926e62c9b36456862d373bd830598bb116a188d2be3165e495634d49952e26649305dd792ce5f8cf1be2f633261ccaa867b8c60b29716643166bd712be5dd8d06f97e43d9578c3a47b9265bbae2ce1c65445345997750c7790e3063647784fd832ee2b8932dc2e6748b096d156478658658ab20c579427bb1e0b495e30e59cbf1773bc6f85d8af3dc8105e4b69436f5872ce10632c5d9ee5289f8c68bc92a654cc8bc98d09b31a748956f438da32945b450c7789b286545992da448e96f4d18b9204870b396131c5f9790639e21c61d263a860f131c5f93618731cef6f45b4448b32e4252a693f68c9303a58d294394b30cab3257c948675b72be44849966b4815c4997ea68b996d2c29f96ed98675691de2d233c6c8c69de5b81d2388b75a4678ef31c33c5b850cb0ad2c38ab3dc332635652c21debcaeeb5a4a1421fa3947494a0bf38c6f8b716d394b302cc3b9562fd290a116e4697733c156598a1057cd09771dc2944998e509b2a6a3619d5a437c890c69692bc639d22f618e2ee31d5f5a4224b79be2d22d2b69ee4d81c65295e1ca678679be18d2d221e2a8ab38c6f90e16924c558df31c1622948315e2d63925a4cc94a33cb53dd4305790e2ac5dcb397e0428c71e44d94a2cc17e438b3224df3f50d)
(br 146
(k 9 16 0x1573946f97705a474aca2d23a5955453705dcabb2ab492914d3a450cdf43c2d2a68169594ab4dc5954b0679b231c33c63ae219e31c6ca9a78aa206a5292a25a48d0df26cab0bf0bb3a46f8c62d22a25a45f9423a4234e324d5f04d9e21be3c4770f13dd430e91be252544748df0c5ad21362acdf2d55f065ad213d2be50c932de748a194d37d0f17132a126ab82ad952e2a8a6e5bbae14326eb48b498726ea88bc9510869be2d4908b15a5650614f15441212c5b55a54d1991e232a2be3c49b0f132a31d435a52905793f18eb489f86c8c7544f116943c5453705a55f2a25f9b92d22c55f15e7185a9ee26e77aca05f8c73c5510f13643c4382788bd21ede85da42b4a9a17f57cb08b696167c296638bf26c52c5a4f150d2924c1834fd6927a18718eb4a8609b5a426c639e211a9baa20a196abc82ccbf54418757ca88ef2fc879430479de50caf9872d569594544508f12c211e294704176294f1485b508f1beb0ad2a690213f2aeca977047ac2a6872a5219d1beb486faa25e45a829ac69ca37c5aa52af84a55706f8e9235514dc196b4831c933a420cdf43cb76cc2f64a54d071ada9f8635615441de5a4871690ab544f752c1bea68abada1d237cb7286878093534ef1870895a4bd957544bf0f714d2a250c87156659e2c783bd5716518e5c5510ef15127aca9291691691de38d712d55f16d16957ca1a1e0694ca99d57d3f0658cf4a5435a4b083bcc120e33c675691690cf55c6c8c7655513c56b)
(k 8 13 0x2be5f838cbf196b48779fa19e2dc12683afac3a962dd6517d1fa2dc65aa25f877833cef454a11e29082fcfd4a43f4b694313d3c4a88a88a8abe1074f4a89e245ad62860ef16ea1a2a05c9faa5aca16957c2967b93616938cfd2ca94850d952d618d17a5ac86afab48c69992d26c4b70499d2be8748d92d22d246ad6af831c678e343d435c433cb4830eafb325a4a50e92dc5a431ab497157d6b4a53d2d416716e26cb0ad216e5a4b0a1e09b5a41fa5ba6ea8a2a14a2dc8685b8b896a0a55a50d57c1b2a88a89711835a4b74dc19e60cb705c96e0b7364a55c41562b4b70398896346385b8719652ac852956943d3d14305aaca16a29a5fabe2be52d690598ab4f4a6a1e4dca502ac5fa1aaf90f5ac14d2cc56a1e4dcb74a4df)))
(br 182
(br 125
(k 8 14 0x59d515340b73bcfd06dcb7af65b8f752451cd90b72e51b2d20b79cab480913f4bf5dcd9172878a38a6971544a0855c5297e2ae4fc9b147294b28c129ac38d996b18d685732824285285099e18760c6797ed1833d7d5bd491710c398f534bd8294df17e39ad287a7a17e13f294df16e02fc5babe52b6663c136558b751d690a5b1a16eb497286818b55d511e42dc2dcef13632a534830e5332435a10ef0bf38c14d26cb73dc678a21672ee694ceb66386c782ae5b9ca16460cc7a9a5dca5b16584868d2d08c78b714a3165dd4d17760d416f460caf826c52b8a2825458f65452cafb42b7ad22d2046926d0a9633206855710e46b32b09694fc1ee2dd8d0b75a5410b719e19e26c8104399e56aa25c8518bd17617e2ed4d0bb2942cc2aea68bb8369369f97e498bb8a50f726cab0abb3e2ae5458b05a4205994fc935dccf36525)
(k 9 16 0x9e8294b5a7e2d29293d2bca48929493bc10d2ceb5a7e2d22e25a53f4945c53d2926f81296cd791791beaba9a1993425f4b8a2a9e8bc8c5886ad67185e4d1a525a8558bcb061a12dd6f37c2e21de948d92f2c6894b4a92a7e14d02256f2ceca902a894d37c5aa2a434342af8d099d01c694b66bb89b55cb0a7e0c75bc64ccdaae59d511290df5854d495692fc0c397120e3dd7d0a11563dd4d4546faf22d431660c5fad25e41992d4df126295650b315634abc8a10a11262ac33c55b321be2ac5fa1ab4b429294952c52c19ea49ca0d903bc6d4a416e409b2afb1a1caa582955f1876145e85f9972041852946d0d0b8ec596f57c8137c38665d5f6ccc7b0e1832d42045e9429f9de0ab1425e8559431b4f70b717272ad206d3641e43948f1a72de2bcb32ce5f831c810ef1cab48b91b250aa2928ba8c99855440d93dc3bc5ecdf2fc1b231cbbb66684a15d4a8a9a1772d421cbf1790a3024d3f21cbf09331ca13bcfd0bf0ef1b114a2cc8d2845c9ca8d89f91b0584bb9472d450ad2061d775a5474a4af043aee46cbf0bc94713652d3f09f94b2e58d05f89b1e45c865d4716157d87081060c795ccb729659c17226caf0b913655a8ede8af98305bac2b996714b2c233a4da8e9fad26f84a4ab1422e60b996a3c88958433c5c84d8b76dc5782bc9b28427e4d956a3ad27b85b8bf17272a1aa082b42dcb31962fc2dcb950416e5c82dc8114b0b74fcbf10d31665ccf5a5250ba94b60c5e4a09292d2b78cf0bf28652cab0b49291412962dcab5bca68b58ab04fad2102bc9292b44f4a59412e4cf20c18e27c5b94b60c4f4a585b8568b91b255a824a56f0b70be679666f827d790892d4cf88d1710b894a6fa7a52c55cb3a9a0b7b42b48d90b31772c252c43b3e468b8a86928372448bd5a450cb903890e5682be535b314b2de534b0aee3b9673654138d0f))
(br 146
(k 9 15 0x3dce95954b0728f75a41b55a4931ee74a9a07732c5f8f750430aa582bcf117162cc296153461415e9b96132e3dd695049b0365a55a417e4a4e54fc5a557094aae057b564fce90de92633c658bb3943ecf75a432a60c57ace674c5ad27281e56918b5045a4a08ab2ece91eebda9a5b8224fb028c4389316aa08499e2bc8332694bf2d24989b1467da7e0679f6b085b893376316d285faf2b4aae07b8cf27e4087d94ab281124398319e1eeb2828c4f8bf60c67b42408b284199e4a4a55a54b0f1282142b4861c3cad2594d693f1692ae4fc9309b8bf106352c38fb5a4a56cc24c71b1e0e92ae5f82943cad27d96ea69de0ce98d5a45a4d298d5059b09f9b12feb496160c1615a53f06b57952c9faca1ad2aebc92105798718c7298b20cc389f2ec584c599d13e9fad2a6861c61cbb1ca65d6918d18d34a6744f9615a53f505b30c68d28f15842e44f8ef5a53f027c86b42ea97b0e31853a56552c61433c778b88cf6ac2cce55a44a436477b1a1e238c5c87893e3bd694fd4116930e6756931abd9852f230e1d2c6aca2ca5e5a31791d238c7793e1693a477a42a6926027c65af2a683bd290af3a541634908534b290d2e26858d0e9182f08908909d75343bc6399d0e91c624caf505ab0ceaf2535871a138262c434685c15e53f5a4a50365610434bf684b88558cb39417ebc98b3bd694fc55cb485f9de2f269490824c5db72b49d23ed4d0d90364e91dec6a7e29a33c598578bb18e7485e9b21ca3169f98713e77ad2a096eaf827d8d18705d98e4fc57b4215e33cb78ab18221c6394a1de07899d71c77b0e639262dc24ccb8ce94a15e1f6678ab6843dcd08438c733a3dca54a54b5a438c1c63b8c752c5e43dd41041b320836656952cb519916e08733c5b84985c8db9932ec8716e7bad27daca1792caa59711e250433c638f716e0cf3ec2ec5989f0871a433c7b90661c8106384195e788679f6498b76cd6953543)
(k 8 13 0xb71e25240c39de3a54b0e951d650ab9432962fd65014aaf94b28e71ad286a5215e4a4b8a925a94d1f603ecb92dc778cf07182347d1f677aca7e83ecd92f218d364d497930aafa9a8d85b8294e957c69c5281cab4af64682c22b4afad2748d92dd4d0534bf18e2dcd90791121652ea1e457ad2408a69b2719fa87814a2d27195e14a224cf18e2f217eb4936af824d5f1765697328eb481795a5a551cf70cf0791225585c9f67296e2ca2faa396f31ac382845595e718fb0cf3942dc33ca11610ceb2aa39732d4f75a54314708d9475e451c655875a4790bf224fd43541))))))))
(vacT 102))))))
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
(vacF 165)
(up
(br 90
(br 159
(br 156
(k 8 12 0x1612da59ccf0cb2745dc4398b2ce598654b698d27c4b8872ce6f85f84b90716421abcaeeb185b8ba8b9444eb02dd7517918a59c5bada46ccb0873166f8cf3d4099594bb16e21a176b684996e6a8c18b38bf1de4385d9831de318b084796359423cb1ada0d58be868cd825a36bb9631fcb732c312604bbaf22c262869d77366b38abac625c439165dc32a625791d4252bc8c50c588765c8f2dc62c21cc59aa35a5caceb6834a2dcb3b169483d58b2e53d0cb1792e42e45f85b9060e21fc4b9962e635666cc19a72fc8b21d0d33d09)
(br 148
(k 8 12 0x1aa604668ca25423c4c99e5984caf218b306c09beda8264cf3d51d63419e1aa5fb0a18d1d2c09723321d936a4c8605b5304b59672f2da90d3558d47439acb832c629ea18a5cb0a18d68ccd9971d62ae65d9f5e5755646345642dc839d6baac20694cfa12c2ab2065a12d2ac2037dc76246bc869676651d5d53d189212149304658d519ac68166a49a547447421c5b9d6304c6a3a295896042340ee4383c8892dccb4240bf11ecc8891426a99ae081b32cd992c2ba862cbab32584cd0c499684a7a0d519a5f8e31a70cb12ed196106693e25cb38cb8cb21d8d3026f972524b38a14745c85ca1a2f4354b099a054b8a4358d2c2c082a42cecc94ac49791522f2cc90e8e8f519933475aea31a62c6259718d2dcb38d399f32ef385e8a9161312c28c17341d633443487604605616cc30462c6a8d2983009896650933d6d)
(k 9 15 0x14a0bc97e33d99199016667b3266aee655131613ad652b22c2664bc8b0825ccb355770c38469d25f8264b719ab0b661021025658d062cbf196478cf0cb065aee67902b789d0bc84591e5f85f85d96e33ccb3556d42408735471a92b699544c7a8b92c2187584ac8ac9d63d466b4a05cb2a58cac99a2da24c304e30d51726f8b283556d30adc8b28b31728882dd8710716ec5ac266a26435990435951aa3051319a2e41c64345ca26c485c889b32b0aea062c81584ac97e2c20ee3181ab2ed8930eb090d0bf5bc87065561434b732c624435590b70759c733ed2b1262d6133d094f432e59cbbb161c643581062d77755091ad1ab1572ce65d8b665a50d297933d6d0c59792ceda81becb97762c36ac599b2d6b3b32016ece96738dd533c674cd2543146aa1ac685b8435a365c346c68d1b2eb6832c678e3435795d416e06fb1ada965302668c499eb785e59d16d0b75e5090caaf219e6556d6642cc5d8cb0a18a121c2fc2dccb5e46f8ca16e5dc565796740891424399e6556d634d5044cd997ec68eab021792fc1665e58119a67aee28662cc48a10d51827e83166acd9b2ec68d5aee182654b1604b738d49011eb78b933c66a120c12645c82e599043b8e67d0d625754f51d)))
(br 131
(k 8 14 0xeb1365b98e0cf71461467cbb98121c634c293a0cf67cc0af29a8e28f55f46ac7aaca0b10c317632c81704728cf5b54919f2da5845b45f4a130a50c749cb644c29953366c4ccbce4398b0c5b1208f142678cb64432c668c3585a5023c8333c659ea9e866867cd19ad5d4cf04c80ad2657d3948f33c658c70614b9332baa2218b6641b11322b4cf19684afa0a9644c18c88c897ac28372dab5eccaea94a7ab18758c198d061c8f2dd650cf97933d7d0cf13a0a52c57931d091793d442421c664c3ada30c21c638f517230cb332c728c58c702fa47b3e5d4873160beb3e478568a531c94b4a848639290639754a4c318b1665cac60c323c59cb91631675d5293d4cf4f539)
(br 194
(k 8 14 0x6e43025d4c359c66835432d6718e335872c6b2859d7b18217932e3a8355972857556425c0ea38cc131c6e433270cdf9aaac9611592e4302df9d6065972434ccada5942e6b799716d163316b299ec082c630ccf63559425574d40c3136638cb30452831db9132678b988f8a121c4e9ca31665433ceb1b95859547c35463a6a5f4871c93622fa564e526a4e9790ccafa7aa1219a88aae18e0df18e18e67ada564c319a067afa033c8f1c57d31cc10c3afa4e9ea0cc982ac82dcd5161316c3861adeb286a8b68c72fe608ab92e2b267afa84a42a48639290624a15b4362c8b2a438c899931262da51912522124b8334aca220b7ba66bd910c317315a30ca131694a125b86690d19d1d2304c88d790d4a50931d631990cd3acac86656343419acc837ce5624316b68cc99a655492b289835e43463b22304871bf37235e4359158d0955d3d)
(br 187
(br 164
(k 8 13 0x179204cb16d33c19eb299a34617e6582fc8718e61afa2da634264ad0890732fc529865b8634cf05fa268486a84a4cf19e4258d32a6abaa19d32a6a86099e5b8ca8c6b0e424cd47433a634ca98130c13ac6a3a1815bd094d434e6bc72b1a424166498f510930d7b1095cc1fa664c0b0e1c633c17e498cf1eac6982394634bca12d9afaab8284599aa32a2521824256f33d6d08499561c354b70408b161ccd5942f65bcc39091866a8528e93341863d4c13023028499ebea422123a4424d51ea1091aabc89d1eac585b4c305daca84ac20a51eacc8c597914a848848c3355d5068d6d302484c31d619e0cb25c758cf6cc498c304397913a6184b8cf24cbf14a84afa38d39)
(k 9 17 0x21ac0a12c88cc98b181634b7ab2ea82646dcd1ab28e8b0986322605092dc718848bc852929304848e55b41aabc861b16b282f2315290cf1ca8fada1aa585650cf0ad31249a1a5b8366cc9873168f8e48ca9b15e4b988f99d30d630b18e53168f9d61960bf644b698b2f2498949862f26bcc5aca84afa38c35435acc9a53aa59c71b3267d2912921a34a52b1a394cbada33210d664c5b5621ac688f867a1a5b8e34d431acd9a31ab31a31d7f10d0c319633d1f2dccb8e35d465cd586456310d1d259ddb19768db302fccf1aa3a5090d51d2304729724989499f32e1aa394cb8cf434332635cd346346b09975d4c35f5594e435618e33d7b5640d56accbaea6045d45d8cd584354b38c399ab2a424d462cd38ac96d2ea6a8baa360d52fc18124c6190e25ccf434332bc97531c196d98c30c88cb6cc6958b63412ed9b2e088b3232cc3b66bcafa1961756acc59832fc1997058d3066385f50d2da0fe30c3545c92e31d7533d670c70c713e869c69ca9e0b69352cae599619a638bb067ccf0da92a2ea9496e2ea35a0cf6746d5752551d0e3434474869091a35fc5d4ef24cc75644245bc718c75e431a638b75653558c1915d4cf06096f31c5d4cf5841aab1834666ccf99eda9975d55948543))
(br 117
(k 9 14 0x1812da594cb18e05097d23ccf0b6996c38b296d16d10e594e519e5b86196531d4906191e674a1830d290312b6b9630ccb18b33c8f2dc1864798b31d3d0b719e69c23a63ab20c716ec0863af29a86645caea05bade478c74245d529025c63b32bfab21721096c416eccaea948be8678e35d5916bd3d0cc8332ba99e8498ea7ac60849ead98729096bc5e4c08d7823cc119922ccf222c686cccf0c1212d7afa0a91022259917b60465c67a12caa3a0873042de47a1215923ce55b4332b08cc9750b78d999e47a12ce8cb8bab3a03d50933c5dada212b7b16e58425611895940cc91e67a12be869d99322948b918e32e644b09891a7112cc91e678c49c6bab5e9e833a62d816645bcc5a922eaac85bcb719631c11e6396f31667a122da5d4316c88cc8b95b581072b16a48cdac28fa6aab823cb718d2b213d23cbca522e4cf1791722dcb39be2fa59c654c09592c62f259d751e42fa4d9826385f82e49730c438b69632fa0e555cb392e65822c9703165cb02b297908712eb68b1afaab96733c5f4b387a8b6ab258c186a79675d4791752da59cc131d1f0b096e10e618438ab97e0c54a4b7059db32ec2dd8331ccb0409596ccc58ab836879102498976bc12e5f8ad2ae12e15925d6718d2ca5e55723d6104788b55c5f4b392e5c816e47a7a05491e25d6d55d290b38e21670ea548b702597920c358e2568b90a49061acc531ccf42539)
(k 9 15 0xb09650b2a4217931d3504b97e12e59cdf1c62ce5f4136c18932ce38d7526a63a72a780c7634b2a123d53952433260c31c71b22212b284e48496e272424c75f5634f432e0df6d45f46398ac6a3a3d4302848a4a3a9a84d5813223d42fab182e49331c65a129c8898f51993128e9094f5571351754840265754746690618e2ceba9635952104198e9aa9e14a3046642dc25c5bb32bea52034e4c8c125c1e4b75f509084baa36a2047198e1ea424b75d5914f41a75f581524196848be9950478f516e3158d30416e5e48f4251d0305812928e8a496532211e58cc596e84a6a04a4638b926424c8f15a84afa1096443628e8cca1294aea0438bb5d51d163116848f52dd3d55c31c644be93d1795949aaae040b6abe8d51c631c38d0d18d2fa22218d5e4b18871fc62aea4d4b9122a78f506cd7d2650d21c21c7712e17958c2dc8723c5e4cc9b321cc59635f49a86cd792c6b29261b35ccb28cc9655e45f4b2ac645867c871913326e42dd2958c366d28c185cb66438d8855c8f06b25d9158d7d19f0d996e59da558417e408b90dcb6647aca9e8c58f50d516b3664790ea48258bc9260e26e4c48c49b959d7509710d31669c931969a8cf98902c8fe234624c524c65cc197632d7d53d094e4cf))))))
(br 159
(br 210
(k 8 13 0x27433c62d514749c84f4949ca2521424399e8485e4b69811292f2bba4a0c5ac215a719734f5131292ca0b693d5d5292ca60862cbc985564b299a0bb19ec5aa28eaae2523eebb8a94a4a89611295b52510d17731633cb6a72594a8a1244c11a6080d525cc11c6335855642f26a8b39c62a5512ca8eb1a054ada5dd292220e34f51323a4e4fd0c1a3a534346bc8cc98918a68ca513e69d51474b282b4c495921c32cb70caaa2624544c4a0e40a7ab793918b0568951822a53d424152a8a22b08c48594a91825b8164b74749c9c62c21829e88d14214d2f25b4cd0d494a5b462a723945b50920421c14a5d4b68a94e4d11c627227c5483045494a3155733c6b4a4eb)
(br 220
(k 9 13 0xa890917217244c2ce848b933c7195224a252848b78e3172899ca22647430ed488b2ce5450911304292530454a3a424a10b2a124e421a848b93942544288e913234a90594b7254292595732a44a440942668fe0a12cabb951494ac99a0718b9234c11520a961ccd4741422e58516759486a1236b1a18211e729592a22ea3025e47497960461d8d5dc69c6352958d2533405caea678df2a462d8d2ea544b299e172354bb3043bcb999a8e861db30728bc99a49ba630e62cbc97304f982334d51725d824ce519a544609c6898334930564b2a1a4398b0d52cabc85e4c29aab199e84aae1892f2928545252226686a871aca2ce1796558b54438c38d6518531a097166d38ee6aa928e814262d3d2e408d27c4ca925ccd517938d133f441c334728c12dc604b0b5e0b1394614a8b4e08f3953962c334ca965212545790b1109264424ad59c19ac29512723944f49caca4683164397961c16e8e9c62e426423ca92045e45c859ccf23cad09f1c6358f20e30e31fa335852144a8668cb066c875bc71b4eba821c40ade2e4e5284eb)
(br 230
(k 9 14 0x366479252725644748489c8b19521527289d052494a0e252525775cc4099ac68fe58561604a49592a2664cd13d44c2522e58d1653026695147421a4398b09d16d27ab192684aae18d614a89650528c54a56d0a89093124e5952ca9e9d630a23aa49fa109172d38624c09ca658668614c119a23a42466ada948c298b5440cd6146aa3aa4b1a0c1564b68605253341895d4b9a7a8985258d18d334a8a3a062916678304cf08133493425570cd0629be18a5b4cd14d3944fbd229a4f407f2dc9d2b421c5bd07204cb1750c597933cbb8ce2de838544acade4a48769ceb0e30b33343acb686253d44c8e8b699af48a888ea52e987596d038d894f51323a12666b4e7e94224a44c5e51d0e50e532c62a122724a4d08ba985564b68a899a0bcb326695147410225c930629265d8e344c614294508428c599a4599e1812ca7287799a49a12ab88e85ca124e4ba833c71aae41c6b18b2de2a259462b061295d484b0e20e214848c55e44e4b294d2eabb9022722728495a7584a49317916d4a45b4545852f2f48e61515bcb688996d2c6ba8ca96d15129ac59635e5a70bc99a4f9390335852daa497529a4e5773f479)
(k 8 14 0x3525dd9d18a316524a8a3a4a4585251091132122e4719523941731026696616d2b266ac6c68fe2725444f4c6a260b2b6a634c1474314b28354c124d0955c1ab5856504259530ab7983109272b2a7a1094f49c86d4a54a56d3ac185475491131872c65dce3172b29fa1522de2e4e513d4241255dcac96d334898524369822a2548ac99a8e8a49292a284b1a0baa7a545130ba8a4b1a6084a8b92a51d09ea1a4a50955c32c728ad151654c4a7a5e4b69492045c85b91d38c674b68668a918abaa527582928e9aa23a718668eb0c6a928ea527e84748499619a0daba98233442466ada948314cea3aa888487192932a3146aa3aa494d6344942ea9e90d44c182544cf1591754a4cd4744a50955c33429a42866d6f33216e718e6f489e8ad1512ea1514f4e5204cb1750c5a3a62484aa25345d48485caa29eb4e7589e8a6a522263348eaa230a33460c2cc62b1a8e96d524fd7d4a1))))
(br 156
(br 132
(k 8 12 0x55cad14f2c655ca507f3149a98d2f2595572a459cbb1670da0935f4b393d31c314b293d18d4d5573042ae5685955729414f1fd672ec53c2f2ab9162ae6195214f61c29eb3af60b39bec68da2ca4f557049afa63982d0886a6a6950d2946283f88692925ccb09313a2ecd563469459cbe93abd98b30652497182294b38354935f4c716d31a21a5b59b2fa054aca8f8be94a34e62ccf30c2945e4c599e2ca728c724d575dc1726584f49a9526784e8bb0fe25c19c2a47f33c62b1a17630c176c39962742e44e9cabd85453518a09b27cb199663a0e2fa4a421cab83f91e08f2ce3f96e618694651720205ab2f460b4ab089e9792da9482f46bcbb9671956511f2941724b8ad3957d32c15a618468428ad1ca478c55842a45f4a52da1ca2a45e8c52c65e5754a46bc4f4a526a14a4d5792e4cf0c50c71ac10e638b760c0b959c3592e2ddab37ceb)
(k 9 16 0x2422ee59c8f98e38c31c71b225b42ce6a8704b387731c6aa3e1aa31659c8f98ec88e3534274bd825c72977354fd0c3963654c75f41a15346f86fb1a0935fcc75f418ebe82f631cc15f5a117b0930a938cc7534274638e518b17c24d6707f38c24d7d5dda54340b2b025e424d7d322ab85d567038c875d44d98ea79822ca2f614a4d44f89331d4f1355640b2aae8fac631aa799ed08bc991049afa868ba8e50e52745f4baac6ac8d59751ca23e4349d18b356bca9ebb82742ea4eaf639424cc7565072e44f447d590ad07f2ae5499e062d873568f9aa17514a8f8356aca3e6a8354970ce6893a21a2526795216d55c0d55b49716d294fd159434e55dc1fa55ce50cf18b0b7644e54a42f45291e11eab8ad0fe728a919519612e55c3f9ca4eafa19555c5b8ab83c9fa4b9aa0df15227437c678f29484b89d2c6564d50b3b561526ad632da33d7d4841ab5d4c39be27425c5485dcb38fe2dce50b73224eaf686a9a0a69752a4ac8975ec7ea0e61810a22d4d34402a94a1ca5892e1fcab986116304356ba9a211a152be99e34a2cc4396708f55ce558418a33c728d28e51751cad48394c35f57753418b3954d2daaba52061b165b55717d3162c6305575e4b91752da58c58d9507927cc747c0f2529751771572f63c8c12eabc8b31570ac981674bc8df6ac55d8b72c1725f5791c615738cd5b163165d5cb18c2ced28d28b332a62d3d2f2167182528bcaea3956d66c32a5b53d1ca594ba831d952da53c31d516942da6056512a3945eafac1a2218619e19e5b867aee94815ad58b3b225f5752cab08b18d18b1b7e258ba96d2ce0795b5bf66cc7484eb))
(br 168
(br 131
(k 8 14 0x2046544e8d21ca5ca2617232c4e8c54243441724e9968e862c691252ea534be93a6685f426489ac21723066ab9e3382ce5c9962126a92e23a2c22ec49a26c38c19cf0c19aa4b88e91361c5b1090a10a12ce5c9960bb2e4cf19a3fb1a18b2e46196302ccbcade30c8f08d2a4608d12ccbcac22c65c89a97d15a30c9d44c1b3615a731a5e43945cac619635462d91275095ec11e275130b90c493a2e4d105e57f6e44c85e5352e4d5474fd0d119a26c848a49a32f22f28890911d29a6149ab164e89e96526a30cb900a697961c813349f10ed98196e192e13e2646444692ee7830c4c91e1ca3346290213a46b0ec1818243aca2547297918a535ab584068b3a314c5b121361bc598594cd19643902c18c58b30ba94262c2f2d1985316d299172462d6118ae58274d11522ca66986b79d60b3294848eb09b3661364c826d831768e9590bb3ac9f04d858cb297268a3a1723550924cc7)
(br 166
(k 6 10 0xcd0d298569c5ecc35642a45f4c299a09d30d590585a92a4b1b7e33cd58b08c7654d4b120c5b4e59cc7564eb4845f426454ac21c62742f2b0b6e5b85f4e355d13)
(br 194
(k 8 13 0xd5332b289d32a4c863b12312618d48bc98913a18e27499294eb06a89d30cd299a04bb4e30cd55645841264b8c4b5e6cda71870b931d630c719a2e45ec275570b931da75652517531a2ea3f410e3545c9fa31cd294aa78cd0528b92a431cc11670b962cca95962460468c63b2a2e4ad05c99e60c973ad110318d22945c8c323ccf13a2ec30c2b48712ec38c58658cd30e4785c93a13a30466ac20a9624e32dc1823344b92672c1963348f1669eaae8983545c89d69c604b19952cab7831d3d62c624d3858ccaaf662d5724231d7d06189374c31c4e8b969cb097d6ccc59760c76dd8325c23c4e8b90314992b23c98e75855cc4b8a2fa5bd910b19325c8d533d09)
(k 9 15 0x1722a453cc59631723f82e5135ec29453cc596342461a4212e1912a466b1a484bd96e0a9172928b0a421862c290a3a1aa5850959c2e408f62cbb19a8e864461861afa478b91aa84aae2ca31a6452517d0a517292825cd518e3352153c1267e838cfd2dc5f4624bea7aaba263025fcc181524398e16b2ed5718118e35831d812fe60c9772c18e55d3515718e54863a92568478e3033d8b306478e3172b28c72ea18e62b128e98221216742423d1329438c608ad0d998b164df0e318e658888ad15712e8993e8e82c231da7474c50e09790bfafa584bc9966451d191191584a795948575064581111212b3b0630267434a5486690234a56b161612ce31ca92928e831c66b1690825cc71022e5096cc0a915a40a3a040952b0a422e4c35943146182e4cf69c62ccd868cbdb3a62d0955c3822e59b0c560cc598e9a81723189f6cc30c2123148158426a84972678719bf0872b438cd5b3632a3229a97515a6258331c38c5c84e8b930c1963f86f9c6c496e0cab72b0858583336c4823a54909172b0986b381a52cac5b665d99b1b318618684817b79cd2b6647ac22e4cf05d45f58b6cccda2271aaed7837cbc8baa225c8694c5979172679ab58421c5d48e911212d282645caca4d4628ca1792945bc604c88ceaf2d3aea3149a8378bf884b2262da75947931c175284598c55bcb70a51720b960d3514f302d396f2c2675751a533ab2a224842de584e5644c49754f4628c5a6a18ab2a120d2b1669d6f18a17f356675650c113a9a97558430426462d652ea439c616338e62c8718a63a3ac38b286758709ab025e58b2ec5e469446ac26785958b5bd5772ceb))))
(br 144
(k 9 14 0xa53042c6294c133c6f8bb8c11d630e3346ad77182438204cd27c089334c5aee6149331c16764461cb18cd5e47494a06b126608cf2ce25d09354494bd818a31a5089d17630d773541a72fec29771d63c98ebaab219a1ab2f65d56733c30e6684e8a923a424970871822a46699ec28c38ba85dace848c3181335770b3aca0cf645753ad6108f89b17613a4998e352564508bd8d4b0ed2a1a1d22ce5d55935425233ca903c95916ed59be11e32c284d50928a519c658ac9aad593a61858494b0e30430ed49810bd982ac8c38c389b30529159060af6634c0a52dc8ca0305a930252a521a761cbd9811a1302b19d22c61b5294c2982acafa0c313abe8b18bd957564d50c3b5269462858cc098a61d6d4a4a1334175564c30caa3e5fcd58acace18765466b164e8c08be9522f6acac23160cf69c971ab0851826697f05090a304cf5dc1963f8cf2dd290b1b7e61c11ee098b6ac5d42b2d999b6541c15f5912ce30ec5b564383566558747c61d8b27cc73ad4d062d855b42dec2a3a30e2ee18b425873541c1335775bd650c0987294639952ca0acb0a6555714f23ac39aa16d61461d655bc59430eb2b4217b2dc30d5711f61d85235cd0cd0ca8d52dec68c396f6151d0ca8c561c618c38c13354d0654cd23ac383357705999a18284b0e6a8c7066aeeb7acadc861d6d2de16d3162756f04756f3045b59930e94b0a65409361d4f0352c3b1aa782757b5654d069d6f614077615876351d354a10ea99969cbd86699916118130ea6b2a4a85dcc5af65bc62c8e9c161c5bcc3b4e1d24f97b5dca6b5609d0cd186c3a9aca8c38da8c33346fb0e5bda716f32cbdb0a5286ad590d9aee30a5dda71968e85e5850935dd09354346bb8335770f0aee84af621234e5fd850d5bb67057761d655f549)
(br 171
(br 154
(k 7 11 0x5b4dc831a5d51f3055901e5590d5684a6ada8f8b93947e986181116608fd08f09d172c09ca758564332c298b0bb5258d07598b0665736e50d33d813042cc6a8b93f51d0274a16042d65b4c0b322d662cbbade1aa4998225c316b79d60eb5bc5bc6a8b68b5b222a50d21cc596333d09)
(k 9 15 0x18b2848994a2e666861973088af675862ceb1822cc6d4cd44d7d0c3aee33c355090c130e27469cc51091826ab1a18d0cf18a849996bc634424424c3b4e32db32e6bbafa1123ac678479771d684b2a17968c61c14ac69820c1334fd18b2fa84bd22de1113f4849aa212678c397319e3bc61cc3335a70c117d14284996c2a3a19e22633c18a889423160df61465a3a46b1a1876346782a5b914216669d99444cd0c10c1226294758cd2845e45dcc2b4ecc9fa31616662c62c6799a295a73945bc11f3048d19e6a86798a13a19ed38eb0be93a2845699672a12b6862cc89ca2ea0932e6bb96d1dcc086199e3165cce53341752a4cf18a316644529ca758da8608734a95d4771b117b3162a4c891e2fa644549662f6629ca898c08c09594a405e5771422a5296342da948e3605b90395734a5a5335250ba9520a5694c09653950d5345ecbe8529655bc5db9661c5657b2fa758c58176b996562d6d16d2fa5cd1368433aac8dca2618b1d22cd734458505d96f16b38d130c29996951d2c61a52c63325982f49b285293342c6d794d058daf042a26868c36443d06691d2da948f22de30c5d8758c3095474cf1132c62e4669c650952ba8332c599a3365b4bd96f0c4b4a5bcccb16758c28c5b322cc665490e31a2c4a2658cfd066ab236229ac897d0529c6d28949660692c4668b915233a584c4aea30a684644be9a96bd99054b120c1152528cd4a4acb4a47838c49b12564a144c2eaa698514a564614b9434e50479ca6141656bc1cabea1a678eb0caae61af33c75afa21ac298779c870668c1322c28eb0cca5215a2ca5d4b90d7aea948d7a1ac899eb18b28eb0a51fc294618eb5bcdf4253d))
(k 9 14 0x35433d850cb159302459770ac98b23c4e96e2ee33a4e94231d351771622ee508bb8668cf2f2838fe0b713a9a8c504391e274e53ac63ada35216e618bbb065cc674d1838672a3ed490e0e547c628c75b4c5831cc537d65094b4a33a62c6391e1ca159312d29752dca1023c37d8b3ac6257b2dc2ea695a92fa334c761430ae08e90759752847490e31c624bd8564cb3ac63b4a83a7a0c730ac084b8304b91d66384b8c75e53503055944c6386386357d30c18ec099a92869cbbb122faac8c74340b7634c10c6aee728bd83164b8fe728728df2f67e9863225ec2dcc11fa32262c5645292e2dce53ac61c61d8124ac697530216e3f8d4b0e31d7f1815b420e3166346597b2dc638feb999a94a9a2f60cf5d5af1ca2cac584b907083afabd8728d399e7591e4342ca614c19752d624d7d31c2947e8cd0e917b1d6728c70e536284afa0c7334664fd5b43f4759a709741c1522e479109644c706a5a5322bd8fd2cc1af3526cd0734ebd8335073f4a108498e86aea948614c70c741c1a720ed2af67282fac298e17d674eb425594f563)))))))))))))))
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
(vacF 118)
(brp 136
(vacF 136)
(brp 142
(vacF 142)
(brp 106
(brp 97
(vacF 97)
(brp 137
(up
(br 111
(br 155
(br 49
(k 8 12 0xac93514a5a85bd6957cb397914a7e8bca6a5782bd672dc1352747e95e5f85c85296a1821355e4e30d6578336af9c65b8454608a515f43462ade0a53f4e32fc8306082395e468b717e0529722b42045295e468c98b70b72e45785f2fd8322c13518ab794f2ce1355bc6b64c5bdab0564b3a8a5256f66ca30b51492dcbe9352525a8fa29e2c6afa1a14a3045f8dd3142d2565930ca9352525aaf22ae868cd9652e621a27d933156f0a298a2be1455ccab98a468af96a1455656f0af1620ee5287ad5f0fd28a5a4c55f45d45056328a9ab062188699d18a09c9452be8aafa22a565352d44e4ac8c10b9a8a2c65cd59314dd1ac9b)
(k 9 14 0xb48b28598c55656f0fd55c10626d971572e67e95f72c35665d6913914565d730b48b4ab2cb94d55c424182425975a55f2f6d9838d5f2f60bda8ab085146090657c2ea4246093257d355656f66c5945a54d1612d222c4da8a2ca2f6b4a72282524584b4a8a09b5ecaf81163ead27ea9ad083f59f05258d57c2eab29692bebdb5e29ec9859469d611615357b2be59afa2be1fa16cb318a38c2be08d19cc510c9b29417553ca6a2a1752e54516f4253560c55ccd820cb88a3116ab8ea0b8a1a594baaae94820c45ad25d55f0b4abe17c2585350d18a4685a5732be5a8b19690c69828d97317e43c8b09d13e0b32348b15d8316719b0a297566cd98a2b26b39871b355cb19067196e0b31360b29852beb19661664db960c3aae5995f6cc534534a498a2c69a97b6ac6b0cf966059af6585452be0994d4af8dd5659b5bc66c3f5670b758c6cc5b88ab36af9c615e2fc5b85a49eabe26a1ad631870a15bc358be0b55a4bd84d4b518a2c435ac6d79360a688e628bf35e1bf2fc5f22c2ea3945d45a8e567d691873be2c2d395f1a12cad795f70c2c257d9f14929a57daf74c534b09a777c6b5ec5147e8424c515ebd95f30eb383f4af9350432944d886a12a0835e69c6b5ec4d8b7515631bf2920e508d4257b1fa4d5455bcb360c6f))
(br 110
(k 8 14 0xb508693608696a305734d55916953c4fc26d4127a4d55f02cd3d57c28c5f857d832cc26c358a318d410a353c1835f54f02fd8b136afa7a09b1429c9090b5212af85a8b6a725a44d899434bf3f54109b04d96a2fd391469a90ec383f4af8c614504692228423477564cf0a28b533ca513f1bc8307e90e5181412346b0c1a8ab78ee18a1092721b45791a3b99e59ace16f17e53c872f606796f5a433cb7ab2a28c184199e9c98a0b7a8a534a093230653cb7ad209513226c4fb069c9fa0b313ec18cf2de0cf5145bd755642e6c18b999e9ca6a638366598a3136a293d0831369c96f1392be564b782ead9a7e2d29e8ac8cc9092e6b8a8a025afa564b99329cb2e5349f0b98b98d65bc9b0bf136af8b48638bf4e4fd21d57)
(br 135
(k 8 14 0x63a1a0cf65d6b2ce32e16b18c4f8b33f413ecb98a2dd574e42f6638b996e32e1160c5b8e4199e1a14a43656965cb757c2de3b8718b30e62186311615d9727c61414ab29953f4bd97e28c18c4188b2dd574f432e5d4cf1975a43f5670cf0b316e59d8506c96e167294fd1675d432e2ccb761d6957c06f60cb305fb0e59c63837966b4820cb72ce67ac6a080ee59ace0b599e60cb78264b358cc74d413e5c81bd572cc5f8518c1966639fa067ace166b198e55cc50812e660c59812241b2e2e6ba841ac66796ea2871d8318358cb9841860c6f16e0a116e25906b198e1cf15f1327e8c52cc08114a4198a67ace0bc9fa5f89f15a2cc628b755d4d)
(k 9 14 0x53c5249489b1fa438ac8fd29a0b7ada4d90e638b789b16f2e2364b99fa315570116b99fa0408e622cb3136db98760c1ccb59490868a5182b5b6e61c60d3f05350d2b55738cb70166aca7a5249f4a49a8b794a59c4f49f95726c27ec395e09fb0e7189e9351594549f936318cf13d1974fc9f1dc5bcb399709ab2e4f81425293565c524455355bc2b29e94926a35936438b496327e2144fc4f8a493f0fa27e4f49114a418a493d1594fc7338c4f49b2dc27e5a54908b1420551b2c19669e8524e318c4f49f82d28d88613f10c8b60c22a2b53d29e7190e2d221411b5a4baa9a458a693627e1fa2d459058d69534a48a69492b262d3f1cc4fc6338cb708116e0b494a9ead62fa5ac22ac596b5e429a27ac3b665ad0d18c5ad6f55cbf57c04dad2868a50afac65982747310a2c64d82cd632d257c8b6dc26c4fd790d904a8ae5b966c38b189b31d8302be3b94a5a4fd10d146272514b194a16957d4d0a2b0618c57d871469f96e718c185ad8331ccb8b195f2365b8a296359c36421c5b96751459b26063b0665c9b1872ce468af81ccaf94a7196e1622da5b85b85bb0659cb316716760c1025b89f57c4394a7ead20b6902294166c18295696acfd31caf85a4b396338cb753408757d8702eacdb2eaf96306c96d2cca289b60ca696e0ba902364b759d3f028d6731a46828c850914e46c96e020caf23545041ac6564b6a729a99e50838d691834fc4d438d0d0d6318204e30d62cc51ace26a14221a2849b65c35811acb9066790e2d226c4f86b19e6385ccaf94a1451cc27a434afad2c18e62be3184356b2ce57d2929428a18d83063106afa7e718154429061065cca333cb72d541))))
(br 113
(br 154
(k 8 12 0xa3b32a7a8a58c10ea78b54e42f2ba85bac6af82d6acaee87831a615632deac94916f22a05ab1a60ac62e260c308d905a8fa578bf16eb1a2a535455e451458ca2942079142bc82d47eaf25c56308a8d58a1535790bc971454a69d2a295ea7a6e1b22b2364a519e0cf2ee5b8bca6e1772945b8cc9127e8d958c2dc6c81565a95ea3985051c992bcdd14716e32e07d11a55a8e578326bc8c1b32a396a67a8a05a96333cb70438b914a5f83c9ab16a678b717958d774e541)
(br 126
(k 9 14 0x156af8a6855a82515672ae29a14127aaf95602945d4815054d04c89d1169c97955db313d1695055f2ec8704fd7757c175505775342ec040a7e295952fa9c96aab93e2825242d65a45aa7a5242c621d6903bac653c58d393749fa82c381a24e4dd53406f344dd51464c14ac9860cd58de9fb6a0b10de5282c86f4fc81505670688b527ab485d463c43ad26e8bc8c1ad259d3f5054700c6a294953d6914f4e4a08a094967418c2eaa0b26b382ac50a8a1472ac50a9a304272508a096a52af29b95e0b3ad2524bc8525392d5370b19490b694616a3985d4af96a2ac7d5a458c5249d534890b48b22ac3789b94d2be0a11645886f5a45595e043b062ad6329257c2bca495f1622ac57c55b1a2bebbad2c394a2ce5b460cbbad258ca48b4891102524664a4912af8bb9a306f364ab0a49390a48de6c8a22ea5a43645eada524892853f504b714909ba9ea68af8630bb21c29450a6e1465ac21c5d8a32957750417d2657927a0990dcb2a5aaae1875a421c60c63132be94d53d390b491e5e5491692be58c224528b1a7e5b813aafa7e2d2438631328683b8b710e264592958705aa9214913e5aad2264ba82657958d7750409955cbba9a5245a4bc864cc1a6e9c94953c14abba821fb6a05a44c9a355d7953412a615790bca9eb4a8a08b16ab495f52429a64cb18a14dc16a3b89310e28d69132528cc843ad26e8afa7ec3a828d8b49372be2aeb58a494526424d4f17705957715f2dc914fd41364bf)
(k 9 17 0x13d282c38ee3662ed571152d24f84f4a09763948717913d28227a504a12f2c384558721c0b54f4a69429b8565152d6179454990b58c65aaae5f82944f4a48decf818d3f22a4083048ab0e438534335415a4534a0a7eb385056315927ab48a6a2a9b95e28216a2c6a08a794928243aee14129eb493f59ccf02b2534af53c58c655572ee3265dcb198753cbf5a428e17728e59cb18ee5aad236451cb382bd6732e345691b2a2a820c5aae9e9452d62ce21cd11451b2a0a1e129282d282ae4dcb54f429a66a82c68a694901dc43ac6c39374f40d299532e868ee5a8bb93730e66a82b483b94f05a55726e5aa7a5351557c8d0a28c1a9214961d6d0b1b165e4d189496913a0abb1668d590ad4a5634f4304b4a92af96a28a61cba8ad1672340c62aca527a1672bcab95f454b54dc2c632e4fc529952365b5a51b730e46d7957c2bcc397751c15ea38a3ada57d6115f1562be67a7ab496a057d8d5a53d364274c688682bcad2daa69221a5584b51b29c8b58db93758c18b2e29f8de2ce3a4b8ac2568568569222fa5a8ac889275470a53642ce4fcb596967413a33d472c45698d65c59c51c6cae21672d4d15b545504b7)))
(br 103
(k 8 13 0x4d4ba96d24cd958c5b42da4296e0639065cd634d5450a696e1735b5354e418e8485b4b736442415a8496e11e36ada5f458cad1322f25647d4d54514d26a9c9561674242ce84af62125ecaf0af1632441652da58c91505394d4af9ba16e177326c5a6a17332e2dd591355e418a65c5baca5d4bca72a289a862a8a27228a365355e49902fa62af2565451594e4d10b70b76642cc4d4b6b4e665632ea498ab3642b4b185c9592dcb396d5142da5ed5929a0af1b2b6ace9ca8287811e2cd7b514ac94d086a9e2d653ca6af6bb85bd091292924d453ca4a12bb811a528932daa4883a7a2de9a96aaf89e94d28a1975ad3543ce5)
(br 99
(br 120
(k 8 11 0x1695149eadecd82953760c28a282a6ad227a1baa294d58c1829e868a9a5dd5724c14a9c8b7afa2d258c28c49af617660c24c378812b2102529a29ca9a14f58c156568bc851156be82ad4f534a50ab17d15a2ad0917b3450702543e956848205712d22ad4f3754531428eb49632ae2d2a68b38d91632ea14a51d4f02ac69254d15a42943457d5240bf53c4c94a049ac659c991a283af2a2818558d955a41835157d3742d6a28b184cb0aca82849929210ea7afa528b1a9a9c814abea7205295e5d56751424c588a50588a561c671831260e26e8a52bc374364a50a4b06b398b292438ab29a44aeab481af20e49b06b589b04dad2173665750a55e5a117b052af25cc9b5f563504fd)
(k 9 14 0x17d5ec5942cc615142c6a094f2ae51458ca395729ea69675c458cb3851d951932ce52aca0932fab18b39651675f5452642c659ca3a8255c58d3d0e68fa59ca3a8ab8b3219528e5f4c9a9e0c8b5eb8993534b3a9e089684d15149e80fa498950872948109f126294439420b69265a8b696714f31659ca121c2ea52a9a2da58cab225415a455c2ca5a4b697d58d410a09260ab26e61d6329ec1b3e1a22d45a4b2862cb6ac659c891632ce50a82358b58a698760c156a08d12ed734e451415aa29591492b25aa6e5341672c64495a365410a114129a53c534a097f29e499ba08922a5a8a08a0a1e2d4932dd7b14d0b196b5150f0b5aca171264b48ac96b2ad4529a6e98a1663642b259a7215a1565ad075140b358d0922a17d17d1428a8fa28253cad29aa2a6e2b20a395e60d7329e17d2bd4151428ab59410ab15aa7a726ea6a748364fd0b39472c6598d58b196724d075140bd5dca69262da2c65cd4d60d3914d1fa0bb9b224cb705dc7727ac1a6a1361365984d9120ee9c8d93f5631350b194f2ce4994770451a8a5589c87e94514d4e54114928e51407d2953928a62829eb1a129a89c89ca827e9569b8ac8425632b2498282849662856d1751412ca2d6594930d128253d834e4fd0aca8a2d61422cac1a829ca6a6e837545041d792b2a29a25342cca2939059ace2cea68bc8559b2b19fa0b31b2c185dcc294d224284a68ab2cc932dd4143cf5))
(br 95
(k 9 14 0x1451632365bcab9452e6b8853d35165049ac64ca82514abb3210d5342da9e9453445a85880a521cbb43489505690b498353cb28b296d2fa2d2a7b0e132ab855c6354f21c17d21d6360c5f4b49912824d54d154434629575cd3914f29217d2d4294599a29e8a6a520a494f29abb9075a42de2cc518bb1bd3715914d16341cad14a534559760b3524a29955bc2faa494529a41d835a56d0564b198753d1508f524594a6a52af91a2d65645640bd5bd59424292584ac91ea7a6e29e1492ee84ade58d5f4d43445289ba8a2d42d42aeb294d3453d0b296a53c2d46894f57c2da6894f16ab4a920b559453c2e6c797d126688c18caae65aad29c9fa728be8dd0ac96a264ab85a4ac96a50a7a0af09355c8393226e11cd15342d2bc815eb493f24c24466b422954117955c31aac8cd0838cd16a564811b2478b58be9592d4a11410932b25a85f4b5284689369eabe2be0ea22c5dcbd9574e4d11832f655d4f05d94a3749f814aa7a9a3753717d29a2c6848d141d453141872655f0d15a45c54916b04998322d690be8a55e4b5ae6a2818312657a6e61d690c3b2a5f4bb94d58c32a5346c926aba7214d5dc5d4a2a0e15f2c65f458ca6b2a5a4a292629a51432a5159d41d7916441cb48448992942fa29445b062ec2ea5f5632be498aa16941cd923d413f4f1)
(k 8 13 0x1350b594f4d4c38564c52be535670ab2e661c5aa8e6e8515354e4b486e8c62ac43b0e59ca3a820d91451b25585ccbb14551cb5504b714129a2bc19aa094d57c2bc13a4faae62808b65d4529a30e58d4115c2d4a09765ba1e29a15ea285bac633ea3826a28e5996751459d392bcdd09c8ab0b595751455d3927c41c5296ecb86642dcd9504a69390b72d6a2b0628a4d56f43cf513d26a10e59caf135040ace2b82d53d29a28a4693523d0f3940dd59caf05ad452b2534af41c41c9b14129210f10715eb49576cc3662bc812fac1a9a11e27c4385a45a90e16f21ca141d3d57c16716f156424bca0e5788f5140b9a8ad9a0e53d4d314f1)))))))
(vacT 137)))
(vacT 106))))))))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, false)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
