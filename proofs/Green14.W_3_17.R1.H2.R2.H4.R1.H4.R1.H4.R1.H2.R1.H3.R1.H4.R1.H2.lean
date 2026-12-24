import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(vacF 131)
(brp 156
(vacF 156)
(brp 154
(vacF 154)
(brp 152
(vacF 152)
(brp 162
(vacF 162)
(brp 158
(up (br 180
(br 121
(br 96
(br 125
(k 8 17 0x3446c8538be93e24cd30a51ba5782d65e95f2bc7799214a73827cef16e15e6c827cd92cc294e70b793e42c27cb315963c9f8b59592bcdd06e95e6495610a10a30cb30b31b25783d8b71b557cbe92a25cc315f15e5886c8ac95e4f830c4fab21b25e9220ad344691c42f42bc599ce3450b15708516e22cbe83c92a738a39b25286c85395e1a4529926384d8c30b79a613e638e23242de4f9660d15bcb7027c9134c5983f986c783485ba3a5ac2f4639d206f374b31592d6294b39b22b22f43746914a6495e8d84f82a8b530c24c7789b15639c474af9861a2638564d92765941decb97d1595ade729c3bc34ca704f9a62d49111d2be61b1e38834ca70a731d0b053936648af89b2ccd50a70dd06f07727c4984a96e29cd30bd31c624d92440de698a70fe57c4b8b726c0dd1aa4f8970fe29d3b0538c71bcbd04fabe6c8af9ce342779860b529c748e72949d)
(br 153
(k 8 15 0x2ee2fe0abb86b59de2be5649f35456429d5f3c58968d851af5dc7794b2ae64cb5834d0b1a2bf98e16e2ba57c4e9592f43bc5eb1e18e29cd90aead663cf55bc5bc31e7383bdaf2fe224d355c63d4b0d51ce1ea63abebe83646a95e2fa5c4bbafe2ae0d552d7d63c664558ce8cb70c14e6a95e1aad7ab234213a1c7624f566473c27c65b326c58f0bd98e1a20af5eca7354344f117d0af63c65b86ceabe1930deb3215ee09a963d595bd6707a866cb709d0de63aaeb58df98f0cead6ae9575fc55c55d8f2ba4f8af62c16eb78ab88b0e72d6779723c42d64387785eadeac8acabe15f5acd08af96f5649d041b026498e74815e15ece8e76bd590cb5bd43)
(br 174
(k 9 15 0xb3b3a2f659cb98c49731675ed9d68416a29d432bc0751bc5a95e0af594d092e07512a579ce15928ebf85c96516aaf94e3424f966276564624d084face5cccf20c57a8611a748e18afaca598b297f15f674274e915733a57d6731c15e1eaaface1926854317704595e9f97f2be15957c9f2ccd51832fe2feb999d2ce2bcab6643246043259d5ac1a3605ad2eea38bb96b19d5eda1173302c182bd8104eb022d624cb94ecb6b12b0828ebd89faee32eb99665fc2ee59b5e30215e6389f97f56426ccf17f27ce917f15e60d6746c60c6a86ed891bb675e30c757c30c4f8b909f32c6945dcaf65ce9165276674b30538af78caf8579d21061aa5795f2cd470d4a86166ce8e92be2be9dad60e957c5985c86e8b32b2345af1d2276b39065b8ac8cd95e2daa18e90b998e10a578ab2ccc95bc0b36fc2bc2aee783788b6bccf6842e57f1af2fe6496f0b93020b955cb797f344b759409d34c73b422ce6bcaf0c95bd3b0ab98e2e43647385947a8b32e4d12dc39c3d4d50e72743542cc7a9726892615e64abe0698de2bc2bc599cebf8d48d48ceb7e57b2e16e31d5f0d313b1bc5bc5c96e27613b5bc6f6fc1bd9f0d52ae1669dabe06f354648599ba5794e19d0e922c675a965c42c588d529ccf5ad8b)
(br 181
(k 9 16 0x1bca734c2dcc7045bd21725a8d10b93e4cf0a70f933d8f0cf0cf22c24ce705e8d11cc4596e1061b25398eaf80e734d3f11b1e26789f98e0d131c344b708333d6f71c38e678b70f531d5f0f1106336af88e8d30bd3c4afade23a57c788b78f12bee196163ca702f98e0be5b86c8d307316a5b94e12626c45831cf529ccf05b8f904599eafb8e0b93e46445aabe2be3794e0f91aa67b1e16e34c67a3a3545e8b71621aa7c8cd9b534ab294eb7aaec583c416f3e55934c34cb70d139c51cc767429c674c70d32dd5f5fc08731cbe96120cef1ac5bc29cdd0af5641651ea2e46f29c2ad592e66a85795939c46cb786857f5645fd3f3441a2bf8b994eb085785797205c96a6a8659e2274a709d2dc32c6898eaf9662be2e46395918106395eaf8a50cb2e462c31db52fa2745caae3823e55922c0da5785797a39c32c739de30a5c849857b0a1065e98e18e14aaf84695f2e57116f18e2f6b8ab25a9d215e35215e6dcd6b4a1e5624d4b3a1a2d0ac21ce08b6f45a95e6a89d85cae6674f11a562c2e4684f52761e22bd9d5f430c6d4ce9aaac83442d4be85eb86579aa106b78458b90439a62e56f0689a6bf86a95ec582bd8b07795e62ce18cb5bcab59543)
(k 9 16 0x31c7a9260d5312c7a962dc4eca515f5844eca58c796f1b35fd471e209331e67b162163d416e294ccb160c72957767416ac5afeaf8d607893e6997105c8cf29463831ca53d427c638cf24d5f0c72c255cb759c13e398930de0f52dc6a85b9a12e5650e1afe5ec2dc55adea385c8f55c5430624a197227e558c72deb282ad652dc9d87a8499721725babe18146cb08d51e22fe106b79722fe2e2b798e2feafa8e5985991d19923659d710e1a76ab8e196f0b32e55f0d491d63c3e45cca1b42b28d0a760748b363d4b2de59c386c7abeb88de11d3a43a45fcb352cb387c8b10748da2547ca3a1d259cb92daaf82e56550d7d04a8b357cb718b0b731e5bcc58714b9625570c5853ace1ea598de3160b931ec59996243d5a124c3d422cb30e61666396eaf84fcc795f2cc1725b9a150c63d6f5946847c88d9813425b45fcb91f257c3e56f2cc2acb78f150d470302ce8794f15fd472de62cb30f50c597259abe2beb38684a396f3165ca86b89a2d882dc25ccf18eaf820cd0834a36355470833423428d96f5644ecf13161721164d89f16e0cf62ca718e5fd5f1ac28e5647898b2de5c89dac219e6aa8627619e31c126c48d92fa4eca71b55c55f13b031cb737e4ed892fa13a5897157c36a7899b5bd5911d624474a71a2528f516f5655f27617f57d470638739a6afafa1c357d716746b02c4c751c3255f0b909d57d890c72be1dec08af972b887389f1c109f614c719333a382b7ae2ac9d22de5845c4b91e215e6a8be8be9e2336e1ab21de0d56bcaf2fe9da865a83553b0cdade3c4be93b5642d4398f118e2b24e89da16af82bebf9593c416aac98e46c14a5e87795e17aab8cb5bc57c64ac2748d08438d51993c46bccfafaac8beac25bd4330da3)))))
(br 120
(br 160
(k 8 14 0x15e59cc59990d90d91d2664af0d52759d0d0ace342c586cd1d352ce9a615e1725e85988f29d9f1991a6af86a8d32bc3545e8489a2d09021932864e8df9af2be5ccb30d0966bf8afb3a498b98c997f0ad674cb0b50b9274d917333a689fea58316d9b3205cb4accaee60c32c254d516d3442447497a27413b196469a218e2e66992a5cb42b088e833dad6a42bc2e4679a6af83dc3dda9584b35ac1d25784a97216616a65822cb319e31cb90cb1725682e4cb345b9022db92e4bd1bd0b318564cb92da6c85982e5436f4c996d5cd470678a19963326c82f5b334431c6588d9a2664b321459c2f44aa862d62e68d9992cc1649d3542bc698558952e46145e966568c287f3a42f46887f8bb99eb58bbabe1cf66cb599f32665d850cdb0a197614ccb26b38679af1675dc59d8519965d7304f8b579c1a2599ee42d7f67559)
(k 9 16 0xb305848d2ccb9046ac2c085999d57c34c7ba76059a8e5c95f302b88638468afb161164ed432e425ca38a3a3634c6753f2f41724b97106492eac95a0a71b2b78b89aab793b23c35e6aa8e2de1fcc2947063a8eb89d21811d25f54758432c0e66748f2bc33c63a7eaf829d1b15eab86e5470bdb86ac86aafa08b6e4ceae2a196a0bd50c4ecad13b5fc276bf9d21d2af822d1d05eade17a57d7d56457c57a7650d9d0ceabeb084f8d1276ab986d18b88b88479b212a5c8e951c6b4b8abe1433dd7d0d92be2be5e8afafa3326853b08d0b357d7130c57c2e5a13065c4604234488dfada08b214b9276598cc8d31cea1a8e68b620d357c2be0bd344274c315ace8688b931dc72fe0d337a6794e358d4833d8151c14e6786c8e72d4568d15646a49d8d493f6755f19d276c591e17f6041b2276688c9b86ceab206796a34559116b982d4af1972e44ed5939c23cbf8a758422c62d3b27eaf9661162d4192458b50b5196c28fe17b4fcbd0ff11633c618ac8812bc4fcbd6cc17a6a45aabe55c2d55967422c30da92b22b25a8d488d51d713a4704b882ccd53523486c92217122c3649513f19e5e89d9a25c8578a70d497a5c4d50d53445fcc32ee13f6a4e7565435ac32c18632d8f674364658d35fc27469aae18f32c66c2744a8ad1a2bb834d6f31e5e84f96f59d9d2862de2ce4faaeac863d595ac3a4cc9670c795a0d930c9d67433a63dd309b14e2e4cb053b3ac882b59d27cd357d33))
(br 108
(br 179
(k 8 16 0x2b29d9770af2b2c7862d8957c15e5bcd2ab2a0815e575891aa2de99ab25dc32638ec4ab271421431c68b127fa82266c795605787f8af16f37a4fd6f2bc67b86aeb365dcc7825cc9ade99ab238a1ad574f52661a25291d15d5655f0624598c76d4326bbb32ac8da96e5844758b18b18b2dcf50f50f72d4197565bd1ea4e9fea0b3a31e332bb86c53b0af1fe15ed7abac49830c78578f516a15e8eb3a6a8bf9fe1a23ed8b2c2af86745c8698cbb8657cd557418970d8f2be99ab215e33257c5797207a89f67d9915e5585984fb32102332ac84a8792ccaf17f62c1995647ab3aaf9aa18b166316d2bcab0824c0ce5c94e275990812bccb82e4b51562dcf73fd416cc6a463c5bd5918f57d331bf26668833ac78b3564fb05795f2cc474de864cb92cc36662d5f3d49319b0b962cb719337a3d4ff50571)
(br 91
(k 9 14 0x8e855d1d29c13ab7a6609d1fe34ca757c5847f9330cca6652863abe3d4d11b31565c4b585fc5355c2deab94eb5965282ce87a9890f56755f16d0ab2e4c0ac22765c429cd796f504b289d867ad6595570b92c234c595575fc18f2e5710ceae22d49d57c6b62c57d6f15656427e41ac262c2e25cabe3168d9a213a584c30cf04eb3aaf85e89d5bc2747b98b5fd4115f0b9b3a5fd990bd13ab08d997f09d6647bb16ae9661564fc6ecc19a32666bc1c4af5bc5bca096b0b95958b1651832deae93f0af17ab598b073344999fe16f624a39831b73321a2c5a82316b593f15eb0a8610234416cc4857d893d48d032b12244bd0af0d1564a513a1ea2d4564a50bd24413a63a7e1e44e9333fc8d96a6c5652be6896b19b574275335bc3d45bcaf93a63d8b1759d04689134427e688812d414e5e8f9274710998de33208d2e57133a2ac7902e599053abec587a96b1a2b7ae22acd30638ff2de6882d868ade5aa7e0d168ca0a3642820c5aa8e0833456b1892ee60d5d0bbabac58ceabe2da2cc4ea82b091e09993a16a9f8234b911e31c1cc418b52f4af5bc2942b25e96a2b2504af93a7f8624b5189574a0ac20b90b95c55d0b8972a084f96ac58b884093a1b32e55d664e9)
(br 124
(k 7 12 0x3446485ad652ae312afb160f72f4254c78e2324d330c2be4a8688a5204204f72cc29c14e389862cc9d02546c4bd23c4e8e2578998af0cea6659429c57ad6388852ad6f0bd09f19e4d8af9862bc071274c315e324a715f332102274af2ccd507d8d1186528d88fb6a561)
(br 157
(k 8 14 0x2cd5f0b32bc1591c4565892bc2bca19a63dd6f0f71aa5c9990a09892e4c0ac214e2cc5acaf0b31bd6258f14a3258b16f0bd2c21935bcb312a57823d613dccc8fe13e3547f859b1658430c598599ce29d890b597a63c6488f2f48f1f6c49b107d97a7f8e21020815bcb3097254d50fb09557c1c4324d55758b0bd3a417ad6ac257829c810b7ab24f8a198b0af3166a8618af08f3544fade4a9a617216a2e46885bcaf29c2bd8b50c62c5056f0e75acc791e7bb9209f2cc6999909f3dc664664b33163dc62cd329c2d4a08bf94e31659857d6b15f5743dd4123c57cfb2bdb3)
(br 47
(k 9 16 0x2ee5bc2e2d8a8e1716755f1b116a11e29d9d1d215eb291d156538e72cc3fc5bcaf50c2bcfb31605c96a36e7db5ab0812a539a631c23c7d95e2cd5f5ac5fc14eb58e7abe1995dc6655f6b42fe62cb78d2b88af96b2ee2beb7ab2ce8b8b0216f5ac354b7afe3bac58354bd16a3b25bc95316ceacaae86a8cb18b2863a4b90b796a11a7486755f28663cd52d65785dd592d663a66048a8e638ceab22cc1d2ac95e33aaf8c1959057b3acd8d699265c2bece82f6cea8e19d2bcafab26ab8603898e4e9fe33a2feb2b165855d17f1476c4564ccb3a584d10429662e635ebf99746c1fe428d51592bd43159172748d98bfa8e28e6657706aab2af8639fece8598b9306b0a820c7ae2bf96f0ff5dc0ff2d457b3aaf87fa860af31e5dc15ec7adeceab299baa1ce33c6383fc9b2f431cab15f0bd474a716b1fe2d658434d5f0a531c2545e8b918e2c93a15d5943455f19e4d893146b584e9562bc7116563c29caf992c582bd472be0e751c2049fabe688b28ccafe2be5bd9d16562c2bcc587a9aab58b5ac2ae85fd4731615e2fea38ccabed988d8b095e5956b504b30bd18e302ae8638b317a2d56b04f9712e45e85c966a085a94a748648ff28e13e5bcc58cb86a90209d39c932bc2e4ff5043fcc58c58599aa584af0d329d6b0931fe5ad3350c1662949f1563fc34ca711b071274558604bd58457ca52bc0bd5acaf0c8ad64886894a15e3fc214a529cc73edbf0a59661fe51db13160cb96a478e90831565998b1a2b587a84e8f56745bcaf35e16a7484751b0a76645fcdf9af2bcb307fa3a5b4b5b16a082bd5716b564fb0c78af6647f87b83ed6f2bc5bd991fe6bd590ac96b2bd574cd93)
(k 8 13 0x1a2678c72662d65c41fedfaca3663fcb5a82c58595bf0af5ac35e678f712e29c62c9f504b30af0af2d44f9d214a2d60b55bd592bc14a639fe7d8478fb2ca166648afb16cc96f1b75acaf98b6dcc596f18b57cccaba2ee2bab78b7ad657d3367451c5956b18b332c7b6216a51cb5a360ab1aaac9472d63325acc19713fcb78325651fec5a862ba2d657dad0b52d6dcac20d12825acff1592d663c6b0b53a414a34c9f3ec51ca08fb2d6598bb84ccb5282b783454b3fcb58b78fb14b344b593363c8f64c33))))))
(br 138
(k 9 15 0x2b2244638ac8b5ae22d633a5ac294fb51c39d5f31db50c91472bece875ae2b78638e71ba3558b0dd0a73543165a96b33c17217274aae1aa5ad730d52f4c746c276ae86597130c3a4b98cb31c294648d5675990bd0bd2b5331722d4ef1165896a3c8e619d1a59115d2d663cb923c18351c665595742ad6b50c2e4574072299725a9666a82b41a4564ab2f4fb0d51565b5430d52ccdd0348a19726a85a86aad65999618146c558ae8b5b222d44091e2ccb909d91e2bab38ae966ac85aada6a8cf32416a638574d5302648b51863986491218633c9f6cd5d244b50a21aa7c8a50b532429481112e484289d16a29464b3a0ac96a638c319e2ba28ec0992b888e96b09d6043244cc9d56428e4cdb32e42d4a532ce92bc2ba5e82b2408ab2f4dd04797a658ae89d8b562453857ad66481725a99e5742d4cb08f29c5642d45655d50c1025a96b23caf354f70b3ab257418f4cca1ab2bb9470b95ac474568b51921d20bd2baa3992c0b3a1962dc30c474585812c5b30b12ac10ab98d9a7632cb90ac8f21b440827d1d2b2748a38812e4ad0af8cb15eac91d0812e428ed99d25a8568b567417229d3b0429f2578368c5abac08cb3245309d9722d48e85c93315f3ec6187d8b96a4ae8d696a5e8a38b0962c084ccb5972574c90850409f631e5bd332f4ae8b79ba1f230cc90891925aab24a816a74874aba2ee2feae992c095f0d1afe346c986aad60e22742d4c915a74ab216a52c52cbd18b13a63d5f0b13a51d5c4d3)
(br 90
(br 141
(k 7 13 0xd1ab25acae864aca1a62b2324748d519eb992609b3542cccf0a53447494b2cc698c31d631c33aac9d24182ee2ee29d9d20d592ca6497a23a1fc67aae18e27c574eb02359d51cd13d423aab8b592618e2cc574c95944740b35aca09221128eb3a5c45297a1a22d6699eac585c45e91e18f2ee51c5b91e9f96719e0b9879564648b883a88d14c269725985c94e6a8b58b8ab251c0b794768ca096b674b8ab2294bd0910b79476755917255d5d3a4af)
(br 123
(k 7 13 0x5946793b0a539c3fc574c92de15632561172658c48c497259423cbd16517ac5823c911724756134c5b4c08a51262dc50ccb09359db70c792611e659062ce5ac2b2b2ae6599333fc08f32c52906b782ccb093b0b308d23ccb20c999721725742f473ad612e294aea76c59a219e4ec26c5597a04089f62cb91561122ac9b39c1715642f51d23ca19962861921e48b11e2f42b41548e996408b92bcd5)
(k 9 16 0x2b25ac5ad8b18351c5945ad8b55c62c675670ab5acff0cb0cb5645956b28e1653d5575bc1593243c9662e25c80f26a96611e648be10e24ce90499d2368354478f23245c8ac8b90ceab22e4674c0a8eae8478ac922bb9d23d8a52bc6240792cd591226a85c8c082bd9d564488c49722e2354b357415ece873ae25ccab82dd7132c1ecbd5dce9274165624af9a23542feb89d228e625b10af1663a48e95f5ac16b2bdad3125dcafac2057ac2b59770598e92bd470911b53d5650c49223d55f04a97a19210a7495eac83ca3acea7e06258b2ce639612546a8254911ea0a62824a8f210e6491e102254ad0a715e31259ca18c48c962cb092a5c86a8b39721aaa1839cb923c11a4985d14310a126c492a7a85acc70f523c5c85756f624c95c42fa2b49d0f562c11ac48ad2e456423cbd0ef23cbd1a24882b4af20406a2748f2de7a8204578ad274956746a46a49558417c678d108f1b4274999de19611e7390211a5785c89d254530b91de1725782bc23cef2f49105ad6f2fab28b7a8e7a8be9331335bc5bcaf564ab0afab20bb95e3555917a5956f31614709228e4eade29651cab3d41ceac8739eabe85fc5fcb5abec596717d316a1972b8912017caf2beac91d6742bd7105c5590afae26756b6d4c702f55f1b93d48eb3a06491eae84797a2044a95e17a1f6578f50f55ad715bc2bc62462464b026a59d181255610b59aa08f05f2e4af5bc15eb5ac255a7e6985988f1773a411e638b8ade658479333243258b04599209d3244cccb5bc564ab9470c91d24e98e18e3258b6f42f44084e92a29c1e45656719212632ce931c5bc31ce915f12a2ca6399247867859c951895c4c72e42540a72755f6cc64b16011e7ab5eaf94368c35eafa66be8d9947192b09a62be1922f42e4cf3fc312638cf23a1eaafade0bd57d614fceb)))
(k 9 19 0x750d22541a48507a95611e579aa095344b916213f11e6a97a3a43544ecb28b72f43543547a9722c429cdd14c46cb08d51ba2ca3c8594b092e33c3d4d52e42e4b12542f45c862c931652bc971ba559a619e3a40b72e4d32f42f4dd3ac2cc3bc7d8590af1ea598564712b40af2cc4b8d25387a91e6a812a348a7354bd0459aa504479961332ba5ad8b2e4564c90e716e2f45989117216b1926842cc62499972b8b0228eb98c08bb922ceaf616e3ec3f94127c564565411412e4b585ca66659d217a1ea998fb0af504bd16e1de619120f51225e9f23a45647495a2b26484cc5f1411332dc41ace26c778a739c578b714e1f2618ad0c31225e830d813248f0ae962266224bd1333165c823d8b044b165bad633a3d4b996f50417a738b730c538d60b7172ae8c316b4cc24cbf96f0b92bd410c929d4307c8b16a427d1d0dd604474d51927d92a1722c44ecd5099972604c90d53d408930caf1591d25b8a19922ba30cb905b9d2325810d53d5c90748ef55c3a4a38fb2bc5fca38af11e29d3b0b93d5b30d50a70f92bcc96742dc5793332c530498e71812bc4f9d21862bcd50af3241cc4f8474951367c8c91725e85ccb90b5ab26ab2215a1332bcc91332f450cb922456432459cb923c504459d26586a8a08b59aa448469892d65c95d3d57107797a14e14e35b161ea5645655d59c3543bcbd1ce19956573196282574f550cab34c0692cc116479ce65823cbd16e0aeac24a9712e42d65c9922b4d30112698a723cbd15e11e4cc4ccaf32cd53dc23c2f5430e906989f3a4b90cb16e2ccdd0e48c4ae25c98e1720d63a4c71965e81dcb70e931c3fccb0cb16e4799219261aba1ba53813e6997a374658698b917a322638cb57c64a661a62b45c47488f05bae2699722de34cdd09d8e7374c30f531c2e4172b099633a39cc72f5413ac9d))))))
(br 116
(br 96
(br 174
(k 8 14 0x69a762e2618684c32f42e26384eac27384389d2765882cd472d62d651c68d616b41ad2c44e9f50b4c90e7216216c5ad62d664b7e1ce2d6b08c94ec4eda10ceac20871d64e88d62cb76245ac3251b16b0d345c2dc8b90b62c9d10b0c319eb5a1ab8b0230210b0b735ac08c0b3a3656b0ceac29db122364343169db52d09221712342d47793e11a6182ccb890a2741bc618c5ae2469ce2d659c9d83ac8d2dc2745b8df91a16a9d9cec497210a2341d63ec8511a2f419734d1713319d57ceb274234c31892e56f055ceb27c5bcb71732f46184f9ce6385e8698dfb424f8c30c32bc684cf46d59)
(br 90
(k 8 13 0x85a1a1c130ca50c316b09f14aa3b02196afb5a30a19658418ea397d10e7795b14731d6b0595858104e8b248b5a08f2fa2fa10a4796f32d812f4b109d9064cc5f41b2618e72e432ca56142b6d697d0cb1ce529851b413ab79612fa1ce1ce6594a2d66397a0aba168ba1a18524432ca517a4355f62415e778618d93ec738658bd09d36428e789ce28e5acc70cb21a528aa17f45ca58b79931a336278a8e18ec484e90d2fa5288b9471de39d6b604274658be9662941ce3a9861ce4686c93e13e85972b8868c6d05e98eda86397d09f2756f0bd46c6d44fc4f8b79de07b31cfb06198e7397a19d2f430236b46bebaa34615e8d845c9305d39c1ce3897a17abe81c4bd27cc717d2365c80e27398e78b0a3522deb5985382197346bf8cf9c71a36056b6d439d7d0b599b5bc63c57a362de61846cc35f47890b16b39d9d5c559)
(k 9 17 0x1ce2fe6255f0658e757c8584390b10b63d3b0369ce1a332d0b5f4c3039b163c4b097d18f2e422cef1bd0f10cb5f4e734a618868b097122c2ae5c9f285ad60910d693ac08852c45284e97a13e23cf914723a295713ec1d6af82e463abe7390b0ab91632c18e459610f92e4e70cf1ce2f4ef5ac3122450d0c497a658b11ce13667b024784684f9228d851d8131c21ab88bd0bd3e4beb520f934c2ae69a1a0de27d1b10d33c57c6791e2c27381d45890e2f41d45eb4a63a3a16b0a90831d443cf924c0dec790b33c8508689b34c39ccb34a196438aba1609f32cb3234b945c3e427d1b05853b27c4991e39c5b84791b2f42c460c9f0b1166a38b731cfb1572be1635c42deb8abe5f5a90c4ad65f4b8b02027d0b1cebf96b3c4306a5a362aeb78c7a1a0da0da58cad5f406d2f4b11f2b0a3a0ea9524697261b6217a10d31e13abea2e36a31ede97d21ab5b1222e2fa2c2b5b122163ed476b41a632c7593a2bc6182f4c3046a66cc9e20bd32c61afa22e17a0c32f5a30c31a68b93e10a57a3611732c09b214579f61964e93e5ac274e707530cc756415a7897d2c22664e83984393a2b427c9b1ce13a1ce438c931c18e4f89d32d17023c9d39c6184f8af09f30ccb42c57c618d28c927ceb0af09d27c2155908d86d27c23c5d93a2f45b827d1b2bcc909d04f95a2f427c9d324c73ed1d08b93a1260f92b21064cc9334c624cb274e715927c5b8c32e461)))
(br 184
(br 108
(k 9 15 0x14630c2bcb505a9ce0fa2d517186698475170ff30c3fcb546c13e31ca313e2dc57ca545d8933a64c51d731f428624c772d4cb07d04f8fa449a616e2b213e7f8998af2944ccb70a557ccb43c61c1a6afaba37a475410bb97f2dcafa667585fcb52d612e5c8d78972dce70c71ce2bc6a4bd17e294fb2742667f8cf2d61fe26665abe10f2dcd488bab2698af869ad673846d590e71593fcb730c1935dd593ec3ec738cf199052a2e4cd0f32c9f859cc30c33ec65830ccb33d1b08b95e27c738cf34d4b0fb326a3b1e0eb1ce4e83897a1262f46a88b8c4aba5049d0429ce5a873ad65c8c3065972434931333542049d0a1b525a9ce22e678a39a91332e4bd09d2825b82bcb530c550e71863628b88d95f2ce2dd4147415e4e87388d9f65a8c9a661f60b56d4e75ac5fcceaba2e55907396a2828d94a59833d4116730c33a1fec596e15239da90df9fe7dad61fe2d6c38cb8cbb6668d8d0e766428cb5b16a18a08fb64d63)
(br 120
(k 8 13 0x2be2c663d1b0cb17d2bc42d932365a85a8e750c2fea58cb2165791b18658ca196a18634d5f6c40bf42d7f0c7afe618ff1ce216c9a6628e1d624c5dcff32c858b994339c6195f61c63c674af17f39c5fc46cb1b3a2c6c9a3a16367428e8582fe699ce4e87fac663da91f42cc698cb1435cc58d8f0b99feceb7a19e31e42c42d470a93fccb0ff28eb9832c850ea274e72e5410c331e31eb18d48b9302a385e83e84e96a3924596332c22cb19860cb7241f5471472d4af3fc152c79812c46a8c916a5784597a30c1862a4af1a6658c09730c332c5a97e858c595917f30661ccb85cb9221615e598599a6a38a38c72d4714de9b55eda918f1bd2f6f19c917b6046f459859b02a3b7e30e58d7d39d6b)
(br 138
(k 8 17 0xac98b0b59a68d88e9aa1a630c678c733262c2d4b5851c9f1862fc67a361cf2748d98e2d6c5b0218b2fa0c95751b604b1b3a1a63bc678c363c930619aa2d631e474ce8b52eeceaba4e8d5189326469c231eac8316ae93a13a64b028b9a60812d6324b98b5947604779a66382cc9f33c27d0f0b116e2d4af85aad62b26488d98607d2d4c73ecaf16f0ef51c34d6b16b0b794b28e698b7b0e33a6259945c9d0930aeaee5b88b8b551c3bd6b31c1624ccc78a395e3e82dc58a2e708224ef5643bd1d35415e2fcb7a2e15945cb518633d1b32c61c56d1718b0cb6655d18f30c09d31c1aa6983846ab9e4eab213aaf9636d416a6989d2c66057d0e13521c918e70abec5ad631606397d384c593a2d654857d6b3165a9a614acc8e799963cb1b3a2be354c7863d4b2bac5999624e7)
(br 78
(k 9 16 0x6a88797e3ac5d82c4ff13e638698eb07b31c3acbf32411734d0f18e3bc3163269998e2ecff045cb93e42ccd514a31c6497e0ae9fe3125998e2ec51c649d618e5f825d0b14745cb59a6c08778b721e1a65d8599aac792602cce11927f9761922fc77a1e16b020ce128c4d8b51ec2d420458cc98f65cce12ccff0b343c0f64f8c916e7d98e16b2dc57cc499313352d170b5946858c9a8e1aa26645c42c64abaac885842cb71924484f92e3e47d0a386f16b234574812cc1bc2dc450a3574893859d0b32162fe7c87cad610b64d470ac9125bae62fe64c575890b35ac5bb026995e1fe1fe2d4c71332ba75851d813ec2242b28daba05baee7f8ef2d45283ec85b02c49925e819745c7d34c5bc8da821175fca08deb12878af90b10b1fe2c6afa8222c2dc34d0b4cc325772961c2af8c989751c296708b72ccac9a63265283d8b331d176740b36f445cbe8709662dcd36756b0b71663ac778638b1abe7f90b2d451c778eb0bb28e7f8cb9591e316e63d3343c64c87989172858638de9feb5ae615d2d45bc85a662fe5f4b784ba361fe63a2e16631c574ff5ad8132c0e2598998a51413fcbe99619624cbf84cc498f64fcb1ad622e15d3162bd815ac504b59c2282152ae8b516b3859d15d22e4cc5a972624b331c15d6a4be857d5d2d65057f16e638af85aafe4cccb0a91aa166708cb6742dc2b6dea1ec48ac8cb50cbb0ad9261472be62d5d147504c39175fc62c5a933199316ae96e3362e65dd590af332a397d17d62d4302e4f943415e708f91591c25b9a90f92e44fd816d41123e8b55f43e43e55f62d6b34ce7)
(k 9 14 0x166286ae83fcaf504b599e30c57c166a095d3fcaf2de2be2b657d172ba1f59915f61d0f2c665824c52caf17a678574ff18665a362d627e186578578bd46de70e722e5ac45ccf1812b4b317732619d57d6b58cc70bf8fa25c438fa5ac5b8750e1234b90e15f485b7a1bc33c810732dc236de91216e102708cf18627cad11b16b186b791a16642d5d2bc58c11b63c58d8d2e48591a498588e72c642c5bc8d91a2661ce27c858fa3698d10b574cb08b99e39c45cc713e18e658a3ade22e63c4f8c7a8e8d83167398e19eb791b5ac8534c24c5e867d6b0af98b39cb9a7e3265ac24cc4851cb35ace71de2d67d95e2be64d6331c2c6638af32c3fc2ce618c7027d7731cff2bc30c7f97a1862bd8f0624a52bccb46c21605ba16868ef22421c3848d0873244f9663125ad812bc2d624cbf13e10b64caf28e15e5bae626642c42c648b12bc2fd5f0eb2dccb18b0564b32bc2cd8b15f16b62c893545aca1afa2d62b65657f17f0b350caf2be86859947286166b597d2e4e734cb5)))))
(br 173
(k 9 16 0x3c46e42e665afe0cb6b4be992a3835ab0a762767397d0df8f1a36ac8ac8e093b20d893fc34d0b07f96118e34dad2fa46d4768c68c39c1feceb464ed8957c32c3655906cab28d8b08d960c1ce69abe3129d8c4aae0ff32c24d831b21963655f1832be7382d457cb93ac738f14ed8730c2f4b98e705cc9d3fcaf99604eab2658624599fe57c60c6dd93302be9528786391b0c4a3641863b6e57cb505a97e31251c326126c493aac95f32c2b2d298628c57cac9666ca2e2360ff1ce63881274488b934c34ca911d2b2788434b79a61a6638699521de1967f8e73c44507398e738ad1722fc584ef34c21a699521ce2fc39cbd172788c245832415a458a36f4f118e12639cd32366184e8b30ff30cd90b997630c1064e99642c14678822cf130c2f46598e7786793f10d30e498459867380dad684ea1a172434f91522febe9ce10b2fa5499e35a1813c5bd196779a63e86a8f11861862c2698b09661a6be9ce1a65b8788cb1a65f8564619ce63865a2e46c1ce7885fafa8585f8399732ec46cc3078b2630ccb0cb0e731cb33fcb55ac32c6c9871a639c172738ff1b2cc8658d318938a6cafe1e227408b30c439963fd870e1b0e73877c619de69ad60cc9968b877ad6312364ff0e1b120cb214274d9664e7063b3217a7f8f116b5bd9d05a96b22e4eb26aca6617f6b46985bb061ce3028d95768430ece8ce8274ff236c08d330ed68b7899afe61c39cce87f8d3236c09876b5a90831812cc6ccd3266c4830246dbf31c39cd498134da10e70d304e9a62d4e75841ceb098e46cb78638cb3fc8b10b086afe738ff2de5bad62de1667f831265b3209d09d2cd893fc831996dc60c0b9625993ada118961c624342c4ac25bcd34ed5d)
(br 63
(k 9 18 0x2ec2e4af0b99626383e9c23740cf63cbba825ac57cb58b58ff5040f67d95e2c655cc31ce30d5715e32c498f212658d1b27e1963ec6189310a5998e14151c2f49daba57ceb17d19619eaf83e85796333c5296f5043fcdd43ca907f97301bce13fc5b9662f446c931de39cc70fb0c72bcc91332822ba1731732ccff50439d3331c324588c71f4cb05ccff18151d5d1774cc2e67f8b9a8ea0861ccb57c23c5f85841f599574cb4eceb2741ce3ecbb09d99230c658b588f1725db0e186186658ac95f2ec57430ccb4ec73b320b72fa648c30bf3bc738cf0ef0b1584cb13b1de384679725787d8e704f95e3125fce715d32d9931c2ec30cc719633d1b4545bc2f40f60f6324499667f87d98657855d6b58cc72161922c231cbe986778116618b5ac62c6be98e738618be8b198e738739721662eeb19fe42ccb0b98649732ecff17e2ae618a3841ab2658b59591fe1fe638cb2bd1b2d41fe2d49999211631c5ac434c92bcc3058b327388d8ab88dab257cc309d07f98651d1b0b118657a820ceabecc9594cc30c5649d116b58584ce96b266af8b98b90b59523e83e8548b16045c96aa3b0e6582c55f2ee5641669f91b5ac1628d850caf18f46ca917aa099e7886585b8cf50462457cc306193f5755909d236a08678a096e28259a8e759170a305b8a308d32d6b13e3e85db0e1a52bc32c9d5742dc63816e658fa58ca907d2ec3268d85b93a13ec39632e42dc204bb295410b195f2ec2765d95f6242c65dab25a82bcb714114b63d671a957cb188d96311b2c626cb5564c33fc50c2d4a0ab25ac16eb9b1e2b22d45854158c286ac8b0a760af2a4b70ff2c25298673849857cbb27c5285853b2b257cc33ecd9)
(br 41
(br 206
(k 9 15 0xc72cc57a3a428751e20648c231d1d0811f40615acc7186324f12b41760d32bd5d3549108129427c4088d9661aa21e5755924414acc85b9025747d0b5976428204a5186469b22ba57c598af0fb1de16b324ff2ec2ec13b38455caf8fa5d93e2be15f09a44a765b85b8b0847b167096619b5bcc90e15ad170c92b22ed3b0648e145d470229125b95e698a388b8eb2dcd90b72161deb58afb0e0b757c7f8ef0b727c27c6495e1c259aba21e51caf1120c92bc9734c6c8a314a0e12bc7f8a52cd1708785d93eac84f8af3845b8ac90210252a82658204b71592be2b2b59aa0ff204b98af68457c4cd592d6c484289315e64857cac99636427caf5043ac2c65accb1772ba57cb33fc779c26393a16e2366185b8af13e204be8b595f13e788a509f17d2945f5a11c25049d23665868457d8f27cb582cc868bb5ace7078ad615e8d98613a0af274e15f4384738af51c5acdc9890c4aba8689d84e9b213a57b160cb2757d16b16b1f6ab94116f13aae94723cb734c39c46d570beaae6188d886abeae9470aba1a23c51d1b1895751728267830d7d0dd9ceaf9171bb13a55c6ec4289d1bb33d5d042aba59ad63265cc5ccb351c5ad6331ca911b08d2667f8c4ade11ac58f12fa122638618d31471fe6390b1ad39c294ef1641ce698af96331c51d1b1e2548af8dca8e16b2be5ccb18af3fc2bce75650d0c08599c2b595f1b30c957c3bc434e71fe46d6b6241d6c58d48e13fc3856104595e8da8209d8c33bc75ade346386b59733fc3acaf8d315e8683fcaf46d59574b5)
(br 217
(k 9 15 0x3741cc8d85897269834d3b3543fc2ba55d0f32c5745b93309996e6e8b31471fe2aeaf93332ceb0cb9961965d8fb2bc584b72be5ac3bc5058f51caf42ca38c795e57c6250f16b3bccb14710f42c1ac85a2e15e2dcc5a66ab8cc85dac221e2dd0b0bb62d3b34c9d0c309f1865d86a8679767785d8569aa738a38b59766586795f276758b581b58f11227c584ac947604af0ad39c2ed3b05b95e176236a393e659a68a845c5cd5d33c1ce2dd8915d6f452ce715eb599315f0b943cc7aaec58a5870aaebe9a61ce1d6ab9862d633217345c6195d55cc996b2e4cb15f0aba2e2bab595f34c7586998686855cd314717630caf1968d9521662ec578ef15f16675851cef1fe57ccb15f15e61865a360ab96139d8f1471664f873a7e13e5787dabe0af51c999de6996a0b539c578598b50ff1de5885a92e1de548b595e2365849f32c15e13e39d4151c85877a6669822ca91661165799e0a939c25ccb15960459cbeaae2ce5798678833c7395226628e8e96e35a5c85291d2cc07f96eae9575ac2ce57a761a555d1d14b2c24ed8f62421a25cb90912cc0b345d772765aca902cd1730ebb93b27c1896647d2943fcb50b937a615476e42d4548998f11662bac58548b32bcb909f15e13e7fa3a28e46c2bd610a39fee08a930a52a821ce13325c39caf16627cb90b30b5122579aa1862bc599e221e3ac9d09f0fb2bd1b564d9)
(br 228
(k 9 17 0x35a55c0a939c5a8cb5ad8d1931fe65c64cabade19615257a3613ab0b1e141574504f90c92d4a517231e709331472823267c95e3c5ad1c12bad0ae61a171cab8738479a6176d0a760f97158f62c2360a94543849d34d1709d3ec13ae089db5a3e56b0e12d57d0f90b50550b59934ec9d16ad48a55042e6a08f96343e58510d18532c5aafa0a507c859474c92740d3274f930a574b903e88a294a90752e61925296a16a27c5285a95e0b534c7f8d54ec61573245897c45cc739411777145dc73b5a2ee39d9b08da9635ab095763c1c355d170fb58cc3afa2fa32e6151d0e3b42708b511b0d32bc73b52a38b198516363c5bd8b0a1b5a286d0b0e9dbaa065d896f4ea98d0a0b1ada863d971b57557d2a41c2be857869aaec59f22fa204f117717d45ca3a1a18b346548be90d63c51dd52d41e2cb9b505796aa38c7ac2d682fa9d99b31e15e15e5a8f15ad570b551d856e40b530ee08ab94b2c654afa32e51cc78b59476146142bd472d422ebea1adc85f58f17d52c86b1210d2d64e8f110d2d4c9068c579610af64cc951c709896b42d47f862cdfad64ed890b5b1264aba1522ee8684889d96b2755d192295a16043122ae5858f45c0b9152c489d7147f8d690237a6144fb1e9d8739c135a1721f639d8916e1ce678c49feaead631e6e45acc9b5aa38c78474b7274694d694a11d634a9504d9)
(k 8 14 0x34c6c86c98613e3fd3b077a8e584af84fa1e1e23645a9fe65830c93062cb734c7f87f9769d85c8b51e27382a5632ba1e2a38c4abe6585b8c7a8e58cd9184364659432c25ad5d2fa2de5b832cef0b9b424fa8e19351d8f0e3996af9a61b261a2e15f2ec216b99a630c28628e4f9a69d864d4716157ccb13b23a6cb3216a2d61962dd475cc28e779261a632d8f0c9b5a574c49616043ac42c758ae9964e8346c4aba5d8f116a9d9921fe32ea3834d476146155f1a3276c484ed6b3025cd5d10f1f639c77a8628e19751cd364c2bac197d28238eaf94715d24c5756b584af))))
(br 195
(k 9 15 0x1b21767c8d099d4356b0d342c5ac6cb064741d63c439cd92f4384739f2a08eaafa10b1fe302738858ff1ce45834cd6869b42ce8d9302d48cd9811c56745bdad06995e3fda12dd6b02bcb9664d087385dad6c58b59fe1a95acce8ceb12b7a760b32bc2bc7f96b236675bd316276d482d58b0d31ce4e85b95e7082bc5ac9d869b3ad493a1d60af5ccb32e5a15055d078873a1e0bb39d7710f63c63cef069ac23c50b0a93427f87f87398f3c5ad50439d8306b4d31f65787c9ad2fc39cef06cb5a7fad627639d7d58c17f2ecdd18634c3ec71c58cbf39c0d9ac25b88f2d6c79a6578bd08696b0ff3c4878d1b12c7996075a6634d7f0931a6b598f1ad30aa08d1967624d902dc65976d18d30bb10b1d6498b31a630d7f0e71a63ed6b2de9d858ccb0c92c64cc6185a887952658d37941123c49d17634c7d3544881f4cb2a43acb513336430cc96a42dc5e8bb12636422add9862666585e8a542c5f563049a2a64a3a09d2ba0af274b322a6983fd5d2d4324eb3859d57c17d32c5f8e716617332caf4541667382bc604ff1725a84989f15e28c4b8fa659e219628c7d815e3edb9282599ce6c808716e5ab265cccb04ea826c86c8b70a532cb306cb0632cb99932fc3ec27cb513f2dcc93ac3649d885885ae663c77a821f426c6049731e588c92bc568b993e33a46c5c9812a45f46855d24463c4f8bf0c9b52326c795e2fe2d6deae61af2bc5f97f13e9d85497d09f6b5812742dc5f8b315e27cd945c1de2fd7305997e23d3b0d5364fb0ef08d2ba5f4af16f2c25f44f842caf3846d13b2faaf96a2fe2d45cd430b35ace734d47)
(br 206
(br 30
(k 9 15 0x7dad628c9d1e222a8b8b502164eab2b98b35741525f8ae96a152574bb3842b46485796a3c4c30a31661ce8a83bcaf1ce5a8204e718642c274489fe5d85f8204b339c3bcc33c4d50af1e22d6549170788e72a43c43c50f2bd410e70214a92ccaf192ae99e0b59522b4cf1921922d55915a4896a186548e10b53240ff384a31f64e8f616a385150324b52744089116a709fe1526190f2cc2a4cf2bc1927d8cf1d6ab8998999522d60cf17642952598604b3081564204e10574b3384832741d42dc7d30c2ee408a92b4e731c1f464864b0235a68440832581624a093a474574598af16e35a408c911a708b591707d1e246c3aa822e62ccb19ce2361024e9c214133c46c7f8fa384a391a13a15e87820cb198e3e8eb2dc34223458d413c4c32a41fe46ca916a08b3ac81294cb0409ce30c474ff16e15d3fc3124e9ce33d6b0b70a9166c4abe1b945cd68b0ad657ca516108115233c58cb71f43fc8d96347541059b520b52827fb260b33acb751c1332dc7393a0812dc8d05d8b339cb502bd0d16658cb530c204a5564d9)
(br 90
(k 8 14 0x6dcc583fd5d2c2578605175dcc70fa55c528ab9222364fd615ad89042c91794649a957c0f6c08a551c17746c6999258d7d0a5b520bd1f5470a397a434584d929448b7215e18eb191b1a61b25281feb5857a36aeb7aa087f88d1635f42351b1e217734c2de698e195e6a827cd93fc30c64a36ae846c2bc4e8856bc2bc915744994731c46c46cd503ca9d93ab791b34c39cc71642fa738fb0bb3fc18e3c4e713b2ee75830d6f2662245d9fee78b1a7e15e3c51b0eb18e4fd472f428ed18d99a33ac122aea1634630c6996339c64c2dcd32162be73a2e11734c638e71feb5a1aac82bd1b1aa11ac58ff2fa16616b34cd516b037a76c4ade3162d657a363fc6242bdad5855d05784896624d5d31ce1)
(k 9 16 0x1332ec658999172825b85056730c1f56316611a58c6048e8b7ab2d284083eac6234550e70ff3ec851612945ccb1a7e1fe5ac59caf2828d97a18614a999220d085db763765785da164885f91a6a8ac93f2f55d03098e34cc08c30f9102528409aa1635ac9108e90a09f214c09f62b4528c33243255d4544ec0fa5eab23245649d95a06794622cbd15e2cc204ac95ab5859a6615a10269832c43d592f563197085af65e95ea09e228e0d317635abb9c2228a3864b023083ace114aaf834c658c70c71767fad64ec3841a631ce71feb5abe458d68d68e2ad6709a11c70ef2be3fd6b62408a5b865a1615e384e70d515e0ee658bf18e1965e8c208a7fab299831cbb1960812ec39cc71ad32c7cad608131c648d93ec7d0c91c221e324cb0e71c21c251865a661c25989331c1123e4599c26042bc5b8b31f2ac9a60450faac9b28b8365bd0598d371499b5213332c6984593b2be5d8af96e1ce7f99f2de5fd6b17f51caf9660b795e30269ad62feafb5a708a389db8a6485dd1b0b5aee1027398e039ce12ccc7070ad6579aa12222e4ecb58c5abe709a607b1d6c097a0af3165ece130264b4237a196365810bb0b334c2ccc716e7083853b2be64b121d63661bc4596b2cc3bc758638eb70c68caf28c2ec43c2ccbb2bc638eb342b98598cc8b5a1a5d8ab96b10d45caf236336b78cc9172dcd3073873b326a88bade2d67fa66acaba18e34c32c32cd51b531c32cff14746d59039c5cc999fe6a8d95647cb7a0578ac976ae8f935432c5b9b23e86594a0bb15f2dc2c27c95e698579960eb57424cb331ce15049d)))
(k 8 15 0x19630c30c16b354c319e7785745a96630ce709d0af2d6332a39de65a2a2ba7f8ef1862ba6790b2bc1ba4e8bf84ead66a9ce0ae9aa73873ad630c858cf55c3742d6459aa9d87791b32cbb10b1922fc1165499e13a2a42164eaba2ee9984ea826589d8afb324cc4cd590d5504bb43c2fc282196a3ae67f84e8aeaae5b8504ae93a9d86599e11b32cc33ac3ac2c47f9412cc216579862d6216a085a94116b28257a8e0e72a439ca095f2753332c56432c618ac916b599e78825c5a84b93a65833c810cb2e45a94a14a51c5dd331412667596e3ec1aa48858d411f6528b52ec14a5788696e61852c16e9d8c3575891171635ac32d476e430c5b91b2c6a0952057a2e0dea08b5141294e70e72dc2dceb0a533c25c7598614a30cfb2ccd9))))))))
(br 141
(br 117
(k 8 13 0x15916f2865fd6530c0952fcc32ba648b99832ae1962b6c182548f55cc319b064adec5aba336a099e13e5bc5bcb70b72f46c8cb56411d302b796eabb4661c2dd5d055c65ab25a8ce862d656855d33c17a679652dea0aee18756c5cd4117a04eaba708b50ae9965e850ccb17a3ec32c5a973574c95641ba598599bb2a4474b511d0215a1574a9324574b798762d650c39712caad9410cea823ed592c26c9fe1ba598d909f34ca1b6666cc1813e6596634c930b10f52e4684dd0c3a861a6ce97a306152a199234219ea19821c32f632e5dda118c498b09972f6d9966ae8b79772f660c43434d9d61c2c26c9e25a8326a197f0c297f2ccd96e4326dc97a342b2834a2fe5dcb33651d342cea8202cc5b8bf3246397ace8bd87faee5bd651b160cab8d93ed47)
(br 123
(br 108
(k 9 16 0x19661c33c31ea596662c2ccc5a868b8a39f631eb585a8fb16658cbf0fb19e28e2d66785f9aa4d864857a2e14b24c5f99e294cb05c8b54347d9561a250415c312648a51fc4f84f97e8b88b98f13e2fcab0cb8e22fc6894133c14e55ad659849863cb7a8e28e5f96626c14b45c5c87898b344930b32fc1aaa093667824cbf1f61d363cb327c11e33c4f966166a08c396b2fc5ac6796a3ecab0bb96f0d1a96c791e14b24c4d99e65866c9811e2bd173245dc45c8f2865284f8fb09f50427d87051db327c28c28cb98c66487b1872fe5cc9317756462c8e9612951716f28eb59660c0966a38930c917f45d6b18b3fcbf0b1b7e143296498594bba965ccb30af28d170c597e5cd6b0b59665cc5ad63504cf17c09332c23d770c914a2e6bb9668b83368b8df8ab5dcc39967f832c196b99560d162464cb9aee598579828bab2b38595171af2eeac9413362de5dc674b99632dea19673fc2fcd7a8e2c62cc6fd6763c16651c2cdaf5ccc9ab659d170a31bc1bca089b09b68c7d0a30bbac6a0b0e29c1066582c92628c51c9b2d51d0ff11e2cc2fc59ade38ec7ad62861f44786bca39365a86f0b09968b86fd7717751c5854134411ea095633ab595e62cb7)
(br 112
(k 8 16 0xcf0c92a42755d0599526885d8b5959282166ae99e1665bae62c62d4bf0a58d1abac48688c4abab082d45f8c9177344710a32b25dd89189177584b71972feb5ae61522d45656b2b458cac96b2ce6a8325173243daee56452d471615acb52cc2944885b88f0b3124b514117f51c66d770695aca33441665a88b99e28e564d105aab2b595a0519a25a89d12a6a8ae91516a5fb3a1920492d6324b51c43ecb71773465acb091e16e3ecb38b585acb51c4b30a08691b48f34451c5989d0b32d4ad05ca2a374345673558f2bc152c485a96e28e1772ccb715e28cd109d3540b352ca1a2e2ce6895d18b11e2ba59ad65d9ea15a374374b70ad14308f2e4b533c58cbf052cb533c574624b53245f96615a2545f85f88b8b52b4a924565)
(k 9 16 0x51c2f42f56b12609351c2fea3b1e28ebb95927cb30b18b308d24c336acae6b58166c0a8e6fc28d9b2e2182126cdab21665ad773441776bd610519a228658cb597ace81bd2bcd10b1b3a5e8e22eeb0ae6a099e2b216f33cff0ac8b98b303eb3aa5961504cf63c14b234d10cf505470d18ce8ce97aa08d188f14b2c2a096a679875dccb019eb98cb5dc605471730af2cd6b0b31f6344b5b1e8a832d412d61ea5ccc795b2d62d66055d6242bab594718905296665a8238832d472fa5ac50cbd2b4a90579562dcd08c90c916ec487aad60b332d4127436217a7d98b05b9eaa18c58fb28656952b28ae8b98be9662ca5b857a868b8c582bd5d2cd6b063c7f17e2bc68966a39826e85f82e4564bb31631651a2a19e2bac59822d41fe4d8bf274bd0bb0bb0b75ad8b3d451c63cc10cf5ac4882f49b27463cb5b1649850c3e93a1e45c99619e0932d42ed8f07f97eb185a98213629c5f93a5e84e8a73d4434b389d32d1d0bd07d2ee50ccb28e5ac63c2c64d85189b3445656b2f416a3e85647d344cb33cf10cf1f4868b72b2176b385b8cd99e2e61827a8c945d431172ac6311518228245d431cc5049303d93632649a8e17e316b9ad60d12d43446758f0cb0b726c55aeea085fad6b185659b10d0f6a38d78bf84766d4318f2ee565730bf38617ec5ad616a5ac1727f96b19d63d4158ca32bcd5)))
(br 125
(k 9 15 0x28e1567f952182b786984b982c78638ff11d595730304c32dc34c5b860986b7aae0c127e538c716e3fcbd030d834742966199155cae9b345c608b7156bb830c6097d03b9125baaeb5814a5d952a085885b9821825e8c90b730c27e63cc12ad652bc60c564ab1261bf5dc9f0ff64c5dc2eecdab212630d8f0c48c15658359c6cc6494131eb08559935ac1864784d8c32fc2ec5f8c33fc51cc986099337ebb8a3b1e4f82cc9f1fe09f244c78ff2ac528be177186ac8305590b32b2bb98f27d670c71770c359c9f19f13e4782f89f2cec782f8acace30658cc73fc31c7fb26418ac8c10c912663c5dcab13e2f8585770ce86194e60c715641762d559305672bde31bf36655ccd8b3b1260c2bd8f193504b2858cff5ad8b3645bc32e2dc9d05b89f1865849d5bc1ac1acad2a4af056952a385493f24c06195a5793a13a4985941ba5b95a3b85692616e1fe1ba5b8b3986568a52bca92ec2cc5f87f98f17e4982ccd30b08792ccc317e578528b755cb50c30c593e186579472cc0e262ca383895e4a87f9612d4bf364e1)
(br 127
(k 9 18 0x2a59d0b52fc2e6c585c8b331c5f8ac9730a90b1b165aaca5d9260ab2cc1060fa4eb3a1525ccb32ce5d99611e31c31c2d65ccc71bc489663441962344915a54865cbf96f6bc6f0c999eb99660e24185cc492b40a6679722fc5656719d23cb52bc2bc23c1b457a2e15eb388b8fa6585d96116131d8b0af2ce62cbf36428e2ba56d732cc2accb031254aba59aca59c29c578b72ce2ce61851b166c9ba18911729616b26c59aba6a852d171aa6585b8d5344bb0b3864c8f09f56ca38bba866584197262c59caf1712dd170a903bae216e294a932cb52d614732cc49a26c8c98c5b065ccad96b2ce0a962456c624624a95ace11aa5985c55b19d51cd11651660c5b8659ad60e128da316760d5d05d0ad966c48711725a98e7a8c58a391e0fa29c5a996286619670389661661932ccd1855a861b32cd8751ccb2d6196196ce8970b095630cb30972bd410a393e30cbf34424c5e97318612e578ac9410af31e5cd6b2cc56ca094328e32661cb32ce659aa11e0a92f450c4786197e5a8618cb2e653b463460b5093214e2b7e15e6aab2688c785985ab1e1122d4d121458cb9828c9b63c2c6ce98f2ccaf05c8bf1562c65490a6c85597332e23c5dc1f4d16742e65dc0fa42ac6ce952152326b996665a821862ac2fc479462cc33ac9ae662d6b33cf1)
(k 8 17 0x30e5999619d0d12cc9f11a1666a9eaa3830e574f551c3d463ad62d65795613f5dcb598f2dc6785797d30c28215eb59e22dc2dd4719e30cd91473748b9a616e3442e66795a2fc27c5f8ee0dd1dc5f84a99eab828c3c9671265a8890d996b2cc3b93a0cf434a18b596659c5302cc4f966388bf674c496a1726a8a90b90e22249d06b16b22411a318a3ad65995ab888a88a8b096a3c89d0d52e42b4a9254af0cf19309f17c51c5199e28e378d995e5acb396613a3165996e2ce302a397e6c8a38c314734616a364cf09f0d916a6797e2dc5ac364cf2ae618ce9970d933cc778c5ac3d44fc13ea396b3d55d1a269b422d615d33cb762d130a91b20578872ec4f8b89265bd1716e04f9668b8bf11ea38a3b0e0cb9776fcbf96f45d5d14704fa8e24ca9344d332ce1)))))
(br 161
(br 96
(br 172
(k 7 14 0x7385d81a25c96a738c319e43c68cef2bc70c4f90f0c33bd331172fe58c599ce2bc779a208539cb18b34cc136998b18e7166689aa1861732fe599ce3dc778998af3555d0c1aba4e845c26668aee738fb0b19a2778b98e7374ab66411a5c8c89a51ce348c88678e768cb50cf1a339cc1873aee618c19774cc1a2738af19e33a77ad6788738af22e1ce15ebba6637415e5a97f0f133c5dcb1b3a1aa39d3b68d7d)
(br 178
(k 8 12 0x1363acf91aa5bc3e57d0f71ce3ad8b0d5684374574355bd3dc354ef1d634845c344f73645f45f4ab0af354ef1ba34221aae9d6488b585d8ef3543bcd308b95d68462d6b0f95f4e708b96b1863166a96b276579a2738cb0bf9ce6984f8b73acb316b07bb421eeb587b96e688cc97d3bd632e41466a85c8b539c5f4b79de172073972c586ab325bcd10e76946786d3445acef0d12d4ab6fc2acd08b5ade5f5b118b1890c49cec59a12e462cab0b719e15e738ef3555d0739560e71deb58778f7684d50ab0cb977684d5126cc862ce71aa3757d45cf5)
(k 9 15 0x1866a4678619962c2528af3bc6c833cef16eb98688cf3d43525e8d919b1a6678344d519e7a8584b75ccf70af3521720f534d7f15e1ea6782e55d2ec1ea6e858ac655b162fe65c5c59d17162c2d5a93c416abfafa1a22c61667c97227e5b97d15d6a56139c171344d0afe17d2d4cf0a51ea16a37e6897d2d65995e1ce27cbd344f51ce558559572e6458ab8bd29c684ab85b4bd5cca30ab0d5344af02c56f172584b50b92de584d11875f4cb3bc354738b89962e26985c99d34a34a5bc6a9ea2e6b69a219d61c2bd7f16f5ed5d3dc5cc3c4b50b91c36845bc5cb5a2c273aba758778b78ce97d3bcbd1a155c6c8e73ed471730d30c4ac2658d50a52f41926a95e0b9685571a90b955d7d3bc0c95c45296b2ee7b8fb3646e85985c862cb924d711c71666a4abafa0873bcbfad6172172be8439562fa2d49d294e707bb160a33dcd519614a2ac28cd53bc0bb3dcd51debe81265c8ab1aab88bb865aaebe96b39cf545c5bc6a9610e71d6574b916d16f16f5b55d0eb294c919d1aa2bac58f2ac2d9862c3ed6f57462cb0b4ab58578eb1aa1862bce70b7986788368af1e25a8738cf9eec5afa0832dc1065ca8e0d316b0cb294e76dc51ceb1bab086e85c99939caf06e8ef5ac34c75a8e2dd6f0579ba3ac73afa186344f10578b539c3c42c6578a71a6b59de6ab5a0be9ce1ceb09962da6641b4b08b96c45855d0b9362be87395d62cd30ab2c26e85fce71ee10a574ef0e71de558528b19723125b47956b3bd61344234b585c8d130cf16853b)))
(br 106
(br 120
(k 8 13 0xb507b2bc2546885049b051ab26897a2d4cf06591e2bd3b0bb99e15719667ab260c58da92b22b25e8d49592bd9d0cf3d4b9ad615e30e5586896b5ccaba8e19630c5aca09562ee504974ecef0c330632c66cac99e878348b51412d64585689d15e282538ac9a32d40b3275735accb0b599616667936346332a0833c81166b58ce97a0f550466d6b5c4a30d10d12bc1a4bd1592c6b896b30cff16316325c4e84e95a16a58857858d592d4998579a24fcab0a097a2d6588ad0d92bc2f587266698a38de959025db365d6310f61c5fcd301f4d9204af5042d47a86f5911f416ace93b352acad62b20b22244b8b53fd330af16d2d4d12cce7)
(k 9 16 0x16b3d4878648e70a39ee45c738a72f45987b99630c1ce9f9764e87787799619633eb99ee8a8b588b8c182ac6c8f723d6b39d7f034d6b39c2d4b716b12a39cf74fc32c2ec6c9ce8780fa3d45cad62ba489a60499472f4a09120beae9a64fcab2d4ef0bd0b736432c32cf728c1b26596a2ccff0f521e1c20cb5acf71f616e7f8558f714e22e5accb1867785ac8b9a62ace70bb9ee2fe8b97617639d0f27424c5e8bb0559de658b985c9967ba2ad08ae1ea07d2044fcb184e93609d30e24db31412dcb593f2ccd939c2767a88a89d1c28b816abe97624c2ec2ed3f5accb85c45596a679ce6985fd1716f0ae9a647a7622e67817d6f0f533c2b4574b919d2f45747a8b91224a8ae8aeb0e5a82d4b91eab89a6b584897308b93a7a9770bfad67383249f15d2d6b7a762d6245652ecf70d90b9ad617a5a9ee7fb1609f21e2e27b8648b53bcbea2e13e5bd770cd9773dc619fe2fe3bc7fad61592ec43ccb1562b2598b50ef16a2ccd3163159332598ff15927cd939d3307f9ea0ce9661665aa2e6982cc79099ab2408ab0790cf2d42ee3c82e4a396a16a3cad628e9d966699ce1028a809325cd32742acb50811732c6b58674792fa2e54715d332aca2a778a584093a16e51c9719e2ba345150b99470d10d23259d2768a84a9ba22a2c65a99e5181711e54113b5743756b0c945c9d13b454bb3dc2cc27c4b840ac624c2c66345f2545ac499472b214cb59269d96b2546a49d0b5aeeac9471f44ecac8971615ac499472d4b30ac9332ccb594716e166498ab23c16a598950cc9663e9367388b9ea0cf32c5389313630cff0a585b92e658b589533cf7364af))
(br 91
(k 9 18 0xcb43c1964e8a909d3d4f705e9ee26621e6e9520be93a584dd2ec5a9ce0a09ce594658f50598bb8b33fce72de7b9521965a91534410a5291533c19233c1a25184f9769d84e8bb0c91a29d816a519a2ce84786493a7d95e06f2d46eaca16623c5c89d3d411e5989d39cf7384152b682d64e95e0ce93a578c590d5fc67a2e2d61ba5dcaf5bc1ba2d46bd172bd610c5ade2e662c932ca7b9c209116ac58b919b1528787b8b5a8e50462cb5274f51992662ca2cac48cc95a28e42972166868b5afa05fd6b3842e2b59721c2c38fa21ea08ae870a82578c32664e855868a1a3162bc8f27e27eb096a739a613a2fe5bca08d0b0e6589d96f16f51cd319e09d374c30c193b0e13ec6193a36e549921af19e3fcb7aba19e3fcb79835043fcc31734fc4eca3b0e2b8738aeaca60d8b0d30cf62c3fcc59925a82f4ff4cceb1331721771ea5c85ca1e266758599cec482667389f9d65c90a2fe22e39c9fb6e2bc9d065860c731c4c985e94657833ac6868b32f1ac617f3ac5fd93165282b9829ceb5dc14eb99461a2b1851ad60bb95e5ac7314664c6fd632ac2ad836dc6242f468aee2eecc96308f2ad333fc38434ce71ee26c4fc8502e45ada9215650b30d15ac3455d22e1fe3acb55646746d58d19d26cde8b5aee0fa70b12db8624b29773dc0bd3447139caf2668689f8d31fe2ee1ba30c712bc9987bad6b7839c664f75dc3dd9131a27e282bbb6e36ec18738bd9ee27edb8db9c2c483dd77306624708689ce57ac21761c42db06274bd9631a635e13edf9662ca60c931632ec999ce1c28b86bd1733c32639cab27e2cab19fe1892c60f95fc6fcb8a7e5bcd35ac5c46fc6dd6b6756506dd6b366c4977584f71b315d594c18bb9835c4eb62cd9)
(br 81
(k 9 16 0x8b9612ca5ac5dcb09662c25ac598af3441a22b4af0cd91e7a99e7b89f82d4648934ecf715e0fb4ec9f19e0d0ac22cc9f09d1775845996b2bc434cf45c3dc6796b3d4d30579a62ec51c1764e861cbb196b7a7633cf721e0cb3dc619fe2acdd0a384e9868a8b50c32ec2a451d150d08ab5dcc18bba8e5ad610ab0830af2ad47186b79a22c61a123cf733c2de2bcab16a16ab08b59612f42445aafa1f22c46193a17d5acf51471865c9a67787f87b1411412ca5dcff0fb0bd504c3a8ed081ea3fd7313f2f5a12cac18294588c30c32e43fcbd04eac23fce168413a2a4c3b42658ae8c33253b0438b791e29c13a16a4a9a64fa760b532cff0c960c60ccf20c5042f4ff62ceb0192389614ecaf0186389f632caf45c678eb0c495e2e433d6f13b2ee1bf2bd6b584f713b1921a4468931521892a4a532c2d4ab17adb8cf1867f8678eb2d60b533ca09fec5834d171fe999b21fe3641d67f9920cb43c364ff1de61858d6b2b251c32c5e864a767b8c315943cd11410f751cb58ab18602e4895acab0b9ad6588be986779a615e3445dc34c2c6ce96a1ee68b46ac8c59471475dcc18214b11630f62bcb53fc2145dd9d565411631b26741bc698d93dc565731973d56b33cf1)
(br 86
(k 8 14 0x6587f9ba2ca688c91de0ff2cce73442f4cb0659fe6e85d8b78b29fe689c20b3384c93dc59427c61a7624c3845c4e71de5c97d58d6b17d51c3844f885186649a6093156698c319633c3fc25cb92da564e7067873afa5d8b316b2de0b339d7d34c36a1a6ce857b5a648e7584e12d410e30c30cff1665485a99216a1967fb6e4cc5058b3ac16a558c316b28e658a39d616b2e4d30a38ab5b4dd0dd56515069875ab2648e71410cb3fc6182a4564bb6f4648c31a4489ba13b2ec758e70be9ce1ce27c27d9d4ec4fcab16b24c39c3251728e24c24d6b2bcd311709f4ec4eceb1ce6188b8a09333ac579967093a0bb9ce30e9d839d4151c1de5c8b18b92a56b05a85dd332824b89d39d5932c12e12e65972196648649662e25ac6498612e192658c3166ac9a20ef24c3dca0a760b9156564ef5ac1269d8eb30c0da2a56b08928e504b91475b427e2bdbf5643dd3b16b5f4e734cf1)
(br 176
(k 7 12 0xd08e71732de7f9b23dc699b315617a342674d105597229599504f71ce6748b839d1725c69b460ef45d875dc1925c8e10d31d639cb502ad99624689b21865dc5a8648b33445e9e29d82745ea2e1ce5aafa17364c36264d736b43c45e8698ef0f7364d107f9e234ca71a328261cb55dc68cc3afaa38698e11b2172788ff0c497261c699ee1872d45d8d339d6b)
(br 66
(k 7 11 0x7786984fa1eb78dd04fa8e33ceb0eb39c2de698f521e3646e8e72ac1521a65a9ce3650d09319e2825ad592ee2d65582d63e88b0a93445a9dea3858d6b2e49d2d624cb11f49984b8bd10f2ccd114761c0f5172b593b58cac96a739e22c637468ac60cea089d14e282344b791678864813a589e2a09d619e22cac8eb2d4274369b709358c58cf116313a6dc2d4f114e559b22ca16b2b251ccf156788ef2bcff)
(k 9 14 0x5485a83bcb52f431a2d4f506d0ef2acc92a57d0be96b1929d9775bc868758458c90f73327a9522bcff0664a90f72943dcc93fc374bbade16a2350d364564574eb0b78ff2d4f508b98d34ce10ff0b18ea1567a952384d10f5055a665a97a17a3851507a844ab25e85dceb32415e698eb3849d05dd595c45acc90970ff22c2acb52f40ff58d410679ceb59520a914b2ac648fa2f4d13c42a46485a8384c90b53d4a95f45ac64ade152868578be96f0e72d4d32ac22c3d4f70459ee648598eb1565a87b95e7f83acff0f537470870afa2766487fad61c21566e90d0d32f5592758912425c27ca59b22fa1727896a0f71633fcd90ab172788b5344594b694b0b2a761e2b58b59653fcbeac654830e738ff2a43c4b52f42ac2c6549fe6e852cb29151ba5985c9b20d32e43ac7f9b21b27093a2fa1b27f96a1722f42e4528ab1fe6c85c4b92d4f505494b136ae852a2a1d62b21c2ae9b24e852cf72d4c96242ac648e12a45282a4d32adb708d0a96dc1527f96f294d90325b70d958cff2de5a82f5150a5435a105e91218645cd90f73241922d55910d1fe3d5896dcd093a2fa5ac5596f4cc2cc5aca919216b2a4bd039ca950439d6b1925a85c46496a275593c59d174162698b18b89a65487795e1d634cb50c914a1de3dd4714733c294c30f75ad6f0738a39592de779a6364ab0cf1c20a52a45a9ce3ad0d0dd1d615219e6e82d4e72f42a4a53dc2a430d631631365a9b20693dc09f3d46e9526c88d1621ba52826cd92d4af0c30c33742d4eb15d3842ac5a8c32e26c93a7f8d097705e8b539cbb86a59d6b56b0d4ad6be85e8d11561cec38a705497abba8e33a18d1a4bd07fb3a5aa820a093a34cbd1b20d9234579a22d5593c471))))))))
(br 171
(br 96
(br 125
(k 8 12 0x1762dc4e834cb1ad61865b98eaf8698c70f60a33244e9862dd6f0c91731671926198e2c44746196e578354a70bd31c2c66a97e2bcb1ab257cb586ab1e2be4e98617615e5f8b78c730cc90c716f30c2d5610539864e94a6c82946f08b9626987c97d30c6a9de15f17d274c317d4eca3821a4a8e20b54749d1ba5b8a395f17730c2fc266af91e5b85b98e649d61865ccb189d1631594cc2545fa6615a45b7e528b713320c5ac5b9866384ccc71592d57d0bf354e7)
(br 134
(k 5 7 0x16b29c4ea3a26633cb76255d6ecbea66af9473ac6a86497d2d633cf1)
(br 71
(k 9 17 0x26616b22e33c6895d42ca32262ec28e4f8b73326c4998da98b5ada10cf16e18b2dd6b6245ac5acbd5f418e5f56b0d5574c942c1bd0f34c16a2fa57cbb9a6998bead63425acac9a22b22fab58639aa8985f56b33c879e219e6c818b42cbead6216999a6344f9057a2e0d5192578ac9e2618584be8da3c4cf0cf0cf0d122e65b2619e619062b21861bd6b4cc30cb58cf2eeb184689d867ad6378d08f12662ba9d93e1162f44cc2d56b5f43c53b05a8ad1dcc930cd33bc57c254b7ab210e2deaf857d612de5f53b09d12a3e57730c4ec5dd612de62c2ec30ccf0c916e68d6f57d5d1852fe33ab797d35e1f213a5b87c98613e32d7d09f16e62cc95dd333ac38624cd50c4a26cc88e889ab2788c497758430cb58564b522631ebba66be8b09f217d4cc22e1635f4b524d1310b22c68c3365fa667584ed992c2312564b50870c7ab23785c8b524d330569722d4d134c11d15d18eac93acc86853b2beb08879e23621592d5335f4594bb98f2fa2fa99ac661b5e19b1aa2dcb5b6a2da67c66d8534665c1d64cda32babb868b1ecc8b598131e684f10c7a2e33663d332d62d6cbafae084cc4cc58cd142c9311616a2caae8358931f222d6b17d08b5ad3334c4cceb62ce7)
(k 8 15 0x3745746c8f133c68cae9170f55ac6e8999e269824d130449a216e24cb934c4ccbb10b15d2eccb93313319e65cd120c2665d8930f92beb197e73816e63aca2be2be53b461ce999d605ad892b25aafa0d12946258123ab08a38791862948985acc33bc57d0b66caf9772d62b21a430ca53446bd7d0c33bc42d7f17e7398e0d326610a5790f3d434d1316316b4ccef04ccf525444c579a273839cf5474d50639815ac39cd0a3a1a615a738678c313b39da309530ab58234498d22d4d1564f105ac7a98e0c75ac5acf133c6ea1643c216898d305b9a65a86791617322cbb057b1e999ce3125dc226afaba0b796ebba6675b163582fa7a8f142c09f4ccf11baac82deaea76564eb0f545d67))))
(br 106
(k 9 15 0x1927781c29998e43c32c22d130c717ece996998ac96b1af4ccbb19d30a254ae926738c30999e22d65189996b31cef04aa3a384fb10f05cd47684cd9890ef5ac0f651933186bb98e1132d663b16de93a1ce1ce6c8364779221ce0e7564c70c49f66c93ace839cbb18e0bb39c7d93a4a87783259d30c689e213a28e28e4e98e3c46c93356d990d119e23c1864cc8f3bc1767390b62cb3865a1a11718f51c454274f909d324c33bc324274d922a658788788519ea8799e0b522a36513079266364bb39d9d0cf1ce08b39c778f923c499131461e261b2232c7d0e11331462b2619de33c44ce7674b390d0ef1f2365bd1a427433cc70cf3c430cd9254af062cbd3d464aba478cb07d9b24d87a89985e96b3d45b9121ea26630cef26c0e722c8f32c9d0e12b416e7d870a162b2778af9472d62dc42d893d415f6358f09f0fb37ac7ab20e756429cfb15d3847115d3247a9b22ce1127387c91e1f61862dcf91f43e4910af9895746247cad67a88b8fb47444c618dd08f3ec6c81bcfb224e1274950c315a0894cc953c42742caaeb424745acf10b71ce66d3356c39c7785accf23a4cd5b2d4d3177362039d9d56439d7768c858be9773bcb502eebf98e2bd0b0d33bc5f423d7731673a6631e33aaf8678b5564b29a22be09542c5f4ef34c1f269b161de5f823d8b2fa7390d5ac57c63870b424541cedf98f2d430cd93ed63)
(br 101
(k 8 14 0x5dc344708cc9d6b082a45acc90e12043bd59064952c4ade5f4325992742a47085494a2ba4e85496a1525e8d931c34c5f563061ac65e99915f0c9564d105dcef58c2a4cf15eb59e211d3c41fcd995b7143c4cc8b2aded88d8afa0d35f42a46cb321de3ad6f62434c3d57d0d339c1a6be9c22de324eb0d33643446cb3245cae84ea2a708a50e72f42a4529a2364c707397a0d3274e10e13446cac20bd4cc58c5496a2b26881ce5e9851a2b1ad678b3a47863d5917d42c574788eb1869d82bce145d670698f10f12d4e70cf32434cac833aac99e789653126886247393a2bcb18d33843c4679b20cf266bb8e728e1a64cc4cdb30e15755f3ad0d)
(k 9 15 0x12a1727a8850b51c22149d2c212a12a4e9f60b9574970e133c2e431a4a8f518905acfb2559d2c20953ec8f274e13e4d316118e09d2b669ace04a9c24e829462d652a44e98e7d9ba0434911ea6884797f02449d3e429c8d45c45d610cf17762d0f1ba298b5ab6699b21764cc4358f2e62d657d8b0b097226c26c6996a58c9b12622c56c5849534c639a230daf19931618e5a856cb934c868c589305310d56c359a6688274578d661afe13a35e639f61a22c644c6185ca66638b193316130c4e9b2152112364b917a2fead84b92a0e1254618b5ab64cc9d0c59ea5a9a6478b1862d6316130cd92fce70999ba3d42e469479364648679470dd57c8b061aee1995753b28e226af8d1b7e1ba2ba6c94e2b2574b503251d5bc24d5f3ec36639d892b2332af86cb3a9993a27657c18b2d4b7aee18917e5a84a94eafb4615b2ce5c82e55f43457d8b04a9a357d6f2c2ae85f95909533aafa6609528ec093b2be3025f85bc95192479f6699d60c30af3ecd119e0c316e6e98e18e58ce71d618e1f630c5c9ce26669833c9991e3ecc90930d318f624e70af1a431cc90e73ecd10578579ce34cb198e6e83ecc90fb31a69864a6675833c58c58d6b18d11733d8f192868b58955bc2c6c6afa699c254875818e3bc4f9d61772044a90d2243accf324d31631a673833c3ac67afa698678eb5bc19275ac27096a09991e3ec5f56b08e98657c31c5b8bf3ec2dc5655f4cceb324738c598907dad63d2beb0231248869ab26e82beb097d30c538758999ce08939c57ad60e74351734c16e4485b9d60af34cc93ec45c2d6579f63bc739767093a0b19ce61844827c49abe19d564be9ce998618dc912b59a604b9a67389d95930cd13c4ad))))
(br 176
(br 91
(br 108
(k 8 14 0x2ee1a21eebbb3a434b3833a9fad66bc1a6d78f74ec45d6713b177674869672bc8303e8b51af294f71c239c23c34daf0d1434af51c146528b92da3843845cb5e1c26bc1636bcb318959cf715e2f60f7295631c2ce906a09ad3726ab7273b3a1c5574e119d3e41eed6a1ab58adb0635e30630659aba9d8d799d0d318130e63cf71d616663ce76e464c325813061f245d8f6b54719d0cead62d64ece157589177306052aeeb18c78f75ad9d0eb59c708675770f758c2cebf8bf6ccb31635b5416dc3127146241aa274b33855d18d3e56b0714a33dc698c48b339d3b0c18d2972306b19ce34ab68f91b33ac574e15058b0d494139c504d49d63a6b684e96d3e413a8684e8f91f4528b53855f)
(k 9 16 0x15f26cc115e7d89d0c16048e956c796a5aca0ac64884493a2da474c11721af09763c2d4bf474c58c14ec0892d424c5e9828e96d5cc3044e9ba1821920fa2544d9461825c9aa5785746896717a5a89d04091d2da5a8b923c868b332cf703549d3dcf90ff11734c2d64e9473dc21a674b38569f622e5a9a63fc11e5d8689463ecf72bc5ac3454713a08f51caf18907dad651caf5758111709509534c15e69aba16f574fb2743ecb54ec10d22a8b9a631ccb38433c34d5f05aa3a574c90a08fb51c3258305dcc92d41a16b5472751d5cc18751d1d60409d3ec5a9412ba6987d95d37457c7d8c4aba2ba608b53253b0b3172282408b514116a5e8a08dba76ae90d32ceb0f71136ec6183888934c1ee688604d134da50d51a211269b1e1a21a64089518b164478fb58c7084788b0c32cc08f1862ac59294b68c597218610a5c9666887c8d13ec684112758c31af2e4b30af42d5d0529a25a98219d57c30434cbd2d42fd8b0b54340bf6755f0d7afa7151d61c2cc2e4c715e2ec5a84783845ccf92cc868fa2d4d31861f22ccc15ac189305811722d64fc579c2ae85e85eb5217a8e8639723167086a85c98e16631ce16bc1541664a9c21a67c8bd14acea822be304578bf3ec9d0bfad60e125463c5283c8b5384d10d13e45eabe58c226ce87b9663ac2cc342bf9773025b4d12d6698c18eb3ed47454e7))
(br 101
(k 9 17 0xa72d45e85e89d0b197a5a9ce07f97a649d6344708c3834ad6344539e21ad204689b214a10a608b50e71e2468738f11f416a39c6991211d2d4f70b532457ca0864b0e788778e70e7474529825e86c8c96641ce5e86c94a1d68e9023848f064864b12c085a8a09b22ee5acc913b6247d0d9077b6e2bc9d38430470b42ae8bb8b797731e3f9b12ba17d6cd6b30e0d13c47b93b1b26046b4891a2788d30f73644eceb0b79a670bd65395b09d1d61ce5a828e6a55d274e105c88917a739821827b82e5411bf18f504d130e788b79171b35dca387bb1e5acd977c0bd30ceb1a20b51825e8af9a2738689c236e6c81a6a08da2f457c225411470ab504b934457d873c41ceb5ababf83448ea8261cae8648a39ee1866088e84497a1a6688688d4aba609ce30e45ca096b2be6c8af96b282344f177c08918757cbd3ac604529b217a504f129c16f274578c916b3655d3859d0aeaee326b796b0b19cec78c78e157c5bca396b2be22e5ac6a587326bb8b59171413dd8f17713b62419eb9a8e1b23c5410af5ac5058f0d91e2366384d11baaf8be13e28251cf71473c461d0b0c11b71e4e71773ac504c7a1e30eaf88eefba6598b99b30bda76d0860434ce1575890b51e216a8e8d90d91d61a22160d1214ff684f12e43fce10eb0af364a55040d10cf58cff21619e7b8bd05c9ee6a8598f73643dcd3504504dd10b3858f0c35f42f670cc30619d6d987586c9c2698759823866cd8757d670810974741f45acb50d2344f10c3a8e75828e5ab722eec09b20f1274688b539c35a35a6c93a2b434cc914a16b274793850d)
(br 96
(k 9 17 0x604bb98317d62433abeb4263c29434d8f0beb6218e34a6894a18f3447dada1d524c2162cd7f45c2948f1af30cb918f1625a9ce19263c63d893655f0699f61a2598b6ae6674374ce8ce9de1a35b4bd5dc5198f0eb78c578599e264d81059b0236e7d96d5cdad1811a63025990d0ef1d6ce8c78c1b027dafa0b357445c688a53e463c0b55b4d4992295ad3ecd901f2dfafe6743e48f3445fc6bcb1306ae8529f6738ce8ce9de3525b4688a52f45b5730b9059972688a50a53ece7685470f908f3bc7b86848f39c31e685b11bf39cc30739a25a8778b31ee8b81aa39c6197235ac08d696ad7834581675a30d50c49b23ac3244f9a6478d697d16a24460caf98f0d319247ada186579810d9295bb0665475b4c089314a688758bf342519933ec5ccbd9470cc8d30e762da15dc374374b1342c18d4877b42648b68b79920db9d664b021265cb12aea760a308f1b12cce70e734c39cdd45c276758c48eb192698598be92a7396a1d634c1722cd8917a684e71ba1d6648699f26182149f16224c57c9d99209d324bd18e17a4ecd50b30bd31ce70c91472f4dd3ed1d0b52ba18608f33c619062ba579de0690692bc619de688558d519e34cf904a9a62f4604cf1a278834cf73642fa15e57589604312df9a23e42b51d0858bd23c4a86c9a21867c94a738688458b50a5344392c08d0b52ae9ce0b9352ae8738d32f4f70689ce33c6a4d93e58b1891e23744ec7b9a63e46a4302d68bd0d24586c98611d624b50693447c84ecd12fa10a2745ab5a3e4b90b119d0c4b3ad6b02ae9ce5982f4325813c43dcd943417a3659d0d50c31a63553b09d1926c87cb1ed48574c339c1f2558c30b539c638d929439c1aa9db5a63c3559d4740dd6a40e2d49b20d498e589ce1a62c53b326695ad0e70ef4ed890bd5f5813ed6b)
(k 9 14 0x1462ba2c63c87b992d491d1f20b52f6d4864a3a7788e8ff10b1a450464d472fa2fa6a4b1ad6778f90164b5474788b59410d351c910a09224e9ee5e8345150c71a63dc9d0ef2d42d4ff09d42ce101a68e96a778678ab22a1264e98b244b691d1725acd33dc16328ccf16634c1a4c33c422e4a8f2708ef0ef0ce9de70a2a16b274f70c31a25acf10e11de19e7b96a57b1e2ce2d45ad8b031d47684c582d4ff0b351c2cd6b14742caf38422a7d8b5316b6833cf70f71de5a8bf9932ee2ee5a9a62ec6b56b4741832d51d04ab8a674b6a82166b59e2b9842c1543664f84fa2e2bce111d3bc9d0574b33ecb534c0ab3bcb517615628c698bb4746258b0649762445a95e7b8648ff16b0b5956479de34c599e29d8bf870a8223c3855d0d31763e88e88ea82089574e12cc2ecfb2ac598beb16beafa2b8ae8f2d48ae96d2bc5b55f05905f50d1e4b31632251d0b31a27096a28e2da385a119957c08b674813328e97d4542542f45903992a18d2545917a598d108e8b25a8693c41662251d0b33523e8689c217d16a598aeb528a8474474b32d42d4e134c674c68c699d6b4688599a92f45a9e20b31a42c870b3a0699c259859b3a6a4950d311d2ccbd0b318b33ad4aba4ead6166204688625af574b939c2bc282d79ce1991eee295d62c31a07bb1ea08ea96b5dca3b3a102d6bca488c5b121775745c8ae8d215e16b1f4e70ae9ce3dc6915f3edad1472d606193a3eb5a7c84287d16a10a575dd324dcb521ce2be7d8cc9c562c1f6c68b563d6d02558f50430e60dc551c13b19d1bb6a56b06a53b2cc9d575c50d8aba6354162c5ac9d851cb58b334d171ee1467f95e1720b3634950d32d41ce34cb32755f384d9))))
(br 181
(br 106
(br 134
(k 8 15 0x5942b24753f15958c2feac98b2b609b4fd1d03b926af9a65a8c102b244956698ac9464cc498ce991352b19470bd3041ce5a97357458c4996531e489ee19e0324d317e39c89063abeb1864982d48afb1e17e2be64d1715f31c7396619828cff15f3ec126598d331e33ab19ce45c5595f34c7383ecd315f39d8f1823247b81265aabe3ed636a41927b8fb64c5f069853b76324c79ee3168987b9fe0fa2d4e70e757cb705642458d34ca70c6abe5f8af99e13629cf73e4d9)
(br 125
(k 7 12 0x779ee16a518d32e67ba3a23a6385cc9d09d34da10e72e626c5cc913046c8d48e74ec4ed6f27e3fc39c9d97e0e15bc488ff2dd8b07093a30448b42ae83dc6cb1eb184891505e96a17a608e7475590598c1176738304e731c62cce98f34c2d418261861b062766a430c499c26994e064ab258db516362c9b19d16331ed493b1b5564b33655f)
(br 89
(k 9 19 0x4a9b231c5a85b8c12be15f6445bcafb3a6c87ab720b762d8f0af96e2accb0ae9b2b28af0af2be0d957c57cb515f27467462d3b574e145c2acf134c06f5ccaf85784e8bfb525f4c5abe5ccf531c2e61c2c793a11214e608beab657c1124eaba7a9a631e67463857aca5a857c63b3a08b3d4cf05655f1a62be64b3a578acb720cf0d32bd5f63c64d730af1475ccbf3c50b0af83855f6749d17e18332e2dc6859f3164e9935cc3d4850f518f33aaf98715f32c2bcbf0d49592fd3b13b51c51cacae6789fe3522e64e8ce8ceb7e6a4f11b33521b33a65da7613a6447d22a698af0f53c4344c11a92d45fd7351cb2878d912fe2beceac637e17f6fd9d1bf67cd4ab236e171675591e3352a3b2eda856d9133a366df9590f10bdb66af89dab228e2f6acb7eda83c5ad089704644dc98f33ab895d6a44cc22cd49e22ecff77c1a9274609ba0c723a3c457b7ec885a8f10ce9e2df85a9a92666c8675591656a4c12fdc305a85a88e699150891a658cf105c96a60afa2be0d49b2ae92a2ba4984555d13f36418eae8d916a2bea093a2fe2ba4a84a91e69857d5d15d4fc5f9822e85045d58c5c41e2365a916aaf8f1aba5f51309986999e19e9faba2fcab03655d2ad6562ce7)
(br 197
(k 8 14 0x23ce715e19d39cbf0d91ce67817c5f9262c6126ce82c663926738639768584990b33c42cc78b73648593b3843e4f50ad09b11e2dc38a635917257130a739a60d48679c2699b218212a1f2539a67a8be8b70b734ce711689abe2be7f8f70d95941b14ec37e5781f4b73645cc698bf4edbd1656a4f71831724cc49899b52352898d49a67385b87382bc9518e6cb763761ce69a760c71a65393a1a931d0b38433c146639fe06b11e609ce17328c559ee15e0d619e478a72dc23cbd1166987b8ff4ec19e3fd411bd595a93d55d)
(k 9 18 0xa31a630434c7f9e20d36449d89dabe7a83dcb795f4ec898ff3646449d9ce16f6a42de1026cb7a3867b87b982acb1e3523c45a85aab2dc869865cad9a661c7b8ae13b644d49970d93e4af59457c6985f8ac95e738c39de2b2186af99e0f761c44c34cf50f542c6cce757c13a7082bcc13d4afa8e1ce1ee1ce85afe1ce678858e757c58cef565b503d4c79632ac63cc33bc3dcbf0f518e0a31ec6995e8585798f1ee3bccf055a661362bcd49a673b8617f2bc51cbf19e1a939c34ce157c7782bc9d3d57d0ab0539566985798f30c8b8cf0d307a9a6578c318e898c78f51a67bade09d28c2dd730a358c2bcc33fc1963bc58c578d23249d16333c1deb19730b539d3f0679de0812ba4493326657c8908926cbe9ce1ce678e12d41369f97d13f3d457ce1133192196d08af3bc9d0b714e191324ef3e4d308907b1122ee659022542bcf902ca3a1de2c64749b14e5e877a66266688cf1592bcb50b99333fd5d3dc33c5b82be539a68b86189b15f32cff05fcb726c6985b94e15e33ccb3dc2dce73642246797106f1ce27e638ff19e5f55b0c705eac6658c31a61a667abe13a2d46486392a0f633c4297a1561462accf345593c439c39d5f15f33c2bcf71de1eeaea2a3e89f8b1afe77c2167cb2e3fc5fdc33263261f2e18d363c34d5f0c72eebe831cef0be98e73864c9d9de13b3bc9122619e16a57c99912739a63266c86c8ef3e44ccdd83e5e734cc78be8c7b86b195d3dc244d487ba3a6088e9a90bd352ac8658b557cf10a45fc275590af61c9d95f1a93c436a69b263a623a78cd30c98f123a699a326677857a26b78ff0d1a3a0c96a55b0e757c2d4af9c22be7aafa238af9590af0a395e698c6abe7c8b19fe2260af3e4d35bc3dc738d30e757d3b19f11d5bcc3b262762e24ed593c59117d1c21a67b84e9f21fe6482bed49e21e2be8e11f28587b9df27e2ee7f8be8c3b523855f58cbf23d9d)))))
(br 96
(k 9 18 0xf542c24c458c709334c274bb39c3d422ce733c1a4113275810bb2e42fcab39c08b31c559ce3dc1a6bf8cf2dcf55743bc7b851cbf95f2261a22547aa16da8418af1ce7798e0a3b7e5fcaf9ce1ce6c93a04da16678c70cf3bc33cc3034ab2688565a3093159254c739cf10f115f39c2ca778f50ef39caf9a6be844c2d4d339c63c3d4d342c34c2544fcbf93a2745b89334c5d97218e5785795618e5f9ce0b939ccf0d302dcd339cb9173266559eeaeb1635863c899e22be44cb79ea1e234cf70f13263e463ccf0f134cef05ab5256c9d9ce2de2ca778d48adb027898e0ef594738ad8b51ee3d4b299e57d7d1930618f734c2ac2b2c990634cef5bc73857cd30d4abe67857da939c33cb88e730a345593c457c778ad858c7ab46af9ce1ee39c216af9ea1862d4ef09d3e4d35f59d0cf10b1f269868831c931625a88b39c192594d309992613b2e45b89d34c34c9995673aba08d34c33e6993339cf762c8f0858c70d92167c88585594e7891734c5f4b78bb98b18b2acd90d13c4f708598e2acdd0bf0379a6478ac8af13f2dcaf8acb5217e5fc67d5f5f4c7156016e7a92a10e5486913324d5d16263857cf508b2be899632743029f956c585fcbe8beb2e5ccc715f1331892d4852ee12657cc717f1bd8b2e422c6386f0f52c42be31c8b0ded88174c72d431cc30a910a0de4ec8d13b224d13c4e72cc34c15eb297302dd592fa4a8d497d23c4e9ce34c5f4ef0e71866c98e0d12fa638e717d374ab0559b22dc5786c8c757c2ac639cec582ac6195e0ab18e578d1983166af9b20bd364d30c715f30c588ab09daba564af063ab25b9bab79f609309b2acaf8af9867d857ccf3c419e57cf11f26986a42ad8105fa8e8e8910cf2e4d93dd0d)
(k 9 14 0x1c22be3bcd304e8d33bc364af0e757cc70c70579de454d31eeb78528b19c230e27457d633642e66c8bbac67b9fe08133c3dc5c5632a41631eca905dc8139c892b42a4d90b1881152679920ab22456ccf0cf0892ac8aac657cd10ef1fe19e192ac9ee57cc38d32f4f10c716f3641333bc7badec48624a31867f86982755b07bab65ab12be8f105e9bd0f52be3695d2a41124d96a2c5b10c39e21e22745a9ce1e21ea3c48934c34cd921417d39cc718718e58cef0e73dc39c5f4e10bf224156324ef5bcd30c910ab1aee5a90231c4e8564afac634cbd15b1a635211224c67abeb19520f52be449a278858c58d931632dcff1930892ac6785494a2dcf73659d23c21670885abe0479a6216579c233d7d15f0579a6be9ba11e2fe18eafafa33ce7011ab8a2e3d4d308b8b734cdd5bc51c2bd6f3dc2bc67867cc791e5fc58ccf39c5682c4d317f39c63d5f44c17733c5dd6f1c4569ee1a644c6782ad8d3dc10a5a8ad13a08523c214cf2a4e70559ee39d7718ece9e218e17613a6396a1565cc22dbd0ad10a4e8b995e28e39cadb0e0e73dc65caf99e5dc63ac67885cc3899d2745ccaf09d58ce10690f21733dc538d1116549ba7f96617a2741a2163234d92a43640fa6c8739723258915a4e84d8d92d4f70ab15f17a739a61633641b22345696669808157c479666987388f2de106674ff069b3aaf98e4e9c20bf93a7386fc930b542d631473dc61c698f756c2ac5f4428c6abe2be459ce2be34ca394e31cb30a30a939c2a44d9163dccf3c50d)))
(br 134
(k 6 11 0x598f258c0b89265cabe474ac9a6059b0e37a6a4acaba738d9966738c931e1ceac9a63fcd90d30c30b357463d1711716e1a922e5998f254e7364e118231e45c0b25191714e8e9a115d62c29c51cb52bc45cb898f4ccf7)
(br 179
(k 7 11 0xbb57ce10788d357c26665a2e1773c4c343c0e14ecd30d32ba2ecf508f2d41ea639e21a63c4574c716a65a1619631e4ccb195d26655855ac66c8699ea0b5504ae95e1a65d85591732d773dc24c3c4b51632ec15e7883d49d31c61c6396a5982bcf130cff)
(br 215
(k 9 14 0x10b31c5f824d5f1a6282b19ce1ea28cff1ee0c7a8e4ecef0619e27f91d6fc998699f22761a27f9e21fe70ac61593c50b0ae9a63443847f93b2ec63b1615968c24d4118b5741bcd307317634d170930f12acd139c18b2dcb526639c8b851893344f71ac2ac3dc7a9761ee4cc3dd1734c3e4c308b9ea6385c85caba1025a834c6396a569ce1fe1767b87889339cd105d93f1a616a31c6c95e739170af42c1632bcb73dc2ec7b8f13fc9b09d0a0956788699862d41ecc70f912e4542ac7b2bc5042f51d1ad1a2788bb94731e5787c8af27445c7f9ea519de3e8f72ba6987b97e3dcf7574d31a25b90f22e1e2618c702bcc73c428e639ea8587a8498a33dc789fe18f2acb19330ab24c638a393b34c2c6c78ada7615e2d56530cef11309330e3445587ba82b18858e618261c56d5d34ce723c2be6fcd10af4cc61828eae93334d131472be31c56caf8853d5170999a68786cd472be1c557d8b0d90c7176b18f10b897651d9950451cb18ac947574be96a3665f41e2a3a82575870ccb1e1a6be85dab68b812eaf84795e6090f05b9826387a826dbf276ac9e2689ce0f2282344998a3186788bb1630af0e13d458ce7274c73fcb3)
(br 206
(k 9 19 0x2fcff0a093629d4b08b8d13d55f0f557418e2bcf50ff10b384266639de09331ce72743d41e42bc999de684999de2dc40912081574e70c3159624f90f91ce7093a6984084d9a63441565dc9d91225c999de384b50ae826caf50462d172664e824c6993315c34c738cb474c586895e5a9ee0bb08932cff22616e0b7204cb3dc31c4aa1e1367c8e73643dc738685771633fc12eb18c363d412b642c1a2ada7610b70c7393f097276a08d15641ce44c689961ce42cc71a6af9e231e1a639c77a3a0d12d43bc31ccb274e14547d05f57739c44c2d4d3342a3899abe32668d3b0d330c1b2618a33fc2be698698b51de1de60a8e29628e699ee29657cbb0709a69986995f30d8f0568d11767f82f4579861e29d8ff3bc282558ff3dd630449e22b21a2739823847ca16358af8af8778f751d870b7b46618ac9a21ee8b8779a95741ce698c33262828991714768c68c51851d4134cf70c31de57d3363c57c3fcbb8518d31a2a3b4631e226af8f707c9a644d4750421ed195f226ae87f87bb1e1feafa66f38698d98d139c618754cca824cd770ef0d139c61b1e176282658d10ef30cff15b4ed630b19a22be30c689e219699869aba3847ca162826cc50593322146688afa2e31e57d3309fb6651c5baba7a91e0ac8b191357ccb3c437a3e95923a6986883c93a16e6c860857cc12144e98e0afb12ae933282699ea15d1a4998af0c39132ba4e8b50d945cd338431e344ad8a0ab21872d55f3c4274b19c27f870d4731616a6cd5f06ccbb32e51c789c334c2b26a49d66421ecb8d4976b1a8227651caf8a396ac385d90b386574ada2e12657c304b50b52bc8a86fc87ab24ec4ecf53c4d139cb3)
(k 8 12 0x4cd770f163c8b89d8f557c578788688f121431c9d16a85843c5aa822be9985795f2668588e95f45cd307093a12e0cb6e47a98f58c578c393a789fe2be51c0f2578df96a1c28a89d830459112df9e26886c96330e05510a699e21b2cca822fa34263d5f45ce704995d2ca58cf515f43cf515d59457d8f16542c2ec85a762ca8b9a63060bd45c8bb8a5f5711a131ecc8608788499822d4b33455f0e2a822822ecc1b1e5f45f4b552c070b8aaf96524c38aaf9652dd5d39c5742d460d5f2cc28259ac613a32227457cb33d47096315d2c66c9767f85955d3dd8b))))))))))))
(br 192
(br 116
(br 172
(br 174
(k 9 16 0xd38de99909d305570deb32bf86fd7f17759cb18bd8d19335dcbf96369cc717727e312598c49773ac59cbf98633d0d1bf0c30c95dd9d09d624ff0b39e651c7f87f8f316634d77064aae67830567192618df8c358d1b06bda355ccb99d1a732ec187f8ceb4e236dd89990d2360c16159955d771b739a7c470c86b4238669d851a737ee089f8ff23623660b3ab5821a5ab7a78c4c8758b8b323cc8d9b31a6305cd11b1bf5acc35fd9b09d1bd5ac192ab863b3acc8de85dd57664b90c733216331ce706dd9931c31dc10ff142de89d04eb7a58dd55dc13331de93aa0c7325c166c684267049a13b2de972d385dc859662ae75a1a19e1fe35e67aee8dae616b2cc68c5fcf34fc5fceb17717369c7359b34213aca9ba1ce3ccc70af3249d09d374264509ca2d41ce3cd7f2d66cbea37a2eec496b0bfbea19230ccbb7adf81bab58deafefab361bad38274eb6546908daee5ad711631a1172488509ca5c4cf024ce70e730c7d9b23941332dd773ac172488619b267b660ff1e66c8c70df98e3946f4d92cc274ec8648b51b223442b7a186729d60b71ce2ecd90c93ac728cd8f331d3f03e9b2394cf0e1192395a167424c13a648934ec2cc739e618e39c598af2f439cb72160eb2f42848515e678684bd1726186186190b1ce6e82e99e4686748315e55cb38bbae619f59cbb97307791a48b424f8468638e71d64e82e88d2e4b530537)
(br 114
(k 8 17 0x17703db127f9a72f6d784ed572d463d1530a37ead82d4c12aebb86955b312374bf9fe15a244cf15b34c8d98616e15a4dc4dc2fd3b20c2445690e684c33ac2dc23cc319e858bb82d5773fc5cc4dc8b2f6132132578913fcc308b0dd3fc3bccf66c30cd306996e1422446099e85ad61471a418e3483d8bb07f3742d4af2645f84c9667f89314a42c584ab9b31776745bcde85f8ff2d5671374ecc3099014abb9865796a31cbd96e09b1220d2479861865284896e609f604198e7d8ad83bd5b106bb9962dc2f4528a133c2bc528264ff20c4b85e8b396a3045bca53ec1de33d610b73fc43863aae5fd7330c11e6586195e15e67a1613a2d43749934d17)
(br 120
(k 8 16 0xc72e20c71e6c297a08d3fc798c295b39c8599607f30a2bc2f4c12e27989d89325c6095b39c758479e62b67f90b15e658738f3365a310b0bbb3a56cca8c12f4b899215b6645bcad9632eece834c8aac2dd8b797b2c6d38584bd05097a614b53041dceb66c2f55b2f619ec198f0d33366bd7726e58d1b0eb060aeecc8cc8ce942c293b55c304182b999622a3047990b2843053b09b98234c9d9d6bf88a8d295a1425c48d185039d635fd0d2d43364b8b30a133c7597aca98627e32a32a4c8488e72d40e71de5a98218267af6c28e68618b56f42d4c10e7234192ec8ecb7a735952f6b88638cb19e1ce618739a686ad633a0c730a3248b2c630a608d35ac675990c30c31feb58609e65e831cff64d33)
(br 138
(k 7 14 0x18631cb7864d5b5f5a32661b215ed98c705c961326b39a62bc6e86cb664c8ad14a19313e0f327642b123f9927d8b99894cc6cc6fcd9ac25fcc3046c6d3ac998e70ef1ce8bab60931d43ec9990a0c727c738f3274c1664326ad82e4d315a56d1b11b3043ac7991b1ce4e85fce71862fead96b04eb6a5a98ec288b88b9a338664cb999b061b5e5cda731c3364f8ca9861a68ba3619b46c68d6f36ab58d199318232a68cb55f571)
(br 108
(k 9 17 0x27c5a89d15b31d8504ccb593ac2966063b3250831c8513a4c9ba14a3045ac39d171f630c2946196a5988b8469f61723e88513a11a08a3896a4f81a58510a284c75c41327d91708d942122dab660fb1176cca10b0b664cb4a22e22e8d9330a56f55b0a504eb9a2cd170f34cc2844dca530cc111709d33234ed29324ccb5b0a18223423664cbf0af30439cb30c134d170d397f2c2469864cdd509990a133174a11a5264186304fb29418e60ad60b32642cce713e4eb8216b1e65bdc11fe5a84e89f18639a2748d18232630c8b96b29445cb59932d5711b414a45c7593a3268d9630b51933ed3f04695e23626cbb93264c4695e3687da7e27439cfb1d633ccaace4ecc990f29443c4eb3a23613a236e88b9b4eceb0a348388738d28b53cd6b0a52d62c6739320f31fe5ab2a1668b8c31fc5ac5acc99f63269987587da7e5a8c2972b8839d331333fcca91b11b45c39d6b186ad8678469862de31d330e70585cd1b49f09f31c08313623da5234af3ec13e15eb08e62742749b0389ce4796a6097a07596e1a62cce719519534c9f2d40b732c67ae628c2844e8912cc11a6785c92e69a2e07f85799e3ac8d284614bd1630eb34cb530d0d)
(br 90
(k 9 16 0x1330c117109f93a2ccbd3ac2ee4e96327e5c4bb0f32bc869922e217123cb098261866cff1a30f63464687faee4e9330f32fa1ce51c8f1712e439d613043bc3bd6158c2944695e0af6542e4c10b94cc39c8597758cb0a1e658346beab65f4b39fe51cbbb261ce30c4f982182ab8de860b6ab584f8b59ce9f8c98d1a7e304af099aee15e3d8599ce1ce49868d773cc2bcc317f66c6d439cc15ac18639d732fe266bb84ccc15ac5ad3f69d850509363ac3ac9d1ec1067593e39cc10c358c17351cc12d62bcb1b0a043a661b42841ec9b2bcfb20c7993e3884d90a1e64e9821da6143ecc158d771830ff58c0fe10660b462ce769e61061ce79ad69f89f893041ad64e9630e74cc60847986ad97a0da1064e8e712e1ce5984e9d61862ee73ac61ce2cc75a7e0619772cd9d2bd0d0eb09f64c2ee0f6c99e64e8c995e15e2eee6afe58c1cd3ccfb4fc3ec3ec9f1862ee27c618af3cc346369ce608738798c366d6b5c4c70c10c15ac5ac32647afa09f18530cc114756cc71b42de60868cb78da2bd7f16f5acc9ae258416e30ceb08d12245c6496b2cc5ad3f434d3)
(k 9 17 0x17130a2d65e916055284348750bd234998b930c5bc8d8469725f439c6993a8b89d89da2e1e6998998ea24445c4cc930d327c7393a08533c7d8c4a66528ab95755cc745c8dae6069a2eabb462ae234fb0fb2ee1af45dbf5845ccb7afe266266d18879732dec491b7042de5cd8908f142ccade2c68d8c72faab83a8a15fc37ed7977584c31a35ac6d1a30fb22e2de998e18c75ad9d0528658a11b4c35fd71013e7591a2de5097d1a55acc308d99e27517063b3a99827d3723623c1364298e7d97ae6822e4e98e46c0af2d6798e713ee08648c71ce27c27c8511a7d84fa2e1ce14227cc298e234c31b413e6149d16424c16e69820cbf27c6381a527cbea2e369960da4cce72741a68b8f31ce42810e658e745c8d02b4af1b45088d3ec1262bc7785798e39c06532c9f23431c9b14236986cc88b8e70ef13e2dcfb0cb4cc1162844d827caf136429f61e62153313327421426da513a8b98e09b0e722c5fc1b49f284c730cbd18420c1a44889313e638508855c40cb5f45f4a123c34cbe847b4a2aee693e11e186508a55bc13e4898e368678e719609b33d1b08531cbd1a52e4ed)))))))
(br 163
(k 9 15 0x13a528698698c72d45cccb052b726c8da3d21b4c10d91620d961c990c10e731c2644f9b27db320d92fa3683ecc11463ac6e4d92142bc6b53f0c92cc35a6c94a2fa6096a32a5f49d2f40b56e5770b52c4d697d39561064a3662cd386fd1b0c59d6bf8ce9995dd7105dcb59928d9991a162c236d1b4e0d48ff28cca99968c69afecd86657717746c734c5a3670cccb7e0b568dad3366cccaafe0c762cbfb4ed7834e1c23259560cc59776bd6118b0b30e7166c5afe16634d1b19f0d32d462c62cd3a36674eb324364758d35845acb0a16c3aba18e1962cc2e65998e7f84c9a635a1872d5953c42e2654ff0365731667fa2e1ca34634cb532abe8d68698ef5f4cc865a16c38638d33b5930c18b33fc5744c97e1fe5f4cb15d33c69a3617a35aca8e51951b22d47557d61c5f4ca86c8b5386d6a2e33a6bcd6abab0839d611de1a63bdc31611de638598c3b867f826cff46c6fc394ff1debead6ad8ae8c99bf5dc5ddd136669cc78316b592610b64c779462d662ccc85baba6983a2609a66756f66c5bc8d9bd19566442ce51776d43ccb58ed2dec2b7218e1cab08dc9612d463d1711b3b42d456c5e8b5584d9b2a16e1da33acd99534c3725e9e6b7868464aeeae8cab26d78382274c116a5e8ad9a6076baa608b52a464ccb99d66434ce55f434269869d853725a8609da394b58dc86985c9de8b96b0c13b59309d0f32bc6f46098e16f3ed9910b394a10b79825845c8bd09d3943047598e5b81ca699d1192778699c11cad7872ade11d45c7d8e56657d5cd57)
(br 181
(br 171
(k 8 14 0x7a4d095b2f5a1236342fcade5ec9d34260bd234278b0a1ce86859cc318b42ce5072a3636668db531619e39d0d624434b3b2a64cdfb8631e8d9a715b5bc10d71dbf17ece86fcbf1a133cc7b0a2dec58d39933bd9b0c7879ade2fcdd1890deb126199e0b763c778cf0fb1dec4b261bd3043c4bd0b399e182dfaba39464c679ded086190b56d370bb95b73c2ced08b3b9e624cf15e116192c99deb985dccb16a26e6c8729b31b31b3395a33163666f56730a30ae48ed33c2bc2bc5fa360b745c7398e6e82ec5b8ef395150c70cb1de728779a646d5b6e4394b38bf1730e556cef19d17642d9f2de1a50c9b1272982182548af1a63c41e2ce9735dc6751533d7d)
(k 9 16 0x608d2a1a059b127f8b119e42ce51731ca1ca37ed9b4a1a52e634c6d3c41ce14a1ce5996a5cd893726c8b987996a60b5a34619e69ca10cf27e27ed396e392c28bf93f62c366c59a337a27e6e83cd8b454c28675c9685bf0c49ba236bb9a11a70cf2fe8da2a4fcc2b520dfac62c2c19ce3fc2c2d9b3e0b308f67ce70c318b21a858609ce5f8b08e72bc37eb09de0c31962ccdd3fdc361c2bc3cc13a5d9ce9f86e83ec7393a6097e2667f82eccf9ce34c9d18e4348d97e1cebf8728c73fcb31de0f31feb399e1a63745dcb51ad34260857a2a33cc90cf1822cec596142d7306c99e6541ba6cb1237e0b96fc3cd8933cc11bf36669c3cc3525186cb7ed1b1218e37e738af0c7394678739b2d6a7e0ef27e5fc3049f8cf15e599ce1ce5fcc30ef3ed151ad1de6c8e71463bc304f30e731dbf2161bd1ad724f3b462e6d39761fe998d1870b5a2bc62457af667868cdd98ecaaee22a1ba6085ecc133c33c33d0b0912762f4c33946fc2cd3f1de37e618df8c32ce678fb09d3ccc7685375742ec24ccf14606096a9d9a626e38426e498499e25a834d9f4ec28cb08f10f122ccb2fa6183bc3653f6dc27e599336fc3bd771a527ecf84359b34a70cbe9a661c1e2e18789a61872cc618c11a534d615fce72360609465bcbe9de8b85990d19f30434cb50cb39436e459c31a62c2cf99e1ce0c32fcd30910cb67ccf3c50b060cbb17332c46cc3364694cd85fc9d33e4fd7309d364c70a9136324598b99871662fa61c8b32c22ccf13f31cf10bf063ae62c4bb05098e598cf0d933639e9b9870bd70c3657330ce53fd5b))
(br 157
(k 9 16 0x69a1e1967f832595065b46be827cc961cb5077afa3fd170c11a67681ca5f9d639c5f4ef10f0ef1fe728d69b24c8d98d199219661c729fe5a80b92fa60996878b797d2d46c8b98b31ca7fa2e0b5434b785a8993fc69b2ac48c4887b4213216a7f832cff19278865b321e269b2a32a32a434c919f1953ada130c32c3256f10f6646c86c9fe8b834d0d15276afe1925f43acca8ca96e346394ff10f17a648778395a36bc34677b6ebe96a1ca39ce18cc85f9ca878be946365175843fc06cb2ad7b6632a7f8c95843fda10dd0b33242bc5dda12f6618f316e1d6324eb21ed0aee60cbd8708c9684ef17b39c434c58ad992698f30798fe60c5dc3ad7b3043ad5b2ddaf09bb42cd8cc9a70eb0d343cc910f2dd871af0f30f32cd7b0b761c2dd8305bb5e66d5b6cc1e6b39fec4aba1922163bc738f32948a84f87296e34cbe8c93ac17a43589304684728728bd374c291517d3ac6645e8a96543ac192759e22c69b863cef584584f30b739da330c13a7987288a8608e65785e91e618619ce1826985486097a1827296e2c25f45f56f2fcfb049b460b911e608d91ca6182fa5850f336658fb64c35e59c27d0b3043743058f2fab79a68b868c304c337e304798d30f34547595b625af0eb69c3465daee6480af3cc5db12d78d36cc5ec69c9bb5e62da10ccb421e6d9b36ae86982d57d17d32c32c5fa1a608b93b557)
(k 9 15 0x678305375dc34d3f07695d30469ab659cb18bf9e21a119e11b30c21e609961b267acea596f1ad37a31c43c6c8c14347f8df9e35bc6cc99b2609d1fe5a83fd3331c4ccd91332e660afe2e631cc9b4246d5b0ccb2663933167664868648b9b32bfaba0b39a633d4b46c27446cb30c7186a59fe5bc33c394ff73c658ff1b2cc861ade2de5183fd730ff4cc36499b32bf832cd90b319663a36ad85a8c10af0c3364c98a316a7f88794a0c356c598d36ccc7ac207294a5c91b051b4619699851b261a1304d363c29423c858ef17e41846ca530c21e378cf34db3099982133304a30c131c17e26cc134c34c3126099628cb53b40793045a99633c618c704e98269915325575dd170d30cb0af34c6796118964c6dc17b274c1199455891b76748d8324d0982c985ccc99963761326598608f33d0b3955b1150735b31b3684c31772de62cd310b10b66414a868528da2f4cf10b1a56855b06eb36b7ae60ef27c33d0b04e93e24d9909334d933042b6658b9a1610b20ccf10b24c6ccce9672ee1dead97330c33cd33955745d7d08b9872c664d7d073ac645d7707d91719eb3ae20d92ee7f8e70bb8f161cbe9321376cc30e60afa3fc6c91b1870325af30ed18ff46c5f59560cbf9860e72fa60833c639fe1672e27f9862e2658b316e6ca2ead864ca50e714a998d7b2a2dc3c5a11a13ec06d45cc108513a5e90d1e2648548cc8a92de34cfb04eb320c7274a945d7d03ed1b18edf899a1a2665b9930a93d243445d995f58955c304c389d1d518935a4eaee21abe9155851d)))))
(br 121
(br 172
(br 96
(k 9 18 0x2f468ae65dc31c8d8d08b74dc9daba06bd5731c2d5371e26784f86396e35e4dd93276bf83457f1935dd3f1613264ecbe9ded184285b97d2f42144c89d3656f16f0d14fc6789fb263bd6b06c821daf3456f4cc2fed586ad7f2f6d79c332217f4dd730d146c3647389b8a71cec78c795e67c6749dafe5bd6b2cc4fc5c8674bba7e36ebf98e27e8d89f84cafe9b86393719d19d31da11726782ccb90e731caf11b1893b4bf876b3ae6839c6783acc7172d3aba5a85e85789b93eae85c95d33cc317710b19e1fcc49ce2bc2eeab98933cb51323b4624cc8f2b4e2fe9babad789b9930d946cc497d7042ee6c8ae8bba6e1ce5a85695d664c70cf1b28d8b98cb0a726e5cccf2e2788bf93a2eebeb3a0d61b2ce84a8d7b9a6786c81e29bb3a6796a33a4c833d9d1375dca70f13b56f68c5fc3d2c89731a7615d304ea6e46c64cc770423a27e69ce731c8d8b889fb0a788bbadecead62fa346c78e0b226742fa57b5e16b6f4c486cb3ab7a66508c48b995631c8d827db30dd68433e4faee33d371a10bd8c719e9f8d33862bc38667b3e38633d8f69430ccfae6b5831c5cb5e5ac33da52fa7682eeceb3e15ec493735e35eb7a66b38778e70bd2bc2f4a705bc999b24f8b715e3bc344b59ce31e15d624b093e214738b715e6e85799255853859c851423656f0a51429f8739de2ee2e6738b7b062deb595e6385584298e16f30c5bc59cc193e639b203993e618b737422c27c7318673a6e13e1a69f85ec9f14eb7827cc31cd2cc26e59c9f31cd90950a72f4af46cfb)
(br 108
(k 9 14 0x27e27eb585ad3f574375af11b1c918f6956b19b57455d33614c9811ebb95d6bc332d78d7ababf868c6d1992544fc4fd971af5fd5d2841665b85bb5eb985087d9ba37a6bcb30d79728aa761af5cd9316b26637aca831c579f62ee99b5e3663fc70d3757408db966f5bb7a4266deb323d24cdaf1995dda559d8919b2665cc4cc3fc9994ebb86993f19e6886f56f65434c9f9f62e619eb584dd731913ec4dd6b266bbb2632665460d5d0b9aeeb59660cf574b584f8c32d660d3713f624615a507f8cf5cc99aee32a1666255d266d7ace30a2cc1664e84d96ab885984dcb3274274c75742f96a5ac1c4eb12e33c13a7594e09d574b59665e83e8ca88ead64ccbd2941666bcbf8ff5dc4748d99e14a09f23dbb35e35e16ae88e22ba5acb34fcd12dc0fb2d64cdbd0eb2ee6192a33252815e33dbd31c2ce9f89f8cf5dd3757431c758c905792a6789b8ae8fb6bc6496612a52ae20ba0ba4a82e93ac2942ce85a99514e12a6745384549db9a7d85a9653aaca89d9861ce30cb2ad65e84c8dd0fb1b46549566473459c2d425c7d2dc36a7e0b71f45e8b50da678b39ba0ea8faca86947d5ac2acdd16a3123696604c9ce9f88d98627ca534561)
(k 9 15 0x33c17a31ca108b244eb0c491b274d311b09531ced09fa3619e2ce9f88531c214b33442746387699e1224c8ec8698eb16633da1214b90c31891ee2cc9d1a66e827e5098539c6484983c9ce2b4c482e22c8b922c4fc7921432c73ac26889f8cb3b4b296713e26e5acff2cc570ff5bc09f2cc575841fd67326c484193e5dc7391e2e25c8b3a66689ee16717a678c48cf1b42d69f82f4cf6743369fb1205ea7eceaeeb7868d77312be85dcbd02b9a20e65dcbd0d139d3f584d30b31421a6ce80cb31d9d1e41e46591e284ed0655712b42ba459711332548f05718e3127b96664856876b125c82f495584eb2d43262ce9f9855ac55c75a663ca2e6d785fdaf23c27e27ed2ad634c7689f84f966ca8eb16b33d677643acc98738d30c333c16a679a221616633ce7655af067a16b382ce599a2b5ac227e33c6997109532a5acc933213f34c4fccf6142846544fcb51da29c29cbbad6678bb84e9d633ccb133132274d31950a768cb59925e85cc6bd6f33cc98679935ac9d8b9ace2de59c97066c3aa6668cc992e1a364ccf1af59d7710b13f39c236b98b3b4ab58b58b59ce4296668b3a7882fa584e731c658d316b35e59c68cb585e986b09e22ce17ab09721f61612cc9d04cac2559ba1ce2e65bcd33822d66784c855b32274dd1af172aeb121f62ccb38664eb16757423ccf1b31562ba5e89534d8932515)))
(br 174
(k 9 16 0x18b39c35ebf9a6a38b09ba19d34ed0aee26e2ee4fd9b5ac32c6eaca1a2093344bf93f2ee9b96e60862da127e5dcd319b0c5b3634ce1982b58ff05591b304ed0ed0b2a6e5b84fd375ac7f8d3375890d104e8bf8ef51cd319628e684b39773447698238655cdd0c718918b55cc1595992645ac5c5a910a45427e6989d16a454990cf0bf8af51c33c7397f5ad8b16b59c5ac6585a9a25987457f1a155cb8b326085957f0b2afe4ecb303059959567073966b5bb206bd7f6b46bd8b51cbb96b5842ce698cf1670c599e157305af06bd8b304eb595b313b16519ec58608b2b5e4dd676842d44293b3fc4fccd82d58b2ce67ad60a133c6086796a76b125c89f84ec853ac5dc991ba162332cea2a3361774ec4dd6b2741fe4e9d6c4859cb9075b7a45433c2e47f9d67b8759a62bc4e81feb397f5945787fad69fb121664c85dd472762759d2d428e4fcb530616abb869ad605a9d69db12b0834c9505e89546ccf1670bfaca5086794e6386e8639d619e4da7e3121469f84fcc73acb30508b346c5595e3bcc1324182678609922bc36669daf2ce62d7f0cda6e2ae4dcc90c1b5eb38649674fc2e49b9670d4b5e6f58b6cd891891c32feb39fe1925841a49f834d6109d304c96b43226098b59427e3dc60a6e2cac585b9a932ab08b095e27e7f93237a0c15dc6787b8b54fd370ff26ec58de93770d895ac1fe5ed8b1375fc5ccc5862ccf4dd6b04fd375acbf9af2dd710af2c232415e6486bd676cc7fb1215eb5a7617f69cb0832561332bb8d88e8ac2c58d3b061d139c584b597f192d68b597f5959106a4ff67460d991a75fcb08d79a962d4b51cd9)
(br 165
(k 8 12 0x1995dc63c7fb1213f5b43d57109fb3a2e215ec7a6626627e7fb12b39b20c10af3749916abe83b4374698c7b4224d8934431c559da31e1f63bd7d6a4c12642545a8ff0c5b1e312b398b63cb518b166d08c59fe6885085096a769720a11f619e19e3e8fb16619ec58af2d5bf32416637ed784fcff59c3fd8b344648c49611b159c3dd8b1af30a61b1e0b327e11e61b1e32429cff0c91893fc2f5612bcfb365650c90304b28c96fd99059965304b90b91616e4b53443ec2cc7dac21fe18b584d1594d905c9823242e4b53b547)
(k 9 19 0x950c91b25e8ea9b10b531c7357b1912ce37e3fc5ed8f6bcd93442d4698c718218216a6c9927d85ccc49b934a5e8698d2982063a6e6e41b591264734b997b624d90c1189364b90b28b996a352c89b23046e5a5189274c90cf19234c1b4b39b278b5a1262e4738d918d2646246c8993042cedc9e268ad60c15f42643046eafacc8d90344698eb324c703744a9f63443447698e584be876b32d78d2b4264d8926415e7d8c7324c105b8cf63c2dd3711b0d14ddb30539f664833cc931cd90d90b3982688609da5caca17233214259cb90fb324c10af0d31822bcb9364192364738d196e608b79d69b8325891a6664584ca84a9f66c93a0c31a63449f0688b927cc10c92bcf14ec15e639151a62fa4551b0dd27445462c608c5b12679672e4274594c11a616f3746992a1673c42de609a617a6eb821a6689921f616ec58ce8609f6579670af19e26e6e833d932ee63b820ce9676f46f4c1167455e92545dcc786096733cd116731e182b284c92ac29b2b5aae2fe3166bd931a90cf27e5aad60c5afe688fb19334e69464d8b5acd917d0d12e42d6705911853ecd79b216f3642d65997260b6235a12a2d417a454d307392a608cb0ab22a274dd265a90b53443460da2f4d32d43c59511b05aaee7b89f9a66889d0b3304304fb3240739326086098b18e7db7e68c325956647246e4bd0d69322ccb28c5868dad1bf2cdaf177695b9344166166d6b723221bac5acab58b999d03e9a51662d4d16bd950b79661322944e98e14e39c63d652f4fb365610304c915e19d142648fb5dc2d4e7724172344f107d961324b56e4324324c16640d16646498239c658b798e0e72ca609a60cc9f6609de2bc99064b3a66429c29cc72845958b0c73ecd955d47))))
(br 141
(br 117
(k 8 14 0x568624548d956cb787facec195718309fb36ae86453f2b62aecd96e2ba2aecd9860c9312ae8d92c27faca27e1af60d5b5c42ae538c38d08ff1da3248515a15d2dc67982b2aee2de60c59c4fd775741a69f96f3b41f6d98be9423ec9bade6bcbfb465741bf59cbf0b39b21b2394fb5bd8316f0a768c1b2ceb0614ebfb366186c8478439422ee9b99530c29c618325af55c3057b3065cd5d17715a29c86839436982478728325891b4a10214bd674f13b4cf0a10c965423c39567189284ed16715b2ce619b214217a2fc4a9b217e708c93ec2e6b3aba7fab21660d90d962c60acac384f84e84e98235eb8962166b29772a4304ceb36d4827cb30c12a5990ce9422fe59ab233a083674a10d31f461cbf99d0bf35e366bf9825985dcb3306b0992ae8ac87d15d2cac585c99d284ed009f584d909f0bf2a55d177565b32cc09f6a53f09f2fc5b8cdade69864864ab2365833ed47)
(br 127
(k 9 15 0x1722a416b31c9905498e648b5864acac49ba16b1ba624ac98e688ac8ce9891896c4a90b327409d67559167166c48b399d1962cc24c5d0b3264a931ce1059d5b142b5847a8e30aac8b394b2b25385dd4b2c2638930932ec5f8bb86d32d5b0a395b24ccf0b9956156b39ba147296679468b8bbace5845b96329428ec599e0bb60c4759d56c196b396337414a1967ab26479a22ee32658d6502f55964c31ca32e69f8b09472945f9f60bb96b284b29613742d6594dd2ee5656730cd90b10d2b12132624b156c2f55d2c608f364c3058ab65f41b2adb122ce61a2e2b61b25d8cf0d930c6445cd8d15b67c56cd95ad770cf0b931c2e434aad9b21c356cb362431cad0538fb36461859972b086cb62b284c8c98639665c864c933654706249316668856c9309916625cbd30c58c215a1166678132688574b312e5c9261722cc85085132594bd0c4932508594831422cc4c8c32b4c71890bb4fc13a558f6126678ce8832dc618b38a127e4c9b2ac9ca12632c18632c6d12e15b2c22ce64d5967c30d6b1476c42c6186ca96b5658d2ccd109917e2ce619b23362d6126c585659323c2e6ac96b2ccd10ac8aca3a11ebb9a2b086585c942768166ac90a33a2cd6129c5ac2f42f4a1564c333cf1)
(br 125
(k 8 12 0x32461aae30c992ae8b992192558b796528c6195e5b9820b755ca9048982a382ad3f5740c74fca909f2dc639a230c6189b5644f8c363ca906889b63c9934cb184d992609da1575aca383faca0fe684c316b2ee18e34d4716f59431d3f26455c17d55d172ee4c855c9915763d6b6242b460986c793f16b0c32fc30cc31a647b1e1569fbc617a304344a568427e419420b734416e59c498fe618c727e4cab2728648598c30a12fce502fd6b574b29472ae549c21ba2c2bb8c297718f55c6156545c2ec63858dbf2bc2bd9319362417edf8bb9421a62bc5face2ce2cebb96635ec9a2e33a0da609890ab9633044cb0a31e5dc6bd8359cc35645dcc984fcbb18e1592ccbf0b3b7e63caf2ac33663cdfab24985097730c30cdf96717eabad61652ee59860cc727c1364f85849f6a4539a6132182ab8468c193eb089f8b3594bf51cd9)
(k 9 15 0xc955c27c27c27cab94e43ace26c18b3757f5741823249b33c09527cd90a395e2b251cd916e4e8b08b5b126e81664a9b21665499e06c92a565472d62d6ae8254d959d153842dc588ab09716737425d771bc1f42c49513667861d651652d6b38b12fce50b7ab227e5b85396f0b756d6b0b12d6162538b59662de17f1bcc72ac63c595b12ae11e6c96e2ca0992ccb12fc574b595ea38099574f51e2a3830464a8e2eeac9da4f8be872aca2ca2eeac97a16e6c8af30c1b4688a90d90d9564c31891892845c82859d5655d069186050b42acaba2b22a453a8e142142c48509523656b3945ac6255d3745642b25085186d13e649822965c8b29521ca2c65ecc11892a45caba7699e0284c11b2395592ba6785f8c796e1665788a8c11664f86c8ed33c50a8e65a2602e6b7b36624d156419e33e14a326679b227da334433d5d0ab18f364cfb0ebb82dcb39933643265dcd95cc5bce505bcab0cb6ccbbae618214abb89f6ccb397e13eb999356464cc38b7ae65b9b25985c472d5936433cd1aee5f4a356c5cd5d09131a2e219e648498b8849aca598cf63cd952d170a315617e5b8b9b3e0d928ccf16f1732de678b98709560992acd95fc13255b3e5982cc2ccce9e20a366cbb9a21a26099e19e2fc689c217e2e65985c45e9666142f4c10b339414e5e8e5294ab0bb89311a688b3142679b2ac8d885f9ba189634cf17f5ed5d5ac33a56c6bc3dac2336b58678dd574a30ce996192364ac9712ca5ac9364c33c374728429b25f84c86ccc9977264d9116c382fc5bafe6bc264bf64cd92ca4cb266c9591825e8cb16132435e31ea59b2678a586cac270a2e362ae86083f93e2b2488a305648564cd90d9b0e5ad77344b351cf7))))
(br 171
(br 96
(br 172
(k 9 17 0x67a6e7583accf2161deb59e206195d33ca39d60f13445fced42c30cef057a16b598e0bf69c30d7719b42c7885fad6346b085dd335f42fc68cb595a9b9ce1d63bc2b4e727415d172679ce32c58c12a5da6e274729b2065ae6858932ba5ad132c60af6bd330cf0ad2bcc339cc704ccae9762fe639ce274dd0e53b40da474b50b78b968c9b89d30c5cc68d990bf4dc4e8b95742fcbb96f4cceb0e719e19e39cc30bd19917a7385a8eb2d63b4cf67442ce53c4a10c721e216678789a619eb59171d6b3842cd115d2d643ce516b22e678879b20c716734c34daf42c32d1316f43c679da18617d6cd172c62ee12669c284cf31e32d6368c22c13a61b86ae82dc5cb46574d318533ab58e0831dd52fa34daf17d67d3339c34d0f1a65f43784eda369c4edaf68cbe93363cc30f6276b594722e27666c34d7d21e4dc9f034ac664c698cd9934dc7357d33c2fab18cb0b506796130ca515e4584e9a61865f53339cef0d3aba0d35759b0cebaa39c6bd3b05a99e0a11a4649862de5baeed183365f4c35dc5ba667591e0c93bc2f4d913b216264619ba1de30cd106895e738be8388c91868b8df96f5ac1ed470711925b83bcc3266738d38b72d6b18568e542cc71330b72fa618bb89dade42c5bcb734c5dd930e758c2846197d3261a64ccb710b34eb198e16e30c6989db861af63c85885aeeb197d117216395935848f023c57a7666cc316e176276518930e52dc9999363c858e1861b365ac15eb5b4607f4ecb59bf58ce74dcfb)
(br 196
(k 8 14 0xb788f076ade35e738fb18e5083ec3ec9d374326679de1527684c84cb322e6664b939c44c5c88585bda5264c73957d0b997d177694ed0cf3950d1170c72fa7d82a42a5c15f4e70b51f65f45f4e718675a3a069b362e4ed0ef1a53ed170fb0c721a2e4ed1ca858c59ce1a60dd34d0b18b39db30638ae91e45c858b0b1e478ed1ca3ac7790b2e5af08f17d56dc1076a16b38cd8ef2de11ec78b0af67d986b2857863cc317e6c8698be95d30c4dcd08d2992d185f9f67585b8930eb2e4e518b16e30c9b87dafa738294c31a614a63cfb0d3061b463ec8f324ef4ec11e2fa7a876ade698dd1ca2ee2bc1ba9bb1e1ca5f8c5ade7d814e7aa166785f8df99e34acf844cd1a6e16e47b1e738192478fb5f45c8cdade32633d373bd6b)
(k 9 14 0xd799b08f1e23b4778fb32462c3ac7d90b69c6757369cc596f342cda8e2c22e4de877a76c783c5a10769926146755d1f61723b50d132e8aee30a3256b08bbaa02948a97a38b3a649c10c92a43250d5f45f434c758de952779171da595d50ed1d6b38769671a317d45c3b477ad6ce876aca5e8b59672ca21645cb5afae08d09771375955d0be9773742758f1472fc698be9da2d62fa9d91728e779f61a63264ec4cd7d2ca76a1a64bb23664745858f0c59d63ec2dcb09cea386cc29d8f28e18672ba21d630c66cfb7a434ce74ec34c186f49ce3ac63c619f62ba64aca2ca3ed6b3643a2d983b5171d13ecc90d3a2e22e7d87d942d087d83ecdd1de10e7291d45c4747d9ce13e19e34d171ca3b47da16be874cbfba25f4b396117d4758f0ed0ceafa8b84c9e911d324fb0ea9a23168b86984eae67d8b984c8af5dcbeb3ae88728fb17d26468b423366fcd0abaa381f669bd20ed325cd0e70fb3ad1d0778eb325dd0c31a23b41e2698ed1a2394990e52c439ca38eb31e3ecd904a98612a274fb2ba0da76992e88738ed1af68c1cc699f63446bd5d6853b058cbf1632bc39d8f0cd93b30c39d630af42de93ec2a44c9da2164dc3bcb908f21a59cd313737ad998b5745f4c79930ed28c18e7d90d34d1759599)))
(br 101
(k 8 15 0x15d15e4e84547593ab785645493a6657d045499624395591b2638087ac6679a219e72ab2364cc9e21b91b2152348b5992564850e52ee64cad8c286c8e50e52955b66419939c8590f56cd32642b6b78ad9975f5891ca3ad590e55bc548bb8d33243959910f3641ca4c85a99236452d895843329d8688bd19b61467ab25acf118917a177564549ca0a5395995f59d23c6c4c4875ade2ee5bc9d0e731c6244eafa1b218956c2655d39476b32185147394b1b62564565993c42a444ce53321d64e8b18e1159312728d931c30a5e8e5152664f1674a10b918f43c11e6984b9e23725f50f1b35cd0b10b5ac5f4eb59c27642ce503c4ed25c2e6ac96b675850e50af294878858b197673aee17743c1dabb9ce1b31da72aca21e21e72afa33eb5ab616b58c2d4b5ae61e20e55656339c6c863cbe9ca32a788b1aca8799e23a39c16a738738e53b5590d92ba14e565a30b93b53b0ed116394cf3ad0d)
(k 9 15 0x4b9ce38466c39daf2ee698594c49722742755913731628e22d9909d34cc93ac0d3624c70c73162649d2c26e83acb92b22a45799e0af1a230cc4857b0a56ce71a619e70831c70ab212a274479920a7564274bf04cc791c2ac91e0bf14ebb93b1eac4827495324d33acb50dd1472fe2eec79635fccc93717ead8998ad9a25282849b1866e9ce17634c61a1e03ea2e6999e04ed892d414ca72745dc29c13a53a1aca85650d5745958b34c2a4c31774cceb3642b21a215e9b89998e6c9ce1ce6e85e8c71a27d82e42ee4e9924a8acaba1925e9d68a83f868ab63b423c33d0d1473ac6eb620ed3acb90b3986b0834cb914a4546e9321722760dd34d472ee4c85c86e932b2822e3ed65265610be932ceb322ca163594699ce2ca759b218e106869370a51a221a42cbeb6e2745dc678d31d6428af6746142de7d84788339ca50c74542de7d9ba0c72debbb3a4c868cd11a31d6674c30cf45c67464cce9322fc374af3ed6156442c7d8499d62b618e7d87d97643c858d08b93acc318f21e42d931592760573ad770eb56c2a46c99e2ca6e9a6c49ca1772b6858ad9a227651cb59de1631476645cab609715e6986893630d7739c1da1a661ab20ed34d3b0ed192a39d607d1a2778ed1c21522e418eb192e34ce70ef0ef34c2e4619ce2bccf09d0a393b274c9049ab20c7266ac8f2384c485dc9d91e2765dc9d17731cc90c92e4d33acb518f10b51cbe83ad472fa5c83b47da1a4dc5caca172152d1aee30a346ad8a51ba4c8366c58af33c5c8a51ba1ba4cad61ba0d3344618638dd3ec33ca96fc1773ed471472eecdb46cc88598f13b2e44ec9919316f56c31cdd19eb5b1206194a5dcfb1bf3ac4ec675853260fb1a62c66196e3ad7768c15e7d9ba18668ccf0c30a13741ba2fcb71a6bb8c99de14259ccf5ad5939431251ceb0c916e312759f63bc7385c9ca1f618e738bd0b711e5ac31cfb394394cf0eb32559454ad)))
(br 176
(br 91
(br 172
(k 8 14 0xbd0f71a61a25791538408f2d4bd069a7e15e3c9a216a4e9ce01562bcb518ece9a21a2599ce608126478bd2ce434b5060a3a619d60993741824d85cd9529c0730fa73966b582cad79ee8b97a2ce1f44781f4429325985998211e2b64b86bc7d10a598598598fa9f9ce13e11e0e60e4b339c8b90f2941e42cc99374d119d3a2869b21a20b56bc75982384344dd1991828a9f634ab798329c5faee64d9d18d3aa868b290d6e442d671674dc24cb28599ce2bc15e739860cf20d0b05996339c2cc7398606b39d0b1ee4c82cce734daf0bf35e33a7f8d30b539c674eb19d42c374738d7a163ac674c130c3a2ce828baa86b4631a3dcce82cc6c9fe634bd8d36946d4ce8c799d694e70c6b4a5ed0b5ac35e35e5cc7b20c6bcc30b92bc30cd308342c21e11e63a1634c9945c3226bc5a99d115182d29d52640dd30c991a62cc2bcc131c5bc30caf17ebd8eb0b50d364c6085796b2de638b78af5ec833ece5)
(k 9 17 0x3dc27e709a628e7593a0c4aba70a2a2ba62c34418eb5b1273982165344618a3aba1896344fd7b18eb5839d6b20c18ea38a3aba15b20d1708b98e18e618eb595af09f9fe3ad671170fa30434d672bc372b598f3062d6c493b0c13623ad472cac59ca5c88a8518b3304575671f61663745288b8f7454e10a50d318e1666e93a1a25756b1665dcb297d08f2ba27eb5a8e638ce8fe2d4878fb3047a447434d6b2f4688c4aba18351c87b328a9ce2ee13f13f62c4fcb311eb59ce166a38598244b33dc618d359459458a2e1bab5847a8e2ccc731232c5ad8d13f5ec31c31d3f2f6b2a161893445d85998e2d6619fe3ec34c6597d0c3966b297743ce52641f6bb9890fb13b08e93a7d8c33acc10a389f95d17a3e96715d23ceb1961d66790f0659d67b8d10479d6698fb2d4c90bd14e0c48ff4fc6087215b39c9934463cd98ff306c3859986059d73394594d115b2f4f71870d11893959d2ce7f826d3f0bf62c17a3e8e5072a7e4c96613f316dc989344e71c91c2654648ceb12312c3aba073906ec8c14356b06bd6556d17059967374bb8868738ff6bc21e599321ce43db756c15ceb4ec3041ce294991c2324d78fa07392e304679a61ce8991e0a71f462d5d3ac0b61cc6987284887d14ad684f973366ca869cab07d6cd653dc9906884f88f264f704287d2645296b39db91b93ac648594e5384b351cd9))
(br 96
(br 172
(k 9 16 0x21615e35e5e9de34c58cf718339c69c39c7796a4a8bd33c698d90789867283bca334442cbb93b64da30ef2de1ca1de67b5e3647b86bd5b39c1a277873475afa618f70519de8b89d97d42c36a7342d5d55f49d9ce1d62ee5e89f8e760d5b0e758c60d7d05eafabbbaa2fa17a4c9ca0859a2d7a761d15f593675a323c1ca858729de17a698e19ee3641a6df97739d6b0b997d3265e85fd5b39c0e76bcd93263746d42c639d770c71a69f95b69431c31c5689339c698739eec885fce722e1ce878d30e73ddaf6fcd1063ce76946fcc9b6a1ee39c34c7ba7ecead6598d296b02650b45cb59ca0d29ca3456b0659a267832c67d935ccd7a2e7b8eb59c0e6aee0f669cc9b7e594d91b4214324e68da758429ce3743243ac6189b9af31e4d84d95e04f9323983995e2acb3193276479b208f34cef0af0e215a639ce1a518e4c9b509d96b6945ad8f734dd2f42c6d38859464ecb38b982bca51865198e0e618eb3ad62de31cb5863aee9b842c6393727d930d91672e637eb1b4a17e34e778da1676956b0ef64c39c7796a5589f9630e75dc5ad9319d4ec8f34442cb28e717d11e618da84cb4a5946d19312239c498b39862f42d4a50ce8ce98631daf19d64431d7d163346d29324184987b0d916a17a4782a98e34a36865264af394fb)
(k 9 15 0x35e0d139cb3216a389fad62d666430ce559419e4a8e55f4b383ac51ce72cc63d8b2fae88ad93f35e62c778b5aba2767589d8d79675f430d8f14a2ceb5873b1672b125c830daf09562cb695d05a98b5b5ad0394c73ec658d30e52761ba2ad6b3dc2fa9d8bd8cb5ac7d9de2d6b587f67c70cc72f619f5ad3b21e2b65ac5eafa63ce762431c3bcd30dd0d643cd30b523c5f423d6b31c619ce4a8658c318e1e26983f86596a31ce703ed470fb5acd31967797a0ce9ce3bd6b0859cea3aba0e1b1227ed2ad6366b28d799f061a2e87afa19630d8f395a90e71651cec783bc3dcdd10b3943742ee7db7ed28ae996d6872aca15d1f66396539d4713b0dfb5aa394acc9321654ecbb8738c893734ab2ad615d1f69d8e70fb21a67cce9930bdaba3dc344fb4dc6b5730e76956b16b2958918905ac2f4692ac1a4cf13e7b8d798639d6563c344ae87d8ae9ee39c39c2e6d29f61f66949d0b6b921f6d4966d693202f4399ee598699f639c995954736415e15e6255d06390a5e9ba16b42c619a615d2cc374a32f62d4679ee28e14abb96b07b14e2fc5789d85ea8e4f851cc7294fb17730cd904f8638c33ecd33bc5740f628cfb0519f62cd5d51c1467d82ccbf08f27d5d4ec12ab293b0ef574c33acc9))
(k 9 19 0x728ad9150e55f4bd0f101f4cf3c4d1047aee08f56c64cbb94a4c9caac8a3852ab2cc821ead9ca2fa5ad1505dce508f56c99345890689e216a678a515d17a759920d1564c49150a38bbab2624e529433c47ad66c85e8d29a23268b8ddad6326a38c98c99e23946c872ad6c38b294752c0b90ff264e72f4758e11b21c3326b59caad8bb96b058dbf2d661d7716b64ddf06fcf15dc5dc4c9ca28e5ad9329c332a3a2ace861cb9b2a37e3fcca9912e6b58ca864ae6bbaba2de4ec326c3a8e5ac1a2738565bf15b564d16545dd872d67899913a28e2d6aca2a332344d91472b261ce513b28e5ac7faba0bd45445cb5173193564bb9a21fe39c8798627651d5d1731ceb594b16528e5ad8711c352c393b16f0c367c67d871b2ad8a3a2a30e7599329622e61d0f23ddf74cb30395cb072a2e8aab22e6b586e5593622e6ca96b30ec983756b5741bf0d345db3694ae8cf8da8dab3e6cd172ba655731b35f57759c3c42d4e500cf6fcd1346ac96b3c5931591592d6c99b213b1a30e7655592fa192b58d93c4274e106c96a72ab60f22b26c9d611716a3c8c92950d)))
(br 101
(k 9 17 0x998d91723fc2e4644b99fe598d48d91776250d0cf2fa1a63c4638f75bd776a4e719e30461d7d0bf98770d9d0c330e3dc9985dcef34d6f0789867f91e0d92a472932304679e21711b278b3a1ce3fcc70e51c361d7d2de5081c323c7bb3e7897f0cf1a6b787b87b96a386c38bb08b31cff2cc2e43dc2a4b79a6c48c488f2de33ce51920bf91e33dd93c43943dcc93040b75fcb79ee3fcd94355b1850c96443865a8e198ead83dd5b1fe6caca3222fe61cff58c34c34cbeab664c39c5edb318764c2bcb79a65ccb305987f9b22fa60b625087f86c98ecea8e1a670c1b2869c361c30c6c9933fc3fd7d0ff575671930789ca15623c23cd933c39c4787bade528c167416f304614f10f1395ed3120bd1c361467ce53c456cbbade17f39c5298ece9421fe56c609b516f70434e67cff1bf5bd9d0f715d6747287f9ce2de6985bcd31ce3fdc16443fccf831dc35fd732cc1a65cc2adc3216788598638ce9b2b99feb38768cd9e214a7285bcf11ca17f5ccb316716a6795a0d956cc98bf8cf5cd890b50b319e78867d733942e6598b199e6c8528cf66d9d43559)
(k 9 17 0x1730f72643645ca66684342738c90c742c2a44ea7e3d43d49d09939cd30d3324594b90cfb3670cc76a41ee3d84c9ce33639d7109d234b29b2069b7abf8858f74fd890738f734ed88a33863642e59f19f644b999ec58684d31ca33c34c678e5624624d90b89b2624f743442c7b85c9de0e52a4cf1bd13f2e4b285c863b3ad09ce1de3dcc90b32e23ec11ab885cbd2739b21333dc6842fdbf17b5dc9f9ce1ce1ce898f733c674ef625370d0ba626e1cee196f2fa1ba1ce1ce7298e17e39cbe87bade699320f134c2cce719f33cb96a40c331c679e23b46e9921ee4dc7389bae216634c67ade6c82644dc8f192ce9de2260f5674d319d2667787386c99e42c674ef4dc31c678728cf1a64ccf743442c1ce999de33c386778f75bd7d6255b1a12e242c18eae9925f434e3c47057d23c1a6649663edd90a905c8859a5264e71da3ecc70638d09653d58b0f53c4b78b2afa2de1ce5958b2e4d30699da3c434cef3241322ac639663ecdd6a42ca1ee3ec1ccd29cef497162c34d6f365470b996633c7041bf644fb1ced3867cfb5cc2846d5bf69433ec98c897f6fdc318317a5cd6731c2842265099e0b3364679ee1333dc619133743263753f1b21b20a370cdd326c79f619e0b36fc71cdb9bf284bf98e17669468d89364382508c79bf2cc63cfb70c7053339c31cef4dc3dc698678639ce614a11711ca1ce688739a61a27b966788644e09a36f4da8898f71de0dd644fb6956f073873a3ad299b2e61ca177704d1b4a66d6f0999ce13339cd92741cedf8cf0e55bdc3059d731733ec6fce719170c1f6705bf2ced298eda8618574b88bd3644cce19630b55c4284cf073386bf8b71832c69f98e7385e8e73dc3422de4c98e6d439cda9b2728639de9b821467ae219e5e833dc361425414263b0a16ab89ce1bd16acd8df96716ad29a218613226cb50c31ce44cc7394f167559)))))))
(br 176
(br 174
(br 157
(k 9 16 0x39c5cce134c1a6878cb3940d69837456f644bd83a4cc9a96b58b0e705cb165b5731a91d2bd874b06d08b39a905b8649e60b92fcf70c93bd7b06c9927145cade1f62e5836bcb6b126086c8648b59b2c88d68d6b4a6558b1953661b22fd6b634364244e50bf16e6986485bd9f5acb6982c48708c10990c13cc654c49d2488c5859af659c74b52325a11831d2324644bd86556f366c5b522ce1923fd6f10f0af1ee3fcd9655890fb1e61b27f922176312699c2d79ba04e9b2325a731a33abd86499234c5b8c172c6bdc302ecf7182648db96ebdb12654b68db98d2f6b38324665af655730c10e51825b860b3218264b0617217a2458933217b624c10f7332b98304e9332c184f999306304c9684eb03bd8d0b30e91fe0c1694e71eec4b3eb58d786cb2231ab58758265af386324d3166c4ade1820b19ce6c8ef18218d2dceb6bcccb063221923a5a11a1634685991631923641aa365af33e1d6d3b32caae6ad862cb90eb18b34c728c118b182e49d20fb305890654d18f3694b9b3e16f69416f34c578bf0f768da562434acfb2a6c87b858cef304738f35ed6b0698cb1825cb321e62cc364658c10f3665a50cab5e1996bd8b34c3a58351c58c5986c9632f67b8579861ce698ab9f61ba7985c9d60f72fc34d5707b97e6cb9e0cc9b26985a8c5999364609e616a55cfb1993ad6f05d8b53a439cd9077196728ad8859ca1a9224e934c3a4dd0d93ad0f2dc1d63cc9d1af3dc6545b4ca96a308674b51e40479e6d7b2a62c6ac28cf70bb34d891950eb312658c49e61e6c5b4a6c8655a51723b21f4d92dacc8d283cdaf0798d262da56a4c132577)
(br 163
(k 9 14 0xdfb162863ac6fd8b32ab797f0d29af62cb70b7332c18c896b32ad48364748d796ec58c5ad60e934c2dc69b16bf8ccb060b55dc0caafe4e98e2e25a8c13a42e2bf9910698e95fd950e11a6b885ba7e2e2c38c16a58b1a91a9694708d18d19e6caaee6c831d9519136583754e718717f43416ad29875dc5bd431d21c93625c9a532a16634d8731619260aee655a906096e654e92f42dc608bf8cf8305a535e63aee60c990bb8cc966d79431913426643926396ec58275710d7b3ebb86096ad49720b33848a8c11a618b6a4ca9ad2d4e939c38ad79911915bcc39951875dc59aded48cb61c2cd7f1a935ec58694c1196bb8cc9911a935ec59e61776a457b2a2486b59132a3221e6d7afe3ee3046a5b36957727e6bd8b1d932a6446fcca8d9aeed4b0e5b8c89af30ec19b2d5870d872de1822d6c39d23f21d26bc609a50e92263ad876a5771951c21ce5bb0607d177384b518b304c90c5b521ce32d77192cc84887156b384ca89f8745a51a6bb8ca97761da90911876a46a5950c3aee7096e16ec19b2ce8b780bf2dcd7b16d28c58ccb5ecaaee2dec8862cd31e666462d955fd57)
(k 9 14 0xc118939c34c609d21d2708b78749960699c2748678e92e456cc90ef305730ad9d21825c861c13acc98e13a699d20c72e4c1684e70e91ee2dccc84aa2a0c96bcc10e71b33dd5b3641a6d2874cd9983674c91c910f2ce32aec992b982e660baa1d23059d17332cb387258b1733166cd9955da10bd1995cc30cb98e93645182ceb99b261ccb3fd770ad8c96bc0e53fd771773fcad91235e5b9b216e8a86bd71304d0b3a55d8945c1ba7f87face15b3fcb70ff26e59ccf18b44c644ad9ee0c4a7e3041769fb0ea183529fa866c8364c4b7e0bfa2a6c96ec58384cfb0e1a161d950ad91561da90d313f2d456cd96942dc684684af6a4c13a4e719519f3863642647797a364364f30d916e74922f2b121963647146fd890e71fed0966122364cf0e50e939c2dc2dc893655b01b2c3b761b29bb1218739ce9454e1077af65dc78cc586c9bf39a60902889364f0aee17a39d3f625a504cab61b2e28cf9c315b386c498218934c6ca7e091182c48f29c5365151c36545ec3bdc3685876a59d0d885b8fcaced08d28b3a2a16e4e89138446c578c70dd2ee56c679a6ca9d228633a64867d87061ce7384e9316458c58d31922ee39c394bd2e4b77242e25b4635ad2dc27e1e6b38b39ee3ec264b31672bdd9654d95cd6b0bd96367416ed3995332b98c59ce33ac18664d51a20d32e4e90e70b95cc748cb39467b421ce1c23949909d32a748ca8996645cc91058cff654b696b16e6c9ba1b20ff36595342122654089724d9384384e90e11c93a448b521b2ccb3a0af0e539da116732c6c9371ee3ec7995e1ee34c7d97e5fc3cd6f2dc0d9665630d39b22bcf30cb2ccff6ac72459c364b966474ae6bb84e9770bbb3a5e8384e95cc2dc6184199616eb99721721832dce516a7380b35ecc19733ccb39263661e6d79832dc3165baee1ee6643a4e50bb9ee394b53fcd93ad41)))
(br 138
(br 181
(br 199
(k 8 15 0x729713645c4ca9d233a33a8e8d09722e2684dcbca342e6870b8a14634e384d90a33dd953e439426e2e4f94fc32aa18f5b8ac3b521b21f9394b89d26a8e92260d934cfb0fb30c678ce8b88e3a7e749ce15e2dcf357c67cb9872b421c757d9d62433c778f70f96553707d8e7312ec9e90f1362364729d21c26c46a8d91d27cb0e02e4ef50c6c8e5143255871f2d4b1a17b38a38ac89b17ac27e7159f2c63225b5876fc6c5b50cfb123659d0ce8739d2458b9a86c683a55f33a3eca19872c617a50c6259d19d3657b2dc61c5c5916a431a5e9710ce9aa5dce564dc91a90ef56432cac97b1b2bb8c30acb52738a18c31b9364d10e11b2c486247495e0bdb526197a17a30d771b93121772ac60ab2658578a71a632c5b8cf3646a45b87d847982ac9ce728738d119e1a22e45e9a65ec6e4ca8e16c417abd9c5342564c10619f6112384d31ce3ccd91b11e6304f73e5a5)
(k 9 13 0x30e748c49a530ebd82bc4dd713a58d1890af3e4c983e4cf44c32ab885398b17b59cf93cc3e49f8e930e58ce73642c6688e199f61c67c599ca3a461d710fb0b716f3ec69467b267287d8c315e33c694f33e461c9b9932c6b89b231619f6ec27e5a9660f9365b161c16e3a4c70d12d5a50d958ce76e45c4ef1ce6a8d31c21de166694e73442f439d7b31a32c634af394384b7963354658c383bd7d694d32f43542dcbd18631a739ca09139412272b92122688694599ca60b124c85eda91c26546fc5bcc3b521c27396e16f695a90fb59d890a50916a5b93946c5713643940c36a4e516a294d90ef32c739d20a5304352d29462bc62c15ecaade61c7097b6c42942947095ec68678b19a223a6984fd7b304e71670f30f32bc57c3cd3f39ca50618f329c678af0d316339cb71f4264898e7384644c3b2a6c9f2ce8ca8c131239c5a8b398e6247c87cb8e62d3f0f334a7cb163ec22c33cf93a55f1a50f76dd672fec68af8afb9e59cbf8b387082ad6d32a385a53e53f6c431a2cc1c25198d6946c9f214e1567b8cf59d9f02ce579e60b53cccf18e1a53ccd31f69f8ef64c5fc362a18d29d2778e713f36459d9f61d73))
(br 139
(k 9 15 0x4a8568ab0b3afa2fac48a1ab2659ca3742cc5c46656f05a8af5c46d0b9aee728528e524ccb3a41a25782faab9aa28e55cc10b8b1e61cb7864d575dc2bd836748f06a8b52bc55cbf18233c1472bd991770b930ce532ce90d50bb344664cf14716d2ee688cf2ac5ec52c3957b5f45ed770bd60c2257d16ac78be97a176bbb0e0bdab2729995ccc30c11262fa5d8c3a8e17d2ed7732d433bc61ccc8d50cc94a354c115715e748344af1571a2638ac85797a55cbb3745cc618ac90a0832f423cc363c30c930c7186674624ac982ab8398634be91261844b22579ca0bf28c5385f9561225d84f8355871f4b304497a2d450cab13e5785994a2e21267c87cab2294c3364fb0bba860d5196be86aae21432f5776741f62ac20ccb64c384b3146c786e8d50632fc2f4b387d32c394a51891f25dcd10f90dd624b35ccf70a1b1e196365711475fc3a664d8d15f3656715f0794742e26c9c2654acae631e2f461cd914715f635730b98778a764cbfa8e2e6acade09f5bccb70c5c46c8474b90c13e461b1e1f2ca9890c78bd2dc2da2e4b73655f2ee68817763d8750c63c166c38c13655f065b1e196b8a965d9a619d61c748c6966664176c79890813645c431c69b327484748f3055f0cb0d7b4e5fd733061d261af60d36ec3ec6ab4e0f6182d396618f2cc33a618d3966c191e14a34ec795a332186b88b898318731e5f48f2cc699d217a0c168452ae265a9607dae6608bb04e95a264478ac9823a4c355ce7)
(br 163
(k 8 14 0xb7177306d496d0810b72f5951c26c9ce1ce65832db133e34c599ee0cb286d88d33bc64c3643e4eb61c66432d8750c32a698c71871132dceb0bd3cd8b1873320bb9d6c39b2ce94e0b91a55646c92a1a66e4be8beab25e839d870e16c46a4ce9b2b886c57103cc73966b89b2089354738738ac9aa32c990f30f32cc46ceb13f39c699b25eb2a5a82de61cc9a86778b30ef04759d0af50cef28c1327798ecc82bcef1a67c8498518f92bc2bcb31771f25e86a9967b832cc70c10fe7c9ce19e1ab1f40fa479a630414ac38c12cce7364d118b1b319962d710f33661a6d29995dc1e6ca8519f2b9873873b060c5b3ab896d364306598d363c39d7d18b5cd4b19d0f962c1e66389f1a62ac3544f9661225f9b21a61566cb1e1b26c4d299919d0a3304f95cd6f1d51f21a916a4c97a0a71a923cd31562365f9b216a09f2cdbb39c3acb761c3542f4c11731e6638c89a21a32fcd955cfb)
(br 142
(k 8 13 0x77833279abe17a32cabaee19634c678ef63ca70f30ef17108f2f4f33547585c9c205c9264a8af18d2f4cf0acae26596a17a67423ca319e35469a86c78a199631e55c658b895e7485e9d617a2bec785ea962bebd870d8f17ab78b798d17a146ccae632c3e5573ccc31571d55647b84798215f725891765e9990c155cd50af9262bc2ee7c85bcc1564bd34c15f624bd04f8ab186b9b326e9f60bd15ec181965ccab3bd7719957cd119518926458cab98d5640d32dc9909930434ce9196c385682c8b3304304f9059982182ce92a1825c4b50992b25e9860b72ae6a8b50309aa264bd1860921fc5a982306296b88a5857cf35ed9931cfb06099919932c890cc8b5224b70c109315f304c78cb664664608d32ee5b9321630ab5ecab98234cf9344e7)
(br 175
(k 9 14 0x1b216a0f66c86c91e678c799d19e5b82d4b31a62ec36459833ac39b26996e31c1b23e59d30c2d4e943c0d32d46cd873642d4698b32f4364e9074aae33a2cc7482ccb723cd917a6185a8c30e51a6498bd2b4eb1130bb24c37460cd92da1b2709661b36542cce134c63c24c698b35647a45eb1231a68c745953627496a17b5647c8479822cc3ac63859b5e1c22d46091e1666c9ca364c38b30fa65470b3a5b85285ec8b0ad31d711f2749860c30c317130e69b3a2f8831361a63598362c61c364c3986478796ac9f97b30e189364e5070b0e699665b8cc8cc9666a8d098f08f294c1344e70ceb222f47546c8c597a31ab8852b3a3a42b2624bd1591d27543aad59b26c571654b51572de34ac687cb3a1b23e5b10f915e7486c8b795e598d28d29d263c5999d6643e40b32bcf96ac6986acd95c436599654c33cc0e53e4c302bc638acaae728539b2618a5364234f90c32f4364529a21b2638ac9a64f8ac84798607334430cc70732fca539cc10364e71265d8bf18e13e69863839cf923cc33a430431cbd12617e31d570d98b8ab263c9f09f30cd905f17b346498665952fa565731992b2c19ce6a8294c130e31e2d4af0bd1a6ce8498b30b3126bd8bd8eb17b31c5a9861665b423cc361ce70d11891f230427463af6344c355cb70e70d51993a439cbd31c39c638c497a5a827ce91ba578ce8ac97a5ccd30c118611e3e4af0d516f23cb30a531c7647c87c8b329434d8f29c34c598c759cd93ccfb)
(k 8 13 0x63cc30ccb4a7383bc5d858cc36e577034cc369458d7d63c3bcc6b06a182546c99e39c3dc738698d53cc304cf2f41cec6ae218f2ae778ab8abb1e79863c3947c93aab99931a738146d298d63c2b423c6096e3323e4e939c8dac661b5e0c18f31632ae73b5e59cbd0d917d3065ebc20be8c7ade618b99ce5eb4a06c9e60b99566a8ab859ac67396a2b658c6bd572de6197aea8d78c7ade1ce30d6301ceb1b5e6181b2d796763cb5635710b197f3061ceb98c7ade61b32ca85783055716331e176b99561565cc2ad7d0b77242ac6e8d3694bd0dd1a6364b993ebb855cbd0f93640fe7288f3946997a08f394af17b3658f0be97615ec7ae615e0af3e5c35bc5c43e4d90d963cb9b066181826a97a2bc3565e95731c5bcd30c318e3065ccb31572de538c986459317abb8529f257967364f31571d56cc5f4bdb1e0bb30d7730615eb985b82bcbd3746a8b507f17660c5f8af3656339cfb))))))
(br 120
(br 216
(k 9 17 0x658a598f3cc3cc69a762823326a9711a27f97d19934a5f47d5950d5b2ab88364d31413dc29c7957f32d8751c2bc3dd6f0a763c2e4ff0f31711ca2f4ff3a56b0d318632c10aca96d2643cc468851a630c34c799ce31d713aa66427668afe1a242843d992342be6896b59c0fe248851325e99618757c0f2264cb504b58c3394b90b10bd47448861c852d630c5c48d0c32f4b93a418d6549916d224d5684072b8a5f4990c35c4b90b9199474be85cae25ad930e50e5754394112429a21ce254344850689ce728688af9ca61972cc91d68435e618b89727484c8714394afafa61869a8ed78d7ae2d49821a2474a38a385c92a394cca820bd3a46c8b90b9634172cc8d93442e4b55c42c67f8b19992be55d8f16f51cc1b2a1726557d03445a8b15bcc1a8e19551c394ff0d9172cca8216a654b98cb1b2a08bd14e344ff36631ea3ae25f436462c749672e56b64c06d2c460986244b5830c51cd1282305992246e4ea8b197b694c6842cd11715ac850f325434c5c5632365e972d099e342304a38b90c115a17d35a23cb11a13065f4c11712b4e90bd0b9966b89726185c4c309f51cd90851ad3a41666c97a17a568365871a10e761cbd0ff05511a1fe39c852cc5eae25ca820bd504748b11822245c84487391b2e451cd9182b896a758c781fe6a932cc9a91b230e74831e5c96d3441b2b9b2a7982fe689732e4c3873973654d48e9039d87264538c98992d4d951c0e739439cd117a316c79723726c8dcb2a1b2655a95ac34c678d516d1953642142156d2e4d10dc8d92e4c799d32a0e7365a91a917a74ad61ad2e43656d1d2654b55c53f)
(br 204
(br 160
(k 8 13 0x56485863a8e28e6c8a386cab279831ccb3fc51c31cff13b43cd50d112208d10a688d31aa4480fae48d55641ce4298d30eca93209f156688c69e6196618659ca27643ce718e5cb4215a31e32c344659ce674990ad32c72b3a214d11a64ec990c721e7396628663c6593b0658c7394688739a65997234a2745c8ec832c79ab2368b92ccd919f0b332c2f6429aa08508d655d53441feca9b21a23fd9d0bd9a208d654d9694895dc146b98b99aa0852c46a91204490ab99721712e4e708918d2e4cb0468ab2442444492a1125c9b218d3443547f91231e564d9674cf0428cb01f59532cad19e44832db30850a391a65ae21ce0b332d7361cb90429262b22e49f364eb)
(k 9 18 0x18f2be0cb51d0b0d0a1e1472ccd939c39443cd51a61563fcd90d339d770cb0d330473a3a05cd8751c3049334c28e30459cb11952cc89177264cb05dd8718230e599120cb2aebb863a7e4c9aa13a0a334d873241126a8cb192678ec99327e2bebb83ad4761cd91950cb2ee8699d286d194e18347436473845b5e434ceabe1a13acc1858da15dc5b55b4ec21a39c3059d56c4ec739d60bd98273b5e3561d5775643661d51b2afae2758cf2ee1b25cc7386c8a34ecabab6ca88e9830cb31e6755f61cc30d7a76342af8c5ae250c55c2aebb88b33c67442ccf64c32d5b0e74fc39c326bb9836749d982ac8c59775b42be25c59baa11a35ec69d5564694c90cb1ce3544fc5995b26455cc92140aaec9b207d122428adaae1222142ccd90cb2bc5516708b326a3b4a6348965402bc895dd950cf1662a8ac982ea86d08d6351d15b1660ab5bd470c934256d5f0555c44ecc798b286b689b82ccf315f1ce60b162ee166af859a765c5af1770c6b5e9da862ee196aface5c86e46d06d14731e39cc10cf0a35dc39cb898244844844982d08c975419ed7b1a8e865850c5c8538b9234cb2363426a99e0fa0da674cb32caf13e39c3fd1b1f49906593e39c8508528c21e658a3236468d285dc6d32cd789327639c32d5b2b4132d0885354b30e723618e6aa7e31e60c33a658e72cc1ced2a861ee2ee65ace60ab2df833e5ca8e1b951d6d0cb2daaf87b86e4b32ce659731ce365950cb15e3051d61cd1))
(br 210
(br 172
(k 8 14 0xeb0931e66785ab2a1b2a0831c67b46504e704eceb13b30c8993f6fc1436357d2e62fa30d7b39c182c998f35e326ce8c35dc6fcc7874afa15b5f4e70e75ccb3b2a0e763439d7b326065b7e6a59d5dc5ecad986b58342b5b1a166b78236c799ebd86ad7b2ce75833c698e763cceaeea097a2e6236d797b1a3023d1b33d8f0c98b79e6d1864d1b08f58ccf675770c333a32cbdab6079aeecea7e18f0696459d3042dac78df9af5ec5ed8d08b5ac63cb18c7af643d770cb3fc6fd8f1e6b7837e65b3abb97b19d5ad932e659855c34c2acff64d772d65cc39cbb86fce71e6c7af60e75ecb5b1aa185dd8f2d6342c68b9b2a5ed6734455c2bcc30c128673829cb319350cb399619e0cb2d4e70cf42c56c50ccb0e95ec2d4cf07513260986d1818e578c797a32d7715b63430d7b0cf2f6858c789fa8673ad619664c67864ccb0bd33d8f18f06bcab63c678e75ed77504e5)
(k 9 13 0x6b461db951caf859cf31770ff64d6d504344d6ad631650c3ccb515a16a16ac597a1a227eb58bb96b62db93247485e8b38f3764434b38c39663ad472cedc9964ec434dc96755c6fc166435b964cb388688904ea1aec99616659c59dd93ccd91b935a434e96541a20ab132658b598628662c5dcc9ad668912dc85e844b72a08618b58658e761cbd0b30c7a7eb5855a8217a16b3a4e561db96842be61ca385ead617a57ca39a24c872b7211264872b0e6b4345d51f44e8395b95ac4a83a4a3b0e0cf62cbdad65eb42e48a182f57d61c166bf98f0b3286bba822866856b1932d661d67764b91950e71a6a08c9063d872faa3832d8757c2643a464a7e5f41ce9f95b6e56b079aee74c1c4b386932c196ad9d2ca81d2c7aee33c2f6c7972a097a0de3045a85dccb2641861ceb58d21773dc739326c8bb85a8bb996ca8afb0e21616a67ad60fa61992868658e9073afa2fabb85e8adafab593213f17761c30cc1264282bb972e28748618ad98716b64ccb265b9395a9))
(k 8 13 0x5c5c963c7f99534463c8593b0688c71967fb7eac82dee499d5644ec7fb52a087f8da9c9282ce87fa765cd6b045885932698489622825047fb0e6585e9861ca23669ad65c8b58bd0cb17a0fe6191a7488e96d35411a2146a8674912f559345a10d10bd11a5f4b89d20c99d2c785cb42a08748d4b26b5863d4116d5acd919d1bf34e63da31bf33a216c7ad617d63cabb2a1f539250d8f5041d5504bd0793440d12d6ce97a488469412e5a119507111a39c5c96a2f62d45ecbd5042f45a8850f32543dcb18f32363888d91a236ab9a2d7ab2678ca8c38d90bd30e364b5966342ceb522d623cb90d90519a230c6acb32d60e55acb88b5b42ce9aa1ce42c39cc31952cc57d9d32d5908d0e7195564b51a161c5cc5c59d5ace956c0d357ce915f32a6c82745c870da32f45698616a33c55ce1986df8658ad39d5917d3061b23a57161c1ce126564b91ad3a4bd1c936436571504eb))))
(br 114
(br 210
(br 116
(k 9 14 0x2be45d8915f187684c798616a30e6587caf6a08d087590b2dd77065a16b5830cb53fc32c618f90c79933169db7206cb0edcad65a996b58b598619e8587f96b5dc57c30d773ec9db1222e2762765dd17264b5b420778cf32c790cb1d633cd9504a50c10b5986bb86099e1865dd570993641f2a08c39b32dc3fc9910b1a68b86c8cb5ac182c48f90cb17ad08778ff264c32e42dd172ee61d77504b59961de364b597616a5f8659822160fea091733c68461d5f3121f69d86253b31e684dcad66756b132177624af1f26e4d0afa3727246ca826194af285f45b9a130c3426197205297d3ac2d4bb9fe42da30578bf1b25285ec912dcfb57c2be5283f86c94abb8cf0658c329467852a160b529475304186528579ba33c42c23d893049145c5ec5ec7f1b917b1d61d65b83f99e2eec99b252a82e88bb8bda762fa1769db1e276c48698c48f92dc498bd98f0fb1d65b8e99fe61830e3e97abeabe0f92e45ea8217230427e5dd7b2bc182859961a630cbda76122dc83fd7715b30cd95ada905a97d2f62f69d85aaee75816a619767f847a1616a3c2be87c9895bc30d730365a730c5baee16e16a16ac79866085dcc35ec859f632617b32c5ecc32fa2f633d7729430d6f0bf15e5bc6386199634c294cf70d1702bd77244c48ceb1a31af0856cc318f2debb9b23122d4c118f5ed6b0cb2de6243658d3660f97846c8a519e6857b50559)
(br 101
(k 8 14 0x3723642b614abb9121b221ead932c48264d9112d4837e264d122ebb96b2b6ac868c5bd6b56c3ad871872fa5ad9307d0c316e2de8b96b564224e10c990f364a55dc8f0a395f3446258716f3421df58d7730ea08afab61b929cc7ad60d9abe5dcd118961c332d0977504684bbad6bf814ebbade352c39b10a75ad9d10b1bf57ca388f27642ca3b266847255f50456cb19731595ecc30d4abe504b2b0e326b5ba65983528baca42c0b964d0b5043ad3b18d0b9684b9abe17242d6b17b5dc2be8581eebbb1e625411a145c3428b85ed4142c156a0aeec987b90b5ad5959c0ad1172f62b6ab88ba1e2eec3b32304a51c24c8274e13641e46cb5286873825cc3ade182678679ce1862f62d426557112528608a509925cb93bd770d9a822de618a096f5dca39873ac0c145d6507b1a245cc3aee0cf3448b8a505ca2e559876241e433c558af36415641972a0830e559de2dc21ea0a7615e2825dca545c9964d43)
(br 91
(br 124
(k 8 15 0x17f2c650c57c5faf65fcb1a826185795f050c7f30d4168c2be504d91431b261b0e1435ec3f8a19b21b2b18a1976b58184b922e0a71f43223847d274d9070a2eab9a62ae858609170fa678d08ceab25dc28213a57cce98673af61a609934cd90e730c73039c7d364564ad182b2a1e15e2f4c68cf1821ba2f45c8c16c430e3e8ab0b32944d8538b79662fd6b364f70c30d91b361d5f07d0e11b24e8a50c32b461cbd504eb0ad14a2f41651e4ad17b294c31a61a6102d89c2304fb)
(k 9 17 0x3ed5751c714d6abe14aa096507dba20dd18e52bf2166708d084b849966568a519d2743ecbd24418e30c39cceaf6528dd6640ee5290b15739cc16242cc2bc738853046e4dd02543a986609932b64fc30cdd5940e6698dd2f5a9264187505ab31e55c34c638739860c339c186d09d6bd8f707938422e698c36a47d08b8c36a5650ff13f34c7b8c39d6b382f69f9ce2fc1567398206089724d0b31c2169f9a60d9a82699d6c582ca759a61d660a862de61c24cd10eb30c594c3ae621e30c31aaf97b2ca688a395f1475dcb1a82738b297b31e5cd6b0634b7a82698739869d8245652f4b32e40b350cea8851822cdaf5ec58c599435dce717b17b39d6519d0ab21630cbbb5e59c59cc12bc39c758739a63045dc7f8e73446750b055d7739c55ceb30da30619430b18c36bce75dc59ceb14317a678b785f8cf0ec95ab2af62f4b35041ee5585599e2ec5cd0b0b39ba6986e8c130d17033c52b3a59cc716514317e73af62ce50c1a61a62fce74fcc9b3ac68bd982b582b4af9660812d4eb17a07957ca5079374344488bd6842141ce529a214a5a8bd304578558638c32945ec639660c730cc10558c12145e8bdaca6e9327dab23121664c8c304d820ca52ac2d6a09667b8d364c50c1cea19561eeb38d309914a5982cca530cdd17b0c36ac30c2fc2ad435ec30d631fc15e4d97651c167504ab0bf30e07d2954114e11e4c8bf8bf5acb33dc1fd0f0bb09702acb9504a558c30d873fc132598dd34d770b58f61eeb28e717618739cb302d64c966739a60ac9fe4c8c397b57c69986ad8528b59361a25d8539a614a1f443c912cccf0a39592d41892b25a89368d5f070abe2bec49652b261830ed1b5e166d999317b30ea18aface0a60b32958762d413acd9))
(br 141
(k 8 11 0x55c5ad5962445c5645645c89955c855dca08c485ecc71c216a304cf5642cc568ab2e430434cc7265650be8a52b2bb96b31e3fc3fc33cd7b1e5ac9330c294594618685c90c318430cc122416a6796528240ab21a61826193211734c59cc32e4bd0ff1175946fc33c30d5b45d590ff08f5bcbd98b504cf0cf5958f0528ab5045047dab219e34d17063ac67f8678b29fe61aee2fe17e2ac2ad935bc366b297761c2825dd9362c34c9951c31cc98558d323c564ac9365e8b91c25f8d49933fc56cc30b33160572ccc5b26679675acd9)
(br 96
(k 9 14 0xc33a231e39cd951cb59652fab683ed6509330c858c78b2afa73832663aca17b594c30bb9f61ce2b6618aae2ad6d48714364e29862ae157714c742d990d939ca52646b463c352d790b2655f276498a528ee88d4aca5c8738a51121472ca688c322e5c80af92630c5296b39c4d2e5c96842d66184297a10d11e6191218e18e11e449861b26786c8c3216559220ef0fb31cbd06d2ac1f66183ecdd2442cce76a49915f0b5986b3853a7607f15e3bcc30ab8bd31d0b08f39c992941ec858594931665ac5ad4339c50c5f55f2d62ca5acb32ce61972c4815e7d8f642c15a7d9ce0ab31c31d6521639d6b0390fb11eaf8750559125e8558bd1b22246d2d62bcc307d8758b32f47b0bd2ca6784a8b30a21665e8a539c55c3bcb3af65bc31eb196f3ec63c63d7b5ac2244796b2bcc32d42f62d6778b39f661831cab0c711e2bcc308533d0b10f2f62c65ec8b39cd10d798617730d4316b0f67b8c70b30bb166b283f8399de1562d4af068d775bcc716f2c6479867d81565796531c24cc342c3446e858c7350c638b916323c1af6fd7b2cce726559051cbd1262da2b4c306194e2fc51c619d6528e613217a1265f42deb2ad6d48aa15e3dc5f8eb2948f0529326a4ab014a39af65389556439c4c8752e4f9)
(k 8 13 0x14ae28869651121d662cb96e418e488d19721a330ca51f60bbb1ed1912c484a8bbb4619edf85dd1734622e68ccf1773ad9d1bf59c30c3ad9d0d364cfb5642ec3ecbf08f36227439c39c8f1e46c4b930c08923cc333cf9040ada2946189f8dd06e97a4882bc9133c618d15642945583b8f91ce618ac99e3c9890699892d4c382d4bb8ab1baac84895915e678f95ac664b296b1673465ad591593e4c32241ce15630cd35dc564b5a7e3ac7c9721660579569f82acaf5dc3fc739666883ecd90e72762ad772ec16b39c5e9666e85988f0b91bf5dc6e8fe2fa5ac8f2de7c855852ade15e538bb5dcfb0932fa5650f19f0bb55c294abaf6778ac9772de5acff30c29c23cc315644aee21e14761c8939c5dc5592e1f2c988796616b2bcdd0c78b539c39d774fcd326543))))))
(br 216
(k 9 18 0x30c1c8af94101667b8ef2657b2deb297d6a4594dcb323a4165282e89b26646ccc785ba763225ecc793f06c8d1b1ec69b330613f2659d7455f0bd9934fd6b1650bd3e54109fabe4ec14363d3f5adc51650b29824cafad48aa3322820d93e4992fa1aa05b97a7c9b20d91ee39c699f22d69f932b2b526847d02f6e29f26e4c88af9c5282c685058d5ac30e3a5732d61674ecaf9472cc4fce95cc3a56b6d41eec3b1660c1d639c658da96eaf9411b55ad7b16b11e09a282429663a58d68461c684cc98f1b561d6717b27ea1acafc81d2a08392afb1a6196b30ed08504c318715f2fa61b427583a5a14fc0956341d6d9b0e6984c8265432aebe9867c8754991f22ae2c6a19866084c8598d32d63dcf91413ac61c5ece9059af6316c3b92d0b8a0619827c8a1b322d63ac7c8c127ed4aca2a9722ca684a386a4dd0595a1664c116564c57d3f264316e58e4b421651732cd6b17351c62d5f4fc15f665a1059aca4c9825c8d6839cd6a7e64c99099594e886656530edc89d8d3b26a09b22860fb2ec618698fb2ca5b8264b73265994361c14162c7d9aa1ce33c5ca8655816523c599865885ac792b42cc990c32e4c13e56d0a712a3ac1ad2d56b2be5953f14116b2d41e4d516e5985383885d8af03f8af24c5388b2fc812b42ecd512a7c87d8cf1b2095364d51964482ca5a9c50d5254d9196d4811334c7d8af364a71762b4352b28539b251c2dd5f4fc0493e43e43e547674c68af8e72ca9f9b268439c595410b757c594afa7ed49664c8594f71a62166584988f12a224eb017b2dcb318b61d5f725a115f3420e71a12dcb31ad62ca1ad651d3f0d50d32dcf92e4e1)
(br 198
(br 160
(k 9 18 0x1aa3c83c90f1fe352754e710a4ed992dc488f72e475439c5d10a2f47b8d52645cc2dcff46c264564791d32e4cb2cc1963c9d22861966c8ac9d214e2d6638e70c33fc99199122d09ba06594a316d0b32342c486cd7f2f65bcc1ab2364684294d93a4eb1c9032cb3265a90c79f61f65e8cb56435265848b125c85f86796b2ccd90d962c36416d6d4fa87086594ae49b22e4d4b1e2f6ac983366a18528cf16b32c2f6c796f2d614a625731fce964c2f6738bf8b7166af82dcdd19e2f658cb3286c785ba7613b38e19ec79b35ed890c99434ed6f04ecc994afc86c989385730598f20dd5649905d94a14a599b21665c8c48679b270833ce71bad492a17b63c2f668a762b22949913b132c482957b0b3624d91a12e416e64ca5342172c4ae627629416e599b2709560b739c16e6c9ba3065cc739d6c3b5e07938417e3ad8b1861867d8b3294364bd12a3162cc7d84297a6a8b598b1c230c43cd52e41865b85bb322f411e2ccb73649906a8f2384cc95a17361c7e58f3a4f9)
(br 157
(k 7 12 0x1930b3186d78449226e96d3126eab20f21f6c49d63265c95b0793e456d992b417f5643324c94a16a75a1a2d6598bea86658b586987dad63dcf90bf21a5ac3fcb356cd510b1f61863122beac8d94341b286ad6ad85b5432b259c7d9ba1ce0d326414e488688feac9f6364b315f0c31e45c8d93acb7)
(k 9 15 0xad912c48ad9721227485c9a91c27c87390b1666741fe578264af30c2dcab8cf42c2862cd7b30673839c991891ce5b9b2d7873a6e2fa16abd97f69c15e5ab66738beb1e26e50c6755b60cbd8ff6bc35ea1b065f460cbeb1e4dc5f4365831cead9860b739cce8cb42da319d030cd91bf2bd9d156c186a86e8d79f26186a8c35f58f17b0c333aaba1614360c0ab50c58cb72aed7af6392be9ce7d8be8c8b261d27c8c8ab633a2865ece70a195733cc316709555cf90cf1ce2f657a161b239d5b6bd1756455c6ccce96732c1ce5996e13f1f211ead9aa1fe3ace90d30ff1a64fc364c49d65a96e0be9592d55b32c4dc858479d62b61d642ce9342ce8758e90ac96e7390b6bc364758beab61d6364b7434c368c2fe698b70d19ce3a43a57310b6755b0e721612a69b5e15b665a10c31a639c56ccb37517030ccb0c3196758599fed585b8d99a917f6acb30b332c2ec6849362ce733a34e2dc23ce70dd32d8f02cda12b66582fe5999673a16c382d59d0dd2dc27e295872f40c35ecb705f96ed9814cb70d096ec3b067383a48f07c9aad39b20c4ba25b8e12dab98d18dd17b6746983fae6ab9f6af8c484a9871a9734e1b4216e6a53f3261b261cf91c91596a43caacb429b85286a448932d08385c53527c86a9a115e7e416e39c85ab616e9f86c9f2af8fc84cb8ac8ab235268467c4fda957cad857c6a9b27cb12ce8748c993f1f2ce9431870a50afab248b3a62c3267f90b3a4a197a07933cc99961a91968688696e1a94fd431f262ce71c50e956c5643dcd53e4385ad0c7abec4993365c71c50d9993624294f91c51c51665c8f9685f91c933a19f764c48e4b5a6c9c21c96856d5cd6b)))
(br 182
(k 7 11 0x56450c59439cbba8664cadb7e68864d8b0fe2962f6a195656d1718b61c36ab2977312372594d0a8e594a750c8595f2b24ecd16fc50cc398659858cc79825cc2de57cb29ba61dcb0c10b3364eb2ca2bcaf86ab1e608afb422fc559f23462f6a18ab1875cd7713b2ca1b55cd5964cfb)
(br 42
(k 8 15 0x8b932bb8c3a161875dc890dfade2e6c998f1e50d9724305d55dc754f491734657d835642949d8d7ab2c48618790e718e2ee65855d771b430d5b26461ca09b22761666c9f230e1ce898d318230d770d33e465b1e4dc304b38e9196858c38c391b366a09665c8c784c84c9b22e458abe1770b73e4b9505a916f1730e95fcc1b9607494ace89519d2ae60aee1963e459af62f633a68ab622e376a09a3685597146fcac9b930e159159216d798256c3fcc78b326e35e5bcbdab2df87c8b31a156541044899304fb0d9a820b91aaa08c163c364609f6d49877541823eda967565)
(k 9 16 0x6cb8a1661d63654115b1d61623a5a11822f67cb8a1b53e5b91c51c5685d51af0c3966e28e9372e69721f230608d99363d175dc60c61d7751c2ae9d8bba8ee6b7208518e5c81e4b71966ca8219618e42aeec399631c43c63a822ee619323042f669d77182282659b216e304f90d92f630e659d2e294a05bace62c3fd432e5650448c11a21962dc6094ada8305730c15dc27460b6a0abaee60c896e59d056cd15edc55645ccbb95a61c6a91214a0fa5cb4231e18759da132c1665c9b97a442c50c3425cace0a52e57732d410bd8bd9a25b8449aa1171f6448791a256868cd13042cebb97b32d590d918f18717b63caf9660bf3e4d0b162eeb3972372214282b997b30e18ebb9323e426ebb8c7ae66c94a1a12b6bd8abaeeacb8a1220d122451c60dc50e29a22ae618c7085b8a65aee4c857d5b7a47c94a1aa63c366858eb937372df86fd573ec6fc64db90ad6d4e2b46bb9835659d18f18f5ec7b43fcb32ce0f9505432e422e5057b565650e5f918f143282bb93b0e935e63d5f2beb990b2763645cc5b9962e619685af60b318265b1e2767bb8a166224ff15f2ae6e46ccbb8cb2be6c86ca76196264af8c7ae6157196afa1616663cad9b21a15ed3b714a518f30eb28688e39af57c38a8598f5dd9d1570d7aee1fead9872e44ec5ed5734e166658c794a3ec44cc1b3aaf8658c70bd90f63cda8e69af2cc759720b7132598b93654115f0d9504ce88baae48bca15b16668cd115745c364fb0e1a2e346688fb5cc1ced79570d7af635eab8739c35cd1715768c34455857d8f304fb0df9a235e8b82cdaf3ec5dcd7abe6cb6a1af5dc60d6f1575cd9d1b535e5dc5cda1326a082f68b9731af1af2b4fb6d56556589))))))
(br 108
(br 204
(br 78
(k 9 15 0x8b96e3547c8991c539a16e224609f21f24c94a11230439c528c145c30c99564146171714da96e32ca50a51c52655950422e505ad0f30e745cb90ce9d645c34ce70e730d5905b9d639c4886e986ca8a08a09861868b8fb0c31e632d952948d039c56da945c2247148114a7d85c986b88f9073a7e1a92ccf90810b33e452aee4c8738f91170e7674735c530c1ce8b8fa1865388b932ac8675591590bf3e46e87d94ae2a822dc4c9ce30c204fb1e60bf1862ccfb1e6ec8618bf0a7282764b73ac3ac7984cbb265829c8118616ea09ba0af96eb885b90232c4c82c9865284c813e6a9a622e5b96622e2647d97e132619f2ca8aa1776a44083e9f207388aa38ad8e2b7e0a53dc658e2bb2bb9022ee3ec798eb14a648af93b0b7abe799f2ca8af81e6caadea3b5a0448f90813dcb7654798448a532c1ee528952e5411770eb0893e4b70b31d6658af8b3ade798bb96f0609f256c50ce735ebd9862ee1d21bf3a4cb5ec3a56f45c3e430c7cadecaab2d28136af9921922dc638cb2945c461c65abeeb864d41276d981f4b70591861412dcb319616e63829c7d8b260899294366ec83cc7dabe504a5245f90599954ede50c30891828b8eca825c83dc9117208f3ac798e730c1b47c8a51f43ccbb99327e5384884fcafb6a44b2a1861ce3dd172643ccc98eb14a39d4156589)
(br 210
(br 82
(k 9 14 0xff46c3dc30c758f71cea1aee31e166c98eb0791432ce166205633dd770469d67c8d98bda86166b19ce5b83687f84096e166c98cf3dccb0caade59c3ec64cf71ce182204f90c143c43cc99d259d7745c32c618e72b61f62bc5b8cb0d11733ecd38cb304c3b125b42dd410749b355cc3b2aaf86543ccf930c1ee5b8bb99619675a821963dc7c8749ce2cd1709f182324538b33ec45d5b4ec1e67d865a860d15dc2bc63b2ac987da76326a08c3879902264738c38e7504b70c10539d61027996e7c8c38fb32417f6fcd122e6542dd870b75045dccb2cd4717721e0cb1eebbb1e1866787d9952da1f6c481ce688f968c8b8579f6bb8c4aceab8ca9af31263c43c89aee1cb654f30c319d1d25bb46b783ddbf0f33ec5b43e56f6541eebb8f945c32cb187daeea0b262861d668c3ccd163c9d83e9ce3adbf22ed78e91bf59c39c758c31562cc518c11e67c85bcf90c157c6fc2bcf96bcfb1bf1f63c68b87da82c9830cb71663a55b5ed59)
(k 9 18 0x1125b426cf92643e4ca8816a4550558e90c322e608da2047cab21d23cc609220fe30ebb95b02fc4b9f6bb95b5647c87d9820c13cc910f92b62ca609595b4d10c30d1156798ac98256c204eb1d25c8b282ccad8891f24c8c96541b4688f90f908d3448b9820c126c224ff0da4cab21923456d1590fb3442ac2cc8696e09f312609f61a67485d95b3fc99244089115410e745c24c2cce734440972428204f318615f3ccb70654f319e5b8bb2343dca38a39e60f31ee408e90bb0fb2cc2ccf30e91fe618da04d344689e63dc7f8689f6ef83ec674d1565c91a31f66a4345bf6cc176738f70e751d87225770f31862bc63cc3879abe1666a54733a31e57db32dcf92640186739a24484d9f25b8b297638a5643e5472cc9956c18751c678f364c1f63cc6d0598a71767d9952241127d8c361d770c33ac0992dcf756c30c799f2648316d9a825c8fa0ca94e28c4d8aa1e64896d0688369861862ac8d564c10853245ecb79672ee64c598b78d7ace2cebdb7e1ce50da309b15e30c739f60b70b73fc4165430ccab520c118650d59166b683ec3ecab56416655a8e09f2cc5f9021f6618688813cc344ff2449937428ec381f4e71ee186504a3a361ce46c550ff2824eca39460c72de2a9e6ca8ca94124446c504f314130c6097207fa866548d8f330c1827387c9953ccd10e71671431a7366d78bb9af59d7b3cd4156495))
(br 198
(k 8 13 0x14a366d78294cab5ec78ad85ed3f6fc598654b30c3166df8ca9bf1bf1ce7fac60fb2ceb897b0fb2cec4b1ed786bc734b329433cd50b30fb294f33e416e3ecf90fb1671f668b7e9bab20d139c27c869a61aa3a4c31573ec654f319614ac19ce8b8f90fb0b7345bf5646cce295914a5c96d09534e32d950c38fb294564911725b4cab12598264799f21af3ccd11b31e660cfb4dd5f030cb739c6547d9d60d56ccf94ec15439ca51433163e4ac87c943294dd0790f30af96665b96758ac9951590cf286cab1e2b29b89b8eb2e42369b94329431e6e8264dd39c7cac616e14ac78529896cc3dc449721b35ecc496f564b36bd41)
(br 66
(k 9 16 0xf70cb57c0b357c16e2944f966a39d63dc0fa5b4225472cc5bb2a294b29ce32c3264f8f92ee2942cce73dc57cff2658702e4c10b904993f2e4b30970732647c8fa0992b6599365b861cb196650ca539c32cff0624ac96e3e82cc5b93b6249109d8812e2564115892dc594c499e5c86785b9ce51c9d94a2b664cbb93b5b4f73442dc31e6a86a96630e5642cc449722f658ca52dce7196172294cf1670cb50c58ce73fc33c3e4ac820c892e45dc912dc58cbf0b72b21125c95619633c16c7e5631565b94a14a18963ccf16f30ea385b8ab1892945caee17727c992ccf701964994a27c739660f21712ccc39725b9d6a08648e91f207d3245c84994a7b86585b832cb70b92ad931a628cf70b93a4294f963c2e4529ce09f192193504ac977244f70478cf1262dcf72e45b4dd1953e42765c9ce0a089f46c658b73dca52cd1706a8224e71592ee7f8f92644fc9314a5d85d94607ca2e3fcbb30e538538ff11b27e639560d118e5288d846d8727c559320fa6a4b6959354b31590912ccbf04788d93e598bf1565b43e4a53242be4ecc49472446256d06d06d1324fab216609f5649b3e42b29b963294294c9304fb)
(k 9 18 0x3e44486e922ca87991a0af3cc7c8991aa12a608608f909939c8d5643041ce6891215f1e661941254b90799f22342cc15b39d953442bcf92647d07591a5c41a29f8b338a4c8ca8d49953cc9503ccb92341464a85c85b8f357c5191a172c58ba3544fc4fd9d2b66a417e4f8d99870739875dc7d344adb2a03ea1aca9662ee3cc9526489030eaf98645c7db520e72549907d861da922e3ed8f2c6b884dd717148d09504dc9f23458c599ce68ab26082ccf301c966344c119523430ec78c7aca0f32cc2341ccb31e65bb2a4c9f203cc955047cb2a6e830da92b22ca2547d3b204f8e71963cc7d114409720faacaca0bab69120f31f439c3cd6512a9f8748b356c564c12642da5b86192a7c83edbf0ff39c63cdc8c78e698f6fd710d16256d1891bf4fc45c7d9f2e288d8b7504a509110218f166b6941294dd7b455045ca5060922a39650915048d052a82c487989d941294550ad965264528fa04dd71132137304f9714236e2a823a430c5983dd3b344a0b125284c8fa595f9029c7c92a1f63e4997142642cd176b41f231e7db6245d650c707f9325d84c8f32cc6b4b28f930c3ec9f9873247d6a450c30413727c5f982469f61922cc3e47494a8b8618cb0c3304799a226e45c6187c9773ec5dc8b830dab6fcb317731231261992e28bb85bd1b12a3cdb55041e66889918627e27e8d8f3137304264c93ec32c7986bc2cc997557b505655645cc2cc5da861661bf2ccf30c13e4d11631661823ccc930c63ca39431fec388d8599e61e6608bb96561d8b11b059932798564c79326083e9921762c6618c10c13244ecb3294fb5b46d)))))
(br 198
(br 172
(k 9 17 0x1e6ce8504d79e645c7396627e30667a8618650c50cb53ac6556719d0ab3ec3ed930f70fb33adfad62de1a66e829489b7e654b598964da50b58b5b3ad2ab60eb6744fce92ce3ed5f13b0a1b861567d9132d6c9a821a731e60d411860e73c6ea912294b5282ca87b94145c282559f61fe2fe738e4873a7eea8a56fcc4b5e5e879823ca18b3504f70a08a564cfb13f2f656ce70e716316b23cb7b3a39664c9fa8627e7d87359d38a1e69d839c85754b3644b38798e59673743cc7b8e72cc3dccf03cd9127c7395f4fc6755b74435e7b8698d79ee6e87db2615f2dcb3a7ec49a20fb57c344618799ce32a3eceb6bc43c6bcd39a31a36acb756c366ca967068b5e5b87d87dabe344644af96edf8af9bf32237e644e75ad3f1910a18fb26edf93e3226a86ab5ec9ae227e1aa2fe5b9ce0b739d5b04096a67839dd519e17639d1705c4e73125ab2a31e132739a21ce7d856ce730daf07396a6443064e96730ceb027cb50ca93a619d61d62d668cd305bb4630dab56c2266a8b30eb2265ba7eafa1a2de57c34cb18f75ac3ad831630ab3dc5e8d315f18645c9d2cc2748b83ac9d29c174c31a227e2bc7b94a47813aaf94e0e2618d110a868504cf16b19e538b18a09a6878f73540b5b3a67869986898529ee3aca30d522eb3861825463cf727eb59832dece87b9ab1ab30c6896b2cc5ac5ecc31a2b39e613f29457c1125793f3ccbd3ecf9)
(k 9 17 0x6541cec389bb523e41d2738c99fe3cdc71711876259d0f933a1c2d6b222ce326c486a8c4b2a5b8e716716e3b2cab5a1c2294738b39e617e7d9f2b9a7e1ad312c987f9b71325b8264f73e43fce756c312ad8e3b5a1732cc1ee529b364c5bcd7ab6b883dd6b3e41eed796b65446cca868cd39b335ec48579aac98d794a5ac7cb1e8b8c3813a2cdaf30ee78ada368bb0615e0539f21665ace129d17354d30d343c4fcad91739c4345cd673ac384658c39d630cff1b32ce09d2d6619f27d83e4c39f643c738b39fe32c9913f15b34c1a6688dd1891b318961cd132a1a6b596617634cb515b166619ce17a27c744709892e25a84f9660b35c42d50d30ceb09909d15e6982ce3889929c6ace7384344a503c94a14a3849d30c344cf04e986759f25b87d84fdd1264725ad0e88758c31f6d497ac485eb2a132244625954342dc3ec56d95625713a46546546c407f744ec94a7d8e9b2ad585c44ab2a699f20b71891f2f0b2a1953e5ab172312d4b5e1f214a3a45c8b30b3966ca96a33a5b4b387c989294366599722ceca9a21ab2cc2947c96d2ce579f69f9e6af817a1e6688b774415659dd9654d69ba086b4a5cd936242643758935a0d135a624dd655af0f718612a6cc6ccb56547d9d60c32d629459859b66799f20e716e3dc868738eb2cc434cb65419686b460cb3dd6b56d3b0a52d664c1a463c552da18f10f16e52b5e16e7099e14a16e5e9d634e2dc6b4ff0a56cc14a7f84d9ee5b4294fb63c63c3eca55ac5c433c59b1e5ace164dc91c721e2f65b98f0b9bae6cc3dc7d8e49c2c796b07db5e655ad64c3665986ccb36b4294bd3ac294ca93b07bb2ad78da87fb2a5b593375890d9b166745bc1ce528e162df90e891262c385952da4125296605b9c263cb5c121f6b69aa0f75b4f33e541))
(br 124
(k 9 16 0x13a61861a2e3ac27cf704796604e9ce5296b30c30c8781f54727cd316b14a5d84f96f3dc990b59ee6781f6a396b23428e26cfb21412621ac796730c95024c551c4714292740af1ee39c5516f5956b16b0b59f63dc738aac7873826cd31ce2fc5513aa393231e67c39c11e619f6af87da7651c1862bcfb0d139d6b2943dc3dc6986d23c7385aca39f64686b4e88e29d123c559f652ada08b8d5aee59c30cb5ade08d2ee7daf6c48254d10739a24687d8d1215910d164c730c8aee12a0d2688b5b12b785bcfb0cf45c7b8618cf5ad8f0d164c8f06d17b2c6468538fb214ab0d322e30c9d564c115928e0c3966af96f504081274a70d12ee2bec38c38b69b32cd4744cd30bf31e58c5788f5ac2740792946cc5ec792755f3acc3057af63accf03e83ea1a61cafb0e62cb98afad6398ab1872743859307d10a0e6468469022ac5ac9d5bcd345c1323447d075abe5048d1172824e84e8b79a658d5914a878af856d650b30e634c5b4d151d8707d13a2bec398633a2bc5b587504186126c3af62fe63cd317b2bc26cbb5ac07d34c294c33455716b0b35656339c0bd5642cca53442954709b372366b298f61c13223c7d10a15e4e8a545c22461c5594a14a2de4c8fa0ab2c65290a1324ea820992fcc796313a64c34663cd3156b78b794a31e5bc5faf611e59caf5acf72dc2dc5381f4a734c2be399821671025395e18b654b38539f64e84e93b2ca56429d6b19e14e2d650457cfb784af0af9a204095eaf9f62b2a0b562d62aca089d3dd7b0af9f663ca38b6a82a58ac8b31f62b26896b0ca87dab20fb68c3ed952943ec47ad6f095e16b19d17a47ab20c5ad6674a71f4d304cb2a12aa08af0b315eb58b58d1294f70688b317730c255411e42cc4089f19d326539f618614a30c9972dab5bcf3)
(br 134
(k 8 14 0x5dc5bb7231e51c57c51d773ec7f8b774430ceb0993a4911471a31b91f61f6d1a8e1925ed175dc31eb787daf61ab5dd8757c45c5dc5bcc13ec6cc31e609f6bdaca0609f63a473aeeb5b5207d3244c8738b719628e7b96630e74aee1ee58ccf1b316f51c51d873adf50b798715730ec496e0ff264cb1b93121fe4c9d2ad8b583ad4746c3fd890618f71ce3fd772b64c8c38c595f3acad8759fe2de7b96e1ce3fc33d6b3a489031eb59ab61d771b330e7595b0a3b0e5fc6ad7764cb1bb2ca828e30e739325982dcb315f08129ceb2744685acd31d64a83e8a71862b64689932ce1)
(br 104
(k 9 16 0x57c16eb788794ea18b798b2ccc382f9f62863ecce87398f0d318f1ceb18c3ae63ccfb1e516356477ca567451d8b17c30e31661dab2f658ce70a719d13746c69859982b79573cc14ae697f1872f635658d596745bd8b3dc39c5bcf71633fd432dc3043058b43d771770c7aee61dd90488a5375891770dfaeeb197b565671ad0c583edab5ed5f2ae6acbdabe51d7774451cafb1e2f663cc58738f718f1b32dd635dc5dcb79e6a08bdaca14311b55c16e7383fcfb1ce3dd7758d8f16f0f316f58cb72ae1821825b85bb66bdb22ac8504f2aee595871652c6564bb8acaae5bd950528b797b33d410b70a531e1ce5b982af8d98ff59455cb3ab21ce87b12d7851c2dd7731230eb296b3dc5ecaf8ce8c3abe608674479632dc2c65b9664c9cead82ad4316532c6b4a09950c5a8ebb98918f0d351c7faca7985dcbd85bd9d68c265673cc57ab216f31679ad622e6cc69cb29fe1af33a59d411e6c78a0b1205bac6d99d731ebb8bf8a0ade32ab2879aeea38c796733a62d6b07997a12e3664199e1b3504b28af0ae5b8930831e65eca193e17b6bcce87fa860b31f45291e4c8d9aceac9ee2de1562b2d9855b1e182498a545c7f8b78c71fe798b78af1fe2fd6b3ed93)
(br 94
(k 9 17 0xab8a3b0e2daaf96b0d330eb78698c393e27661827dd159c5ace718716f6a56563c46cb19871d159cd4b1616f2d66091b30ec4851c9dae62cac38cfaf628ebf8c38c38c3ace5b8e957c3fca3873b0e5058b3ac744bf98b09d986c7947039d7b63d5917f0c35cd9517b2fe63c352b7b2ab28df96561cc48c498b07f5fc51d870f763d410c5b92392c78a0995625ad6bc33cb58ff0bb0cf2d49d8c30fb0ab39d410b70b75042dd673dc6fd6b63c39c74afe1136fc504b72d63126e41fe5b94a5b4b50ff15f6ac50dbf69c2dd651432c63aa16e50db317cb59ee22628ea18d9abe1eeb5b52c3858c619d235216ab185da867d830ce5b0e62ceb1cb31668c68d8f32a16ab59e635ad3844cb5b1661c3cd8f594294d196b35a7bade1592d48b86253b3ec4eca398f6542d4b755c2ac5996e16631e519ee28658ce923644c46ceb1b32b279a821ee3a51705f9ee6756b06fd432c657ce71d6c38648f311b6cc59ca508db1eac8b79bf2ce2fd6b3ed7b5dc2fe1d2bb95765468d8915f0b728e73839c991feb2b0e0c12cc74a2e2b23a49d88d9fe618c3ad6ad83fc7b87b8f31fe5a8e92ceca863d471653fd870498c79667b8d31d28b874cf31171172957718f1895653b1a92deb28ff3ec50c528e916f3cc564b7366316a387bb1ea08df83ed7b5dc9d8d1a8e2ee13b3ecbbba2c789d874aee565950bdaeeb58ce8c7b2a1ee8b98707faee5acfb59432aa39590f35ac2acfb0f719d35e5bb1e2d65645ed7731e61ce95061113b195352a3846c7daf65cd590a09652b22c661d773dc5bcf302ee79ab2b79873ec8f18f16551c30ecaa82ec8b29412b289baa27635ea08eb28e1b3504655473cc23cff1d3316b58caace0f3504e91651e65dc9d96b1fe304fb6b593)
(k 8 12 0x4f8eb18608f3dccf1ba0c39cebb8dd26461c45c765955dc31e8b9951872ceecaca1722cc6bc2cd93385410cf2f65dc75ab28d861d4717b1d6ac8c930474430da919116f64cd1ab211e31689b2a798c79892be3663cd7715f3ad412d6312b38fb76462ca39c2d796b62dc90e5a825ad891b931232a5ad8b5dd6f1170ff4ecb597b56c31e16d63dc95041e6c585058b7254718b392b5865541624504b587bb1ebdb261475fc372b294164c504c99b962c57cf2b12a5874833c3a4c59fec9a82316b597758dad)))))))
(k 0 0 0x0))))))
(br 172
(br 174
(br 141
(br 185
(k 7 13 0x34d7f1fe02dcc769cd79fe0b5354689e635e36e6ccd3afe665772cc0af3445eb3a1e62bcd506d1b76741aa5dcf71e65796a3a47299e3366bce48bfb0a5c4c89a13326a8cd9a6798d78cc99ebba2a226226679d62d617f27ced19d1af2bc4f96f3cc2dcbb9ca2860f32bca133c27ce90d796f3cc44ccf3acc1)
(k 9 16 0x16a142639e63b412e639d218e2ce619ca2ce2ee769a60d4afe59cc916f34c749d62ee69436ebf8af61431c3cc75b061676bd7b6841d6bf96f1375dcbdb126085fd470899d65dd6f0bf5ec66cbbace6581feb1aee1feb38336c6aee3ad6f1b75fc1d64dd7730a0eb2fdaf0fb1a6192758bb9672d663a7e3463cc12e7b93a3b417751c9d09d5bceb72460c9f8b58e1b0a13f6346357766c6356f17758cbfb927286787f85dda133ce50679ca638598cf3cc6985fcc71772ce698cf3ac910694cd98e9f83ad3f386c189fad658c6dc6bce1b42b383ad835bcbf9825e831c7b831a3c99e07d1e4f32d4d5031c4493a1af31abb8f21fe489660921e44899e7080a131cf308d2d451c5096770cd530418263834c304f3184b50e11aa304913327495ece83b4d30f309f9673cc679561e6ce9aa0af33c63833d8933a2cd850d55dce1079ade192c18b39912145bd9d1375fceb06dd7f19d2febb96f3ac30a758b7b22674cf0a330acd9913065bc2bd7f2f605398ecdace798fb35433abb879afe1e6b596f34cc10b39822de2f65bc2ee9b982679d617a34c638b50684a13cc66c9b9d6609da19e2ee5a875b127085bc31c608af284bf84fd9b14e70d673cc3ccff3549109b0c4ad659cc197f182e19770dbad658cc48cdaee60cbf8c131c332bb99b13f1a559d832de5fceb19b34abd834d7f264e55940e9304304d199b614b5833daf5dcd31a12de0c13a4af3ec5fc5bd9b030ccf6bc5fd9b5dceb177074ad66bc136d7aee2ee17d7b33cb389f0e926e66c5dd9d2ce19e345910b719ed7ade19222a304639aa1d259cd31af3457f3cd57))
(br 171
(br 155
(k 8 15 0xd91de0d931cf303cd891deb7863986186b99421ca39d0b15f15f1ce509e611e7796716b3ed850619ce36e7996715f16e126738bb186d7afe608798216638fb1e6b58c28fb59c31c59d9f5cc5acef3040c31ce1867d90b614c131a72b421e615ed7839c65caf96f16f6bcf330430caf0c168d890b59cac68608364b594279860b461e6b3b0a0d935486872b3a6540e7364729aa3cc39cb38704f31c139ca1305855cccf17f19e1855acb997f39c27c7385fca12dc13a664c309f2dcd93cc39c304c3216182799d22be312b79f66e83248b1b231266c5cce709530c9d0e71867282be33ca15ccc49670c71136256f031c9339c57cc35fcc10b797f2e660946061b12b7861afe5cce91672e618e2dc53afe32e33d6f3cceb)
(br 183
(k 8 14 0x4f89d30c5b8af3cc59c3a4c134c3046a9f616e3a4c899b34cd19132e64ccc118957c69c3a4deb3644cf33ac664af8cd8b38cdb3a1e6cbb120ce982e687995ec882bd9132ab9b7a6787d8b70ef0ef30c898638d518930c579f66086443bd890afb12579822dcf30c6866cf3625cd0d157c3ccaf33c304798b70c32765d9d6d78748ca9aa66c1926191305c9927983a4f3275890d7b124a83959b35ec687d830cfb6247781cd65ce9322336b3b12142192c4b82312b69e660a2a1a5674c68c6b366bc182cd9a533a6bd9903ec33cbb2265082ec609d66bc7d96e6fd9968d77)
(k 9 17 0x30433c79823c5f93a759422da3046457350c634c48684c1614e9025ce95dc5dcbf96762419676b0a1d2364cf1732ee1420cf39d4321c6bcb997f27430c6587999e13a75ace2ee08d5cda513a74982cc8b68791a56141e5730c916a1e46cb7a33a3ac674e91af1423a4f30f31d27793a33a19e674b713317332c850b7264674e939430c5cc5f93332e266d79ce0c32e67599e2665ccef0738afb5e508ef16b3a414267b2e7987983f9861925b9333ecc107284c9ba508c2873ae668c67aee0eb33d6d0d197339c39c9f10b30d8510b1cebf9426086742ee4f8e7304a13a403048f57d7768c23d9b0bbacad785d9af19eb98ce9af5fcb70738cf1d6ce860865830d772fe609ce5085fce71d674b7e17f0c13cc42c7599ecdacecc98e1865dc43c6e9850ef5dccb0cb0bb4cc45493286738998a19ce6082fda11820c339430cc157c5cd333ec3bc2d44e8a131c65c7793e79839ce5182678d19c90745af674675b30951d23bc7d912bb842c951af0afb3abbb6610e42d7333c34c4e87d8b393a4a9ba05d90e34ce70999422fe5cce72ce8589989d2fe30a142d795e33a27d5f19e798579de2be2ee649f660b321f6336e495f17f21e57d9d0e70509672747d98e167254d337465439473b121963cdb34543ccb39991ca2ce39cd308743c2f6488b542ccf10b0a1976738ce8b997f27c2844fabe35e67831ca12bcf317f13e33d671f660b866a86a8b90ed44c32c698fb68c3645ccd51f631c6582dce90e71993a59d19d3545fcd19af25cd35dc2bccc8d307390e42ce533c196624b51c216a6c8177674c496adb8664489ca0e51a65a9b2af96e10a10a5b97231227cb999b0d35dce93ad0d)))
(br 161
(k 9 18 0x1ba0dd39c5fc9f9e66c82ce6e9b2688c48dd0e75fc2bccf39419d27c2ce9faca798364c93ec778999ce608748c8b6e077af6db97f624625330e922a245a113f22a4c8644d29ce5ac6957b19158c3224cafe1de33c3bc67b42b99820cf1e66bd892e219b5c5830609b2bf8e1875b06b2830c74a2a3ac67ae6cc97235e1ce6259b3222fec68bf99d60c27ec1aca5b41b2c1ae22e2b1833cf31de39c3750f5cc1ce6083bc7d8f313339cc16bc5ccbf8c6a1e3bd15067cc117f3dc9f21e6e8304d58bb31a1766c9ce3dc778559e60b539cb74fc35e6082acb521e394b98910b32c66c8ae67b4e0bf8599824fcaf0af2fe4f9e632c4ec5ac65ca3afe5ccf334c1890b55fdaf3049f9ce2ce5ecb98366d7ac632eb99ce6782bccd99e374196bd9734ed0f70cd50cb0c32bc156bf830dcb396664d5b8ab9b2a332c1991055afe59d8936459c9109917a0d92645b9867285fcc19860af30c5e8b73942ccf70af16730c2acb7365af0bd33a33a6c8d797f594b6839d835c4594bfb2e19230c65ace1960d9214e70e765c61ae67587585b8b98952bc3dc6a9660c35ccb8864b067593ad08624cdace5c45943dce705bb226cad61b21ce75b069f818938657b36b386cae21c33642bcd0b36b58cb8af0b50bd36457b2ab98324d9051b3a5781ba6c9463ad650af5cd8333cff0d31ee2ce1b2c885baf60e76bd7f2e67583656b2fe60c1b2d9875b060995fc60cd5644cd85a8c88b73656b39d3f16319b2cec486756b19d59d8d0b505195e6cb060b339c31a644c49656bcd95ec0d565460d9919d69ccdb7a0af674cab5e6857333d0d)
(br 181
(br 106
(k 9 16 0x34e68cd0ac61ce698a30b50957350d2be1ee57850b0a30a749b259ccf0d095f3ed1509d3743dc7d87d9ce59cc118517f1de6859b0639e63ec73abe6443bc75ce4912266364698c131acdaee0f22fe3fcb1b0a34c70caf8e4b427283ccd3abe644c10e4b4e2c62de6fcc71ca9b8c15dcb30af13716a7b870caf34c3fc34cef0b33ccc719f0579e6e19821a67242ecc18dfb92638df8f39831e41e58d2d418ec1b8616a609ce1660bb39c9b1a62be7d8519fe1362ccf30b51fe579b29f85a9cd01f4a111ae68953641b2e69220cb392284b51265a89b9422344a9b21c248812adeade70c365bf644af03c98e0d31ca5e922d0870c3dd372bcc10e48c1614166738f34fc6a4ec9c958c2cee199f2de69abe67b3a38265cc49953522fe624579b231c60b7a17736541674d08c2af631265439c6a4ceb6e32a57b0a1ca5eda170c6844fc33a9fafe35270585342e1842ccf1ba19242cc15ed9b019d304a137e9f8d4b0a37ed0b86c8aca1ee0724ff1f6c69ca34cb315f1a7614778c295e608af87dade8aa7633a33aec9c134215e1de3fd3304ccff2dcb398ede89989b95e185675b7364434435a1177342d3b3e33a1b7675a7342644cf9821914546dcd38e4afe3fd8534233eb38cf70d73)
(k 9 16 0x8f17233c7b96607b90a1666eb7a0eb8c6b92ceb4a624cdaee4556f01e4e12cc2c6679b21732ccdd3fc33ac68c703c9ca678b18b33645cd774341867d8375914ec6a4c8aca0af3364cd7727ece8cd9651ee18e5ccef0a116326643899ae673b4e19d3bc16330ce7196ce873ae6638dd1eed393a1420e769cb32e41721732ca639667391719e165276c899d5bdc30f70ab19e6c828470ccf3946ea162ee61424c614bb9866c9c33ec2ccc88614cb9892ccd91f62ee18e30c31c5b95ef3b3a1426747d8df966e184e9771725a8478af1666753339c30cef4dcc10c71de33c7b8bf8bf98e3bc304cf1ee9b86c9fe0af4fc7b82f53f34c137275771ee0ff2bc6999e0b516f3dd890a31c166d771892ee57a7e6c833c9f9a7196638508c35bc3649d3059d06cb7a386b987b8c10639c33044fc7b8c13659d4dce719f0c29b2a089b8cf9155bd891ce9d8244124488af33cc709134c33c614ce9a53229b8d299133ab786396f021cc7284cf70cc107b98933c19ece95e19b704675a90d3ade675914fc5bc9f8cf15e1422bcc7172609b2b29e61ce34c3ec4dce70a33fc489ba4541b2284e733c342172d29ce19739d372de60839dbd0c3394364d30b50bb0ff28c31cf33646486c8e734d3f05b8f3364910af0d9244698e52cc66caf8bb97f4dc0cb21c4898e4e8578c35bcc11951821b24899ece869c7fb0a6543659733e5bc69460b0621a5bd7b4ec122684e50578ff19ede8e53646985c427585342d38d29852e4c15cce9))
(br 121
(br 196
(k 9 15 0x1962ccbd8342b6abe1992feaf86389f31ce71b29b831d376bd7715f60c69d7b2843ac3046387597732c57865c9f93e254638af364a15bc06c95f2cc638c14dd7f0d904f9b237a27c5a98e9baee5ec2bc6bd5f5bda90c6afe4fc27e9b97f1a36946643ad372fe376d3abe332365af5dc5fc4fda760c3ad6f16f5ecb706c8cf66c16e60b5e0c8b4ebf86acd96cc2bc2bd6f031ca15bc5b9b2cd83653706a4d966d6f65d3f0c135e0d94fc75b5606c93a356609993ad7f3426155f0eb1333045bc758c12dd8305e868922324b716f16e17a9b982182cc8d982749109d09d2cc678fa0e2274b509d214b736413a63860c9d05aabe9f9b23dc57c67d372de2be5bd333042546a8c90d7a6660b3250aee0638d3245f90af26e336b798216f30435ec1b860ff60d8516f13313f2bd836f4d90d2b0670c6bdb3665676740d4afee1b560e1aded5b4e2de6cd970d905785789f9820d51ba57b7a50b86b7b360c71b29f86c8db9d65b8e18b7305831a50eb0c70d93fc67b86d783069f878dbd5bc2bcff19ee1b36b38386d7acebdaca0538afb3233270c9f67c70c70d973fd67060b46182cd9a732eb68d79a75ec1a612a2f459b2e6c82d59706d0d365dcb0de93ae19d619157ccd84f89570d151373361422e457ca71962bdc3304095364354c12bc698b7166d783545c9822ccd15bd3b)
(br 206
(br 96
(k 8 13 0x364852662742f4578cb1774cc6945fcc197717ccb93ab7875830ca70b527c39c4f93a0e7274af9660c327c7392a6c8cf4dcf19a14dc9989babe5c41664c8af1a757d7f06ad5f66c33cd38af73c65ae6075a7ef19a1266c186acd92feb38d4933057a263446bd3f16e35eb3b0627e2bd7f059a7e344898d2b5ec8ade1373466bcaf8d7a66bb8afafe177285730cf2bec185ddab3862be2bd8359d9931c0af2cc4fca15fc27e5797f5c418e265375dc27cd08ef19e2bd730bfb5215e5081e5c32cc27c116b999e2bc910b30a133c70ca715e5a8306e1b3625cc757c2cc2be2bcb36bc15ed4aee19e31c33caf2856f027c4daeeaf8c1ade998db9a12be36433c70cd916a5785a8d08bb97f306af93e2bc910afb0a5dd3359cd5)
(k 9 14 0x2663925a93f354079284d533c2041663c9fe12e6a9a227e0af2d56f19e664d30738b38a133c3d8d49672cc355851e46f4698648e94fc32c9f8f22cc9d0614b33559931c3a42742e64e97f724c90c3664eb09f96a27e33cbd0b999e4fc4fd6f35435460cbf97734433d7315e15e4fca10b33a41de2853f2f4c70cf0d32f4eb2440e88b373cccabe4dd7f2e62e637a6a4508b75bc6acccabe7586a9731733063060a12bc69b36d7ade30a34d5f33c4dc386b98e899960c3dd9b0af6ac66d97614137614cc92e2bc3dcb30c333daf04a8d56ccca97f0cf66c2bc678eb60dbd59c2dcd28c96f59769c65d6f3324e86a89d1975bcccb5616766427cbfa6e3566655f050b2e35e57d835bcb316f1aa3fcf704eb326986a86a8ff25c2cc285975bcaf13711e0c9255991973fceb0408c72bc34a4ab324dc284284b3b326a865d6f34ccf5dc5fcbb8b7857aee2de3dd7f66c354bfb060fa28c648af99e13e386166b789f354af1562ca2ca27caf1226394219b0b54dd7730a26e31d7f6a42cab786ad3733257d7719b1656bd830b7b36028c574dc71734db83895ebf96e0d56bcc295f2ee37a744e0b3633219ee18c6ade5783fc7585995ee899960d674fcd9))
(k 7 13 0x59418e4cb5626e6c89bb0a644c69996ac5c45ec754c739cd50e49716acd919118532a4c8bd9aab28c2ae6d78c286ab1a1b2ca99959c4dcd4839d372ca5c467cb31dd645af0b28af66d671670e74dc66daf2e6cc98231a07f95ec689107f364608cd8c15c477430cc11daccb560639dd285995cce9)))
(br 116
(k 8 13 0x3563469d86393b304354998afb563fc6ad0d0999823463059d05b95e998a3186ce9b29b85099709b9a5305a335e1aa3246c84de013059d665771a719d57c6953f0d521a68d3b60c4fc21ad999b0d960c6ccd78d2b06ccb3a0ff2cc16630c5d8af244dd1a69d870d3b0c7674c159c1863fdab0dd04fb2e3bcc14ec664665771773643ace19826bc60d3f6756f0cb09131c196cc9ca163664d31d605d92e7f8af9d62c6699b219957cc10619fe32c364d371c31c7786095f3ac698cd8758c133aaf869875abecc9962e2166332c1849abe758af8b19fe618d322e6cb562c6166166cc98e13f5c4d30c71a65a863a2a2be0498c36655f2c66385aa6e2bcc1069b764dc1ba9b986332356c496658cd939c6544dcb79822ee38ab888ab9a3b45dd9d0b7305990ceb32305855cd7f)
(k 9 17 0x15e34c34cf7049b6619934ec18c1ac66cd910931a61a6e1b36738519de0c174474460b922c669ccca821fe306664e734e1fe70abe34ecd82c6364364af2cc2bcc139c5cc6ad5f31a72a6ebb8b987f86fd9939c708f3b4eaf8738af16357c7f8af9ca3dd3709f95ecd82be859ca1421422cc60abe15e879ce2be7fb86c283dcdbaee1dea3860cbbb6e7f81c2599771ba7f8d31473323fcef2bc33a31a664b74fc8a831dc30c12d416650a7e6f4c29d132210ace8c160d630c49b243d990bb1669b95e6dce70f7069a8e778bb98605999d32aa3b860c160c5d9a758c2c6598bb0bb1b32ccd918e9b858dbf66460d0f39c2cc31a665635dc5dcd91ba7f9320e13641470ae1acb32d41c2624b336431a5997b24c1f46a4b32ece71861660dfb06624b3126738c331c39ccc9a6afb5e1470b3216af8ff39432c69816ac695e142638991b2599ce15e7b85cc2c6618579732ccff3942ec4b8358359ca0b5724bb15f2c66c86cb32599ce1c210b57ce734c58cf75dc1911566c8c18509665a85b97634ce70639ca16a73a1616a364f74fd0d065872966374ff1a633258c7f9ee42d67)))))))
(br 138
(br 125
(k 9 12 0x578d3192798ab96e199324e90f31923047485e8c115e264255893ccd90c495e3126c9d2b78be8be9921ca608609b2ab91e09fb126c86c99231e33264cd91ce6089f8bb0bd30472858c4f986182579b2a1837472b22b595632618927cd919939c1826c96f1ceb585e8e917b2de1735dc2959b64c59ccc9850c292a5eb126c85ad8d0b59824fd7b39cf305f9ce374578579d21423a44c9b206c8e7694bd0bd324c10e90b796e4c8ad18272aae63873973199364c986093f0c11f2b798d06390a36460b3259b2e6393e6853f1de16a31cbb91e13e23ca764cf316318f0a139d3f1de322b7869b1ec68c6ac636abd8d198d5bd5f2e6b58cf8698c11764f8b727e1565ccef50c1764585e85e98f5f430d853042dc778bf58c64458cc1395573545bc2bd8f2e627e63c5bd732e64f8f718e509573543ccc90bd3ac34c618c118555c1925789f5cce909f96f17e2acbd04a8c130d572e6728b783cc618d1ad6b793f29c27ebd866da3069a7ec8ade0996956716f5cc9f09f1772f69f98e1e62ac60c12a60aee30a6658917c1825289511a1863e9420c713e2f8618c72859b1893065dc62460b361e64f81c5892ad672bc59c3364ca8e30cbf3651b)
(br 181
(k 8 15 0x2de1e62de46da563cdc85a99b33cb99ee1825d8c318e17a0f133ce532c3745c47c9b218e57c66c22d5f33cc9b0a1f2c88cdae22deaf95e6a865ccf5ccf30b783e4f763cab07999eaf85bcc8b1e34acb9a64ecb9966e9831a55ccf18d19ec782cd8d31e5ed5f1571e21b28db4a5ccf30d30af66cb99eeb38ef0ab2e60af2f47b8c79de5ccd517b05797a3942f4d36345ccf73c5430608c89aa5fd630d532e5fcc7b1a67c63c78af613f6e4c70c7060a7e2ae63457dc30b34fc2d4cf0ab2bcd50c293f69477d7b19158c2bc2d4cf31ec69e2e99427383056f1a62e67785bcef3941aac7866cef3958d02d5571a55ecc69e615766cb99dec2816a7887889d3046ab0a738cd8b50cf1822f67397319b365bd5c4e9)
(br 139
(k 7 12 0x1deb9832d7331c0cb39cc70e76657b2fa13b2e6cb88f5bc3a4be86399617723c24c23cc331cb398219617d3a4ef2e419e32c619deb7aae0b999e748e53a443d990e95f4608e543cb9ade31c559962de69b2618e1cac6877830d7d39d570638c35ed9906394630c598d35bd7f0658d32e6728ef0bd9772e66599919e2e67b8559a65c815634c991770b9624cb3945dc6998d38434cc10ab196304dd0cf1a674afaa18678579c22ce5bc729a63a51b)
(k 9 14 0x3a43cc5ece95fcb78284d78e95bcc7a3617f09f3ac67af63bd430c4823c9d2b4eb23629cd51e21aa3a4450b795e1aa7c9920af2849d16f33cf308b31e3e4ef0e509d31ce755c3a43c4e71771a6a191b58c5cc5bdaf0ef30479b0a634b8afe070d713541e66a84f9b2609421aa2c6c78b89855cc6cb5e8d83c46a8eb61430a30a23ce73043558d6bce0aae0bd92a7042eeabb0a635af624079a36d98778c73058517f5c4e91912da5f4182be97a1d93124ab1aa196a2e21ce789932ce2e2b79e6171754e4afe55c7245ea866a85eb5eb8afe18d3cd673542ce798cf46c23d5706a97aa1bb23921e6558f09c9615891a72fa46c2bd7115b2e2788c298e74835ebf9e61e60d96656f6242f43e4ad1af625570c4b3246d431131433bc5fc6256f2f650cf30f346c0f31ded78d2ab9aa3321993ccd518e3c48d88d9632aec29713a4c316f1aa2f628ec9866cc4b82b797f2ae79851cb79668d81c55bc6915f3545bd892e231e559e633e5bd1b59c1aa1aa7c83557b665c91672fad991b0bd9e63bcab50ca765439cb38878609ceb9863865a1e3bd7b0c15bc43d9317d063daf5dd990e95ec6bd6f066db95bc66c70d6f63cd7b261af31257cd903a4d969415e6c8cb1993546cc609a6c4b1eb386ad7718f1b2b7b4e7981aa578c73cc2b4d78ef23c3125682dcd52fa32c8f39c36415ec29aa15a5f46a8bb9732da32e6457d304e71d6508ca879b0a1863cd770609e63bc5bade748e19af057afad9aceab81891896bd6763c55c1966a8d363d7d18d04f8af35e66d8f6657706a93e6bd7b3cc1ba65a1e0c685e86f5cc6bd7b30d8f17360cef50d33))))
(br 120
(br 204
(k 9 15 0x16631c6586159d0a70aa4c88d10a6886745511aa09660e732a68ab632a9f8b993b0578e731cd121e608608608a13acca8469ce74afe15a6546884cb5e35e6a87593f1dab38c11d20eb5bc1dab7aee1da609850c195a18634468cc75dc30c57ccb6142be6582857731e739829993f67432cce8b38ed65419e21659b2a33ad19a22de2ded7833c76ae63656733aa0832c32ceb5bc608bbb1e99b2679832c698c91aab38ad97733a30456dc322661859dbf0cb56c4b879a7e15e2ce658658d9675770d910a15e6a8caae66783dcaf304d10c10b999e508568c132c3ac698c30ff0c95dccb674ed0bf9660d111635ec9966b9863464cd958c56b3aa0a360d33244f9a631c658bf4cc4cc3cda33441d2d198614233a355330d3132769956143a43a5852ce355a10bba6668d931670b78a11d2798689de1a273b462ce39c59cc70e727c196858e723c0e739436996509da09f0c8b5e63a1633a798ef0c308f17e6159d0ad0c32845fb5e738798e73a42164face999821aa14633ad184a9aa37e609a21b3355950a302149f284f30b939ced33c33a09f4ecc115a618618618b393e608cb8c13cc67418e608ad284e74cc0b237eb393e13e5c8c90852b4ed3ad570879662ee7b8ef1ce0951226a82bcd510ace99e1561ee678e709b43cc11972ee0e5304e7079aae2ee354cf08717758cc127e19e4ed93345a317f0d933c675770ce9a95dcc1b1a1a22ac2cce70e730c2cccf1a10cf1b2de9aabda8218618339cff0f70b339c1aa599fe16661aee059b5e30c10e478b35dc5dcab39c7998218639ceb4cd43)
(br 222
(br 161
(k 8 13 0x1ce1a26ca7e13f13f675772fe5ccb6b3e0cf1aa31e73860986728738ed21e24cd11ce2ee729820b3344d50d51a256b22042982689d568436439ccb0e73446182bcf31de15e739823ac3226896635e5ac598c7b225ccd199eb8af61a36bc1a2d0ae60b5b1e6087395a15a3057704d98268cbb98619e65c5eda33559113327e1ee16a7390f2cc3946888797363c31e73ae25ac4cd773042e635eb896a076ae2c7a1e6785c4e716b16a678bb9866cb3ab183fc739a22c6a096b072a821ce598d90999ce5ac799a61ca6183cd673457716331e60c31e33a5ab3610a5cad619d0712d46c92a2e5410659462cc32c739562d4578b90a31632ac5c92a6899e19633c5c4c33ad8d)
(br 141
(k 8 12 0x7f8649e62ee4fccf07996612a678c10b53256b18d34c1ee5a8bb9466881e61e6b58609866a87b9a25785a9da30ca1284bb8d163411e50ade5ec14255857a6e126cdad6678d363c1861fe688654eb18689ade31ab397b05599e1a270cff18d5dd6332c0599e633a63ccf3456f0cf1feb196b5cc59c1e6ce82cd850579e69f9aa047ac6ce99e5a89f8354b533c3cc6796619e19e59b0a336ce99e5dc5983ccb33549521ab58b79632d66183a58533aa08172c999e17e19e2ee0be4f8e25a86586795630c8d0b32159d344d9)
(k 9 18 0xc130a654728738b1b2a32458c728cab0a5c4c32d435eb198d2f616630c1ce599a20b558d850598a139d3f6541ce30d8508f14260873a7ed19aa3b421a649330e5504182d797110b3a41fe599af1af68cd10b88d10d11fe59837259ace53afeca87fa6630aa09aac983ad950b3af66358514e2e2618598c134459ced03458d5dc2663aaca8509da4a85a8c127e196bb9a219632a6c8285a32bd715bc282c69676159d0d933a2ce6a8649951b23464fc32c8f5c42f6ca973614b50cf0b7996b89853b430a675d550431c386c29969985596719d0b959ccf27e33a2ce216b9b2a598b398268b267988699d19d5bc10a5cdc517734630c2d42d4d958c23450b1a0d1214c9674cf18d59c2d43f8cf0a744c34d0b04e9567f8678c7b1a5ecbf9ce5ccb303e85a97b22c39cc712a6786447d394216c782bd8f3fc63c6fd8d39c3fd3b2e65983069f87fb26b889f98d394bb98509f8c731ab88b1b0a16a688be01757122ca11ca34416a688af0812848d0b19563645192a6786fd3732ec796318d5fc9f86fd3f266cf9ce0c74fc6458d42c2c67385aa6e70c2358d1c364cb99fe5bcb367464c15e67b1a5ed6735463419d5bd7164cbd86882ce5792ac68ce8cdadeb88599675eccf18f17b33d850644b319b59cd90c714216a2ccd967428416ad2b3a73a7e798c78738509a563d630a15ec2856f13338631ec985c59331c345a507398633c5c472b2218ed2ac61e632230d6f67d9d17b59cc10bdb0a1fe39d5b1854fc2e42e58533c3fc619ca1ca18ebd9820cf31e5782e4cf182cd87999b364166c697b39c32c6c8e71932bc5ab725cd713a56b)))
(br 210
(br 161
(k 8 14 0x5a95e678eb0429722b4d30991772d6ce9b21925acc125432cbb8779d618633aa099e3b43b40f65a85dca13b4cf3043645dcbd9d62663dcb33a45a8bd9861635059d19d3b4cf067af619e30ced3046305dd6333c34cb31824783b4c11733ac31ebd8bdac633a4cd8d5dc305a139c3056b2f450417a658a715e2d4cf0bd873aee659661ce3b4b598219e69825c578b19debb8d796633cc33942d62d439d7b33c69a7e0e76445ec73b5e2ae2f6609675dc63443d7b0ff5dcb30634cb3fd930abaee64c2bc4aaf61630f764d9d16d304bd8e211a68426c518f35dc675411ce4299e0f75dc5dcb696a5ec578e74fcd1)
(k 9 16 0x2ee5ab46282c2856cbd1a642c67b2a1853fc2cce54cc3265bd9d19f6758d2ee1fec98bbade5ecb305799d2cd850bd0bd0bd6142d4e567464cce90a6785a82ac3bd6f67c346b7946ce86142ad3f326ce9730ef5bcc70b35ecc10c1063cb32ac5cccf3dc70cff59c30c56c30ce52ee4fc675853fc69826c7f97a67867a1630a6546157b39c16abd98274ad60d1986b783a2be9d52f4304d11a90bd1ab34533635770bd30a17a2bcbbb469f83458f23a698d15dd6f30a5b4b98bbaf6d18b98689d91d2cdb2a0e95bcbb87493b5ed410eb4cd9316733a19363463d7b2cc5bc59cd15dc63cbd8cf6145ecbb9933045ec3a58f1850c70f75dcbd0ab39d9d4fd6b3cc30a5f5ab2b658cbb96b0cb28416b33c2d6c89852cdd363c6fc32d951773642cd6b16b63d67075ace2cd730c196f2fa5ec635776ac19ec997b63cb9b5e1e62c65ecc3282346c2858cb396f2e60ff30d5b2f59517330ab59d20cf2547687457d17d30c30d630b199e3ac699da5e8b1a8203ccb33645dccf1a65ead60a30cb15e5a82f9b2b78c997758c33c6fd77059b26b595b6341b267b063265dd731bf2d6b39a231a2d42d4c3394364698b599e0d35aca71633b45acbb96330c34c67a82c2b3a8d8266739af19d3b4bd061b4672835e798e7186ce9a2346748142658d319368c5dd6b2f4196768bb9af39c3bda3394326b98d799323cb39a26084f85a83e97a578b385eb3a658d78a146c64468cc9b3a32217a768d16bc5ed67304050ad65e99530ce933c236678df9a32d6608568bb9a3304196b1839ccb4cc5dda32d6ce91e0c133c8786bc3059d33c6c9e61ab196ce8768639865acc115a7394210b3b4678c12d62d679ace0e74cc30c39c6fcc368cc119e74b0a06bcc28c89852ee3259d3047491b68cb5065ca12f4ca9861a659c32c12a569a630c34cbd67474a66067942ce84face19e1672b4d32542e6ce96735646c59cd3614ed3ad57))
(br 117
(k 6 11 0x99abe504bd17233a1c4d915a1fe3cc4f9d21e6186674d91d21860e2e19973a41a4852f4504b903893a5a85c47928656996d58568c32861b22e4f30ad3a4d30a70d930c2ee6199632a674cf16f5051b)
(k 9 16 0xff32cb51867483a4e51ee34c674d55ac3fd1b09516b1865e8d10c7a3632c32658ccb1673cd6b0b39a2ab8a71cedf99b15e5ac5a94150c85068ac650417a46ad62ce1a2b196b50c1a2558af05d2d47288507110a5e9961412d65e81c4bd2ce688b53cd9d0c314123cb382f54112aa1859ca192a14e22cb397ab583497a2bc910af2545acd096d21427c57ace163116348911862ac8d3441631c423c8d6743ccabace1a2a196a18530c394d08c888d6156b16a509aa05e9162848d1226541ca508c30cd9165e8b95ac21446a827499e196674738d326621a11b2c6ce8f32d43cc8d81ceeab3a395435042ceb598610d286c98b5ace688e933d7707985c4d52fc7385fce72be1d27990b32c355950e519558cc72d435e57d7f19755cad88db2a6183dcd52862c674859d7728669839cb1b0a0b9254d355d33087b3a23619635269a863aa6159d1d530a74aeea088d879899b261aa87aee32ab38c9a86688177674bd172a08244bd0bd32a5098619d28c674cb2ae33a798658bf11e284d52d4326ce8479e62f658d432ce6899e4b89987fa8219e85817a738d31fe30d4110b1413fca0abe4ecad97b2c6738689862c63fc58ce7654699aabf8678c88cb3fc698f71af39c344bb8c31961fe7b8d34cc684b69831a7196bb8738c799ebd8674e73dd4150c4ecd58bd9ab50c57d9d3262ce15ebfb2a0d12dea08a09b233cf73cc14132cff1a62ce2dea09e62de58cca99e1413fc59cf330c5dc2fe658bb95e7f86756f3cc37e7f8f359cd146c1326c8798ad98539cd50e73a430a1fcb3afe0e73dcff08533cb78af32c19e7b8bbac6684196b1b0a322728282559ee19e5bcf30af3fc69a36ce8678bb9a130a658699aa50c7486a8e515e1868d8f74dc342e48c2b52afb1e17e39d3b5acb3)))))
(br 114
(br 210
(br 141
(k 8 14 0x17e3fcdf8608ff63c1932ad8f02f4c758cff5dc3ec7fb060ff31e7d8bf1a6b585f98f1633fcc30ff17a2dd3f0538b79ee5d855cd1059ade6c93f2dc16e4798631c31c2c6bb9b22eeb99fe08f63c2ad6f32c5bc2ee6398f4fcd32642cc2cc69ad618e599fe16e7b83dcb718652aee0b763c2dc8b9ee6088b8b78c31a3634599fead8b78b79fe7585585dcc73fd3f1b2528bd34c8b9992b47498908730455cc796f17e618608bb93f3ec638cb1a655817a638c32b4cc8479b218e364850d9186749fe3687b9a33227d8f73262ae58daf23c34c2ccc15bc364b99fe1af2eec687badead831cfb1fe9f932f186bd8f0b32c634cbf1d61c75ec67471d7b5ac505632ca5cc34d5733c63cb2a7e2c619e2ad771632cc16667a7e5ccff6dc1f4769411a215b31e55c5ed65124b9967157665890cb1651423c8ff18f66499052b327485cccf13215719ec79860fb26565305a1)
(br 161
(k 8 13 0x17630cfb04c86249918257af61f2132312c788f5dc30c478af6bd3339c32d0f0b19ce2bccf060af6778bb8b73323bcccaee3ac9f8af2b4346cc8bb95ec48658bb8a5664489321863bce90af2d61ce5ac3dd7758cc12e43ac7d8bbb4611732caf0b3076857a2ebb9964c8196579566e87388f3042ac7d84ca1e2ee7783bc992741da45c60aae2eeb191e05a91ebb89d1ba579861a61961962bce70448ab2bcd35dc15e559ba998cf5f42cc558b70991ce31a4fcb71730b739cb33442f45b85b9d66c83a4c489995a6e8364991d6c68758cbac60752643d88f15a2dd335dcc30af057942748b286195e16b2cc61b1e5ccad33cff)
(br 171
(k 9 17 0x5fa2e899631a622e2be59db32c66186187c9a67d830d7734e2ee34cb516e14a624cb4cc0ad4ccd318d1ba266bb9960ad6bcb385dcad674c327420c9982b59d1d269834c99899986bb8f91d633c8f075b3a1d634cad0cb1864c8e92743b46bd9d09d5ccc981f2699f633c658eb68c674af8d31f208f5dcfb4cc23c759865b8b59a33056f06590a26432cd984b9867486995a0eb1ce50877986608768254d32b434c990eb3045dc2be5bcbb95a2ded191e11e4c8b730c182618d33a5af1851a63ac60ace5c857ceb0a51ba3ac8508312a2ee1867390b2944b9321a6678be94a2bc4ca162ee35edf87d9af5f4e704594a116759860a53ec3ed6f0eb35e4796e1332d67d8eb216509670831a60d2618a11da678d38c9b2225c2dc244690c32ca3c9d615f1e442c9133d9d2b47043f8ed0d5b0a14abb8eb674b39962be45c30d770eb2dc679d22d62dc43820ce758c17b30aaf8ef0ef5dc67ac62c6458b1afa59cc30a10c33ac930579ce898af873a262be498af89315e618c98ed0c33ed7d42cc131c0af42c39d5f31c42c6e9763443acbf17310f1d63ed850eb59c59cdd0793e4c30d115f3b430d6b33c64c30cb996b64468c68d730ef2163ed6b6143b43ecc35f4c10b586155f58c999f633c878b99d618f4cd0b0e70dfac67d8569d66196e18631e64c5b8cf5bcb997d3a537)
(k 8 12 0x16611e69c578ceabe33a7798e1420ef2245dca519ece8b35bc4fc5082ccab1de18615e559f619b68c78d776745cade0af2c60af3ec77adece836acea7e5ece71830fb58c1664fcb3b6abd87d8b35bd652e6638e18e199331c60c5dce396531d630c99f61f6e1ade2de2de2de619f66ca6e608698bb97e5cceb0b33fc85a660bd3fc5b8f90b75dc859f618e266659731a63e45f50b45c6145bcbb9b2a096727e64cff19d2ce33a9f98e077ab6d3af62f6b985c86bd7307fab66c98f4cc5dd9d664346c68c15f423cc314a15e5b86c9325ccfb0d90d956d33282b7b1205e9176d4c7061b1a9b87dade42c30cb78cf1822e6639373bc19e488d909130cff5ace9))))
(br 198
(br 196
(k 8 14 0x28655cc797b0b35bcada361d2b384a8d9b3aab86e97750d171832765ede931ea19772de3564ede10d1684366bf8a1ace366ceaaedf8ab8e1ace0cf45c67cabaeea19932b6be84ec30c8bb5e42d7b2b6d181fec78e4afabb8ce8bdb1e748bb8d7adeab874b869996b099ade27655d7b10b18f2167dace1bd3643be6c9bd67450dc91571c36ede108db92d0ad6cd8688ce8d122e33a6bcd1a663462eece9f6ab83fc86b423469f88593b56ccead61b2034b4661859b86ef845dab56c2ee998ada2e68cb5b3a74abe1e346c68433c598b7b2ee98599f6b58bf83fccf5ac6a57750c2be0dd275c716f10f326dab1e6c9b33a541)
(br 182
(k 7 10 0x2ae0a11666584c87f966a1b8a16b5047d99b16f2d65dc5049908766dc546c2f459ccb64d8f5dc9f8cf1ab6d4e1b1e2eedcbbe1b93fccc9912cc50473b92a18b394355cad16726672446cb39561f27d84493f06933d4317f04cafe5582ad3350c344692fe2bc34b1e1ce55855a766456b2cc46c5993356cd5)
(br 42
(k 9 14 0x38a099bbe5b842c9b9332ddc555c3442541a25acb32e5c550c0f61a42dd417151b2826c98632d1b0a08c346da7141216c988dafe16b32dd90c8aee12ac2aae0c32446bcbeb92a18166bba8612e2eeccaae1762dc618bd16632d1b7149915f3222be2669b9770d34342be8699626632d6f052a6e5dccc830d775bc86932ab83a25baee1bf5dd0d17760c6456b0bb9fecca862de5ac1a6b58fb34245d770910f2224c346d9d0af09b15e2be489910d16856b059ad64c8fb0b34cc26412e488890b3264c304c966998489a23482bc67a863465057f04c96633c7cad60c2b9230acead6af833ab5966998282bfac659cce97b0a1132b5b4229833acd8d4abe64426468b42b593356cd51411571421364dc5097a308a50ad8c25a85c8528fe3665083f93256d990659322859d0ef16e33c6985ab3a15e2dc6ccb914a1864c8619772165aaae4883ecc30bb9f65a8bba2e19b6e4d4ad60cf2844d82dceb1f65282bca526541364e9)
(k 9 16 0x17736418e5ecb395a3a42dcc2977435570afa1a2accb15b2ae0499f6abaf66a81333557726e2ee2c6528cf4344356755cc1b3a0ce8990d14345b83459d6644ccd55dc0997650d1aabdb5e0d531ebba82a18d796718f5ec6fc8baee5051b09938a30ada833c3ecb33542ccff0dc9668da8221ace8638cf2acab26c618cb96656cd18d1b422bc30cd08cf0b52cc57b3a6a88696e19e3dd1b19d1b274a6eb585accb10d0bb8d116330cdc9fe0618b35ddaf4345dd4119d2d6c8a860e72ee6385ba1aab9321915ac3fc992828d839d0d0cb2ee16eceaae19d6441662dd776bca0a860ff5dc5dccf2d68d90a35e2f65dd9727e1856e42cd375ac67430cd9294e907432c5a8890b72442d4a108906c8912dd570cf16632d4306187daee6c8cb46c5d0d918e34c6182855b236236528b332c1861fe6c87399634d770d34fd430bbb7216f112bbb3a685572642cc868478b921a5bc344618ceade33c9155c346abafe0e71a2bb8cb18609267a8607730c6594146cad05987cb46bf82ccd119ea1839c9514333c7ca821a2ab89f8f916657cfb095286998a08615b926467533067b363e4af0af12221a3ec599b215eceb220913444cb4231e4ec4a95b0c89f26859d57d6b354e1))))
(br 171
(k 9 14 0x4c8b1abe618f90569f2578af9d60c730cdd09b9865cc2645f58f58c31caf13718eaf9821aa15f3ac13a75aee33c5dc9d9de618608b705b91e50c2dd9d1734dcc339c3545dcaf96f2e6e28afb12af8c33ce176bbabeb18578744d557d7315f624b7b3a2ee57cc13ec33611e284e73047459d0d799321d8919d186bb9dad1824c658af42c618d30a533a374609ce1af58ca19672da5bcbd99e0c344c33c618c2b3a304e768c1ce65860860a1663831c93186758759a62c61ce46c9311b1966199e7685b81ce20da331c69abe1a630cbf05298e3048695e7db7e0498c331ca51f2186274dd0568c35dc6dc578c3216678569f217739c32d0b17331c7c84e98652b3a17342c619892ce34c688bf19e5691b18632d770bb94a36e678f91babeb6619332c6985298e19634d770d333ced08723610e5c8c70cb19315f30d7d2e606d11e4998e859828b827439c8f30c182739de14a58cc71172162e65dce70c3355bd069a2e16e57ceb2160c71af23c674bf5dc5dc6eafa738ba22e22e618eb1de14e2bd0b0ad1b91ba5dd7d0c1354e72241123e4b695a0758e71f652aee1f63ad9330a3742b434d9d3e4b70c305098e858f91731855b4e70c75dcc16445dc5dcc322e186778142af8c897d23c5f8c35dc5cda10a1614e708f15e1d214a3059d57d0b32d33)
(k 9 14 0x33c2fc3e94a0b73ec990b71963fc85a66216bf857c5798256cc30ff17745c294fb1f234661b3a0c167422431cb30c75ecd19a25042162ee7d899674675a32fe749aa3465040c35ed170cd9c537aad98f4cc5bcd99f60b7184c113305295ebb9674ccbfb5e70cbe81663e4d50bb31d331f6b9b3a74b1219e1a230c156579f61867f861afe1f639c7fae66c85fcd143c63c678778579bf39c6d5655dc2bc558d50dd5cc34460b36346c8b7a3460fb304ab1896d46fc37430cc163ccd9772bc182b2932d7af608795634c75a8268c7d8bb87d8ef5ec43cd5345930b706596e2ee55a2e1a63ac7798615e0d930cdd1d62e63542bcc32ccff0bd97d63c63d731731826745ed633121ba3057d6bc6f5831df0449562e46a8c12bc2ac5b8b319630c2cc4495e4786187596e2ccff5dce74cd4317b0bd99e18e7faca19e2ee13233cff58cd91171a30d11f6bb867a82b1ae617b64c678bdb422f63fc67aeec785dcd92ca34c67ccb19f1a615b364ff78c30cf1af60cb30ceb5bd1b))))
(br 108
(br 204
(br 121
(k 9 15 0x14a1a51f46e88d94a3129b96e3125c8ce9820cf17f5bcce8ce8e9635370608da33ade99215f286608af9323963056f0453a45dd9d6943065dcb7b3a2f6a18bb9731af5ed8909f2649d30c2047c8c98b7b96c48c493219e2e6599aa614694738f905b9b318e428951563264cb126886bc2cccf2be614d50dd12a4c8b88453a4c36542dcd982557f2cc5ecb795664c2fe50cb38b392abb9af0c716f2cd9330a4c8b384eae60cf5ec2ad6f6bc4edcb2ee6142e665d6f64d890cf13a2cec28619f20cf50cc497f2de15ec99666a857c60d375dd9d50403e4c95bca734c13713ebb95706e9feb3b1a2aeaf88d8d52bebd85dca71770da4fade61834c57c4f94abb84f8a31429f85286d6142440da5094a6098e2ee59cc796f15f0af9f25dc60ade1429fb120d5b9ab78bb8d5adeaf80fa509676ad3f6744fc5bc8f31e27d932cc374312674b31ba4c8618639664a8c28638c3264a50c73a431cc12bcfb1852da34a34a7caee2dac796f17730a31ed7ace0b8b72b785dd713fc11eb389f19618959cd795ec7b261d55dcb68625772dac78c79af59c0d52eec793ebda8615e5bccb8609776443056d30a09f6cc60aceab827c57ace1f25c4c199363c1aa274c29f26bd5f0d39f204dcb7294609f23458335e64d6f0a11ce23c852dc558c7027cb7214639827444dc7c84f98215ef587f94175caf847b226bc9d0408990f9274b718631c214d112ad284e84f868d6f2dc27cc71869b8326b796e30c638af694a50b735e34ad999363d7767533)
(k 9 17 0x7f85dc2dcf93dc58cc29cea08af89b30c2cc58cca9fe163654e70c4ae63122be624e72cc30439d8930c518b79a68b8c28614e7304759b30450ff1b4114368ff31d5b4cc2ee32eb79962cc6985b8ff1d699b261ba13e9f8ceb0a0ff3544f87f98ec98a50a55c4609f674813a4786a8c113a5b82559543c749a633c2ee7486099d1d269a2e0853444ccaf96313a618b684eb0a99942344c10639820a1304c36743742849b89d304990c11426a85c8b70c72ec61863982749ce12a13a2be4a942674748618af96e0bf304e704e9822e49f4ccca9d617e2ec6182be6198e14a22e6399212630cb7a6e2be6a9821a56bcc28c28e70e728e6392a35418e60aee22ec993217e18ea38af22e0c7304c328c354304c73a4fb55c33cc48e71333ac1668b8a50bb95e999d21d631230d9505dc9939c7b8598e7214d10cb19e2ee7485b9f22ee59a2e0c313f2ec991927da1a0a517739cd113a60828c28c429762c6609f632c3744cc2bcbf93216ec4aee1ba6bc11eb189f15e5fd773043053f39c67860a1e5585b8bf99630c1565b8cb1331323a4c35dcc98618739332dceb065825d9d30d7758c33ab199e32a3ed3f3fc0c334c9f8bb1827d8cf21e1822dc6793f3dc35e598ab040895225411f60af254cf27e166609ce6aa8619b09b1962bc59aee16627c5799e68855893286386324c794610a1c32158d2cc5bd7345c758528a39d62e63acc48d55dc5cc3ac5ccab2146a99e2c60a50cf345631d6bbb3aa082957730c13224cd119519d504eb27e1a2b19fe1fe1668b9d217e2ec3269f9560852ee4f8ab2cc2e667577312528528bf3a42ccd50ff1472cc1fe5d87f95614e698c75dc2ec6394a4c860ceb1890a53a57705294259c59932618688c718f0a532459a8e45c23c6389f30cc106194a1a209930cb31d20ab2647494abb85dc5dd6730cc10ff4fcaf3ed1b))
(br 198
(br 116
(k 8 14 0x166b5858d5f0b35adb309931c2368b8dcad6ad84e82e89d3559d15f0a51aa234fb0b56542cd6b0a51432d44682d4a146c2bec295b5acc305c87393a14a59b5e57d175c41a75ac45d1b264308b58b5b662d6ce97b504655710af85098ec29f6408b18f346cb319e3ac5bcb5a7e34e34e9f84c88d3fc59cb196b46d850991021f630d6f29450433c73ac60c35dc67a361f69f9121ce326798cf11b45c46c2bd6730c4fc675855ac6907f96a1e6d58504f319e45d1b185236b5839cb54fc2d67f8e758c3acbb8af0ff2ceb19863f878caf9cd2d464d950cea7e6142d5670b511ac987394a224fb5c446c57c3ad951ce5a88dad61868bab65e835e5a97f3127f85a95b39c30c990990639469f873ac646c274d35ac1d65a85a95f56cb58ad932ca85186795e19e698699662b65dd5f45d0d)
(br 106
(k 8 13 0x79834cf315e678674f30bd1424353f19d21a67863d1b1af50cc9ae256cb50af8af3ccf91e650cc799e2cc9f8508f90ab9f20b333daf2bcad98627e4342bd712b65a8ad93f2643ccababeca86795f10d19e86b7a1a6ad98f2cc2650d16367585136a18c89662865b8644b32853f39c22426d3f19e7f84dc8d8af2be5986758504095e50869b2659ccf1931712853f3cc19b5dc890ab322204434990b71a62aca708f28629cbd4fc2045e99e7b813a53abe18657857cc30b394e57857966798f73e56b05acb199e1e639d430cf1c2599932540992cd7719e2542ccce9125e8bf867859b3ab58b5af612a1e6ceabec2857857cb5b3a6982856b3dc2bcd799d3ccf950426c5089518e1ee35e868d30e77542fc5d8c709b09b254bd095112b3a7e4c89f96b61425429cc28bf264970f313f1a66148957c3cc4fc32270932b588d96330c3cd5f2cc16b1e6538bb166af89f3e4fb)
(br 196
(k 8 12 0xc31ba2ce374af1a67986796b2ce8d87fab616b29cb5ace27e4789b96b2cc32ec98b7a7e7d9e633a3527d9af2ce33aad8b38b3a7e5dcadbfa8d8578f70fb1d68d85acff4fc4fcd7972a197a1fe35e1eebb9670d364c674b39934fcf31671f64dd570d29bd35635e9f9fea185dc9f95b17b6bcb72ce27e27edf9f62b6c9a366881eeb584e84fd9d5ad6f0d315e7d8b589b9a217a4fcfb2acf33e43dc758cf13f59c3ec678f75acbb833caf04e8b52dcd355c22e3dcbbb5e1af5dcfb1833ac3ad9b46c57c57c9d32d0d)
(k 9 15 0x1eeb590d32c5fc614fb07b9ba2cd6b07dad69f9e61e630a7d8c98c9ad659827cfb4fc1ee6bd17186ada360bd12a3e4b8ace434655431bf2ee39c7ca2e0f32364aa822863222362e54369423cb3a6e0b75047989f1ce14ac89661e6286738f95c4d105e9e614a8d879966236559f60f33fca1879ade286286c99773dcd59e628664d3f1932d6b78b62ce50c9d02bd6f3ccb30d593f3cc7ba6e1af09559cf30b59e65986895b0a52f43445e9667b89f852aee14a2ac4a9667da361ce3847b8b58fb46d0d26413a6bc699670eb32c7daae16730c688cb8b3a6eb58619371567d8578fb0a11666198e7987d82cdaf2f43ac9d12aa18e2e28344f719e0cf58cff16616633d0d15f30a5dc34d6b2c64dc44c8b8fb31c34d6f55c186344344b70d132d7716333c5c4eb183058cc33ec645175dc2ec2dc4fcd366c59ad616b3dccf0fb3ad0d50c26e356bfabe2e2638afb06057aee7f825452ae259cc73ec2849f8578598bd4fcfb1a330c2f415e7d9867cade1f623c294c71563fcd1061464cd13fc275375dd410b7aee2fe3fc2757719ede87bb2606193a5bdbd3e416e336bb85b9f25185a991166c9a7e3262dede93f1fe5785dd6f0bd13a7c86399e69ad67988b99b05ab36b58c2834d435dcbfa8214e59c8b83cd775fc489a22f44a87da7e0cf58cb31713ac2dc5094ae68c28e59b75dc7f93f0ab26e39a7999eb58ae1f62dc4f9a61a27faee16e7b87b8c356c27d3f0c31ee32c5b94a0bf1862f4ff3ac3369f957183282bb9671775acf320c3cc224b88810813dcb514116a46845c8f05a966b58599e65e8b88f31a25285a9413ad1d0f31862d62cc3445ac619667d8b59e6bb85ac8111a3445ac2497a254cf03895616a79a7e294af46d9d))))
(br 183
(k 9 15 0x20478cca84eb120479f6c49825e85e87c85f8c71932ee3e4ab07c8af18eda9867d9130f933c3442cc579f21f613a698579565e9ee60ad619d06d0ab1a67b8599ba3a5c15acc499619d3ac87823cd315f3ac34c2bc638f91ba5dcc32e60f6c99f6608204eb32c30cce8d3117186609d2ab8304bb85b9960579466899e193294b59562c62825596b18267593214b33dc6244c9a612a64cd795b2ee7f830daf1932cc64430d83050b3ad1859b26bb9f607f9765e9d20cf186528950cf44ceb46c10a264bb8e696b0e698264ded030d6b099505917146d1413a44ccc9b3ae0871460b2611ece9130679896bc2ce619ba0fb6bcc10b3b1219ece8c16f5e92546bcbb860ce593359cbbb123aa2d6d496767468c4a8ab1821f6ce85dd9d4cc71474b2a1656756b64cbd02142cc9912ac9b8a165264b703e96e25c3dca519333c5acb36742dcceb1212a2acceace32668cb58ce9a32dcc13441a6c88b68e235e2d6e5899ace0ab2bcfb6242ac30c578b71922047d14a2f40d12f4558a734c2dd330d13dc850b31a64cc6193ace87d8538599562856b16b274c13e4f3)
(k 9 14 0xc717ace9892bcc28c797760cb69e638267463ad62d6068aee7fb3a59ca18c72dc624639963120e73043ed6531c62469c34ed797730ac498e798d78850f330ac48d798f2ccbb95b1d60a171c344b5b1219b3dd4333c45c45d7707968c30ceb0b35ac79863cc293e30a312d795e2d65f9f660a36bd82bcbd90209d0c993e2bcad8bf19e8daf615ece97a0c75ec8d88dad6c29d20c32867d83ed85322236c7ad618e30664c678c185d9fe344af1560c12bcbd3dc2f46899ebba362366582ee7d8c346d85067832c8117a254ff1f2bba86ce86388d90215b3fc64cb5b0a1f63fcc2b3a5e9d2b1860985133182c48c29d20c13ec5ec37495060b22bb94219e1a2d796e1f6c987d8c48bb8b9b5ece96e38222e7db263a5b50b59e6b38c484eb4e14a1f64c982c298e1f64cc33c644f90f372cc9ad60e758c39c608fb5ac5acf3614182e09850eb0e7304678679e6ce9671d2b9a6e1a617a294a38c28c7ace619f631e32ad78bd9af0cf5dca10a11f6c28c2ace798478bf0b533ceb46d57))))
(k 0 0 0x0))))))
(br 160
(br 174
(br 141
(k 8 13 0x3ac36651d7f2ded485f8c2ade5b8638eb09f16a799d20eb0c33fce90ff17f3acd0a8604fadea38ff2cc5bcb732c2cc638bb99637432ceb2841667b8f31c20cb124e92bc2ee658d30a9032d7b2a4e16242f428e659527599903fca92cc758cf09728e708f30c32a4b317b33caf0679d65e8578a92841feb587faee28e7596a74b3a1aa1ca1ca4283949116a6a9721ca16a79872b324c8678e50ed19e39467462d7f3ada917f3326e952b283ac1426e92216650cbb972cc83cca11d67482459933d73)
(br 121
(k 8 14 0x3542f46a8c299d1ab2cce9274678614688bd264748312c29225c8749ba172679a60d52cc2e4488cf1ba6982e4c73a4af07917232a2e43c9773a4624cf0b934cb50354b51ba4c9990d51a233cb93dc624428e91221fe2142ce7f97f11e2f4e90c4972698b98b931c9d3ac392ca98d0ff03eb925b8a3966ce8a383d4b7166ceb321eeb583445e9370f72cc3325fcb32742ccc72dc6756b6241563fc7a8a111a3396ecc8558b734c578cca6e1422cc1027a96e30c9d3745b4ec8ca891674cc8244b72763fd8916d0d2244dd057b1213e5bc624ce95ede85c8af3dc675992cd850b897217a3a413e598bd6243a413eccb125b8c58538cb16a7fb3a4e85c85c9fe0b73fc9f099972bf8c4ade7b8c58bf93a5bcd33ac1aade96b0b38a13547fb3a03fc7d0d2deb3ac485ad670812dcd30b32d61aace86a937624f70a3b3a3d451c910de8fa5b8b29732e59933cd9)
(br 161
(k 8 14 0x10f39cd313b18b34ce90cb1a67b86c8b53163fccc9b2428644ff19d1b2cc98b2a42d62cc15e4a9ea6c9aa1aa0d33d43fc9b364166ce952c486a8ff3a42bcc48b5171316354749910f5624624af364b90579fe1b2cc85ccff1c562cb71721720953d451cb3364d502dcb53d471cd90ff675890579ce74b5e0f56243fca90d31de10a549723a5a133c1f60b7364e72ac5ac5b8c496b3dd6f0ca9120bd96e2bcf7624684910af3a4d50cb0658c32645b4b7364728655992a4748b78d90d91467a8b3624ff3742dc27cd90cb18d2dc1ce659990d93325b90a1da2f659c6657f2dd890e719ec58679473a4b91af3163067685c8d91ad3a5475bc04e9af5fcc59672e65b8c3364364cf09d1ab6246256709d5fccb3fceb)
(k 9 15 0x3123641cad49666646246642cc996a59d032ac599d724d90d59b2c4859b320b96a4cc86c8ceb920b53dda92241cad49992cc4cc518b3624ff18b332a3aee1ee332244993743643646e9fe0d911e59cff33c374624c70d91fed38738c49fe5c9661de30a374f75bc2446c8674d9724245a91771ea2bc594c686cb3a1b2c49a11c2674de9b22e4d4b0a7385c9893fc364fb2cc2443dc3dcc58c59fe5b85b8f7674362b18599a633a57834c34d136f4b1b16df87face6c8488b2972d499e1a61ee4c9ba6aad618d1a6bb8eb30a0d36cc6cceb2e439cb99d91ba3ac69b2a1c25dccaae218507f966638d367470c31c69aee738548e51a66e832c498c36ac699d6d48bd8709371fe16e13a5498e3162ee9b8ff2d45dc4e9aace89b839d952dc654ff05b9b31fe759bd30a5c8366bb8cf4dc5b9830ff59ccab3a6c86e8d09661dabb93708b3fc5dcc58ff26e5b81fe65abe7587f8b75bc0eb1f45dcb92dcd96ac6141b2598eb2ee30ab796e0d31724dca968459cff4ed8916f0698e76a431ce137434c7382bc9d1aa708ff0e10b509d3841c24e952ce98e598186578d331c684e533c142678693645ccbf8ff0d933cb95ace9))))
(br 120
(k 9 17 0xd59d235e6341dabb8bb8d9352ceb3279864da9064ccf32c3ac4dc599b279b6233a6c42cd930d4a8664ccf3a430c568cf0f719e3fcd519d1fe3b46786c8b93ac74d933cd9959cb583322a9aa2ac3323bc63c1866cb327f83fd9d635430c31ee8daee0a93fc674748234af1b22e4674cb6f56b0c99d26a82a59331e35e1fe558b521443cd91aa35e0fa6c9d2c785c8b51b215673b16352bdb7a0ff2a45ab920ef0a33fc856646e4c78d52d63323659d16b3a58d50c63c6a99d36233a5a8d186bda363c3658b0b508d3261f4d92f6ce81b2c99feb9b7a33ac6a3667ac60d98749726c4cc9e61776657f59c2f6d885686a8c71964c88e9b2cc8365996346345ec6758711d352186738d3634e90ed6645eccc873b0e0e911ad4b1a6aafe30e19ebd86a4b317b3a58d5ad5f6146343fc75b621e65dc990166e2b1a17a3ac69cb399e615b152c33d1b2d61da5ac6a86585ace517a33db11aad0ac6dc864cc3a8659cd2852d9307aae213b1ce33d432d654b7a615b11aa2ee0d5296c99a118d15f695852cc996a56d)
(br 204
(k 8 15 0x2cebf858db11320c762cb90990913521f25c86a5d95dddf0eb362d9a860f92f6a184b8cf2442f6a18b32e4d559457d8915f1b30658b96ccff027459922122468956755f2de7991b02759d0a3196bb8cf674ff0659fe4285c8a507f8cf2959d1f68dac63cc07399e19e43cb350d631633e4d5067a8664c1ce3fd7711b33d9d06ccda99d0ff3554318933a79aee1e6d7832dab1e6c9acea58738ca831c57b3a2dcf50d7859bb25bb122ee3b2c497279abeb8835467a8e5bc2bed9947674214214b92de3266a9fe31e33a7a85b8d29bd6742c66590a7f842ade1660d31e6598254b333c39cbb62c10211a4a99e1025995e6a8081254cf04095e395773543b2678678ff1aabb90a2e2759720b36cc63cab18f3d43cd6f26543063d77674214cf0e8b62316429226546dc50c852e431663ccf16f31e598c7963166579aa1955dc244dd2651b594d9)
(k 9 15 0x7f9e61931f2e287cb62b6a9607993208d5fcce9d2c2abe1f20ff2de62d9316f50cbf8b79935ac32aec8dcb268d90a1b946c638ec91b5dc62cb79f24caca2de1673fc59ce9236a5b1230e3624c8c98cf07faee64d431852e23e4f371446c59859b26c48c98c29fe6a83ec61d6d0fb614d50c2b3a798366529711f92e56b3a40e930ec2bd27257f0bb9d2356d785b9af3cd8957d8d03fd7746c46d9d1913626743e49950c3e56d1d23623745ac7d9f20ff16ea185b8529fece8a187fa8646dbd3723859d0ff2d65dc619d2678f90ff11b6742dc679d2c9832edc8c8b4e675770f70b59ee3fc552da18e254b588d384cf0fb1c27c9aab8b1ab182f67e4e916f30e5fda957c0e75ad8b50cc986797f354196bfb421fe8dac60c3afe6aabeb6834d1b0bf9aa1933427da363e56319131e5fc644dcade2c6d4a861f20b33556b16f50c8daf62de1b23e4d50d946d875941b12e456862cad3e41867c87154b5dc9950c3266c8c7b528d8658d4a863167c833cc58b950cad0a1b626c85c8384c99b2598f91b16a4995942ca7c850cb2b524c846c990995b4d96441328db0a1fe31eaf96f1f95ace969432c684d50e952d8906a8638ff0b95ace90d531e3623547d8e95ada957c1b26a4dd11b6845ace4b263547c861cd557c62c7f8724ff0ff2ad430d532c67c30cff17333d1b52d6d634e5))))
(br 196
(br 174
(br 157
(k 9 16 0x973466a86996d304304778ad8ad9de0d56bd7734c5bc23cc13acc9060b4634c59c39cc12e5a10d30cdace65b661f668c28c684af9867582fcb7b5635e2ce5db1616f6bc68b36698d19ce2ced996e21e17e2bcfb1de137304eb060b0605dadec19d64ea2a2145896716f32e2ed7709956c609a613a1f59906eb5209d3ace10e1047aee869a632430c6483248534c60972d08366858fb73c3ac77af634ec1926137196878c19ce0fb6bc698eb1831a6879375dc2f6d1abe2163ad6705c85dd0f1d6479a61a65d9835bcb70c285bacec19fe7483857b2ce61c5ed151ba7b837474ade7d8e716f3ac2e48a8728eb5bc354dd43c66443d8b684b71676cc7447d85798243c778b324c3043ecd30d343c61c6acc3ade2decc9d62de1c25ed150d78bb5bceb0d5374f70699ea2de759a13bcc90738f70cdace659ba0cb5bc648b7b2e196b39d67fa8615e3a434cb9060b161a217269b421a23557b24c0d13041226097234c7582e4c13655f06c9d26c8b31d63749b86cb5e1b25c86bcb9305ad1af3456f2dc24c2bc24c9b93e6bd670b92ddb304e85bca3354c116a2ee7b865d6f0b523c70caf45416eb79d614e32eb78af17723c2bcb3364c906e857ccb3ac9d0f72d435e57829d6735e57ceb0b71722f44a95f614d93fcf310d15b21acf85f9bf62c3dc364fb0c13cc286698698b71ee2bcfb0fb1a6799bab7839c7b97e5dc3dc34ccb3861ba34cf317e2b61e6bb9de191316de9770d9614fb5bc73c56d9f1771f63dd6f435a506c9ba1bd1ee6e8e5694599fe073a1a3dd9f0bba1a5f8c18ceb86b78c19fec38354354af057b0ab79e62de1c329cf334c35416e5db16738ff57c1ba3642ee7795f0ef2bc3bda3304c305d9822bce71fe0ef1975bcc11772d4304b33cc28cf74dd6b)
(br 178
(br 121
(k 9 16 0x124fc8cf1f46cc9f86130a0cf35ede9856c4769720ed01f53f07d23c951da184c9784d89d61da1956c434cb94fc354b326465cce836ace0da508d785fd9d2859170cc59976fc33c70d6f59cc90d11ce5b84c8cb89959da11a1132b59ea2f60c7285c311b1af6c43b4c716f236bd9321da10a648d2070da173428cdd11a4c9aad48b38ab95f0eb2f655db3067b2e2f66893f59c930e70bd9a23167392a1ce4288d2dc28646867942768b38a33162d45bcc70ab70c5bd7b5acb930430a19ed08d9a7e6982dc59ced33c5998e0d11a64982cd7b2ced08d496f27eb58679da6086984993f30427e249da12a7f9d604696e126558c73043b44b8638ef0a727cb7982698b38344c127e4989fad66a85786a4c15acdd264910f511e4fc3486a53f1f410a348b70e5b5216637e31c4a992de8fa16a254f50bd0fa214b97a43162e4cf0332a597267b5e55cbf8ab98b2dc614ab8b74dc6fc325a91832dd3f13713f66c33dc359db313f19b13f6f46f5a55bc1a937abf96f30470d3f4dc5bc336ca9cb33c70d8562d6b0b90d12dc1bad78d796f33c59d852d67b86e8375af59c23d852bc0b7245d11d16a42ace8ace09526cc91372e53f3fcd9)
(k 9 15 0x21610f60c8996e3623641b29b93f39db30ad9b27f89f855b621b12cce52f63865bcd315e6793f2442647289131c4dc4dd852b633a362cda7e0a16f434d3f2b63225998e6c8dd1370cf62cb78d31663ed6f16f35474cb397217286b6217f0fb5bdbd5ec3bc77986b793f3ec45c7d9a6d4845cfb1dede8b90c5972738bf8e71a60d3674ef3d5c33041a6e18d498236470cc70b30f73756f1c33fccb5ac0b59ca6a8c90dd1d65b8758b5b7a1de6a9822e4354608758758ef1672e4c14dc3ad996ccc30e71993ac8585fccb0c59d65bb661bab5a260ad9126a84c9da0e7355b31bf3366956b1922d637e216b398e1ea324de9aa434c11671825c8758d2ab63041823645cb7a0c16f4d7b4a2bed5b162cecc88b868b36316b5ade5b9a6ab813f59cb70b75bceb0ed2961c235276849b6e2bc55d8b1576859b16f2dc60cc933c60c6a4d09670bb2dcd345c2cc2ccdd05bce544c16a3689b9222bce133c3749f9f63dd6b0728eb30c30e5fc61d6b2cc2cc75ace37e51b862b64fc3acc5b7e27e61c2d5a559d833fd1b10f015e5c9ce34c3b5170bf9ce7bb5e342779821ce316768ff0609ea2a47fb361ea1da3fd4b2e46c85c876982d2877860b161b22c43950f2dc59c43d836cc64860ca33fdaf02e4c152da133c60c2ded8ad61b21b25a9fe0b72d66c9ce1de2de59cff1cee1a7e19e19e648e70c5afe5ec2fedb873b16c196e0d96942543089f9b21c254992316a59fe75819e8d828ce10a33d4ff2a42ac39c7fb2a0b73fcf53643d4c10eb0d91d67f92237a244d537543))
(br 175
(br 171
(k 8 15 0xb7b0a5b422a798b6982b588a9922dad087d8c11ce3b47587485d9821a11da49867ad6738304bb3eda306098e18268468cbb3ac5dcfb0ed39cb5a661aa3425dccb44c6bcc29a11921a13056b3cca1074a2a1ca6e87496d3041d94357f1371723562da6091e13a4dcbb0bb30da33ac3a2654b69776ac5dd3339c479d66bccd8fb0e89d6346bba1a1ba3accdade0bb1827d8eb62c30a33ce5b16b583a45fd0d68c2ed8b39cd30dd19e0e9325150e73ac34c1fc9d364274365d11773d462c749af2e42e56d304f309b9e63ac29c614758dd18b305a32d669a265b8768f50ed5dc6ad951af064b3abb85b9d63e86183b46485cad66bcc11b2798578cb44c374c28bfb5e13a3b57739c39c2e4c119913a394b73aca10769ce1ceca83259570c6156b3a434c1a62e46c96e3a4eb1a333c3ac8998286b7e05c9963466a92630c0c33ac67b4644cb70933241d65dd9d34c43430cb93b50f)
(br 121
(k 8 13 0xd91921a6d78639da2ce5dc6bcb73042bcff1991e133259bb213a18e16e324e8a2a3ac610c926e0af4ccd509913a3247a864ba2639820c93d59902d4c73a425c749a634431c3d4d5304910ff614d793f0fad48a116e0bd3523a24e96e3527f9223862dc31c49ba233e70cff0991cf764c96540eb2ddaf0c91febb9ea6cb3a2da1a11a162dbf060b42509260b314e36416a5ecb32bdbf0c7284c90c7172284ed1fe1ba39c325770c71ce608bb86c9d61da60bb21fe31c2bc6cade9f8bdb42d48748999a60bd324488489d2758d784f9d66c84f8b935e1b27583a4eb31d3f03e8bd3643646593a5986c9ba192374748d91728a83645986c9425c86c92235e5dcf50b35b4c12ddab)
(k 9 18 0x1ab5dc31cdd0d79ce33a3fd8524c2e41771f4e7364b71773d43d4c91a119e06aa2e6985b4c13ec7f87a96e6c8c58fb1ea1b222a33c933064cc598d30f5304d539c6846e8c132c434638d5069b52768e10fb0cf384d908a9951b26a82f663982635a939c7a8868c29660e51aae196f1fe67996cead616e36434dc33061d63326590b0ed342738c584e9ce6645dd372dc5dc17abb96e7fb460bd7945dc759421d6266304b71920e734ced1a32667fb52bf88a8d904e9526148abc20c721aec9a11ed614784c75dcc28659d615e8ab2a18e0c770cc30d39ce999822a8266608c9214728d51c91923049d1b2349990d9069aee1e15ddf519e1b28ab2a664d08fa1b218e4543064e9c373cc38e196f34d957e431c2a58522a04e982d4811a608896a4ed054a6e266d496e2a8ff1991524547d7942cc39d1501667393a6382cc4493a698eb2a44542a4e72d4e10639372bc62da110b5ac768708d93fc9167432cc583accb5fc61430c999822d63fc910ddb0a19675b2a15e70b3a3526546a46b5951765b87dad630e34ad48c193a4fcca9fe6c86989b8d345434cb913730c674c2a66216275830a922a2664e8b897f34ce10c3076b86699336a4e771ce9)))
(br 181
(br 171
(k 7 11 0x6fcb78ad8b79ba5088d879ade0f3354b7942346868698f362ccf0d317e362b79bf3465b8b78df91b70c14e798698d32d4f31ce678b38b70749a66797e67d8b15b0d333c60a1ad28678b3b7e1c333c42c8db7e6a85f82165b9a628c2d4f333d8b0cf0cf56d0d0d32b632e79862cf31bf16e6999e1928aadecd856cbf0739866786e86c8de9952d4cf3cc33c274e93bd37)
(k 9 16 0x46c7b8c88c89a12eec591b34c37ac88bb99f62c8dbae0cfb4ac59ce1ba56c39cc115e34c8d96770c3fc2ce5bdbd0d534ccf18b167684b79822ceadb3615e0cf42c738ef3044ccf72369b8648d496a37a728cf8d4ade10d0cb15eb7b52e19820b31772249d16a7083cc95434c596f6a431c235bd304386df879b524e8b795b0ff18e678fa1fe709b213f62c6142d53f0fb3056f24468c31616eb79b23765fcc7070ca931c316b797f0c977cd96fc62d9f6f44fccfb2ac885dd8b0ebaee18e70cc15bc8d8354f32fe67d913d41fedf97f0cf5ec6f43043cd154cd6f1a915b1a937a9f86093f19e858f56fcdb8ca83ccd90d31e667b7a0d331d5b0638649e6d4a2ab78678ff0cf3cd6770cc6b361ce36e9f86a86cade4349f9322bc794c111b0d95bd1517b1fe635a10ff06cba62bc1b244cd36ed6f236bbb0e11507d95e639d20ef5ec70c579d26087b8af0bd95e1e67a9821e61827ba66352c68708f31ea639aa17f3866341eedfa666a8e917f37a4fcc70609421824ccc6b520c170dbf16e549ce15e15e7f873a7e30439d13061ade4fcfb0d19467b86085aa7e19e7b9e66ca6ece87f91b09ba2a4fcd51d20c3a2ab78ff32c24426e77b5217a394748ef31cc1054a3635421a729961361a4c106a9ca3bc9133c31c7487098d3864dc3fcb79ca1aa7499e19e1d263877a66635150e51aa3a53f2bc1ba13628ccf62c434ab0b7286b7851a6e1c31a516ec59a68b866ccf34a4dd130d4857986b793f3ec286d295b1a519634a519ba61c3a53727e7f9b21373bc18e7f8a19ee2de699ba37a2ec2c56f18e122216c596f34c304f70d31fe3dc9b9b267870ccf19d5bc7fab67a833c9fa1627e4e86c53f33667d8b0a1a7ec38658639d233e60b4a27e30e2b64cdbb13342c7a9a56a5c31a51a53747a9fe26630c2e49991318660819ed492644cd51f30bf4cdbf1f32dd3739dc7))
(k 8 14 0x15b42c9f9d219ea1850cd915216e608e90e942c7686f43a5af182b783a4af316a595b0e913f3cd0b3259d057ade1ce1d250cd96bc1d299ab618e85b562961b2bd96f077b5e1da6bd4b26e5bcc10e1a36ad8eb3d43a4674ab8659da33218634d573246fd1b19d31615734d1b1b33561a6769a13a5a5074a967f8ce9671b346cab95e1f63dca111b2f46c88d9ea1d255dab3241826cd570cf46ced05d86c8f51662bd9d354355ab057b3a749fed7860cd091b6758745d77)))))
(br 138
(k 9 16 0x324c7aee0eb0fb5bd57079b1e324d54ec3cc63cfb2b650d6b079aaeb38738f31ab1575dda11573254b01c9324c73ecc58b955c3245acb38b32e432429cd9166639e619e1135ace5059b1e316b59ce2ae16b365c930e7d8b586147cb92c786399218211a6cb32799aaaf81de5e97345c1c935517674738c38474cb19918273a2e748c68475873a53b0c69de38661d9d5ac23ad896b13b2ee1ce5bd1d3ecb69822da1853a45b4fb2bd6b7842da7d8304f30a91821525a9ce324bf18e3bc579f68eb562d604c9822551d3cd1b0fb1a55ace5064b82326c28274b511e778e72bc50cbb0c331dab0479521de5c8c7ada728b9a3618e354738f905caeee89828baae2660c73cc5b9330579e6b591755d670e70c35fc5dd9f15716d5fc5fd671571cecf9e62cec78cf0cb0f719e31e658ce8bd19669ace196332d996d5cc394c28d9ae61f6c59672daab8748659deada2ea583941f6ab9ce608384d305ecc6ad6d684cb0a2da729ce1a67c8ab98d3eccc9aa1ce0d53ec638cf0af13739cc31d6d18c38af2cc1828e861cc69ce709a62f655cc69995cce902cdab0f92bcd51ba31a698cf855cfb266d58c28f96c430aabbc26343ec294c118f4cd997c4274638999e13326ab3a1ab244698489822e4bd3cd5f5f4186748b7a2e1ee8d84dd8d1b95bd6b0ca9d2cc835434ce119f30e33ac69ceb583ec3ed8d2bc3ecd921e13a31c4dcd93ac14acc86653718d346c796e1c25edc50c1137634c399f5ace73a41b163d6f09d6642ccb587cb1e6a86c8b731c664b68bd86cb32ca99279abe19619967c4fc1b2c79a61d2ccb1a31ec3abeb38af91b08b9d2d98af9e61c235433ce90739c2af89986aabe79b1e1962be7494a1aa46c30457dc93a4c952d71)
(br 114
(br 178
(k 8 14 0xe13a23c27457d06c9c2868e88d931c56c2d67c9a61ce758c10c116e1d6b39865caae18e0b5a7e61df92f62655b067a966c86795b30463cb58cf55d1b0ed1fe1fe8b87585596f3e41fea5b2619e9fb522de46c2b4ff6f42cc768c30c145cb5972a183fc6386c99ea585b8fb0b31f67f87d8dfaf6c787f99d2f612260a2ea18a59da1fec38df8639da15a1bf33d8f6f41da56d171bf63d6d042d852b68b9721f2182b69f6abb323420ed3ac2e46786e5d15bc3fda96bc46c2cc33cff31eb78b7b32de8dcb2623618f6f4b69fe6ea8623dc31a62fe8999336636670870b1e32e46c382d98c13546382850b2ce50cb96f4172e3859cb96cda50ed193286364cf1d61f6162a199330465ce6b66e8aae61c19e2deb585b8b939c3442bccf1bd1ba5b9fea18d54fdb1)
(k 9 16 0xb9b1a59cc7a3650c9d836260b36076a9663cb9b32bbaae1b16d433d8b23634246c5986a9feadad6060a9661cb586845aca11f6e49870ff56d8d3545dc16b285b10d8a1663cfb3046c45c88598e76850b1aababe18d46c658e91870d4b725cd8d17364d6b03bd8d18d5bd6b4ec1d2c389d8cb45cb6b321e51132f611e5a9220ad3e4e145c18e8b8658e71865c98218618230a385b91ba5b5176c43742bcc98cf42c3ca999b3674795c7316f09b110d18644cc110b19f39c77972d2ad61130f92e46cc89ab63422b6448cf0fb3e4e145c3e4c99732ce1c13bd5b5ad8d0fb08689d0891f2dc86a8659ce509720a1224bd9221da34eadada8b99d665570e90cc996332c797359c5cd6d18533a30a4883e5d10c330434c9119ed2876ada3c270aae1d215e33c65ace2b6ab855dd15cd8d52c56cd082e5a5784675c905caf66081ced4982d882259930a33c2e55b1f22d66080b9664cb4ccb5b922ee3e45ada1634d50ed0ad6744cc33ae59852b5e119621a1af23cc30fb5ccc118b0b69826a8589721af2e4c71bad88b9822eb98fb3047694205dccb4cca517b2459d0fb5b59903ec869af5cddf635570cb2f666432d871876c4c68305c334a31a4ece192221652875972182674664d88c168dd130c61cb598f2cc2ec68ca55cc32cce89134ce957d7d))
(k 9 18 0x66cc7a7607fb264fc3ccab91b1931923fc855dd6d1b90d7b721e6d793f6cc76d776d46e56d1937144cc8bb3a0930cf3fd171af3cc99ba6b8acea583ecc931e18e3fc324c13cc3ecd530e1f239c34c1febba661267d8a506d30ce90275773a4cb0b79952f63edaf0cab5e7c8ce8a51af6acb98b9b8a1f6648d59febb85b4529f69f9e6b8abe02dc1ea419fe8d89d45c0fa8b89995f654e95c49dab60b31ce618a19a216629cf31f661c59c55855b7e0ab39c79a861960cf2e4f355c37446c64ded52caf8608e733aaba2e2862867c8296d8b5e57cf330c35455cafada7d98763c5bc879572be05511a1ce3cd8f26eab8de88d1b15cc5cc850d310a1667387a91ad78dd50cd10f91aa56c2ccab95b6f4c31430d355d1730e5b83ed3f0cf64c6c4af8fb3cc6f452c2dcdd0b74fcd10b89968b8fb0d7b1e61a86186ad9fe37a654c3992b2864d171fe16a74845d1d3545dc52874cc9aee7f99627e798658830cb0ff46c46d951863451d1931af2dcb5a2e32a5ac2e459a2e74ab632a1a62cd3f0cf2b64fd9f1960b730c68d950af22eb98d32d614a13a5ac7fb2a5a8b39f67483ac7c9956646bcaf07ab5e69875b5637e2ceca8caad618e654fb4fc1f6ce9735dcf357c38259d4b2ae1e6284b3abe1a2a18af9f6079ace45d4b2ae2ceaf83fd5b5ac29cb58b52842dc344ff2d6a19ea2d61fea5b761ab3ccad94315f5ac2954b2cc18727e6aabec7adac687d9b105cb1e3ec930c7b268d8c90b3a367f8d78738559e65b8689af3fc60c798d89fe3ed6f1a910d654c914b0d79a26f5bf0f93ec3ed93362c7a862f62de6498f0af3fd5f1171873fd5b069b1663cbd95b326b586e867b3a3041ab316798e76bc304f91ba6899311756c05c9b13cc7d90d305af0dea6e6e8de9f264d8f11b18e1f6869920b705fcd7b7e738f324cd1362d98699670679a2de86090d3e4c995b5ad57694d9))))
(br 138
(k 9 16 0x63d3352c3546bda91a915e3161663e9aa6c9990d505eb2a2047d23a509990a129431ccc96e6c8528bd33234c4e8579aa7c86a8f12ba664c957c634a59a906c8cb4cd99192b3b3a069ace2ce31cbe96f32d172c622ea3870cc58c6abe14acc8af8fb32ab3b3a79832a7455f2fa1d157d4b1cf3323058f05aabaa38afaceceb621aa182364aeabe14722eadb26d39d20166639ceae8ae9d6a38a38b786598eada2e2ba61831cb51d61c231cb305753739c324f118e6187095d33269abe22e5743a4cc8d90d91eec595b51cb6818b574e751c0e73658b5b54b11759c3848990f05a9b22da3a55d1171a2cc859b0e73abe6a816f1af664af0d5b5ec5991575471c90a765431c3559d4cc1663a4c16c4354748ca9b2ae8cc85baba69abe15f15f196cca66b39e6bf8708324e10c7a2e7b8cf1e6a5804995eb3a968b9d216731e8b8f33641c28b98356c33d630eb075aba649991873a457862c2ee57b5e35ecc9c30ca8e1325915759d06a56d52cc58af33a6c8adb7263d4746c19639d5b19f19d27e5ece4873b0eaf8778af8af35439caf98e33c1122d55f0af96a709a61de65b1a74839c634d30579aa798d8982af9f21872f6e499218b3a41e27486ab92c799d1f6b18b78e90c31827d87496e31c678638c7ade14e2cc2bd8f27ec6831d3f5ecf32b61f6b18c598f2f618e2be7485b8a13558d18f61c35428474b92304ceac6739b20c5a7e6c4c996f71cdc834d6f33e5ed9d51c0a1354fb0bd1f6304e70e485d9aa316638c5a6e738cd9876a4e90639d26582beca9d23647d8798e70e935469c9b9b25086c4d91d2c5ae60e70e766da91a9354274ca81a6ca9ce30ca91b13541aa9bb5274818e4dce73a46a8c93843ccd48738579aa3e8e13659d5756b)
(br 120
(k 9 15 0x999ce0af6fc7f9a21fe6587f98627e7782cccb9ce1864fcef5ac0e718f5acb50a32d66886c986de8d18ff16a37ab5b1a3b40af2d5af0284c30a3345af63c30d730c32d66357d6c4cf58d430364e7186ce8851aa0a968ca31ce678eb50c06c8b92d4cf3fd1b1991b208f6645dcd94ccf328e0cf3fc6186783adb13fd430eb19ec98758ff2361b2664d55fc3444cc768429a25c8a39b2324f35b40549feb19862d4e952c2cc2e6a396a1fe1ea1566c8c99d29f86487f9b21aa2ccf51823a56f0cf0cb0b99d2cf865ade2b5bd1bd07384e9fede9d26a86a8699d23bdcf0b90ab1aa6c9eec6ad60b551c618c685999516763432da32d47686c9867f82fd8d0b33dc26ec699eb5865b328d81ce74b2a2de61868b321fe998ed031d6f6745cce95ad7f56c6542cd7b31e27ec284748911d3444cc768d96a5990d49950a14cdb13a4648cc85e9d2c68d59a91b234c1a660899966748d59af342bd85c90b1fe30c4cc6549996d6840ff4cd9556cd50c905530ceb1821b23a46a59d059b2a5b5a117b6bc1ab32d335dcf366466474b0ebf860873a7e10a1ce18eceb52748615a92d4614b9074a7e30a5ecf336461434d5b63430a6097305ab0ae08598b963431a6a85a982c582b6c69ce30ac79733a5c95ad5f)
(br 174
(br 181
(k 9 13 0x1bd0cb9aad880a133cd905099ec58b93546b4d0991305c91377641a66091b0679829b8cd9b234256cd56a43dc6981bf34d8b3a53f0c71aa32ccf07258b2e40c762cb94dc2e49bb526086a834c6a8a198b2e5c9304355a93d466c9f834ce70c73ec62cdeb22df9636449f94267857b526a86a53f3a464439d3f19127ed498233633674ab66cb8e0c12cc1dead8c9086b3e5987499e3169f91619e0b327e638cf3a46843a43cc67972e4982508166738e91ee15e79a7e362608cf3641722da2665c982e48d689fb7a27ed88b31b137a6095b36456cde863a7e364654cf0e71e6609d25bae60d22a47a826e57ca933c18e548f34fda91a91de3527a831cf507684e9ce4cd8b0cf5eda92a4c10b7b3619b62cc8b7e0e71f45b8c58ff3d41f42bcf53cd3f1a73362fe9fb521aa304d4ab66c85b8b50639c22d4b319e1632cc8d88d96333c39cb791b2b66995216307d2bc59b7a6c8342c58d0af6d49820e716e578b9b16060b16e18e9b62365a93066353f3a59d)
(br 141
(k 8 13 0x518f31c23acc90f510a3542bc5cdc93625c8ec8d5172336d8b525a8ca87fb520638b52f49d07096a57b9227ed88578bb0af2d415e9fb62ce9733a4cc8c5831cf335459b166397f13e23ceb0f33543544f9a67a8698f31d60f5354af0eb32c3ad652e43d432c7a9d61c30cf3acd8aca5c8c92dacc85a86399d2f4674cb2e6749820c33a433c698759925e8598cf1773a4162c89d6658bb8e95cc362304eb09f34c344698eb674f51950ed34c362d489b8255d93243d5996746647a8b9304eb0eb0ea2d4e1594a9)
(br 161
(k 8 15 0xe91721963443fcf72a46984347395e2fecc836469b6215e74b1615e7785cc739653525c96d18b1aa664f56846a45c8c91d23656f3043fc609990ff0e92e4342bd98219b6a4b505b8f35ccd969ca396f0549920b33841f46a9667083247d3ccaf2c60f3594ce857917354689ea6c834cf30d91e64285785798d364d52e410e3527a97216e51cd90f5324c10e70c3364e918b2e63d5996bccf06a817279b227f8c899b2dcd93520b70d52bc5c9b2cc85c9a93053f059451d6f2a4c385493ad483d4a96640f3644c3a8e30c60cb79922665ccc389d2dc33c738b71fec59b22ca0ff364678cc992429721b2748c384eb16352868a389f19e2dcb9304eb)
(k 9 14 0x4fc7a96a3544285a9d21ea60831cc11aa17731c6993a16a15f2746a98264b5206398274b3214b336c586a9475ec2d4a3abe3b2324d4828e5992a12a64b7a13a1366a98216a2be4fc950956646085a8b327423caf3d416f27edebd21a64fcdeb52352cc8fa2f83553f0d516ad489d09d2bc3059906789ba7ef4867840aee4fda909328ecc831d3f15e648fa50827cb513a16f7a4d48c89af2e6cc8fa09f93e5dcf53323325ecc5b52af96e6c8598a31ee4cc778b296a182bb8c585a9663d5c908b96e57c1ee698b3226a3862cb913a27e9b85995b0b34fce12da738ce95b1776bcff36439c5c8449ea2da3d4d966416d3dc9f9b20c742cc119d3bcc90af6f439dc91b214243c6cb32bb8eb1870599b218e8b8c36f4691990cc9331a6deab64fc4dc649d63e96631d9f33269899b561ce4cd5b10b4fc32c2d4548bd57ceb10d19234c57c8b8d19ce1ce2f4c331cc10a307596e998759662b66985b9866cb5216634c75873857ceb18b5dc9fb56d48352599ce26e6c9736f432c698c16b45cc6586091a196548d9664b90af1ce266ad885862d7739cd327e0a932ceb384e90ec8af9b2ce8d58cd8afb56d4b1633a62d990a39b2332638609a6748764d93526643a42cc6a9992bc6ac7a96562c31c324f5063b325cabe60b5e1a92d42e4c1032a57a8e3c6d385796e665af0a39ea6a470c60ccdade57b3a6c86c86c8c76f45c8b79992bce94fc32432457cb306f1a63258b3041825b58b26613a34cc5abe6c85a8cc8c11a6af9733a4eb3cd7f))))
(k 9 16 0x45cf51331927cabe51c16e39c7fab604e8b31feada2e3ed932c651c14a38a14acaab616e3fd774cc26e75986af9d209f8c119d4cd6718f2dac9a961fe51cd79bf03e91d3459d32a33a7daca14e1af304bb9a21d65dd3305535e14a27e5dc553ec3eda31bf14a74430452b4e2ee7584e84e94a7ca6618218e429a2ceabe7983fc2947f9068b861d6551c5dc7f8b38b39e6688658a508356c2cce919e052b1e14abb99613e294b33dd170a51932cad486aada7d8755772b661a9658d1b02acc1344344ff1863263e45dc63d1d6742e4182579ea475b52c6655671b1182214b1ada2960b963cf30798ff5cc61b2a33a1e63dc8d073ac66087992a1823699507386798b3ccb91fe429a20da2ee324af3ec1af52cc997763c428ff45d65067ae66bd4750c64c474d531e7b8c7177294c99fe658d31f630d1b061869b2633d173a438aa188db26b6827c678c7362689e60ff46c3440ff354b539d4314330d630ff0ce9952d433c20cb736611e59c274e93fd170e930d1b56c2dc6787a9b90c367439cd50cdade69cb70b79ee19e599961a674ab63e43fd675ac1a67598517727e3e4638a534434c529ab0a5664c31ab0c74fc7c9993ec0b5284b3a7e34c2c6678698f30fb2cd3f35419e7093f13f3ccb70d356c0a73ec8b8579e66a87996e2de0cf1867096d1ea6a845cd50f35bc8696e699f22b633c7999616a30ce95ad5f634d9)))))))))))
(vacT 158)))))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c hl hr h0 e129 e130 e131 e156 e154 e152 e162 e158 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e156, e154, e152, e162, e158]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
