import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(vacF 144)
(brp 156
(vacF 156)
(brp 138
(vacF 138)
(brp 135
(up (br 152
(br 162
(br 181
(br 182
(k 8 15 0x1521866689985c8db19633263b2633a19d58ccb2ae5cc71461d9d199342724ad19ea49521a629c65834ca733c29254a6611219654986669c20c764c2d4f90468893845c99a2ecd50ab9722143846594a0a934c5d8c71965a8b29823266a832d332c60af2245494930c6d99a778384604cb19e5a8ad0a7136196b19334cc8d32c568a68cb11a5384698618634c658ad2c6679c25485a85ab022c6724c385d1992b4c09522f27246590a5c8724bc90a6a86a8cb15a0ba0ba2d4429aa534b92ec26437232cbb2e4549827386a8d89a1524cc8cdaf229ac08d89c930266464d792b4608c79570cb0ad34d812e415734ca48ab99633cad3023422f256b3a3925e54d182548b2816e6994e15615a53acaa482dcd3156578559962922ee2accb4cccd394196392126b19ce30c116dc96333cb90234ab152658cf5e41566585a99e37233ccd524f1)
(br 161
(k 8 13 0x1822ec2ea1e2578fa182354a68c69d2458a68cf9762fa152a698f3c4ab0439d23d43d4ab5bccf0af0bb33ccd0a90cc97d2d215ec39de3e4cd0609762bc5e4f135463cb196f05cd4d0872b4a922c2a42a4f514d5cc5a4bea924e8a6845b6e578548c695e669c231a31eb19871823c4304bb39cc31490b953465c39ce72ed491eacb854b42be8b386559d2e654af22ce0ee7a87a8bb5cd8d76c176cb98b17967c5cd8d72467432e55a922925b85bae630e2bcb99866686698d5942ca7a85b9656e41cab2b3a0cf99ecb867afaa48b28ba987524c35bcd3)
(br 154
(k 7 9 0xba8ceb2e33a1b6cb85bce12757d0e10c09cab795a1c2193384ad3945489d394b11b92b464c30c6995a70b3a2e6b3af23725cc2f2468bc8bc9ea152728549c256ace1a62ae6d8e52758d0e135272af22f2e4b1a5485e4e560419e54b2e17339cbb1b93c54d)
(br 119
(k 8 13 0xcd5d4c32fe2fa76cbb99f31a698d7b2668c5fcb73265799f2ee68c2debb8a4b3e698524cd152304a6986ce8c08d30f516930d65266c58a48c58bb98b2ec58c62d575e5d3149302302bc8c98bc9761a666acadf8a4858d7f32c31a6057f1871c2a4866996618e74cdb30ab9722ca7486697f5a416e2344e8d319a326559cabc8bf98d2d21636757930255ca90b117d2a42ec9d1331a615e58ccc97530ccd525dd0668b286a9ea274ab64c6344e8558b116a5d96f1570e7534a919a698498548cd34cdb05a976998c98669b6b185d85db1a1764e8304bb5f4274c697d2a430e70861d571765ca9a1aa7884486654930e7a96316363cab82bc8959430eeb97f2841ea449655a4cd30d97)
(br 203
(k 8 14 0xa48c69ce15736c3e5790f9535bd39ca4874aca2d2304679ea0a73d46787a9ce5a9760e9524394ab0b51492b4f52ae2926d8b487a9f21eaa4986b783d4c30f52ac0f926cf514e678579ca6682ed7530e3942de7a99d31eb1834cf533464c5d85a8e934c738669ca19a6da921aa1f25a8b78c7976748c106d9f266829ccd2de72aca5b8a4889874ae658ccf09339466824d7305baee3a5492ae1565a41565a91a7a9a62e25a4468b51633c4c305f4c687d29a238618b90c329c4d8ba15a292be9712d4d314d17128229ab9b1a29abe8698c32c65699e738508a69ce55c13274a9218261839d6958cdb2a42925485249d64c2e49989993a116a684e88b5bc534392a0b1a5bc5a8c758cc30548a69166199e0a130c20c6194931ccd08d1725a45f45259d0ad594abade29a33aee8535dd6341b464c9d5f430cad2821ce24c53855d4d33c8b2a429c2665595e30c5b99a698548c71a62de618cd36ce1)
(k 9 15 0x5d4ab0ab6341f565334548a4856acab78558ad29ac08398a924c2ee66856aca534b718b2e6604a496536c33a5f5e70ad0ad635bb072b1a172c0a9a738524beade15a2758d0ad594634548b2b02a69d217d2d42d48d0d52742441ac8119e30c2044896e668594bea925a4ad0bb17d5bcc093215a132c69710c69562ee5b99a5a4a91691692a4c13d42a42e4bb05d8c6b26468548bb1723557d17917331a5d95a7382ae499332a4634bb18d60464cc0aca748cd01f4cb2ac5386596e33c6340cb3359d5e4a914972419e66832ccd29d8114904995ac0861d4d29c1965399a398498b2b7ec99ca1266fc2d4a697d0d5274254ad179304c697617d2d45a4a495ac08ce856afa11ac69521f214e5b8c30ab94e204cf0b72a4cd3d5b302ce55a66635930e91492b46659d17d5a4a6833abf8e4ae6a6867aaec695229219d5358d18d18f61d651526642b4b2854b3ab499a16562c2b4b29710549a6bea92b78bf98d18d72431a29258c5dd99675db069ae633d575e4332a48638b717e186bfb3a998ce9bf15714e24d7905249d31c5e4cb4cd930851b630c32c67873a6615722cc398654b6e03b9a6538cb05bb3a0ab32c2b4ce9a6a4a6636c1565399e19633c32d3330ccd6cce1))))))
(br 178
(k 9 18 0x89ade1d2c08beb2e1a15bd8b089ade6cd731412f2b3849aae1790b75a4e10e12d46084082dea49792dceb3340bb5ccb18e15a4d50505692dc2dcb53942dc708c10d29632de6ccbe98e5a9d297830da11436ac69d631a55cc35434c3ae498ab2dda764c30c5ccb766c3e43265aaf230458d875f41d21f2c39732ae59c732d4569a62647c96d2d40f959cb534c508ad1c2658cf09116a6a8698f93025a45b5790cb25ce50c32f2608748a48f91d2204b51822e62f24c8e9354bb6cce70b532633434c5a87746c56d2d472af20c996ab196e1ca2dd416cc2645b57968458c58c3c891684c30d599a264b189514917530c2d56368c524b68609322d58705a9f2bcafabb8598728ef32c39c659761631f25a8b48f93547485bccb394b71932de1965e4b49aa70839470996354bf1793040e11dea48f92d4cd0505632dc29c28cb519a7097916334a16ab7a8667825c5d9ce2de30e32eb18af3345d8c13bc19a7785a9f26a87c85b9792d2669c261b1e05bd493344c8f90d33541e4e130c0d35bcb69ca38424456824c915b4d5504db)
(br 151
(k 8 12 0x654c385b8bea86bc8c30c782a573654d695a67430ccd38569179066ae6a694933c65973179354728eb1932f273a962e661ada16e3542d4cf0cd07b96e6a8a097933da50991e23ac73873952618334eb1b905c8a932d413945c4c78d530e2e2bc9ce30d6d03d4a331ea08bc93214133cd596f32c5e4b896a16e63cc33856309517d2a49a89a85d8cf50c30ce16542ec65b565b45b49316d2fa6a96a1d6668c70cb384384384cb1ea1c26a8e730d8719735a152a68684cb0bb39d6d50439c3543c4cf0cf176304619cea1839c679ea1d660a6a1960bb39d8f302b68b7857a86342b19930ad16f30d7319a63ce15e567)
(br 154
(k 8 14 0x187067b2e66c19664d795dc1932de65a82304db52d6d0738ad50430d870e10dcada63d41181654186c7b0e7c8728be96ad487081a6559c215672aee0b99c2bb85bce163cc30a914215258916658be85cada5a85a976162176568658b918d2b4be96a6985a85a8d3b72b697d3041e46084686795a15a5a952619ce04e95a13ab99c23942ea619826daf2b3863d6d2e21772b5950cb87915e2d44e8c09963c4152568f11ea3e4cf63c34c534384d32a47c8b79de3c57730c2ee548b98b89751a52d4d318215a1221727cada372a6986c382b58d654e70e10e12745dcc136d57)
(k 9 18 0xbcb36bf85b432ebf9b6cdad219eb7839c6a8cf5b464cdb33abb8152708d50cf39463c64d772bc38463c729561ca6d8d399b33ccb0b51692f2548394a92cc1fc2e82edb334cb939d6d1750e71c236c5e58f0d3af254b7a1c237a684e50709521776c4e506d98f6adad5a4394d3b72b695ab381992dc54b66ce8db02a56d5e45b58d2e2069af22a4ad09315a3541676ac9332c2e4c3171186cbada3422a4cf69c0a9664ad5dce71ad06ab2ece98d06db2eba87085a4a91727383e4c335415a728a936c2e43e4d50e52b4cf5b58f58c5e42daa08d31412a465ca197322634c3c4c35e5670f955c32e1265b9331a130d6317f1ab644c6ace18665d73055cb397f2a4c366c2a499afa2da286b8973030ca959d9b61c372c3869ce50b9869b364986ada75f4a959cabaf27385e45e4618a91c215269ace5cc3e55766c2fe19a5e4634bc952b3986d39b60cf0b89813e438414e32e499c236c6accf2a5790f95d4c355c35461832eb896d505a51413c4668c88cb8cf635c93426a40cf65dc95c4b6a82548bab621960f9384c30f933430cb74cc32c618cd61d630b6a661726a8cf1b607c99e0e7644b8972b18f130cbcae61c21a51e2b6a8219e32e5e4708cb5045b43957936ca91a561c334a1819c67952694e11e261acec7870836d6734c2a56d1b9054ac6d182eacbac62c659cd58b1b2e5b5b13e433434cf91ab2ae54af2618b68bab2e644b898d02a57165cce8cb87259763d8d054b2ec8ac6034cdb36eb38c36ccd1af2a0858c992da5e458cc361c1865f4e10e70ab32c384c35b4384be9a61a632c2e27c9793847385497939434ce92dd335dd4d)))))
(br 120
(br 103
(br 160
(k 8 15 0xa1ace0bd2cea1aea1ca13633e599833865989b176b68164564692f4c30c517217265a9aba99957c6f42d467ccb0bd0cb286a4ada2923154d5d4ccad62926f4c28c79591a35256d0c7abe9eade2d217ab7b1a05295966cb309333e62d5f16d28c5e4b68c5aea2eab38b6ade635432ee16617a258598b6ab2534bc9692bc2ec658d095919d4d4b35dd8352c2ea12f5d5432be25e12226c528d2c48c79525e854a7a29229254a9a3420e4b125d58f1a452465ad6b6827ac7ad24a82bc518d22446a8a51492d416d63cb50bf2f4a967563)
(k 9 16 0xbe8246b6afa60c17f48d6d6254b0bb14617691851aeeab821cbb12622d5f06493d57cac84d8a30ba97a17628d6d2d42ead9b1a1469eaaeca826a2dac493e332624a955c57d6915f58c62431254aae5a45bc2f57508b5a42a56357d430bd5645b45e85aac612f26a564bd1a32957517533549018558ccb22cb90c681f5a531ac494958ca9534c30bbac65b4674312b18b55b46697d57c2faafade18958c2f4b688d07d2fa234b548c2a5832ee19d23467460936ac85d45d49b312918cb5b4be9162fa2d422d752cd5f08d16f060936cba464bc6746585d49b48d5f29d4b05b58948c26c61abe5dd571891895d4be822d6918258c29c2ec9308b26c304c35b45b44d99d35abaabe6341922fab497a5245d59d31a97829c2f4c35d414272b1aaca860852e4668c9102116c284687d2a42ce57c8b394354628a199a30a5c8c95d463c919b355c2bc172c29495d4c3535790658c358c65c30d7b63432e32c55b3639c6a86398a5dc614c35d4197332b694d17363461aae0bd56455cc95d5350cc9962f62a569017acd8cba5e91936ba829422cc497a4d8a958c19f312baa4655848cb98b55d4136ba9165d81c450aea2ea4882dab197a5d4cd08d2d4549862c65d4beadea48be99d0c32fab78bd8738e52ac1a4c309a8cb9363e8b52ec0c35658f1ea17ace8cf8cfb2e5bd4922d750b914d2845782f4a49164d84d98d2a56350d6b))
(br 115
(k 9 17 0x2ea2da548af1360bd2ea618d3adaa0863d411b35d463d6d2fa59856869c5ab12172cc8baaf2b6824d6d2d6b4868d751365a57d57c5b42b4126b4ada17258cb4b1aa08b6afa4cc30aa095f1895b4685755e54b05e986189634bc96aab858c63d332d6748398c691a2d69a9723026342aec4b0e29c635412d618758d332a4152de97517561579534c5177061d6d1772a5495ac5b4b9977564b380f25688916a2da27cb957c30c5c97a1795b567026cb939456a9a0ad1792d56b11f2f5495d42be61d3d05489e972af8ba95f2f422626ca917230cb59592b5410bd1775b4204c38e557d495a430e18618d624a924c31e7796d18f152c4a66a6854afa13323e26c8b2b426c5497a2d5495ac60d3b026d871ab68d5f0a94cd3d018f634c32d654a6633a0c51bc4092e26422459c975b58305256d2d4634c513d2da5c8b68c51a357cad24c0730ce549264da820c29727784998223e4dab2b18a685b48111322c126b6932af84cab20b193627c22c2fab18b6af25a97524d5f68c5d45b45fd4d2b260d792e6538c29752fe17519935613672b46af9261262dad5ace34e5b59307f5dc1b32e56d0e52eaaf95960c31ad99ab0b360d6350429ab68bbab299a961322d4d585344689715a304c3179179204c496b2d42a49924c2e64c8ba96a5d8b995f2f22bed089ab2a14b5b49ab1226a44d8f0568c15e5591752dab58548e5534a755ccb06094e09f94b3bc2d25e97550d592ac57cb513f1bd52cb49630a712632a9e8b497923452d7d57c30e46a9a1321635653316a2d25b4225755045358750cb30a088b2bc504349662965598a1752d2458970b515f22c8d1de314cb0930552045a8be97a36652c5eaea2542d29e84f8cb16b6f45aada2b2a691a30a5d457d7d069534c52ecd5)
(br 106
(k 8 14 0xda08b2845917d2ea5e82552310e4bcf70a113a4797a1424f8cb0c313e498a698e2269e8c32fa192a68e229a6394e0b4986388c72cc5dabe1862cc578ab065861ccb29c598348c117a17aba986af8ab1c56d14d30a5b414e368ab96916450ca094d1990af58d592cc1b42c8a122c2b29e8deada5e98609d30a5655f1592f2a684c97914b66416569059132ac8695b4cb234282b78bbad232648ca1ad62820993d52352c1974ed5709f0f529c264bd142af84cc9d16d5d465c50b325ac27acb957615590af2ae5d450a9a6183069f94d5ac29a508284578af96a2bec3ac615e2755723c664614ccac655cb4ad62c650cab94d5d4c324c0c958d4d12352c63d572b206324d5f0a1132274558af5accb3bc0c350d7d2823123a41d258da56154d2f215616b186b48d21d2a680cb27481296538c33257512327612e2bcc95b4c5)
(k 9 16 0x13b2ec5accb1462be2beb4865d6318d50d590c92d2564baaae2f23254d16b1595d41e45f4391752c65bc99ab215e64b3a2be5b4be8b5aea192a6b0ea49860c4996b1865828260d632d22daa48a0ab26597a9d8c38b508996325c3f8a706f33256aea304a744c0de26a3e966c197327c27c2e4bd5d45d54b0a958d410c097a5d427cc129c5a92615727c4993265abe2fa5241a12daa08c185b54124c60d3b63d630548de2d2604ba92e2ea4f83c94eaf8172c1849952b18baabea68498c0a7616d4ecb7b1e0c524c18a49b02a6830249b1e2ea5396f17357d3555ccb04696f32c0c64e8971162ea6697a28660ab26183d93b13b2d457c4f49d97515f5242ed4b15f4d4b527c2ea5a8baac65a42925aaf29784f94318a13a2ae58c6d04ea9ac285aa9277868d4d2be2dea489e94d55c13a9d95f5a4a91ab27a2be524a6aea2f61953bd7527461c564c113a5d56f4d4c3324eb12f0b557c1562ec2acaf5ac5dc57c9f2d4ef2660bd2ac4989185685597a156a6ad62c6979360fa5345e8932a416b1752d52326c59abe2b217548d5f27cc70ab95f2d4b59822be5f4b5849a82534c53a41895242d55f0af916ac89da8207f2e445844c7f26d6b0a08fe9784d8a49694bca732c2d49797e29452414d26d6b29426c26c0f64d97a1492954124d5f1354bcc70a4a661de6045dc7784dad6a48b5a6a638bb97b2922925056f16f29231e312a4a66b5846ace0bda66b5a9a1792d45653304d8f2a092f52ccb2ace5))))
(br 180
(br 183
(k 8 13 0x1ea16e6586a8c916eaf863cef0609b13d42f43d58927465abe6186c55f55c17a2ae2f4a72d62da3d4c30ef1863ac708334c313a7aafaaf86187a8bd0ef1aab58618ef2acc11ca6556550c5b47bcaf9bf5f497977266a58af98f0cd5c433ab5839469ad631e34cc333565069ad65dc9785598625ea199d1a6619330e130e34c77ad60ab3846d95a668e903846ecad57cc30c318e36c384d31bf3bc384e95ac30d2f2757d0e50c30d31cae2abe07099a61aeeb6a921720731c2b68cb2ca5686f5972f41b61b65e8678cb39436ca48cb3843958f5b4a90d295a354594bd0e532c7a82f4e563d3d0c78cbaca72b1a30a63c4bc9eb4a65431eac8cba22c693a30a0873958d5ad41)
(br 197
(k 9 15 0x6353f0bb50c1a63ad5f077ad63ad430e719eab94e32e57d652ae564bb07597617673a7a25cc306aa86bc825c2cc4b8ab39cc98354e71ea5dab29982ec598ab39c5f45f52f2ee57d7952c1869e86198e2d660c2e55f0c72c670a8205055f39d6d31a2be1ce61da30bd2c4c6afa2ad430e10888db31c634c519e385410af92f5f4a094e15699a962be276c79772d6ab9521435d42f5651872d64fc34c63ab255c2f497a965385d8708eb15f3bc164d550cac9862d652d333342b44ccb599a39c5e8ac94116e1415b55f2466983e9b62b252c60caf92f2d6a082f54136cc707388d0b90e6334b7057a826796633a28257d6d1932469e85396b334d314136cd503356b56431ec19772d6998d293d08563436c678bd52d411432d6b2956728bb96b18f19d5ad590d31bd36c72a82266564a086fccbabe2d665d591414cd9d6142d623eaf957675950c18cba2218ed986daeea08abad630666c505771861861ea6985b9d238434c559ca32e6dad6ac8708e51b63a59563457c2bed599731aea9c10bd23e4454b2665ac32aa1ab21ab57d3b5f416e63d3305b98e2be69a820c13d42bcc90bb354c30224bd504db4f49d)
(br 218
(k 9 17 0x65ce50cd3845ac5d4b11ad275491822a45dc3954152c1b32b25ac6db123a4304a58a92358d0c495930474a7a1ad2824eaea31208d6e4c11cab68ac96b334b9036ad650cac899a9615f4f4ac81d2dead650c34aa1abe4f4a90a952c8f13d1825645e54b2e4346cb8998778dbaea1522c4e15ad492c60ab674a1a7605e91e538c3292af95917952ccd03d4c130c33457cd3069abe334ef1d22be70a8615f2ee6983ad113345acdb054a22222668b5b2670832677ad6ba8705933a5491335644cd4b2757d16d0b58f5186ba97a1331861ea7a1b630cd28a08698a097632699a7abb850dad33a0bb57d3d03253d625572fad18b12742fa4e86097a176b68da0d35042ec2ecc157c29cb5aae17512a2f59d2daac9222ee1b6a097952c0e74cca0a7a5b4850c3a861ea19677ad62b250cc31594cca599a30a5942f24b8bca9633410a5eacade8564e7276428acb7255ca58498a72f4669722be4cc895b419aaf94b6b414e156999120fa74b3a133282db85b8a7266c994b4f4e535434c5b899a7e30c3356b0932d64f41ea54986af8172385772746356b0b92f439416e4e96d17ac185e9520e94f43a454b3abb854ad6b187087aa7a2a42a56d0b92f55f5040e91f4a91771ca1367497a05dad6d68549771c2a095f15f65436c674e11d2be93a2661c2152538658bb266778db5ac2f42e2ba9ea13a7098666a921ca13d09d2f4e909b395411233bc3953352cc7)
(k 9 16 0xa59ca63418a548ad5b42b454a7a0f54f436d4b30430c162a49595accd0b587094b634ca9412b42b56d27a05498622c8d27a27a4a8624932d60a9624e71b6564ad304312b686594329637a6354114b36cad02b4cb189175411594cd3d3945e43bd6b334b90bb2661ea66825d410cd5ace50971621865accd1c5282654a952431aa086142b58d1894f541394608cd032d595dd3352cab04493311a334c108915a1972f266b3aba866866986182bcada0f53344cd6d14b4f4910b692e1795b54b14b6b42eea5b3a326282a5a7a2d6669ca6a8b58db31e3d54114157c619332d619a3a5496b4282ac9dd141625851892ee1436b44fd855ac26665d6b5641ea6a857ce10a95ac1622c9aac2a82ce82bed694e1aa2c4c30c49ca19d224d5504504282615931412ecd50d530d594f42c46955f1576f454b2a16b55c1d2b58cd56450d952822821b6bb92f1775e54b6349d02ecf530c3846a83d4bb34d430a199216b17731d93186708ef1931772ecd30c336c382c99d2a48b39970d51de3853356438432e6356b15f30cd319e2d630e69461abe738658618afaf2698f50d339d6b0e74ccbd06acc357c9987aad66489184eaee32e4cce716213a61bb6382c9ad611e2d64eabe70864c45b2e2ee699d2a48af8c9070abe618b584e986a4a761a60bd57c57cf530c99a7a548758319763460da1764e952618325a369411e548479761a630c7593a2ac30cd5326a1839cbb2ee64d59304304cb92f19e1deaf8e70919c23041de3849d3542e4e729c182bba6602f4e738a304ceabe5dc2f464a5ebc952a585e9970ef61c14e708ef5ac3ac708a917a2ca779864cc055b2eba9ea3842be7589196b2f2778b289f1627094e0d3594384df8eb1dec38a185e8db1deb5b2e1430ef5addb17abc850d110b108f3842243c9dece8c76ac17b65cd59deba98609d09d5ac2b4ab38430e5b9de99a9256409f17a4bd7929d4b3357d))))
(br 114
(br 183
(k 9 16 0xcf16d34d5f03ad9765565062d6534d6b06799d57c9198f5e4312bb96b1b6ab8182c4a4611319e658db57cbb819e9aaf20bca46658bd5b4b5266a58658a705e8ab0b333c8b15f29d4b564152de999089ad6c085ecdead6362af98f15f4bc6f5896144bda50c48cd9896f466ad64bd7505e96a15639a70458d895d56b5940b557cc3a6a1335d55917732d132f217a43a6a5584d4439566d8c7034d896644d4cdaea4ead61e357c34d6b15636cc78b5b120b357d2f6142ac11e5b96a31e21d6b5959d063abe30e978c385aaee5585597933c6dadaa48354cb18f0a515665a662aec085baca25e594a715f2cac3a7a18f6442d67c97918f34ec4aea1892f2afb2a2925d5851633122c6cb8525635acac8b59b107caea61463d592d6488a92f4091694ad28618f58d970ad10eb5acade8568a495223e32c529f23921c969c31d93245590cb2e42b42b2569221f26a8e48f9149196ac94a07932cb91492b23e45c97aba87c87c96a1562dc6d8438f25698911f0db624a48ab2a457cb96c56d05bab214a1526c56d30a658bd0cb8f91d25686d8e96c5654f42e48886d8c71965ad630a50b91912da5299633c5eab247c65c65c10abb8872ad5963c5656563541)
(br 197
(k 8 14 0x2dc65cb29a631c4d8ab14b067af2af86354b56433d5722c27eaf8b58cf55c5e43126385999eb6a96286b296a2f20e769559152ca8c0b0e2b24ecc795f19eabada0d31ceac869aaeb58bc99506a9ceabaea12f2aea1aca06cd5939c5b5835e4978bcabea594e34a2ea12e6958d16b27ec9ab20e716d36d970e4adac185b8db25eba8cf58c156638e70a313635459cab33c2c65d5830bd23e518b336d4b0355a558d655041ce5b54119d0b9b2e34abb98f2dc5d41772dcab1a62da5993d3545d4c139d5903355934c64cab5ad33)
(br 106
(k 9 17 0x312654c39572f25056514126614b5e4b2b3a6555914b15661c0d3b062e4ab4fc2bc2e4e72ee99817255a7e30699b2aac89f86989f99758ca5a823722b2e4b2a2c655d873e42e42e5432b2172a58c3aaebc85c982b6857cb6865cf9172b1987504ab834eb196e5b4172b18c7977564e74cd4d18f1ce2cc33c91859a2632c6d8e225e60c28263ab25ac7254158cb996b0cd61cbc95953458c1cccd10eaf96e0a69ce48cb59722acef0ab8aba9acd8b1a8217221c488cd57c50d230cd0ab4ccc9ad66982da5eb1218f56463d434cc564334b2a8655d6b024c53a7eaf95761c50c2f4a5972bc8296438912b25e8ac8cb0cb2f4b9505b5133061cd329d5f2d61c92f47256d0b695648a821c92c6a08669c95ac335331b719abca9a52da75d45dc5e57b0cd066ad6b6aea0b939cb587c8d2aea6254105ba661873265ca82b697958c16d2eab1a82b38bc85b4f929ab1aca17216d4ecb51a11896d56b0678a7534daaf2ab8a097905ad4d29ccd05ca7e2d46443e56d16d5d5412f2d2abed8858d4304bada335572822da55caf8266bbb26aca7a2c6504ac9575d44ccaf855ab25e44f54152d99)
(k 9 17 0x13f1d227ec49790af9d219358cb950457c2e56d15f312a08bb84dabe1b65caf2a5888888aee0ab5dcba96b674b2ab20baad658caf981162244bd15f0baad657d65334141294790b596a2ca669222f56d0998b5b3a136244bd5d45d448ada6057752426c5dd330694c6a9a5b9754cca0aeeac8b2a7e04f45696eaca8234aa6ac6282564c0abe1335dd4b014299b922665d4911825e4a0ab2c485653316a5043e84cc4cd4b5dcaf8ac94d5ac9b3a45642da52da51876055f0695415b5631a51a54fc6daca26658c30eb1acab589996d12358cb28cb8c9aca266594cd055b26a0ad636c97aeaa4839d773025e463c65ca0abeba9730b334a27eba9811411735d5595b419a63c9d9755656b0aca7e50c694baa82b381365b9960b732d7717739cb982dd5f097b0e39ca705e4d360466ad634aa0832d6b4cd75534504b58cd0c89ce18939d4169418964c6e5a550460d870db372b5ada0e74cd591435e416d3e4dc98950419673a6619a5b56b1ab065a829daf22f2305596341cea696b12f31e1a6694e750575049a9ac0ac62b25b44d5811a35d45381264d8ab0b6b1a54996a0a965cb4e16d5242d63126d95f525630baad64cd59183057d23624bb92f2d499a962be52429256ab2a082d6b18cd50c919771829a9ce4ec6dada302b598d19a1896053d2f2ab84e86357558d410c6a823269996b19aac89185e52313d15a73996334294c11754bc624ba9b6a597219d026d3d1495b57719d31d934cc2feb6899873adabb888af2a5832c31d932ea605491493356b14b0a9505672ad99))))
(br 102
(k 9 14 0xa585e54b5b457cb58758db15f2d6ceafa1232ee30cef2fa63a9216d5bd572ca2660b94cd7d0d32ac30c2d6d3a6663a9a0cf52cab93b14b14b5e4ab96a29ac38a68ef2ae2d46dad6047cf911ea685498eb18b7a861592755730c3bc18677a8652c5f43856b0a91de6185dcb716b16b3bcc331c16b5f4e12ad4d4cd8d05f488af25a8888bca9618d4bc5f4c32d6b1a862d69f861aae0ef5ac675770b53427755f16b19d55c2d66393b19d57d6330c4bc2d6778b59773859d02c4eb57c70a222f2a5afaa48614634f929c55cc6986ac826c558c73842aecb8bb3bc27652d7719d57cc78a48778e152d7d0cb2aeb889f943292b596a11127cb91aaab8c7a7e0ef57c63a9225e48c5e55f52c55d6b2b253831d630244f91126aaae61adacc81115e49f57c23c4f84d84fa5e5c8205652be5b96a05193aa18d1a926186797d0b516f5acc92b25e4534a72de5b8a1a4614eaf8b599e7c85f4c38b7855afab5a92bb8478bd06317a4485ad4917a4e986186759a6053a9a5b8c315934c34cf70539ee1ea698d1986a18af84ccb70a734d4d296047b466184294ea19f26a83545bd491493acc336c16f2dcc3abe296918638b714932c5d84d9b61762e4b55ac31c5c85b96abc8758a48a32dc52ca4a4609b48d6b29c1497056b0cb18e2855f17916b5255916b5bc14ea6aae0d573cb78354892fa1622856f17a28da309d6354330c2c6a68c3858976b58b18c196f56429a525c10af31d6b30d333bd75)
(k 9 17 0x2924f44f4e912f16d57ceb0324eb2961351896655715f26aa59ceb6874a7a5c873869ade356af96317219216339c648cf1d25ca96be8be9351de03d57d4ccd319e5b41ea1ea5e9a63a56f524b39652ac2ca4983d4c307a986af861aee2c467a9216b524e9296638bb96b1b6594a586dab20c35ac6d8ab94b5e49d133039d63186274b79a633d430bc91e36d4b5f40999712eeccaf2b69ce36d4b05da7eb58a5ade0bca964fce71b62b274ace0c35bd652ac3bc444d32f25ac2ec1592d6739a6b18b599e5bd430b8873ab2698db4fc2d63322a4e7179332186b79b6b6839d3516f664bcab216b5bd7155c19619670d79065ada999ce33c6da965c87a8ef1332d67498e2da0bbb129e87389ab1214a1de5ab32b68b68bba7ab7aae05aada738cb18e33c0ab4d4e75e439cef1d236d4b604c101d62b4a713a116354bd52d792d62da1d639d8b0b59de2d66dade618aca663061d61aa7395929c39c39cb29a631c6dad69f8af8d50cd96534c6784e9990a72f4d55e40cf3d4d31ceb5810a52cd52d62e4e74cc2f46a86aade1927585bcbd3bc73986a182de5e95f0bd35589044b3acc8b1830caf9de6a9f215a2dec69720b72f434d5f3a45bc63457ceb0c332e634e705e9d6b7aae9a8698c717a332b68af8748b69727396b58c57c73aae9f86255f2ca3a42fa18b5956f48c5945cda50f517a30d6f0c32e55f34c09ab32b68ad2e4559ce15f34c2acef05696d0912f48939c34caf0e715a5f4b909317a619aa0b92ec2ad6f05d9ce6a99ea181de326738e9067b2ecc855b02b5afa12f3ac6581de3a4ab21c16b5f4ab2dabb8bb986698cf5bc48c48ce90c91861922b44e815c9b2f4e919eb5834c34c3bd815f56b3d4c752415f31c559d20cb4bceb0d517a2da6281794d4c51823556d15a5c9ce0b91f42acad1022f46a99e12f15f39c58ccf0ef355a35f54b2d575))))))
(br 154
(br 162
(br 172
(br 110
(k 9 14 0x26432a1f2b596b186cb93339cbb5d431edeb3a58433c73aea1ce56976458688bf1767b8b58678c35bcae8bb34c25c18624976574af0ed0bb1534cc4ccb713330c5dcb89b50496041a5bd3327696b19436cbb8c32d66398237267ae6ccb3a5c45cd750e0b3ab78608d36042d6ce8699bd19d3056f1712ded08518bb15334cb5b025d4d10ba981304518c088faea63860999061ad6ba9767682ee6748d2ec604c31771775bca30c5ade32e15ec796f5cc5ccc599d5dcb70d318130d534cc1990b73dc1ccaf674639423023885dcb71a12ee604c32655d1e42bc4c85689965415e678579ce15e5b9a218b2dc304e74cc15eae831ca516e2856f5ace5060b22664ba85d82ed572a6ba830cbb5cd9502459d30d6f0a5aea19930cbab1e59c2dc7385d986bb8c797516eb7a6623e5fc36c5cce717330d9719d1532658b17f59c2dc674c35bc2dc618bb32e694265995dd5d0b71860494cc32d730d299511cc32ec36c234bb64c0c7176cb96f6742ed955745d41e448b3a664735ac9d)
(br 86
(k 9 15 0x1220f71a4186578f27782ecc319e156688659d62f20a523cd136cc10d3054c8b5e42cc559a21766186184f95634c65a66609ce15e15e24836cf71a230c910cc9864e8c08a98c35bc2824490a699c2698cb0d2132308a10f23040cf52d772de6881363c8995e4a706db3639cb79536543727256f0e60af84460af22a65e5815ac1c215652aee156b58b596e19673a66728738eb01a5812e4d30e71ee2d613e22d791a25c8f22f24e861830c9d2bc518f70b5892604d333270839c618738c334c1720c2559ce0d2619a20c3344cf17536d791770bb2965d45e4c8aa62eeb39ce99824c619a61ce688cf0ef32c156699ea1ce6d86d9eeb59823162824cd911b95aca1899ace3024cc302b5aa60d326577069ad6df8739bf2d6264d1674184608e48790af3059d0a11b633cb58b39ce5dd8106112e6058f1534ed793958d0d30d338472834cb90b960452c265811335dce55e413a70986a68638c305bda76d433c2eb1a2f2d288919318f634bb93e31ad08b98bfaf25dcb7b223223dae7b0260836cbb04f9b660875868976618448bc93e6784d8c331d7518116f302da85e5d9654d08ca9c15d45e45e4e70731c20f2dab02c68bb9732de1672a6c6b02c89ca0ba97f305cd664ed)
(k 9 17 0x5ddd91825ac10a5bce116f2e410a708a1972b583d56b1ce60b6a1821c29d8698e72767a98f5e43057509996b1b614a2655331c1e4659a60d35dcbc97f0d3196b9869ade5b85ad6f30c39c5ac54ce722c3d4759321765bcc30d34ccc1052d772e69996f0d30c20cb7256f5ac285793959d27434c5c87b8b93c4344789322ee5bc0c79ceb3b6a3726d58b5ac47ccb9674cc39c9d91f31ebc9820c16e4e507a9321a6428bc8eb1321de13e32d7930c29439cab3442f2738d34ccc10166689ee6d8609ce4887b830d6b0439862ccd1304f1065b2e4cd990b78f15ac999791a2196264998559a2609cace91a10a1a64e8f1046826ce72ee6584c96e31c5fb3a0fa5c9ca034c850cb22432c4927434c9567433a638bf17932c3d44a9864c8215c52e4e1033a519c239c850791e210a1867895e34c7293213224439c85234d157406993ac68bbb2eae8bb865ae65ad330c69912feae98613a0c32755d0cb52c4caf2266285810758e72bc15e679e20bc90ae4842b021f4489a62d636abc93a2f2ba972302296508bb9792e66055d17331e9996b07891a2fe1c2bc9332d64e89914ace9caa6830c36c9d6f411a54c619911710a1634bb0c252cb918d172c085e4a11249f0bb93e30c8918e678172738b3aae6046051f10ada82fd9116f6845cd790a117ec68645b56046536cc10264c71724e9c21810518d24881a47a93e3a83293223e3d4c69121761667a8912145c4bc98d11f2243491a609a20d48bb981534b936c688cf054cb9604b998e1ce634c08302a99265dc244e76d4c11b5584e50d09723222feb89730bfa96e69611b55acc16640fa688372b99992fe62c5bccbb8239ab08b993323ed483caf23e87513a5c8c15d4ed)))
(br 164
(br 176
(k 7 11 0x6eb563362d46894634c3c4c35dcb5b3a2da66cb9993061b1e685872d6a1864c76aee5ccb31930cb5fc66d570ed61d1f072b1e1b61de61b0e0d12ccbb868c6196a33a30cd163d6d0b5865b0e728b58b5b3a7093a0c99b65aca528625e75832c9d286619ba1d6302708c33b56f)
(br 169
(k 8 15 0x674cd8d69dab786756f3746b4cead61ab6b5730b323e7643442756b11f1ee1c269877b0e30e61ade0d32d4638689662de4eb56ce82a4c316b26672987674c98e89e1302705a35bc65430d6f47c177674d7aded59732b57d02d6528b1394c71a62d6678214d30b333c5696a1e26182b4db19e7685288995a3b4d10a31362fc7586ad8130c18675ade6eaea17731e34d9d0c7b3a618c78698c35fcc996619d19e1a2598c35dc2cc678a19a2c7b5634e50c1d6a1b460d37059b05f4d15dc2ee6896630d9d1c93826c5935bc33c374c31ab346be9930c30b331c69b368fada1ca18e30dab19b6c4152e6b323325cd951b161c2c45aaea18633c5a84c8ad3947086d45ab366c4d15b464c0da764e5199152764e11a256afa1de3b2274764853841a64d8cf1d6384e509d1c230cf967579)
(k 9 17 0x16f097b3a34e56afa336bc99317965c5e41da9796609b32c63b36bf8146638db055af2658bc9760d1146bc99ec98558bc996998729330738a5674d10e53b4b35dc31c61cd119634a5fcd30af2dc16e6585599d34d8f0a91762fc274c7196392604b75dc34c2b42a4d32d463c5097732c5dc5496e1a2578ce8af2ece70cc99d32ac78c7b0232a605750265c12ec1c16757d694284d78e0b3ac08f161c31e1c2d28f1674374a15fcc302b5af0d119ea187858715214318654b326941c2ccb263c59d5f4332dd9875b4ca8e732a6e9865d85d99636c31d9319534426e5d99333c72832cb51a21da589e2bab2e1da18f0c33859d5b46057718765c30e76ae2da834d9d0274e11e15dd9d19328634cad5f415abe8beb3a898ce8be9a66183b5b15c43940cb2ace544c698898e536c2946999e1da18e6e986baade1ca3d434c728a90e5784152728e1664ad0e71ee1a6708a913a1c25a8784469752d43849d3e47641c264cd3bb256834c9d3e4e5674332548708e560434439c7296a385935b4156688384e533c638c317618e2ec61aea76af2b5834661cc30c36756d1b31b130d710688294d13c4c30d596f30cf95d41ba2745786d9523c4c30ed2d430c579a20c79755bcc32fc30cb79a616d1ab5d4c327d9b17116d63cc38678cb0cb2d46882ed7517366cb697130c32abab1ecb9ce0688b528cb999e34c344db0c08c09da8f8bb0b509d2a45d48f6ac674f119b2fab7986bb8675812fa0cf30cd317d64c22c704ce9762bc6745099636d975ad57)))
(br 188
(br 169
(k 9 16 0x9b2264998e06195a768b10ba8ed2d4b91ee0b92ac618ed30422c5c84585c89b664609da5482e99105a9262842849b44ce533c60413629ac7b22bf98726c2e44c90ec0926728c31d61526083995d02e4e5534ce9520ba8f23e49b1725a8534b92142a4c0962136604ad0a9046952274b90b564cc139c34e568c68c695a10ea684caba42839cad2a464cb795d2740d3b22b6b0264cb786347bad64e9827a9a6181214534a90bf0ca9522fcad19e09b2b4c707918e2a4b93b40f233c4c95a19e5985697e3024ec69d1f0931365688f9815d43524ca9a1412646e57529ac89727284685c8bf18126c2dac093b3565cd133b424cb78f930c3b426cad13aba9826d87c834ca90d323c8f13223e5498f2e6e48b6b326c430cd89ce31e5cd6b3025685cc9d173214186302698309812e58d0d318d1166187297d33c4ec8f97e31a5cd95173734a92b415a729b10c7186d58c0b32067b1a5695276bb23565745749d0509ca2b4394b960417731ca31d636c31ccf058b026990a04d93a35661cad30c2e6c391f3025f8c09ab31c3944599e17723e63cc0b1a3025cd871c9302d59a654a9a0f23941564d8ae9862849d0638d3214b106386997e4289d2a41813e45d2d40d3214bf0d32a4264db09b33c08b0e7275d908b0e7274a12a40ae5496a6195ace9c20db2e428c699c21560cebb2d59521563842ac53a26728ae88d0a92b4d3063c8d1da5c8c3304e70214d3152186609ce36c2ea3998b1867685a85695270a3e1ca1ce5a8a92ba16ac3a761a62a431c31ca91661526990a152214c13d4d1)
(br 174
(k 8 13 0x619960e566d810264e51a2cd8384728d166dbf5ccdb0658b51a233a30d4366c362cdace1c55c4b08729a7069b4e33ca95343959d5cce719d33c578ab19d39c39470996362674f519b60593186050b02196ce9c22e43847b9a215639c674c09c2698558ce9ce72a660bf2bc384578cf266c091f05c9a633c689ead18ce8509ea3b4234579a21a6664cf19d1c2264e503d58d534e28ec9c5332d38d2ac25cae6bb85582fcdb0e130c74c74ce132c3946d8c399932da35dc0e50e72bd930af30d7734432c7282a4cb14233a5f8b93841c2578e29ca674d15cd3b)
(br 166
(k 7 12 0x34c1c2999b71612ec67466cb960577054872b029dafe196a586d8bb072b3ac0ae61c231c22c2cce533c30cd30e11ca6582a5ab1625d863d876a4c89b92a41ca30b1a17732254b565c8738db0c389799b2eed595261869ce72ee33c2a473d7730d736dc2e6bba96b380f25c9763923d467ce10db17e1c2678ce833cd30a132cad634e52a415a2e4d31131b632ce182c499152699ca3dd810e50c32c43e4bb5d56b)
(k 9 17 0x1b97244e9991760c72149916a11a1b6429b9304182fe827cc1734ca8d21e53058100f2d09c23e49d0728e713a7c8e12d413ab984699f5acb785f89d5dcc10db1ce394d167410a39cd10578b939c7b8db3047285dcd13d43d4d59b96c42e47084c82a4cb38439cc11945dc34c990e7304b59ea4e817661824c55b2673b1e1d6186caa5e1d62bc698759b62ea61b360bb39c4387395e372604c31eab586ad330d5b4ac982bce118238a728c9ba2b98678bf9862bcd35dcad0e51822641b134c9d3d4304d2bb23626e40c11b4a96dcb786d8eb0d308b39cf52ec47cdc872ae6ec85c86ac609ce54b4a56afa0ec996284e116b17f39cc10c11426d86d8659ce728758c31ea06990a3485a8728d2c09c21a61b6618af1d66086099530c698db38439cf51d61ce728cf2a4ad06795a15a2a4d10a13947d01a67c8af2d4e70c7a262bcc10559a27a8609d60549a6344609ce1666d8cf0e73ace52359d1b919b634c39ab177674322bbb62366356d387a8e75ac356d9aee5d897873b6669c186658f55ac4ccd5aeedb863dab0db66d6f0659ca384d58305331b31df66c66da76ace70e51c28f81f25a8c166cb5b3ac982ecc33222ea33eb59bb356dc9a116b69d815b40e7394d10739732ecdb0ad1750f25c8e533c2d45d47930c2262ec27cc33445dc25d9b2d66d8618568a12eccf30431c68861c9d36c30c738c39b66086188f8931425c99e19e36ce50bb0b933c5dcc711336c30c67adad595276ace19e6044bccb0cf1930d144d7f39c32c739b617105a98236c33ec69a2cd8d58d5b663666ad9d5f4e759c1cebe85b59319628c99b5631a64d810e10e516d384cb1b616a678b39a2304b7b3a1b633d735dd4b))))
(br 124
(k 8 14 0x6796a3444e870a9a3164b836c9d1ba336b6b260db274b694d09d0c350cdd2ec316734791ad27436e59c5db0e13abab3a17664d6d6841b655d9d0b30b30face99619663cc35bc1570e51a6b3b3a3e86086749134465cb796a2aec38c7ace5ad6d0f68f2528b38e4bda488b5b52ba852ada2de6196b62ca985f8af186b38619424c86ccc3266bbace5b4b78b7ad603998669aa6ce8b7967584dd0b585d0b58ba5aadac68b096d0cead62d6b9b1a0cb16b34d7f4cc5b597535810739750e16749d31a0dc9520a5394b316763ccb33a1a214a728ba8ba8ba584b539c344f55b541)
(br 92
(k 9 15 0x5dcc118d0b691a2867698223e1f57555c61c4bc30c76a661da5b56b304ba8b6b52b3899873b0e5ac2a431cf13b430e76b521863b465d6b1331dabbb92a68d4873bb25dc2ee69987534ccaba23e5cc2bd5703949954c2b4e2a96b68c5ad638a7655d0b688fb22698b99712eed58b69ca5ad4d072afa5b45b54d1da645752e655c30d672d6167635b52b41a70bada8e159ced0b79675f5910b9b225ad4d1a326661c66c97a9631eba8ba93354c47c54d3317361d4d19b31ab5adadc8be856aea2faab96b11f1532665ad755b4aeb321325d461c5ad751f41ea3c472932ae83956d1871872555d2d61f54d0b50fa1532d63ea9a76b52c0854c4c8b39532b4b5830e6acc982e952e2ace2cea5b52b68645990f15b46654b0d359d750e71ea1ea4cabaa089d9731770db4ecb313b62c31ec5aae37266c2eced12f5ccc38c3a9aa18cd9770c3061aee5fd3b62c3265dd3b2cc2bcab8c7adaa1b4212a18779430276b52d580cf184ed302dcb6ab3834cb69ce2745b44ecbbaba728e115d5342e65dcdb0a355c2eeab986302186dcace19ea19da8f8b682eeaeaae3b44eb922ba186dca3e2ba6e4cb5bd61)
(k 9 14 0xc15b47085a8c13b45059d0c7a866eac22c22aec9ae25aca9833c6dae2a581ea5849d3846e8b55740d15b55303c4d15b46d86d9cab386e8f75b4728b99a629ac3aa61b6a58658db18652cbf847ce518634e6998754d5d06e8ed09f61d530d14bc32c698dd63d676040af3446e8f76046d87a9a60c7604604d319672ad625e30c4ec8fafe2cec0869a860cab5672ae65ad611772da1732fa675810b55b5531811ea55d6b0768eb1eac08509ca19d604e157455c30d772e62eec08ab97768436c70a3e5ad61664991a90e51c2d88e71a9674674738af52d9f30e5fc6ad9318f65c47cd5b621a23859d0e5685671531ce0e72d633cf16755d06e8ed59c1cac6ad61da2d659ce515761c59dab08f9ca61d4d5b459c6356b7641ca34ea9ae619b30e5cd535fc29ab98729ab54c6ad4b5b5b930e2da618c7afa0ed6ad2f0e569c1a6999871daa9ace0dfafe186a9b0e33c72ad6d4b021b92de5dc675535b453459d7d0991875355d14d0997156d17d056afa375672ae2ce54d6d11f0e53cab6a9adcb02c886745ccbe8ed55c6756d6045b4c69575ac6040f51daecb02674995759903b43b56b6d4be86584698234c6c4cf356b68388c13756706accf3b46e861982ab836c33ce73b4b5a9a286362d58eb186768769ea5f43b4999ba0c361d4d59c30e5fce75742e6cb8d329ab5b5206098618276aae575995c4a9))))))
(br 120
(br 117
(k 8 14 0x9d15eae8c10aeb2e29c1e41747d24d752cc4a9722ae624a0865c8b15eae83b571304a92e25d4c32be1ce57d732da2eab094b189332ae825cc3162b78c183faee61caf97515f0baabeaea9612eb79662ae61cae8575a9504604d49860d99ceab94d296c48618af182acace0b12ba2f42745183c88b25cc32e429c5c4c3189574a58a58ceabaa08c395d534a9314cb04faae17524c5992f0caac26053b0bd30ea996a1662ae49821cb35d42e6598302a9966ba95727c2a6ba97e768b085cc9319b4ecc4b2e5bc2bc3329db2e5bd77033acb95e13ec3a762be49b060935d44eaa6ae82bc499de09715e3e9662ce57c4fb2e0af18933a584c0b0e302bab061322a45189713b2ee5789d9592759757429a4f85489d07d27d5d5ec32c2d48f1872ee13e2ee47857c8f24dab09f15f23c5789d09f63d973bc1f462952ab82945a91e28c304990872a41e4970cb2756f30cc9)
(br 122
(k 9 14 0x3622b2ca8ce96f2da2a6564b6b12a0830caf55c181524acade0830b922d896656b0ce97a14d2ec3124495e12a519920890ab245892e55d1591122aeb598216b3aa6f54900b3224a56f4292c090ab68ba6342ae6f5713023126f447943166a482658929216f525bd5b46041464c9ee30260ab20c15642deac8658ac986ab94b2a64c895634bd1710abada296de9a56242ae1562656d6258d02a84cdbd5b4d2b12a48ce867b1a31a658c6976ac91a07160461c61d81065c7d1411865e932ce8cbae2d48658c315e11232c61b0e54861cc32647d0af2f42e44499e0bb17a4c8a99660fa5184f9122a4f70cf1722f428ca995217a17ac393245b1205d9ee15e658ab19d30c45932acaba688ae85e91615d61c2a652c8b10a10ac39661660890cf50d89574ab95e688ae9412ec14a2a43c8971492ba5648b344c300d2c6ab2689820a5ada0daa6827465d87624b8aba54854b321412bc608ae93a312a6972628b58c499955cac89d15917752cb30c397a2e44eaba2ba50426d4b2be0c3625573146a4c48c09576cc305770c15656732ce7)
(br 157
(k 7 11 0x2ecb098a7385ac7d18665809f2fca319618261ada0bb0bb30c57b1aac9a219d23e3521caac9892841561563f9722bcc3966658684665810cc97261d8939cc50b904a932634cbb0214632c2bcc307f17b674b318332e558599971974dd87624b317e2ec6185cb122bc17a578c31c430c28cf72655934430e32c15e5985794607d2bcc365c33abb84f9ee32ec38c360cd13255d)
(k 9 17 0x31211a2be5ea821165d5531bd2ea15333abaadea4830452b1a2f418252aea32d57060c7d5745e95e688ba9431532bac08ba999182ab855d992ea28c5bc8b1826586255d29a1a2ab8ae952578ae83895e304245752f42de282ceaea2de59a92678c48c7b025342a6ce8b91432a6c4aba19d61d4915318957460b32187187624a9044b12608634c12e4a499955c14a3125a91207908724cb30b3634cb8d117a2ecb9292ba9ce0bd48c5745dc2ee4caba55d2334448c282559a2b584f88f9672accb0bd2ee07d2856b19217a68833a5eaba17a5391a17a1572ea5e95d3444593e07d3440a61bd832d65ea82678c699715d2d6344cf182738af8b5a4618e2ec559a226648c49846857a4668848cd157c0fe5589b11a27449ad66584ccab11a27c4cc658a71568f99714eba9a2274578af9b324c4d85797519624cb31752ec1561fc4191a26665982738624b3116312304579a22deca8b694d31ab5865a823221da33211a57956c4aba0488aa59860ccbb9a1dab68bb9962ee55aba2a6ca8658e72eeb583fa82197574a08ed26d7533cb905d45e8b59732ce9993a6584cccb30418e0fa4588d1825c82e8e72442e45748b0ed5d4a105caea528418ce8c122c21c41aae09b6755d08b0a311638821c3e9465ec5d81f4ed30a092ce9165085083d05c8b31744f97b3b491050ad660aea071124af2f4cf19205d8cb13339d8d2342344c97a132294574c18fa0992f58d2bc31a4695d2de3046583482e82eade1c4609165e85e95ede86f41e4af2de1ce5c8fa0bb67460c5185d88f13e28d976f427c5241745db2ede8ceb4232ebd92217b0de886518fa2bc5248b1c4bd18211611623c5197a1165b47d16d5eca55d4d130d59))))
(br 114
(br 157
(k 8 15 0x304578bf06897e5183165c9da2b25e96b17e6d8509960b507b2a4e110e24c5b8b91772ac5e85649b1792743dd370a1166558c08cb9831f4c38852846a4992c2bc85b8309992858917907f58464c9b13213628cc3b128f8e6999312599722f22a6ac854b325f9b6161172598b70738b365c39ca7306558709466888f8b311f2e45dcb68bbac20b3604b0ae6d3847d6105cac259b321d31776840febbbb21875dd4d69c61d8919b2e62e6c98bbb06b0af22c22eebc9875f416632e518b0b060d1b32bcb26bb8bcb0e55996ae82cc559ce1565f8574bf18275847c0f6bc98960cbeaba23e2cd6132d7b)
(br 137
(k 9 18 0x5645e43324dd9756593302b58a4ac259c1b95ad5906d8bd18e3526796d6dc67433d6d6057906049331c6d8a498133c39c6d92ed58bc8a117a6058354c5e55f18332e0cf2b4ed0a15e54d0bc9b60ce9b6769792d65e855b1e5cc6585b4a91815e45c8b30b317e33c63ab20678c75e4bd06daf22f2678b3604850ac9791566784c8cf2cc28c4597e19d604ac8c6af263942a9842ac22f2302598cf1965655f0ce93a2cc5acc71a20f65f8870a75acc789d1775e4cb17a2d629ca10cb344598bf01ad6b34cc72ac54c6382147d0ed284ab0c71565983e85eab25f42ad6d19d3857933c30e638bd06599e2f46388f0c7196508bf5ac2ea2742da4495a2a4bf1752f4ed36d495bc5ac08532d770b939d590e72de1a50a96645dd6f16f2f42fa6f56f332698bf06916263956b5a929986d95f1375dc62431d7733c09bb36624bb922265590bba7ac097a1595acaf0acade534cb15f161534e707b11a17e535771ceb98e88322b7922166bfab22a43ac63932050a7a5e4c185097e3a624cbc9832f4db05084c9b62f5bf1835dcc703c942312548b50a92f4cf60417a6385c85097e6d8ac851af22f25499eb985e4cf0932cc61ca739d535740ab2de1722de55af29197732c2f25bc1964d8a10b3525335dc1622f465cab5e4aea460bcafea99266384cc5b4af95d66413abc8ab1795757d32c2da564ab0b95e42ad7d0a754cd139c24c2d454863b3a13660af2182674d1053af22da5e4579a2558bb96f26e2b2136385790916241363c8a9605533b42ee31d9d0c0aa61ce32d772ad5d33d4b)
(br 117
(k 8 14 0xae9ce654b784bca50b339d6115f1835bc584b32dc0b757c25c37ade598a68afa965bd7906cce70fe4998725eb39720c797954d6f2ae32c2ccb996e5f8ae830253aa64dcbd1432dc29cbf37454cc108f2ba2b2196cc8b911e5256f2f66055f04988f302afaba5b8ae8ac82e4a7574c0abe08f60424ca90b95742fa21c8f18b27450cc597253aae738ab88f0a70a75d464d7939c5e42f4935742ba2f579604b782d49b0b129c5bcbf1662ba5bcc08b32f48754cd30ac97a166a585eaae2e42e4ac8b9ade0bf5bd490b79822925f8c097aa98608b3172a582e49b146ab9da04f45996724c24ccb9831f58104c9661f57307691eab9721264dc4d8c09592ccbc85993a07f26c5caa65e8b99572fd5d0b70ae97554c9b97a2925f83a66ad7539cb9504db)
(br 112
(k 9 15 0x64d6d1a55f4316d285dcc764c6759956417d5e5771a55654d2ce18e2da5e439d772b2c6862cab61c2da6985598eccaa616d664316d2815aa9b26c6ab229208f5256d2a45b436c688b95f42e58b18d18d5b4ce85688f172daaa64dd81181585570a31530db5258106d961604ab18134c5242b5810a1635591590a9ab2ce98d2fa302b08ce8acb02ca8388504db1a643adae383b4b6a920ab1b67699d5659f17905ba3ea08c0ab21b6abb166c4889995e59d54cbe867559604b695f08f8cb5e432d6d50423ea0ac21da1daac8cb55c5f413a5e59d0db14676856b9a17e32d7d0cbaf2b6b32a4aeeb78bc833c6d8739562de65af252577036af2b6862d6d0dcb1abc8679791a22a65dcc7675590930ab1791772da5595a678af97d2da5241daceab2638558c6a825e41f56d32d990c71da18e55851863863aee558bb95e39d790d11423465e4509561792acad0ab1da4d99e0ad3b43b4c736c1f4bc996c0a9628218b1ceb091133ae48d08a6b2e29a264a9b920fa54b0233a1976758113a3025847d1612220cf2a4448bf6758b0b5172b6b322a65cc342ce85c8ce8cb1ce5cc9d535772da33a14b2a6ce8a98a91f5f5342c0af213a264332bb8698cc96f32c9d09d54c284e76741ce2dab9981714b90a126e2e54d5655d)
(k 8 13 0x16e13314b2845fb3214233a6655d33c6083e9a2558a08a4999302bb86896b183264b3a4624c132b58264558c14cd772dc504cf31c344574a099e173574b74dc55d612be54c4d9263445583b4c72dc156ba98d02e956ae84b95a156c09ce1265f8ae8a694b2debc8ae96f59c4f45749eb325bc0fa429565085b82ad771fc5796665863cad2daba8b5855a66bd90a31ac998116b55c2eee48a9956ae85dccb2ae2f56f34c32c2dea08b99daba85bd6b14d3b581073a8213676a9613614676aae2a630604d535e527ac083eae6322ababa6d85d4ad0998b339cab85692676811e569435ac1ce56a661421b62cc499ce768568cb302bcb1a1da39d3d304b9)))))
(br 174
(br 84
(br 117
(k 8 14 0x19713b5f4b3830d375dc59d830bb8c4b2e9b9676258926ebb973274274725895f4275831912ee5056f16f54dbd05faa62a6738e119645854c3d44dd9d535792820a1a22535c96442fa4dca9916c08535790c3604c91772e234215326e9da9a2a6ceaf233a2fa54d4d605a90c90af2e45e5530db5bc36c3253b2a69b82bcb926e5bcc195319527654c889924eb12c38a98a99376043d4ab8cb302bb8ab97b2ee60c2f25faa69d8648b31372a65e8ab8bd314db3dc5dcc68b99772745b4931891772ae479535f459c54caf94e5c8c48444c923d6f143064b0239d535e4d3065cc19773d49d85c8b7aa6b6854d6d605890628d30b538464aa62ee2f2a9a6e3124eb3a15315ece97319d55c4dc57869aa6c084a8ed18a374f516f32c9902548f32419726cca9924e8b505c92a1b422c7d095274e144599)
(k 9 18 0xc48c50d0956177625c90bfb766f5532f20bacc8bc89d1962fa2f2624b90a754c6759931430ec49a29d8174d105d31461d5318b2e42bc69987624274156b699d1759944ce70bcaa62f273854d890a993b674c0b3226e276558c729ac389d30c22ccc94d2e40b96046053b0a99264ed990a9b0eb99b630e33acc9ce33a172c497333c4ea26768c08d49374ec2769b8c713ac484e9372bcdd17731650c015d8b2546d0999cd62c325971163e89d44432c5a855d7717473865cc1b7a88b3acc8222e6b32d082740c327418e33c73b163692acc96d445910174e705d2859919d32d411b129a192222ccada30617731ca9b324dd9d6042142a64dc39ccbb1644b3a2ee33ad089bb2e535712760ab5fc2eebfa9a4dc5dc332b9a7652ca314b18e0af5dd3733c19761d4d2e463553605a901a85cada428d0b620fa6844dd3b2a62759d0738bb851b0eb9829cc319630e5ca761ee1724dca9b0ec08faa6af270861c1d58930c088956618da33a14e888c91f4535a933a6389f28c28d1113261861956c384f9160cca226a4c32742ac535533dc286534c32bc50c22c578519eea689d2dc3325e47d13a59ccb38432c0a354c9f0c1a9a5b98e6e857cc316b06556f48c30d676245ad9b2bea18cc989111312c5aee186246c4aae1563025dc5dcb5956be8b953419d30ee4b023b216f2ad111116759909330e21cb78b79862de558b69816344ccb7aeec4847c5dd3d6040dac4862a9ac6b52352352c48bbb3a3b2c58c38ab6057954cd30d117a3125f4675112745e432cca865afec48cca224f442862a9a5584e8be8af13a27a69b126646a48529a5c8708c8869b3288833af20bba3ee493d31a4cd890b32155339cf5))
(br 72
(k 9 15 0x30c50b3a708dd06d8dd4dc384c72a626e374af13a1533d454d8134c684384af23eb081c26d8ce8e13027598a3d431c6985391123e2bcc317e6e83acc53b45ab324c86d8a09a634230e8fac20d09a67a8ed1973ad4d2ea0738eb685611ce4ed6118a47c508b09a1604ed0d32647a91166433c684306758e73426289d9571ce47ced5841b62654d15729ad083b4515842dad0aea1a688b02e49721864ec17a699ea13b332628d315e2d45e9d623e55c738bd05e8ed18a4f58144c15e738d14ec18e678e7044d6f5fccc9a67a85e8930d398a2f4cb9ce1a63b43b5991970fe3b575062b32c39b6759720af3747686997a3446913b05ea264ece702e93a1562ec699a233cf51d63b439c2fe274d319e2f4f506d8fe758ed2e41ce6896a09f1165d8d317e2bc3acbd37489624055b3a739a631639caf1370af10a73aea0449372bcd109d39c5d4738c5b122a639cb7b3a6982ccd312a5d42759d3acbd04e9725d42e4cf02751f2ea5c98e18e18eba9a27685e839c9d30c13e26673861aea4e82759d0bb986baa6e534bb14d31c30c7395e6e89d88f3020851326986e95e02de9b8fa374c7285990990af132638d32759d17309d4dd4d38559)
(br 90
(k 9 14 0x2bcab05e986186648b95b42da22668b121811135b5530c54ed7905d54b0ba98aa98ba9615051319919930ec4a765c9ce0f2224648c08892ea1e41752f2739721321ce604b924cc544c9d9da3061a50d321c4e89a39a618d3664c09611f5113521816f48502ace750c6658108530e3e98b0c35dd1154c3021f4bba22302444e72e41a63e8519722c262ae61531a628b3a146136284c31723145fa76bc89d8af1813525e485049018a4989b1f449604bcb3a0af332c18cca76604136498af0c34ed7958427c4798654cab03991e4e8254c324c32e5dc9d26c30ca308f34c34c36af2889920a198609530c8f15712631c9b0950cc92a619422ae698cc84ab022a6bc97e18626cbc8bf5b46d264e116f0c532c66415e2044e89531416649986738739a65c82da6185797e368c8971302584b93520fa21411e2a65f8da4caf2708891430a1a2232cc312627c2dcab89f5dc0b9126cb8ccb065bd751a609f4444993aaf8888f70c0af206d5e58724c22261b0617a4456f54c23c61d830b92ec624664c4972cb8bb86748893acc8f7088afac3847aa630e5caf215e23c61cb96053b324eb)
(br 204
(k 8 14 0xf50116619a67a8758fa4c82826296e30c3bc222618619327a9a618a18a4a8698c561ce70d0a762c23129d9573acdb2e409f4ec276478d330cef0931614ec658b0aae0fa6245bd592a62b2c1b3a1870fe5c99d0b92544d9772765c9bd32a25418624cb997613e5cb3e32e4d8fa889d6648284db095324ed0b58e71865789919d1a95845cc618cb932ac860d9507d5dc4ca2275888869932132619ea0cb15e1322ec790bb2859d19d5d4b0a266e813434c2acc33d43e8c52645ac32c992fe132c180e72dc8934c638cb0c316e15e638cb1241a6478a71430c71f4dd1964cab2ce8d899d5e4276c199d1575bc2ee9daf20f21442eeab91e50c2f29d8e72ae3e972b0870595069abe192a984ccc95ac1a67a87d2e454d8362c324618b915e9d82bdf708f2e577444e1)
(k 9 15 0x1727a8bb9d613270b523160f52f5a90c59432e4eb324738ed0759725e8dd0325430b962d1118b674e1725910bb8bb8bb96f2e5c93067089d87d37415e7085dce11a14eda93143ac60c6453b2ee5c9950bbb0662ce1061ceb4f5a9325610c533a2e6a98a99ce0d3296cf9533d4324708708ed18ab991f0619a67a85e87a8d69c28891f54c61caf94b0409a6a99cec5833a4c8739732e432c88953324eb15e3144d8a12a6ce861d4d32c18a61d4d33a18aa9ae60b91f4cea2270833a69aa6362709eabb823c3e86499630e5c85c8a699d324c53ac1762bcb098a738264bd0b91373acc907d30e34e7598a19254cf736c18a2e4610b918a648184db0c92ac5dcb73dc2ee6484f8a3314ce83089f30c5c95e70a76bc83063e9a922455d9517a1a632c6e8658619ba4c9ea1d6628ab88895736c2de50d9560c55c88aa6648658d31532ee0db4dc4459f0bcaee62c497242eec38d3184eb2e41766484c8c937415e2fcc90891a917e649860c18fa6497632c7a85997a1973243098a1925c9d60bd2a64485d8af2e4e74ed890c58534c3324eb1ce3d433a6e9da0e26242259d2ea5e8c49752e4534649c218e30c6d8a993b1ea3744a9d639c31c6e9da08f26433a5d9ba11f374c70dd32c30c23c659d626cc90eb18936c739752e5c90a68448c709b32465b3ae49913844904d99d12a2245c9b639210a2645c97a69815e699de3920bf3dd9d3ac769922f213616b2dcd318e11261b3a0c3192ceb22708c229a177254e0b423166e98d2ea17336c5d4e70f50559c25798e3065fc3d4579c2176384ed30c384b799617731670870aa65bcd36745341a93bcc30b718e32c618d338432e9b8dd2bd9d0c35d4c90e1a9a29ad08a6b1a5d4b91e559)))))
(br 186
(k 9 17 0x66c3b56109710e5c8b79990ef1da5c85696f3e43bc769921912b4b78bd5e55316f0dd1ceb0a860659866d863cbfaa67386d93615a57831a5b4a99ce5c8a98a99de618dd4cc2b4b68a58ad734172ab8559791725d98105c85db7a285cd5bc2ed7b30c39c604c34cc2b42ecc326ced04e815a678db1ba5da6e618c719d5bc5e4b7aa618123e50cad181176c28429935b4b95ad5902de4789d3245c8275571725d95930c56439d4b022ce709330cad0a72f452c9d54d791590911535649d0db2a639c322bc89f2ae5658123c30255c9314b18a73972769d61592741729995622c29c558cf3b4133564bc8b939c639a23743b4eb0d38d227c25c5d98652c75a6e58430c7586e81425cb022e6ac9b63242ac284b933ced0a1179179564850a725c13ebca960f930ec09890b92dabc94b16725dab39d5344c2e4c08448bc9f212e598bd54c1922f473aa6778ab8448ef584bb0bb18929255d8119276877ade2da2f430cb90c303a85d24c3e82e9022741025c85e47317952d531e4e731427452c30d572e45f4b6ac2658c085f55757c55d6f2ce1862be4bd43584604b78bbadaa48d195f16f2bebca9619309f1663b58124c2ce57c9331eb684b83bc4f1f423c6d24c4f84b8ee0b92b4b690ac0b5609f0ef24d8160c166438c35bc604bd54cc93ac5845e45e830ce492e0a10f25e45cb56c09ce5bd530cb9795ac5bd535243242e4bc8c0abe2ce32ec4afa3165fc67ada2fe59cc68539a22eed58598ab33d5339d4b06785e4e72e54b2c20c0af2739890a10c52f22cce72e553081156a486794909f19e30d53324ed44cb5)
(br 96
(br 198
(k 9 14 0x18f19b674b58d10bd5e431634d430e759c6396f0ce9a6bba660c319e4f56f6041566985c98b39cb78c75ec2f22e461aee2f27583acd8b122ee1ea619131d6bcada18631e7790e30c30cd119e7a8c89af2ee7686da2617a75ab20bd172698439b6322bb86d9d60a13bc12a699ea3b475986c0869869b0231639c39d775e43bc1262acd30d3322619ea09730cb397739d6d031e47cc317ab7826426cab3d48534c2ac17ab798611f25c429812e4d15653354c286b896d16d0cf0cf54cf51533ad792b2af8c382ce61b12c086182b4f954c1da186478619ea1da75aa6c48af9770f9392a98438f51672dec7b12372c597218661c7685dad616b39254aa61723b56f6656d08f1773d4b6ae20db54c9b85c8674d31b62de61aa64dc19e6185d85d93a5bc7b8cf34d8b5ac3ac28c24c604b954cdb08d045b1654cb78ca2d69b8b791e274c33b55955c2a67a8b90156449ea15322cb933c33c33cb9564564c73b41a232c529721994cd6d2b2558b397754c21c6896624c266bb9967a8a98c4967133564b88c0af25589d0cb87f2ac2aca516624cb944ce70a98ed16a739d61a23b4274275790ed2e4eb36d4b)
(k 9 19 0x2ee31c5ac39d6d15959cbb85982f48711e19134e47ace1362a4439561796457734c26c61cbc92663827ca930cf5039cf515a3bd6d0d34f476972a98de834cab19e3743e46fd6d34c679ea3b46743b5bd564564dd30c565770f50ac9867697d15a5c821cdd08f19e2b26d86daf276a26a98618bca26af82145aaf2564af8a997275961010e69aa633cf50db3ac1b6a997259c3ac1daac8b33d45e8ac8dd284b38cb30cb0a7ab787a8de89eab26186247cb7a6656d16718a758de8688c316a0756245a9da2156d0c498762c1b6619429e88f95a5c830d6f0b94f56109d9b62b26e81acc33ad37054d592f42d6368850c32d56d07c86196a324324855b4ad048cdb2e4186b7aa676836c1266daa6768346648b53ac2b26d8b53b4c3024cc91ea619a60b530ce74f48f55c0db284ed33a1960b339cd10e73744bc564e718b0ce956bb867936a982ac39c871161ce33c756f4b93b4f50a9ada34a7685cab2bc82e41144f956678cb0ab1972fa156ccada564bc85dcab54c12e27c439da4f46597273a2608f2d45c8538bc93e2e4ed3ad4b))
(k 8 14 0xbfaa618954ce75b41a6c799d0c316d2ac2ac2b439b325f41c46497931d49172b5834cad1795b5673840ab0a115a618429a630e3b461ac27085b95f18632c699d6a4821c324d319d2f2618bd3ac30ced11f055a3ea485694205595aa48a490a1465085697e31ca113247c42af2ce8438285d15e5b104cb5a67511385535bc1924ecef034c8f13d2e4c339c0b0b0e618d31972b57d0ccac27682a62e4c319e34d1f5b41a6918de8ceb32292be96d30c2da3b4b933d6f06986991e1325cada5f58d3846242a664a7a0cb30d6f0bf14930c21cd315f1bf54c54d6f3248f06498654d370b88ed5b434d3d064a7a59c62b0e5c9d6ab813616d5e49331c59c24d992ace10c715a3bcaf1531267b8384cf17276844cab1131992ad53172738738c91963dc4dcaf3ad4b)))))))
(br 158
(br 162
(br 172
(k 8 13 0x30c48943374748bf8c319724430d6f354788bb8d564c9d98b65c3956f0bbb3a694132354ceb2e34a74b4eb18bb8c31af55cbf98626577122cd9aa0ab9aa3a59b2e45dd5334c1af58cd51771b6c98d7aa615e3265c9533a4ef0cbae2a1aba18654c39c214dd69419d31c284e91863540a116672aee6596e16e176bb9cecb8788176be98f59c304c331673a8602547904aaeeae865ade244d51ca1760992ed773059d34d330dd0d28d2aee5bc593046783057731c33c609ca18e19336c4ec739d2608e53bc182b88e550ced)
(k 9 17 0xcc98f0b55fc67464c7782d59333ac3b821a334cc3b663262cd6d5f42a5951490dd6c46a4c10d99ea63c992d46e861982132588136be96a6cce90254851cad99726982da1a67a8c326424cb15f424cb68c89b12dac78db6e4a919d0c797d34c609d236c619dec08748be9b33d46cd811ce1ea39c62d7f0e7266b3ada0e91aa1ea60b825fc34c73b5e7787a87387a9a6c3a86b883b4c1031e60ade619f22d430426c7396a0b5574af3a416a2da7682d5770d326587664694c304c86d982c38a19a52de619f20e72d4a19d2b08b08b716d6a415ecb9933a42d4ef1531ce574488a99621ba352728578e73a46d8d88dd30c990cc98639c7498269b020b51ca598244e96942b634ab18ceaee0dd30d6f17764cb765c162638cb0c72d4619de30e64c3745a90a1b656cbb9762fa63d6f19d30c2d55d34d491872ee0c11aa61b1e1a65dca1abab4aca34a58464ccbade5a45a46e8e958c2d20cf59cc365ca90e516330c5bcb1b0e18e1d66185a9aa598664b507a952374c359c3025996131659ced5b4594354b50af2ca176c7ac21aa584cc9860c39ce61ad2a1a5e186065b2e2d43a4ed5f55b2c62ee5fc665811813a430cef286b281863bccea921523745c99d6857731a644c585a977302c3aba072b1637423cc16040e51826d9da61c6a95d2cd6d1931663165dcc317716323c749de0e92dc618265991f260859996d286ea86b086acd197733e50cc58d1b1e1ab5fcd197758cc39861b62ee5b8375776855d5a53b))
(br 174
(br 157
(br 195
(k 7 15 0x2ee60c6649bac61962e4e50b33646486d8b93a5990a91b23246da6e1d24dcd50c90c9444b2aa6c48137675a10f1332c1ac6332c4b2e0b305db12619914dc6a8f116962d7b06ca22352e28e0999354382ccb12b68c4824659996324f10f116e6a8ceaa61e2346d39c32a6e08498b309354ce909b1b62ec5a46a986c5abe05cb12bd8444d91926a41cad3b121aa625995b41aac586a8f130c62cc91891aa0f5354c30c3325995a543)
(k 9 16 0x312312b486a9435b4192c09850c35b59b0e706eb4259437464b125d8db06497628cf762c1ce5846193a1b230cb90cb3c444c658bb3542ec3c44e98664af60c4ada60d8b0c09ca1926041ca4c8e9564f10c6b5e644d518116637a61b16bd8354c92dacc836d950ec9596bd813425c86bcb95ec18156474972c1b4e34260d9915935a654d0861af60e769d813c56365c68ce1999316cf8ad9931a758cd281aace9860af1b12dd632ae62d6565c2aeb295b6241866c8d5312186d086242ecaf32e58cc316664af69b8d09690db0c32ed8b07499d6145b58b0648d962c6a99b19d68d69664614b698d3161aabd9ca2f665d6357c2dc5d83ac7d3240eb624c92d4444c48d530c354c49960c926ea485d8b70bb3bd610d49692ed8b3061dead8d398b65c2a62edd30c36fccb854b06246adb12e786c86e8c34dc4dcd51d3326156192ceb06b085b8c362caf1a91a765c1a94dd975241529b8f16840b965daf1a11929bb0219d5ec60cef585630d905b9566a8518b30a92ac2a42cc9b2e45f8598c1b4e65c9b8c1b165b9b60b90c497259b4e3547459d0b3584cb3946bcc58c98394b909b36523624364f10779921b6ce86d86c96ec5ac216948cb19aa54cf7054cab0a916a1525783e8bb32e4e9d63b4c919d04e96e599ca0599525c8274a91767482dc598269d23123a4a12e42e4a917e728274a90a93dcc936c57c72c3c85db2e33ac985a8af58cb70578f227458c5596a326cb9de6a8598db17664caf96d099123624275112a465c3dd8918956c56d633265b844597254d966577))
(br 97
(br 78
(k 8 13 0x66c62c62d8918b1c55f06ca82584c5b0632a2dec4aa61b2c395f2f6c19570cb222b786b56f5245d888b2ebb8c38af8cfa862ee69a822de3123544a86cb3aaf96e54c5c8dd1ad36423cd50d52ed892a6292bba460ccade91834d772dea08bbb0631262d53444f50ab9aa1a13559d1992fe62c39d77034d5f3067a96e36d410c5abe9195344c65c132ceabe6845858324654c39c36460cbb9cecb86759734c354739a157c1b2c19b650d4158c634779950ef65c3bd890b3b1a65d430e998373d5f18918b2dcaf85e9a62a673865c8f3bc5ed437240b73751117a32455c889b20b498d32a389ea6a92a1a63bc738c92ac2345b85b9ea36c364bb89b33254ce71de0bd1744c9a6143364779e20d32644d9921b217765c2bc8f3bc634c1a860a757c57ca132e3bc8d15f2ee33e7798534cd567559)
(k 9 18 0x1de0b9156b785caa66985e8a119e768509ba0a989534cc90c93ac7382467795334c444699d626e1425c9b62a67397a19933c0a136c60ce754c731492a69b8cc8b1999444b90ce85c8b34456331ced2a423c5c815e558174c912a63891932445991111e457c55d533248f047a225c9a632c679ea1772bc61c187605bf54caf8b19535dc3d46645ca223256f177584d319677850458d71156889532c27380ba5c9610889525b59933c649da5a85642f4499a65dc55caf09195eb18444932da06a56524d6323c58d772d4ef35439c5245242a4cb1c4bd1232d45c855cb91ce17265ac233aac8389613245649915915915e778b1a860af143285593d4565570c397ab48578f52ae649aa7882dacc8d330e5655315358c36c2e84a8b30b51872341523e9661524aac688972064adaa98b88c92c6af857d6348c1c46a97114367458c9b564f115337461c22caf845aa65dc57952047ac6888712a65849b91a1162c2579630469636355950c2be4596e0ac92a538174a912a5c9a6758b1833a4a8af56454c9934c2cc4f9592a6a184a9430ce94e69a4614211e27c9926c2a617291b1254857854ac622cb73d4d9))
(br 122
(k 9 15 0x332c49431992de698b49aa0b52dcd95942ce5bcd31363165b94350467424c4d8b322650cd95640c73646aaca15e18eb186c8d550c77a8213f2dc7886c93aac8cf8ac8d92d46c8af1aacc856563274b724c27eac863aca4f82866795e55b060b519633a2bc675633644dcdd2dc282564ab05bb3a2b2445895bc172364444b52dc264c9664d3042ab203648134c911970d358c5993a5b9aa1372dc6a93e0d962459d6d0910af364b718b09516a6384aade2ac0fa488b3354d333d770d305bb162f49d02e269a221a6c496a5c8b8999196548658993c413a598ab0af3bc564d316e6a9ce16a2ec32465972306638d50bb05b8fa6593a3320cb274d90f116a678c70cf16e31cd52cc16e6c85d9921766a85998e9f85d82ce5db12176ce8cb60c1d65b89b50c3646a84f99639cb30ce98e3c4664d534e49b0e18e16f36413a6c98e5b8e70b3059859ade4e96e65833a6c8b51aa5999eb183328897216632e13a53b1631c37688821d9b624a19b15bcb709104096e4e8cd90e6a82544898e14e6a84896716a5c99e2ce172a196324cd357c2de2de5b8b936409f57c2ccb7364cb04eb1216e659aa17232c649de1655bc5584f972055ab2a19aa15e3642e4b56243c46a96357ccf15f0a959c6346eade099664624ceade1935bc64d992ad77061cb7977664624c088f62cb55942b24a89912209512253abe122bb84c8b36246242bc2b89367c67d5f0c5ab25a4c4aee09556481274d534d230b30ab0ab354274bd08f10a2f4a90b7b1231223ccc93217721c2b6cc93231655a223025fc932d4d31ba0b927cd90af9b22865c86c8b51dac48a196d1a6ac99e0ef0ab34d591112a4c70ef19e0b51b2c4859ada30ea19ee1662be67ac633a62c33cb3042ae26a4cc8ce9576041562e871073265890cf18121c624ab5dcb504d88f2dec48c4aee2221c5712a4d332553)
(br 137
(k 9 13 0x2ee57c30ebb8ed1773940e536ca91dab7b122a6c08afaf61b61da394bf18e17a698738afaae6a8ac8a90bb0f132c67abe365373947391e1ca558c7624234d51991aa5b942e08c49770cf2da2da6daa61b11894dcbd0b53b44dca98ab39434cc49aab28678625991e2bb92318957cb0a92156132788bf98954c6a96139cb30bf98336c5bcbd98333c738c49492ca39cabaee0d35bd23157187595536bc36c57cb70a733c66cc18c4aa6c083b4698af9cac48af9aa64d65036cbb14eaf8d30bb5dd570d90b335432e549b608b57c5a8af93a18357d632dc2e45599e0cf57c354a7053abe5c8cbaae266bb9a673b1604d8488691324e8a936c2a4a48b188b564f12f42fc6787886d9525e8c496a768698b515f2b2789aa312166a98284db0b51591aa5099633d5f0db16f48c2f55f0478d52442f49913aac9a63420bf54d892a4e50bb86a96139cb72a63522dc2dd9557c39c678274b319e6984e8e72dd590d304c9a6598a99526989908f26c508a919e32c5dabe2c24dc9f86aabe5b9b60995dc3c57b09b62434c67abe2dd233659d)
(br 117
(k 9 15 0x4e9920bdb3a9b83653765c4446e8319b232d6f0c9196b0ac62c61220fecb8674b2b2647ade11e6044aac2698cb81fcd94dc594648d91962b2cbade598729ad1762de177665112824e833256d112e26c86cb025c8274d919d32cc0ac2c186c85c96619d60c4e99233a2e4cb0df8a762cd1865cb950c5dd630d9172c18524888bd17269943274c188509d58c5a992332396a1869b4635ab18c396360cd90b3159674cb5bcb70f12c60d93c58324d5f02ccd911134c37469ab25e82be5b4bb9666c8b697e4f82e428c24cb691e11e21d812d426c21d812a4d30f712634cb30f727cc954c2c203eb165649d2dcd90c0a2232cb50f115932cbd0a19832c6ac8418af857b06a189306f136598d398358d1109316630ea18b88a1b0ec196e0a92cccb2e4584dd049966a98cd85399b08119b23459c93664b9056d773656115b54cd339c30e58caca6e54c2a6ab85989f444b90444469665c9da0b92dc2225cabe508dd05cabe34c26e5096e1632dc8d0910b326c4b97a1972cc5c92a166172af89b1a607f2e458c7b9365e8bb0f71a65b8fa6c816e5f8b32842daa998b1021462cc50ade5e8624a1159604ab972728302c1a7e34cb18699630ccac633269972bb8c18479a61ce27e126b18d3444ab972af9370d30afae22aeb691e1ce325890c90f762424c7b9a6312b6b02a9834c674a497e1a65c91e1722ccc59ce11e9b87b9832ed412a4292748d917709b16658cb71a6112af97a189364739720a10b3564654ac9d25e8508d32a457c62cc1ab25b8508a995264888834c34d1123d8b0bf983444b31572be32e889d25c8de31616ec182ccd91972e4444bb0d3325770d3192a9827cb30e92e4648bb57c7d274db)
(k 9 13 0x19736c91891aee2eec08c196d54c3a55f0a0b4e0d0abecbae21662be6db06282585772a6604e717703395234cd38932cc62d5f2a61a72a4c3b066c8cb39c1366c8d30b30a9977112478cc9667687d2a4db0bb9a60fa6d9433bc33c6d85b97b1dec187385b9a633c584d399936d771a10b55c55f15f54ce94443c41c3214b3355575ed4318e2867893733c1933c4cf27c59c59d432ac5fcb706caf6364b31ba738c71960b7354658c92ac0deb3878a8667b0632660c62431c7b8d3675331833c42dcb189995618e2acb8b26326cd8ceb06cc85b8ef055b2667a6ebb81aabbac61aa3c56748c10aa18e91360e965c9f8698b71f4db0e92ec2eebd9d25b8d307d0913a47687958b2ce72b12132306749533bd811812ce65abe65a6659c26c5b9660851666ca860b35fd530b31b6b18cd8cdb1662458ccdafe5dc5fd5334c2c6728d303eb126cb02738a98a99362a6bb873a862ee099254e709554cd355c3542acb89810912141fc23571364e90234bb1662e214e599a61664d86d93a1364a9b2738678db3b5112e559))))))
(br 180
(br 153
(k 8 14 0x18f16ebb81aab19b261856d1305bb0632e1e2ceb1eb18cc9895dc364b18c362ce71130d9306b1839478a263065dc1ce54986b1839c6e9527aafa2261ceb18548739e20c930cd90f12fa7aaeedaa9a1e237465cd930231258d8f07a8ef18d6258f5bc4fcc7861ade5b8728d30e9085394af1ea074972136c59b26743646e8399ca07331ce92bcb713e1aa13a2de6c9a6374664f130d771432f66a9763741026a8dd2bc728354bd3c4274d904a8613d4c102757734c274b70d51e2c7a260612ac364374bb2747898633665c364372a1b2e32ec586e5976bd830c1b66625671890d359d8f07498b2dc624d35dcb939d59)
(br 160
(k 9 15 0xab050cab354910399ce62cc98c7ade069ace658a59ceb183dcb732636c65a765c831c6aab22c439c6983e9965c95e2c22b40e673972172658b797a758b796e30cc49ce2f4b936c2c2599961ca3a4c70658b791336cb7186cb85bcb3394cb0cb2f43d4749761d66187a98eaf89d91318636a674675973127a9aa0ac9ce578f50bb30d430748579ceac839cd56646cd992be332bb993354f50e72be5dcb90d2aeeb08bb95f31e31e5dc39c30cf557cbb62c3ac1aabb9eab79a64e8638224b10b131e7a87a9632e4ac99e0bd63c779590c359c234b90ad0afa763f827d5f19e4696665832c5e84e966126234bb3d43bc565432bc57d1309109d224c3354f116d0564af1d630cbd50c2bc5e9a626c12230c7a9aa5b844c7a8de98d2bcd52345641ce69a262b26187886998e11a6a9ea4a832c9b073ab25785bd5905eab2c59d60acb165b95f44c694b78f130c3542de2c96e1aa6185bb127a93a1f59913a2f425ca59ca5342dc851d20618b36654319912e5b8cc86db26699aa1b357c39d6331e286ac96d3c464cc19130b3226c79632ee166b6ac21b632e5b4b70bb32e1cac4ab2b786cc618cf1b66982148926c6344e93e30a6348d0b8ade3a6c989f2dc6cda537ac59726c8286174c48d96645c4e92e44ec1a64e97a3646385e88994b2c633ce70d2abe1d2b198f3646953b2e58b0c70599967385c8899b2c78cf0ce9b2618559671b21965e8534d930c638534c333c6f0af98650c31e6185c8cb39d630bb4ec3651324cf106d86d8bb1866c8bd1967598f5bca9)
(br 97
(k 9 16 0x9d624b2826d7f157354704e4b121eaceabe17d57d6115f58c19955c7898b3069d96332e0db55d6f0970e730436c324eb0c13d4bb1610b974cd90e2aaeb786098b192788788d96755f23c2c6ce8c78c7a761633c57753467416ebda76b08cc8548648f52ec2b5a51e2c58694f509d3c59d57c0d96755f5bc13ac48c4b3619d57c78b1e372176c4aee302a686aacaab8fa0c5a76ab96333e60cb786987a9520b79a62ecf53047884e8c139c31a624f507962cd918b0f567c738b69b2758c48c4b32176c5860afa9d85c4932fa1e267ac6afa8631e0beb523493a1f462423ca1957304f516709d1ea479430fa5c87786d9d6488478b931612a0fa538b9354639b20ceaee38ac585e8d9122b6abeb785f4c12de585811431db62472464ace58cb697734c2e4db0b939c55d815f41a957c7a93ac58739562c657cc70675c557cc49435bca90a9166234b383e89d3242be7796d1524985c4c115a30a4e8c28592342bc911432be5e86e58d5b4d51ce2ae09371464abe584b882a446af657c2a5433025b54d364f161c62c234b907c9b2d4857cc13d43bc389e22263d457d3b1a9534a90930cf0f531ca90a9365631630ef55d810b2ade3c42cc3c48f6cc1ea5f4f51b2ed87a8bd3c41b6c29d6afb162c216278a762fab187c96f17a2e212ab79b215f29a639521521625e86aae278bda02c47d534f12c2305811542e27896f0f15245bd57019ec782b56724c58c6ca46549e2a6b7a0c72de584d90ab12f15e7895206f2a42c27c91e2ac6398203a83a9f2af9821f2a6972d28c48182549a51e2685630524548d2d48f944c0d344ce70e758c6c9723420d2608548712c41babe9f21f26a86099f152c49eaaf860d632fa152788789d6a6867423cbb57cd285baf619923d890971522be789662462dc57cdb62c3126c8e750d3b275b1)
(k 6 11 0xc196f2ae3ca674c5862c7d2465d8499a6478cf98b2ccf538a5f4c4873a26e0891b16b68738f52e55f28629a032db35b49f16f2dc2dd8b57c62c6cd4339ceb0dd156143364b915f0e750cd515f62d3b))))
(br 120
(br 182
(k 8 16 0x648d91d64ec61864aae2de266a694b19557c2eea596f50433c738eb276199585950679da6c5491ab0a4afeb18d56f4e48cf63c4ed8d2dea083b56f0b95055915305c952564e74cde513b13b5243ac9da9a0eb18e9f873ac6afb0e1710535712a5b91b266411aa6961525631612b2364a4ade0d90e718e49ac60ba584cf26c2de6055329ae09865985041ceb1872aa6dc833c85182b895256417a614d2ab22b26c91a0d95845c4d51b12a599055cb933c54c67992171714d896136455cb095f0c94ed991a53324cd5926d8b1b9266654c398d0d51a72de69437a34a61952b1b720c31ce5486187a99e2c6739721262a4d96c54116f26655c6558d56461c3b499ab26c5990768c354d8159c1412ae093136b1ae25c8a68c32a4ac99e0c3276cc899ab26a85a89db4a33cc90a90a930c5e9990b18bb16330c935c46495936543)
(k 9 15 0x2b6b797115b534ab830c739776040b930d8d0b133ab88e719e614c32eec0a9ab1831e6154d1815dd632fa5bc246b1ae2a482e2658b899e4ec5c4a6986b1a820c33065dc9dac2614a68678b91b232c32ceb0a4ac6618e95c430c538cd86199b4ccd513332c58ccf1daac83acb8ab619e32d630ed55c33c648619b23a418633c64ac619276b02a68be95719518f30d6306bcce98639d635c5492a448c30d571715345c43b57706596a3b4e724614d364535492e218f15ce730c2923b54d32a67ac6076a26978b1a464ec55cc35843b40cf58c609da6182e26c98699ab24daf61662de1d64a86593b395610b79d6c28caafa33a62d91032d1361458cc31851a958da50f5346be844c58ceb6145f5a5655490428b52cc33ca48679b27a8428d91aa89865865b0e3042cd633ac152d596330c32c8985c9d6172618b19eac6ae227e19e7686099530c58d8d0c6860da5675635055902b4c3674748c2b2a0d544c7a865875ac61d6ca8f52d42a458c7a9822c66a986b88598738cb44c192758cb6549d8ab986b085bcc306199e31ced0618c73b5bf564296b08b7b1a6146356316333aaca82ccabe1632b26a8ca99218e3022c6b895930c6cc5257d0c31aab88ca861b025c4c90bd1aa324618e55659d1f413e2de61c654c3ac66199239c17a55cc31772de5f4b89ea33255d3b3548f1631d6564564c73a4ef0c32825f4161504b303d451a823b4cf0678ed2665c9ceb886656107a97216a598bd0e71a9172c795235425c1b43c8e711e499b23257130d631711711b2619d62fa352166bdac69d82f62e4b34cc67831a5ecbd0d51b2cca666194156543))
(br 114
(k 9 16 0x18102dd61312af97716139c1265ba5e0d3605533ac5842fc5cb122a6312b2831d8952419ec78a5584664d51f43545f8c712334c8f18115f594a144c584b19810c0b3a65a762be66457c594d30b35b56f1651612cab78be96118eb6b4a036d77534a9ac2b185bd891a7534978919de54cb958c44ca9856d631135bd7734c59491adac0826cb18558fe1ce5b9b630265a762a65842ca5dcb71632ca738be9611776255f0be9a6a99d62a61a6af8b098139c2de69956898172c0aae9d96a2ca16555c6955f44c2be534e725eb68c0a7618b57ca9ade53b0e0b332c1fc699b215f2ee2922caaf95934cc196e1832dc564a49a6322af8598d95b46245b5b12f42b56536c2b2294b332ceb02a4b95b464d612ca19764c172a99523163165cadac682c26c8a92e42da5b95f16d2e5b15bc1a6cb94312e05bb2e5c95f5bc54b320b75dc7382dcb085297e6d8cb4ec5642c2739a61654dc5956f18b56469d612dc274cb1610d798b2c26cb2226e62d6536ceb0af93b5b45b4e716d3626d8c196f664c68644d90b332d4d0699b616d4ec56d771965b8ad9ceb0972d2ac61b62ee2b673857c54b1ab1972062d8d6cc55972b6a96a08b68595593043622ae4d97ac48528564b6aae4d97e0b2ade142305635644c96e1612dcc483fada0e652c9b2e4504504624b95b4166b6a92548b18625932c64d81cc509725b8c49520e72e54b0a1172b7b3218952c57d6f1892a4cf06085347f2e56d0c4aa6172a68b19774eca90509592da56cb096f2e4b705496f2accf6040932dc24c9b604c73b434a1ce89a9a0d369434c15e199284cb26c172b79a655aee2c60c590a73af6316b786c864d9932c694e7052b320a532c610d3196d295ebb96eac8b795954d33)
(br 108
(br 210
(k 9 15 0x5b5992b25c8c786658b57c1f261aee1123e4caa76565610c317b5953705ba6e584638e7039d616546552f13760caf85c8caac2bb9652d41cc4e8c39610950592a439a222b2609722ca565370c131cc307aaca0e95dd590d38a96443a5592e4cc869cc19772dc65cc1ab29b86756562c7a4c58c75b46acc584c867b1e31e738c334c61d430b325e166c786bc811f2bb8bbb4e62c75cc7b0e34e102c7ada5bac2a0ac61d633c57ce72462da2c6af888aee27c5b4c585cac27384e9632da6da82a5857c32d2f3d4918648a50b18d316150ceb2dc44d230a533cb518732a226ac8b90c599557cac9d653863d610e95644bd9512f62cac85852f34eb18594b35dc34d9b1652b2c196e1722c61d26996e2ec23cbf0478a62ca5b8c18de599b6758292e296e19634c9931238a564c499e7aa82312222b285bb3660cc79232ee30a62425425cf931eb0abe1893acb18528c3ada5dcb1ac23d54106992a67460ab261ade14158c0c72bd7726e0e95dcb92deac8b182649533aac94d30c1862555905b9770bb234214d35642156d163534b939d33)
(br 204
(k 9 16 0x17158cc0889aee16157c60457c97ac6b88ab8b7abebb86485ba6eb28a18d354ceb0b2ac62c6c0a760eb3256d18106594a176678b75c4604990cf2aec482ed5727cf5073ab22b244c75ade31618b6344eadeaf8564af8afada9fa862de62ca18e4abeab82a657cf55c42beb7ac23125bc5bd615b466c5bd5f5ec55c55cb09a6c086dcb09813ad3f1492da35e0e92a5c92deb88b7ac22f6c0ac65ab2a22232a22254b920d3655813622da32a4d8c797732a2b25855f2ec624a904aaca4ecbb8a99616558155c25e48ca995922c6d89529c488b90a723c5649d0a7264d3097ada32ab8963292548ac96e346095375b172da330a5387a972c5831d7118d18ece95928458c648f52b2478c28a92cc565c157c62458c7aae2585435bcc31612da2266cd8930660457d711370d98db2ed131813d5651712a432a6cc44d8f2ee2869d9761891676ccc7aa61a6bbb02ab8b68f509daae5382da9daae1d64f96ac98b08b6aca0d324c24c979522ca5b85c9ce5a85b5b316565d810afb2e60cc358c2ca5b9430cb0f52dc8985b9d6af82ca5babec1863aa614e2e27a9812ee2beb18a515f2865ca462c26d8a98a99a62dc5dcb19950f562d5f0c5abecb96d08b63c29c47a8661adec38ac8d9826cbbb2e31cb764c62c618bb8cbab22ee57d632dc1832dc2dcc33ac31cf562431e31ec49ea32e30d591890db57ceb34d6f19305b8c33ad6f2b2a18b88176c4854d89286529d630d6f2a439c32ceb17715f44cb197219e7aa96a08a085bcc0ac6b8858cbd9672de6182de2ed972dc3e47b87c986c496d19d0bb30cd31933024faee1726045d8c0aee274e75641ce2c67a9a618116a698c09712a42a4b79915b4c354d33)
(k 9 14 0x1890e0b12b685bcf50cf1ce3d452ac62c6b6ae235a5b455cb0875ade2ae18ebd96f1f2ac94e075abee48af94e0a994e698f715f58d6f5c5950eb1771575b4b7b121f22c6ca96d58458c62d5f2a62be5d82be7594a2a648cf55bd7161c5b4725592c216d2b2cbac60678a6b2eb8ac62dac495207aabe54d711532aec48899952da58d610d35656f30c0af39d130f715ebb85b4c30a516162cca8528db166b69593ad6f1711712e4ac865d6f3265b8cb96f34c29465ca6972548b7863d6f2e5430bd1111b92a4d8bd239264cb0ae21aa7cadab1a820931631265b9d609f26c1d2528932a424cd32e43ac738a516e27c730bb16f2dc54cd31532c27391e059d6334d530eb1592a6698ac8a99d67b9635bc6b5616545b42dd6f16555cb08b18f516f34cb68a98e72c2899321774dc48d6f0c934c4f95226c34ce754c4dcb718b5b4b096ac38548c198e29a5c833d53316584d3167316b68595370c109314e33cd3312a996155c31c362a69612e455d375ec1532b24a9a65b42daa9952b79862da34c3dcc196e27c34eac9532267385ecbba9a3666246456d54c2a669989564c34cd81)))
(k 9 16 0x60c8f15b0b75852f0be91e9d823caba769b8c48479613bd531532e4c93ac08f54c23cef3242ae33a2f5533bcc31772e455cb28ada4616f2aee08abb161b926463d8759c2de2eeb391e18723c9902a5332acb313362d890ab05d0872a44a992366428910c91e423c5e932ceaa67a9a60ab32c5e8c3054aae5245582ac2cec495723cf554c222625532e4b09a673816e584a99d66482c65499e284b90ab1926182cd6331ced010e54cd30d324c5297218e126698b7325630bb92f3249d864aa6759d215325c59c2a6355895b5570931432a5710f913b2da5dac225e17d0c7ae2cc9eaaf8bbaa655c6256d2c2b78b68eb1893d44b8cc8d4afa2c2c48a1961332b683554b2de29631658d6f2e4c4ae2d18e92d42c6be85dc9d96d55d891572c6b08618af976b8854d710a51993d4d4abe2eec48c4ada5856f61cac8738b197707ab12b6aa62c6b88156bd9ce54c44c60cbd96739ca99776dc1a61a6619ea37474ade0c2c987a86a8bb8bb9eabe98b1b32da50c8714a12a2e45595e738b709518f34c2749b9ba61976aca661d6172b1823c5cb12ab8a99890a997226c7596a0b79a655cf51572c64ecef0b70e734ceb0d30c92645c8c934c324b79895dd572c66191e15250811e7599234ce968c1d6b28898748db0ab186186759a6a99615bc5dcb2877aa62a66d8e90a9932738c358c192618be9b631e4ed370c4a765c832437e619ea698699d36255355d870b296e0748a11955326c16e5b4db23c04cac66d91e77824c5eac63d4c70312e42de6d8b79572965c8b6847b12a9830d6f2ce2a6a59560b19265c8f531ca93b456c0f534c769860d32ee5586997273ab20c49ce2fe59cce8ceab2152c49ea6982e459c2559d3d42ac7391e3bcd309b374c354d33604c1)))))))
(br 160
(br 162
(br 182
(br 188
(k 9 14 0x1661f4728f106d0bb34cd50f90558f21862acf1344344e10af3948d0758f520434c31c791a44c8658c9aca06126c1262bc61384690e15a433c7398f2765941de4d9963c9ca1ce0f26a84c8d517e31ce53c413b196788bb30c33a63dc92bcd12b4132688ad02b4691756e5691b9184789ca1963d4a68728559a2ba87a9aa6e4b88f21ce15619e78ae23442e90a5c86a8e50d17845d4f107aaea5c410e569ca38a5d4d1171113344729aa0cb1ea6ac9db8a1de394d51c11b93957520c79063cb59ca368594e53540e73c46d16b395c52642043846a9320af205753e42ece483e9f23c44cb3a5a8bb9a71ab54c3956b2763726343696963c1a2b586896e36c788708d123430e58c69bd21a6384f91e22e87a45ac736f4478f118f344ad67431e5ace11b61c27c8d11ca4c839c6719d37239c9d9b632cad9866199636d670d154c9db563c8758519c21ce618739a21ce674cf22c39c688b91b32ee0b917424c8d15ab3873ad6709a616738459cad2d6578698cb13216b6e43b95a72b8a1bd19f394cb30e33e70c34c176cfb7a65865b0e33e6dc7895ec7830ce11b639c214d3021d8f724e50e161d1f0db1c230e72a7604288d67cc39c2ce9c930c6d8639da1863b4cf1c934c52ce49963ac2e4e70b93e433cf10af27639c6d8e119611e39c87395ab534a9)
(br 124
(k 8 13 0x5946ab0e5d4b78c9aee16a23454b1a15216e34c36ca91f42e48d0e5294234489a20ba5a83c8e5354b30bb05d9a6738c319e17f25c469a204796ac99c21123263c85a9761a62349906db2611a4b86988d2ec91354344a502e869aa67382e9c254b3a0d5987197356c79525bc6f0b534d8f2e46a97631e31ed59520cb63d6f0bb31eba85496f176cbb721a6c986d8cf1ab1b6bf99752c1aa3943b65d9a6176548c36cca985c8f505d9a6578d587f17633ccb64d7759c39463ce10b79a62ec618234d533cf505d9b635661a761ca1ea2bcd5594344618b50a734c14e6995216a5d8cf39d8b)
(k 9 14 0x1da33c6a8d3244810c2362b883e863dad2445c4612d42ea5c51f0b795363dc106ccbb63d670bb0592e2385cd62c7908f869aa6b7839d8b31aa59ca31e07d39c2345999eb88659ca7887395315e15362cc3b822961ceb19532cc15a19e599ce2d6578768e55358f0c7ac652ccb0c79911d6658e50578ad33c6acc30db1a65c8cb99673ace34269d8b1ab5dc6cd8f59ca58d898b31ea9822ccf065b1e728d98e561c394e75351f0e719e58c34c54dbd0af5dcb18de9e70659a655b1e708d19332ee186b58b5ac63c587674a96e40da698369ce2d6ae81b4f51ce2ba36c8d3541b46a9ca01f49b31ce52940c72cab38b31b41ea594b30c310a3d5672341ea3c48d6744ec738b3aca1e2ce8fa688738cf09908d534e50e517e15631e30cf132d6708519e59c8f81c4a69ce618a998e76865b3a0c718f59dc50b711a2946d8a59cece9a2548bf8ed14b2761aac6859b2661c3558f2345fcb799330e3e8b89b917119154dab08505495e4682a48534d8f59c296bf8729b630c73872b662fe9d8c987bafe29a72aa61611e4488f12e2c780d276a9a214a947cb96a463c9d85b9ea2761de1de9d9a236c1766a9ce1a27a92212272810a6d8b7344e1036ce731e2359d14d0e629a234cb3941ca659e208f9961a2368b721436c23c932342342fc659122e9c25487082bc34ce7196688eb1ea3c88f8731934ec1663c99638425d8f3946b44091215311f674e1036c8f3853b1963427385b8cb1ce33c62da139439c9d85b8db674d10c313f33a32e4fdb9384674d10cb3958f2a4ad0d593b32e54c65d9b2cc5dc29665966c9859b0e2c60e14cd772a63d49db161633664ccc59532de59829aa99665d456b82c78bb9b90e511a34c70b1e13e32c65db90a963c6ccc79c27386895d3d5670549e21527387b8cb3943725498f3851f2e569)))
(br 112
(br 174
(k 7 14 0x7258b634e0869865d7f0af62dc917f0b1b92cb93ace848b22ac8508564d50d55acf50e0ad69d86aaca1b65ac5958b2444e8991522b6e786a86193a44aee2b6b384c8658af2257f09931661c5ad670af2242257f1c513a5acd3952cbb3a31ab0b322b2382b58428a933c27413a5b8b90ce92a5a85b952699ce4ec2d5653a427470413a13ae79a54cd776740d3266c5b3acb85acbb81ce5b93a2a4e96757f036c61b2eceace58569)
(br 118
(k 6 12 0x2f25c472ade66429a65cb5af25483322d654af25f8215791792a4db05695261a761712f25bcc70ccb6aa98ad2a4488bc93a2de1532757931cdb0a92ce18e2a56f30d1f0689995e4f50c71ca2d565)
(k 9 17 0x950284cf14a578bc96a7c8699a236c2145e4b50852bdb705ab321995dd592f25a5a50d1196a58c98c9ab206164d7934a15e15e658db52d8d1592f2b78bc834d6b0de36c7a423c508b597e2eb7a077b1e5accb0ab08336c678c365c6886891eb48a515b2c6c6b3a548658cb96b1995dcb092a1a67c8a90c723e558b116b2bc1124296e36c9508932c7c826cb111f32c639520892a4c35a463c3947c9995fc1867c991332bb96f1a55858d0428c9b3a2a4d30749612e4db05a4a9674c719d2de618368ceb322a4cb5e412ad28c3ad21f212a16b34d7f5a48516952c12ab0aded693a38232a665591990e0b16b48e9594c881a5691672a663cc98dcad654869ca92d6152689691b42a4349ca13b06563ca90daccaf216f02751f7057f0db59c1cab7b1eb48c594b664112ccb22d68b199534e52c69d6716763c6cd53197326b5952185790890b39632a61672a4b50a99524e94b17430af2cc834c4e92a34424c4787396e2b66956b0db34423c618d12d66cc6f0d128c23c688adad6275c10372c7acefe85b96b1b92c6c7b322ce23dc165ca95a434c428d10b396b2eecc93aacb3a0c21ca1c11d2368c2bc8bcb3231e33ab18d9aa65aca90e95958d2b433c638266558a315ece92a2e47c8ce847cce858d9d65d695fc1d21cf32eceac6e480d365d771c15adc956d8d0ceace392b19716446cc36d671b354c34c39d5b2a665d8f1b533a196d98ceb2eb486358f33ab586f46cd8d33aad89d99f33ab58e095336665dab19b16b63ccb856b3ab4b920db54c36d670c35ac51b6ebc9520c8aee5acb384aae2548392b1b3a594b09713e432e5858f04e8b925412ace9e9085704a90b5b3a266e095abfad2d28528bf97716332cdb52d4d)))
(br 119
(k 9 17 0xd52d4344f90910d13c55907c92213b244619a219658ad216a2d6146619a2bc8689521a62d65843946aaf29d96519d2c25ac1f23459d0d4cb0e52858d234142b598716319956d7713b584284738d1acabf8b29531b10d31866a9ea36c5dd3b62c244ac83e88d5a45a44485791a18e30c564af244d5048ab2508a905496e0354c31a232d992242a5975acb56745ac15eb5aca36c1766d84d83c8a92e4d339c5dd3b3a55d0cb0d318e32c619521690619e2bc9963a47282a4e934cb10ab0d30e92c4af0af284619aa1d25287a93b02e8cb5a4788b88f219630c6991a09a728a95e42c634c6a9ce3229d9d206d92a234619792a4a117f2ea1522d663ccb276bc8fa5ca9a17628c7282fc61861af254827cc30bc8fa549720b963ca336c10a7a8c331ced0578d10c339c3459d2a416f63cc30bb4ec2ecaf0518d3204f50d1674790a90d173c3d46896b704728d231616962cccaea316ac82a432c579a2b481e4489a2acb3a0796740af3459d2a4e68739ca3c9991a210a5c85bce51a42bd9d068b3a54b7a16b1e461ca953579048ab233244aca3e8b19992b25a439c24c4a98634c4ec69952dc8738a99a75e5ab0e72bc186664d516f316699ea0f15a4276b481e5592bcd10d12a59d18b1773165bd5905a912cc9795948f0e506d8cb1863c8728d2bc8368ac9cacc8bc8e52a4a10a90429ce1266d9722dc2b6498db276594bb0b18d31266d97e15e6a8c73a4ad)
(br 105
(br 203
(k 8 13 0x5c8cb0b495a7a85acad1b619647d4d33a16b2bc2d65799d33c499d233a2cea68b48ad29a634b8ac6191534ceab60c799d5a4c695a37219ece8b95356b39ca90e918d1d236cb905c8a92742e54d0e905f2e4ad39c534910a91722d49b0cf1590b5b4a2d6c9b7a2d458cc9aca7395e19e5345b84e9723445a8ad3d4850539564696923d6b5ac8f5644185a48f2ad770479864985a5772dc254568b916a679ea16533c5ac6795e15e5b9d229a594619b617209d6cd670b2ad65798b16730c594bc94d26c6cd7f074afe2d6c6ab615a5346cc9999320d7739cbb16f0b49ea30c7285587343d474b3a559aaac82e55933c3543d4b90af3a47296ebb8b492a112488990992d4674d11672e4f51ca1362ca2d4af3a56b11f36c1a762c2bd935dcad82d5a71522b25cac604a8f22d45dc913544c8e51693445a4a90b52e56b39d5d)
(k 9 16 0x29a0af1965c58f1f42fe5dce929ace8b396b074b3ab48b58a9b921cead8a6acebc95a2d22b62f2b38bcad62b6b49592b4664ac8bbad22ce56d6b152ce839d532d6c6b262fe1262bce71863266dace2ceac859cad59444c568568cf26d5b63c2b2b39931b6156adaee199175332d0ace5fc6755b0738eda9ac78f55e415a2745c9cec6863cccbb6332c59875956b2ec0b73ac3951f2b46580f2bc9592d2569eab783559d02ac26ce70892bc9d674b29d215e2ca7489319631616abf96539c7d1991225a4448665772de54c62d6b274664b503c9322d6ce9a2085274b93d55d0912de2b4214b79721ea5a8a9058d7f054af25fd6739cb7b4e10a2a435468aca6d87c94d15a2ce5a96f0c30b3afe56c30d6f2ec9d0ad16536c0b933cad3a42feb28a6ace5c45fd6939c8519d074ace58cada9a54b1e0429d21221022dc9d15a7a87a9866a821449042a9a575693321f23d4912e439cc785b9765a815e5b8408b739ce911f36ca915d1b60994ccad9ce634569a2bb82d415215233c892bd9d05aacac79d232c0bb1f45a85495e274e909515e244d50b49d22f22bca92b4132ae85495a688a68ad13a5c9ce048aca5a4ad06ab16ae856c4c93a1325a8469a22b25a4ad6742b5793d56b6942ac6883d59d0b5594674e95ac24cc31b631a738595bf07397f2ee36d530e759d1f2b6c986756b16b3a413a2b4f51d65b85c4b91a26d84e85c95a738b48d68d69d22f26895a0952742745a9f212a56b3a1f23a456b1ac990a15b12647c9d0b5824ce72d674af2126ce95a2c61f2ce97107cb3ab5b1a1ca47c26cbb8af3a54d2a40af0ee7485685d3d43d4b70b72b261aee0b2b160c35dc43ace2dc5dd7907c8d16757f3d4594e95ac1d2bb96536c47cac9772d609b6755b0b49652545e4811690e96b46d1692a4ad05cab22b256965634e72edb3))
(k 9 16 0x1b606daba3dc7d0f9534564ad354344ed08f85796333c2bcc73a415a5c9ce16b2b4d115b14d2f2b18b195a769521a21a2172569ce12a2442682695e1725347b8fa1593d48d3547582b4a93b4850ad0ad3a43ac8d0cf3b4b505195e2b20ad3b45ca761d28f9b62d658ce711f1ce6187a87b87a892ac8890f53e41cc5d85d95e15eae9d26a8354f51726593a0f72e44e8ad09995e2bab18ae93a244590f7224f50559ee5c82bc659ee2ecf91632ba6187b9b66a86a87c8d52ba344b504a9563442b4bb186579ce18e18e1e4d116a7686a833c528f25d8529b60a115e2b56523e6382d64d98e5a9d2051a76b29772d6326ad82f22cce713b36c9758c39c5784eca132c8f83a49b0e92bd655742e48f8b1996b79ca07d1ab15e58d8f5348f95d1632f22bd9d16b05a4c30c35e46f674529a21ab17147ccc8a6ac6678c73b42bc2c6b58578b58af58c2bc9363c8f99e748284a318f2cc4985e54d2d216e5ac26ca12b4ae996196689ca07d0d596b44c26c63cb358c61a9a1676d427c7d0c35e4ed11316630cb495a6783e8bc9da1660deb495a6883e89d0f137a0c3675792b42d25e4f12d63954d32ce714d23e17926ca69962f21795a4b8a9a11a53472b1a574b905734411f1f54d14d5e42c6535792b4ed14d2ce136b185a44f8b3963644b939c1265ca3e2ba2d6bca7629a529d21795ac30d690e957432d63674db2a597)))))
(br 120
(br 182
(br 101
(k 9 17 0x30c116738b09862ad691871563ad6f0bd17133a171634b31bd59cc358c1de68855a92ba8618d99670b3ac65759d2b6c1825c54986af860d672be4f85684597a2a456c58db32e4e7183186558b188f8c557439465d635fd3b17531a3662ce6842b95e2ccce8a365cc30d90af2a425ce760c9d86199eb182acb0986b785c8c50610e55fc356af845aced99630d52bc67bbe2acb7ad2c78de2261d63d4c18c38a4aea17552cb3a2618ab1b667385e4f52ac5fcc38598c558caea762f267839c62ac64ccb788993b156b4b1e40844d4b30e66c3ad832b633a33a59d8358c2d2c382f4eb17217a61aea44c31459ac6af8b49871a72beb1a7616359c65c1e4cb9862ea5d8b4a26af8b1a7617557cad875a962964d85a5672be898598eb58c2e2b19861525c9ced9838217a7598957d752b617a1ce33c33c8d2cc6246c8b93146e454867b7ab3ac6061d5f44c6ac61cbaabe6193b2b60c365c89ac6efad2c7926186186af85e4c35247ccc9a261ea624a4aba1ea39c116de986998ef8e4abe5fc26c2eabc9266285e8e704dafe314c36742a4725790a9314cf58d6b0bd0ad33a2de5748d2cc11a5bcb363c394b7855aea0ad5d4a5875adea4af215d2e44da3e2ba3dc728678ae91a5796f59d59)
(br 222
(k 9 16 0xb931c5a49d83caf217a6182fc5da7608b2f4c307915a57ab22ba31eb48812e2449aa1ea0bb2bc5f8b34ec1469d8b327c27e9d8c70459de0b58ba31ea99deba9ea18e579560b53d43d4b30b32945a4599632b2578a183f9562b4b90b198f54cb4a26738c197715306b58cc18225b35a4b78a195a5a48b11a1ea2f4a49462ec1ac739522eb1e08d5242a4e70912f4ed0c6aa61522e45246b0348e717457912b18a4aea528c19772de2bd591530892e429c8d1762a457ad6619a20b33ac2cd3b01fd532cc9f07d03e8a52a42e444936c482f49b5d413636852952a68489aa18f2a6534a9187524ae82a4d5ac65757117415eb4827d4d2d2c384789b15eb18b1aba5bc8d30c2ec63cb39872cc2f4c30bd2ce578b185c5632e46855d0855a4a91131763f82f45a8920faa688526ce73645745e8c7ae211a2ee5acc197a2866881fcb32e42eac7936ac863cb505a90224c8d0591632d25d58f1025e8aead60e2296c494d0b3136b185eaea529ea2a60b552450cbd5d45dc59d975741a422cbd1eab7828c0e2688d51722f49116ac782cc91234364166c79ce2f4294af0b332e4995231665d6b0bd26d6330ccf)
(br 123
(k 6 11 0x314c715914a3142ee6893e5982ea7a9662ea5288d2cd590d12b22bc564a528c2b6c793667850cb385cac66782bccf1366c8d524cb5829415242972678448af18a6a95617e18f5a43555d2ed3b)
(k 9 14 0x39c18d5c56307d574b90a505c966b4ac6c6852aea619ce214294738b319e2acf5059ac69d8b5885085294af34414a2ec15249972738294b1966678b48535a52ba11ac6ac65bcba9862fcd90619662b45f8469766a859c57c1cec7aa62bdab5a4ae8bba961865dc39c67a961dac78936ac63ccf23e1ab30d6754c2ec3d4678d930c31461a26afaea15f31e738eb2769f8bb39cc3abe59859a762fc574ba98654c2d2c393f0af5745e4b39535d4d10af9b26389f95d15e6a8a9864d672bc59cc333e1527c3722e4a4a7e3524cca496161cc694b1ab30eb7857d531ca5ac314a199d63c2e4364c35c463c9d9832be2c2354c30c332eb5b4a1712e4112b89491892a43156b30ccf58c2bc52c3ac89abe60c3653b4fcb78498ed58c186b1ad6d886245d04d2642e4ed0ed32ea48c48738d519e44839cc32646a47a9722c66c8cba92b5aba0d98244487a87d0294b31f4d906897258d8f15d2258901f49b36472867893165c907d05e96b31e205f5365790bb96b3641b2bc99739c638a19a20fe67a92ba96a30e1aa39ce49494fc2e4e50e530ec68638152ce8f3ae26c89d98f1b268986306172498c78bd1a2312b89867385c830db939c499ced0b06a69862be638b597e6c8ce96f5245c4ceaf2d28214b9052b1a1260f65496a618d294667ac619e44c1b2899ce1aa54966b89ce2e2678d097a32ea4ac60c517a738bf18e2766aa7e2c63064f8629ce29a58cc29aac38b1ade395b10619ce342186d4b3a3427a8d48d4b2e0e5625a14ec6c858d6f52439460c729cd62460d9d1aaacaba0933ac1467a99e2ba564a4875af23881f42d4c30c30f6214bd3647282f4c31726793618905d9ceac8bd62ca48689491aace86a85e8b9345793bc0b3116618d504b8fa24c3f97a1a22c65e85d9020ba499ce18654c9f3643d45c84f8e71862f4d95e4c55d5a7))))
(br 174
(k 9 15 0x44c2e444d9557c61d3b1772be2be488cb15f2c61636a4312b18b19953649167409b39c915dcc30619b20c5244e73ac2d2688628b19a2364910ce9220816a4624b092262aee9d8898c586295f44ce715f30eb182cce718632d770c3ad2316bb8a69892c2196bb98a9d8c197747cb90a18cf0c3314d914d2ea5c8b7b5205d2445797a2c63a89313a5c8b19672641744e912c4867d6735262c2259d5a43643f8519de1b22e43c98a2be40aee7ab422ee54cb18cb98d5fc1f41f4bb96305d2444c97a2759d1df0bab2e8996317f254c185bda930c2ec70cba96609d634cb98631a65d630c30bd3ad836755f0bab160599222759d60c19eceacea186383065d93e2a650cab0ab33a33abb8b1afe2bcc33441832f59d172658132618a767454c3d4a5b0650cab354ef564176a19830ce9222644e8ce97a618578bd26c28631a2a4cf684c18acb2e34265da967462986b18a19721362a4628c70a49a2314ab17e32e1332d4deb3a61865d492ce65a260bd07795e689562fc3646a97618933a3e9961431de314ab17e1a25d8b18c99631f4cb6a4176d08d0b0e15e33acc96330ecb98330c0d16758d196ac865cab1860bb16a7398a32cb94ec15e6785c873976628a18cf18618a18a618cf65c65ccb0c318a2d25d8cf16332d8968c2ec61abe1562bd7705aabe2acc70689563142ecb514e1565785d8af16a618bb996186639de19e15b19e5e99608b30cd926cf55ac33c08d15268a926191f15902cd9d2a432eb198750cc31633521522fed4963122c498a7385dcc519d2c2689834eced)
(br 166
(k 8 14 0xaf2d261c2be6c87398aba850c2ad7930eb58b5ae2143312baace0408c55e575312af833d431b32d619ea192630eaf98f5a4364c531265c6cd835d4999872d25ad773d40ba33c2a45c4e719e6c81a724cc539ceb2cc39c3bc39c6798a19e549721ce33c9b32c2e254862a5e5ac31e599ce578a48679495d418ea4b1219e19e0e719ec7b1258867972315713d437a5a4c68da167624d285cb1a54819e73ad6294629a53646f4cb2a59d1a558418f5a4b10d59b21b26794a34a50c6d5672e467460d672a42a4224a50892e45d4cb65d7117f1ab5c46f5971ab32ec48152294d963da51435d54930d630baabe1692d6548baabe1ab5a4a582958d0cb5c56305cae2ba98a738548af31c5e457d693126aa260c6986354658c698a312ce8528c5172b0ac65e460c60c5ad7963c63d771492f26cc172bc98ac38628c30c53d40a9314b932d7f5a53b)
(br 186
(k 9 19 0x1d2628689720af9022f2a499631cf502055f32ceb073a92177524d130cad024c52881365430d29b2af83d5433543ac2e5131861864d9961d61861866a84989f32c5905ac499b25a4f5172c28a50ca9d24098a4e836450cd514930c9d0ab0d1156618cb0a19ce3f8a48778793459d2b5591532265ac65cc58caaf2b185e4cb0b91532d63499e7a8366e691f5245ad7915361433d8b31aac85c831e538936cd132ee34e75839d970936cc3ac8b11e6189b1263a45c8d0af2d38679ee19d5a4c497932d630b952c172b1ad6628498b48bf8c7af2758b497967595075aa6bb81d6ce966ac85659d075b3abcac60a713e73822cb919d564cb0cb2ed130b539262465465ad21b22d63eaf22f2ac8bc8e261abe2a607d122b48b2292b18e91631865c8619d60eb2045248f0a495637a2e5791f42ad8b0688b2ce8e9564ef0738bb33a2ac2cc3dd9d33d5908b09b25c518bb0bb2a660c6bc1759718f5bc312b798f245636f45a9860c36f58b058cc33445ac58cf733c33d8b0f7564344b53d4364ac9d6a197a0d15245c8eb0cf26c31c2f45c9a2ac8688ac99eaf817a0912cd1339cb9039cb974563314ed)
(k 9 18 0xc53ac2345ac5a454c679b2469eace8ce8cab123145a4cb0738b499ec48d53d4bd0cb1aa1ce32a498a53acad0af96f5a45ac54c4996b5a4b782756957cf530c296cc8a5b7a61c3ad6f5dc1cead93f0cb8b397a73a96356a99612d60a59aaccabe0c508d354274cb675690c70b498a2a4e719633aaf95a8989f8cca267686653313f3bc5dc3bd9952c5dc9fb4a19d2f42b45e9deb486382b59d52c30d6957d590a50a55dc394779432beac82f2c4ab2312b08738ccab2af9720af2b26c85798a75863c5d99639c6182b58f2c268861872ac2b58da84eac2629726f53b15f2a6bb8628bcabe1cead8b095331e57c1a2e2af262d3b6541b230e658af23432a348af82e98a5c93a8982e5970f75fc50da90d106593a2bc468f72f59d19d17256813aceabe5fcc78afb2ec2ab2b48bb8314e756c1a25c8cb56413a39d5919661a661b22beacade3120d12256113218a74868875833d9d30d7136463c63ca50c494ab0979654674b587494a234294ce8a19521bd6748d62431ed498b5a450c234d1143314286688c52e2c4ac234839c9d98633c314cb0e70d923419e46ad632e5acbd15a49850d611de2c262b4236a3a4235612941ceb08bd3b40bd50d710d1136312694c51deb0b1e5c86198b2f20d930d9d19e2f26581ee5e9b232c57ccf26c1aa344c319d32cef073b2e63c63cbd50d5958d8d)))))
(br 114
(br 157
(k 9 14 0x664ca86aada326326584b696650c548c48a93262e4b0856d93355796340532dc599b26345996d3645e4599b6b08b085caf26585dcbfac25e49d3320b76342f4c68bf1665e4db4dc142b28c6af231a6d86da9a16e5996d355a51a535a1872eeda9aa53429adb9930bfa9ad29955843842149d12a708d158434a57cb32864e8a1b26b097215a286dbb32c684b8689521b72e45fa9a6146359354c0399723844d9ce36d8d2cac58658ab0d697a2cd53059922b0836c6a8cb1e43646583e8f2b08a98e11a5326b09ce1b60e673b160732ac658b3344b95b5690b90bf18d073614b096d1d26a95608f8e92dc2d68f97ec98508429726a9b61b6518af8d515f2c25c96616d0bf36c51b062da5995f2c2c5a7e1425ac2dc60c61d4326e21c599560b93325b946688bd024cb90932cceb0b30b1977306759725b8508b32fcd90c196d30e65c326498c59852da65d8318d50d6b16b5dcab35417a4dc5b55326c27462cbd26e598a99371372dca10bd26e5484d95616e6a826c4896e142c48a90a11527097e185284584c28b33164d8c49521ee2ee3fb2e3063dc61d891833845ad9715b58c1ccb32dc2cd5f0731eeb69726d8c28cb95b1f45b4284c2963664b90af1852e43e85cada6a860d1f58416e1fcb9177584b332d5d)
(br 117
(k 9 17 0xa48b7a5e2925b8c192f5942cc5b5830c69425b459a5e29a5b4ac8d2abe15f6354b2ba1675d4c695d66456c2dd2f0b357d6f2e42e4312ae96d1f45285bc3f97257cb315f59d6132c15f0fe61ca72e42f4b30adaba5bc4dd772de318c3b066cc60d5f18b5b5630c1ac65bc5bcb19b35dc1fcae9613165bd5f058db32e4b788f5b4b31832be30eb08c3b1663c0b95b55f5bd432dc0b7584b4a9a09d3161725e96eba8b79611612cc2dc2cd5f62c32c5985f85994a4785b972b185c8ba8b0ac6163294caade5ba86c681ed430e632c1725b82e4b75bcb316f2fd6d4bc0e139cb90d3ac657434eb18c4b06b08c1ab25b816e16697b4e5cada163694cc94b2ba5855f24c29c274a695d24c24c2da499665e8bf54cd9047ac60d9972539610b92ba3f95b57c35ac88d0985734b2815a47b9261cadaeeb7827e23da52ba5c92614d31a24cb10bf13624cbd54c634a687d2da2ea2ea499690d2b0eb18ba9592c6d98b0ab65c86fd6157430e634a716d2c6322ba8a96acad95d54c29ca99b362ce734c13ab787f163031a4e9b2598b295a0b3312b1942b7858cd92ca26c14a1f4b69b259ac21669b96e10a0e15bca994220459454ca12344883093a27e5bc3069faba2deb69522925297e0478ba4d82e96e0fe398549662a634c694aeabe15a54ca91535b49305d0f718b61471ca58850532a58d0935749d1532c6a685e54d5b416e2cd6d0b35747d3642b63dc4990a5bc1dc5196e14624c3796d29a54b1e5c8166c8b065942845f8832da16e5b4a316d2cc2cc5c9a61422e459abeb78598ae8c4b7a2bac893623439ca916f2ba1cede9a62ea5755f54c56d372f4db)
(br 112
(k 9 15 0x52d852de2962fed782158f296bc8508cfaf2b78c7a86c68b296f31a76858585076acaa58769bd0db14634d855bc286b2ad20b757c6985ac2b55934ce702c2b496f34c9d3641b25656f1da30ab4acac6b1630616e698e70c5b2e5fcc68625495bcc1850949615590990c5895354c2ab2b2aba29654c362a994b0a9ade519da61c52c76aca15f62c3165acd314632ec9ade2d247c73aa60d319636ac7ab21cea9a662ca0a5284cb1b61965195352d8d1a52660cb1ce99b1a196a5a9a0a131d971a2518e0b2634c16e65ca49b66c85595e0508faa499618516e524ab0a132ce71931a65345a5b15955d5dc15a6d804917e56b4a6c4db4dc638d505cac2524354b092a362b2869cbb9496f4b2b9aae86d42d6b092a1aa62cad05495abc9a60c7ac26c96536c09d6ad790a12b4cb634284b3854c74da52ba5085495d59d910d5aceb086a8cf50d4d58c11f2e46a95f2c262d3f13f64c62c54ca958c3b46c8cb5bc39c63d3f0ab11f4fca198b64c4cca906cb161536ad7958c15a2e4db1b22f2156c7996b782c26d98e1aa658569651965e4ab52d8d1b10b391f34c59d630cb52c5e4ab69c56428d4b0ab4ccb1b160afa7e56cd309face5e4ab18b18f59d632966a8725ab0b92968fac211f2dc2b4679a60b92642fc5c95a6d823d4928c62ca48cb2ad6f6942ac15628c7d0ab29a3c863d610fa0cb1f4ab07d36c852e42dc5c9a22342fc524c59561b610ac597235447ca4855b1eb795a16e36c16e345c53121b632cad5bc03e972479b6a9952b482dd8b1b615650ce706dade585495756d)
(k 9 14 0x29a0a94bd6d05eaea2b4a696d16d5bcb71531663122dcaf87bada6d8a98ba8ba698bb85986daf2af8da9990c22a460d932de5b92f32dab12f1961aa698af82e8508ca065635b52745bcae8fa0ba1ee5997a0c1b9ad2a9a2be6e52f2be6ccb32d62d6a198b5b4b702da598de3f8a686f2ba4d8ae8b68de534a91870598de3f8c5ada0feae95b2dc2a45b85498b5b47d36cd91b30972ba1ccb712f3663b56d017493364a9059b423665b86953332e64d6b1671675d4c696d16d326bc926342ae9a609323ca18b326c2b4b49892c21536242dd615343b4a5839b4aba8c5aba0e6b69b614236652c6cda55d459d4d1792d2b68a69522b6ae99673850d750c4aeab78598a69a6142042b665b96659ccb0b7966146418d30f726cdb69463459ca1b4a2dec59695b418436465953534c69692a58f19926e2d61aa99862cb74fca584c8a59a25586a98b5a56d0ba98e0d2de87b84294b594ab2f415a698cb16906158ca599e0c21964c8d108d2965095617a2b43549d2c273b1a12a62cb589b8e1b362cab599e16ec184a89d39c50c60d8b2fe59c0e6c58d2aca19759599292b58a48c9acabb9372ad5d18d03c966b6812a6daba2ba5b832cb71a6161274274bd36d8d06596e36c2dc0e6d99b659ada6c82cc6daea0ab2ea3b4735b40ed1cd6d33265425ca5b0ade83983124e8e66d81cc8f34c65d430ed13a34c3c966c68af9910ef32250d832a61430fe5589b0ab34da7574664635852ea2fe6155d2da659ce10a34a4e8ad0c4b1a15e6cca19855d5bd1da2f269432d930cb166c687b8cb5bc3dd695b58f2e559))))
(br 108
(br 174
(br 122
(k 9 14 0x1635dc61d3b0b1acaaf8bb95f19b61c57c62cd38c358d7165c0812749f9aa62c638c598758d8318356c66cc398b2fe58c2142148f9aa2c64e85789d62c44cb18f71632bcad89d31d8316318e664674b8b16afbd218a57c9d0d3254c193b1bc4c8a186598a30c9f16305c90a2699e0eb33e58da719e30e6185b4b94ec18e62b064985c9a7332c1863abe34ebb8b19775bc9b8ba0c34dc32a4cade26860d632de14961cce95b5dc9d1b12c62be13abbb3a61c42b165bb4209d1324d85bc69d7762c65426c5bb12bf86a9535b41a64e8b75d5c909b96e33c214b92a63f8d09910d3614950cb1760c7664a992614209b264285771f418e7095f1a626c9d17f0639c2c1977254c30a10e11426a99e18e112c184f8895dc2749902e89d31ca12dd9d56418e49824cb198a03e996cc98b44cb70b192616e23e5c936678bb84793a24c62ca715e16e5c9530b90a707d2ce5792a2d4cf34c18e5b8d52761ec4ec578b724c34c992ec06d0931f4e12be5083a87d26c2860ba1b4e12840de508b715e6291619e2bc5b89b2d418a8f83845d31c18ece96e4e88f93215e29cd10478cf284538af2ee0499aa478cb8ba264d309926c61c2bd8b50c9530d6b)
(br 117
(k 8 14 0xbfb1a5dc57ccd94e32a2dc2dd5f18a50c70b0669d5f0fed3ac65dc644b6ae2276665871632ee59cc3b422be6845db1631616eb8859d9961d83071d832ee18a9db12ad9722765dc624a1b0615b276c48d28c55dcb684e862ada3858336c69456c5dca1b0e5c8c39a5654b6b42b08ca860d773162beb18ceada8895b0bb97f6246fc33ab198760d5f17719d5fd6d0e1177624b6ab66d8ce8dbaee33ac1ab2a989d9530b731256d770932ca30c5b9c29b860c599632dc34c4e963166af95302344e9a65b8bf1862cc629b613a1b6c38c39a62be1a657cdb5d42dc6d8478b7166c195358dc306996e2cc384634b0b125b5830b1a22a985b8d19b6afb5a2ed6f)
(br 112
(k 9 17 0x19757c9b9a727613e07d2a4b90c34dc2ee58cc31a632c4d93a1a63b866d5b2c62e2af84ec7d2e462c9d1635bc8b08f14217230a24ca127433c5dc9b1f45dc32d83314c72dc2ee1cd62d892fe5b5c90459320a730c2be4d96e4e833c58cc32be638bf97754ca106191a2749f67431c698af0a726e2ee4c857cc197f1975dd9d19764465d85354c3254332644952e55919926e6144dd890cb186b79610cf29c5f8cb9860fa5b8af35454861aa60af30d3705498b2dc4cc549864e85f8cf1a5177634c18c6abe1aacb9864a865d370b72741f41426189b15e4eab21a55659f0a95b434a2669b8af30c694d362c32c6187b2a612a67aee0d396e63469d975fc1423e99eb198ece857861cc329c6284998314e2bcb90c32dc254bf19630e584ad8664d565cc59169d858d990cf09530d372de18ec58b48e0b326aacab5812a479522844e806a4284d8831f44a9520de27c4c9426381e49f039ac60f26394213e4e9860732fcc507d02261cd991ee4fcc707358c7d284584b78399633164d856d1318619d56ccaac65093a0ba24453499073122b083998b2c24e98a5b82e8851af1835847d18362c14227589163534c503eb5e2a630acc94229a62862ac262d3b2e4db)
(k 9 16 0x584a984d8c59a6ac858c4f99e2c613a58c731636444f8b1aee564db15919e15f58cb71595dcd32e416119b2d660cc71f44dc1f58b56431cb92dc2b216ec48c5152b592616e0732dc2dc970b72ec1ccb362c62cb91972b22e5370b9584172628a9136a99b615e15e5b89b1522e4cf44c62c5b8c596b34c2c25985997a13a58c5996e2b2578b486a8629612dcaf2ed3b0a19631661b6a9a764d858cb71661876756d18b16a14e5e8c596e3149d05b8c52759919504e8e6af97732e5fcb08fa2bcb70c55b42d45b8ac96b29c19e31699aee599a66a8c68c1ada56d5344c654ac88b1a62ee1a6aca663064cd631a70b35b460d630b32d450c9d5840a958d831835645dd331596342c6bfadaa998616613a54c2743fbbe0e934c5ad43255590b534217130ec696d24c3224a9872e2322cc98b65c5dd331a11b60ce618c396e16630cc560c34d5b58c62c6648918b6f45a8afb22306a9869ac2898b58b5987634c288faee30e30ea1b0631257ca197616661c57ada2d60facc97765c60cb6ac613e2ec5b96356d3b2e4e70db16e153564306b19b634e584ac96e2b2bb856cb19872dc332b1862ac2312585832a66da765c8bb82cd770b75ac9bab22c23553b2bcf7))))
(br 198
(br 182
(k 9 13 0x1662d4214a58890930eb4fcb1972b889918f0b931e19331d635c42e4b085cae231cb32942d454c9916311e0e65bcb32942d4d53e439c5b852a760c52945ba262645bcc33445bc5bcb927e56c3dd4b0c497219d384c758c27c7b8850eb5bc3dd4b0b33165c4326bfb3ab1aa65485bce10b79c25a5a50e12c25bca99f21f21c214e899aa2c262cb905ca96a98708eb5bc44cd116c2a6445690db2d26a868adebc8294db1521c2286444bc9523166d97218a5bc32d613e42e4d158c8d0c51635c4c28d10af2de30d6f14a2bc5f8b61c2bc8b089914a5996323c2fc30ca90b191e5a8618a708f2d458ca90c327cc50c31261cc23ca50d12e2b1966a9827ce109f16a578708b3264384c33542643845848998a2cca531c6d14311a30c214469932e2695632b25d5a704fceb1ced3a962b21d6a5873ac6c597231e24c3dd4b1b133a33abf9930b363d630a536e12ec984d8b194aa587590abaaa60db2e425e5c8f72c65285c8f930d6f16331cbd)
(br 78
(k 9 14 0xe7654a90f9694b786996e284d29ee2f26d8548b0b4a738d29865c8d28585a52e42e44d8b362ca50c30c32a42e4e72bc2f4b914c61ac61f23996e07330d43095186614d30448f72f4c287492a18f58cc326c0893e4c329450c6984b96e57ab21930b958cdb03156330c529f215916e5989b05c9b6b18c48a9ac62d2b0986738598a94fd3b0ce8ac9aab186a82dd596756907cb4ab084b9930a992e214e75d412e2b2c9aea15969454ac6172565693a4366294ac9ce32d4b44c58c58d6129609729662cc5286625750b198a50c4458b5bc2a6b485bd43312b1854cb7b12ad9856f42b6a59612de14d175704b098a27c5909709f52c3a5692dec2864cd2ac65a4af862ab60a757d4b2f42f2b18c5ad25bca92e42c26646b56f164da8316ba96925c4297a2d254b2a0a195f5d4970c1b16428d2b0a0a197a5c8cb52c14a5eadeac9d62c21f215e30c9510ab1858c950a1ac6da97930a548638c5885089585a50a716ec9858cc7332186a9952b487587c8a958c23cc31590c32dca70c331c2e44a9a62b258ccb5bc172284629b625e36ccb52ce1)
(k 9 15 0x17236a62d590b90c53ac2fd13186a98898694b93ad6105b8c38d336ceb186b78b0862caf64c698cb5ac284db14e2c2529595bc2e25c8b797e42830c6dade2dea99527085c9592c21725d85ba6e1595acb296164d3f027cb919e32ce115e0af9724f8932a61726d9d619e89a96074972bc8bc99d54c5641cce11610b53a436c68af25c8758db1865653716162c2e4314f90b9254d569416b2dc2a4cf34c2dceb0d532c17ea98b936d930af04d9726d85c9792c265a960699ee5c8619b6186528618cb36a5e4b09c21b61865284596e2f2549d6b7ac62a62a6a593b15e30c4fc56d132965c85286d8598c89360b3224d339c214a58a93dcb90b92bc31c6a852abe2ea3a4b90ce9d25e58944c172549861721726dadeb1814e24c4db2a18954ca519408925c42aea2a6b48a18d2b221eebc98b58c2a45d54b2deaf8b7888af2ad9727585c97513f0b31d2674afac65d49b09fa6e34a3556318e2ea0c264d632e42e56f2dc2e4c58c72a65bcd30af0953225e4b917554d43564bd1752a60599d6a9a9618e58416e52d9d36a14ab086294b31ce1161063d615c4da8a18b4ac230c70852b224ab4a5c86184a8c331c174da94b046b6ad297254ac62a65842a6585692e46446d4694952e42e4d5070b4a2944aac2b19854ed4d)))
(br 186
(k 9 18 0x7b96e36c12e7c9860fa69cc185298a316c4ac64b84baa61632dc850b0a5e36c699895bc34a5bcb0b2aaf8b1a96758598af8c51a66189313e17958cb7897b165b9ea1b6097326b18c7ac25b8b0abe52c54ca598a898cb9432922c25ac13e75aa610ab1842ab2c984287cac610a16e2157728657d590850699f2b19593d5a501f2b1953294ca98a18a7a861ab21991f231d6307cac650d591a5584b70b1b4aaf92e31658cbb8db2b2a5b3a0599aaa18b71a61ce3dc6d8af85996e1a56d4a59361ee62ac61b50e773485085564d303a5932de52dcd5dcb90b89a558caf8c185b94ec593714318928657c9717952d531890b750c6b55f1a607d2dc488a531453ade26e5d9d60a50fa629a50c53ac50d5917606292e759595bcc307590a25c326cb82e49708b21463b4ab185dd592ec2b24e8bb34c58c58cb926e4d84d897314a982ecd52a6af8294e73425654b44cbd15318e2de54cb5052db92d2628b49b959c61c61db962d8502dca53d4738db0f527c5d85d986688528659ea1ea5a89102992e2d45d889122619f22260b32e461861aa6688204b970454d490a598b18b585ad0618c56b5531535242c640897949294166a498636d6f3ac3aca48d29a2354f71f42bc5a85a8b31a2618678931661265a85d95e698b09532945bc24c52aa63f8d585faa61ea639361d63e43826a8a51d697834e75aa6738db0b195308f5bda716a6186193e628da08544c618e099312e57c0fed2ac65c8bb0b91b63ad4b0429d60bf8fe26c63c349864bb920fedb875a96a980bb2dc813acac87b972b78b198e5eada102322b88a98244d513a7c97730c52cbb852ada1852da5e5a71835c4b926e7585b4bbb6e2c62be2dcbb9762eedb98e12f29467a960b720452d852e26a937024cb352d533d54d)
(br 204
(k 6 10 0xac9aa1c227c584af94a14a6da962a660cb5b2614a3d4970eb05d2d2709521832d2c58a58eb15f14b54cf56945d9930c34cca5ab2c28a98db2660b552d655dc12e64c5a9aa52d632359d)
(br 180
(k 8 14 0x62d710c32f59d354b786541cce1584b782fc61aa62f46942bcbd62c366898af94b62c354e114b18e2966aab2193655612759d0c4aa65bdbd61463c5995305db1eb0875ade1c5174f51b52a6166c9b6661c3d5890d52dec7bda4446b5611b430a6298f0d12e4b92965845e92f0f93d2b195b3541863e4d518ece9116942a4152b38c7aeea98bd19d2c654cd518f18f58c12eb19aac58da86c4a954cb9059b1214e2ccd55bdbd0b09a209f31cf50e72e42e4a915302e9b65c85496e1726589f3ac54c7382cc2c6c58d539c892e4bd0a90d29632a4c70a92fc5c86d384855b434a3e56d1a5296708254f50d358410a70ada04996b6d4e116eb185498663858c952ee2ee18958dad2dab08b68e12a45dd712e42e4186488af98918a2dcb89ea2c62c6b89722fe214b89c21f23842dd715ddb51a5122b69aa13b2a4c48d6ada0855b42a4d9b0ebc8b19892dac184b84bada2a58f54d4d)
(k 9 15 0xc59610ca9773acbd1371375c46885b8215131866a97a18663875ade2d630c10a7344e99e34c738c3255913125c85fcb39c22ce35663c950c739d4363c85372b884aafe122314b8b125cb6a1c21c23e5913122b665c2dd911c230d713542fe3ac910b898a33c6384296e5286aca530c356625ad2e25c8bb82fd8f214e15854d58c6ac3155b0a9372a6b1ea1967214888bfac25e4b90d39672f25c91e1c21a72a4e10e12959d1f43696117a63868561172c58468b509312e5c85acbf07d18a5783e96e2ccf909710a2ccbd3542c61325858730c294234d50c3264f50cb0d336c458b0ac62c2264c33841b65d96305996e4581b6d696e6985b9110f65c82cd49097966d6ac230e6185b85bac22c26d8c30db2c24c8c39634448f3ad6f5b40d50e12d65b82a4b939d630c35bd6d0e756c2dc16e39d935b559039d71186b18bf9912ee2c6b88c38d55b4e15353305d8db3541d6b28c2ab25e831c354708c733cb095e0e135435470b562e4e71b615f33c69ce736636c62cce8db60d6308f16131c214b91612de6d86d8af354f75b42c2758b08bf9612e25cac6a68226af873aee0e15dcdb19d565852754b))))))
(br 174
(br 72
(br 117
(k 7 10 0x1262c22c25b98a3b43365b9531261da2dcc52e41722eeb795334cbd0b09ce2225c8ed30c27623c19462511276509721726255b166a98bb97f2ea9b8225495bc5fcba96f594bd0cca76132b298a6d860c4798616e5a8509591b65f8284c32742764c965314e1)
(br 115
(k 8 16 0x4fc45963187156186b1b4e1862e4708c566417f2ee6d8cf624306688cf18acc9332b622c644adb0ea9861852ccc9a22f4ab0c5068956c59721431de2dcab1266a8345831c2315612bc2a4d1384314c30ab33c30caf0c30c354c8b2223b4344584c32dc132629261720a9116b59a21566785c986315130c326c172314ed2ccb50bd0c310a564cf1a73162dc265613144ec224b70f550cac8b9354bb1671135ac254bf9590f5222cc96b2b65c82745c8ac8b969d9716b11f2e5bf0b593a2d655a661720b92149518a17a3149d6841c2b59675958b0c48b5ad22d64c9ea2bc68462d6b44c2d653ab20ba156254b3b2e4cc2551f2b65c9aa3421c258d6b584172ac8cead61c20ba56cd1159132224629aa2ce2b688972cc85b8254af354438b313623e4cc8f08f97a3d45a8479aa266709561332acc3972c585c95b16b2d470ac2bb86c4664cab6e674d18bbb4e9995b54cd3)
(k 9 18 0x47cc327616322654863ab20b54445e972678bb851b2e16b2ac3164ed9716b60c2755930caf16b2b26382ad6b0b5b32cb9612de32e578b781f4ab14258ca109361c57986b582b2619422acb5aee638564c73442acb78c72fc2d616a9b89b95e16b284c765c5acacade67a921322bc674cc98b0996a4b498e3b42bc558a689931cb496e19967559594e109d161099664b7ad619d0ceb32cbad65782754956431c55aca698c58992762dc2349dab20c32bc255590c2ab25a4c70ac94e254d3594d50ac97a3141768893b2e42ac19962549058d9910aa4879674a118a7084289d34c58c2a62e49530a3153b1636246256d08f0bf4ec524851262ee18eb193b284e12a4db1890c71765c8b5827457989292b598e15e189524c72dce1050cab1765783c83c956639aa0b78b933c4b0b796e16e6a8c6316594cc95607110a354cf043ade5dcad96ecd83366396e16e5c85c8cf68461c684953542e4cc8d524c2dc66da15bd5f04397a2fe55aa619e292408b783449962cab099312a98a98b71564e8174b519e0892d4b713218e1321122e956688c56645dcc48cf857b161a5382c5aeeb48559326a8cc844850c95175e32e56b34cf509d97a2225c89d97616331ca98b59772a6558449721990b554cbb9560ba50c5e9727a9a61a6132b298a0b72d65785645eb3a2ee5854930c58cc18b58db2a45a89b9769d8518bb1772ac26460c5d9561992ac5c89934d6b0bb3b4f534416a5ac2d5832b21267a87a98e5589d8af2b22b22d6889652ee638ac91117a3065782259d2225aac66184984497a3d42f4990ab17aac81f4ab12a2f4b90ab2ee579a66a860caf17e0a965c16acb96f52460caf163594c30524a115e6189996330654c9305798624cb731c3d43b4acaee54ca313b16f30cdb384ef)))
(br 90
(k 9 16 0xc539c39d6d0d3ada708c399d2b67593b04dd3b3841aa898c31d62de7a912186b18a939c35473a763d47589d9c2cc8738619136a4b689d9c23c80c32759539c39cb282ac4e9469d9c25b465c9b9ea4c8584b7889857b2ebb9c22ee638d319e39c2c2709a22865dcb295b2de7aa9218b39c5dc738d32be898585772be60d631832ee578b083e9aa3853b1613ace92dc1963161aacc953099b16585a944c2a45e98673824caf05e8af2ca32d632924ecc33bc16e638d319d4ec18e898d31f4e904ca761564ece90c32a41aa74833a55b32548b0ac60f22649d39c1d2d48c28c2b52d8836b32b2858c5798634a3129b8618ab2659913a1774dc2fed3ac60a144cb1b3263855ade33256d61524e1032ce716d3543123e9c23a53b2e46c46c465dc95d430c62ca99a632c990559325c8658cf1321124dcb78c76c45c4b96241a63c85dcb718639c890c48ba5c8112c585c9ce1a6bbaea2dc177224ab624d1026cbba6666cd31964c8a4836932674e104905c9a6ba99ecc9eab586186a8b94ec2b65c9ce3921775bce49a60ab0cf9564084e8c889a1563693230e56c559726981723c9a667850cab13e0725b9a2cc834c9d015e28cd13bc89124388a11720ab34450b32c49ea2767483e8cb0698c35bcf517275a2216d0791425b4ea91f2c64ecb91893d4c51131135b4152889132da5c85b855b12524624a19727a99e3123a413730ca967433265cc32c22eeb78cf0e918663a920bf3a565384ed)
(br 84
(k 9 15 0x8883127397217276b1631c22269ade1a6a985e88898e17a738c48ce8c709d39c5eb520bd31d6d3b4274c50679da0ed644b69b639a74836d911cd1a75b45b4b8b16c4b424499eb89774ccad98b6a41a62e989664e70cc9ce6597219939c6195eb1854c9b9861532c6214ef2e42ac1da55986136a98a68d12e4e70cb9862be58cc3aa61875dc5dd634dc2ee768d16641d26246113f074b22c38f725412ad4ac61914459918b312b69726d8c485c8c5664cb4ec3522ee5b45e999674534b936c678de8c599717730e9ba760fa654c70af33c699d219716b32a74a6ea48bb96b16b34c344175951dacc8578c1ac634c429992e42f4658749a609f62c5c98a4e858d833461c30db58d835fc58d772b661d5339d130b78bd2ee5b80ba5c98a1a7314c1aa67381265c95339cc305fb0e58c5b4274b93b4654768e7172c58bb8a69ce3dcc50c3a769b83e9852da5256f051b062ee9b888ade226a997a6d816eb797a659d618b5ac2dc174ab13a6181772acdb6642eecc9635ac4eb3a3e9962d613ace90a08539ccc95326e498b585584993a2dc2ee2e9962c663b3a50817731632c9d5ac65d376740999a630d9d1964e96e5785b8c30bf23c2d6cc9a703eb32332e886593abb95616365c2fc58c6653330d770bbad6b7a6e2c616e32e6daee5acc75245a4b68c28a6b224a9893321da0c396336c8f5dc58cc1ad60b92144a96e5f84e8b48c5aee332b58c8ac6c185c98324c172b1b2e618cc8b1aa60fa5c8c4a6e6883e83e93a2e4cb4ece1)
(k 9 16 0x7396665831608926d8918b57ceb0f72e4db1673d43165b9ce5e8738c59d62e4c282e4e7254524bb98b6c4b48c319d184a991226412a6182dd5f66c57ca196724c5655304a91e50d6b2e4f534c16e4ed8512a1362e42e55f2f4639da2be6544d9590bb44c4ec6455f13622269821c5649334c2f4b70d32cc5d9ce16e4f9720b95645251331ce907a8f20c3226699321861832a6146b19b627c4ecb096e7b9721862de5b8db04c9b6348498ad96e2b66d9727583ac6258b2a61863ac7ab324c83cad206596136d8717a16e24da71a725424c9f2b65c9ce34e13e8982ed950174e713e5d9729d89d9d67498a01e444aee17ab59ce698cb0b58e73a43a439cb71eeac95e15e1ee6155906295e74a7630c15617661a8611239caf8bb98654c498674c5b460ab2257718eb584c88920412a558b31e4d31a13125a4c505acb7ad258c65cb1b3244831c930952045dc559120c32844497758d592dcf535439c13e2d64589b1853acc509995e7396e13e0a30519331e569292224952bcc304496e29ca48f50584e90e962cb70309d2ac8bb8a196e16f30d593d42dd492541615acbb96e5784cc498f5254b934c5a43c8b496e2c24c8c48cba6e12ab09990b7284c59721771e44c9565241429d9866d84983148b2dc5bd591b66582d655b5e061614b49d230a5082dc26655ad624ce91962d2348bb8bb8bbad654d6903e996ac8999830c35ad8b1e42c6624cc95932c990791d2508c495b1335dc5dcb18b1b4e66597199285496742ac093186ce8ab5644929216b5a42d6b485acc365cafb3a3c82e8852e4f531ce1))))
(br 180
(br 84
(k 9 14 0x1990bc9c2a98de81b5532de7095a276276a9832e618c73858b0c7aa611354cdb18eca87096f31615aa98b96f49d054dbd62c39cb906daa69d97a2a611162d631533acb78222b1b165bca9b2a06db162a68898a18a4ec7597a0ceb1654d133a5a9068a7615f47ca18a197958cad1b5624314eb057c2b55339d1305d58ce92e436c6758b06755336d3b11f63c5788f96f32c54c930a1b6a63936248b1b6a16ec5863aa6ce8ceb1218e1a65b8db3a42a631d9d16b62d8527436a615990bb98f19c30d871a658d530c30d362c9d11f316b795a70b1a0c33bc2be33ab190a708708429a51b652c36ceb14b38463c4bce758cb9156c586288f8c98c99966d836dc5524c79c223e524c35bc0db31eb19de33c2e4d313b3dc2c65c8c30d12b41744f98a1bd30cbd39c2f4eb0c70bca3e6d836d5f58c624558b963ce154d6d08986da763ac1b56d3142a67498e0b5a3e24c15624d8f39cc309333c5ac6d97e047b0ea4854caf98336c36d770c19b6b186db6632e4fc899262ee524525635adb531ce10899636d4bc8bca762a62156d2e54d)
(k 9 14 0x3d4b11611ea628739631533d4b91530f93543e58b6f43146f4f51bd0449aa34cf52b2da97a32a5643e4d50eb2f40d316e2cb820e09126a9532f42f4b13d40b23e4f51d262b3a07ab32ad8ccab254c36d4b13b0ada26b589d864ce15ad592f2384cb9ea1973555957c23eb586da9623eafb161d229670ac21c218ea588993b14b3d4c554d9d1532b21ce36c699591d6c58b5ade5e832a5cac234a52ce113b296a98caaded6b0a0c316113b3e452cbd2e4db0af1593540f232da9314224398c51b630c658bb2e4e7033a44b166d4b797a2b4c281ce36d61314b93ac15e30a69ab20b90d3354629ce898eb3a41a6c58cb18e1cea98ce96131617734c6db2616e3266d8d54ec34d1f196398664c515e1b68f8e752c34c16eb08d511f31c2e4db2546590a1773068fade70b1a2c20912c28984a8c3a869d9aa0f92c6b098a0f90db2544ecc5584b91610db5fc3541a65c8cb18eb090a52ce10a598a296708b954d4d))
(k 9 13 0x2922f46a8cb1492a6738ed16f0499de1dec79720c527412630cb92b45e8b0868972b69ce13a2b4e9033c664e7314b93b5630b70810b92da3c8d339c5bcbd0b79a66180bac69722f42f56d32ceb0cb57c6a8bd0896245c89b15f2c65acd304e972629ce18a31eaf831c7d2dc2e56b14a0c72dcbd3a40d56243e43e4ce98f7255314b1e4e71530f2bc9495b42be2045097219eb69da898b794b2ac5d9de31c5ac2f5632ce658cf05ac6cd53524ad2ca1632f421d5316b5956f34c172738c719e54c48a921e452462d532ac204b934c2be0f2629ce2c657ca9831cc31632dd6f34c9d14b1372d654cb7a922de7c97ad682dc9d19354c0793149d06995a44b320f2bcb3a1f2344102d2abe156a59490f917233c1ced99a21b72e433d492141f2628429a21023664984295621cd364d530ab16b0ab1e45c9a66383445c8cf156c7adeb6857ca1aa608152428659912b793718e19e50c7797230c2c6e4867972624c53b4f5)))))))
(br 164
(br 162
(br 169
(br 161
(k 7 10 0xc38f70ab39c63c63d792d62ae5e45e58f64c2a5870d190e3463ad8f2d6b79a610e0b10f6538a529ca5166c38b527ceb0b12d62d4d315666863cbc8c79da5ac9b1932f22cc5f4bcaae1e228d8f1a643816ac9afa1a6c7ade678c78f10d10a91a278b560b9b1e54b6e2f23c5870789a24b86dd8f30e08f1745d4ed0c7aea5c4a56ac63d1f3345d4be8275a330e5d4bc96b67434c6acd1afa2e6ba8708dd1a6dc8be97561d8f5bcc3)
(br 119
(k 8 14 0x2fa2c4618ad05697530c2b49f3342b45589331c15a5d4c316f2acd10c382de69afad796a15a668c70d7aee16a35266b0e5bcc323c1465f8ab1b63026e4d4aea37235ed8b1e604cc8d5b2a2de4ccad334c30668bab0e618ab31ca116b09f5d41422c57530c6d8638639363346c431d7530ced0d132a18ec9afa1a26c4baada1b6152698c71bd30c14e6199a1ab55c6ed8f2fe2fe55d9530ebe8c79591995ac19acc9ab5f43c470b7a18631ced704384698d1159335cf1570dcb56c78745935dcbf861b4e1bb5f5995b4ad5e434c04d926be8ab34cb51b61363262b6bf826ced61cb7956639d20b514a5584689d15a4cc2fcb53846d856cc096a5bc2c4a934c133174b78ad38461d811e2618468a50e10c7294ad0a90c72b4c334413e2d4589d631c4d8a513333231eb19ab2de142294c7b0e618224c334c3562ee2856f30c2b4a5885344db3359d)
(br 112
(k 9 14 0xd7b0e5b42d6e0afa3320a91b5cd1931990d364c6d5f431ec98c99bb5dc7057f1b969d6d5e437a5f466dad5fc6645b4b1afe5bd8f0cd6545e434d6d64d1f0ccaca5e4d69421872e6c088f9c15f447cc9ada11f64c5f5871a323ec08d7b2a3026b4a12b5ed056b322f25fd7d30e65417d5e49908fafa0db1993b5d11bd654654e0afabc95a548d997f2e25f4678beb820d116a69a3e1526642a4ed1991951c15f4a92b57964c32a508bea3e33232ae69875e447cdd605d90b7b1e13a16a3565486993a56afa1b6e782fd3318e18eb58b19a233261ab22ee36c5ac6891f63c1b64eafab48ac96b04395abeb02033cd12b4db2b2bc8ac98f14b1992d2c98498db34e548b499a5657916313364d7f11f11f21cc78bbb5613a2d256af2be8b4843aee19a56579605b3023c875f434c638c78872fd330c091658cc308f2fa11e6d9a23265dd6b0c334c752a4308cd2b4174b50a93325a48d1812645a48534ebcadace82746e9260ed0d35aca931c169274c72ac5686986990a2b42666e82dafa3b4b18be96b22ca92fc30e6382a5b30549ce2acad13a6996a076916548d333ce9)
(k 9 12 0x2b4db16a30ccd16f0732b424c8517d60411e6182d4812b4204244b526640aea5599a3024c82b57d19a549ea1650e65686ad810ab2b4b5036afa5485493a7484c867952146264b10cf2b419d5bc9930cdd053b260a764d1f0a713215a5a8d10dd6048501eadeaf25685ad9d27426419e7295a16a7a8589d2be86d8cf374a902c49b29c6d8c31f48faea0e214e429661562ee438db23c5e42146acb321c69c8f17955d9d02ccf52ac1f4db1865699ad985f4d31da1ab64c5dd75175664cd19b19b69c66d7f0ad2eacc8394548cd3b468b26598c786896a30cc7b46b78be9776ac3ac619771771932ee529a2169344ccb1edf8c7ad61e21a6728e74cd9d02a4db2fc26c549632946c4cd3b4cf03b4b32c6bf98e34c3b4c347c1f26742acd11324681e44099e31c2047c89934c1ce38885344b50853622640d364dc56f46f59d0c7b5664c6c59927c6accd8dc9a6d39521b60a936cc30bf9366382d4f51363345499e3443947a8cd34cad5e56d))))
(br 151
(k 9 13 0x1ba0ed44c224bb16ab58b59a22d6668bc8898738e522d6b0eb5bccb0ad0cf5ac5ad6f30c13ab983a5735a430d6f0b795a3446e8cd5944e98e18e568e71a21766e8c319ab5868977186226176c38558bb64c61ad65bc6cc2ed6b0cf64cbb8658cd32637461ae61d2b7acacb96e0b718666852ca90c32d4e7063b0e23c334b306f0a31665b8a5344334549935ace516f0b799a30c6785498e599da2963ac6780f26796a19e549da14b39c3b4c33442a461ced335791a316564c64d6b1866eada2ee5bcb28c30c35ac30c32e619935dc13a618638c31da51ade479730334c3177664664d2ae618f664ceb26b29712842ace91992d25b42fc7698f64c64d6b0b9ad215222d6b16b5bcc35e4e10b730e3dc2dc2ac2965595e739a21872d6669762de2ca2c2c3821c5796e689265bb0e16eca8bab2e0d121cb116539d6b1653b4bb1873acdd171356d784eb4e3565a587654bc8708dd2cacb8b8ade30e30e6eafa0bb61c6acb0adec781ac689162ec2ecdd5acc30d599f654043976cc82a4bb67d6b2966ad7d0c317d3b62f22f2cf976b5b2e2ea0589e2374c305dad6cfafab78cf96f15e5d59333d43)
(br 157
(br 182
(k 7 12 0x68c61d6b0cbaba1733b4db04c9961326db0e2c6618b09772c6689663456568d7f1ab5f436d931d168d6561c5fd9718763c61cd097f1a565c65d8f5ac2cac3ac6ce8618688c3b56c7a860cb61c5fcc331e0e130cc3ac618663c61c5ab26bba3e0dc8d1b4acbad60cd64c688c307095e1f2688e568c695635fc31ece8ceac633abf81f2c9acad8b0e186186665db1d7362c3815a668a936c15e6697617636cd119732d935dd79)
(k 9 16 0x11e67474ad60e72c6658db0f51a23b4c319d335790beb3aad8bb9a1099344674cd19b2d61b6bb9962d65dc4c9862ee37474afaae847ce51da1a26d87599a374748bc8659262f21066d8f75cc574b28e928c64cb586eae6ac9132ec2ba56461d6b2ecc332c7a89b1812b42d44c8a9164326bb872ac68f858c58cc336c8f0cd0c9956729663a458c749baec8568ac8c315d274dd0dd3a47285489d0a50acac64d9ca659421631d61025a8a7186668bc9ce09d67428c4e94207d224cd04e912264c319b1ce5491f3742d65d839ca936c5a9d2d296e1932c6ae9870b55e4538ed17324ca316b2acbf0a305e4733ac2ca508aeb4a5197e5b81426685ccb197e549da1632a49936c5ccb18bc94668858d870cc96b5945ad812841bd2b4a90be9524e8174a910a6942a4509a52b46949d6742b4cd5e461c6757718116b18758c65d77674a1574cb0bcad62d6c78c0b2e0a333ecbaee2c2d58b5b0e13a19a578ce952bf88f9971972a56330ce117d0be996ad8332cb8cb9ca0db65c935ac2d4b5b1ebc8dc9693821995acb282dce55f5975dc604bb822d6b0bb70d7917765c5a5ab30c1b632665926bf8c782b56b67c30cca8e5176d38428ad64c2f2568d11b110a2b61595e597199594ad177574cb0cd36c08d6f5970b4b627157930c7d0cd197604b286d8cb5e42d65e4cb1b61622d4cd2b4332bc96530ca102b4bb36ce95cc65456c595ab5fc1866c5952fecb8d78e933ac782fcdb13630c284cb05babacbaee0dc97f19d655970cb96ebb9962fc3442dc5699a2fcdb19735661af2b19de2e62d6132aeb0e63c15ec38ae96b32e63c2ca274c7b2ab99766e83ac619632d6cb8b9b1e5f433aae8be98658c30d6b61ccd02ec654c35cd9716b5f40b739d691865e4be829cc35ac5db0e2fa5e58f34543))
(br 172
(br 105
(k 8 12 0x16f0e95740e9254910b718644b3a1770709f25dc3e4af5acb71810bb96e6d83d45796eb59320e61323c891176619ba2f219e488e55947087291a16e286469bab583959d16f1796045d9320e1605335dc2ece70e130cad0ab15e1972644498628c5749104caba1772fe48b3a468bb8e709130cad0b09ce156bb9ca0a336c36c8d0b75dc853445742dc6045bb4e16ebaa6619b10aca95d36c33a5849d1772b45393632cbb87d0911ca538489a21365dcad2ac16e2ac68b3a1a2bc9b6b58708ad0ad1e45d45197f2242742b4a316b2ba44aee32a15a3492216b5848d30c5e43e426c538bb8692b47d5ac6195d33ccd)
(k 9 16 0x17739c674568ceac63accd0ba99a0bb9765684499a47cdb19e0ad14a3c89931ced05290a1a2ce86199d2645d93630c214eb15e31ca119a1462ea509952742bc61a3e6e8df85ad6337e28c19666a66ce8b191e16326c7589995d5dcb30569d60ad58c9b099345790cf06f2b45749b1ba31ca139424409d2849b5dc244ae9b63742844899e7483dc3dcd12c61864e8ad36c73863cc9ade332285730509332144cb026e86385acdd274e96945e48f811e4caee5acc703ac57aee5f82dcaf32c133274ab2d66380f76049931cdb0ad0ae9462acaf18e6790a17e3026889d0bf1a2478674ad2842b433a2b581265793945745dcbfb325bcc30569b663c4cc2b5792ba33268aee1332ac2acad1b6b5851855863aee605333322eeb18449a2ce8142ceac62d62b59930c47c6059d584cd0af0b73345dcbf15d19d1a2c996333c13a574b797f2ac6d8559655acc70b0b3258c57986489c21792fe5cccd03c4ad1992c62c64d99a584c31613458f07097e32c384c316134458c2b4c331c1365d82ed9917f58c4cc638b2b72ba9860c32b4db2c266ad609b0b19362744ccb594a729962bc32e458af30c32cbb39c1632dc5d8db5ac768b58ed1932acc716b0b1ad6ce8519da668b1846af235e2b4a304699628c5f593674d10d99752ec5d56f0cfb2eb996330d773bc2cc2ccaf0eb0bb2bcdd0665732c6c78665735f43357902ecdd19519558ccd1e2c7aea618176d987281a2574a355caf66c69d6365c5cc64d79176186b1b1e6782ec2ea5d99e19a1752ecdd30d97033467cdd2ec458af2c619a7898633d8f5ad43))
(br 178
(br 181
(k 9 15 0x19326c57430cdd2bc3442c430cd11ba3a457b2e18f375432ec11a68868ade1a25d85d88d0c3264dd0b79ba589a60ed0d33a4ad0ab02dcd15a4d3384384b10d33dc3842b4d305b9a66e8569d25786e8af0b7344bb21413211ace8a1ada1ee39cad34430c1a2ce823da52b4d30d3574639c20af2b416e5698e04cb4a5bc5d95a699d215e2ea5d85bccf186699ba4885695d0ad0bf5745745098e34c9b22615d2acaf00c25595e3664db26db8384bc96d64c7319d0b10ab70513286b79ca16e0675872fe39b4a1d21323a4b757458d6f34c1ea2b4d312610a578e133c0af2c67296e0e60e65745756326ce7067b265bcae9ea658899430d8ade6942de7090a698b68658d13bc674429a638474826ccb15e1a642af2c98748e13a4b78872f22de7a9a63a6738578e73443d4bc99650c732ac1cc698870d35dc1a6739365d8b685fcd32de33cf50b79a6778ed0932de574e130cb50c99560ef0dd3dcb72ec2c626c538892dc708a132c2ec1124795a1ca3e42047096a11a584d12ac6cc31e7295616e7094e14e1765b962698a19130f734a5bd631ec0d11ca559a6156578bf1de1a64d83dcb72865d90e11316333ab69a51ac16e538699362f2b68bb1f40b5204d3156a182ed43284cf0ba9a233a584ba8ad1426e8a19da0712bc699633845b45b98e31e14257823d8734c26c69c2b91e2feb7ac67798608967411e0d234c7d674ad0ad5e46184797609126c234d10bc8fa5695617630ca136ccd)
(k 9 14 0x1461da67456877aeab18b1a866683bd372ec38268c3bdb11a350c8fb5a58437ace94379434c5cd431613bd755bc26eb986957f2f2ad8b697d0be9a6898ba986b78a18669931a6ad8428b519a0b3334ed186b18ad8d32865d8618b70d1b3ab682edbd3562faba8e550c1432d5a334d6f63ccf05b9ba142244e10bf1133b434ce12b4674166448a13b4cd13730e52c5e57304296e175334b31752b5633443ac2b56d0c71ca7083b4b3334264d305d4ab1662b4cd0b71a6899a2cd8bf9630dd1c22b491069ade5d42b450ac66698615a15a374729322ec2842b450ade6697903c976142669da34ab19132dc518bb1561868f8adaf208d2da6696668b1e6d857865cb331e2acd11861a24b869d932ba69826c6e943296286768c32b43b4b12ec15634c5382bcb734476b260cf2855d1a752ce50be98f50c52c67ada2265b8679c21a709763d632ba52ccb1762c62c661db317663cbe8beaba69863caeac66196a73828d5d35664c5e475cd7aba2f26d875de364c61ac6163574d18c9b622ea6acc35bc1ea618c78bb2d430ccd0b55742c6668d8ade2f25f59304c8853445a99d1d2aeb2e69833d930689b62accd0ed30e17558c67593334db8bb2ddb30b70d9b4e15d34d9d2d4b0833accaba32eb79322fe1b6b19462ba5bcd36742ac5e4a30b72de6995a584d105a8b765c65cdb04c8b55e5b364c1d2c99613b42d413e36cad334b098670858c559b31ce5a8638cd3b469828cad36236658daf1631a6478698b19462ac1462b4cd36d9d3443a6b797316f58cc33bc68cc38c3b62346cd8e89b164c1b3664cb828d7964db11796754b5b577))
(br 161
(k 8 12 0x16f15e07c99e13633cb13742c4e90579a131e6e86eb2e7397633e2bc32a1cc4396e5d85d99e68815e5b87b97515e67976668f12e25e48b19f2bc2da548cd66417699aea34ab18708dd0368dd2bccd0e7694344f103c89d2ec3847a8ed1ce548384af335a161c22ccf08b384a907095257826c8b1a27885484e8af4cccd04d8ad33c689761ea5d9631e44885d93a22c384af3759708b32e19eba8b89610cf5d58f17561d6f30c63c5bc4cd8716f19ac797932ecf8cf87c8d2b1eb78b18b10bc962cf8af65ccf0b78d28cd3e45c4b158cb70be8bb65c2d5870a90a961caeac6738b69751b45a891152695870bab1eca8d286e89d2ba33456b0ed0866d9f5e43d431e549c21ea5d87099a176334dd65c5f4c38be9ea19ec78539f2162584ef0953756f30cd3)
(br 188
(k 9 14 0x58ced0bb0d3186ce91a1632a4176619735dc9d1751996fc30cb99635dccd0ab1861995f4e72b4cb1b60ad30ced1b117d2b46557533419915a5485689d64d7d0569ca326cc9da0ccafa5699a708738caaee0a95dcab833d7764c66d6f5f45f4ec9b12ea669a6e082ecdb1935dc2a45d8af13636ce709d18e2d422cbb1953c4664cd2ea619da6747484cd772b4b18578f715242876b0226615a61861ac6668668c717732c2accf0bf2b66db2670839d9303e9d25d8bfb3a17666c5fcc32b42fad399a1cd33499b923b65d85db3e0b1664cd5f433c5d8cd674c0867b26bb9a6d986e4e70e113a7c826ce737e675bd0f11d219d274e10b53441d23e9521363c2df99b2b57d19b0d0bba10a7cb621c2ce99ad28f13c49b1ea395b90b71a6588dc9862de2a4e10f51c2d082a5631a15bc654a938a4d9dd0d130cd08ca9a1385db02bdb932c688cf0b130cf16740da394a90f11526741ce699d25a83e8e52641773856f0b52ec384729521362ec64cc73a49d0e90a9394618679ea15222ce109b1867895abe82a42c4bb16a6186199e152638679ea17630c5a936332186549c2768e69a10bb9f50728e27c872b42e6b62163735952fa2c634c729a10cf9c91930d376d995dd7d0d30b1986e6b2a5683843c4c319e36ddb1db63c58c6e5a5332d3b3a3363e575335970bb069da11a7674cd1e24684c8e10993e46f4b8b623ea66d75266cb97f19768c5d58f1811e2cd9931813264c8d89813e464d77714b51bd1a167458c264e51b16f5b90c30e734ccd869aee395c52a415e34d9b1ce5f434afa9bd1a337abe986199382784deafabb8bb8708e566da10cf2ea2ee698cd8bb9a619e61b4658db92b56d)
(br 116
(k 7 15 0xbb0db17715e5d96e17736c578558558f6169274b131ce10b70709ba54873aba2ba55856b4a39c9b2c4c797719f2ee162cc9c23325a8cf977136bfb8217664cc0b660b539c13673afed2ab613ada815a55b822ee5bade698d28e10569a66956f33c2dc384156bb936638548bb0bb2dcdb049936152898af2c615e7099e0bb39c2b45899e2dc2c45f51315ad3847863c9b2ac5b8ae9265a85a95d1525782c48517d2a466c73aba5c4e134d97)
(br 80
(k 7 11 0x1952ee1ba3359d1861ba5b8bb8ed18737466b4209d3e476aea1da334375af5c43027c8e71e2335a50d29bb74d957b4ee85cced714715ad0b990a1812d4995746942acc98c32c6cb8438d69c14dcd2b02ce87c88d35a7157138432c16a4d96319716a274c339c17f674bbaba15a32d81384394c70b18bb30cdb083175058aeaca8bab0219d605a11635c4c31632de36c87334ef)
(br 71
(k 8 13 0xbb18630e998baafa1a2186668e10bb19a5dcd36cc234384f90931ea3c45bce130c2267c8b79865b8e769439c0ba578d115a448b53bc738459c20cd5d4bb30c5a4468e50b7384394930573721693d5772ac739a6cb86d8c32ee0e75d43dc9995b5dcd30698e15f45a5816958126658c654c33265bc56ceeaea1bf334d99930a934cd2afa1a630c685b35dcef17d0e74cc4cd775b41c26183353361c36d930e71a76e4639a616231d750ba98639d631930e758c344619b62ec3b6ca870ad2394d35dd976740af30c639c239c1871975d4224af3bc7098644c3dcab33418ec98cd0b744c334c336c2b45b83e4ab177136738469773d46196a13216a244ad08d21439cbb9522fa2b49d38416a7a82a4f51c210a7c96e15a2ea7a8e130c30c30cad36ccd34dc1)
(k 9 15 0x3c44e86199a1876e4c082bcf95f4344709ce0e17a47c82de70afa604ad1326e4c36941b64c86189909d3945a8bb86e90a669a61771ca1a4588c31ce698f1152568619de15618e9985687318f5dc6385693a69819c9d30ce170466c376c3b7e69c58d9306690e44c4d8c30dca66558f163c1bf63d335dc31e37ed2a6658d7f5b41a213666830cb139c344c70c35bcef0618e521c5d85d9ce5bc5f4429753bc2d4669336945bc704b73741ea6787aaee2dc5bdc90c31ced99a52b42b43343d4ad6b5b534c1c12c57d1b96b46e59517d2640619765ddc10704bb5f43c5ad5a41e2dc9c1654ad8046f4575b717d67c3959334ae283346e95d654d29996c40893b5b15c430c1a21366696239cef0ed09b3346eae219a5dc6e86e96269aeacb86e8f70d139c5dc394871760b51ba4d977366dc8b11f266ab615b3e5a536a1ca1ba694f9186b79a60cb372738c71621626884686596266836cd3326bb82bc3499a169334b1063a66689863025f4f93bc3946e9771561de618658e516a344e75b43726da26bbac616e698a9326dc9962ee6384499a728578ab0cd394f916316d3e4b50c31f2588588c30f9162558224ab264639a204e9365b8c30b72bc588bb0b71ce2c4a937434433ca919a1ca196738cf6e43bcb13c5976747d)))))))))))
(br 120
(br 182
(br 143
(k 6 10 0x2f65ac1665eb36364bb8598a317621c0e25659d234b30bbaa6518b597a2cc519da24627ca726ccf1960bb9365ac6648d33cab334193574b199617632a64ccb39d3b)
(br 161
(k 7 11 0x598bb15716357ccf0cf54c9d8eb1871875d4346c7ac61a20d148d873121a2c7aae12e5c49d94d5ecc30c4a4654d7d246246c48e761c1ce9db4e67c3ac7386699e3923925a986af819e30dbd246372624b55d58f5e4694cc84dad62ac2ac619ce998598688cd1d6a98af837a68b7257d8f0e29896f57d30d6f)
(br 188
(k 9 16 0x61c1d63f8769365987b89b28c136679561a257854c5d0a9aea1923bc5d07f1925d5891f43642acef0a9bc2604e29b1059aa6ba9924286c8a989f2149b0af19a2eae89b10de9b11535d4396e41a25593b1d627c618ed6243ac9d86c986648c49b157c712d45d45adb90cd1366489db12136af819adcaa62ea6c824c9b5c46885991309b5d49d85a9d62bcc921419d5c4510ce9b15c4d11751a2ac852dbd1595745ad756240d41ee58c26d753345d0cf196166758ab15e4299216b5d42bcc915356439c758c309f2bdc506d1bd2d42ad5d2ea2be5d5f56245d432ebaab216b2a6bab722a6624c93126c8cf0eb1fc648ab1dae28649896c49b1c47d066d751ec1d6ba9bd54c2a6ba9630a9aea458af39c54c3acb5aea2d654dbd0e72bdc5204bd09f1ce3d4658c90e70cb2c6af9533ac0791fc9f192668324bb8c708b2acef30c394668659922c6738769864d95a03896a33c40ba20d8ad29d839d635ac336d8aa6dc8d88ceb7ab8822c579022ac618cf1f52d231edeb7231e3dc4ecb595e648a988b3b46f57103917a72b8a067a46ae8618b1a7629664cb1aa65adbd6240c32a664ad219e728c38e54cd4d2a422604096a7a8458e50932d513186739961362ec658c498f1b15c45c56b2b2619b20aeab25acb195e3625a8ae8458b32d4c333c30c3a28998957ca99711635ac37261ab22d230d3b0853d4d10ed1632e2b58b5a9a2d25348106cb4a535593348d)
(k 9 15 0x31d236acaf82d56b2be618be8ed5bc534564e70cd54c5dca98e195358cc30ba98f54caf861b0e4cc30c0c36256348c3b47599506914d3b4c312361d5f0654c4ac661a76312296bb93331e2c676aa6f2b562a619a678768e2abe2bec48c3afa19954cbaaee61867ab2b79972cc57c9d92648c5289f09f32a6496a27648d87089aa611a21c5c49f2269193b344678234518af93667813ea99927593b3b44ec68cca98157cbd8cd95355c5a5770c914d55d871535d4c317718938a564be98f30c19a5583bccd2ea2d4c31d60d16fc61966a9ade0c91696ccbb94d30c5dc9d849ad6c98638639a23ac16c654b4992534cb063ccb3944696939d130618ca9872d67799a169234d10b593630ccf48c1ce4d8d115a0bd48c1cedcad618f0935adb930ccb09198651863cc32bc1365acc32be63826caf8a9372344c333d6315915d5dc58cc31b11863627696332a38658d871c30c958d5d57c09b30d632ee1a2a5a46193574b1a7659873813e2d4c757cc31874ec57461aee1bd58d6b0b1986156728779a29191ecb8344e717714d1ceb58b5b1e6580f24d8b591a5599a16627c55aa6063ac61a22c666b72b5861d4d5dc1995acb7b7aac8c78b7b7a5fc6657754cc34cd9d))))
(br 161
(k 8 15 0x1561b2344c30be865d7526d6b0c495f26d5d16b2baa699e0cb9a2be9330678cd5f57919930c5e41535e4cf1ce37261b1e1895e4b58579ce2f25acc365d750bc8b5b12312cb82ea4db2ecd99e15e738cb97d2ea5e4c35755905655f30c739533ac14d2cce70eb57cb58ac82e2695ab2ea1662ea51b2ea6b1e30e11e1526885742e9362d57533c568d122c57b2e2eab7ad63125e55f30d6302ece718717d5ac30d892e63ae5f57b65c1466885e99a32432ebd98630e55af2ae830d7d061cc953430e57ccd5f5795a53b)
(br 119
(k 9 16 0x5d40de26d9d12632a5097911eb5b2e1955ad3339c0aeb3acc9630ad1771765eaea68ab217765c49864cd1246046b2655ad639c2b42f6bb8c765cc3564af05dd6b2a615331c2ea61cc48fabbafa0ab5ac65d7757430e65826ccb2c60ce58cbb88f30d9739daf00bade854abac485e96b5d4d114d3322fac385dcad274b18b594d5d42ea3e83eafa68996bc9ea2d217664864d6b5f42ac2acb50a11771592e624d971f4bd192ae86755d0af5e4d117933a5a4d596330d3b1631791775753b0be83e8decb9590b1b024996f06593a33a4485dd632ae2c6af96f23c126bc88f2b4c930c2fcbcaa67585d8c99732664f84f8bc9d6a980a126c2c4b191eb58ca8b1942a995f2eec386156b0b4b2e60428585534b08d20b5b2eba8c39635357115f31e35607b5ed6b2a6bb93b0b5aeaac933234ca82b9362b2518af15931e41828d4d2a65c463d594cc63c695591ac2eacbb6a192d5ac62be2bebe8bb97d2e26056b15d1535d5595bd9d0bbb3a09d5d454cad3242c65d56b0c961cb11750ad1772841e49d11aceab22b2174a6ae2bc9862ba2d4538a30ae8fa2d42c65d56b2c4cb011a50b62142ce84d8a3535633561ac2c617158c8f65d7519729cc348ccd)
(br 175
(k 9 15 0x6182de65d632341792de469968985a8a7196758654cb1864e829ceb1865684d8cb061d9726cb79862b42b4a73359d18718722c2cc63a7e0e718e5a85a99eb180b565d9d15ab18b1ade61b5a19e1866687381c4cd33cb305999a6386686696630ceb3b461c32ac38cd5a4c38cd5dcac856b8219a8f856af218e74b320a51e461c8b19d6658106599a7283ac8b0d10b33ac24c4599631d870619d6196d593a0cb33432d1339439c59865992344638cf18915a5bcc36644706cd57664d5ae6be8bb93b0ed3621dac48c4b0e16356454996ac8d92f4564d118e2fe618cf192e8870d5918666b3abc81927592619eb18b19c330e598664ef98732d131870ed1665e56330c30c34e619770c3624d6ac61ce30c5ac58d5932cbba26ceb2e33a33c1222a4c358d6f5741627583b4539d613e6697614a0a727ccd0ed324b318715d2ccd59961ea638ac99e08b5a42ee758f561cc319d1da1660cf2ccc31d20b330c1666199e0ed26cc76759758d4d)
(br 189
(k 9 16 0x15b44c6185ea463b430c568ed1eab587a96b0d14ed7d0c90c348c33a9db2a19248d7713b5f439c58cc30cb1869d8f55ad5d0d919619636432ce71dc61812ec098625e48c558e73d49dafe19730c63d790bb992244675811713d4d91d216332ce75a47284599ea68538ed19e2c6618c31ceb18ed1633347a861a26b58b5861ac619e30c66ab291889a5e14216676866a3e2d6998998cf356618e95dc2d431c679da23eb58ab8d5b3a618679d22cc99afa2c61dabb87a99e1770c744d5b4bc44c65d632ee618918c3063986625630e717d179334cf3d432e7386398689ad61d323e768678e50c31ce3b4a11d22468fad624627c6186199e0af1f4458ed0ed274618ad39c66ccd5e5595d433c19eb1873a2629c58ced166cb8678ac9425a4c39ab0cb91631c35822d9719731ca158c19ecb96661858ccf56c0e75acf519a226618458c34ec186abb0232e66d595e40e53356b0b59b21b2bb98699a9a074b2e534e71332b21925645357d65d770c30caab22b2728c965d3b0bbab62b6678c38b199e61a462b22ee4ecac8618deb2ab182f4e718e89b2e1d299ad6ae93617730c0af14e6c8cf30c7aad625e19e30d6b33437a5e8c319e3b466ab20c344c32e61b2a48c15e6186756b335770e90af625591590ac9968f861d951da1d2acb2e9daba19a09b2b26c8b314e2b4c31592ee11626c30cb358ccf16b2262d69d8c30b4b7a0d930d330f55e58f19a142186668ad564cb5348d)
(k 9 16 0x15729c58ccc93f5ac48c31d531635ac54ceb2d45ad330b59b11955e5633566649998619e2c6649da2b2332ab876b0261cb59335f41b165cc32665e42c699b0e4fc394c0aaea6816a6485e8f531d5319e0cf54cc30ed5dc30ca98e958c48cac844ca15ac564728cf31c45ad6d7861ac619e59833d6b3a5970c095955c44d6b1662d6bb9631593a5b523e17713e638659d63d55b0ed19519554ceb0bd44c6ccad9851632d656c30cad6f4a68679daac83e8c93d5795d43262c62ec2f4b199673ab21793d4cf15930c44c17acb858d9722cc3067b5e7aad61ca2f26c8cf19256d2305accb2c65e8b30e72d45d8bf0d930c64a76ae8be8c30eb1135a52f063a263d42b57d5ac142324c30cb44d5d0ca96b0d3b2abb97d5753b0b88a715e3acd90c32cc2cc6c86c9865d858dbd1691667a8b4aee192ae8ae9572c6c09962d6638ae9812e267a9a14a3d4226b58b58ad5e5bd1af0c39d61a230cb5b7abb8a995b2d6c093b5f42a648d6365444c54ceb3b46943b46f4ccad689858d533ac6057d276ce84cc4cc61c76ba66746c59730d6327e2c6694bb98155d4d05ace72de8986556b3d40cf674b798639d632fa089a6e3d56b2fa14d30ced5dc58c32e658c308d47d6b2f22b63d57d4ec23e6589d8659ea58d7918730c638cf48d5d624a9))))))
(br 174
(br 155
(br 157
(k 8 10 0xca9ad5ac749c23bd730b9976bb861b9e58dad33605dba677aeebc83ac5dcbb32a5dcbb30da11eebdad62445aca918758c2ed770c391a6c8bd9930f761cb1af2c487796b312186625870e91deb9830c778709ca61d735e5bf0b99de1a73bd632ee16b7cd870d3ae658c61433ae0b0eb59c230ec48364a71d60af30e619763dd7b5942cc37a6557b30cc98b59a3326c3992519ba1d67484f85096e6d8d186db9ebc8c3166b98624db0b29d66246d96e3125e4375af0d39466559d30c3ac61966b1823cc30eb2bc30c3ad632dc27c548bb16e6d8654c30db1cf2ed73326394ef5dd97)
(k 9 14 0x30caf3842f672a260e532abd8e15942265b830d7338559061861ab2594e1028d65384152cb9862b2c4ac619e1c2cb8ab8b30709463ad735645656514d2ca89b366d8385a30c707099f68ca31662ea61b2e0e515ecb830d9767cc3ae634619e2dd135ec3746c8668e52ac31ce10709865ba663263646ec3ac58cc316344c73cccae61da3a53365c0ab33c75b2e1d6ceb265b816ec9b7e186998275895bc578186ceac6678b187299e2e658cdb09f31c1466795e19a58c334af30d9738428c2bcc30e95cc1a255b260d12ace53bd59013676a26678bb1d62ea5ec6c9d636cb78cb99eb1836466b2e728af2dc5bc3ac76af6618508728ceac65b8b518e1d6578675132ac3465ec578518db58d9d1d2678b198719d5ecc33842dc5bc65d6330c32e618bb5ec61d733bd655dc11e7a86799a1ea05f8c75dce117733432ebb95ec983347a98e1812031ecc70a15dc2eece97e70a665583857736c6242cad28bf8cf624b706396e33a66b2eb182bce134a1c2342b1af62ee342b195216a1c2548cd3bc384624a916e3bc2bcb1b0e13a3bc5795614e14e638548cd3bc26cdb1bace8fa0675953bccd1b231258cd096f16365ce10ac97733415e70cc73845dcc09b2e091e0c716f5dc4cd633bc31c669b63646e8334af13a33276cb7867af661d770578bb9996753360465c5fc999951a965d9d19e26563384a130c3646384e84ccbd986639c218613a7096e0639c23959d2fc3b4548e10214ab384594d0af6728559d267819a5586c8a92fce10b198ecb8678732dcdb44d6b))
(br 176
(k 8 16 0x1c261d230b72261d15eccd02fd233363a47396a1d2123336ce851b52336d6b9e5b869851a46559c2bb8c48d2a260e1625775ac336ce8c2b4a2eec4a760c2ac635e5cd3b384d48b9b2a276654be97b3343122d673ac619d5ad1361c61ccd9930cf1deb192322634c6193a58c30c70992bd9890cd9930e158c344cd73c19938448b5ec491e1631ee3957b1a659816b31c9d199324e13a57719d193336bbadad085b4ed0e51221b62f65dca18c9ada6249b364364c34ec3947495e1861cabb830d6d36c5ec5ad6d3b4cd47c6a46b430d8958c74438466b4219a30d6d1af18644d895dd6f)
(br 183
(k 9 16 0x6c4ce9890ed1b6de86e8699562cc34ccf0d31b6638b719717531cc356430ccf85cc70831d7330c31c6eb26ac8694694e130eb2831ce130ec4ac66db4e1a63d410e6994623c4e97b3343ad630eb2442f2336479a664c6bd633d4b70a319e1462a46389d11e6985b89d32ce11970c994611e699d616e2fc65c6888f28cc99c230eb19b634658c6bd7b0ed2f6be8518674d323cbab3616365c950a311ec38d197b2fcc307a8479c2d387aaea346ce836cb31631a6618cd975163674d89932dc3245d4f52ad971931e358cef0b70d32ad7b59430c11e274c328c30cbf0db16d34ccb9662c60f191e519c130cc497b6bc2546399e2c63265d45d4d133a0a34cc6f4e49a6cbb365b8214724e08cf674748cbaeacd9560e093acd8708e90b33957b19764c326ba99abeab2bb81eceb0eb5640e4b62675a307ab62f18d89c912add97b34d7719f18e166bb99e0f50b29c22ca7a9a63465dcdd9d65b8274639ca3d43d4cf2cd63050ac618758d9d19b70c285a31650b734ceb0eb5cc5dc1d6bbac65985dcb70cb0d6aca33a32ed398935abb96eb19c26d8cc866c66d772cc2cccb1766da261a609934da31690d333cc730e3323324696917761c9d0ed0ed19e61ded58cc357c2f4769630d69b630c4ccb18c311111e674d30619a658cef5dc35abb8cbafacf8cc80c32759b5dd9d065cd35dc61877b36baab26685583125fca131c364d330c36c694c387b3125b863986b185585a8749561d25b85593a69850996222664c38ab9a661878daf58d7738430c5d84a96e33e0d3625772ac3123821525a4ab5dcd30b506993ae08ba99a364c323c1a35f4c39861bac4a867a8708c48e11a208f2eee09ea3a4d317e0d323c67434cab0a131cc39c219a769860d306f2ee70956658284689560729427097e1562a4cb1861862a46998e6d82845398e15214e699563a4cf44d6b)
(br 190
(br 78
(k 9 14 0x23ca1b2eb5813ec3b1230d5f1751a6738b997f09b1b6cb836d971c955d9b1c919739465cb9b32afab22be39c618668c31975ac65d9b0a913234cc39ce30eaf8cbaea7ab2a14b564352694cfab214365d950e933ed1abe75861d230c330e1d23346186198ecbad61665e474abe898cc8ccb461790c9af2c49362f22f2c48e968c136e08c4b4aad8c48d78e9684dd61c30ecd8e71790c919aa1b463a41862ed4315215e749ba1bac4b2e19636c7386e9865ec66a3e9d8748ed074b42e485acd31d2c38748758e91f48982d5573846eab615b55cba9931793d4ef0ef0ef132e2877a9a192ba8779d2ee868d793421da998d1ab6332332ad9c224652cad8b31a668c3853317964ca96246fcc3868d872ec68d1f57c30a6a42ac70b5e18676a6672439466b420739c2d09d21d2adaf62e61762d656cd31992d6d78759d22cdc95cc6f5a376c0ab2265b9896f470a662e61523accc98628c5acd314d44c2ad3367c47c748535332cc53474a2616661af611e19a8f8769661d674889b923bd750f50ed15c2ac768e25d59365d77)
(k 9 14 0x2f412a698bf3845782fce1095324769d62ee22434cc91c21951f4d13d41d69d8d11ce1971975dcab95f3d466ceb34c0fa2f5870f5254254c911139c7698632e32e6655f19713e32e618bc9cec38cbaee2761d2bbaca17e2ee48cd356ce12d42fc5a85a9c21a6564d10c0a265e9ca1020d33845dceb2d43ac32e69aee548cb8778d35dc3d5a50b71b630c1ea3bd775adc116b50d750bbb0e2eecb85fab62761a6bb952a687285dd87534534d357ccd02dd6b1870cf34d5f3d42dc37448c7d0bc8fa6d95225448c48d772d4e10bd12a13e5aa2607096a0e123cf55ac2a55f30c0e12d5110c3aee444a908116aba99a6387b88105dc5dce7186b59c21975ad9739260465cbba66d78b32f219f65d433d432ead8e08e132e32ec48e95ad130cb18939c778f74ecb518918944c2b244cd12642f2264bb8fa224e10d29a24a84497a334e51970998d33841ca999935ac2b6c4a462bc5acc35dc296478a69891972ee47ad615b5357916632ea19ea3262ee5d8625793dc6941eac3b1264d5b0c9aee2f2176a18e968d970689ce3a46d8cd47d3b2a4ab))
(br 99
(k 9 16 0xcf09f09f2b658cb719b07496e385731ec56c32e50ac66d864c65c999362a477a9656cab1972665ccc35dc0e13dcb1aee067ce7b3a312e09c21de66aeead973165027ce0b3aad9935dd8748c30c7a8bb8619ead18619795cc5dc7a96511f19e61ac632e3a4ce9651c51776757918933a5e4c33855f057963226284b71320cd3bcc30990f52d44e9a62ee37e618b1aca284e102dd972dabb8e10b1b4a38469aca408bb83d89d38432c70ac63d413a74a260b52544883793a06f384a10b5264b991f30dad0a11522ca708b199a05092665ce130cdb5ac1baac95f16a2a42f4548b51a25dcef02f5633b45a8d91bab685987296d0bb96d394ab2be61c5dc2cd5f0ceb2eb183c8815b4ed26c30c4443b488b2ebb85dced534a91c70559cabb82cc5330eb181e49b166768b19865b899963146051b2eb18b99635acc30c348cef3346245ecd19732c6af8748918ab28447aee0a958cc389d30c6fd6b15f1865ecb986196d5ac36c53433a50abe6196b58c1b65088f30d6332634c52ca3156bbb2e0a10cda9a558558a15ad770bb8c35ad8117758d330d31595cc6187485bb3a16e508334a107d364c30c32d56359438668d5f0c35ec5dd730bbb5a1422a5891ad59461ac6bc9c22be30c266bb96304a96e2ca5588f5ac5644796304793a16a36493152b5986d785b8bb99e2ee618698ed57cb319b2be5ecb986195f58d793d5a7)
(k 8 15 0x31266d135955b07094311166c3856516515b3958961ccba760dfb129199b5fc2263d44cc32d2338474c7ab3a5e4749c25b4c48898e165d930e13354b3461d25d59b1973121a61a362434c4eb3a918e93847aab61b730ead9af0d4b26e98674e11d2342c4b4666ccba76bb8c396506193a30e548708c32d42a4c926c382adb3e1861c23d49b5fc5b47a91318667da309d16a19633cf50a93242a4c316d68d970acb3a2fe2fed1a222caba99a2761b632436d131a64386498602d5af624648e921ce10d31de3424cce10ac9923a4284e165c9d0bab2e668548cd1c132e266c4b5e7aaee15e1da324c347d6b))))))
(br 186
(br 102
(br 119
(k 8 13 0xaf1961372dece9635dcbc9431465b85cd3708f3726548f2b258d3758d972ec69d3330e266b898eb58b5ade2b2b08d793707b26e5f56b1766ac58cd89872d6b7aee618c99632b22fa382b78b1936b585ac51aee5cc5ad633b432e9b8705775bcb0986076ac69b8b7986bc9b62861615dc8f1975ac29c768cb9864e82842eecb936b58ed14e1ab58cc331d230bb94631c0a529d950a75e4eb0a70b121c26cbd34c2661874cc8f1995bdaf2861da61d790b13725bcbb84198e5e85dc2ee479da63dab18f2b2998dc8c75bca130c26c56cd109b097136768594a3344bd1770a15bcc336d53)
(br 161
(k 6 9 0x31e1ca55ab20ed565612de1362acacade63cac8b79ba6186788718669aa62a67696b33d972ae356a99861a6348b12b26193a63cd32d6664a99562d6b79ea2c21a6b5ac6027ca763cc396f54c5b454d954bceb)
(k 9 18 0x444acade1ab67499aa61b68f836c67aa6bc8cb9795ac5642856b25e1ca9185385e513055ad65dc7d394cf0b114e4ccdd1863ac56c13e2ec998b32f29b89d30c30c2f41f59d166bb859a5e638508851ca224395990ab16331cbe8f2679da1da24666c4f899aee11f5acbb9862d69798e0a718633d790c31ca2b2112409da8f8bb8c34cd531530204ed54d1f5856d26c27e18644ccaa6eb2891ac62ee48d5b1772b2998619230999375dc26eb2ac6cead62263acb19595e4564918bb8ab31eb58b598f58d1f0ad96b0b5986b7ab22d636c2e2b096b3e5630c32de2de478b32f27a8b193314e2b2689ca09d30c5bc61a5e75b4a1ba31c9b1b63956b1772d66885ac9b3b444d870b59774dcb78dd0dd31cc302755b5f45f56b2c613ab785e8e516b36d3716b1625c42665dc7b193246b289f186ac98ece85d8ab0d5ade58c266bb9632d6769861a230cdb1d6478b996f2c617758cd1137654538b79862dec38bb86186198eaca66598b585ad3756434a4dcccad6b18acadebc8b58998ab5dc5944cd595bc5bd6347d9712f1231ad186b597725e638cd8acb1e5dd6f0d1aeeb0ada5b8bb87a847aee2c45dc689cab58bb861b2a56c177564ab4cc6747240fa4eb3abbad615b0ac98699aee32e37ab28e08c9b2e1a272aeeb591ebe8618e08559c15645656d5dc5dd711a330e1a2bb855986b280e523cad36c19d27447aee5b87c847aee11e11e6e4e51c15dd132ac33c13a7ab8261ad6b78ac86daca14e91ac20a72144e833c43af2136558a71f4266bb8c3af2478b59790ab4cdaf0c79875e4b317747c23cbc89b12328c5384096a1775bc999560812d4919332cc2ad1f5b43dc19e2f2558fa0b32aca70bd30cf51d61861f216655815c8f1125e85988f204f52d5c154cd3)))
(k 9 16 0xd30b5a866e9ea18e1a664a2614e2ee54cc33ac17ab68648bd16b2a6b69de3b41662dccf0b596e2ee0e652d532acd105999616650cab0b354c618a199e7385bd6b2a62eebb8c32ca638ab19eb58c35bc192428705775bc324bcb02a995a2a62d654c5dcab186b797a0c75ac6e423c7f156192b7855a86a9ada32e156b79570bb8f232a5dc5dd6f665af0186648fab58389a354d8116f2cc2a6caa86be9a67a8688cf2a609f31c31d530c72dce90ab2d65945845acc0afa739a6186156739530b785dd332deb59a647858cd32cc54c4eaf27a82ad6b2a6b68679da898325630c089b2866496f0c9584b6a5e1365bd531ce25e302bb95307796d13a64ade61809d21cc09922f473aa62ee5b854d6f30cd33acb50b525e196584e702d4539626985bcd32f55316d17a6d832e6393714e18e39d3306ead668868af2ac864c4dc998faac8b50b715668aee1331a2332b59795656d2bc19e15a658d1674bc825d890ab1652465e9531b6638a98c49b65f8bc977312156509963121936256b33c9b0bc96533c2d65e98ebd85a8be8bead63445ad6f2ac4e86781121c822ab21a4ab5ac2b2559ce16b2ad231b6568b28244ab5bcbe97a69a26728b59331531794dd4d18914a3249d11316b2b2296a98a59d6c4875a6e5e855c5c56325c5d9861594dc26c2d663a262b27597a34ab087a85389d3ad6f16f15926e578b5863986274f50c33acdd0f50c32ee9b89d534b70618c9aa61b62a661ade4e8a9a9a2ca30ca996f2f4d305a8c354c7a8b1adea18bb99b25e5841d653836c9b1793acbd09b2fc2965a9b12665bcb31812de61aa616e1ea6488997a0cea664d94a30cc75b4d9))
(br 180
(br 190
(br 114
(k 8 13 0x12a3344e9c213a5b8bd0db1a632c334ab2a434c9195ebb86d85dd9332c5ea7619631c2accd15e8981561f5811812a4e10e15b438465a7616216263a2645854ca908917a2a56d1531ce5e439c2a553654eb15313a2fc558559969d8668e106d08f2b4669628994e15a16634c2a4ab5dc5b8334b691222263ca995205dd7910e34956569c216654c74c6cd5b2ad3b05b4ab2b42256144cd10739c210e2d60fa7094d2ac0bd5accd0e121cb75dc1c239d6b44d33)
(br 78
(k 8 13 0x5d848cef1b66686e8cd1b69d8648875dc704ab16e2c4cd34c15636ca916e0b7aee549a619636c6999a15264cc73842c43a4c919616e6d8c70588ad384cd44c1a69186e8e72a6ca8654d31c2758738e11ba9d831ce10e734d1322c5ac2f4a98bc9eaca9611ba2f4cd19632454ce10cd3bc374e74ec0cb6745357919270a26538b58698334b70a3156638439a6708708709a673aee16b34c73a26998e99a65ec61c325793bc2f2779f2668334b71bd34cdd0cb99a4cc5d96f6a42a413c2b4a91f42a51f0a95e42a47311f11e35a65c7d2d615a1c579334e10ef17b2be19acb9c217a55c1c2afa86356a99d6ca8d58bb1433a63a6bc8a185d96e3bc54b56758d08bd39c146bc9c29d84f86698e36c384d31ce8987080c734c69704334711c21c25495a33e6bc50ccb8e11f438450ca965439cb30e15e5113d4c3)
(k 9 16 0x1531560e105d91e778fab584d8ab12e14d2c27791e0790e27798e11e59986067146445530f71a6558534e131c0d27591e1f23bc7a8e25383c8778439c2b09110ef1c4d101b67b83e9a64d8af14eb5829a3bc8f30c1f5610b316127ca761c6bc5dca9b3a2c2a1816d772c20ba15eb0ada478f51661ab384713445ac3842cd6d54d332241a66d85b8bb1a67783dcab0f71a6479c21de1d634c8f15327c558c729c34ccc84fb0e1921a6348c38f247836c7791e448c704f9c2559861862a6778e10ab3dc2acd34cc36c1deb68f2384578d30ef19d11e5e4a19c2519a25686885dcef1563e8c716208f156698811b68897a2a62ac7383e99248d23605871a6b5b362c42ace7074b0e5e42b4d154c1563e8ad30c5bc30d5f2d6cf83e8e915aca84cd4d088a6615a688c30c3534382a6af23a46d0a68fa186bc85e553345bd5dce1023cc90bbaf2708588c91c41956f4ab0599a22ec6491e889a51f454c4795a1434442ee6991e2b4bd1ba7a864d6b14e0aa1b47a8dd15a156579a223e30ea99ab30d3b061cd59860f239d7954c29c8f3ac26c64cdb0f52ac2de156cbaee698658b701a5db112479b61b65982bc699c25586d8bba464bc1a64397754c9d9466886384188713628c448559a6708699ea0f27598613b3bc31cf506998154ce10ef23c57ca99d65383847baee156a983c8af30c2ac5b8c334d33334a9)))
(br 169
(k 9 13 0x3265bc6dc6cd9361c19d346af96b5e4c98889791a61c2ce8ca9de1636755f61ccd0669933acb1870a26c788f95f09d61c2f4b31131d63d42a4d6829c9d674e10eb2f5790e15ac9984689d09d1bd23e5e86cdbd2b4a930c1b331e47ca738429cef0c7b2a0c347da319d61c17aceaf2af8d9ad61de9999ac28af82a434ccd4cc23e2accd133274674a930c384324186bb8d5a26709520ab2a4f513b077aeed696b22666af2c789989daf21b35e4c31ab14329cb59333341869d8bcb66dbb0e2f2366bb9870bc8ab6f58f04bd9d6cc186abb362d6bb89795a2c434cab5e4d6b1e33ac39c218f5e46cd873bc0cd6acc318f0cd6ac729875e55f6054d11f0cd63c3622de5595230a68c6c57731e66819d6acd32c666b2a618b79bf044464b32192caaee63d9d2866881b64448d186c78619d619269834cd136c58c699465699a19a19a7b97a0e12b4384d117a728738e51020eb714c919b1bd33ac799538466cc7b7254af21560e12ac1566999ac782ad8f30c30c27c7b8e71c2548e5069b1e1a661993335774cd6d)
(k 9 16 0x3957b1ea6698f08999a0e13353b61c1869d8f51c21c2ce89d96b33585030ccd1a23953b5b41dd186568709a2668e91b15b40d15943256b3359d5dc4cc38466abe0e15b52f0b15ac0811922ac588a75ac2dc3bcb1344cd0b71a6898669c2b28594e516b534136cbad6b29130b157ccd30217b5340e508324677ad63e8728ef344cd5dc25e6694d2beb685b55f15f5343457708f2f217ab2ad67a85ac53aca2ee2f297ada2ee2eecb85596b4cc58cbbb0e16b2a45accd5e54d0b59875342d63e9795dc9d385b502a4e11b40ce2bce133414e2a54d2742a4187595b1187534ce99a778444cd0e12c45b4a913a2b59930cc71970ab18622218699819acea22688344e5152e2aeeb69710a18538d134d6d0db44c33ad185687098eb6986af861cc319d1db6f5135ac3941bd2b51338444da91d63d40db2cd770ab63c29d870d32260d1382bb95629d6b3343642b41a65ec7799ad88708ef1a6ceaee61acab78cd86fc73af644cb1977302b586ad7b11f5fc335870d59b22c58117f16b58cbb8d5af619ac393a618384669930cd604b1ad61c231e57ccd30d8516b2beca8af8af92f246ca98f19218f16e2cce519d4ec36c2cc9d95f32a2eed098f156ce99a2bea19a21430bb91ed58afade2cc61d1f334c35b561)))
(br 114
(br 204
(k 9 16 0x1b6bb92f0df8e73362d6c78c797919b565774cc4cc2cd891795dd4b2ac2ee166ac859b12b78b7a8616a3351f0688469da59b42b08529771222464c85aca51326d92f31c1b6668d302c670926698cf2d423eb196f2f25f8bc88f0ed5bcb30e10e12642cca531c372b795618e2fd3354c44c1cedb9935dcac85485f9d644cc084448f95a66aa62a69b85f85f9b616a16a738ca8eb2a4669a647856854a222be10ea99c22a675854ced56432c559c2c9836c559c2a981a27090e698a50b5a221966899abb832cc4ad62f21dce12da162afa26b78598cb0e734c678c71432ac4dc2b49d15613a8899abd833c48cbb8b7aa6558519791532acc71b614a2ac4e996708eb0d115331c5e45a89b2be67a261962cc558a9af21662aced3354b177063cab5b4738738ac96e19631c2ace71a6b58344e754d7738439c6985e4cb17e34c63ad689a66be8b18c395754ca58b59535bc5dcb58a5b121562d6b795a0bcb661a6afb3a2d6356ceb12a985e4ad13a6a43851315f65452afa23eb696a2be55c1c2b7ad63025bc66aa615f2fabca96538638528b108f19d58c5dca9ade47c2a5792fc31c5ad6f2dce10a91111e42aca11622c60e136d770e154cbe95f046b2eacb3a166b099a08d2844d84389b2a4284a514b15347c54c5594226e54850af27099e768bb8658e744d336142be1326d98e08716e568af14230e4dcd105b9a2638508bf16e31ced33417736cc731e1ee0cd2dcc761d930870cbb26bb8444ed58cb58be8bbb0e2da58ccb9da2ee196b19a20db58c699c1352b59c22da758a985b8b314276834d771af372b1ad6ac864ccd95633a31e6585646d9bd2b433ced284e10db196af863cb695615a6d8cd34d135bc5ac5dcab0cf2d65bc55a6e2de63af616f564bb870b4633a8986696617d384898d1ada5a85b4e119a0ad3846f56d2263359d5e436c3842accd33c0fa5e4e131ced52d65)
(br 216
(k 8 14 0x5b4d117b2da5cc5997e1a217aa984e9532fc47ccb0db4dd6305ecb7a664dcb79da2bea9ac629d851635843b43b5530ed5acb08b1a9ac08bb82dc6dabeb79635ac654ed2f24cc36d6f54c5ac76ac22de54cab5b45dc2dc34c63ad61b631c599da5bc1665b8db4dd63594cd1372c214d19a50d614ec156335615b4af036d6364c24663866a6ebd8c7821cd35ac76ade4dca991a5842a65bcad6f433a4893a2a61a64784d98e5e8cd0bd0a93345eccf3b5850b2826cad17a3356b31c5955319d585951372f254cb0a9a2de54c63836d6f16f2ac5dc3498e54d9d0b2adee0855cc0aa632ed38ab1535bd795b5131812c6312b796532a0ed5bd6d069ade2a66d86d8b73348f0b514d0b7374990d32c47685899ab08c48b78a999ac299514d5849d0a69b2162668db4dceb)
(k 9 15 0x564312ac96d1ec58cd38ac8899b519ab1ad6b28535631633355f0e14bc2ca335870991652d56d058d1f33a7082d5634ec898b28ab0ab29ccd5ac68463cb5ab233a899633441a21ba334914fcb1b2ab085ac5a933614b08c38c38bfad6b1aca2c616b58c916545ac6d93b06cac65ed655e5370b196e2ca6d8b6b362cac498f16516531eb69874bc66c44cbcb7e4cd590ac9a930a37a1d3564d4acacea260e119ab2ac6b5ade2262fe1d638489abebc83456d68c224708e496525e57d130b71b675866d795656f14b2a461cb596d0db2a46cd590eb655570e122606998944c549560d344ce75ad335f44bc356af93b2d6b08ab16b0cd57c6852f31c0c7a26bc8eb7148f83b4d596f0f9132bcba25ad9d11f62553044d6b0d35dc132638e121d2f346d29564dd9d063aa62acb35bc16f34d130c70a92de699c22de758b086895a6691e0dda467096b2a64ed1f16f0eb2d41a689ad67482cc5791334418e2ac8f88f344e10709563342ccc715f2a633459a3e76a96be852cb79952f42f56b033433454ba2ce8bd29c5a8ba2a62a6ce8ce98e7699e669c22f2ce8ef19d34cb682dca9abe4bd6f1532ac16e22d790e12d5371130ed564a998e568ca96b16a37476ac215a31c5a8dd3a5851633420a131c58463ad609b3846856b34c156c39964c8e999d19d5ac8f94e17e1361627098e17ebe82fcb15842b4638ab33ced044cbf54d7953581)))
(br 108
(k 9 15 0xc70c726ed8866aa63743ac6e85e8920eb30c5389b0db23ce154c54c2c6619c263865d592a69b99ace8a99d216a5ec3355f58457c57cb5ac223e5ac998649c55e452c30d6f17957c8f0cdade37eafb3aa98a98db2e661ccd8c3ad61c25e461abe38210a8f99d186b898eb6819ecb98619ebc96b26630e0bd986b5a662d633c334d8986b198e070a660e130c2dd771b657c9798ebf8e61636ac8f0f70e161c18ed5ac60c3624b6a660f531c3acbf06d14e254c316669aa61a358cc3ac2a68508c31d21d63a21d6c48659c24e81ce30cdd5ad5967416b5bc998b55dc9d8f50bb186ac91a05a8a73856115f061aa648ce12b232eb5b3a668384a198558458c5dcb185099266858cb7ad6acb3a26e33450cf51d62c6619bab286184c9b666cc78ceaee624ac8cd9a131263c61a5e2860990da3e8ac8d1186669662d6b18b58399861b4c9059897902649632d62cac796ab0826cb50eb29c58cc32f216a1a630cc96745ccbf033abca96df9332cd53061a3e2ccbc8186669c2ce852ac21793849931d6d66456caf85fcb75ac1326198958c4cc4cc58d6b30d4d1791a70e99af61d6b0cb1b6bf868abe19a61ac6b285b4ab98168c5fc63da358c564ab96334414357d576545fc19f31ed68e77251f18f6d56b09188fad6b198132a2d65956d61d6105ac4e9860d32f431dbd595130cf0c35ad8106787499d5956b18557c59467b1eb18ceab20d68f95e46198530eaf8ce98766c5958f0c92be66cd098f4bd6d5bc62416e34e6dac6276c38b1adeb2858cc2af2ac8d89892f21c258444d8967458c5bd8919d384c38b18ce986bdacab58b59591814cd4d4dda5)
(br 102
(br 204
(br 178
(k 8 13 0x708bb8a99d6222708db5e45b4bb9de4f8659c236c5dcbd95656c5b4adaf2688ac850aee1d644cbbbee18ead9613b43b4b5850cd10c3143345a319d166768618db61c5858f5b40b357ca992f16163d6d3ac5b428c638d498f36c7798619d32e51b261da598ce9a32d6156c39a6bb85ac7698f1d636d9d1a60bbad6284e12b41a659ac289ade2d60b35ec4bd7330e57c5cd6b31c0d33856b1da5584ed7b32657c50d6b16d63c2da59ae616644d875853f01b6478c73842a6478c72c469476ab21a731eb78c395f54c5d06d858986b585acef2d4284bd8d4b2e76a6ece831cb70b73846786d8d30b731c34cb50db54c36ccf5ac0ae5b8db15f30ea998f2b66888f8bf31e6195a0b32d454c6d9a22de61cc30b116e2cced0619c20cf69cb74dc384c744563)
(k 9 17 0x1232be2beb78b7aa614ab58bbaae0afb4661c7696b5dc57c54d872d6ab91214b2242243c9a2ac8ca96b2a644c23c7059d5dcac8385131c116b54c6755f604384778d1abebb9595bc0fa47ca1ad630d7b15f12f2a66883bd532bebca965687697917915f3b5771775bc23cb7ab62865dd6b15f61c2d6b7af62deac86982d461b8257d770c315f54ceb09d5655744427c678bf142070aeeb796115622226c568f5156a99a62a61b354cd33dc2c29797d27654c6545cd7d57ceb16327633a9195313e778cb95f2a62222de2d6cb95f61c6e4cb9b31975acaf9596756319718e142b795f2b2bd8b78ceaf6b08c388f9c23bc5dcafb3a32eacaae61830244d6b23e569111955849185e4e14bc5ad3b1571de57cb7aa61616555929c32eb196f385773725acbe8cbab22ee2ae58cb7aa65ac285593bc23c384bbb9eb089793b2d623eb09595ec2745659d0812cd5f08d2c2d88bd8bda7e65caf8afade18619730c63962b1a2276b0a0c71c15bc8f0b7a86a9850ce11b6558c396609f2d454d6b1868f863836d4b54c559872f60ab54c63d2f5bd791b90c347cb58648e15e43465e5532d61ad5bd7716f6e4296708a51921232d654cbbaae346a5912be91e2de2a6978c31b62fa91870abe1c22de64aee5acc70649da2a65ace12ac2a6b78b79533b4b5ab2ce818eaf9770c354c30cdb2d62acad6c46b4ca8224468c93b4b79592cc156a184bcc7a8668819e44902234ed055a8661b421ad5bcdcb3a04d96a2c66182c94e224e108d0db224ed47d611870a915355c5bd8715358cc3070986bc85e4b19c2b5855831ca93845997934416633833ade0ce46830c8d58c2cc2a48f29418e5485491e29452cab1e4ed4456d))
(k 9 16 0x5bc48cb5b5e5e4698bcaa61662a6618b73ac4dcb795323e6d857cbcaa62c654caf8a995f23cc73b42b257cc716b197565370559ee356b18b1b6616f58d5f54c57c5653715355c57c57cdb5bc3bc918b7ad62de2deb5923384b50a99de99857d6f0c39c21863c95f54ced1259d047db316357d5316316365cb7a6e1972de54cef31c55854cd69c236a64ac656c5796f23e156c7863a462ddd12d41866e9530c30c354cef4cc31ca989b95315723c5acafab22d654d6f67454c70a3e5395a1531952d46196b0a53b4b79596745ecd295f1a636d1f17b2be59ac22d62d62ee55daf16b30e2d55b2be478e0870ad628c5bda747c5bc999660a30b717a2a65491e698af9536ac2ded1854b2a1a62a44dad62a6565333dc34ab593b25e5dca995f0bb8eb226af9a55bd871332ae54c61d6f0ee9a73bcbd9a518718738469b82b5869834ca98c77058757c345592b59d0b330e34c8f8e218747cd5ac2be8b7897afa13e54c724c347c2c61dab7abe5c46d56b11f1ab2de47cc90ed2cc2b5d11d15e5536c45f46ace0abe382b58e88a595f58c1b6a59ee2be48cd32e215764d7d54c684be9710c95ac15276aa61da6d80d2af97d2e254cc33bc52c54d632be15358d6b384c716b1332dea9956ce83b55f31e54cb597d5856d0b58ed47c68dab0d35e46ccb1b0e1a734c6cd874cc57c57c6ac3b59758cb597909b026cab186bfad654d3369cc708f0e11775aca9a6629c2e699899ad66acc31da1774cc5195361d7d05b9772a63bd3314e0509c261d3330cd5830e61aae1eeb5af29b819276b560bd962769872cc58d1f5854d))
(k 9 15 0x12f1951f22de70ad632a34c384649dea98758e91f216b4dcb78b1aa67083a457ceb3242a6b794b385d167411e1d6bc8e267431ce92f43a43bc9b8679130cf30cc795f5bc36670870abe1c269aa6569616b42a6758c70bf15f2ae2beb791e2ac4fcb189f9633a4c7095061a3e38ac2708618ab1c2679da54ceb2be1d64d8ef11319e7385b89b18e7485ace71d62dea99a61965287595e16f3acc3276056855b1269ad61a257c6386bd6b32e5c47056f0d1adea995f34c8f16f2ccf514b2de0bf56ca58b58558c354d6f23c2de47b5e18e30c438c90490772b4d31ce11e11e1a6648ab2b438b8230c458cf30e3dc19eb79a6b58c76bc52d611f41262acd31ce2bc6485798e74855cc30c32de558ad96f34c30d611c10c35bcc795f54d1f3857d17d2de0d19862ac5e4bf3847385e4e734430ccf16f16f2ac13270a3e69aa60d347c5bcab166b08a98619de3b42be33630d6b2a613e5fa3e6242d654d6315f5e59d384c70cdaae58c978beae21b3336699ab1a22c66381da6c4c758cc357c57d3b1330c347d6b06197955caf9a70c30d3714324eb1a35f4384ed5bd5323d6d)))))))))
(br 162
(br 172
(br 161
(br 181
(k 8 14 0x788cf0b708b33c116679c231a6895e31e574634d10c68459baae8679e2579860c69a231a344729567898213330c5385b861b1e5783d4ab33c30c5b936668169675972e65958b1cd1db65d8d06eae6674c78d51a25a45796e09d254b497212a344ad21439c15e42ae64887a8e730431648885595a505590e2ca57829d8f0e5634b709b14e31eb299e19e2bcc3334d30e72e61db5cd950e0b4a6dc305b95e433237436eb29a57fc1ecf7372cbb16197694dbb1a34a634704ae99965cb9b4e1bf0689ea448cf024ccf354f70dd3e59767c2cad28cfaf23b6cc8b284ab72c6ace2ea186cc8374c319f33c2bc9d86e9866a8579a2de903b4e0b734c664778579a23e4c3068b3e6791231630d6563cbb)
(k 9 15 0xc6862d751b75e55708f8dd67c33accb6eb99760ccae61da488769825db4a1762ea2eab899f27c4ccb304d9ea7c87cac6664182348f51952bc568ab344cd0cd11a2e43d4579a27882ba57869bb630d6717367c15e30d7365c0788c169428cf773c0af6755d52d9733ec5815e3c4d128c6959503a4af33a5189b172ae8ae8c334d570c9ae60f930cd29930c32ed950bb08d0bb27c5c4c32ca60861ac62e239a3c4d15d4729da3865d47298d0790cd3b5931a20ed7243b5932ec66c344c31aa78af2c799e1672cc1662bd9762c55c998d117319762d5d34c55c9b0c59aa59862d732ed3307299e76a662bcc58d30b3654559a2c783858b1361c359caf1b719b156c998b1d6c7af2336336ab816952cc795ecdb16df82ec2e4d31d658c2546892ec79860af1e2304cf075ae6344a703e49d654c30b898f30c5d81ba5dafab3a661821e2156609a20c69a27898619e5d9da3265c4c78675736dc3ac5daae15630c2bccf176b3af2d983c4166429a619e608ca9335f5632f20c34cc4ccd28cbaba5957d0b8a66574cab1a1661a2618cf0c12ec2b4d35e56713305d926608c30cf182b18618c12741cce50c33ac33223e66cb316eae8ad32630c5d9a6b9b4e7381e261b2e344668c1176322c69630759931761aa39d8b1a52c661aae1ce355a733ebc85d8bc986c780d5574bb15d39c13e5d9a22cc334cc8af0cd304c347c63c63cc30bb1ce63c67cc369d790f707b95d2ecd51721d6668c108d07d2ec739a237a39eae866ac6664c365d734ec186c88334bc986b98ba8dbaf2c58bc8b91bf2f260b2618d62da70e50e199e326738394a73ad791a619e335950e716618d3c4cf04399a699a21753c43446999a61b1e0d35e4758c359d53))
(br 119
(br 188
(k 9 16 0x668d50f114d394394ed09f09f23ccd1d44cca69021aa5d4698738d53947042ba33457b826a8f20e7534f11f41aa09f3345d9863c821c6906927cdb19630c9d8e70c31ce1464f95e276558f214654c1f4b9156789a20a993b23c4f99a1162fa688f2408bb8b28792ee5b8c086ab269d822c99996344699ce1ce1c249aa67295a0d51e43446a9e22762ec5b9650a313e658f516330c4ec3e89f1331765b95e1e23459d33410234c26ce51e4172689e25691a14d2e418678854d5d31c30c2ba3e8f2579aa3b40aeac6619aa2d61f54d13b2a6ce81f5c15d4cd14d37a0f24095a2d60d532d3b0b598e28cab0ad1aa335530ad16e2e4e7394a10591ca2ba5c8388e11727c861854ccd5743347a95d2e4354669ca248c88a98f91b630ccd0cd13b3947ab1a34a1f47aaba0cb3945dc7495357470b3a3085346a870b3aae8a98e711a7287687d0e21ceba82ee578fa6a85f4d53d5c116f1c10e2ae9863c93a08f334156728c303491e6895a05788711e6895a5c433423c7295ae08f2058cc35c4cd0ed1b4394ad2840cb5c46889a172da89984d9f219a68b3a1562e4ed0ab2b48d0ad17d19a17727cf50a302699aee88d674f9274c1)
(br 197
(k 8 14 0x2bca318634c5dcb2aa619acb8a71572ec30d6f1a2c785d8d32c6738b9a7619aa9b2a0ad332274b198654c5bc234568d12ecd305d85da6e619932c61ca176469a607c98258cc309d34da56341a62bcb198632e4d82844d8693044e850aea4785848f2bcc32ec05d112cb85086395e58d6530c5dc4d9b61865b8fa050b4a619930d35cc55d5316e5399ab583a5732c634ca98698bb95e6185f854da90b72fccd0e7394284e91a2ce858c65dcf18e2d65797730c334db0f50b92ac5acaf1ce699aaae8538a99460c15bcdb0ba9633345bc2a65196f2c66698261828c5ad755cc664b897505bdb931a5dcc1284304d12c22b4c32eced0dc830d736758f0c7ae6d385d8478c797229c254ad18f1c1334a10a15cc634e718d2bcc35ac09b334c30c3604284a354d33)
(k 9 17 0x14b5fc8d2ee0cc986e995316f58c234694a713ac9ad60e1274584d111aca8c0977163382bf8d157431e618e74cc13b13eb98be9812ea6182e4cb1862dc578bb39d970d39932eab989b63c32eb98b99995ad770c09a959463c54d6f7043b5b55fc29d992344889d1772bcc31b63720f24d8c707916b2257709b0ee4896e668669ca09d2ac6585389113a6180c71e4cb2ee668489865b865c489a21965956b18f4ccaf354394a5063cbb8bbad63c9a21632e6658518ab344ca8a9a667295ace8fa2ae326c896f1932d63227695d5dc1a67393b56c2c69d9531755ac2bc3b5912d6bb8bb8c0ad630d616bc17764cb19a22ee5bcc316f2c6ae9330db1a24cc305630cd34c11acb9612de5d42ed7730d6b15b54d9d23c2ca3b57f2662d62de58cd9afe618b28728bbaba18eb599565c63d335cc2e2654c315357499b221733e4ae8ba8d397565d9901b630d3734ac6ad629a3b465d5d5cc65d6f6a439c34eb995730c5cd8f2a65bcbbb22e9814e32a61aea1869999a1772fe5cd5d0cd15d18eb98fa6a8668c339a17730cf53b416b5d5972ee2eac78ad8b98c3266cbb026454d0c88b9b9a6d83d430dcd3b430ca9a66669821a75cc5fc65cbb8c75cd6b3226547695ae08b98a32a60f132c63864c78ad66a8cd1f428cb191609d3e4334c0b326184ed731632e6b585faee54d5d0cb1ce17363cb78578c719638466ad6619534cd9d2842a65583e9761763025c8af34c15331ca117f09f65c34c7d2de5c864cab1a66aaba12619916b56ccb9712de6d9822e63325749118e2e660976768739534cce9)))
(br 112
(br 203
(k 9 14 0x19d13a0b730d1f07aace3a42c66884c8a7079254d504d8c73a49d674336b393b644604e4af2ae829c7a96e39c9d34c274575632c65dcb74cc2dcc08ad34ce504e9b613e658d319e5185dcdb0d366c32c49ad663858cc713a28c3d4b798134cc30b198618e519222787582bd5d32c639962ba5c8ad15eb185e4b70af196558659ce99818e4eaba51815e4896309b0e715e4793aae98614a4cc4cc519722b4244c36042bc758728af13a6585b9b61ca678558d51b627cb298ec98c20b29da574bc9b61a236c36cc715d266658519330a115d394cb13332657956bb85e4e50509964e89995e73a9619e2661c3116b986793b58c27c5acb74cccb2bc11e2bcd119317758ccf09daf2659461460b98f6518519932acb1aee12664cb1ad60f75ccb19b663836cb90bc9965b9d617216e4597916b16e39c2745c8951bc39c8b57426c5c89526439c4794e1ce2dcd10539022d26895a6990a19e2dc538b996326628c29cd30b71a627c6795e16b4ccab21413ae78d330c1429996b191574bca9a11e6a85584483c8892bcc30c734447899847aba5e49b13b11e5382ee999562ba61942ce830c892b4cd)
(br 217
(k 8 13 0x3b5810ad04695e2661fcad0cb31d93394137604a688d6747692219631c5393a5dcf762c6958d5ac39456891344196bb9530af39d330db18e76862cd31772ae5cc8f93a6181e427476b92c9af2091734489421224c9ba3942a6728689335dc6195a0e55ac5acc32f2a68729dac08e61b633a2eebc813a8f9da6d98e15a2accf1930638af5dd3319d5cccb52c34c5683755306e9a66885395a6359508b0f927429cad132345790ab16312657862cbc916264234569a2698a686e9a664cce8b8b1a2e64e96331d6b05dd792ce658bf1ee2ee2d2534ab31c6046058b177644b397934d330b198e7690a14e2b430d9d0a70c362d6b0b89421711e47c94e6043e59d15abc832c8505390a698ad15630cd1072963186a69da04eaf227ccb0cb15347c59d8f1795acab0cb2ce47c509861961967c8659423459d4cccd)
(br 231
(k 8 14 0x4f8c59462ee28c6db263165dd5304295a316669a609160434c5799a618c98c9ace31eb1815a429a2b986759354c64cb39730ad54d810429a233aa999a07113a1a2488cc94266986ca82a6db90a18618629c7933467d4b0a115a19a1a256b1a336a699d7241e4724d118f29d930b90659320ba1b4d318622c6895a14266b02bc831e69ae65c4bc96729603459d2f24282bd8b2f26696e15b214284cd99a34a1a2284cd62ca5956bb8638cd54c0d163c28577334c3032c32caf0e52fcab16ebb81eabb95663b2699854cbf0dfafe638c7872ae61cab29630639323a456aa66d8c79631655cc3355333c1a2b199906794272aee0e611f584cd30ced0c319d2a6518d316e39c5fb3a998c35dd8b1c133ac08abb2239a17730cb2b3ab98594674c9b42634c0aeeb38c898d37e0bf5959d5fc644d29cd39214d73474b020e191a6689913a72410a394a16059d05ca9a354f55e55d)
(br 210
(k 8 18 0x1952f2674f92ba2ba2482ee6396e39c5c83e4b936c26cf08f930c47ccb18457431664dc15ac5759d5a4266658574db2e45dc3556b31c5dcae9a62fa18e47d7316b5dcc36641a234caf034cad674a68ed173316ae96e2d61a6998af2ba5f82bd6b0998992bd770d360428c6796b09936d7331c0d362c731770bbb3ac5aba0d334450ade6192213a29d6927455916568e68952e42757913212ab89a609934d930f92e2b18e08b1ae263ad61ba069b161a6e09ba11656ad6ca85947a8244d37343dcb1b3ac58c999d172b38d3973644bcaba16b3026985597e16b2f215a5dd8b34c58c579ce5b82b4e730216e579960bbb363556b31d3313f0a513a639da04d19e7b85dcb734c34c568479466d834cdd15a579a2428689330d55ac618618d1584da8164d307c986b1816e6990a1b630cbbac6688618d12baccb3a2d615e664b198613e15e47cb74cc5ac6d8c30c32bcd13741b4408d12b4cd)
(k 9 14 0x4c8bc94e10a2b42b57717d39cd10b7aee2ca2caab96f2f2cdaba3d4d79bd5bccf8c78cf96f675690b2abacc8668ad1773162def1932c08664d518f2f22dece99966c7398170d6b0c0a7615a1a27b9b62f27385b8e734c34c768b7aba34ebc80d3344db5bd957cc2de69d5d1da0f2bcb7a15d6f47257932a6056b0ad15d674574e915d355995cc17933a5f8bc8d12b4f71771366384e95d19acc8214a719a2e422cad0a715a688428489815bc9934d530d30a134e14260468b3a51832c791a219a29a42b0233662da72ac33a6987a86ec99604c754c32c2e44689d15a699ce0bbaba5b96f0b9604334c08428cd34c15ec597731cab0ae8b915a699ce08519ac7842b2a67459d9932d6b4cc1b4a68ed0a68d506e9a66649913a2ae458f217727446b3aae84c86e89929aae8a684493a2359d15a488354a699d2bc6759915a6685682744c9ea2b4d35bcc317f1321b654c738bc9bf5dcd109108d1a2ce84c93a336050be9320bb91a6a89d674674ad3945746545bd9d344b5813a3c9962e663a665e44eced6f44cc6055b4fc5f45f4aeb8a0699baae9772fa6a8998689336fd9d0990c74cce966593)))))
(br 105
(br 210
(k 8 15 0x1932f20af3a428c5c99d3d5331a209d2244c9aa2e4568c107d08d344cd3d42bcb29d2b58c583758b0f92bd973022cab78c583e58b04690a8996365c594b1ade7a8bc9f2adb321d2488b91322e66755d5ac2143a4910dd3353316b16b11a304f5345770cea6632e19a1827ab3a0cd2de7a86eaca2bd8b1653a56b63cb709d1221a215d2243893a2642ec669827a8eb30c5e43d4c303b95a15e2b4669ba1122046089515a2e4f50bb10a22ce95ac19a7a8b90bb85c8fa489d2ae99e0930f91772e46a90a1561d256aca1724cad60b95dc6a96502e56f354915740f9244468b9214214a313210a569a21265acab9866d84e84aa9a2d2ae82554d2442ca488852b42ee534c59711996745c58d5ac2d2428914ccbc8594bb9221642342147d2e424499574d508505c90a4684295a6882e4ad10a13230c675792342149d304e7)
(br 224
(k 9 16 0x334f52ac5b815a66a3e0ad1cc89887214be9b639c2b46886899a274344344ad0439b61f2678b73349119d2fa4cb2a2ae5bc08d3d456ade688244dd6043045687cb2a6698629a1320d12e4cd6043941a2e68c33342b472b7a326be8f20c3177344cd17d64c274344ad6f4c15e4344b38449f21750f92ecc09ea19a578d99ea5d4cd1962bc1ea6690a1913358107a9125d956bb85dccd1775bcc096e1ba34eb78316ba99d3227a99aa98428275911965d9ce9983e8d10e71d25d8b2ade09d15a26c5790a186398224608cf3d4244609865d85b85b95a304264c3604dd0ad1722e64887497f5a42e41cabc95ac0a9a1ba0f527472ade11a5bcd10b791a60872872ade5683d4d10dd1640d2b488d0469aa4884e9827c976132376568c129ac0b3a0e508d07d0f562c9d3741963d49d15ebb96e085136658bb8408fa344f50ceb32b29562ca1562bc568fa6783e89d1561564d9b609d1127a98666ad61815fc2ee54c619ba4c8910bb96b2dc674f527415e4e8b499910a2f22747d2e4e909907d181534b939433a468429222ee352c597f06eb16d09792fa1ea1ce594e50b71ba36c850f51b5810e566439c91264d103d4b307d1ea5587395e3c832a2bc7d2d25c90a1ce3741e59d0812a667cb59ea30c9d0728e9674172738af2ee5947d1ba489aa1aa2d62ac1f4d50ab675770d554c2ca429b61662ca4d8a7172678c33355d)
(k 9 15 0x654a72d60931e57917f2d6ad83749914d2e41c4ad0ad2458115b18b2d653856af22b639c2dca734416e6e836cdd3445ac6895a1f2a6b024286180eec7ace998322b484e94d2e5335dc30c274e76541720b92fe4e9827c8ad2e215a68af21a1534254568d1332ce83167a96e33c6742756730cdd18b2f2c6ad617f5acb88c98c9ad2c58688c3266bb8b5ae6182bc91a5d8bf98f19e2dc1e4c08cf16ebc8728c587caf21f22ee5b832d5b19e72b3a3ead6032cab3e4b88659cabb855aa6998488db0b593a224f523e6185b86194e23416523d7717547cab11f36cd133463c56d9b2ee0cf1cacd9772d62f23943956b63c1ea618ab16e68860ae2b786e9930db08d39cd10e76045ac5ac63d9d5bc2e5951c95e45346eb027c90a122169274c10910b7274dd0a713a30cb90e99863d4618af374568b9afeb5856972cc86a8a6972b88558304dd15a618db34439c22c608b594e344f907d26626c68b3208b3d4689864697608d0af16e7c97106595672a6615e1f2394b70af0f51ba394b71f42aca70ab15e68ad615a2ac47c8f1575acdb07287a84d8af3e4729715ac7d33c16e3445384691e7a91f0f92bcc333455c19ab285c9aad39bf1861c30f55bcabb366782e5572fe172b38181255672fe5c82e4b71362cc61ac6d38265a7344e70e919e3926d8cd8489d233c244db7342dc254cf6745bc66d33326558ce874bba7387a986bb8332d79693d46bd571a90f562c6a5bd32ab98b29d21ba2246649912213a7484d8af394264b19a20d16a4cd6756b57597)))
(k 9 15 0x689733756b2ee7395e3265d98b5ad3f0cb58c768a30f51726383755d1da7586a85dcb59ba2b42c66e8ad3440fa5c9aae48374b59a2c09ee16b0cf3a46895e3b416515d2bd6b3a458c8f9b66382b4db3dc9107bb1619547d732d20f90c362d6b16b0c34cc2ed1f5cd8f1632b6be8d396b5e45cc2e67485d9ce999790cb0e91ea58cd51baae8cc9da1736fc3753323e61aee19d2c25a4dd0f735474ade4e8688f51613b4b5857461ac62b6cc96b1f24e85ac53ae62bab1818f58c8536c58d6b3445dd333dc5743e56b1862d66895e31632633ab1ad69f99a2e21ce6882358b1d216566430cf91a2cead62d6668458b59a22d66189937431eb598b11f56c63d730c35bc5cc644c7ac65ac595935dc5cc13a8f9655845956b664ed3044cc62c8986e86e97661ae65fcad830c688e53b41f261b2ab1828d5b05791333d730b317530d6f66c3dcd15ccae8b79135e456c3b56f44cae8769d6b98898eb136bc94232c0f7654659a25e4aeac6175182b787c8cb18b63d6330c0a318261ade8f9b615b304578eb31613356d93179060b4ed29930b99caaeac62b65d8749632f25757f39c0cd5e4688c09ca665730e51813443b5931736657f19918663ccaac619a172395af3923a4d08728394a10f762cdd0dd534274e78d16743dcd51d219a1aa7ba3eb9aba9d86183957309964cb1af2326326b98e69712f2b18678e7394ed0af0af28c20c51ae62e65bcb31860f1b5e1c95cd7969c1b67dda7674675bb58d5d03e4c31366e8619a23342845798e2e639ce50cd1ba354f70cd0a13945286395e30c1427293665a66bb85d839c7a93b2ec578678c715e4989d9b60dc9cabc996c980fec99b624c20c5786ea7662cbb0d11ba31c45986b9864ce904db26578de9828981da61ae637a2ece70c31ce578bb8729f239ccb0d53dd3316f0c71eeb8839565574304579861ea2766d99a32d635ad97)))))
(br 180
(br 181
(br 161
(k 8 15 0xb293b3541aa61d3b1a25886e8688c39ba578459ea2760cd61caf3bcb716532e1eac599f0c5acab799e13f3543558b1a161c6086ab2e1954fccb86847361cba9ba73839c9d9a23546e8789a13d42a4999c21c273b3a352b9b0e33ebc8344174e708b3859d0a90cd58c3c48b0dd3c65d85db727a8dc8dd5cd970cb8458c1374bb15e32e58ccd594304c38a913ab79862663bc32e33ac39867a93b0c35944fccb9870c34cc5d9ce1ea5bccf2ac5cc6fd8b0e503798612a6786195e3b65b854b727a86e5bd176574709ce33e62d7365c76c39c7ab723b6b986745bbb65485797333435a7a8d6b42aeb0e1a504d9761865385d8852b42ecb176d9759430c62d655bcd3)
(br 112
(k 8 14 0x9b0659624682dccb0cb30c9d0d12b417e26c45a9a06522c8504996330c16e30d9722c30c45b82568569a2548b182bcc365c22ca70699eab782a4ab0a915a29cd30d322c65cb7986bc8ce8e73022de61ac21875949d8cb9cead91e34a56c17d3d41ea2bcd30d515d274c33745f4ad7045bd6162c22430ca93261522ee5fcc79a658c13a448ad0892442b4a9665a50dd3546999327430c8d08933434c5889d21415e669a21ca224ad05696f0855fcbb9a62fea6952e0b3a34a181535c11a21a21a653857986668215bd2b42fe63d4d1a567415334c61b8256952bc8d60af4cc6d8275331165486e45f4e72a42bc274e70e6ce96508b09d694853265bc374568488a910a45b0219733ab986eb025955d34ce9)
(br 119
(k 8 15 0x15b08964c4cd7f1a10cd5941ce998d0b7e17633453acace8b182bddd4cc31ea9b820bb6dc34d932c6b28d60c35956f16509b2e6ceb2ec58c7865cc35ccb796517332e2e6b2b820bb1dd30d333661b94cdc132e175334224ad5958b056aca1dd65d4d6d41965482a4ad3c4891960b2618db0d211232ca909b14e274f933413a618349563725683c95e13a244669f26a8568a915e688164cd0951966a8658d33e41e4668af3441a6a695258b3a3e830e5dcb7b3ac593b3020d362c1ee2ed8b61cb7aca055b161ea6196359439cb2963675970f75848f031d652ac0de9722e9ce2ac2bc58aca6982ec7d07d2e4db3a465c548ccb4a7043945887a9a22741a2bb9a52b4cbb3a0e523454bba32e3d49d87b8a96745dccb2cabe8c08748b92ec788789ca1bd34c728618e532ca95342e65b89d856aca6d8b298616e1632dcce91a09d4ccc309b36ccb33579)
(br 105
(k 9 15 0x609af17f16516f2ee37e5dd8f6e59d3d43d46e56562c3d5791a92c25e42e6668469a2274274469820db334a96742ca7ab160b72cac582dca9674594cf12613a244c3374f9073073674674cb0d115ab297939c18f6f4569ce172b989995e2ba37456aca7483a4daaca6e4c782bccd0bb0e963d651e35758b0d095d1eade863d6f1a157426c1f4f52ec66aca05b9527c99631e11ed087496244b3a1db63c37a54b3a3b6b28568b2b3a63d995e4debb631eca9ad3ba6e411376dbd3a42ca3dd9d6fc15a418e70de8edb928996e18e5789316530daf0c374c1ea6755d62c6f4b29995e57365c37e302cfb3a2ca2b66946b5dd674594c09d2bf867d9d1d265d7318119767473b160bf664cb82fd991db65c66aca604b999f2febcb6615e2a4b78f50bb2ba15a54ae614d2a458b3a0e95cc17165c7d11e3d2c59ea4482fe49b022fece8c095e2fe3a6bcae633a738e63660f53343555d302c395d29c5d9ba409d2394ad0ad3442b4850ad0bb374c098217610a749620dd2141f4e50b73d4cd024cc30c13d4bb2ba1560913e4f53359776c6943a58b31e04894e6a8c118b2b4f55bd650274b71567a84d99f2f2499ee1ea0a744c57846aee2745c4728f92ac5888987c85b9ca558af0b75dcd50429561f2548de3e8bc89b33e49865cbca265dc13a6ccbb8fa5c8588b926ce732dc1)
(k 8 13 0x2c65791239c39c4498617333c5d86898636c2ec2ecc308b44c674ccac673b7a2c62c6bc99615e15e5489d09d1826e89d1825bdbd27e2f2b19ea04e8911825dae617932d330cd58cf713b17932cdb0688dd1965485493a091354bb18273815a54b7a27460836c2bcd508131c91594e90c30bb2bc58c374c305d2ecf50bb266116898c3061952b19ce0c32a45d86e95e58c58ce514d3721632a4588d16742a4689eabc9960af3a42a4668d130c22ccb1b644832d33126196b19ee1a2ae8a71a24886895a176588428c70578f25d9ba1ba608e50a722623c36c32ce520c6196333426c64c2c456976578c13a56565cb7)))))
(br 157
(k 9 17 0x47cb685d8d519a34275a86c383ac7794e1ee334b705b943354bb0eb1de22cbf1871655fc3bd8f1166085b85f94e2e42dca90a3334e118123e63c67da514e2e6778c99635b4cb1b6bc86b4cd9955ccc998b2fa1b62e664cb719d5b4be8bc97d50d8701ce6ea86c3b422ca1b6b6868d6d16e38579342bbaba3422eedc9630c391a08d30436ccd1aacc8668c11b4ae8f95b42da6e9360bb3ac5b4e72a411e5e5a131e5f4d69bf3565957f68c3565d97f62c302d58d58cd63d5317731eb985dcc7b56b19de2e61f23ac738dc9ab3558750c2745f431ea68e0afa5b4790b72fa7385358714d6ad812a42a423cdb0a92dccd1a11a16fcbb97333eae9c261862da11b60b332c6d9023465dd7d19314623e658c30ad36ce10428db15a709521a15b47b8bb1620ad19a708bb204b70e71662b6658bb18f0c391e709b6d980c35e55363c30d6331616e5e4b2ae62a62e6182c99b658c58c7b9963566186d8bc9025daee2e658d7f3bc2fab19731ab2f26858750cd1)
(br 151
(k 7 11 0x5c8e71d617d33ce91730ad172a196d3542a4678c71b332ce116f173182738d55e5970a9af2b682e4e71ba33d4306aa86394668a19ba286cbb2a0af28c659c25386682dec79962dce11aa15a50cf10b899530e2ec9f12a6e8708569522da608dd39cc30dd061a86738cb07098614e2cc2cca91c273859ce12da658de0b295e39d430a33843845b57932c810c78852cab985d96f32c2cab99ce18639c678cb0cb3dd632dcd1)
(br 169
(k 9 16 0x688678c99a6738739335dc6dcc9aca0ab02eb3a739525bc668bc86e8b1645810ab1ce68833a7a952152739860739a6334172739aa998152dc8f93d4372608b91aa73af21ea3e4d15b45341ce69a662f229a8f94e146688c306651f30d9d38418162c3d42ca699cebc94e3022666ace730c204619a277b1e1de13314e548c3b02574d31795b416739ca923e30ec08a18a1b0e6dd7330c3c430c30c69ae6186186ce8dcada739930e12dac0af218e34c61a661861e26ddbd1431a630270b5a061ae654981535876cc0a70e730c6f456af2604a9181214c99a61791792a48b17915247ca70e715a2f2c098670830c2e4d30569862fc5c9c20e72e4d51e93723e4c9982bc86e8d30b3355335b58f24c33419a7a8e70f7604ae9930f55bdc116f2ba19d704cd5946acad8d1112054b3a738c99eabc862cdd1d21ea6a868861c932a4ad18f061af2b3a9a1523459d704e118f0674f562db30548cd63c63c34c2a4c332673873b0ed9af20e12a4668d163cb7af264c5e58733a03457533a7ab0e0e76ad8f62dc13bc156638549a618e1526995a1a66a8cd0cd0a93d4738664ad0ad6c439cd52e5791ad0e12a42e4f90cd152cc9860cca665e47c9ea2f27398231e3d4409a2b681e2618498ab5e4674689875bcf51ab39c8f8bc8c3878b567396f59d435f40e72a434d8124cbb96f04d879384334549a68f8bc96f1de384b6aba0e764c2cd9d0698e10e12a4932de61b0e2b61ce3bc7085c4e72a4850e10ad34d650ad0e134d1f344db)
(k 9 14 0x698bc8d0986b38b72fe186c38618589a616730c69a865fd7d04983d5a1574384a18c3089b56548d35e56733c19647c739866db360a934c7085499e61cb1824d6310e5498134c2a4b19962ec558b995e998698dd0b71793bccd0a93c4322549c232e0e16b4cb8cb952ce8789660e11733b6694e72a46e8cd47d630b88f965c694669c2356c38668f91db1763b6709523c57959cc363c2fad59b30bb1ab63d9707c9a60ba1f26d952bc8d28c7a3e0f11c26458f1b6cbac60c08c3384b68ea870b8230d975f4738af34c5d8bf0f506f2bcc30ab32c2ac9f0d317630ce763c040996669ee1a630c549023e5790f9674e10cd0a932ce51810e11912bcd33a4156578e11867396e99816ed98d9ada99b0e0e15e40e1774d19b6cb8cb87057d66ccea66aeaee2c6316b79790ad31e1736cc6cd8729cae85582b4af16e16e608d36ccd139c05691f1de674cd05199a2b4d308515a70b1e689b60674d3182b7858cc5b3a5e473d7f1632eab999ac798632e2ba3453f075b2eb787397916f059ade6a8669b6ae8428e7344d31b91a661828c6c45699d34cd10b11a2bc8b794b29c36cc33842dc2f2344ae99e2dd8b186a1b361f2322675a50cd5e46756f0b798618669831e7095a334810bf9c25e57d16f0ad18f334e136c30c334db3bc33ab19790ad056ac65f4cd2ea408b199e5b9a23826755d5dd65)))))
(br 176
(br 161
(k 8 12 0x6acbcaceb98b899b2ce186b98b199b63430cb98cdacebc9ce1a633c33d790789723e4bc986c78b38769ce2dc176739861731864c8b685d9ba1866689b3e47485cccd5e58f5945e4cc8d36fcdb85798730c70ccf0bb19ebcae617633c34c3347899e1e26187497657b1e1766dc66474b1a18b6dcccb1e31eb7aca31e2ec36ec7b16176342c5b0e1a51e2c38bb30c61c3c58f58ce75ac1723442bcdd2ec598688ed2ca2e63b5792d62e659cbc95e678669d60eb1c25796530c1726a8b29a230e2ca6896616667868986186d58768409322d65c8b51863e4bb0b318230c2d4cf1a2bc9ce978bc8d0ac65ac1a23567c9990c35ad6d0bb5e58f1a531e17663ccf9861f266430d8f5b455d7962c6346186951f33264c6657969c3b4b5b3e0a31e2618bb1793ad8f5cd3b)
(br 182
(k 8 12 0xc39b91b6b28334ef1cab58b5866aca63ce116517719b5fcb9a76598b28344db1a530c59a76276c78d0857acab5b161ca19e173594cd3b51f0c792f1bf594d106891ab591f0c38b1ad65359d16b23eb29ca1a231e5fd3b063d732fe9d9ca1caa68c3a5e598c58d099d18b31edca760e56846e59d5ac5dc36c6e58b1b737eb5b4a30e5ac6fd8b63d651652c62cac7a3e1875944eda12ee63c39c6a8e54bcb3664990b9b1631e5dc186d58bb30cc9b422cd8b4ec62d710ed5343b4bb8c30489ce334664c30c9aeeaea765c51f0dc98f6856b2e458c31eb28c39ce37263cc08538b29766fce70cd6856b0b5b6e68c36eb5aca0c3695a11a56ac30cb34ed8b1a33422ae5dd9b03eb46c78ab96f0b55dc305a51a363d650db0b338a7457716f09b186b297763d871770c361d4d0468bb2d42d593302394294a68d291a15e11a538a5136c796333433423c8d3056b674f9)
(br 119
(k 8 14 0x4ec1869db163262765ad8b594326bb86d8274c34ed8b29a31a18b326eb8dc91acead67c8738d59734ecb90e72762de34c2e5630ed6ad7713b16b19ab281a2bba765bcc3866ad6186a69f2ce83e56562c8f18f29a18664d7706dac63265fc9316330c63c655632fed184e85c93e31e49ae69d8b98c363c665932c65cc64d951635fd3b16358ccebe61955cdcb31668cc987b973186534b95dc5342dc6d99ab2bba162234204689b52e56b18d27667432c3b46855d4ecb91735c42d5656957917727611611669ad616b24c2dcb5aba5a82ca5acc136c5acc73b4e9)
(k 9 15 0x9b832c6d8b73445cc518c33b430d372240c33353b2744ecbb9710c091eae88fa9a5c81ca5c9713b4668c7b3adc832ccd15e31e698535810c09a642932316538ce826c51b1e4eccd13a5a8c088f0cd62cb39867c82ca5358732a4c8639713b4604adaba748a68b98d08b99775355d0db0b19621a4409f2668cda96d88b98684d16744ed8d0cd5344ec734ceaeeae8f22961022ca3c99a674aeb320996642e4e51775742ba5c85c9caa683e58f14d2c4cd605791a12ca1a22baa68c3173099594534c32f2d38608d15c4db05c9b629a4c8ab14d39c1b67c986bb82359d0c33746683e4c30e71864ca9ac7808d344609ce4c97916718b2f2b99b93025c84e94d0b56746086d99a7c87c8cf1866e85c81cc5a972b985c8c696a304e70cf0b539caf0dd594e95ac4ecb59a118716a574eb18b3744ecdc91f3b457476ae21ad2744a8214609ce68815e429a2bc8b50d10f72de4ecb596562c124c09991f4dd2642f2b585ac7d354758ed0c59795ace7056cdb3b4b58ad9a1574664aeaf29d86696b5c4b90ae92215d2d6a6972294274ae8d32d466439c813745c4c13a409b14a2bd6b6742e6b58af2ca668668b299d35ab58fa0db1862bd6b05cad67393a1871d25c866830ccd67474ad6a68344850b595e5958b16b33a30c9d0b5aca5bc2646896b057912594cd16b2759d1652dec58fa2d6749ba7c96e14a2ba5a86393a31a62d3b5747694d2e4448992f22348513a5bc8f96702156737413234485674634b53e413a3756b1da2d4e90ed33abc82745ac891027c99ad886e8cd60413ad695d244132234b512f15e30cb59ba25e1729d93a17709d5e53b33aae8674b295d1da4497933599385a5))))
(br 184
(br 181
(br 188
(k 8 13 0xf7332cd9cd3266bc1a66f54d70c3b464cd31936f42da698c30b6b2e67ac639265ccd58cb18d55b4f11b10d33546c5636943556f0cf9975b4c117d31ac999638669459d930d365cb781f2d8b2e1e26a8c10c15bd633d45b40f16f56d67cb799363db90c11cb5f4c68e5b7a72431ab3997326ec807a87d705c936669b3ea69cd5cc2bc618619de32a6945cccd31a698cc8dfb1a31ac986fcef8bb6346346799a65419ec6b2669b6614d2fa69433ccd34c7bc679b36647b86e58d58d971b131a66465da531e1f2182738214b5355935b557)
(k 9 15 0x1ea334aeb2e6d430466860b62b683b4738768e71dc3d46eaa61da678e20e163433c32ce737433cb19da1766e8659eab386d8cb1bab191a0c3b16c696d54c8506d18d2342ced39da1ea668dd18b2ce5bdbd16732cc1069ace34a634cbb8219e34d435341a6b38aea8658c3d430c62ce758c32d871872c6c9b2e2c6286b68b1b2e608768e70bb16e6e8739a61ba284cb4cc3d430d8f5bda90de9af1970cb5b5670dd50cc1664a914d01cce1634dd14d65c5357f0618c3a9a58d972ded78374c6ac6c586e58d302182c5ada1ba0f531ecb86eb6a63464c2bc4799a605c134c37468430c57b2e36ac69a6d2864c668a9634da8998479a6cb9c214a2a42345a8c114a2a58d0cf3aecbadab38618534bb060986d29ce0cd34acb8c5ade7a8cbae6a19f22da284ae850a9a16d3d4ab877942668de8c12ea7682bcd52da27ea68d32ea3e80d53b2dcb2e63d630b98d5704b6abac58bf87a98b5bcb9839ced0ed55c5cd5d173535976bc6d46e430dc30d51b939d330f726669ada332266dc8d30d37058d0d331e5cc4ccf10d33341a6eb9cb6945b4304e71ea3347694d2a4634b6b26cb8a6993385670af1a630c354618618ed30429a548852ba698c797673859d8d31661c5345b58d0cf58d8f1c936a61d972de7a85d839cbb29a578c38c3b1a61ae6a197207098e2fe69b0229a29ac095e0af34d730a69aa1826e8d339c36a61d730d318f33d430e6ae659da50a50a114a27e2bac39bd2a4609ba37a384ed16ae0b1a2aeb7858c332dc8dcac673b4e31e5a8739c208b62c89ae61a62e6708b514d63caf0b50db3855765ce9))
(br 169
(k 9 16 0xc998d0b957439c7a8d51ba2d42a43a4b56046085e4f53357d0b90c0afa5a8738e917d47c498f50f51d2a68dd2a41ea6054d1ba428678811793d4cd6cc19a6887485c9a22a47d0a313661861b666d8c382a4dd19abe83b2535ab30ebc8c39d2768bc9871a230cdb2145a8d50c75344d8a130ea699a16a14a669f229ac0876821581534b90cd6641dad88c68b3b561575e59130261d4d2a430e4586d8c73b434cb53a5b314d1a214d6cc5e4cd2043a4b38aeaf24986e8cd29a5280b9534795e41eabc9b12a4cc818ee69b52a45a9d276b9e7084982c676b0e3527ab166bc6a499afe2e62e636c7baee1cebf8eb8c99dac3af20f73d43b5a71571862fd575cc1b6c6b266fc64da70ed5dd791bf1ee4cd7f0d30d332649b5e2662d4e96cc36a4685098b2f266849827c6199abe9ea3165d4c38bc982172182bc9ea76834d7f0f561cd58d59875cc5bc5bc3a55d61c55c36ce764c5f4c3b56bc8fae09de1823d42d51f0d5859ae63d5772fe336ab8d59b91814cd670468d49da6084d8856c434d4d0c115d34c5a9aa8f97229a29a8f9b108f9a658cb39ab6a4186d89336e4356d4933304344998dcb62cc9523162ae1866d8936c42ee47849986d19f21ab0b964d671b95dcbf8548c11ab7142ced59aa7a86cd672ee5fc3842e4d5182c9a3e362366c98c9b4e5fd65052cc16642eed1b221a61f2d88e19823559355d795b433c668f71d62ac2ad870b9aae59cc386ac9b0cf30e375b364c930cf1a237455ccd2942e66183c5ab59c1a239d790bcb26d5b0e47c1a6c685a8519a2d58334eb5e4644b38cc9c966c356b9af261cc355c33c34c75aae1ea6191f5bd7d05a8528d12a4c3066986608bc8b90a730ceb0c339c6ac519930c355c35661ace5bccf3b543)
(br 151
(k 7 12 0xe91f219abcb4a199694bcaca2fa186a68dd17d29a344748cd1bad29521a216ac68bc9670d158ccd0a919a618b9963534e101aabe86798f334b50b319e68849824c52b4e2a4cf17d31e6ad6f30d6305a8e719a5999e3543d4cd1c2356738dd30c39cbb0cd3ad670e918629abcacaa1861ccb9652d430ea19730cf58cc314b32e58cb29a20cd3922c6a5b7264c59d8f5e56d)
(k 9 16 0x30ccd2ba25c5d8bb96a6a864ca59da1da52d770d13346a4c79860b39da36d6d33cc11b15d46645b59b34a3621b12d56d036c9b3b446982c98344734b56c46aaba0768db0d25b5b1214734d518f1da36cc13357902c43e86887d18f1e4b5177224b733430cdb0579a235416e6890a302618688c3334dd06db620cf2ee6a96a0ba60ada7c86e8ed0ed16e2ec574d51e40d32ee5baba5a8286329da609d21c22c66682a4a12e658c2ed4305db62b39f20d31c9384a90e16045d9720e11a6ab826cd31130f2d599a2ed790bc9720ba548d53c42ce76861a861da67d730d49521e23b4d4b62b18508c323e1723e5431d2d18bf874aae17d3345c84a85d2a42a4f114a618ae861aae538748ba9721ab5ccab96722ced66c5cc286a5ace2ae1b355cbb0af15734c7b99a366172b69e2c7af2678b391f2ba1972caaeae668c30d870b393e2ce619da2ae1a6b385c8cb9d2ae8638c319a9f9872ba152c094b0933ac518cd2e4ed66c5cc59ca5b36bc86c466986186362d59632a414261b4634a2ecc0b0e0c37257963cdb17316365c2bacb9d231ab38aeafe152c3850d870b74ccf90aeafe65c30cc6ace1ab5b5871970c6986d88cbaba1a699899b0eb197235259c2a45cae62e658c5c85d9d27682bd63058ce134c618cb2a53316d054b966ada5302c38658999723a4f163c16d2867894b6acc381a6d395235458869972b9af215d3a42c5790af07095e36c852e45743e45b8db214d307098634c5cd5d0db19e7698718f30e999522da1da1966195278b36738b99a31c931a2e6bc99736c0cb23e548cd36cbc8bc83357934c2e58705b976d587c828ce6b2e5cac6c78c394a6183a46d4c8ac654828c618f22da6cd871c90e4952da866b22b19720e10f130dab5e4ed1910769861a65b8c89ce5c831c2a4d32dce919b5e43847885c99a39c528694d31b961c1da618e76aca95b5335dd4d))))
(br 192
(br 112
(br 116
(k 7 11 0x22c3b451952678336ae96b5345dcb5aca4bc574a6849946a998e15e2142b4ae96a7581065f9532a45182b4a92e42a6548a98a6ab659456c932643745ac5e55361c9faba639b60bc9ceec8568cf1b433cdd16b1bb5acc684cafac783699d5e4ad09910e6eaa616e5ac5ac5a9792b5650951772a438233c5cab6152bfad60da26579534197534e716b2ae61d531bb5dcb2979574d3)
(k 9 16 0xb6ad654cad0e53b42d654c8f574644b695b53417d2b476aa61863b45288515725472a9a8f8d68a6991574574e51da1915745d28462cad9730c38c3ace13211e569a6e0823cad3956b076ace5b52f16f2b65ac3d57316b62c5f5670569cab6aa61b61da2e87286d8739a630c3955323c152a9a3e56972dc821cec8a51740baa99ba23e2d65a8a98e6ad60db54cb58b59535f59d2da5495a2ae2face859c931772ce55d7d0ddb3a6d8ed31ea98cea5e0d39932d57d5942ce6e9a506eacebe9cd02a4729ad56cad1c13759d15b1bab6ad62b65cc06195299ace1ce152e0ab6b5865ccea76aeb8a4cb320345b1734711520f2428b2855d3b6341a2264db54c2a65487b8e50e51b454b1ab595a39a276e286889db8a25e4eca96ac5ddb515a6cd532d6594e29ca39a77459dab1532cac3b620c70a936c99664ed0cdad62ce9784caca54d6d0d0a761e5715772a6ae8126cdab6574394549995ac2ae336b59525745ad776842d6b3a5e1520a91caec9b65ad53674214508ad17f2ae19b19b63d5b2e612636d570ad5acd304c95a698569163b55b3d21a63b4bb8db1737a5536ac197376eaaae33eb6b0e5486d98714230e3d476952ae834c991cd17416b7345d0cb67424d6d2a43b42fc558da50831cb58cf1a6369620ca1743ac6907309332c990459a623cb92b4e50791570db6746756b069ad636cad2a41a62bc729872a56d2ba66a9abc8122b586daa66684797d1a21a65f8cb05acb55b4c30a30b2b1659cd30732bc34c5ad672a4dd2641652dcd30a132c54c62c8f2ce11e55cb39536745ad79334850619322a630d6d16d069adab5b8a3345ad7d0b6a765dc55d6b2ce16d5f5536745d1872d656c2da618ada6634a4dc70d7f11eb5b3a0e6ae654854ad6394a10d30548d59426586997236c1724599e4284c86585d2a41b4a13942145496d33579534f9))
(br 119
(k 9 15 0x7399617736cd30498ab34c29415acf9266586990e0db18e498738d987d24cf91792c4b534c4ccf726c0b93d4ab2e60ab34ccb5dd5b16f1966185b5a157457434cad1da2ee3a4b5af22d61f41826d8b7334f90668b69825acf930d651570b68ca9a35e5571ab5dc5956b30cad874aba2ae5ac6646d9261265dd5d64c2fe0db16ebbb3aad97d2da09356d6b5cd3b1af0db73c9f8d317739432c36ccd0adb726a4d78fa2b65dcb696b23cb90ad0cd15e34cb12ba2ee5c8698bb8ab61ca91650cb39cbb9cabc82ba7396b34c2a46d976152588bf0ab31ce901f4658db2e48512a2842feb5863cbb96b61ccb1b65482dd6b05b9626199a7ca9a0db182668608b13945ac768930c336c1a2589561b6395b91e429a3e85e5772de0ab5e58723c30ca10c10a52c4c3b1631613e668c3a9a5b42ad796e4b91b92f21863566d8f20ad87256b32156728c785a956072618429622f230c58926069344db34c4cc3b8ed1861863b4ab304a902c4b515612636c372ad96f2ac4ccb12e4d30ed2fc4ccc1076936639d20748fa5b42ea559a25a808f2154d34cb69722fc34cc119a156172294d136c2ea6087d0b95345946d8b284796abe8a5334c33e553)
(br 105
(br 166
(k 8 11 0x5747a8589ca1ea2d6668ad8cdaba54cb59ca548548c892a152738a995d2cc5b44a91e1ce54cb59ca1f4b915d05b8932a65acf52a42ae5ac24d532a429c459725dd6b1b67056b2ae739651b354c9939412654c6ccb2ad655ce52c57904d8ba16d23db30fa5ac7d2a472af23665b4b32e45ac2641cc5aca91f59d3740855e56b1b614e6781f56b2dc6199a19a1ac56cb59652f23e8b32c4f90790a995d2d67287d2e40fa37499244254728e08bb9532d672932244ad07d0990995ace5072ad64a8398da5897f31e5dc73ab631eab8ad95361c24d3302658d1ccd39a55ac54d5d2a4e9)
(k 9 14 0x376ce9a136a79c5fc334b90f933cf559cc68b38b999a635790cd1d235a2eedd8bcb3ece96756c172c59790669995e439c5f4f96755b0c69ce1b36657735a2fa08f2accd1ba7caced295d16f07b9b615ac6af21f21b45683a4ad63411ec699a08f3357959c186b39ba0b91d23e8588e90e9132bb8e926c65855a267395a1ce26d9d09b3741f22c48519666ab60c31ea2e49933213274abae082e454ace1576e59b18d0a90af59db90996641a723cad0fa5c9ce3821266746758731ead84c9a10af3746e58d59c6e4d08f762cf91c50e56e46e4c79a732634ee19ce66d795b42d60f26d99a3042b56d1d916b37412a6eb622d6728b5aba1d91cabe8b39ba2d6ae8b3adacc83455d1822b57926416b182d695a182be84c9ba574e903d4d2ad60fa6d8b5186668748b5b162d60fad8acebe8ba98b1673164c84c9d2694dd0b15e4182f684cb6205ad67265ed1825aada7caca15a3740c32a58d2ba31e3e4619ba498ab87a99e1ea594679f21d63d4c31650c59f27a9560e91325947d0a92b4e70f3b0e0876ad670f9152c7926be8d38f90dd2f2b28f715d1ba0a92f24d95a74810a5a9f23043047c9521ba3045a9321565c8cc8a92b4f55ac1f4264dd19a1ba2e4b595a15a2144c9a209328c548ad30cdb0b515a0c32b51f33a56cbc8850e907490a568f96340b11cc4388f9864c9ba0d5ace3d4498c5b92be8e685395ac68dd055d8f1eabe8679bac895215230c29c2cc5399e7c8b59621f22ce5e56b2ac5e4548559a26d99ad98608d10b9644e49a90b9664394a91992f21727286d8931ca664a96e46a4574619b619b69c6daf23521572cec8af2d985e4abb22c78b397931eb585bcc7b52be8368d68a93046e85c8dd395b90dd17d675992642d609b714b52cacd83344caf2132b58bc9676c42ce5a982dc8b79675f4f95b553))
(k 9 15 0x15d15739c1ca67ab61961ba3ac738ca986ab84c8619995f55d4ec13e2f21866599155c27d73195342aea762b65759b14d69cdb1992b65bcb3b1e0e95cc99872aba5bcb3aee18d0c35f4668679913b5674bc26644d6b17f18756c3dcad9f2a68bf96b5e40af1eea6a66bb8276655911f2adae65bc2d4664749325e4734f95943a43b499a9a1b37048fafed49992f22b63947c9d2b283a434472af23e565266bb81d2c8a761d2bbae61865dd6f65c4ec4ece7186684704b9933326342395791d2bb8bb9a15955d2dc2d4688cd0691ca5686e4e716b6842f2b58b366c5ad7d25e0769b6608cf1d61cadcaa61532d66da9a5c832cd11d60a52ac5accb16a2ec2d63685d304e70e73741822a67289f2e42e4609961a25d84397e6d93219e1826887284c9672d43e99603356b1f4b90529824ecd136c59c4c9ba19e36cb33e43c436ccd0738cf0d2569ca332394c107385357954c23d6b0c3a9a599ca0dcad6ba82957515aa9b32342ae9720a5926bfaa6156659ca226738c30ed0399722cc2ca3698232ce536c574cc98b374990e519e182182619b61326e9f24d80e756c991729d8cc97959423e30e599331865c8adaf2a68132688e56a4dc84cb321a2395795ac56c33aad9795ac978a68688dd26460aca7c96e1f22f259ccb0cb2fe30e5c9990d115b32ce5065ace6084999933ce719930c296bc85f4d13a2d58d4899024cab305793946acf91a716b3943e472b56dc8be9a70dcb222f2d3982ccaa62ba336c384f8f963cbf8738c35ac1f26d8899ce2f227c7399b32c61cc319d66557072b4e5fc30d8f33232260aa69d8728d9872b1e186b599359c5e4634e5332a9a5e27e073b3e63db96ac23e4cd3f7a45fc54d8f0e72bcf4af20ed3341136457916667839ad632ce505ace72f26fc978c37a58706d8fa394668dd3e54d2a56d))))
(br 166
(br 84
(k 9 18 0xcd1573ac73836cef1d639cc30db15723e24c73856ace116ae9862dce10499862fcaf1772661c25798e31e116b995d2ae6787087089330c5dcc707d14e30ccf0ed0db3a43e42e45698633a639c216b30ccb2740ed24c598af0ed26c2bc519c2678eb1ce0e75ac63ce10c79c2a98a987699eb386cd730e15acc78384cf65d5730c25e758e70d9b1e5ccad8c7ace0a13e56b384cb22dbd02eccf59c3ac67ada31c658b384ccb90c333d6d39c3ac2dccb19e19e73849826c9339e2fad9aae12622d670fe8f2b698617e479c21bd34e768d19732a631e619c26d8bb94b0c317736c738f919eb387d4c30c34ed5765dab06194359cb98e78db5dc5dc5dcdb1ceb68b994354c5cc19739cb932d971465cc73116234c31432e6738ad95627611a618619ce5c8ad96e31c1366188f17d39c5caa67084d8e11862ac30cf936c3b419c8f1730a76cc30d432da3c89793b65ccd76c1ce5b4cb3c419b36c5dc73986e7836cef54ccb866a86aeb0e0ad050d1f28c499362cc5791333c14270856ada15a5c9b60a73ac1425399e5ac558db33456cb38b999739c38465d8d5ac3366793b5b416e39d3305ba6650aee11339c6797755c24cef32ce50c6ad636c6786794e1b661861d5319f1ab54d7709315623e6d8a999b2fe73847cb930c2b4cf59c2eed598733e2a62dc67b6617631a6ace7226c7ab61776741676e59d63465ccf8d9aceb98deb1eb5bb611f30d570bf8bbb3e2ee44c1b6cf9cec7ab62fe1cec78c78db5dd531a71b96346cc31d971a367d731a70b9b3edeb1eb5863d5316d5dc1cea999b2fe366bbab6d5873873afa0de30c49849b66366a98cf63c31e61aee36654cbb9b631a63ccbad6abb922e636c59cab8429a75ccbf9ce0cb634cd99717d3d4ceaee30e23ed395719d5dd53574d3)
(k 9 16 0x668ad1d21aa384668c21c24c819e7495a1a61de4b8778bb724d5077ad636c3bced3341965894b13a2963d4a13847901f4ef2c46a83795a1627486a9327885785699a2643927089999a5c81f46927413a34c2145acb9385c90698ef4cc7699a3a4310469ea384384ad3844e8cf1a61c2768d51a41ea3bc691530e12e6b5a662ea7699a0e1214996c454c6aced0559daba874850dab3b4bb0ed2861d25b8ef05cada3bcdb0b9133334e16dc13a708cb0e11da6782844d9da668709b6a58cd87095363c2ea34d8f17366d6b0cd5b4334778d355c5d45d8699bf55d97724790568ef32c5d8bf0ef31c1ea59cb59625b4cf133334f1205c103e93a07d0db234511026843b4698d2668739431b64c85794316e7485fda71a73bca18d394361cbb99b069932cb89d861d431a6cdb425c8308bb8cb9b654c73b621a46c4990cb05089b30c638d219d31ce91911971b6d89724e834c638cb2742dc65cc7186508b993b1ea5c8f216e669c2ae8bb85accb2aca98b685c8b11423c9da0e11532765588d033c77276b59622d65b8f25385b53b09936c31c3b4cd54c56cb70d550c970b7204739a109d384b91aa1726688d1321de2aed081e44d384a19425942344c82dc334a11e446854cc7264e10b750d9d57426654cab0cd996738768539623345699e16509d2e4569c21364c8bbb2e6da9619a0b92ac4c85c9ce6585598e2da679e272839c708458b733caf0b99ee4e8a99ca15729c15e6986a8e50a7384a19561a632cb71b6b58389866681467095e274728a98a994e1a65d4a18d9b1ab584e98666bc21aa50c08534c6d972172274d56c429c6199a5d86a87299633c5d8cd52c33c39c1ce7786d9a64297213a13acb85acaf3bca19aa0b935434cdb0c30c314e588c68abb2e5c9de668669ca1b62ae6586d93a34c728274ab94e669c20d1b2e16b3358f2e56d724f9))
(br 157
(br 112
(k 8 19 0x7c8b91b508d3e4b50369322e47c93a32e4698f0c32759d18f3b43458d2ee186be819d2b4cb684be8bb9b62ee5f4c358c58c24d8f5b436cbeae62c6b5861861afa2ac688db54c634be8469636742c6be8770cb5acad1635b5a50685571a3332bb97f31e33acf96b16b132d299636c68ab61320dabe99d19d5b454c7a96d3b5c92a41b6568ed14e1a26185acc319636cf90816642ac6644f98610a688a994e3c83b8812d609d136618ba5499a1532a47282b4e504691e2c6768b1ad629ca90932d4bf0398e72d4428af3545940368c2569ca28c2b44696d2a447caf0548da4e9326582d4eb0eb29c658db3342bc5b86687396a2bcab0a32a4334db3459305f8db19642858da1061b423425faee342b297d2646a8d889939a32e326bbada1975b5a17145dc6d8d53a436ce299b2ca1a2334d8850d872ee6bca9684685976755d)
(k 9 16 0x1b6684755950cd0669d6c78619da18f6f4c699d36c2b439451b3ad0830ce75f5572e6173714346156c9b8abb83359d6855d039d6332c5d85d9b62c661ad61522e42d4810eb33430cc10bfab60cd56c60aee19aae96536c574d50d5182748bf9a50d28eab2a548dc995725630e516534236d63113345931c90c99a2395655cc3aa664684ca952b1872ae6668519732ca1935dc5cdc50899a2b293258c674675776855d0cd0e564c724335991b92a5635ad972dc36c11a4c87384c9b636982132304d50cc9ce3322dcd52d41d6cc8cc9b6204348d0aba6682b413273aae6584b9821b92344c9aa15a1a46099a728468568568f24096b0af1c93dc32ce50812d6788b588991a60932166102658bb1565a9a215a7143943956b3042644095d2dc18272b723725748d1572c6362aeb420ad39436d991b15749b2e408d136609b61822e4669ca2c654ccc87b9826a9f211315b17755ce50cb9ceb18729e21c32c63b9d66582bc6096333415c539ce618c39632fc609da32c5686097215a668569ca0e5264f936c392b59a254ada0b99aa2fa24d572d65d8cb8aeb0e19758cae8ae95330e1a165d63344b316b2ae5d9ce1aa2dccd0b316227c3b4a716e758304a90559da654b59a216e758788b71635acd50d53e4c350c39c6d8728578e55dc36d5759456cb586342d59355c39478ab66a8c99b6498c796550c33ec996517733e5956b5cc0d11b668d973562d63466d97615e2a4f1053879664578c11761362ec538bb91ed599aab97330c64c2a5a108d0e564d770e8aee5f5731a12e55d0ae8a90b72fe0faca99a618378e715b1eebb87bb4e67c1a25b8935fc24c6556b1a33aad0b2e658ca8ca8b73342a4d598615232e668c11913457f0931862faae9726dac60a716a1ca68868982558cd0d599a356be86c4cd13a304ed126618668bf0a930c2b44b8a934433461993304db54cef))
(br 151
(k 8 13 0x1863e8be996186568618cb67439c768c33443b4cd59c304688cd0a939c74b5634433cf907a9a2b787c9eeb18608ed1a21d6c98cd1d2cb96e13e63c594bb16e3dc39c39caf1562ecd10a90f13447398616608b3c4c30ab1865acaf05995e2ec618cd5945acf73542cc8776d956acc315e1dac9ace5bc2a42a4e70af344b5ac60c32a4c98d5ade26d530e70f53442ec609da1da668e9594cf50c1527a8608b58cf2a4e70c10c139cf90e73321a25486a9f2ce8768f71d632c326a99cec784c8429a20792b4ed0af08d3d42ecf73543ac7699a14b15e64c619ce1a2768669d660acab6832a2dec7986186d98e630c66861b4a5bd731432ac758b598f64d670cd2fe5bcce9770ca99633db30d10d12da658c3684768d085bca96e56b58c1955cced0e763c6e437254986b5aa61a22b415ab6b32382664cd03c94630ced594e1)
(br 169
(br 161
(k 8 12 0x66466ace69c5199e21d8f32659c39d870469723dc1e4548f133cb318f2ce5ac7b8ef335b3059cf519a64d7d34e336b59a60d163c63cab18739c0e71a2e4b1e5acd30d30cd10e67834d8f39cb362c31663cab99e2ba5f4c796b34c9b0ba6aca936e3341f2f7ade152344f10e119a3445bc55dd90c1344f50d30cd3851f03c58f6acc38ab9872ba699cebe82adb11521a256868aea304ed0f10793542a4e1063ca912ed59ce30e59cae98f34c930548cf59cb7ad66182fa738c334c60830ced04f98f2cc81334eb)
(br 119
(k 8 13 0x4f8654d136d771861863b436db361c498e19751db5ac33470cb59b61521994cd6b30ca10d33458f0d513e1da5acbf0a118f3723496b29ccd0f124cae8b68a15bcc30b795d2e424cb79860f223cc10f75ac2a4668c105cb2a429a26daae1821565acc719a0c79752aca33447587c8668c12a4152609a20f22a4f117d5743b463d6b5bcc30398b790a0fa548d12ba558558a73541bc6082d56b3344986356b2dab795d30cd33d431e7c96b0eb0c136c55861c9f0db6fc6898f28c1a2c3b4ec986da9614218e74abab283d4b5068b1e5c819c56952618dc8689ea1e2619821524d81fc4989b2a4619b60592e4438ad9562ee4781ccc329c1723b658c932d4688d998b29d930730be8e60e67c96a0f92d48526c2e55d34ce7)
(br 112
(k 9 16 0x1326d8b593a6c40da6c4995f42a47a852d656c4ed0b29da73434c768b55f4e92ba2ca668699aa3920cf2d42d4d337a408a5b32334334654853446f43d4368618c7acede9ab30ebe86997d6e431aab833d576f5952a4ad0b513231e5f4a9033c772a46e5c92b433a594ad66430c3c99907934cd501c4b515a2a442b7ad8ada10a15a174a91d60f222cc31c31a26683c8ab8c32ca4795d0a9132214d136c6dce49930429a26d86d99aca861834ce70ad30d8f165574930b9aee2e6d38f51b109966474aca1a23358f1c33b2ca9dae785586d9d66c43b2d3856afe17d2b55717d18d2b4664459633b4e90c695ad882e9bd13a1cd9d0933ac39c679a61266d95a13a49a3e6184999e36cad0e8b3a65455cccafa4cbb21bd7646559d2142d655d7d19e1ab7659d05599536ced3a45b4ce9b90ad5f4274f96c5db0688bf36c26456856916618cf0ed2da6742d69993a63b6e548688eb0a70932b439c8f8cc87924cb50ad344d30ab31c2b447c9d36c1ca688bf19e36c36cc71840ad2dae49a63acd890a11f0be19cc796a16a4392631e539a61a65f8c70ab33c2b447c992d6344db2a5930a7068a3e569570d52142a59d08f0ee214fa8a16c4cd0d11b12ee674ab1d61565dcc752db3)
(k 9 16 0x7c8eb3265bc2d63a4a927424cb59ea2d66f431e7a8db18d30c75ade0a926c24ceb37a31a7ab26568758f50c993a3626647d0f50db64cad1cc1ea3a49d0bf9932aec88732b43e83e8f52d4a95f416a7484c9721726a83549d3d55d047afa1866d8204db3442ea152c69993d4b2ad66685391f0ab3d4264588a71a710e5a92623e634e707c8d12343e49d0811a25690a09b15a2fead86189b33c31a5ca6629ce71b908330cce89b47c664d585ac9d6343224eafa126569ea15a6442b5570ad2aede81a4ad0ad3d58d72421c1724982d49326ce708f10e7a82649347c1f4cf1951f231a2e867ad653b26548be8b28f52ac29ccf02b4f52ac679020f755c23c4d8a73d56b0559a21ea549862e6344619b666b6618d332d59931b12e4de8b5332d58d5b2238ac9ace3a23565dccd98b6e5a72fe1363c438ac69ab2a46acdc90a09b1d65a97d64d8f04d9a6132728d50dc91a608d10c32b59d0d11a72a45d4d3878b3a5fdb30c9b82675c50ccb3a33a7c8ce952be866dc1068b1af48f90ad19e3442b4d30d32a5d10c993633215a549a6beb1e2ea354608f90c134c334608c318e39ca96e4f504c9b60a933c3322a4f51b32acd30813723723c9b6f7839426cb19da678729b30e526cdb1b935419e36db317f31e4d9a6e184997d0a93b4c30549362e45745c8ad06d2a4d30c99a66a83725c952608724a930ce747c3ac3045c9b613220434cd1152226204e50c118f1825484d8f533a4cba2c88758549e2356738898898b9152de9ca19a17e548d1854b1e5c9f2dc858c3e5bd64c6dc33cc98f76cd8b0d363c63c38a6c4a96f46f5910f937ac9b561326c46ab32182334304e51a21527cb3abeaae1326c46647295a0559cac98f93046a8d10c98d11d6b3a9606d1e4608e51a23e4cd5956d))))
(br 178
(k 9 15 0xad33c6d8cb1f2113214d106a932ae8b68569a21d225ce503556d3942b4d11da4c8394a10d11c2394995747cb62026932ae81a6729323444906a8e92963e899068892b69f25a8b58e687d1c410ad8b3a186ba85ad9d0811aa1de42b62384b5040bb23e42d6678519de1a23e4c31b123430cb59a65b4491a4cd08d15d2d415e568db18e7282b4e538415d284e51c20c719e7295a0ad214d11431de0db1865696b0d1214e10db284cd1a406396e5aaba2fa574e53a40851c26687d0811c21f5b10bb9aa2656d2d4f91845b419616d2bcd13542da3bc69aeece8b11f4508698e106a8409c2be95a5ac5d9a6384384d50698ee354e75b40dab6afa2da5685ccad1b32359d64c6745b57752ce50d31c23946daba0b598e729da4c81f57d02645096e5aaba3b4e903447d2d40fa6a90266b320af186136395935ac382b599a326665631632e6ae8568ce8738ed2b5990d0b622262bce73442d4ce8c98cd2b4e51990b52042d4559a22dc334e53556d08d06d95a728850f51d2344bb0c30812d46887294e668cb8b3b4e382cdaba698738c995d34c2acd119a0af136335970b53362bd670cd156d396b31e67855986a187684c8d55740ab64c8d67439c344cf1aa36d4b08d1da4283889b14e284ce86890a668769d2708f21431a61647906991a4c97d0698db2643b4595b456834cad0cf14b39c6cdc11995ad6d0c336c50ced1b439c618f53443b46d8cc8db1b42acd133452c7585b4990db19ea593625c36c5b99a728428779431b40db52c5d8da3356d3e4c1)
(br 171
(k 8 12 0xb1ada3842bc5484294e152459a61a64d99934c34cd1152152788b69da3322a4688b79960b52ec65aee778458d119a2a4284cf3845bc5d8a908f3342656d04e94e33ce13e4c30d516d33c15a458cb3841a5384c334c930b18b18c6a26cb8cb936658116cb9522ecc30394a944c5d9c32c60cb26d935b42b4538cf0a969408b30c635632a4cb384674cb9950b932acc8be8bb70462c2a5972e62eee0832a68b967058d6943e43e5b91a23946f444d7d1d334abb8beb1a31adcb822ee62d7364cd339c2e4898cb18619a2de32cc33bc15a668334ad304264bb0c333239465d632a56d04291e24c6885c93a1764c87c8479ce24ca90cd26c1cc5d96f30cd30b18569a65cd7705497e7c8c3384db)
(k 9 15 0x6787898631a7c8618e517f069c7d5f5633e4cd8699a51c2026cf72de77afa695635dccb034da5332bb99f0e58688f11332a4ccbbabb99758ce70d33261bce50a934ce119e1e2898378cf1331a6bb8c69f2578c99b60cf32c2a42a4af384c30cb18d64c619562a4708af1862ed6d08d1c20af4cc89952cb830cd150c3445487c856d7731a33ca9694d339d670db9c35b4ba9bd39a2cece844c1a6edacecd861b866bdc51af32ecab1e0d35dc6797f177664c78b68549431a2ce86659d384334c98304f934233d9d34c38a70d995f5670775775f5633d431ab68cf96d0b544cc9b1e33e5dda5067c4cda572d771776ddb30e131e28431a5b59f0549a63057732dc11750d330431a428c13e430c234c13e4579a61f230d432ec1a67c8c33345d4a19e202ac8d32ccd39415e704d31971a672b2619d6cc32c32c2b4c69a673be607495624c64ce719e6995e186386739e907d3e4c9b7a14217232ce715e72952b387a8b7865b2e7c8e70c6a663dc6787dcd19f2d2872bba196cbaeeb1b720ccb6668c32c5db6e1b334d9f5dcdf83342b467ccd34c89b8233e70b1e31a664d98cf86747ab32d99760af635930ca95233c6342b4a92e433c5c98233a1ce56b32d28678db33433432676ce72ec57832c459ce34c2e42b4c32ec30cc70c3116678658cf2bca965c0bb76c2ed9f33c15267876b2a3e4c350c36c3e4c337a0739a6548db186ed86d99a0f934cde8bbb320d324c6785698654b4a09333c664db64ce159d73))))))))))))
(br 174
(k 9 17 0x19a19aac82dc6d99a27d771770e9123306479796041332dd775642eeceac6708564644b39c24e84e8c299a488275592643846989d2a423cb39b213abc9860d330e335912ce614f50fa244668d90eb3a427c61bb23b2c2b0230e0a1b0ec8ae65ed3b0d30378679dac8952322254d911a09d09d25591023c95644b89b261ac639a5fc5fcc28c2b2ec0aee39a2e6c08768cd6141ce9f96319a12a4eb2230ac6ab20ed33439a5fd5936430eafb0217650c27466b9e9daf25c8136bb85793e1f4b912a2643acc916317315b1d2e0b021ea12a4ec7a85c83b4b939d63725912d25485c99f1b1384286cfb7a17b0b939d636445dd690c19cd66c704794e6b92cb86f5c95e4c8ab24eafa0e90b71d2bb8c3b060d314630d770738c373ca1b3e2757938460ceb030670b9e1ca779a55dc69477a7e9d847da50b919e31ce90e7143384bb9a50e10db2e4639d24e8cd05cad660c35ac1aee18333a6949d3426199216e2cc384e70bdb06bb87083e9a539cb918731a33c8f98330cd958d610db0c8972638639de34c324c316115f6442d212a2ace92f26385499204a9d254972c08c397e2c63066058730ce10c318e09995b324a9172698156549a658ccd3d457c2fe548549de61c3342ccc9172afb027585c8c715b17e152364b918e183674e097930ce10b899d70433ae7af21793858d34c614c69a3075966ceabebb85a5772f20bf5e4c099d61c2a4ef0bc99161d434ed53)
(br 114
(k 8 12 0x6794e2649982b57913716d18ea996121499aee2ee9b876afa16b365611615a5a50329772c6be9532a41964c86584c98e2ac31c8f5ac564ed0995e58138409958458569152c385f8b354c2c42fcbb96d2b4b08991592742c57d5e4eb0ed2d65e46c8db16132d3b05baee0f2b68b0b0205b5611e4a707930e4ccb5aa6b485d57911a09b97d5dcb74cd5905ba6614ea99520a5674488a1181181675790a12ee162bc8245592dd8502c248b4aacada26e54ca93b4cd)
(k 9 16 0x1862c6564c71591c2be8274e105b4e74cc3d56b5f419719c9d2da18e167385772dada86049d96d5f4ab30c3ac1a67a8338c8936604e10b19ce5b4c530c5b5331872ee58d6b54ca903e9796a4694a59c2b0ad21a615699830e559a62a4678c729c54c2acd309b31cc3099ab21864cc5dcc75e434c11e569864cc2fae09611f44cc5395326e23ca914e27c7d6a4615590ad30abcb022e22665485498615609b1b4604a930c2a56b16d2e253aa60618ca29c65d6d08f2b426c9996b30e3e9525e57d08158569384172286a993e1850615876055327c9d8b75e42c60b22a5692eaa985493a2c65e56130ceb17109fae217d6e5630a9ac6d49521c95c45c5a92daba8a586296d5d57905c830d6b24427c31cc31e4b1b0a16e58cbaae2ac84fd850b1aa627e08f136d48c558cc71565496106db0a0ea59854d8511f5b4a915f2da3e81b63eae219e5498a5c8c2af2c09da668644ba858d755c458c628b18fac098616d302b18b1b1a1cebaad6185564c081864a8d29527387396eb1a6616d5d579181067ac650c34ab198130ac398629c23e605630db18535ab1b1a5a56b040ad2bcac22c605497eb4861ac6708b49752c675850cc31695e53b0d6ad22d261ada18a15227cc315f2cc1c26194e0951167097e18a36661861ada1d6af91e0c32a4d30eb1861b630c4a9c230eaf86d8c334cb9605530999722c61532cab1ad61532d6c094e4cc1224d89d17211f2a6c092a618b494b5e4e131c0c2979266c393f0c52bc4d9c2c0870aee179385594dcd9))))))))))
(vacT 135))))))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro c hl hr h0 e129 e130 e131 e141 e144 e156 e138 e135 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e141, e144, e156, e138, e135]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
