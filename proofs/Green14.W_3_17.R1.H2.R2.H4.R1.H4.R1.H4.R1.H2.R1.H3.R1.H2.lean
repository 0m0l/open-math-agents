import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(vacF 131)
(brp 156
(vacF 156)
(brp 154
(up (br 121
(br 108
(br 174
(br 117
(k 9 16 0x538b719e32c6285392a2be598618950950afaf2469724f82f4ff13e57c54c5e4b944453c9b8b39fe54d890b71fe27cb3ac2c386e9791af62434ad7b3a396b083789918965cb0b420ff59cb79971811ce2dd8b197302ab9110a7605973022c86192a7f8b318a32e2cec191e18356465c9bb12b7b3ade829c62d9727c29c59c9f57c14e2ce6284f9962dd9d0cb2762dd893fc3fd6719727c5bb3a69cc48c5abe34eb08cbade47b5622212abc8538d396e32c32c629fe1662dc9f674675892c20c5186538b30812dc4fadecc93a2a618b55c2dc1264a9cec4a9e14e27455cb916725c478c596eaf8d682dc8115247ade09b20420c4b89b2e4604a716f16e59c8f33c05b1ea47ade16a695610a916a2f5790cb18129cbc88f2749f34c60cc58b791e316739871af60409553ca5b020ff29c29c9f1962dd670955e42da5489523c5bcb362461cc185399f54cbd8152658bd16e7face2ced784d89533c342d69975bd9d3dc13a30ce71fe08d26c26c9533c12a06f2549b33ca318b16109d6056716d5e428a6049d8f6069acec09864a94e0e757cb30c089123430cb32dc29ca28b398913d12a32e604a762c6842ccb7b16302afb3a0f5624ceaf24e8bc8b38b3b42ce8c38c0a96c49fe145684c3ac211a27a20c9d16a18b174b388d254b927cc1)
(br 138
(k 9 13 0xb795f1860afaf2d79721862e5731530bc972888c0ad61ce53ca987393eb08a98d79535bd8961c28a5b97929c955142f24faa66182f24aa225c84f8b9972b084697211a4f84a986dd8a284f972bc861992cc84fac252cc315613e30d450e714e27c6906291e4882be4f8b7134b92cc314ab39c324a71962a657c9713b23cc31225982cd7f0c36746856127c2444d8c30b327cb708d13e5cb0e3c8244b784893e26c59c5b97a558558dd09f23545284518bc93e32c558a706ea8a5b85849b2f4730c31220d21664890a2f4508c531c1891144b8bc99e08a5b91a2ccb930429edd8b591116d1af5bc62d67624b09720ba4a8992d43a8a291a2f4628204a595344452ca98d7adec48c4ac25c81d55329e4ec9b5e408f254c309b54cc934c3a2c0863b120bd604c914f2febc8a79112e459856571342336324599876243129daf2b78c484089f2cc648bfaf2cc8b98264951babf8132bc9711793057f23460464aae09f2d417960c9f2559d5143426bcc4ba229ebc8b796b2ce59973584af)
(br 110
(k 9 17 0x11f06196e0fe8f9960cb2dc30ca75bc6042a4cb33c14e2a44e96732cff0ab28a356b99611895bcaf05bb565bc31262cb097f1bca71bf16760c2c24aade5786256717f1ab59d8716760cff1cc2bc61d6d1896a4b08cd9876054f19b0ce8af265410c3afe52d8104a94b167694ff26e1ce6044d95616e2cc9d624f705b8a789d2ad8b2a633a7f8cd860a7a336d5a6e29e4dc33d530c1274c917f13a5cc5bca1674d285fcb9b3aca8e219b664284cbb3a332c198215326e3fcc109d1fe18a9bb3ac08409d2ac83fc9bb3aa0813e6749d6046656d16d505111670b70b72bd8b07db1661d7f29e14162c336b3ade2dea79562ce65c33ae698b5bcd5a6e2d660cc396f54c2a44e97b2fe06795e4a8a959c17f316e88b3b4a348c0a6e469fec4b7a17f16f6642fee0b2aac8ceb523b2664655113621a35fc285732f6cea8219b13728adf8d59bf4f46b473a8ebf85fca2b7e4dc3569b94255d9d0ce89d3fcc5a22c086fd570af19e65d67306068ab23d4b719e1467b8d6865b8644caf5bc6acce8ff0b31563fd8b5ed890c09670f7356d4b1254c33c7b8bfb7eca8c5869afea383a2c4b2a32ad6ade3023b2ca8c0b12c1ac2d78c0834cab13a88888b62222222c0b4e1fe27417d452b23169b8b38b3a8a15f15f27c9d19b51452cff62c0619824fabe9bb022ceb7b3a30216e19e9b89bb3a29e564ab59c19d56448ace60c6a5813fc53c274e6ab213729ee69ea26eceade0f53fc3fc59a96b6b123561a66a5672e60d593e69d7365459d7b14f14f2458714f60c1f6bd8d7b062cec3a8a2e62cd6d585a1)
(br 103
(k 9 14 0x6742cd8b2a65bc674c5ad659c5acc199519d0af655592e227acc8a9b52b985b50b0b92cc7ab1229e65cc186758959c2ce7a8b93526658b1992e2b9b4a2d6302c58c5ae22d6172b79676253709b0b392a5c8468b097227c598488bd1720972e44891a26cc109b26e7b9a211a254af03d4c73045482e9720bea29612ce57831c698ba488599362f6174b92542bc4d94109b24415e4a9725e85786093609b3054505b14b2c2bc9372e43444d8a12448d1bc6745783c86709534c9f09f5842c246b5a2c26745e8955042f4468b0b4a4dd8929c34c6fcb08b0ace167304508af674674b0b522c25bcd325458459d453525b45157913728ace91a61b420b331c9b8ff0af06894612a578a9235450af03fc952bd8919d504a9ab22a612a0da608d1624f5050b4e1a64789b29e3562857b05094f2bc698c22cc2dc599a2488564a98dfae2ab8af1812f2608306d58f208d2a6bc9a612a6083795eb081065792a3043a81bc6714f34c2a4af235892e4514444c48c49835842542548d304b90b9182106579fe5a829e5ec951722d4790b792a2cc20cff2c211aa295e1a220c6584b97226c31c5c981284c104a97959cd330daf)
(k 9 15 0x336ab99909eb02bf827abf99913d69d816b4d284f5816c4172468515a539cc08578579cecc85b85baae15f2e4a130d710d38ec9bf3fccc93760426e3fd811eab8b3a13d60413757c59cff6059d13d0ff27a5bcc1b3a186ccafeac82545c54530219b604c52b2bf87f8c098e2fe4cce7136d39b10df9fe1c9274e88e7564a98d2857b7ea2b3a0b7674f55e416f62cbc97f6b42cc64b0639c34aa2ae254d6113716627426c688b32442549e8248d11fe0d65b91a5c8bc97b306ac8df8950638af6fd3d604302b093d32e1a265d6f0b95e53b1371561864e8618488da274c713d11a5c9420bd2bc1bcdfade1567f85bd3d2dd670558af166378d116e264f562413e584ceb0e3322c25ca3e30eaf830d995bc6043524fb122ce18ab789f584264f5028491073922c5abe26c618a39595bd9d2742e40a293e6192a314254629990c561cb95847a82de6285d2444d84a98617b1ea27c4d8c357c9d6747906758b28a17359d61254276b08b931462c65865ac233a5849f27467459c4fac25e8ac8bd89f6245ec5e8d593e61d615bcaf04c90228e4d9ee1421ecc73d47a90b31c599220a298ece98609f053abec08acadecea6e0f5214ab17913755cb907392a5b5610b39573d439c9518a14b27c1ec3d4ac93e30d5f07b12a65d6f6745145bca7972b093a3021bf2ce638ff5b42b24a96710b166b68a785389b8de4f8ab09f264f5624245611b462439aac96125413a4dc7f8916fc5b84dd8115e1664889baaeb3b3a2ce3fc639615b4bd07f89d67462826ece922e89bd1371895e4b089b979344b90b092a12abc85e4d16754509f13b17a52d790a5af26890b5b48d305a1)))))
(br 182
(br 87
(k 8 15 0x14f6244f45bcb595f1b5110da6741b499182ab85ac7d8da0dac3ac2312342615330c93ec5997952c182998fb1332ae6755930e0c755d6b28edeb323125a85998511a0da342af861cf51921ba5997952d99085b0a038b0ec29665a8ccb7ad883ec51ca59665e8750a1132468479f214b3fcdd0b32643fd870c71fed8a960f92654709955c1822645098e2ad4f14f30a64d611b42845c82e54b29ec99610a72f464cb096629623c31e46ac27c96a0284dd1f2b7b36172ab9676f5810538fb62442c990ac94126452ca0b62445851572be53c18ec499d28452d790d0abeb399e19356464d4b2cc32655c53d8933ab79f2c6853d110b7956312788c71c451c3ecd598b57d610609892c29e8b0a8e08d2e478aae30ea7b1e1993125484c90231cc9071222304374990712de2e4b52c2598cc8bf99353d7945467416e7c8529413749910b18f23c6e8fb166b082e4604dd27c638b330545)
(br 123
(k 7 11 0x3445ecbfa825ac3c4166a0b1aac8c999633c66d791663d8c90c92f2ccaa63125e43026c5931815bc788bfa8acda9e3023c42e2e5a8a504a3b0e19e14e32c2d45099e3886799228a1bf604c6b26bc8344529455fcb31bf1fe13e1e2678ff64c6c47f8df94133cbcb42cea961660b551ca7b0e51561)
(k 9 16 0x4796e29c3c4cc966a386e8b09f208d265150bcacece9935143c46247cafe312c99110e5ade3ac3c59334ed8832d1f5854f17f326306a795f185172196c993e166738759fea5872c7c87cb0ab08d3888ae62c2c398917134e2a6ce82cd4761c61c29c29c51ad659ae68a83d4c7ad628e5bd872b22deabb96cc855c7dae6d08cc9572a653ca0b2618953c0cf664c7ad63ed73282de8a98ceabe22ac395728ad58ce0b727ab790b4cc6896702e93ea797212e3264f973192a98c3ac20972e6a99fe02eaae53c55c6d2841b4c51935e4b998e16a5fc5fca7b42af8468a1068aa63e4f50c70c4b26685bb21431cc90852e4186639665e454c27cff1725e42e4b32d54b055ca5a664f8858f930c29d6b01ecf521627d33186638619872cc2fea59935e5990324c319ea9811a4faf255852829c6286654b2845bd53061942afaf22e98e29631431c8516a5989e8ccaf25ca2a04cd813166849f1990a72145aae214e59cc71712cc5ac675a1063a96c98b899618e5c852c852cd7917414f2ce52d813325843265caf24f8d09672e2342342ceaf26891aa298216a326244c533233264c57d7f39c23c4fb761d62e4b718e172678b78afa2a153624b88b8abec68a995f6045ac5c4ceabecc854d8d5cc664b9a8a28a53d8763c18a7c8604cc93e6e859cc325c64cc297233d0b08519e19ec98f922a22a54c2968a9992e419d52da1514332a9867a9653d9323419ec997abc82a45c8479321f26282acf9304a714f0c214559c8f98d0f923d7f15728acc96e0a79576c56f33254c24d4527c67815627c850da31248982639ea0c49522646d06d2145a8bd324d3)))
(br 158
(br 172
(k 9 13 0xb384ccca8579f6abb321d23065988f50465cc31974cd990c30d7a66ccb3ab78c28e904cb5e2825993316118e7d8619d2ccaf607898f6155715762418e60af62f665561195266cc8cc8619611c566d95064b2ac496b5bd1516b16b0af13e0a7654cf0cf64d730fb2ce15e33d6b615572ce3a4c29e21d2d38508fb1d2cc82e463b5e63d8916b16615f66457dab3ec64d675857b1992f6c18ce98f674b099368cb5859d9b2c2ca82c257ad619d6653332a7c8b0a822c25acce8b597333ae68d12824cd895bda51ed075adece96b08f1422deca855d9b4cc7d93e18219b5bcb3b3a33630a4c99d5acc30a11576746756b39c32a59cc32d613e7d83edaf39d610b30ff3ecdaad62de998fb26e32ab98688c3266d7ace0eb674b38b3a6632a5996e26609d654dd19e508da9331af2e6cab26c4b022fe5ecb58de9af2d6b382bd673ec294c48cca2a1896acb3264274a08254a1282345af17f2cc15e57ca15ac15eb58ca9863124c8d159c57c7f9f6e2830a5e993073294af1a674833ede8f95ac57d711ab2d6bf8b5aae3262d67cade16b7a5676758d)
(k 8 14 0xc109f64d8159c6c55f0b38c71c43c4991bf59c509936749d0648af18eceb7a09d6744289934c27439c5bc4fb3663c6b16b284b3982ab864c7645ad9d0d313a4caaec095f63414ece8cd98f32ac0b32030c578b5336d4b6230a18635edf9cb6758131ab38d885bcbdb3a3f2c6b5e0d3654bf831ca5675150d8ade6358557d7109b84cd6f0b55ad8b0c319e274254b9284142df96b31c326639f6ab9710d78b90c14dc1fed78dab26a586547db5ec68abae6c094159d8916f19519d5ed150a506bd9d57de114131263dab0c4b56304b91ee346af94a1a32958f0a55ac68cb59726242e4c9a823266bc4a8ab6556f6945ec6bd9509d18b2e5411f6cc8d78d78d1b4ac58739663ed810608fb16730c59c62cb3b562e6356bd9f6528c98e92ce5cb4a34a312ce8fb31ec08af98f1f6346c0b321e1454366698b3b56d285ab021676947d93a6659555d61))
(br 110
(br 176
(k 9 14 0x54ca39bf3165bc13aa394a32a4882747db2aab8a3b522ae2ae4e86749d5bd59069a9e18a2cdb51ad3ec1663ec9935661d850c28d11f6f6839b2a2a83154f1cb6547d9877543dc32ab994e1965ec6549f30c54c64c9f61c7d86bcc38953154f2758103e4d6b060c96d4ee9ad54cce95760430229eb7baacab622d63261d2d19955bcbd8749670a717b2bcfb16760459d9555c085b0ed08c59bf5bd670d33ed4f0f71963ec7fa8ed2869430d8f29c6784c8c32dc32aa784aab229e5595e2cc5bc34aa7b0229e29ed48539536058714f32aab93e8a8b785b93e33c1fc30d6f08114a678a094e16f6545bd872824f84a89d93a5796616e304276619412bc654b333230e332c993e74827cbd84fa9e618d305995e649f61bf6846fcc5b0e30e31e55c61ddd685b514f04cb56685872d6d28d78f718134c5bda518b1816bdab0d315eb9816e2bd6f694df8b30af37e4f8d0b16c3b2ab38b997b2d65bc3ec304d10b35045f09f0af3ec14e3c881132274b33e419e358ff15727c27c598d1186b7827c9914a7496e1bf3fc6fc62d955bc65462d4127d6767545)
(k 8 13 0x2e6c394b0ff26e2755f2de2d62d609d715c159c59cc10c91570c9b52b59322ce2344a982f68ca9532d618b55c4dda15bc33cf910b27d831956cc0e6c1b7e54c2bd6b342b3b3ac09890caaa62dec48304cabda1a2655c51953821a260b7a2e61329b84c8c13fd850f902dc7cade4e827cc137a9baae0999fe2a89d2859d6046142ac65d375ac60463cb795f5ad9d1930991f6ab8e909d6742d69b84c8f21565789d28415eb59cd305732de60d372be312a08b7b3a6542acfb16f5ad7f6640b3ade5ad83302ce973099099704cc8ccb526042de579b716f2659d0b31372ceceb42bf82dd9d0fb5ecb583e59d0e932a1a28f96eb9830d9515e5ad6755d4516f099664c098517b1955cc3a58564c604c98d13042ac265371453a4b7ad61fe2d69b96714f2ceb7b122d614e5ac558b5a6e1f67fae616b515670285a31f2618b39a2b78b39814cd9d69559))
(br 94
(br 198
(k 8 12 0x624af22ab583ad6f34c5bcf730ea78699bf16f53d67063a2a53c53d8557c18edf8b5b1633a69cc5b0e30a64c9d0538b36fcc59eea987482e5af0953ad891bd312d898f294638d799b5bc5c8759852743ac2e4cf34d5706fd8555d5f05785797959dab0c9b566249d16761c59cc09eea5ae20e96d462459c95193312d4859c7db26a7b1218964d6b6d5a5064ce9695851852d6b8857c64cb3ae2bc87bad654d9d06193a3a43a58539a13ace82cec494f1f63a5b533a614af55d591a50dfb0a53c32ed2ab2b79731bf2f25655f032667b4aacad61bd624af94b5c541)
(k 9 16 0xc2873861d712dea786855f52c6545caae2be5ad411575645ccb794b1710eab426bd792de64d4f17155d89052bc232632672d6f1a15edab16f3427b85649530414aa38a3b42c3ac22ae254598b59713d22e2fc8abba22c2c489daf2528166378a72bc584bcb0e5c81c55707faf61fe60a76acb0ad28bd96f1871595bc57d4b5e4625850e707155c61c6945bcc3af2daa9eb0a2a16a52c59d4109130ab08c98ec98559c063aa6df89d5e55f0c38c3aa657dbf15f62d610d5989171342df95359c352d88d0b7e5e55f52c33c59cc10c31a23ec5ab9e16f6256155c73cd585b96b16b59c52d9319354df30c99822dee78d7aceabab2c08ac9411573122be18959d4b5e41bf52d5f2aeb894117926630ca0ab2d78604b7179302b38a3ac21ab5c5571575645644dd796a5850cdab252c18f3ecdfac2ab8ac83fd5952c585575c45654164da51610388c131cd58b38c1585570a552c13e62d87302a981a613ec3b7ea9af28ab3a29e312a9833c0c16fd7f18629c66cb5ace638b39c30c5604b58d15bc2d45acc14dd5717b167604312579720b73a4b3911185624a506058b624eb0b78b7a2257888b0e8a89b835edf8b730ac0b16156b38b398e60a9eb880e21b4f12e2bd8369715bc2e5570369576241d159d5725435e9996b61429c4a8b33058105bd6b2a618e54c5ad3755d8167411f6142dd6f1855ac4cc5594e254a087b9a2daace1f6b989db9a6a5890b32ce3441a2b3a9e608da860b9a36664c60957614e91572de59cb5941675a5565bd))
(br 78
(br 214
(k 8 14 0xd28b386fd67674b98ce9935ad8114b62428e52c67463aa6c08609a11f2af98735ec08afa9654dbf0ceabe5add915317f6646156b62c62459ca79537642658563452c26460abe1d6a786086054b59c3ad4f25462585695791d116753c61453de50f96556f1952825ed9905993216a7c8c994e3ec12a64cc1095182758268578c12545386bda9314f953c15f26e4cb92c28afaa6c085bc4a89f3ac316265932cc09b62cb704d0d3254b51ab1326184d8a72bc2bcb33e4504bd9832de53da10ec96a5acc151561)
(k 9 18 0x29c59b0a30aa08ca899193052a9e1f2a9ad6bc8c9ae20a75c5577642f2ac8c31711535e46d5590ac96a30d852cc16ab88c2ab230ca08a98b55e4eb15915730c2dc853e42b2605850a59533d4565855e49971431c564b30b31793d42cc6192a7582bc952b23d4f96242aeb88a5953326bca220e76643ec29c7d93729c6296e1825099317359d811951895bc2d5376f42be60b4a13330452b32ab830ca53320ff304759a51932ce529994cd4b063d8d0ff3d4c0a961ce30a3fd4b31a3e55f0a51856a461418ec2b52c69930df8df8ea59d851973e450993605535e414ac38b78cb69469429ccc9f6ab83e469d6f51cc19950fb6243e55f6046a42cec28c59f2c095735e64d5358427c55cf90f90f9254c315716f137604ab9f2538c7b2604a96a6094218a4c8264c50e718e60841850957314664698b557c579f22fe5ccd296f2be14e2bd932cd6b0c98b38a1614598f96059506155f60418ec296f695331851af52c7c9932de19b18654c7cb0229866ca5b0a2d657da56346141c4c11cf356c6ae232618e18659953604604f93aa1f2c6942bcab22d6031d3337ecc9ea654c6abe1533d4b5af20af9f231a599422d6d2ab22f2b38b395f5c469561504326b5861c3e57960ccd98f1bf2f2b58bc85cd813e4d4b2a302326b5b1a2f2d08b9a82b387c8b78b7af2d085bda12ccb985049998f59c1f22cd6760c182c7ad619b5e4b587ca66b784c96b5cda556430c5bc57ad6302ca8fb1951f6d0aae1322d43ec5bc8f0c91a130c30e7d95e539f217327c29d6f3ac2de3264f9322bc6fda116f62cb30b50d092abc899305615159d))
(k 9 16 0x6954b1811376943d4caa82af8cc83d5d507c99e614c9b02bcaa655c0cf3c457d81332a58b7a8e067a16694f10c50c33053755d711a905298917926e7c96a55d81061cf9605d50d48aa2ae52b321821ab55c3ed990cb61ca535219f51d81282d2ac23260b71f2b7aae16e304c9ad62e65bd790f92d616e295791870ff5e4eb0f90835e4cf0f92bc156c08cb30442c5cd7930e196dc9a96540cb42d791f63446bd956843e41bcaf1d6a0ace0a5664132cc9f21cd2dda119334216e7cb0e16a3e4679a616a26416f2acf9344c11a10cb19ec985a8a73e45e4c12bd615146ac7b9870d79a63dc59ceb1bd5ac34d8553c6755f0cf19b1d633cff0ff1eec48ceabe5c462c4b82994e27dbf31675862ceb6bc32c618b933261d151bf316c98314d33e42945a8c49862e4c599ea982d674ade6246046797f31219ec98c99d61b13d4f934c4dcb7875b627b98753d790c9972326bc99d15f3ac7c857cb59722222e4b5922c2a8214a2e41d61d267972698ce9b530a2965c8ce96f59caf0cf66433d3755c2f22bd673726846d41eeb5841acebc95721459c7a8715155e4e69321bf344bc864d79316a987b9795ac34d5767423e53cb5bb20af7156716b5e5715158d)))))))
(br 120
(br 103
(br 172
(k 9 15 0x6540a139d576945cc65dd12a6ba96b1570e72a6c08ca8e7186ba96b67429ebd9570abb2e2857518f2e6b78c0b3ac485ad7b2ea10a6959d50431e2f6c9a9e5cc30a6045d5a753dd11853266555316f064aa6cab3a30a31e60dcd1c359cb98a7ade18331ea7af6c489b97b2a6b582d6d292a0faba8d2b3aa0b7a2de5ecd48b33245d4d114a2f46a4c998a3f96716b28458571053c5d2841bd644a10e21b4b50b5214192ba97a344c10c919f2aebab3ab68428b90e907f5d468c688cba9ec484dd7530c55cd18c48b8aeaa79ce26eb581424592aa985d56b6741d24a99d504bd63421609f67485b465a85c86097a6187b8c998259cd105085a97b22ce71a63ea578458c3304284578b51a63025ecc142d6b0bd12a3266657333aa0a7a2ae67413e50aea1162f422c22d7528464cc08791812f6508bd8c523eba8508910951e59d27dd118d18232c5e8608b513729c850cc981304c69421731832d69bb3a47c674c2b5ebaaa61961228f8851752d42444297a14e2d45eb3aa0817b22c39a3eaea5e9422541d64597b08b31c154c11225c82f6458d5b5e304a133a59cb517b09529c5d4b91462d4c9624ed)
(br 100
(k 8 13 0x1954f4b55846fc1ec7685a9935b43b4beaeaab814e69aaeb383d94b0576bc55cbdb9ab897d2f4768a5adaa786894f585890cb17d604196314ed5d460414e658fab08215892c205a8fa21460a3ec0860aae0b514529c8b13612e28a4589b2a460996b68296b696f1755f58907d16a1b44285c8c58fabab0205a92ac0852aeab097aa985e8c097d0bd0c56057553c6446054f2e6b686594f58410a0f2658af2c23ea8a0af1f4304ba9812c25e8698975b5571954f50b)
(br 92
(k 8 14 0xc112a5f45e93d06659355d712c22c25c5471612ea2da60aa62fa302b69615145b4604b09822c2b58a9860a96c49a20c9ae2332b698916d5d55716d0bd51c2bccca7ab085d4174c15b5530b8ada5854568c2a45ac8b0e92bca286e5450a5916b88b895e14231246982b68b08b8857ac20c31a939273ae2ba87389505334d891f57d05ed8918e312578548851d62f63acbe9160fa63aea2fa31cd35c4bd53c0d597ab08b0b12d299931a31a5ecc98a7b1258437a3eaeab881932356110ab6a8aa08a586a4b38fa15f2d4a10f23026246249f24465c186b898928447c7909b11e5e8a09265481f44797a55cc75d41815b54b1891752f45d4a1302a98a0abe2beb591613e24cba8314b3926b88ab97547c2d44b88b28453c55d1f0cb54c24d4b0b528589304ed)
(k 9 14 0x1571165ad6d0a08a9ada16d1f575046ada116768be8faa59612ae5a85a94a09f1421b446ada60b12449cd5d46f47d31aab9756042ae52b3a2e2c882ceb89da675450a29826745c5755f4604be8a2ace302a795306099d362b8a96b685e852c8b5b46742ceceada4284281ce59ada3e8b897abaa820bd1932156d2fa342c0837abd981214282a5b26b8854d6d16d52c0d59866fc5d52d7128ace81756d0859375c4a597a186769535d5a90ba95317d55cc30b6aa65c56b061aea30251c285575b4a99da50599050ade6345b447c3e8d794276aea16b2f57d0a12da6341f4614ed5d4beaae16d15eab97d1571daba94159c2ea304bd0d78c6a6e5e826cc6b5edeae226e304699da1ceb68e696d5f54f1570c2aea7682f57531ab38ce831edab1ab3ae25f450437e65ca73b429cd111e37e658234d12cc59d4f5b54b624a90a2ac255c5e8be9752ae54ca2ad617555ca596b62452c296de8fa186a28ab8a2ad6528b594508d0be8a51423e8ba97a61aaecaae2039caf2aeb88e75c5752a46a5890af175644a50c4aea508fa3057d0a5234116de8af0e68e6b2a2946f47d5c4216b88fe305750a914239a61422cc30fa294a16f5711752bcbe8ba982c49612f54f0548b8b1a4684a86aca95c4b086947f1955c5751852ea52c5d54f2c208331d672bcbd504e9))))
(br 104
(k 8 14 0x5c43b5890990e72765e817c5997a1da9db3a266b3ab21576248d1910bfab2c09612e29e82da5c8b6ab22e8a784298e30c5c45b5890991672155927ced1670b95c4b082e56d27a55d8128a468604ba96d264bd16705eac25d4b90604c6a8ab394b2be17f52cb0ada5d5a916d282c48c69751751f4504bd18d4f5592cda107d17518e16d5d4b916d2a4e7052d712c26248d15904399639d53624739732b25fd4130e52d6d1670baa8232422cb95843fc3faa62a619d695412d61fe39c5bd4122d592f4173356a087bad6ac9472969e966052d410c9584c4ada2969e9664482cec4ada2ea2155908528a5d4b68a595709f5657106b23ec49da0b356462459ada5e81a44f8b35653d30593)
(br 105
(k 9 14 0x59c4eab22a47484a83588f2f42649d2e411e53ca903e93208f5bc23d4f2a4c7146099126234b9196274584c529c53c548c715f25cbd07d0a90bd264cb0a931c618a727ceb0ac98a2344c8648992b24e82deba8b3b12348c30c55ac26cc9023c9f26c992f41f459cba8fabe95f1bd52c53d8d33ab8862ada1d2a295217313328a8f94e11a514af0a795e5e8b68c327a2d653cbd31cb94545641f4468bd16717a57cabaea5b4a914e0992f49d05f47d17a2ae4eaea2e65f4e931407d54d7d2be14b2ae132bfb72b68c9ab20af52ca795762455c5789d17aba9920c6afe2ceba857ae62feafa822fe57c57d575ac14ea58beabe54d8708d1591575d4bd3022eabea9e5ca6212e26c3147395f136378ab861abe4f42fa3793a53859c5f476aae5385595731c5b44e9ce2f54f0ab94e32c4b83484c996638bd5bc2664682f49709d234274a726c73a3e10a2749891f08732c4a8af899aa6076b02ccaae4d860410ab694e2556714f2ae98b1206921cc5085a9e4f4e90429da274c091f06053326275996254748c518126d5927cc1)
(br 115
(k 9 15 0x1162bc6096b14a16a4f422a389750830fe6097a508790a117a548458bd0bd2bc1f4a90aca2a508564a109715e5e89530415e5a966748b682da988fab58b09332d628257a7a262182b6a9e1062e25aca0aea1864797a5c857cab8fa16a2e42ea749a95f5610b92c2b696d266a59532ae5ac6e54f06c5b95b4c10b517d1862d4d1aea2eab597207d5f561604262b595f0988faba83ada95b45b44eac2a082fa7497533aaf813a8a85c9d6ba8be982a78ba8b91d23055716d2fab0ae21750c988b2959d0a0b3a598c12745d4459931152eab085ab3a304182182294c7174a15b46041244887599d2759716145430c4e8c995eba85798e1416ac454248b5966e28ba98d3a43a5710b31d614ab5b3a302b09165eab2628152b69592e652c2f5571fc16a5e88f5842f4304a11524c447ad6296147584ab83fab25a86089d2c2b58ac95730d7f05ecb31825856b05a9662f54716b08b634615331850875b4b096aa9a3e18252c63d5317f50463c8b27c0b92cc61b4216d3145e8a0972266ac9d62822da2f57507f30d310ac9d65a8674b08b961ccc85c8c330430d756155f027cc51f4508ba972116204c496a0ba916ac9311d60b5564f72f43ac3ad7d274608749892ea4c58d0eb0a90c527c22d1f3056d53ccb)
(k 9 15 0xb78b329e23c03caae2847d16b2ae9e854cac88f6ac30ca094f2d6ba86196b304bd31c2d453c9e88118a29e52afa2cc58453d89182326ac8b595729e9897a16a2fa31230d151f423ca796b2f42f4c10a096a5998e579d20d22646244c96a2ce5c8458cc82854b624ff0b395f604c492e042b12b68605572f6ba8c488f92eab95f2965cae21675c54527c21c59c4594e14b22cff0c087947cc98429751851b43f81a47f12ebd9421814cd6727d590b918a639822ce17f2be6356d1fc57cb6af613e5b5570b9182a281d4c48459325c98e0deafe356c496b5ec27c59cc1332ab85e899172c6ab298850423c8b2e41fc5649d2f452caf96711e548ac8af94b23cb509954cab94b0c52ceacb2e296a795f0c116709d52ca90a953c6655f0b3565810c118a3c8548c523ca70c116a2be2cc4797214e2e4bd0ba9720fa478439821825984796a4c8b68bd2a4c7019c328756245f4769675d42648d03b5592641f4c2aea4e84f567584b909893a5d445857c9359c2cc2aeba97159cacb2e15229eba8b3ab229e22c1649d26452d87604bd0234b896159c4e97266452c238c3966c48b3ab22ce2b2af98729e989824f9d61570b550455ca78b88c2abe5ad416346556123428a0c35c45ad312a42a4c516b16161ca29712e45088a96abe8fa11631c1164693e18e55caf1922e25086ad6f2be22a61417259a82564af2d4234638b893e60a7a17129ecb84fb0e2d661d3116630e4b8a78ff04288b27d9714f31c31c8f14125cb5aea1312b23f96b304bd3a4cb)))))
(br 138
(br 110
(k 9 15 0x1591a609f1a62bd95182061932a7b5230251d990ab98615e304e75642f4ab8af625610ae93232447c57b1219b65419230448abac48c4aea1952d6c4b02b78ac947296cc818627d811994c499060aae52d890aeb1254832c7b098982618af3257d027ccb15e14f27da91576249907d166315595849d0b318614e568bd01e49930c9f0459962b2599ee18a14e61816f32c9f2647b9663249d05e966324274c319e5185685393e13e095264a730c30ca309f2f4d30ba96b18b5758903f996cc9520c92b2458a30c929c54874931133262cc8ae94f266ac93e04cb32c08aeb12133614ae8995645656127439c538d31892b213eb696130c733055316b2ce3564c8d330c674c158459c26561152d48b0b420af1ceb0b320af2655d1b92c22c2ccada06195a2256164447c16e4f8b332c34cc316b3040c36944f8b315c34c6193a5784e8ce95a1962cc6198216d2ce5689d2bcc96042d660d6119b04f8912bc69ae6186b0b2a04895ecaafe2c25fd99061ac259cbf9a130424468cc10c1575910bfaba2ceb0b02aca8a05ed593149d181324488598bd1531535ac285330bd5bc7f04893354cae94547c22c64a9e28a224575890c3132ac8c99994cc9f30417a609462de0e76251f065b124f94f2a415327c1f4cb23e4c8224a3624264b596f564549a60a7b025849904498228ab09750b09931824f932ac8b795d0b3b1ea5b122ba5644cd6b17a296c49453245aca92bcab)
(br 105
(br 100
(k 8 14 0x172a5857863afeb69730b914eb796b0daa96b393d16b2deac85794b14f14b2b253cad09995e52cbd056a8a18ea7ada1452bca7aba1111824e8a78b6a8a2deaf9592b4a71a59b0644b993a4f55d17f2d6a285fd1f15eac831caf52c6054f30c624be84e99d0baafaa78ceabec09590b5ab29e862ada7c812abc99d11109b47d8b04d99eb9aba33a2d46594e23c7b8b998e33d792b25d4ad0b509b21409b22ca715f2e66389711f33c57c8f2b56d04399611e6388888891e5cc21ccb29c26d1f2743dc2e4c70b923c2e4cf2f553)
(br 96
(k 8 11 0x15a28ca282b5451cc4cc5d4999125582d47325453846945156585811535b4518aca6615a2da46a8abc9362b229c20c53a8a15a29ca31330935143dc53ad64d85685e8f714e4d96a4e8604ac86293e4e853d810895b427d592ac2745383482e8ee194c528c1261ac538e62b24e96a2d6604a72141ce3299d27426c8d0a716a2624e99611a1673e4bc95927495514870bd09510e214e90c326421ca90c515a159314538ad2746931c53cb554ca2b5a4c8b711130c33c2d6bc9615146053323460499a7a2751115347c6584ea8a18a638a316d12a5a93d5745e44685b467af26189d2b4b9)
(br 98
(k 9 14 0x16d02656d4c48704c90ec095d0a907914f2a423d4b21d710c09535f45b47486855d2e5d158411f53d312962e51127611133accabe53d6d0991995b4af81f5752e5811530992e55d1812ba34e28c738bd53d616ec2fac08a38ccaa6b68a585d57d53d7117d1a917aa78a7ada08d2d4b909917217d61cb554d6163c2de5e823cc097a4c8c09672feae8baac2073956baada0b795316c8105b2643c95aac8ba85485fd5d265a915d17554d990d4a9659cb594f5c453c5c8d4aa6b08b9867561161265813e42babaab24e8b68be8ceb362fab3831d3157c23c2a4be9ceb6a9618e584b7ab218127cd786fc9f14ec785654b2de18f3ac5f59361cc59af23c17a4cce71bf27c53abe13369c0bd5f5932e6b7832d6f1464cdaf133326c39de07d17a4a99ea98b698d09f15ebe8659ad1b15b42a665afadc86357f18d24cae96d15ec08d896b11e17213aaeb0231e5497a0c7aeaa98ba99331c0fa74afa2bab08c6961604e753d79)
(k 9 20 0xac9452c253c146b08b08992744288d1456342bd6d60410a538519452bc69d795cc6345e4993129d830215e5ccc58af58581132a2953674c29913124e8d6af21725158d0a3ac21676040fac0ac24981123eac273afa5644ec7399d2c2604604af13b15e4cada5a833ab696a172c49521522045c826c8f0c491e54c092d49595849904a86044c92aa798612aa984a91a099b1eac9611a4b91521782fad495326459cae961624584a9ab20d22b2c4847aa62a6b09722d8b08584c330e2ea574b08d25c8ba8bab92448d48b930a4f4ac9322e25493a053c612b4266a9b3a574690920beaa6654c695912453c2a656b2a564b58c233a274c6b024c8ae8a98c631a2c25d5c953c18624824aa6478a994f5ac196a98c399b16f6354f604b916f0b38d2a9813e75aa665833d532d64d8348558a994b29e57c6923cb597254af25e828abcaba31212a1ce638d4af2be8574c75c42645bcb5af2644575715147d0a9aba468a395d15d13d2bab783e8aeade356a587ca8ebe91e0faa984c87d31c2ce5ac7d066d9d5e55d19d132b0a8a2baac96a19502bc9f59cb5a8a13e39d610c757c6754b195040ade0c31a5d167430c4c8ce93ea2830d4533d530615657905c4af27c5c4bcabe2dea78ccab216f2ea4f8cf54c4f439d455845b2b451c5e4950ccad6a28b79672d652c8d0851613124ec95067aa623e444c30c32762224edbf13b624255535e47d1a115212ac49992355d0ac8b629e5d4186a28a7a9623e44553635792b42d53d2e4e9))))
(br 115
(k 9 17 0xfa3ac30c9d0b895d5f45e55307f2e2224ac97a0ae87d61ce9584b51570a7ac254c8b0ab0c32745e5531fc2b215347d792d62f223ed0a9e45a8a2d41855d4bc9812daa997d1932e25643bd6b5153330453c4589d15e2f2274579521160e25085695e13a5d42b45e575284495640d6528ce97a28a13ea9835a9e568598a1274ae85e4a10612f44e8b32a453c5b57912a05d2b42b4690492f44f49d28457c57966ac9821422ba488aea9e57c54ca78618ac90e2625655f12227ca791656853cad14f0fe5c47d2a41790a7af2458c256822cad166428a29590690c25692a2b2508509220c4afa3e8ad2a4af0d095927a2e8988b0a8a564ad304e931c1792b47d11615d16b2b5450ad1426395e15a2a44f456ab215931c4686195aa98b688d0a92b256a8a6085845f452d6d23c2ccb0a8a7c860945564b516117512aa98af1822a6116479525e99e17357453cb0afa54c1ccc10beae22b41f56107d122ae98e16d54ca58cc8c28ba8bd6a4b6a9e2ea674a796d574352be86747d57411e59adaa585f5b955d711531860c75d54f4c4a91530c11d60fa302a996a1825b54f2f62da2bcc0aaeb081d64e8a1133305815d4f90be97557c3ac2cc793ad7504fabe63857d9d2ea5483e9812d4294ba982a98ba81a4c7304634cc854aea64d535b43bc6794f18e57cbead633a3ac5a97d29eb0853da91612a6c096d57416abf98f15d17533ab6847aa6eb8b68be9562da57c57c6931c2a465d6d54c9f52c54d3b5e41421243a4568bc8b35d48b0ad30431a5b5932bc2f2ae93a2bacc98e2f21792f4614bcb1aba8c696a2745ccbcaba179574c11573260c122c63859922baadaa98ba8c79752f664cccada27561564c5)
(k 9 17 0x2b20b91e4ac8ab845ac27cb565a8508b92f46245155904b9792ba468ad2e41745e8b931cc11750b92d45488f17916a428ad052c8f08f19e55ca915317531cb0a9e2c211e31c4e9612babc9595bc31c22ccf2e4cb0664ba972678cd98e49847a7662863c31c3149d53c9903489f0fe4cade18e0fe53c9d2a40a961c4e93e5c82548115d2e45c4a933cbd04bade2eaa78b317516615a2cd5f13a13aa798e09d2ba53d1116618f54ccb23c23c13ac09f25b853c8b0b91161164796a11623c31575574cf06395a18eba82dc8f1964e986649d615d0bc9712b46253d0ad332acade15d134569721592b4aea8a5785642bcb928a5684aaba5b80f24f94a31422c1f43c93e5c828a5b8c78b59892dc8f22c0c361c6705722c22c1e587234ef2d427c27c4b9530dabe82e49f16eae8a991e5481e4b515928e53ca591e10a1f45a85a9572c2469332e406189aae96a1f4528be84f8da54a8a5799616e0629724685283a9729e996608a982e454996618ba95753c32c22cc515318a2dd7519208b4445d5732e55d05bd9d2c255c2e5ad312ae8644f91726256b0a52d66185c85ac6f5145855f14552d4f2bc312ae8ad15d54ca2982678574910be97227c7d07d2ba548b595a2f22b4a10498659322688f0ab8fa23cb5172264b5a7a0572d55d62412a1f4611221b49e8d204a8c22643687d0acade5096a0fa549860913140c22f2be98a28421c515792a47d0ab8398fa2696a15d2d46d0ac96a2853d27c51c27d4b147584ac8398c8b122d44f8c355c55d4f2b4af05c85c4a91f41523d8c32bd5d27a2a82e655c5e4c51f45081f5ab2ae5144896abe809f6ac4d2d4674ab85aae63e8b99112ae4a84a992196674ab9533155d0b511e0af2d56b15d2d65ca7a15f3ec619792d616151459d4b2a6ce8a7a2234a324564b8b2eab95a4582f2a2b3a2ae0c3166ae9795cc5d2fa1592b45ac854f4c131ce9))))
(br 162
(br 123
(k 8 13 0x5b419b5bcb383eaa6116569962dc54cb33243e46493b1ce2cc264cb3044c46782c211e5396d6045acb0a765a9f21f21614ec9f13a47c6589d89513e4d98213e19e4c4c92b4d301af59d9d1815b4f90b30ce9f25a833ad7aba5acb6982bc91a1920ae979264ac966295a119d2c27c8fa2b239cad3443523e567675812ba2de33a2b5675646056b0e75843025842cc8fab2689221122ce65822561324af099302181674c9065992ba85ad671412ba5ad7f56432459ac227616e8f9a64e8b68bfaba2de60cba97f564b08acad6132dc8c9304dd)
(br 117
(k 9 17 0x1ab0caae6c08a998f09f0264c132cff0d79ab6dcb399eb9af215213e2a4dd04c9a13fcc10a933c604c9574332608a90c133c574b39922f2c7ada1a63244cc33c60aa6685792bab78c085699e63cc182ce6e9fe60c2b420cc133cc7ae611313a608c915a2ce4ecdd5bd590bc9810bc9815bc9f34c31c3f99214e3b44dd410ad5e4cf0c794f34c564b38b993e2da7c99e19e53cc924c17163d4f0ff6ac99b661b930d8f28209f63d7918d2e66bc5e453b1ecdace18159c59d711a15e56f06bcb795abcab235e322c383e99e53c356c0ace0ed6bca78d799ebc85c8e9192564bcade2f2c7aa66584d8b91592f22cc2cc9d30463ca79ba73aea069b1a2f23fc336bcade31e67ae62de31e4f8c90ad282679ea13327c53827c53b36b78d58c11791d2304c3ade29cff08b33ccb59c14e6586bc1823b4ff5e4cb065af2c7aea056af26596733c0f5196d399e6fc2f2be899b32c7ada0c95e43253b0648c121ccb5bd5305c9a632c6483044f93306090ea99416747395a16f32c698cf056ace604b993e11e639da1fe2ce4f8ceade266608e7375591870cf59cb7865863992b68b38c097932d8f18d2fa2f2635671791813056d3d45d45b57939d4f64c0f9604a718e1a61a6538b6853ace658528c5b02b793e0c12b23a464aba2b2324304b90b3b02549da0c132c59cb930c1821f42e4f9604ac96a6786bc2e58d18d2da7cb022ce0d366ce91815bc64ae20a96e47cb42a7aae0b794f30c2dc9f0c329c30cb306193e699ba0b730c6e99216f2cc5bca79863249d0a093a574b916f28e0d32da3258124c16d3e4cf19619e4fae635632c4faae13e32465a7619e7396a14f1a41dc9f0c79a127d3b06993a166b68ad0b399e5e48d24c3fc678c38b3b425e49f32c53c25456af22cce730561)
(br 105
(br 124
(k 8 16 0xecb02665792141322ce53cb7604d1152099152e68654a995715ec0b3a5a813263cb508f2bc7958426cb39820955f4608da2f2152324abb622fa59d9d0f496a33abeb0256405b10e63cb51e5611f416b31aa798d3b24cb021d916b264935e4b92ea1726642d5812e6b0816b3d4b92657d015eb78baa8eb084d8ba3c8891812b24889967412ac69520ceb3215e53c6746bcce95ec5b02b081f5812142bd792fa5d4c91611610b7ac235b3a2c2674674a759c675750d092aac83bcb7b3abe8b581de4d8b2ceaf26093a14f0b3a764f81cc7913a5798633c2bc6855715715e0992bc7916b16b53c9d604275590af077275612dcdd0688b915e4c8c08c09325a8548d11920ba5ab3a0a92bc24cbc83582e926c08c095e5aaea33a59c3325c8ba17212639c8d16abc8538da608c096f326304c79a15856d)
(br 152
(k 7 14 0xbe9b905cb1a19247d8d2b460aea1eabfae217d5ad811812fa2d6b8af2a79730568d49baba81d261afebe842cbf95a2e58d3021da5f5791a11ab5c4ca85cb1a32ac08608ad31abcb2631a3d4c097315eb5ace1b91675e4b598233611f66d673256d11f17d5ccb685c833d9d324274c9982bc8c09790cf0c9182be98d3d419e609ce14e65ad6a98d085d51f356b998b31a2eabf8c6ace0e9634324ed5c421c604c95b4172cd8cf5ad57)
(k 9 16 0x1671b92ce47d812c20873b4b09d20ed3bcbf8604ed47d990ad31e296b88992d6a789f10643ace5ac85827c9b54ced0ad67427c54ca7b162657d153153674be8cdad639c9d19d049a96b691abc8d196b09b1753b5795643b4ae8b0b165645f4acace09d5659d16716717f564b79da33659c39d4b5b430ece96f5745b57d0c31ce4eaf2d083a432d792c22f2c0a9e0e953cac8a7af27386046057931d6f1612f25c42b44a84a96ec084b8a98b75e4d119d1713165fd5d055b3a569ce8f87395715d13ab095902ad9d13a33abaaf2a985cca9a3e4ccb798677b5e023ce712abe84d8af574e907d1363a57915d16d16b234850791f4488216575711f4a92e414b2a6c98b9b323c89118f2f230c4d9520f2ac831ac8a9e152bc83b47909b2a46449164c29e7396715e619d22f25843e8c304894ec9972568538ad2d410ab889b054c793b41ce3c8c32b446af212a29c4d9521ea448ae97907aaba5e447c59cc70852a56d174604b68538c3126be95a5c8c897915a2a676ab2608c086ad732de6048519d0609ea215935e41ea3e8c98f52b412a4188f21420c5aca72bd0b324cf0c33321962745fd992dc27466464c9f0792dd8147c2444e95e1223322bd6122432cb58b38d4afe5bca7832ca713e2dd1f60410ecd89f13a2d6a095e23e679521322de4f9412fa5ace91670cb2dc50461afe2de3425bc65ace5d4274c98c15cc6858127c1a25589f0bf98131eb384fae65d4c30c113a5ba3e33c2744f83c89d264af564dd)))
(br 96
(k 9 18 0xb694f08d5acbe8acaba15d674be8428cb5b5790f509747cad05adbf604a985487a972b39312b20792a65acf55e40f26048b0b95d42e44b9520f22e65c89727d1f0acafe644b686d57f3225b5810a717217164cba95927c63ace2fe29e56442c33ace54c5b4ac96f0f27f96f19e47d6722c54cef18ec98cdad6bc84c85cae26643564c8835b454c52d6d1065fcb5af29899676827c850b51591925c4956bc0ca32c644951b4bcafa0b5ac257822caf2f2ce859cb996b674ab98e33a6785ac2d657aaeb897927624d7d2b41911b55cd932d6ac8658858c59cd27d932d6b8864dcd5d419610a1463290626d930c72b5793b4e9074afa16a23ea7ada0b92d45e4c32b42d65c8548c5b7e5f4955741935e56d16b1d22fa2fa1ad932dabc8a7a621ab64c45ab22da564b5a665685c84a9590951b4e957418b2d6779722ba5ad7f15d53c67559274c70ae96b5fcb30b895d14f2c25ca3e23e598369d20a968408b5ac792e22e44cc692b46841a439b3a468d0ababc8598b8a3e4e8bc99d2fe27422cc995aac996738c9933039d8f16b32c692761bf09b66ca98d218e73b3a1ce2a43364ed5915939c0e62ac9b54cb38d2d7af21336d4186bf97547c186bf84f89715320c54c9903598e4282ad5313232b2617f3d41cc85085195a15e459c13ec98695e4ad3b47c82655d3266840e71a49db26b6828d330ab20c1fe266558d2d782ac792c259da108507f32c996742c25585e4e717924c39cb35b4f916d2bab891a6882dacc8ccad65d4991532ea55c2ad6b06755d2a623eab87f91f32c579325ad996045d4c883f8a76e42de658b716613a8f85595ec09920c359c59ac218f33a61818660db9585750c96645859107392aae8b3afa7484cc7721627647c5ccbf97511f1dcb730c64c459961ab574999ce2665745bd6b14e578bf873ad62bcb316b06849d574306ae94e2bd9d0af4cd67564dd)
(k 8 15 0x2bcad03c8fa0fa488a916a2b4d10b90bab3ec98565935fce70478569d215a68aea07b1263e8f532427c2da5f47d39c2d48b07d2ea429720ed27c33a4292642b26585ab0ed1922b5990768fa2ce56aeab98538d115a2e474aae2ba326568ae8ac95a688b539c3026485acad6645c9ea3c80b5aba5c8fa2ce53c5f4c32d6569d22d46495e678458679925281b4a9157054ae2578a78d5aceba81963caf20f255d993b4ad0cb0be9991f4ba859d732ae569d25c8214e91ab3b4c94c42f24c8b91ce3249d)))))
(br 174
(br 117
(br 84
(k 8 15 0x68432dab14f14f2e6d79ce1d9342739ab5e43746bc325af30e57ccdae2628649ba26e53cb3b42d48e8af219262cb3adac0852cc726e0cb274ff0d393a324c1abeec9bd54c61dbf6846389da6e5bca984dc7f89d9bf54d81765790df8df9a754c9930615f19ea9992cc8cb8d79472e657c9bb522dd711991731ba18ed0b52a0b3a1533245e83d42356d0ff2cd992ce60864bb20c12cc31c5bcd362cb39720cb6f46f4d307d1a6ca8598952e25c9d28886786789f65c324314ce98b66466d4f13ec083e8cc98a73aae09f020ccb4ecff19eb3847834d8b1793fc9f0b918117a538b399667865cd0b165e57d52c31c7f9830ff65c32ebe9796bc67c9f1af32e67aa619e33eb3867b2e196d7aae1ba2e44ec8f1533d44ed9719613eab9135bc55c33c5389f15731d9722623c3aabc8638cf1f4479ce32e39ca98f532c7643a44e98b6f462cc144462d8153d89)
(k 9 18 0xb315905934cbd19d0b75d45e4692c262865833aa599927cc307a9965e8c709f0ff2be35e3327f9ba5bccb2cc2dc6385b8c71fc1675d4bc9967f86591e629320776241dd751992dc4b86288f332638cc87a91e2cc3e93e08f14f2dc5d4c531c1f4cb0c530ce717529e0c72c23798a17557c22d9f23c584ccade0c497a2dc850c0a9eb092a6997230211ea78bd1860be3120c31f5812aea795f1111864796e16e629920d497109530e33d81584889890cb04e9261027398a2143eaea5c823c599962e432c32e7f88f764ab89331499022ccf2de658c70cb05b92a31d4f16629e4784a85c99667b1219e2cc30e658cf23c2ccc754c44423ccb30cc91371fe06b12a264499166387fb0e04c8c2639a611612a5b88898e4786993e7496a30213632c6293a1fe27c8d0af96f6645b859cff0ff6643fcc49661ba32c7a857cf56649f0b331d810cb0ff0c527432cc7605791530cb3fc63ada4c854c1d49f1262dcb89612542749f39d8b16709f16f1d442a7a14f34c14f31c9316e7393ac4816e4a8c72742747393e33d791890b708b33c4f8d64686384a99e16e1264e9ce62820c9f09f39cb32e419e4a8b704299e4d863966274c909b0b72344a8638469724f9d20b7b36898bcb022f27399716f0692742d4ff16f18e3fcc30dd18e2967f93e33613acb98354c166348952a673b3a0c319e9b99919b65c66d6f2a618a73aae11311332d6f059a7632d972ae60427c9b8c719e3fd6717916673b12ac98211e18629c6a4624b327cdd0dd6640c3a9eb098a1a153c39d892de31261c4a91e698318a789f39c39cc53043041066087a92ac4860ac20bd3b57533cb916f0c1302b3862aae0e76a4478c088f352d784f8e72cd750cf0e731432e60cb314e27cdd0dd5bd9d56423c0faba8479a6638cf0c33744ecab98a2e64ecc13a491))
(br 110
(k 9 19 0x2fa54b024c96103d4658af13e4e932cc8a98ab0b713a3024f85495e4cb1213e205591d21523c8558a909d1860de315cb29c2acbd0bd25c204cf09f2bc9102742758129c1864e96e2d6579921660a75bd5307f2ac2ae9b8ab27c55c9d15e5ec6bc66cab09d52c65cd0a6e54cbeb021971fc4dd813fc2dc5786b4dca755c5184a8fe156418af0a1153644b38da5489d03f862d4f684ab26e0da7f8d093a1fe2dc57b5e4c9ea2de2cecf8ff0a113b0ab285bd54cabada06529c47c9f07a93e4e8599fe2bc6bce9245890be9d16242aec487f885a8e2fe9e8cfaa613aab9372642dc2ad1f15e64b020af52c33ea5b1239c39c4eaae23e322b78599fea98c493e7a8549cb099952559a10993fd6d66452c25c0b330d6b15653865c9d27c57ade32e306b9899957059b7acfb221ced7aa60bd2764f8d08a7284302cf97f2cc6045196e0b75fc6849f39d370b9b02624b39832fe17acf9332f67fab2189057b5ec093215e648e9584c10cbaea264b08d31590baab21e4c0af6658264cb6242dc5799217b6a433ad087f8bd93a4dca99320678fea98a33258113b0ab17f1fcd09af6c433c32467966cf87f855afa2fa4eaf6c4952181312302b583258128db12b211f2cc73b3e13a325330691925657b304f7)
(br 103
(k 9 17 0x5647482ce17a518fa26c4891e0bd23d532a410e3d49116131268421ca955cb916f0c958423d5304292a5c84097d08f5bc1744a972de96a2a66441522e9916640e72a45d073952c88548a353d750b91d2172548a998a698548c90b9152a795e1835d4624ab9596ac2cca95ec2c255cb91922a6bc855c738f2ac85cb120c91a2ce8498bd1ce3e8a10459ce62aea18a2e4549a6166284af2d41e46283e9593a415e2ae7485d10a58458511254ba9723025cc2824dc9f2f6d4b3a5e5ab312222cc8604539a6ab85e95e18a17339c509571f4674b697a141314b69daba952d08508b98b710a284b38f22e4604ac99d6a40851f4b96242e61ec698bd1f48889315e6485cda90bd171314604791a939a2a8d4b3a1422f4142599ce3eaea1da3143eb3207d2cca78a72bc23c23cb914e69952de98e0c55642964dcd10c58c54dc65d5339c579520fa2bc26ca92f418926ec09531f4579927b81867f85498ebc8c93120af9674dc2bd6f30c4dce71833aaa98a99feac84dd89063937624142639ce54d5924426e17928d53324f50584956045f4ba9572b2c885f4e7664768755792c2a99890ab96716a5ed890a139d3d060599312ab855d89302488629892d48d2e41eac8828d8909b152a98ca16d624648e931c624749fe16b64439ca9b022d65bca99676242545bc21d5326e509860a11949b1672bc59c625533fd590beb0213e3a2444b8aaecc8285112d62ea3b5710b8b3246b2216b6443158115e5d5590638b50ca7685a91a0a14f44285791aabb125cb7a2f211ac49a70950ed1ce234871eaab8d38f508d2dec492216d2a439c508c52e4624e9197356754b99811d167485ab218b6fca38baa9ebc8a59913025e4acace638489793021725e4f55f42e56116d16d08d5e58108d2e4a39593fc2f2c0873ab22b233ac0ae60b0ae6639720c7624f51710b96245ccb7862b2eac85c9ea1674f58155d37684c1)
(br 96
(k 9 16 0x3f87f8b922c2e6c0899ab255ca9850b127785c84c8ab314c707a8d2244ac828c619de2d430c79133234b909d18e11f2544f48d2e47a8cb6042acc088d1ee0d2604c73144eca98be89986b1e4ef1ee4d9a61fe31c2d4bc9610cb6241dab8961312639723ca4883fc65d5318c2bc5ba26ac9d218654c1d16759b19b64425459cbd30d5915318e1fe315810ed2e4604c3175063aa6ceab2bc8618ff0c331cab830cc71feb39530658b32f43bcc34ec5bb1203f9333fc5c83498ac08bc84b97259c5985c96e33a794996248d34426e17f6240dac4b227a855d9926ec095218a2ae5d59127a5c4b08bd89115f29e6389e8c52d49d17f14f65cdf91f624244618d593d28e63b32332312ba86449d5f5332e467c1562bd8b14f67d3313b2a63f862d471ab3029b98e08d1425c9711476740a2174c488d2e4952d57913716108d5c4235892e4624913a42ae17b2aecbb4e2f69997229e57cc717554c16eab8d5abe19b6ad7f4dd5939c11f2e4b3b1234e18a638ff60457c2da5c9815ec63af2085ada3327a9323122dac095212a18e7a8264c75b5790ab91a23e11aa79672dec49726987688f92a1336746286298e12a234429722222a4ce93b172b684f9eabc826e4f8913b4428753d4b6aae3289b97a2e4c093239a157735bd302166b691a0b92f2df87f89f59d4b0b909118eb392a03aaae7a96d15726e4693b08d1fea5952c49a226e2e4598c709923e61862899b3a2deab99634e5bcd30d11a64dd0b0cb0cb996b788f93b16f26e5e9a21a63449bacec4ab20c49ea0c5b3263ada548274f52dabc818a4f862a9e378a595f0c753c5e57517413acfaae17b62431557234b909d0bcb3e638b9b32ac83124e9725e561189062aae5c862ab209f2e467d595cc2e46455957c2b263af29b9ce12a73455d3d18a05eccb9ceab8b39131cece98e315593a5a1)
(k 5 8 0x31c638b95d4b08ce9522f64898a2ea5641f4a90ff3dcd105d18a2a4e9)))))
(br 186
(br 96
(br 169
(k 9 14 0xeb0da2746e830a999935b42759d16d5acbe8b689f375991ad39a2f46e87357d17d1674ccad30a2de6e8899dae88142e697a2a450ade362d59ba3622d5850dd27427ce688f967614ed6f447cc988f9f20e76ac8f96f306508b796b2cc52ccdaceb6b1211f53c5288f9723446c56d05296d09739c65b56d185c8c961d610d11ce33c3f95a17a75ba227433a3bc658348c92b5d135a1964e98e1ce0c716aea95a13a759720eb1ce56ada0cb3aa5c9b10b931c2e4eb3b5790f90691f213366439cf92f26293a0a132433ac9af276864864b265e847cb39721a233cf9312326675790d31da6482e5b90e7624bc8f90a798e33cc93acad0d399b296c98c919316629ebc9673ac3a2d89f216f26653c870a13242dedcace42c59b96b6864c769b92e464c1def5a66cc8ce8d68d68692b45e87786593276bd6bc8d68ce8f3b5abc8cf59c156738cf3e5850b791f21c730873fc624ab13a5f4a93322fa2663268f8a10a75ad99167326764beb124c8538b3324dd60431219ec0ae65b43565e8cb14247d852c2274738bd67466d6d0b798367432c6acbd6148f9da5a8c18a10c935e63dab113302b785084fa2630ac09da618b68ed1cd674d10d399b47cb688fb3ab5813a6e8d399b314294734e76bc7491f61466cc78638e69ced796d675330e72de1ce8f98353c31c66cad1a7142c283c8758ff13327463ce88699af66dd52b41932b44e9830cf285af0a169cc767469cd78c2b9a1af7559d09f17a759da19d66d6d5e559)
(br 167
(k 8 14 0x1963066e8648dd2b42f2c0b5a302be88fada19617ac58ad5bcb68b697a688b58c1861ad65656f374374e70bd19634c6e88596e2f273b4e3021965e96d1bab0873981050899152c09ba4c57d2ac1a76e5812b25e447d610a71a239c5f49891f32c2fabd9571a61527599e2ceb695a1520b552c5088327c2b4d12de06727c77996769721d232452cafada30255c22cac9ce1962fa7390e3022c273af217d55cc92b462c62cb5aae31227ccb3b414e0d2568a13244f8dc9815e45e45098605e7397a6384445e99e3746146e94239c30c32e568dd55c374e73a42e4ac9a12c2628568dd60456476af29b823ed68b78d3af2658658c73b58511f1ad2f247d8539c32c4c447c5e5316b4d30cb1427695a05c9ce2c27cb5a0cb1ce585c95f4c50a11bd302c48bea6213eac8e73749d)
(k 9 16 0x50b0a76827c859da1da61b3a0e90c767456ae616616a7497ae68d398f30a1855cc73b9a0ad17a19e50ba216a18e569ce2759d5e442c31cc30c732e73ad6624cf1a568c5b462a665ac5ac1964f85b58933ced69c4cc4c5a72b405ab12679da1dab583b4cf2b58b19d1ba3222e4ed0dd33acc93a2da2cec2857ccb3145b45b4e6b1e42c5d0e92ce5686e8ed1331a768d9d2742e47cad6b78b5856819299b026e8c51336749d5f41a2b68bd2fa0d119d6846b1d22deb39da30a65c98ad635e5fc6749d09d5f434cb78b386b6bd0b0ad14264a666386f4dd09d67431cc29710c368ced0dd05bb5665c33cb9197624ed734314d11bd1892fac0b620c3374738738ce98667ad69baae1a25b42f45fce75e439c5b47c868b42ab8345575bc39d7968cc3ac21421a130c30d97336ac850b1218eb68af96d16d65c3fc9bace3e4be86247cadad09836c457cb6850861861b2e66d5915731ec49da2dac1b9a032db93fcc4ace342af997306c387595f1a23a2b38b3b5a27464c508c0ace76833ca12f4674c78c0ace9b8758cf1a2b68b68af9dacc98b5e45fc5fd5f2f25b4b384e98918f59cb6b1613a57c625675f431eb396d2ac3145684f8c59de7696d2e434464d6d0c7ab26e9fe99a9626626662c5c89996b5f42d56139c57c2756104595f2b462c5cd6139cb68ed6b57915716b2e4b78c38738d32756119d2c2be8bc9615b4f90675af2fa998538d158428c32cc75e447d6b42d47)))
(br 90
(k 9 13 0xa996109133c12262ab222419e2ccc52a426e5097a1122fa5499633a3163fc5e9615b42247d064ccf196a99592b4d11610ad54cc90ed0553a41a22daa095315ec98bf95f28e739661a25281f5792b22e42ae39cad1bd5b4d1056b3a5b4c90ac9425e82e8ac98a29c4784790a11e5e9da6798e18e2b24783e8d485f5711f454c63b020fabc9522c21cea996f564c515308f42cc901ceb89895f4b68fa5c80c0adaa3ac2498d597919d2746056139c0b0879315810a3ac2ce93a19d2756f2bc1ce0e762c9d2e419d274af5bc09d6745589b39cabaa6c680d5b926a4c5275815f4f934c1f457cb71ecc724c2dd57324325110c714e5e864986282628b786393e14e27d5311e2e427c638a791e57c932222f4d30a99591f2568568f955c5c4b915930255c1e5411613e417223ced27c9322211226e5497a67824cb904795a6785c9862cc585a954d6d0fa29eb895207d2a41f4795e460424ab22c248824c7d171274b931426cbd39c39c2dd5f15f26663831d5f5bc57ca71471d243ade2dc738a716f63c3a43ea9e2f8504b7abe1675f418eb7b3a3b5532debe9972f22deb698d2e22a676a9e4783c8a595254c3b4b916119d2b20ad6757954c172b097d39c5645ca824099e2f276433c478a730e1323a48754c54d610d796f54d590b38f217a1e579152a58a98a92f20f2a08e951cff32ceb)
(br 123
(k 7 12 0xb39ba2fa698e70beace9989b96d5e54b2de2966896b0d150434c4ccbc89f19e1935b54139c3ac679920cb23eb58a51ce14e14299987604dd1a93125b589352c98d8b0a30275875af21371fccf2825e88f8cf0cf32cd154c1ba34cf918b0ab3758907c98137469afa2d617abe9ce19e19e73a6e0eb32c604d4869af2628d10cb32432ccf54d4f)
(k 9 15 0x64d4f14f33c54cb314f17d1f5310ce8a7b2661467421d574c4ad06d0a595a53d310a7a626247d5f4e919206d1f6b897907d4dc53c2dc50b0a15f5e53108f33ce72f421439c6596615a3421cebc94ab68d08b699e2947d3442962d65e81ec7d23c5b45687d21454c29d4b2be296a7b021d11ad5733ced08f94b2ae57cb385cade5e85e95a136302489da18953c2b54f2826298e2f46756f0ad2e41365e8ca8c32b418e5e847a9e5ad0b5f47d05e87d53c2f56b0bd504b95c417aa0864b22a9853831d7954c1af2f5530bd5048f08f5bced33c6642aecd855a1617a32c8faa6c08a98a996b2aeb78ab93ac49ba0c757c31d4f3323322755708fa9e1ce16ec4aae1a96356762c5fc678d48ecb1a352738d0b12a79475f53105e58527413a738a78c693a57828d6d60413ac0aae0da30298afa628579ba7c9a60cca820ed504505a731c504ff1415bcbe85ea6eaf861861abe09d30c9f0ceabe17a3749f4cc32c29d9533c57c62c6199e33a4f833d8959ced55c2fa6187693e31e0dd29cff0c794e5e4cf59c3b432cff5b43e461da92fa342635672f2afa961922ce2da998d88c9674ca86498b30ac3b02064a666e9876441ba539832661fcc38c919ec4839cb699d3146e8bd5040fe6387d0bd6742f46593a1d932c314e717a5696d5e431cab98108f32414e898459a909f59c53b025e9daa985e8658e763429cdd0d1abe54ca59371fc6045bca99372fa3686eb1618a374e71a755c1965686293a5b4302c5afa31239cdd14dc90beb1e0e73153706a4c52f49d01f5cd624c95c42f429c4f99617a73869ca99ce6287389f3745c4c90e762d870bc98b63c30ca9989604ed53ceb))))
(br 192
(br 96
(br 172
(k 8 17 0xd0a9e4c84ca66c289988f859d934ccd1899ad6c293a29e5ada50c996b614b3854c1a5d13da42d8577459c18eb39537b4bc8c56d4ed0d7a9e5ac39ca11662666144ccd13742662de6e9422e654cc50c559c66c99ad61676d5893b5bd16f1572741cb47c9d3365bd531533fc33c6e8d0ade9b8518d29d61fe1ce54c7fac25a8a9956132284c70679a528c1fe4dda510a758da8b3b4a1ce54dd531c31c558cb2a6285d11ce2ac790c92a6b08f92d4ad0ff0eb54ced05a9961f22be758b794634ea99a62fe57ca99ce2a6186738c931c9d5e423e4e84e95f5845e5371792ac64cc73061f2b7ad611f0d39deb5aa62a6b395f07cb2257c31daf5bc59cb79563fd3367426e5bda32d62d65fc5096f16f4cd9d1662d6584b793759d3d)
(br 158
(k 7 12 0x31c3b4a16245997f2e4648c5ac2b696f2d6027463932df93327c578cf0cf325670b086593a674be8998ed664990a71de5849b8b5933142639921424c46bc695a1326266be86bcb5b4a5f56716713a215b51731af62dbd16b4c416a738cf285892e557)
(br 176
(k 8 12 0x5b4be87393a085b0e4cb3202bcb939cb5051ad60e72e4b534c146ce96d344f910b2d631c5a99218b18ad185a9a219eb58c58bd196325870ce9a21f2d8a3ea98d387c9a632c9d34a18a288b90b93e4ad2d5af18b2be372d2b0a518ff2348d1ccb51a516a5583e4d327439c398469fe758c76746fcbd0d398732630eafb3aa9af216d6c4d18624d99936fcd189d674beaae1a607cb0a2fa6289534c2e4bc82e5792543e4af97d314e72741ac8f863b5e34af25f4694beb121ce33cf917923e6495a1925e860c2dcc90c92bd673741f2628c95b54f)
(k 9 16 0xe70c90c730a7689b8df8af266c484e9332d62be76b32ce8b38c95f40e498ac29676f456972ab8df9330ed30aaf8c5afa1da324c4acea5842cc90d2b6ac484f8d118e11ac48625bd2a46f4c93b43243256b0da93a5cafaa781862fe738ff57ccd8af96f51d9d0c98e89d61561d63e4ad214744bd04699b64c614c98c90c52347cba23a25e96a2622cec98429d67682662f9a61d61d6af87f16a658759920d20d2989931322626498e4eb3aa984c5531670c90b533ad7abe2bea58248b954c0517442496ac2833cb93e4ad16b1ce59c2662d44f9a631653ce757c0d2df9672fea5831c992d62d633a75a62a993a09d13e0d263abe031c9d57d3154c2a69895f5aca79dad6af20e72f219b684c9b1237a5f4c917d3e4336d38698c214634d7f0ad5f4579721425e43497d13205a8ba628a10cdb26bc9726245e4c931d4f187266664c19a70a111a1ea2a8688c4a664284696634e316c496a5c8998b916718aa7afa1315fce48ba1ea2d4ed2e4598bf8b3a9e14f1ac5399e548c48bfa66cc86799263867865b12374314d10f51a24c9fe32618ec18c5999684196cd96abca9609996b19263b3211a342428b52e41ce684c716abc8b59f2af842c39c85972428628ed1ea5ac314d10a10b39a2528ed18a31e1da3450b234234852e429cc96f4057a1663dc918f0af42db92e464c7cb12324b555c30a64c64a66132638664624ff374664d318e6d53329e2d631299b3231253dd114b6c464dc91996e4a90a70d32ac3ac9898e6482acd33e46d0b319b1bb322cc89997952d9303bcab64c2b45998e6481dacc97926454831ced3245acb94c48511114f15631cc90a909998eab8678a95adb91330c23447697236e1a25ad8b0b94cd89068aae3ac369b10ab9a2469f2de8658ab85e54b64c52d890eb1ecb90ab18e6486c4e73e4b554d6d))))
(k 9 14 0xa99592b4cf0da4f4768a50cf614294c2850842ca99611f4c91ab1923c86f47d2e4cf22c2b22e4e72bc2b2614e7274624ce9610951da1da638f214e2f20fab8911314a908f09554c439922e22b49e8952e404e92ac6af22a613aacb3a5f45e41f443a8e55c51caf1475bc0faa38648145472e4950a9b5615eb7851caf3244cb3a4e86bc6bc2bda92540fa4eb3aa3afab08b78648c3b565bd612a614b61cb916f2c25585c84795e4cada7c9a614b1662a6ac810e3e9f2b098a2f40b72b5611531fe4dc16e479f2c9859d4b28e16d64d531592a6b0966688322ac96d2faa996f0a7ae215a625591531f256439cc55ad370932da4dcbe8aca7a12a5eac23127f99e1922442345f4a99615b45847389327426cab3e4d33dc2e42a6768b0873ab2628b0b0e2e22a6769962be33c33d5330e648f20c526e2669eab22bea38ce89504a98a678659da325530710cb153314a908f19e31cc911113d214b96f407d23cc961c8b02cc991726587380f2479ceac87397207b31c9931423cf90b78659863e4b708f314c927432c4c8a91f20479166289308f32ccf0992f423c4dd590cb53c32c5eaa608f32c9d324f714f16e1364f8a994e0e71bc5b83c94e27c9d1892b22b25bd612be27a5e54b04a99d1e45484a9323b4584b69793255323c2a4c497903eaf209f2b4b0ab23c899111324c704992a0b092a3585f1360af92ab091e7384998e29cb934ceb))
(k 0 0 0x0))))))))
(br 136
(br 117
(br 174
(br 188
(k 9 15 0x4a84908b3242a66481f57530e5c97a1322546ecc31963242641c24cb0e11e4ab021f4c90c392a30233c7d2e48b064b02ba96a08f2e44687083e88f6046045844d2643023e9725a9a611634e3c69d96d0678fa234492e5990d30d58d30b70facc9727086adb11531c2cc8254c391634d81324850cb052d873326597237633228c950d2051664c70b518e4c85c98132ce105c8618690b72e47d01f5813324cb3a709a616e1320f52658132cbd05192a38428c164cb17217232c6505fb3a57c9b0b718728c956041341944a8afa76c0830c27dab19f6645b92a5c91e09217232c4db32147664b706593e1535dcef6047d3249d02cce11a45b4302b697a1f43023e9c24c9ca07f91ace8c70c90c76749d0a9827c8f31c274b73246792a2a612a638bd0d30bd54c990cf86934c0ce4f8e732c9d3d41321164daa61967f8bb98eb6832826c9f234618b50b539c30c5b9a633cb930430e51cff15f21ea984e860b3661de502cda761cd587f98216617a538bf1864e92a0f291acc8bd08117a698d383164f899b4ef28b31349d046b3213e11e6193a4a84a88d304b90b712a13e254b304293e2740b36646706761c950d313a4c89a03393e598da708c3834cbd2646487f86d3043048d04f91a2f4b95b4d9)
(br 116
(k 8 14 0xd9054a8212ac4b3a187734ce92210a254254dd16ac886c8254fc89a5a8dd654be8ddb0e276d2922b086e86e83fc5f9ba58922030d612c491254244a9192cc8b09990be91eca8710ab97333c5e8589a632c618b521c23cc91f421cd28b302a4810b123c7d05ea76ce895192b781f48f07d624548ff5f41a45498e1bb07d174369521524683e92a325996f4324c88a937a16a0fa549a6322c3830e34cb52456106d12212a1f45995210a64b32708ba98b2c25f42a5411770cf60c27d3b6242d43e8a911ac884886c91a2145eb4a0c319e6948b2541a62686591a2f422c952cc1f442999324b9)
(br 204
(k 9 16 0x5c8cf0b917e2dcd904a9722642e4a916e7084e85f85f93a4c8bb3741462dc9d2ae37ea985b89f2e4c10c31521525b84e98209d2fc618c196e17e3742dcd30b73045db4e4c85d87f982376548d9054a8e5b83d4a91ba3655762c2be51dbb1472dc43d572e46b0e50102709526593a28e34c619ba2c40b76bc9d2e47d07793a0549964eb3a1af274b7060dbb146a384a8c155c1f455c9f54d8b3241721923e8f52743956d0e103e93a64ab613a6c86487a93a60843d4b08b0c91b260d0f1eaa98454549923053b674384588172c88a9ac230cce9c21c24c93a1527a82e457c9d9eac888d3042762762dc4c93ab09b22a6584b78cb8b0ade9d867d3b2a6ad992d78ab8d790f5dc126ab98357ca5887aa6c591e2ea60cc38b9aee1b35dccb84096ef19b30e157c7f89f16d6ed8b05b9bb62d87306a38df8b756c2b6479470d3adaaf8c352c57c2fa7fae613e43c32cff28c5dc4590f2fa1fe6fca30ff2be5cccb78c43c2ee61ccb93edf9af08f2fc5cd5f69d530549ca09f34ccf8cb30410613e3fc99274549c21af584b996d36421e369920c1192c897719d5cd5f4ecb3)
(br 196
(k 8 13 0x1ca30667ade0fabe91e3fc254c70e8ada03574432c710face97a0b71f49d13b15339c4ec2f55334cf50c105b8b362c9d0c123c11e7385ea7630c4ecb72966981825991a1ea59c9d16a1f4cb029cc13d459cbd0fa6797209d2e434c32d531723fc4e97a0d32f4cf09504a972f2848b3a09f34c53ce719e7a87a8a9a96b68a9966608ca85e92213a3e81eca91822f4a5ada7284e828cbf1ce13a5b8c26c4186588e713e07b2ec9d24462c1cec593a59cc109d182244ff374890c116e14e2dc4a93a16ed28a985b9fe6bcdd84a972091675a507fb1639c5b93a358b789d9835847face13b6ec5b87134a2744a91e296316a984fa762a6618b72ccd90ab96118b2dc1f4cf5dc59c2dd8b0b713a478b798652d8306bd5b2ce11ed5afa16634d610835bd3b10f1c113a5b48f0b31f423c23cb91ea0cb3bc7d6bc6dd9d18332e6ad8b54cc9)
(k 9 17 0x15211e08f12a6749d2a654b2217134db12c232216623dab15309523cb393a34c31c6ad53675810b318e18316ec8967274b88a98c0b165dc3d57d2e24798230230262c604b70bb18b6059d2746446396609d27cc08b358416a1f48b06d0fa698b09810c88d262c95069c49644b08cb95360427d8b1f42be302a9b22ce93a12a19e7a98247832cb512204d2d45e85a8c91f41f49162c69cbe97534234ec0864b16192192d7ac21c234c6b2742d46987a99e60861c95027c8b3247d17507ab16c087ab4254cf50f555c604124c91f462c62dbb0c769c951535d59105b89f1f461c955849d09d1911f454d61454488738953048f07d18b1532eac889504ab3eb093a07560434c7d181254b50d32442744a982599722fa634d084e88f19219e34c7d0c30a98fa648649ead78dd8325531ce505a72cd910c08face952e48c586742dc9d62cb39222de6759517230eb686e99d0325536742fc27cdd16e4e8953ca2a633aafbb21c93cad39bb61d8b0e50b3304c38ff5b5810ff2de34e30e4eb16059a8e4e96f675711953166046741c2ce93a28ed285989d605870e4b021c2d2995153674e50c3966342ce8a396f62c51d8117759cd3584d9)))))
(br 108
(k 9 17 0x55ca9854c3054b10d55d3314b2bec383258718f3054f60418257c52d8708f325816c42ccca9876340df9663fd5b0a7166a5b0e0bb196a595331e30452c57d532cc1826755f2b65ba662a661859992cc813a30c2650d66423cd78996353b16d0caa1a664c3a1ad28b79993625385bdbf19b6959d181362b6a8e346c6abe59c634b68538cb0a7294b69962e42e4c12342e46593a3265e9fe2dac583045a99614e4787face39c27c7f98f30c2cc5cab60e721457d8d5b50d52c62c34a66d6719b0c116ec0849b4e61d5f434b6869486a8e5b461adea782959d0e16c4614275ad32605a98234cbd0254c12d50d08d3947642993aceb0230264d6d1b717a17aaf8db83d85d91e32d5f2d443cc9b1630c29c408d4a1a10f2cc5f93a4cb1a1ca352c68b90cb19d34e469935b414c2644cc5fb3a635a73264eb32a9af20cca96b6861d8934e18763c60b0218653d4b4341ce2dd0d34e4e8868cf5bc33c7f8a7986b385a8ceaf25b416e86a9e0cd91e32d4b16e53abe0bcb3acc98d56c57c998a710d172b68605a753d4716f0b92be34a34a5ba6653c51c4ccb70b757c4e94e86816e99a1a5b59955d710186ca9326e848829d8729453d951725e96d17315321a2a62a6c5b3ac39950c385a869d5f2f5531532759d5e421acaaae21a0956bc9d18b61c2f4e553d8119530233a4344c85194ec38739a32f628e27473b261cec38bd986a78bca7613a374434b529e1ba61aaed281664e88d10d16627d8751cab83758754c5e44e8b910d2dc61cb310d55c5e53b0c9b0ea994e13a2646593b2ae61b32b082c213aafb3ad28584dd1612bece8b099d5e5990c28cc9792dd5f63418752cb7834d9d54d8d5b541)
(br 114
(k 9 18 0x322cc94b2ce18930ccc96f56c0e95f5cd1331866eaae3a22b6c48664dd1991f5a90996046659d19d0e91326e8658b313a61b22a98a98c89d231e31ea9b12a7860430cc586195367599153296599320cb664d48ab91e53c6655315330ca90ff0beaae2b67f9121a62a411e48986a98a9a9ec4ada19915329e6e96d5d42f4b69522a6c486e42a5b15b4d2acea081bac3813a6196e176c58fa0cb2a630d99674b3861d5323c0c361d99199504b3264694c394f6246543e8d28ab986488ca86e922ba830d876642f45d4dd3321fe23cc3294e95842cc362a990253ce70d8996498b795330cc095a23431ca50ad0ad604b10419861864697d30418646810298b3a5a8adada1f46743e8618cb19331d6d2942cc5b8478ba96129cc30b395f634c709b0c32cc51cb70c329c2dcd36740b71359d15329e5bc5846056f2ea3eb5a65830c651c91f57d27426c3288f11a608af82b95314f29ca51a339c22caf91659ca508b1ce438a58a728e54cb11472dca798e08123c51cb70b72c4d3047a9656c23c22ccb54c5bd4f30c2be1fd4129e30c34c8f33cad1e42b6988c104dada5f4b117a2485888d0658f20f2ce84d98252831a3c96130c32d9d2745e8b232a2ea3e85e91a2c4568cc85b8cb1e42043c99e5283eafa74814e4e98608f30cb108f18e5984e96a11a15b30c9d2dc14e6197616e1a416ca53022820a75cd5316d52ca7986568a985298131cbd0ef2be23ca986055328ec885696a0ad96e5684e94e709a61811f45bc6c553181584ad1612f42a631c664812b4724205993024e8585810925eb3a33215a4eb1a332384caafa2a6302528bd5b4cb1810c70bd32c32c8d5b4c126579)
(br 138
(k 8 17 0x16f31a3361527384e986be8a3864aae53c5f4ce93a638cc813eddabebe8d685c8e49c230e6485c97abe8c685c8ce992ccadead85c82dd836b460d7d16f30d4f0e4b260ce9a6d8ade077b3a6d573047b560bf5cc9d324264bd6040ad32470b6219669d810cb0db8c96749d19d2f432d7d72587067443c4d674329322e4be93a708132ce89b274c919d15f26c7495acc8708569721a65eb1aa9af21b90ab98e302a991615a2f2a99a6648a3863a960bcb3a568ce9baa9b323325c822cb914b23d875b41a633c7d0c0aa61852a4c72f465cc098d053ccf1a63eafa5b4bc97204f8c7196b68da5f4ce9922f214b2a6d49990c95e59d2741926655318e2f429e30caf98e192a98a595366499056c60553664991a930264989274dd5d466417a4c8e9172c38c396a3165d4605790e11cd32c30c6a4993746a45c8c99c2beb0ea98654e955c5e430ebe97213e30cdd1870c3374e953d61)
(k 9 15 0x2a6131274cb18e1a6b0b3a254548c684a8d6972b085c869ac267469ca794b0d329618e34d536749d056aa6c6af233a549c229e57c43c2756f09d57c2e64eb5aa98ceae211628e69834c930bbaf2a3b3a1a65e8a994733a57c6747d1532be61c8f2756114f1a66ac54d875f4c91831bd55c3244caa6664c4aa657ca39571bd325330c92be6f5870c93726f54f14715f0abb3216e5c98934d3305c99ea78a784cc8f54cc90c92648519b0ff59ca383fd9d19629dcf19d69c274b751c9d90d57c69c869ad1a757cb7a9e2ce21e30ab7b4e1963245915f2549d0d3a66192af95ace85a97a09993ed384e99626657d9d43439e42ada64d535e467423cbe90d55cb381feb69674cc33ca7059ada61a9605c9ced3864b7a2ceb690d53d71305810a395b29e54c262659815e49910d6241792745e4a991ece82756f09d5845c82f26749d3bc2f4ce87b27d530735bd26229ed49531244c4b08f229e52c675536057d1f4c90a984c9fe33a6397a08f16e57c21d531fe16f3240f264ab64f8fa6757d15f08754c54c8f17e0aa6387919524430ca99a6869d20be8cf23c7d14f1712e4618be94e5044c42d8bb14f5c453cb3b1e54ccb1571462dc5c4cb34c26c5f8c7324bd02d45517286853d0d14f15b434a999611e6999d1f4296658624cf13ea79532822a62e2a798e15332c1c4c730cbd3a419686864b3a4e9522be30c57d790c30c362427c7f8c35e45e4cf59c186266ccada37417e57d33435571791fe33cab85e49961c19e8696a09d3fc5f5572f261ab637218e16a868b68b12f457c9d5e4664ce8ccada2da8686e90d55d3351c37218134d89069972bca1a14ace8c8989332be823cd319632432cc9af230d6d0cb1815e4166b69925e8624c30c332418162c59b324c9baa986245fb125a95f43410a5caf22f2658af8bca1a638c91895f4312448cb1925e8868c92743244c89d3754f30575)))))
(br 119
(br 114
(k 9 16 0xd302acceaa6b096d45458448ab60ad0ad2da368c88ad9c23d8a997708f56ca530c186ad858a2a69830d6d2ba234c115d21e304638a516d15a2958d32d990469822d41fc5a9411632b65758d33c3049898e1632966785293131cbb04ed5374c4ece10a519e4c4b509b16f43c45a9e1822b670afa6184d8a70ad2ac4c4b513a2c4d3276558b50ab23411ab69821862d49d19510f5b4ad0c131c22c5a94a1422625a89893a28256c6054b2b58d32c32c31cd30cb0284ab64cc71865282941e4cc8da2d4c30618e114ac699634d5b0b697d30c2b661a9e31e53cab05687f1266580da5098e558c68c72ec1262f50f30d5345419617a6185e98eb697d14a609322bc992ac55a2a569962c432c2ac4ca2a688bf0a595a0ad4549d30c1625f42b49d6355b15318618d30c7f2940ab43c3f95a5f4ae856cab15332c604c32bab69822de2625dd6317718660d4b28e181326568b7856b1a6056d54c2844eaba638d2bc8c68634c994a454adbf234a608454d10ad30450860a9ed88b6abac48d883e87459d0ce9a630c9104913a3eaba2babe817aae922b0b120508bb97a3055d0488c154d75030c68aa6fcb1a193262a99872c62a6ab867a9ed8b12b691231a0932d4bd055c7d2ec634a51412b4cf09897a2c4568cf31c18eae833d792b44c8b534c1f45d55b26219e4c426d5b2f44c84689897a5884594a1165681f4bd0892b57d30ce9)
(br 138
(k 9 15 0xd106099e5c858ca30ab13e6885199e0b558ce70e10f23441fcc11812ba5d460d6328c574be8991725a860d5d2de63986bc82c65aafa16a6585f4cb19e518ae97531ce909b98616333c1166889d16a304c3061aba709720c48b515e3eafa186ae9d2ab85d85a82faab96a619c234458c619961c209d15758ce12ea664c31a25182e4d130469ab631a5d4ae83859d18e26ec695d5e41d2b89791890cf2e431c33cb95e55d62c1832ad8b172b681f43a4c5abac496d0b518ab885b4c51c205a9d2d48bd0d316333cc99722c670b922da60af2be83a4c32ea18367460cceac61c2be85c85295ac6af204c93a5d80fa7098632c6997204c93a7098e2c6588c157431c5cadacca9616d0b11a90b534d77584990a31a62bab086998e748b68b69a65d460c69869b32ae972a385e42b4b918ab18a306ed5d2fabc8aeac23c8b08ae8da339c26185f5612f20528f2bc981172b18748c51722658732c0b90ceb525e49930ce13124e8584ba830d6315d31ac38d3aeabc83eb1207d5d41f56d6a4d10cb2ba748674cc93a13a2fab18d3b0e63579061c795e461d810558a11f59904caf26649d574e12ec2f416f3020d2aeaf202699d665792fa574993849d31c052d6d10f33a5b58117256af26885d4d11326598218a344186c095a16a1f42acc11e431423462ada18a2f59d17a574c6b0218a3e86390f1b164cbeadabc8c299d0fa302124c51622c217ac09a22c25f4b56a49916d1a2c4814660ada5d4b091218a2c45a8bc8fa7484689d024ab65e85ac2248f43c658a32ac5e4ae8c52d421e4784e87d2d45d48930cb934d53)
(k 9 17 0xc526233cb90d32642a652cd317a33c1a66795a2aebe992027c8f2f5891d205f48f34d891955840fa649725a862c5c8e4971324d305e9a6b093a16a08f1f4c90ab2e43241627492216a34cb931ccf04895327613aab9a628c31ccb0d333c3242644589d31cb525c2e4308448c91722649d0192caac25a9a12f23c817d684bd1d2c49220b93a464b32adaba17a15b19e31cbd2e43a464831c678489a65e8c49792b6ae89a08926474b0a3142e46485596f0bcaa6ad8b9191189322ad83255b1572e4cf1894c57d34c7d2d40fa04799f3325f47d0c355cc956c1472a63e8e491264b3a262629a64eaea1771776b43fca38deb06b68b6ae6a585acd68a30c531c9d19d2b4264bd0855b57934c5e4d154c3242e4d155c0cf5b45e89d5e54f0cea962c63256d061adaab94f5c45b43154f0c5316ab9535f4192e699d067af21a6c48679920a718626464cd12e463cb1b320b943c52ca998ebc8ba0d1624bc97ab68c4afa3226742e4c52757504a91f05191f1d462c9516319634c8d0bb11a16a67942c48c88cb0c334c9d2e413ac88678b18cb3d4ce867ada1ea55c519a23ca6741b4a597f3d4b69a6c49120a313ac584e81958b0c3254b919f06d34c34cc709d0da519eac48c5989605d907a8619a6c893209d2e40e62ac6384691e4c84288d2e419427cf5274d309932c2e4cf6641ea5b4558da08f54c5dd8b55c638638ab33c6744793a648344a30a7946678679d517714654db16042a628db15b45f455869a76186a7b3e0cf254b509517728e54cf514b2eeb698e0fe27430c738cf31c468b52e579574c1)))
(br 127
(br 114
(k 9 14 0x6e841ab60e758435aad96f2dabc8bc983575470d118e1335b4aeb1218216764cbf98e1a22da60b12bc85e58916267a960d3b265cd6d16d1bab086882a47d33c5686c9bab18264dd5754115d15d32634465cb38e114abc8e91af09d6349915d5cc7b31c56c5f8c123d531750dd2c2cc84c8679d2ae85ccc75b42fcb69732f63d8d3aba638bb99e64c9daf2a385b4790b72a41f4b695d0479565499e0d25f8dd04eaea5e4c681e5792b4ae83cada63a82598b98bcb761a23527091e6fc50870afa18e988c10c14ec1533846c9995e4be8c6868aa6b682e6d3a76ae8d4aeaad85d5890ad9316258d058d6d45c2f6b6a66cc811e67ada4c5810c15f40fa5b5891d2ae82eedd8be29c11a6c8cf182478ad8c12eebfaf2a582b43e96d5dc1b2bb94a0fa0fa5583eaba31a5699e2be98a825d87485aaf231a176665751756246a4deafaad85a8bdaf2b38b52eabc931634c88e79756245e58119137a2257d1ec5dcc69812625d46343525daeaad91ea984499937a2febd95314b37a56d635b434661cc8aea2eec0ac226c8787d2fac49671993a4bc86eb0217f17f43d4b116e7822d4b074a96be96723c5baba0bdaf2b68568dd1bd5b5631752daa98cc8664dd6b4b6ac211e1ba5b8b32ce5fd5d504c3)
(k 9 14 0x5d41665c98a384b50624bcaee688bb9993855d04eb126e80e13264e9635e5531791c2a5864c4cc6d21a5482d5470bb52ca99d21725e49d1baba8678bf97909533c5a9d21523a4254e10e91475fc658e72d42a61535dd993845c93a59823e2cd990a99c24e9326eaba638344618d0ac616d5d57952c32ca38bcadaaf86885e57f51c5e4a38b532d5d06d13a1752e55d0cb624ccab61a21935b44eaea11e64c65b322da5d42d4cb17564d7905a996aeaa61320f2922c48c4ada604166b6854c9f2c6c0932ae852c618618cb54c17e998c35b452d3126575374166ae8574cb52c64cbc95d54c6e9ea608126bc86185b91accab62b62b6488bc972ae85dac65c4ad9616a43a99315d2dc970aea962c6a099e2ce58c6754b16316352cad8c9aa6624b8b1a0b75e59929456c67815b52d1709907b13e54ca55e4cb2742d4ad8ce93a2555d38414b58cab1410c11772ed4b5b4a982dcbb31aad8a59532b64d8bf820d632a6bb8b71563055d05b57752cb08bb94158c18543c8f54c332d495d56c5b98673828c2646d06d1c58137a63c6f563199186146c38c3b4ab0865561504bf9832c6ea93b2ce17330231c912da5187493616328ccf0a09565b8bf90f2ce2dcc30b1b2a60459d6d32d5d374d9))
(br 115
(br 108
(br 174
(k 8 14 0x9b23c2bc304b934c26c8f88f97223cab0709a731c12a5b5992e42bcd0ac22f266429aa65981944686249d3758b09d2e458cc38dd58413ace84e9ba1ba599791792e4757542d61ecb30b19d22da5acad96618227434ccf09b58c5b45c49513a59b1634269c5fca3aee56d790e12544d8254b31744f88d7340ba5989f5b5992e42e434ca91822f24e8c316334e07b52c61afe316b59666385c89b0931632edcf17f2ae618bf96b30e58c61dcf2cc274488b5394166d7b02b0b7e09152cb685984d8b32d458c5992a8a8b68952e426c5c85c95330c2e42c24a9022a6619662c20f65c9532ed7705cb76296d396b0b955ccf03d9666ea1e33612ed391508d13a26c5d8b0986bb85c89113a5b4c103849d1222144d2cc604b096d374b7)
(k 9 14 0x29633a26eab95b6346d42cc6653317f30d9d15714b674b537a4e8bf86142d4cf2fe69aae51c0ab58c578b198667a9e15f52cb318d56d0d15318d1a4634a994a14a2b64b9720bfa96cc8c0aa629656ca9b3a15f326a594f69457cad8389772b6295536349d0166afaeea582e4688c32cd530b553c095172b1a9e6782e45bb1aada1abc86749d16305b94abb8bb8a52e58d5046642d5470a3aee19d504b314133acc851d9d6049d0c3074b2acc82459909530cc50e929ed28629ab28ec0854d1518b274d29812ccdd185067ac62c6c98a7b0e1bac0b4a30aa995733286ac22a62e230c64cb1859b12a59772ccc987a59358cafa823266a55b1b9312a9b1a1b958454c64d8b2b6584abb128a8a59531930c732621abba9654cadb1abc8504c5ac651cad94f2ae10d55ca7ae2de8a7869d4f66cc39732be29eb18abac22c2a382ae8798614a374d1326a98bc836845da72145296618a30415e8b9660852ccd1136c98c58c591e678598a53754b60430cbc9632ee628bc97231222ebb847b4e5982357921a23c59986a596108f17255d5f0b32ae2ae61ab61562cd470b91762fc3164796631e61861af264d536656d))
(br 84
(k 9 14 0x52d7d04ea96ce98d60435207d58d4f0618faab85acc53324eafa2345681f49ba9604ab323054b08b9a9186a598a4eb3a8a864d332ae266a98ab9862ae6f4c495334437adca9e16628e558558c366416656d99234196c98c49811f41f5a91331862fc608cb665530ccaa62a6c495a72852d8b06f57129e55cc55f41a699ac6d39561666182b4c131d4b0ab56d990558b352c304c70ab58cadb122d63445f9ca32c394c30a5a6660b1203687d3156b0c51969985ac8718660b32a9a2ab68c68ab5040a656c348a7b0216a53d3131460864d81322608d10da30aa08a7b52d3836b1632634436b120a14cc6186d0ba23cbd8528b932d3314b45c174c3315995b419634469aa637266467b161531a6cc98b3144ccb909898a32c99a62ad96a2b6ab8adaa6698a9b221891916f5cd3957d064d8154c52d8b0a59561d2a98296b6a2a62b3218a9bb3a3e81331a6d4b3a3e8be98106a5151f59914a628b919d3049d0a5a2e30ca7856d5715b5ac56d530b30b311e56d4b2ae2aecc98a698ad8598cf31c55d893450d5d46bc598f50b30cba2a32e296b194f33c60956c585b4c11ea1825998e182191304f52745b45b5150e556c4ccd11811cd33a7a96d305530678478659562cdcd1f431655ada18b5b426631d6d2ccc1046832d531f4e50c72544eb3a06d059b3e5acc7304659ea1ea11e21e658c319e3e88a84298e4a9c2cc8c58624951742b6c49a11f423e5fd5b0ab9a62bccf08d133274c16441824a86093a23443c7d66430ebb95b0ab91a60847c469820ba599bd6656d2e423c73433ca9833d912e47d08b674d30c885d254c73a55d)
(br 92
(k 9 15 0x6989a12a09ae498d58cc38af1a6bc84ab12bb8698cf1f42cd5b0c705e47931cb32b61666993a0254e12ccc71a6cc82c6b084fb320d3b32b18ba274c70b996d2fe5984b8299122d5770b356cd32441ab30a3aa1a18d262434d32343e81d4cf262568679315f40ea18e4e9a12cc1a63e99eae819eae9a60254b32755d31c7917710d2d42d4d321457463922c0808934c326699311e4488af94f2a655d814344347d0d483a87d5c4c5262be8678688faae96aba809f1a2de88509990a598bab6818a2cd331861532ccd15b432668af24689d04296352c21ebcaa62c65b54f6b42d57d099a9e55c2cc2d4d362c1cd4cda7312a98378658c31944a93a1ea55c5b48d09d255991990b6abe599a111f6242544f8ab0a3b7e59b1618e2be27cb312abe8254b696333c5ac6597f2da638cf95717f0c35acb68cf31d991330cf2d66385996ac894219e624be862d9f5fc54da70b32d5791755d15d2f216a62815632c63a661b918a9996630c2ccd15b44e8664c55f45d5d4c1)
(br 116
(k 8 11 0x10e6eb3212a5886e9660fa698322868da57421a58577195116ad95d224122ae9660972443842cc915749898e5a85e44783cac24585f54b17d54c2d55d2cc5841b48b1f57d23cb50cb845a9e52caf4dc2c25748b54cc30c30fa5f599189574575610815e55318f12a2aeb597916a9b9760b504f96a3eafa09f57462862966a988d1612c4569a62e206998a2d57d17d5e454cabb1a368578488cc942ba9ba0e13321ba2a8af2844a8c49222c55d31d15)
(br 188
(k 9 16 0x5741b45b4851335755306d2da0ca15ada90a574c70c58a7852aa6c995b5b57526e5f414b2a6bb99360431d5d2fa4e98215d60454cd885689d6042a62858d18d604a51813046356d0c10b369d5d5dc2ec6c55318218234e54cad31d311630a9b6234ec0ada1a215a638cb14a2665f82bd4158c2bd4b6359318d1371532b5c9182ad84e8b10e1362568c15f4e509d18a1963857d09d3043145696d09d304c726e17d266578c51372fa6086199331c18e4f996a78284e10b314a688508d10e53025698e13e1965d8d3314181674b695a14b326b691a3625084cd9d2da52835a62b024e982a9a2a054cbb28415332c57a2a1170fa6588a91e6993a31a0fa5f45f4a3953574b32d4e10ad0ce8cea2a33cb5177434b6b022a61c25ab1a0fa5b5750b52c20fa15656c589a621e16a69966a985a95e31d5d34464c2ac58da52a6d699d0c0aa64dd150ab2d445454c2158118eb6834263942ba8ba29653c2b5531535d46d19901d59d16d4cc34e55a1e64d8154c9b91a34e3d419e5084a8da2d4c716d1eaa9aba5f4c10bbad6584ad8a39535745acc795334eb682ac2ac9b33c2b46795d2da598b70c714218e569763042b454d6d1366890a10f18e16656c5b9864ea1e52ca394f2c256ca995a10f5acad96111f19ea3b3a0cb54cc39632822a6a395b29eb685088d0fa13a284599c233c60abaeb8a9870861a9e2d5d70ad3057d0ad16a15a19354ca51422b64e85091e6589704b9864d8b70c11965d8ae847afa67b4616226264ca59612b40ab52cb32625a83857d56c4cc26c7098e0da5aa8e0b519c2ac8f17d32c22c8795a21e2d59354cd339479)
(k 7 11 0x15d0dd274176ab9530a98fa2bcd145415b5748a9a2274d318b0ab2faae8584ab1f46e8ad0ab6c57d2daa785d8c30489865848f55c31aba8d8afa5b443cbeabaa99ca15a1755b45f54f17d18b53d5d14f56cab069aae2baa7834d5729ec593a17d5d53706eb7a1ea7555d262382122ae8f55f42ba4cd4b5b55330589))))))
(br 135
(k 9 16 0x4f95a30a2d65e5935b4ab9a633c6245986e85497a3242cc5c8dd2dd7719e15237467996ae83e81771f4cb57422d572a61922f25c8bc97954d813323e9723255d34c374af14f14f2bc6998e8a8b08664cb374664a785c83e99d5e55d05cb323166445bc538ae972bca76698b08a595d332bc98e8a93a18614f32c9d03eb2219d2744ab3218b664ab99eae98d3025483e89d02fc53aa6bc87d1531811f4b95749895705caf20b92b46f4c6aaec0855cb9574cf2d4e10e68cf0c32555d153674574bcb1a6c82acad2da3641b2558b3332ae8574ab15a548638338b18ae94160c7b2ac3063d986a595717d0c714f2ad6d022454b12beace2f2b7853d7d58c5dd5f1793322ac6254f1795bd5d17916f16655a762f22cc5586198953d6106793116d2956f06914a638b58caaba5b561504cb16118b13a17a275794546e8b99772cc5ac5ccc49810c35b461c588ab58430c5584c97abca2a0dd191224c30bf15226c875dc1cc47966a985999908f166a9abe0a90ab2b4cf1875dc0b518d2b4795e42aca94c5410dd26217e2ee478d233d5734ce5)
(k 9 16 0x57c5e5670cf6054b0d916ab083e85c83593a13e146bc8fa8a833ad08a32745e416a9d93ebb96633d5d1610af2de51d5d16f5042c62c6b7a822f2afa621932bd4b0ab1612b4a399e72870872a622ba3945c4d933c60aae1221e42c26c93a3041226caba312574890a09ca15d3845cd4b2aecc81acaf364993742b431cba9ba2ee1772d6b79022fe638b79472ee25cb919eae85bd9d0dd664172c5aba5acbaabe316172c88aeac20cf2e4b0b12634c28548e516abe85bcbead6ba8314d91772d57155c31c2e23c83caf25783c93e0ad5c4b399ea582b4c715d584364b9504e90a79412f42e55d1c2023d4b29eae9d2488bc84a8b907b1865ea9e6346345ca8266412a59cb957405992aaeaee30ce13641775e55d2c65a8c485dcc75b42f4b6af25745e4ceafa0ab75ca58bc95d2c42ce5bc1fd8f23cb5986a782fac491e191584bea9ead831cb0aee2c42c4ab51ce50cc85b54b6242f4beaf215631d5d394c10375172bc2fe638bbb1e47828c6198e31e558bc8b5072afa6191e67816a2e4cf5dc5899b57c2b6748c58bcafa31674aba4f8708bb8f55dcad8cf1821c25baf23742d4e908b09d2dc16e16e4e9326eb32ae858467aee234d90b55d418ebb88d181073664b10b133c66cab0b095e33d933954702e5990b90b5584e95754134d13))))))
(br 116
(br 176
(br 162
(br 134
(k 8 14 0x6795e15b30c5b9b232c0bf51c9d8d32fd775e436434cb527c17e34cb50933042d4d92dc196a38364b75dd8719e17732c182c78bf4ec4ed830b512a6c98618f364c1a9e758678c314a1326c8bb08f8af30ca796b196608b983e83686096e2bc95067982569860488d96bc56b2a2e25d4bcb1e2eaada9e1b25cd6b34d0b0b517e5cc176bc98e1326c832cb53042c43657761c2d4528bb15e16e30eb39821672545a9871826c9867f84580a25a966bb8644850971751a62d63c98e568d90511752ccb556c2b45aca790a2546c99e1262d62d4b13e41866c9ba294e7)
(br 110
(k 8 14 0x61830d770c960caf0793062949f0d34ec30c30ca53645cc4f8d5a9e1865bade2fc3b8f2304b393ebb8b985f8792954709f04c8f2294b760c27c30c4c97e9d9d633c19e618a794116b34c34c598b751c63869869ad66195e1732fea396f19e5accb44c12a1b264c9f34c5044a8419866789d97e0c30b313e4c9b207f3324c84099e729961862fcc142c30416e529b232c36452852996619fe1620c716630cad1e431c9102c5152cc63cc32ec2cc1626192a27c5646d4adad6459821761025b8c319930e17f30c4f95e4a8c1364e7)
(k 9 15 0xe519f6bcd5b2a2765cd9305a8729916c5930b59ca34d5b1b13ac53c5d4e71865acc16e43ac2e6d596b64c62d7711f326c18d78eb1af34c30d7763dc917b13b5fcc19770c715b34d6b1930891732ccd31733acfb0dcad660b320b3059b2673839cff3065ad5b0b58e71e4cf31c167276bb8ef19e6185dcc32fc8908593e4ec738858af3bcc342c4f91225c1e44b8b539d770c3085504cf0e71322255b34c27c7f8cf1675dc16a4f8bf16e2ec34cc94ec0f29d8e530c1765b8cf13eab9d619e0890f2618bf3944894a0d327c858758d31fe5a8698b539c1ced78325832bc20d5908599215eacaee372324325832b2ba8bbad6619822d60af5ac30d7734c34c9f08b1822f22e6b59a6738738c333d156740cf2e44f8588c716b17c9d962698589822646d1942ee45b325fa765dcd33ac5d8458d333c22cc72c422ccf25c598cc9622bc4c9152e44d04d6740c756c2ce5995b34c2765dcd30d961ceb05ace7186f49952e21864ca2a268c12d42d42d6ce84fae26085c5a93326c830c7f9b24c83326a4af0518bb33c619126c86c98e16e1166385799e0b339c619b28a85786a5712826c8bb9622e215e288b12b62ee758892d436444915264d31342c42c4c102c44cb326453b057962859a61fe55c34caf0d347c9d98606649f4eceb2166484596717755c2ec608c947c5799e3692a019ec8b6266489122588665772e4608993941cead8e50cc912132ad9a618e34c6584f8bb9a631cb104f9a6649d61962d65dcd31710c708734cb139d1508522639c08b6645e4cc9a642857922588e50eb324cf1f55d)))
(br 174
(br 112
(k 7 13 0x618588c198a9db3261ceb0664eb2e6629662ae18a9d94627639cab9762760fa588950b339cd30c718a5782c67f8ef24c314e718b0b31a6739570e71a657aee1de3fc9d8b99a655ceb2d4664638b50891530b993e5dd3b3ac679a64287785c8dd099214629960cf13ea98196c3aa65dcb59deb9857aae0f22542ec5989f0b522cc5030c5996a6292217658854dab31c23c639a60dd2c411e3c8912d4af39d15)
(br 92
(k 9 16 0x4cab666418356c27d77664d282555b64491040899724cc8a985f4d33329d8bb97d55c913ac5e4cc93d304664d91ce488ab9162bccc85a8f22f42b6678d2aee09139cb534c34c489d616e276758d2999312ad8b339411a625d530411a205992f21af2dc3053b624d979423e2dd992ae5ccc897d454d0823ea096b61c1841a631c7d1d57d4910ada762dcd9624ba84ec6cb12bc8d79a74542548a86388a95e19e454d31d63e8758599a6454b51e51d639a8a9ca0eb19e488af16a46b220953ea214c70b597734eee8a3bea34aad9a6162728b9a2a364455896646640eb58c6298e2685dc9d89a69baa0b31ce6983e99e4282ccd3234910f2122214e5069879122628850ad9d53148d3641ce55c9d9221e427c4ece7186234d925409561cd92f5a17e41d656c46baa0511537544298e11f0511627398956c7545aaee08f4eceb34c9115b1962b69d97317a72839c2cd3b2e648b422ee3124dcb9987684d91770eb17e11a77ae628e332a9a3e36447d89455a9)
(br 212
(k 9 14 0xaa3744299d1af0dd0fa3f85898e2a6758e4ab65e84b8ad8da0af1fe1b4792cc6c44a88f08f56c56ce52244ec2765bb5629e30e7f9960fa4ec7fae67596a18a15b2f48910b0993145e9ba0a31773ec9b146b197a27c26c4f8bd14f30c950ad9773fc598eb09d93e699320e71a61fe34c85ba65ec65aee578d26c85e8c39b2215a11472a631cce8af0991532c51f010a3e98e5885897618e579ce0269322c5b10f206597139c618f262439c189623e96a0cb3ac0fa5898e13e4c83c96ab9838a624951a41a49936515056cd311539c510e711f2a613eb993b1871535cce71441a1674d31d64081167398e34c758d26285cc3bd1f31c314d32641861a64fa7609f4ed730bb39cdd0cf1ce0fa47c22ca30e76acc70e1ab65dc51cad8cf166739a614f39c6e95e1ca31c31d1f19e34d7305ac56c9f16e398758b59ba409a61a6374e54ecb102e65993e2dc810598af204c48349864a87586f34e28c2dc4f9a62a63ad730b342c9936491)
(k 9 15 0x55c738af31c144d30c70e734c31caf62410b47c454af1ce2162ccd3644d6831dd50d307d31ce70d355d8905b9a647c5dd57664b10c49772faab85dd0b47c2aec49ce60834eccb5e16ec397d31412a6bc46b121576259909569418a234b7264d911504f9571ce2bcdd2445a8bb859b5e17a11a6e86e92ad288a9ed38a755c309f13259c17a375d52dd873642d433c3ac690314c756c8a9320d215e4c9ba48855cdd055cdd34c1ce6298e4885bcc1987244eb062ab65a84c85bc7d0e76bc9e96a315157840d36bc729d619135eb79833745aca9983455b17a426460c2457d6c43cb4217a2ae15e3f8991f41a63086c4ad9a64496a1a12f4ce8224d32d4850264b556cd08dd1e42ea6285b8c496a16a73b5e312c88991675cc6c4b14541732ecc50b13944dc6844d12a23e39c5798a18ab9839c4d2e65a98e35e5ccc52cc758c389d98abb8322d9962162b9ab61620b1135a12541624484f9665a9a61c355c2fd3b1d55cc27c9d8af2ec31cb99ce6e92216f1a32b625577694306728b79a534c316d0ac6d786851f1a1675870dd2ae2c69dae66cbf21a10b1ab65ccb11ba61cd304d0bbb7ed084c9ba6381f462b5e61cb98659ba8a82e661c4d2c4e504f8b33144284c826b423749113b254d966595))))
(br 138
(k 9 19 0xb719e0c73ec619ce6255724432231c31ceb55c698cf15718e73b2a0e5182618cf2942d47585a8a31d6618d30caaae63aa61f614f6e47daea2a639cd31e132c6396a3c41026292226407939de119e528d8858cf178458cc392258b2a0d318e7d8eb05a97b2c6a79ce1ce5d5536a42ae39cb50cb61c39c5aac61463925a9a67081a46285792a17531c679222645ab5229415eb1987384186708cf1f6ab8628b5079294cb1b460afa23415e678cb05d8f209f26454cc332c2645f8b7364eb0cb0c32bd6b0c745c0c353ca39b218631d571572ecfb07f1222cc55c578348810fa16648aea638398c70c3244c10c30952ccd9045aae5d9ce6e863c31ebeaae5bcc19865ac13e30cb561c1e22bcce98b0b35fcc796a1632e665aae2d6bd811e1f411247b2a698c12d439a3c4b532c6cb0e1e231e5fcc11b231c63c22d572d45fdb10c167ccc8608f118ebd83655f61cc339c34c55c55d5f30c34c57cc365427c5b8cb15f30d873ac1865a8619822ae5785785ab0e5ece7199182518b585ab0e69861cd32cd171570c336416a6c97e0af9625d8ab9866e8c39a608b55c5798e15730ca53ed3d)
(br 186
(k 9 14 0x15753c11755c5c9863725f42ae678619ce5ca9e5690d14f3745e80cb30c6acbca9ee697a1160ca1e4649861ce55d172b4a50738c708b68c8b94f2b43fc739170c99cea78449865eab2032ceb6a41b4c71f431c1b46a4eb1f418eac982614bd05c8bcb2a182ac825d1f15e5b8898b30c130ce731c654ac9920eb1f9225950c1564264910c32e4d32b431c698ab85898e2f41f4ca95932ceb1ab08f1127c8caab62cc56424497166639ce8696a1820fa52b327254129e5786e59556c56d5b1f2ca8a547c608e894a47ca78a7972e48dcb2abe82287cb2a2959d0608f96e4ad8654c303c98652b3aab8578b50f955d592b43420678fad8912ca9591722940da529825e83ec7f9132bc55ca5042cb715e4c83c94a65818e3e84d976ca8a52b2304bd374e50295b964c33a1a4a56541d6528ad9ceac8734e76a42943c20e7724896a43fad4b421d629e678e72947d5f41623e8a9873a9e18e4c84c97ad48d496a0b539d59434f1)
(br 120
(k 8 15 0x55c1a68b8ab96f30cb5ab22b26a5411570cb53d7d052834d5730e5c852a9ebe85f4eb2d47d0caaae614b79870b199eb582e458d9533c6a4ef1d6e1830caf0cb2bc4d99e56d6308b16a599870b3304e70b19ce1461f44594f2826784c86930ca50b1aae53c29e678c329456d9514f6a57d2f40cf2ae56cbd12a2d42d4739126859514f1823246194a19ed4a1a0cf5045dcbe85eb2a5ecc315b326b58b19fe32a32a619413ac1667f97715f09f0d923cc33acb5865a16c382eea0972172618234b92cc5a8ac98273a7a0b318a34d171a92b26542ae6794a8686c8cb2ee9e839d0d19d564a98695950eb5ec56c858d92eec38609ce9e88b89da7a6555730c69454c295596756b66469428244b3a1fe162678eb4f42d46bcbb8dabe8434b302a96ac285e895162679770d90eb3261d65aa7a5f42d50d10d3248905e87d264154b168595034c614e71d686863a7a5884c9b2162678c5245b1)
(br 114
(k 9 15 0x5e45e4ca96a45c624638bc8bba7a5a81febba7a6cab218e13d294d950416b30cbd67c7587599614a30c3fcb93642245a875996d4a7ac382d6c997a35663cc39ba19347d7d53c29422ec49d14f41fe6e8bd65419168cc322e38ab58bb88bb129e88b96b375590a50b539217a6c8cb1fcc3a8217a0b742cdd2d6a7ade1860204d94f4a513d1b25ca820fb2169eb524ec684196af9d63426e85bb26a786190b22e2dc678ff13d6a55b068ceb0c317e31cfb4f5595ec30424445c5dcfb294644c98c8aeeac847860a2ec4b3a1171d6618f92ee19e858d38b52f6186529f69e8418419f634c654c33741f2f08c108b982c4afaab8ab8af1962761e4ab9860c329448982179294d913216f56417730d5955c45c1344c8890f26183c8812ec1226197e304a52b42de528a38cf8eb4ecad2f6d686c9472a633a1025299555c16e4c842c81294cb37455c3ad7b30e14a658c38ff2642ee61867a162ee69a2e2e631e33a55d7758cc182dcad14abd8d996214ac39f69eb3215a30e1fcab9ba0ad204374996742c461cbd6841124c8c117a1572c42c5a93742c53d15430e408579a103c99e0f930c699125685789b3741867c96aca8ca9323e8698cf1ba1d630c112568fe15e55cdd30e588b509e9626083fc85a7a1d656855cc337499245b1)
(k 9 20 0x528429668b8bb8a53ec1b4c305eda92645ac12260a2e3ec52899564295953741baea885159132754a56746749e827a3693e488352ce8dd2bc550204cb16e30d17294304b92341224c95932a04c8aa4689112a61a1a0b18d24c8684cf0cf2bc9516308311e30d6310a3264b9ce3ac7f8d22c63fc9529430ca79590739863ac7f8a5254c10b38bbac61f615e5aaae16a6094a2de0738ff225771d364c6fd8558c5acbc982acb3a19339c182738c353d8705aac615e326b19595041d622e60ab21f652aae0c304d8c333c7398218639c6795eac8678eb2e4bd234d68ca8ff08bb2a15e654fb55c27cbd85295b2de8b85e9f60ce1f6578d32645bd952d6ac830dab2c614a216d58e761c32d5b10b1a62166196b5bd4f3743264f8bb85ac5daee61cbd18727c24d933ec27c5b84f98617a2ee5ec9f30eaf9d633c30c504619d630e5043acc31964f8cf22e5284c85c91a1765e8b196a1956accc9632945dc64ca518614a2ed5b61cff02ee7d8c316ab18bbb0e56cbd0c330413e6097217b2cc30cb71634eca539d3d061daf326a78a79321712b64988d044ab607594626c8d15439c758d25e85787fac661c990b38b553c2d557255950c10993744281a4c325491435a5)))))))
(br 196
(br 174
(br 92
(k 9 15 0x15b15b2ccb51ca11a8a8678eb0eb0a933c850cf0ab8debaac891a6082682a5a9234d91571d6304e50678eb1d64cd913042a515122468bc9b2f288f8509ce55c304c73b41d65c4a92f4650c71ce18615b244cc8a931c122ad85b8d091a549a64b8658ab9862dc6485497a3429d9d61d655c698618739a655c55ceb2a4cf0d318e3326589d8cc996f283f99e8a8fa16e1823ac850a933c0d3684850853642151517722a7289a18207f2ae608b532c54cd09223045a9ce182ab93b34c13e9d9d613e454678eb1822e2549b246831c678eb2a41d633c5b93b194d92f455c9d82c6738cb1a6bb88aaae4b85e53b3ac1ce1ce699523ac1de8a8d355c4899e3eb9a2ae2b62a48f8509162bc55d1531c15e7396a19e758c91571572a6428af0be82eb522dc9116a73823ceb4ecd316329e34c2ccad9ce3ac7fb7e2f858ccf1ce508d48a11665787f89f0b32bd3b13b59cbc9b20ad9a139c6446cb5647c4dd572762e9824a8738eb05e86991a6c873982d287f8e74dc6485fc579ce15e34da90d32de5b8ef065ab62ccff0b735275b5606389f304e70c333c778eb55c32c30ce50e71d66c9a116f34c17e27ceb4542dc6985a9ce3bcc14ed3d)
(br 127
(k 7 10 0x11f1ce6385e94658ca5ac62a8af31c5e46396332ca90ce865a76deaa64dc95276bc97f1372dc32d67564c10304e716e32cc70a918e24460afa5a822c2c654b526745b97a2828f85ba767286746ada952c6a4adb0e0c359c9d97633da70bbb525197f0912dd371596942f44c8955e4d9)
(br 99
(k 9 15 0x26430495564ea88b8bf96339c910b122e0aa5482c4e724439d9b2a6d486c8548e70e73045506d0c117491284b385089e9a6255950678dd39d630739422c621cd31f41fc8a8b307d2266795e54834c24c4f95e4a8a910a2f4d90739420de2d614273b7e2d428428473b224a87396e59d593041865085099e19eb382bc52d63093304a139c16a3059d142364b724412a608a933a4a9ce548d90e72443259b2a6d48618bf8439ba56cb19ce1ca679420c128466c711224dcb72cef685a2c62fe22c226608fb2842f47596ed583ac8b9522a66099622a244608fb47c4cc324d30648eb5bcc30b79d6a9aae2a61222a6608489424388a8d90a9982365595e454c30caf11611660a6e03d87d33ca90a93744dd5b14b24460ac6738ca0bd6f47281ceb195315e1d539cd32a42ae698af2d455c285b13947d09b9a555c0da589ce06e8d273b5248afa09f5f45b8398738ba27ca10a90a921450b7a2ae152264488d914260d3d6542aede89f0dfaee5ad9d1774f4163182509cebf8674c117f6bcb756599)
(k 9 14 0x17e3bc738ac9957b42849db321ce364458758c8baa0e7304bb942ac8ac9914ec1d66e9151ca2a4508d96546514f17e1ce4f8ef1871765ac6595228cd31333942ec9d85d96b39c911941774ec653ac27c5dcbc9ce33cd96a41cad88eb16a1ce216ab873b5248afa0952dd0b2766989d9de16e0950fa69a76758ad8ce93b34c1829d9de0d79669d8c93aded09133a216ab87d33c15756c32c32d913050b08b142778ab99e0d92dceb06083e992758d90d332c15b66cd342c34c489de9d8ca0e496a16a3085e9ca19639c678bd19117ade9523e8c105b8b534c608ab99e48afa1e518b73456cd798767433660c60d3b3ac77a7ab7b3219e34c322eaab21de9d81a6778e71b2ad834d9135e678c3a2aca869afa2ae166658d91925e4eb02cd5b15b166549a6152394cf09103e9ce54a2a276196549d61af5dcc397918758cd96a55323c16b3ec9d95e3bc33c244254a903e86913e589ba5d8b539c12a61842c54c5650b2455733c44c54cbb09130c244b30abab2679ce60817a55d531865f8b70beaae679d617e09539c39c6a53b2f4af0fb27c1ce1ce4a9860952bc6099e1ce4f8b72442bc858599af2c668417630c9513e2cd7739c0a12ce5798627cfb0b73ad5936537))))
(br 186
(br 171
(k 8 14 0x63842daf5bc2e458cc7664a9937634d88a12b62b65b9ca16e19ee695213716f18b39ca116ee69821773aae69e20c1705671530a916a59c69ccbb9a638f1614bd1970c339c37ae6a6e18ecc96f2a66e8e684bb0a1ce6e8cf16f0dd734c29a616f614cb8c2ba20c58c7745851bade982768b98ca8b98ed22e39ca9645d50d995245d670b51ce2e4f90679722b65a90a6985a9d62ee2843ad673c442c33c33ceb2e48b98286867cd78739a16cccb98f53c62db10ad45c6c43946e8b996f304e4b9a64417a608b5434382d885ab922a475465de16447d6f57d)
(br 167
(k 8 15 0xf1153394778b708f186638639f62a62dceb0eb0bd304d583950b2e4638608c71ab1825a831cdd31a734a954c5ac5f47d3c4cb025c9b9822ce28c5f4e544ccf17d3c4394609de10d1e2679533ac4347897d34c1f42a4a981d6d799e788789825f4bd1da374cb63c2fa788788a333c2fc518c33047d85b98331c35a2fa1525691e8584798269a3e0a9172568c380c23eab65aa1a34256c56cb55f465c25c1f45cb92ad84b92215a5f5310c31a63e89b11e678cb058c7d56c998f61912faad95325c2b65e8ed61434cc99634c4a90fb1966e98e1da0bd1963b5a731c2b537137374734568bd1baa982d4bdab6be98219654c18e5098639a3e856cc35f412e35667986868342be95b1f4d33c4e7)
(k 9 16 0x1cd304304910bd3ac7341d686b2a5acf107fae60cbb7a375731734c4a93161cabc8b50b95642c65e9e21e2b3a8205e9173bc63464cd398e67b5608f30c0fa6146eab659cbc9967f8778eb18e0cf31d170cb0bb2b62946e9426a456d7d0cb59cff5cc30c9b97d07597a788c28734c15e4b19fe186362678ff2f21a632d8d59d8f0adaee1ba32cff30e058d7332c999fe0cb3fd5b69ccb87fb9e0cb2d42f47698214226c3e9e218756d7d3bc2666085c9a61632f4f163ce752c33c64ceb18d3bc64cc72fa0c33bc304b59791da6785f4a3326758d363c39a304ad97a0549fe33cb79d63050d2fa15b2a4dd076af218eadb5e61cff0eb27c678be9853bc5bd916ac172434e8af22eec88304bd1ba3b5851855658f32c0dd3fc3b4ef0ef3e5d50e518e34c454cb6341963fcdd1a96b42b58d09f19e8697d3ad730b117e1a6608729862ec3c4728c11a66786bd8d1fe658454bb15b34c78861982172769de0ff2b430d7d1da3746b4c10cf1866998e8f823c7c8c25a89f1222cc2d4b1172698be8b51225d8435ed39a3742d4adafa21ac695215a08f1964b8b32d45f46e82f9930ea76952638c697d21a788614ed15a30a375cd075559734bd35a5f4c139d53)))
(br 120
(k 9 16 0xb79671a5674195172678e7059db52e4cb0b114f2e4d30de99952c30c73ac632aabb3a468b586396a0b933c6383e8c297269a2e3ac39c1ce364cf30c634c2873ab6304d30d93ad4f4342d41ce5aaae0c2a96b18abace6196b1630695a958c4599e59c75a8219530c39d332d6ad858cad8c130c30458d8532c69458dbd0c36347799e2b62c6678c142c63c679d6a797ab880abb3a2bcef0ff1ce6c9860c32e445855c7598218251b3a2bc39cb333c2e45a86085bd9d2d4ff0c119d2d4eb099982739960bf95b2e43649533ac68599826991a1a12eeb98b18c161458cbb96f2d630a56ce7674674eb09885dcc7196bf9672b619e39d9d58c3fc738a799e57830cff3958d05a89997332c5ac99ac673839d4129e678cb9cec6845af65bcad8739852ee1de678caab6b185085ed6b39cc130c39c598284c333d17030d4b45c999fe17b22cbb8a519529ecb9d6de97a2d62e68b853c8b90a2644a833c952b6698bb95b2d453ca563434ceb0cb0a7af62d6b19ce45c5acd31d6dea1aac97d)
(br 138
(k 7 13 0xab9670c3132ad8d682b46c9ce3bc6794a0a9234b9634266e8b3aa9831c3ac738ef54d8d52c2943acd88fabeaf2052ccf4dc63b1a6742de22e18e99b32ad9674f5710304d34f41b2cc8ab95a1d63bd3d2e40af364488c11326e85e4e718d55cad37a1a5122ab9730cc9f66c8c117b2e673a7a638634d91826641ce6658d2b4665cd54d59)
(br 114
(k 8 12 0xc697b0cb6642e41f4b78c686195a5c8c753d790d29a956c634193635630bb19eb39fe182352c6afabca9608f04491e6196b2445288b972ab8734735951726d4744ad14ac68e8b3a0a56357d54c14ac68b95042d63659d0dd17a2d62d6b9a7a3a23644c8b59222f25acc1674c71732f2a58a59225bd9d0d91866e8b7a7a7f83644d061182569720992a63fcdd0ef16b23c30c999fe05bae65698ece831cb98ff4cc30d7f0ff22e173674c35bc2e57b4f5991b50a117a9e89e912295b513d2ce7f8daaf21fead9b227a6d44f4d92440ef66cd7aa63fc54cb789934231cd967465cad99d66431ca98fc89163c6d55733a19d52cad9af664ad63559)
(k 9 17 0x45d3d11733aab8b5863cff21a21ab193723422e6747d91ade8698c32662147d8991332cc2e4a50c34dd3d16b09f1fe18e50a2e2e630d950c71fe7d89937559193075ae632ec9aae2aeb38b1ab6057b5e59dbd53c434a79672b6ca867859d9352cc385c9a656c1fe0b53fc65aeea584346d56d635e41b41feb18d359c56da9142a982947d8ca98e2f25c8ff58cb78d785caf2a7953504744685a90bd1a91fe4a89b979434af1af6bc952bccf1d62c6434d3ac6bf8c7a6ebbb9a16ea0b9a52c58caf35e2c6c9b6a2de4dcb18b1a1ace81f69b95e142a082dd6313753c6bd7f7341f63fd370fb2fe1f6b395eda84dcaf6a5bd057942434da83ed376a4386b1979675ab0950cea6e7348d6642ce30c498b76bc5bca991a69ab2060c39db35dcaf16f34c34d935641f634d5959c34c4cab69eb1a17217229639a52cad94f2e4ce97a18508d16a214b953c33c2545a89956d95435792ae4f422639c7da6e2c614f734608738fb2bd370cf5bc3047d98e39a7f97a1720cf58c5bcaf1fe52b1a0c2a2e5c9330d31820852e4cf1333ad4f19556d0d5c419e4a8d317918d12ada98505bae6615cd2d63ec73a6e2e453d6f1fe614af06393773430cff304bd060ae65dc2f5632ce18233c4f8609632f5370c131c5ad6f6743ec284c31ce26430c8b96b29e264c70af2c69b88b94f5bcdd0af1fe5bc2d62f4af31c5c83ad6f34d3d07394a1224dc4c96f0451327f9ba1cd0c16745bd3d3fc30c7da6e2e48d66559694d9))))))
(br 172
(br 186
(br 120
(k 7 14 0xa333c54d6b0654cf2846a460ad6294c307f033d7b15b182639426197b1ccc70fe6183fb56186ad8508cb3048b16b2cc30a608cb1665a9ce0e72b6304529862f655c31ebb946678b345c45c12e22da31a3284c30cf2a6ca9fe32a53c54c65c9f19e132618c619e529d65e816b56ccb39c1ce196b59172d45e96616b2e45ac31cc32f4cf0cf10a6985e8b53ad0d)
(k 9 15 0x7595a30a4c45981c54347139c3eab63ac434d32d42ae5e4ad3940e756c9899d7545b889b2606397a3e89895a2a6ce8898ce95a28244c6197a679ca33a18d4c413e738434e72a6c98b756c56cce9f25a9a60a116e39c56c973261726798ea2856873aa616eaea2a30854cbb1d60cb1cd39cdd18d2148699d31c37415aa299d21a429a63521fe5081846195a0ea2b4990678c32b47d6740c2ceb1a72819e509ca734ceabacc88699d12e0ad39cb319e382264352618cf13e509ba15a15ab983b4ad33aad84c9ba69831dcd0c98d4aa618627ca131cb79ba8a8cc8e0899374d482b4c71ba0fa6783e8a530d9d39461431dcd0b715b24c4f856c2cd8539cc70d330c75a1a1ce5ac5ac56d9534c16e638c31b934c24c28a3fd332dc61ba256b3a0d34347d09717717739cd33b4b505cda726e54da90b9352d28142f69ba31475839da77359916f06eb2ab9869dab306bf8d39771772e6d4b2e0e731ced70407313e639421ba34cd08269d6628d496aceaba4882859918a0a998f08b66c61b5e3adb9734650b51fe0c71333fca17358509b98e0ef2845acc711644c4cc73b2611675aa622e2d4429fece97a16e15327c61b9a3422a61861b4c706d3fc3ab9a509ba0cc8a28c2b5831c6145c186228c74cc30c515a326e0f663863a2e26e382a2ad60ea7f96a28a36e42827d45754dc8638690619171a4730731841d4b57440eae88f969d7967416f27cd3186186778cf13739c11e54ce70c33fc679421331fe5bc639425e860c9bb3a5fc1d69ba9e5e5d50a991e7cb9a5682e4e70bb2d6172739861967f82b5452f667818673a6e0ef11ec2823d331ceceaa61baa281423a9de42c73972f58cc8618e717644d3704998a2e656b820c31ce66c4dd7f6bcce8b9b32e683141d4ad6bcd0af2ea827d7319618e34ce71b92e6628738ff1c154d8518528a54dd91371fe54d790ff0e70cb3fd536759309f14539c5e8ff0e731cb73b4c1))
(br 181
(br 105
(k 7 13 0x374b7855d6f1bacc93d37a0c73749e90d13d33ab79b20dd5bc9ea2a1965c8c32824a99e2dc2349936422a6c98a2a6664ad0a99b2434b515b0ad2a6ce8d93958d0bfade1155bd9131a19e5dcc71732fecc9535742ee3058f056b1e56ce706089139c6c8e6ae6678bc95b1776357f19d2f25fd6f0658619b2858cc9325f83b4694ad304489de17f2b4664c9b3a15a3e84c9ba57a8a0518af33d0b057b1a77809133c234b3634b9059b1a628c139cf1)
(k 9 15 0x738911731ce2e61972becc9ce63a2a2d418d3bcc318e19647cb98bd33c6345a88a8cf284cc8628bd2cc31a5eccf294e73c42442fc6389b95f33c31abb8bfb3231a695850a099e2fd9339cd90ef1ce8a831cef0a319d34a8599e4dcd197f634de886b32694b88d2b0a02948b33d8d15f2cc2cd990916959d39cf158c2d433cae85fd4539c910618c98c9b1a738cc9ba29e574cf4dc12a6795d1ba1ba33d9931c216679775bc18639c60cfb375453644f45687395d1baa281de39c56ae6a298d66466d6f4540634b3314634c339c0b32c685b1a67867996468234b321633c2d4ef4f439c2f673b7a08b08b2cce7634bd3c4af0284c70b99daa28bb99d574c31150c33c42b54504dd912f6618b9aee2e6a9aba678186ab95d1734cc3b5453bc8b9961732cc4f43229baba2b4cf42c2e43749ea2a4dca9854c9b9ba67456b3216a37a6959d0d29862ccbd3c45ccbf86fd7767445591574332332d2856b2615ac7ae6332332ad8ccb6abf856ae202eb3a56af2a29ce60823cd90529765089b1662ae568b78f11831662ae569934dcaf0af15a5757302dcaf20c63d730af33ccb021d5332c2d48a8cc9168a95a2b6448ad94a33a2b4c118d2c655d310bb5dcc30bd0a532c2eca12e6679de0b999e85a2e1372bc5e8ad0af26c5cccb16631c32e5ecb999e61a2628a17e16e9b8b19452ba26ec6844945132cc97b18d1cc5dcab94523caf1992e4c30d917716eab85bae62f4c73ece5))
(br 171
(k 9 17 0x2f60c2b4a6443c59d31a5ab4629e394cc93215f5ecb78b3aa65c4b9b2a17e2ce678a9b365cc9f0cf25c63b2e4dc8b0f127cca8b796e2fca527a2b5a32e259cc297723c28a608528ad1327297613763d4f30c31c364729990dd304b70439992fd534cc5bc186b797357c13b186c8ade65d9b17354c11e5baeeae81e2395370bb34cc319d66d6f2fe18218d30c5e9e2b8b1e2ba07896f304a12ba61aee19e30cb98c6b0a31a68d77191575530e51e25741a15756f304c2a767787885797734c32c6986099e4f8b785e98d3c4639868b8ae8d90c316e1ab5dc5dabe2eecd98e18e33a72831cc3365990664c6afe61a6e11f15e698f917766c17f5ddab31a65c322bbb7e1ca2bd9b30d453ec16e25c364af16a22e6086e825cb72942dcaf394cb0614d96642e4c10579ca3054509f3c4c31450972e66584f9825d8b989b98632e5cc1865ccb1b3a2c6c6a2e7885bcb9b2a728788b79caa784dcaf1caae8cc85bd972f6ae93d29e29e56982678614bf93e1822b4b999e19e64c7c95e1ab64433cd0ae65c45cd7730a2babf9761935c43059131a08d365852fe266bb8bf8cf5748f34d0b0b98dd2ee0d7b2235ecbae219126e639975cc21c639375fcbd9822ee54cb55742bc698c88cbae2608574c15ec34c60aee12615e638ae98d34d7f5144cc305731862f609130caf1821ba575735145dcb9aa68a85f842c999f62f65cc83126578578998af5ccbb063850a6e578b730c08d2845ed3b16e6189e9262e2664d0aba17f5742f4c32ecc117117f634c290d0c731ace8c293d33a0816f4dd21accac613b6146bd772fe22ec98b70c12d4d33643146794f18215e185634bf97231aa79a64cc1f4cb0658284cb635630cb304b50bd08d0c1171182c297a18e9e9424ecc33c4e7)
(br 201
(k 9 15 0xc722e2ee2ee65a661734f49daf616f0b731d9d0c126e19e639ba19658c32d770c75ec4ccccade9e822e60b3a5eb4a22667422c15a44c612f414caf08b674cf1a617a65b1a728374e50739161ba33caf31c0bbb3a639f60a1374e51dacc82449d91e122898e734c1ba645332f20deae65fd990ff2765cc284e70e7695912f213e17934ce710b24c10a4f8b9133644cb6d4ed04184595e39d790dd4cd9d305451171175cc33c66d6f63c16a758fb4eca982bc332bd899ae663953374e71531ab2ee0cf6ad451792eea99ce32d8d45433c58cff2665bc33c394b739cb78b734c254254d32e44dc53ccf1725787d865ac615ed58e53fd8d133664614ce85059d1f69bb7a1f62dece82d4e71f6b187f8fb2bc3ed7107d979182da83ecaf18e4a860b0a0fb4dc39cff2deceb4a5e8a98ca8ca8af4cc31cfb07d942d4a8a16f45c1ce5dcc73eca7b4a34a2667fb0a14a39c18e738a53ec3ec7f9322e6ca84fa2ecc9ba15e0b522e6988b8b52bc4cb1a172cca1a08f16a5b8fb19e45c70c70d8d0c719e32d973fd3d36418e32d3d19219d2349f13d33c664a51ce16a0d316a1b2739330d91a6a0b3a46b7a0af39c2bc5049f1ce6582bd4129e6782c66593233c85a7a08d2e453cc534d8d1170cb19931a8b9ce1cea7a1a0cb54c54c518bf2662a6ca9fe33c28d171630a09660cb22d330d958dbd0cb91622eb1b1a7385a9330ff13e33cc68a522ceb2f4f1)
(k 9 17 0x18f2b430cc70618ff2bc910ff0674ff21a61ac62941372bce72cc42c45c659fea082ece73ec85ac61bd172b190d0ceac69b9861763fd830c744d7716356cd905dc9516a86885ade698bd8bd9fe186778599ce276698ce8ff0c329e73a961b21426397b0c32625dcc2873b2a5a91758c2c67f8778d9142618b31630ff2ee7799642c6985786ad411a656cb31a30b55048bac673858ce72958d3c432c34ce70ef4f42b49e97218d52cc72de8a8738734ef6445697910d2bc654dd06e83fcdd30d953946ac1ba619820b79ba5dcaf3642b4778579f6728f16742e25e58f0f1674cf83b4ef4ec16abc8ad1da7396f34c39cbb8e51e23640af44d8f17939cd3635450c70ce98e578e50b7b2a039d371bf3fdab216ce88596365da93642bc15ece92231a7283aab1b4e0fb17615e738c3675370ff28ae08deae234e515793642e4a29a6bb8b18d30618e72bd450ef5bd150b7831d370a5b7e60cff04495ea2bb25e59d09b945675c110b1ce57d913055d0d31773bc1ca305630d91ba9b9fe11558cc68f139c1635dcef1af0df982d38598618639972cd730c358d771ab66ce70c70dd1bd1bab19b238630c5b9827f8bba16ae89e8dd0469b2de98d0d9514515151453944555d6540284dd1a64f877b9a60a8a28a6381425dc9f3043046e98eae9da0c33fc7782ccd91e2738c70c134d170137674c317e4682bc574c34dc58cc7374d91a618e5751506198e2c63f95d2f6728c18e70b334634cb9aee4ed453ed99)))))
(br 160
(br 186
(k 9 18 0x598eb07395a6153131c2ee3ac491f41da6387d2e44c43e8b93140988c22621ce598c996733c59cce96e3c98e1311d62ccc730cad1baa286e8a985dcc990aa28b905ca623083e863a6213e23e678af0a7b26738b399d2dd4514f16a33cb91e4ad2ba6982a65acb395a0569ce5e4cf3b42dc5791f37545098a3e1ba658a295e45c63d6b5bc10a5695d2e465c7397332e62dbd33c19edeb26316392ca843937514e89ba0871daa28b90cf19528a6e873a6e3e833c6e9ce56b22039d532cea29ba5987684b8b36e5850c89ba63462c3f9712f53107d15f1536e4dd0dd15d05b993725631f5bd0dd15ae8869d632be988b3a8ace8d583f85c9da1daa299d33c39cb35e4c70cf26e2e42dcc702f4ae99e8985b976b9831cbd33a49827c5d9ba2e25e95d32ceb2a42e4069734988ca5e8644a91722842946785d9d62de989792f47d0c315e1d64c4d30498fe514cf0c718628a678f947c294d38b1af6392a78678eb1f2bc8a7b822c6988afb22c684dccf0989f63acc72f4ad0a299e15a698264529867f85698e0b73fc5d8cf16b31c6995e0eb31c3ed372a65e87d8bb284514a98a29532a4639966e9ca02c654ce718ed59160b339c2c6356459ce65b262be294eb0ce8eb32d672f4f1)
(k 8 13 0x2c6c68614614bb97a4f5a505297957c75563634d9076ace375450e5b5218e30c659ca28a6987f94536457b56699b1514d2869b2a0b30d31ba5498ed482cc654a91a6d4ac632a72aeeae816630d5f1a61a532d67614f105eace0679daa282eeb19ca0cf394738eb54d8d032ccf29e14aa9b1a0c739c67972b196f2a65e9453657905e8c58cf2de16a7fb1ab1815a699daa2ae22e22e2de837a67ac69e817a39c52ac6b895367432e2947f93d33ab18b1ade54d8d3c5930ce9ce2de6982fe34c578de99e63b3abb8de858cc726ece9ba1ce0cf5746e95e177574c79a60d35758d0af0ef1cebbaf2a2833abcac62de5782bcbd1771876158d2e42c65986794a615bd015e4a88d375bd19eae8738cf1baa29b20bd85e8b958dbd08d63434a5ed636a4a299e29418a08d53c6295ec6873af61a96358717b14ad28778d328e39dbd614f107d1ba5e430c638cb0f934c6f4cf0a53bd8d3956b))
(br 152
(k 9 15 0x16a57a7a55cc685acab9992b464cb5a7a63a2a05cb4a2f4cc9865ac45c58d931ce19366571073b6258cde9995ad150e70ff6c42ee5ac8b9963525ace70d5abed8873ae28a96a0993c46986e55b2d422eadb2630eb594f2a6c689e8f133260afa031d991a6abb1a2d659c59d9303cb9a15a34d99182ab9da0e761c1a6b8a9e5dcb996f034c65b72a98a78a7861cf11a65a8a7982dc99956d9311f196b386750b0ad99d1f4ef17f19eb98c38c10c1116cc86795b34c182dca9e18234cf139c6e4b395eb5afaa2852c23ed4a9e18ae68324a7b9a1964c8a92d41ce6298219d0c9784b50b5162489b1396f887854b6747c5bd0a5b3ae69522f61ce62834c992a45a9e20ad9ab34cb119d2a43c4c951457ca58ddad63aab1b323eafa28e15e39c655a32fa39cc3ab6a2b221ce61c7da960b190b34c63b1a042cb5b1a699cec8a9e0cf186758e709f2ee30c8b96b14539cd31c928a2a460ae2ab87f945066cd32faa285bd0b2faa7a3e1fea5858c811f2738638514c33ac7d8699ceabb6230619d5ac7284f96b34c60a8e58c5ac8bab60ca9626385c834ce713e0ea6198e548c155c3462ae4c97130c39d6b515992b42d45f4c30b88b59622e220c899ce2ae619526385f5632ce57c1ded0ab60a78c313277b52a59573c4186d8861b522c4e50c7032992d88b8b3a29ebe9825e852ce50d32ae3ad6f0fb1a656c5dd6b2960a939d571ad1cea78ab9866385acc71671831ca8f95730c658bb0a7952738ab832c9930c589d609f15b42c9919e53c2164c986196b58b134d450514c32b46647f962324c137575)
(br 188
(br 181
(k 8 12 0x19133c6342b4e70cb5f51518f18f0e75f51534c2f433c64cbd21ab1833d8d34cd908fb5a0b963d8d2fa7281ced28dcaea5c982a78868cc9ca0569663226798e17a7285c982baa8e11314f654e51a63045f832d15634bb0729765a856ccb34c2e4c13bc17a5d4678c122a77877ae6638699b219133c528f918d364172ba9632d4634cc9632ea8a85d4b9304e754c305731a6364cf086ae6638af19613b5f430c395b756cc9afab9856d733b42bc5a8619532b460b3a778608ce8adae66985cca1196364cf15e8584ecbb95a3b4fb05698207d34c869f217d34c6086995a8a86dd735dc2b46957d0ce9821df182b998e36599086b72675750ba99e3bca797f34d5b39d45)
(br 201
(k 9 18 0xef09f34c5dcc745c3ac182182cdaea364cb0cb0d95dd633fc16a6c8c6afa7383ecad05998d31c6c8c13fc858126759fe33c32d0b045a1669a1a0933fc1823250b34c678c73b54528e21a0d9434cf0a3bc666d6f1832fab18c69cea783a27385c95219675a1a0cb43431c2b50d1ce2f5d13046985e90d26e5bd9d11310d32a8699b5d4e70ff32c67a1a4eceb0758ff19e8698219b32c39cba98331cca9da2ea2164c8ba8738d9a16cda1a1ce1ce655753b4d306d36e18e166738cf0e732dab0c161c69afaa282d50d0638cd98286856b3a1ce3057d09934d456943042a50d0c113b34c31c678e719b0e75d4d34342a44c8b993b196608d35f5450dbafa5d59d66431c33a9d8cf17d42cd30a517d674cb1a52f4e50698628c71a6be9ce2fa8b83157d0be93e75a768a89b84cc32c63932a28cc9720c7264738999a12e5a5434434bd36469c1a6a28a297d4545d4514d317d455b31b27388a8d945c3650b0cb1d6089a8a63aea3643fce514f0b7514d366d8d56c5f44c88b22a6598d047ade22a659a6304264d93165d49f10d04cade2fa62a76364bf1992ea394608d933c1963658d06794aba97a17a30431c2d4cb07d1da276569a6a2831c2c6518d332c60afa2b5150cf04c9965e9ca22a34c32c32d751a65a8294cb3958d3bc47c0a5394970bf304cb1b207d34c9f0d31822f46458d33d0b05a8264795d41b43e83ea8a5499614a33c32c162659daa298207d1da304cb056b3aba98e394434c68c710d32cd93fc1e46986bcd32a414f634d345430e6585998e34c5f5632d42945c9820b90ed6341f45c95a304d30f91822cc5f8bd18a5a9150c68b32b4768bd1a731a1825e99663aea0b5434d939d53)
(br 186
(k 9 16 0x31e3a217a59cc13fcc594a18d34215f32d990ff63c73830ca90a93fc60a1ad998b15f0cf21ac78af97a18276ba25c8698ff0bd60c574e70ce9fe16a86abed48af8cb10b47c1526393731673842dab0c718258ce769c31c8f93710b23ed3b0636615230475a1a3069b98b63d4f08699610d33a659521660eb57c2cce72a411e549130b539d5b31c2e456ced34c0cf6b46995a3a2ce9ca3423fc5caba1fe15b1d41f256b5a5c95d21a60a8e18d0cf39433ca316a15a2f4eb2941de778cf1a68f87c8c10c72d4e72b44543e8e716aae80f956cc69ce69a1a1822d4ed06798531cbd173146045ba2b9b4e759720c71cead82b45eab67285690d2d47c83e90d17a7583ac634e72b44cd9d45595018a5c98e16aca8859caad82a5d532a1d96548b0bd29461d4f05a97ae885c9d10796543a286952b39d6172434c10bd14a37212652982c291532c25c598d317333a172ae83e97a758f90ed0fa0eb0c756d8d2f4e695d03e9d63e59d2a439a5e95d0f9674e50990fa8ab52a986ad530b75cc1a61827f86199e42d6703ac304c31a60d3744e719ece95a05a982658479ce19615a679d6868609daa9b5e063c8f39cd3173304f905f8ef0a334e3fca116e0ef31c42cd319e8f82fe598c331c182ce8b734ce72b4336738638ca8b72d47399630639ca997616a16a116738c316ecd8648e708f6cd530f90a916a7385a96ed39a616e2148f85a99660a1a0c72a416a1ce549a63065da1a1861ce5d8a91a6568658ad304ed56d45)
(k 8 13 0x1954344354b17d36215f664a5b3a7285a8d906cab635239d0d3645aaee16a2e4c152c10d3655b53da50618659fe18673aee53d8d14b065a8ed48739630a934c2e4e506286297139cb93655b0a938460c56ce733a598199234c556cbb982ae857cae8be9962fa58c608cb1862b6698578c131ce717d63d4f0508d919617d57d8f30c384638ea8fa2b418eafb9a15ace87097d0d366d5d39d4b454057aee4ec619f60d5986bb8569667face35eb78ce8d919b15e0936ccd334e73823e4ab5e1cece9821860c347c6c9f616647c4026c8c1674ff02bcb31a6d99cebbaba0d359cf90c30608e530cff27621a186435333648986c8db982738d356d45))))
(br 171
(br 133
(k 8 11 0x1950ca952b780faca952be85f45f4cf2a55d05699e5c85e8349631a6679728684356316f34c57b1a57419e634b9664d90ae99e0d9a9e5acbb825573574cf0cf64cd351425c58c2c68b90628ccf0950852e433d8d2e41bcaf234be86555b0a7b225accf33a3e9a629e1ce2bcb519e658ca86786d30abe836b1a0cf5d4bd30cf110d06794f036b5e61afa3b545099b7a08345ccf435a528a3b4be9720ad172be82e45b9a6868658d33b45eaea19132ea2937574c1)
(k 9 16 0xc72a4332469b25743244b81f4634b92345883e98617ebb99e788868f10619723c9821722ba67ad617e0d351c9f0c71a6af849857d0d28a5bb4616205297e65c8751c23c634b108697ebb96e9986984f926a78af8afb7e16ebb85bb36ae8478cf0dfaee4f98d1b24794518d4dc788b39372f46cd7d1376658f05baee5f8cc96f18523c7885ba6e19926ed997330abeabe619d61921a6c78789155ac33cc10b945c3b427d4711516a3c5177443b4514cf0f145c5cd5d5dc0c134d1766c3ac31c5d4c7a6e8a99915d0bd0ed2e57530433c33275b1e0ad63cc151419258d7d31a1825e9e21da3325bc6385e9e250aee619de0b15d43acbb96a2ee4dcbea2a34618e34cb75146c831d7517d2d423c37a5798e8a89b9b21b2cc8364c89122948a8eb514c33ec05747d33c5697616e2e61f4b197662a6e19ea28bb993045ae658cbb1913561526f4af2ea8a98e14a18e4d8aea8a2ba5c9b215d31c25c3151514a2e4b50c72a4cb02f5331f4b580fa2259558c5c96a78831c27cae97d2e4cb0ed15aa298237a12a12a3c98a294569162ba0fade99d2a45aa6e08f4dcc13321da65c5681b43e8ad2bd155142b4b90235992e4a29b22ea0f2678d90a916a2b51512e0508d2de9820a9182ba8d958c3641942faba95a6089705ab1ab1972638358528da2e41f59d033ca1694295751825e8528b1afa14246b1a7898616a3c461464cbe9e2364a292e1b22eabe83e84398e548b90b90fa78ab629e29e2e4a28a285f57553c8f2a4434a288697221a5f47d3c4514d2854afaae886945172574d933c2b4ae8ae8ed514c134ce7))
(br 181
(k 8 13 0x5cc574574af33cbe9ce173574c7454574d91151a6ad8634ef2be1c931aca8b937a739e216f6f4ae9821c30c35bcb18d31cede8d495b19ed4ac6de8d33c43c4ad9820e72f42f4d9615a508f8e75f5150ad89b99133c5a8c898ede8de95b34c645156340d332d0b0c319e42d8f15b0ad15e8a831d0d0c32f4f110d3162b6be9a637a609cebaa9e1a62c4454fb1930de9752d45f55d2cce71850cfaeaada16a385cd5d069afa6f4e736a63456865834d0b5cc6c8e72ba678768ef2165f4738b9aba608858cf64d45)
(br 191
(k 8 13 0x1330e74559930e1ce2bc39d150b93642e4b79a61de26e73982ae96708a933664664c11335744ccf156c1ce788d59b35d41827683c8c11e25a8d356c57c7d9b21ce2ea454c70b9304172739b21922fa2d4e734c85864aeeaea8e0c10c799678830452986664d93fc68c166788788c745468d7530c56ced39c7781a93655f694cc863aea7d8638bb9865ccb317556c31c9ba2a26e2ee5c9b27388a9de1922ccd305d8c356cff0c30e72e42e4ff3055d52c17a29478b4a0f139c69aea1a63c40c331ca90d33c4e70d295d34cd956c4dc6c8789d50c50e71f5b914b63d7d15a8a82e4d30ae972778ae818e769725f5bd39c32ca53054f14f0619fe39cc11bf33626e3ca599ce1ce0ff1b4953055d1ab030c5b8d5b7eccb9aae8e75dd45)
(k 9 14 0x658f105ca2e67867865b1a7f8768ff0699da8586acc895ac689999130e336ca84cceb6a50d51431c22cf10ef1ce1967896a1ce1ce998ed6643324f5170e74ccd90b989e9b239d1711534a5a8ed3042d4d356c2d40b132c739fe3b4364fb0ef09334c63a2e0f16346c99ea5ac6065bb262c7656707396a0e7304ed614b918d33a734a50c7b821d16e469ce761416a868ed76456cb39d91da5743eb3ade8be85a863b565e8c5aba17a0fb2f4a917713e2f4b56742d456c7d21a18b6acad97a73b520cb33c3acb718f45c28c758cb22615e32cd327c32c1a61e267bc6075b1abe996c791f30c16aad8cf0a30a334c618c6867afa659e21a632cc142c634434548b934cd499130ad397b0beb6622658da765c61434d1562cc70cb17b07b31cc30a9172699e22ba0c518e32ced2e4be8be94a609cea7832299abe1a67d8c1031d9556c6996a16a216609da075b06588e7060b16316568ed34c2f4304be9522d478a16a78d48c58a5b3abb8bea16182316638d339d5d51c1d6be81a6738eb5f45f433da959c7d0d5aee0f11a6d799133c2e4eb0d899159cc11ce868c783c8d3952304e718f59cad51575))))))))))
(br 171
(br 96
(br 117
(br 153
(k 9 17 0x2965f4b79af0d79675d58f08f0d343466d6d0cfaeab3833ec59675d57d0de8f5644d7865d8b5f4b6abaa98b98cdb1e5b82ea574b68f567c8f0b6b2e6bcbeb1e2ea15a2babe91e5b54f08715d274ba97e738664df8e766db934233e54d890b537a11e648e75f42ce61827d9939d8f18b18aa3ada17d6bca3ae60d7afa4785ccbe96e5faee3926645aabe0c918a639670b762c11e64afa2fa2fac58b70e7314b3972ae86e97d1961b95b4ce8af9774346757d2a457cc789d2fa16e869722da435890704ad16e4799233e2a62dd8f59c24cbe99d069b3a2dc8698a2b4f95d5811b931216e31e32c2e49d43462b322da6045c8af996618cc8b917d33229e5c98a73857d0d2de31ecc9b21772be59c8f3257119d1862de31461462abe6387397218a18a739e20f11af31c6449d16d3159d54c0452fd9b02757514f31da70bf35ecc98f1e2738cf97731e33e63d6f30c6bc5bcbb8ceb02c8878b0a5d42dd6d57c66c3363e57561457421cc7b3ac883b5752ee575af54c8f05f8deb1ec095d59d59)
(br 167
(k 6 12 0x9b98b13766c74c9897d18ab896d66cc59a62c215b66d6d64ce70c51962c25b59305d4ed2da11ec990d24c5d4c994667828a604b096d2faf199e28a4345c8b697d39c930932dcd363c2da5759b2fa31e9884f8cf59cc3)
(br 118
(k 8 14 0x1991ca132a28cb8b6ade2be989671731475d466ca38d1b1eb68a3932dc8dc863da3372ba97213eae88f15d314c78f52a4264ceb7e2da5d47916d0c5574435752e465cb7992ccb022626741bf24ccf43431e4984993e19e15f234b393e19e5f996262314e72e46041a67391e19e39cc504799eb39522ee30c98992b88b98b390f0c917232c8f30c2ea318bb18f6041263d4d326e4799e1af1852da435ab5d4c08c599d2deaeaa62621ea478989962e65f823ccf15d2ead78c7a625c9cec482fc274ad39c31c788f226e5d8638f160454c54cb7b462ea2deafaba32215a28ccf0cf614498a9b2ed791e33631c31ce71851752bace999045ae6c0aa6628b78d2abe32e39c30caf8e7694f14c423c6793b18154c66d5d59d59)
(k 9 18 0x13b09bb1ed98c498154c31eb39710a715a3749eb022a657ccdada3584a85aada16d3e4604b69920c95b5892b45b46659d234624625814f48f064abe63c5bc5bcafb02a9a620a761427cad1de1de57c7316f2be3bc67a6e3c4071294568cdb02b688d13a2da0b915ad7aee9e820ccb12a15b5d41a56f2b45dcb7a7a192b68b796d16f6049d8b72359d23c16d3c58f2de28a372b7b3608b5b55316d2eaafa622b22b2a28a290d5c42eece85c98943575065b3a2ea569ce2ea33a1776757510d6f58117ab782a637ac791ec88c88dc8c943cb9b02a99770ba9bd6e59b2be5656f02b48f5d4789ceb68b09751755c45d486b12ad82da5c4ba99e8685655318632473a621815b4c565c2eec496d0c59b2324324e4aee26e62c6fda5625811313022ee3c48f56430ad2abe9e96ad1833d812b21265b8564bf39c66c2be54c6797615f2ec9d18e2be2e65f9cece8d082fdbf0c533caf85498eceb02358a98d0abe2ee57c16ec0a8eec8af97619219ec4b2e15f3aac0867b127382756119219ec49975f58b0750d1926738b71770e0b66be98635e2facf8acadecd8ad9612da33e19134dd35bc6cd7d4ec16f644d30b8b32d198b57c2eec48cfb2e322584cbafa3223366bd895bd5323c16e2fc604b78c327d3b59d5d))))
(br 133
(br 115
(k 8 14 0x6e8d120c27ac497209eafa8b95d5840f12c26986895e448638cf15e1a6bfab21a22bcd90d7a6653c769723583d420caf1816e4a913d1815b4b919d0b8a662d56d0d0922ae9b216d1dacc8769e21722669eb0226e2e5710cf266aeb1232e13e60457a6611624c5c9451e28b89996a13e2dced29e28a19e9b9535755928431c2d4b93325d42bd5d19d2ba5486044e84eb325c8d917d5d43655d5c42e45cd5d5842da2b4af18133c22d750cf15eae85cc6993e2bd7f0d353d59314067ad65748b54c18a18a76b3e63d6b1a245d9316b2dc5792634a65c43d8b2fa37a24cbe8cb116c797f0ac9dad78172beae22fab096d53d6302daddb1e65865b5e13d2e4cc88b2bc53cc896e18f32d7d4cc15d3d4891891851894f5812ea2fa1eac8aba514a90ae912488d90c29932fe4f84393a2dc56ab20be9529989513d3440a92b57d53cb934c8f)
(br 105
(k 8 15 0x46829c68ab29e90d2fa2f4a282f5892b2b690e11e0b391e5684f94e6384f8a73c429d4519d05b91e54c2b5450c514e16e4789331c11ed08c527d5904c91e2245d4ad09909d62ca994ec492215218a1e24794517f18a1acc756411e5bcd115932c23cc509929c372538d1069314a960417a2149f23c264c73441e2c594e0c735eb39963025b50d624873b412e428a711a5b49e89d2e46c8ae8b394735e6485759b0c95cdc904795a5757d0cf2e431cbe9451b23c4628bfaba2e5710b88c0aba6cb4218a18a13e998b997d575810479925c467ad6cc80da478f132408f15a36992265810c92e22e2ae899665910368bd13a78876867d9b5b42745ca7ac08c0afa2a62cebe8cf96b31c67859cc5b4213e2dd912fa09f1b4be99e47abac49ea036b025144e97d3d4f9)
(k 9 15 0x4589b32427a5c82950d1bac4827d3d564d1030cc9132c0859cc305398628d1f5640c55fc9f26c6250d2ce60415ac4b22ba8b9ada132ae83c83a9262157118626c4c8a31a41a49f09f13228d1f0d790a31493564d13b40de126126c487b29c126c494214211f5cd8926c99175057a7ac08c48b55b4b097205fc6b30c4d8d21af23c930528c31acaf15316f4cc5fc93285593945b45197109f57423c30c9b394d90af1521867c84b88316d2baa98c762431cb38ae8832842ba5091eac8a28c90c92945ad990c90c92958906891230c64ada10a0af58c214b999326d0d0b8a1a4693d2e45ac16a27c8d674b6ab2788508c493621a5b4f936406d5c4c91b222ecc85f4f162420d5d3d4cf0d10a993610e12e4d91e08f604aca6e728b99ea5d84e8b9ada2fa57433d5305eb125642f4beb5e1862f452ac24784b9720a15ccc7394624234624b59ca6186194e067ab22e56b2d46749e96d05d624675591752f4d1062afa386b6a9e1a2999e21ea31c4f8c337430c10e99863aa60ea51853cb924c6184c8b89925e8b381728fb26314a307924ca98b393330c9f25c5bc21c30d6f27d733b4cb)))
(br 135
(k 9 17 0x2ea4faa617645ca334405a90eb589b14a13614e57a2e17a689e214645c28cd13d4728b98c0975136a985acf10912b246817a4d9e2bb84893e2b226d5328ced33c262b696123c89047b124c898865d6b23d591722a6172bba3e37a47c5d4ed1751e2ce96d0ad2bc17f564b691e5e9a2284648332728a285e9caac8ca16d332548508b68a12258905ad6732e508d107929d593c47c84f4a10c094223e2b57516b59ced2e4cf09b9ca6c8dd30c1daa985086c93a1e298827a98906142359722fe57cbb8cb8cb97232ede8a99a332e2759117d53c624c096174c430ed0569122d56307165c1daac88a2747f23cc3010e5696323c4e986163142618b685aa7a989723149339c2760b91eab7a2e4183449f5cc0a32d420c519a27899e16b3c49305291e27a27a5a8d12e4e70729262d609e9265c96a738529a216a2e45acd133d631590e70e75846645dd61163564e51633648f0e515a262284e72e42b21fc499ce4e85a8b193d19d5648d14507139464833c8d58c368b55b42d636afa09962431eb5963564bd17d33a4e9e2619960e75d4ac85b51f1bf362deb022c62d6648c8864b023022ee27c870bd1751a4c35bced0c33e46c8359ce2e25b4be9ea47862426cc9044b12ba8c0ae2768d94342de68ca7aea0d6738acad64e811a2d442ada2b431673a7a435812ea5c8618619923327a8dd09911f5c4b6975175302649da1922ea23ced172375b90a90a9664e703b57747cb38dd33aac8ce8d0b02564f9514d3)
(br 119
(br 105
(k 8 12 0x2ba5ac3245e86493e47a7608f0ed15a6493127d5305f4988d22624f8b28b8a98a98c92b25e99e04e93e2149909d39c57423c8f93eae93a13a45c6053b265895dcc299322e116738b199e13e9dab233a13a479f24885749f1ce1535aca795d33d810cf5f4b899213e39c5accf04795b2ee4f8e715333d5d6247c9ea2d653c9e97d15a5745744780c69991e1ac8d176738992e4132ea89d2fa13a7c85d86916a1b4768ba95a3b88a0c0a66d786958c5f4569852742b23e41ac999724e8ac8892b4e715d27658cac97a4784ea6208f336336575817546055347cc3)
(k 9 15 0x9f17aac8ac94223e4485c43c5892a6449ea1813d4f9079294cf15e18933cc70bd22e16109d26eac8b939c4c98a0998f67393b03993b2fa62aa64f8e50aeb322bac48c48f916316b4dd592442ba3b5752e422c5c94a678b5852ac614aa99925d82a69d9a216b0bd0c728559172325770c92c40a12242f5370f13d4a308d29e225636243127a8be94e344604ac850aea76aa66793606b0b5274b914219b23c3585e96d15a2661ac4193a50ab208b2fa1852da769425c8458a98f11894dca10ba96d6257d08b2e48908b0ad16b5d5972de9b8b78f11974dc712841ce458b993716a50ac6ac85b4a108f2b48f9f26789e84c4b6b1e26eb791eac98122c15a45972332be8b7856baa0690e2479635f5890894ece508b27611a2b4578ce9bd28a5b44dd5d4ec294568ed22c8f13d2da7c8bb88b1f28f9a2324c314513a3b4ae96d1ea0b5274768baa6247c2345d4ed2ba30a4e9421da274468ccaba629721530a99da4f83b5772a62a62e65c97727d99604b08cc9864c84e9af0992fa6bcf506918f5b45294211a3b41853b57518f5b4ae9425c84c8604992da1127a91ece84f8cf47c5d42e56d13298b1214518154c6194208333c8f1812ea989921775bc5bc9f0ed2baa982847893654c14aa991e2c65c99e13e9d84588319754c2d56305c98a0451ec52942999ce08908614622c4199e5091f0cf0431167383fb36142a591e2965cc35e10ca139c9d1974ecc3564cb))
(br 115
(br 105
(k 8 14 0x8e26633d4f0931764cc5f049b161a262c56abe0b95d4b58beac2a78568574b529e5c99e3585844896e2f44f8b50ed11a2d45e89993e4382762dc955749996b16a9e87cada4685a9814f4baa665ac24c9998553c0ea4aaba4e9721721724999616d1a135eae84f99ec48f909d19f574b58ed09f33d990b95c4f516d3025145d4a2ab23d44cc26635e9eb025a94f0a79335f5752e4ad23c5c42da7c8ac869274266c09524382d5591592741b24f91e4884a88d08d2d41ac4995d274b9314312c097116d5142e5750f156531)
(k 9 15 0x2bd312be17222431c11a50972cb863a6e678c49312fa142498ae8ad2da4c4cf17d4cd4f0ad16a4c45c831cad0c70e6224dd2bc31d3137e356509332bc5f47c8fe15e5888b2fa6e8a28ac98e5683386395e50b5e23824caf0e995e2e55f4dc142d9810e63b560e6df8a2a625786385b97d374688b91fd7f02854b065092458c498f15a57d7b4dc2ba9b9726786f4a12ba5b4be813a5098e5ca9e358578ac94a12a12a5748d0c7274b90af14a45813a4a95d6bd7d0b90e09721c16254f058ce5624895f4ac93b2b45b422c565ab17d4cc1d4b50e0afaa795a274f906648b2244dcbd08b3b44699e14f31c9e8d618e498a7a66ac84f4c72e42b2574b691a4f44e9b215a2fa4f46d3e4a123c54cbf933067aa64180ba619420a115e618c5aa6358549593153715f2fe0c31acc58c54dc7306293e4e85fc9f061b2e574832e419e65ca106c9591725098b0a1172a9aba15f5cca29533162e4ed09d17299876a622f8ae8d38931da0e6b5a6e2b6a2824d5d15b5ac7693a2b2998624aca66a984f8b1a2e126769332e4bf2ec1751af1eabeb12332b696122421c126448c32d424c4e94a1164fab214a3442f45749d22ca909d27a234b90a795205d5b47687682eada4f4aeb325c87885b4cf30c5b44689d1da4f4b9099ada52b1218619e1866797a7889d28a14f24cc717430d7b08d27a274b91ab09345c6046659d2ea998999860bd3c4618b93b43c54f0b508733d5d6bd5928423c7882a4f1624638c28f134a6642f57505292663ab209f12e284469da28e568789993029e8a79062daba972988528b693311a18e5689d1da57431cb096a18e52ab21615742a6509da0931d4b51531264685a95d274b9314cb))
(k 7 15 0x302dfa1a2345e93b2fa0c9434468274a718a26c3144e8d221a4293b27c5e90e2ee0f159d591994c4574910772a4bf0ca3441dcc50f113a2ee8695929c48b021e26046bc34a1a0a76053105393a48b1226215232431c86916c095908b5146053b26ced04eaba624664435892b2ba8ac8bfb32a29ba30c5c8d9))))))
(br 101
(br 117
(br 196
(k 8 13 0x5bd5d1955d49d1e2878d18bea6631e61a9e06730c3c53b3bc3c41527895d2749f07895d2c2d795333c173326ca8c9b62a98a98cf6cc54d9b05faa630269a76b38b985a9e22eacd8738f13325bc4eb1e2de59cc0aa6988274548b91972645a9e21da1da5c8991952a57509d36413ea9a6686813b2a65a9166485a9721533241f4b515d2e49d0459750a35744e99254813ad196a13a2d4c329e186999e21a627434c2649d27cd907385c96130db317d2daa9867861aeead8c086195336463ca9674e5067b2659c5b4c2817286b5ec08f12d46bc4eaba1812e4e53b48f)
(br 172
(k 8 13 0x366c793e61861b3614e3025f8654c31da4faa632632aa999e2ba54c27454cc94cc5384e9610e55d4c30c6ae25b4b50c28d24c84e88b14e33ccdb4639c365532d4365a32ba4e827c9d32431e498cf2de5a9862a6186788a99ca99b3a0ce8f25a8990f116a648c293a39a116ce96d5d4ed23c5bcaf8b99ce1ce7884e9860ed2b44c8c366413a1ce5e9e2186b7aea2da1e2c69851955cd534c45d42ea3c95a2e42eab78bf2be4e85d4cf0569722be33cc08f2768d92d45147885b9b20792d4a9aeaca82be5a9da2748b0ca8f21751e4c096a13a788d929c3b45dca9a8a3565d4f11ab3643b5992650d0ceb1a1bd16f0c96f59d2d5810c7873abe33cbb84596130c33d532d57519d1536055d1532c22a6584790cd96ebaa2a05a8b768c8f0b74cc1164798657439d4f27408f204b7364c5)
(k 9 14 0x655b90a78c798664aea1da2da61b32336664332768c35b58d0ba8c372476b0a2620b734c990c316d5742a53318f53c434ed5d45145a8a78ed0e74cd750c31da728868645751a45d5b310d18f59d452a5b919d0ceade5f4575536f454c262a3b4666cb9adee48af97734e2cea9a6616d5bccd9476e5751531772dc1da4fa8e13e999a664823cd319d27c5b4e515331eb3834ca7434d915d28a2ee1521861f4c95759d03bcc535eae99d2644f4a29856542be548ce9e233a6ca660e52642642e5751c24e84c9e213a3c4b10b99ca3c8c93b5996042a41ce2dd9b1a334cd9874d6f2fa6185aa66ba8df8a395266c1da5c85ca667382ea7882a5752e58f30db909f2de2fc2fa8a8b3a8a3c408f21e5b986bab1e16f30cbaabe2becd85b48f1915d4ceaee648bb8478cf1a6274b513e16e314b386985b93a8694e08f1524e9866c839a5d4ed346a28549861b16bc2759d5743b46299d2662ea619e233a13a538ce9866cb32b88ce85891e17723d5d0ce98611eae8c526405dc9d664c0aba5f5af2ce5c81f45f48f302d786995314530c788cc9815759d18f59cc90b719e32633c34cb75dc2649f18f2ce2be59c9f30c5cd5336561)))
(br 119
(k 9 15 0x2ea5854508fac22ea989ca16130c999e21da1627895d17513a728ce91f584890528c3177584e51e24c82b5450bbac21815d4629ce5dd71132584b50ed15a585450315af23eb08ad2ea8a97205ad6d2faba89d2e412e66581264f17242247884c8664855c447d612a633618ab0842aa61da4c88f95ac0830d8f13351cb58d18adad6cd88a98554d752e5b90699815dc2ea5882ecd3186bb9532d42bc13ebb84ea6254cd30c32ee5aa8a09f56c5dc971864c454c58c4996a679e264847d612fe04ca7669ab60e70d30c35d4895dc5d55b14a33c604b7a625a81dacc9122da35e16339d9919930cb956c23c1f49d0c36045acc08c32e4a50b94c4664cf39458c16b22ec0972728b796118f2e4b19a20c7917604a99ca4ca2a262186ad98d030d8d2f4ce89d5c46748fac25f45f44545ad7d67439d9323e2d630d3111f0895f46499e33a9d8b18cf2856d3c58917f2e62c22a657493177262294e70629cec08c319e5a8645171ce30c274a519ea2831ca113a15ec98b08ae932708b18c713a5ea2a15328414213339ca9b3ac994a1ce2de6bca107f30d7719d28a28a5099e2c61cebb8c30e72c254d1516333c8f08b8c32ea5c8618cf5bca9a627284f93b0c50d12665e824c7d09320458c8d2d4e70b5a6261816ace8b194616d2d5750a1192c48fa12e5c8284712c66199e31a13e98830d316749d3c559)
(br 135
(k 9 16 0x312869612ea175435590b098a5c96a66433254a8a2b23125493a2ba2f4628b92ec224d30dd0af0b95851517d2ba548664bbb462eeb98bb9933362fa5dc27cbb93a2b4c30cf5cc30d6b2bc5dc989a60dd604332c0b225c4a95142ee0c32babbac24e9b2708b086188b977624859930a50d18b1986ce8d194abbac247806194aceac2575990b98932ceb7931332618fe2ea348cc85ad995bd9d5641f41f5612622ea332b094ac493a1320c0932478b189d16b294a9624b0afa2762627384ba160989ce498bba161edb318f07f4c46241fd996ccb09865c8b08ad0619ba2949916b0cf3022de6f47d11e618c89735dc4986e9a62d65842946796f655935645b434242d81664a91311735dc8585ad0b24c15aac93130cb9514e50c099266414523d81172624a906eaba4e86256f0996642dc4f96f19eb89b27a8738274a930c68c9f10b1ce1ce688b6ad63a6172d58b589742c25d6f30d7702f4d119d11e729860c3394930629864f86198916a163624a939d1502b25a85a97273926172312548ba93a13a13aac97a6189f4c4204364648c61265c8654b5ae60812bca329c2d625c65c9b58c5ac830b50b56245c89724c5ac5e8b11632a4a318912628ca71f42a4729750832bc21a1f4af28c0fa5e8b916a07526ca912e14657ac6688624b099d6bc312675992842b235e548fa578c78548e2988285591122e57519d19d6bc5fac62e22e4b098a16342cc496b59cc333cf1)
(br 133
(k 9 14 0x14516713ac49a6167514c495d0d118ab89b218e30256407925cb904e9ba2b55931d450ad98e5a9da09763c10e47afe15211ec485492ea784f98e7387696116d62463c4f8b513229c2d426cc90c962447cb908727ced1861da2f4b397d53c970b18c69a6b88614b9312366c8aea0bd53c68ac20ba97276b32ad84b825cc366412ed9aea09f12e6195e64c5d4d7aa60b9152a783e97110e32aac8b93125a85484195e6884b986b184f8b52d630c1426196b2bc53ae6679e21992e43745084c94a33c3224f4a96e447cbb972c084e8cc94a3745c8b08b0b3ac086e9735b46055d3640faa997f39c67850ae6bb8674cf19747cb392e2c66ccb99d308f33da10beac25cc30ccf6bc32ab696164c322ba96116d16d5dc6916d2c233c4eb3a5281f4c715d1ce33d5309d29447cc3374047b7abe952152b796115d3645b43b4b90c3295991750c3172b69e2adb120bf9866e84ccb70c31fd6f29e13214a3e95e1931a4a28698529ce448bb92e478618ad2de1427883c4bab3a5b459cbb14e2b55315315d5cc224c3514cf564e5)
(k 9 17 0x28a4f8e11cabb84e8bd0c49ca76813e649daa2827cbba8a70a62332132565451ca33254872b12364dd1450c52bab08604d085eae25486993a171754b50753c4644b0afaba85a8c09ca1713c458c72b024285a98104b99e56cf15d43c425c2c67899e375812fa29ea286e95b1716145c5a15d46bc34d710ad1baba90d644a91451e2315616e43c42c27889990a2d63c49d04b98eae9720caada2da5ca6211e30c5cac2728728cb8fa63c5c53303eb5e6755d1932e634c1a6a29ca8b8678ba9e21e25f98654b320c097531cb502fd9956c23cc094a4c4e508f0bd2844f853c30c8f6bc3e92e1af2fa4b99e19e2c62755b30a86825cc31da2da5aa62788c78c709991ebe83e9e20fa2e45d4c706199e674f128431e788e689d2fa30ac7aea3d43747aabad78ba858cb53c50d0e50e563c18663d753c47a9634c4a915309f0a91af5748f34c67423daf13135ea98478baa625c9ca22a2ba23d9958467433a5f4b513a1726889f19d2a48f0b69ca1da4f9420a916a27d6d4c4f12258902f4b554ca28454491ab1e445414a4549364c1e4c0a6617ea993a1ba5159919909d22ab99535d45fc9898158cc709896a27c5dc9d34c4c42e4ba857cb90b953c478f2675a70a514f14f1f4644cb91e63b0231e2eed797554c5cc5d57f5142940f263a622742248f05d4ed6bcb90d7aba67433c989da4cca166433a23da30d0b3aca8d7b7e53d6139464c35665c998fa4b87689986199e1fcbd1ab1752e2679ab26635649b3ab18e52d4a10e50cf0fe5e84b84b942618679a24d85e93e13e5d430ca116a6285d4b516333c17c6793b25c5d49f17518d1756ad3113121430c5a99e509722666148a93a78ab27391f)))))
(br 91
(br 117
(br 153
(k 7 13 0xc90c934c34c57c57d9d6655d1a7316314b91a732486873b16e48f90a915f3b4c7b320d33e59d5d42de57d9d3645b42fcc595b2fa1a6346bab225cd7708f0c7aea2fab6a9e73b121b23b466c23d5f31c3b56f0c718a4a967066d5f0deb46bbadeceab208b062aea3c89d31c12a6390d15923c4e9a618ec48628575912b65b48f2ce64834ca92e4152aeb3218a43443599199167694b936571)
(k 9 15 0xd796d2c259c66cc08ae8e56256f0a789bae25d59b15b2fce70c70adb5e43d61062b0243ccd86297eb7aee2de11e9b96105d57b4dd4f63c29c062b025f85fa1e3ec9d5dc2de64aea33217eba99e2f617e0bf5bc23daf1dd771610fb0478479cab7a6e3bb1e17e10f0e56bd7709d63c8f09d314d90394b8b3a6cabe16153c18a9b8adac25f8bb82d55f6ac8f39cc317b35e1b20a7365711765d55f0274d957c728afb3647828ab8b7a2e2d5830c875d457ce563c4dc2ea2e4c553c2748f0b51ca274d939c1766048d0c094e7c87c91e67926d184ed3733218b33d451b20fb324c08dd18a17e6c93a09d23ca38454c51161b24e8c739ccc86c94f39430226e5388f3e4c499e49b262b25c4cc873aea394c08518bf1591b262ade57c628c0975604a92fc6043c946394ed051a8e336af94eca86bd7717728c39c664d957da31473ec2ee5d8e75741c23326c8604b132472abe15f3649f19e4985f8538539b22fd5f30d731750b98ee53d590ad5c459c5c5852fa32a66d7329c21aba9610e52e42ee4289d16a2ee54a8a1723945854517528a5dd591451722b5711e4434b09673126cbb22c22b25b4b52e253c66ce505a8c63657716f2fa584c31a10b8b425858f0b0ade29c6795b5dc63c58577264c5a8a1da3123946195a13162427cbb8c35647c96a29e5c82d4c33257523c2e46c8ba95a0b924c53d5b17c3946c8ac9612be24cbe9710618b91ad756ac6bd5b23ce715f2ee16ac485c811ec5aeec4bb21d319e1922d46cade47ab214f2e4e708f08f1b211e64aee39d615744ecbb8498a7177264c7853abe0a757d8b63457ccf08f17d274574b931633668cc5a8a3326cb4234632a1323323257568d7719157c324ca9d34ec382cdae62bec5ade0ed2fc4c4a703e49d1725f9f631e6bd9307c9f6c58af8bf57547604d3))
(br 125
(k 8 14 0x12630d61137159145324bb0619924e8275892a4dd012673b129b9450578579f273ac26888f8b597720c5dd731cea78dd1321ba548b9177325331ab21629e2d4e758c39c29e73a6658c42ca334415d3243c84ea8a6e986638b18998a30c357430d4537458d313b470827457489044ab2a2821ab0a8a08551559385770bba8a5d53106049d2faa29f20578d5a1a31d752a41322a51f0ad1525782bcf927545374d30f911526e6885f4f904f4ad3e5370b09f25c93130c1324e8564c34dcdd08a8619ba4c866c8315a15a3c861932ac8998c32e4c706e8638c35ec7093166427423c63863a2a3749962468c528dd1335dccd8c357c664992fe6385fcdd4dd5917505a98605a8fa6193a14e23cd30812fd6109d2c22057d07f10b2bd373e59d0b91a60c4ab25ca627682b261b46186b9852b260d32a42fe61ab26e8c08568bdaeacca621720af2e4d306993a5f8274c3374f9514e5)
(k 9 16 0x5157347c9b8a28a29da3d429ce10dd2bca32c61464d816b2c42659b664ac83955930c275890c3364dd0ce9ca19239545058889514e14c42bc5c8214e12c4cf017670aba10a274768c951409d6255d3d42e27a9b2bb815d5dc76a8a28a7a91228a728c49b22884a8bf0f50ad3945c91a172c482e4e12c4cf09d3125d42feac8ac96b274332c0952a28664992b22045ac9d3946c9ba0d96041a2868bb91e27423ce52d6ce9750319a216a6789317730c5dcacb3618d604acad6a282dec0843581635451455645dc5aac24a9f2879a60358d957d7317f58c1b263a6615b136d7853c832841069b89d1726284cca12fc1f20f2728ce9b24e8bb9155647cafe53d451720dd1e45c8d931c3e46385785798e6c88a9161361f2568b9395371ac5142a4729721ca5fa623461635dc56458cd94542d69b8bbac27cba61612d41acc71770569f23f9ca0fe2ee6149d36463c7c926d585ac8b2fead8be8bb98e9991e618312479522745842fead972ae85c8bfab66c899899b0a0a91a1654ba95d5fd5b0d3ab61a756c6b266a792e03589328a56d0d05b4b55145159d584d112a11e1592c242a8a2b6ba9727c8564e52ea514336a78729455acb94c4d339c1a26c85653716b204e51892d4364a30419ca23c1a2b09b2b181f40ad1323cae6a281dd81274dd1ea33c58cd904ca3e0528ee6e89b11e56c4b9860de3753309724ce531c312132ac8791812a4dd0ad9220ee3023e95d0ac932a29ba21a2b2574cc93a514893b4514c495933c374d91810374a931c6c88f0dd2755d0d10d95757104caba53c5c56b514f50b695b33a72853cac9815141f47a9526e8869610b788f674b0ab229ea29b27c9a60832ba4ccd904793334cb1aea0d314f3658506cb1e9986cb264b858daf0c71a63657f56c5fc418d786891e5ac3654f58c365332942feb98a7ac64ccdd39d0b)))
(br 138
(k 8 13 0x1590b79892ee47847972878c7584ac861b122c25786197a31a5c83e4c32ec5f9f618e22e2c615e7c9861864f9de6883c8b918e0911727c9760c3564ce9891527299e0b99472ee639f60baa6e584565453ecc33745d41e40f2ce9ca3ec30c6895eb08b09532ec1ba2a6629761062eca98a131c16aa989d0a131cc30fb515590b8ada5d45c5912a43ec4dcd117e33c2d44dca90e52c622c5791e1ba4e98637e22cc998ec49ce18927c648ac83249f1a4499862b27382da9999233c1927c98621e59c39c679f218d3e5593142de879673757514f11e0b096a5647929e0f26199e13a638618ac98e2b25d98937454c5bc639860b8abe43c8f2ce4f85a99e64b5614e2fc54cc7126048b3a1f2448ce9322e5611895d4b6847ab26186187cb3a53ccf394eb)
(br 114
(br 172
(k 9 15 0xb797717760431d890345b56046d5913744cc6194a33cc70cf3269b833d9154c54d31634ba86458d6643745f8478baaa62ec6545f8e71de4e8af30c2d673873a6642c6198e13139c18d6bcf905cb329898618e30d0b09e9862ec5f842c619ba63839cc71863e58d3ec7f77c30c6e8b09311373123466fc45d675853d694665950d2b4627ab58cbb2ac08bb8d38b598e54d310bb2858d18d5d5b31b534a0c73ec54d670c72a6c09d62be2a6b38dab02678d79770fb3ad991992be2a66658d4c4ba9da18e35e695330bbb1e2d65dc30c85adec88745776243ac5dc9898e0cf31da719154c4e8b5a6ec69222e607390b5cd9131c4cc448e1322bb8266d3b22c6864d8d4ddf90bbb824dc4cc9bba227433da70b534e638878f9133244f89b954c6e5615d42de5dcc711e09942d9308f33c54cd18ca9a323c3ecca98e7586e85f9a332a7593a09130c7d8eb19723c1d661ade1ce4e9f2c08bb864c9b9da2ee42cb7a2e6785d9ba0af08943d771d63e49882ee5ace71f67c87ca1e47868cf917f19e5bdbf2d69b9861da0c2408fb07591643c8f09d3e4bf1a704890e0bbad67390230c4907db7e4c85ac99b22c98a131d996743ac3ec5dd910eb59d8d1b52ea6e8635671da678b98a9aea2a634c224c33226e85f8eb05bd913743ac8914a618a9861a1667b5e2e634642db764c34c7e434ca9b7ec89a310b5cd7767545)
(k 9 16 0x5f433663cc32a6c6875aea2a428a698c313d42c478a505f9863166788f1a32e4514ba873b167685bcc3264eb067aa66e8738a295331e61a62c08548eb0eb15261831c699322c4dd05d1c2678638eb1ba1d65ecc319e3c8384fb1861d6769720a50c356c30ceb0c334c34cdd26430ce158418668c30d771776fc37e619f6ce861a7a33a37261ada65489033c810478eb33c39cbb22428a4498631d6d17208134c618b116b1f65caea98b3218124c2fc7d9763ac5b4b782dad887db329e814a9e8f2ce823db132a6cc42cd9b322eeceb565bc332ca97756c5bd81584073b1aa9ada5d457d6f4c4c30a998130c30d61033ad8879584b50c3604584ce94e53ceb0c342ccf3e4262664ad98642cd397217263953634c88cb8ccb1a31aa98858eb5bc31c42cb956c23c244b93e5cd1d93b418e0a55acb94f41722653d3b4ceb022a60e73e4d7853c8f3ac5ecc8aee29ec09863021a4ce9a614a6044c98e19733a644a791e678d2ab6be8c88be8f91773ac5f4cf19d4c4c991e0cf224ed039d3130c758d32e45f4664b956c1f64396311726416a4c99142cc75b403acc3694912da18e529322da3ecca853c8f32ad29120d19174f453d7d694b910b0619325f5771d62166e8cf0cf3e58158589))
(br 162
(k 9 15 0xbb5dce11921595d4cc8e117715930caf1ea6785785195230cdd0bb0d799e37498986738332c095905650b5cc0d6509867d9ba07933c33cc33bc54c20c6197232630d5939cc71590ac986ce863b1a13231c0f2618bb374678c786197758430d712b233cc96ac33c3bc2dea398e07b51cbf0bb9864f8cf2a664876ab214630ca98e73757504ea8e54c738739760ce9063749d15261824cc31f66485489f1863bcc70434988f262ced33d993ac326645711b513119ea3b02302be9611911d91bf5c4bab1a5b4764b8afa4c4b08225711d43687d10b152b88778f50ef6747933c28ec09d656c6743ad812ea988bb8e10cf3ad61325c90e10739521bb31e548a3932c09d62e20f242ca999e2162da75b026495b0b68eb147604c91c239d3109f2166eb723225fcc0886aea1c2b08649772d6ce87d981087932675753742d6c98c99ba5dc98ada2c2ad8b58c8ae2c6847cc91c23ec6eafacc84f8c31c23b473816a579c22ea7699e19e2d68587919d274dd1530c91da678c0986302b98caace39ceb564d3)
(k 9 15 0xe718e2c270827c15c57c9f24cc314e2fc1f2619ce31c9d0cf0ed30c33cc7087ab23e4e758c08f0fa24c4f9923b4cf04799e2e4e709f15270823c950930af93e234618f238468c7d972ac8dc9712a42a5890c315f2a64984c49f5bc3bd4709f31c27c54c8f33cc9030c775bc9994710f24c993acd308694630c56433c4798e60451aa66486793e13e31cc33ac688678a98a998933c2b211e5199221e59c3b8f26244c93e16f5645c827c8f12664986759a61860a1564618891726784495b05f4458ee27cc328e75824cd333cc93bc04f93134dab22c14ca10eb19733c688c343c5dc44b1205331c688c31a65c9ce30233c2041e41e8448790428f2408a656ccf0cf13e649d6344f90998c312e17630ccf26273825ce73ec322be85f1da17d322c48c49dabb876b0a0b908691ec499939d5b262698f916710b34c0f642cc73ec142c493139cdd039cc53e4322a38638bf30c5dcc899e648615530ed51db90ed09334c6383b4cf27c34cc30f91165f4e71ba1675b4c962424c3b4e70ea9da678769863b2d9869d3367433d5b66427ccc8618c93e4c487c9ce988648498a79a66789b986336b386199b5f4332638d7afa4dce75c4eb2a575)))))))
(br 101
(br 181
(br 123
(k 9 19 0xc99171262dc18d39422d5b30a16ac98c114636231ea29ba4388a8c124d530c98bea66c48c0a8e1633655d1615141661bab196e64d410514dd1ca3225848f21c0adb524c90e126664a519277aa6c382c23e96a564c49531ea26ca78628b695259d410538993260da6091e17f2de27a4c8a286d13d584b523c1b4599330b347ca70a9b1aa794a13314158c8f29e47c9b08f1425841022a57728258489077304af0a50a55044d99e6c82c47d03e9920fabc96a304ef03fb125dc47b26c796f2cc282624ac966678fa0b613a0b793247966c994a18f2cc8715e17910e2b211ea994f63c1532958d3bd931413126792629e3985dd5916f54c5b45b4b32f2a097f29eb18bb8a98c38c391e2bd7763d3339436415257a8247ca788f96623ea9857a6607d54c31e728a94cc54d8907d2b2624b31fc1fc5fc6794f1f421d1f15e519ba5583266c95616319d4cce5064c9b14158cab16e6caee14664cb199e266ad85589b3741ca4e872b321cac08564e5304274449791325a8729525297e0c921c21cbd16e22a31254cbb97f0608b55bcbd21c3641b25144c9ea14563cbf9931f4b30c48fa3655b18f4541327a85a90e60956099364b723c56c56c6098a59c56c8aaf2a78314f115b2d456c649795142ac264c50bd5e51501ea3b89b2757904e97a16a5591e609de1265f9a618d3625f48a98115b514514999820bfab67294515345447cc114163c5f4cf0c79ca1b4454c5182a78f2bc83c4be8cb8c7b32a9854d1f56c2fac6a9ec482d4f1584891411ea11e3c486863c67aa622a33d631412a657454cbe881312479663e8a994a5a847d530e62ba54d631fc574a7af6193052b2661423d7747c3faa62fcada66548b18c99661161165089d14a39a1362ccf121a5a83695a1e268854d41332ba84d8a513a62b1a1a62cd451931a21b347cb309358c60af61976642d51f11f3c42d4bf18f30533564e7)
(br 135
(k 9 16 0x1911ba18222a3059921a0bd454f1078b22b7ab230a5756316f326bc834a8faee304c29935840c139d8557c0a34c4608ba96f30c31ad1997312b18c68f12ea3858516f37462439d790e75859347c17d58cc9a2a0e1454608dd5bc0d331d15077a2ab797d6344546e8c15d43045d430cc139cf16e42ce47ca50469ca2de618d90e55f45e4ef1e223e73a2a18e5847a8ef1c236478b0a0c12fa738f51e2395310c70c75bcdd6054f03c8a93327286759331a6c82de5aaee1c2548b38e1364789120cc9b252b0a15915231e559ca2e4634ae99d36457cac8ceac67899e1793320ad565b91932de58d8f3942c6b685656d63462585159312664b7aea31a1325eb3a78a62a08bb863430d8d5e4e54c45e5151791cabb8dc9822ee1a6989ea1825dcf159c08b2e4708cb9921827aace5e47299e054acec09ba07ab1a9887386cd8d4c41cedcb26bc8dd53c3325bd9d0698e1674394c15e46eac21de1c2cc8b99ca0e14342ee504e118f2ee274e507939d9d2943c45782b4af3842b4ce979394cf0ad45439cbb98f2ce5fc392ce830c7390b5cd9965c1cecbaea266c08bfade6e84cc665972de1cabc8778e52b44eb3a374c156545)
(br 133
(k 9 17 0x224872d410e5f8c0a9e23d450831531722a68697e18754ca70a794e0871b4bf514c10ae93a15314624cbf1a65ccc115b1732f259cbf514c70604b92d456d4f0a7aea574a928a1975d4ae8ae8ae952bf82a49d1cf5d4bf31c2d4624b5266be91e274b08bf88731c18ebc86395252863ca929ea28a28bf98e28a33d935645ec31423d7531c5d5330a951447cb32e4c139c6c84785498e0b31795bc4c46ea9e69a8a15363c2a647863a8ab7839d4553cc10bcade106479b22c61b2514c133c574264d92bcf51810baa82678be831cdd54d890cf18216e33d9d14559c33cb356463c5982958f18f3048f059aa61595cd4533c31a5f4c8aa661c5854747c14ab085cca5564564cf2bd9302059d2e6bc9810b09995bc5bd811452bcc7857ae64c833d5330219eb9b120c9a8ab997f31e6442bd9b2deac85d441aa68faee16e1667388fb26326cd88fb0e19eb98a79a6ad9ca16732265d590bf186a785bdc354c505632e616139cc78af0b38cb95e585732c617ea98a333c0d133cb79675640bf6456d2c2a985858151cc164c2deba94109d58458457a8e0c12f54f0e70e72cc3045a96333d5961416f31ebab2251c1816c54718e5ed611672c2a28bd8c08c7a8ab98ce91f6945159b565771630b528c10e5a8c113a58c678b19865f82fcc119e326b998729c564af0992e66382fea0ac651458d4f0c118eac9ce0c70a76357f0bd5bc5f8af34d31063a3e53c34d6f17312618707f2e49364c31c648bd126518c31a65f85988f1862ea64c9b0bf28ccf56cf1)
(br 115
(br 172
(k 8 14 0x284b19933bc5d4c0a3e2c6df95f19353c16a18e60b0a37e2d5152c618e6fc69cc7ac6d299918f64c6fc31d15575c303053d284868679660c1454729755e43041427890d33ca7b2e1e23464996347d7b02851531c31c31d630b327454cd315318eba8c0a1a5a8db98131ea99b75e431c20cdbaa69895f1312f263c63d535d4284c89316645fca995f332ce9ca0468cf22c851a64d97a18e214b908b2cc19e4388511a204498b19725a854c728b322ccc8afaea58ca10b33265dc9d3c58d0c10c2b4e4546095f2ee63855817cb31824e85f942788c2863597644db8c299169c6458f54c2a6c7b260f118e3051f0f163cafb3299833a64d790459793045cce517633a78b2e67819965d732845dc5dd8d5e456cbb993674ef0dd19e22a60833d9d0e694260b7a1792845e5935dd8f1150bb5dc5cd5b5fd45)
(br 92
(k 8 14 0x58c2ccd304e8d356c67aba2b607d1a26387f1772b699859af62eca90bcb4e53cbe9532d57517914a14aba93116634c34cb51312ed450a124cdf98f29e51d7907d30e8f9330644b6aa65851f2cc47c999752c213347c89054d3347cbf966bb8c6831abcafa266ccb125140c9ada52af2ba8ba9892cc18eae9455855b0cc8ad312332ba98e15f2eab19531fc57cba96a1932b5454c4e50d48a994f2c6c4899b32b697d1896040852d4cf2b6b89450a7931282c685998e262a28b8ab629ebdaea0b313a5a85998e515613c40bf51c8f8e65d4126768c989e88f94764c9360424d6331c64c5e46796a56dc30c7386ae819354d812c657cb51535d431d5d1fc51c20c62a9e5e57b17d0adaf22cc56cbca62dc9611935c5451852e25e454d930c997d54d894ccc1)
(k 9 16 0x18d2eabeab62f631abea9e2b6ae8266adaba266ba87293163431a989e2a9878ac21a6098b12a9961394116589e208713b30c7f304bdb32448988a795a1a2ba8a29da262b699d604b197b14569419354cc728aba8d2afa60834d932ea2eac681a6c298e514305936049d0d32fa5842742f4d30a798e5f499982a98608ad13a14a68a8a8a828a9893b2b45e851498915166249422a6284a2b022944cc2da498a5142638c9afa514c139434c262294ef29e0ad4c4d35142622626996aba84cd45166294156a28c0962284ba9da18131c605531750cf675452b4604c99752beb68a79935f4c106097f56c22c998bb31a30258cb518f34d530c12ea274428ad98d34d4f45428e6394f17329ea28598ad19d08b634a518f5cc5cccf54c2e6ceac22c233ac98515932ee568bbb62be854c6395a3b46e56d1b95145b4a2afa609ca3caf215b18153d7131a2e254d5d18151451c515710beae2a7aea2e227ac08c0a8a63453cad9455d53105b59331a37ac29e21baae86e99d5154105ed812cca282cd472b6b883851f31ea98a3a761455d4ae8574c7375416643c4282c28c9b222fc30aa08604b5644c699e30a31ac099363d532b630231c608ba9813154f0638d353ca29635c5b90cf18d4544557528257ca38c6ab60c99ca455531a71caad94529eeb831ca28a2a9eeb9822c616d514c10d10c12f57505d87f54c54d3339453c31adcaa68a90a2be9d8a995b28a13323d8f0c6a2a30464d5b53cd35e430e53c999755f4a08a79e228219d504e19e25f49dac65742ec58cbb8bba6618d65d9347c31a64cb1b2e679870bb0bb28433d9363c31c56d8d53d53624a9)))
(br 119
(k 9 16 0x1061461822ea17aa9b264188a8a998256cd30baa8eb990e0e5262c091505ca8e28ebc8a9ab6ba8a3aba4985e5530d3146ad88f8bca8ec086651518a47d5d1795bc5bd630b7aa653c31498a8ec98ad8992de574a12ac694ad8bc9536043c4a0b320c156d5d15d0d38bcade4385599363d5315d45c2acc319e8a82f2c08789815bd4f193302b084c9b30cf324b1987179302b7aa60a9b0e8a8b79e2ad84c8c91823121568a97233d5d2d42622b91f2b62b6624604b7aa6438b788f96f2ad5d041ade3d98ee1830269a62224528cf14f2ee0c8b261266394aa98bc85099d564cf1931422a634edc8bea765cd7907b13b2fae49996255b054cb9714106bc86648315eacb3a624baa627282e42848954c2854f0f52e2ad8679930cf5dd590c317a3125645c99e17a4ca627882b2449ca34c132728d356d5d131372dcafa989912e26655b17d18f2e4c08c75e42e5630699892ac61ab25741a6ac9890d318e38664ce52ea5f5790e7af2b998754d15634326504a7932282182454995744c433d410cf2eeaeb121472d45dd5d3241ca0ab64cc10ab3268aa9ebc81615dce52242d472a621cabc828579089624262698ce9ca1a65d434cab5e49916161d15189262312438519862dabc98211208764c5d9821a678992a9b6211e51ca0819175c608bc97ec99971a663c8712615b21d8754c2a68a81e2ceb0e5cd5b30d3305dca09425c4b09722da648b98b999317356dc15642eec0833d530509935cd77173305591595059d060aa633a19d305a519d5f4326678ce97d30433cbb5cc694be9a6bb8638be9822a664cab17734c54c674d2869b1abb8bab4eb9ab6153674bea2abc8ce8d4b1a2ee54c5dc54cc916269afa33254d874c545)
(k 8 12 0x5e45e451d312fcaf8559672bc51451d931315bc5e4989ca28e6ea9e04c56f2bc21cbf5dc574b12be162a79c20a757c5794f0c79ba23c1413648f0c9a9ea294e558a28c98af17745d5908aaf23154f5bc23c57ca29664c48a83b88b374b70c517e0b35042ad9b0ab5dc3847a96e478728dd2bd470a095f5cca51b4afb326c9750d928c58ca915e06d0b52acb98c9a8a11aaf9da608b097d2e654c186b9a8a17764c53cc9b122fab1956145102564ab14f624af13157ce533d13))))))
(br 186
(br 169
(br 117
(br 188
(k 9 17 0xef36615f69d9b14f6ac3726ad876bc35e7f8bf1873bcafae619d6acbd63c3e96d09f6749329429e548bf07f8c124daf39c336c794f34e61d8116d13a8a8a594f05c8ed33ce714e2de16a274ed1827f87693e2da634ef1e593077b5e0a73fc778dba9e17a67473b5ec9864cc531c3b4869826c5d50d787695d33c7fae653c35a5745e9de1fec287793e1ad3bdaf29ec385d9af57c27c6782d50d0fa5e8cdada29e764d79da35e2f4a78a7b4e738ec82d4ff6bc14ccf09d15a2f4871a936663c3e9deceb26248c08d7b3a302cd8cdabe36e69c4345e87d73c2fcd79da57c6bd8715f29d730645a71a766d811eb0d3a1ac0b660bf66c33d8f6dc33daf05eb1a1322f50d6e4604d7b3a0bd6bcef99d024ced7144cc76982c782f47d53ce764c6bc57c33daf1730cf57db373c14ecdb6e35eb78d7b0e35e32ae986743050d1daecb66c78dc88f0ed604ce83483e8852e4549cec9baa2f834ca904798a614c998232463c5bcc79fe2e629ccf29e30aaf8a626634e6786785fa8a19ed99596bc4f8c9a9ef9872831cc12742ccad0568f25a83048696a628c921c302ae8ad0648fa6149d19d09f2b4b698204b8992b4b50c1574c53bc750bf0bf17a435af29e1810792d4ed17a0f2454c50ae99e27cc918115d564b69823687398f19e1cea78768a51823255f14f7cc53027ca717e18a67ae666cc994f02f4769fe2fd9333a2be3aa6acff66cb983b45eb260f2b999ed78315ad0b9362e698d05398a5686297a35eceb1eec82b26088a8e51823c94e0fe31c264609fe33daf0c1181324bf21c8b1ab1da3661a6d58c29ab61cdb99335e1d864d6d1b13b41325b4e8a1a3b4c11546acce8674dc8f2728c506198a54b1a3566cc61cc9b72372cd8325d963c604c118167444c6758121c6acc39765e830c7f8c71da27c678f2186c08c15cd67)
(k 9 17 0xa28a516f3b26bd73145674c28728b79af16d314ce952dc8b69c135e2da30acc98a5c83c86e96d33a54ace16631eb6859ae61dac299d06e56d314644999a32e66150d0b9b56b399d2a40c52ce61ca796216259b561629983fd73274a795f3143147d33a59c61cb3265a90c783fd73274c5166166c88c7899966b6899a1a17d314a3933166d48c393359cb907247d674598b795f326b6877ae60c9ada778af99e0cf5bd7331430e57cc7b5633cb7ace64b022e62ba53cc90c935ec38c799335ecc82cdaf2e459c434654c3ace172d78b9b3ad4853d6730e0b533c77b3a1ded79921a974cceb32d58d799d36633a57c0fa67b5e648ae9871665c8aeb32adac20c973476860ada2743b5850b50ef1a921c2b6779733246ad8f6bc7d1d308719161d6f1873fc32a61d6f1d363d730439fed796631e6bc1ec63cc99af2da644c95bc6bc5b59556c6e4b9b1ab38b682e65d97a548ec8c79527884c9822b65bc998609765ca1ac48648ce98527463cae96d30430ad78d7b1e30acd9da35656c6bcb9b525bc5bc8b0ad96f3fc778a099e53d931af0871864ccae9de53cc90674b564c6bc4e8439e245853c8b26660b1e628d78d793a356c78c7ade868d596f2960d59a75bc9f5ccd78b98ae9936bcff2cd59))
(br 119
(k 9 16 0x2de678c88b52eed786459d64c8a8dc8d38d4b5eca8ae8e4a66c499956c1f4ac8574be9811f5910754b956c2d5597341cd564c399956cc0b522ba16a304bd584193304ed0b51da30ed497ac28c9ada2c21ca2d44497a274493020ed19e5a89d1e5593323026c42b23ea8a6486bd590851125e89d3059d23c0ad8fa294b6b12332a09123326443c45dcc9ac2d49853023046a56d14a4c81e2585af75466da956435e9995d1893260fac8b9a18256cbeb46099ab63e9cd6a466c4cd935b430d612e51f0c113a16a2743b4c10b5584b904eac213a10e1f515265a906796a648ca85a8f11825bc3055b75463c6bc60b269986bd93635593144cca09a90b913231e274ed6640ab332448ccab67289d07d132788c10e513a2d44ccc70679e2c6972c4833c35ec6b4656c6196a574a08ad8a295b304ed29e29618f39daf4cd59076933186608bb324a10c11450569825c8c79d5564674a51d418f4cc5c856a8a6082e4e725c5289998e509a907299e18a28ae69820324bd294b507931c31c999820e52942b4c15159d1df30253ccd8d599d5bcc7ada17212415a728d31e58d64c25c3b43b49913356418e7697260b0a0b534ccc8b983c8d592ec3b5209d146cd824ade6384c83c89d17a0fa5c84bb0e33a1b4996a4e519d0c9172569821da3565a8738d1124b51ab1e4c70ac8997546bdab3943b4b69820e4b56b68ad6446ad870caade32ad78182d7bae645b330ece8c686097adcb260558f22e41e4990990f2529ca0f25d85159d30a1da62851479192568cdada6084cce731ca156c0c5634790bd18a3025b5b10e5634990635a932a6049914a6882b53317a33a4e98230e0f2c697217335e35ec9843ade4c8508bd2e4c745579)
(br 115
(k 9 18 0xe56c435e5a8e53629985a9e22dac68c113330accb1219115a5b4c2a6615ac682481fcad3444e868a8a0a1454ad8a53942e6638c28a50a5274b6a662665b59328a60af234816a3945b4ce9821ca304a50c71cac6b26326678274c71873265a84e9ca29464cc10ed2855b0ed16ac2869ce50c563468a2abc8f2062b523698711f29e63d151a31a631cc6b52655150d31b5af0c3ab66bcb30bd09b25c63515166c98ca868cb532a3e9451866785e862b1a326b694a1a75b4a298233a29460b0a0cf332588d496d33a615330c2962bc86e99330a23ea786ea6621abcb72c0856cc699e322bb8aea3e1a32d58f15b61ca785f51f4cc3264cdcd0b55cc326e698f53c0fa99b22266c2b5e17a17a3e8ad0cf434182c9ada61579624634c782ed8f30e6e9933321a20bb6e4639bac88528c7adac28ae8b9b9a19363d6d30ac48514cf18d2dac9af2a095228219e31ac48b32c213aa096a31a3f8504ad8fe2cc2cc47d770c4af2ad8a12d4e508734c18a5a8ed2ec15adc9891423145b4b33046bcd98598b6b26bc8adaba23e7684e8ed2ba60824c3b51f0a551c15c29860906adb26a798e04eaf2598a50a7b666e55b19e2f260a8a11f0ad74cad9a32dabb8ad89d16614f17e52852a3e224e564c2d469b0a15a5745e4c4ada322be982999720f118253dab1930ceb5e60af20a7b26d7860b36ad8609123262e658c6ad931791ab64c6e4c9982eab5e2b6a797731c69c6ac8a878b0ac78d5ab615b6bc6bccf1fe35e2f2efb1e1af5e4c2a9ec985b5415dd8d067b260cf5e442c67b26d797719b0b51da069916cd8c1079182c9af2d7ab6a28d386096d0a11c764d8563ca7839593179304366c9b0a0c16157702f84791664c5e47f304674e50c134d8f185665af4cd59)
(k 9 13 0x624624b52b22b2c68c6852cb528a31ab1b5ebc9ca3122b22e4b5159514519820d1434344bd0b517214621cbd33c4e88f94f13e34428c3c8b99523024b99e3e8b39790b909729459c4c99d4cdaf2ad6f29e1791416bcadaf22a4c494a4ba3e3260fad78bc9670b56bc9705b1792ed7333ce50ad9e2504c88c8b027892e2ee728172b7b225cc2e428d5b6bcc70d337459c192c8b02326ac8c9af218e5c9822ee6a42fcc7ace5d9da8585a85a9955642ec59cb98f218a6646d5e40a1624b909918ec98a32fc64cc08f26c46928a1725149916d624a15e41e59916f0bf6bca5973564c101e5455642dac4945145564c109d099304a304c9a2312504c72a4dd05c959312608d68618d897a65476b020d797a509815642a47933c2d46084d8fa688d885488b33c22d4130e599e27f8362608a7a8a438c08871825585595229428a14e2f4f129e439a215904e932518a9374ff1423e959296344644a590e10ea783ea820a32a4dd14a6781922f94f21cd31590ab2245489908f823d9363c5f9261422fca79562a4a50a514b2242fa674b68ad2d4c6952678538ceade0992d4558bb81325aaf2c9b1e478cf19353c25c69d9b47c87394f7))))
(br 160
(k 9 16 0x1590e72e4c51da19d564dd0a51a22be58d7f58d6d2f22f2af95d69c374b1b321ab58d4f39c163374519fe5bcf7057cb198e73857ce7664d315f0a5176b78b39892f27f85bcdd6645b4b90b92de5e9d6548ce83c8ad3441e42e65fd9d375590ad2e414f3acb3af26641d6bcab27686e4dd2a5450b0859ab22e4124bd03c98e514a939c2c667815a598891e42b4a939cd10478890b92045e8872cc77873a626985844e8f26243fc39c7f8bd31ca29522da5844e8b087f8cf1e59d28aac8b93ac2f20f231d5928a0c51e4b93aced2d42a4172b185cadac48c985ece70b32625cac63424c43ac6b5312e55f5e45e45b439d311245e4b91791da31a4c4ad0b91315cc59ada3cab21b1172c48c48c4a163aca91676e41ab3ac6790f57ca7885ac6bc8274528d22da4c4491791792cc6ac99b822f27585698d4c4795656f06acc7b266cc6ad4b5e41e45e4a916d2e56705bcad6346eab2a28392d6af2565611611632b27684c4850afa625c9591320f2508a92b41722955f098b9ab1b1a0bb8bb9d65c8fa1731f4a15740fad69973722b25084c94a14a284810294ab734a9375993940d11ce3e89d1672f4a909d1da0e71d62ce67ada07d2dadeb9a2dab085e967615b90629daec97237a39ab19850d596364c262b1a1e59d6d05c99e17ac296d2ce2de6353153d890c29da344262428ed2e4156408d11a12e4768fa19d2645c93a0c9aee614e726207d1245c99e2ee7783bd3107d33c694b343c7597a0fa18e7683c9162f41d64593a1d4c5564f1)
(br 163
(k 9 16 0xeb32464c3fd7345c1a63ac73b52c3ab602a4ccae6ca9d61d6788e757c3566983acb135a39d9353c266bf9871330b16a432a16ad49d63c49957c0cc9ce998ed57cb9027c5c9d6af8af9873c4c91ab1cb3ac6759b5bc1e25bdab352a783bcb915f077a66bfb323fcbeabac08589770dcafa3fce70be9ce7b8be9e22b63c476862abacc83b49d14f3c4304788759da1823acef27cbb8c994f42c3445a889a9e226768bea66739720c13b434cb11e20c0aba1a6a7962674eb0ccab6bb826cc11e285992b887595d19d45c514ca8bb9d66c4ae834c5aaee32627c699e228a6e83bc7f8c393ebb9d6d48294e516d1ca304d31ba859321461a6344859e21932e63d8b308b166314b119d27ceb03acd32e6629de64847c31ed7b26a7839d4f3ac5f42bad7b921d6d4b0e5cac21332e6608b50a2a2615b3057300d17459b56cc164ced0970c994527cc11450b14c426c21cb1304ef15f1af57418eccab6cd825d4542cd3044d6f66c1922a45e85e982afae613a1fe17a3055f16f5759b1a43a87910a768a51d90768d26095a21a5e866d45324304ed1a457cd69322f45c840992302ae93a17a21a2de5e8da5493e39a3b4b684ccd9b1ed699b06386493ad6828a608f28687f95f3b5732ba589d60f616f34cc98b7b1e589ee0ef5cccd8d39734cc66d133261ee10e1eceb1a416ed08b9ab634e514b0b26859ca1a618e6887f8ada8a768a28ed0a15b4b09ca16aae88696d10d2da664852ba27c514d32a464c988a519d514b69820ed5cc8685cd5b51427422cc1584514b08ed64c690d122628a698769d60eb3b57303ab7210a408a29425a857d735ec43476b264ccb939d79)
(br 162
(k 9 17 0x64d7918117f5e5a134e22e42c7b8ce9d6382644b68768eb5c5b90654cf42c7f8e51ee1fe758ed6a422ecd8c78cab1a5b50b1a1336768f706199e0c1186c799b3fceb5e40f2d586790b2a464832485b726a5813756706eb522645dc859a922e648ca868ce5099305176640549ce569a23ac8588b8e7394664734793b434c618c68d139c2da739822e61933050b10b31c1e4d30c99b9356d38d7ae6739da1a67b81e45a8c10c15ccff3ad9b5e55b17d17d19339c85a621e20ed42cb9192b880fa788d79d6b88735711ab342c8b724c58f0cf16d30c63d173661da63da7216bca9e31e5b43266e56f2161af33ab7aee2eead9920dd0dd42c64973655a91951af45d990778c798642c73b3abcac20d317f6545fcc33460e75fcdbaf20ccb46156998509862dd770ff32a5e59b0c99ca23e76a1632a664a1394768b51a2374ce9ca13a768d59932d4758f216a788568d134c4344cced2e418633a9995a2f27698273b5ead8bc856da30d33266857966c1de1da674c08769823750b45c7f8d190b0eb5e59b1335ddaf5bc33a33ad9b2e1ced38d187faf2cd87f9a75fc734ce81d6618c16bc4ccd59ce6857963c4ccbf8c6b9a266ceaeea583c4304ed1ba1e23041dabc9d61826eb367f8bc8de8509ba0ef4cdaf30c6e59b63c2fead8142de8304a11ded78295af1decea66166688e69dad3869d9d32ebc8ca8d7af2cd833ade86090f6bd332f2c79ce18f4cc63d791da1ba37a674e55bd0b5cd59)
(br 165
(br 127
(k 8 12 0x6041ba63ab62b60c3315793ac3748b86e9ee146126539a313ebc86eb1217a3742f579604990a72fa2e2ad8b9ace33cc33ac3126e9a2548262738bd5e42a4f71a21791a7565933b46256730e31a1ceacb46498589461595e57309330c5cc1e4ac9262fa1e4c31792a42a58956ceb2d430acc8b6b12b393115f604ae9631a3326b6af23b58909366c3b58f19339c64cb39d603a98a2844e9dad097218f5cc312b990f68445cd1b262f2b1850986ac85c8b396331c58db133a314bcac65cc6c41fcbca1e619ce1866c4ef0c4ac630cac9bad582d466d79312564ed0bcac61162be639262f6619ce1595ecdd05a9261264c8b397330ceb56cc10d098619eb18564d8b4259ced0c116d3b4c68e99d62be63ccf68c4c4352b39896858718913168cc385e9a2346678609dad585c469d592d45641867393aaf86142859d18aac8b3b12768d19a21894c58756cf1)
(k 9 15 0x13e13e3b4c31de2ba3b4cf0ad0bba66b685097921e26643cc557457457cc7a663e85085e55f394ed39c2f621ecb8ac9af64d172fe66c133395d508b8ed6345fd330e543d9d5dc4cc304ed2f2c79561ca1d6af8ed13e1774cc2ee99abe5fc314ed17f5e4e70548d357c5dcd78cdaf2728ed45cc70c933a2e465ce49b96042a48b887aee33a342c0abe2cecdb52302cc86a4c08879ba8b8b3aee0c1172ad9ce32ec7b121d633caf8f70c337434630da915b62463d4f39d315f411e7b8ae9ce0a91828b95d33c39499a1e33a382c0839da929e9886a55b15b4c5895f457c53d8917717329e8b88798543d330933445b5c164c98a9e1a65ccb1afe738739da0b357ceb564266738d122e0c539d4f19914f624dd2a4c7027ceb57c3aced1cd1da166b685e89995b574b68728768b5304a10c28ab4ccb37042e20f633c791022e2c096a14f5c4a9076ae213328559304c51a30932c6a7a6273972d38604f70a90a930c4f9d63926041262e4e8abe63d7902498157c35656d5f0be3c87f0795fc87ab22be2febc8bcb1e5482495b1722a42e464d592b6bc93a73823ceb2ee1da05398627ceb5e55f1ba3dcc143419e3b43bcc330ebb843c6acef30ccc861b121863ad590d1862563186a797a09f59ced33d8f0d18acb1a7587598656c18130ceb33d5f1a91a930c172c2862a9e352346a7ab6b88af96d29e35653cb918f2dacbb023022ee2eeb18d5abe56cb8986cc8ad8ad9421869887693158cc784c55b31e69d4f18f2cd890cf1d656c608758cf182768d1867942618d10c553d5939cf1))
(k 9 17 0x1170d6abe3947797213e39469a162f256c694bfab217f564c4b662a41826e43cab60d4baad786bced2dae08d7b0a182dcab237254b262b61e4574af952b184c42c664c9356cb51a62b218e25db36246cd5956c989ca07b3b424c3d8fa314989d62da23e5681d48f15913e629793b447c6293a15a8785a89d1da509821711ec5c4c731a15a5a83055d4cca92e4e710b06095b4cc5c4b50d7a6665c4cd5b31c5c45c9892f2b19ce0609722c698856c9364ce734c2c6cb95b19e778275592c6152c49ba1330acb2ec9831d931794cd5b2c6738cf216729560d32c668c34265ca95c4e719205ea3e19e5c8c139cc78f718f3adc91a33921a969cc7ac664d810679de1867583225485c982b89cedc8ad98f3020c16bc8f87355d1c911f2a4e5182ad860a62738989de3ac2f628ca918e156728d49812624e9bac4afa3122b221ec4b2668c1ba728b88314ed75426676ace2b26e90f2fa60a160ad9ca3750b1de3acc30ac9ca3bc7b8eb33d6f0738c79d64782be39cb51ba216564e56bc7d073972172dc873b52564c5063cbdb6658c63d9339c7ba3e1ca63c39cc10ad9b313aca86bdb363dad2babcac20c91af1932ad8919327caf99e0971ab57ceb1873bcc31631636acd182e4c526207b6ac3ad972b6419a315b34da71311821ee2acb190634d8f04c5a333c19e5a8eb63c5655b30c07d16a6798518d0975ec27cc756cb90bd4c439ab89311893224c57d0c36344e9520d32f45ecc31cd0a1614ed565b339c262c697d0608cf28c629af0a35f42de51a62d18b082f5cd5c433da91a52fac48bea62b186093131a56cd342cf1))))))
(br 162
(br 110
(k 8 13 0x89b6611321661b5616f20d930b115627cd319d079147664538d493a0d35dc6190b6bc990a513a0a50c32756f6745dc0f2ceade4cab20c0b3aacace0b1186759923eaf6a0b1e51cad869aee0996545bd415cc43cb7b0e1475cc364ac8bb932b78a390b61ca70c109f0c35bcd91732deac85bd772164c851d730d92b2b794ece97f10b13b1175bca08c15643045799216f294578c3365af17321622e42c1326ca82ac86caeeb39661775bc538c31a221e2bc42c7903caeecc932304274c90d118630e3dc8593214e30c9d3650d)
(k 9 18 0x1996bc5bcb30449d96bc59b2a505b517723e2cde50619d62ee63c3259347c51c2cd5b664ad19331e356bb86cb42b386e4d489d889087a76528a0972cc9ca29e30cc91771ca7b8bd8a7b025dcd097339c788fa10b5644f9662245e4cca1e708b51922166c8c10b30c1177294d09b27b86198f1770995cd95030da52e6bb8d093ebc826464aeec38a3a827583857939c30c15e8b8ad986708c91822d4ef03c8619d6648e10cc9c20c3324eb2245e4cc8bb8e71863c8bb8c3224e50c31ce8a834609219ec9af2ac8891171a430cc920c564af304ad09908f0991b2728b522410215e449ca1a15646c8f211236599294394ac8d08e734c684ef1b2688598bbab2089344d916a788685790d11ce34842d991d64c84c9171a25e4d90c996731ebc8bcab617959d770b50579de2ee72af21de8badeac98246b3a1776c41e25ca8228e56cbb8d49e2c382958716a504d90c30eb16f394990619873acc90bbb0e6cb3a14f70cc98bb9935042b6728d930d1f5b42e26844c82ee4caf2729a21ce3941cac8b421ca3ad812e426461da166464427459b320c393acc84cb3a13ad0af27086bcb9a7633213a73846b3abc98219e18751ceb32a09d085664c38b39827583bcd33dd771c264823451da934ac38bb95b2762f2b9b3260459d9517b2e60bb5dcd39a161c6856f0bbae6b3b3a6caba0bbab22d42d467977324f1029c4ecb10bb93222c9f19e13261af2758c93043dc1731e4c3aee2f261ca70bb93233cb53ac2de63c9d09d30461c6096a619b21a13442ee56cd318e1a65aaf27385285e4cc94a1ce4e98e18610a274cc84e932bc9d60bca2e4e95b34c34a5cc9d3642cc3324e9d6295873850d))
(br 174
(k 9 17 0xd7987332a383147b8a39c2d48eb5dc664be98754c99075a8e1c2bb875aa618a47cef2e41326e84c97a1d65cb120604eb265531a2153264e103ace10c0999264ef54cb95e434c5e45ca2a0449a6648b95dc1728a98a1726783e82a98126422cc90c52e40499de23d81324d33ac23c2242a647987324eb1a21e433c23c649d6c09ee35e1e456cb90b99812e4c539cb502e50f3143145c98e0992f443c5a9723021a47388a8e72e4c534c324739ee03eaf64c981332324dd05dd1734c778bb9170a998a5e4ef0ad9727398e0dd4ed0f38422426465454c4f8fa648c383e992708ca987314491873125e45dcb98d99a161dc918a5c8d783bdaf5dc0c53bd5329e192a3b0e356b9b0221e21eb98bb8c91bad783bd532e651d8713b5bc2e6b78b9a1e62b327593a34218e43ce1054cbd3423eaee4eca9ae661cbdb3a3acc08ce96a19d1f4599ba2e6604a793b0ef54cbd6a42de43c3e9bacc93217a10f23ebd9876740e143c9d6648903e96a08a8fa3750f33218754c9d9d614f6bc43d876045b4b5265890eb0e72a647c5f4a9b22e48738b313b3ac27654c7d2f22cc2768797b47dc962461c7917f21e1661d63e89da1ed78d0af221e8fb322ce5e42bc971af2f247c991472a62da4ca2a1322bcb3604b9394342628e50c53ac59d3d0eb026577674b98c38e70993acc55e4346664c514718a4c9721473acc90ceb5ec48b3a7a166664649bac08b7989199312c384ecc55cd6d304654b197b2fe604c38a316359c47c09d2ac274c3654410c38e2c0811e4d8ca95e10b654d49865b441264e5025cc343c8b8930599735dcb72e46045ccb914f2765bc8f1796bc34a505771954ed670d3314126d786653b5bcb33ac302d78558b884791f166d28b1b0eca96d099605770b3aee6bc9db123421a32dc55aee2c6b68cf504a99ee1321d42648917921421e448479d63423acb32743acc5384d9)
(br 138
(k 8 14 0x186be88b91f2ce5c86e9b239c30ec78c398f5f57919d2ce1de1a73bd790be9de2f27396a365630d3af219eb3ae60ef5cd991890991792d4ef1d639d9305a8c78dd2fad4b66759322fa5c87b8b50ce97a33a6284cafa75af20c51ba75b321ba6cb0ea98bd863d7b302314dd0dd30264d532daac82de479875dc8b8739172cc3268bace9e827db90b9a7a5b435e5cafa1b2ceb021bf45d990778c096a1991266289f166759321d66c813e4c9d62d4b961d47)
(br 192
(k 9 17 0x648d96547f8c899563c3acbbabe19557dbf17768c72c648c7b261b2c2b0e30e17d2e65a98a77b563622faca83c59564d1f033c7f96a356778869b219d3bce55dc1823d6c2b5a0df9ab3ac708699ca365776755f32604c8c91debbb3a2be6758561d7954c0eb614b5023579614d90778e71eebc96f2d46fd0f6bc678c995f2de7582d5af2bec283fc779ab5ccdfaeece8598991171866544c9b2304dd167167694166bb815e688f12cdb56fc32659dbf6745dc7456f21ad1837478b962e659d936553d5642f2264c105c91739464c738d69cabc98e1171a27785e4629de4c9460d799d18a4cb0e13229c72819d6bcc15cdad5e4eb0428b93445f474d3d2da614993c416633dc91d61773bc33ceb32445cd198719230e75b721ca30e759321af5cc5dda30698e768c39475ae6d68df97364d792d40c5264dd0eb1871873745ccd1b5a4c87596a35a37517274216c3ada1932e659a7a6ca8e32661439c18a73862b5e3dcc10c1394394326d7967304eb0eb0e493ac29b2d683dc7299e0eb1ced7867a3ec98b3982be8ac8c53754f)
(br 120
(k 8 13 0x8d1922d53d13a3125e8eca1a30e17aa086ca8e33c1663658764c14f2ced5af651ceb14f30e30ebe99d56c5dc2b64ca7a2b6a7ac6d48638eb14116353d7b0b361451d8713a11f53d7d063d4130ef28d08d4b26b3a7a5c85dd4116f56d8933a29e5ccceb1e5dc67563326614bd19d191059b7eceade166b98bbace0c8b7e599935ed3d5643ac9e842cb31ce1d6a395361c304ad86c84ca1a2b64358733a9e95330c17b33a599851d64e81ca11ee99720b9214b12cd3d505990ec9920b5112bb8434c964c28e6497b3ac6744349e96616abe8be9d64cb520a9b2a8693d36416ab78bbaf6324615873260c911f225876a461d995b5b1)
(k 9 15 0x13245cb32742824eb3a19d274a515b4340dd59d3d0e1434ff13d0ce93e4e8a093d2cc51c57d3d61c18659d8737428ec3a1a09f1864e86b49d2ccce8ce96730e9e84e84e9c286ade75845c7f886a76c48688a39171eca519d0cf2ccb3834587187295471634ed770bdb3a059aeece85649959d3d504f70a3b5a54ca08ca8294a093a5659d3ac5645282bc9904f9d6538af96f30cb34f4195154991955650d0b798628ec38f75b413e4284f8759862ee226a39536749d0afa8254dad3842941ee2bca526414ea994109d2946198a32a29d0d375990c71725e433abc8a7afa63c346ac8c7282bbb9217253cac982179724a7a1e3125cc4f463d415dc6e97933a6c8a78990991d61e5a90eb0eb4f42ee9ea1e5c830cb35dcb3a7a42c4682acb3374d90d90a7b9a758a7afabcb0e14a65430e59a7a312ce8599ba5284e9c26c88f853dc92745e8e49894f4b90b333a1415dc30da31a32ce8ba7aac8624cab5a10f56464d47675795bc172d68a7afa1871e56713d3044f4c99ad3642b2e485c8f213a6c85645dcd94f4ad85cabe688bb94161cb318f326344c394147c6a4c493b6746b4ce93b5e57b0a3843d9d45cbb90b346b782b2878d95bca99862de16f1f4568bf9730eb5bd3d2cc132599ba47d41075ae656c504a9ac614a3845c95a1c218e3aca5675791530b34f45050f1475b42e69e8bbb3a1a954d791475b4eb61c56c35aa0b5e0ad0791b2264684bbba69e8dd5049d9662828f870af2bdb3217a5f46e99d1934f41f45b41f49919d384ad09918660b3232a23e61d6d18728ece864d6d4f4709b20fa385796c4e5))))))))
(br 176
(br 96
(br 162
(br 134
(k 7 15 0x3323fcaf0af0c3b064d8c3a8e60cbb95b27c5584c96e5982349b1ee30ccf2160c35ac8584f8f93427b9a61325cc604c32f27f9b212634cf11791731a649824cb518629c6ea761363065f97714e0993fc264b761c0825b8cf13e34ab886fcd29b95e4992d451c67a9e17934cd79870995ccc3364eb)
(k 9 19 0x3ac7c9b223e7786c9ce0649d639423c8f9cedc95a0e715a8b82758b5ad990f70479865ac21c5585a93e30cef34c2dc4985b86198727cd91771e3342bca76758348479f234262cd939c23eac833c57aee34c2bcc35e4564072449862b2bc9ca13b2eeac8891791a4eb0dfab65ac32634c6192a1c42b6ac8c998f5cc34da70a515930d6b1e464cbd8d3ae634c5ec69ad630c695e4e70d318613b2eebc8ba986758699ee6495a1ce0c339cba856ce51ce618eb0c35dcc990611739d755641d6ac9120e75e4692b47c8d09b22e83448315e1a2d0834c83342778e50693ac1a4c33c43447799e2bcaf33cad1a272824cc33ac5dc684bb97356c63d6b39c186758ef1ce1ceb59a6ac8349a118f32633c72ab2dc8678689de3ac891791a24c830c89069ad645d590d3265990778b534c2d4599ce08f1562cce7344f9068b4216a1a6156739a24185f95e0d13fc254eb264d92359d0b598b18b61c11ac39667c8c913b16b1476748f873ab6c38c396b3162cd7366434c5bcc318353c56c34d1f1f2c38c3b161f21cb3e58b2b6b58618d91ce15b39d6b2cdb95b418b255a13026945cc316759b211f34cef1cd0d9234e50d08698c32d65cc5ad712345c4d093a5c9ce0b59b2394990e53d24684c93aceb3223e18b3bc9d059a7611e28ec593a759920e706c9d639d990851b2d08ca0c96c44ec5ccbb9d62e273b321d6d2873b421d639c649b24a8349a11b226417720c578d230ed086993246860cbb9d6684744d09b239c9d6757957418618635ab22cc28c27cb30b3186186ac861ace7f95e0b75ac31e1fec1b7e1d63027faee5ac85b3a21627c61827cf72542649d2cc5ac7755918f2ee42da51dd34adc8bd8f71b927d9d14f0c345cae9871a55dc85b42b39b212a27c6e59d02cc6b3442bd6b5642cd8b39cdd))
(br 172
(k 9 23 0x13a5bc39d170e50d95bc3649d5ac03acc56ac5796ae883bcb196aea8132429d63642e618aa996339c5cc6295f34c39c315bf364b50af19e72af23065bcdf9911af1cabc95f34439473a2e0e716a34c18a5bcb53ada30638857542be3ddd53ac33c4398a2bc1255f15f6fce719215f39cf90d31d67b8579de5aaf205e4d116a739a31e4e52b45dc3ac30dbf1ced7831c7f8f71b23bc73af21ca4c8bb86bce55e4c34dc18e27c5b9131fe34d790ad1a27391757cbd0c91a609f31c5a8d795f34c3145ccd30d357c2642fc4fabe649d6bc87b8d795f6fcd922e4e8738ef1ca1ce16a678ef4dc5bcf70e757c27472b22b5b020ad0e517ab7ad617a8b8b1856ade1ca3bc7b8e72762de5691ed1839cd915a1ce16a69d7730a16a31c2eeea9d63a62d47bb7e69c2ee738eb7745ddc52b5815e45e47385bcb395f5e4b59a60e72d4618993649d0479ce3c43025bcc33942241265a99e758b5875af26985e4b589b2d4d91a246b4a30a1e20d31a2788bc9d61ee3bc614599ce63d630eb1ce2cc68af65e8ad694365997341ceb584cb021ee45ce6b4a1dd604d10d1b4a1cab58d795f0d29322bda32d6c082bec09a21ca39d6b2cd9d0d111710b186a7b4a132605853ba674b591559c604cc98a6e8b78bb8858e716ab19931815bda31990789a21ceb5b6a0b73dc63ce71810f70b5af6604e7345bf073b028bb4a5986c85dd9368cb587b9931ca186778eb0b5b2278ade0ef60cc981cc1ccaf1e2d7ac6085ac6d78ea8738eb2dd7713b64da30599775bd170e7177394778f75ad8109315e3642b4e71811ca8bb32ce8694f70c99ee8b85ed0b1a53dd6b1d6b3a7a18f0e722c5b8dd3265e82a6c98478498af15b39cb52b5a31a31a64e817ad79a754c2a64c8a995a2a6429d60f27286993a18e32669c21ea9b1e568d99a731e4e9cebc8dd67575053db95d56d)
(br 182
(k 8 15 0xeb0739b2624ccb421d6bb8d89990e716f3ad5d1c93623326443ad73276aeb169e89d8d08d088f8b36453b5755b1150c8b3e18b15f322dfbce688d923c7c87b1910b55cda70eb325a36041f268b2605e992d18c89f2087b3e3ce56da768db95d42ee63d9d23ecc8c799918536a0dfa3e6d5b92fa8ab020e7645935ac0e747d990ccaee6453b37eaeaa6392085ad615ec387590b265c90eb05bb0e6cb721a234c11a599725a9ce1666c8eb3e43e4c96041ee3ac2bce761c3ac61ce71b2394f9177325b118707b9b210a364d31732ee759320dd61c758759b253b321d6192d8aea0e51872bc8f85c9ce4ed991d1364664c8992aea8e0f147c5d48f95d39c0558eb69c6e4b5314e73e4c48c90e70eb18739cc511f57cd906e4d902d4d96e4f9604325754354f)
(br 192
(br 167
(k 7 15 0x3940bf8d269af273885b1219e478d6c591f326738739f23bc729720cf146759921ce69b5e639af2c6d79a6bc839cd36242b4c91ee0b515f314e73e4694d78e71893e4d91de4e83943247295a314699260c53e4569cebe8c49672f435a6c8be8d5b12738b3839c9562c60cc518331661d793ad5d042d892ba6e46288584c98ad69b21d6649ba0c31b23263726caa660ceb0c19d6c4864c699e26486c8d795f216d697d3e50d)
(k 9 19 0x1b518a36a3165ac5cc39d855e5ad04f9d63dcd927462c2d5851d6afaf264468cb5834af2dc8bcb322d6c4839cb95f439cf905a9793acc92b462cbd03fc9930a0995dceb18764d790991791ab34c11e4399e5a82d4529ce689f205296a7c9b218361d89047cef34c788598d33dc2bebc8c90bcabe6c9d62d618ebc8d939c9d0d31cebe87782d4511d61ce3bc69192bc8344871bb326bc86894a30c30ce50d1146778126bc89d2d4619d67c862cb59f261d892b464c11ec39925ac64c0d23255f1dee887f8ef265791151a35dd892f59d06884c8dcb26c39b25ac364b5b121d6649ba0c31fe6c8f70c93c40bd674d3abe5ccc3849812667af27c8c39b25a85197930ceb435530ce8d69b2bb99919d2ee1de39c6fcd93323ad8718737467439dd51d60d95dc7598a3757319d1bac8864afaa98c39531836bcbeb1203159f16a34c17647da73bd735dc60c5cd7717370ceb0c5b12be860ceb6443145b8759fe1833acdd0c93bc6985b86c8b134c1a4589467b816abb9a72e4cc8d931273b5e9daba056bd2275ad0e55f45f4eb02cdaf39c778eb5742746909d0e19de085a7a7298e3ac3dcdd664990b51d635ebe8bd0b3375b9017a4791f3bcd315d17a2cceb1ba6487b9871a21851ad6bc166d6b4a7b8599d642c9918b30e35e42c995740b3574eb32435a156599badc9b20ef1ce3acad0be9a63ac6c93a0ef69c3bca321615a1de698469d63987396b0b53649d674f917309318e698698c70b73ace70950993143e5853645dc695852e61de39c39c7b9a60f634e459d60ab344a36bcad034cef264728bb9d61533acc91ce09909f34c2fcc93ac34cef1a51de7393a06934c62828cd11d634cef0f91d61a4e71ca0f91a44c9b24683accf1a62e63e4e70694ef3446904e9d6648e52b59d17f33e68c34c35ac1b4e1d65198a3462eec1b3a2ee1ce6c8eb61d5d5e547))
(k 9 15 0x17a9e9a6bd9ce2c6778e515ece8739baae86895d45453c39475abaf289eb324489e8d301865ea7ac49ca4c8869ad06759961c61c26475a1ad28d2b5aa385acbd62435e3ad89332ae861ceb04f9327ba7a34a6b4c299d1852ba4e84ea1a2ba5e86751504689d51c3dd3d2bad28d239a3749e84ecb39d61767f86bd4f1634ece757439d15625d13641b21d6c3a8e0ab19e31c312539d66c8ef0f9316624e74f43ac728e753c1d6649e20e70792b429ca99b2ce90d0f719e30e758e74f59917905e5536741567ca7a6884c9ca31c6789e8618bd156314e73651503c8f91925689d0eb1325e8c9864cc71a42b4a79f273aea528034ea9b72688349b92faa79ce1a27c87391f3bd751472ea6642ea61afa7295a18909f18939c39d99254d9199314276698c59a533235647cadb12312d09ce11e27c332b88418d7b563b26bd792b6c48125892f2d09ce6c91aae88f93b1b21b227c77aba16a2f2a797d0b5069cd0af2638f953c53d7d5d40bb47d8918b0c31d4289712541d6cc97117d17362c6931453c624d96855d39c9d069a7662c276ae9d616323c5fc2d475b16316c4aba738574274c733273839d5d3ac174e52cc5c4c48c48c4b4a13eccb160e73322e8738d2599b21a5365674f4b9)))))
(br 114
(br 108
(k 9 16 0x1d6342ad94504d9f228aad8cc9d61f2c08ca2cc16a4d8a716614e147345a1068a8a5291ace84d8136ca89169426c4194a10a5c873a2ae6853966132c097a1a151430ca794147c3accc9450d0a8aa0b1630259ada0b551468491156b18bb08333c619730cf34d770833423843424b9722655b1872e65141025c8f293a265790b9972b3853d8123ceb1af30e8a8174790c489a4888513a2645e96608d0b35cc62cbd6848aada0e151c8a8a39326242444c8c5a8e1d62cc9d6859d5741ee42c758419a64c8c58758a2b3a4c82658b2f428a4c841b1652862c732f63dc9d04c9fe186758d31eeb38d61952d6574a093a2f40eb6656f2fe0de8590f264b337404e94e399631065284087b9322e462c4c96a0b962c5793a09926c5398b2943745c8d109926c6984d986d78d61d606194e75b3a1d6294ff0529067bace1ce3dc2d9830e734c34c930f726c5d8c195d16a7581bca513a2d4c323c244244eb075a825749d0a09d6528529c210a2944e95f39c0e6689ee0c996b23cf718e30c992cd3d)
(br 124
(k 7 11 0x5a98109d15f15e5d9ba29e5cc5144e95e47c53c61d0f2f663d632b22b2bd8fe30e5ed5b16d1592b4b505d94a2e42ec9d514e730c0ad42c75ae62b68f8568b52bccf085055a1e514429722343745cc53d8143c7593221e29e43ce70d69cea28a295e4e81f4a72d4d3)
(k 9 16 0xbd8a09662d42b45ecbd1222d53d042ccf2b43ecb302d4cf2b4810b33859d0ce9ce0fa5e9ba09e986528488d3175674bd0a53842442d581145234ba9a22eab68b211f25c24cb30a512e2f65dd812945ec9ea2a688689450bf9a2bd9667d89d8ac9267b84b81455dd8125cd12ec1452cc8a885ab68f8398c322a578528fb2ee166166bba1656d7331c1864993b3ac0b12b42bca7a1e8a95b029c3ba76569d621e2168f83ac7313a5153b2ccd30931061d669869a8218e858489665e8a299d069b3aac8ce9862d6184bd0610d30d5af67d95eb98c48d317a15e9e9470af27aac869a8ac087583e8eb28a698579869d9ba4c828a6999d14530d990d31860c33ac3842d966cca760eb6049313b23e2346eb7218e26c674d1214384654ad08529419e53cad60423451ca518114a56cad11f1ce685456743066755b0c728a2d470aee45428ae68515cd099674d113ad0aba33abeaf20ce98117b6953d5cc0ad3ac599869d86fc7b95a1d65a830cad29415a638b196a34230d7b4f4689ce18616614526c57ca53ec2d652b3a274a79ce1ce2f6a299d1dcdd175332b6ab23c87d82ccbd8bdada0b357456a8a7d84185589325c5745755b28a4f4b339cd114f2ba2da574a39660e7322bb8b587391f5744e966a282be2ba9d966d08a293b29e5ad930ab28abba1e698398318a797a24c53c49ab61cea28c095d1775153b34ceb15f17351c57849a9e1f63ac16d5047d95d5cc51d1f2d6598fe2d6574574688aeaf253ce710b47d5b17330642c5996b1a16e420c6995a1664e8bb9832e63ad5d5141d6398d315b24cbd31c56c57cad9d6514c0816f1fd5d2b631ea29d69d8bd8488d697d27a4e9d605d1e42daad92230e56c9d2cc27a4e94a2be53c53d5b25ce71412b634256d4515b53d1f30cb9)))
(br 108
(br 123
(k 9 15 0x598bd051d812cd1709ea8e5a81669eab268855a9e1666b42745a85189368d0d0b31a66e8d685986acb51a27ca1a1a26e84e8dd5dd835142d44e87598a2ee39cdd0e71a61bac097a146688c18d122e59aba3461a95dd6305b4f91a330663d772641664e93d2da1666eb0234660d5d51c052b324c8b34f55b15d53c6847c87cb0639c664d18d35dd4561c16a2f42649d1771f2538d11ba6986e87084e9226989b13d17a49b260d61325eaee4f8f962cbf1453022450d0b51a2418528869326e89d95b2d653c53d9326c3263d94e47ca313d1f21c2ae8bb89e95d29e4d97a1774f4d105593b59cdd58c2d656c990b5932a28528bc8a297927cbb93261c0915bcd164c34cb7ad6a382dec995b27c2aca53128b89e94e1c2ae966d282bd9d16f2c66745987099d315990578b3675a504c93a15959c8509d664274b30b31062c655858cb3664a54f4314b384c966294dd19d342b68c49a1183346166b1b2a0b360d450b33855d195025c6b17e29ca316b24c244479a62c655b4a34a30e4c96632a575b12f541)
(br 115
(k 9 17 0xdd58c166b1a7a08f1a613e59a8e2bead86ea9ec38868688cea82346adb56356a78a51a630d3d05c9a65e89d0579363ac56ca798634d0d10d14f30cdd0dd147734b30e7a8eb9b0e33a11a32a5aa1a05594f16aa396b2b6505872f453cdd64c11e8a84292e0b2528ad96630a4e82f54167462cada7a375636942eece8529634f458cdd0ce8dd5045ec4ea7a17b4f55b30c274528d786193a3754161d9909b08f51c51cbf18628e68855885b0e37eb68c59baa78578c330e2cc564d14f58118b0c301e58726c5796a1362bc51cbb92e56cd10912cd0d03c8af2d426c5f9a12745284d8699a230cc396b2359d1870d4b0e5a9415b430c5284e94f20430c8d3754516b06ad7308f58c8918634c224af5dc2d47fab628e5dc23e2e57758c35eb18d33325fcc3ab64b8698c32b64e8d19150c356cc509d316186629ba18613ab98d33ac1a71742c64b9026289106f122428b197a2fe12e3448534c3423746f0e13149d2cd5d)
(k 9 16 0xf232628caf0a361c14ad28a32ba2baa0ac603c932cc98726c28a528694a528ab38a28af1451ac9918a1328698622a13e4f4a0966166868cf067a2643c598c55743145a8a50b54f4ff3840f25148d16a2ce2bc1865f89911e1c2264b30329c22d6a294e4e87093d2142bc8d10f13a29e56d0d2d4d33e41ec2bece8bca8e53d8118b29e6bca09372e63254516f33a4f41666e8af96f4f42d50d69428eceb0216a1265cc618f618a6493a3161af62c9d07713629c4348f0dd11e27c4e9664ca8ad584f94f5745c4af886a8a0afa8ece8afa1a09f21aa38bb84ea1aa29320aa28a5391abc89e8af93e13a8685f93751437456c9d089132a29666180a6d693a18b37545062cbba8a4e8a291ace84683c94a3166749d4f54118b09d5dcc184f859b02b9abacc85da8a2ed833020f972d131832cc3065a89918c6048992611a22a5298611a183434174b3264374b693d294574c56646645045a8c611357c930b50b33324cb060992342cca51ba618aa316332598c5051ca711ece8b918a4684084c93e6e85042ccc329426cb54f4145664993061f25aa1a3c86e99231623c62829c29d4772c4f5831815759904cb32498cc89eb0663c3069eabe6193ac385bcd7a8a61ca09730b78dd2ee5cd4563cad861a9e049b56c38c394e56cb7abe06312e5f84e9121dc09d1bd410bf0ae8de4e87306327c992cc13a5994ea38b78bc9990b35755b3021792646bd5d5153b34ceb)))
(br 138
(k 7 12 0x17a18e28c30d4f17a7d9320992f5890bd564574498ae96330c4e84e9628b8588ae8dd43caf15d214d30a31772ac2c44e926181574853dc5f51f3843262f54714530ec185eabe14f51c53c6984c93e33cbd6ac2f4a3b3a29e29e28d7d0b91a65e8c31bac79d61ba34cc482eeae9a21a2618dd15d3147907d95a34c374c316a1125e8b698aac821e514af3441455b4d12d4344a29860971d62bc4ea9e564c518b27a2ccd33e4e7)
(k 9 18 0x7b092ac98a2b2688ad8b69a251cf939c1731f462a8e6483d8f917a324cf15b1f26986495927a1a2738708d12940c339c434b69a6a78ce85b4d313a64cb99cea39f2073b3a13a7086997a4f55913213a13aa39f217ac38d39590ad126a3862a763169e84e97a648af89d1c26bcc1af26a4c48f903c9f26950d2faa78a797a2f25bc869ab4ec18a648991f2a393d254eb60431c31c18e2cc9d2e4e719215b384f705a9ce6882ccd117704b98ead9722d42ccbb9c26985cc930bc96a5799e3322761472de4ed992e4bc8992743024ecb92546648502449934c29e5bcd317533cb92f417a4c96a08b17239c91087873a9e5c93a628315832e64ec6044ecc33060fb27cbd1953065dd73274c93ac5ec1e4a798e43c69828daf16f3ac264d30eb43d3b18939cdd57410a5c8b115b0ad2cc5cc7b9f22ee56c234234850a3b162bcb53e4d30af1ee2b6698ad56415b574d32da2bcb93442fe6989d1773dc31c618b59a616b43c618ff1f60fb27c5ccc31a663860c20daf28c28cfb3dc792bc2742d63ec618f2ac9ce6e83dc6995a5643c833ca317615a3022b4cf1f26990a19e2b4b502ee7b85988934cad2442ec518c70ad34c7c90a2d59d0f718e12a1f223ec99a10f92ccadb5a2d63e423e4c8f92ccad8bcb42ce9a64e81e4d301ce689f256cd319e42814a3c966638738fb2750d0cf0a33dc638579a630c598699f622e3dc2d6579f64e85286193a739ba708d38679f234e51cb90c1b4e2da07d2b4b52ba28c26c9d51cc92b20cf2d409934cad0bc90aae8790c19864e9c23743ec5dc3ecad21426c09351cbbb025696a15b5dc24d4718b60c9d3257302cc9d17212aae8ad38456cdd39c2ba428619ba1ba2b4c906643cb42618d30619c24c8619721326493a0619922fc992d53b3ad45)))))
(br 115
(br 172
(k 9 14 0x1795ecd28ce99160427ac0899b7a0b34f49997b2c6638604b31726455d10f18ebab4e16313d604a10c35ec8f8b698a27a27ac089d2da598e486fd77604c9b3a5d4f10ed2ba32eceb322f2604c98c9ac618a22c60563177574c989e88b2c633aae8ae96366453d9331c5e464cb51c12f2675975d5e7197057a7a2ec1cc2ccb55e58118118965c6957958c33a61b32166675933641f71adbf1ee5a8f92ccae86795d3326185dac664dc34dc63c6e99b18f6446d46d5bd33a33663d330c7b7a374ceb2236a38619edbb3abcb0233a302c8b3e18133a5e4ab1a632259b262f2b183a669d33614336e6af215b66c614bd15a30a56cdd326dc8c795b0c721ebcae621e21ecd863d9b4cccfb3aba865ca1322aeaa60e68b374c3026eb6ab98baab61bd39a6d4574b3664bab2e32e33e0ef4cd8f0dd059b7ac799365d730cb86185fa66cc863d33705730c33266d537336bb8774daae6c085d95b5fd9d0cfb6a0ab6d5932ea1b766ce184689d6946e59f0731332d457b2615e7b8c989d5d59d5e545)
(k 9 18 0x17d6e40e51a56d13a57429e54d6d17a27442d4715ea2b7ec3885b364dc7257357426eaea7a6c8a916216d51c51cd90478de9724c56d54c2e545085a8e2da28ede97d36aa99452a5b90b6a9e0c328e2e6daadaa9869459a8ebe8d68b69bf5f46d59d514f960411f1b2c097b2eaa78604d9574ad8c097330e13a15d62cb918b5f4574b3725470cb9b522a37a172b697d6044557b1475d45b4d953cadb721522e4aea8ab8833eb6833ee4b0230c3747c9b95d4aea3e1f2da99754caf9712b62e26ec44cb881bcb934c9d17d2ba5c50b0af02e56d57d3305cae2ae966a38ba8a397333a162ae8ceb6ac0971515990baa623d413a698c32f618b605631b909d69d756b418e4c5813b469c8a87c972b697d031cc5b5a6758118167c3e5a53265f4bd97551c5d55b11517d0d3adadcac6262d880b169d9119d64c4cc30c69b36dcadaba88a863d914c41312ee5895a0ad0b943c46bcedcb5a2663bc9d17a186768999b7326ce8bb899b4e0d3714cc8336babcefaada274f96055319b17e53c6e46e59d234326a78da06967464d4f2b4664c99752744c454c23cd364ced0c99b953d7d0e0b266743bc3bcdfb4e5fc7bb321cd5cd9f17d332186dbb4aada8abc8e18728de96d2fa7885b4c5b22694be9375d462c5f5b56054f27a37e3d4c082cd374ec2cc679152ee4eccbb1632ebe85dd8b11f31665d3b2e55d0c29da2f430a768c29cd2f46e95d32e6d5bd1972667a9313022b633ecbafa2c618f74d3316308f19d5dcc7a660c8a1ec799f3268fb9215d1f15d4cd99911f2ccceb3ead86455d2c6cb8c0a62b685d51536e2eac98b19756c57954d89))
(br 123
(k 9 14 0x9d8af05e465264d926eae9452b239428c3748faa6438564a29ba8b85e9a25d85d8d924c61c0dd53c6f1452fc29e869a25196e23e04e9325b9b22bc302a295b18151c11e43aa6c3843a6e59808d3c4a115e3d4434d928c5f553153078b022b25e89315e3d42bca99b23e4a34dc3c44984a9b25f99e06054f1465087c9260a33bcf51811ea2955333c514a98d68ad95367453d0d5e4326bcada0f553cb693d2a6c487a953302ae8b18b326e326bb95309997ecdab21332dc53d895c4d90a3b0228ac7854d6f1bca78488368b313b26cd92fc604ba8c8953574aca3e14f62426ec4ab216336473146514515332bcdd2ac26c11e518c096a24459d451455e53b05999213b5745b55362428e34ae233a2de47967564274beaf25e856ca79536244ccbbb025145142eea295a2f41a49d5e4f5059d5329ec08a2b4a6146056d09eb026955916f136ae8b684daba136acb32336b884ec5fcab19e12633d4526d79364d3)
(br 119
(k 9 17 0xaf28c2ecbd1891f2276574692f22ba2ba5d96308d1f251a3e2bc5d4bc8c985e59343d592f4ab078b3a2ee2b4af2f211e5e4bd0c897954c605591915751f30c1da5c8468a795a7c8d284695d4dd590c49371f2519452e26247b1623027c9560e1912c4aba7a831250a9e19d515591812ea4dd5363c54c19d1793b55951467c5e58154ca12bab985a8890892ec2a65d9732e46042e5793e48501eab99752ba5187c9c32ec322c09632ad5347c4dc2a6b9937564bd33c08b1b4112a29767a8870bd18e4d99215933ca28a517216316356415ebb94531228abc94f64c831451892857305d98131e5083497aa995617a17abc857589087a6eacb3a13216a5e94f6042f5731791815dd3b0c4aa65e454cb91895751f30ce50c0af229e153224ae94f62421cce9791531475e48f2624c8a38136c091ea999211e2ac78810eb7835b2656d9b2e6a9ab25e8ad98b15d18956ca38adaf2478c095d2b262a7614f624bb84e9813e419e1566457916d2fa43b021816e45f57951433d9954c5dd5d3d4d3)
(k 9 16 0x28ab69710c957462462447c8b136649ba14a6888693d3c41324d8a9a3e2a621ea29ea2ea5e8c315b0b92fc933b4284136878bd1b22b2578a9a3e5cd930bf90f26c2ccaf15d5cc1866745995e166b9ab2bb89b88fae6ad9ca061a8a8693d1732beb685f84dae613623e61a1e18622c9117315e8585e986ac8930d66189b36423e61906638548f91b22fabc9595144f4ce8f91810d9675590514ad675791790c9a26ac97a18119d106aca16136899429b820c565372843029b97a29e2d4c9a2647c8f0b114f3e4b19890b19b231ca2ab211a2de136bcaa615e2854543cab394604518ac98143c28c565771736245cd530b9152618a28468c32a6aca1e50822449a260ab0f650854d7943c9b21421ab99371531868797a0b95d4aca3e76843d530b695f604b88a990b3325c55d3642f276971514f50ce8af30c5e8ba8c488f992c085b51f322ac8c2adea995f1711b9604675595142845e97d0bd5d45ecc09855b43126056d54c9e95b0869722e26057b192a283142345d6745ed3d5650b3c4cf0ab28a21a67829e6184ea8a538c09452b25b84d99e6c853c479560a793a7c87c91e5b8be93d2ee679ea16e5e853ced3263e410e768c71263e424d7f0a733d7304c97e2b24e8a296e6c86397a2a616ec795d1472b6bf8ae8bc8c75156f051aa62fa5754515a6785e54517d15a2f4cf1453025ba9e7aa160930af94e2fc4d8c514f28ab39dac08a3ae618e6e85157928e1e2b7a763651709316d3641565f5813d4375750c99bd3d44ccd922a1da40a7a9151916657916f0678c3605795d5532be4ec4c4769710930ab2627a93b0f55dd7917d13a7c8dd51467417ada9a511e674b7854d7528abc9da3755943cd3)))))))))))
(vacT 154))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c hl hr h0 e129 e130 e131 e156 e154 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e156, e154]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
