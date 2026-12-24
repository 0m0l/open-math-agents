import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2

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
theorem closedS : ClosedP 4 [(129, false), (130, false), (135, false), (126, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(up (br 162
(br 160
(br 106
(br 174
(k 8 14 0xa3b3a2c6739730cb0a129ab9ad62ca26d7f33e4b96308537c63831c6193e4c834c639423c8cf91230e196bf96519f5cc9136c4ecb985f8664cead636d7367c950a393b0d32c62bc9d96eca8d4aca2fe5dc2ec768b71b6b986f8bb4ec5ad6566462c31473aeed0828e5f9a631c658bb16e36c2ee439862ee59b3a05fad632cd3977166ce8d5b42b6ace19533ab98b98499764c8c38ccad6674b394215e0af284b71962d62dcb398e2ed7702bd6b1b6b99651332e654d9d5fcf7)
(br 184
(k 8 16 0x64cd31ee31d5307aa8e6f8bb1533c41eaa9ade5b41eaa9ad617331c4b82ccf537c2cc4b8b998e6d8639960830cb1be999565784a96d1ba3d4bb0af34d6702bcdd106c982bd9334c67c65852ae678878ade1b61b67393b37d631c10c8b26cc969594b1059cb998e18e428978dd17e4b8c20b59bede9930af16b31c54c54d9737cd2b9acc80b73d47334c1bc4d92e21459c7d1a512e4a87a87d28e28e58c952d6578923320c7b32cb98b1935cdcd131694e0ad250834cdb18e2fcb785d89789f96f2e66d8e6b18a993b1ea5b4f706987a9d51a75b4f16a42bdb11b13dc64c2cc698c318ee28bb6646acc9999645670c3193664d8aca4c84b8d4865962578b996531c694b2af21ed594d298a2ce4a8e49c534ac88b1863b2625c7896f0f13265bd537340af186b39e272464d910a5163315a55b479)
(k 9 16 0xdf35230e3c861cb10f2d88c59bd5bc3dc2de3ca5ed286eb22b28528cf96709914a788594db5bc790a517464c0f2bfb3a16b59d8b0bb37a17437c5d93e3dc70b1ee4833ac7b9209b25c25caf1e459cf12c417734e4c830b1e12e2cc79725915b41c21e264c5d8699be1b65982c9932bcb10b13263c84f9652ce62b3a13a13a3cb4ab48b481c44d9627383caca0d42ac594791f42c4b98af2ca62859c790db264c88c53d57905cc32ab7b2264d6319d063ade3dd9154c0b1244e733a2947a87a8e7644162739763223dcaf0c89ea61aceba8b381761bc7896218e326698f21ea448f767458cceb4a069b4a674f1735697a4950b71b675469c9785f976d586f99f0e71b439c6458f2fc63c6759f3266dab60c8b3adb9935cc2ec36cdf15367454d8f2e664d6b0f50c513f1775cd9d0b9ad67ab260b31867a87397633ad58bb9c55cdb70c516b1ce2859d0d3b7a5acce9ea6face0b125c2c65d8b39be2f259c58d7328ec98ee1732f2b1b2a2ce1cec98b39bebf82ed675ac4cc284a39be6dc37d930936441964b8a13dd535d431c16eb395e18e9786d86d92e31c31cb3049966578c31eedb834c7aab658ca98a9a8e7384ba76588588a3ace4288d0f50b126c578b3186508588ce9424ec8937c34c6f92f17f2c67bb4a1c11744a812a5baee1a633ac996306db3a59d5b63c3d56b2c4bb5a42e6294af09114a9788d17e1794bc5dd910bf2ecb397309fb2259c31d2f13f36d931cc0b75e4f70ce9eeb98cea5e2e66d8ad96741a5cd912144ecba9771ee4bc58cad97363c3144b8bf2945e463cc9ab662c6dcc9ae66d82ed7332631e698c359c31664d2f1935d434cc9af231ed48c984697630d675ac6d59599)))
(br 98
(br 109
(br 101
(k 7 10 0xa15d430c39d9327454b264b9262cca396b64c9d92e5ad731cc26c64d3b18f33eb99469f854cb9afe1365cd3f31c5cc31dab2ea1665cd3f5bc2fe63d5346c1be5085fcb794263d7304d89d1420f65489137c37c7f39d63)
(k 9 18 0x15b5fcc597d1932ac0bb5fcbeac62c6c58978aeafec98b4a8e54c33abf8bfada5c4bc97d162b39ce0a310212e64d7d1e44884b9625c4f517d2b65d48f5a4df1524fc56ceb14625c9b14a27e34ca68699be59c4b8a321c25c0c70deba94264ceb097295730c9ab62fa2fa12f5a59362c67d7958c25c75ae60b9ac6758b193654d7508759ce7062cb3aea2d2c9b5a5f41e48106fafa1422c4be8815d5991990c9b5ab4ae27a8b58ad89fae6c9a762e65e4316ba89f96f1694bd730ce9526657928456cb597325ec985bd7309751d7d0c70970c75cc1bcd31567aace17917d4bd6328e16625c698dc9be2ed6716354ce706553f5ccb3a7639ba61930c3aa6738619426f8a998e0a364d3f0284c361c2ba276284a91472d6c98e69fae62e68d93e0a51e4174529422641422e8690fa0f21a485132d68428618a51e437cc9b322de5cd695c413f67452b3248826d691d61e41dcb7999294284910a117664c3c81a65cdc11863c8915bc690d306f12f30c970a11b16a56f13b214136698e712e284df2c46d02e9422fe4c8c58c9afe132618f22de5fcc392218730d675745fc61c6ccb1afe1d6b9afa1626b59304b8aa0e758c852dc1866998759c19359cb199737c2ce5cd954fc37c3ac85176c7b3215630e6f8971a613f66c978428bb63ceb17f27e19d3ad8712e9d84bcbf97625e4b9862e6b7ad22c625c4bc25d7f3ac09b25d7f0d29d6b4a7e27e698638d89a62fe6c4971735a56f1e45bcae8df1872ea5fcb98d32ec366b393b2da2dc2dd7325c912056502ed875cc6ac6cd7f2e667c31ccfb262761be61b0ead8bf98754c1ea428dd05195361c4e9be31d670285872e6ad8d599359cd30d48b2b82c38142bf97d37c382bf9874bc4bd8f0c3176cf85dace7382ec63a5eb98b28b297d4bc2ed8f3745f4c79a61ab2cabf97333e25e67d8f0a559cbf58c5e45a58f1c132ab286a5653d42857d5bd39))
(br 115
(k 9 16 0x63c63d6d58c62d8718756c45c2eda70b2ac6d9851cdf30d7f037d6d63cb89872fea983c4eb15e5745dae605a4bb58c9317d1be618618adb2a998b9869dad18f5e55b18f5a45a42a4579260c9b5ac79952e240ac613b5fc2f2b1aee1992bd735f456d472c59f0b99d637c2bc6fb261be63c69d930df12e7798f2fe1626fb5a408c98df2feb889518b0bf3acbf99330e37ca954c5cca9a9a1a74fc2045b4cb97f69cdf1a72e235abe9e212a2fcbb197126126d398f1da2e65fd7d2a42fa4084995265ac62e61765c440ac6b2aea0b74cca385f4b295eb98aeafe32a0c337cc9afa1a630d652f2ad84e8c79a607f2b64d9be0ee5d826c9c976bf8478df0bb5fcc317f0d8902b28588814e4af58c136ba86f9872feb88b8af2a99d228e5cc0eb2cc69cc324c2fe3995e0812bc4e4c329c5fc2f2272be95e49b560a93b44c8b706b57f3263986eb2a136be9021e21426b56919f1025cca9174bb58c0a7356bf98b58cb98b1b260af0814ed870851c15a45682e94226448ac65daca978458b306cc5b8e61ab6cc871734ecb34fc32c4fc63c8b21c18f3d58b0e631e439669981529f9960999665888737c2ccbf0812dd630872e612e1da13ac790e4fd332ac63c10e3ba661221522748713225e5bac612f2044f8872cc2dc2448e9023997611e10e6f87aa7e1be32a9f98f244d3099966166166266be9029c86553327cb28348b18b29392cc812ec1cc9c9a6578ad8ad8be876ab6cf83989d51c56d8737c21c1cc8f1be2742c45f95217537c971392bd330409634bc204df12f12a5b97615e0de28e5897d37cd330d67)
(k 8 14 0x2ca32d7518f58c578dd09b15e136b29a62dd1700de588ea578b39ea13628c2c62bd8f06f09134ccb1674ecb10af2fcdf0cb065ace594a517e14a979ba13e2ce5c53b1a6594e942c5fcb797716705096359c6f0578de0ce94237996ba82c469d5b4ec2c4f513914650b0e28e2bc5f53b0b15f5990815d48717528c7492e2fc59c5d5632deb29be0bf0cb0b992a9c95e5886f96309f5cc1774e4952bce90b9ac6978408e9594654be81dc5097617657b0e09d2bc65a662cab7857861cdf15e9d822c6f32d6359cdd1532c65cc5d56b17551c5d4d58bf1752bd770bb8f50775ada767c2bc5f83b8af37c37d6559c2ce7a85d4f55f4b58b3acab79a661828c16330eb39469d8bf37c5c4146102574913c431c518a51e44ec4ec8725c30c518912856732ced)))
(br 112
(br 95
(k 9 15 0x5bcb49a53222da05931c930852b422ce70a52bc31cb78e708b2bc1165a4e737cb106534a5945a4ad32215abe83a8853922ce9cb3a508ce9912546d0c5afa356b4ac65f4a9afe068d9d61d6903ab3abeab60a15a42845690a0af2c450afa2fa9cace0ceab6c398b1b515a37d7f18759d651c90df10a0de5789c8db2b42b4931b409f1b642b5654cbf922b68b48ad33a0db2c56d5cc1be6d85b4852c40de36cad28431eb492ab7b5a17f56cb596318f036942468ad0b3b1e5f4a537c2940b3b66c39632b4df5942dcb38674bc8da588ad0af25431c31cdb12a508ad9692cad2833a2caf25ac36c58cb1142b49be428c59731732945cd7d04294236a2e6ce94a2b5794e599017d18eb9b9acc92a2e62542d625436b925a4ccafe1691d5870755dc2d6cc91a3321bc5b8b99b642b3a142147654cc857b3abf8b18dd0a168c57b0e0b724c214a11ce2bd8b0d316658c57aee5f4ad5741d646dbf0ed0eb14e6db1622cb38b18c396354c2aca314d4cc8d83991b1871914ccc3065191674eb0db31d7328430c2b6998c3061a66b39631bc5295e1792c6cf8bf96f31e5dd9108505d1d45f4a695315358d910db0bbac654d912b4a11ab2de4fcb1ace658538c32663665cca993322c2a64cc5d15a2660f675ae6c784cc5d16733eb9afa17d58cb497f17356c2fa85ace0ea254c31bc6ac5cd3f13367d4739ca9)
(br 105
(k 8 12 0xb38cfa8ec995e3160db5e59316b5cd3f058b262b57918f595990a11b42ce63d69254850be9620f526c2fa6195abeafa4daf259d650c79ce598af2c46dacec5ad22cab5858af25f4a11b45ac284c5ad20c3165792fa142594b3b1e2cab5836d6528587044ab62c6c88c79e559d7d2f258b326f85886f8b9b1ecc8c7969255390b9afa6441621ea5985acc32845f4ad7046d19f16d2dc3d57d06f2b427411eb495a6d8956b56f0b4b3a2d25dc375952fae485ccdb33a33a374f29c159d990be8b72d6b38b2885085284db2b55d)
(k 9 15 0x14612a4bc9d0569462fe1167594227458c954e439c1b617d61ca31b4a109d9364e822c750b294208b30e58d7d39c6d2c42c66d8a31650b22ac2fa369ce58b326f85a49512f27428424c6d169255391690b15f4b59be5783a4af0ab28c4885cca333e0e961cdf0dd1d21d43a4951675acaf2855d06d89f2ce508df0a39be7382b43285b92ab395e1d697952051b0e58c6b4f50a93ac28cdf2841ad3d4a36ac0dd36ca31d6b28b98548952dc5cd472d657ade16f10a1cc5a4af254368598ccaca2bca506d0af169214952745481b6d68955a46b5995fc2557d1692fab3859c1e4559b636af2644f50db0c9ad26645a4951cc3224a90a12a1eabca720b58db7359957439a5f495095644a95cc2ca3a8b2b322ce594a5045b262145a4df1ad36d691732ceb28a52fa9c8da2d2326b39392542dc6d96b57459c97952ce9420da5a46755d15d6545bd7d3223222a6ce9992746645959d29428c578b98a31165082849530c52ace057ace4bc4fcb18a31634bc64567285732a4dd31c2a42c854a621ce4c59f1660b2438c894214a152988b308517d31e5495d284a305589f94237d992de0ad28442aba27e5e437c8db1e13628e988dd166bf88d86ac63d9f5cd3f13f37ca10bf942142b9ac62d25f4988b32f216655ade549b619d2844cc27c3f8a30a115657b2633a39c559becc8c985597d13a6ac50a662e667cc70a12769f8508b12bc5f450ac65482a49f9563742e69f8df1730ea578c72c650aba0e0aba5089f85f4c7942b18af2a56f59ccb)))
(br 110
(br 97
(k 9 14 0xb984f84e4b28de27ca133abf84f8665690954e4204be9be5bc2056d057ac65bd712c59f06d2ba1ce5ccb2b165f8162b2b0e2cab78578e70e0afa65462d71139665730588a17057f2dab1a5e2da1bead8ccac60e09d31beccac633e19d5fcdf56ca10508c3ac65ccbbb32b28e4ae2163284b89655bd9104ec5cdb158d71061d7f56cb797104e48b2c4528645d5255635f4276382be8d232a5f45f5392840c22557d32a67499574194b78ad1b1142ae8a52e2b29d210e1b4b884395a1d21b4970fa32a5f4950b58db1b40d6458369652bc6509c95e4a8458638b758c6126406b37c8b12e2b46fa760612b4f506132ca30972de4a8bb0bb05db0e4f96f1be5090208179428427cbb2542549909c8bb28440b224682fa57ac634c4cc4cc6d25c1bc61d6b06d51cdf04b89d98722cdf028d7d37d631a64084b8a68972bc9509502fa9cb0e2a8af4bc6f9762fa322b98cb0db59457ade588356be9026541be408996646745dd9932a09790237c7a9be25c398cb0db4e59d66408158cdf1a75bdc15f4b10674b15f46748125433e4a832c509be1423d56f20467c4bc811beccb224e8b18be92a2c6b884a878ae2c389d1712bc2bc25ca12e25959929567)
(k 9 16 0x32c2bcd32c41962ca699622fd910ab0b1052ae22fd3332c51c5b9a6b3825d8f0a113a1025c4f55bc5cc284a713a0a158c9b16329a2cace8b1ace52965664c897d33a326284811731a658c67cab0812c656ace7a98e17f644c396f167294a905c4eb5bcb116b16b27c5ad6f0b2b0e2ca12a5c4548b3b32b994a97858d2f13e2c62ca58c25d671429785193e52b1e5d84095d0b89632de52ace2c4548a685d14a58ca132c5cc4e82644e9d61525290a32cbf36c09f2ecdb16f0a13161934fc2656f59c4fcb7b226989b2dc1634bc285910a15bc10228cb719f2ac4face7a98e1b62a4518a10bb136589960a15f4b68978beace6385b4be86fb32b39960b398e37d99176b294a0a92ca5297e8586d858942162b38102b19d226634e6cc136409beb18cf89f5dc33eb48c89d6b99620811521d21022a4a126d634bc16eb1ace5d854cb98a997362ceb0ae936b197e17d1422a416367d69027d73254b72c4bb2bce7))
(br 116
(k 8 15 0x758458b308536cbf04e4a112e5d8738812766f9861712141b44a9420952c64d83a9867382ce535912545f48904aafa9c95e1ce4e442aca698594db03eaca0ea2545796f5ccc331c1844381e51d15e5f8588a10509022ced98b2ac654ce70ee2fa5c53b22cdf06f86faca509460811bcaf30c0c39632841b57930c6dae609c9421632855d30d6531c57415b644b293939c499360bf5747784e481081594df1731732856f12a618204b70b192a6185b92616e4c95e6995a1421713c40626f9422e64b8af30c2f25c4db2fca5)
(k 9 16 0x1f4b189d2ec429ce5bccb1861672a643865d635c454d47055a6654cad96f28e8b85991a06f274274810ad93abe90251c5f4a3840ab6459ce15e15a4597d30eb396f2d65d49d2ac1d417f59c9d204971710815f433e2cec3b32b58cfa8e469862ec13ab591731cdf16327e3ac25ec9863ade0e628c639be558518d693a0fa30c7309d102102639be0e64a840879214a1023c9d164b885cd6930e2b658ce72542fe4a9565d837c8112a0955a4b298e5c4264619764b9b608132c04590eb399626c578b3176738c70ce8ce8c70a96e56719d5d4df30c2543d4254e70b788f3d4c30bb9ce4c81d45198657ace2fcd30b397334c33e2b6c38b18d3b0e7a97537c23c1d4d32bcc305bc7d03795215a409be6180f515ab39be61ae2658bf89f92608b21cb88eb63c63cba8ba92a59cd309f8bcaea67ccb51c1631f440996254bb1471965f859c812f21b43e82e26f8d3204ad12661818730cdf176409630ad9872c661859c8b32c750ad2ce698ce86995a3684d92abe9ce589e21422e2122284bb13b17eae9b60bb5cc142c8837ace6f86e4df39cc302ba6da622ee70567142be89886ac872ba2ee5d9b959d6d0a15d459c50975644bc85085fc851772844c573574bc8b3aeacc8428b39e210a184a11670ae946988a51e57132c25c284df0758df2fe6d9ce2deb986f8e72ec13614a1b5214eb5ccdb1730759b621d6316326c30e5fcdf30c63c6faa67397e5485686d8409461e4cb31ced))))))
(br 120
(br 115
(br 98
(k 9 15 0xc297119529cbc8bb9672a615324d7904095709358cc316315e4fc4094ecab662f61a62ce45854aeabc8a7061ace99a8e08b2a4baaf657a8e102b3b2a34c655630438ba8ea548c79622ea2c4c30d561579064d9558c6558f17351ca70a908763c5c454aea186a38b39952a663c810ad1752042bd9f65ca999532634d471472f664cb1ae2142614368a915331e362ba90219632ea397b5c5b32c4df0bf575691630eb2fc30d673b455c2ce2a6ba9be408caa722cebd8ba97932a2e86a8bd8935c42cea69521be2e8951671675c4ba9022a6aeb4229a45c6f88baae2f2a98a995b4cc33e6facec78538df1a61be61818654af26557b0698bf5ed5d08b2ba54d3313ea3810e9face13616722c3c9860c35d4eb2fc979dacd86a995061a5ebd858c40b2a9c8758a99362e8b89850499630ba5fb5a17ecf829abd9862cc4f8810bab38b385dac60c33ad534bda11630589a60af2c4b4926cf9bb1851635b4b4b5a17615326c8b15e3acbf1534bc32aab9535d427d6763c0a99864589f2fc6b4ba92f26c37c5d897122b39dac38578cf97f163266bb90e1664d828e56c6922c22ca395261811e9990230c0d2152379165f8950ab13e0f24095e0c10976ad332ae1865786f88b0a92ec5791f58c102dc97712a6990eb381bc26c598af37c8106d1392b4156408971d4c306f254e9057b2a15b09b58ce90409a6cf9be33e998c397f29a17f37c58c369d2ad8e097155cc319f1571e422ccf8dabc86f8598a91be998af0971a615b2d24095e1022fc67cb19be61c58c2595e5fc8b30d672c428e618654af30eb397308b90e3ac578498579626185d94eb1a5e3623565fc30d671b1255ad076b5654858dcd5c418637dcd2e2b48b395b1675c5955d57d)
(br 106
(k 8 11 0x6f8b39874ccb189984f88b244539964f93e4a89a94e1f429c8d1325d8bb98f3041bd852ea0e64a9420e624c996453f59c2557513f5a45e5632ba43861d3d16313f59c8705d90eba8fa5985c499822c931914d4b30b312a5d9ea51cb10930930d329cae92a12616224cab22c254bb0508508951ac6f11a264264932cc26a599730952eca389327caf16308b27e2ae4a8498ed4f422cbf0459da24c992cc22ccb0c393226a4a8ae9265d86444a9711714d5570d32f2ad84d4df54c33ec8ac632624d692c49b)
(k 9 21 0xaf0ae9d62b4a904cd672b42b654856ca93b4a3a7a03a95a4582a43a95a508911325f8a3822cbd9021d4b1afa7498613615ab18b88bd86155b15b5d5914d455d4702f6de9165d5475a42bc548ad874d9f51c8b5f42cecb9532fa32e2e2ab8b3aa6408645752faadb0e1915c45fcd3afa4cd6330c2ae16761d352ea6198f0bf2eabe82e2cb986b196658859c81026c8d4d4b18569025881f4b12a4bb04cc5753d2342fc13e5090e59c751791694f4b38fa2ae3bc43986608618ba837d7558c2055721c2667a822c81045902768bbaba4386f986b386183c8618ea458912fcad13f0eb23eb1851d3f2ae58c2e6c89d6bc8408bf116618bf95319f59cc98458810ad54c51c66d531f422c56b26ba830d672cc9f85a455cbf9675f4810430912cd8f063d911675f4812a56337c1635f59f0152b19d6c79532eec8830c8b27eb3a66589960999027a8af186166116272409860b32044998f26d3d08105f4df204a39867482049b1222bc9503384588137ca1037d4722c5e49306f9163795a29c63cb18990f22042e93d322b8ab65dcb1b0a5e463d691632b655d7d12a4688b8b315713556cdf29a1beb19791b45f42b69a845afa6f837c37ac629ca9845ab6c794d1715e47526c16345c6f88b23416937cc39021028b8ea1361be9a8b393522c4986f86f95a4098614e22eb192a2f80df4d456c8b26c750992546909311f54c55d352d22aebe8c31cc3bc4d42a6458ea2ae409360c9aa655cb19363688512a43849854d7517556cb99674d430aa98ad9572ce9a98f20454c9528e48826461ca747c61c950a71634ccb48b889518f28ec2b2a322bca7e7582044f475284428265852d24a8205630855a4a72bcb104588f10e2343bd9f30c4f4eb304d3)))
(br 118
(k 9 15 0x25e2954931c27c63aae6189e92f2e65d82666191610e598bb0b314247cab93609331c5d94a5f88f83493e22447ca48a488523e8b851a5e1464f94a0428a50a52843d97e142214b354c13e5ccbf51c11a59a767584783493e25c5f82349b0a7136528b35245f4ba97922c97a663ac9f2ea5bd7316b1494bc5cd7761c10e0d22191626cbb8b58eb0975ec9993ec0840851ceb27c5daae2ae5cd632840b24585f4bb4bd3b30ccd18709f31c6286285289f5d4b194630e5d80a361d753360d395227d7518722d81284336ba8568a961d571672c62c6c88568b30df89b2b63595237e2cead8c528d874ecc3054c9b2645d4ab14727e58ca510e30e55c2854930cbf37c0a312e2841bcc159c5f8cd30c15a28c628b699aa396b27c2ac2b4bf2eabb82b4c305185f91661ace0bf13e6198f19531ea9aea2662ac618d6a8e27e9d8ab96f54c305773357309108b079146ba98a13e09f30c599d628c1e4c707b10e30c8b3341beba88b1362ea22c872b45cc21d6b1714ed3f04690e30c3ac25ca9aae4f85994610e17ea98c322c27cc73059b0910c31634ec5c41be619021024daa6568619750c358ccd644cb)
(br 106
(br 185
(k 8 12 0x5acaf05784594a5892f17e25e5792615eb5a16b587313e30ea98af0a519f5ad2f0af19361d772acc705395e1ea33459caf2ac244578ab5ac14e588bf24cd30bf0af17ebb93b31e15e4992f0bf5ac4f97609118e13b22c9993e29cb116b16b27c5c54733414e668499165f8458b5a8e29caf32c2d651c57b0a2f2615712de28e9a89a459420b8a6a5092e1162bc4993230a28ed69671854d4912fc34e32d9f14a2d22ceb8a8e6685bd3506eace52854d350af5dcbf64455c54ca51534d44d56b13551d7514718e5bcb18285532c64996b4bcc3)
(br 205
(k 8 13 0x2cc67c51d7b27cc30b34fc9985982cd9104327c28e4f8b38b387527c790a53357b30caf0b300d69e8cd30d7b2bc999160ab9471872ea9a8a525c16651d7b2ae579865f8b588b1ac4b9363340c9aee9e92654d5d0c99432a64d94a04d95641855a86cf80cb2ac4fad6c982ad7b50c4995e0378af17b27d3d2844f49919a2ae334a530cc7055825d3b2ccb11912bc30c59aea18e4fc2a6a49162f65797e6f8ae89a89a95d2bd0b0c592e08b42d9f10ec78c785d4c8936ab859cae98f5ec53455d7b0b159caea6a57a2e1362ba9a84db1ea982842fd7b4d4c30ab11f54c578c8986498c586082e9662c48715610e14929ccd12633e4d97e0b79662ad3113d26c6f05097e2c4df08586b1671bc67d175ecaf17b30d6b07a9160da668af0b38cd45c538ee2ea654ae9692545ecc351cd3)
(k 9 15 0x5ac3344a8b58de2d649aba16b3342e215634d476b4a11472c42c434d676145ac778d3254f50b8aee1756156b05f9265ad5d0d30d30a130caf51ccb0cb17b30c6fa7617e1822fc588254a133445caf34c34cb305d1265d851c8b2d665b1e12f58cab8698a126d5734d8f18e2ec2ccaf0ab1662fc5d94a8b82cc2445797e17634c59962c78b894a14a9d9be0b399f5c4a9b1e153156b686d33a52af20f22440a155d7130a529861160cb1a6b195729c58cbb85faae6192615e4ec1a65d5572ce2ea08d2ed6717b2eea695b2bd1718503d51759d7b2de1a6bb85fae21772857530c2c461861adea9a6ac88578978b18b19360b147c978bf0472bc9342c12612657ad629aa18a1aee5585f85ac499933d4ab11658d5310b0cd45cb58574bf5dc45c3795e5998e08b15e2ecb10a19625584d43d56b14a588b7aa627a2953b2cc2ac15e85ac62d654cb32fcdf0c88de2d20de5f93615eba837ace15e2c4912d615e25ccd05d57b322578ae95b2ce9a859cf531eb582856b12e2bccd0644af2549142c2c44d8bf54c2445792613627aa485ad3d2ce27ac79773d4668bb8aea2e0ee2546f05daf6b595e559a625e13d284f517e4ec5c4498979b35242fd6b16b4eda705792f1422ae5f9260de468508af1571425fa6a2ae0af55c792765289d922c88ab863831d2f1495dcaf5ac25ea48abae2528b5a7617e5acbba6abd81ad530af17652431c70caf2845253b5ac07955ca1292276578bb2942765aca98bb59cbaa6a0bb4bc2ed772760bf25c5daae4985ad494cc9f30d87)))
(br 133
(k 9 17 0x27c2ae4f94a2fa102bb95e2e655c57ad613315228c4fd6b2c430e6685cc8b2942949b07327c5182e69794a26c930529465cc9931c1872acb198e2c461c9f2ec1964d84994a5f831cbdace2f6b58304305330bb6ad6713b0b5ae619a28d3359d8706ac62b3e4b8499820b9b3e304972ed5727c28cb98b997d14a63ac614625cbf0970c761cb186398210e5d82ce58c813d465946b79866e84ccf503f8872045399a153204c792212a45caf0c796b05090257a2e187205632ae578429022544495eb594e26a63cbe96b1bc2c68f9161022c6578ca91755c870538952bc912c42c42ac2ad7d03996632c4a8599624b88f94e14eb599a21c0a129c4a9625791a15604a88518a539625788b24c3d407531c4a962579321670b11a724d7322ca48c396b0e917e0ad204a10a13345ac4998abb95e0cd1d22c46290215a63aae17531428cad17e3789a867cad2048f02bccd18a40840855c812c42845898a10215e518379770a331c8f2b42c48d5f437432aab939284478bf4d42bc63ad6b79866986384099627e6e8c395216d31467c458cfac617d1028faea2ec5f8205630a94fccb26cb103159302855b2ae409a60428c891a314d32045f8508c50a92fc6f58cb10b12644f95e2ea1360831dcc39767485f4c39165187495e057b0a20425ca931422c518bb61cb11531465f861ca30b158cb38bf31ca51631630bf16254ade16f674af17d2d65d4b78b795ec081465688d14ab7846ad6a48b1a7617b66c589910b114a32acd8588a55f454aea0a920c1bdaf58c204102508409626e85f4813141624095a69aae26a5f4644b396b13e2bd8105e4b8af65886cd716442c5750a92f69eaae2ce2ce9a8685712045297d4ed8730cdf)
(br 97
(br 105
(k 9 16 0x2921751624082ce334810932c42048d6457155c2fc608ba97b0771952845face19b55d6f2c53506face18a2b4b195e5242de1025799a0812bc284df59c2b4bf55d7d033455cb12345f88711e2657d15b14e21c59c5c557292478645572ce56caf0b39ea15d334c897555da12c656c23d6710e28cf50af2c6b98e0aae19aa4afa408608ad058902578bf0c3ab617d56cb10bf0812b42b4b155cef24c23421c5f94d2e60a6b22ab9421c12845fab659cb10b110e60a6abb81622b58724cab8204ad2ae0752b49302fc58926c3849aae0b9a9ac3957204a13bc2b455c811626f84386f0dd0992aed0902b7aa61ea52467c162c397517367da71775ecef0ef55c27a7a8ba93d0a7335492aeb785384d88b13221ca10d39164997e30e5ec5ec5ecb13bc5ed690812345ecc72bc0cfaee5ec812bc1022644695eab8bf1cd6b0bf33e2f603497e45b3e5bc22cdf17b3bc12ebd96f5cca105cd7b3bc5ec812bc10210eb398a1025685684091e669ea0c5b3e5d458afa1a95f4ba8bf16f4f57b55d47)
(br 110
(k 9 17 0x12e59c14a668b3850b22294a396258caf055ca515e589be15e978bf07907d2d624c2a8790438aa578668af234a118a0e25684685dace11a509820f20f20fa194195352bc114c11ac5393226624c2ec4b824c971463cb0e1872f6b38a6ae652420c5c47d19a1c424c7955caf2949f07492e1421ea28c1a4cd4cc528c513d1d24984987494a5d93e58c6fc5ed7f17f58c09327d6b19f2e64edd73660de2941ad6b6fc37ebdb36c384d5672b658d170b599f1c35fd7b2e6a395e2ce4f4be8d22cea39423145689e8a32341472b69ab3e17151cb58a395b4d57b2c456cb88588a32bca494a0deb184c81a4a10a15ac628ad1327482bcc0ad64ec644b89814d4b10588de9eb0e6f8568579325f9161d21352d65f4e90b8a6a3e84d4b89d21734d47d0d6b38caa7a5089a94d2fa3c87a99a146114499321d256811635ace28c2c6b9a5e524a531c1461ea63a5e16728c6f0b39466f86f8998ce8f517b3229d9beb38ce949276bf837ac645810663a5e065ade5188b1bc54c978978de4b8758668a34ccab8c51764fb5613b28c4b8ab822cb89d29d825d5764417d3a53b322519be27a27ad389ab225cd6f059c971712fa639ea14e2ec4bae62d6a4a5e0d60d208b1761a94224ce90c7176978a30f533453418e568569467a8931e49f61c81)
(k 9 14 0x17507a93ec3811a518b595e22d8717e1162bd7312c55c535730832bc6945acad9533d4a6b0e408b98418bdae6574af2ae4cd4705daae1775e54914d1a41b41794d28417ebb95e5280b9946409425882d2778bb99b2e65796f2c47d0b78b10faba8a387d4f45f9521475a4b783bca115e2cd91235532e25dca69950ae8812ea50a8e11e25c5dc9f0a1182a391a08f204b114710228451c4091abe82cd710ca2925c4a11025299a11661c47897054d7f2de35e2f66ad7f17d5bd475d4cb0692fc30e508a54bcc53ac11e588931321025c49a94208f2c45e4408c08beaf2a48d482f5c4524b9ac629a9a9423a82655716b16620461cb9ac6508b595e5683a8ba96b0a15c48103b8af20450afa2ae28457a8e66825c5d8ab9631dc9b03b9462ed7715e5284f8c3a762ee51c5295e13b1b92bc815f4c53a42ecab8ab8bb61c5245d9160be916c3a761a726d6317f2bc4ec518c8a7a13b3229e8cd8ab28c8b1633a4276c88a515b30255c56c5089f5ad3d0a12fa2fa9d85d94a74b0e19622cbf0518ad8aba8e5ac751bcaf0cd8c2b72a382056f28ea98438a50eab58408b5a922a57d5d4ad050ad62ce548b597e0548de57a8e15e2c62bc2a5751bc5d56b0ba8dec38ea157276748749162ea58d6916b61c810379023722ce9db7a17eb1845875102c38b8aeabe8748378beb0e9d8cd98759c2bcbf294c50a396b1474ed7b0f51691475f53b67c5acb784ed912fa66c4d56f59c5a48b10266d9f2de37a2d2cd97d17d5ad7b51caf17d3224d5570caa6a5c426ab7aa619667c32c57ade3225c5570aba8ebdb3617b30aa399d5a4734b5afaba8295532765ad633229a9712a61712edbf3365f46a56b0a134ec0826c6f1025f4604645532e22f6b5a6a7a85add71176cc3725ed6b2aedf99b2bc34ead869d5b5ac2a49a97d34e204bb4ed872c4df)))
(k 7 12 0x61cab8af2ecef0508be2e24085095323e2f2a698f2a6c8aae4d8b78bf58c24c47d691cc126c786456f55c870b1a3e322604b697955c9109a94759c1bc4094763c5b461d675340de2059b09529a3189355c67c61c8d2d2b58d9837b1e2d249ac6579a6163136c38c397e1665a461d535d45d4b49a608d1475a4d30d358c5195e17515734c5f9361350c5204d32bd9b11f11f63c31cf50c790257863855c9b0dd59cd34d42fca5644df))))))
(br 115
(br 180
(br 111
(k 9 17 0xbe9631935fca9822cbfac60bfa765c4ca98a18a508618bb1a65c8ca9ba4082c64098a2b4274579751a65c8b19babeace1b319367d670b90cb314204d303748159cbb58d8f0cb0cb172a98b393b31459d710adb22b284d864c1dc43b3eb38d98ccb26ad9a61a62eac9aa617520410a2bc8159c64d31064c8142d9f58d8f0a197b102458e1a3e65c5d986116142409a6b395b0812f22166cccface30a59d8f58c3d42ceb88a9315755f40ba936adb3e116b3822c5f11e204548970e6b3b3e5fc30a6b4a119f332df8812e22a57b30c26c40b2617564d5351cb109d9862ce1c22e4589a62cd8f06e8e12f62a436645afe61a8e9e85d8c31173661c2c7847c61cbdab658d7d30c8b15b1b331eb1952070afab396316363cb318f18f2b6c3aa60751ba2f60da5898a2f6bf98618a54ca951cbf09b1860fa32c9d07f2ec5c45490a18613a378850d32ea0da4e85d27e4d84d8a18c7aa6438439862ea0ba5d5631634fc752a459c51d9331658c58c21d672a6c78b1afe2a6c38a19632ce9f814454936ad830d672faba8438a99361cc61cc328481033eb18d31fc4087326c2e2b191e0e611e7590a1711d44286d25c25c368698fe214a12c4c503997e10a5984b8a390a588c287a87d2c49d354db)
(k 9 16 0xc796615a314bf1821265d8628e12ce6997d0a98d312f64d470eb1a6c784bcc56542c6b3afa2c62cec783ad8f54ca38164c517634d9504996763ca9947354b16142ec15e1265d962284d51a60d317e429c20af354c116305d162b38db9935d4c566427e26c759620b190e3781a52f24c1cc4d8871742c6be98f13f51cb13142c42e6378b728e5f9c25489f8db1760c7ae651d3f0c55eca917d19f5dd630eb1654fc5dd6316367d9918f61436e9f859ac63ac15e26c8112a2c66e82e9aa5d89f8eb1765f84b858cb298a758a19632ecdb61c5dcc3867d8719f5dd6328e6989f99313f1aa36d4318a2bc5f8971529f8ba9d61d66d86d98f2ed730614b992a36d4734c64c5dd7d3664ec4ecdb0b98d9b0e5d8db4bc3a6c9b1eb1b2a538a38c08548de1525b82f2df9974bc28ec0aceca95e2ce0dd6552f2ec56cb38a395b25c15ebcaf61a65db3e17932e16e16ecbb56a99731bf0c0a5e2bd971b71b6b9a8e28e28ee19735fc0315792a52f51c51d7f5ec2fc2a5755dceb069571614c59970bb276bf8d78d9b6e62c62d9f5f4176b38dbaea2fd770bf83152f6dcd799f5f4a98cfaeebc859c162dba3e5d8b996767c2eca916734c59caf6556309d0cd977384d31b32eec882540b14bd6525ceb6dc2049e8bd8be8b7366b29620b996ebd92a081594db2ec25ebd85f84995e19c3ac8b384a90e99b30b75cc382478dd17e16262ac65784bcc52ec2c46286295e2ce8f9a69cb0e61858c5dcbe89330cc995e17b5f4c995b18715e30d670b10b2a5e102c786dafa64c36c618af59cdd0db355632ec61c102358bb0fe0b69622b44a97230d1f59c0932e59354c5d42ecc7ace29a15e63d9334acfac669a2e0d30af30c9fb862eeb99930ad9533acbd96727e5ccbf1731860c351cd32fa2fd9f0c317b51c5dcd34f430c7583ad734fc0f2628a134c374c136d5d))
(br 195
(br 110
(k 8 14 0xdb2644f8d62c68f9d624c1ac9b2fc1bea994325e05d2ca6d9d62ac26c933141262dcab1332fcaf0979d617e27cdb0a92acc106dac650cb995d0b6a861022ca409be58ac62fc10253a5e4d84d9264cc4bc27ce91b659c7d099858ac6cf8588a16444cd6727a7a84f97f1262ca1062556717e05922c932344cc4596e5797612f2ec0fa5d9b613936c9d09308d5f4af13d2ce36c1b65d97b4bc970352b184eaf6979763042e6ae9913025784bd7b25c9509795725c19cbb2041912758116718a9c816225afa09617646a6a2dc2cad98c524caf19113a2c42bcc5a7a2ba4e4a68973a42bcadace58c24c35976bf83a4bb47c8b00c25690217b2ca9a845afa508993a49e84687706143bba66ccb8ace1853026456717b5c46cd652a69a91608b322b28ab0bb26c4e897204b137cc3)
(br 109
(k 8 14 0xc537c9f850cdf13e594bb0bf9b92ed63018a6f92e219ab0be8a14e44d56515712f59db92ec1be594b10671be305b958cad2b49112e2641066f94225409d3bd392ca628c106e4ad14e2746f26a479a66186e4c5152176b184b8bb30437c16e6a8429763045d13e182b29223220df2b450aca61a3a0df2844d49d92e2dc2a66f93f06f8966986f8d330c11e6987f58cc5053a7e12e314a99be1421be4b9865884c8d502e9652841fd7d2c44ec9f2ecf50ef0539a62ae6192e1a63f869a7e58c244548218a99a6588359661625f813a35966122589aa17f55c67c8587f1a76b5630bfb5ab28d29ad56c56cbfaea10b32e1fca154cc537c9b0a11352ecae85085098217e4f810ca1644284608ba548608618a137cb10b195b2ba3825e4ae981594a10a110210a3cb4a1635942a56d2ae2caa9b72142153285751532c6dc9652ba2e8548b18b19be2e840aca5757d314eb)
(br 105
(k 9 15 0x15d1c223e574b91860c50c5284284b947d39046a722e44d55d2bc31ec88c8b2609964430ce16043855d25456c645810a764c6faea0abb325098106f96528575063d792e26f91a2b65941c2cfaae08137d635f415a2cc4a9c20fe1bc6049c8bb1be2f9721be2dc244bb58c5942844aa6a08b37d7d16e618214810e1254254c52bd6702b64b8bb26d351532e25942044ab8a56cb296737cc98ab95b4e42b44ab029a9720af2e4b709b02f88137c2ed670f26c41dec2a7215a2ce4ab025cb1e2a60da6145e4b2a6a6f82b6c7942142142459be14242b0270b22588b2870ace31e38424c9b16eb18458e12ba1a8458b29773bc5b89a89516e5f59505dac6062a728face2c6ae8ee6186f89c8df26a2dcc30ad1be4d84d8df63d530b707913910a6059134a99858c811262dcc30c88b39712cad8939204df048981644990850c325449881093264a10368970ef1e44098623e4c8df5f4b93a433217226d8137c478ef05c9aa1724c84695a3046e4c89621c2618de0792ba5c85dc29d8f2e53913931e7089c9624085d93915345c1d4990ef31e458c7942574930bb8d8b1eb19532dd3d)
(br 106
(k 8 15 0x254af04192a4b89304b9934fc2ea4a8c993e999560d283c9264d4af2145945d5572ce1624bc3c8c5ace5c876a7626c972cc5ccb18558af59c58d3d57434a3844d97e64c2bc970af32632625d332ac34a378932bc3e90a26a25ec592e15e9d8e108558c1624b9365989e9630a159d5d22c18f214b915e26c26a5984d4cc966509621576cc63c59ac615d42d532fcdf0b192204d8df11658b222fd35191122768488b12dc3b4b28998b32fc15e5face4f44a8b723411a4589f24cbb)
(br 97
(k 9 15 0x11623459cb915207d11a5c85cafa14d2a646b229a8d39391716442e5651a72ca2e49cafa409622fa11a5497e17e08311f22cbf2a4ed07d13517d204b11321161991f43a902508508ed1711b9594a98a99b31bc8b0605650751029c9162bd7d0adaf61425f539081595352b4e902c55b37c37c9d0bf0934bca90be8d092a20473d5d15d5dde10caafa35ad2b322ea08b2fc979da2c42c4812a57b12f0eb6043a45faba2ce58c205b337c17d3a4812ed6505792617d58cb10dc9651e4be84588116e58ace1672ec2c5634bc06520458916176488be95e2fa1d4970af1e4e94e4c509a91e17e5481bc674cc5f49e93d2043688b2845f48d0a727a24ca913925e4e84d5c32c6ae8ae86f25422c549621221664e8b1152255812bc25422c5885fa7a4bca93ac28415764450a6a2348b08b2c426a2fc3a4a103aa6a2343696245afa06f2b65f93d2a415322c22c26da75f4ad122408be93d059850916be88159c9d37ce1)
(k 9 14 0x176b18a99162a6083156469725482349b1d62bcb309f08522c59cb1855ae624c5995e15e58ca9aba13610b2c44d55322c244244ad2ccdf08b15d2ce14d42d632e60b358cb3b6637875a6a26a5581bd63266be859845aa62acb72a4e12fc0b7535390b196d4bca90a95d4b88b19395742f25dac6979651655d44bd530af0af22d670b3a9a58cb286faa6748758ab8a6af64b8bd8a68ba3b4a90af4e46cd651e5b90911331e44c8599432e25cc1322dcbb58d2f09925e4a85f85dac64cd9f15b2f25c45cd5d05dae626d6504d97613659ac60bb204204b31332ac6049916e5c8c784f8a22ca144b72bce96940ba594bb06fb3e58858d2f2543ac58c930eb4cc3ad532fc2a64b8df1561265d9655d42bc4584bcb915e5dace508ab8d692f2ea1ea2bd672cc1626f8b319f0932ccaf12f3ac4d8a1204204e908126423e2e926132b384c97e34e5ec952ed631571715d415297ac61be2ed6704ca5e75a860bf56c2e44e4af59d335f4c5))))))
(br 185
(br 153
(k 8 12 0x19163c9f81a95346eb1ecf82e58f2eec8ada0c8a7e1763229c9932bd8f56cb106fdb15dc16ebba9a1cf5dd9128e15b0dd1c2b1b220e1322d29392bd8f0ed17724c385350b90833842e4bb07092657b1e30d9f0b1b1eba97e1930ab67d8f18f5dc16e2fd771baae81725d8579a61165fb1eb19d212a9a8811662f66bd470cf9395dc2edaf5f4724c9869a72c784e57d32251c4e58f2e4af04bb1e0dd2ec2e4c10c78f265b3e28e2cc0c52ad93272c78589765793e3169f851c1e57731e708bb14708d63caf0ab16333e63ccb2e44d45783993a51cc32fd67)
(k 9 17 0x6041625d57f04aaea274bf3ac2ca8f8d325c3227595e2ca5d89c8be9671395dc6ccbeafe578ba8be95e5483224a8b147c69ccfa5e2fa5957f2ec4bcdb58c604b38628d317f56d7b17b2ce5d8bf91f0c52bceb05f49c8db67cbb0e932218a5d95e1b6d2ac612a2b434cb917b34a4e432d7d3145f42fc57b2270aae1a51676044eaf615e0732bc67c9d6042bc9755c6456316717b322b18bdaae594bb3743ac578c512a5d8bf0c9b0a578c799f5f431e759b6b18ba8db34c34ab2a7e0eb58c58caf33e1d69f9ba0af58c758b19a65d463d9f1a54fd4d0b18e0a9a589711391966d8bb8e0b660bf2bc9f8d36fc374db6442a46e5c919f6057555ca76540bb4bc2ed67314608e917e34a644d516327e2eaab8b197e17e1ded996367c58d2f29c2c44d47581ccf51913acb132c74851c733162ae63cca95e1956cd630cf9624bc58d675f4a98589d6628508ad1572a658ca9054b1e4fc2c59f32c4fc57ace3a43a46046153f2c4d325e708b38af13518f26adcb2615e4d4c9b220bf234bb0b2a5ed29aa4589f8d306553f2c648932322759b61573bc1572c4931575f59f0e90d33bd9114723eba857ace28e1672a46295e58c314eb2fc3bcdb0bb06d976b1a5e61af20c12dc0c358d9f5f455d3516327e2bc354d58c109534c6ea6a1a95ec3755711f58d7d59c03792a12a4c97206f5f426a489162c66195a698619821632ee0995dcd309f2bd7d31416312a6195e1632bcbb374e90cf8d5a7e30c972c62ec698dd1d66daba14d31e1952ce19f58d4d4bc17eb1b1edc9352ee5d82fc4b84f97662822cbf2cc0b913e5d97e65865867c9724425cc336d570db0db17e3989f05998abd86082cc970e6488b92ea59ccb4fc166628a90bf98f3042a44e8e79425f85f98f27e629b60a136d913aced))
(br 200
(br 110
(k 8 16 0x16259c50cb39761165f9be2861525091f0b10b12a41426589b2042b4bf37d6305daae13613658ac628624caf0af2fd17032d6313f56c234af2c42c65d8509c211a57ace2ce11a578eb2fd330eb05091f0db11f204b158cbb05f91f3ac5d9162ae2ce9791f25c1e412aca9421630de4a88b16e5884a9325781b44d45ed7d56c47d632ce5c4a99651b45ec03bacedf9972b62cafa469165882c67495a13a136ad9630ad13645962408b385c42b645b2a9a9621990b1b2a3a55b5f4b896505559c812843a49937cc3)
(br 106
(k 7 12 0xccaae58c2bcd28a10f2b8b262aea98cfac645863ca9b321b6b89321352444c97604aaae58ca705b94e5db2a16764c2ce56c975ec2bc2fe5981e4b32bc5c42cc69a6a5c92e33e36d9355cb18ab84a84a92223434cb94d4b18db2ed170488b92ec2845c8bb25ced0613321324e85c458d850614d4b32847242f24e86d10acc82f22e885124164614bc8ba21599284b10a110a5c85d84f8b12e420cbf2442e29e8bf234df)
(br 112
(k 8 11 0x302578244b30ad16654c8b37c1167590a22e4cc951632fa37d634c42626faa6262262b1a66266cf8b18469665695215e1d5332b44a95b2bd8113318155c9d0eb0579d6ad95e2dc2bd7d0af6556305fac69982c6beb2a126bcaae548284274a1162458dabe858d7d2a40ca2848b0ca97f284af0509624ea6a2ca0a122c4eace409be6182ce9a8812741024e90a2625e461855cbeac65faf22ae58d953ac58cb385f8f22c5331332f29f95211609d116b390e10217d2a4bf58c2a53d185152142275352c4df32c21456c4cc42b1e1950ab63cbeace56d9f1952f2abb023861532ca5f4b122c53b2633e0ad136588de08d2c57d05ecc9916b395319f56c2b6caaae9a863d850e95f48137cd3)
(k 9 15 0x2c66185084082bc312ae5ec8b1022facc8922a48d0af2c62a47502b44d8a15fc58cbd8a90a156c205572357d08154c9d30cdf04c4810ea6f97908509f89a548f21d606f16329cb32b60fe2a6adace6f93f054ace9983f93322e2ce6f976469961862ec05d92a579394cc47c5786d30c4cc2ce55cb192a619426981164fc9b15e0992bd3334c55cc08c095e08134d3930cad0288d31d41636149b1865085090a0911d42bc8508b30cbf0ad9362fc26cb315b17e6d85889b10e264bb04893934c4d9021995c456d531575943782c56707510238230aae2b6b1afa0ea204bfa6a6195a6f9d21221422443c82056321ccb1520eb2a4bf0671162b64682343527437c46ac61e42ec0c24582cedc8c240822935244184409526f95a619da1760ad234a915708d10e5482a4438913b43a4810812c41da548b12756330c5793f06195331ec29710ad4d454aea0489be5889985d2fc3ac1dab392e3c8588bba66186b384389997e7684f8b10b12ce599be4e84c48109aa661be5893a13a76aea16363c534b8a669f9962da5c4bd830cb110eb393f1352e2ab8b2867d333622f6ca86148d0992bc26a46b3e8b8274df30d670b393f6144a97158da90a9ada0bd99b37d350d89be6057d19723ea9ace0f2b884088fafa342102bea722dd6370c2c60852c55729c5f425c5793959cb884aa9a54d332da5e4beaae5c455c2ed9f59c162abaf6302b282bd6758d170c286f4f454c1b55707759c2cc378488dab196221c5945944e57d1425883690e409bec78539b10bd9772a6e481442e92ac0a665e44d4df5d423e1d22c4be9be408951571be47cb385d92aca88f8df2646046145ece919f17d6c56763c63cc0aee99863d355e55b34cb9))))
(br 177
(k 9 14 0x2661a547cd31333043a49788bb26326375952bc7311f15e08b266b397e17e6e82cda715e61a5e2fc62cbfaea13330c578b359cc513317f5d417e99ace658ca8bf9866d9520c359c0c530d2f3ac2fc9d0ab98611f30c30cbf1672f265b3e4582ce9989796745c42d793142fe3a40dacf962629860b3916619ba5788f98f1b669a720e947c4ccb10b123e2fccb08fb3e6184d8164991a72a41948121c264409d2284811326c42e44d9da2722a59502e952bca5e26645c6192a62824d9f0a720423e5892f2ce25e59c8130c2fd333744bc3b58f1ba1ba6186186eb2a589b65d8c29af08597734e5f85fb5217ebcb3e1a70932fcbb0bf2bd7f0dd36c1a62fc33e698c52bd771ba15ebf86dc2a59f2ed1f59d5d0812fe2a411630cad15e1025d861952b3847c47d39152b39723742ec59c568c32742ce56856d7f30c096e9869a16cf91662cc79a76c463d751d33c2cf83747aacecc862a724086293116734e6186e88d67ca92c42744d88b0c30c345ca108b1864c87096626234e618b32c435eb397f08595ac799f2a4bf05095209d2042049b04dafe5484d932628ca85d95b5fcc79626d870432acf96742c59cc598563c382b3b4ee98cf9a75e426c8fafe08b332bf86c48163d5b3a4df)
(br 153
(k 7 12 0xaeb561620d8aeed5abacf827d8b1812f618f31463cd309caba61b565782e50b13963c6197e1b3356438d5aee1725ecd595e30daf1c22e4ab0b93049727ca909d2fc2e4c132c30427cf52ec66422c9d17625c609861762f21ea469865786195d12e0e1604af17669b3e18a0b32c42c48130c5f8cf9720b130c2a4bf16657870840962699beb3833e618549ea2bc2c4df0629862bd951771626a4b959d75)
(k 9 16 0xaf1b36fcdf2bab3af60bb62c5f8df1b926a578d58af0ed1beba9362ce0e626cdb0de9620ca8df5d5970c56ac6f5fc6acca8df0972e46091e2ce5d46f95e0579be3597ed9aae08b8ed36c67d791d2ab825e62af257845c768c11d66dada19955c6daba06d9762c5571d62bd5b0db1626f83b55b5d59305d57756c37eadaf63823d665c5d57b37cd5ace0df56c33eedb161ba76d6719b2f6df8b3af23363bc59dbf705570a917f25c5fcbb17f37c2bc2b6bd8bd97615b176cc99f76c5eccc85d95edb8edaea6face356748d5ace4586d9ab13559c9d0bc8bb59caf1af2f66089c86f91acc8e68b8afeba8ce98b19d59cbcb2a17959c102f09991b66f86fd673565f85e4cc8af37ce9705576cc1525746fa8e5ec37c2fcba9a71b719d6b46dafe75ab61da2bc1bf4e4bc97b0b12a4d8b7a11acc97537d671470ed0a39521d25d4971473046f5fc18aba8c11d2778bb05c4b167c2746fcb132eb38589393a42fee68b8b2aba8bf88d664df074895654086574374bb59c8d062b2aba95eabb86618619951650af59cbb1d61d259cdf0b385d8e937cc30d5ae20bb2bd670bcb2acc98a18159cc10df1722f613e5ecc5655750df0bb18a3bd950bb0eb6558f36d5750c2babd9770db0c99d2ae8408db37d5b06fab6ba99f0c117517537cb112a2ba2ba1dee09862640c322c66481704df04095aca9d21361be5881e5792ba6acc50ef31e6085e4a115a4e59536d57062d171861621995e4385956cc1c36fd9b30cc59be1c32bd5d55c0b92c43146fce930cdf0df5742048b9952ba57af61b36c4c08674c2b2a0625c88d37c2bc6f93211f1be5c8e118212a57a2e15e3c2664df5e425456861aee1722b51f5759f59cd3)))))))
(br 110
(br 185
(br 97
(k 9 16 0x638638971bc216ab8a3b564f8b584c96b694574be855c9f1c25ed9530aa695e1572ba5acaf1872ae4f83526549f55d0b0bb96e32a6a4bb95eb1bae0b58932648b162294bf085afab78b1828ed58cc89d55d7f03624e8f56ad7d5bdc936c61c2745fb36654bea1616e3d5530cab4eb1ade5dc24c9f02545faeedf96f2bc594a9833422ca31b63d44eca9b0e50b82bf814ab2b0e6ac5dd5b2a630e5dd6317755c334d28d293561cc08605532ee5c55765466c54d355bd1f6440932fd1f08fbae69c972de2de63824c4b97e6d8116ab825c60aaeae8ab98e2ae5d96942c9f0d3b0e9d8698df95e69c1cc334ab9162bc61cbb1874cc9f5ac13e6684f9462ae56c27d6b1260e2be83994a57824ce919a1d25f46693e63847c952fd7767c2ae67c575335ac58cb59762d64ccb1aee51c4cc9c8cd28e2ec5dc5356b0db2d67a825d330a12ec2ecc118e8584b899a726545d93acf87a8af10b2d6ab8c08cd4cc234b485b90b1dcbb6bc9f1812ca37ebe8d48d59635f4c284e963655a70d592ecd8dc86049d654d8aa612ea38af5bc5dc27c1a6c88af13a6659555c32aa9869afab78bb9711772e2d98d89775f5630ca8a542cb29b361d1f08b35630e55d1f06ad714cccb16b28e5782fa4a93ab786dac65face0af05b95eb485d93aca828454cb2a722cab38cd31c1ed5c5670a510242c295a55944e4eaa9a5db0e102524b48b28c71465a4db0a354c6157d28eb785786d8bb97d2bd390be90236c204d58af2ca5b9760a52fa4a8813344e46d8b72ce1422ca6cda514d4e5a90655a96949c94a12a1764099a29abe98e19132abe9a70815956f58d2f)
(k 9 15 0x2ac2c4cb0b3ad64bc24c14e5ad2f0a98e67b9565298e18e5f8558a734c266528294f717eb5853a5e5d8658b11672545f89d8ae96e1261565b8cb0c12ed6b28e7b8698a76442ec5acc74bcaf0bf13e162c88a9824cbf18e9785f9aa528f501ccc71ee528d313f062cb74fc730f72ec2365d89d0b13347f03dc730fe668a91764f832a9f8b6b3e3998e3ead60da8ba3145f828d2f18ac7ac618130ad398f5340a1295911910a367428d8b4bc2858f18ab28c88a51653345954d07b9913acc5aae1930632eccc94a2a4b785bc7b2ca66ac6ca83dc2fb920f762d2f0a18becf85da76b594e1954fc668cd866c9f34e758d5724534b1b3e29ab3aba6d86d8c70b79b6ae8608c72aeb58b798f0a9305331162ac6db2a8fac65388b2d6638b196e1b64bc0c26dac613eb59764cc09f59d332d66582a53318e5f94a266162538db0812acd304fa6631c4bc8f94e18eb59ea858b385488594236cc70509ee2eeb396e2ce254bf0b73a45f42dd5303a4b398e5587b95e16224c8597e1562c45f8c596e69ad60a159ccb22c2fc7585b8db2166985bdc932267c978c385fb3e37e9f8a3ade2bc97b163583dd6b3225bc5ad690b193f36c334c09ee29a42cb1b3eca8654c74bc2dc59434c5736d5d2840cd42ca39a63ac4bcc747c2d663836cb792f31d9506394a63cb586552f1954fc4f9b666a865385685594e2bc5884f8b3a8e2ce8597e2ba08b2ad6b0ae8bf5dcd318f2c6b396e28e2fceb17d30213e5acc8967284cb4cce1))
(br 195
(br 109
(k 9 15 0xc51c258c284a989f3ac65464c9305247f50c2d2a193e14a498c9936b588d95d25e63cb7aa62a65181fcbb04187f2ecb717f25e638b7abab18fa2c62dc58cbf097926638a307f54c8358c30942498aba8663817cc72a418e509460fe2fc509a64d84da762ca4bc25cb298a2dc2cab197e25e25c5b98f17e5bd5309717e5bcb10972ba4f9d61530d25b9ea4c80ee5d85d96717e31c8358c4b858d7d07f1634bca13264985d98f50c5945256331e0b126cbf34d170979424fc284c78cead6142b79a61a6498758759a662897858ade5185956f0bf31e628518bb18a97ac60c524c58ca316b17e2d65bd6527e69b1627627eb88a4ad614a19ac7ac6276b48b1adea194e0de3365ac2549e854ca16441bd6713225c773d41aa5f5a752459c52aca0508ee5d85d96f25c3d45943789728425c7aace524c71651634ec5c4f51532c63b84b92651a5e0de25c25c930f506394d2c63789728428d671633a47704b8de62afe126086638499822ba758c093a1420aa304772ec50c3d5532ce5193e15718a24c792fcc3)
(br 112
(k 8 15 0x1332fc2dd532ac54ca30b70a514e286458508bf24d0b1530a750cab04595645c979062c629ca99466383355d14e14e639d631e14e2b4604b142c266bb86a977574a98b59165b82c44995e31c5bcc796e15a12a5b8459625fa2e09514e5b84f4a72ceae8cf91627258822d6b102669566986988b1672bc102b7897b0a4f56f0955f4c8b9a6545f41545188b6558104fb3233ec089c9693029e8e08a321658d67574a104f94622c1a43895e5684a857a722722dc8b0af5bcb109f10228c2048b09f15e204950b585fa162584f902be85249515e5b99a12a6449e96f0b70c716e9c96f09da7257ace0b74e52f274c3)
(br 133
(k 9 17 0xcf8204ab13b0812ac9b02e956518408be8814ec9f33427cbb051b3e146b384189d94658c54976116204204a315220c204ab334a5054d3d0ab50c9b13d097ac67a926132518459532c628ccd1631631268f8b19461022c624d9959428c50d3d604a531c47c4983156526c47ccd2fc27e5bcb718f11f12c5596b0594ab1fc2acdf2045944596e669a616725c26a5f4665572c49e9a730216269c50c749a72053b37c2dc47d675bc31c58da74bc1ed1ddb359d4d3025b4b48c2852b025a5952ee3024d56f11f2aeb8b2218e0973a42c450b32ab8b185a4812c66fa76bd825456c8b2c628d1f2fc1564089e94617631d2f13d0ee4bce90a10d997697ace1350a1294df6442ce69ca30d9ace644cd0974bc1e4459d28f8b6967322b782648b2fd651d338625e25474d670c13a4bb0204529764b99a1d24f4294cd07493d55cb58e9ace5d9162f668c2ed6b16750c2043c99a638b394328c3349e82649a8a5285810b3916b28204cd17d3a4b3a762ce519be3023353327cc3)
(br 139
(k 9 16 0x28654cc72ac4bcbb09b2fc0d65f84c85bd671bcaf34c54c5d82047f12e2de37c9b0771bc499a60cd99559ca696f2ca67c26637b1e2ceb59a60e24995e03789334caf06b26cbf2c433a62cd325e1652bcb798f59cb709f0aeb565f96f0fa33e628b1a5e0ee3024e4af0409be3224b9ea102b2ace27219a4f85d9be4bd4306cd6717e9a8589260772c422c792941e48147c2ec55c4b99a0812c4669be1beb789319f04b9422559109759c176b393e8f88f8931765252f056d5722c4b859d3547c6041c4971a64997eed84688113e2dc13ebbb3e2b48b11a102294a112e2dc47c55c9f09d2bc25d651e56707a8b704b8f2284a533591040a3e11625c19c408ee32259c3ba6a6f8499652bc2bcb72c42ae2ec578b29be528638bb2042a6d79265bd3d0409492ec24d630b78bb59c24d632bd2f04d48b55c0994d4589168f8af03c8b122c4e9265fb822f64e416e9c84b88104bae26053516e5885792a1391e45d93eb384a824caf14d25c234409be58837cbb8b4981654b1285911811260df294a11022dd3d0b397615325d6f4bc5505759f3342dc1dc8116214a6f84997ec885096f2869e8b1863ade2ed2f69cc3)
(k 9 16 0xaf13622c15e0c2c996f12e574ab31c26cbf15337c24c5b8f519929460827cdf266589760c71362bcab0ae95e5b9a60f5644ae96709eb020c74e44cc9f59c4f55d19a2ce2caad8519264bafe09a916ab89e8d7b224997e0379421dd910a54f427cadace6f86856732216e645650b727a684205913d56f0a51af18150d3d02ec9355ce901bca116e9e89c8bb2ba7484a99a578ce81bc9528459427d5730252b22157254bf02bd9f4e44f858ca564427c8147c2bc3b8b18c0ab6c88bf27ab7aee11612e68cb1afe16e2ba37858d912f6e18c886fc6f22d432bc47c810b11d21323a44e4b115b1bca50b29713a447c28ca9b7eb38b39712cac8a6a15b1bc644b48a1af6595bf2045f42ecad94ad39be1d61021027599a2ba19aa18932bc4f447d6725c1c4409460e94d44e9be28628c668abb3e14a204e92ce5d93e9d8604c707ab4e5953b16755c8b0d3916176b38ee0ad31ce0afaab94a3bb32132d898122ce90595691d26048b0a11623a4774f420c15c8b08b0d35955b334df0c70ee0ee37dbb5bc1766dcb108b3a412a59cbb0c12d29e8df5ec1d24f41acdf0b11d25d916b282dc8b334af1d31be18e32e6f86f95e74831c6f9c357437d814f422c2ac950a11023a53d2ec0ee5347a97614a639330a49c14cc5d95e11665cdf3349f01bc8b55c498bd849aca1163795e19a4f97eb584f814a9c92a102b7858c811dc4f94614d58c2557d2ca322b78cd2bc1ab5bd672a61025bd6525c594b38b49670975f4644b70b75942cab394ab78508b293223e52a7212a2944099a6382bc4992a23e408b593e52414a40963594bb4bcc3)))))
(br 190
(br 133
(k 9 15 0x2ce4bcc31430c164c294df1932f65bca30a516731c8b08fade2f647d6709f18e608b38db1826555717b066cdf3a465497162ab916618b398f0c7aceb7a66de84595d32a2ec2cecf833633658916ab8508cb2aeb39866f82d66fad6589be6fccaaae2cecf8bf1674bcc35ec55c47c9798e37d9306f87a8cb17e61ace5dcaea66cc8b79170274458bb18e8f827c976bd5725e0de1c42049700de4baaee1b5231c274a55bc5f98609f17eb3a66d58b38519861525f8618b396e2fc5297631e5bcdb18e0ccb222a4a52ce0e920c5f9866f847cbb2de22c362c8967167294df0bf1be99b5eb1858cab8870df2042ba4cc6face5dc2056f2ac47cb796e36ccd00956c5671427a850a92142b28e186f55c5fade0a718b2ce4baae2ae17e28d6712e17ebbb3e1021025085b92e23469c952c6b7a3e00e23b8692c55722c2c68f93a1572b61814d5672c64584590e508588ad0ee28c574a1204df30c2c42b47319a0952c45697e0cd2fc19ab1a3e5395d384d3)
(br 139
(k 8 16 0x578a7334d30d32fc638638b3aca2ca5f96e2c6978568811631a64a84f85f94e2848d0952945dcad96f2ac181574b4a8e3b60c51ab50d6d335570bf5ec57434d575dcb785fac6cf8ab99a4f84f97634c55c34cd5a3e254971335fc22c468a50d312e3924e8f207734c87185254af052aae46c274ab9a611a704af2fc55c8f843b7a09d34c4bb56b785082a8991bd20487047cab90266b322f6594cc97e6f80c51e4bba3e6989c852aae5dcbf58d670184699424386f89726414a4b8f20c2254204790d33321e45791a0f2664a51c13325099a15a29455c498af2646f97e1b359c7a85fa3e59563644182b78af05daf6b385fac6979860c35fc59c66cb2aae5f830cc9b36186b2ade2de9782ed2f58cdb)
(k 9 18 0x15615665834d7717e5b8b393e33e3a4196b1aceae82ad670bf18e2ce658d35ac196a38b713e5949daba4585f8cf996286286b598e163654ae8cfad6698b1b2253834d5702ed9933a56cc58dd99565d573a465c698af17e5fc4f9a767c2ba4f9571ac1dd812b63029995e15e13ac097e15b266578998e0aae4f99a14a29a4196512a1024f97f2ec2ae6985097631c5782bc6b2662ec9f0c09a62ae26ac0bc22b61ac5db324587a878434d992c5571996045f93a6face0d33a56f19d23e18ab68ab97b62c47c332b6b0217eb786585faf627c970af0408d355c205692c44f9be2e2316ae8b6b3266b3e11f5742bc25d1f56c2bc4f84bafeab8c095737cb79d21952ba13ac0a3633e386de82bd7b664df0af2ba23e204df34c3025784b8bf32c25cf508137d331ab5bd6751c060aae4fb5e19555caf2fe0ca95d2bc4baaecf86c56713e2fe644b38a3b3e458cd8458a367cbf97b2bcdf4ec13a28c6f0c09494ccbf1762362ed5717b2660f25f83995d1672fc6f2bc24c2bcbf99f0decd98e17b2bc5748d94603892a5785797e99867c9f0952bcbb0334af5ecc72ac19f2fd1f18e095266ad9570951c428cbf1812bacf95e69867dab0ddab6698695ab2fd6f5dc0cd1651565dad6276caaf62ee5ecb89676ac3624b8bf149274578a4982b7a5e05b95eb396b1c12de5dc5751f34c6bcbf96b1af5dc6f11f1655acbf1670bb2ced59a70de3865785197e10663866aca10259d6f4bd6330c126b58b59a632634d6f0caadea18caac618a07331cb1ad61ee58cc116b34c5acbf2642fc69858d7f5944faba0d5aaecf9632ce02c46f1dcd30d32fc13a07ab62adb4e3786597ed5832dc30de608b28cb58d6f06adc35bc5f8378ab96f70c5f92e58d7f025dc355c9f06548358c2c6e1ade2fd2f30cdb)))
(k 9 16 0x51d8516327662870a3e30ace8bd97750c5bc63d6362c1c267c8d95664cd531c5d83e9962fc2dc5f9a631e6044bc9f96f17ec58b1afe18a28e50b0a6d831cf70b132c63cd30e12fc354b709f9a685916b5859d9304f4cb0cb64ca10b5942638bf2ce708b78b3b26858c98534a370c5f9b62ce28433aa38b73543350b0b7aca6d9a61ee36d535740a3a3615e5db265bca99962f612f5ad9319356cb78b792f54cc70c758c16e29d6f0d51b62c49b0b114e2dd1f08f9c215ab397e050b8663d6f0a99632de5b851d992c51f08d16e5f99a0de0de2342856b384334379622ac498c89672dcaf34d170a113b13e54c10226c5796363c58d6b45c15e6995351cb10b299a19ac78d50cd27c2e2658a98409a658d8f066996b5962859be2e22de1651f46d3044e87046d019ab58dae0aca50842ca694208a568b5acaae89506fabaca836c978956558513b13b25c5949d9821912ce5792a15e2fe30a4f4af5742bd2f06f1a62bd6f16737ca1354774ca8e28da6645bc15e11479674c093b0b719a8f92a195614146578555745946d284574254ae84a95ee28a30d311612a51b2a569c217f0c12dc8b0b38de4f8608a106b0a75bc304bb684950458952ddb31670309466683ac57b76534bfaba2fe27abd9be33ab7a8e1462eecf8bf1634bc930af0cd37cb78bf25eb591a12a22c54c970bf1be5bd6b097ad6378bd94d19a199195614b89166f8ca92e0af2556f51c2d612e4a8b261422c644956546556f02c91a2c6ca9655c4b71950d316525c6f16f4bc5f9b6588bf8588c52ce6f96f1912fe1626586698ab28930b1a5e16b2c6b2afe2cab78b397f322314b196537ca10bd97f3ac342b397f37c2ec6fac69d8c5846cb18df62d671630df51d8519b2c6bf8cfaee0b72ee6989d5bd1f204c3))))
(br 105
(br 180
(br 97
(k 9 14 0xe22f22de4787798ac38334204b118ac38be9726f8669755dc15d3027085957d3bd870c088f3859f24c37c3343bd5d08596b1463b9bec3877aee35a1c4c885b97eb785f94708b2fa30eb59be0cd23c6f8c506d2fcdb0aa2fc5bca325451c5faba37cb5aa630aa39770cd30a64579047b3e37d5d1b4e1049aee32232e61cdb54c33ad6a8e5acef60430edf85ed472d6779670bf5dc3bdaf1771decf836c6457954c38547336b7ae6508bb9532d60a12ea6d94723c5bcb90ad1bc08707761ca1036942b783495a6d94737c1ad54d5b0d51c428eba8b78e24792a19a0db5bcc394219a5bd6b0ba99abb8b597728e5c9de7a8cb8be8ebac6e08b130257463ad62d65b91761c30233eae8cd5acb1aee18e2c45ac6f22e165384669025dc33458afa2dd6f1ab17e45c204df1eab38bd9730ba9021d64a98a0cd3bcbb8953543bc6f9620a1204bb85746f2540de4ab02146668b12e670a8e57833458c67cba9672e422eb39632de66afa6f8b7aa6102bb86f856cdf1cd470ba9672e451ccd3d445c2743348b9632de3688115b2de59c955f4335530cd16f255770c08df19a56d9f51ce109c96f08b334e12dd1f)
(br 139
(k 8 15 0x316c7aca28e28e58c9b2fc21415a6d8508db0db59481081234cd0cb142156b39021bcb59720cb11f2e5471b619633e50ad639817250b1e19ab2ac60659025c8a121c1dc3351f1424d8284b68b920463c6f2bcb116b16315e51d8f15d2deb29aa6f8191284a19722bcb10810c796b5946585e435284b1147234cd0c89432e4ab16b16563c51c3356f32c2cab595e6a9de19f19f2cea39620cb166b3822d4731ecf93a19359c8d8ceb3e5aca10b314729c5c84695a1b62ce2ce8fa8e5888a10a2742b4234af59c2146d86759559c9e9420ad59c9e9721660c58fe4d8a32b4654a1334810bf0cd30a578579662e424c589852b439acf93d2ce644302c2af250859d7d1431426d856926d68da3022cec7857851cb7b0ac79420cd67c63d671675dca98b3a8e8f92a16f32c32c5f8a396b38657b3a1af18167d6b2a62d6bb89eade59ca113d33a5e565574e1)
(k 9 13 0x165102126609b61b66a8a3859ad636c2bd6738463c164ae96e18130a58b3e162c98cd2ba708c99732ba6aa8e1265f41c2beb3e2dc126cfb1e17eaea1627e5ccc799f0b998f16e2e6a397e0b167cdc98f0da99a4f5654fce10e10a399a6a9ea15677ad64586685956f0c7a7e5bcb70bc9ea2eab9a8e6a84096f15d2acae96516e16e66a7e5bc10a334b763d6b16f31e2d630a4a8c7902cfa8e70817eb2ade326a39630cd0b151c4fca39c2b98779750d52ca0beb9a7e0e1594384a12e65fad63162f2316b2ad64fc0be62ccd16f3ac70ae62e6a385d9393262d623ccd58d8f36c5ac37eb58b584a97ebb9c21ea5953f0b2a7e6d82847a84ab2ab18db0f51c2b5b1e8594e19d51c116a3b1e0b951c57ad618f1bc224588c295d2856b0c7916a39560cb51c574a10b92041fc46833ea390a47c8b08d1ee3343356b2ca40821c4db1e5aca3aa6559c215a3840ba0ba4d939314089102c799a384b108117e1566687096213928cc554c6142f8c7b2e58cd52842ba03699a3a9125689b1d49f96f09b63c439420a115b0b363c5095a669022ba0ad33456c9b204c51bf31e5bc15a6690a0da3347094258aca6d85c86695e2fa33ec7858cadb3e8f85084388f99d284c798a23e14e25cc5167362429724096214206b3348116523e11f2048b08110ac784098f1b4b92ac2d6cf9653541d46a8cd0970e658843965314db42cdf)))
(br 190
(br 112
(k 9 16 0x811d22fc2fcdb12a15e07a1c49530c4e4388950bf216449160710d89ea2bc8130ca30db0db2fc362b78479be28c37d8130c6d08baee30a8e839a1664c29c2bd3322ec088f93930c32a2725187930c36ca716745d6f0518a26f93a14630c42c8b9662fc4a91a2d619d5acad96717764495605950b5b02c98ca85ad8132a61ade04397e8b85fa16166558db15b2c65bc644205c9654c316b0a356ccab026f8c28c329a5ccb28b9aae59d3904e8df10b235993265bc19d4d567046acec2a72bc81e45dd492543324ab0a30ae483a8954e40aa9c95a12a15e2fdcd1bec0aba50869479055d172d6e4ade37c30a35a468b39026f83a4df64c4a8bb96714e37c59d171672ca61aded882ce4e98612a568e68dac086c4790bbb624a8e6b02ae85f84095a0c359c9d15d30a4aa725c8b588fab612a6c42b4ceb2ab3867ca70b594e12a1b44e986c08e618125455ca703c94225413a418951b44688718155cc35bc08fb0a859471540b2c09351d45981fca136cdf18b33a332b99672da5e458c61861ae6186b3b0a9c9621490ca087194a4986116559420da0871b64d8ea588d899929215a369123620d422c650af0b30d4328da5248d1990a12b43a88d5741422bc5588d194b684e4652b4810538618b2508b5a922924d8ab88bac6292b589b2bc2dc2c6579861865bd5b17e63c204c7a2ebb8205171562dc69c2b50b30d1f254cd)
(br 109
(k 8 13 0x30cc09423a8950df18f0509626f9362165241dd6510b55c3bc9c8a3aba5bd7915758c2841cc55c6d1dc519be6195a0ef28e6185682c4ef0b12cab784b9651d4c331e3b82851d2de2ae6196545c1a4b28c3264c11ea0995949c9992049c8569861365889907913263c5885bc792056504cadeb98ee16508130c589de1625f87589b63c93025c53a3a438ab9652ba7581d4bf26c61c6059f27216523d6f17e6184e4771024e4399625949b0871811d44083484d9022c55730cdf05896526c594589d617e302594df30c992842648585bc399022de3c86f93261840aca7a98a2de0d21e4a70b78fe0a321ca71025087796f14e4d828c8102c8d190247828c8126d6f0ad0398d2204a108128c2049b3bcc30408249862726046915650828c50b461424d95a0812b48937c1dc314a107711206d1dc3147f1121cca137c55c25c204df284c32c4cd)
(k 9 20 0x12a0c12544caba22ce919a8e96e1162545b8c50205674cc5399a23e30e2ba5b8de7485c8458468b9204cd37c21c334ab8ab82859f604b90ab9424386685697223e4689c942409be58a161392b467c42c3a89555c8f069d9f59c0de588f195aab856ac62ae12ac3aee12ea3a3e1574e42723b97660412a85834b025e4b19392b4af0870205b142c24885a725e442d812c656863847c9cb0a4a87508fb626046d2c40a24a84a8ea60ade14720425c6f0254a31722651f10247851d1f17715d51cb288fade55c8f1dc264bf0bd8b58e65949c9952040e64e4951a45895e628ce858ca32d6332a38204a10991dc8b2b402c9628f851d1f1465949908f947146348a390e1472f236962509161d21d23b97501891f654b29392c4813145bc9c83283116f2ce9ca3e55c274162368ab8cfa3e4e916c09726f85880dac09391a439a3290250823c4d8a3204368750a11a4458b12b42048d08f92a32a28c654518c52bc810750ab91e5bc51aeedd9a509715e858bb96758c5acdf095534811dc18a4085791f2924a8d208108f902e68ca14d1a4534810a69028f92a509d26682c4a115b0e955c62d5d47c5ecaf1755bc04a98a578478b192ab79d20c509d2e56f5d41bc1bca31725faee16f11f25577334eb0315655bc13a2b45bd8169c5bd7b2e60e92eac397b5956b16b0bf2d63a5c12e61be37aae0629462b4bf0c55d460824cb90a69026283a9420932f225440b76569d22f60ee5d8ab9655bc535392c45e4468b11023562bc87173534cd5dc60435ac0af65bc62cba9ab55c33469ca6aeab9a8e7781b15bc79146b384a857823cad0b7254770310644955ddb128c810578a394e3c91a0adb4e2eec89021464a8b8af25099a167146d89811670d8ace2556f1e4b93d4c3)))
(k 9 16 0xcd17708b5e4e90bb9d2ae8a70a134ab58c98d29ee2baa9991022d470b95acf72ee12a578588f73bcab08b02ba3997e4589515d1bc254a73dcb735418122c53a8e5740cd63d332ba15e2c467cf715d59c2bd8f08b0a763c5799ab59530af14ea39560a3aa65f9670c5a7eb598f16d16b5e42bd812de998bb8b5b4a284a9aba17e51c4fd6b29cb73843acb1851d570c2ade5e56318f30e31eb7aca0b29c2334a118aae8214e119a0815943851d07512a214b11aa16266942ca94e0c793f29c5f0e6b585f8b78c13ac6940965f942628d516f31e7a9326d84c86f05baba22d1f0a73843858f08b08b3842cc58c8b63c19a5759f0b13a56b08b19a5b97e12614eb58b597963c0812dc991632ba5ad333a4af16b17918f4ccb5ace10214e5b99a7a853967050b0e7084cade17ec79b68585dcb728e12a3027aace2ce51855d776440d656b566545883b97629ab3991254254c51467487a96507aaa62a6b3975057b3674a6a1ea32a57a8e165322cd8ba8d8b22d38b2b2a04b8bebc8f554ca39b6b789a9470669022545ecb28b71d638477070947285670b1234af6bc1353a4b582b69aaee2ce10266ad67095e36d9f0cd1c22dc2bc498b196e7482bc812ce2dd7719115b19555cb284a8b75dce92ea2f23a4bbace9a85e45badea98aba8e8f8bb9872de07324c9a8b5916cf85089511ab386696f644172314930ad4d4b58b10b1284e90b70731062ae45a8e758488418a71e42a6b79420a13545892e2ae30ea994724cdb2fc126ad83b9760ab61c4e4ab8c3b220ebb0e9c8d5aba509260a124d9754c1b65182456569d6f0adaf62f6ab96f51c644644ab8ab97e9a8c882fc734d4d3b3e51d771d715b2eecf8bb18e5956b3bcc3)))
(k 9 16 0xb98b98af0bc8aeaa67b85786689315e54cf75ac8b22e12e1561267b8b915eb996329cd50cb3ac1775bc4985cd7b51caf02dea389650814266a8e08d3357732ceb30c2ec314b9aba2e653875846ca125c2a4691aa618b189b1961a34744d8eb574c136c5cc758bb98e1965cca91732bc3dc7584998e18e51824cb598e36d63035ae6262b191f0731465095253ae661c598b589342c4f98f1732c6978b596e16e5ac49aa60214eb615792d6a389790b2a62a65b96b2a45cc5ac9317342ca9aba4585988daa618e5181268f98eb18b195e8b827c1472a68d9424a94658c46c8b09523e12a5bd4708b1422546f0ad24c1d4b12bc0651d421cad12a5791f0650ea509631b62dc1bca32a427c51d1f0a31165084a95e16e15ea38db2a4eb30ce10b398658cc7867c56ac62e419f47cd9ace23eb19868b82c6c78a342c31eb1a2e2e88b8d9ac663c58cb115654c54c2c68f9530c52bd870af5bcc30778b363cd51bc2ca63d0b0bab0e5bd5311715d354b3030adc95ec396f30d6b05bca903a9422a59d302070ab6cfa3e6185c8619c25580ea18a5798116747c8b30c54d170e12a4b10c3355471530a127eb28cb18f0a15956336cdf))))))
(br 177
(br 194
(br 164
(br 155
(k 7 12 0x2dc6d86d97a3246a8e7b661b6474ed0a99d62dc698df1ce32660ce111d1c2768608dc9da61cdb5e427a5b93b1b65942dd5f0db60ca9839d9316e36d791650bb57c3ad770db54cc18474db1c21c26f8d35acba94216a2dcc927654ceb0b734c16a609ce37c384d50708de37cdb13d1b65d4ed2cdaf)
(k 9 17 0x30cbb98e2a61d28b9be27a45ca99aa0f73842bcb78df30c2fc5dc5f9861be1865fa2e1c26042fca52dce90c311775cc79771814ed1f3741d2b285f9866d86a4a6986181384e90c347c54cf134c63c6a44d8e111e32e2ecb36bc30c989532fc5c4bb98f0a14f59f0648915941226196a4c41866f8c99a6709d21866ccd098f48437c31e5d8df594db39c33e618b79b62ee1863025fb5a4844cd8f6bc2dc6d9ee186ba85fce722e4ec3dc30d215dcb311702ddb12fd772ea216c9af207baee5f98f02950b2fcc7b3e1863ae73aea1ce6da620db30cbb85dc5dd7f2de61b020bf30ca50a53029d821430d653245dc8b8c334d1d1931a1574342cfb4a2fec09c22ee63c2dcbf1e2989d2b982fc7490e1ce6d85b9d25acb50e92341ba2847717e6a8ed0dd16a0d34c48d2f64a9861760dd2ecdb4ec7583247f30e1b64a83549560cf50a91ad6ec61c4a9b6095534c49d212ac19c20dd1890c142cdb10b1861c24697e3a5a502d4c33a43a4649d61c26d82d4e916536c3a4e134c61c608ed0e9234bf1a90a1384dd5741b65390b0a160cdf0c305aa42d485a97e1861165f9960cb30c9894278bae18d2842ecb30eb3522ec28434a7092a638ae87098e2ecb71bec186e8df09331c5d86191d0df3846b5812842ed3b1b1176176d282d4c7604b73a439c61ceb4840c71be384b2b5e508b28d51ce598284bf4c4db5fc34c5085099237447cdd8d89bb5bcbf06ece10c7b625ab023121d6d8ade3c4e91b10c73b46fb06a98324df0d4848a9a176529421be1aa789660459be529d26182d4b30a53a4eb17f0b514a2a5a51a1574e14f55f))
(br 166
(br 175
(k 9 17 0x47c61b4a6e42ecd2aea08fb665d861b4a152695b9634186dc9e20dc9963d4b2b666f831a6ccc32ec5d4176618c69b6d99be1866e4979e23526cc18e39ed4b668f861ad637cc4865cc31bedcb4ad18d98d98d4b1a47485ad6047cc71beb5b6618e3749530d810a9054b4a5b9a639c6d8cb9d637581095152192c08dd31c34c738c90c5374bb1e20db1ea324bb0d50c730cb71e2b58df1911a51ce0cac08bb30c30c54d81374186d99be0d518a619e24583742ece718a3c4c31be0b16cc31c6992a4bcf55f5b10e706e98e09530c3a4c8972698db60414237436ce73d41b6d1862b3e5fcc30d51a65c9761b61ead99be25e3d4f145c054b22374bb1be6a58d07ab1a7885d8d09beea81ce988c52ca1868fbdad8870838498b62738c7b226a4dc824454b228fb4a12f242ea99103dad9b22e98c89bb65cd09423221bb34c5dba6322cb96e1c274cc8b52c0b0e0e72e439c39c5ccbf3843ad1f0e71c26e92a23e6a5870708dd254c3b02ae84882ed3139c214628c332c64427ad2986b68488509761ce6fb522a612a61b020bd2143024299210a6589518a758638549811be5f8f12941522146f8a9b025f8c938431c5f86f9420a12fccb0d50c1af6628cb39c314c92e4ed)
(br 145
(k 8 14 0x61c2ce6195d32a18a56c4a88bb2a739af05d90b2dc42ce709e861b5a654be9cecf87898e3dd872bc1c2d8842d73574618574b98e767d172fc117284db1d23b4324b92846287aace4c4e706a9725f8c30c906e98612a70aba1ea2ba658b3986ca861b0e06f30ca99da518618ad8d49aa2ce6e859c9530270aba186b58605c32cec395e1ba36c5386d8dd574f75fc17632a699ea1a632e2bab3812a57a2ecf8b398e619ba1862c4254ca867cc356cbb39c4e4b58b5b02654e901627397a698c91aa0b130c739ba0bb354f70d30bb30c639d2c381e4c70c730ced05489530cb58538e761c769c28f8a986c4d51312cac394e15e61c698479b68b857ad60bf17339cbb3b58f)
(br 185
(k 9 15 0x34a604694384c3186694e111f3adb10c3362ae9815dc38475b1e1813a517075ce161c2dce90e159c14e8f8574c396eeb8e11d2858b398633ed1b66314c332a6bccf9a55f5770b116e324cfa2e3f645d8f34c322708c30c31c2979da061a2e1c2c797e4fc61c5fd17061b4a2ed2f324db0539330e15746c42dc57a4233ecab52cfafa32ac892a366b38bf98e0e65f986bb8ae85b9652ecc08e10c75fc5fcf542c2ba4e433e748c389534d1f09ca3eb385f4af1165f97f30c3a4c745c2841c2618618bda2e52b4a0beb3e68c294c70af17f14631c3bb42c398635231d1705d8c730c709b69ca5e6e81ba34231cd532a97897afa0c70bb2852f17d1425784bcaf17eb3b66618979da63c34c5f4b38bf2bc3d4c745c4bc2bc1aa9798e2fca12ce0af67c97afa859e22ba61c47c67d1735e4fc61c8b8bb186bf967684384c88730af45cc918736c5fc8b96715d362695775f42ee5c8c31d67681b6c397617e3b4eb0a734c1265d95e3222a43b4bb1c24a87487597e2bd5b63c0c345cc3859b2a1864995e14e6d82e45eda5272605870be9863b457931172d88618db654bb4bce7)
(k 9 17 0x7a9670b38a114a6a98e1622fc2fd5b15b354df1da1861866a8619da65831e8b9aa32c196c79be2b64bcc304bcc30bd45ca111759c56cdf36c1222e4d50953ac619da0a930c7684bced2ec579332dce70bd1b91ea56cd52ce63c5dcd08adb1e17a254db39cd30c30b70f559c90859db130ce70bb1e21e27a8df5d42145b8a169472cbb98f1da3c58132439c1ce7a8c34e43843c4f5634385a519518f0c792a8f9af3d470b620c32858137437c2ce619963d41be5086198a5dc17e254c309caee42ca51a53851f0e163c62cf51a322e654c78f54bcdd0df22e3d445d1f31e3561864c470a3e3d4c7aee698ae832db1057a5e9c98a2f64bc4a825e7898a61818a97af657b2a12f30d6d15d03c967574142d4837b429c8588956c4c52e46c432c32da52ba62a6214e2ee36254986694e1036c952a497830d2f3c46f9ea73afa0af37c22e6f8618b12ce6a9ea0c30e945d1f1e263d7d08f9a6594bf0f13242165082bd6b2dc17e5baa645cbb86c4295390a5322979863028596b2ee14e30ce147c3846d92f2a6c78214b7322754ae93908b18ad88744ea98d294a15941525d84688f9670a94bc2ed8f6ddb11673c445cdf031d2f30ca998f0c336d3911f142c09ea6e85fd0b10b47c59c36da12846bcb72ce2a885afae587893909342c4e4db67c24c272fd9761d61925db961d66da5e05d9a547db51d567d770eb1a63423b46d9bea98978978a992f24c2ecb7684604629653243ac6f80eec8a5e25eb29766d8509a916ebb8629da1394bd7d30c3c42725d89c9211e2eb8d8b224f4b389c870b623c4c085b967645cb0df36c3c49cb3e2ab1e1954e43a4e13025955d063cdf07698f6c4d56443225498f0df6c4e10e15f53139d87))))
(br 169
(k 9 18 0x1aa1ab3026f92f30c6ccb88ed25e638bf8d30d363c9985983f83f9026585098636c59d710b39861666a9da6f9ce31e4ec39d3d25e6481429e9e22d61ceb69714c49c97e3024cc9d8c0a724bcdd0b3afe37c3ac0a32856f30c30cdf06398636d395943858f0df1ee9d836d393d418137d3d25e1b630c59a7a6fafe5845fd5d10b64c42c6d8d0b2e9c89ca667384f56f0f54e4738bf1310a14e4c79be69839cc32ba0e7605312723d4f161c39c7b8c89a613959c4c58f2fc39c9da3e1b64c46ac39c7a9b6325671874ec30e569890e71b630e5fa620f76cd3b63cdf0e706496a63ceb1ba36c61cc31e297ad20e157416e575b1594594a10a137c34d8f0ae9666583847a9811e2618e716f27a1aa3ac7697e658604bf36c1da5a95d0e91b6c08509e26387895d34c42c2babf9426fa6215d6c46fa76af8b38598a1050b0e2e5655bc32d5f0c316732d7f1811da5ac64d8763c1d2b582ce63ade60431d933b45bd7930e2f22deb598734c5dcd0aba1b6574f74c42f2574604738c72d4e11ea2de6198f0f70a116e1ad30d651eab7873b1ec3a729182ddab14261c1d6e59892ba302575c15fc1c2d591e1d631c569ab3060c93ac518509b67ba5e0b293218e5a8ed26625e5995d3ac698db6bc13d57597306af86bcc90508bf1667393d1eed98ed1ea1892847b8ed36c26c59a760f736d8737d37)
(br 159
(k 8 13 0x19634ce718f37c9989db8616e5fb2a34c654658c49a67382c4e715a36c1a673873b1e36d8937c654cfaf2b483acb10b11da9d84cc658e939d8f25e2f26dae61be16739c6db2a1be6558f0df5ac195312c78c7874967625b339c1965a8739be9d96b64561016a594b098ad99ce5ad3706d8c91ba9d9893065ad5d0e11ce36cbc89e9da6a92f21627a7698913d2623b4b8b6236a36a7a8409966256b05c9ce5a57969442cbc87aad60cb2cced0ed36d6f1731790eb3b4e70ed0bd1da98996294284f53c439c42c8b085916b28459963125acd987a8a52d6624db1da5086da766f83aa60c684b76c4e73124ec625655755f)
(br 158
(k 8 13 0x1aa9d8c093b1c2654e717734265417e2bda132a5fce705fd77655810af4ed230c0aee2d69db0e1c161c276648c38c337473b5e1876bd235945bc2de618b91c2d88305b15746c4df03f9651da5986fa626583b4cb0e134c216508cb37d8f09516a34cb68d8b0e5a9d262c599765c82a4b937c574e10b70bdb62c58c59421e237cae9667594e2c4c788b1be1b122db9175362ea8bf8d1aea5085a869bb65ba6273837cdb18632c186d88d89be3b41aa989b161c3755d1874bc1b66f8748a130cc6ad65da76af8605b1246177575372d2073b76bbb0e30231ec38dd97539c6545958748c31e6f92f5a4326ca8c8a5e246ae98f1651ce63c9db0ee094231e27663d230af276c3ace3022ee48c9d98f61c30291b4a186788594c797761ce73a55b)
(k 9 14 0x7a96534c1671965d82ec8137cb91671d2698314c88c520432c9367c63d732c418cbf306759ce1d22d26fa161791793ac990e737cdb0c1aba5a463d8709197e2dc42c47d2331c48c749a630eb396a18f39c6d93737ce117f0b7246c38b9a5e0b9b2a9797f6ccd083c52f0589674bce72e611f1cecf99716732abf8438b75bd2362467c23e6999f5cc142b99e22e66e8b99ad33e4bda50e7069a3e748b7a421c2374bf2ce918c091f645770caad23c4d2b06618cf8eb0b70978caa3e5d9ce19239caf2d43ac47ce72ce658c79b625e2e6cf8caafe2d2c38655672ecb99694bc5a59f1b15fc27257b0e6e8c38654bb4bc2ed9f062a5e578ca9870b7152578bb5fce70c52ce15e36eca98747c654b8b3e919860db146b08bb3b461c1925fc2fabf9865887499f05893661b0e1366d8be85d8c35a56739c315370dd63cdf0db0db4dc73859ce70f748c59cdd1731ba60835461a462ce64860afacf86aa6e0e767d872bc37434264ce761c3247ba6e6f859db10ed48c5f45d864850afa19230cdf3a437d8312a73867c60986254c0861b0e6ea3e3620cf97637db13127486f8db6ed5f5753b))))))
(br 186
(br 115
(br 97
(k 9 19 0x2b8c08a914d314930a956c25e4085c5413c4282b49522d2a18788bb8a094329278ae21414f43c5712a44f4c10f12f62a52f13d56cc914d2924f5812bc19c19f504a48bbaae5fb4a34a579814cc1674ccbf08f17b24657b3e2fa48d7f15322c8f95f5744f4a98e78a9abe25e5dda32e24f45359f292508af9162dda50bf302302afaae1912f6284c92bc47c9794d282be8a485397e67c5781bca9926978a692f56c5347694947db72a45fcbe95f065a9a8faba18315e34e5357d5fc21c539572b65f8628bf11ecf8578bfafa13a244bf0adafa47aee1022fe54c9e9da1526497d57c2fe629530a998a5e5832b6979e27586497d1972eed29812ba14e1367898104f4a4b3e4ccadaeeae91e15f2eec095d2a65251f13d1770e6167504a49e24f59f2bcd30811af1b333e62ad21023253d0a11d21da9e93129a50c2865c94127a58abe0a098a57afe0c517a1ad314b3a824f443095142588cf86726d2f050b425dca686296e18abe8ada465251f2ec644644a095314160c505a718d1b6afae20b3b3e69cab95f5c469cbfa9abe80a15c59150c1b65c53d57c162d1afa54c18abe8c90b0b5a4081bcc5199204284c92a431aaf8c899759d71505b317f13d644a9854cd3acea085349eb466355f3b4df)
(br 152
(k 8 15 0x15f0eb1b332c4f4d31762dc2ed7d2f2524b518129234e136919492546093f15f4f4b8aba1d25dcbb1cc5d92216259b4e7585f4a926c63cd585b9ab69c919160eb5f4b50b31021ab254b8a465798a1763ac2a4578919e22465d98a5e82ecf51931763663f96a17ab884fcbf8fe6299612215e17a162eaa5e5d82ed2f2d44bc12a5d89b6cc8b0b15c4d50d1abe3223aa346d5b3ebb8d99694fcd350467c5f8d9b565cc6ad8f32231e2bc2eeaeb3ebe8ae9a51435f4b94cc72c6d85cb4e6840f2314db17211611e6d9621b66a8628db204d08d386da86beae21525c4196588d50438ba548b363c3a427eaf8284cb504c5058b325c4d536c63cbf86da862822a4152a0ace5fcb15f4504816ccdf)
(br 122
(k 8 15 0x15e2e43c4bd07314164c7891f34c1beaf93f0c8b2612a788df0db2fa11659cf132658a8206996ac78db0569768b865c5d9b66fa8612a1766da92b88b28b39be65416a5c4549be6553d05a9921622d4bb09b1662ecdf0b48bb1666f9b6a18698df54c54d330598af2cc6f8659025885d8df36c16a40a7acc82dc569b60c518937c8108164cb10b12edad13d0a159c2c5915c43ac57cbb15e07f2ecdb2f41a6c98699e21b6354bb2554113f27a54c166a0afea4b662ce1be9f85894d1b6628a6a3e5e55b0c90c53ac2cca08bd2bc2bcd50eb36d2f)
(k 9 16 0x2be54cbeaba13a10e5747532cc104a9a65044ccc12c4574a98ae85513f2820ca50af227e598a4a3e658952f416614260aba2d2538608508952a45d9da6d82ec45a821da9e97d09354cf113f292db99664c6258105f95f23e6597d574b50cb16a2045b4ae91f16a769be01bca921c4484bc3c9265a9660578ea5991e1964e86f86f854983176a08b55b437d8108f166ae9361961622d45785745793654b2616a18210e548ea5982ec9b16a16a59859abed485989b2dc7d0550ca0af0ca409730aa0ea3a2684bc8caae8fa509920b9aca356bea865fc2aeb9b2a0b72fa64d955a4ae89fa662ae655370b2a6e37c57cbfaba5a5530c0abe37cae857d5d6a43b4ae9955f4655695346b432d6d058922cc836c911e25e971193193244b68b519332ca9054b4e5942a5b31d535a9783fb320a958571654152b69715754131450c9f850c25ea19021429f94d31464c599aa2a59513f1431963266990235460427a5d94259cc9b1e27a918204d31436557d064c7748459c5d9026496a15e0d348c9f8bc86aa7ad09421936842f5236944f45796a0b51fc5793f13f56cc90d315ebeaba1430bb53416a59a7e6285d9aa17a4f4cb3b42ceab94d1a54fc4fd5d0950b72a4bf17d67c2a4d298163d33057d432b6408408b3ad2b88409da102ae842cd695d2057d0d990207d2c41e458902b89666f97205da5e3461a55cd9563c0eac796737c3561be5cb6abe837cbb17d2e55f50cad95d1a71655ccaf8bc9955b42f2c99951bec885b4b52f2b4a7e17e136698cb05d92a1a72555d142142b89aa0810bf2cced12a5a8a90db1d62bc698579765e8758d317637c09d152d58bd142328fe2fe76992a081aa4a9762825e9810bd2a46f95d5351d))))
(br 105
(br 109
(k 8 14 0x2e66497d17d16e17ab38b78e618a59d5d050a3a1ab57c2551d2f42ec57d5f2a6b797a0a12f57115a142654c93d46150431e5942ecb79ea315415ac314ab9aa488ab9361a7574b79d61428e80956556f354f515a3025886cc315713d43149b3245ac5aca11ad07f12acc89fae2ca8b9aba2caa499a538a098f0a694357ccd1495bd171712d23661b318a66aca56c2ca66ae23b8354b284084098a5899a509490a98654a73145c466966409ea6f8b395d18155c34ed58cfaae4785ad4316750455d692b66f848c5c4f5504b29432a6524b9ade0b9942a68a6b225a450c19aa1ad2b28a68df55c1ea39850acaa09531651ea24c5bcd19972853d57cc3)
(k 9 16 0x1b35a41026fad65f43a5411e212a2e21be4099a8b82545aa164988ba461495ccbe94104a96a326146b7902102669ea13f2824584a80ba4aa825a9ea8e8c7828d4d23a8f866abe2a6b78a095e8b863d413dc57ca089b94154ceb2dc2be498a082e2b7a827aa462d62d63ad530488615bcae8bb504b71410a496a3162e23c4a3504999ea8585fa2e5e83283b89b15e6f88b90b11e16242c6f95e1beb285dd17524194a117a6685a8859be5c8195504a9ade5b8a0b1e126504aeabe758b888f15e29c14e2cea0aee26d2319f27e1af5c58f0a9902ca8c52be4980cd2045691e28cb514229cb73d4c90ab8af37c37c8712617a5b8951532841be57d6b0873245b92333448d3104a90b33419ab598f06b54c8705eabe4984a90b2bc2bcae94148cf110b1233dc5e8952e434a2ed5f1162be1422241844492a0ee48a822d64596e13a1315ac95266858a681bc5b92aa088b2b6919ea6a82fabb99a5745dd6f08f99a1262848faba2fab7abe16750ca69572b66845f55f0812825f5b31572922bc21c40942648a4ad66f86b51f3028f95d11f50cb298145ca696b55cb7afa23ea993d29216f5954111f04a95e47d172deb98c89650b1534574a12a65045953d57ce904aaee0b3ae2a089192a5acb98a0afab78d28be9675bd9f14d47c25416a2f4956944f56f0956055f014640aee5789197d5bcaf848c812a612aaf91e668b595f37cf50c1121534ae86552155cb88bb957062a9a578bf2de57cbd09197a1467aa823565bd530750caa425ad570d513a5c4f54f4325493c4c3))
(br 120
(k 9 15 0xa108f2f414d23cc755ca497330c31caf17e05eaa61ed170a12ae0bf15e2954d2865e973292618508a31230bd30c9b08f18e5d86192f29c47cb30bd186254bf3b4cd04aa464bc17a2c4bb14222e5999a1062fc25e5a9264dc55d2326c524a50950b592a498b303e87924cb10a714124cb591217124ca113f2825245255325e484b894a7a87a8534a10a12e27a98e0919422edab17e5ccbd0bf2460c9246b9a9a1429e95e17a17a5d85e98e2d6578bf0caa9a32a9ea425c55708b2e65ed4930cd50b78b794657c5f8439166181625388b3d418e22c932fc0f64498e2f5231222844599a1b357c6690e14d282918872d65785e84e8af2cc45824c8b2fcc3354cb13d2ba504322bb89ea8276862c505a30bd3b4bc992978af8c71da2fd53047abe1262a6ab8b89ea524c9050a5e0813d4294769420bb68d5757ca499a17a5246497e1ab2ae2629eabe18357d530d48a11bc5faee342b782fd412bebe99614eb99867585c45d85c4b335451a2e3b4648be8a9abe1836042bec1b561dab789eae256ccb0a0b0620cb88b8ad61426b44f57157cf50b5b6654c2855f2fa3b4ad97155ca498604f59955cb88ad8be952282b8996524c342cdf)
(br 145
(k 8 12 0x668a0ade6195e0952fcf708304aa827b8b511f2fc6197619a63818a0c32053d2825185f9766585c865a7a63847c574c317a18665a9a186a9859c1fcb332d3d334ed0b506691f0a117a45857cc92ed4d0b29769e98609354c12a5e8b91da334956043347947c3024a8cd57cc353498857d654f4c70594c717a61a8274829d57063942654ae8508a315f31cc30508cb30ced53417f594c30b79861aa5955d1da50a7a14617a32d6f2ca2de5da820e78cb5bc5fc6856f5cc28c5db1ea0863863ae66055d2ae9889e8a6b2a2ce33e51a2e5e40b12ed8f0509761bd7f0bd08f0fe5c4589761675c4a35bd413d4db)
(br 100
(k 9 18 0x22e0b2982a495b36c5952f27e2fe45c45cc331e1a322e6d8ed4bd4d0e918619a18e619b61ab2d4619d618e25e5d9ad6047484bcdb2ec668a930c604eb09797a768c0abaa68d68ed05c4a15954337c684b68618df645530659723346d8eb173574284df4fc37c35437ca52846641866d8eb17137da35942e4759960a16645ad713d53d57c1ad2b663866ae27a830c3346d57142d5708115f5c5650b8986659be25e6542be0fa5099ab58b58b5abe7a85f95f19a304b882ed654bcc307aa868b832d1d19a2e2509be6d8a18619532bed186195337c54c9fb2a12f4fcafaf275ad20a10bb12626c618af0c3285992ba5cca498e08132c57cb888129214ab29866f818eb2a5e142b894917132c2e62947f4745c4284106106d789b4bd930d7ae226d6f1712ecc705e8a714a6395f1fc3265c4830c55cca33d4db1710a5524b98529b3474e916d23a2da1668e9967686d84fdb71b763c6f10631e2852f0bb92f6bcbb08d96e2e220cc31b61663152f5bc2ca1426598663c2855337c36c5b8c325e5f85483d465b56322b298f5bc32cdf57c474ca8d0ada5955d15f5cceb5042e43a4cd1ee35425e66866917304db05957f2dc2ca524b70d5a825256f302bb9a716f0b524cc0abe1812d4295414bc304a994136ceb06d9414bc5d86286b5414bceb2b67a8d391737d37)
(br 95
(k 8 12 0x2dc6d85485e9b66185d8cd3543543550b0abad66184c4a11966d9be1da27e758db1be55c604e939a68caeafe19a186c08df1dac8a9a06daca5086a8d29863326faae26236ccb4f55f17f2d237d7d032cb957c1da6a8e90334c31daaf9d6a687693f1866d9495cc17a524ed16e22e2dce90b79813ac34e758bd0eb5955d0eb136638a49766d87b9aa14936c6a9be9b85b85249d0c70a51865497a2ec629b60d530c30ccb3b431ce90b79963b42940fe294c89525e965165314db3ac29436ca11710a13b4c30d52bc14a5c4c3594284cb37d41)
(k 9 17 0x768a53ac618152574c33acc50b30af1a516b5bcc766431cbd0c3191695711da32c32cf73541d4588bd3a42de2fec196b30c196618f50b89aa52abe15f102588be9868b8619da6f81865495d2f4524d519617a3558f06f9aa5bc5e9ea31e32c4bcf5314d29934fc548bb12f0bd68db713f0f54bd9f2ce1672ed8f1671966f8c18b88bd29232c54ade2dec78c88b79ea978659bee190613a31d832d29f81bd835fc1bc34aa4b0672cb5ade2ec3140c263b262ca5da5e0ed2ed8f04d9d630c7683ac6f314a918f0b118e32c2c4c31da2626a8de6fb5e0cc9ea18e35462ade2ca28cc304897a30cbb1529783ad8f3b418a548c7b6ed9ae62622947a8186184bb058b2263b563229eade171354628c897ad28b2aba18a548629311861712c4f537c37c37c63a62294cb57cdb0474b717a748ed0bd04a97a2ca2f48eaba3146f0f50f509533497ad630430454ccd5747d0f52928b86683b97a282978c529c12a5e8c10b711e5d8c53b4db06395d36cd50cd15b2c456cc50a51b68b8a49da354df4dc10e28cc30ed13f2de5b9d65cc7a85b92f1493b4b99aa17a3b4b99d22161ea20c59c41b6661859ca4986768524c3354df09f94127a3d4cb05b82954327a6185b8c35e4ae9d66684f4cd0bd31c2cc3ac9e8b7986a09530874fc4f4cd32ced0eb0c72822ca9e98674832cb10b594a2843d4658409ad28460c5d94ad985d9715f4c30c71666a84f4cb3b4df57c3ac2f4b705e9da3a4c70ed3543b4df4dcb5)))))))
(br 178
(br 109
(br 102
(k 8 14 0x10e1021a72c49b18e2ccdf187182ae828c6930e4bcaf95d29c29251a2e17931e5ccb794e31e5e42845c4a745d5f0a757426c2b48f06a48f0eeaf8b790e5098610e18f204ad0752cc2cc1fc812b6be840ad25688726c15b204ad18a518524c895a508478409422de5189b30c5a4c51dc538891692145f4a30ad18a4f4a12b6589be6984d863a6e18713f5e5731875a44bd3709baf2af94e2de1825c53f0a757d5d1690b791e10e23c7708f2955f0a312f29d7330c63d7126e56c26cc788f61caf95a04523c1dcc79365884289b2944dcaf94e17108161d5f19915d56d3706d102b49426f99207f2845a44bd3714961c3325c5955cc3155f29c0a721d5f09b142979861422dc2847f07f0c557c4dd2f1435c4a71368b8314c113f56d5d37427aaf96f31e65423c314698c70c561d5f30c57c5fd6f5744e431661d5f15b63d4d45d23)
(br 97
(k 9 15 0x4998e508282508dd61c374bca4630e629460b34ec5094930418ec09730832ec13931ca11461af28418a1f4a161c284832ed41069cbb20c4e424cbb5cc2ed871d63044e4a33740a124c4c8dd093132204ad040942628a72ec0ca5d92273a5e2ae1e430ea084e4a134c8d9221423997e1b12f24e42455d3ac1ad284e10c16a429214a6e8f51874f4a114ed28d79436045fc918529ba9c98e17a2d2a18282508c118ad28e61ab314d985b8a161d39048b0eae9a614214e608e90f52f4a110214223cb11dc4c8508154a120c4387a89916210e569260f5284504ad16247b5e1ba1025094a0bd34c304a128217a7392218930e3b861dad2babf969314bb57c48c27a918a49ba0a32dd4108f2ed8714130e6982853d17627a348c393d34d5f06e9175045249eabe48d710a093d2926997e0bf98e2fa518bb50427a50cc71ab2ed5f05185096e106284c7505731412fd2f0b9a8648c2855f0dd2bea98528dd2e6a4982b78285872e25a4be8658ca8a51c21627a83c8551226a82fe57da91715e479314a150461c61d7f17d276b484c8b117128452abe648d48a1afa2ae16226d872fa5bca117d13228458abe6980ae50b0e282162c3b06187264589761cf60c1e4b4b2e18a2c4bb5c426d5b39cdf)
(br 157
(k 8 14 0xdd26e07f25e25e51874abe4cb0e0853ac1eec394615b25e16ec3946bf8314911873225c4cc94a0fe39c6e8f51223147f1691f4a15fc3248f2ec1667585cc6f28c73a7e17617a374d2b1a61c9cabea082cc31450abe758b99462e64f4bb57430e518142a09463f8508e72ec0a52ed874bc3247395d4fc2ecae98757ca706f0b30a317662a6e2b607f26c518de306146d38a7176c399217126c598bb17f29c162bf8c51fcad853859976c39ce0d99ce3243257130e5d85fcc5192284a757cdf)
(br 142
(k 6 10 0x5e4698568a4b0e628d317630e609420c9a92c39927382f4e72a619228469a86c88508176e0942a69935a429cea8b7a2e16e3255d053aae18ea9860aba2de0fad298d524a11911926fa6e0d350c1cea19be5757d)
(br 122
(k 9 15 0x2ec3145d87f39c244538ad34c5c4408528991f4dd0dd0a326434cdf0d8b1e0b9b1ed8999322b782ecbd102d283148137d410c556cabafa14631e5d81365e8b31ad3154134c28c2ccd31e434c6f8bb1391b32b65c4df176629ce14618f1ad31e97a82b783e8a71325d85daf25ac29d813245ac0fa5db166eb5235e28628c295af4bcc79691412ec31d73045d4331c5d9ba03f98a6f82b4df2ec9793f39c5cca08346a091e29d8f0ad09b314df16b30eb79a60d69715bd4108f63d2364c244638d31c113d1464c9390990994f4bb61c4e49faf227e6f4308b887d2d6638d366448ade31e132cc9760ad2ed6906a8c917a3145db96d285d8c506f6642f2d684c8c70de5cda91ad694bd4e5410518b78b7b266397f50430e5d96953431d4345c6e41a628c488b5b7ab78b9976a084dcbb55c2f42f4bb534352655730a0b82c39794e4322a097f1415cc4e5790d35ad3f29c136204c51aa13631c519622cc5d85683f8c526cd337ca1)
(k 9 15 0x5389b0c914e5e850ca714314e6e8d797e5280dead83797d61c326a0a5e649461ba5044bc5ea6e14e428528a095d042aba379ba27e35e4fd4116f4dc6652f16f3025755f1f4c72842849105890a06055d4f4bf15a17e5885696650857ca09426589b95b1962ba2b4bf18728c284a706d199524a5324df0770ae8df4f4a10a13742dc8505094e6482c46917d292058a826fb26c38beab609b0ea604589be1024794219352456d5d2dcad1491491fc1362fc598c2a08215412ba3797a6986a5370a118a5cce72fa1926a452abe322604b997d0bd4e45fcbb2fc54c5b5490a1302a6b0e29a524dd0c914d61d950e726e5a434a9fae216957cbf93f5e42f4284bf16f3745249eabe3158729c1cebf84fda71a75fcc3a6e5cc27a1c25f9423741824f4a16a55f2faae82ed916bc5db06d98c8ae20fec5abe2be3064e5b34fc362142d2abe64cd7b0e36615d1fd5f2b615d57d875fc2da644afb0e1ab57d715bc214598488992fc6e8b68b118b2de64cb30b328c1f428c552ecc90638bf0852ec2a8bd72ca10c92e20bf1663097a18e508648dd6643748129464c2ed8b0bb61c654c3ade62a5e18b34a34cb70a734a34a5f8598e92f462b5236e34a8d942097ada5e85092f3145cd5b4e439c28c8f1a6c98629715bc20c73839c812845a55f16d11ec38bf18b2deb9976c7a8205d94226e5199217e17e4283f885142649620c950434ed4a6e5f42cca129461c146c3942142af8508a990a5a4bf0b11416a4508d4966738a0b26187504a195b5f4c537ceb))))))
(br 94
(k 9 16 0x26e5d84d93b282918cb09919a26cd309197654d4d2dc5f52126448c1429096e5a8b7ad618f48d4113f2721416456f28c42c2d4b7334d30909a612315e6999a6183dc5196b34c3dd4132cf50a68a6972505230c70c728ca08bb32430cb50c72fc6282d45352330c9b9b5334e90c70a095d31c5986395d05098ea0946648cb1863a4f5284c30e92bc25e6393616d334a71462cc5b84bcb33dcb506498e9b89bb4a2d4244cd0c890ab4848a822faae9816d45684e57d0cd5acc315f16a4e4be8705392f231648a82b697e0c79462b485058a82b7824d870bc941645b30ad9532d48b842a8215aae96e5f45bd6b2fc57c28d73045c9b195b53342a65a9413dcd33844dc2dcd31370d32dc2444c8a718a294bf2fabc817e5bb0e2a66989785faa6b485c4cd1d261c97abe0bf57c5b97d6c40bf2a69b96e14a17e5babe26e57c66a5e5f5792d4142698daa6e5f462aba15d25e3164bc74b4a25ec9b6a16a0912dcbf5b5410be84c98e32c5f80ce6697e31ca557c294be8bb2dea089c97d2de699861062cc214af14613f5e4cb1531374bc9b0a685ba924ecc096d18ac38b997d12f2bed29815e4990850e10c50a33d4bb6c43156f1b513b29438452a5e3221427b828cb718e979ea36a5f96d1842ed695045046d53b18a18a304c3abe18ac1953574c93ac4fc2cc618bf242758be8e90b52fd5d181149574d31831d23149095e10e1d262830cc52c44849782fc8b56ceb0be9d63f85082fcc1b525e54124422c758af058ada6196a2f269a72116058a466a8b70b33242cca088b314af08b32c5045f8588a70915e42fc993142cc908af1412fcc9121574eb0ad34c8518f10260c579231863465e4aea421411220ba5098a30e2daa099230d2f04c98a30ce92ece7)
(br 99
(br 100
(k 9 16 0x2ba0ea27a1d2aeb52141284ae9762bac38a194d604beabe30eb585c4285696bc8f96f14d28cdd17f0a15bd4109e94226c519be29a294cd61c504d315d2e261cb78df2c41626fae2c889eb064841dc1d4931427481022a942294cd57c6445bd832ee32266460abebe86692128219157d430d6abea6ae6618bf8d3abe2fe6bcc33055d2f25fd5f15f61d491914fc6bc604aeabe61d4d0c8ade34a1eeaeafe1d64f4748749c2afa8227e2f6af9870c11b12d2b8857b0ed78a0a6ec189e89ba9230ea68c88f71d2a0ad626e57d532dc27ac38af8a338437c6d5412fc4f4a199a27a6b4c89ea13d3d4d51411af2be9e92134c33430250a7a2fcdd42c18674874a7a15f30cdd0af5052313706696f68c68d7d2d20cd50d7330c34a15a9f8bb302af81d25da86334c9ae64dca9af21910c36b54d13d2fe5e5531811269bb0e2d2186a9ad628628409b1f46bca569450824c8513229450b6e0dab5e49b2630e1eac89a92fe5b56f3ac1861b426d713d4d503eae27482145ab5a664664a5199284e15052f)
(k 9 16 0xcc97d2926e94117e142504669aa5286a962085a8225e9bb8252421654d2f26e25e3355f6644dc42d411872baafafa7083ac57cdf2d42043c83eb324e4dd0e90d350c1d234cb125ea08605432826eafa61849874814a40a9a173655434bc3aca4942294979ba1392d4e90b537d5f0c19be1026e84e4a107d2d4e950457c272af9d26998625e5a430c9c8669be1aa52abe4dd5302925a92613924cb10932855f15f54c4bc509020499d25a8204e92849784099a61816aaf9414bc6e82cd2f2fc57c9baa6529c20de19a14a5052f5cc1c24997e1c269a16d981b52fce15a42fe5246aa2e9b84f42952f384588cc9aaa082c46a8c392f162708645873a469a826181493a58708b33461d2f30c30c704ccb0e604a50c38f72842d4e90b52fc294cd0e9187334c30a14bce13756b11d03e9d2a08379410812923e9c218613d504e13543ac2840b24d8a10509eeaea82708af85249e91632a384574b88faa098674857c9789309354ceb4dcb50e91820c33a44486191e5a87485acb515f30d3d28404f53923c9305d1ee484a12d4449ea2145c8588f71ea6a856ca09d22e45893d1ee569a609b4bc4c8c30c33355b4bd0b12f2ec4997d16b664b887d16933240a5e358758ba27a27a708f2181384d79ee2ba2147a9465085bc22d5f30c578cd0750a11f444881384e905a4811462944ca9a4fca4a3e19a28cc5374b70cd1392c42dcdd0a323e28227aaf8a6a3e7484e4e90af9429e99a27a2be5bce934cc30cd35523))
(br 64
(br 115
(k 9 15 0xc5172306644ada7618aa0996322314b896634c2fa9d8beb06306a09866f89f8b695b37c2b6658b50df50469b22c9862a720fa37caf8ab94322e30c5a941644bb0bb1ba22e5042b6ae9412ecc50bf98a2bc5048b2726181fc6286295e2e49b04db0e4744e4b91225d8d98caa822825f58717d366ad98630e5c4b337c1c2648b717622e5749f8b895b37cb918728237caf07515b23e56986122588be9a9314d33a43243d45c8a10b50b9214c96946545a58f03d5c163d874e4654a099615f30e9c98615e1b12e4709a63326a457992ae87485c98718730d5f15e63cbb4f40b919564cd3176324b515f15e5c4c31712faae847d392ba3245785b5392e447c57986c38a985aa7e62a422720539832d227261cc3504af0b51a516ea086185b58f504bea7234ec99d6628dd03145990a758a71412bc619922861b150cc50c50b50c526c314a13ac314748ad2bc1dcb489b16d324c30a12c54116d0c98c3142a093b1f4dd2ed2f)
(br 112
(k 7 11 0x16a5983dcb51be1be5184ecdf2bc37ca73243345a81f4c91ba7596e2de5742bccd12f30e518df02844996a758509161926fabe12f2d45bca30a1334dd30c23e66866942658ad98710b11e5a96e286525170dd57447c5799114261b622d454d950bbb2a618beaba5bcc32be54c85b0ed699a36acc9c1292644ad95d2b42dcdd3a452437d532d67b8b496f31e362af85795f2ba5bd874f4d3)
(k 9 19 0x6b4f4518f719a5a91f1427a87a972698c51965b8328ad15327e5351d0b705f51f22cd3334629d237c26e6f8e90362c89413a466a2e699620cb0cca166f8bb29427a5348b99a3dc658eb2dcdd061c7a8d98b7ad6c89626f8cd0a50870bb23c284a348ce915f02be4784798aa09626f82446ccdf1160b137ca114aaf99a5a8628cd061d3d4e423ccd3d433419a57d393d4c8a3e13d3d56f0cd2fa6f866866866942328751732be5f4c89412b41d49c9622fa50ca098a749a60b103bb32529762beae84399a3624f41a6c3ad6282beade10e33429a4398728c56c36ead97619a28d4d2925bcb747c33457c504b714e2840eecc94a5d85057d5bc3345d9d6978af8cc8a52d2c88b58d3b0e5f4af99a30e5f41e4a53a461ca337cdd30c2da3348d8629766183791f19a3265bc2bc2d4b73342824f56f0cc9b12d4cd28cd316f32cf5031ec99a61a6b78cd3d4f705c8cd2ec578628cd12f1cc2dc47847ade5181f462ae6579860c547423e8e85799a176af89eade618d48c32e4d33a414342d6928229a5058716954c1832b661b4e32261c7b8a31bd3b06f4dc4ec2c45098613b2c4509720b123ccd57cdf1370cbabe5ccbe8c1ab6ae85a82ecb51469d9531712b618a5a96e4bda30931992e25b82a69791e2dc4bcaf2d58713730661ca98c3abe2ba61c51a7630e9793230e059b626957f15d4fd3b2de146c78c38bf8ae84995ed78c8ade5baee2ba1996a4bb57c2da428d285bb6215eccade0c537a2a96d2ed2f5040b11bd3b050946c385dabe6f830e6f8c19a75bd412d230e698b7ae616f176c38c39beaf8504af9be27aae8af99a1951eaa0adeb88574af1bead85d85db0e11e28ccd4bcc33acc9)))
(br 69
(k 9 15 0x17d2b415a329721727a87a95d0748ea5699a13717e2a66999a7582fceb32cb7053829a66a3e8596e6e86e9be22e3ac34ccb18f1695acdf0d3374b10668b73d442c4f461d915ac4dca537c18a6e9966a85f83755f17e5b86e9410bf5accb028285ad657c5057d2fcdf0aeabe5f416ea48930b5a92dd85a96b2faae9d20bf31e498a98ae9871496cd5f2dc57d7d6b415a2c5990de05a97e6e8588a11b4931415f457ca09532dd9115309357cae8aead69e9a67081873849316e272574669d627a3a4a52d46f80da708b599a5f8b59beb481ea2fcb137c37cc51d60ad96a2b4b718716abe96b0b74bce10df25e2fcd55041733a49305b9d261cbf24c2722ec932c437abe33250cd7afa2925f51f14337c1c1644ab9beb59a6085b325c5d737ca517e1b32ec49abe1be142d98de049b0e5f8348c136661c62abe1495fcaf0b995e8f96e1571874eccd2be332574e917f6457d09eb0e2928f8a486f17ebf86648fb0ec8ad66e860429ac895f3345fcbf15f1429e9ba14d2ae8f8bcabe19a29a8fb0e5fce913d2be2fcd548cc31410bb2be90862a7e242578bf8af4f41fc314af3a42ec2bcc34bc474c08bb0b5384bf0599aa3145a8c38b49b164497b121961493845797e2929e92f2b418a74870b2248497ae627a608484f527a4bc57976c789d85f8384bf5fcc7a821d2c886f98731e2ec9b8d6a7232230c5da76588a0a5e4857d0d51d22a6908354af31e5753d0bf95e1d28f9862fd230b51860ad34ce90e9374574d50af3141d2a49820bb4f46049eae258858858ae223e5d8e96441866285d8c35c52f11d1d630cbf0659ea2c45345e43cad262861982355212dce7)
(br 89
(k 9 17 0x28254c918b70b91ea0a49ea504b70a69ea50523324474b134c29c4dcc3849abe30ea98d4a762be10e9d92f2d42765d824cbb4bcb787d37a6544909311eb690a32a1f55d504c90a48c1574c3abe54c6553b25e27610a2ed2f504c926414157c9d84dd7908f1b5665414bcc929411e16eb7829976a085b48561c53962758a085a82de4bc6691e5a8479826486697e75828228274aba0c53a497ade1ccc919a5798606355f61cb50a123e5c4bf1411864dc5f9626f8649410f74dc1d4d30c337c0932d4bf0a511f2fcdf0b515e28cc909e8cd2d42bc6fa820a12d45251f07524cbf30c5f4574a496e16eb595334d870b72ba5f437d170b554c3253b0b50bf2be4ed411bed984fca0b3217e6649ba9230eaead63f8518eb17e2d629c5a99a0af3245bd4130d2f3840f216ec39a62e230e4dccd2766f85a8b59be304669860669232bc5bc9ea826183352334c34cbb14137cf53545fc5795f23e2829f8c88c18da4f4749be1d25695d1aa30d3d17e27ac58162a090a2fceb0af24430cae8e924217d3ac4997e5a87493d17e354bb0bb0b72fa5398f14d47cd3050b225f4748c797e6fb0e13d14117e27a2fcc915d2e4853ac64cc084fcc9574af15f0b129c6053d23e698c78c795e2fcbb03d54160cdf5c44f457ceb17647c4844f55d1d2578539834fcc782eceb2fcc10a08b51867586293f2440c2759821411aa498398853241aaa085fd41325832bc24c64864a820b5192a1941314bb4bce7)
(k 8 11 0xd548c192176af9d2618cb0648b90c396e5a9d20e261829c5a91f2dc524142afa726184cb1e7a9a60ae9929b8d32a62e65f4c33ac16a5d857cb532c324eb05fcc93ad5d091176618488b96249f9492d42d57313f5e431429ac3a3e1935257929c2fa47d39176618624c6abe61d5d34ce715e374b71415f4918a30669622dca4b1e23e57cc33a45bcc79c26981ba668bea5e618d52ec2fa7484999163c5d92f39c2ec2e2c8b1e14a6689bad62babe9be04d99134c518b597d2fce10b117d30cdd0bb18f2c431491857afa5f8d339c6445199a2b499142618a19723157d06999ab585d8a32d6588a0937294df1b517)))))))
(br 210
(br 158
(k 9 18 0x2bc6fa829d9922e4192cf8b9187574e70c90c91ba4bceb36c1ce6d8c70ae9ce649da12f246768aea166682ae302335431426e9860992ba5c82e5774c4c08dd39c0fa608990d30e7304c318119a6e9b619a584c08c09ce7686394118f34c57c2855715e5bcc30a12ae5f9810bd98315e604c339c2d6ab8504a15a4ae8af0db12330d3b057857952619ce2c22ba61d8d282a485ac39cbb92f61d4d1876b437473b2a3b5816bc1a1574e70a95041522dce7535310539a62842d242d5f55c22c32a5496e34ce709796b30661b02c59c24a874837ccd17218e748c3859a7618724d5f0814bceb3242e49915d0dd2d6c08cb03c5812a41be54ad2584605491615747513b29231a574e91961666f91a30e0faaf891b021be6593b6b42da788dd24615ec086e926284ab8cb654c31612ae050952705b95a45dcc1aba2be60cb5a920b7525ad12f1be102699ad63c55c50b2a2d632a48cc325e1862de9198f6b5813843ac658658fa30e32c508953ac5d85995e37c7d30c2cc698a08c3b065dc5a55f0af4bc3a55b30ce1057c9530c285ad1525c8c08751a3234b6a6232a57c4c5770c3aee57cc90c930ec18ca8655612febb8bfb0691aba7389d9ad1ce246186af9410989026585c8cca6273ada17230624657cb332c17f4c4e728437cafa76ae8548549ce25423d23604ed2d430e858bbb2a4bc60cca9ce30e3424bd9519560c396c392f5ac9198615b5dc56d8331ed6839cc38c195f30d4963465439c16acaa82e08a099550c1c2374b71ce36c648504c7b0e19297b8219257cc78db50dad5b45dc858e70e71925ac8d09518331ed6a8215f3845042dd6b2343464686f8956b4ccb6656cc35a4f51770af30c18e858db24629a9782eec0b32619ba5242a478c30cdf3a21ba978cc92f37254ada30e42d4957c302bba6e09d992b6837cc396617ec68e90e958549102254384910b31861be36d8f0af9d636d4919654999504a5)
(br 166
(br 106
(k 8 16 0xb68df0cb3c5ad0619e2a48a115b5ccb08dd2da1ba5b48537228423e428c51912855b6b456c1ba46b0ea497e19a47c314ed1ad07097e48d9f306c3aba16e3342da66a46284738f12f42845e8538a114930c1426f9360f252b0e3b42ec698df56c6247695d4c41e429cd319226c5a4a1334db1870b92f461c504c72dc61c669b67b8c89690c71b639c45ccaae615e2843751f30dad0e71c23347897a978af23e5258d0a528498830d8924418b6a4a4b1a0f2509c23063dcb91d51736a59505ec91a622242dcf762439cb932a5d867ce11b61727bac21c22822f6ab869b1e0d34c44c4af39c48c69a3ef4861931085655ad6440af39cb90a133e5ace106ea9213673b062e616e919ee1865cc1cca136d5d05085f9167085c8e130d690ed1ee2e65a4284db18f5acd30b70c70a73dd1f0912f417ac5ad22bd2333495)
(br 82
(k 8 14 0x25e22e30c8e9b625ec8861ce1062b0e7585245d97e748758c718625e548c8aee624ed11d17e6fabe0a90c3adaa49921910e12a4c92f412250996152184db16e549c21c248862a725e85e92a17a254a10c909538474a9232cbf50417e618a49be4bc37ce90309c130c2f50b25e524cd3c432c31cc48b728219f5057d116708af8bf1e2644c306d94e1e247c579866681468f8bb30ce948c18e2c2604cd1172eca492a70456ca492f20461c6ad5f1493122e647c51851b0ecf8a4b0623ecabaa32260cbbb821420f2ea89c95e9798608b1be669492a4dd)
(k 9 15 0x17206dada39ceb0fa2e4c90c91c12a4e1064ada6682dccd0cd324334810c89811642dc97902708709526e8708524db30c1da6187696e0eb2f4db0b49b62d657d0b1694bc5a4b7172459690b7142548509462bcc308531e52541384bf0618b73a41891865c83c99a7498e3788b19a18e5b86395e18e5e8ca96b2ba5f816e8f98e2bc2fca330ce104797a2fcdb48c048c8b2a43acb709307329ca13847697e0489c2758b915e5e85e84581e4b713a7585b8932bce130ce7011a748f72e4b709939c6d85e88f8930bb57ce918136cc308fa160b747c2ecaf30c5e8db33423e2825997a2dc18619823cc31265ac8591623e39cb72e457c30d77093504504850a747ca108595f23442c871b60a757cc30c35dc2bc8f96e669c269814234e5ed491f42859530c19147d0b25e19147ca4821c8128416e3c95e6183b8a136ccd0c302dcc32bc7d39c2a44bc204c32dc31c30cb72bc47cbf0c590a2bc6451f15f524cd03c83795e0f2409862dc30c4092f31ca1384dd2541423c4910bdad28e8b91d22d22b6c192f0a0ada7688f986b68b9262be85497d2d22da28c60473a5e6a4412f42442da30298afa549b63a4668bf8618db34c604bd8508e673873a4631ea0969255e90bd18136c39cb4a5e2821422a44ca5ebe85f8b70a95f45c9813b42fc5b92f2fa306c0ab625e13139c3ad2f12f30d6d1725a47917d3a42b630c979022464bcdb1233b4cd70460c5fc6a42657d3a43126ad7f36c17276b067382b66db566584a8af9390e748cbf17d3a51f0ed24636cd4ae60c32468f861ae666aba0c35a40c3b9a6da3ac086d9222e49882b661c3f9ce5f873a5e0bf30c265813757327e57ccb857d972b6bf98330e63c57cc3b026d82e56115f19239d812ba7496e17330c738c3b7a2b61ce979875ec6583a4c348deb06e8659b62ba918ea2464085b8af12332c508db30ccd6b4c5)))
(br 142
(k 9 16 0x15f068d7f5a432ab49370db11f17f5a4c339d5b2be12f56d711970c95cc2ec578db39cafaba9d84bd730d59912fc2dd790ed2da2f237d915c55f0cd15f5e4d98cd3846a86692f32457c3dd892dc26c5f9ce5a8c79b618b36d6b06dada644b89beb482dc9d85f996af82fd5f39c57d735753f12f12f1b66482ecc50c314e1aa30e654c52ed6d0af3a418769d6d0bb644be9b6738b686456d36cd350c34e67cd31171b63258f1892e25f831e5a97e0c31aa5fb0e60c749ce16e60c3245b8186c3af25c4c0b7616a37d83334187324c69713359f1d2af85a85a96b3842fce714a2d63dcc19aa16b3042dc1f4a161cdb4dd4905e8e132c384c399216a314df0e117a324c7b2206596a3153b3b45c46594904c8b315b2a4c508b1666a85797a738324b705a95b39cc53ac0bd0d42f4548ca5a8c796b16e6a9c21421162da1bebeafe739da5f85d8598a33242da6a8c92745482da64a9232ca50911a61962fcb8991294bd04d0639aa32c648e11f43283e90a508ad8ad94217a3f8274e10e12dc528a1322c38c596914232661d792fa649713d427e73851863942378768738fe2da60cbe9894ec3d49dab62765bd711ccc536c1422cc2cce10c917e658509aa31e6996e11e09134c2cdaf0a1354b72f41421aa34d714fcb797f0f561c3245097163cdb3dc1be528bc9920e72e23c82cc4e9ced398a284314bd3a541)
(br 182
(br 151
(k 8 12 0x17e1ce628dd0e72d25cd3f0619ba57c0c36dd9539d3b0eb1aa0cd31c6186286d5875ccdb1d62f2b49920c929420447c7a98e618639aa1953d4db3742ec1365d98617630ca715e5a42ed9539d4307a986354704b88d68d6bc27a9691a12a42be61d3b314314da8639ea5e8598f717638636ac39b63158f3244c430c6295e073272628b5091354bb13118632454b4e598b73ac4e85a5392bcc50ca89b2d2628989aa5db061390bb69cc556ce7131060ca94c4272629862ece72fd41)
(k 9 14 0xc3a7610b56ca1b1e1c263c6f8648bd3167a89d9233b541030cdf1c21be70cc906f9921a7324c561d410c3a7642c1bec39867885bc70a829189f9493758332a739713065ac42c16a599ceaf848c37d0b4e433e9c9a739c47cc356c5cc988be986ab82941ba52ae26190b098b1e2fe5b9cea4861d712fe08b2e53f04fce769c182a4afe9895b19113139c5fd4955cd5035437d715245c4cb30c32ced0ed1922f46a830d7f17f6b41526189197a22d9f314e714918739cc786ac7f0c33b58b0d6b562b6739495e41aac38ed14a599c2171314528bf9da1da5c4d54c5412fc2dc2e634d1705b94e1be52abe6a9230ed0b51e26a8df4ec5ac5f4b5a862fe34e2625ab0e3042a45383b91f2954357c55c47d870ed30ebf8df4ecc305199216a13664a862dc192a19aa1c23c4bd057cdf50c5e94a0c33746fa768599a16e48c31c4ecc905fa4616f48cc79a64ecbd5042f4b58c3a464ecd53dc192335ad05f8c357c27661a46374a513b13b17a0c72c21d64897a524bf02cc795244eca905f8c25e8bc9966494aa086e82a4eb324e70cb17f48c5f5430cf9ceaf97d17d67cc32b660d390a085bb069ca7e13f39c16e7392350531048d412be648dd0df3060a7166c18c1b2a26d3f0bb32eaf9ce9d83753f2766698a0af99250cc3069d433249fa1617a17f286518b497614a6399219262a8227e2f2a48b8a860c897ad49930bd5f42f4b7504d310b1866e829c8116e166648bb0ad9024e8dd09dafa654ad9521a6244548bb2f4e73d437c37d3f0c1286182b8a620bd2b67a87aae2a08b88c1524176b98c8923504ab8cb05bb4e32d4930c3dc5d860d8737c3dd231ba9d829cc924626ccd354db))
(br 174
(k 9 15 0x9183ac6586a9b6312c1abe9f86d86d9966a460c6d9d6122579950ed4c470a8233e36c356bf8af97f1d66d84c4bf0bf5fc3159567d410db1a75fc36d714fc69cbfa620ed4c4b517d38541070afe9f89f95f2e44e5953a43560ed5fd3132aa0826276afe7553f60ce7048cc31232fa57cb94e46693147c1dae793f34e57cd6ae61d235a3a464a820c31c2c49b6282d08354d7a821ba39da10d532461c61cd536d831a11c22623565fd830bd3a4b70d50234c31c24a8d52dccd0d49a76ac3845b9a919abf9b6af80cd31d5f16a0b5744d4b0e6186d9a915f334d50cd18717f6bc951d270ad6a48d78758e765c32e768ca9ba3846f9461232be30c5d9da0af30ce1048caf16b47cc319215b2bcc395f27e5b9ba1610872c2bb9da0ed57cc30c332457cb73ac61c3553737ccd12326e39c61cdf0d50e73145c4c92e63753f1973566255f36c2cc2be619c22c26487097a37c16a2bce10e13740dd30cb71da668709724a85a8dd1b61b64ab2a1022dc7685f48109f9662eced1612fa2dc76b2a7384899536c1f45c9922f4c53a41776bd410af1be9b8648d565c2ec524b71b637d8711f33e69d733dd3b)
(k 9 15 0xcfac26242c26b4c32163462161027395e47c73986295613a47b8698dd13139cdb08b855ccf9166199a1866d8e75a416a738bcad297a8633e3dc36c2bcdd06fac2738334c31be39c6dad2a1a761d5314795810951e902bcc33a4b56d4e1034c8592a748f72e42e4738f70c336d430c5b6a5e40ed2fd9f1ee3a42fc951baea86da8618618abcb324bca54e40e923eb08b09be60c97a76ad863dad1af332d498b073952152c78c79d50e72a42a4bd2d5b506593b3159509d98a076afe6299617f384950a917f1024bc2a431ec59024d8bc97f2644bda30af5dcc50951792fecf8c7b063469796a73a621962de6d832d7f60c1e2da89c9b69782f4db0978a13acc90af37c6d4cb0cb3158f0da99236a192629d61d2618e10c799f25e64864afe284db0f732d3b2940c7384a31be36a63c3f86589b0c51bc63afe142324698c75bc0f2629be6d8204294c71b50bd2d46a43c5b5204eb3243242bcc539d2f05e4eb2fe648c719637c2865e45097a6d8638bd384f73d541))))))
(br 122
(br 166
(br 192
(k 8 14 0xc39230df18f644bf89e9916bc324cd2a43847385c8cd34c5fc63d1f3749506cd912fa5cca970435e648b995f36c5fc45cca9b691866b0e246548c936c2b66d97a1522be5e850986668788bd1c139c5ea2e5ac6b58748cb10d31532fe6d8588c337436ce7255910c899234c6b5233dc32230e6196b57c61c39cc32d68f8be9bec1830e254c36bc39cdf4f5f50c90c315e7385f4e76552f15f1d612a07f36d5f2fa6e8f10beab61864a85f4af4bce70618619b64a9a60e70bf9466da2e5ac1ba334956552379425463c30cdf10b186d79ba0c931e9e8c79b61873252f39c325731ad2a61ba324cd25e60c6fabe23e0d361d5f32a63c36d1748dd5)
(br 180
(k 8 12 0x31c39c374c75045796228c63a2e16e1623552331e4589c83f9766d82bc48c8b30ccd06d9ce6f848c619720df384738d69b6508d68f10c3991284bb32430ed6846986668da0659e215e2ece72c40aa17c45c7f284db06d98f61c788d328c1a11fcdb0539b61b661b0e9c830e9194e1928b857d2330ccd2f4346d982e69f98f29d95057c7f36c73a2e18e17f37457cdb6cd6b05acc32c4708db1ce6f8da97d3126c4186335b527ad0866b2a0dd1ce45b223121b6b9b1ec39521765f4c68a0b6a0caa466189185e9426d85d9ba1766985e99afe8549862dc639c239c2e4d305097634cbd1b50b92ecd518f0ca8c3645230459a6da99af488b94108b9412f42ce6d88f86dace6e9621865c8738d31ba504ca9425d85c8c897a9c88b8db07930ccd6b495)
(br 156
(k 8 13 0x5e8957342ceb986e9671730a159cbd505d50db0dd102afee69422e40deb3942a08a09ce3c4c397ad68d684c9ba1ce54b6a25e36c638dd1a65086998a0c717f36ca11d55cc6997aa085fc97a827385183f9b691b8211f5cc39d7737a62c37434c306a098736c2ce6d9ce5e86eb6afe83746998637c12f2f4a150417a3f9cee08374db0369721322e49515f334c33065fd4130e1b631d5f0f130c285230c32ee698244db39cbd6b5910509b630c186b99a6152739411e2ca86d8858bd05197a17a6da8211f204af986698628c392f2f4e706199a788644a93756d)
(k 9 16 0x1622a459d870af8d397b61cbb39c30c1626d9ce6f87b8db34c3745d8f708d1ba58a4616724658858b1e17a979e20b998f0a757dad3343749506aa46246668d309539cbd123192374a90dd16e16e5dc8f98f2ecb381ce649231ba548a08dd2559511f09535aaf8cab1e66bb618747c47c3252f6d49f92f6d456cdaa3e2eed7bea1af23e7a497b6ac786bd832f6f2848b9a1ce2ce47cc79ba15264854a46cab6e1673744bcd50c3ace6484099a0b122c51823d8759c6697a7886d86ea2e63c59c6d9ce30eb59bec883166d99238462cdd1870c34bcb38951b673857cdb15f0bd5dc254b71b623e859a60a33246d8c3374cd04a9a60b7254dd1870dd254e70e71922c44c9b65d81d639d2f7042c46692f2f4f10619522c46d8588db39cdf5f42ce3dc61d910579864bce73846d8638b737461c3548b84a9ce2be5acb10b130cdd15f07f374db0dd1170dd61ce71961951aa4a9862fa35ec39b132a6da465d861c9996b0db3746192a1b65e8b934c17a9189196e16e15e919860a9374db0db0a91626eabe2d614e858254a72dc2463c8bd30c6d9a666861c644db2fa738d337c48c1ce588c30c331ca919a123334738669a632cbd29278b1a1be19a61818ac38c899236ca90b11b65d836ca90c1b1e52430c6d952c39be0b12b60fe6d85fcdb2cec38234c34bca95f4e70b3b1a684ca82c58f62429418737cb120430c649520e72d65897ac88c38af33434c2c4df1520c334cbd18739d7d1910c339c30d870c71ce53a5e7886a8f10f161c3c5830648bd162c79761e2c58508589e24bd8932a0478af2f4bb64432461c2c4f10db63c3ad2f35e5eafa17d2042c4a114a354df50450439c3687397a17a1422c47f36cbb056c56ce72bcc316b32c5fcdb2a4102429a617f45cb58618479b6c38618c8b0eb6861afa102ca99a0c32bc4f4ad8bb39c67cc78bd34cf148dbd))))
(br 158
(br 180
(k 8 13 0x1711beda85b8b15ac254508b587398637ca90df2c430cb5971325f51d456c5ac2a4c32821ce6fb4231ecc82bcc316b37d7116b17157c858e118f30e37ce716ec6a1630c6f8b717f4ec664684669522dd5f0a919a2dd83054b465ad770cd1be1beb5ae20c3255416d48d0c198615f6356b18f18f61cad98d66430c9513f33e5acc7861b1ab896d0c30af5aca085fc6195f2542bcbb94161d990f12beb886d9beda9aa0b71ce57cb50d1abe18e2557f13b1c357cc0b0e56cc30508b136c2be6d9866f898b1e078abec3861db1192cf8b382ecb14c430c5db5ebf82c4db37c15e5bb261b667d8f505ad)
(k 9 16 0xdf0df04a91e61abed78b30e10b7354528db1ad0a96845b8a530d87073aa65dc2dee09af65439d8f2d60c32c413254d5316e69d9535a2debb9862fe859ba2a62a6b598f35a5dc978264dd11e6199225e1a154cdf13163ce761c4bc325b515325e6d8e74dc5bcbf95b2d616b0956556f2fe61a46c085adbd31a19937ce716f19359c4bc57863986a18619be34e0c969d8139c4bcc715e34c738df71c42c5ac64986655810a91ad3246a8e752437d8f3c5870c396b1ad6c56f04996b634f10c30b5294738db37c14e2d46fb32143664286ccb467886f8b56c46356b6d55f1871865ac6c55f48c35433ec999218639c11e2cceb0b334cc90b1354f10d51e22c45bca52ec2945a8b137c1b63dc1be619ba4c8738c32d462c37d871ad5bc3558f16f654354c392364cb16c41ba5884bdb5324c78d50c91863d6deade1af5bd95036d874bcc79af036d8f2059564c162618e70850852c4529b66fb32a0ae206fae26b4ca8518c359cdd0654c30a198e858e7374b50c30af39c63d8132463c8596b34c63c1be73b1631659b220c3073b0e30cc96b4664c89aa30eca9e216f2fe67d9518661d2309d0db3c23c2408859231a739d9f186d6839c48c6dade37c37d8f6b4b11492e2528789aaa085d8c396a19a2dd8b18b5aca085bd870b762cc30d097662cdf57d6d))
(br 182
(br 202
(k 6 13 0x19a6644bd5b0c7aaeb48c89694fc31e69863d2139c39cf14e42e2d396b2e264d8712f684dc9ba31a1624857d25e738c78c7b5a1b6cf83759319a342b7a5eb9847d3b19f45d6950c5a5530f092f0b5205ad2e275541)
(br 218
(k 8 16 0x2c4df0a1afa504dd0639baaf8c486da8263c5057d34c1a63dd4148c57c57cbe9ba2d22d462cdd50469ca986692157cd30b11410a937cb39b634e57d9f133484e709ca822facf95f2a6918fe1ba5f463433ea093f2c4668a1a42286cc9e21b6286be94137c57cd18a1b9a5ad815c450c9f8b52865e4db2d2242334b506db0264abe16950cdd052466af2af93f2ce6982f2afa42186669673c42ae59cd38cfabe64cc7837cdb39d435f45e523036d4345c8fae62fe63c246bf8c4b1e4fd9305e9712c4f10812e26f8704a535a9ca82d98c498f1be1c137c7058f0b15c46245ead2a095f18f4cc1ce5048f0e737c37c36d5f5e5491891ad10236d4106da82374a54e437c73847d6b75c3dcbeb726b447d7119305d9b6a08c98e76b485b1e24267da70498309766d8d699a2e436c66ad21b639d2157d4361c61c6046eae615e54ce70b518e4e55f063a72204b88bd5052f)
(br 234
(k 8 12 0x979c230c0b1384c719aaf8504c337c5bcc09b64bc29ccd57c302a1afa0cfb26f0a82648be8bea8628668d5f2820db50d8714106fa765058759c37cc3b166e8b999f3226b4db0c31b690abe2be525892a62ce63c272c7835491624db09c8bb2f4b8b22a08afafa698504c90a95f41be9d859a7e2e2a08bd17d2a4b114133e2fa162a098737c6aca9abe0df6ad3f36c6cc998d9af261d210a0b822e430c5c97956cc19534bce709c815e5ea7211e5db1e31e272d68dc97a382d3adea09571414ed23)
(k 9 16 0x57ca08d992f28225ec8b420a4a42d49996245acd398f3667a45a4b9991685c11690619e21baaf92329431e685e11910549b673923704bd63448cc393909fb42c883c4a50f10f1246d097ac6857c9194acc8ad8a193b68569169504504979911e2485717346242d45d8c4a72738a99892e27882b6738f16258724616b5e4d08b3b1e18759d6f0f71b6cf863d396445a4789624bd4110b0df54c91859d891895e42f5913161beb8a8224632437cf114137587295bd13330e187187324f11ce31e62c648588b524431e589e2a0863cb7a8231e4ed872a691b7a13b3c463cc92e630e6e8a9b2222e61cbcabe48d991671ab0f763c64d9f30e5e463cc4acea095327e50d690ad312312b48bca463565e55f0810c59b673c6397a3744bcb5505396b4322998b38c59e218e36c62cbd4e418eb3ad20fe1a6b392f2cd410b5972172be96950c8f8a196b2462d6af8e72661932fee0939139326c58738c90af32c638db59d410669aa196186478b328647ce70cd1c25a819ac3a7291bfa21848d7f11e4bc4fccfb561231232cd415bc6e4d4ade2fad59a10738db4e59150439d331231ce36d1759c5f48b8d18b51a6af9332d633ea08b792f61d4313b1872be39c57ca98b734da313b1871cea19861ce8b8cc8dd5ad1f1dc4fc34d41069b223721621b65e8d56f5411411a6c3ace15334d1f2442cec1883504b48c1afa14960c4ed7d61c204d318719a60d6b30c286c38b38b15051719f3062fa408c185a541286be840b42b39ce2fa0a939ca1ad20d539d4136c1b6a18cd57cdf0c309c9a761c37d5f1aa7897306f98625e648b72d42726d82be9c9b66190b2d654cd314315f27250c9f9b618361d6715b4bc61c99a42738c493b48c2469c8d694635a6d92f0bd2c541315f5))))
(k 9 22 0xc885e83c9ce16eaf81e4d54dc1a65e91a30e3dcb55241be9d93f5a44fc32454a7635aa0864c284db5057930227618f3825e5932dea0ae2ca830c6f81b661d3b5fcc586f8c3382b397955d690b51be1b657cd30b5a3e59c4ec85b3e45c30c6d861a2e1b6739be0e71868f99f5dc1865a8618c72c431ccd1be35a37cdb57d6950c1e46bdad0c21f57056f1761922c459c5298b204f1036c891625d8579e20c73c52f2de5e82bc6e94ab88708738812c46246443c469c7959c519026182848136c30e45ca55c4df1af18a35a2c4dd0b12d4708299922f434cc57044a8b3ae2b782c85e912254224c92ec4bc18a698db5bcc58f225e2ee375670e725422c2bcc919637463962788788bf8e0a5e1627890207f5fc4bc610b112a7897a30e3d6cf98f5c5b5031d6730c7385c49d8de08159c2058339c61c40b6a588274b118a6d9be36a097ade37c5c56718f306c587392f3c4817044bc6fb221b64ab2ad8864cdb1ee0f10dd64d832bc3161e2d0afeb38d681fce70dd25423cdb2ec39c5e86e92a788b3ae2cf859cb10cf99330e5898305893a5c4db22ed69be38237c6ad8932ac7ad219f3264bcbd0c50644d7bb21b691ade5e86bdd925425439c68cdb2f4644c90dd0dd1b6229625d8b7ae20daaceb89bed8baa2fe0b3986518950408dd2bc6384786295e7396278859cdd1ce28c7b8758e70e712a5796231e33e2c47f36cbb0d30c7b126d8c90db18f34d0b0db45c2c4102698c759c61cf708130e2b6c49b61b634c624e1254b7040b2260c48d671b61b659d872e261ade1621c10b55ccdd1e261850cdb05098e374730eb3c4c94bc39c26c2fe59ce732c5d8c72c42fec88d39b359c5c431d871672fe40b0661851a2e0c7073314a10a12ec10262ae234cdb37d995057d))))
(br 218
(br 106
(br 174
(k 8 14 0x12327a4fc67cc395e73848c48cdd5349fa3e2d62dc6d88f99f48d3b0db35629a8f8cba76af836d3b18a9b824d8712a578c39769188e96e3b4176b38f74ec6d93715f4fd730af48d612be306a08b0a3e0f748c32460dcd39c6e848a82d08a696108f8dd534afb422cea0ae635a60d6d13f26ebc82d46d8c957c6e8d8a8261d717543744fc2e55f5c49b898a821b61ce48d310c916a669da1c21669d8cd17227613d39c7ba82578738df1312fc57b8e35a352ca8cfb425049dae62768fb0e2e24ec708dd23e15e375732548514d2d61532546687397e3dc57d3f2343c53b13f2765a854d792d6685370489b6262384951ee34225567504bd05f96a33260cc692a070b42c197b2f21776c4b5b321b63b58d57c5e41dabbb1a9b87689f95f2cd7316b23e09b45cb593b0f12be6199a1e211a5f8e760c1ce3848d254908f717909b2ccdb0cd1a13853d61d49)
(k 9 18 0x1ce0ed3346fabea48176478b3525371536441532be66a920e7525935e42be668df5c45245d97119325436cdf5041e2cc8788648dd1be33459cf150d8709d97637c29c6599a6355f0a98989c1625690f15c43dadc8f6ae2c396b50c9196916954c48c6f8e157d991b45c4c68c4ad275541063d873c43c55f24628657c4bd732465a830826c6590a136314bb2442fc589e2a0831c60caf16a428a19412ec34c5f99a34278ad25e85986d9ce0df36c5f8bb5040892d46499a2fd5f01dd5f19961ccd3c5495b42543c450d732d2505716544842f47b9490b115e73a821ee468c90c93721b65e8979b914130e5e9cec88c88c9292768dd05e81ce9898f187385b76c490b225b448595191634850b905396b16e70842972dbad20f75a431e47d8709517ab58b492165476a462e616e3dd690c314e9184d8a494e6d9a614911e6d992668a08c6a925a4df1ad2920a52ae908cb292618484978b122c2bd672f4484485570b11225e8919960ed63549334f15342be4c4578b92143629d8cc9b139c39d5f064a76b49be0b5196af99a09d95f1a48b0af19a599e20852c273864d6119a3c58d0cd2d65040f266986b4861844a82cc86e8cd1e2b892a0bb39c36c5a4b53342e27898690866830c529761b6668c38a537c6a4669e2c6859ada1a96c5715253d))
(br 82
(br 158
(k 7 12 0x2da1be3b4b88dd6642d46f8618df5c58d1491495c4a924266436c85b020c3605713741866e949153604bf61c13b37d99030d2161c332af8a95c4dd32432c5a8c915710b1b637c2bcc350cdd6444ec05796664a765482626f8bf2be5c4a932c63c2fd8d2e2a4837cc918f3759950436caf8ed2760bf28c5db1e19ab883858f2bc2fd8148c177585490548db31ab0a760bf2fea992f60537)
(k 9 16 0x768a08df2fc0ed524cd0bb36c524df4dc24630231e6e8619bea18c48db4dd61032d930bb2f46107910232c63d7137c17a5f8cb1be2866e837d3b17132c69cc994363c2bcdd6f4a9061cdf31a1be5da761526344a95e2f4f150415261848d891ab36c254c375448c5aa16216a186f99f2e618ac78c79961c24ec659437a54110b1b690a72be863cdb27631e19a2ec61a5e4ec42c9d8b8a5e69ccaa862049d986c386d92f4fca99ba33e28627250cc30df312a4b0e788b39390c321624264867cc322e36c859ba4bd435f40c33b4cd061953334eb0cd32c3ac31c2d4eb33431cc09c264830d9f306276649be1d619a9f86054927e7089f866a926f8665b916a9c97e0c49529c8669211b64bd432a66e8374c70c33ac2fcdf3c55f05fa925c431e524bf3261025c4a49bede82fcc91da37c488dd2ec0bd6f4db0be8b72ce5f9c230e59cc79922ce4ecdd2a42fc13b6f4df60cb39e20ed0db374a90b5205395041ba9d832c5f9524ece10c7a821765f95f36c16a196a09c2186668f114137430ca09da9c8768c9a82a9a46b6836cc910b25e10ac3933374918759e20979b63a4c9097ae625e5d95f30e6e8654c3b22624be9e215e9198618738430cdb0c7186769890c897a2ec6f8c498f2a459c7699630ea4a820c331e524cd3c5bd1890668e91b691b221da37c1868598948d7d0549961d62fa624e15cd4106198748430c90b1209936ca93743b459cb98aba42619e29c82664bd213745f8246c8a3e2bc1866ea4217e5e9493342d67086e9b61913755f1da0c31d6668db1ba5f86ea8254830cdd19a1daa487497a788548a49e2374df6354d))
(br 98
(br 166
(k 8 13 0xa917d1e417abe98732461c59d893c431631eb3b126541b6668a90d5ace2cec7866a5ee0afa1676242ce78afa5e830d891c15f43352f5cdb11330c930c6255f0c348c30cf103ac856dc668f161d210c330e24224278857a823758908f92a39d7d030d213c4beb2a9c830673865865b2aa09d65ac172588c91b66f85057d1be2dcaf0b12ce698b1204b395e28cf10e71b65486d836c814bcbb0b395f20459ca937c4e4374bb254c30d316b36c3c46d9860813746d96e1ba34cdf335690cf8950ee8bd67d1f5f45f4bd9ce2fab98504bb91f18333e73afa34267d733b415eb986ea3e11f6a57d61c47c7386e9235cc186b9a822e6788b38bb8c347c18676ae617b254e75f43c46e91f0c323e578b99a939d876555d)
(br 182
(k 8 14 0xcb3721861b66fad22be39c7696a1ce3b52319537d5731eab8db48c59d7d2e62ce1ba668ae9b6c3837cc30bb36d5f25e9d933090b121a37d55f0e75f4172be8b51027695d4e419531e738b715f25e334ed2d41732ba654eb136738db3740e76ad5f3c439cd685bb2a2f5694fc39c9d8f123e63d7105cae2738c7a5e12f5c49db4e1ce1ce9798f654b5b0e0c337430cf1047d1734e619a64bc31e6d85d9814bce75f44fc30e90b1e67c3745ece74bc6d86052f69d730e71b637c16a669216ac324739721ba31e738db1da9c8be84ec669812d5ad17ab4abea18cf82dcc9b564ed830b71834ecdb05fae6c39670f11b62be1bec18659b6276b390217d39c39d830cb36c3569dace2be1ceb3986548cf8b39963ac33e919b65e89d8e719f48d8705d9ce0bb39cb54bd691717540e71b61be61afa07930ced2a420476840b2ae095d4e541)
(k 9 18 0x5489096a504485812e22d20db34c346c09ce22e36c5e86b5811be738549921ce35ac09bab086696b0c35dc97857cdf42c2e2979ad1be738698e72f4334db5a5430791432a40b3ae26f8a96f45c8738df2e25a8cd1711cecaad21432ceb49e22ce35ab08abae2c0a7604ab1e5785d8f103483ca624091d704e716732c47439d312a463c8e8619e2b886b4bb2fe59cbbb5668c3e2d9b3e2d4e7196655690e7095352788a90bfa4632d692f42a40588d2988a939d6901b4a91329897af08cf85d873952988df7554102fc7481e4cd374c316e19a768db2542d45f8dd0b3a86739412a5395f416a39d5f1ba0db2f40c39a65fae637cc30d397a356af9d60d35dc474cf9d62ed770bb61cbf18737c3b4d3abe0ed37c75afe23a1a76acbf9da61d6739c2fa6d95f0bf9dab39961872ee60cbf9ce356b385a9715ccaf5041b68e8bf8a99d6738d097d2f45798119a9b81daa0b4260c22e7759f2febe9954e40ed39c2e2d596e36d410bd18339d5f2e69f808132cb39da30cb51921d630cf10c92be0af2c2649d674857cbb057ac2c18b997d17661d6739c28261d6726e2fa081584e939cdf04ab4217330c738c9152ca8b39875f45857137459cb997d30e4dc918ca9ba57cdb4ed5d)))
(br 90
(br 158
(k 8 13 0x989ce2e45b85989b15d2e4c918138430c32461ada1861d65a4c91be3e861b02169204619230b3ad264972302276b49c2d682dc4099a5a55d2ccc09d619a748334659526f99232275aba6e8549be9d8b59230a924d810e95242cccb30c35ab4863ca96046054938432c6fae25747d0df2cdb315263d810b3081152758c08a91be61ada0b3524b48568c32a46055d384574409714c4e71d4254d68c69524a96b0815dc39d831f4708b910a5485b82dccd665b9070902d6ad22462143259957416e574c319a384b0a920cd3c41f4e70cd13139c65aba186324df5c48d0ab99239c918c38c90a912a172c79ce1929b873a46c09410abb0e39ca0ada0df30e30e73a761af12a35ec3a46c0aba30e1ba48d815c59502dd4921419a42a760b93ac57c758c73849302baa0a6245810aaea624081749317721c2babfa461be61966658758c312a1022545497234e5dc5b4812e22553139ced)
(br 142
(k 8 15 0xaf2924dcaf8bf14130c1266389531c979662dc5e8a09492fc2bec095d2fa1be12aaea82619c20524c35755f0df4dccd14114130ccb0a09c21be504c916e7b8c08afaba19a6f870a6e1be64541037cc350c32d415f454cf734c24c30c25493066a76be92f3844dca096d2ba5e89b89ba9212632d5f0b8abaa096e15226cae8609664bcc93ac18e1862ba75a3e17e498df57c1163355f32c1866584997e59d41066a9224d373b42dc504574608ea598a49162f450c9f865a821be4fcbf0b890e5dace1be06face619712a42fd5d1e463caf8afa925749b93f4842ed2f17d16134c5f55d254e7)
(br 174
(k 8 16 0xbd3022be73a621ce1923b55f0bf2fcc33a42dce10c398666abed382ece71b11daafb060c18e930d5f5ad4905daeeb99230d68ed57cb5848d8154c384e74dc39ceaa720739daaf96b4fcbe8375872fa0658c33b51f0fe1ba11e47ceb0ed32d5f27e1c2578af8c337ccd0b995f2fa2be7698632439cbd3a4324709ee0cb1ba918df0dd1da6183b44a86f976be9ce19630c2bce70bb3b4d3ae635ac3ace9d859d8713b3dc74825462ce160c32a70ace35e5fcf70bd3a4b70dd1d232571031caf17a708d318317e73a462923a56b0bd1f138270832d7f1ab59d313aabe82dc2dcbf3ac61831c8512a708b39223a40ba2fc59c7932c5c4e90c737d313b541)
(k 9 17 0x19a276b4b325cc50d870dd4bc9f9572a6b498f1672469d8cfae6276c39521d72e6ccae213f0dd50d7315761c1672e4e75a5210c99397054165411631cb11820e75a4810c70e137c54caf9d619673858858b0e2fcc315324657ccd0cd5c4a91815243742dccd484750b89ce1869d9ba2ec4ecf11c2186668a199237c61c60b1e6055f0d9a8657cc78978e74fd7315f0d995f205432a6b492302cceb0cb30c4bcb39ce4e4812e2a0b5a0919363ac39cc332c1434bca09d6648758bb34c1c42c4a71692fc1895a5933023084d816926c5d194bf162549c22be48c57ca9ad266859c588bf39cf12f430e334f115319a0df2fcc357c2f52f12f1731865f9ce2724ec66a461860c359ccb0bd1522727097e04099639d670e72fcdf25ea09da0a92e2de9d50b39be5c569078ae21c15a4c98f13acbd16717a17ab4952102f0ada382ca8918d31be0bd3b4cb0cb17137ce70df63d3102ecbd12a98898952ea8754951730bf2f47395208739cdf3854130257c4bcc08c0a760b99522f5413020a92f4ab9ad5a4e119a9b8374c31ce0af9863b458bd24a873b0210b25476baa167755410e120430c3b4b9085aae39cea9c254a72186374548af9c21527386190215f2ec3247690b05da5e738e164c186b69313c423caf8af23e6686212f1e2b484bd6964c18678ce121639d39242dc8335db16164c39d210d692a15ea090b1da39d3910b18639ca97542828b858864ae223e54a1616b47c9d95f30c63c598409623a4e737c4bc588588c33846b4e70619ce548618e70c357c9798f484186dd861b5a242738d798f59c3252f5c5810af0b6a5e39ceb186176698e10f12d234c29d5f334bd50d7d))))
(k 9 14 0x709ba324789c1282b68668709722826b4c953417ea98b74f45ccbf39c1bac99b62ce55cb99692fc6e8c95b4e113d0dd2dc534e12bc18f325811ba2d2b6a761672fc919725489186fa6e3c46e8a9897ae62865a4a995248c50c97b0eb6941664192738534e73ac324dd19a0dd3344c9b69084eca90c0b0e648f13225a439c9da82b8839d87057a469d8a98769ce9b88f866a9ab9861ce70e11da3a466ae63249b91a3020e142cbbae647c23e759ce1ce36c54a766e862ce10cf96738474ae60af3246d86d9d29da82ae80a72154d38430c2fcdb066a9a186469d219ab4ae663ca9534ae93d3852305b91a19a1667097e9b828986669811729c9d26190b5f46d84e57d2ba7084e4cd17d3841d28faba4686d8be9c2b49a615d2fa5f8ae8a6afa618708a68c791a5c99134c3856939c3840ae90ab3ae65f8152598c3384e705793f3842c58f34d4113b18e34cf10e72ce1521865d8b99573354d2e22ae504a1afa15e1d219a4293f5cc2ce57a76ae85f8b71c279581024661a76ae82ecc31c208130ccd5351f37495)))))
(br 202
(br 74
(br 158
(k 7 13 0x4085d8c09a65699f18130c789ce2c21424ed5d0bb76c16a70b025bd431435c450d8155c9d8e70bb2de61b5e1ce55c9d98f59c39d8b181276ae9ba30278b0e07082956f30d8118f5345fd5d2842ee7098f2bc30c6da7615d16a30cbf8c0a9a579ce9182fe60ce76bc057aba708dd0d339daf604c5a6e0bb1b60af2ecdd1869d86358f38541)
(k 9 14 0x644276ad8ada7e31e5cd4113f282cb8a099362c54d915a411a7386196a0e71a6628578e73842fc64ce73542fc64ce736d410628db39d3b13b0bb1aaa085aaae9bac21b358459c5859f3225fd3b0b10e142c5ecc34e44ec4bd6956c4e4b099147ccf96f30c5bcdb19330231e579ce31e1767399f37430c4bcdd1ce36d6950c5cc6c4e90e70a1ade25e739ba3aa749861d2c7804095e73b3262830dd53753b1b11b76449c8b98b3b1ecc9c2a0afa26e2e69c93f02d4af30cd48d79a93843c46e8619d23542dc375a938442c918b09c26dae6a08cf93f0b733439c5798627e30c2bda93746a4d519f36d3b57438442c6d8e15f43026b4e11b6b48c093f0c52fc0c35dd732bc3858f374574384af5045f4b48bf1672bc35eb9afe2fec08b9b1e918504918e1574dc8758c31766e8618b3b6eb48d7b022ba2a470890b02be9ce15d282698c39ba35e63c63d7f48c3845dc6cc6db9e63c9f9a635e63c57a4612f334485db3622fe4fd5d3757303855d284dc8ae8619766e8ae8af1c2a089095d5f4e76a448c17d31470ad2738dd1690d39866e92305cda7484919ce5d817e70ad218636c6ece134c384b49ce30e5f46b573246384a10d6a463dc2fce1375810638509b69182e6c5861a3e7097e2b65ccd34e5cd11f28217323e669ba1721766e9ce14e1861b6ab98f2e66686d8dd1aa39cbb5a417e738709b6374669521aa1aa738294c337434c618eb02951f17e619ba354cd48430c30d231da14223e63cd338448cdb0c31da36cbf07098636ce70284a548428466b5a6eb020db0a11a6619d23b5396454d))
(br 98
(k 9 16 0x754dd8735730d9b3239d7967d393825a5570b486f98f39c334dd25e54863ce7665430dd8578df59cb792f50d7119f25e12f1392c481171266cf8ea86f97f66433e6fae2618162cc9025c45495e7385dc6f96f6acc799615e59c30d9f1c14bd730c7ad217f60ccf85d8f159c1a959cb117f2cec18b39b66fb329da821831392e66d9ce03eae6a093930c37d3756ce73a461cdb0e95cd9f2fa6bcb998759d3b0c92fa5c86e9232e62dc374db3342ce9d9872e64fd1f1371bb2ce69d7d6041ce6187396e36c9d82e485242604684a932459c6487396e5a84093b17227654afa19a14e4084096a2a4dd58461c35e0bf6b474ae66ac37ccb30c5dc738bbace48caf50461c47d731af23e2bd674ec1b6a0a7ed4aba0db4ec4dc5a9ce16ab987384bce74ec3353f13b37d691571694ec5cd436042ae9b9735e42ae50c40ac2be8739695c42fa5cc1b664a6e26e5087396a9d8b9a7eae827e73869837ce939da76c436cd38b12a439ce98b9af2cc86f86f96219959ce72d42fc5c4549ce64c39cdf06f9625aad21be34c1925746f36c36c5c4df39ccb5051d05d98132e37d691691692e61ce58bd65497d0b9b621920bb2ddad0c31beb3ad22d2374cd0b4b5ac0ac26a4362b9836d3948cc08302979520813348f9816c57d7040cb6cd6107f0d99a130d2f5cc1fd230789392843356116132ec089cb52c3a421ce1c356c704704ed67c6bcd49ad61d730919920c348cdd12361c376d49c15f51f1876055d5341a6a19391432ba272cf8c787897142d2125eb985885fb5a1436cd211432764fc9c9b64bc55ca194d5f4e70f10a54e4a194d61c1ce1ce78a72276ae8908f1534a9a462765cc06d9cee09029c97104bdc139c6855d13936ca9030ca91b629539755410cbb8627edd8dda5e0cb2462d5210d2665cd1990c78bf2a56715333460d2f6e41b332dab23e61c64d232e627e9d86ece74bc77cc99871cd56ccb92f63dad5a56d)
(br 106
(k 8 13 0x5a42e6648429ba30e7889da4627e4bc9dad2b68d88f139a1f54d2865cc9dad21865a4dd091a769e89eb320c913b192b98619ba30e7892366425e32e6ed672f250dad0c3b5a4bdb95a56d16419239d990b79866e850864d3d665413221414f5b118d27a166a09e25a57109fae62e2a08b393b23ec382467899a4dc73878ae63dc352508c936c7d06197e36c9d9ba3560d7b0e1669b9be1af48caf4ed3d5744fc50d6103e8dd2ec2bc2952f3c43c5870919e266a9a2d2b88a68509baae8b39572e2246c78e74f521)
(br 66
(k 9 15 0x589beb49910e7054ac25e4c91f4b883245e5991f4b8a821521521bec8ad25685bae615e748df324352509c20bf93f285731414ecdb0759923a47096a0c9484748649b67389d8c0867c7b9921426da769b84ec4ec7d325417941ce9d8324e90b7192b9a825689b89b9c21ce1ce5cc36dc1385411731ce9f89f99a0cd3243a4e71b69d9baae85749098132437c73ad21b6142918919921c12a5411733c47d0bf1961762fc549b61d62fcc91c117362c29ccd0a126cb7090ac2704c085b952528648e72bc204549c1302356604335730e761d5d384dd0b908b99a36c204e10e72a4334b9854b02e0873a426eb22a68334ed061d3b604b899210b276c38c93742bc2bcae9921ba2fcc88b116a324eb0409a62e232d9115d30264972738c082d5213aa15a5ad813247682b5810c09be9d9b62a62ee738db0df1ce9daba9b81026590b15336ccd15e1969d85d86597234ce748c2ba738ae9921be1ce65864d992c215eae9929da829e82e4649ce36c1962e4e74e406db1e5f85fa1617e97bae21616e31e9d99219a2dce10bf36dc315334c25e6e49090225e25eddb32102346c79976b4cf9ceb484bcdd0859ba8f86ea7613b42cf10e113d2ce6985f9ba36c2b6cc9212ba649cec389c8d68cfa16a689eaa61ce9da4627e62c31ec5a9a4ec9786993f1912d23754d0c94ed1f0909ce31c6d83852f0db42c739ba2e269a86b98152759ce0cb1672fca91c1574e113b2e2788785ab1e15a45a57315d4ecc95056d)
(br 82
(k 8 13 0x5c450d213743753b2721864ec5cd0b5bcc331a2a42bd9950c2dea1b0e6e89d81be9daae6193f2a6788c493b13b30ca9a46b68664ad0548a1b32b98a10649529d9ba1c22bc36d3b5b4152284dd0a9384cb50432250450a72374234334579ba0dd2bcb997e1d53826e4dd504604b99d532430cf12a4186758538cb19230e2fc5ccc3a3e1a15ccbe9914bcc337419a30cdd187324db4854d085890986ab9b90c334e54c284b710b63cbbb022e26053b0b38a132c9d86d85798617f56c76b32c0865d815c5230b79863b450c30ec09426e891ae2c88b098d18f1523262a53b5c432c9db32a0836c64a761522b5814dd3d)
(k 9 15 0x121143242e68908fa37473a862aed998725e1ce3746fab60909ceaba6e276a98548cd4fd6906ea864fc9d830c97a864fd695c41722ae668e12a450d992429c84ecdd05cce0942644dd30c568e123aa083a4ad2724fc39c9cbaa2e66e89ca3e32ec086495b16e30c768738c31923e8408e1375611732761d25b8669ba15a3a46e92139dd90b9a7e1ba1bad586b4b39bab9a820ed32c648dd4eda95742dc648c392f162102c8864a4273850c45cd325e39d991d54e57d19113b61cf113b48c2ce738ae9c2325410c993b6b4f88649be3842fce77a42c466b0e30ed68d6a5edc8a193b6643c5215a40af37c9d9920658d321d670649729092f17e7382fce70b14eca992f3ac192a992f0df42c5b99a3223344ed233b489047c978bf3ac579ce27622e5899a08123e9d9410812dea189930c0a950c40953664ae9c26eada38250c63c9db0e0cd16ec3866856a6e6484dca93847682a45c95a73856ce72860936cc7696b61c6e986c082decb87bafec08e718131eada46186a0830c604e727619639c816b455c37d3b18618130ce70b332ca90af12330c30e9c98139d2158448c504c3b261be246668b963c65c65d2335ec08d786eb0e73ae21233846189b98724c42c38461a46578548b715b17f61d810d78812bd231813b4e70b72a650415e67ce748dab0b398639ccb0738c92bcc38618c937d3b5753d))))))
(br 106
(br 242
(k 8 13 0x3346fabe0a107d2d5494dc4dc2ce6fa7eb484ecdf1422f45bc7b92aa08b48c4a7e50c5a53b16914363c39c9796954c39c68d694ec2a67695b48c3342d49f93b3b439c9d9821ce97abecc8c887396a2be788428ad9763c439d2f5042d4788c322e112a0ad25e8e6819abfb5a67c304db664a0a92b6830cc78b91831ad63dbd0c3484d0ad25242bea483c465abe618d1ad22d2b583c5495058d18f34657c1cd57c618a539a19648abedc9da2be684dcb46cc8cca925056d4f42daa081daafb125b43758d09531a56c76a465d82f5bd1b111d12230dad0e72f4bb0bb4859106b17223a4bc578bd1865dad21b61427689796912a31a76abe6685f8c492330c2fc90b420d897a98b2231a3229185eb426682f5915b44841a46697ab49e21ce0a157d4937d4d)
(k 9 17 0x372584584b78bb5045cc2a69b8d7a8250d610990cd0cd284a08a0ade2ec95525cd1cd1cd5e4254d387a4951a736c91b9ac68af85f8c19ce659a71c2afa9254c67c90a6e11d2623dc9511d60d4168430659c60d531834fc30eb3a62d0979048a82d498a0b3a824a812a9da466846db9a27e0996a541315891493122ce9d815eb392a284e13755d37a2923b4149284951732761c22dc5a8c913136d5f1a13165e5371933164ed2373423459ce13755d6b4574524dd1a709f97ec4abe6e46e45753b48c4ecd4ae631218f1835e4bd0916241e5716f541037d710db574dd17316725e5a8dd1876e4e70a193f67c5c52f57c1931e5c11620b17052f14917a39d795047049da46c682f54115718d50d8713f0df4ed5b13b2867685c8a55c59118918f5cc918af8afb4e63c57d8906fae2c88b9b2648dab050d9139c22ec7ae648c6ac50d6f57c645791dc33497839ced25ec8865ade1da91aa6ccada2e661c37583059d4108d62c5058325431660c9573462c59ce13755d04695d254234aeb9a39a6f8285a91c26eb12246282d49895b46a436c12a6dae6698ae9ce0335a961c1e4ed254aea4609557423e59c284e1575a937415d6a495504374df6354d039dbd131504afae215f24614976cbb0a499af68a497137c36cc79235bd870afaded1870830c911c2a49715058d0cd0e74c4af866b1acc85dd870b919ab88a097130ec69316445c4918a48e761caf862c34c5aa621da65abe0d59be176c3a6273876a4664d990c6ae2a0ada1833a27042eed3b5235e5dcd3a82c68d495f0e761d710a08d7abe2cd4905997269c989ce64da10c198b57db15753d))
(k 9 15 0x35a6f847cc79670619a6cf867cc337d611735e439c6d8bc94214a39cdd0c31b639cd34e54305e8b967cc08dd8b98669616ad9f0b559c1ce33e57cc3199335ab5e4142c48684e759cb94e5570e09ce1ce16ad1a6223a16a57ae60b1474b39962e659c63c5d89d98f37c8e852adef28c786dade3b47384ec6d8e759c27608769ce759cb137d31664142d0a72a081bac4ab650c68c6f89798339c1cecfa7218625e6e8b39cea1afa0db1ce9087398f67c37473a5eb98739390be962cc8c79836a4c4a72d58649723569d8d68bcb329f86e5a716aa9abe3721b65e473822c5198639ced4e461d3b48c2a45e82f4a31df3ead59621cebc8588d30db0e72c46d6a45bd7d5056d06eb124dcb98988c1b6223ac48245ad382b682b63b4e7624c9848b0ed486a58932e61c624c39ab59c32c64cc3aceb9983685410659672625cd413022e57d1672be312858738d5abec180cd2855f183505ab2e66da7e31257c504c38a09873a42ced09891677057d0b39722558339c39d371a90af39d230d59be4fc5f55f36c6045c46db521d21816a4db2ce585a132439c4c86049530c6044cafa3246d9ba9d857d7912362cc186eb123426246256d50419abca6e276c38c386f9a14dd8154d5d)))))))))
(br 153
(br 152
(k 9 14 0x35e29a2ba9f95616b5350b13f2dc16b3a54d14d2fd7706695e5d4384bf2de0b15d56751c19a19aa48335495d56b066ad6a3870ace14930c3850b5757d2a62e65d46e4385a52fa645870bf14d5cc5dc6556d644314e90b50d5684152e7a8e34a2e2c8b6630269432d9163c63cc8aeebaaae1716442bd8f1811bebe8d31960a937cc35d4c28c7861b5667d6d51d670708cb60cba833ebaafabb87485faeeab9675742f25b45b46fb1e614b8b225755339c1830c33357d5ac63c5acc1a9206aa92b599a116334b997d51c3b45a8e714a19a34cbd30e6456717f30632a1961da5f96a295910bd335535b439c39d532ae27eb98136cf8c366d6b0cf96abe8615732a65f57757434c628458698c39ce6282eec3ada33eb58c1849b3eb99aa0e7314a90d5294bf0c50bd30c529d216b18a618ed17a1de528b697316d61cae9aa66a9a788738d519f29a332be98d5ac16d1aac3a9ab982fdbd5c43a4698d51ab19634c694d51bea6aea5bc356658cc8e70e134d7d0cc8e71ea37d7d30c30c698e90cb37c196c98659be1be6986f98618a549cebaace09f0b137c654bf98f634b78c998a3922cec98f73556d54c34c17eb5869aea34ac1869aeea485dcba861b06a49aa2a618617a69aee1753556b6743545bc6a9861aa0852ee5b97d654e15cc2ee6a8355950bd2d41665a8c528d8308b3dc30c6aaea32a6ac6ad7759ccb0c185a99f2fc3a4c195ebb8685771a16acb9aea3065f42cd7759ce757541)
(br 122
(br 166
(k 9 15 0xbd39c9c99b1c91a639ccdaf60f75ec9cae6069a7e63c73af633e6f57764428c724724d4a863925d9622866685dd9162c34c6686199239d7961c5ec6ac3dd7b5f466d83077a8eb98b9afe0b130c73b0e316c8b02192192668e7322116a0aea0f14fc354f71de1526183bd872ec3dcdf0df5d4354648c09ee30cd30f1059b0e648c30d51e25586f8c337417a858ab1866999ab589b9810cd61c204c589bb02324604d30e70e7324a9191335750c79ce3dc698ba99abb8c8adaa9863ce726e302354950dd10a4d5c917ac889a8bb96b6458d0f11cec4839c9b95e191375870c895261cc960430e5eaf20bd12a738c95d4b119104d97730d7d16d2f2654c6861cc35f42c461cc3644f126e0af30c4f9ba17734c5f4c39866499a10e1ba4f9eeab81ce618ab19acf97d18905895ec88648c88df2c5810cab225f4cd28439c3146985f4b139cef2fe18a6faea1e25f461c7397328218666b3e0bd6f4d898164439d755e55b)
(k 9 15 0xb384b8ab0df32c37cd318b1d60a118b59cc3167205ad061b16cc962354df2eea986545dd9154d6f15333237d6b5d406faa673ace16739d5b4d417a1beba828d992ce02bce7665676555b504abafa28662442d7931a56c216698ab9ceba8a08668579ba2f26f86184daf269afa4d56b09aad616b4dd752e63761eee08668df1ba1a659ad6be95b60417a2d439cdd5f42de698cb192ba8a316f60c384698d53dc08734cb595b5f417a69af2634cd5dd490c52f231e5dc0c31812acd30ab2de34c2a581374604e751d7d30eb386499d17708117a629792c42ac15639c6a986ba84097532c204b79a633e3268b8c7902ad8658589ce3846185dd4734cbd59d410cd1be37430e619a62fa186c38bba423ddc10cd193504beaf2a4808f3357d5dc85861a8e0f72eab999117d61cc90699921966a86f96211b1a613ec399a618b5a4259c1962166997a32458b227884f917062ccd0b150d9f322316909862d6b3859cc342cdd0c397d59c18ad9821cb517a3146e8cb63c68417a69b1e2cd770549ba2e57d4841763246eb1e51c6f4ccafa33ecd9912c4e755c37c65859cdf30c2de619560c32ce2cc64b226986242ae6658f2ea6f8ef644e706a89d37c32608130c58ace354df5d459cba8b39752ac28cba9a6b785e8b33dd4154d6d))
(br 117
(br 115
(k 9 14 0x1be67ccdaae13e2bcc7aee0be99219b5f4c555c3242bcc55dc192abb1eca815d314b50b52a461b2a33e63dab14d0af13e4fd6113f574b925425463cdf54c28e5d49faba0c395e67c9528eb095360c60cbb86298763c4fca383749fb2a4a85f4b912aba82e6baa8e628374950dd214174c561d6106989c95e5d57730612a2eebaafa13eb9aba30e3225b58f54d210bb8fe6046158702a4cb315750caa8619f604302caa8632aa09755dc27c30257b3e18660cdf51c5cd3f5842ee1812858f2bcba82548f14d1025793567c176c79be18f5b53f56c6045c42048512aca8322c7ada2e42e5815d463cba8c88c91ba578584c0971644df4d42c25c41e2ceadaca8cab2a204548bd5b45f57129a628ed8254b9366c0aea19d3166e8b911e9ab3eab8ba8316e4993302ba8c8adac78284c30cb27c63cb337d532c45d49a83857d57466cba95d5ccb88ab93f1852ea2e46ada551d6116115d5d4b8aa613e0c296e6295d244245a90b51534d4e10912a6ba8c384a9422baba88f2e5770d5866cc519f5d55b0bab3eb9a9a5741774dc62c62ac25cdab0a12e5470c8a6a12a12a50972ab8275b717563d5360460ca38c28cc97567d7718b5d4cfa8e60c282ba8af5dc282bbb0e2e69fac219b4fc255870635dc67c8b31ead8ae9792e22ba5a861cb8b229a84598a15d384950b91923157555c4dcba9472ae2ea6bd8731ea9b2a1ba3844f8b30b5272628ad9472ba0b51529f85a91631a4849d6542ccc5b0a27e37a55c9cb5661cc5054a9a18aca9475d43514114163c63d9154c2d4b95b4bf)
(br 97
(k 8 15 0xdd18ac385cd7f09aae62865059561d610dd2deae85889f2de0b699ac391e0ab93ec38254af13e2dec38de6e8ab94905c84aa4214266afa4785bc535392babe95e698769352ea2ae2aec38ab98a6ad9f2eabea9a0bd5f5610d35742545eab630e34cbfa925f827ca494d04a97e4e8d294d5fcdd0b717e648d30ae95762caf5cc61c654d2ac216d67c2f4bf56c2a45daea1d2356baaba292b7a82bb82dec192a34c25caf1beab869ac258827cdd334285750c184a99a6e85caea5a8659573242f455ca12de13e254dd2fc2fa5b46b535181654485a5584cc9570b52de181304c92dabaae604f97d1a4b88c157467c66cc597e3a5571575ccf105c4b51d2ae8ce8b6a920d798ab085fada5dccb1955cd75505470bf2de3024d4bb86058761455cc3b2a30ac885a8abb223156d3c45b42d4629752f425c654bb96232a5dcbf16d5bccb50553)
(k 9 17 0x1415ccc38325730c94fc2daba8b998a655415741415bd7314161d6113703a55d2da5a81835ccc9575950e956c62864aeaa08c79b526a356ba8baafea481eea09752e61ba4e97e2ea275371492e6c384a9a617326e648429a657830257ab6c7a9abb817eca9873346449b85d5812daa485259327c26c1fc5049f2cc0ea4397e5e85b4ae8724c9ada27d7532aa09962da13eca975334574a08a093e508ba8b30438cb1fc478a093ec98a10b69de699266489b8ca98519530a30263d7517f575370c2a9a4d4b697564464ca695d0ca854adac78c797a2daa4aeaa09925b8bc8604aba9a585952de17eae8654bf5b4e154c2dc6594126e1734fcae87495e17d21d6f34c22c5a89f03f95227ca50b713e54d350a1254bf09b1962dc5cc5b5412bc2fc30ac0a6e05b86f92ec78bf2c22a6a4aeaa0b6618117a315375dcc58bea8217e4d4ba99518a3925d58b5cd611752fa316315735b45dc26e5785093e126bf96d6ac5f58104fb02c5aba15d4dc6057515d2eaa0aa63f86142c4a9aea9b87b88d18b58458afa5b45d4b6ae614a14a9a8c5aea4f98212e12ea08c58932a66986e9412dae18be97518a5f8d69416945f4f10beaae5b5735c4c909509f3345dc6699619a1ab5844fc335751c25e878aaec58ae8baa82614b99422e62ba504a10a12e6458bd314bf3b547)))
(br 112
(br 182
(k 8 13 0x18b05799618d2a4c39492fc61cc950416732ca9374196196649522fc5cd990e4ae666415aae8558c91792fca95045cca082fca3196548b9b326e8a09731cec890aca8bc832c60d4905aca397e7b97aa08548cb374a51a639da50b30a330ca3ac24d8bf55ca98bb8ab50cbc8bbaaebe96b2a62a65596617ab39a6085ae624c57b1609f50cc30c395eb39ba1a52861ee30e5f966a48598bf15d62d7314316659cae85982fd8b1665acd3694694c32f54106190e14e58854c8b1265f8b38ab10e599ce5a859c5ccbf22c30c6593e06695d62c335435cc599a60bf5cce715d2ce1b452462d5d15d59c8b0611932ba7b8b10bf2bab397a0af59cb3504d5)
(br 197
(k 9 13 0x2d60e760cb74fc4fc64b2a34c5b8b32d42d66999a0d351ca99ee17333a698578a9aae66b2a16e3dcd519d0ceb4a1da2eed49422cc95051a8e2dc6056b2d415334c50b3a2ac599aa5fa6e2161ce1ee6acab8e72d54715707baae69a721ba3129cace1a537465455cbf1572d4d318716a73ac2be8b0817e5fc7392ad285f85dcb39ce5ab560bd6d430c5f96eb986985bae632434d9d17313f15e2d4e72fd9502cd6725467c5585792a5f9aaaea8217d2fc60455d731ab30e55d7d06056109555cae9ba5798613a147694bc8b09576057317757451c55c57ababe95334c1570e951caf17eb085faa61a65f4b3aba73a6a1862ba6981356dd6b6349c8d68b5b3ed282dcbf1aa2ee2ee55857a166982acaf30d5d5cc2ee51c428d295237d610578d327e4a89f97d0af12ab9861b565faba0cf952b0b0e7398f16b0c79a639c2d66eb0e5cd3517329581054cbf0872bcd315310b34cb31be1873226e97330c33e4a84ab2261ce755d4d)
(k 9 14 0x1a6ca8d0b4a1a63dcd50cf97e0e933e5785b849b3e5f9a69b85a8af0b395e0b3664b396ada86a87b87bb3a5e8cb1d21d273b4a1ce1aace82cd730bf674b70e72e664b2aa08724724b55842f55d16b0b3575490bf0b5334aeaae0d333acf89519a33a51c34d573dda51431733dcab859aba6443822e6aea82b3b2abe86582cc54b6a5f834c34ca10bf39c15d34c2dccd2bce9694950374579860cd272579a61425f8618bf39c9504a98f34c34ccb1ce12a5e4bf215950284bf1eed281666997e3dd5d137334d553459cae829a9c855aba57861c6995e27cc316732c2c25345355d272698671392bc34d872fd7305f82759d2fa2aed2a725bc2ce65952b089c8a95340534af2557316a618b399617e59cd3574dd16733e63c30e2cc672fc698618ae9a617e5984e4ae9a62ccb92bce74d438ab585f8c91ba1533dc28c559be5a82ac5996a17e4a9a69b85a8598b5b6a35a1eeab8704b55ada55242cc254255432ce5a82bc618b397e4ab2ab082cc3885992a284b557459c32d572b6524a55f42545dc73ab626e2556b0951a639d610c314a0cd1a64a9422a4dd10a3221ce0af30ca11910af284d3254254a503e95264830c19a6195e2fc952860af254a114a196549bacaa9a17e2ce162cf8b38b15bc524a394d2fc2fcbf3225857706fac2588b9aba0c7aeea3ace12a29ac8837d472aeb3986be95334c2e6588254a311628613ab38a11610a1534b12bcc31ee15215eb397e1462fc275671612c4d337405caaeb08c7aa6c88b082844a986abb3e1ab32ab095d17351c63d5359ce74d581)))
(br 102
(k 8 13 0x2c21da674d53c434d7d26eaebaa1da1ba55c7bac22921babe85ea6e2921ee5fae6aeb6a26e1571966e8d31eebeb4a0d31aaa4b1a0619ba34c7bac21e24dc374ab8ab8cb3c4d32e63dd5d65446c2ae4787893ec388d9960bf3547485f98a6981464f98634cdd0e901465085b8f24a9ba618d52bc354f753408f1422bc5b9d2698ed5d434c354618a1841986648c50618c962cbf3bc768778858408b530c204ef34d7d032c3b9865a8619490af1571e4af0ad204c30b898642ccb19d5257d2941968582c57d187204c331442c15ec59861960af22cc30c327c27d0b3141822c46495e34d435ccdd0bd1aa1572943148d98718234aa48ee1025e8a48bd354c30c91490a3af65e9733542c4c534c3142d45ccc53b42d4c30b3354cb3c56d)
(k 9 13 0x5d42fc51d733142bc4e41dcb555cdf34c2ce2ba2de6583499d5d4c52926fa821222e6648d309904fafe3c89137cd50a305f9aa2ee0aeaea629460971beba84bb3e5bd6709d1165f996a09da0df5f432c25c6fafa61d670a3af659c24cbea726985f5570b12ce3b94a1830875bc21c4e9be658bf2d429a2f45dd472a633a116599535242d55714159cbf16732cd53c418ace95b09f55cc3825d6715e132b9992c09260faa49670c532c9f28c55cc2854ccb28d910dfaae61cbb83e83154d0e6d5834b2aa194967c9f04d89f55cdf0812a6b7a4208b1671dca504b8519165295e15e32c37cab8ee5a84b88b15712e6f83684b93922caf314b118b02944e926c593e2ae62865ace13214d2a64995762c1872658104c926b984caae2723498a0d251c57ace4597e6e8324654af0549627785e8579925f81523a9926faea0dd166ca82c43c89922c488b92fc2bc2e59f23c55ca48ba8b8acea195b18b32ea982c48151cdf2d44844e490896282162498a6992162be858a8e0b3a72c38ba95d1674e5410ab85ea9a58afa47b3e1622aebe8152bea8e54d67065aceba9be1391395ccad9751532a4b114730ec18aba42778488459522d4324a393a30e7a45357b1774e59514154cbf314e7))))))
(br 156
(br 157
(br 174
(k 8 16 0x316be94159c3a55f30c59cb30738b6a82618b360c0de4d4c31da519be1be6682b4df1692be55cc519a6d86e8ab98603b57d0cfaf65b59b59c2fa9a85f4ed3147496d57c0deb3946619be091aae618df3348b1412be30abe8c49770c35f55717d2e660c57cdb3ad990b31b614239c314e92ec6e8b91c204f8dd1c4db0e922c3561ba5d9b647c9730c374a306d94616760cb30e72e42b66acc51762b65945ed853a4519530db2dac1831425cb916a615c32dab39866f8b286e89717647cc30dd37ccd61c2dcb38cb03c9721663b4df1ba0ed28ccb60c1e27699a0ceaca5e99504897a7382c24b9222e660ce714126cc50c5374669b69f861d230c319a1c2598379beb381beb3986438708c38e1356334dd25432c668df28c5cc2343ace13742162ed7319530ce73a418630e5d9ba1867581727498a738629350f2acebe9bec195e1c219a918334db374f7)
(br 178
(k 8 13 0x1b691aae3acc30bf85dabe6d8e161c4d430e66567204df04bc578bb61cc5664658bb0e955c2cc5ba7e61c5e96a13630e539b615f12f1b63c9d61d6458c39572ec55caf30c1892045ed3557cc182b6619533a4b38a9b06c38a19835f4df39c30e08b61cbb39c2ecdf0bd98722c57c4f96755c56c15b2a67498361d3508b5f4df1ab2f655cc395e61855ca70bf9d62ecc336cdd18325e57c6b457afe3061865f4c5b326f85cccc98a17364cbd0bd0558973145b8c997a6db069f859cdb3dc674146cc98a06b5a357cdb06db5a6e9763dc30cdf61d41)
(k 9 18 0x13f39c274644df1ce3b46f8b9644b9839cbdb56af8ab30c12e588df22c37c9d1466186195e2dc09d57cc32ecdd0dd0e1196d28af9be614b54d448d8d0c298636c91973654a0ac206db0e3dd530bf8629be6193f0df61d5b5a45dc37dab1ee32667c0e71b6c397630e176664c319a36a5c9be16630e334bb0c505ca6a3a4c30c3334df6ad5f1ee1cebd8af8f75dd430a09eeb986f8f732a35a0b5335ab57cc2ad218618714a1865a8c56ac30e619766f9411eeb3848cc30c539c6d82fe6185c9669a9991992d4356664e7654df0ca85d8df15e7498617f1be664c33347b85d98936c186748db39c2ec1a96acdf30c39cdb59d870658db48c59cf1066976bb85fcdb0b959ce73b5575f433432c918df2946e86e8df19a5a86ac39caf2a460cbd314c28668db058b0e3340bd5042f4c51411ba52b0e6d9760c3334505670c536c2c442c6199a2ec1ce629b6c39be2e619a5985e8e72e66da7eaf86e8cd13f13f6643359332c3747594627e05a5833140a3315c164c694675932f53f504db1ab3326186e8e71d630caf0629ce37466b0e19a30e59c629b664cbb0668ca9da30e59cdb30c0f1204a3076902618c39b6c19bead816630c918bd2d4c88ca8618bd3b4f11ba6682ecc31872fec49950bb63c2d22febe98a0c330eaf97a738619ba6d8cd9bf0df9be618618619be3743d4714be98a73b0eb3814e919b62f4f755d6d)))
(br 122
(br 97
(br 171
(k 7 13 0x1990c8a9a594810c89025e8a90cfa9a5945b49a96539c4d4b28a699ac395359c2f4af8e732a2ee62c810ccabe346af9a6375230dd04c9a65eaee16ab2891b2ab6857cdd295210c8967534ca92a2d2142bb839d8716d57c810bb95f242254dd2953d04bb0e1322fe4b8cf93e9184e8b68dd2f2cc85d8dd03b97650b0eaf84e8509762da3c86f8bb61ce703c93618a4c8bd13a1364a8c890219523c3bc9b1be204a134cdb)
(k 9 16 0x1231765595ebdaee0c59b6918dd167504b4ade33e1b66ac2f461d992dea0aca0cd2ec2ed870cd0a5664eb09087156f1e4a50529416ac8137c1ab61d2119a13a6d85e967504d35b41bec58c5b0e03892ac59a630ecf8c58d59be316b78d314318b23c5982a5b959d875b462cb48c5ade316bd8764b514a3166eb32b2a7aaf81bac099506d9262caaf83356530acb9a625ec18bf916c38306c0b0e5a4df0afb161de594c595f2ce698738dd16530a4f46f96734d8113d5dc594b48b2a5e75b5632a1a6b28ca836c62895654d36140bd34c0a92853d3844f46996a3352316557c614614d35a418ec38df13a6eb02b7aa62461a667d730df316b497b1535dc2a4c389e8db2ec61c669be0c761c66af61020a161cbd0c38ab62c950815ec23c408a10812f4cd34d5f0c588b0e72becf9be1ba37c5dc91b3e2ecaf1bf1bf67c67c1ad5f3061bad99be31c6146f8e707736cbb0bb1ba1ce60cdf6a41ce5e86f8e7314264dd172b6b0e1772042645088119a10262b0e08f61c8f97a08f156af8afaf64a9a6b3a9a2ca694c8812a5b9a619a778a30d32be1debc98e2ca28c28d831653349e95e19a28d1f61c27a6159915e758bbb0e5ec97897aca5fca11653145ed7919147c30ac3ad2ca8ca84bd955e56f0c28c2a4630a39ca09b630acaaf206fb2213537d7915f5edab17328248caf0d5b22142c291f1ab59c4d57961d4d0a14f4312c28c39266556967c5bc9797712330e24636c669a623e142c29baa6834d5f06696e1ba6db0e1b6334b3a4615f6ada95943841a6b78b799d1bec394216f48c60d6959d3d6041e44e86e9322a433463902123306c3891ade4bc9b16f2421a34855f15f60c15e90aee4bc204cd3142ee90869abe242b7890b3e60c97834cbd03a8f2629b63357917b0d315ec38504db14148d6f18309757c2e4c71b3374df59c322408c1b0e1be5286e96e0cd18728cd348d1f5b55b))
(br 112
(k 8 13 0x2ae59cd312332c204c092a5dd652042555f4f459c5298e30e17954c48d3d34cb312f12334cbd0b28408a112a9e9a65b824d3d01425b98f5953d204438bd39cb50c3abe2bebc836d7915f4f55713f0d30812d5571ba5356d0f72ae18e2dc54a7a0d355c34d4d36d690c28205872f54d0db1eeabaca5384f4659ce0c59a6b388757c2844e8af9a66d9be0a50f763d7718b2dc2f4db02dcb515ad6856cdb18e196b3836d5b34c59c2444e9b6af97ab6835a508b2255950bc8c5b5ac3852831ca32f465b3e1955a49553541)
(k 9 15 0x61459d4d1775b430e50aca2ce30ea68c796f5954111f316458c08b299a2dab396906b5e45958d081614b534c29a55ca98b798a918ab85e9a6af851848c972f45d8b28908bd26cd361c6e84fc69b0e18763caf8c3b12142374c5aca2d22859555c5a45085d8b70cd2ca508bd1663161a64d98ac38ab8d35e54d29c2b462c8105b4815942856931418aa995f0c2826c7962ca10790ad0812aca1335654dcdf063aca2944c8a69421425b4b284fd4d20459c1e4a1664c51692f230e5bc34d4d1694fd8b0ad95f15f4fc26d6f08759cd32e6a68995e55b1a916eaf826d5b64c6e56716930e5bc4fcb794326c758de4b84e8af9a66384081bc8109b224d313a1227b956b697aa09b62d215e2f2bb8b556c63caf8a9850ab65ba7a2460bb28425cc51a6c3813f664a15945bc63857ca696925cb2a7e2de316b69a65ea821574dca084babe2ae57ca108734ca736c4f42f24b9b6658c393f1691775342eec3aca0b517ac3ada14eca86daf222cd33350b0b693f2d42cd3d05aaaeb38a985b8af4bc5b42cd2f4fc4fd6708b0b509914eb69361775b4b318759d57314059523314caaae9093d2ec0812cd2115308159d831353062ce409962ecdf0c39762b45785d96a1765b9ba06f9872044cb6621cc08bcaee15316d08163d5718156cb482057757c61c40ace5aa7a2da2f42da9e96a18731e5aaca04098a264204bb88b0b321cb504096a31ebc97ab684c863c8b2d4314bb9021025c83465aada5dcbd595571650b51bec097954d2134c5040ca33e3c8cf942bc8ab869932c385a4c0aca2d2c28d28d5b722ceb4ada15b2ca5a49b61cdf0ccaca5b54131461c176c394204db0e3ac26d3f13a2ed6d5042da9f89d29cbd36ce7)))
(br 117
(br 115
(k 9 13 0x5d85a93d32c628bf0abafa3661fcadaca4d456ca9b0a0c5594a98b2ab6cc8f217e4f46e8408adb06484c52bc15e5a8aea7a2ba6152134c37c50ca697d3145fc5f49aaae618ab96527a56ca9b320b117e7085f96a16a284c30b526a4849e8bf37459456ca9b0a5e855d7d25e1865cd5b1ab54c9098a458314bca42172c893d34d810769c10bd23e5887697e27aa189fa5e5a8a08be860d3f35664d412f42c49785fab65a8618b116a6e8b997d2e565076986504499862aebe993093282b99620b31265a53f05b9625744095ec189f8c7a86908be856dab2ae3c8ad95f34c5cc2dcb9afe16eb4a7e6d856cbf993504afa5e62ada0b11521732a6429352fce11722b615b2fc5a52f30cb505f95218f4fc54c2155b2ae459620b7214b90810bf22c9f96a6581616149ab22588b50588b55ecbb8b94f4d31b618f1575f430cb097d2ae408618579264fca92c427e664810af2a4be8bf60c34c2dc2fe5b85bae6a08575832865cc60c932853f1575f4db061ab60b48a92c4c329a5786156954c9fa5e2ca584326a993f286b485fd535752131595)
(br 118
(k 7 12 0x314cb30d5f28218a32a66ab630226e66aa62beab9770cd5cc5ccc5534334618db1413156d1960bf97e5e49eabe54d991570bf1b623e618931962e6ccabebe8f218b2e66055307899a1865b49e8a9b025a8598ad8b6a3e618d5aa65fabe2be9791617317a3145aabe18a2be5ccb5574ca83142dcb55042fc27c4996a3155f5b53f)
(br 112
(k 8 14 0x15d2145749516a54c2d52f0ae90a2ba4a8bd36c2545f4af30c66454c8b14e13522d5d07912a22c9a9862da9f84f8c318eb285bada5748517d15d594a10b317e5b4bd0adb3222c638254c32b6cf92616e24d3f2d55f0bf0b116a2842556930c50d7d0c30a996acc93f1ee22d7305792a2ca5f4b50950932d55f6c427eaf97329c62c4a8c596a08b30ca105a95ebbaba6e8655571572ba30d7315763c2fa19a8f8bf2de61aee17363c16ab4adea98d685e8930ceaf2509860b930d350d49425b4284955745746185096e2ae49850a7a5aabe698284db2a65dc5e42d2a695d069973655572be6d97729c2bc2b65faa616e4f4166d9aca5f55f0af0b2b32a9a5e5a8509be9b85b4b105797e32ca50b729a294a10b99522b6ae96a2ba56c60c5aada5e83166d94218e52856d992d4da856d995cc66456cb796a618b68b795f72c60d7318618634d772f416ebb9830a136d5d59541)
(k 9 15 0x264142302629329b857cc50c52da4c9a6142142142ab8bf062ae618a63d5734ca76542fc29c5e9a617d3141a569654284cd0991426e8b495f5b55d1370cd1954fca137c5f42945a4392caaba27e27e5bada332be98ab9834cbe98a5e8146cc8d3314664a50d33743756d1732de17e15f634b79a625ec9ada5e82de698c1b3262b2ab2a822a62ae3c42ee6eae617eb48b2a822ee1dc8f8935b454c8b1356957d314bb840aca5084f99608162d1f0a916a62c4b9260b51022a45299616a8fada3c45a90216ec08c0afa23e604a511f17a16eadada18a3026e98b24c30267cb14d48b57dab16d0bbacabe95d056d650b52945f4b298a508b295d06d98ab69813742d4264dd47c374628c0862adaad996af8bb8ad8bcaae574a115d2a656c931772ae54c314b68b696aaf996788be8b7acaa0b320a10cd55c55d7d17a0e955c62926bb8bbaa60d25dc0d6ab97a26a55d5b2fccb868455d7d26abb8314db2ca5f46ecada6acd8b49852ca2d2c08c2af2a9ade2e608f55c2fc953565bd7d47c2dc81674a12fab289511f4d42546ad5724c2545c8628910d22e5570b52e62fa6289e840b3a5bd652841652845390224d1f62c2de438bf0339422544b8bf62c4845f9725e82fc8faca3142d4ad926b685e46ad5b5944a85e8954d424cb56055f34c5cca183a4d31e250d7d2d25ccc50629a6508698b492a5a8a19573745cd410750c51a4528952fd77043b3e65c0c534d9b28218e18e6eae62e65faeead92f2bcc3))))
(br 112
(br 197
(k 9 16 0x509410b3a460bd28cc2865573574b295f5bc5cc27c14213d2848f1265aabe2bc8b55cc30a10a15053f1350499351352ee57986ab96f0595415bca327e5f836d650b296a0812d4c357c55854c558b29b628ca115e9b855c284db5942cc8f8af29430c5496a5f9be1692c2594ab94e08b08b48cbf0bd36d5d0529b62ac5f9be7b842830c95534b08c788bb0e30c6faa629a15d29c36c55d3d0ab8bd57d5d45c604d195d23c5faae2bc55d1f2e6618bba824ab4a0b73a42beb6b5a36ab3830eafa862ba24c408bd2ceabafa10263d3d1872c2575852d430ab097d1615b4b48b7aba54c12ab48b49b617731e4a85aababeaae29a08b2fd5d1ee028485574abb926dae6ca8538b395f22c5cc31e9ead257cc38d19872e6332afb664087b98f05096a35aa096e5e855ca097a6142dcafaba2057d1930812baab89eabe1162ba66440abec3857dad2f49306b4ae8aea7a2ba6e8ea194574cd0b717e42942085574478930710a763c812b408acc9852c430c5f842967504bd36d650b514e30cb297308b1955cc23e5dd17186be98f55c06d9862c5ab172ab96757c2c4b98a7057d1f2e6c38b3aae61a9a3561862d4ab97e63d534d4d3)
(br 187
(k 9 17 0x12317a26a6583c97e0bd615870be986b28a08ae9ba246668694950955ec50c29d57047b0ead9ce18534aad9432ae9186149515b0954f4c2a46b794130c136918a695b30c48c32a66cc3ab661ade16a09548c9a986ab85753532a2cd732fcaf0cb0b555c57cab96528416d532464d89a9852cc604c30afb0249897ae632a6149a94634a33e918dd17eab8be9b3595870ce95761d7b15d15b0ad98668cd9b0e5bc5759359405b1465f92f61d730598c32d46e89197eab8f226a15f2d450830d6f09eab6cfa4614630cdd60448ca099626a615731231baab93a0b54dc1cc498a3374142ae89e9730a15755b2ae91814aa6a6e2fc55d2329c574ab95b0d28358e24a8c28b3a6a4e9ba2ce4f46e96a618ae8b28caab6c396f504af31c534ae84a88f9862ca694bd56c654c286949530a8b8c284ab2a594c319d30a0eab2aba2b617e5bc39cb765454d852ae1862be6cc8130a575650ad1652d2694c29026258f2d53d030cbd56c4a85aaa612a5942b64a8b56153d1534d4b10950ab92a0c75945ed3557c254285a508fab6c2840acac384a97d2cab79862c226a4a89a8955745bd8517d595170ae92aa08619990bcaca9a8559660c71669aafa2c257c585352545cc5cd5b6145ccbe84a96eae96a748b48b49732dc2ba5a8ae957255230a7040ada5ccb563c2557d05a8b72042058f0815f5653345f430cae9935945f4ad91f6156734c034cb355ca715d0a755cc748c14331ca737434c59429d57574575732a65f818e55aca0ab594bf18f2ca699a5504f7)
(br 192
(k 9 16 0x17d2be5ab3e2b62b6b397e3a49e98633457c738bf2cc3346659f27a6585382a650a466189a97e15b1ba4e99651857d530c31952facfaae25e25e366afbb630c26c57d432e626a61b8628c26c61861abe16a5faa6c384183758906b2d49b1675cc20c57cb50b11572845a8ab48c2d413e558a361cdd67c2d41d45a8ca8b5254a10a312a2d447d85374c327419f0952d26196aaf86249b05aace618af96d2d259c61d4d1852beadb3e9189184f91f30c30d5307496730ccfabe6e9166381d48b2a61661665f850850a6a618c3956af89a82fd3522c0b14d4c316a4e8ab9435f42fa2ce22d3530d8739c2a6c38db13a9b9be12f5cc48c30e9196aad96f0c750c16e48cc3ab650c594adade6182955b18750cdf0a105e9ce5a82d49a9866e85cd172fc59c2fc9505a9865e4b10b519f654cd48d572bc1565a4a70ab94e508a19ba2a65f89b9be7b831e57cbe96a26e57cd98b4b1e2a656d870ab5f5656b463c2de5a8df31ea9861a9ac28be854d5f16f2bea1b5a9a854c54d6129a56dad25456c2d4950daabe624870bdad22b6af85aaa661c6d456aaed98c79651952caab94d2bc12636d6516d0db2fab297a2dec28ab9532be9a8af8afab64a986dd8a99852ca16f54c950951532b6c2b1e9e87145eada18655d7d2a630e0b561d9917ab285f461aae63caf86f8b5186a9a6a31e30ea997316530d8559cd3)
(k 8 12 0x1a50bf5f457cb997d34c1b4618ad1366d9b316f27e5697318730cbd504186569993740a9504738d30ab8f4af250ca91a6575692159514d2ba2ce32b0a05198e2ac578b761c55ccb0af0af0db1466595634a5ea8213f1beaf8af0af152166b984fda52f5412fc1165bccb0bca1633e42d7d1626246e98e14e7b87b8b998e2f54148ca50668b10e759c5e89d55cb7848c812b427c459ba578b28af28cc30bd2ae0c32b6ab91617a5193f2fc57c5f4589ce2ae668738af2fcdf0c357c7719920442c91aae17e55c9319930e1262ce61c8b30c9fa3e09b2fcbd19f2862cc97ae62e62ba6e8c396716755d230c39865ccaea825798e31e5945844f55f2b6d6863d5b08155c0ee47dad0ad2055f3342042be40aca166204569ce3322ca40986b38ad8b2acec28ab97357416f21d671362ba624b98c32fcbd34cb5))))
(br 102
(k 9 16 0x5796e2de17330c34d7955caeafa3b42e62aebe8bea466182e85348104a9d257aae47cb7afa618b10952dcd3032d5d10208112aabafa618b73bc5f4246abb0e768f76542f42ec30e638c39769198611f2e657c57c770a311abe98617d204ae95669891861d232f42bc30e408a1a4656cd31232fcc30c32dcef1ee11a53443865821d2330d17375650538c365430c47cca83c9969184fca957ced0cb37c2a4dd02ba6dad2ca8ed058b2a18e768bd3c46e90a23e55c658659e22c45b8788459962bcc3061afa1a630c598294b31a6ababe6f80f23b986186ae8a937427e768892f4b50ef08b9b617d2c41e4a530cdd032cb518676855cc337c6d861814a65b32588659526eabe12e15d0973b5571e46e876861aae3748b15b0c3374af48c1865897d0c32942c44f90212232a704812ba769e22162ac32a40891a9a36cbe9860ba48cca9211952426d8812c4d331448c50cbcafa2ae5f41e4beb0e1871e4be9861795f4d336c17d204d337c2046196a0458df294c306194a2b4db11215f6646651708b8c3114db2c4dd5956d)
(k 9 16 0x1da659410a097a1be5f9b61161ab68c143694d49c155c8fb0e3c8674a1899694b395b664dd0af0bf0792c427cdd55cf105197d167504db09e95e31c45294518295991364c9ba132294df01be3cb326e9412c41362f49909b20459c910bd2b41d4b134c34c37d7d2e5650ab9e2ca848cb99322e45e97d0c3856d8718759d4d3746f8f12958512114117a0b3a9a979ce2ac78b0e37439c48c59c5a4b156c59c61d5b374a1af65782f52317e0ee6e8cb0772bd6f07387395e36d6715d0db2f55f1672fa5f84085e83a9b65955b17750cb3a4215b0dd59caf17ebd8246b397a0db50d7d5bcd3060d9f57c59d871691696cc1a55f17b5f4356b39da1651ceb3b0ea685f4a0b06356af9671992f6b2a8616550c32d5f5bc2fc59430e3a9ce6d839dc359c50459c5cabe76820567090b02af8af9b6d9839d8715ec1ab66f8664e719915e78856c4589339c61cccafa3b4bf17d2ba6e8ae86657d17e4b8be86f82fe6f8f23ab56738bb15d1995f4d30755a45f4dd36c2be3b9870df1b633a29ac396539c57cbb9ba3c848c5f8dd0d336dbf5a41022f5233c521058b1208b3b469869b0e0d3624f16e412e6d84e89948cdd073b123126dad23322f2eaafab3aae6282e456d1f27ac382424591e2cebf8bf0d32f5570c525e1025c9762b6081315572bc2b62cac394a25e0ee528578978ee2c95d26448462890ace0b295761c59c8fab62c8c395b4848b2c4dd0a50ee39c659e204593d17d59d5732c5d8c73b457cb28cb23e2be50cad95714a4082ca40b665782944e8af1a6ab8908ccabe60d8715f5bc0e76cd5759c264588b29020ee52a86be832d5f08139ced37cb5))))))
(br 159
(br 157
(br 174
(k 9 16 0x2d616ec58b49461b63c47381aa5943759518aad98736c7ba82c984983ac36cc90eb2dc6f9bac3861c4a8759b6419ce1ce32c24cdb0cb0b718a6d86a9e22ce32a23a355852ca6d96d3242543045b8c536ce71cc36c6146db127587083ac708b932ac299251ad20ca9be39cc90ab314324eb0810ab3dccb0a115212e2a4c91952b42acc516e6d85943dc75b2a648214db32c2bc2f4db3548306a99618a35e75c6592e32a649b62bc75926075ada2da409be27c2a4dd654c91c21d65e86485a9be768324eb2dc324b28bd085136374c536ca350583032cf10c999635631ac986349710a398629be192519b61875b4eb505830c385946106159c5b46ad67655411a116e1d66dad2c19ce57cb30eb06e9eee88cb0c51ba0e7634655610c5375d136c3ac39c759d22ca3745e8b498a6d86d99a0e62446e83b4f10db374cd32c384f769432c6e86754132a2c26284f8c5694db28c36c5391f0e160c5a8354584c536c32ab0ace18a74a821ce789660b52bc558b314619532d670eb33430a6546a96e32c24c6589f3acf703e90a384584eb09f334db32573)
(k 9 16 0x759462c414ad299536c2a4e498a19d64c285a5354ab860da532a2ce16664aae1520d51b6ce819662b06d2a821ce5aab6b486f8c69a55c55f0658d56946243126d8e96956b2e619aaf8b9b1aa48af8b5859abe192192658e71af1d26eae6a48c9836cb317237d5f5842d4162738648c194e36d9551c1ee6e9615ac0589ce19b28cab60d471666f8384eb1ce0c1992519be36d5b0b50eb2cc2e4df57d69614644cc87b8cb1b6664695935ac182658b514636c75b6265414655b0e16a19636cc998d5ac05392e648c51826d829cdb335871be6e82dcb51855ac1b6ad8c28f72d4c90c3b062ccdf5a436c16642864c831664bb0e2e6097324b32d41b661cb337ce706f86f96a5997357c346c3874afe2fe17ac68b30eb61db70c9042992758bd16a1aa2cc6d86db564b87598a0c536c7494618a1ee39c2bcef32425cbd0c92cc12e519b6dbb06058992598b98bd136598ad1620fa5b83097a4b823c5097a489b61a92c2664db3141d725cdb322658c1825daf36c325733dd930c38324a35fcb5b2619219d324a30649466d8c50d52cd8337d415940db5043564b8548758b48fe25cdb32466abe0b5356af9be3c43242fe61dab17f29cdb04babe978ca94130e37d6739cb30584df3246a8519962823ac51a5e2d27b832470ad266b461aa19666820c56ca361cdd0c39667389781522b45e8cb67451861ca309732cc536d5b037c8f56d911eea0b2618932a56c1cea39beb4867462ab639cb28354b71922f4db146ce8eb8ab1ce5983826db3a28c0df25ca33155b694d58ceb1a18ab4a821b61d637cdd0dd1892a42824b8629ba37cdb15e2dc1bace9d6ad8ad96916673b0ec189787686e946306588ce931644cb0dd19a2d2644c93ac354628558cb2c44bcb339c32a1deb599233a659413dc2fe2b658595324768adb0e06ab1a26232659996314c3b92a08ca98716b32ad298d19562cdd1415a4db5cd6d))
(br 152
(br 175
(k 9 15 0x588e618a7795631c18a5385a98e758d58870b519f6145d487322398c29753ac5899606d9264b824c1ce4192e6586589336d9f0334ab0ab32c2849367cc7058a36c587887685f9b6418638cb1265a8628cb39ceb0d59da3565b4c2b3e27a5d4c29ea16d2ea1b6ae996ce8c29792da1962fdab15d674ba9ce2da19a17e658e718536d9f15d0e12da574b50cb614eb5247360c5e45c472478bae2e58517930ace8cb17e315c9172334b78668bf6ac0cd32cb56956d0d290a19f384c70bcb3e34ac199609f31c499d61ab31cdb57450474832c6d8e66a8b91d616273aeab982ac524b51492163989331c6f827a5d49f2d4eb0eb05b0c51ccab1be7386f9b6a18b693d2ba0c5214589ce0f536c558e737c1c2858b995637c5f8d59b61b6c586d9960b11da36d8b39c1cea08db16d1b61b6b89da19736cdf6cc7304592e0d5504bc8731b322c3155d214588cb06086a92e379b6438196c193e2dc5e89316209f1265a85749509f17a5a97e7082546297e6d836c950cb0bf37cb51852c462860ccb1833148539ceb2cc1626f8cd0b72d216951c5b99ad282fcb386f9b6b48b48ceb3ebc8468db1d2a4b0a438db1262ac36c659aa498ab5a45a4b10f52dc55cb906f972738668a09e25bcbd0f51ce5bc6f96aba85896b1671b62c41dccd048b22147335a52e4d50e70cb1726aaea17259c6698a196162738bd1b659c39cb70bd335690d29c2334334d51ce16739cdf17a5aada1961c20e132d6b1752e27a94e264384234e71aa5bcb50e710e1ce3d4db37d3d0852e61562ea43b460b95d43466a8c29ce3853d24c10e6a8e15ac065b465a9753acb705a8bd2e65b96b0428b54f49362c5ccdb574d3)
(k 9 16 0x5aaea5e45cc39cd33c41ceb685582c4d339c2c4db19628d7550439c4f47b9961b632c7596b0d516d38467cdb05e9422dceb504196334eb04a97e708d52d5831790b12bc6a8d29c23341cccb0334b731439ccb0bf384eb02fceb2c4db5cc33432a5f8c299670865862ae66d94617959c32ea09623845396716a36d95075b5abcae61d61ead98538b52ad7b1751ea5e4b9ad669815e6a9a636c739b337d6914105e868d7f39c36d9d5050b0ce8cb5059b0af0db06a97ace832c9716a2bc314eb39d4106d86d9ced5ad20eb3421d664c931a10733b4cb39cf160c2826d8504c70eb2dc0b72fccf8db69436cb30e11d6c58af39d835cc15e5987882bd871a3504d56741a6ce85e9b6b483c4c70c72fc6fc5b9a631a6dae6b5aba05b8db694e7033e244d50c7254db0db0ed3ac6a96ec186a9736854105fc3557536d4117f39cb9b361b65d45b42fce48244d5675b505ab06ae836cd30db3a46a8c99bebaa8230a17e25ec28cd3543356d0d35d4f15ad490b30b33b40eb51c6dae65f8ba8b58708bd65c655795a45d5730b594e574142668628409426f95d5a4db34c5ccb68b8b0e06d9bec4ad22e22dab98b8ad2ca85c46258729d751670db5a49e865424da330e53aea5759b021db30eb50ca718b286196d192664d8f1691a62da1952c5755cd4739d57))
(br 122
(br 182
(k 9 15 0x64c34ca68b596632d0b14d60c17964c8fab631e62cca97955c64c37db359c5e58339c4bca382d4b125e1cec18ab9b616aa3b2a1920b32dc6a9a618a658648dd36d6b5cc28e56d8f15b60c2b6c7865573049af269a8e4586d8b30d30cd65547179534a70c28e11b6a38ad98328e739beb48a18eb0d362c36c69836cd3169324eb07596a34d9f02cceb2d469b160eb68c33ad19a660ca75e419618b42cd318ed285aaea6642d46eb1ab581ce439a61a66d86d82444b9ced99712ccdf57c42c314e716b34c34c19a64a9a2167888f9ba32a18a34c60cb3534e70dd1ceb28bc875966a485e58318a316314d30eb2cd5f29c3ac2bcaf8b734c3244b9b6166093694c50af10a6982153d2ce136549920d52cc59cc93c4694c982f92e6d9ce1ce28628cdb10b34cdd2641662ae57cb39836cce70e736cb59be0eb60c13e24ceb1a6af8648c74bc34c2dcdd42c12612e598428b13acc90eb1666286f9a67396ac386ccc39a668c61d830e73066f82ccc1ace7885192ea69ce3aaceb0634c3157331659c60cc8b3aad98b16614615ec1ace5258772412f28da32e660d6f0eaaf262caf865459b66b38b5a92ba81464b8d32f4b883ad2f1463066d8d3314598c38c1acae08295831ab57c57da312f2e2b5828c5eb06adaf262da505baea12e6d8d0ace2cec1859cc90b11b62dc7093a1c2568b50b998339c21cdb1922dc5a98a0d33c4bd6b45fc5cd8f0c516ec1824cb9afea3b82b482ea69ad634ae08639660cb3146983150b2ce5185e9670cb314db0db16228c3c5715e55b64d41)
(br 207
(k 8 12 0xad9670d357cb515f61c0d33c57117157d6b15b073b1e858d3196af96a21624c17a5a9a6b5824ccb16b0c917a5a8b592669a8e04a9a6b598f07387892669abebc96b0a124cc18739d632d4729c55c18e648cd1a6b584f8af94ec3834cce94e61cadaf26dad20b9ad6ba85ac6e8d316ad7ae26142165d4f11ce2ea3c56b0659e219634da51b63355f5e549167167614b58b5b2a1a6c6819254854b1ab5878aea3e834c9930ebc8a390b0dd19612669ad62e6739161735ac5cc39d7920c284c396b2be4985cc61d8f36ca31870955a457d790669b65256b34ca75341a6b3860c6da9ab487584b9b61ce12e6da9a2d22f2a69a6db86daea064b5ab48eaaea1a6b39e23062f218336ca356c34d6b1695d417abaabed281a6ad8e75c4ba96764d41)
(br 202
(k 8 14 0x1ce42d572d659cb8836c1ee6d99ab58df9ce42c33469b1e2ea16ec18cd0d296e6cd6b0699be6dab61b62d4c1ace30a1aab98c29733dc5cc29d8536c668b9ace16e335830c91b660c698d9acebaa8eb4864d7130659c1476b59d5a45cc34d675d541169169050ad261c34adf9ce42cd36cc29da332618ac186d9a65cc8f8b9af21a65cd931cc18e6e85b9ce10e39cd3064db334aa098736c970518d336cdf10b19236c665692e266ab62d63746985a9ce2e6b8a86b28c68c2834d8b0e72bd6761c6b454aea1661b651d7355c33430e64ae6102614d31913622a4dd0cd21678ad608599a21614e6d9ba3c429cc90c51262dc648db39ca904b8cd255ad5a54d)
(k 9 14 0x282282698a09ce61c5a42cd415ac39cdf13713759468d9b1b6698adb06b496960cb895b2dea08b2b260cd9a6b48b498739c3065896715b28d410e737caf7bc1a35a4e71212eaa389096b56d6934c16936c9b61c56cc9a6e1695d4b795b2cea0bb628e4dca08b48bd1922d4e71410bca8eb4b06758a08b398739c6f86953715b504b785cd6b30e5042cc699ce5786d8e737def1490df5d42e6b58db15f0d356cb51beb28b3a82ed8694b515f5045956f1be75b522ea2deb28858758ba9a6738db61c324325730af13731ca1042ad2698598d31965a9935ac51c9b8b29ce57cdf0c3ad2644ba973326a0b8e1a65d4485651750db326b29670db5a43ad5f61c16931cc90639926d8b296a1ee24236ca48b4ae25d5a532669ad613736c2d2629671b6739be05cca136cce97534ab482cd7559ccc8afb223260a156da55c5416cc0df63d570f15ac06f9aa324b318734d5f0af9a6b5ae208734c19a69b1e0b73ac5acdf0b31a52dc9305994e1ce6f9b619a34a5a85ab0a1b66f9a6afad22cea0836ce70db1325acc91ba0db5ac6357316b5a459c2bd6b61c2eab4a82db84bcc90dd1a6b5829cc910b34d873342f4578eb0c50bd34ce70eb1ce599e22be2825a4db0b339cdf5358b))))
(br 117
(br 182
(k 9 15 0x17a5954118b5cce11965f8b28b9aba1a53146759515d5d45bd65504c917333a32ac38c537417332460cb32142cccb05999a32c27a32d832e65f9da0b297e2e5731cc850ceb06658bc9a61a615d214629925996e0c95e4629430cd1e2091334b50cd16e6496616a264d32f416a658c599237462cd317567416e5ccc1992598b48b13149357c13d282c597b0c5a82315b334c1be574c92f233a1922d265af2af8ca9ba3c42d46745b95e1d72bebc996196628ce8cb0cb314bd505830e1175316a08c198a32a1926296a13e3163148f97e1922fca33b57351c2b65a85a864aca3065f85f969093324bd57c0b5524b297e2b657c2bc5f8b363c695490c3b065bd653254114116a6ea5e08529c294b98850652f4132b29a63155f06694e314314bf0d32f56903990a18a62d730215832dcb3031eb290a5e9a6a085946fabe574b98a48b990a2de34a42acaa0857499165504bd32424cae829c3156561c5a454a8257485374db06fa3e1927695d13d172574b497362c16e6485895d2cc5b8cb1432f4a915d2be61cb49821922c4df1d45caea0812426495d0cb1662a42fce105f9526e8709a61962dc4f4af1622fc60cb332416eb497242b2a2f230656cdf0c1af22f2d1abe0df60c5ea821ba2cc648d30b337cd1b0e1a52157359447c0c11cd79049abec5b062ea17ec5ae608110a5745cb166982144f4a91bed9861c76a7ac18bf0c94bcb309e860b06192979661873249b0ed29cb9a865a869853a861b361caf8c395f60cb3059922b984095d2646cca18cab0657c3064d92f1952c569165091132588bf5cc491871872ccae8c39436945d4c395d60c2455f0990489525744294eb986d860ca90db37cae9361b660c875a4751731410b98e6d283b9e21b6aeb524982cc3c45d4b31e4b9b662be1795a4b11794849325e458af8504af9664284095f1a5214b4b06073695730db574b7314e7)
(br 142
(k 9 13 0xb30a70a15957319b57456c62862abaa08598b715d60c6540e662a82306ae942b4860d5d2e60c55a4ba8b9abaa099218a14d5ccb483156955ca719b2e6ae9a66d92f0d28c5abaa08ca8ca992192335b30bf1792ba654a10bf33583066b2a614ae85e84599a10aca867cbd3145aaf269ad2a38a18d31661732dcb89656cc27c2ccc960c4bcc192619a5b8cb1ec2fc9f087196644bf2f241b4a5746f9792ca5f8e64fb062ca0a131cb550c282d98292d49dac19661422cc628cb24dab0b70b51a3324931ab2ca62c67cc5b1ec185b9b315d24cd35a416ad28668955742d2bc8ed2ba37d851871873241f4b50b75746faca46abe2f229a2355f1575d457d7106294e30436c708c38bcb4a628c92143065d5a52d460c649beb28b99830b506dacabc9852e242ab61852fc214bd0e12546b4c918212a5a829c851792cc67da3053a422ca6dae616a0e66fcb294ec198a04098a598c916a6fad21b61b6699a32e61665f83b4649951665f85959536c654950e162d83574e7)
(k 9 14 0x16928217e095284dd5745cc6942a54d50461cb98d09416755d324614a08ae8d985a9a6b48baa82648a68a0aeab9a8e0f151ced06e9413852f0d30a6ad20dd27d5d0628b7166aea8219a0cd16f504d3314b31326a4b31f4528cd3241f46286294e50cdd5943245c4bc9a650cb9aae4286e8529920c534ab295d064aba315736a49319b15763cad861d3718337463cad96f34ca1aca15734d5d16918356c5fd5d5040cd5a54d0852de3356514d50437438ae085b8a092620d8331d5d5cca136c5fcab94d0a92c22c22a478aeab98b99435c428e50d7b14737eb98c88a6ae625ebcb06050b0618a3c57351d855a424c37c2a4935d45e4ba9a616a5d57356c1b64849e90a15b2058305ca42b98c38bfb4650c1cd836dc2e4c18c798350cdf59430e698cd8cdaead1836dc15cc165615892fe5cc2fcbf96570432462b3ac1aba738b4837c3245b9c21c2c7ad2c282d55f55c39c3358f28eba8598c2af20c5192738b71b61b64bc4ab1e18a5ead218f654c38c19dab9861c5d4ed5ccd18bc873b0e69aaea68a09470214d329c16a50469aeaa3ae60bd2e62d5a530aaf83b42e448485655a5076b4a628c49472e25a869b0a28e16e54aea14e2ccdf39d61141027ce116eb98708931a65eabe13e15f67460d732dcc91411a657d471410bf19b374afae61415ccd30d355cdb064a7a08557cdb0c51222e4ca8ea9c2c18b88ca9b6698c1ae65d4e75758b)))
(br 142
(br 160
(k 9 15 0x1831a656c0ab1427098e17e6f8bc8b53240bc992d294a6d8284bc96a6987b99309f15e2540e65598ec1867cc736616b2ba50b266d83dca134c5acc19666aa921be0c93545f9b61aa698b79691d216953428c69ab66d8b49ee508518709a62b67495ec783dc598a33842d2d28309691626a8c52ea69869849abe51c2ad833bc314639d20558a112e308b39465286982cc972242849b17f2ce489aa314152ceaea6d97a21633e33e51b463dcc88df34cba8a4966312aead616919f5e5a3076b461be69aea2c55f1af06da92b5b26063cafb4649b3e1c2c884187306a906639b614a3b4709461692e2508d2af269ab60d55a4ba8578b498a6f85356d2f25c5492bef7857946d295d0db15ec982be779aa3dc2fced1461062a421c5f8e62b6c98972ba6db3ec185aca38bab72c998359ccb0c90d31560e628e699ee2ccd51da1927486345ad5d34c32267cd31666a8a3b2a708574af33e64ccb04895d15d62cd518a1692bac5aea18b306aeb2a1756ddb318d0db9aa6546282159f5758328e399b6b98658af0d518a36c648cb28e314ab09d167314db0ab2d4648b485fb3e21ccb60c6cc2ba55b06d18e60658db5747364c2a412e6584b99237c324af60c32c2f2ad9b659d9320c2fc4a85788b12e6a80e6458952fcb50bf0b49426d98a1b357caeaea1aa32c60cc564c930ab04ab06b497306fd8b60d5d183074b5634ac1b16af8356f29b962c684af1696cd672cc51caf816e6a8c536d5b34ce7)
(br 115
(k 9 17 0x18abc9850c95b4196b98b30c296653ad2196325751891212ceca94916d5d4b509516d0a70b3655693142847688b192ba8ca9750b35b4b514d2da1956456509316d34c5b58b61c29c5cc69af261d6925c59c11634d6956c5a5570a190e366398d31912f25a4af30eb286f4c6af225e30653ad209322c69b0ea690adb8498d314d2ea15728660d870d357d6d0c29a630655d955a4a70a930e524ba9713b5c916d050ae66442156d5a4ba9710b998ab2851cab242b497f0815b4ba92615f36639ae650c5d4b2890ada698485473165b4b28438bf56d952d433e33e509266fc699a35a4b996d51c284979922cad48b71691694bd8b16536d7918316d50c1aa3145f926558b2853936214d30d336d870ab1b62e2ab85cabe76b4a2e61322d46db220b561d490b9af21321a65ab0eb2b2630e2da306c3a9a192595752e20db50d57057b0eb38c594357c0b2b0e5c55720419243abe22c314db34c1b6df8c799b28e57cbd98b34d6905596753437eb48a755c62c59c5fb66af9666f8c384185f99636d9f3162d2578af97f2ce60c60c59cc1abec59660b48e6cf8af316498c595f30e2eacd9a61a657c4a8ba98b2fc57c5fb3e0cb0bf5a473316c185b8ab3a5a3026d1f306c3b2607699617e49b3e2bc2bcb30e934c6d8c18e11b634d8b5cd5d)
(br 155
(k 8 13 0x34c2ca28cc70c72cc192216b29321325b9a674827c4997e18326c24cc9956306559575acaf96628cc715d2be14d644524b9956b58b594931e0cd42d651690ab5746456557cb534c14e698d998b57c5acc5aba5b9c22ba2ba698b70525931a61ee2bd732ca55ad6778b58b30ab574ed0a30afb662bc26c57983524ab37c1662e616b334d329d571be1a656d650a11b317360c1a6c7ad62e612a69aae30a76d6529c30ab29bea68b284d8bfb4a34c5fcc75ac166b5adea48b585256b09b66c2f58b2ccb2973574db)
(k 9 14 0x28e0cd5aca7384ab0c5b2215e62cae9d25b8614b29921662ca2dca39a614e2d4bf0d316eae9c213e16e316a39a66a9ee0d332456cb696b14734c34d65183574ab3bc029cd36fc4fb3e1c257ad615ea39962d629aca9650a157455cb2839ad65741cc6f324db0a316617338eae8de12628cb994e1aa33459ad64585b94e7b85ac8b19a12f28e6a94e778c197336c5ac146709ee5a86596510b28c36cb337c3546d8d896d654b995d3bc638b31653842845758305092eb99b63e8558ef0b32e628c60c870a12ca669b62ba7094e18331c6596a01cc594a32acaf1656ccc5b066f9921655746f8c886dab65e414ec5aae19a3dc6dae61b6cead618b55c55c33eab99a5395b63c19ac7866aca37c37c37db316d67cc5aae1c2ae81c253aae574b29b68585ccc7b6612ac585aab6574b711f2ba5ac1eeb696a17b29d9d0db1566f8df37caf1b62f59d33e47c32acf99755c5ecad8e29952ea66b1ebc8708af5cd4734d6901cce124c286594e12ac5acb31d20932fc68c57433eaeaf25f96704f97ec18b984fb06669da65832408b2fc97169192659aa4984b8cb16912e574459aa31cab3bc0ab50c8716662cdf08b10a29cb78a38b711a5a55d05bb1a31ec88c8ad215631e55d695e46cd653343345a9621322e630a70aba16eb29d20659913545d4658bd574930bd2ac5884985395d15643992778524ce8c916a5c487066a9232cab36662cdf34d5f))))
(br 112
(k 9 17 0x16ad2837d676146459539cb9ac250455cd898d32a362c2836ac89610b59aabc8abb2a0c96c585215b7073b2a32ac68d8b0a37ca91872be32ab999a28257cb58b5b062ae5acd30d6b2a614b58ed5cda553439c2d42d5a555c1be60c60c931a6af96b0f733e1a637d5f63d8532a05f92a549a506999a2e65b9aa37d4d5a460c2dc14e2dcb39a62cc3dcbf5ac614ca9b61b627c5785cabecd827cb70a08c9214db15ec1ae61261aa5986a8db1692be8586aa8e69812a61d5f34cb555c2dc648df8b996e142539a61a6498b3a8e0732ac254b360ce75741022cead9be1bebc8a90df6542bc102599be1624bd93152c38c1aba30e60c61cae966d285a88f8b58a359d5725e5ac5189315736c578d31cea1b0e574dd05f8f72ac2fce70e734c5ac31cdb1920ccad6559a639d4316b15e39cb305f8e4992ca85894734c29c648429a66d82fd9539d8b02d46ab16b5abab98d28d99ab2cc69459b065cc0b33545aaf223cd319f36636659ace0b5634738c69a60df19a6a8638df2d41bed99795959950c16a9e86f95d1526ace70d31162a439cb51671666f972c5abe05fb0661d491871b360d651490932fc578cb17a3245245e8a92d4ca8e0aca25e6a9661a5146d186f8a48911e12f5a51952a58318731a2d6d29a619f525935e41a65e8598d317a2a4e732632a724c9ae60bf2d55d62c326739ab0d52f464d6559d4115d18337c2f451d1f16628eb385eb122b61663358f0e757c37c54b123066255d11f1ce316c7b0a17321456d8f6b42a4328428e25eb8a5a85e82fcb39a65cc85187614316c7869a8e6f82f5472e6668a38498cd1661125eb8aae9aa2f2342ae8c29be5041522f5b318951cb50b51be1bec283545a8e76ad5d60db507390b366504a385e8e760c9796a2f24bc5986999a6ab4a30a14737c37d670932a455d5d2d4204ae99a37217960c36d731a6df8cd0d317e3351f18325ea1832d831a650d67215955a56d)
(k 8 13 0x4d8a315731d0b08536c15e51aca1b62c4d30a48d319655850c61cb331c574b59a6859473c4286528c52ca6e9b625e51cc90649b6ae82acf11ba1666586486e94e6d86a8b29b669ad60f1324b50b599609f2acc93b573028cdf19534d471732f21a65585e54760cd525e0cb374698df02d4dd34c584ab9bec7a160ad34c5cc1a653b1e428ae99630e5e9b6b486a8539b63b42d4d30ab2ae6f87696b2cc36c5acd19752e61aa156768db6347371c1ba6d9b33462d665837c32ca7354628d197959437cb534c37d8321c31ca1832d0b37413e659da3bc6d85590b1b62d4d367c2f42d455c5a9aa6997362d5f)))))))
(br 141
(br 160
(br 183
(k 9 13 0x1aa36c36ccb1ba1bab28d59da63cb99992944a817ab69a630cb5069b1e17a5e459ada16d294cb6942da598952ba6a82acd319617a61859ada36c63d95594694c785ac34cdb1fcc3aca03faca6dae6c59c216e1c25d4d3070aba5845b55336c354709860ef324354bf1171d212a2dc5e9c269850850aa66db1e15b0d357d9f0a162c36cc597a0d345caf5cc186d28d31b63063bc54c5b9793dc1422cc8718667cdb35474a928e860c5ac36d835243366197732cb9aba05597a17ade8b6b8a1965cd5d3545b4c50598db186384cb6555302dcbf34ab68c1aba2da354db06d996baabe9885f8c517a15e52434c54d752f42f43855332c8705ccc96541ba548cb0ee5a8474c599532469aea2a660cc5051b4a5d45d4d32f4b70bcaea5843b56d0e12fa2fabebaa7a28c9714a2b65c4bf18a658a19832b657b561832d4baa92618f19872be30ec182f5830b51a661d7730d650648b10e10b35942ccc96548517128430eb697a11d2625b44897aba832565070adaa482fd6d2f45094a2e62fa5e8c396d594c536ceb)
(k 9 15 0x1ee15ec983dd83694d50c50d51833143157f32c1866a97a5ccdb4740b7314db0af8d2a3a5e9aa28e57816a579ba36cc35b42ee6185ccdb1866285a95f36a6482be6196a36c474c96941ad306429920bf32cc308536d950b516d18ad297a75817ec18951b64284a84a95e15ecc856da52f593051caf96a63da505e96ada8b9b2a549c21a51a55dce118f655650204cb16a768c51022a55f16b5246757f30c314af86d96618a6746757f30ca197a17f30caf0bf8bf8628f109f64d5332cb28c78db5cceb6545ac17a75a8ec5857c2bc15e1fcc932c32d5f0a999257ca12a42be659e234ceb5dc57cceaf25ccce8af1b6284769521965e8c7862d6151c3ac778cb0b697a32250b1ea98675535fc3246a8658d52f474abe2c20bf6dd532beb992e2c217aaf8cb15f5ccbb02f4698bc996b0a8e5ac32c32daf54c1d6578509b615e658a99aa15e69b1ec9a3a2d65cc7246585e9aa0cb0cb3c5d506d87592e2a4bd1aa50b560a136c21cc1996c7817a4b8a936d7357c36d494c5750bd15303257f32d471b618a2a624cbf992b9b2a57c19d6554717f5cda90ce9a9059afe5f86d9490c532d5f30d6d0bd0af9922f432cc30ed0cb2ea648518e93159d0e91eeb986495f594eb5dc16a34cc30ed32c1daaf93d1835ac3bd751ee6a8a9863863afeaf99736d31061d532ee778ad99615b2f4bf0db05a9af18aa3996bf82fceb0bf32c74abe2b6578748b50eb0ed32cc50629d2698579aa1d662cdb1615d5730b517f050ad67b9aa3a5494740af3259d0a915ab98186a396b2bc2febb8af2f42bd7325431c524658a14f42bc5b9ee30e0a160ca9afe5ccbf3543dcc193116b5b454c2bc2dac597ea3b5618e3ac3dc9f17e2bd732d45dcc196b16b5fd650d5060d492e65f8e92d435274aca36d5f3855d))
(br 163
(br 175
(k 9 14 0x3d47a91d25cb799f0de10e4f99619f3d4c58cb29c0cd25ccb2dc2de7097e0de3c45bc3249757436ca709f16e32ced3ac2d25f4ba96d36d430db2da62c1c28e8b399f3d44758118162d6b0588d519ab685087f1263a4baa3a8b82f4c09c219ab68748e14755d34c2aea682fce105a8cd25cc1a3eae85f4b3ad25c42f2548cd5343c46e96f614c59ea14a12aa68b485fa9a6285c9696143ac6d94d19a2d2534d30db614f511f30aae86ac2e4cb3acbfaea0dd2d24a86d8e916959d852ba70b023022de1d25bc9716973c6f0d5ade5ec0b559ce10953ad690bc9d63354d6e45a4b11690eb17934cf51d23b5750e78e91bd5d1b52ae614b496f1791d23b5755851d0ed0b53546d86651f2f21d65f99617a698d98f53567882f2659e211e6d823cd33345acdd19f2fd81076b56b783c59f1ba1ea5884f9b6332ba86e85897167c32ceaaea2fcb555c354708d31673741c2699b60d516a2a478af22f4bf5a41aa3145a8bd0eb1ba8fb8639e3c432cdd60d5d5b4c3)
(br 180
(k 9 15 0xbf16a31e71c2ac1fd1767c60ca70a734c25c6998630610e6984a9861a65397e6d85a8399b634c59c17ab39aa17e32cdb1570ae96a8f822d1f0de2fccb058916574af374c35b416f12ebd84b8a1374af1521424f8b13c43c4b796a09f354c930c186788af061ace2ce459ba192bc996047a2e29c27cc32a471c27cc314e4b9b616a1e2254bb9425d4b395e47cb78b530c5ec438b52f4186479b6699ea2ba28c5b857854a2e22c22c8b9465f82fc28d85185574cb32432a648bf36c1ea2f4b72d413a2bc64ade04f3d4579522de5a84a85491f2d4bf0bf2da2d4bbaba1671463749516717ec283a89d14664b026184084aace2f467c5e45097e3025782bd6d32ab3a2e16f23c23c59c956048f86153d0c2b02b395e17a30ac097e6189e9671676055d34ce10bf16a3842a4c289f32460cca878b7e302306caa3e15e28647c830c523e284d367c3249f2fe33a614614ceb2a34d6f0af12a15b6551f17a284bf30c2c41726197e18316a6545f9752a4c91a615b2d4e10bf36d790b50c330a5fd8105f98a60d6d0b519234c324c55dc07d3259d0af1572fcc518347d95574eb)
(k 8 14 0x1da06f32c2fc579ba29255cd530c3542f6cf96730cd305b5ab2ae604c35dc5e42de37855cb5b661ba5595e27cc3010257af6619a67a83163b5575d4c297929a1ba186ca98b17f5dd5d0bf0c33b56d3ac1868b9952d622e33e23ed199530c30c654cd306b5b0264c22ccd12e5797f19550c6584a97e1866daae1ea346b6ade0c947c47d8b2ee6055d06556b604b3833ea4ad65e5572e20f559cb591732aba836c36ca72ea8e8ba8628c5aea39986195604e10ba99a5aac212e1b62ae7a8c79572d4cd0c322ec0ada2f25b467d6b19559d6f0bf11d11d30c5788f99ac58c59c211f5d470b020af1bf47ceb1c2ca8c984ab5e1863ad1f5dc2928eadeae9a62da3d418aae829a59cb895e699ea0c09ba0cd3d4d367c32ab38d35bd6d30c2b6a68649950dd30c3758b2eeae8ca9795b4eb3c57d)))
(br 161
(k 9 17 0x17d2da5956f02de75afa1d6529862ac2fa619c22c25d423e618a75b4ed0ed2eccd0b69da6a830c768e12ee18661ceb55c3a45b4619da3557531c60460414e6d8af32a8e8beaee3ad610a9b0230e6d97b18f5d54d16f594584bb91d69461cb518a5bc7aafa1ea4745f56160433475aea0d53343d461cdb0ed315811770c33d430ceb5d54d1752f21995e5815955f3240b130cb79c20c708936d1705996a36ce11533ac25c60c60d5f0cab06604bba3e2fa5956f3ac12e18ac099527cb29b6036cc715e548a33d4ca87aade594e130cc95a41772ca5b4ef31e385170c09de5bd5316d2ca2de538cfa2e6d8b28589651572de538b2b1e6d8b28e12d42cab7830e8fada59c33e8f86694e2ed612ca1755956f5dcc3024ce12bc474ef45d7d05a8384cbb021925f56f0932ecc35dc6045956f2ea2d5530b29c28bad2074b223d4c305399130cdb1c21650c55f42ca748bd5d4594db0ad38411e558b39722ca569ea61b621722ac6d836d6f30e619321560bb5a421d6f0cd176c39865a85385399219a264db07a9565a836c36da71dc25c2d49331cc30b53857902c5810a73346ac74aea8e8668539b630d6d1c28babe6982becf87aada5dc25c5d421d6d57cc31172bcd50bb17d11e2de2c44b8bb91e0ee53abe2ae579866684c4d514e2ae1025796f2a60811ccc8abe618be8b68b6aea66a2e6981bc2aebb91e11e07aafab794216a628a757c57986759e20f531c61c8b817631d6957cb79ea6d86d8a73ac18e8b95e18e57c31d1709316a579c21953065dc578c097732a37ad22ca1832ee5bc710952944595ebe9870a116155ca485a59f3165345a5813d430e3149329230e7aada2d222ec0acaaf8be85f5830815dd6915f5c45f4b4aca1262fa12ec385aad24088b5b51f30cdd)
(br 158
(k 8 12 0x55cdb2d6302a98c08c0926126b68eb2fc54cf50e163c1ea0a52858130cb6863d531d2bb98b5bc36c16a6e986157594c1869860557325773ac2ec2556b06dad6548698a15ac5acc90c9354254d316f36cc355c3242d66e98618669ab67a83026385984a9a6aba2e0a955c60cb2ab62b6b798631e0f52a468ce0b4aab8b7aca0c325454b026156b16b1a6c5b3a60cbb817ec5ad6346bbaae1b660cb59770c92d65aaca16b59581574e15a456c1d65a8c89aa2ee1a67a85a9d6c3aa631e0ab34cf50d309f324cd5ac32c3366589f09f335533b4204d367cdf92649aae67ca72bc5fad63465ad7f2ce18723cb58bf56c2ae7a85ec5aaae56ca4ad619676ade2ce17732cc0aba33ab785dcaf56c5ad4960c25c3066449719114212e65ade61c6f16f2ce55cc397e2ae5d42ba9897761cb698127d5330cf1)
(br 164
(k 9 15 0xaeb362cad198f0b6aca8b8c78384b52ea8baae5ecad8ab8648db3bc384cf97e0f567cbaadeb58183186c3aca1866a8c1987090ad62aebe9868fada16b1ea45d7d2a616b6147a856cb592a3d57d30d813743841d65baa60b29d64c8a736c0b7942cf8399d28e87495e2de63c5bd9f185604e145c5e46d8a12f2778d31b33a45845856b67c34aab96f2ba6da3a22e33e5a95d3842dceb027d9f45c5fcc28f55ac615531535d5813241ea61457b022a67596d37573060cbaa62b582da5e8d333517066ad654cc91812ae33eb586496b5bc5ac60ca9a6260460d6d2dec3819a9897f3025b56b5f4c33c45e4c68bcb0a2f211e61afa2deb79668b96b0d561c5ad5d16a668674bc9e217e6d8528c38cd47cdd30d6d1790dd1b61862d4ae9a61522d430d6f2fd6d3840bf1ba2d5830c36cd8703d45aaf2d5b3e574eb0668c719aae866ade2decf85bcbf60c2fcae92a619c217616a30ccd0b52fc1792d4e167cd3054cbf3542fc6484399a699de1af1832d55d33a192c385a8648b714a66af27585acd30d36cc24c4f9d60bb254284beaca0ea5f8a50a1324c306494a6159f3a51d1870d567c748b69a536c17d34a5a9c20cb60cd51a61a51e2335831a53a4c35ec6946981b6dd9862d6c199f61461d6d0d32e660d7d5bc1aa2fa5a99a2e616ac18709861866a97e12a0c35f4b53a430c6986998e6daba988695310669de8e854ca5153614eb1171ab2945fd8517954c254a99a6708142d299a0a123e4a9c2153614d30378753ac709923c4614614a114a6e98617d34c29a5f4db35a2f2c1992374f56055f)
(br 166
(br 120
(k 8 11 0x5e8ab9ba2ae6a8af99617a30ec79792e614a5e5810908bd6d4ba8dd6442f42944098617a6a9790bd3b56d3342be31e18aaf996768ba95719a2ba5acbf06ad5f2d65f85296b334c335430c17e618932f4559a69882ecc9185102618578578ba90e334c31766a82f4af98617a498204c32ac2ce4c8af986649a614e15e57cc332cf50ba8cd55c5746446cd8b152d59695e46ad830b135609f60ccd17ec38bcab66186686298676abe1320f514a2da628c1b0aaf9860cd5d4ed54ceb)
(br 110
(k 8 11 0x5a577169604c32ec638b72a4e119a17612ac096930d6b0ad9d6ae8bb8519a705dad65389730d870b70bb2d25598e1c269ad6366c899f5ac5ad6916b176b398619f5acbb8ae8c359d830c30ab18666a2e5785b8af13245d8f0c330e095162618b3aba116549c218654ceb2fc302b68c39b63625a42e68bb021a6b59ea1323166d9d61675dcc5863ad622ce10ab9812546042846151f61c594c0aba758b48cd0c5991254c28cd604f50810732546049d2ba2d25d85096731d771212ae5a56d30d5f)
(k 9 16 0x1532621167087099a14259455ca930c16e6685e85b99a294629861162fa618a5384eb0b595d4c430e5e98314e758254c3384db095055b4a2ecd50d531461c6296d12a61857c284db30c30cc53ac34a157694c3167574950bd594574d5385690f72ba33e644c596736c6543e9c20c398a594db1aa5dcc30c3063cdb5aca982acc3986b395219f59dad16714e5e9ea152574575533ac0852bd5d05f8a74741663e9c27b825c56caf1772ac66a3a778669da2ba0cf8fa3f9b307d61c2fc3fa2e29d1d19a6d835a63985354658e1039b3e30e67cc59de63cdb3d418154cb70932a647d5d18f2ae574db1da75ae618e5745dc768db334294335653845d4186d6ad208718b36d692ea5485a431d5336d811751861ab36d81334f51571852f254d812f611f64447d8715267c31587604605750a9335790e1b0ec5854d812f65d585062aea5ec2a654b02ad98630e5d4605850c55cc61d8b5745d4ed3ad5f3240f529d6b0db0ae8bd12a50ad68b8cf8c8b7e2fc67d6b23e618604c31872eeaeaa61ea385671170c519a61856c4a986186b384a8bd5acf50644eb1eaab98f2d66d8334ae98130ce15f41173142bcc91d62a65ba3a17e1cc264ae9d66d859cdb4c405395645ca13bcb9029cef15e8b99a2a61326d86dad67a8e15cc0c917a12e58a3a438c08b117a0bb5b42558130cdb15314e2ca604ae9860b75745ecb28c3264bd059aba1b64c9927583223288512a508c526204098a08f24c9516e619d65c84b8a716210229c5b9d617a21430ca136ccd0bb06a9b612a6694e302187176509b612a2045e99a61860466986b59ea2ee3020e64a8cd0d512aae9862ba186c09855ace157cd3)))
(k 7 9 0x2d416a5b8629b6b7ad22d2ae8ae877ade574e11870b563ceb1b6314db2de32a614e11aa61ad25f85f986bcad20c32fd8761430218ab4af2b68768385855a431e5f96d5bcb50c70619da668614b896a7484982d4e12dcbf0d518e6dabaaf859c5b44f99a658ae8aeabe14a5756f0932fc28d6930c19a658c30614935a4bf18316b3355d354f1)))))))
(br 144
(br 122
(br 158
(k 9 16 0x302638b48a1334335230a734c57cdd0918930d32ac6db0e0c5aa6c789b94a0ab34d470afb225a434ca136cdf16930e57c54ca1aee639561ba6d8b392332c1be789661ba3c49195f2ec3bc264508b330e59cdf17b30e5d55f34d6b3542c415e48caf9695acd51ba15e57cd32dc5a8ab8bd85d855cb3932c09a632cb50604b934c34caf14e2a65a8dd1b6c38658a19760b934c6f0cb51c2ea5085d4a12c4db37ce70bb9ce54cb28abad656c11e2ae4f855d472b6579e2cd85d4b5b36b781a6b596d312ab8788b598337c37d750dd5bd5316b0df54cc196f59c37d651811421bab3ab6c38a38604bdacecf8579812ca54d870db2ca2bc61c1aace95e1bab3ab62b65dade91833eceab630eb58142b29b630262d6b55c60d6716b5dc2bc67cd30cfb2e674b39be0bd98122cdf2de30269b465dd475a461c61dab2de14ac68c38d359c3345a4c6987052b0e68d752841d461c5d5a32846691e18368cb6869aea0b534d8750c5ec37d8714707748c409a6b3b3e33e5ecab96f0789a65bca1b0ebb875875b0e14a664df09d2ec2e2595872d21422558d34d8b57cc3)
(br 164
(k 8 14 0x2d4355753022bec6873aca2de1ce34cd1aae2de0db34d5761c30e73aa61a334c2acdf57c8f0af9a661c18757c2da6fad6618bd3c4354618b50b537ce72cc2d43c56b0619e22d616aafb4ac0834ec386f9babd97508b1a6c3ad60b557c604dd5bc57c5dd8755cc3034cb555ce75f41be61d5f63436c5f4af98718734e2945ad7b0812d4f117b0bb55c6ad6f03c94a20587374c30bb1ba2f4e75b5430cf97719a2be5e8af96a69855cd35f45dc244698af96517d55c8d2d42d43c97d2740df61cb52fa4c8c99870d308d16ac39325f4bd0bd2a4e70c30a557cbe9572d6604355770bd18730d6d3c579)
(k 9 14 0x63c2ec654d348d6516b02ecdf34d6536c36c698e75f435468c6f9ce1b61be739a6ba85a8645810d32d5650d32d6ba86d86a831463942156668c8826d8b284ad36d6537d53036cdf54cb396b2be16735aaf96b67c30d770af9a611a6d55f3745484599a2be37c739721be5a9860e70b530e5d55f246619620af99f48c2d5772d6698e72f42ec6f9790df57cdb5f405daee619a60bb5dcdd31e31e1ba1ba5796f30c2ec619b69185d8336d5afa6f84d84c9a637c5d8788df17661b7e176c79ce0df2de36d690c32d2738b7a4616a5ad7354c2d41665a85ab0e0bb63cbe9be73827cdf36c2ae274bb0dd5bcd58b79753566f86acdf61c1722d57112316a35649b0e30e559a661abeb6a860604c996a699ce1a66d8699be0ea5ac37da316f2f62deb3b2a0edb2a116d1a8608b68dcd17b1676ad9d1bd5e59f0389a6bb9861ba3546596f0c1973326ca9d601e2bd91661993654df06f9aa7b81865cca116a64c64cb9654d30d50a716a69834cd513e6f8699b61be356ad8ad8d32dece986cfb0a0eb39c2f2738c32bc314619be1865a855cb914207530c5b8bd6042aebc92e1de23d930b51726f9a68e867d9d0739be2fa61878b5ae68738d99be17a2dcd31ad07597a6e4a12cecf8dc869a3ac9af25dc18a3559d1cd326326dc8c9bb2b986face1861b634ca10f135434cb70eb1a637d935e5955d547)))
(br 142
(br 155
(k 9 13 0xb58cf94e5bc5a83559d18339cdf0d31b61ce33a7594e1aa1d6738f73547387b97a698db5e418134cc99ce5a8c1873b3a1cec09beb486d86d97a17e2ea2542acc516ac08bd95e698156bd85eb462f6c985b8af1262acb534ce757434c5e466d5d0c79265d8674b337c23c5f449af231eca82d48137c62d5d34ce70b993eb58d986fad62ba498122b59be6984fae66daae15759431d5d0b734c284c085e83786296e294c70bd335790b72fe16e5f8ba8c53255d3ac2fcd50bf9571ee4f8bf0568b33dc13e4d98eb59b62ca2ca2caba865d5718ac08ab8b28bf61c8536c324ab37d530ae99233a6f83a4324df1532aebc94ada8528b599a1b65eb4a1ce4a82ba608b595d2f4d318515d5ecc915d3ac574a3324698db61c3665b8a73342946686db0e6f837d831663062cd775bd650af1ce17a3245b9a65a8508649ab0aeaf269836d5d2844b1ab1be5984995f2d6509a62ccb7857ae636664c598af96b34d790c99cebb8ee0f724c37cb35fc37d5335549)
(br 161
(k 8 12 0x2c24a86196a18a14730cd30d32de6d858461d6b34cbd861ade32a34d573bc34c3245098675ae605d4c355c156c39926f830d750c337cd30b53542ae24c34ca130c19261976292604ab3bc2ea508bd3ad5f037d670694c55b5875345ec1a65385395ec38c396a2ce1b618a3558f112ca854aea2d461992c38325750b5192c3afa6fac20c32e41762ccdf6ad5f0af86558f61c63d9d584b88629950df09763cb50694b92d55f5b41a6195584c39925a8c11952557d55ce7)
(br 163
(k 8 13 0x2d461439d750d32d41ce5a992ae85a8ba8b537c32a4a9850e72d4d35842d6db873cc32f21952ea648b53dd8104f9d21de1de619a61865e432d9539c30cdb55c39c69b261a31a6186caa9abd85a8a4986b7ae60d530c30cd19ce1495ec695791852fa5e55d15d5d467c74861b56c09a61a614e2ace70629a6658bc8e70a6196559866f8614c30c35d4bc842aba75abe02855732cd50a73ac354578eb30c30c2f4eb36c354df0b98274f732c619aa1463dcdb0af2ba75830cd519d0f26285790a6f9922f636cae86d8539aabc85e857db333e26cd522ccf8ef1ccc0877af632a34abdae618a5d4bd97a1d619d3bd7b2bcc30af18a32cdf34c2ce30ccb0cb35437cd32d40bf5cc5ccc322cc982f2142ceaf6584c506198a5595e14e0c55e49709730c2f464b020e65a8c2aba64cd30c32e6324182c2aba14218a54af27582bcc90c315e628419aa1865a85c8b534cdf39d69)
(k 9 14 0x2fc5d8cb14e7b9aa2ae6182bcab14630c24c979767485acf72ba146c39b6187574619d62d61d2bb8618b7187187284db16b5dcbf15d0af18730d6b18736cef16b63cd31571ee1866f8eb0b70b731430ca136c14e574d50bb30c30e509b60c530ceb1532ae2a6b39be64836c61aae5ec5ad730c315737d530b994ebb86d86d9bec79a6b486f874aae0a52f45b9d60c73a41d263b0e30e1866149d2ea574eb075b0e6f992077191284c31aa314c31d63a49331e2ba2ac61ca702d24094262986648ba8b4b0263cabad60c3192b28cb37c16561c6ad813a43a57b2dcd357c0c930caf049aba15d314eb064986bd8c585b84b99216ec098f34d870c937d5f0df02a4c937cc30df2ed671a316918b61c62d7734c16d5958730c6857355ce7061ca517716b2ba578b7986b29d21ee6a83555707d3dcdb05298630aae9d631e1e93825dd655acab82fcd516b3bcbb86d8c3b5e30e77aca2f26159f036d6534ac38c29aac78955cc37cb534c0955f45e4d555c1a65a9850bfaae6a96561ce705e860af616aab987187324e70d333415d284d31ce2cc1a6508e72eebc9aa0b7304254529861665e834cbd5e4574c90cd61ceb0cd0ab1872dc1d4c312a698575650bb2ca618aeb0a649d219a3246a8668e961cdf57d49))))
(br 117
(br 115
(k 9 15 0x9e98557ca39530c2b0ea68698c3947172a38c534d5f2e64dc2f6c2a7a1222e55357428e322978648c537c6acc794722cc9aa618f50ca3ac234eaeaea2ba30ea6864a7a0a15342853d2e56515f29a5a4182629850b928e352c28a6947314d35746c4af8bd8a3b2654d5d5d428e5a4c55e42fab095f0c34f4a994914d0b94f55d61c2e4a494d595770d3030cc954cbc82f5612a62a6648ca0ca54c26e3a99217a5caba2ba4aaea187534326428ae92aa3b0a0af1f4214b914d2f56515315f61c685732d218553561153594116a9837d375d4c3aba16130c34c658c1af65d55d15d5e547057da95354331581037d4d14d1653158757c62d3d0df036cc7a9ac3973314314d5abea1837cb498a574b297954d6d0b485f56961c63d7717d2daba8c3ae619230e6297d5854326e30e2eea6a7a59434c458618df5d418b4bccb98637d690b2a9a1654bcc31692e20ea285752ca6fb0e26ec9aa60b91924dc61d7f54c5fd4d57404a98330d8517b67430d730c294ec98315755e41a64aafab48c98af19d5d469aba12a3245c8c99733156151d95)
(k 9 16 0x29a18a1812cc4f8936155f181292b28595951656055316f14929a3269b8a6ae6bb860c49b0e4f424cd3185524524c157c61c605652da2de10a5f8d36545ccbb98b15f604b6aeaa98654af2a63041f4a9aea2a669a8eae85a4af8c3850aea4faa614227c3c8519432bd4737c34cc28af8d5aee61457cc28dd584584a9ada52814a78aa614a5f4a9992ba857c335873245dcd35942fa61c61c23ec39ba2fc628956045d51f2ca69aee2ee61d7356c1426445e8baa92595871875cd531cf3020c5093254d314acf85c97b5d41723158118562c34c668b699214262aca1655a4294629728fb0e1a3794be861da52ea595810c55b431449850aca1a62fcbd62c33422c69b4a1a6ba8c398a8fb56afa9a1873244a84aade57c34c61cc959432c62ca11812de6e94a9e862812acf9875f4d30b6a9a5285d51f17a18a294a157c32a408b0afa17d5845b51f29232a5094a29a284294af314dd14d14214230eb98c0a9230e5794a292306b995f5d4c950c0615731ab57d4d60457d5d069aba6156931419a2e4afaba5a41a63755d6049506ad5f604be9792942c2be8f12be0a53c4df05357331452992302bc8bb85e9811922e57d2beaeaea0b7ac2b995d05ecdd2546acc18ceaf6356b98204a12742bd6f315690d306e92ab4834c955745d56f2e6beb2aa398618753450837d87061ccd4f4b7abe2d21a666a9ab284982fc6297554c3353d29a50aba09730c2fca72f453418ab99435a45cd530645b71be5a4c9b0e2e6a696f594324b4973575950afa9a32ab48b9aba5259f0c92920c5325652d230e524a1ae60ae97aaf9a629a524dd5b454cae8c303ca648c3b16a685fa8ed58c384e992a9abe0629924ead21ee27450d8709d14a619ba3465cc574575870d5aea6faa69b85e85386496530c4c8ea1862f4534af9425744c965314d3604db))
(br 102
(k 9 15 0x538a114a57829a6198a16914d55ca70af17e11a2842fc9529d5d354d313d29a186574af31c13630e4482c91a2ccc91492461825d8af0a49572ca478be847a3e4a8568a1040a9a5f49557c5f85f4812ca314af34cc306484788112a61b0e16a30caf31ce90c304d8c90a1146618ab31d8713d30432a1570a161d4d2921576553d254c316a0c3b5248c628bf16a61aba578a6846815e5091a1a4950b7204c334cdd09b0b28d55745ccbb2bc518d3051b0e55c294648408c95cc4f41f42348f56ca3a4611a254bf2bc2bcca8a694211a244524a13545344098a05f55b14ec3a922ae9eaca6998677830caf0654c362c51b0e30e5ac5ec6acc3aae15e629866e85f814a589ba5a4c30c315e649be0df3145b862891102619a60cb2d432d9519506198b374a555c0df61d5f5953d0c116518b27aabb0e2ca699b619209f61c4584595621ca50a527c588ab37c22cbb187116083116ab8d26182d4c32bcdd078864aae619de30e0c91ba30d87182ab8bd36c122618810409862f4b534d4305f98659430c609651a6648186af9be374b55256d)
(k 9 15 0x47c22c57cdf06930ecaaae3565bcab95e6e8ef06faae7885d9b61b634a604d314a15f294df5d45a51f2de604dd0c09ba57847d951be1ba57857992ab8578b595f37cd317a07737cf105daae0ea264648ab98702b9723757d204df39cb50df17b39c3755715e1a65e86d8bd9ce18757cdf19555da9025c7355c2ae57c8f8e66996f1572d2356af9be3a8b486ad873c46f849857c4f926ab8af3748b0bd9871692ece71bab398a1920db0db5946f85958739cc91d46e8ab8788af9926f82bd951be22c23e4588f946c38ab8df18747c5d8bb95ed58ab8ca95ebd828d87604dd2942ca5ccc09a61ba39c2bc698cdace78aae0b9956699952f6b48698ab92e2be15f25d571831525798139c5cc5a4e7302788c09bac3832c61ce732414627d8737455cc3845b02342b39e20e71d427cbdb0eb49be62a9a057d57324325651d42be648649be30e2ce50d57374a50c38c11be3747539c1ce6f8cb15f1ceab8578df3c408f2044d9ce2bcc09a631614aab8ab98159cdd06fabeb296a9e82ecc916534c5a8c38c3aca19755c698bb2d4e71873c414a5a852847ca561c136c396a649be28606f96b47ca5187045a3e529020f2648c16945bd8537549)))))
(br 171
(br 157
(br 123
(k 7 12 0x14329c264c11aa2ec354af1be1323ac538cb09f2ec50caf1b620c9f09f37c5784194e15d354930b53ac24c2d55332d693242ba6d8df15e1925d82ba3e88f35470823c5945a93e5d99218f5ac3246aaba5785d8374bb27cdb24d3705b58f35423cae9b619a32436c669761b66e85943256d16a574bb3549f05c89515d22c4c9aa578ca86548f0c92bcbb29d23)
(br 109
(k 9 16 0x6493e0dd0c539d8729c284ed1871822cd5d0e7153024cc95fda357c11e7385493ec380e64a9823024e9ba618918931f43f89932441824c7d37424630c9f1dc2641ac7f16620ce718f18b1baaf94e061942186bea46478618930c386195d67cc7a464187787f13e738ce0ee1ce3f8871a32862ca6187f07f48d5f02b4c348c48d37048a6a5091e1923744c93e6089193702056d61cb589188f30d5f0ca9ce324619de246192618539ce4f93a5d8b48cfb322e25b4b286456d27a5955f091adac78b88af8c4a46b68e19955a468cafaca11ec799f29c18a7a8bb1224fb0e17f2745fc664a38bb0c48bb23dab57da309d09506e8f2b8891838ad260b464f862d5f1ab09310c374570770ae5d93e2be1ab48cbb23d8730c67cc78b896d6445c4b6b0e2a64f43146a9535b55f19f09198a73afa2fe9b9da16648c67d3708937430caf99230e4dcbe9231ba338be9c31c313ec399309f1922cc67d232cad58f2061b16af8d0b0219f57d870dd2d2695891692be61ccbae224664d7d0ef2beb2982ae92e32a354a982746f30cb284f9bf1473562ecc3191354b295357c5b4b89530d52cc61813662afa0ad324beada5849a93a18654cc98ae8aead2c58588d5634356b88adada2b6b2b222862b661afa2ba0b135462ae216630d692ca29cadb0e3c9ce1ab2cc538bb4dcdf)
(br 179
(k 9 16 0x13e5a857b0e575232ec3343543f8579161aa4fad633e33e5daba54c1fced32c22c324af04f80e6df8d6579ce5a96b0e73b439d5d0579ce5d9660b296948cd51d23021656bcbb08b57448c5d98219a5a44d45db0207170c5dabac38d795d18215315c858bb61c973742f6918608d7b2a0ae2a667cdd61c973c448c4582ed230649ce4bb3e47830e5d89e96d354ca9693c470c3565a46fd8727c574951ac61d5b16930e324bb37438456c27c4a9766ea462fa48cb48d5b0e17b5745db7e0c92ec91997654654dfab67395e2f617b48c8b12e2f65dafe61861c61c5786fdab30e4f9ce5d8b684f88b50c574c38859d309f70c6f5f45f4ad92e0c68bdabacd8de057b7eb89352da4fb8623d870c3aba5b430ee193ebe8973c43d4ca8b50b5195374811ab0ae97d315c3325691952ba22c5a4478af0ed22dbf0c890e1c34d48b1bd332644b48b52ca4097611e050a6a3148b12ee1b0e35670d5b39cc319932c1ce45aa60354e76fd912fa1ceb4873b0e18a16d644be9e21ce30d870d5186b4b5615e3c4bb2ccdf)
(br 158
(k 9 13 0x32426e598ed0c38c3a6e5a4574b49e2599aa0b49532cac393e648528d50f12cc649766f827cbb95e1762ba50cc395e5a8599da0b2b0e648b337c6e8598a70df2bce13ac5a4ae8579662d25083b55f0df2ccb51ba16d3b4304648df2cc5789f0df2c4574d53c4cb0355871be5d8758af19530e4d857857b0e5d82ed87604c90af1d66082645ab0e579925747689a9be1aa574c12cc354324df182a986f85755f1be22d5332ce70a526a26ac396b1992ba7685a4ae9c24a8d295d3042ee758ce8df1daaf82ed5f1693acc113514a304b49812742ca378d52bc2ec6a4d0aba09f37c56ceb176b48af61cc904a8c5aba4f93522c9f2d266822cdf574b593e9a91613e4ab0209527cbb093284a199f27c6f92ec38334575a930425c25d5d15d15d1424b93e37dab09762da1312644b28aead2c3abe2da594c08192c5abab495e6e82bebb8afaf6ae8d297b31ab08332769872d56d1350b91c2604caac216ab6b22199644116d18bb081325875942d42557f0b560415251ce09993d5a10811523d4c91c15956939c5dc57d9918b0ed6656d3225fc182d096d32a644ccaf632a3543526a86aaf63325aabac385dd351875ad8d09f1521875dccd97b1875ad35604302ae8f51aa2ee684e28f5665693c4c3)
(k 9 15 0x192b4935091a6a246de84d4c36d461d9531ab8837a9a96b37c50d871930b0992a18cb6557d181059afa674c09be302302beb2a6345f59d6659d1ba579be332c38e4b9a2d4e70b518637cdd6f5350e707a986354789be3758d06e9523c5955c4b4837d872d618723c6f8af8df2ccf50df2d4354658e716932431ea19bacaada1712d26f8618598b59866fb321be2d66195e6543ac5d8648dd176618598d19866fb0eb2b221660ad97f48c22d872bc23c1024f9baaf85fc28485b320d6c388b57cdf30c2da22d5f1ba2bc9199606e94ea184f9661065f414eafb0e619d606557d50c61ac217d30ca19235a419548c66cafb0205a992b485dad6c5825d8b5f4c30d188b2b6618eb61c1d6c390664d5d67c5c47686e9816541312d46e9be3326586f9952bc5ac769950af93e6558705aabe6547a91e19214a6e9be61830c5799277ada1c230e6e8c3864986758af1de14250c598ad9860c96657137d65644cd1871761352fa5d9ce1ce59815e648b34d43257d37c057b32304bb0c397635257857b2a788de86a57d2fe61caf058b32458c397d0b9142d28529a5674de8f26fa6a6182d45d85988b37c37c6195e18660a6a0a530cc08b898a2d4598ed1e16557d5842ec3ac39caf1765a96b06e99a19a758af976116c087395e6185d8c895f302618a98c897d30d9909b06eb2261b0e16a2fa4d4e72ccdf59404995e27cc91c27581165795f2cce7039c4f98a599be09f15b37d870ef15b1166f873ac2be8d198103749f2ec17a4596a2fa325650b537d8b57c5f43745ec5da6a0ee5a85f595315c32bcc3574e9)))))
(br 152
(br 145
(k 9 15 0x67d6d1990bd5d4b51da1a35d4c32f263430c3342f4c75d42ee68cbd2da6986196d36d5f0d50f75b59505d9b617636d7563c0b51a6738db5d40db5d474abe346b7986b88654db17f3dcbc86986399319a6d91631c738db1a60e1916bf86696f65cc359c32a598db3dc1366ab22b6808b2c45fb221da574bc9b63dcd51ea0f757474b2ace836c61b2a19a3a4698699ee5a8f56355307699536c698bf0459da354588654bc97e2bce708b33417a769b62f269b3e0459c25f8db3dc32c31465b2a19539c749860748f130c73b2a6984d8b9af26daeaa385a8bb2de2f46440b39865a9d22fcc73b42de694c334c59c699ce1860b514ad496717a74834c638c361cd5061b2a19634cb50d361ce75d45d432ced0579ce69b0205dabeba8509715bc304ed32a6d82fe738d35d4284d28bfb3e6d8c68f18c3b7eca9a11a166d6704d9aa2fe6d9eeaea6a2ba5e46684d9a50c89361e4ed09b3a4c70e92ec0f726c7898e0951a1574f72ecd50459361a30876ac8b30e5d859c67d73302ae9790c5176c395e73819a13654916574e12ea3c42a4538d5aba738668bf3b43845395d2bccb0bf15e29c57c17a4cb3e2bd870bf5e4654cf979574d30bd09b29c12e2edab3b45cc5cd9f2f25fc4daba6d82546dae61b6bf96d0cd18e3d431c2f47a99ac38c38c399a26a7691619a30217eb996b22c334bb25436c9d09517b34aaf9a612a1bf5ed872bd910668e91cec383a58712a274c711f0cd23c5ecbf34c5b4c895edd8bf8d30ae98a2fe5e9b612a6a8c89d2142788d58bfb465ac6055d335750af1a6189322d79952ec5f8578bb5fc2a421b2e1a61da668d504595261ce10c3975644e947d6730d4d)
(br 120
(k 9 16 0x658b302d4bb18e4984c86448729cd3166af84d8cb1be0bf264d354c1261752d2b592a69a8e15e26a54cdf1b31aa4d42ee66caf8a392e6a84096b0b54d416a4d48151cdf5d42f4d321c1be12e6aaea17a1a4d3069aee5ac498a6849a6ac8b0e1a6b397e15f28e0ea10e409962eab596a050ad2cc8509872d434a6a2457519d09115e2d5871690c7166c3942ae81a5a93226649d1a915d5d4142ae893664c1354304d34f4574568c11752f46345794a15d0ea638bd2d4e902eda35d4ae85daee2da575530d0aeaa68284c70c73bc5f89f15e1a6538314812ed6b0baabe5acbb87918229a5dcaf29434ccc8bb982a399a6186f8b399609a94259cbf30c57461cdf15d3043044998e1aa2d42ba9a98265a7a2be1e4c381e56d2f2604c683c8b557424440879664c304b9866099a76850c255730950af2fc93037d692da5753d0509822557508715eb39666a85685796a61861cd1aea17eb48bab2a2eab38548bd53427d5d31430466cbf8b303f9262f5a32e6ba8604bbb320b5152d18ad0b530d750bbaba60a7a0df6cc61ace6589e86092a3144f4ad0ad175314e91350955d591135102b38bd34ce7)
(br 115
(k 9 15 0x4b8509be2fcb30ae96624cc50a10a124c468890d55dcbb5d4ae9792ee264b129d7715d5d4892ce1022ce9a9be698498b31932bc6f85998a4f8c315d17e5b4bc859837c8b30d67384166769770df1d65dc5d97137cba977176618578df34d350b3176c784f57731e0b33542bcd35d467cbf98f3a45f92613d575532d461aee1fc768951772a6c397f0bf9be5a96a588b3972e48c38df64c634ad37c588698df2d4790df2a571069aeec08cc8910d2a7a54cb50a96556d15332a302a68d2ae216a534bd31abc82ed871435e41026984d86aa86c79be19766c63d43093336d1b2a0812e2ca9a330c3462d463c6ab0e16acaa6a66461cc6ae22f268cbd6cc1aa5d85db2a176d1aeebab220d58d5b22644df0c35fd994d5711915343146a8cca7a5a8db0d517ac88c57256d2f218a64433e9a9422d581187292346b89790db5b42a4b6a7ad282e5a51a336c4d4b50db2fc34d9f02d5995fc665770ccaee61da14f55d0568a937c1a51bed998f68cb50c35744d439ab89990d530e9a9be5e4ae8ed876c9367c76cc31a15dda36ac6cc6ccc3032c9328424cb568d7f0ae85a8df2ba2a8bd28416a509865caeaaf8698c50b334a5a8a6b22322135644c0a9a5e4b69620b1186af94717f6cd750bb08b05aaba6549534c4d4b1196cf8df89f59c57c67ccb0eb0e64f9b6182176578d98af5d4644399860bd13e6585a98a2eac88db3ac4d4b695d2ea1c2ca8cd8ed5342bad5aa632aa39165fae606f9a6b68b68a12f2654c99b631e655910658db1a62ec61b2a635670d5574332c498f0c10a12d43d41bca396a4598f68cc383666fb3261cd50db5753d19b31e0db68c37cbb8d2b66cc98f0c6b665dca38d2b2ab88bd2846cd675d569)
(k 9 14 0x3563166f86a8df2ec21c332ae926658ba84f45989eaa64f8933b458824d3d0cc98727ccd384eb15d1a9199664b98bd6a55d312604e90bd5b419a19a45ada5a59114726a05090237840962334df0bd2d6624669d2355750e932237cb68bab322eac48708d55a41aad486ab323b55d4f4c306a8936cc5d4a49b6c39d632c976a44e8659be1262eaa391f22c3b0911ccae94251cdf22c22ca90df2757b1be664548bfb0261ceb1bc3224584b8eb5d436c9d2f4c313503b4cb24d9f3220eb30d750cb0cb694cf861aea34a7099136d731872e21913325aada1da645811995e41d6b78b8b566f8708509aa1995fcc38d5b165e4c096a36d5d54c1be2ea3542e2ba9be2e2664cd51c709865cc3dc7092616615225cc336c18a618b69c228e24c61b2a32a6d8ae8f71be17a5756d355535a4bf0e106454d34a2fce92de16b644cd17b2f25ac3a4bf5d45ad6730c1bc1bd5328e186574ca84a9c25f9b60ae8955ac49a7a2d6574ca97136c37cb586192617e32a5b56f0c537cdb06a8e136c7babaa98d286f8db5b4bc8c3061b1238268d774f4664314db1aa30d950cbae219a61aea2ea5e4bd51d6906592609eaba498df3545e4b68b6ad2694ae82855d18729c332ae96d2d46957924ce10ad0e6162574e117530e2fc6f95d2d44d45889519116a748644aeb5216a458f54f42d42d458b520e637c8b0df5ed751bc53468cae8f55d42fccd1a50cd5d4e95cc6445a8c88e12fc335752f4c30b1053b522e6508b10c32f5910d50875ac6f912322624bc96934a7081aa509622b4538c3334db57cd3))))
(br 117
(br 115
(k 9 16 0x32a2e254c5a5955b5430b4a86286c08a19a31375e59930eb2854895534374538af98616a6f86f8e4ae2caa6a1a65842d2ca834d6d5e5470df0f55e4c38951c16554d0ca95e29c4f86191e11e2e4df4d59f14926a37a0a9116d9a8e2fa4a8bfa923021ac47a6a618830ca96553465429d8b4d59105da6a599532fc0bd2441475f4c50a92f48b30c13ea38ca98122d530bb2cc5c49aaa65cc9b97129a1712fa6fa8616a1926a47d4d5950df1924dcc789329a35222d3568c0fa675351be60424d530e6a6aa6b0e1656645e8655991692f5475e4b119b061abe126c7b4601f4c96546fa6ad98c78648d9afaca8b6abea186199919950c68cbd2e2b48d1afe2fe0be24dab1bea990e2863b469857da330c604699530b530d87050cb096a62b2a3465cc57cd3574955d45b4c08b4b2a5f4c986e8ae9353244d4c127c30218ab697106293ab49be3b450c27cf526ac38b4b2ade8ca8598a75f42d2be869aba1ea51d6d22437caf8bf1cc2cc325431433049f199182182a18479a629ac3993595bb0af92626ad9860b2618a6997367c324574c11531421356cc6ad53286c385e9712f2b4b7a14327da91690a198a508ae85d9be648a98c33042fcbd5945cca1afaba8a194d0a19926f8a70a113508f3d4b1135374a186e92a618ed0bf2f59136c66c604cf86048f5dd870951c11164786f995674754ca82f8af17e22c6fb0ec58ba8c4ad257c2a5770df5945d4b2b2a508324af18757c356768bb2fc3d45a85d5872f69a95f2ca6f966d98af9af02fc6fb66c08af8a70c927c5faee09f24d952841be366cf857c8b10c16a50926618a723c08f57c36c9f24c1426194ec5b460a162c1c2508af88b2d4598539821425c91e18661c2555d0852d4af34c574574c5aca35e1bec597f19561d750a1322bb8459915b42fecbb02a9865d9115361c61dbf0c395ebb8b48d29995b4c898d352346ba85d8ed5dd5f50d3d)
(br 109
(k 9 14 0x5cc3b4bc8b79b32ccd1abe2ea1225e89d2d22d2b98af8baa8e5098615d6acb785d5475a55317914d26aae8778a693527c27d4730c264bf0a9b0e182b28ba8baaa66f9814d4b289aaea1826046f09f5ccc304f982302baabaaf8a693509d51cbc8575732caaf9930c332aa1afa18a59459427cf561c5c46faea2a651c335755e453430d476545955d5a4c917f2be2be5382c59125c5f85f85387697e17e4795f18737db32cc2cabf8b28ed14ec7849ae615d62d5f68c5e42cc25ca13b426c31ca115f2cc4baba1da32ad58c89325f8cb9bea9a6e1660a99361bcbd08f2cc64456cc5aca5b4bf0c96540de428b298725cb126413a2cce10cd10a57cb117e0aea6eb298a538778499422e62ca7794e12e3845e87092a27451cc52fc29a292be9424782f59116229c13a9a9c20932c4634a117ab2abe619a61622a65f89f17317365418ac39262ca0de6285f962698b2a8653827d7316d316af8cc86f5bc5bc6644a93eca8c08972fc27c1764f89757c5fb0e618b98d317e09362cb9abe152a9824cc9b36316af9730c154c9f574dd)
(br 97
(br 163
(k 8 15 0x1d2c592e286d78578779953a4d30d30e9b56cf97e1af19f75c5dccf9973165ecd374ccaaea31667c604a69813b4bf8cbb2a54d751755f417ebb9535743356d0af13ec59e2074aba5d57d34d9b16f17e1622fc2f2b682fcd3574b50cd3d419ad98bf6541a6ae92acf8bba7a17d6545c4cd1535e5755a4316be9692da5c4c08c5af216a5ecd30d29715fcbd98b302d986643c5976cccd85a4cf97f2f2d999b2ba5a97b5d55f17929a19230262d790d319232cbf17916d32dcd064b32332658cd0bf16a19664baa5ed955d573)
(k 9 15 0x1d2778d32de27c4d4274c92fc64457437d8109f2fd87374604b689eb2a0a119acd8bf0571266585cc9327cc3aea1955344d5811bf5b45d49a97ec89e21de2fc49877866b2e6fc5f8932dec8ad22ea4f45342ca50a7a182668cc9715d42bc284cd1352ba74ae61d732267d732ea33450d875f413a5d4a915e5f9920875d42c53d17f0cb4f4142d1962cd84993d61c5f467ca5142778ad95ec3aba61cd595b2decd8c53a429c27c629d2b9810e244a132cbf17317e14e4f84f88f2b629c29cbf61ccd3c46444f82fcaea7ab483a4caa6a534a1afa0579d23359517e5757306b1a93345d8d61762b93e1bc1bca70cd47c27cbf09f24d873745bc3bc0e677afa21c5745757d1e25785a8be942479d21811cc788655355bd9103bda332a7896f09557575029caf126254478ea15e50a7a0de1322553506f10e5e97e0c125447850902669a6bb8698c90b4b325d4b285d5a3165284b88bd644b1175254b527cf517a5846457102f56d6ad75050b326345eaca165234a71650815f4648bd5a4cd0bd165302b897d3a42fc62831447b0e67c204d33346042f4a518a594e90346f492ad28d1aca1a67ab221a347c68cf11a63242fc649da57467c1967897a57476af2baa9a30269408f294f119234c3d4951990ed14a11e45b5631ac396a6680d61844e94ad597f17f052ae225476b565a85aaa65fa923462e2172b0b3e6042ca5359161c67c2e51f11f30ec597e17657425d8b1871e262c5ec34d7330eaeb5218762d7d3a42bad48c3b02baa6a16a1a45a4f51995943245aaba2d22d4b29261ea5d4c38baadecf8548f1078b52d58df9a95745d868da95bc32c528f53341dad295d0659261925daea2bab2876ade50aee1da6cc61d431d562d6d4f55f))
(k 8 17 0x1d2a49350c399219261cb550c30e70861cb52e6649660ba86098759426ad49812d4e91870c5b52285a34f4c909e99261cb109e96a1d2bc832d3d1a6ae9c24984743244f4cb68c931755cc13d72cb50b55d5433b4116ba8bf09baea5a8748f70cb21c57c57c24c6f21cb317e2ca21cc8869b02322ca82fe639262ccf717e4c82ea3784091e5984789eabe4996a12e195644ba9026f83dc24c3599a3dcb327a5a8bf61c594ba8baa92b882ccb530426a5f9322e26f93e6483255d06991e11e498ae8cd1ee1929e89527cb50c937c1872d49f2fce10af86bd5f31d3d13d0f10b56443c5753341829e8d5aea6485d4a68c91acbf27ced54c2fc16aba869569574d30f71a65d45f89f0a98af0af5cc6989f2d59506f10e64c34caf17e27c66d5357450c5d56916954caf9be6482d4dd17e2f2654254caafa698bcabe13eb99c209f2ea538ba89f54c3241925f93e32d733b547))))
(br 122
(br 109
(k 9 15 0x6384f84f98e6e8ba81cc9f31c2ccf73242de2de5983f97a0e6479a627413e648dd2a46accc8d332215f12d8725c3245aca127a2bec39764c8379962bea192325c1cc8314309612e398fe0b78de4b854a462ec6482197a4b8fe4386492323c23c6ac3245d55f1fc57c8f0c95bc972cc356738a3a4650c9b0b98e663a2e2be2cc19325d2326c18a4d95f0a689b26ac59de3464d48f34c5e43149b67c0fe2ca628bb34c6545da462d6204b321ca70c713615a314d32ea0cd09b314d35f40c515a698a9142e08a1b325c5690598cd18a69abe0c393629c26ca135426ccb0baa8613651d5331413262cb313729a5f44d969314569a6739be0732b4418408668218815d44193e5089b07323c0673349f04d4a110625587604b79ba29a4d4a484f55f0d5a4647b320f24f94911e51ce714748cb7850da32f2af8b889527d750ad886086af8858cd8864f827c436ac47b0e4b859d350ce05894d67d235a41dc23c4b8dd19c29a4793d5d55f09909939cef0cf942135154c90a13749f2ec57c2de3784b93e638af8dd13e5d82fa4bad22b650d6d48c9d04d8f22a418a4b89b07323cb106588f2c42c4733224e811ea3935292644792b45d9be1362b418ab794e12365453448d471956945c59b14d32ac8b3e2e212a389755a439cdfb0e1a316962d6f18b0772d2cfb4a15a284cd03bb0ec0abe4782ca4d94d1716349a9420812844d8a496928e4d48f2b42b49937c14d19f4d4a120c5bc1cd47176478378c891e4a8399912742b6a696526c102b28cd29cef34cc3)
(br 158
(k 9 13 0x31cca8af8a515f324bb0648c70c72ed0b61d4319609f11632cc71ce37d531690c72d257cd50c8b2a15e648d9842cc90d51acaf116c382bcc92ec27ccb39c31e4d4e716a6f96601ac9529d6b04a8de1720b92ccdf23422cb50b5204e716b16a1ce408df3841872cc5082cd8742c2058b29c2bd6b3240792bc0f257a166484a8c92e42922044a9ce5a89a94912a6a9321c2192a98d5070ad68586f8c917212a654b539c8734c2ec578df1c909aad6c08e08df594a12860b597625c6693e2bc54cb598137d6716515232a2ea5484792ec8834cd08de2ca2eec8a6a51d810c92ec1875953528e6f9ce33613a645812ea0a134d77199181644102c8ada1672a575654204baad60cd9cebd8604549c16456b06991e2f657aee2d6204b5059d53684cd8bdad65dc354649764fb0e78861c534a9324346624bb952a38ba82bcc394227454b82b58d0ace18151cb58779a659c950bb987325995a41bab78b69ce375a90dd284970b31623325089d3c42846396a0a125ca918712a5ac3324092e668b696904b8861ad870c3b66cc8b693a5d4df06e8f16a45086e94a332649760b525462ca70479025089a85d99f674a198b61cd357cc3)
(br 123
(k 6 10 0x384b50bcafa5ea8e6990e1664f89a8538bd2ea594b697a5a84d93213210e539926984f84797a5d84fa9a5d4b69695ac5ac8b05ea9abc8d304aa9a4d4a735523)
(br 102
(k 8 13 0x17557c8b90b0caaea918be8ba8d330cc9027cc71ba8b87892308b37426c5e9a66182f4d32d434c1625aabe6fada1952be5a5710bc9a65e859c366b3afa618618b39a664b3206998691861992baaca0d532c5e8be8bab2a6185dd7534c0c92bc5a8811522f4c306197a69adaa385d8648b597a69a6e095354191254d534c48c4096215e3745a4d31e49509509509534d691e2468b10a13241a6e097520415e64952618658d31470970d351ca10d348c34c8130c30c8b2f54d0d32f21173243249f09b0b534c67cdd0d4b3e1ba11e69b0ebb986be98d015261afaa18b30c95e43246e93e16a5e8c38d33556d0b59e234c31c699920bd29a789861865dd7d5d549)
(k 9 15 0x28648c6186e8832e639c2d4b8afa15e7895f51c2045c547374152a399261825c51caf30c314cb17691ada0234c32bcc90254af18122c4b9866e8c39be9a85dd9930e15e1ce5d8739230f11ba61b3e392caae218739d81644645370bc99639c57cb489a9c232c5a5bd30c1c261b0e025581374af0af0c35e45e4be9767386297932d2305e95e2ec324b30b331c2cccb1be0dd1762be6f8f109930ec0a6a0b339ca930c2a46ad8d3026f41426adcd0af655c90e10cb39c54cdf1fdc16454d0cb1924dc2de3c4325950c368c811163541422deb58af30cbc8b59810a15e4b496a5e9a605a9176bc34d8f50cbc8628619792a65ea9a2faa489b88b0a9534a4b467380815f4d339c51c50c8129a2faa49866f84dc409ce14d30ca904096622c618cb1761e2284d516a5e82ecbea862be204a387397d2a4c326e6f850ce714337d712c439c534a49661165d89b98e05da9a6a98619529c246a194932a1766045ca9a6185e8e72d4d3255751951815f45f4c33361be1ce0c32c4df0c33757d0e748c1ce3757d31ec386552333661cd35b437cb88655af1c2116176739ba1ba638cf99b34c45cdf5f56905781764aa466a861c5d92a6e8f130c3242a4af1ab374cb17919f32c254b305e95e0af1bc4a9526185785498612a5db0e7382cc5d461cba902619e2152152a99ce6f821c2d65d92a4c88f84a95e6182848737cd353405db3e8b96b0e2b6661b3e6f58764437c322c68c69e26198b68432c618dd1be34d890f11ba32412a6e8c90af39c48dbd644254d3654b28b58ca8654dd6ac32a738dd6f4c30b92d6698738d4986c38654788ca9a6619bebe8cf867caf3c421cd30c3061b56246c39ba0af30e61861a46cf87388734dc90c90b137c2c4549ba2fa69b7ab8808b1dc4a8ca97d322439866e8162579ba65854d871e26f8658579860c35f4c39be7384396b34d814d567)))))
(br 142
(br 155
(k 7 13 0xbf9ee1c2594bc9322baaf8a716a14e54ce10f75acd324c3166f859b2668cb9859abe1c237d5327c59458867cd33850b06a96631e6985797518237c1264598a2ba15e6f9a60c5574b29752cce915d0ed2baba92a36633e31659976166b997e738e187692e13a1e4ba9be0e62d65d92610e26c63c63cbf62c62c5ac628b126cdf34c27c5d4c58ef2fe2fd5d0973b41a66687bb6626cdf54c0ef27d8b5ccdb)
(k 9 17 0xdb1762d22bc56c8b15f61c57c9530c57c4a9661aa1de618e11b6b98638db0ae9b6598c38cf8c39d2af8b493a2bc2a4aeaea618604e90619d2ba8e10731766d85d8db3dd7332467cc586fa162f26187bada186384384950c53a43a5751eeb98e68b298a0cd2f5792da254b99b619a33e618df09517aba8cf8953845d4b29d2af9a608b25461d5d1520b398a648ba9261264a8c39b66186ac4ab865984a8c39d22d26d9a618a3a42ba2a45eb42ba8ba99259c6dae6738bc8d291a18d34c34cb50c696a17e768d3199302694609926199a192192d28d33a41b66a8b539c19a1927494a1a6332050a2e709a6668f71ce5aafa0e6b4a1c1694bf06997d6d41ab2fc69b6a66af2186694e90be99234cdb67c27cf75cd49074abe1de384af84a9861be6d8b4b0e13a3dc5e5750d9aea3dd730b397530c31c6d9261b64db0e648668574f75a4ba8b492a2eac38baae669a9aa985d44a8ba9d2618619b61621167b8ca95d254664ae98a316585750b5704d3030c8b2fc0b508b1b32bce130cbf384668951620bc9427090e2ba254930bf12a619a62c2186d19cecf8ae84989534cca8b69792d4f70c332a18637cbf0c139c314d28ce8c55e45e59534cdb0cd17a54c69866b32baad217519639c2fc3b46aaea1da17a5f99a458e90e70bc996ba9be6183326f9621aa384bf0df2ea66812a2c4e12eacf97a3a4d357c30c196186648bc8bd34cef069986748664bf3b432c699ceba830cbf3166dae6a381753a47330c5d8db1812fa2fab096d0609d2b28cc87497aba8b68694b096530c5d99a2e22c415a6f99a355752d55f070ada332be830c30d6531aaf838517060aca61afa668b29732fa1866faea2e62ea3157d15f594e90e11c11796656530e6d9a60b957c57d9b31e6542bc2ccdf0629be618bb59c5d413e62afa182b29b62ea2eabe8ca9b64a8b09750952eabe8b88ddb323325e57d594e939d43))
(br 112
(br 182
(k 8 15 0xb98f70639b632cdd0c71ee36d231232a65ccbf0af0cb22ce702b5471623259908f574a69a61be13a19a2fd730a73dcc90b38af89b50cc714e23e59ccb0c72fc579ba126192598db11f32c50caf17e32a216d2a9a9194a30e31eb48af8e72a45a55d0810c70a919a618af8e737c7bb6618e7686686190b5f46659b0b11671ee67d7d71464c66aee19a37d8f61c5cc2cca91a61525bcc313d19a40b2aa1858811ead8bd22c22d3d08b17a6682f4bf2bcc301d4be97e5e8810b122c1365e8813349e9a605e9a64d8699267ba8e1a618623e5fb3e30e9e8bb9533dd492d439c61c811991ba17a7386655f34d4319153565034c6fb3e5cc6186697aa18b4a9a0c3665231cec894717e3326e8a38a3b82b48a397ace869473b0e2d46ea922d62d23745fb3aae80b91624d8dab48ae97a374690bd16917916245a8e0bcad2a399a59c61d3d56cd5)
(br 192
(k 9 15 0x52452830d495a4698c3374568951c161c2865e87b987525b52d4695610cf9734dca396965432412acead25f42cc6647b9b634ccfa6e26e2922a66999a32a5f4e91232a67b86184a8f717a69a8e59cb55741ce4a8578d330cb98214dd70464579061cbf1a639c2bc698c8b0e6192a3763524a8ca895644dd16b191654322e79863b5e56954d030c8b1ee54835eb59876555d0618d999139c36d37654951871da1ce30c37473b0e18612651ce734c9569418e6d82bdb532a9b94a9e829a619ba14d34c1ce1166eb2a61b2237a5a812a6195e66430c5348b61c22e54d7309530cd31950d2254c395e37cc31771260b523cc30b932a508b096269b3e5f86489b93a0c361c3244793a50c1364e942638a985685393a2ba5098632a589a66d8588be9861be30d531ce31e54c6f95d18669ace1162bc24cd3063d7734c16737cc309534d870b397730c5a8b3b2a574af39c39c34cdb4dd3d0ad2ba19551c5f57734c1be698a99922ba162539ba6d8584bf9532eeaea467ba6a2fa2f250cd31692bc9b8a18d9a6ecc8578da9a619919950c9ab6a32a664dd0af11656b66c8810e69aa60df6ccdb3dc4dcc8ab60bd1a66d59129a0d32fc7b8c89b69ab0e1b32865757d061b22c3ace0ad34c1be34d374d42bc64d69336ae86f8d30c71a69a869aba1352ba62cd336c1baae845b6615e3753530d874f565)
(br 197
(k 9 13 0xa183a4c914337ce70c918f54c738116498a739caf05946a9429b8e737c27a4d4b51da22c6f97e598335872e62fc28e11e9e96a26a332575472fd5f0aea6a51c24ca939c2fc5842554d5cc2a42a49e92632aa39ce3561671d29aae6ae8574dd15d39d871650cd1aa2ba4aa9a1ce2fd3d5a4af0bf0ae96a2fcccabe17d51ce737cc304f8599be9b8ae8a705690a6f9922fcdb061a7a51cb08d50cd08b5dcb496b30c645876946fa9a1370954f5692d40b597369495534b08a6ad2665950a99b610b684ca93725412aa69aa15e24c6846d5690b9142d292a30ecaa7a2d261c39c61d0b2a69b96a1a55f429cd5040afa5aa8eae8b49791170db5e46197a6541be2f46758f2deb4ad61954dc4dc9e91f6944f42b4cd5a48106dad22d2ce97d5742baa69a50df4f4c9b0e0a71b65acc386d9be9bb32b28b2b4629ab597316561c5cd956942e6655a55842e6b0b261175856f19b0a1326cc95f17309e9422d453abe3746aca395ed485c8dd022cbf16629a618f2664a16855d0610e4b423ca172e4b527055d0bf39257d6b30e6557d4d4d3)
(k 8 14 0x26c6185983995d30ce905498715d5a4c30ae9ce5a8ae96615d2de619929e86e92332c5cc30cdd0cb48ccd1731d215e2d53d0669661872ccc90b50b5664c389d30d5f02bce90cd534c303c9692a65085495d18764c934f45bd433742c29aa46638cc9871351a5254732ba5bc1d2ae97a0a14d4a930c26a9199618626a186a68e6186ae839926b989e84a89330cb32bcbf0bea6a5342ba618bea8e16aa48a49614d4bf17d0c3534214b785faca5f42154d4d59114917d28eae8b9ad6574655995f4c69910b50b52ba4384d9922ba59ac29a815a5a8c34d4aeaca12a2ca1724a9795754d3a465408f30d5b574bc8b4a860575f46a98d524b2861895534cd15d0649a1574c68625a32bad28644c6a6a5756f57c2ba5a8575a533a4a8c795d1c1675655a53d34c2a616a50d232cc15d1614d49b48cbf09515a043ac25e5230fe15d48c6f0c784d47f47d9308f574932d4574a734cf7))))
(br 102
(br 187
(k 9 18 0x1870e92fc3223a4735cc10e1cc950b5322b985297327cdd30c12a51cdd48c59833ed184f9de1925348f15e619e20ee6eb0e13d14d3c4284b514d3242d54930d5f17e0af064b3ea4986b992309f0508c95d4324c117d2d26645a4caaea918af15f1ba11a23d230af2058704fadab9986a19761862925345dae648ccb085aa6050abe6480fa4f8af0bb23d8709f076a7a294a691eaf9e229230ea69ba29ab99862be15e7885788f30c2bcbf2cc91848c9b1752ec57c3756f2f612a192478a12ec57986246324618dd27c654c38bc9873c50b50cc705d99213651c59a467b8136b58af14d3c4588c794d2042bc112a494e2d44f5950578a72243bcb7936ba9928b8408539921025a88b96928e57cd521c3542bcc942c29229277a2e534a38534f121cbd03b91a1de51c3548d29c28e7783bc773245e93615e40851cef1792f43bc789924782bcdd21628e778bf14723c9517d0bd12aa384689b3242ec3144d99123c810b49912542046489523c23c4a91a57a9a0a12544082d4950812bce917a050902ba8c53c48730cd3)
(k 9 17 0xf148c9f3b45e4bd179354cb2e617e0bf21d231de2bc23cc90b13c420c18add9166eaea21cbc8c917a5f4b98f10c9374971710a93322d5690cb57cdf30c2ea30d691ba10e26c5399f0c530c7ba46316b99b62a619d17a8b87890e2e6c59aa15e2ea568bd0df2d4c31170a715e37c8717516a6196212e23c2c4619362465384d97a6d9a606da460c51b6919863246e9520df42c2cc6999235434cbe9731ba48cdb0a9116152578b29a6618d296930c589ba3246d8f10df2bcde8b28c3042b92ca9a640b8209b34c45c2ccd336c5f8778d33245e4598429a67885f9160813c426c589a61a66d98617548c648f13b4bd53427c598598529be618bb0579863b45d4df19917a21427d7330e6d8768db063a1610a6d9be1995d4bb19f3055f32435432437cd521c51c648628ad1163bd7d30c2c40d2c594e21c162be936322594c336c12e8b8db2f4d30c71531864d8619660a73dcd50871363b42f4c336c11e6d9a69185ecc304d97aba820cc329414e618bb15e30e598a993619130d7135431ced06198e5a9e216218636c31c4d8bb17115e61b561863086faa6528408b10c342cb508bafa57c30d91594724b8822437cc921599152ca9baa18c794d19935461c61cc31a6057b0e61b1630e655433741da5a8608b29a60b2b326f96a19236c619baa18598c31a61a66db16af8ca8ae96b35430ced08713e1aa3b4c32d4f14f41da1665f87686f97e6186f99236d5f1a6057986529e206f8f130d7d17a13e28630e8f8b51922fcc32e60dd30c599e252b4a19634c54ca396b30c50c6cc4396619614acc85ab0e6185f9821962d4d357c50ccfae66a8b998f2a604b98631c30cd33c59b5d549))
(k 9 15 0x698bbb5217a7386488137c2f4ed03546eb7e2ec7395e1ce61ccd8d6d58dc98d0a51166eb7e1ba859be246b7ace06fafa698699753c4332d49672ea7381dc6295f37c2e2629ce5a822c52b221160d240ace6e9620a72de3a8c8b7e316b29671762de246246629761a6b2afa6d87885cccb246e09d516564427c56d910f12f42bc22cc52a4bf0629e22a4768704c539c17e3862fcdf315690c514a6e8768d316539cbd59c3022b64b8699be09934c73976e082c4b485f9324b8911765e832c5e8e098abe8738c3ad2b39526d8738768bd1793c464baa6a41e22a6739522f5675d54d09f2466286e96a3b48b08b1da37ca906ab7eb487397a16a788ea9992e26ac69afa1ba37c2bc2a4e718122c34cf10ccafa22caf96937cc515f08b199204dd2945a45c57d654b10bf0d53c457417e9191676815d152629162f4bf39c1aa7884d8bf0b5246459da1ab32a5f9ceea85a4bf352356ea8d49e26faea246356af89191e27c5a4df02f23c97548c2fd7325c314dd6a40628bd2fd231d46a57534c39c332399ab1ab314971822e269afa6da8e0971aa39c1cc4f8df0609aa5d497176648399a66d8698bc8d511e47cd2b3e2e6ba97e17e1e237c738dd67cb55245a439cb496a0e72cac38355a93c437e6aad2e085a4df15f37461c39c39d911d46655f0931da45baac58768f137e3aaaf86e91617738aea852b7e116cd99561c332af8f16a5430b29ba5ac37cbd99516a738788af1ba34cb7b362ea3556959d3d))))))))
(br 157
(br 123
(k 9 14 0x579425b9aa2d436cbd19617654cb98df19a3843346084f860b46509872d617aa99b69b812a13eb29b62dccd11f137614b58c5a6e578bbb3e7788f99a12e28e5ba8e1c58b1e5775ec9b95e2eecf84fb0e4d8c18558a7334db067d8708d47c2d57726c1b126c992bc4c427c8f09f47cb39725d9aa17267ce148c1321b6668bb0db2dc9f06595e2ecd523e37cdd16b0b50bb4dd9311f17b4dca305a8499aab486a88e946c39531930684df5eca32a69b87a16736c7086a95e3bd230df32619324c1bebd9469b86e8b91c236d236a415a614474ca87a09f654655776a48504f84f976748759c25a86551f1de15e3bda93061963525d8db59d6509f1de07d2ec578559de36da93557309f15e0eb2d4b288e9aab48b597b4dc1be9baa648c1cc2bcd50db09f3547d0c3b0a2d4eb5cc2bc2a69b8a9b0e6f85196a708e22ee3265ccaf0a13841427083bc57ae660cb896d05785093e2a4eb0af3757707495e15eb9aceca90a0ab25c1425595e16727cbb3543a4b5504c9)
(br 117
(k 9 14 0x23e28ebd839c64ad21d215ec1ae6bb93713d19d3355f0c90ef4dc73b2609b926648b99b61b673849abe0b523e4d5730e926a2d4ceabe61b3e09a992778668e947c9b86693d57c27abd8cdaee26eb98bd9731374f43a49b8e75dd930cdab651ccb87394164cbd89a8ad96a315c360caf7840cd51cdf1d267c2d53d57c27aa3af66185ecc326e51857ccd2f6598af96e09364c4dca32ee0a332420c51a8ec182542846ea7a2fa74a8e27a66c73aee6195e1863c4b4830cdd57c36c9e9ce1ce5a8be9692be1af604afa6a594c90a31662ee57851b3e9b982d58cd89aabe5dc31a6255f15f65c36e9eaeed18c0b2e624cd18a3259d2daaf8df36ea985791f5cc5045cdb70b4a8ee1b0618618339d770d196a3155f2e61826d81f5351732bc66cb9b0664b3e3464d43bd770cd3068fb26cc83748fb0a33e47cb6b0635ea98d795b0e957c3a51f16d23ec1b4609f28c27ce90649a127ccd1af36d7304a9ba37c9e8254628b50dd4d4c316e7489e8951ba708a995f36d890738c33745046e8375653143146094213e4d4af965324db037cdd28226a59447c813258317b0c95dc4fb3e518548c19923053d1bb1be3845e8af9b60e14d41762cc4f90aca8ca97b314215812ca649d208f30c36c9f15f2dccd67436cc183249f35e5786d9be30639d1f64d87)
(br 111
(k 9 16 0xab0b48e793e6494619d316bd986a3851a6e17b055af618967dc35a4c30d0ad266cbe9462fa70cd78d0ad2c1ace0e72ec6d812e152cd8b893e16766c674812bcc914136d830c91b69b94619b28c9bb2626e1b6afaa60d51b63b5672be5985b45ec70d835a43c4204dd5f42fa749831b673a8e09f6a4ad80975ed9d3145aad20bdb626759b0b55a4f102d5c35f45f4af0b55a4e70628d560cb29950c55f54159c1da386ceaf65b42d2ceb1a2f65b4314b2b16b88b3afaaf862d5f18b2f6374c496528213557ce71475a53d19a30a1aa0de629e21613157d19550418a378334caafa4085ed9d32a9a9bab391661b5615362cb38c69a32da51cd399b0be95f3b46159d59ca985f4e7acead9862a6598b497d28269d830b4878946a394135e14654d3764c2ce3024d55f0e1ace57d691675f4504afad661819a8fad25f4cdb06cfb321da32669c26c578de1673345793e64860cc99673245c9c226e326a09b629267450567165176ad859cc51955ac3a5850e886eb52cea6a788c917d37459d3509ea6ab586e8c90792849a9aa192c293e26a135714a130a7089a86d44fa7a302b38e95acb570c56cb68ad85089b4f4c2b86306518cd15f36c5b4b5983375a709a9760bd9a7204bb06e98a459d233e51874ab623e56ccd1a713ec1839d5b36da330c1c4a099318336cb313d0e942c324cd07f1926d8ca98156c56d8354d87)
(k 9 15 0x3c408112abb96651c61ca71871a50f12cd230f15cc19a78ad26a80d6b385a9234f4e119a64816a314c93c4e930c2d60a748cc197769467d4730c4f4b39aa2dc0790fa35986649ba2e61af06ab5e35ec396691a7a10b5cc19261a7acf8c38ab21635ee1b0619d1ac3526098732e598314c360c55ace738558c319d09b8c914e919aa177324c31969e81f461973324e904da8e26e4599a77827a1da668e957cc31ce4dc91859c33a64a7a7385dd3d2ce6e87799a0e75cc5ccc33a4af0d506685093e254c337448c244578b915f30ce93060951665785c93e30d3d39c3a4668953bcc11a30b32460598fa668609226d93e0c969cb3a3e19d2ce918b357c2cc2557318327a9195e27a3a4b38c187d1026d8e932415f36cc948c3257b0cd59412a4d4dd2f65950b67435459c668c595f35e9e9ba0c934a4f8648dd5945a9d21423743255f36d6b0cd3163467481c4648810a1304dd1e21167493e1e23246d95f23c39c3a44f9ba8fb4e61b0e15e2ee1372bc32447c83166c39d273818a60a6e778db64cbb))))
(br 152
(br 169
(k 8 12 0x7897f19d3020cd0b53a4bd30c3a57361c48c2f25e851ae6c3aee15f2f25e870ae65f8b98bd3349eb0e19a8f9a61829199b32ca098757cb4874a3e182658cb57cb494166460d8731c1b65e82d26d97ace91f34c66431c5fb060a160c1426d8e931cc31a6b9ade30230ec586ac6db1626a62d8739c196d58d59ce47cc337c2e664c60afe2e6b786d8738db26a3ca4d58116a182334a699d60d5f6ac2cc9a8d3942196b789e96a698c187492613e1c230cbf5cc60c748cd2f46accb98339d873ac17732cd50d50d534c5bceb5cc65461d852de708b994136cf7)
(br 160
(k 8 14 0x6d862cd339d673061832ea5787497552442d671ab39d8703559d2ac738ceb0e15ec98f75dc3dcbb81c22d67498e3dc758bf6bc3146a9956fd8703dd230c55346d863a16b3b3e5fd73039c438db5fcc5b560d1b16cf86aaee69836c36d750c560dab01969e9da60dab2ea5a9d61d218e684bab561aaa481c2698eb68c3ad8339d8757c216ba8628629da3845d4bd1aa658316ba97a196768d548c18a5d4bd0c51a12f4a136c30c5b842cf75b4c748ce1186ca85a9d21d2628698e95d431ced0950b73dc619aa17a1226a81d6ba8de629b6b985fd9934216e3326aaea03dd8336cd50a91b670b4a2d60e16657d1833b4b55256f)
(k 9 14 0xc3b0230e6989189185f4cd9a6cf98339c1da618be8db186698c1b0e0629a6be98730673b56b383850b1b639c31c5acd3046ad67482bcc716b34cf10bb39d8704fb3e30c57af63ac1aa918db3dd730df1d617d3022fa5c9ce21617a738d50a114e7086a9b6b98d88d0956724c0af669868cdf1d618a37cf10c71733ac30cdf2fc1b630c32ce73ac30cdf5d4186604b90eb1aa384254e70bf1815d44a9860fe254db2846043f86a8e71b64a96669b561ab1763acbd0c50cd17e5e9a61a613e75a3e0bf3ac384c30c09d21c2b39a660ce761d5f061861c6f96a0af334d52eab59e20bab0eb5ae608596b2ee698e70c36949510b19f34c3a46f8d35ac34d771ce5a8bb96b0e942c664db1cebaafa1a61b66085f49567cc38738665833841662ecc31d6748619be0c0afa749a633e0c35ad87076986d599a5a833467d7d2d45f45b8c13a46d83ace11b62fa19a469a64ab4a046ad6668469ab2fc356698614d3284db3555f5241aa1e15ace12bc61c0c1977355235bcaf09a97b30c7687686185ed871771a95bcc3a466a95ecead6788c080d538461c669e237c2ee6a97e34d9d2bd6b5a4af8b3876ade0bf6acc71d6c18b30751353acc30c32d442c5ece134d5f1930d516633250860b4ab798115f3060bb3b470aee2decf97f6ad2306aad61a66155f2ee2d56932c66c6144d461cb30c59874d4c370c5fcba84d4d32eacf8384d361c196cf9872ec30cdf68d5f18760c61d7739d3d)))
(br 142
(br 160
(k 8 12 0xb314616a5f8db03b4c337cbbace34c2d4b38d53dc13e34c6598a1d636231ce90f736d750c59c218b3adb52d41a65f97508936c7b9aa5e85e83dcb69c25a9d2384578cb1921d21ee6d8d32f5b51873ac698d89d25d4c90b31d259c34d8b14270b2a1d61922ac24cbe97e698ed16f1a63acdb3143dc24cd32fc6d8509eecf8c385f9eeb38508d35d459c2d62dd671427b95e6aae632660cb98d398618760c306a3b2a67c5798b59c57cb36ac59d9337c2e65d46dccf8af60c5cd872fc6d9d61473167487799f56cb98a3aea18a5d55f34ce703ddaf1421773dcb30a3142306598d32fcb50bf19903c942c38bb1a66d85fcb998312ad783c942142bb9ee1ab5bcb335549)
(br 163
(k 8 13 0x7b8db1531267583dc6fb260eb2d4a31b6a485e87b8499533acc91a31d67087b9b61926fb02068cc32ea15e664bab06be9be18a25427c628db12ac19933ace71af12a0ab5e4d517b2f25a87085a8c5325812d67b857b265ecb78c097767ca1093302126578b71b6d58cf97b0bf38422cc09ee17e284b52f41615d4324c51bec08508cfb4a142c2a921be3251f5f431412ebd8c112abe8beaea36ce734c664578df1a60f73241d66597e1c232c6a8eb2bc6f8c28c534c1b618a5f9d61866f8d339dab0609923067382ac2acaf324df17b34d1f0df17b16d2fe5e4eb71437d8516d32a1b6c285e5c56b4d30950e11be5a9eec0ad22ea0e9524d38cb17a2d2c09a617e5d432cdf0769be1beba986d583bccd1d21ce32cdf306bd86985eb56b78749830cf8e934c852ea18634d1f3ad5f)
(k 9 16 0x5f85aaea36c5d4f70e10a11a67486b4b7192192ba9d617f3acdb0e11b617e6485a8a15fcf71bec085b8bf30e39e1aa7797f3dc62c57ceb5d5731ab2ea175182648648872ac6d9ee1c56058759468c5d84a9a60ef34cdb0e159c1923ac6dab6c182bcba9d60c52ec75b0e36c5d4214628cd1b62a9761d6519a9784b0842b422a4af0c5605873242dc3859f0e10c93bccd0ca92a3145ad9f192748285870bf67cdb1a323eba9a632e5dcb585d46509935465459d85214c93dd7317f1772fc324285950a161430a5e8cd192bab021771875acd32bc2a67582dcd32eabd815664aa67b8bcb0eb28324cfaee5ece70ef17534c3257b0e11773bc738699b6cf8698af30e2f2ba9d615327c54cab2d67bae69b8699751a55ec2f23023a58b34d870bb16518b384314c097567cd30699756acc39d6498c0ad63022ca6686c57b5d4725ab08faf25945d4698cd605873255f0f73562d6cf87bace0d598aecb0e11f2fe60461d731815e4c50c559dc50c53165cda51ab0ab34cc385e8b93dd650f707b92aca9aab4a9a0d59935dccf84a84a982352b28cd96ab79a60c35bc5bcaf1771ce758b58ab19933ebb9ee0c2b3ebb8beade69ae62ee60c1de558db34c2fc694e939c2fa69ade33e2ec75c6d4d2b8267cd35ad87036d6f68cbd8b5b260a33a45f8b35dc5ec2ac5f4e917ebb8db06f9ee36c332b29d2b59a61a63ac2acb599a33e6d8b59ee3a5734dc39c60c186c3834e7696a325ab0b52d669b6a1a716e5a96b192d28698b31422542d464b566a99a1be30630c3ac638d52cdab0c311ac3812a5b88d2fad59a60769d6c18930eb30cc3afe5f8cc97718521436a668ad10a6985f4d3254e957d49)))
(br 117
(br 187
(br 115
(k 7 10 0x3062eaa698a2bc2bcc30c1a8e608a493732654cd3060dab18367c5fd931b754d7521c5d4c30ce3045798760c1cd731372cc142304c3b0606728ed7b56a997e0c95d423c254a13046ad7537ee09a52859f36ec18618ce95f60d8701fd5f6ac57d8754c2bed5857d8760c5796614216a192508b357c284af34d3d)
(k 9 16 0xa13a5ab0749a616524c65aead1849ae618218e498bab0ec184dd930cb5bc32cb79af0872eaaf8bf17527dab057c936058705f97f3dd7354c6045953d16552461c2dec395f3a430e9b96f09357d7509f16a668aa2d216561d411415ccf700c6b7946c38a0a6e1463dd732bc09918c5b5415bc499a65b85f85a46f2a67b84dd5330416f1bca32bc5bc12618caf4dd930cb17a2d416a578f733e498508cb15e5b9a6a389e8e93562bcbd8c18e90b5196baade378a694927a302524cd61cf10ba8af32c5242bccb0af1875bd65325411870952bc19c254af1a93046f37447c5782bd413a4524950649d24d44ab3e33573060987524a69752820c12de61d6519d1755bccb4f55f0cb1920753246e8c516a254af0af61c3345e8ce5f8594bd12a2e4508b509518a12a5c8b295e28e35661cbda9a50824cc72d4e914d1495f412aa39352fc2845fae6cf8a386054d5f42545e8b5524245412a6ba81d5493023025a864aca9e832423c815242842857d534254b70a72f62d547334d330c3065f4a099313d4dcaf2be0c32bd7306e94114160caf2e62a62dd370cd57dab0c908f14913d594b75bccf85059d13d0933a4c1b4654d5f0a30c196f4f4c32bd871352fa51c16a2549a94730cb995e5f8c18b49415bcb982d4bf54cf70a716a27a4982f4b75041265b90e3360c65b89351c17e5aaa615f12a478b2ade0bd2545097e1d214d3a4951694f4af30cd33840a0adee988fabe618af92630e51c4f55f16d505831ab30ea98c39370872be1832a630d75334f109f14613e669922a85249e8a69535d55f0b509f3c5870d5aea61d4126e33843866861a7a51ca99e22fc57c57d53324b9937304ed))
(br 182
(k 7 10 0x6758327a0c3a82c1ade0f719d5fc2dcc9862adebaa82a9876862cc29ce9e85f98a356342ce85b9a13149eaeaaf8c38bab3630e6ad5f2e6a485a9162bc6697517a6291f17505aa82c585aaf247c21c244bf1b6334c534c2fca097f1975a46756f54c67457c33e4f96a6081523159d5046ac8fabeba8f760d47)
(br 192
(k 9 15 0x61c16e2fdc5312d5abe1bf312afb065d417567cd497926ae19651795d5ab57c57d831831a71834d46296530aaf85f84ab0636ce761c1756ac748c526ad5839dab34d9f57c6d8d5b063dcc3ae6a68595874f40bf66c66d3d17f5d4e70931b65d55f4dc3165e55f32e5a43bc715690c53249e83b463986324f11831b6584e70df0d6a7abf9ba1be19277a6a1ba4d55f61c3242fca10c91ee5e8bf95f24c1753dca130e0bd26cc91872fc2fd7f1be142af9b62be6dcc99ce0c70fed597f045afe5d477b0e5ba6ea9816a738bd0a13b5e50458af3146ad750dd06f304b530c33ec5a6a1ad5eccf85f8af182c59933323dc62c73aea0f711f5d473b165ecd31750dd23ead8d58f762c18a6eac2c1afa33e2f26299d18332e5fcc9b6a11f6d45fc2c261b3e60cc56ac65c6b4cfb3a60d950cfb2ac284a8a996a7bad233e2a6cb85795362cbf97b0c916e39d934dc67c5c8608cf9a6e1847c33e458d3314c326ad58d599960c70d7557d47)
(k 9 15 0x36c3a46d8bf0db39c61d1f2ca0c31ab34c951dab9abe60c5cc3a4699730bf594594db57cba87696f60d410708cd182b78b2b060a122cd1870b0e14e2d4509a61c36acc39660a1187182324931a6d1aca1653058357d3d05b8bf34e16e2fdbf1be34e5943a4b51794d45953d0e160d5f6acbf83246d97e282bfb6e1c203dcb72fce15cc59465cdb0ccaca7094205a9c25b81fce136c7b97a1c2594384b29d24f47b92609336c9e9ce1263a29a8e89cebab0ea98699411372823362eaa09a62bec18d5aa62be282b09865e86acc18d5aa65f8d31710d596abf97b4f43043049f1a66d97539c57c698af8be8e919a5d4d330d1f51c5bc326adb0e2fe2dea0ae618753436d3714d5d45fd3d39c36ebf97513d6641ce1c2a0b3a37eb291f61c3c461d415bd830ef060cbf39c36cb29dec38458db1425f8c313ec386d987595bf0ba8192baa6ab984d57360c4f56561daf0ce873b12c38f765c3dc7244f4e733a595870b299d39cb9aeabf86e8c527a61432d9d2cab7aa60dd1a6618c90bd99930cc986294123eba9831ee16e6999630647c64c8f983324af0c30c55043845a4579866e8a08b49832bc18a57aea6486494134c3262eaa087b325376740a92fd751b62ea4a8af0c5b3230662dab1835d46ac5f5755ecc317518b306dbaa61b6c984f4af34ce751d95))))
(br 112
(br 197
(k 9 15 0x29a1862e6c3a461569b82fe61a46a3851cb5a822d227a4dcb5604146b397d30e54c36c214c957c26cd1a6eb2859c30d5332430d4739cdf04f43a8d526a9196930c5e836d410db28c30ca095eb28648e2986b9ade02dcbf1b69a8df61c0fe6fb5615629c5f8b395e07f17e2bd7315f60430dab67c594df1671865fae615f6a5ab19f2ceb086aaf232ab48c2aca12a4d58161d4d04a9d22ce2becf8cf95ece89b86d94d2f4738738df2beb3b561853562fa9ab3e19237d67605470df17e57c2bce48b997e2e62caaf9b6c38b999516b5956f0b58bd674738be84ab8ab9b3e1ce6d45e85f8df2deca8ce99728e5bc30dab35461cc996f595675046149a829c3551716b42cb30c320461d0b21c49aee919872d28b8b396f2d261941674a38a096e4a95e11733a2ad6f1be6042dcb495e17b674b4abe19d5a4704af16b6058715f24d6514730e16e14ece8ab16961d5f1be28e66c2e4648b557d9f39d3d34c0b548c9ba8e16aa9816622d234f422d4726ece813eb597d4d426e9a89aafea985a8c4afa312919af13566d4719b0dfb0e37d53615811690931b66994d30630217e15627cdf4dcb4aa6b2829caf0a912a2d64597e37ea996f5ccf7)
(br 187
(br 123
(k 8 13 0x604bc8639422f416951ca984a9532caa097e17e31c504bd0bf0955059d48c18eb785a8a485aaa65b97ec38a69535cca30bf0b29691ccc3b060955045e84a8c728ec0a462fc95292214b28674955045a9461231fca085a8952bc0b54f4af31d932a615e2fc17ab289516aa084faa62fe67d495ccab05082bcc92d4594bd50415e24cb533a54ca08a097a9185484989f2d4bf2cc1265054704a9261472d42ce5aa825e85ba925f8a099d1852faa4ade053a7a5256f5942825b94d5ccd3)
(k 9 14 0x4d4b28a489a996cc8a3a4656c9b19628c48cb30dd1692fc738cea460955a42552333aa386752356cc309ea4650459833ab4a8e4f433a356d4865b129ea462caa0986b797314712328265b265782d2ce8ada9a52450460c352cea7a578c18a35256f30d8715b19619d284a0865b325256f032d6f6ad9348cd189e94617ea998332627a17e5e853585285ab1372824f59d17914d68cc98b49813269eaca04f5415bc6ad5f30c57d83326a482ac2544294624cbf5cd8705058760c5ad732461675044992364c9a82ad932469b85cc306bc946c3a9a19226e28d931932cc326a0864851ab6c3b06095604598adace19a0f24ab3a1416759348d3d2bcc71670e952453b3a6845b8ceb769e8cb6742554d29251cad97e05357d604b297edf8918a69862ac524bf32ed789b8cbace51c5f4a3b7e37ead95e0c34d4be861ad612a2cca996e2a618e748d7a7a498524cd23c5098119d5acd78d58605bf5ac33adfab6e9a7a0b9986a693d26e504e92bc5346ad4914d2f254ccd06a935674b2a7aafb0e30251c5acb99d2c982ac438ce8af30d4706a986a68af14e2b4324255416d59d196091524ce9691965085089509523d814f42be618ad1721429a8b985ad4d28e4a9412bc504850a392a12aa48a498e5ccb53a466cb48738578bd30d470e75344d5730559ce2d6ce9735056709185ea8e4382545ea46186a385ea6ace8a685ea8ec082f5475245ac85ae60a12d25f45ab02185284bd0d52faa48354bd26a0c323c956745f4b59355cc932fd9f0cfa8e5041d2c2a9217d525650b59a959469429ca11922cab4b3a1922d4244d55253d5bcd3))
(k 9 17 0x675692bc698658b38ad8e4b06306a3b3a57a8217eb98ce8f754c59c2fc5bcb32cea0851cdf1a6738b798716f57d4916f5cc525792d41ee5e93d2ce2ce429496142fc5e4b505ad9f2de61cbf0c715ec1a822465acf72a630e356b3a7a17e1be2bd9d2f224634c6face17a15ece9eea39aa1235fc19d48d6b4f448d6702552339cbe8ca99b09516ab489aafa61a8e1362ac59a6e2ce292af83268b89ea169b9832d6306b395e2162ca30aa48af6fc6150b2ca9e8a69352cac1ad616a27ac296556c61460cb595e5956708b186a98c18c2a9254d5f61c61457c61d3754d9931c54c30cb52fa29267c60c57cc326a508619ce2d64db0e0afa6a5083aad2458be82d5471654f56916b28e9b95e6f86182f691ace5ac1869e89196959d472bc0e956caf0ddb7e2fd6b09b54cb38b39532d65953d61c30e648b58a990a51d691355f42ccb537c21c12a525871874d451c9a9495ecc357c356af93d1495ac59cb5b2a5345f426cb48dd7141ce2d26192a2b6cd97d65439c8551c1865a464d9b19b57d4726e4f418650a9ac285ad3d0b3abe66d470e729abea6acf9a619b6dc48d9f067d231569baf660c2fc698cd9932fa4f86f89f60c17e5a8d3625471232d651d6709a89f5acc1b0e2d613ea6ae62d6b281469b90e37d533dd81)))
(br 102
(k 9 15 0x22e2f4618ab5cc30cba8bd5f46048f9922c21ba32ab0ae60ed35462af26045cc6183257334c31c699bad4b0e1ba1bab296915b60434cc0ac2bd815629c59992b98d33dc3b42acc9051b36618ce981352c393717d03a91e16a748ef324d305d4c73b45d4c31ee22e30c5b9a6da86183bcd35f4186be9ba30e2e630cef1ee18611a77861abe2acd30f71866e992b2834d6b19f2ea7886986185ccc32bcef08d2ec3c4c732457c31cb30c730ced0a13dcd55242f417e638c0aea2c25e54d61cb78f754c6045b885aca27c2bc5f8e9091aea7885a8c3aca6e8c09490ef594d330c12330e428bd9862257517534c750e92d4af0698ea2d54902bcb726c2bcc315f3a45a4f71bab29920cb0afa925a98e19616aa4976768b38b3078966a48919420539e26181ac7909b14e78a46578af8af1965d877878a926985a4af1a6b282d45d95e5a45a4c93dcd54f433a91812a6eafa2fa48cf12d26193706e96930c62c30c5e8619aacea460ef17ace9490c31da65946b7847cd50951025a4c08bea9247c34abd97a618b534c2f448cd53dd47059d5f32c16a1da11f61d6b354f10c306498e37c5a9aa1b65acd357d490654b332d230d55a419d48ccb2d22f416a6188f9aa2de5e9a61c319230d9d17a355235bc2f46a9e25783043bd692bc5e4b49a61de3548f9810af2f5235ec32c2d5ab047cb530c6aad26f82f5233dd4707bad6b985bccd85d56f48ccb0f72f4af97354d6d)
(k 8 13 0x26cb5b0e0609ba33a699b6af97330a16b2fcb50cb0c55ccb58d534c2f56f2fc264488c398a6d86f8d518339c3146997a0699ced3b562de65ace17e37c1dad5ace2ce6996aa08a08a0ade1a637ca3069a822925acdf2fc5bcdb1ab1ceb3aea1be5d469aa618a1925f8d50ce8bf48c675693742ea5f9670a491f1ced2839d2336c39c8face16936d7967cd307795e17e5e8db17906e94662851ace658a49752ce2f4d35bc2e439c314cb6ac5242fce70c52ce659e219617e73b4a1ba16a739490a32ce65a8216a33a1025aace15b1a61b633ab3b56628ea3556937d4702a4648ea30238673aceba86e8ed0c91da6f96a16f30ea49673553d))))))))))))))))
(vacT 126)))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro c hl hr h0 e129 e130 e135 e126 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e135, e126]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
