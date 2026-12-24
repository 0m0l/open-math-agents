import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(up (br 174
(br 117
(br 163
(br 115
(k 8 13 0xd92f62f4a18c597b22c5eca195e0bf1332bd370af3fc65cbfaa662b3a05caf650c70cb73643fcc598aa6b7a17e16e6c8ce9932a6584bd0f30d9196cb879af60fe5b9432741661662e59716e584d90dd172a195e29a2d222c274d90ff26e57b3a29ab884e932584c56ac32c6c85f8dd17b32ca92860dd4ccbd8cbb2654ca18fe19617e6c8d09592f59d143065d592f29b85dcd92b27f953674b098a0d907d0f32a4a19532f462b522f60ded78afa865c865d9d565715d467c7f8cfafe2bc5dcc18af0af5fcb71970ff64c2bd832a6584c50bf16615e3cd7f33e3fc67d835ec19c62cf33062eacfabe2be2bd4330454cbd98b1c31455ec670bd1722dc2e5930e0b26a98fe17217a31467070d452e45e9322dcaf0bd18a304c58a58d897567cb957cd3)
(br 192
(k 8 13 0x2e456cb397a17ac596519334e23a5958b19b3c4132ce99109966d5309770d7f17d1e2514af33e0970c53fc2dcc90c996e4f8314ff0de27dab27462ce19962dcc5a6e5fcc5992152b3b56314af09baee5943fcbfb36ba8c5866da7133296a99c315ebf8c5b5e67cd365c2bcc981165b966cd82f4bf0af324548bf96e7985f97f0bfaca799a615e67d835ec314284629961b62dccd0629726984984ea6660c4ccc19ee3065782649334cc93bc1b2b28be8f10c91e6c59a61e634dc318b32259d831835d55f)
(br 49
(k 8 13 0x17f0d30c16bd8b7046758317f08b13277b262eebb9371fec98bba6615e17f2fc779a6c587fb06d28c1a861a6af87a94933a1fe1e6c58a2b26b29775ec2dc578c51de34c3fd7b0bd1bd2f623aba9b2e38778c10d92bc3746daea2a6699ea37a37abd8ce99b5d4474d3525c303fd7b5a41fe7047d32419257a861831756757b0af19334abf97b34caf9b21823789f2de57cd904e982b481bcc117f5d4b91910d35e4991792d227c50cb92bcf51951c117b674d9322316bc96959432ac18cab26352b7834dc15dd496b4264a68a2b3a286264699c50d36c454c578579de3fd9d7842e4514c58ceaa64dc27cb919d2bc62ca9993594594659fef098216e0972f4648b71bc266bf8ceaa62663bcc11fc1bc3e88b27c2cc659fe33a33a5ecd919216e32c648c55342f67f933304af6f42665ecff1934dc2fecdb862ee788d78ef62c27cb95d597)
(br 38
(k 8 14 0x284f333a5e43ccb30bc99636467593234c181bcb78c16945ecff1a52fc5ecaf3143345c8c906095ec19de0b335ebf8bbaf217ec585faf6192778c597d2bcd31ab0be93a1e65c9a61e66098357c62c5e44c89f3d4a485e8c595ecea86192364a18dd2bc668af996d5850caf2f41712bdab1b662828a419b62bc3fc931432a64cc9f3041e6af8c10c52bc2be658c10c13246f0379823165793e598314db0b91466483ccff2fa658314ff1e25f49b95eba84b8f11792bebe98b1de2fa579452a669b2e1662fc578578324af0c5182bdb3a525e10bd0ef17e6d8579e66981a927dc736454c379d91a518a6c9792b2ce8ce9ad069af6cda92ba86997b09b32e7f86f0bf57c2e4649de14618b57cbf5bc5ec2e55f1de4f8a189f32ecf8c18469e63bc1ec37a860f6628648f334caf6adc3)
(k 9 14 0x2665eccf95f07a9b67785e57f34e5145946f1de15328a4dc64cff1fc62c7fb3e609497cc3cc5b8609370f52cac5be65784f8bfb620b35fd4d09d2a62b234c9b9455fd9d09f0cb1bcc10c91b23041e65499617a629fe0dd26e2e4b70d92f46284fa9a33a648314ff0ca5145c98257b7a18213e2dcd915e0a736c6c8d49ba5e8ac83d9b2628674af03eb3abf8bb9466486c97209b15e79acaba85e8669fe2ee788e48cd5f417a3046eafa17f5f4af84fb36408bd977655a90b964433a7f8bd1823c4a9ad217d524365c92641323f8ef16e3362643d95e13254c9f08ea922bc15ea6b520a4aea3f8af6c47d11d2ee2eed49531331e6578de648789451726a5716ac18b3cc499ab16ebf9930ff0c55bc811a62c2629690d35257f2f21a6c5b4a5e45c89919215e699e61723225e56f2dc3cc69b7e08d32c649febd832c26d831332dcc90a336c2e4649a677815eb7b2a62d4318b0a1b22d58cab0609762cd357c322594db02cc9709712669afe1455fcb71bc36c2eed59931a726e998608d354c52c699e6bf8fe306d785f43cd95316d5abe0cd08d18a5e9652cc6bccb06ca6e57ca717525cff0bd13a33a1265c96562c4cd371e251460c998f33fcaf65c37)))))
(br 169
(br 161
(k 6 9 0x197324738cb9b60479e6648364c930c538b98ce9751733dc7d1951b24b9b6b7861864b0e878608b79921a95f5870d31fcbd21c4799229c65c6488f30c73b561c732ac397336d5f)
(br 175
(k 7 10 0x26460469c9934c59444b1665d636c41c565da91c55e5871972f2594c12c661c65b2e60c609656246a432e5cda931434c6a57370460464bcad59630c961d911871b25a4605891970e292a61dab6a58b53418132468ce19a936d9706db2ed3ae6d4b12c5989605733026259117d312bc8605e97141fda76ac6a4605795d5370ca87fb225e5ab0955dc5dc2dee0b2aba8d59773045e4c19951af3061eabcb22196cbac6060bced590f62d39)
(k 9 17 0x10f2fa61c264196d49921365f4bc9e637eac8db0630c13249314b165266648b297918756c61ca5b7e6d9596046dce75fc5345f59318222c39c655376744dd6317316318264d37314352628c08c52d218abcb3a7144dd9361c324668649b229a3049c8990b309d604c970436c5dcc099532464d711713fc9cb3a1ce38ac099d19d305790549924e417139c6f0788de439661b6264564304db2fa3784c9cebc9a6087132648c394b36c6a4e70c99ceac8ac9a933aa59c334c36cc11a919d565630bc9b6c38d489d1a930eb18d49a6648de0c712e4e89bac6304b29fe62afe1922e62e2ce8ce933182628bc94561c4dd932727fb5e2fa714ce8c918a2e61fe54a72b7b2e13716330e284e735e6d86a54b26e2fd5917f32430c49861ce70a1604db43c61c6088d0d91f44e89118764c9b9fe1754cd6f07fb2e30e1b2d7b561af65c3fc32c6489318dd367465cf511e39c19d61dd360436c2ee6c9ab324049b2e64afec08628d488b364ff17f0a70fe7f9ce9b9522ee0a5b2eac8c90f5316be8a58c930ec083f8a739d7f0a72b6879a618261c5dcc18e1b021cede995302cb9836dc302284c90d35f5330930e72966447f0c94cd630e732a1cec0b0e18e61c9f5fc3248f17f19261cbf0c90c119d1164e86092a1f4d908b1af1b7266bf8beaee358649662ee3e8358b30e71f5872f42a41f4d917a35630e73b26326c08cb2ca629fe17a2eee98324bbb02ada1e4db120c13fc7397321e1fe3026486047f1ce65c71cc10d30d36fc305333063066fdbd0439a6cbb3a2f235a62597306b1a961a61a6cbae6bf85659d5bc2fe2e2cb96f364302e2972302675795156d)))
(br 166
(br 175
(k 8 14 0xe758cb902cc5098e64b562fa6e832c605a758cd598a2c62ea126b1b2e6fc68d830638cd5f43167f9720a129263992d58bb8dd18e0a131cc91ab1ab19abe9721667fb92348ba8c699158c58d8116322da70c92caba9722e6302789432ced58595a31e61ab69d7317f58cc70599e6166315730c558cff0c90c0b564e8dd0bbb5666873ac6be8fe2b20c331cdd0b19fe6c835230cc093ad599218117358cb299211618b30d63364b90d92fa126324274d962cd32545945a4594b91c32c6648c096330a62bca386b39430c90e89b2d080b93649f322d5b52172c096962d87)
(k 9 15 0xb1818a738b71b6b1b4e306be86da8a16315931465cad862ac66db4e1660b3625633fc604f30db0c90f3564f10f158c296c497b0d92bc32ed398358c65cb199a7f8cb8cbb365ed456742b6d38e19ce1e25f4f33060fa0fa648b31721ce2bcc52ea7fb820f32c61c36758362460da51bf5ed8b5fc1ceb08c5b42604d4879879b02cb9890e1b2e1fec48498db69c6059b1a72841bf30c499fe62ab60db06c98174d892f6d3ac60b7514c597d34e39d430c523a11ace8a599715b625810d3b223a6cb83fd8967563286c1b0e17d0d32bc64b7e5fc5f843d831bf324d398628a60cb70be95933e6acbfb4e0c524c5b86eab2df8579bd10f58cc3b06738c38c906599a0b92a4d90b495264b2e23a39c6196516565cc5061b561bf30ce71bf5cc6ad832cabd856ccb9bf306ce965624ff59c34c5ccc284aafa2921f5c15f4c291e0b72e4705730d4b025cd7d28465cb2ace0fa3fc2841fecbae6d3b3a33a59d610a10bdb3a578b4acac5992186302c38999875245ecc3b561875ec5cd9758c2c2152bea926999a2e60e759c285c15f4565451692ceb08578e762cdd1332e662c7f8b1a965ec585870db0f152c16ec39fec480fa579fe30a5c9453162ceb0b4a6c8738b98b99b6172b282dc5fcdb2e4d90ac97273b4e16339c58d4b15b61c2cad286cb2eb99fe35215e5642bcc91b6ce82bce75c4c3b1607fb0e694d92e639d6131577))
(br 172
(k 9 15 0x3fc15e5b9630cd96eba8649deb785b9752c6ce86fd7b2dc6fcd333ab383d4ceb82bf86986196e2e65dd632fe2e61632dd67675970619de1b237466cd1b3a304b196eb7a8a1e62ea5b8b78d319b5b42f5895dd330c4ac6af839d83058cde9cec18f30ef18362c312c198a312264ce8c15e4ff5fc16d634604d319d1a61b662b2e2da65d835fda70db66cc08e734c39d630ef3045ec62cc51a65789f0d315e7986484cd9d2e623c5cce73041825e8e715ede8c4ac67faee1a669c2e469d632641a1376659a90bb69d6362439cc157d4b0c50c561460d7f70567614cb8b3b165ecb186996357c63457d975fc2dc58d5f5bcf5064cb70c760c5dcc198ab397f1771de6256f2c6ce87058930a62c1a6b3aee1a6bf87996f32660cbf8b7aeecb860860c79b82b3af61895fccbac6b2818627c699e605c98261abe3161e2ce9452fabbb2e2de57c618af9b62c6bb9762be2ccb38af98a3c465d4539d734e43045785797317343c2eec9afe1a743c186599feb1b2e1631652eebab2eb787987fac62c65bc365335dd890ff2c632658c2dd335dc9b14b173674c989c8c1326bb8b2aea2eeb78b78d3ac61633fc5bcc30f54cc64ce7302bbb121ce0c32c65fcaf0c3302cf8e0adebb8594ba9935dc5dd9d2fe182b99fecb98a018a2e46f58cdb19f30da70db66c2e658c9919f2de302b19862bd773bc5cc5c8634605a12f2d38cba72b18b19735bc65cbcaeaafa6e1e610f1e2c18879cecb833e79ace0d343ce769c69c13a7aafa3c4304b19722faa497357d43)
(br 142
(k 8 15 0x1733162fabf9770be926af83fcc556c57cd38beafecb8658c11b213a6487f98a31c3fcb095e17d7058760c3242ca7f85799234d890ff3640bf9526db121832cac49fe31264864ac2628fa09baeecf8c1afe182be83125498a364314c13fc182be8799833fd5f29c57c648c0860d812c6629fe312b0859464b12be9320cb10a1964c9fe1b62b622c652a436c61ccb1f4599fec48bb9655bc30e25426e4a84aaded893211e2842855b0a3186265876242f63fcb7aee30eaf983214c918715f23c57cbfaf2187336bb8c4abeb7807f5dcb765c64ccdaf60bb9b63cc1f4ff61d8916357d3736417abb8c4b062f6624b35843065ddb12c266a9211210a5c4bd84c9a66c8a4869af2bb86c95217b364c15142fa17336da717d1613258361c3cc5d4c90d92dc1b2b88c114960cdb5bc2de648654c8b565f45f4c117d61cb757d43)
(k 9 13 0x17330e1feb18334ef0b70bd5bc5bcc93fc0af3642f597197334b70ce987324ef4dcbeaee06da6ed39491a11fe197684e0a6e524beaeead8c083ccc762c31d771b12e436c79a6e21ed3862d9d2c615e302c3b122f262429cb9304ff52c58c698b90669a6e082359d18d17b675c117f34c68597046b82d29821862845b8d3524102668669a65ec19a6d9421773bc234b719d0d265cff305790f31ce2f22ec5785f8953044d9fe1955fcd796f09b3fc64ccd860a6e5cc5fd631971cec3af60bf8fa3dd390579323dd9d182d296e16e6fc5f86dafe699b2a28be8d78d78e1b2e12ac1b2ab1834b6263b1223daf23cb98479a658c7f0c0ac6654be94219a1a44f86189f17f2f5c91925983fc5f4dd1a613264b5e4ab5604d966166cfb12c38cf86b4bd342b18be84099f2fa684cd2da38a685816ac1b2c48cd61d791830c15cc3256909f1ce0a762cb99b62da20421460ae261cb704f97a649720c93cc324c33c42ec2ec5e8234b7335ad0b7324234db06db3ec48374624c916eb197530e1b260986b78668e70e72e45cd9517303fac6d585c969654bd292182264375891870cd6acba93e7aafaa18539a330e2fa62c615a7165304f306db0e5f54317d07fb125f58760c1725f4e70f50d09e27387a8c39cec582e4e7196be9650a70c978d816fc2e4a19a316562d9734c1fe46846932165235891ad31232c60d7d5fc126d68cbb4e1a126435244b623045f4cb39c365652e56352d5f))))))
(br 127
(br 119
(br 99
(k 7 14 0x14b0ab3d4998334f54e428c5954d27210a2ca608a90d11924a828c9116b2a4cd67433a6a93a358618ba8ab09553452457b121962bc993442dcbf84d86593aa48b53543242966484ea920a7524910af13a24c7903a95e4c9aa2b257995156132bf8a952458cc3a9a292b48bb9692fea59a2ce8b98b985a9aaa58a58c959449933272c58fa1820f25a8a914b27499866a720cb355490bea922bc2c68e9aa4caf209d32c518ab1324ccc5)
(k 9 15 0x2de1735bccb0a4adec18a6b0e2924dc1f4a48ac9493456f30c1d460d7d11624d632bc26e338b7916998ce822c5782647d60ca39a2558cf15f30e17d60ca395e65a962de58ca3052c9914d24c2dc7d16eb18b1932ac9632ee57d4b26614b19358d594dce731431427cafa9665824cb511a24423c5a92a2925499e1632924ccb990a32c57992177306a595ea695f2de2d617321457aee57d6301f59d535331591893d42eaacae65953717910a5654516329614d0af6244c9756bc264851f44cc5dd6323c23452c995e549344bb032c11a5da6e2bc51ac604a99ec5adeac85e4bbac65bc30c675772f62f2b7ab211eb5a8a1ce99828d7b266a38458d10679ea2ecb98e70cf1ce35579164354354af0a717628ccf1ce3585185597636c578e723c2b25d8a30a32bc564d49965cc1d56505d9ce28c1ea3995632d933154b3045241ad51d6f2bed58a487a861a92b78ac99625c9d0619ea4cc65982030444ab29c9453d451442ae632c5ccc184ea66a4976292c3836cf50852ec22d6530e1832ed490c393e2d41595e48b2745d84f84fb0e51996a5822ca90c91865d8c18db25c5dc5dcdb1652ee17eb798730c5bc4dcb799e918a48c360ca358c18c3247b07d2344cc9f14b292c186288f04fb3a4e427d4d1f4a307d11e5e48316b146458214a58fa0bb28e3e93e314cb0478648b91f54b0c591e9982e47d5bcf30c38c3a924cd6b1af1764ccc199758c524d885dd495acb08aca72b78bb8bb4dcc32bccd))
(br 120
(br 175
(k 7 10 0x6aa921f4a91722cc5f89c94931cb8ac61665345354947c9b166314d52a663863a72c389c8548d492a1832557b0955bd4929a5d85c8c583e98e61ca713635631c5e459c625796ac7f16d5c4e09ab59cc18c49c5302bc8c561c2e261c8b18726449ac6658254b8ac60a958c2fe4a87f0d4b12b8b46d59832ed4b)
(k 9 18 0x5ead61b2a994d31c1924e9ab05f16b22cb89b2998122274459762d4639aa3241f48f97f32c60c458638cb61c4e9b213722ccf52c61ca686cade2a633aa6ac60c354c534d90c339d330b1aa633d370cf192714be94d524a38b18658579a21b21b2bf8c0ace5d8c716733d4b067adeb59330bcac652d3717f0b199e9b86c859ac6345330d95bc32c9b8b361d5303456713ab18b39221490af1cece9a229658ccb17f2ce1bf6758739a6c8fa33ac0a9ac485bd8928e4cc9b945187535a52a41860a322c5c95e14512a579766c84a8971472bc5142bc3ea9208b2bc74549534bb05796612e618a294908b2bcbb29cd50a5a3e11609535452438889334af2cc6acb90af1491162925e91f2cd6333c53458cbb16328c6fcaf055ab2c186c866a922eca6ad615ea399626658c33a4588f963524bb0bb11651dab14b61cd106181f5771234dcaf35626e4585256b5d43cc9194b61cd9065cc1a92b59450a4ad64dcbb0bb53448d4b0a488b2ecd5a666a82cc48d372bc2bc7f14615e5d99e4d8674b504fa9213e65867865a9a27ca5b1226427caf3442bc524a3916674bd0b58cf52432c57a9a6184a85a47d344c90a6aea30c519870cb1e61d432c8d0a6996b38b594d30caf1450af146a6ac6246196a385d94d624534a49895ac8b3642bc458999a22cc59c5dcb3a9a618cb39ca95ec11a5e9631630af19ac1ad615e62411a68ace5dc1165e8b90bd6242ee5fdbf2655930ea58b5a662fe33aa59772dea986c86cad616b714a93425dcb88995156d0ceb1231233a15ec4976bb86c8cb61c33d710c3b7e5dc66866ac6bd82e5a159c5c4c0b2e6c8c59812eeb484884889d59cc0b12a686057b2c6b586742bd7b02459d12a57b1233ab1a9665cb396f56418627473a9a58d3319d19d64c6754b4dc13765d6318e2eea596f16361c196a5830e51a96d4b12a985ecaf19615e19eb894613339cab51cc5))
(br 121
(k 9 19 0x196a589d027c22cab12e68a96c385c95e0b73453304b8678bc94e45abe14e0951965c55f30e3560fac3b124595208b5bc28ab7ada292514b728c2e411ea58a5acec499714b5b4af029c8b61c5bc47ccab06c396f14e255492ce2ce9c81f45cace5cd4d03547d26d470a38fa59d4b2bc6aca394b1365181aa5944699d322a395e2dca592ebd84b84d856c7d5d426c9d624bd8a9ada16b2a426c5ad9b5ecb6854a9657813abbb365ac9b94d2dd333641366c8b714e344624bf06d93e11a2a4cf15615253a96068af22da57ccb52c598fe0d91ea998b6a3e4b85b89b1b652ca317b2d60cb59d4b16f4e499826c4b94b09b0ce91a599aabda8e579820995dc5e58716630e1320d561cb352462d4d0b51a716d3521fdab17961ca752d5f1490c1132356a4847549149116b5b0e6885ca7217211668a9a1b29996e2d662429a3eb2e0cb12ac48b5ada27218b2754d15ecb9b20c1514c4832d970c38fac4a9a17961d49060b12a59a207913a3054b0c0b0ea68bc8795255f2a4c7)
(br 115
(k 9 13 0x51cb30b360c3154b1861932ce565a91b632d730c4b52a9a963f832c57d5352c8b0b30c51b618a49a9657ca992e0c492622c549962bc152cba8a04996657a6e1969cac61532cc0d62ccac91abd8b70a38af2cc5ec599975644998a2a6b68bb9869985484c85991a2960b7524a5ac65e8a48126afa964e4c12a4cb0a91324e4b514b2e422c5acc98af91660d7b17b16b515670930afb06bd936133564a2899a9258cb73545ac2dd7719358c1225ec6743cac6ac8578795a41f44cd812a42dcb39321675ec59d632e54d09913a4cc2b24eb2615964c438c9922608bf95e34e5ccbb8102bbab29995f6a42bc6089359c62462469c5aabed48a6aceb1a96629761520a925c1fca752c61c1ac53af630632eb1aee2d65845ec46a9a4e5670cb8af8b72e48f8c558c97025577524b885ec2bda55dc5b85cb2ea68b699754d3330c13aa593618319d59d4d099254991525fa9a0c5534549722ce9cac619d29c4d8955242f6b189b51458d930b1abe29c1326089307d172b183d9672bcc50579264da9611f18ab594b02dcaf182469950a909f314b95dd332ecd9)
(k 9 14 0x489392f458cbb0a49392ec2926397a15f2ed4b2a40a918e24589132a59473140e2d8854b3a30e9c99a29625c182a285782cc811226383e8d12ed492dc1892eea586a54b57c9b9452ec09352c4c97661caf0bb976998af94529630e3c98e4d864cbb0c10bb2754b15928e578a58a58f26398a6a8638624b50d5abe5d8a315e27c57ccf0b91766d8fe58c458af92e0da18e3e8ce3122649d30c52c29c3e98e6d84f84e88b52c54ca332c1f44f8a298657811e4c91d58c57819c8330c2d49f11d22cbb2a409924612e22cc312327cbb5ec1b619e60b9e1aa2648b0bfa461321d5832bc36c658bb1a957dab52c26e56454d772f616ab59862bc0af5dd592ed3304c8c732c32caf1461726d8b5986c393615958caf83f88f051152204274995e549051ade5ac594b5ac61365ac51b0ea283e8af07d18628d634dcb70658bb09d09d67457d7104eb12c39b615f2ce3f8bb0c4aa66d932a58a583049913e5d8b198730c578b74dc24d47314d9)))))
(br 122
(br 163
(br 123
(k 8 14 0xab0bd26c22c136c596723cbbb3e1b62f45b8cf04b9a2ac82c9771365f4995fc16e6a85b9360cdaf24199609b16e6c8cf2cc2fabb98b0cf26cd35ec2ac678be84d8af35415e6aade2de10a6aaee514b7078aee35433cab1363161324d9b6628bb8951363161362e4679aa16723c55aeecf85c89934e132a28cf1aabf9a6d28354b708b18b2f63c88f48cd50bd8bd9326ab06182c9956099354579963442a45bcc51726d85fc8713628abb85e4b90992d423c55982be8264458930a916a47b461722666a8ab16a4d85a99b5dd8b34cef19f13627c34c5a99e0971365e8b796e0c25c9b610a62c2e411e69afa4d9660cd99e27c9b2bd43)
(br 105
(k 9 15 0x2f49b14e5145b83c8d92d42f45a8c5274382a995618a19e6cb161e22f64b8558bb972cfaca8fb163c433c8faa618b6957764cca95633c39cf11721af64d5322c152bb8b90e8afec596559c7046ac67dcd2fed485589d1662d5495f4292be96eba84097d17906d2a44e8d22dcce85e5672fa2dcab0c28d25246c8e219f18b5dda91b25e5716c421c4759f0bf855aeea18cf11ecfb521ce474bbad22fe59cc2ab22ae564cfaf2be87384b97f2f417f2ca4ba3e2ca779561724785c8ac95611e5399ec5847864d595940f2b2af21522e45e4cf19d5643bc6790e24c6915909d1a9254b91792a4e75142f22ea136bc824dcf6a5c15fc2ac5389b33c26cc5b22a998216e1755f48e9451c4ce95e2e216e2544cc45982ac82dc9d156bc85dd971661826157d0bd1853040de4e84d97a14e60b2eac823c8103796623c9d5e46917a1cc45891097334810cd2bc08f15e47c8125c6119ab38e6a587323c3bd6522c488539335fc5c46115e3a8d29571a94cc4592a5c85c41166792a59836cb327460859c971161d44a9722dc1722747516e579b2081254244ab16e2be33c33d9f2f42acaf5242cc25cad9452e42e45a4679664a85993a13312a5c88b304172478cf97b47c778cf99e0ee254af2ac793542863bccf8cfa3ebe8a191f5ec39cc2b02302bb85991f5fc2cac297b0b35fc07f5fd53604605770d52bc2bcb736439e28ac08a290eed8cd97b145604af23a1b15f42d4ef15ebb8bf8db899b6270d7d11f2ae4588fb2628a57b161722fecd95f34e5dc2fed3b5a5f59f5e41cd5eda10c5b4ec085155718b69c2ad935e4be8f697d5fc5f5950ab39213a5cb0a1a55e469d852fa1c35f57f30432ea286885b9b23e8bd1aa31667c5793aceab21770752bc5e9aa15e2d4ab52499)
(k 8 14 0xd50d119a778b318a0cf867b16918c5956654d550c354cb06a8c12ac0f26a822ccd2accf0d91e259848c4c8a726c4c92e6a891aca5dc3346e956798558c18b30a713279982738418ce8c52ac354f332d7b0608cd15e6a95303bcd517a197354cd2bc0c12e45e85e99a2f6579162d4cf3cc22cce85488b5e45e4af18a54ccb0cd18a6daae1aa13a2bccb0658cf26c1aa5c8a73bccd0578ab3c44c98a15e674a90ce99e5a87984e89736c6786795e6c86585e89905c91632c9b5ec1532cc579ce32cc50cb1e633d5f0c997d2ac156679161e65789b17d32cef3054b0b79960a932c6bc9b27c39c629561ce1966a8304dd1aa5595e0d909b17b304d514339caf3cc14e6a89f3bd33)))
(br 164
(br 161
(k 7 10 0x5f4c985f4d528ad08ac97566c5f4254d5624312b585d56b5f46a94523acb85a4ca9aa32e6995e7b9953556b1ab061a46788cf8cf96b2bcd562467c57b060af354d38d9475870c3ad669c16b3557d684c482ed1d60d6f1973065bc2ecd50cab56be85bd893060d3354c4afa4a8be96f0d335434cb761d5f)
(br 89
(k 7 11 0xb186a839caf19f34d6b16b5945946256b58d870d5197382625590b1b122c6c1a4634eb28a297d08531c58c4ccd3354266e1b12b5afe2461aa9c9755fc679aa264d3152d3869848d876242bc61d895ecbaafa2b25ac2c6d7b425b5455dc56416b22c6249d3645e8cd0c7354b711d31254ade2de1865f439cf11635bc26c639aac38c385b9aa5f4d30cf0b71766a833cd52fa264d32555f)
(k 9 15 0x16f0bb9aad086a8c3b12be8342d8aee2dec496e1811a7684cabda12a2de558f716f2dc4e8d36240fe5e85e956baab21aa61c5ed890c4b0ebe836d370e8aea6257d1aa0af4dd776ac2acc3b06918382ba9a11a16c42bcd51a6bb83bda158c4dd8917d35a6945dc79b421c72dd895bd650c395e6c45bd750f72642ac3749d0f725589061d231e61ee4cc6695639caf0b1b2e30d0f26c15e60cbf8bfadec48c4b421ee4c95232e342d88cbaea21e4c857b121ee4ccc4afe698624d10ab15e4e8cd1891565a8c49521aa4c9deb5858c7f0b72741fcbe9a60c730c58cb704cafa2dcd32555f0ef31267c61b0e68d6b2ae1596a4cfade031da161c61d6f6a55f0519e631266da12960d5625ab1a1356c99330d333e5bc1a6c3abed1aee2be1895acf128a0d95656f19ab682faacaee2ee6254b0bbab2b79830698feaf867cd337a514baad623a2de5f55f02f4c3306638f35ac60d9f61d970b5b0e1b63cc36ca918615230c6daee1632dcbe936cb87649c99a2ac5485b96b2d4344990af1322acd53bc5d45ad8706a9755ad7d1c10d51e2cb8e0997302a28ab933132beaee698cf8cfade0fe255571230ea6a4878deafa1a65b8b78b5a6655aee061b56bb96f1831656556b61d8909d07f34c16e3fac60cf2ec364c317d1a72dcd32555f6bc8f0d50f11a55f52317d02a4d90992d41a6a59a2cfa465b41e2919a758d891c134e1aa5f4b7a3a2de0b50c32a4f148c264688a95f5895dc3541325b9a15145dd7d5941d52ded08cf2fe6145bda535434e5bcbd5d41aa4c86c93ac4ab213a35658d6f139342624b7b0e30e7884e9875f426426c5b93a0a70992f58734cd557d79)))
(br 156
(br 172
(k 9 17 0x1de9b8bdabec58bb8e1af66256716717b57d7f19b16357c62c62d375dc57d7f1772d2a9b2e0bb3bc624c52be65d6f17b2be4ccdf8afade182724df9ce2ea0c572595195775975cc5dc352b39a52e4172bb83ccb91865dcc113a18e3bc5dcd316333c951672ad8b0315672acf1062cc104a99e36c669727785fc4cd77724c5062ac6c4a6ec28b29a9173352cb8d399b61419b73d6f16f5eca98bd8d357d8d065d6f2be5958b05c8f362d731973165bcafaf6d084a89d0bb0dd31c1b47899e0bb13a6d8c29ce629420d33149915f1325bc5bca10a113abf8678afac634c9536431c31ca10af97f2856f17f2645ecbf96f2745bd53305897343dcb7833cf70d92e42dd97364618e7274654cd0bfa6e5bc4e98b2ec2ee60c9d2fe2eeba98eef89b8cf1ce31caf0c2ae61ee4cd7717331661467d7765c2bd830cbb16bd8d3953306bf82ecf732e2bd6f72418a4e85797a10a5c8cd2ac2fee48a995619e65cbd97f2ee2fe55b16698bd9a932e695450cf1532be33c1864e96ecb86191e0da5d8ba8bab4228a31da5055c9d65c2dd6f6241425bb0a6e86385948f1b413ed09852ee1426199a7786795f2ee5fc62cb3aca54cd30bd97619369ca99a660c18a9ba662bce7305c102ee61ade64d370f72deb38b98bbb5e0c75bccbb86b18b181b278aae182a98e1ac6c493626626e5d857ac615e1e2508c133c6685b8c317765cd91b6628b98cbb1621ec19632eaa18638e70cb98e6087d06097739c9d0619822c665c890c717765c33d63284cd3bc5145156717765c382bbb4e32ebf887867ace6fc2bc7790f5dcbfb1631631a65d7f17743d5334d9d)
(k 8 19 0x1ce1e6cf84fb1658c34cab8678dd1b24a8b198261b4230e1a6c59b61722ae698c52c630ead9973162f2b396f2f6a286d8c3a8a5ecb7b36654b1b4232aaf85ec3cd670db58d452de57cca96eb28182c58c316e1e249abe31657cdb6246846db0628a74431c514c59a616716e678e73043823e9b21023647398a1a65e8cd6842fe698284cd3bc4dcb798a6d8bc8db57d770c305fc9b3642ec61a6e0db2ed6f6243646e86c96a57dad16f60c176ad8b78d32e40ef56cd309f364f126ebb8d69650ef2fe0cf2ed6f625630cf06d98a9b8d328669c2866c8db5bd951870c4986b7b169186c8cf033d8b5fcb185e4b2b165fcb1b0e3526446b57931aaf84795f5dcd30479a61636b44799e3758916332c2b61ab61d5f19e698679ee1eeb7869ac63122a43165e58757c20423d89314c736d53))
(br 155
(k 9 15 0x9197118a0692143dc5d8c53544c8c5982b59772a614b3bc508304b89a15ac919772a45fc6daa61b6afb5215f0a333cdd0c32967786e877982738af9a22dc6d837468a463cc6546d9862fe738688db52c09f31cdb0c734436cc30c139d532a43cc274689631822bcc30c317673826cf72c66d932c482fea99b6684067936618af17691833cbb15e5fc54ad6136274618bb36d890cf18130c14267ad6bd809b5fd8918927cbb8b1ae25bcdb16b1232d6c48b5ae254cc33145acc08b5861af6d09711c15dcb70cf9a130262d572c6af9b213a2842f45acbbb5e0a133cc165c0f7704a15fc142638c115e2ec2842c6459826782bcc113e4a87b9332ad8b0578d9224b28cd86cad67b8618cf17a70d630bd12a2745fcdd3059d063b260af3123365dcca986ceade16f386ceac613e0a133d631772c62ee51ade1860bb58d6b2bc0e4ad6b198687b2e5b85d5970c70cf3045dade17633c2ec25d9718b684c30508cb96ee998eb1abe1a235413a5c84e8b9354668c28cb9332c6618ab3048f065dc109d156c29aa1c13541bc22c79b2e2c65bcc333cc11c10d5186cb827cc1614cd284264764b90a35945d8a35bcab9866785bccf2ac3449f05599e7398219e186638ab04594227cc10c12e4d50c10c130c4f99ac5867830c6399e4a858c679820c72c6618b704599e274c12845789935419ecb85dc9d06db2e448cb977305cf0cf58ccd674ef073b121ce608bf99326652cab1972e60e72e4519c96145ac5bd892ac3162dd895fcb88c299716f2dd757342643c8cd0cf1ce3f8bb9732de32ebf96534a142ba8519652e6c2982e08c981842c8512743c46a8459ce2e94233465c810bb8f72ec459632645dc5dd6f0db5fc5787b93e6c8458cd08b2743bc993059d31559)
(br 161
(br 172
(k 8 11 0xc69632ea2bc16330da72dc30c6a99b33c5e9326a8b934c5acbb089336579ce13a3dc5c57533ac185797233cf72c667d7d305a532a3ddc15f45f4b5b1a2fa3ddd5694c6af26a8d7b52c697d1e21a963479baac48d390f0cf48c798cf67cd30af3dcb1b3ab383dd8b2f618962c43cc367cdf873827caf1eec58cfafac19530a598243c36ca316b39e5d823d8b18667cd31832d654cf769d1f0c48bb685932f6679aa5f5231b639c27c738e08af186305c13125d4cf1c32ea5159d65c2f6578679e22f6a298b172d0b36179674ca833c459863dc30cd365d5355c17d2ed75073a962ae30cbb304176baa1e19e19f5f4c5861b2ed48d1997352c486ab2a34e0c169cc3685630305c3189254d518d0c692ed18bab2ebe8224919825c58b04b89913a19ecf98233e1af6a58d255a734d5f)
(br 181
(k 9 16 0x2bc4c96d17d16d0f762ccfb82316b78cb8ceade3559510f54c2acbe9530af3c4cf6242be698bb1b64743ccaf0d533c33c878b930e17233d8b1e230ea296f30c382b7816eceade578878af62c354cf04a99e789536242f6cb887abe61c1aa30dcd5bd713642e66a86a97d06096f795891a161d8b16f21e61c5bc354d0b0eca8354634f10f75bd8916f6b59f675691671ee39a1bf2ce69b1a65c8fb0e1eebd8698cf58c3446ab2e1b24986ca3e618e7022d9731a5099e13617a2dc5c93a153624a934c61c8f956878618f719f0d318933c5b8e765c6aa1e33eaf8c6ace5d82e59f4cc3446780eec48b899e13ad09b2e6ade16e3dc354bb0b18c135487986266738479b211658c3dc6256f2eccf05cb0e30e1aa87b2e1e6b38f48b3b12c693334c950624d31bf5ed8d0d53dc2d224dbf1eec383ccb90b961c6bd952d231667b2e4cc156354cf0d530c3558747c2d261861b1233c16e6c86c99e5a4684b93556f2bda9)
(k 9 15 0xb798b06fd897042bc5d8625bf61c33c6db3e5bda90ab9a6bcafa0d5b0ebe85d97d5bda70c4adec1858c971a61a758cd52de10f2cc43c62c38e4bb4eb19860c3b4e6a8d48c3312186c592a69b421aa1a133ed398b24cbb1c11ab62c58c34d870d32c66098b5e435661d8b1e967d691890caac612e67cd335412e61858cc367c634cb8698bb6ad4b2de608b196f32e67d750d31aa5d4c4b0ed4afa0c6b16b882e44b8bb5c5630d92962d270cc58bcb4e69b0e6dabe0bb1e21e2cf823ce1b3e0cf1a631aa5b3e78acec49830635a90c4b3e1566a8c15e5675f40ab09330cf162469d831691ab312d497906a95e30c4fb56bc8e6b42182b4827dab6a59f5f5871750f72f26acdfafac5836d4b21e21e618608be9865d887b161e22f235661da932abe831ad4860af2cf9953541aa4782b8cf86724c5989b6fc4385a99e25d8b34d5f17d0af0bb15ecf98b3542ec67cd4afa2fad69861861863557d6541822d26ab42c18654c30518af30d8b5c40af2ac6a85799e0af72cc36346d86c9e61461864a8af375895bd23045827d0f61c152caade618c395619e59867830d955bcc394619e62cf718931663413630c8f61cd30c396f6a42ae316878f7355790b913a305690d31ee35e1a6d5aaec4afa3262f213665d710bd62423e69986ab865d5f61c3dd6f36d53)))
(br 165
(br 109
(k 8 10 0x17919d5646c4b909d2c62ee7795f2ec0913149d6242ec2ed5f2a45b5592ca54cb6ac60fe5c55f15907f57c5c8af9524e8508a906a9533149d624d911f11e1593147917d2b218a2a6548bb8dec493a13a1aa2a6c48d1b4ec3abe0ac989314624a92dabf8c385c8a95c55f58cc71710ab5f4594b8b3a17a1565eaa64486384daa65482a4bd5f44eb121453642ad9d156a998a28a5d8ad8b35f454cbd1724c85e59717914e4785988f26414ec596517f5651f1de3125c45e49957c65c23cef23e57cb9354d3)
(k 9 16 0x17f19e15262cf308fb2e2c6bfaa62febbb121aa2a585066d572fe5ddc10c0b822ca382798cb8c154d8b0f35dd891aab4869869aa6152d385c9aa0e72a45fd53625a9060867860afea98d29326c4d31530b1977264d30e719654b12132624624ab3bd790d5b821716c43cc704799b162cb199f305790284599ce33d7f1636c42f2d89a7355a91c13525e458c5d95732e594c10c5982396d4b563825dd876255f15f04c89339c5fcab1966286295e26c316798cf1832acef1830c4aee558f316d11f0c55fce71de1de798bf8ef1e6bb8354f357cc1060aca15e659a70312cb982cd99334e45818c659825399ef084d8ef1e613657ccb17f0e75dc5dc62462b06678f32bc15e15ebb98a0a3314cf2be26c1732ac518f35dcef305cf06aabe2be6581164d9836245dcef2be2bed399e3065dcaf85db4e73ac61852fecf98b47cc9b4e2facb8bf99f336df8c599734e5fccf0c5b2e798624605a762c11267aae38223ec486589b19ebc8625630cb26d975fd530890af5ec6245e4b29de1c174cb2b3a2bcbf9562fed38d3aa61973bcbf8b295e798d39650b90b3254628c129ccf5dc34a6a4d506358b5fc17233cbfb1a614cbb4e6086a4c11122744cb12af9a6ac82a58b17a19655826caf9966a86a9761322e42e424c5c91ec585e57d2a62f2d8854d790c1564990a9afece97a0f12fabc85e45dc7f6fc5dd5b5fcab0be9320ab5f4c5b125785382e49323c316bb8b3b121722657d2bc29c6a429d79356478498992ed5f354d30d11961a65c85a860caf3445dc5dd7d30404caee69b16628be9965586747b13215e3165c9a632c62ccf82750f1822b669aee559aa778af82da60aae4d8af2c669c57cbeb3e19d09b354344628b56256333e1aa1aac495ebf818a5188b58c6085e57f34e2fadb85a97f624cf9a631257b160c4b1a699792be5956733d23))
(k 9 14 0x5a4182d7ab20c16bc1b2d793618631c58c6c8c55bd6b16b39d891912b239d6d026d972eeac86256b6bcd305497f6242aec482ac6ab52316c48c48c4982bcafe2ae62cbfb2e69afa0db34c1770b53ccd311f36c991debc85a864d672f658cb79b25b85b8d88684409a62ec669aabc81345a9a62dc992e43546b4c69b20d9265811672fe17f5c4cd8c38b96b5972ded4861dc11a93bccb96d62c6bd672e46a46195232e06f30caf2de35e5b826d9b0c134ccf365a15ac304be8b28b5b022d6d4979060860932bc8bfb52be8548ce9912043057119117d5e49965cd30992d6b6aa61975bc5ed770739af19ecb97758c3dcb1ad60bdb36bf9360af1b46bd8d1c13645c8e089d684316cd97765da10bfb9abc8cb9c15f42544cb1a6a8b5aee5ecbeb825e459da91c15fc5ecb3b1a608bf839d732d635ea99c365c2aecb97f66d9d34c2eece87b85c96734c55c9b3542dc1b4354af34c5c9320bba3e12a679a619a5b982d285dcb199a0d33341726992a1864e8bb96b284d516f0d2b161e6bc99d5dc6a57f304ef56545)))))))
(br 142
(br 121
(k 9 17 0x3e8d11a1166142638c38c39a65ecb90b95c45642e4d90952ae639a2c5830a6caae3dc16b2855731c2bc478ab8b90a73658b34cd50cf8c3614a98abb1666862462cd92345f41b2598cd09197267b1631d5f15e0499a2638bb85c85c9161cd8b364614cd06d8e66086890e2bca906bd7733e4785f5ab18123c365572ca6086c96a2f42d4689261b253b56594738972e432ec08bd2ca47abe14e11e5a89533d8b1612bcd352c29a3e8d58d08698faab83e9676a4b91321612e44c83e9aabc8738d11a60af18e3e9731a62ae5cc9535434c6099aac82bc564b5af616f2cd0b13442c2f24caf6328ac8b89aa5e42e5a11a91a55fd4d1f4d95142ee638cb8d097136465da903dd532facbaf25481aa3166c8c30d52d462cc155c9b0d11ce09b55c2758536455cc12a5890d519a09331cb915218e5a9de063aea1b2d584e99a312312c2982ababe9b8578c397d34c5f46195f1820b734cbd05b89b172af8b6a966c86fd712ce5ecc19972fa57891aded582fa69b3e15ec3857a962fab7ae60668e75f4ac98612e6d826c5a8bd152172669160acb425f4c49166099e2f25f433da117962c354a98b965cd306cb121796845c97d5c465c33d9b564af55d43017a6988b26c1366247d2d4d505aa8a28ac38c3a6e6c8132a298736419452c5eccbad63e86547d2f2285571595bc2845598761434c95354af1a22ae19e2dd6f17d65c15eb790e15f22c57936668354515bd17d6ad57031cb76ad6f06a96f5ac5b85b8509de638132639aabeb0e2ae6bcd3997057ad62fc5f55f61cd330c16f2dc514b33641892847d132057942778778af264d531c13212a539aa2a4d31892d42de7b83e98e34c5797a14628a5f4d317905b9a62f2c38fa638b3344614cd5dd49)
(br 123
(k 9 13 0x2ae176a485157316b34aa496e0cf2a665b2e1962845aca68578adb0aa489526d89065a9a2465ad572a651cc50a282f48f51d5729213613ae68c512a5f867862af2bf9a6b192331627c26ccf0d509f1f5490a35bcb19ad0b360426cc51815ed230c55ad3714d54c34c5cc6bd6307d5dcb7514bd17219e598af19617b62c26ccf34c1f4bd9852a45bcb717b18262834d9f0d3182c58bda6e166b78698b7515a551cd90b50b93142c2a3824d472fa28ec595707d524c934c18b534ab1961592f2b9a8a51c1960fabc9322d43244c83e96a478654652ee26c48c7d2845e432c55942c2a920b5a8e69aae6a9de2fe11e598bf94e0b961423c54c69cc5a9acb8fa548bf8bfaee0fab79631631455bd972dc29c5d4a68fa2ea214a1042a9a51d8b09d1422e4d53bc2c22b6be85e8c39b2b78538a13554906aafa584c5aae1a32a4b1a6ec486a8bf8d9284284b91372f44dcc126c584b7ada17f36458d3714d14d27d730c15bc18948d37326ab8b194d54c58547314db)
(br 115
(k 9 15 0x1f4579aa0ab2bc3f8b734429a264af17a54851ca596a628618970bda8a578628d1aaea3851cab9872bd4314558c0b998aac98328e5583f8af1963262bca19736a49304995645859445abe306bf84dcc52bcb308f0975fcdb52cc10971452bc0c122d3728a61816650c4dc9b3545cc85943514af0b90cf4dcc35ec314a185c42bcc13142bca906a9452bc4593659a961b62cc4d8af0c1a96c5865c8595f25da702ccaf5ec85a8a0cbaee5795f4dd633645142f2a2aee5245255f069d5957c5b8ef18b2f2c48c48c131537057ace3265dcb996351412a6aabe16357d4908116e35eb5a6ebd8354778af99e18d57daf15f15f2e467b2eb1a863161730ef30d6b4dc57d431732d6a297d2c22e62e6a2aeeab860cc11265f43546c8c50a905d264c113622c9f1a32fab18af8fe2b216a4999e17d5dcaf52cbb0acabe16330ed785dcd52cda71730b9b525c98a1a961c5acacabec585cac218219e2b2af8ac8b35fda71aa19e18245ab26a439a60afaaf8c68d4b56bfb163125f56152c67c22cc38cda9664d8b2c215f62d7d55c18765c2bc5d8cf6bcd502657d354d3af25854902e56b2aedf86ac5c5bf18d5ad870951aabe9de2facb85a99e2d65646a99118769c634cb8c69826acd7afa18d58cb757d4302557d16a3145e8e19932e49b0d1afacf8bfac22c22fabf979326bb815229a5cb525e5df09d1d43e89d2e42e4950b92d4548b097ae486a4c512a57c12e3797233c67c8f3043bc564cf0cf67cab62c5ec67d6105c9aa5d57d2bd4704a8ac9722a54d051d7b32a67c70d7f1f44a9320bd95e3e89105fc796a49504a9225c9aa1aa5e4b514b05e4813545495e0b72bc9919e2f22cc5345e4d51f57f36464451c47b52564c1514d3)
(k 9 15 0x1f4791772742ae4e98a07d3245cac633cbb0bb2d41262dca385bca35dcaf2ae0b758c5256f2ae57c15ea497514958d772ecd105cd6f2bc5ac5789755cd506296504caf22d54905aa92578a68c355cd103298560cc39772b6156246c3b5e193265790d0af2b18fa12312632861d6b0f23e8c9963614a1524d50c50558b50995e54915f55cd10ab045b365ac2d6c3a92619aa9b830cb19aa0b1993524d55ad4531c2bc315470a398a658a697d59411e584c90af354584c50d55e42bd4d55c33c302b595f1570b9254558be9936dcd5a8e29a325651615cc9362c66c6d8cd8b0ae65f49315ea1825559024557564d51570cb5fc55c9515e594b914d2a54504c9562c24683e8bf94e2ee51caf0c29324e9aa1cd354b51520ab5f4b080a7156be95b2747d17d2d4d53254934c19e19e5c8c313e3244d0518d351ca28c3a92316688585490e2a185a4a4850ab267867a8e21c2bc9f16e458ca2ae51ca485caf22aea6869b16069354a68a68c332458c3fab250b0a29a5a453455d612e45c559314cd))))
(br 162
(br 97
(k 9 16 0x675592fa5c4342498bd973564be8509432c6b88579a12fab7a160bc8d35f5572de56553011a57b3aac8f2afa5b5770c39160a9365630e6aae6983555928619a06f6547d16a6c8658ce9664686c9a63525495e2fa42c5bd7b15965c152cb9a6a48668b91b2b6ad60b59532a45db2e32e43cc39532eeb68b5821ecbad6548bb96b2dd6308796b58c374b1b0e55c5da861592c229d0f23e2bc4a9326889d0d12a414e47d9f09533c254af36426cb504a97211e5ad9f17747cc134c2eeac8be860ab26786981bad0b5e57867b2e1a6dfad60af56458d6b67c5faf6738858b58b89590af3645256b1963750b2865b56f0bc9813225ccc3a161ce2bc6050b1526957d0ce95eb585ada15b55705395e67c5f82a42a4af59c5199e2b21a2b28524af5ad6f5ec0af59ccf033d675645cc56d815ad9f17b067a7233ebc9495f46bc5dd1f17e2bc2559f5646fcad8ac86b33d6b55c3645f91f15e15e2f28f9495f45bb0e699e62ae137594b78bda9a565bf0878a4873a72c396f5941524e58753458ccb96f565a704e4a4858cdb674cd063a926a8a496a1a1674c1172b285cae212a1a658d9d32e15e1a6ce963334254699633445c85bd9d305592dabb8335a11a130411a6885f4ca8fa0c761c69b426a8ce9610698af675a1335491815c45c4255a92e4654c69811af0b1a6e60b3a0d559434d9d6942ee879575cd595acef)
(br 102
(k 9 14 0x858ce95eac94918717f19f6755947c5788f972699560ac9aa69a8e16b16a598a38ceab25acd3159159674c094922c54cb5ac6678b690b27c304b18af177342d0aeebcaca5c45dc69963564db19e2ae152b889caca5642c6bc8b1ab22bd7742c163524b99432dc69855cd328658ccf05d93a34c4d85d94e2a4db5ac36c5b89d05e5571526785e4b936cd315910b5e5930d32bd473bc42c27c51ccf68421627c33c4f91a57ab22c6b59b2374534af156ac9722345ecab51c6d85bcaf2dc0af47c9d78428e5785796ed58be8b315e3525256b0971466d85796ec38578579de1de4e98e1520fe1528f88f2ac32cb28a388f47c5797215e5b9a629a15229a5c9495f461c5785caae1b25256f5ac5bc2e4d317d2d660ab20b59b24690b1de15e3bcb90a59652e4d31b12a54709b15e5b9162ee2d645851cb2af2608548bc9492345c9a60853045cab22dcd117d0d90d92bc54a8e102b58a396b34c28e2dcd92f22a5712d4f3)
(br 77
(k 9 16 0x47851c8b28433c4c8ab34c1a6ac96b0a715e22ccf0ac93206f2cc8f99e4a85085948d34cc12e458c6982846f28c4b885159274db05acef304a904c8e732cb514909106929d5916a0f31593dc8d2640915ad490c11a61a63dca718d2f245ab22d41e216a7b8bb234991645dc595490af1773dc45ab22d43c4992842861bd6b33642cbb8369320793c4798bf16e0e719e6988b2cc594ce98231c55c3c56b2ee5dab20f21e6608f71765c92a0738d21ee34c264af1762d5650695c4176176bb932d0af232e2a62cc578bb62c1977057d32abf85942bce75fcc9857aae2ed790cb99b34cbb857ad62ec6858b0a1342bcb3aac85fd9b1590f72dd771932febe82d48f0f117d34c7b8f32bc32ed78dfb3a0c7245a13bd6b5247d35422c15eac96b1164682fd8704591a679aa21619eb59262a64f85a8b316b2ec28627450c7d2ccaf14b54c32e17b5fcbb5ac8596d58c15347c1cd1f1f49919e59817b47cc89aa379720de2644996a1322541bcb32bc2e45484c8932d45791e699ce17758cb71772d62d611a4599e1af58c1976bd635dca196e03e926698bd96e2cd473dc50c62c7388fb86a3822c5c95e1b604591a57a8e564b598215e65822caf14667aae1a551c5b8cda862862febdad65b4f704c92a2a408d5346aa3e23cb91471475fcbb96b3042ca2f628ccfa8e3a847ad6579a6799b20d32164a85f8b72164e8558b709f31c27cbb08112a6c8fa16e2d65da8615e39c2ed432a4272ab85b9b215ea198216b58ca19470b19762ac32ca91432bce7284dd)
(br 87
(k 9 15 0x234d916a5b8ac8aca8658ccf0cf06bd63354a182ecd55ccb716316624cd95ac1b251a8e0b5069ab2a18cb1772ccc6ad624c2d4b5b364699e2da50c5dc6a9a612a16a4699e5582e44a8991aa698a951c0de2d4644cd91a678d3063942065ab25091a2d42b23e8acaf24c86c846ab216b5ed49254d542cf1051c53460ab22b2b59a25584f96e09d16508b674ab0cb1a6a4ad62f25dca4a161a61a65ca8e6a9de17f5ec77835e46af65996d1971af17b2a45b8ef2ed7702357b51c58c68411a59b1abdad6e18ab14718758d0b0859aa1aa2ee85ab230eb585650b2d66c8b58ab3757315714d66c59d591870b35ec61d675ad4301bc792924a83e96b28e5ec7d2ca6a9720f24e81020aa5c8fa6a8952642c23e8392564b59495ec7d264d101f54d344a90810599aa3c8b89722649c96a0b9143254d508111a4781666aad61a24985c88f19f29659a8e3a84683e92616a102254b935567059d7b51cb295917f5ac469321a25b9b2699ce0468a91612724a9a6304264c72e406f2d65c8b594e4680de469724a8a933c16e34d5929228e16e699526e8172bc859a922dc9c99e34cb5034c42d9d51d7907049d13269833cd32eebd8bd8bcaae858cda86ac86756719d2ded4ad62b22f617b6fd875ac30eb5aee1871b434c991babea922f22b25ac2541a48134c34cb591a2d6bd8ac8b59262b2a39de3e9726a855cb38d28c3a86498c5af6a68b387d59442d5906790b2f6acaee2da30e2ceab9771eed085b4f76342356510b5bc37ebb9675ed6b0ce9912964697706fdc31bf39c8d296c5867d673162ce62cc8af6698bd8cf99685a8e0652e41875349c9723e8b5977374b7364f3)
(k 9 19 0x5dcb58382b5aeeb98b597758cb717f0ca16b1b6bf86a9b23e85948d14d2b21b63556b16e2fea38fa11f3555373408f166679b24a9a60d95ac55ccf09554d4308d2ee38aa9ada12e0bb2d6b18b705dac659af609721ecb97b16b2eca905aa1e304ab8b59761a733d6350c3444c8f28951642f6678438b594762c54cb5ac6bf8de1472fa5c4b19595fc5fd5347c51c5ed6b1475fd6109d1a52557716111f19428e51cd5356b8b52684355792c23e8cf1a12fa316a39592554b09d09d1b28f84e8d1132268b59472d431665c8f1472cc8f92a0acb2ebe82fe8f9aa62d710a3a3ed08be9590d551d792c23eb9a181322704679b223cbc91f594d305e57f32e55c352bfad6609775b4e70254d354c34d6b065af612a604d351c0ba5c4950931972f6a396b2342555933c17151c68434d472d6e68e6ab2468564b591a2a5631a92f2132be96b2e229aac8a58d36847d0bb1a6564952da739e228616e7b8d307b91a30e694382a3aae28ebd8254b29265f8cf14723c28ebf81cea3b424a9712ca564a9a3e6988f8a9aae5bd4362c5ac304b5b16b687b96d0ab99ea185ac8d05c4bea3ebf9ce02e2d2a8e3eafe6a859c8f28e5654b1a11815acbe847d7b51c51d7111f5649534d9f0b714611e47cd3047cd30d32dc7d171255a52dabb9e61810faa38c0834d573022aebca8ed0862d471e6b88b898117139c604abb42b5858c305475e56516d1655e57717304689513a4e4d339c13a73839ca1234c102848d30565014ebf96512e698fa28e4a84a9826a8608698fa5e577564ef)))))
(br 102
(br 121
(k 9 16 0x1fca182cd8b42c2fc4f9de2dc17aab97b26c59c27d572be16eb78c0af6618ab8b5997216cf8ce9362ae31c55cef2f66184d97b1de085942ab8ab9de5ecc31572d6216b997b67c8b6f45345ec50c9f28ebdb864ccd5065d432ae6a8bd9575357d171286a58a39570ef52d8b2de2de18555d974e42865bcd51572de7888594362d9d2bc33ece91f16b33e33e35421cb965c8b02862ae7799e509162fc59b160458b927d5726c1426a86aa66578998354cf2665086493a618594ab99d244d130432e43847cb91566a8cfa1659433cbfaa617e0d25c82e49713a5e8b293615319f51d1f2ad8b14923e55c1363e97a618354478c92724e83e83e9aa5c95e6985fcc396f2bea49590bf9a62c2a48b5b0e2d6608af55c47c57857857ae2c38af867ae21a2a9aae2b233eb5a662beb7a861712bcc58ab86093eac861cc71723055f15f0b533d5352d6d13314726668859a960d127c42c910bc949594649422722caa494d28c57c77857c8f1de63a96c3855cef2f616e998ac84fa9a4e49998e32e18e7795f52c9d14729267451c5257b0ef52cd52c22b22faa48a597b62cb0a9a32e9c8bd85ca9629626cc916d072325492725a865d6f0a155c324ac8b7a92bd865d7d16f56447a72618b48b4b1619d535a517b6bc2a4bda9609d1826eafa9995e1922a430247d330d51b151c23ed4a9a29ab0857a723e9720c328c5489993a1521865e96523cbf0be95947c5494915e6e864864986534674c08bd17d52454c5a97b47d330bea9217a64847c57afa54ca91654e47d26c17e7885e48d29221cab0a32e41a48f9522ca2fa5854914b292584bd23cd134d77)
(br 110
(k 0 0 0x0)
(br 119
(k 9 16 0xa1abe306585490c72c250d6b0c3a8655d7114b0d32c2a38274c397d5346994b5cc52c5e53729a2de5f5395945cc2fab99b60c93046d851b0ec985c8c92c22fa584cf34c5f4a6986ab8d08c919718e3498636c1b6349760c730c5d85d8d517d5347d3241f4348c328c9d05acd08c916f61dd330c28cd0853986919832bc1226a8b597d2c21226a9862c22b62d4d5324d3525770a595e14357d570a58bda8e578b49795947242fd9d0db61c534c30d318664818ca718660aae17352c52caf0af51d715dd8b0850f115e0c33c49d0c933a61d37064a9a5257d0d39b62fa678c334d770698af5dc5dd87585810c307f2eeb984f861aee51d5714732c6744da92061b2e5249d17769c2ee4e98e1335acc09712f25dc27436d975cd37061b0a77c32eab9731576148b2e2beb7a1852faa685cca111a0c3284142c298d5ac691726a85b8509869c865c8d1921862ee52cb59332ded484f96f22ca104fa6e13e4e912ce95e39a51c9b94b06da6e19b4dcc319b09b30cd0b1609b6157d2eeab85ad370284c355c234af3544eb3a2fa65865cbeb465dca5ae6608304648cf5f45f41d4b935413abe8be95e618658bba92d386a8c317717730c29ccf55d8b34d590d30bb42c43869857a16246658ac90e6a85785785daca9c8ce8a3172a68a696b32c1594dd9d19d5bcb08ce9aa5e54910b50cb70918b2abe5ac8b04597626c51a926785085c95959468852c7d32c137234bb09d26e5b9611aaa49b60b9a7226eceab24cc33c50a9a2bea18604c29791970d56557705dabec18d21a760cb7b0e56c342bb8c39372deb58d7ab22f6918c3b06ce8a696b5854930d63)
(k 9 15 0x1875ac5e57114b362af823e6495732e6996b2f2a98c18ce9952c2b5a9232e10e19e52c42cc767c3149d6f42749b17b0ab0aba86ce93a618a5851d7b3541aa55ccf50c5254d1972165b4a1b3a19e216cea725782fe5eaa6438578c942c15e244a733d9d19f47cbc9475fcb98a3a9228e5795615e55cc30bd0bfa96ce8af1725357134d5916133a2da39e0d547cd32ac60c52d2321627455cbf91f34d9d5645cc2bd9d2da6ad7130ec58a480e25785593ae28c294d6f430c6790b6755916d325810aba7228ed28b794b65c52c525235b4112284c310227c5ac918bf67455861ae2bd842ca315e6842bd6b1922be136618ab2da42cc761c30a3484f88595e6c8c51924e82ac2c23e97aa384799219d19d23caf97a33c6aa9607148ca39612bc2e42245c95e11e64a9a2b621c2bc8f8b691e558cf0ac8c923cbc986a482b2bf97a2bd3934d77054cd321c14957d233542b2a694315f15e9ca162be34c4390b3244e4b595b14d2861ab48d4927234854ca69b2b88b5b425f42e6b894d33aac84d9926185249119d15f26c8b1493022b22b2a184585daf631523674ad822d9d08b6057128454ca194919d24654cbe9774e4a69461432cc628a693724642c8b2bc292919712d6324b533d63))))
(br 97
(br 172
(k 9 16 0xab8859aa2f447c2e55f0dd2746892e1aa2e44f91633d5715f1a2639822ee55cbd86eade5184ccd52ae5bc6795e31629a142116a1b162e450d530a11369b96755c27c8f850c9f6bc26ccfb361369b8c595e9988586096e0b92dc2dc9d5d56f36417b31699aee19e47cd7862d673542bc65d1f5f55734e29209c92ac58d2afaab8bd97aaf8af94311f5f45e88f8e65ec0f28fb4ecf85dd1f19ea99a60bb96734cbda9a3041baa18558afa8634c4c98a17b65450c8d36447cc127447c2e2c697139ad3a9a6c9751430c52545d93a1bf1bf5ec7346348f985255a75349c9a6304b902acbd13217a4a9a61565786e93a286286af982be86bd330d3a8687aa617767c314afaae16357cbb0c52bc2dcc14dce707384ccc934c9d1a21a62e6b18a1a1e0739a6a68a6aae4e58b2e429257c126d3b2e55cd33544e45096303e9aa12268a921aa55d8b31c2ac34c34cd52c64c8a10558fa0faba96311628c639722e655c34cab8a315ea192a1a62d26a93abe855c57b1618b55d4314358c999820b198e11a344af13a325491973056f0d504c9a265d855d44cc9d28422cba850a66b989195e58c19eb1aca6a8ba97263824c57895344bb0af9ce2eab58b1aee2bcc50285651ceb184695e19d2e6508af5bc66c678bb0bb5ad57305373bc05797a275891435d44d055d89302cb873b526546546aa923e8a4ada05da72ab8c1a864dc2665f89f15e2ae778bb98317765c77a1e4e82bd3926eb78b386bd674ccc1813687ad614343d672a6cb84cd6732e5acc1b3e0d94cd776f428460cb689cb2e342a1a1e1222745eade32e5bcc55d417e2ee386dfb425e55733e2aecb867caf17e17a4eace69860cb7b5e306b38cf8ef153315371955cc32e67aeeb1b3a15f15f5d434cbaaaea18234af9aa2c639e1a765d636742deceaea62a6e0235632859d1723154d5c4286b38b3a1e5ec23c5f9774cc5256f2acf1)
(k 9 16 0xaf8af0af8c92465c8cb95ea685c99618eb293715f4e43543556114d2d624660cb59aa09d1a4c3abe6381f43123e91e0aa5098e584c952436c6556b29a31a62c6d843d8b30eb58d096b069b524a9870b75c4d969c684b8976a697209d57cd38af8c12e447d870d15357d0c3ad61b25258358427262cbcabe65d530bcabe35e57a6e7385ac64b3a57c0d9625232fa57d390a9b0e2e65c86859d59cafa9a0e769c1b232473b525cd5f0e733ab5a860c499e5bd9d35e61ca68bca4630eaf832ece8c1b5eb5b2aa49e217955c61c61cc70df8cf21ecb9e2b583bcc72c62ed832de0ef1ba638c38c93c55f16f15355cb5a6618726460843c61caf5ad61043cd911f2e46ad5758571021eb08d35ad872ac21eb58608e757d8b05dabeb785ad0f2dea98364498e2ae2af9a115754c5bc625570af61c624c3abe5c52306758961c37ec3a92312b3ad678a86b68bd9872661e26fcb3aae19561c6255f0c18db2a6cb8a99a71ce2e5871871853c43166c92a30e12a61cb93155f057c509726486355f314324254d118ac39de2a66ea9ab18b592319e39c77863abe9bb021b217ab58c90ada4635e61d6b52404d8fa6ca46312679421af674c394d2bc54c9cafa16b1a95f54d1534e4585490af2669b9ce0c95344e4bcaca07d132688a913a2845a831d953554914d39c5bca6891ac24e49b97d2bcef0778dd19d1bf5acf12c25bd495b577))
(br 172
(br 87
(br 120
(k 9 17 0xba8b79aa1496954d51c5354b0e72f6a19390b90d3234648d12de11a55846846b122642aec28a4b1265c6bd7f2ce306a19aa344950b95b4342e69a51831cd65cb7b12286b684c8d10e72e5791f5f51571835242ae4d9433cc2866a8cb18a32468a160f355ca593727c2f447c355492342350b14923e59d4317b0bd524c08fe314cf1830b352cd18a59e630659caba86314e706a57717b5fc6256d1773154b2de59ca693928655866cd4afe2ce55d431234dc1ce33d891aa3123550b17d50d491972ae9c92aef82726c83dc7b07b22c9c98a6789c9ce3243649909f0cf0cf1e5a911613e34c6599750c9b8bba965bc3486594ed4859cf710b58c42d6f296459aa2862162eca119619e698c536435452ccb2648d0c1855cbb2966c8c18c1976b19ce2166384689932c1672644a89311a6c9a613e244a68993446254b5e477a9659d832de2963863cdbd65c5dccbb42312a590f2ce58d831a165d4d0cba96b4826d2318a9b8468c5ad2a19aa15613e4c9772163ccc91f442c69807d6a469624bb0379aa264bf04c865d4d13e3e94b354cb1831233bccb89f21650cc90d51426293a286286918d116734c34c8d06291a0692344886a08b24426c538d29c822d390924a99e1433dc59d230f724652cc51a66a8d08c6a722d64e5973067389b85981f48b3154b0c1a964d93e5eb3a0739aa3dd970bd9a35fccb8628d562d470d528611abd8628bd5b54b1751aa1ce77a6e1421aa6945c8ce88b3147d065cd50c53659d18b2e48d53571)
(k 9 18 0x11ec584794333a0be9755dcab1772dc4dc9f18e3165d4b917d0e24c8fa688638d33146084e8d132e0da4a8b29972ae18ea48fa14b5dca396514755d8b0ab5bc48d37354296bf8a1ad63064f8bfa8e28651d6715728e5cc5fd495ec3442ac5e8e1932698679820d32645e8a496706d50c9513a1735dcbd96328668ca58fa182274b1b0a6a84d9433757d10b1a651c51c4fa8633ebf99d60ca6844a861dea3957060a8e59d3318358c50ca594734de90be8c151c4cd775ec60cb1acac5858cb59363042c624c62b123bc2feb59332dcbb4dce709913e09b2de6384e56f2ac2aca3b160b7b1291855ad651d3737462c18ab7a8e1664f8cf18908d33d3709c9465b9b22920ab51c26d8b48c16f2ad4960cb985bac61895f53302657d33a4d8bb0ceb162ecb5956a68b996b1472d6778bb027d8948c9b4dc48cc5a866a9ee2d62ae59cb9a8642ca58a3af62fe34265cbcaae51cbd9a60c12f6197304e1aae1822864d97b3dcd50d532c374609920d5304e70d51826786a89d0309aa07d184ab2e25c89934d7d0608ab8bfa96524d55f4c705b8a3a166c8a48ef3546e86c8dd4e56f0a39ee17f51d572724cc36455cd51ce2ae678bd8f751d432da18e35460a1614b31c609de2962faa38605475ec5dd2319d5949c85fd4759cd362cf3))
(br 115
(k 8 15 0xd925c36465a661b287854c65d4343c5c5335d40999713145b96632e4d9b209b36465a1eb18a68d91aa14223e9998a26c1fc850c51372865357112a1fc3bd330c52656313a5d860d3909f059a3e4b825cc991a6885f4972641562744992e53a9609325d571630ef099315370ef18aa584ca865d8254c52f612aa18a9ada0bb254ef1770bb55c62ccfa3ea5a666082ac4a82555709564cd50be8c9b0abf9822f264cc298b5d5470ab1672be1e6b992a0c24c97550c2ac3145cda934e4a8cf91f05eda1254b8b16166c2b9a33e65c67cb1a3e63459cc55fd4d0c298b08917169da95342ac69c7f64c6a4e098513a12a4cafa3165fc6f4d294332e3e8956a4c2afa30ac98b897d2a6bc9aa08fb4e5cda91472a66fcd3b2613abe982a58615930c152c64d755942ac57dcd2ce07d18acbafe2c654d654e4d3)
(k 9 18 0x29a275bd067aeeb1833c4f9531fc27c314cf5c455aea19e272bb84e4cf234a98bb8c0aa62f49934c1f44e8638a314b2c65daca34c27c58d6518b2ca354d324c2743e8b1aca6586d85e5372c6d194b0b731c18258ca11a6bbae613e1a66a866cc997d34ccf0bb97609d304a30692fa354b29a66daae778688c58bdb4e34ac9aca326326698d2b463161a6beaf2316c2aae1a613a77b021b6d3b822f6bf87057f6a42e6d3b2e09d2cd852ce2e659c8f9aa06cb4e4f9771aa62847cd317b23455cef0d93158b53427cbb8d2aca1b63162aec2aca1b6b99de2ee33d974e42d665cb98cbafe69aa62ca274234a10db1563e8b99653543642de3789f36c142779561562cc4d99e62a6e11a1f4365e50d29aa54ccd86a8724d51f5c11842a68f8a998b55cc950c15766d431435cd6d3dc1eebb8b79b2182b2855cd91573045ecf726c1164dabe5b41713dc60a3e08b33d5750c5d41aa50982274ef0911322d64e850d7319755d9b1392a63e88f86925457c73451cc58fa2551f04ab165cc4d97a19f09562dcd30aab9aa1b23165e55716d0fa8f8ab92abb8bd8953264e43554b0953056534cf3)))
(k 8 12 0x29a5dc2e26796b0a699eaf9e211a7781b2468beaeea694b2866d82be69a9a13625c698cf28629a6d9233dcd5062b421de1dec5a9a2bea5aca30e192356272be9711321a664abe78878ada36d53065d531711855f43443057d6a4352c59796855f52c65d6b14b4dc34d3905989316e3425f4971361b62dcb597d34c1326d852c4a8fad083ead65dabea185c4a9033da71b65ac5b9666c8684b33c461d5f30ed0849b923924c8c39b61b65dd710d52e25b96b34c6846856b17d2645ad7109936cbb534e7)))))))))
(br 153
(br 166
(br 127
(br 114
(k 7 11 0x63839cd12ac2acbb05597e2ec8d0a491a214408b914a6686686c9765f8e7050976578284bf1a2558564d50d52fc22c669a25991abd8624739760a5624c71aa77850828587294558478c715e2e4d90a494a5f8284bf04caee56cb59692ecd526c5ec5d95a2145d8428bb5dc1ecab31c5f85d8ac90a15e1ce599566885d91f159674d919d1b29c85c8bba922bc2e51f334b7)
(br 117
(k 8 13 0x14a13e508b19862b6be97730ea48a4ac6142b99521632e65dd492dc5a4a48a95b4b493e5cc508c39862ed3f17526c3b9425cc9d09b2bd890a1302c48d5986b18c5ad213e285532a415e5689893662c524b9966b68285730f630c3a6b9aee5b99215e30c214b709f33410a57ada5c803798664b0e2b209d1ecc95cca115e628264c48a930eb185dd632ea2e6d2ab21b96f5691bd5b4e705c4a965c2a44d89d1872358918115914b6a4126d4b02b98624cbba6b88bf9735d42eaad963614c50b98816f4a58deb0eb682e2508af2a45d84697e17e1764685f936b6830ca119a274468d29326282dabbb0e5fc1dc62ac65bb3a0c3ac634aac98a32222c4fada18a5b49b62cd9)
(k 9 14 0xb4af611a18e5486696e6884f986284c35ec9b08b2cc11abd97633a2fa598548b324c429a20a524c428d531c524c90564d50c09a23a8a124cc51490bb19d2da5991a3145099a7886296b30258ca908b14630e4baf630eb685cd5b1851895b5871730a961d71314c3050b0e2c6548c531c5642b65aca92ee30e25d7b30c18730c9b14e30e5c866b16b68ce8a1316639e62ee33a5b45dd6b61cb70a90b91732353f0a92f6459766c8116508b4b0e5cc24c2e649952689862d26042bd8f05fcaf1f416e5798ab99490bdb5a4297618a33aa497315e0e6524b99aa63823c102224b717ecea9211e27c2942048d28c23cd52bc2bc3d82bcf32344f9420af2e6bf8b991a0632fe5793e5d8b48b4ac62d61162d64497e20caf0af5cc5cc770bf0af18e30e45ad65cc63d63284c3334ef16d17b13f30e5f4a92cc22cb184b8ef07d2a4b6b0e618ac9aa0458952357b2ec312508c49712a4598b996b2e2172b685c84a8ba8af27d591325085dc5d04e97218d56479235a917703e93ed4ad208d5643c9692dcbb31418612a508b6b3abd8b58c898754c5d8c097e2f65c85ec7d08d2ec5ed8b5b4a90b6853ae6398bb95e2a64b85c839895234ba9761765b4933145c43142c6d5b3a18a5dd7130cb7364e7)))
(br 117
(k 9 15 0x2e69f8ceafe0c52bcd3aee19a79858c2b6352b19862dd8f69c564e70478b71ced3aee5c824cc31ce18f5dcba8b4b02ac8c18b4b1eb18b98c398f39c1cec7aee17e63cbf9e62ea605472e43ccc762c564285770d356c13ea48d91961b245ada1a62eec38bb8bbada30eb197367c5b4b98234c0ae25b55b0b98bf334c3ac60a927d77066ac6316b9ad2c79861815a45a57751c2d2c198715931eb98ac98f5dc4fcc7ac61165dc1a65c8cb18ac7ada739e218750cb983b8478c717218e6e95e2925faee3820c75dd9d262bf81ba67caf0b92fd770d31de65ac6284c5ac6648b189d334b98c3a8619215e478b908f335771bac798628663c19aa48ba942bb8b6afe19d63c30ec79425fd5b3cc39416d34d9f17e2863958f2e450cdd39c302b48ac99a2b2648b49e22d25cc65cd28e75c4b951d7d17d0c5312c38bb843ac619636426c196c8ac664b122eab6832c870cb3246c89898b24cd30cb06cd8133a634c4b0e5b4ba92662afe1961692ea5493e13eb68d30c30cd17262cd323c61cb498a3161692059d0a913632c19254942c486c9a6314bf63d53)
(br 152
(k 9 16 0xb5822c31cf35ac5b8c361cab85acc70c0b0e292b6afa5786045659d10b186c3ad655c9d0b58beafe5b842d8769c438d398663d630b585256b18f27d7b3342ae65d572f661caf5c45ec2bc63b0eb58334cb186b19de16352458c58cc92e6c4846963116ac9e216e2b255c9b04d32cf71632ec12e172428913dd753540ab5dc0de648524c0ad65ccbb956bf8a48932b25f849986788f90578b11860f919a6199155d6b3bc3162bc645872ee16d62d7f5aca9819a2a56b2b257b3a1af5dc5dccb9875ac604bd9755fd4904daf667c2bc4db0e2d6354baafe54ccb0c599a192a9a3e3163342d67c9770af334b90bf977325530c917e788bb866ad66aaae799a60cb69c0f161cc79561de31c69b4e62d6b0558c5936638559a6bb834c3559d5645accb0b9644baa8e09b32c24cb69a62da55aa672858ca91762725645c8a902eab8972c59762daa998a2c611a459750b95f45b8489e26a84b84a9de1125789118b2341f25c8ac85cad6d398a0f916e31ab597d2e4a92a608d3bc628a93c42fa5c8ab2c416ed38b91966a9a62da1e22acd32a60af284488698b72e4d5394e7)
(br 172
(br 92
(k 9 13 0x23e18f2ece717536460cf72da2c6704598c561428660cc79de5dc51cf70bb9a634a5797539d73060d7316b13e32d8531a30a50d8f04bb0a50cf7355c3050cf71432bc344cd05dd5b47c47d4334cf3047b1e1472bd431427783543554317b254d30bb58c4e9ce34a2cc508c7a860e75dc5d58f2aee0850d8f5b4e55f42acb89b52ee36ac795b1632ee1ca4fc4e9421966bc8d09f1ce6344e98a0e74fcb36143146155731eb68628d918f5b4b9a867888f89f8d29ce1a613e6caee1423158f61432c7398f3bc51cb58c309f5dd970bb9ce3645acbeb1e1763dc39cbb9a63657150c186116cfb1e1b967c9f0604d339d1f09f5dd7369c754e08ad0ef216e696d16625ce715e15e798314e709334c34cc32ec3ccc70e736416634ce7394950f300fa57aeec78f734c34cf11ca27e42c2ee8f9a60fa57847cd315e468ba98a739562963dab1866af61cf6a5692ea23ec68bdb02b887289f98f24c3cc1e6c79a65783547b95e30c694c793e2fcd90f30c742c3e4bb8c534c3bcc316d2fd570bb96d3cd1f6cd8b)
(k 9 14 0x699a20c539c2546e8779926993a19f12e8f84c9762ea34cdd2ac3bc4b8bb3543024e9b20d53bcbb91f31c23c4f8cfaee09d55cbf0364a3045af646b7a0ad234234d111617723c7734c1aa31468b3ab48be96958d8f3c435458c7734cc31564786185a4d534cbf0b99472164593e0ee31c4fa7e7885b8ab37411f23c47cab34c2fcd518e156c58b498d30223e56d7d0bf62cbd9852745acc197b1693553f3cc1e26187987898613a4faae0c33c4cb0c30c314708d30c8b3c49f8be93a508634c28c2196b488d354216ab98e1570c3674675810c35cc4f8d2c59de1a632c2ac65a8e28e438615572e68586596e7299a1865dc5dcab9e60c2af65d5c104a9711c1674615cc50c39d771772aecb8b9b3ab49aa1730c5184b4943354ab0f30b896b0e75cc7b91a2e630aab8c7ad6e08b998d18f58c2b5753945cc2358f5a4d570c3cc5ec2ea798c25a4d5069aee1e655c2844498651cef1f26686387b9aa2ac669a20d1132699ce03c9aa698bb09f3346384e9432acdd0cdb3a0e750d8f0cbb922865599d51c42c274264d539c39c4a96e0d299f112a19a2284ab13919f132e496934aceaee72afa2161a6798618f75dc4f8698d11b239c39ce523d8536a374324d31ce36439ce50699e6298668dd14b394b4827cef1ce3dcc56743e46e8629ce1866c8e52549d02ece7234675c115727eb48798e71de4f85dcc31973cc77cb89cebd8bb885af6728f73541121ca6e9a61153146e850cdd394688bd9a6738648d31ba7984d8c53dcab62caf))
(br 177
(k 9 15 0xef0659aa69d6b17d23ebb8b48629de638578cb14a3c43bc528a91b26386396e17e142658d93550b10b08734d530d91de0c7b0e6a97d5ac3226984398a1e235272adaa985b86c9a6bb86285ec6f16e6c91f07f17d3c4cb15e1521fc2a4d92da3545acc798a1b235462ae22da3557d2ec1f2c58c387cb22d397d23e54c62c628c8b1a25c5acbb6a4bea862da5f462c6f08750c8f1532fa8fb1e2a65ac50c57afabb8d396e699ce0bb91e15e5ad8b0e7314d30e70b59ce6453f2fe5d87396e0379ca3c57f32c4fc23ce50379cac598e11e284bf0d7afe6041bd5716e0b769d730cb17d2ece73bd0b2e40d32bc5b9ba2d26a86459754c5c8628a9a3e18f34e5c85faa66c8be9760c5274af39c2fabb8d99771773245dcbd96d5acbf16d1a21ce4585886f1362a46297e0a92fca10bf0ee324cd63cf118730639c30ec58c39e21ce2ec644d32e56b0322699ce5cb4e11e3341a95a49d19ac58c59af0c95f45b4c58c55a45a46499a788334d4ad26a83141763ba8669832273afa78972c78b999130e69cc73bcc3)
(k 9 14 0x4497b14915e2a6c08a92b4628698f318e18e579a218f54cd909f0588d15258f07911624c1bc31467116c7b0e2fcd908b32c5ac6f4c8b1e322ab83e88d364d36fc52431e37acf97b1f4d3196be9e21a23645ac5ac8b0628ab19c3141f4a922d8f14a1162944c8a95f4f10731a63c42e2d295225c34d752e447cbb15e738559ba1e223c6a8a98f11ba4e8c70598bf157156479e247cd30234ab34c6a95e17e1aa1565ed7d31a5a4d55acaf16e15e6386189f18b2bcb48bf18e4e85f83023ead6578578ce9491a2b4857b023225247723c2bc1a4bf55c55cc685257d60455ca9b222fa344325535a51f34cf3059a1631e558c70a4afa5b831cb10af2ad6939415623e292479a614a23c30cc92bd7d11f316364b918e0b76a4b4855a9262ce50e5064a3e08f5243256922423e64b2232cd354c63c2ae4784f8b70c930c85b0ebe82c59d18a61c30d8b31cef1a11621623485888519658ad6162408a194a27d490b116b1a4c30b13cc4fa922145a45999644863d690cb2ac4f97208f27e61c59a92214c90f30a531e2fc64b0e19131d3f364f15b4cd))))))
(br 172
(br 190
(br 105
(k 9 15 0xcc94351c51cbf06a4ab332624ab50c9c9812bcd38c08a58cca72604af675770af1ce30c2fd7755c21c5dcbd07589b2f4f31861673cc62d0b05c9ce302c48e484e57b2ad43181272695570ab1815257503ccbd15a9c8cd675770a1b922e650cab33aa395ed78738e5624ce873aea30d7721633a50cf318b17b50c1aabcaae67547068a8e5f82ad670c11ca1725d4ab5dc52c394bab1659c182ab97533abba8e47b3e36615ec58316ab9aa087355732f666d4704e8a38fa5c9ce30cef05c9e25d4c08a199a16617a5586a855a86274ba97273869cb924c5b85d8e730c0c31722bd572b6cd8a1b4e0cd50cc499d0bd5d4ab866b02bb9e60893d4354b90ce9e6668e709b11261aa68f8274ce9393342ad531361462e44e84ea9224c8f9862f6db99f30c2ed570d52e4354ce99a33a624af0e70b395662caf1571cec2a721562ec6d4e0b16baaee17b5dc5d5470cd55c186abb3a2e615e24d8b4e41724e58b11f26c758ce99aa994e0dd66455d470ab1766757519a1eea99ea17e2a64791517606193a2e58b11e59d3930458c2ecf533e33ebb8a38669e64d8eb0ad095354b897504b9ce608cf9564e4b90b1878aae4783b95a334609ea0ad3d4b91f2374bb0609722ac789a21752725c8bd39c55c6884e9ce2ecef30c1ba5d5771861aa1ce5586ab2a1125c92e1568a8bd8ad186674cd0c31ce2ac2acb94e4af50d8f)
(br 133
(k 7 12 0xde99a1422bc659821721866a82fd63334f105c8c13442e4bb0d131c50ca38b6979136ab850d8f58ccd3bc3043045c9aa13a578d139c58c2ecc318e6e86a8b90af16e0d12e4ab32c1764a8af5d46a97215e6089d1ba738659360871de658304cb2bca516f09c94abb81bca52e4c70c70c12dc5cc6a9960a532cab334e5)
(k 9 17 0x55dbf04fb7e39d770eb1e65dd6f19919d5bcc99fe0c139c3dd771e6cf8176cc98163c664375815dc3ad9301dd753ac5dcc49ca3556f0e53341735dce50e532c7382bcb794259cdd4e418e19a57aee1752bd8f0c31772bd6f0284ff39431cf30c30a163c142b78af17abb9d60bb5dce765c13a3045d8af3243acc71aa39d894dc2bc2ee578579ca1e66686e857aee334eb695472dc2cc1ce9c8b998f3941fe7285699aa496ebd82dc9705d98f3fc659ca1ee31c5ecbb3d4312609e615314226418ebb9ca325893c4354cd1771990cf93a63d8915e31263d75182648a399618231e5b99a758c782bca135ebd85f86fd772bd9d1570a9b3ac7ada6e9360688fe25c3cd573045dc7397633239cba9d63dc60c6a9762dc39ceb1865cc2ec2d2609ce332624e52ac30c694ccb52ceaee2ee30d570eb51c2ee618649d612e0ab3746a9761569c9ce0dd304648cd3cdaf2bc0759722bd7730c2ee75a8e1aa3443d4c30d519b1a261aae79b3e0c319abb812e454af19a6a8d13cc2ece747c13e1aa6086a89f334af1a20af3346088a86f597334d505c8dd0d5334f52ec5d4799a22c67898616e30c25c304cd1ba4f9d60ab3040ab4e4dd2bc2dc6087a8b90b72bcd52ec2bcd109d30ce763d4306099619a1a2395891aa39cff0a318ecd8292b79733fcb71630bf5bc674639755cc73831d6f66c2e460aae618354294c70c130d570ff182b78336ab9aa57832c57949302de99a798ce8c98e0aea19a3559d4dd830d50c69a232c6a89b84daae674cd30c182648cd0cd354ff0cb98219a688cb1aa2bcf30af39c17b27ccd0cd0cd304ce9730b939cc34e4354186519a21865d8e70cd1a279a86c78304d50b73341f227ccd28c1822bcc93ac27c334d511519a5784f98239ccb51cef)))
(br 182
(k 9 16 0x2ad8f17aa1834d4347c52464d8f11f05591f5ad49061af62f6186ccb1e156c5a8656842d851b31e2c798b55c6cc558bd39ded16b0c359d0b1ce19a4f8c33c46fc2bcaba1630cc710b0e560d6f10b19339d8b18305d82ec8d17ac19ce9f839d3f27cff0af1ca3c57767462c55d0b18b5ac47c47c3c59d4fd8306cc8d14a7889910a73827d3f062a7e739fe17b6fc27eceb06b7878aeee289f99718331c2ad8f19362c2d6738c33fc32d6f1991b52e5775d418eba8bbb321a6332bb839d1f3c437e15edeb321822ac788af5ed8f50c64c27cbb98e62c78aae31218d18d34d1f18933adeb2e664ba9930629ce3cc5d41167889719ade9862ea7586a49718d334d30d33dd8f54c2bc3acc10ff394bdadecd8674176698f11ce8faee33a3cc2dcdfb1e60c858c198f0e395e2e47faf673a7e0c73cc2e4e7186ab81cebb97e0bd30c5f825cd1186314e7066b7a6985f9ee3663ac4c4bf136314cb63c25c6e8cb9e20ab34ccb99a12e1962e4f139d1f0304cb3ac2f4e55bc33263cd117e31e37e788ce99a698e50c117273aaea9ad20c331631673b1e1bd39c7298b1eebb83ad8f23e67c305770bab1e5dd8b2e463c39d1f3127889898e156b7898855b127fae60e53fc0ab3446286897a7fb3a33a798628739fe1b2c48cb1a65bd1f0e7034d1f54c54ce76759716f0c76241965c8af39c39c9f16f54d571990cc93e0ceb325598b2bdbf0f35bc6a46a59f02359f3446c80f273b7a6285799f3359d0d11b209f304e764cff5dd4b)
(br 198
(br 155
(k 8 12 0x39c39c2eec79ba614a10c31ce3ac39cd51a51a52bce50af3359d16f1810cd63cb7b2ebc82f430c4f9ea3dcd51ba19730ceb13f2d609c986bb85dad654c2ec5c9531774e4c165ce709c95e3347b827cf130c2fc5798f0e72eece9d6d998a1712de6196b0cd2de5acd50ceb065ac33414266b3a6195e06699d5bcc31aa7a84f8f90b199a61b0213a186ce97931e5c4ba9832c662976739de16e0b5875aa6ce878860b3a18f24dd55e43c56339cc518e04e9e261833a789865e8af0bb0bb93e579ce13e3dcf535589)
(br 165
(k 7 10 0xc085c85cb4e17965d5347c33a3cdaf6a4cb9cecc9a639c7759d1e6c5aee578ef0688314bb39d7b34a2f2c49fe1127a8c29ce1ce5789f5dc34cf306a8d35dcc5af20bbb12628ef3fd9f07a9fe1aa3ccef07fb1254cc515365d6f)
(k 9 15 0x30cef3346eade2b60e734ed7b0a0d366cd7b16bb8302bb99731e39daf5ec39c63cbb8b765c5dcd798b34c332bbaf6b3873873b5e63c3c4668eb1eebc839daf5dcc523ed98658d9b1e34e39d1f34c6bc30c638f71af3ac3dc658dd1af3ac973141963fc618eb097304c539c6bc1e26059d0f33344da3e698758116c5a3e5acd32decdb2e32e2de47d6716f66c5bc0d15bd792ce26d9d23ed78d7858c6098a3ace70ff022cc53c4c31ee6a84b9a213672b1e2ce5dc5ddaf0cdb3a6a4b38b3b5ec79a6c4aa618f0bb9e262c8d0ad96763c8595a69862cb39566eb4a2ea5bc61485af61bf3fd8b2ce1155d4366c2ad65bc156d9b163163ac858ceab6cb8d98c29febdb360e50c997269d8b15e3fd7b0d5316b185cace1fe11a5c8b5b16cd9ce0e51aa3cc77b3a6cc33a57a161b362c055b6e5d8cd6cc85b3a18b42c62db36156b1811aa3fcb7b12b486243ac9f31c39d8b069b4e1672b56b1ce5c8ad85cb0a67439c5acaf62c6749b0469ce2f6698699e67a8778ce9e63d4cd35415b2ecd50d11aa778eb0bd31e5ece516b30a2f4bd9ce7fb4a9f847daf1951ca5a4e719d0dd47c73b361821ba7985e85dcc79764e4f534c10e628c10bb30c5a4304dd1a25787a8c315e699ce0bb9e68f99a19a316294e7394ab08f9a22ee0cd2accd847d7730c3356b3d4d30bb075539314f29793045e8d38609764e4d3060ad2193352628d36bc9d39c6a4d385eda91a569ce71ca2f2688cd63cb901a67aaeecf8ce8b90e71721565684a97a6987786bd67116619a23943bc66cc33358f0668f313224cd305c98a34ce747cf107b95e3941425799a14230c5c85c8e51de57b1e0cd3cc5ecd30b93dd1f16b16708f13e2bd7705ecd369458cbd92e66d8f30c69c668c13ccf50971632ec698af18f0bb3d5950bb95e1769fad234a728254d30bb2f234c8d2e4e735543)))
(br 186
(k 9 17 0x30c25c2dc7c89baee16e4f89c8b99372dcc365ca1879a166c85b8c984e4d3b4626ebb976364c5196738c082058f4e42dc9c9b269827257893364e50619de42c3fcb79372d25b8d307fb266286983c8c539c729766a8bc99318f4e41dc1f2c7a72e6885ade608c9854cd318e15e34cd53cc2e26a86a8c769c305371fe778c78ab9724dc2dc5598e54c524ff3945dc61862aa6758272609862dc605530910c531c5a43d461122d28d295e0f2698bb35454ceb10b0d50452bcb710b32c699ca0692bc34cc33459d2b41fe5d8b9a7226ebc8bc87f856cff704989792dc3dd431532ee698fa1825dccb87f9795ed4928e63c9b89baf223eb98c12ee5b8639532ee304d3079a2a0fa5d99350db506a8af2727b8d988f87f65c8a9ce2e65e4eb31425c18f16e8a9a6604f30d32a60ab63cb70c73fce50699e6688c49d65686a863b361aa7f8579ce1372bd7706cb3634a31d773ac3ac244139245772ece71a22721844e8f9364c5089176604a9854d8f4e4d307295632617727cbb35463d3950d9d0509aa1821b33cc66dd53658905d9ce1ce6c8eb0d930c26d470eb54c1ce3fc618c7aa6758bb18e5098a1aa364f906c8c11ee2ecd51a51aa738eb50c1a27f8d39370c11ce7f9b215e1767f87b9726a96f0ff0b19ce9b8c4ade7596e34e1a522c5b84b9726a82edd562ca9860a721811764e9533e4d3734bd0d316e17ebb84e9ce2dea989f07b0d31771ecab0c527c336b796e0c562c2dccba6e738c58d313f2de559f20ab24427ca118e34c27c65a2a2d23e4bb2de6a95e13718e2aca119514654cc52f642c2ad4329417aa18c1063cab50cbb18e1aa6a47c9a67a86a8c7b1626e5b85b9372decb8c5af613e4d90b16f1566284b8d32dea984f84f8af2ac5a42ed953554330cdd)
(br 194
(br 110
(k 7 10 0xc30bb22a5784e8de83156365d37066ad2c582758169d9d1692f631c2bcd51974dc7165442cd286986096e8f93f5ec858c70c1354a10ab18642d8b061b4e19a6044dcbb5aca399f664d311a42d8b26e1766aae6e084e469ae658c34e55af642ca304dd57302ce89bac617336e4e91535469d7b655cd)
(k 9 16 0xf11aa3fc354a4b4e1aa9b85ccb70ef18e14b3bcaf1ee6a8619e206a9ca578a390b2ee5c8c334c51c3257706496e314ff17718e4f8c33ac610624eb0a12347c8c17b4e08b9034c789de3dc8d1732aee09aae685f90b09b2ec3c4b190b30c64ccc8c99634dc665a52dc6642446cb7a694c50f132c34a788d91826987f8788bb326de94b3321e2704551bd0aab48308997b43fc6c8f11ee122698c315ed29aa15611634c1cc52c612bc2bcbb0af244d50bb0e67581325d9aa7f9ca0bb1ee0c2e09aa30442c6a9690991aa5a4c33c47583c475b4a6584d86a8c72dc2725b95e0bb3550b05d9aa7f9ca5685a433ec585adaf0ef5cd992d2609a60c09324e4e718b34c1f2698bb97339c624bba96e08164f110b05d39d8b1feb498a16325c788b99634e4336ca8cab66099315c1216c0862a966c85ac32d9537aab87f83fdaf6542ed3758c3c46bcbb664216ca8ff64c5dcb9b820af184a38f11c36556916952cd51770af34c738ef09b3fc4e50b05da6e5a4b73949d67415a2dc2b4c313e1ca558c21a60d23e427cb92b5792721737d44e44e5376cc55b2a34e52c228bca6e608b99770c79deb48b70c5ad2cb8c5a162162dce50cb04fb4a5a5cf0e51fe9c95e0eb2dc6a86a9de42d3f1821e630c2ac569393c470c52da71966a9a60c3316c783bd393fcbb89ca16b1b3a0ef1aa9b8bdb4e34a31469aee42c0cdb2ece9fe2e6d38ce9974dc799b251c58d8f23e5ccab8a726e6a8c1885ac69cb2a1c14dc2e6c79672ae1572c677a6eca98619b3bc4dcc321634e698619d61563e47109f0eb06394227cef4dc34cab67416b32d7b11f15e698619de27e859aa30b7a16370cc597b26e06aad69f8d306aa3e11f2ad3f5eda717b26e2f6d39821470d53cdc906aa16b886a98230c3cc8593eab84ddbd33e37ac08408910d5235a50c798642d6306053f13755d6b7059d15716363d39734cd))
(k 7 11 0x3c45e4d50c5312a98c19730b3b5ec48b9b36da842878878af639cd50911733c41aa579b25bd8916f3ac5ccb7a72e68798da9792e61573ccb7b4e5bcc59735edcd3549c850c779aa5bcc309c9d6395533345bc2accd136354758c3143214dd))))))
(br 156
(k 8 12 0xb48628669a65e58f3021811ce528bb8618eb314e75a42f27a9a63563dc5a4d319ac0b1ec6858cb4b665bc31abc8334698758cd315975a58f6542f406f24c0ab62c8f63c2745fcbd21cd33d415a4587aace17a7c8bf34d8f2de61866cd7b660fa374568c5056982c4b1e75aea026cd90bd39575624ff0d797f1a65bceb1fe18f3ac698c59571630bd3ac8732ebf8ff6cc17f32c549d626263c0eb58c872aebf9a631e618ff6241a666832ce558c58ce742d7d)
(br 164
(br 163
(k 8 13 0xc08bb98f3ac7faea0cf869b7abe8be83557d34d950c09a6ba9ea0d55f42fa6758134c354cc96f0d35f58506997a1a6648e55d53103659d2fa5f8be9de7fad62622dece97718519aca869b021aa5bd75039d771aa1a6798bc9967aafaab86a8be85a9aa698698c91ba32aba8c095a33433463ccbaa65bd9d3ac1e2d6985274d505b9a65685687baea64869834c72b3a6a97a30a66815e6686a8cd34cf31e20cd674ef1ce0c9162569750bd674eb5f5311750d31560b515a69b8a0f75dcd50a90549a655aeabe9ea1923340b13bcbd99a2f4728d1674695753fd69)
(br 181
(k 9 16 0x1a62d2654d51b230a09d6546548d100b1eb4b3a788dd06e9561de638bb98f0468b5674ef058b3a2b423d8961c654bf3c463d535b40ef614b71691371e25bd8530c3cc3958515334c34c08f61cd53cc34c5b9cabeaee19d30c34c2b4c36b43942c4f30ef30d7d19517f5f43959d2ac1a6beaa6b699a17d2f66686682bccd3543346aafa6986a98e17a1aac28614c48d33559d19f5b42fe6986598961d7d0cf8558c95b4d330a669e20cb09d18e34c234b56745bd7d3540b761db116f30a0c36145b9aace96d18716e30e61afa669de0b69e25f4bd05db3a176be9aa7382ac589aa1362dcad0c719634c15a274b70d32ad851a72de5e5a11531156642aded6259d0c98b72f5750274b734e6a8559e218e22cc98b72f46255365430e34c668c72aca9ada72a621a7332698668d515a7786a8ad5ec6e83dc2f5bd7143bcad0a18ef19934cb4878b0e4e84799a6aafa0d32fe39c63b3234c9d17f19967ded17f17f345bd5f46f45a84e9bd61c5bd856b470d956243742646aafa30ecf8d799f32ac4b4a3023742ec559530b16048b0a18c3b5e5785d9813bd7d1431deb78798ab1ce3bd935d419a2fa6991e18f34c63caf2fe558618b117a2ac5dd7931ca9ada7a87782741364e9766a8469b2ce831ce52b41aa11679af6394162728d92dc0ba619a70c35ec2b4bb3bccd0f10bdb32394bb0d531c1891aad4995394394cd0e539cb70cd2a430c30ccd072ade19abf97608b15e6185798e395873bd7d0d10d50589aa17ac49ca39cbb0ef0ad1892eebe8bd3942444d8ef354c705e96e674d95d40e55cd3f0e534a334890e0afa34a1e630c5997d335e961c1c13bcad33a3c4344c7173177344bb1ce0ab176568bd19a728c38c31732ecd96f43366c8689ca336668334e55f46643357d61d7b5b4ff)
(k 8 14 0x56c355775f4b1863ceb1fe1d66c8c09ea39575073aea312312c78ff674312758dd068b1232e75b0e1d67b8324eb5d57d2a45bd0b030d636545f57705dd573d57f0cab1e1a963d631775f59d05f58f1795fceb0bf9d6c08c09eaba8354abafa669a61576cc32c6186e9d6196728619a22ea10ece9a6c787599206c9366182acc32d42f2c79ea0c75fc5f96f3ad9b0f10c93ac6c8639ca7f8c78c7ac639421c6497f34ccd0bf9d61a27f8cd0ff22c26c3aca509b3fce50cd2fe69a96132c99d63447b8dd03f9d61d6de8dd2b45a8c7875afe698b78698bf9d6d9b120b534d9d0eb0ff26ce50b11020ab64c7297f2ae5686488734ccd5f56d)))
(k 9 16 0x738be9aa1de30c5d4f50c363c5d4b697d39c614ba8c4869b32b6aaeb594b1971971a6ce831e6a8cb152c48304e742c31247cbf197674d35f40c542ccb98939c728ce8b3b1269b1a062b1a738ce9a631a674eb19d1ce23e6990b5f5710c71561912ac6f57f17f55c37a47cbd0cd2feab9e617a2fa7997e1267b84984997a2ace534c21c2f59504db1e5585f57f34c394f716b3cccb0be8be996bf8ce8cb5bc2f464ccb0cb67432d8963ceb0758b5314314bf05598a3fc5f98223e39ed59570588ce902b4855b126458f32c59cd339d6d54c0c98bd355956b43dc3487799a2f4334c1075ade35a6a95332c22a5895315669b3a1ab3ac648758c930409d674ef32c738bf87a8bd67417edf8af34a5685f8739de609a60ef63c2bd9d077ad66584e8698d2304f505c95e739aabe83ac2acd31965a8c115e34c7b9991f26ab3a069b0a568bd1850d53bccd6f4d683359d07799a674d569416f5a4bd654182b48c58ef33e6985c8c12a6758ce8c139c3bc1deb48669f2d59990b939c7b8b48e7694d55f5711811ea2fa758e51ce32615ad29aa33aab855d79059d8134cf92f43ad6f08a97d152698c5196354608e55ac6b47f8ce827457a2a13ac9b5a3265e9aa1aa17a698f51960af34ce75f5695d547)))))
(br 181
(br 162
(br 105
(br 102
(k 9 14 0x2fc588b90bf11e5486195a2f265ca71590a75e46c4ad5942ec4c4438db29c36c8f05491a19e588bc9e621c8b17911215a5ec449de23cc30ad1561624d89b3cc478ab99e458679861732fa61ce529c1622e49b09b30c1f49897929c5e42c66d8fa569deb286796a3b8599b63e82355b5846785488d156388558cf2b467c778bf0b533cd516310f5dcb72cc5b8ab0c308b224ad0ef176408b50d50e25384095219e13f2dce504499e778ce9ba588ee16232e5e4d50dcaf2d89611c132e5e4ad06194e33a598478a72b5651a5490c315211a0cf1864694e2a57b03b98642c29ccf1e60ee5b91219e0893bcc3594bb1360e26e8f323455846af6225470f342c3cc4490e1522246a9862923e4448bd9522f6394b92dc7d1951562c45b9a208108f1f2a39e65a95e16203eab6bf9472347f13621c51caf2ac11a578b514e858a38a39de0fe438bf03f8fa2f60facfa8e579e60af03e95e58c8d5ec4e8fe29d7f15b1976bd8705d95ec78cb8e543cb732c51c61c51caf2fe11e51cad8a767c2ec2ecd107d30e63ca715956c3458d43cab0b90b523463cab0892bc26d5b3cc112b288f0ad27e2a62348f0ad2a47d1a26d85687c8890af23443c9119d2a47d07d28e47859446b4211aac9a236623cb198722c374bb94e5b84d865d5323c5782bc8923454c9d08d1121f22247d29c54c46952618388c311a2442d48908f1663024d91634a5f4a733cf5)
(br 120
(k 8 13 0x588bf96d264548da1521326c8b11a12e4b885486a9625dca90892c46a95e1a915eba97215e172dc832caf0af55d79264292cf8ceb0e1ceb1afebe8fa0991b58d16d1a209a588d517f364136bf9975f4e6b72d096d62d7b4c45f5c12dac08e4ae21cd6e4d2ac21266c9723421bf734b95647d5342b2b094d0b0b9aca8186548459722c2c6b9ab885c8d95b41ea5798f09938ab6af20952645842ac9f936598c315eac9aa344588b695209b2c4578264af2a4264d15e59d2340af5c48d1b907989355c7ab421562da59cb16043d43d5b905d604c31b916d23ca1ae25c85ccab97217f59ccb17f3d459cc3061ace5ecaf05c8af5cc32c67c9355c5fd9d0cf9567aafabc8468bf8b93cc23c6595615e618df97908d132ce8cf98649ab2302156bc8bc98633a5e5590bc9e62f2558c35f424cb1524ad)
(br 93
(br 210
(k 8 14 0x6880f25c89a1ce1865c8a91a2364955341351d11d2d42fc7b96a738e62dabb9722b25245c8d52440e73546ca9a32c9b0cb0b939c8702cd671f24c95e0c13bcc323419e5c9770933bc4d8c32b40631e44a9860c33542bcd91521591e44895a1aa538d12345a810e9f85595e2dc2ee6356723c8d06d91a269321aa2640c359d8d2346d3d42e426456846891354f505c9b624cef026d3f13f2645c81ccb3102579aa2a4e708f04c9ce2dc30c1cc9367c24cb3aae579b23e8548c306191a398ab0a1a926a8810a49aa3e833cc31b224422ca93e4dd)
(k 9 16 0x5c85c8cf3d4ad0c9af22ca33e64c30cc15643057967415a2a44c9ea304b2b1a468634cb9aaa685b87c9866e8e6975664ab83757552419eacb3a2925659565c6656105c84599e1726199565d713021aa6740b71f54319d59d7517533aca8baa9a29a4746eae229a2cefc85690b0b75ec3745d2a5816841366c8ef1cd3e4196186ab9492b41a4f56f41676cc655972f6ed8d3a3a0f569c5b93a13a2355908d42c564bf90b0b533c7295aceaf20bdaf2162e0b7a0f543c7bb324fcab8a484dbb630d7b2359d01f4d9372bd975534c08bc85e48d136ceb261ce11a6ca3ab2b5e1de18d0f92243e4b3b7a32caf1430c10f9235793bd9f0a18225bf2bcc58675dd18d70457af259c5fb3ec7815d975fc67cbf9ee0a730c6e8c68cc98d2dcbf9ea186498db0c32e4354354c694e30465c14e2e899634b90b932ce743c2e4366ccaca1eaad98b15e0b92ac5781ea4c8a736c870254731d315e5993229cb29ce2625bb1a9f821c36c778aecb8468ce95a3268eaf2abae614d2e461995149073a9234ebcb3e6342da73ac6362b2afe19d5e40fab19ea17e2f28796316d5ed65085ac657858867af6162cf97530264c33c579caa4aee2da10f1325c8c319f2bce707cb3e6e86e86657732e63467bb61a9634cb97967cf50679ea7b8b28f51bf2bc2bdaf0e767c5faf6b38778db0eeaf2332cbae616d2e4e70af42c11e30c8916a678cb86f5c9684ca8f797766411e5c8cf64dc155d7d))
(br 138
(k 8 15 0xd10bc9361f4a18b9ace23cc79722f24d9260cf26d491966a8568af0791965a8b106dafe688a3831aa19795ccc09261aa584568c9af2b285583e9aa6597208d08f2b565304ef1b217f27e5c8bc95a172564bcaca28e17229d87049ae6cf95e0b92f2778af32c2d4588c995aa48438ac833c936645ed795944c4b39966083e8af18f1875fc5794e17947414e579cd5343426054d2c2b697205788f534b925423c579860a923c678a187d2bc9b364f304c8bf95ebb859ac2186608a98c12544e80fa4c95e1326089d2c43444c96a0b30c129d1d04c96657827e4c96627e5a8af1624d81bf2cece97d264b316e1b91e4b51492c47d3542d430ca70d11525785792a0fa598598a912a2bc1329f96a4d9b2738548659361366c8538a92bc0ad6059d52426ccf18730cdd)
(br 57
(br 210
(k 9 14 0x1f22aebb8ad16161d0b2bc7b83e4be8bf55cc9a8e05cace08f2e55724c3746756d59d612e47bdc161ca38704d90d90a73ccb91c13757738635e68cc38bcb3a5cc24d6755caf6fc2ce4986c98636c24c8d0bc97729c39c2e46345cace49b7e31633abc86c97759d47039c7d3543546584c9666ca16578498579e62ac6d8e71723f84a85c93236c6187a90e0ee50cc98abb464983eb2a3721b23e4af09328e738499473d464c4daae30ea491a47b3e1821ea5685b9ba2d42c25958716528ebd98b04d9ce3d457b1a4686856d19959429ad4b1a0f531a4c8ad1bac0b820d14746a8dd654594c6859d655b43167bae607d535811671611f46342658b534e71432ce3027b95a11a11ab69ea5ca7e1721721724c9ce0d1234f50b90f515e4c891354234a906a8992da2f2469ce56cb50b71526e85b8c31ba36cad43cceb86684e49bf0d959421ee197b5e4132e1b1a099635731c31650a395ed78fa352c586c8b959c302cfaf27986a83e8ad34439c9936c5946885c9aa1366c9ee167684ad9ba2f237eb38b3ab62925e5653d57f)
(k 9 15 0x2ce524ad94767c2b6685875fc33a62cd0aea6553f0f93721eab98539ce1cea4a1e09fb1ab98c5b5e31a5ed7f0bb94767c5f8aba1e63467d7f19f5ec5fd635f5c905697d42cb680d92d5af51c30e7287c8d92d5bf0db12668835872a625397e30e55c61c59cb91ca33adc98d5942c2c396d39c56c5956d5cd3f0b705a8b939c7f0b3b66498c59b329c0b53d49337e15a7287a972b68ab9872ceada1ec982b58d1ba0cfa3a30cbbb821ad2d4534b69722da6c995332b283e46ea7e858172c5b665fda161c30e187264e52bc1675ecaf30e5c8df9671ee42c62d4767c2cae082e57756c3dce0b163425956d43d7d1c71a32e53f2aedf98718d17ecf86353f2bc5e50f18d5fc6b43651d2fa3626758d0e51a2a684e98d0579f2549ba0af3947a95ae08c3a165b5731672ca13f3943f97f6fc3e432cb117f594f717f14d2e4ca8ce9caa387297f23abc85793f0e51bf3cc5fce71fd7b0d687ca9aa385a8ad18b5f4a6acae082bcd91ca08f7345f43654d1f4b915a3750b6bd81))
(k 9 18 0xb29364c8bc82585990e26c618a395e4c862c4d9262166181749315c7049d07a89b5b426d1d0f5274993e45e4712d40ca3683287d3e45687293a5881f45796215e4a85795a2fe394990bbafe7a84999530cd102748f3d424c4e8fa13a4d82cc7d0b526c2fcc3264594274b509d5ecaf0c3254d90132e68870ca858f513104c9f27a94d7049d062d4d2fa8584c867d472caa6b823e823c594658bb9ee3ea9a29a4cb4a1de23cd29672f24c4ad14d2c259d7b03a8c59322e82c49316529c1fc990a72bc7b8fa2f2724ad5b4b90dc8ba96d36458cf56844fc8799f37221e59ccb6c456cd08618e761ccfae619f5b4c39b232d4d32a1ce1722d465b0e18d43cf51671963d59f2c61eabdafa13f59ccb9632f62b651c67b3ebab5232a5f45f4c3b42a48638674e71ea2ce6c94967c2e66e58d056b1ace9b10f567d0f18f33ebdaf21713742dab899d3e430456cf516d67415e6ea9ad4807d2bc4d8c35c54d33a0d4b2ea69a1132b69b215b3d417359cf533acf83d4ad182675571b92aebdaf221e32e30cbcada342bea92d282654933a5340d95b54d0cea9251cb8afa15a6c4ceaf2cf83747aa1ec68b89b917d2f2a4af634a292be97133a65447443cad2fabcaae31634ab68a68996353f0dd2fa1ba6790b1711796e59758dc90d11ba32c4983e89d15a5c8f50b93645c46586e4b95e42f2569ea2f26c856cf52c6c691a1792354905395b43c2f287b7e6bc3646597ea98ab9491b215a5a99ec98558a709d1ba8582acaf51c2b4b90c333c172738f51b2186498bdaf210ea3b4e1321bc2bcb707d0de4d87790f24ccb07d11e12a5c96d15a13621cdd1743e4ad91d030c5d3e44cb3a1f25e56d0f52b4b5604a9))))))
(br 161
(k 9 16 0x32e30daf0c31cec3897830ccd0b6b1e674f133c172738738f133dbf0e729c0ab3366183f9cedf8df86759b63c564dc9a55dccf12f0f31cec394ec6839d670f163cdf8156dfb36cfaf20469e2678cd0e70e735e67986cbaf631e2bc5dc5dd8f2ee7a92f0af63c7798655830d6716719ecb8254c336e186cba5e18666457b1e738bbac60be9ce69c0cf5d59d1592eac7af6d0815eb199e15e19c2bd630fe73b2ed7825ecb863da12ad7b067b2e19ebd8ab6bd9f2e65d85f4f50cf2c233ad78ce956578b0b0e17d6bc33ebe9562fa728d78f317d61c674be86ab0e778d11ba2fa6782ad7d30e7295ea4833a654bab5e418b0b0e6cade16e2926884746a956578cd18d0b30634732ac578a718d2cda5152609ce1732bc634cd18b0bd85caea3eb5e2b22646cb1a1526e9ce5d8598d095e0bd95ed08bd96e6c85b9ba156688d098f2e666822a459aa1662bcd90c13442cc5b8af3358d0af1b2b79e616363463c635732ec2dad2987684b79b69f87a87a9aa2bc3446347339c63c5796f07a9e239457b3e678cd0a914e6340893748b33c172738f50e72bcd50f50892bcd11de5d8679490cf5d4c386795e3442e4634d119a0c39e2634b79160e6578c6846ab25d9aa7a867cbb1bf61c3456f19a778334730f50cf16e4594913a304579766e86e8304dd2ece70f10c69423bd8f0cb99ea48162678a915e7896f19a1e22bc669aa7a8669ba054b2e789ceb19868783ccd109789f83e89d4bc851e231ab79666c808b1b2b99723046e9e61b25b95e0af05796e6a8578caa9268a1e2ee2c465cc69aa375732ec524598688b39ea2faa497667866d3f2de1662e458ca496e29277b0e16e22a9fae631a3bcbb36cf7)
(br 182
(br 185
(k 7 14 0x1651bf4fc18765d4d10f56c6b443c9fb6e75ce5b0e1cac9aca31e6dd8d09965d9914d0669ad1ca44b32e486a4a91813324c89f961594d90cd0cd4fc7b8bb10f30c65c665652bcf96746047c87b90b0c9aca334ef664635c910f3666dc31dad2e21c95c5b165d8b06d9f232e3e4e50e566531)
(br 190
(k 8 15 0x18159c4bcc3b3a2cecb81ceb1b8e316ab87bb02675c91650e53023d49905799a112688334ad39415a589bace8162ce8ce99a4482ecb10398da4caca608668b39312b4b966433c578b19870f308b30d57334294374a90af1ca58ccd0659325a866982878395811ba7b84d8cd162ce8c3132cc8f70cd30464ce50cd2cc6844cac65d9f21ca1ca4c4ad0bd9933947bb3a3323dc2ec72af619ac399359454c1caceb26cba920cd0c130d9919d2920cd54cd1a1e0b298687976db868c79b3acf887b8619937aa4833acb8a48ee9cebbb3287b260c11e53961ce70dc96757f58c6846f477d633163cdb118b18b3cda5066b3ecc8668e519f33c67cbf386ce861b2e09b43c2e4ef0e733c2b4668cb2fd9355d79)
(k 9 14 0x55c36c43ccb30437ace8c10c115766579199182b397625e6383d55b4fc3dc43d790bc9f2ab868a7e21e664374c719d0dd59d3f64c17ec983747b97e7c8e762c9306caca65cbc8e1ace1ce1ce3323bc8b0dd2bdc319937a5faae31c342c587a9650dd2bdf306e95e305e10b2c021f2ce9616650f30c1521accf1570bd96533d670d0af62aecfaf2578ab98e1651ce688dd1b62bc63a7e1ba36436c33c7c8af70c5fb7e316d685faee594f73cc594788cd1b60f11e6bd86c9ce5786d8df9cec981362357b32615e5c9ce5d86c98e0609b6558d93dcb30c79961a163c305bf3cc6188f0c32fc19639c292788bfb866796606cb7ebd8b3836567316ab8b533cf30a9216152b399737e55cc32bc6fc67c594cf2ae4bc55dbf64cc706daa65ece18cf97b19d15e605c32cc18f2f6b29812e4ab86d9362ee6c86c8f12bcf33dc3263264d9960e5132c99b60db2ac5f8cf18ea98e18af0e70f13446e91665cc343d9b02e5812ae166a4b7e362664db1ee394664b919a3e4b30334b36c5495943b6cc9a965c2cc5843e459b623162cd9959433a4d8c756c31c32d0f65d930f731a21e31ec698656dc31710c795e0cc9b263b3a172c086ca9233aab86c9eedf833aa4afe33a6c4c0b822fe704991c11b21a5302e09320772c4cd664664664c715e3327b9721c13642bccd3e5650d91ee3263dd9919d1eed48d499931d5b3cc664d486ed9767419a2cc3959d6656558d87)))
(br 133
(k 9 18 0xb998f3345496f11e162284284d917b394548b519d0b9334c133c304e714e0d79167982f22d8bf3cc2fcc37cc1967886c9663161966956129279b86196584e51791790c7af2669495d579584a48c796f674334b3364f3035eb0986669de17e31e459866a8619961e6668458f333c65c2b5492ccf106f08b1e2679ca2c265c3cd7939d7b0f3186386b7b0e07897330cd91ca0d55cc22c6199a7787899e116738788d91864986a85c86c9963e8eb87d2e6669e6ab817e778b79cabc8e717916f0cd5e4e508d16278819a7285a9e24199e2ca32c21cb50cd2dc609de2fc534364459e2195334bb9de6183647339daf0cd0c365c3356161d632bc1e23bc70ccf5e4b39970374788584cd182779864185f4af39c5faf619a62c6186c83547339c6595eb985997364c2c26185d4c36bc5fade177594c59610988ef11e41b2e32a2fd6f1dd0cd0cd3bc6c8669ca39dcd0ef4744bc77826c284cd20c5a8ad33c33cc308d39d9d5e415234670c355af774594bf5e4304c59af39d7d58cbb0c115e3341666c86683023e8cd584584b3364af0d91826e9e633a15e728564731722a4c108b1656bca482bd61674b398b364e7039cb31ccb19b61b62ca62cc681bab398b6959316558ce72ed3f0b1b0e186b982eecd857aae1962bd6f3cc292798992fcc38799935ccd50c3ade2bc1bc8f1666c85094d292163564cd0c30a9b3a584186e6972a69b21792922a4c31792645c95a33cf11b637454c4bc64c3c49b4fc578c996622d9b0b2a5e2bd732c60c5ac65c8b19b22cd87394c7)
(br 119
(br 121
(k 7 11 0x608cd0c1165334cf0608cd33cc3022c9b17e6684596a9f851c675572de5f51516f5ec5ec6bc5f9875bc2249f96f2f6a399a1472debc83356f17b51c7d32caf0bfb4a152c38cd24cab8c31493546789f99a32ddb06585b30ee0ade19a2923353f0cd55c316e09875bc5bcb919e458c685589335452449a3a5943fcb7b2a2e42b4cf64cc7)
(br 97
(k 9 16 0x15b3042b6c799a19a678be9755bc0874dc65cd78bf30ee98372a4b82e1ade2ee137334655791825856f0bc99a53819a3ea6ecbaf657833cc10678ae63ccd0d78345371ceca98765caf1955bd631572e60cf2de68d37066aaed797316f67c8b06a80faca9a2458b98b53354908b2e5870594cd65c334a68a90cd4dccf2deb198e0cc89d334548c116a32c29caf70c32a498b90c119a2a41060ce5099a2d4548cb65439c6594d2e4654af0cb15249b2eb18ab8bc9a21e20ae254638cb1e4ad13a2d4578b935432c589a21a254b2e0d55bc6b05ab2e1593c4d524c8b43c2ea7a87c8c1594a4818258489334af0f51972c25e565179344584568d1524149334335774dc5595ebd83048d29a739730cd0cd1822bc7391a15e688b097565439cb943c36c0448af5959d334334ad172cc97517d08d334c11991825d4be9733441e49b88b0568cd4dcbe9822faba99e09d2e4609ceab8678b09720cf6bc2eacab2e418ca8ca99a15733423cc696f2345699733c19eab8e72e53758cbb)
(k 9 17 0xd125e3fc1ee6a95614a22c2ec43cb70e5294558fa1ee43ca132c55c9f85d853a7e668688e19722ecf7179304db19716e36c51d3f0cb1972ed570a9087ade55813639d9743ccb19e066a7e304b71961ea558e702acd117cdb08d15a1166699e19719e4d9ca2c27f97616e15a678cb15663b264185ccd10b90b50d52e4679562fc086439566a8d11b6ed8c5b0e7b9571db43c2ac67d0f30e1733553f2ae4582d4d51a216a13661c16e4db2e658db43c32d5764c67c3266a9366385c8e51160f55cc678e52d46ccd11372e6c59761161566885d99d2f2b984598e57926068b2a294728528b50cd3448d3fc6bc5bc394688af65d372dc7385d8ff07f21c2f23196e5bc20c4582dc3fd9520daf04596ec3b2e07f0b526d0f0a50fa5f4bb39ccb08b0cd15a19a4682354903499a5f5790c72de55d3705948d55cbf0469425f4e722c5f45688d344bb33c1794dcd11ce1ce17d5e50f0cbb3ac39964985c8ad1a22a416e3450f3342b4c10cd093344bb36d63)))
(br 189
(k 9 17 0x334cf1ba2fc7285f8cf234548ab13f2dc26c3642bc2bdaf0a12fc8d3fc1ca9b87fb5e5b83659d1ba5f40fa3549b1722fc5fcdd32ed78cc88eaf2634cb8bc982509ce13705791611a41b5e35825e41af216a634235794dca117d4c4cf58cbb05db5e1976bcb71610f72dd870f13fc33a9787f2fe738bc93133c1fc5f84c84699e08d33d8f25e0fe5b9765bc35e679972bc8332c19a2a4cf06099e738738a914d13a334334132bc9712a48d0f55bcd916f16f2dcdd05bca118d2a48d19a2b4689e257833cf51e21a215e15a674cf3d422c634ce9673d4d923459c4dc9b15e6e81ba3b8b94bc5386e8339fe4d822cdd2bc19d234a69420eeb399e738284c11e215e688c696329a5d4d92a46bc1cce71af4dc7f8738af4bcb796e5d986177068b5eb199e1ca7f8234cf14909b14a679ca9b87f8608b51165f8b18bf182548cf39c3c45fc354409760d51f4f10f12d47286a972738a699e102668116c69ce1ceac9765bcd5022c265672ecd53c42922e4f116a678738ac99e19e1321f4e72ece50cf16330e30cf50ac8fa7299a4682b4d11ce10229a528c319e6c952578395370df8ce9930996348d1b25d8469a215e2dca70d11b2a39ce9f811a7899e1ea2dcd10bf13616e2fc9919e6c9ee598678c313119a2625385396659c2fe53af208b17931a5948d19d3c567039c8b15ab395208d3c456a622fe59cb333c2cab38deaf22fece97d51caf02fc374674d91f459bc257ade1a216559d470594d11fc579660d52bc304668d92cc5fade9f86782387d2bc59cbf0b79165b8a48dd2ac2bcb30b715e3545fccb1ba33c9b3dcf3)
(k 9 16 0x654d930c3e4cf58c30ce70c31ce2de32caf0738d930c5e4cb58c8b0e732636c6786dac62c634433a7899e36cc343c30c4c89319e32c6c854ccb36c6e98e1ba1733265257d04eb3a2b460af232619e618bcae6abb7a0d919e619932deba8d087fae21fe1ce67b5e35e634365796e5632ec0c312f19e4584995e304f501fc459fe2bd873ccc70cd1ba023cd92bcf37841861ba579e6c38bb5bc0b295e7c9aa3042e46a8458af23424cc129a7383e88b0c715e61857942112609ba87826cdb0dd17336cf50c12cc31a2ca8e9821aa5d84d8af374e70d119d0fe2ca6899a0fa22c609ba29219a438ff2a45a83fcd131c0fa6e95e79a7e17927e17e43c9f9872ced99260cf26dc30559aa10e6da3a509aa1b2468f506a8fa5c83c95a1b2608659a219d4fcdb1cc2b47a8c718232c234579a25d8438af19d31a399bab986084d97f2de6c8cf0398fa1b2bb83991a688294d93741f44783e9ba579e67b8b982ea7a916b78418b995e26c1b639cbb30d0f06957322d8703043fcb79ca5d8608db0c732d0f20c43c93166c98374c3b3a1991651b62cce532a2ca2ead3b5acea6e1aa39473a620bb39443c43ccd0db26ece98d6e473af20b79067286a8cf3d45c4dd0658d91ea1b2394af20c63c618cf374bb07f186738659ee1963dcb36bd6365cb7)))))))
(br 164
(br 127
(br 159
(k 8 15 0x31c6741831ccb731ce50c72f4648cd0ad14e1b25086886a8e5142b9826c5bb06738e61a90e73beb68d29ce34a7296e36e778cd2dab28b6b4ec19065d8398779732ec26c28454ae6639b60b28779ca655af137284354e70c1942af8afad25d8c758c17b1fcb70509b2324af0578ad1f420c22cb71b6478bd9422accd07306a8cd2b42a4a116e3e81de5099a458ca87d344c73cc14222cca8459762be6382ec8d33431cb73543c43c5950f117b234cd176688584bb36c60c2ec4d8d119abd8a6abe0a5132638d48cd2ed6d0399833022646696f31cb7394b3)
(br 99
(k 8 13 0x10648c65cbf9de624b6819abcb2a0cd1ca36dd3196c284589923eb6abe19a3d4d51c13655f17d0bab123649b3c423e78ada0539e6409532a42a65485094e6d811d2847306b0731fcd1116798599aa5b816c5096e2c415c990d557c6d83f95609930639839aca17d6942948b14d264b68bd48c65d5326ce515b1360fe29cf315b30c2143348b59414e7984d986cb865b06186b19dec38798ba88e9e63643d5876942b2599970732ace517530a5f4a9050aea1b25b830cb727472b1235a1b661d7d0c4afa72abe38269c19e1dda730e61822cf3594106d396560c3cc20ccd32c30d633bd6f)
(k 9 14 0x2fa32c19a284f32dc33a798f11cac4861c8b0c374c3cdc308960cef0d91973c45b8c38f132c334b7832e478861acb7986778bf88fb0eb68738c3ada59ac616f06f2a4c31962da30e48c61da52de3e88e8951bd234a13cc3442143993604599e428d12cce5061d4d61414261d4d17ad29950989812846048b352092cab3a0c197a0b32f5976a4508ad183535750df9165e56d0619de39c658ca9a21aa72826cbd12a67afa78822c8d0b78a73c4509862fc2fccb011cc31f4235792462465088b3bc55832c234891f4234a118722c558bf3cccd5ec15677835ece82f8af2acef0419de1067296ec18b31831caaf814e3549b3945b873872a6e578db9af26e3457506a91a1aa07d2bc9b39c9919a344678af94e1165f9ca1ce5487f2cc12a6a86a87f1fc5783f962678d51624d9160fa284b70b73441b24d86896e4c9ca0fe1aa5384d95e5e4f148c116274ef0669de57877aea3641decc88b1795d40fa5488d1122b4af3c411a4bc8b2ea254e730d7b08b1a23646d8458a139c099159344509cacb8509ce5b8678d91af2dc2dce70af3946cc3442bccd1b21162bcf16745f91a19a344142729b23faf632a13a39466b0aaf85a54d08d594ca83f91e16e2de4586bcd11ca3e84e82bc7d234cd1af32e11a19a728af4dc8f6742dc3945b96213a2c45699abc8428b10851623e899034962619427787288f872b921ca3357957d6d58cbb)))
(br 122
(br 89
(k 7 10 0x1aa2de08b5b4f10c39aa668c38cd5f4af0d50d991a1ce4db325f433d6f2ec36408d2f4f134454c5dd6f1566d9ee1aa2be6c84e84889d3340de4e9b25b86889b5b45498e0a71763342ec993545d44d8d3aee788ab2b4cf67cc98a3b021aa136cbb0e33ebaafa19ea985b8cf31cd3)
(br 161
(k 7 12 0xab5ecc38698cc976ca96f0714d31aacf85799e7885799a32e6f4bb19719f51cd35ec176bd9ee1772ec5a8cd1ee0559aacc95eb78c48d51e269434c5699ac3afa0bc956cc8679e254c2bc7bafa33615e67d7b1eea38878b18d30679e287bbe186978beb0ecb89785d8224dd33cab30eb7aea15668461d832fa54d6d)
(br 152
(k 7 11 0x3547893a6f41022c4d5362668244d51621a656989664b78658db0429aa63851d810d52ec3bc9fb2669a3a0c717634cd50f11aa568d38bd8348a962465cd33c4bd2deba836d6f0c72de66869aa6b285d50f0d52ea18677ade0f11766aaf63666559719f51cc4aea60465d7b34c65cc0856af60d318ecb9475d5bd0312548f165cd09a609d31c789aa0b1354cd61d7d)
(k 9 15 0x9969434ccc98735461c6656f32ec48c485593f1b30bb2ad990ab34c2dec4b0ed2a3a17d354d88c1b12ca834c664cd2b45a4654b1bda6a858ccd0cd5ecc98bbaded885696f16f6c4334ac9aad285d96f37a1ee5bd87625650c709b61c5d8c3aca51c2ec5f4af18ec184d84e9a634826cf718e978c3ade039b06073354af3dc63cbb21e0ef2ed650ef5bc2ecd32ad7506b5831ad5bd750d3175312c085d9935dd7d058aea1869788eb0ecb82f57521e55cc98ab9935f4c08cb8cbafa33e30d8361c66b2a10f27e668559765bd650f13425f461d655b413a58cc3b5a32e1766249d1765b8978bb18361cef14734dad034cf1152cb85d8a960cb797aba82ac619aa2d4d899a34a187156d28d360430ed296f6243658547433461da53263260c361d633bc61cd29a61a52ac186559de5d85d96f625650779752ec5d50f17531c2de5595e1755dc2555734c16aba8c1a46cf855d470ad12f5d597157625bd069b921a6624950d32acf70ba8bb9aae08cfb2e1a654d8934ac3afad791e36217d18eabb121b233e1aaab8990c35bcbb064da116f204ef16e638588ad43d9918906a8cd5ec568992ae2fab7b3257865d8534a624bd8d2ada0933bd7d063b025ecb796e1e230a326cc9aa16935467afa4d9ee3863bacc88e9896542dcc2b5a19a1aa5daca2beb6ac615a10f3c4bd16337a1025e96e34a2dc15a87b36b686386a95a7786396f2a57509d2ea17a2a46049915aa984c8ad66423ac99aa15a2f4f11a533e33c35599054b12de85a8a95a57d0d52a65f4cd34d79))))
(br 142
(br 123
(k 8 15 0x9d08515a54862458c6396e3e8d2ada26cbd18735e27e27ebfb4a2ecc98bf8e6246c3b4a2ec4bd9327e16ab196f2dc2465b8b199605395e91976bd8c99732c62f224616eb1b3a4296f3bcd507d16911e28ebf85b8cbb52196c9b320bf16eccaf26a861458d793543544797ad387799f2fe28ed7ac215a5fc5faa611e0fa2b4ef1a51766aafa698274d316e15e1b62c664cb3624bda6e0d31362dc9966417e39861c732dcd507354c2a415e7996e2cd6f3642fc5d8d30d318e2aca90ab0d926c22c732dc578658649892a44d8b72842345f4bd848b124d8558b734c31c2acaf1760b75ec61d6d2144fcd31890911a62dcd519219255b4ace83dac495310ace9812da694be94d2a4624be82dcd5694a11f4dd)
(k 9 14 0x2141f5770478ad95abe8be855b26638ad993584d315e04d96a19324cb118669834d1509914261824d6964c5a46557958cc70658ab454af031d6930d6f3543263096f0618ab31c31d9545431c5bcab2d4654b78c72a4156cc8bfafa11eb09a61772faca96107d31cbb34422c6185bccc97d13a618cb2bc08d2c5371432c630d6f2ec20c2bc4596330c64c26d631869198e0873546d8c334c31c578b18d323c58cb7a86b099a09b9a2584af1612f44fc2ccaf3544e8a908b0a916e332454d52bcd906e977077040b322d56926cd527e5ec2dcc318958cdd0490ceac66e9362c6bb84d9aa9b8264d52aebe9612ec12a2ca4a8b34556117f5f4d113a0c25fca917d2c25a80fac9839932598cb0992ec31206f32c996742ee584813123e96a2442ec953542ecd38b2ac25e9a673816622ccd1562fc5e8559bab786c96f3541aa5785796f36432c5799aab8bb86699915e15ed785797e57d57197077ad25795f34ab781cca92be2dc6185495e0af142669773bd8731c4dc2bcdd1b6344334d509b16f2bcd91831aa1cc354af1b615e6c8399a263a7e31e2fa65cb0af6326c08cc8669aa54d57063b322b66aa7e0c71aad09612a634a2a57d1a55942a5971d304db82ad99764c2fc56c8f15e1a22d47f3358734cf3))
(br 152
(br 120
(k 9 15 0xba97624613631ccb394bd19232a17531c57b3a5341e6bd8c75f415ebe8ce94d2fa4d8a691a5d9aa2fa668ba82f57564c6245d4c909d3557d0cbb265682bd6d2fa668675932fabc9a63245f8e70a132c48ccf0cb33417e32d7b19a19a32d875f4af065936192334ab43c17a658cd1ce5d8cb86a8fa14a2ac6499a0e526cbd0a92b4c70b6b2633e5684e99317c2ac2acd50ad324cd1971aa274324cd2f2be9a65382c64d9ce29a2945ec10abd95e12326c32d632fa8797a33a5f56f33c19748c6597a1565698e11510e26d9d14335a67456aea53431d7d17b11a2b461d4d2fa5bcaf35418726c5597a1362ac9d09b2a4244ad34c674c2861467af630a69b720beb0ecba9a1aa534b7ab23925e45ed595b4cd22c354ba82358961419631d895b42f432d6d1aaca9b90ba99e31c668d55f4136638578cd3bc334cf0cf5b4c92d40a117a2fa5a86493a29a4695e1222f45f4b531c2ea5f56911a5d9aa021e8a8c76756310f04da1e458c75d45797a17a5b4b533c3321de5bccbb72c2877afa5b46499a0c38a93bd972ae2fa61d5f34cc3)
(k 8 15 0x5e97d61c61ccd32669869aae19a6653f15e13a18e2f632eba98730210ec99a6be96f18717b0c361c9d058a9a698a6879b4e30cc7031cb12b2ce8856642c6b28ceb0a5f4614b297d18e61ade669de1de0cb2bc618bd98715730e459e61de9f99a17d334b50cd19342c19666996cc99ab198769d9d061a2a3347d06199ab7861c619933357d0be99aa69de36cc7061cd49de09d3bd934542fc578cf03b94e2bc33c539627799a698bb3542bca985e9aa3262a62a4bd1935f4d302f57516a6a86aafa5d9ce11534c0a72c4d333464c668d50732c45b469aee638c390f27e5ec19a6a9a65580b1615cd0b10669de1a62ed7b614ac88ab12ce87759d1156257517530aa69aae18459b115a6242bc34cb11220c2af6dc9892acacb3a654ba8df9a15b414ab68b69b62c4c766465cd08d08b161433c2c6658bb3bc326bb8c48bb58c58caf2dc33d4367450cceaeab7833c61d7f34c64c58d6d1a66396f54ce5))
(br 102
(k 9 18 0x6183c426cd52c2bd878aae1855ed6f3ccaf05f4f30be9e6bd95ea186559f06ab32ab9930649e2c09870cf1e2bd9a61932f65b814e48b721aa225a10af2c42f6558b7344d3069afaa19ca0c331c5bc61cf32bc15e79aae0c726c6db2632e0fa7985bc5389b8d65798730d7b169061aaeb99931ca2de23c30cb72bca197611e1a767c29d870cf186bd9aa30a186be9e22cab09a6778c385dcef55c394db1e615e16532e33ac19de36d870f3332ab86fcf34fc2dc5f4a515733c5e8db394c709f89fa3ecc8c71a617769c61cb12fa1a4e52ac30e3949fb7e27e32ac3b3a37e2f630e69879a7e3959d59417672879a7e8fac218631c31ce51a6a98588fa834c8117d2f661cb165c2bc61c9fb0615a69992ce89fa861e611667a3e33abc9e2b6830a6aa461a6b286796d54c48c26c5088d33cb108b1a72c415e589a25b865cc73062be589371375dc4dcb791a5d831d651792c4cb2dc2c431cc1a466a8870d31651a726e5848b2eccf0cf2ca142664c713a199594c29954dc324348a135460c112c1b3ab0986778d91533741de30d9d29a176c296d02ecad1867786a9a65b56536c57c6582cc8d30c2de6198319e162bc9de34c674c28b499d65d4d0ceb065e56d3c5630d296d66c5b5772a61562b56504d9de1de6a89195e32655cbdaee059112468ce9aa7286a99d2f2698b6aa61a52f67296f594a70d2ac254c332558f30d32c66d8639de5856517b3545941e69f8ef3559519b0b79631e65b8b783324d96e36d633bd6516534d9d1611a53c4674d55347d0cf1de1662ae91b7e13f3bcb796e1aa558b79e61934fc2bd7b13755cb7b3618f66415679a7e1e6b7aca1a65b55322c43c2bc698ccac215e34cd5156bd84ddbd16d665570ca9792ca778cb8c797732e2ee67833d99234ef286ceac61995956f30d59)
(k 9 17 0x56a161ca142214dd2ac34a9f8abb3a3dccf8c2ac6176166a6af631e2dcbcaea30a10a34cdd0459ba5d83ca2acc9aa0bd9432f4cdaea0e550d9d0dfb7a31223485b3ae1860d9d302a682947d0bb23466c5dd232f456ada0a55b456b327888f8216d7ac6c18615bf4fc6957b0bd1a55ed655842c673819d58cab976739811793c5890e51aa344ef4dc30635e7b860ce19ca85842d633bc79b3a0ab5d4dd5bc60434d7b15355c156778dd19734c54c399b22a50f15f0d13bcc0877aea2fa6fd571ba63855c8f18e21e5ecab2ec61c0beb32ab90f1955d597091b2ec3b3a2f6c1855d895e4f10af0579aa778584af3642bca91892c23bd0f09d0cf54cd30d119e2a4c70af5bc5bc639371ce3646a89b9ba5d8c3865cbd037acba1e5eb66ba843c10b5d4bd6bc7d30a18943d79654372cb8ba9531b95a5a918913ac082750f07d2f42f4a177c2757709b0d92750f65c33cc798760d95065b2e60cb791ace8c295a0bab7acba9a1bd5e56d3c5631610a99a22b42c28a97a6985e9372ec1769b8699566e855cd33542dc778af21e19239cd32742f6354a9a2a13755cb197b21ec08bb3643bcc098e1de18e2ec6caea3756f0cbaea09b13a6650f16d29a578558c797643d755ec5d4c716d0cab2eba99955c5ecab9a62be1af65c699435d4c28ce8ce9856549d18553456ac65bcf1564c3))))))
(br 166
(br 97
(k 9 17 0x2ee31e066b1eb0a3a1a563d5918f18f3fc564f15b463c5858367c635775ec35411ad09e25f5570cf1de191372322d78c8ad2ef8dc96d2cee197d2bc62c6443558b2bc1f2b68cd54c39cbb0af5f5570c595e19a7797d31c3c4ac9573022fabb86c8c09593c4365575b50f6f42fad08c597d65c4c5712b61e21ce5d83c597176c79650f155d7b1811e21f2b68116789721e2638614f11766aab287aea0cd5a4b08d90d92a62d2578f155c2bc604b4abe022c932e4d119a778db1ba19a2e4b69e254cc706046c97231cbe8f15b4a985ca6287b0e1ce18b1fe5846aad233c65c678dd1aa4599a2a66c818a738db13a549610b8972584d916119e668b6aa6878234ef1615a43fccf0db2e46a8d91ba050b4e5c8628b92745c58b2fa18a7f9ce5d8152688b915733c33cb4965334ef1b236cc71910bb1af43d8f19131c644b6b0e67431e54cb4b3a1852e58719157d8d05f4cf316ab8658e72ae5c8b699d63c31d871915a5a10738d92841cec79162d20a939cb90564a122c22cc513667a1e0a12a62a45c9b2638dc90f2d239c675872bd973c5630b09de17254d8709d15b16562cd518e17215b3bc772d2be83e58119aa98ba8cd13a2a4f155c4546fc6b3bc224f962c316798e61e62b23243bc325775a58b23c176c58cf2ac55cc08ab0ee2ae65d6919ebe8df8f331c2b23e58d2d2b08335692b21de468cf3c45a5652bc61ccf90f06059f57c67cb18578b49a167d8b63c18a4c4b90d518a8a85ccb92a5870bb2fa2a5573bc5b45a5591576044c4c0b0e30255d633c41ccdd24c5ecab85faa623426c5397212a678458a18c52e42f661dbf5b4565673c4d91690a92b22b2255693440d22ec1f45649d3c5971432ce4c58d0cf176b297208d13a1764a9652e45b5533645c4c09871690399724a9710b911ec3b1615230ec595618d604b18c6af6b08ac9691721165487515959cf118d54c54c55961594c539cd3)
(br 76
(k 9 15 0x1656442da594be9763c5b11911b934eb2b020e55f5a108fb222c2216c8b023425858508fb02be8a18658e747c62adae4836c73981794628c08c53e4645b96341567287b8bd9ce30ac58d298d674d50ef1ee638604e50d11cac6872b3a08d39c72b4ab0858d230d339cc68ab0cb96650cb3af6788b198e34c65957394634d50659ca6d86a86e5a56145dcd2b0230ac69ee0bb24c24c24d0f15e2eccb9ca32e32e62d8d34c6356339c302dc8c2b8a30a2c673b42342b6839c469a61ce2ad3f69439d8d3c4b95641a664807f2e56336cf91aa18d34c354bb39c3542fa6aac616755cd31b961cc082b4d32b2c69e2988c59530c6985564d29913545b862c56464ac2698c8915354ef0a99b27c8354b19760ab18d2feb098a1166a9a607c9a6c69a52e43222ecd5364e747454c2cce503446a95e7885d9b21a22cc2ecd93957b0c716608d28422cb90e72dc2846c9ca1cebe976b186a85c8564d52cc564c539c354604e531c2ecdb0729765b44d8af0bb31c6287396e5ecd94fcff)
(br 69
(k 9 17 0xcf60454c65b1e0a142c5b8cb162728ab9a615e2ae63465878b2e588c0a1677863878a16185234cf16e6c8658ef35469cc5aca1ca1ca5d8b29a67c83e57b0594b931c594d361c2ca3e5610b93c53f17d1f2ab83c4bb0b965c18e728859de588a5063a3e5942e4ef2dc2848f9572ca678be95214a33a679b217647c858cf2ca2a6cb9f2b18638d30af8b358c6999e2ad8b3340f969d8f16358458d9715713f2aed29636146146c98f1a5196b0879a3ec683148fac2c085d4f727e58c695570f71f2c0b1609d614b98e69856042358f0b191a659e231e16142d631aa1b29f85ecd534c216b198e316ab99a30a59ccb8658f363c50cbd98513f28659d8d17565cd518f0f765c1aa73a7e55d8b18118f36613f18f5edc7694b399f635612bd591c10cd1762e67b9726a43146447bb3ab483dcb93640d539cbb0bb55d9f3753f2ac91354e71811cec39650d555c3ccab9726985c9b20933546c8bb17e1de559eec58b4855cf31692ad8b31c0d335416e6a976738f716331c5cc7b9651b25cb4e18731e57863d692f618f5a4594b961cd31872d231ebd8c0b3e7b8c7ac6b0855cbf54d1d0d30b6aa6728698559ca5d87c9aa1aa55c2ec32cd30409aa578ab3e4cd1530f3334a9087ab215963d630c7ab2bd9873c4136638604a98cb394b28c5aae6983cd5717b2bc5d9aa19a30eb286397d14734c31d8b60462d570d32ecef063455b1e678d30c699e51ccb3c4b94c43c433ce5065cf133cb31ce0b961c354f13cc246b394732e6c8a98b29726383542346a965395231ce5d847c3c5971aa598468f105bb1e6a8cb9de5d857cbb1522dcd90bb1b273ac61650b73646a9e60b3344e74fcff)
(br 62
(k 9 16 0x6857d17f16962cbe8bea2a5d5a91a10af90b6a58b6043e4b28ef1a934c34c5d869b92738c59b2b68739e231e47c6a5155845fc59d6d1c31cece8d29a917f1693c4d2b3a5d4d5046b4a34a34d690ab3dcab873ac65d442c7c9a5382c0b162c6604c1ac234a2b6ba8d297b19b2ee39d752c6d3827e55b4a352bab1634a39a39da13c45fcad86fce71f2c5b0217b6941bf695b9605612e5591151156745ecba8638f75a5a517b2ec694732ca39ca3956c09a61ce364559521a14fc594559de5d89196531c604b48c09f20d324da90a934a604d93dd8b0bb07c9966985584fcbb3543525d9727389f84e8a934cd917330259469454981364f769c55cc3863c69b027b8c098ea983dcaf09d22a594ce9a62ca1bac098e1ee35ab4976b0a3a0bb9595ec5ed812bc2ec798b6879b1657aae0ab2bc7c8a399243c32c5dd8f0a395ec08b0acabd82bc5859f5dd691532d256454cc5adaab9a60c7085b7257857b92b08b2ad218ed484d8ab0ef1e6578588d931c31c5fd7d0ef2e5a916119772465da934d6d61c33a2ca3656d69c3cc2ad6d3c423eb696558415e698ef15636d8b4fc15f216638d33c4354b707f2ca6d860d7f19d62c62d971a91f2b69653bd633340c92fa39237a274f92e4a99a6c082e4af0af3bc738699961a66d9520b2b022a4f331c51c878778dcafabd8a998b55c15e18e659de1de69ac62161362bc598c73cc3ccb7156c399a2fa0b92ae6a9ce5d8c3981066b025c85fcb91921533256d7242aed0ab25d4f14c432c3cc548cd0d11aa1e66c8314b339c5fcb4b3a78af60cd234234d9183246de8b08b89ce5f4b2ac615e316585635a42e4b4aea5d8738d911a5a432c7999ac38b287987996e1e2598789362ac6db0e638176738c398b5cda10e4839da92ec31d695cc5659d60cb286d89b1732ecd94fcff)
(br 104
(k 8 15 0x23cab2bcd30e517734d57034c8f2bc2ac4298ec393f0a915a255912da584b90b924431c6a9612dc2dc668c6ac2528af050da12e4335695f41662548f86c8e750cb697216e2e43350b1aa39caf6a5630a9952334638bb0bb3242945c9b22bd1d0a91963065584284296632c2cd63156638595630b1ad272848aea5d8152739662dc638b29e615e5583bd652ec3ccd94fcff1610d29ca316698c58d960459cf10bb96e1fc6345991a2ee699ee5c8c089f9571a6166c08b72e41725bac663817c2b56712a5c8788d521c2e4ab16e5d8bd8558b34fcff17b31a1fe2dc8507b90ac585eda558459c6a8635612dcbb0b70f762c34ac6ac2c08684de97b31ab38753c4af13f0ab2bc2acc71a633aab96333559)
(k 9 16 0x10b0abb0a2f6bf98f3542febd8f139dc30399f222491b1618367c6958d27eb085592234c6c8c288f95a5d8f102cce72345695e31dc31bf17634c5ec314d339c2ec728d33e4bbb4e302302cf862b1a2f623e9fb4ab085c49f8f934c638698ab2ec6fc6a86cda53e4f72aec597211f30e19e579652e434cc9055b0e3169f8af3e43e57b06288f34d5713f36430e6397b042caf5ec2bd8717d316ab9a6bb86050f16d30a286b0af60d362cdeaae1b61b6a18b31a69fab266817456866956274334f118d5f581033cf12bc34cd50579de6687c8d3394394bb5ec5d4c70f13021567285c97b34c6045d8ac9e2baa1e0f934c34c578919766a8c598e1a637e39da13c465d5355c43c6387899a172728ce8b28e5604394cd0a9992334f134d874c40db0c5972739763553f0bb364c39570799aa1767395e17233e7381e6578e71b26ab8633a59467d8d11561c674c3862b3ec0ac22e63e46c85489d1aa2e4e70f95943355762c61c65d7f54cd315f30e34c34cef31c2fcc38c3afe0c516e6a85791ee186c9652e62a63559d69c33ab49872f6b0854cd92cc34c35469ae659465d570469a63e4d962cf7474354798ef1ca36c1872bc2bce72cc1aa578d948c364f35ec2ca5986a9ce18e6d8578b99832846a8419b22e6b286c8c539cbb4fcff))))))
(br 172
(br 155
(k 9 16 0x36417e6c8c71923982bcd92ae1b2b19930c343c63b021ee11e2bc7f83048b33cf513f13f64c75cbfac6739762ae58c675bd15b5d41ee58d9d634f1011a6c9862ea594c70c73042bce506195e5dade738dd19a0e66d8ce8fa6688b3cc36cb3039c7309b6758319d2cce504d9ca1367a98e0bb60caf4fc6cc5d5731263325bcba98664d0f0baa1e1835fd630c118e0bd3fcbb0bb2bd3f0d904e8c1674f50c30dd2ecaf5bd891930654594e53fc6797f58cbb16343c16663863ac62ea58c7297617657adecb96e1e23345fcbb0ff0c32bc3fc579e2cb83d4c316519e57ade0bf2de6c8af19a36c39c254479865daae18339c3047896633ac18b339c668b0aca3266a8c19ba116264578ff1653646eb125d86683fda52ecdb4fc2ac48cf119e374594db31c0c2374ab0ab1a22bcbb08b33c1326c8d12cc2cc39859ade58c58cbb36cf731431463cb28b2aaebc819e5d986c28b286d88b58c31c5d85d9827a8608db867aae43cb797616f19e5698e61830cf12de2ec354e52bd9d05cac60a12ed570c918a0c263b2618e6956f1852742ae5d9632de5786d8bb3dd1d0c308b61430c55c9f963614a11632de5785b8c719518e618ab93f2c630c8b065d6330cb795e0c916e22d9d19930cb082f241b4a56976b299a0991a21321ce628d158c15eb19865d839cbb21e1ce33c63b26788628569723442b4e560433c48cab1b63cc1125d8af30c2bcc596106199e11a608e5675655bc27e5bcb19162ca5d8af0af0cbac6878c70af1426956f30ccd634ef0c70e398e735750d18bb0b36a5c763431c31d751c735230263b1ab18c18e385db16c68c6b02302ba99530a1ce614b34fc3328e830cb7b8268468d795d43759555d5f)
(br 169
(k 5 10 0x31c62863adaab98d2861bf0cd33cbf98d4c4d30cbb7a18e34d9d31ab18679ee1b75d50f0654c531d6f)
(br 159
(br 127
(k 7 14 0xbb0c51b6738688db0c50b7344e72ac16e728e71de2b660cdb16d1de306739af0e757cbb20c64cd28a7326609ce31a578f119a18a6bcbb15a2ca3d4c716d1ca2ec5685b4e72bc57c7298ec19663125ec6355f58c634c482858936415e6c86c98e36c68a3a0af3bc4d9aa0b736466cc70b7156668334364d12ddaf594f3)
(br 87
(k 8 13 0x2de0b36bc2de419653bc28677b361de5fa160e51cc5943446a9de49844a86558634585650b08b0aca558fedf8689125945b8d52ac2dc991611564397629c2dad098d16708d5856508962c930c296d3c4c686a9f2859a607342cc185b5830459b9336f482ac896958d0c68e61aad28ce9a6e9b160d12e4c499d31a2498a3641ccc10c11766e84283e96731a5d91519d594d566434ccd8bb3021128a868c635b323434cbd5956116d08d13a398b6af6789ce0e647c3a63545b56524c264b28cd42c3551f6642f48f84599a0e660466b1ab0830a5b50b684f110b16d3c4ccb061b23bc5fcb75bcf3)
(k 9 16 0x1de19d354e71150ab634b29a60c517a354e72ec34c6f45d9aa7286dade33a34c73839d752f4b69e20f31ca5696d0d52f4326d3aca6386a8d317b34a34d650e72caba98e365b32865e87398b7358157c364584bd77463c585816142f46984c9931767398a0d33bc2145d9ce2ca66cf71b2468469652b40d11cc264bb39c594f705d9ce698184d30d310a7b8b298e5e88f95ad2b1a1851a21ca1deb28b29e62fe614db69cad0ad30a78822d151992ea5698508d634d56f43e45e98f17531a738c7b4e1c739cab81cc5d9b631d1f1c118f66447d615941ce2f5b30e73058b6956d2e43e4674e73425bc3e46759b56c2ec3365688d0db0d52dc604e70f166c9d67585034da519931d9d2deb284686d95a1ce302af8c5b364e82f56531c08d39c5b95f2ec6cd9317b1ee08d10aceb4e07334d8b0ad96730a62da72eda535462d6f6346341a6568c1694638739e2b69ea19b634c28e3b4a0d369460cc6976ce8b6985183176ce8c9aca382c08cdafe58cc71af3361c1595a5069b4ac78634db1a539cbb2e431a698c71ce67422c674ad9a62d25fcc70c99a62ac34cb73dcd570c1de2d22d26a84c972739760559ce39814e739725d98222a6941ce559812fe0e65cb1a69836cf531c604684b69a51af60cc69b67bb160b698555c5b58f1b2d08c2b0231e34ac098560c352c7b1a0bb2ac3558d18ece8639c118f5b4132cdb0ab2b3218d5fc3047bb3a31c6958b1b2b7a3a0ef22c5f82aeaf8d131cf31b60ef22c1cc594b791631cf32dc2dc31cf31b65985683d4b722c5e9a616517a688d32ac0bd675a50d565431c23c508b09366d85b90f2ec584b306a9362b4d309b1e63543325fcb096e5b4db07989b2f4d32ad651f42ac858449b62cc16ec69a63062cc1ead29a65a56529ccd)))
(k 8 12 0x634674e19ee3160f16741e2ceb2e6559943c71c30d950d532ac78664d3a1e3860f11a9354af6e567034da5336618695612bd8f1a55dd8d06958f3d48f8336ccb1e47cb9071577186d28e7055b8acd9e219b47c784e4869b9a6a4ccb1eb0adabd8c58cbb323c41de32e7385799e17663cc31a67885b58f05595e8fb32bd8cc8cc843b862dc5da3e7b8558e186e99d19f70cbb3541cecb98f62c6244d8ab0bb39c3726358f30cf143d750e5b16af99733e69cdc8d4b1e078b72352af98669c30d8f43d8d11f0d531ac799d6543c4d79b90618cf1ce78b3a31a47c6358f70c3dd8b5d563))))
(br 152
(k 9 17 0x698c59b631d6d16d6745b4ccb0a16d665751bf3165c8ff0e73c46c4f9392684f130660460cff62434c66b32b683c5c31893fcd38b6983665752deaf8c295731ab4818e216d39915b4728c5b3ad085caea2dac18baade5a4c6ac65942da728bf04d9ca3cccf054b3a5b4e708f9b61e2b18e50e52c6b686bd6518a1cab6867b2eab98e0e521663b0e30e1896f4cb9ad0cd67465d7d1b363442ccb96d58d7f05b464d6555cc697e115302b28b899d2ca5fb0edf832eabada0abaf266aca5f458d992d21572b58131a679a618e42d6f54c3547287999a1e665c354788788f333460ce55ec5ecbeb3e5782fac195eb78126778b29752d2799aa19d304e70b339414e668c136d3f17d1994fc664cf85c98b0f967cbeb02ba85d58132a2e2c28baaf25f5932f61165c55708a8bab263c44559570c454b9865b2637e3355719d6e5992a60ed9c1674ef15f07a96a6f59767c6fccbaf6bead23162d23bd93077b26ba8a9877b265f5810f93729f835467afa2ad7b594d351c5bc32ec38b4a1e176b7857af6be834c332b790f0d367cc3afab4b3a1e261cbdada6343c433acf9a65bc1e2c393f0d318687863cc35bd5f5d421e63cf10ef0ef30c31a77b1e668186b48cf674d51a617a6d8cb98d0bb197675752da72833d8d1695f45a43c4cf0d536c674d35d4f516d0ccb42ba85d8c39e2be997099634e758d43)
(k 9 18 0xef0cb17ec98db87b87bb2a1dedbb021811ce18a659de67d9308e8c097a32d9f334d303fda52bd6f079ade2ec61c30ecf97b2bcd305d8af47c0d922a61b7ec3830e61a1e2f6578f760c0f139c5e9a6364578c7af61b231e47c6caf666b1ab681a6738bb5f463d9518f6b42fae4ada18f0c79e2c3b1a1ce8f8c6ade618bc96f195364c78386cf9af22c61a3e66ac60f32bc2ecbb9ce17a1bf454af0d333587073b1ab18578798bb6546d823489102324689de3546e95e36d9d5bd1d50c3bc1696751d34d5b08e9a650d5301eeb1b66628b7a8e9b8169654b89726258d18d6140b90f90b12e4af6345e8799b21b22f55b0f91ca13629cdb47ccd5b41a2314bd0bb3641b2ceb0a1b215ec299a0c5172738d10469663cc2e573304264c49ca31c2345ed89364176598e50419766c82cd6f3ccbd0f30a75cc6c99ac69fe9f843c1ea878599eec098a18a136314c308a8cf30c5d9de0c59deb78c5867ac65d85f4ef1b2c08316cc8619952c6c4b3a2f4c53d42465d811e7c9de0f933d631b2314c316336c22cf33341261ce6c9761ce1162ec6698a618f309b1766d831cc317639c2ecdb3bd1d55c4745a48eb261b21b68eb02055b02779750ef3d434e778bb99a2ea31669cef3d59334c4dc6682bcbbb322eebe9a617e1ca3cc73966604ff0f53dd7b0af1531932e42ee778cf18b2bccd34c19645819a77b1619ebe9a61e6579eaab85ec7795e23a7badea38d299b26e69ccc81726995a1725e86999ac08644f4ac262426c58447cb90b9214639e63666d8d906986d98ed9834c599724d9ea19a19a7995eccada0c73947383bcaf0cd1b25b8ca98e798629b6156584bb0d90ad9e6ccada07296e1cabdac21b6b6872b12599fe1b20e67c82ace71b61912e439c5cb66698c28d2adaab85b5b331d99073ad26242ecd93fc2ec60cdb060b12798b34dcb7a3a1ce3129b89b9b631d634fd65))))))
(br 104
(br 162
(br 172
(br 202
(k 7 12 0x7794a0d2488895843cc85334de842b3a0ef585b75e59f32666c3fc2ed630ff64d730ef5bd9d37a069afee68c7af2c687358d5ec8d0d49c10997b434d9d0af1cd6f4d51f57d06c9862ec16430c892dc334a18428cd5ec5d8c323423447cc334cdd)
(br 223
(k 9 15 0x2e67f96633c4fcb99561766186194619e7b82e65daf62b6878bda7e19e7b87b8af5bcb70399ea33e439cf3d4c994b2f6bb83992617339e52cbdaee474af06759f59c788b997b55cc310f0bfa9619d595932ac2fea5926a980e64c91a5f4668c10bb2b4db0c317b23a398af2ee5b8468be8abae6172c986cd935fc6345cda5234730b08fa0e60e672932073264b90af15630c951a51e246af61322fe2e4c119f2cc5f4bf95ea59ce69837a3dd7d5ccc6864d7362c1662ace705595e34d8f18f30d7b06e98d5f567055d7332619ea5b3a19955ca58e0af664d7d1970a5b2e3dd9d694d08a5b1abb82bcbd8e773c3c5bd0cf2f672843da733e1e252cad0e62bcbd9a62a65dcbd9eebca860334c13d5771790c13d5730f530c296609ce2ee33a5346757909f2ee5dae62c26195e15e0b939c1c4af2ac5ecc31b669851cd31733dc9f926034d93674cc8e4afa1af6758d5dc2e65d8bd8ab2bc5dc39d7b34d8f50cef)
(k 9 13 0xbb8ceade3dcb1828d1f07f8c31f428d1f2357b0bd9573cc58cdb18f15e2fac597b51c63d9f2a61af3358133a694694ce99acf8b7326382beaee1a51cc23ccd474d30930cd3d4be8a68beafe2ca2bd1d5cc5bcc31735dc4757f6743260f256b3a2e45b97d35452c6a97529a2cabe8a699d5dd8b1f4584ba8c7ade1eabb8618ff28e578498669ea6757d23cef065caf66c65c66da15dcc68c68bbb42ba8bd98d0cf9ee58ca5a3ebea8633a172568568cd4dc8e81fede8678f531ec691a4757b14b19f55c51873a1e0c343cbdb1e1b65d87395e23a52c3059d0a55f42bcad33c2facd95315319e468cf8cf2b42facf99b5dcf750c4743e830c711826686387f8a51a48e85d8a330c30c28d472bc3dc932b41ca3dc60b3a474304cd0c30ff186348b1a3a634ad2344741af1a48f11a5681a4ad3345d4be8729aa3e97277867c7d01a5771a50756f5652e4a98778f11266195a11f2b463cf50c1186de833861b3ece91a0e20b729c469821e62dc6195a6684c8c98ef2341e62bc792b45d8798b93351d34d79)))
(br 76
(k 9 16 0x1a107d0d31ea30c8d5943823e96d11d28eceb022ce0fab2830d671a60d359da516e30e5ed436441b62dd730c316ebdb021fe29439446b42b6a9a173322c78ad0b75f41a6bea8e2fa302b6aa61b239d1d7240c3b4aa6ac26540951431354d08d6348e9b2c883d4b723ab281951d095134368ad605d916733e6745b4674b68fa0faa98798db2b407d06d394af5f54734c5b447c578e71eabea862dc0d36343266db3a2dd652a62a65956d28e4682dca19ce15739c51d6113f1723cc5f8af594d308d3651d66431e11aceac26543957d0bd8f69a6186b68fa186568ce91ab285482359d0f750d6d0f534d530c0aee65434c4986986985fd9d694f30c72ccb75941e656cd35f4a1a3aa482bcb195a1feca8234d3286a9833e469a6a3830c579a6b285d87b9536c4a383cda122ab28b1953186b2953286698a982bd6534db30b29a6d2b3a2a6548b70f31a628634cf1071394ad073861aa6a18d307395eb28dabe81eebe95a19336c8d63417f1cc499a631e3649715207d34ca317d1652dcc71570b72f65785b8b1afa06f55d8f16151cd339d1d08d1631825c8af0be90f6442c6c88e518f21e7bb92172b28ab54c296798594c139c7b97d4bc58d9f5b579)
(br 208
(k 9 15 0x664675811571b2bc8bc8528db55c6bd635242fe61c930ceb0e6583cccb59cb186cc3bdc12861a6bd9e61a66d97755c2ae7795e1752a4608bcac673afa0850fa5f4bab82778af15a23466856a3abc8234c10cf2b4235995b47042346943ccd32b43ccb18c32359d5ec23473a3abc83045c91a1b656ada3c8234c12ea5b48903fc61b3a4685e4c15b4674950fa16e669b20669de2551d04899a2543eb3a3544286c4cd33a1ca6a91a3362eea58b78ab6c56d0619a63347b8699ca11e5fcbb83894b2ee2157933a778778a5af236c798b35b4ad525651751932f6235790c32f6be8498c32dc19ebe8879ce3647397b5f4679952bcbba8616f2f6bc8c7b7eb68665a32f21aa1babab2a1520a33d44983e996778cc9790caaf2ce8548b92f27aa86be86c9795b5632923622bc6c9810ef19d1ce332395495b57d079afab7a961e62f219aa48a597b2e48d0c106091ab69b227e5ec5245c8a352c1265cac67785ecb3066a92d1861d4964cbc839c778bb146bcac62da334d92dd654bc56c56d4b30e1ce1ce34ca9057a86c3ace069ce731e5cb0eb18b29630469a35940ff59dbf6457b02345baca55cadaf62866cc1fe55d9133abd96559d870952f6c08bd87d5d41a652dbf059943316df8ff5ed6d3654d0b29673dcb78a596f2ae548ab97516ebc85945b94618b2e4cc9e611a598598f31a95f4ba95219a0f7355cd15a475795ec11d5e43cd7d55c3cc214a3112b28bb99d0bb946bcab6778bf98b14d2f6b38ce94d60433ed49655f4326b28b2b3a475791672f2362be99d5dc1baca9795d42fa234e70e75e419a608ad0568e65dcb936c36c870af1793342b4b92c55717f2fa2fa5897923a11d24c7a90e11a2ea58b3e2f23d42dcd95dd5b34d47)
(br 88
(k 9 16 0x16131a5b4be8a391d07d0bb3557d15331eb683e8b71ce2ce0f71f426afa584baa862c6778738a1b1e31eb3ada10a3348d53450c778fa33458cdd33a5d48eafa0d359cbaa8e2da37434ce710a5d553069a3e24c658af1ba1a673873ac6a6952d483557d15307910ab295a0f28e8295612341651ba5da3a2cac683e8dd3343d4d4afa1ba2c22ed1d0d31ca46851d613359d10a448cb84488554c1ca0ef3fc5b90a448ad5946757d5b5990ad2fa2f63bccd2da0658f50ad674ef5f4bbac61ce1563341ca66b2aa188d1521862b4669a6a98e2869b3a1ee0ad65cd35f5470c79471612c65785d95733a33a57afa7785f4ef0f334c9347467429651cf31262fa739a630225c428bb19a5b8394668568da214693bc1ca5687390ab6acabc815e518c717634cef1e6054b56ce82b4c31433cd575f42ee3bc31ecea8631eb6ac21ab50d950cd15abea5e1ce16e39cd31932fa0892359d0391f42faa584697623ac98d899abc9de11a33ae899511d2fa6f5990ad19abcaf610a3a21fed88c397d6659d16314b6c5795b5650669a619b6746757d0ceafa34d795b42fa7a8cd0cd30c30c931752954354d49)
(br 232
(k 8 11 0x5d45345a8ca8c69812daa694a3040ff5956d1a917b30c5ba9a469b20578a52dcb6a5e1e61dead96d5f42daba86995aa986a82ecff23411acea3a5b416e7996d11a56acaa486089514a16728ebd9a92c246829591052a9a54da950c50c5f467ada2ea5f4b68ad54c33456aca165674ca91aa48d21ba059cff6457b2daa697519d1751755b456aa6a48c68a6ada0ab30461d4d54c39d4d153304bdb5625e54d8706ea9a675635f41545b4a68fa2a636aead486a54d2ea1825d57d51ca9)
(br 52
(k 9 16 0x14d3024746cd8d6a439d9130254c9317336c2e6c88374a915a59d8151c2ce55c66b8a51c8eaf215636c64ca58cd3cc2ad4759418654cadb52182bcafa05daf2364b0aca1495942357963c1a630456af2a397d03057951c30458d9d15abe9520b3644715675357b1630c7b3a0ce9fe3348d193193674ad5e5650beaf217d304a4aca23a2f266ac2978b09a906991a2b48e97d5e5470b9952a69de0af39c59c34c55d8f17d43c55cf730ebc8438c35bd5317b1952e40d558da92cebe8295950a315ec78778f75f5794bc36663c63c738a95f45f5676a4b0a9aa18b28abaa661ce2833553066aca609611532b4db0abb8a352a694a187534bc8c885fd7933c234d9594ff179193594c38595793fc534bc94a9785e4c12ca0c11ee468bc95a6792f66c15329ac89b215371461c61d5b535a915352415aa98cf5e41875e5912c22c2a4acac78e481a6b394333adfb5233a15a2acc15e57d5b472419550c77b1e172a383e8cd5f4654beaea17d2e4778c6873afa172b9a865d54d0b197518f2eac3a9a51c30d630da3352f2a64741a673a9a30e6eafa1ba0fabab2a5485f4c3a9a19ea98a18a1a9a59c5357d2e56d6a451c50d8d0429821de568a98aba8e654a9077a5e5299a07d14a165704ad28e778608a90c32b4d30568609eea9a86be8a987f8cd59434c66b2a1fec691a0f3172152778fa152668668bb23458c798b188d0f334d652b45f4a547429661c52cc39feb28b2b1e4bc1b6668a519d2a663cad5f407aaa67bafa1e6362c9aca61d775b5790a91954bc2f28e9951795f5770675b12345856d079ada16d6745e4ce98f6c4ef2f656aca23a50cb68ba97d0ff19ab695a2fa2fa475792a55352601)
(k 7 10 0xa9986ce9feb29471af6348d0af2b450c6087a96abe8b68a39532ca1fe498af6744bca985baca4291232a38a34c528b699550d5317951c1793fc304c323421410ace96e66aca2da19a3525ecc32342f650cb6b2252981534d90ca9531fece97934a6b565234584a99ba16a37452afa14354c675652b549)))))))
(br 164
(br 142
(br 161
(k 6 10 0x19a2c65d82d4ef34c7385daae5dd5734d7d34cb08be946655872c64785b46791e11e3cd9d0a35f56f0af17d52c698b0b0e4fc2bd6f2ac16e5f4bb354186ab85f55f34d53)
(k 9 17 0xaf2de32ab18638af61cef0ab1773ccd30668d26d861d772de1fe5dd653642faab9930d358cc39ce2ee5f46956f2c6306624c397d326b29ea1932ae57cbeb4a5845f49f8ab9a52bc698b0b0ec48b0b5a13f6245857b30e0af585815341769f8c4869b4a2d4753322de34c34a5fdb34fcb196e16f6245bda564cbe8664ef1a65f428c69b121ab31c518d3695875941a6302548922fe312c38c0ac6584b70c3aca58c28e698bb2c6b0b262c2beb2a3e89f8e72161ce1b25aada18f2c6326bb987584a997d34c30260d6306bd9558cc99875dc18ec3ab62c69f8bb8beb2658d570b18b62bcc3ade7782dc17751d610b55f4d3152738d90d90c71541220f25698e2ac51b4a34a5484fc732ee5a8a995717f5dc9f9a67985d85534a2fa2ac6a96a2b216f6956519b55c61cb7ab6183155630adaca55cb196a34e48c5aaee638b78d518e8a9de3e8455611265a83e9a624c7d152244c70548b531c698ea0892dc7f89f186668579aa17634c8d3bc6c84fcab9632ec58ccd1a66d82ae52d61069152638d97545dc52d896f411a2a44c9b230e69b4a3665dc584399a621cb51b334a669e60bda8e69834d611aaab869a96738d6ce82a4b52de15f3bd150afb0e2b2578d315f66457cacb021fe4dc624b51aa1aa8aac61632d4565a55bcb70b53325ec578364cc91611634acc98e18e5d86395eab8a985583f88b1266bdab1651febf95331c5dc639462bd876fc36614aaf8abab6d28d29532a46f437aab9522aed29a618e3546d97605a9e654cc75bd7d0c38ad0c76242fac39aa5a85ab3218e2aebe95334c366624cc8d52d473ac61de3d4529372a66646242b4d35f5bd0bb10b246638639a661cb7b4ac982fa3488f2b45885bdb13cc1a44685688d3bd9d335790478f55bc3cd4b0549fe9f815f3fcbb85948b2dd6f1954fc1fd4b3ccc715e1566989f94b0ab11e699ce13235434ce758cb3))
(br 127
(k 9 17 0x5d8788af0bb39432aaf8af74d7b0ad1953345ecb99835345ecb7ada9f8c49733062ca5f4b6ade2a4c71812ea594594cd1895b4e4ac60e5534302594cd4fc39caf03fabe2ca2c23345f59557dd331c57d6d61c2de58ce50c73cc2642445899a112be9de3062ecb794b2c632a32a5daf6468be9470c3ac6a69532a44fc5fc69cbfb0637ebba9618359460dbf2a6b799519558c48cc1b0eb686d8334db0cd2ad4b0cd2bc0e55b477a965d808d52cbb60c334364b73cc52c6dac69f91e116162668468559e2364638af17b2c65bcbb97615672ada2fa296b68c3aa62a65b56f2ea0c730d6908758c52cbb2a460c60cc70b2a9657855a7e0cd3cc564b2b06b78a58a5aca2caad8bbadec38658af0af30d630ab1772b2a59760b2b0eb1b2a778b1b0e4fcb78ab31c70c5597613f31cf30c3a7e6c8e71832ee5ecb7963394b71f45a458d6532a19a1ca3067892e1e25d8f599b30e3fada0c754c5d8cd2a412e728b28c3ac65bcc72dcb3674594b784c8cd10a1e23348d3bc2dd891652462cab18c35ec54cb19523060d2b2ac1aca32e0bb5dd6558c19ac195f52c52c65d6361c1b62ecb1a7eba91e0ef5bcbdafa16f2dc6f4778b78bb5dc4fc5dd6f2dc61c9f8bbade156bd99a17a1ca568588ad3356359419a3c5630d91832ac6da7e1ab4fcb4877ac6638b1839a7e5da9a15f3341deceac65d5951a7312674ba8d58e519d5bd7b0c761d7d1f45342ca6696e2a425c788cd58c5f4a695e2c64fcb78f5152624c714d14d2a4bb1952faaf966d78cb82decbafa548c394b62458c5daf60f118e3945dafa2c6a68beb2aafa3e0ef177674c4a9615f30e6f54b14b694cc8afb3e5a46247a9595bd7d1c32a633a1322b599123306578559ca2de458675833354b14b61d6d14b0ac976b287296d19acaaf61bd2b45e96d0b69765b8588ce83495ab299ab182b2778c09525696d5d579)
(br 122
(k 8 13 0x6a869aea334564a98559a60973dc2acbb1a615e2ec28ea99a6ba97a137654cd6bcb681a6389876bc1662a9322be1ab60468da537ad785ed5f35e35ea9b0ec486985644bda32de55cc3869aa63e8c197730e54c8f6bd755f451c2f5590b7aee6555303d0aa35630eb7b120a36945d9322955332a2c4c396f5d43123e81f56916f54d752a42ee2a6b7b122d22eea9aea5a8cd5f41c51ab6255f0852eaac9e215e558264c4b56356baaa668416630c5dabe16636c61aa6b7adaa182ec564f114a2c5751321326986a8d29d50a58a95ddbd6257d11a0558da174734b562454c990638f715ee28f12145645e92f162baada33579)
(br 97
(k 8 14 0xaf8c3ade0d357c2e8ad57cc71872debb97b0f155c2ae67aa65d57903c54d2faab8548d354cba85f59f61d9d0698ab176be8d5ac221ea996f1ab24643c31291aae5a461d7514d2fabd8afade1a62bcc93c54318733a34c1a4ad30e34ac260d4312f2ca54d9d0f31e2bcada1a62bc50c3c59f0f15ecabadaa68478670ef2bc58423d8734c2d257a9a057a9a30eb0a862aece8ceaf2b6afa1571572a6b6b3a16534c50d570b15b561654534684685795b42dc778d31ba58b02668bb86682ee57a8656cf11790bb9e2a1976bd887b0217567c50cbcaf6698675a117d1536745d48f65c5f54323e0a515aba831dbd5f466af2ab83bd6510b2f2ba8baada14657adeac8a98a6a3e3bcb78779532de2ec8f26e3542f2b694d31c28ca185846923c9b8c733454c9b9ba0bca46312afada33417aacaea14a31e458a996961c6bd750c7959674c096d3354d3c563)
(k 9 18 0xbd0b71ce295750f12b42b45d4d51e25bd9d13f2f65945997917b50c52d9d15729630650cbc9e2286ccada33a306b68b35bdbf0993321462a86d37a0f133ca5a86286374624b08fa22428c368b30cea96a18559764c852c992b4e51771a66f432ed29bd55cb7af25d57d0b70b716f375751632f62dd4d0264e50e542d6f1755ed7d0e72ca16ea68bdafa698a59572de2debcada0cf2ec698ba9560cf3c47b946a1b463125841de5296d17d39d751aa1755f4c0b3a0d339c2fa699e2214bd0d50851125b8d3375950a915e779431563c4638beade1b6ab9530c3afa112ab96934d9d0699620e52c477b6a6e42c59d35ab086742dce50b713e579de2faaf879af62fa33a61d6134d650c715e2f655cd305b98e34c6db0ea68584a68d268467c5bd2f12f0d2be84f93f33ea68cd97d30e2fa36d4b5943cc5b8db1a6bb8728d354d9d05d8b73bc54cd30ab2de54cdb50c0c724677b3a2465dcbe85ba8679879966588349b1097b422c59d5e56d16519d5a450cb4afa30e0b161c349a655d611872ae05bb56b09831835f4a9a8633a162b086da7e599795b4584beb02ca82cca50639de58831caf96218ebb93713701caca6396129a7796e2c24dcdb0b11b62955358c33a698ce8ad3bc2c244afa0ab5ec604d288d68d4d1610c1ac66059d65433a5dca98e606927cf118e09fb3af695623c1b65dd9d67c1b6ce9952cd6d1632fa5b579564cd)))))
(br 166
(br 195
(k 9 16 0x1a608b3c5ab67d8908d18ed48b38d92e40d345439caf07d31278b3eb48d68ab9736d4d98f499d31e18e2c442caf48c6db3e2fa1962fa57b3ed48cf9b217247c4296905ca3e1724285c95e23e3bca96e42bc639b2bb99a0ef5a46da5e979de196918659aa0933c434cef32434c3bcc742c12628ca183f9667b9b608d2cc6588597d1a124cc79a609934cdb39cb9059819c9334ce70b31ee6d9220d51a9167286dc9ca1b56e4d90a190a24cef0e508f34ce72e4b71232ee2863350b03e8cd6e432cd52dc60c859ce5786c8778b38e532c32c1e2dca16638659ce5c85c8f71e239cb305487b87f364b936ca505b9ce11e2e42e4e72a6698c68c7aa66c8c68549266386399a11631eb486e5bd59c1b4c4afa1812e41524bad28a85c865ad2c68b495e15e19631e34ad2669e261ac618134a638798548f331c72b5216d18a63863b5218ec4879a7e2bcd918d33a5b4395895a4054b1265a9615624d3f073a7eb48498ef0549a924d7315f2ce0a9624f11de6598e0931f4624b696918959cf11ce5785991f053a96658af3342343f88b077956499ca05498e7985796330c2fe4b9b66cb3e1b20af1b66cac619a395a90728f158d89065b521e61726d9b208b32d890ef2bd4b0f30b36a4364db4fdd318b03f9e2b38cb8cd1973943647386695e78ac616739c3bcbd9962ce2acf30a912e364db52c0a75cc394932ac364669e636d3f19d2ce15b09f3cca9952c48ad9672a658d970c592665cad9de1de6298edc9fe0c9172498cb1e6055afe778b91ce5781e4ef28c0a53cc55cc09260f31f4cb1ba639522ea2e4455912c21612a6b98af19615273b522c24c85fce70f32a589161172352bf9926985496135266862da918b6441e69f8a591635e4b8c515e7f85fc5193e24c23cd794a35e16e479722646298e32e59ca18c8b5e594c699d302315533651d)
(br 223
(k 9 17 0x15e5ccc08be8c48af3c55707895ebd832c5ca964fc52c52cbd8c8aaedcaee17b27eb69b21a61960af1de4f8ab0f130d230ef1ca58ada0bd9562c4d351c5dcb75a4cd077a7e12618d2acf134c11a2fa6f41ccbbb4a1e8d294b11ac69a62146c9ce2f66943bd4b31a2d25ec39d6d4fc23c59b022daab9ca3022e63f8c184696634c5db667b855c659ca3bc1965588734ccd0126788e767c3c55734cc314b10b1a6728a592a5b4569ca3357d0e52961ca9fac227e55cc70e70e552cbd9aa14b584739b205f469394ab18e354dd05daf61769f85ecb0a7ec08ce8c1aee1a6a38a18d339d4b03494a2e45b8c3334ef1bd2d237a3957d3120fe2ac63d3f2d22e65b5576940fab0869966315810bfa96c684c84598f2b442873a7ece9e23062ee5d8a39e2386c08a3b3e286c68348a38febd862aae7b95eac8d586c8c718111e5fcd352c3bd7b05b58b24d3f0ac8c6981584584b316d159694b934c2e4a939c35452d612bc354a9aae8e83c4a385cc559e2b395e19c0bb2dd67166728558729763f8b3839d670f130caf22c2f65b42a42ecc52bcf10bf9230bf8e6b995e7785d8c19733bce516d35679a9619d2ca5587287384c9ca18ab4956b9831477ae61ca08d6758318a18e2ed8b08d1ca39d6717363cab24c1ceb3855af60ab10a728cd024d8931cf108d1e25dae618e2e65db065985b831c6b16724d730c72ac2a4c496d085604c197b2ccf34fcff)
(br 209
(k 9 16 0x858cb42c699ca50db90e5366b48a1b521962dc7888d19e6c8858af90b25ec59433bc34ca192f39c1265d8d336c50c31ea1afa2dc2966385588b62c1b472ac2296be9de0d32eabe86996e738648a51320751f45a54375463c8b14333cf10c18baafe6045ccbdafa34a6056131ad7855c73ad25f4216beb025d46058d62c5dcb68bd96339cc7a861a62c652ce747cb95645ecb485dc39cbdabe69ab21e222c5656d55c08f47c584ef34c2e4971612bc604c71571612bcbb0c7057b1e6cc8b0af366366afafa17d6446d4f2b12356c0a5e15319e5a51531ace95b3c56330c28c459530f319616311677aae364c70b0b021ce9f857d8b52c156498a5972156738498e7189754990931ce548d91d43cc62cb92a623c558559ce458584e72865b9a6126172b19572ec22cd48b196e2967388a9611766a95e8e8628ad9760af2a425cbe9e21de6386295b23e1772dc3957d674bb08f98e23e5d996049976549b6b1832cf104b9b66c83c48b2ec47c559caa580fa39860cef24c739560931ca23a578d92ecb70a916531cf34fcff14b27e1b62a5570c50ab972c5af617211f2a59158c2e65853f0a952c2e5636a455c3cd3f0a51fe2dcaf0528a330c5b8db58cd90ff05b8db6845890a1fe58ccb048c559472c59f2bc2c43bc798b19862ac30cff2eecf8d2069aae594bdaee16e3fcaf27e32e67442cb29976cd636e5690af11f15e5ecd305d9fe18e18e52a160af196b498636d630db156a586c8f315647d3f0c317731d57564cd)
(k 9 20 0xbb8bba9655c55ca90af3643022fa59cd986d9b2315572f6b69861b517d62cb3862d812ea5f5a92863020d2d49521325689910a5f45b89503495a254a96e4668c9644734598598b719262d91286bd842d81306334da98d5841832146698d644b291a31659ca1ada5c9890498499765c85789331c54c5c9ce0fa0d2b68beb0215a5c9e21721751f43a8c53c44a9b21b266986b18c88a5b52324c48b085cac655cbb01a58d2ea5c9520d53bcaf079a7e1e6af97718b1e6ab8dd31c5d41f462c46ada5c9533642a45c99a8e851c72ae61caaf81e2dc9892bc364c49cab386a4678b92ec578e70c88db25cd90b69322e4e508d33436407d2a4d911ace8c89a10a96ac2cec8b2edc8da9912dac49e2b186a56d2ce0b6b7a5ed6722c30662d5f2ee5cc5f5673125b5ab16d167624738679de36d6352c189172b387296e6a4624d9872b3a595630b70e56a4b3b065d8684bb16d60c60d652ac3944287895e1b93c4e72cc1726381f4b7364f34fcff))))
(br 172
(br 188
(k 9 18 0x5b45b4d299507bb1637a37ae4b2e63c6f595197674724724f73aa19e729bd67d7d55c31615eb3b7247cc7b1a2da1576942b45ddb36f4b9157334694dea3a635930cd1e26e48e99510b19f346af8c6866baabb8ce9b333ec98e4b4e2ae69c725776f57d58c15ecd8cd97b30caf8cd9b315615e37a5c91d355c30ab2da6348eb160b717264cbd58464c43d5754d750d3173394ea8bb8568e719672b4a1b92347a84697d11a4c9ea2b4d30e718957c2e5530f55dd6315f3fc2f4568e72bc604e5634694182469776346349f33432e56873afa17a3fc5f4b935447c1fe568bd5f5896f42f40cb3c48d3d43bcad2fa0e51f45f47295a5784699ace8429a50ab9773d455ce70f51fe3359d3042aec597d34c19ace8e72f67285e8e715e1e62bc5caaedeada34a2bc64cb699d5dc2aede96d2e413eab8f33346f5975954b0ce97b18b55da514b33ac987b8b099ac0834c32c62cf70af31669aaed28668a59ca3dd9f0d3157395931d52be0f72bda55bd7d16f17d30264c2ad7b34d1d05c9b215e3c48e8d32f4ce82dcb923a56aeaa38c08af2de0f763c3942b44c98a57c77b0215e73b1a36e0ef58c87b0252c3666f4ef55d650b7b1a58d95058cb773457d1d1de14a6285e98f6340fa215a52be1e4c48692b57502bd4b0af1ceb1864d8f55cef1571ce3955f5f537)
(br 223
(br 155
(k 6 9 0x604b283d5995f44fc4fca58e73bc5bcababed783dd7d2ca2de57d8d62c31c19a7296e5986f5812de5cda5474ca8b087aade31d8d19a3dcc5)
(br 159
(k 7 12 0x2c22cede80ab2ecc994b60cff2dece87f96733a2acb099a2ce5ed7b2e4e730659cafb16316b785981565db062f673ace7f82f57b3022bc394cd1feb0b1a1835943fd7b3161ceb382cd8d2ce594b90b35bc62ca34745a43866d8ab63c2ac214695672e45a4f139c674878b298f2ac73b060d2b0664c930ceb8664cb33fc3d4286559830d3169674c1b16738126ceb067fa961ce1827a95757d6d)
(k 9 17 0x57828d5767432655d9d34c302674c595764c18277ade0852f4f7199182734428558d33357b5945ec584ce9930cec0aab8788ab15ebd9a63821deceade1462ee3bda52f60a33bcaf0d2972699ee0ceb265ecd32ae3dc5fcaf6657d069869b4a7a822d9d0bfb3a699ce2be1231a63fd7b1de1a96647283f8c734d5f5fc15ebfb2e1de5fc39c578579de2fe69aee5bd9d0ccaf61ce6285fce70ab5ecd317f2bc32cef08d395616343fc3fc634f515e6286d8ab0af39cbb9a6394316c68674af2b4669deb28584c499d1232ee47439cb919b028ce95b664d30f503e9ca578cd11e15e1772bce562cef0bf966deafa1ce157166bb8ccafe1fe15e72b1219f55c5bcb37b5c10c49ea3c4304ff2c2334584af31467c39cd09ca39e7a864dc76645bcd0ae61895bcbbacac5833cf50af1ce3c47fb9e1826282b4af19a778468579e21ea778599ce18e6e84689f335990ef15e7285dc2ad2367c5786351d15ebf9a613e2f409317a5dafe22cff0ad2bdbd6756d52c0d515a73455af62f6d4b323321aaabb3a18b3dc304698993d4cf1727b976332788c48950f1735bd05d8f12bce509f1a61566199abd83050f0cead26983bd6919e57834caf394674bd9eecf87a8bbaf6675931931993c43c46183995e2eec99a60da1ea3dda52ec664cd37a15e334e555c0cb9cecc95e0f566477976334608ce9ca2be5dcd352d7d0c1a9664c33cb4b3e5ec5ed671bd1991e2d0b1e18931e19ebd9e2abada10f33e5ed6917b64c1ee64d7d17d2ec66aaeca8b390f199352057b86b3b3acf9930e7019e558d363caf71c59c3c58f30cc58dc97d5dd7b060c3055f3d433cd91ce5ed9937a2be698478b690ecd8cb95e1ce728778cf1ca39c698af5dd4b63543)))
(br 202
(k 8 14 0x42b422aeba972b68374d565c18f5ed831751752ec72b2e64d7d17d17d32eab96333457cb398f1ee67c63c354c5b2e5f57b18f64c66831e6a976172c98cd2c2b1b1a1990b914aba86a9ee33a584e55f42e46982aafa2bc2867b8af1e20f1295cd0d3675752f4156699ba19d5bcbd8be9a666a8e0b92c21cd2e575073b9a5287395e33a594ff2f42fe60d9d3342ad1f66cb29a6334b39432e4354f507397a578668579cec58584cd3fc1765bd7f3521cab08cd0d53b23fcf52358d0af1aa2acdd0a730633e16e578ce99a8582e4e757cc49655b53f0bf96307d3bc5bd8913f18e5bcb1abed78af88d15f334b30b196f2ea778cd62c31a5e8cd31537)
(k 9 15 0x19d0af17ab78ab99d334302e6af62c25a41dec09ee2feb78c5af6be8665931932c234aabb0234abd96f19d15e66a3a3128f8afafe1b262b1a1a6d3961316c69bd22c3162dec6916ce82e6ceacac9811e608b295334cdb1652accd05d8c115e2fe2bcd33d434d5f0ab0ceafe698af39d1d02bd9d3bc2fe69b162a639cc4a3e182afafa069aae33e6699362c1cac5b120cf3127a8609fe1ce578cd31460cab84597d19ab7b3ab6a962ca34ec58bd8c6b02b083cd6f0cd60c3fd8b674354738798bd59485aea1ba2f47385b9bd19a2ea60d9d2c2b298b6e4b68334578c7ada8584599d326738b6b121fe6246f4bda16bab3e0d35d41a6bf8a33143fd6d17f1aa5bc3ccc70ef2da7fb3a18e34c7a8b79e628c8f05c9a60e734cab1162ec51b161e666a3a9f8b2877afa5d43bd8d05d4c715e8e8cd17557c3bd7d1f42c2b79932c65b8d28b08ad0bb2fa6951d0f515e669de15b695891a52c6af847456c7d3bc5e87795a2aeafaea0bab167795f6348f0c98469ea2c6618af6342b5bd02bc792ec6344c9b21ce60a3a15a1762acbd5d4634cd3153706aad20e752c63cb0ac623e7b9935f464d771471771468f88f8cf6357b0c5ad2306beb3a183674c68cb98331abd8bd9635f51d1a90f72f61ee1165d85daf6cc9aa1b76356131654c1bd2bed4845b9a5e99d15a788699631eebe863d8d32ec9aea1a15dc67ca5abe27ece8c98cd55c55d8f5b543))))
(br 178
(br 159
(k 8 13 0x3cd991721de3343355f2162d21de5c96e1665b4e70cd2bd630d9191654265812d22c633463d9d66431c16eb3972b69ea0479721ca365956340b73ccc09b25e8364b491ace85b8cead232acc8799b2668cb9910bb6741b25d98a19a59ac60ef1b63cd8914b32230e235bf52c5db123259d1930c73cd670f308908919a468c908d1766cb3a11a36473acecc86c98a1e61935bcafb1259ada7f86448f0c12cc1fe79ace02cc469e67f9821265db120e762415e5b98e4c839d6304bab611a5d8629b6624ff0a311e2cc62a6e5bc264c736424cc916e5c8ab18e33a778798b934c3bcff0b9a8e578609b609f3fcd90b10b7264d098f1fe36cf50c49561a64c8c8a6e08d2cc34c7d2e4e76651d)
(k 9 16 0x7a95f19a0bd30c36cf51812c6be8cd061893146778db0d91b6334c518f5e42bce70cd0c71f4335793cd1d55c3d4314bca3a5dcb1ab60bd3dc6985e4d33341823945797b3347b8674bd85c88f55ccd34d7717d1795d4664cd1790d33357b0af1eab7b160d32f4332b781a56134ccd60439c478bf1992f2778778bc972bd855873b3257873862d9923c19319a69ac2bc95306cd99316d2915182334b955c3bcccade8e82acef3fd470699e636c36cb4836d7d1e6bc9de3643bc3bd791b61de3ccb91b2b682e433c6d8cd32c579de39d630f319d1ce16a6c85dcc39e6bc829c2ecb5364b38b90659b239c25cdb0d92ed990b9332bc91ab686c85384998e2f2304cf3cc2d4568a732c334bb57c6bc39c649892d2ce85d8459e6c585caf215a19a3049f32c2ec4595e778738d919a629fe0499823546341b434d235b4634b69b65f4990cd2c59906d8892f456c6fd8b6747995348c1a6919563166d8c70bb15e7f8498559fe5aada3161fe2d56d08d634d905ab165b44cafac486258b0b7b1632e3cdbf0d35dd9d5a41326945a97a0d32f5bd0bd16a6f57d1891622a66949916ab681a4ab11a2c4cd5e4f50ab045b321724c9ce36c0af9662acc11a673b120448b533d890ff172738993641a11893fc8b36462c599670ff3645c9820cc9723fcc10cf1666caf61b211a584d8982316c4abe19924cbe98934cf34754b))
(k 9 15 0x1952da60cbb82cc5da865b49bafa18b5b485aa617d18a17a5f46d9b22d4608c732c6a45c9812fa5dabe091234beb3a08d67589046b3ac1a5e15e4bcc52a617d62d5f5b54b05d8b332a3ccc7ada0caae616679b1a1e668cb998b5b55f4fc1debe93f51cff05d8db0ba95764c2bd6f51c2d4ab82dc2ac69a8e8a95e0ab8e64984a95e5da867794b02f46598257c5fcbe95f34d4b16718e2be5f4d32f2ab833d5714b34d433cc52c5784b8baa8e31260cce8c4b1a31abe84693208d634b952cc117f05cafa5e54306257d52c5babe32615ea5aae3025e4a58b515e5d464cb951cd339d1d077afa2ea25ebd91d0f133e2bc4551d61c33248c48d896ac2ec8aa3aab857c64491aaeb685d97a23a57ade1762fa17d2f45f5753c4caa5eb18b79630b69e2518d35dd4317956c0879e24554355cb1aa6618a593f28669451c9f8b1a86ca8589b95f434c7994b1954fc50cb309f9e658ada1952da0cb1775b415e47b3a778f32c489372cc8b69ad33a5f4346b68a1b5a14b48d8d0b6a960579a6bba8ebe9622da2865897d61c50c2bc3cd471fe5882de979472c53f6546546b54b1ad2fa2ae58d9550ca3852cff0ff3cca396234855c3bd4b30ebe9956e56911d0b90579de34a860a53fc7995f52c1a45dd4354c55c474d351d7918d09f9e6b68c691a28eca9b9364cd))))))
(br 97
(br 195
(br 162
(br 166
(k 8 15 0x15b0d33c4a90d3069ac2a196d07f9d6bd83c47fab650c4991f22c34d570a72f624caf36455c24d670d32f6ada722b61622a4d30910c8b72548b89122c656c7c8af6a455cb18b2ab62cacba726687c94323e6e8ab8b19420c797eceab6342c59af1a131e65d430f347cd928c1a6788669f227232e6698137433459cf10732726eb720af19a7cb5230229432c699e236c7c952066ae2a1829d435ec2945b8eb684d9af61753aca902849f42c5b98e34d671671a622a1fe73af6b283fd7b32ead8644ba94a36c5c4b397b6846458f55c5c47cada6cb561f236406c9e2334ff25ecb95218f364698c8a1e5c54354c31e6980faab9a60ef24c6991a1a673b7214a254644645a92c260447c47c970d328649b662f650d8f1a4322b195b2ce11ab2b4231e39d6d0e6952234b683ac46ace23e59d570eb1d5a517360439cc092ab89b218f3acdb08a97d34c594ef3540fa1262ca56d811cc4b8254e72a4d33e4b9)
(br 142
(k 8 14 0x63cd53cc69af236c6e8e70669d61f26e8e759c2aee09811f234ed48758d30893bc3ac6d95231e7cb3a1aa6757956c65ca1ade2f239cceac605390b32e66856873982355a555c55d811435bc31eb7ac62deb0ae20b3af65796f0930dd5ec655972e25bc374b7a867586cac69787382dc50b3a099674b785098246826ce713e5a9b21ce5c82d56f1de36c16ad29a67c8b0844850b2e3e4142778d323d9d1492b4cd59436424c6c91e0a10f9365971b65485ccc79493acab8d350d53)
(k 9 17 0x78ace60415e6686e9971d35f5a516d605572de1e23646e8c799ab18354b50a49aa698608b18d28d8b02698599b25a8b11612e56d0510b5354354f91392242bc990b52841a67c9625b43bd153024e48f9a631cb68eb2e416a5bd9d3647d0b91a73b26c8e6a721de6a86c9393d43042d4b71b625cc1292265a518f11e3fcb185ecff1ccd9197292b7844839cd33046d86948f1fe65cd94e59d06093617939ca48b79b25a86996f2c4584b95b48d05791f22a604d302cec78af4e4d316d604f508a8ada726044e4c0b1e698c71967788a98109c912608c736c304699d65683d4d307c8479e669afa0f934cb704d82e916197664a49392257d15b0d1aae272b7b1e58c58c14e698babb91e1372bcb196e77834c8f1771a6be8b73ac2c62bcb70b196e468a13640893ad7b16e09167456c67458a9250858c8b5e458c8f3bc13e469b27f84790f2c616629ceb0ff08d5bc6092e01f21a58f56c8f91e518a709111f224ad34c31e778c1284db3356505e5392ce2a4c09261e236cbf1bf1261c124c7a8e09ce87afa1aa55c2fc454c08cd23c605676ac3545e55733a538ceab6322302b38d6b3a5e5bf63c0db5bc18212e669d633a6c9fe54b2e0be85d5ab63c8f1ac2e2668d59ba3566c8db27ccb8ab8e71421395d58f10f19a4f94e073a1e454789a649819aa49d612e6e8ce9b2b7a86a98634789aa39c1d6286b791a6c87385bc4cb1a6c93a31e2945b85b9d63bccd1771435bc85875af66e81d6ca99a31e1953acb7674386c78c79d6c68365432162dcdd1953a6d085b8cd2161d6a18365a52de6eae21d65ec32e7599a1aaa189c9ba2f673afab383746cace5dc5cc8f967302b89495b42dc17b3acb791a6c81363ad9d2c26c99a2de3acbd9e60af42c5b9aa3bc3ac234b99b273aca2de39c5bceb0b78b892675b2e26d5316d0d93c45b4a90d90e75b450cdd47c31cef0f11d63756f0778a5334334ce9b23750b58d2f)))
(br 164
(br 117
(k 8 14 0xb08baade5b4548c760cb996d077b06b08ceab631260d6f474648cd31263cc1ab6584a1860d612de97afa2da5bd7703bc7d2da1750792dd6f2b4c904c8a11f4d917a05885d2859d047942324ad2c26686696134d65063cff17d1461465b8d36745f4b09dead87fac616d3c4306d5ac2a18b186fd7d50d695345340ff18cc0ba6ce89bafa6e443c3248f06d63cd30be8c48b4b3a5f4ff2de548b4a5ecb8c485f59515ab48c1aee13e2cd611835d443ca717723ab7a86a988e854d3117d50c50d695343762a6ec8674bc535432b45b46ad7d0ff0bd31cb7a3a54cca8d28ca9e23646e8cec482645699f5b45b54d07f89d32cb786493e8e88aaca1e2bd9856c419a2f4192669a527d435855f)
(k 9 15 0x5788d1cc4b9572c6306a98a993a0a958cff36454c23c8f97a6986c89d2a66e9ce14e05b9465dc5856d3656f0648d557ca9857afa4dd571970d50a1334474a6952af96d0af965474b731c54caf85ea625b45b454c4d99a648ab86388f57c2ee4c9aabe86496118e5b9a67986e85498e06925c6e99a3542ca8e8b2b2a2cac288e98557c35e34abca3a375891531baba85d59550c63c7f85298eb69b211d2d2be9632ee56cb28538be96532e47aa60b75e45955311e2ae6957d04cb4a5f4264973555f34cf502ac4e9a65a8c704995b09911e2b456d7d6045843a97d274d31525bcc90b507908f0f556c244a71ccbb9a60adabe4551d29a23a454539772c6244ad13a63831d650c74742be63916b79aa2d211e34d5f2b60ad47423d7755c58d37023c51aee65d652beb78b78ca8c19462b645ac67f84e82ee3491e5788d122142459aa034afa0e22fa509622ae0ea4e8d3ac66491e1922849b03fc6914a509220d22bead91663860c2da4481dc8d2c59d08913a6bcc923c2dad59832dea1ac2669de2fa286b096f06390f2c64d86aafa50c5f5971a6a98ad9531536540ef34d5b5dc19aad86055b34ca9834d7755d7d2c6918a185897734c65d895b417743c6385a8639892844e87913122cd51ce34d7d17d0bd07130a6698e58c5f4d309d655ad063b1234c1a6a1ac22b56d57c08f63cafb5665cc1860d6d19d56d7716d19d34d8104d98e56caf96d3fc54c126325ad306b495b58c32e34d531462ae34c34d5f6ad31534f1))
(br 166
(br 169
(k 8 16 0xd90d91b912614e658e7171364eb3fc2e249a5e32e31a3fc594a714e25cff0cb5c43fd690cd302b2b2e12e6046691e14e364bf3ac6cd5721e62818a59cd92fc4999734c10f39c78ba621ec1864863d5b0c5584ce9d6c0863ceb5dc36405d284b39b22ce302d498a324eb18e7f8738549d634d316240c0915314eb1e20d93acd499a338364335973224b8c59d6b18628c8ba659d0f0f114263819ad5b166a4b393132e69830239d3134c1e2cb8499a6b18b1a1e1e24c4c726c364ab8588c8932097314c93ac638b284792669a3aaf8af823ad5abe2ea5dd8f2e6152739d643d43)
(br 180
(k 8 12 0x39c54a1e1611f4499de2c27398a15e24d8b3bcc901f56d3257d11523a6a9a62be3cc6a98e30231cb69ba11f62c578648db17d3bc8f08f23e15ec084e98132d610dd2ac3bcc70ad1226a82bcef3fccd04e8c8ada355570dfada1bd0fab19aa5783e99616365c7f8339630ef2da7f9772bc5b4bbaae66865d6319a1a6ab858996c081a65c8c558c3156d39cf10d083c9fe33a625613142fac095a13a548629621965c4b903091e22a13a3092613a4b86395215e1966049d12e24c31654ae63e9921630935cc739721cec58b98b399639dbd1733162c2afb0217537a3e88d5b4f10274691622a4cb334eb)
(br 213
(k 8 14 0x31c69aae59c47cab8788c92bc34cc73cc34cbe82a50f16722cf11672fa579ce1a611f34cab8ab95e2be63aee6686a827ca916e63857cd934c354af0d91721a6b09ce8e83981166c91650cce822d9126cd33c4454c0ac2c48699721571a539c3650f2e434c73ac20d943c364af116c78af1162fc6fd5f073a86be9a6334f17242e434d616a411e6c8cd0d914a2ce568cd3c46d8dd31d6d0b70d957c57cf11b60549e239d672bc519fe0d91ce11e189294d91ceb6a865dc3b67f8b90c687fac26c8639613243fcb96941a6325310645b34bcdfb165b4f10a90a191e65cd9335670c0ac21812a4ff18e32214e3983993e1fe458f296724d9f0d313231a2da788ff18b584d90d96246757c2c269d9f1bf0c08cd6fcb708f3146fca90b75dcff16d1e269c23d610a15f58f1671812855f56ceb)
(k 9 17 0x1b23c43c5571730936342bec695729c57cb3b4216d1b2b0aca2ee5b55b16d47cd31612da8784549918916162c3145b45b49f14e66866ac27f9b216716756cb69b2548dc8b39611835b4d93c4eb07798f1614755b2ea5c456c638ff59431c58463c78b3a47cbe8c756d6d15b5ec0f136450ab60c934d1f5dc5dc3bcc70cd18f5b4f11810f15b57d55c1967f8478db32432c699e230232434cf1274274789b22726e82fac1a161e260da12ca18aad88f32e3fc8f99ab185b4f10cd0cd2da6cac247d4328c1633e41cec0ada0b1926739de0672a44e9e20956041662fc47ac62c6459e25dcd943c12660d63050c85a5e2fc6855f1a147c62c3e8a118a47cff58cb69b24b812f42c548c52865b4f1364a302947d16d0a53cd0b15f2dc2849b3647798e0773bc4798a59c35ab98c79cea19970b2b163155f24c8581dcef2cead91f0ad98a63c738d92ae2e6a19670f347cb2ada17331e738c5aca392ab8af9b28e86fc77877b024984997d0c50fa255a139cb98778e759432473a3e989a64c4b699724c65d8b302322cb92612673862862b2e658c59b2af8c59975cca1865cc6b725ccc7ace1812be454935940ce3bc3bcd332eb194312f0a93fcc796559dd30e72be3162ca316c0b660a93fd7324ca1b7e33e4c459cd48bbb22585d32e650d8318106858b57cb69b22be739732ca5387f839b0208b18157c7f98a65862aca0afb42629b234a152b38c50789de315812855b3acb9))))
(k 9 15 0x3bd7d06d8973d4b1823a629b2c0863cc51de66aca0f31deb2879b7e1614758f5c458c6042f4324ad18925ceb0f9334c51570c52be55ce7078936638cd02b44caca628335652345f432cb88c9474a90c6952324beb12758b28b28f5474595ad17e0bd3125fafa69a620c69e231a6ccb29d6334c5585530c70c09de69831d7557c6b56306d96331c58cd903bccd5dcb19a6b282c2c299d5dc57c1de85ac6be83bcad0b09a65e8d908f1974dc36cc73347383bc8f0ef58c73afab2aae0c105eaea6542f5650639eac69b22ae43ce7163375890c685a8a939c66a1e25c2ee6c8db28c32e39d6558cc510f0bd1b263858c7f8c759431d8d33455c879ce15739d7d06393658cdd57c3126cc5958d1ab126ba9ea2ca5e4bb96363cbe8bf19507a99a19acab9a0f52d5ad18b2eec68bc9675d458c2f42f4bf4c57d57cd354d390d50b49aab183d55f3ac2ea0f123cbd57cd30930f117d34d5f39c0c95c4eb54c5c43548a8f15d4738cc8af9e2b68b699aab8be8d317d356beb725c4af96f22ad586c99a2be538529b28a8e760cb7b2a14e60cbeb3e33a5d429d7d5dceb0af1b637447c579a63ac0b734c3e5571d64bc8f3643bc324af1b60e66c8648af9b27886ad9f3aca504b9361ab1cc7896a73ada22a42c8f96d039db34bc3c58f0e769d8d1715bd630668d309325d570649de11e698539ba5786d8a52f4324eb0a730673a3ab0843c36469abec69610698e75a466b2a069aa613ec58afade7a869aeeba82bcab99a37473afa32a5a5634e543))))
(br 216
(br 166
(br 177
(br 120
(k 9 15 0x4e44e48f302624738644b3b5625eb98c698557c31c43da70cf54d9715f60d856d591614c0932302589711916243143158d6e40c565cb936ab9b1e1b2604262c28879392c4c68c75cc31d671756e5a10d313a0ea6d4614552da5c8a90d32b46aafa498978d792f59c32ec48879676e5b3157185524684cb1b2af822cb915231450cc298b32217b2bdaf6ac5c4458d7bd643cc8b2e12e43d830d91724e4c4acec782a456b724e46ac56b122746aafa378658b6aae5cc614d933a2fa684b885db12da8ceb1e366284292668b91a4166678c70c7166879b230a6059d0b91b2b8b2e09d5248588d284d9063942668b115f2b42ae31cd311a5c82e46c91662827463abe2bcb30af08d33ca96ac23454981312c6a461b2292c28ad0972e41f49c8cba9277877b120d91f43656732e2f62cecb97230a679525b418e5998b0692855f0509b22e25498a7f8b386597228c15f34cb92a6498be97618e2a455c578578c797723cd35f42a46389d43c126628a92dab3b560931b25f5eb0ef43cb3b061462b44d96d334c9)
(k 8 14 0x3344e462cb6b02306668a1976be84e463d816ac31ee1976177624b398f60d910c094543c63cc88ff70d9710f1891ab59c5dd973fc2ec2e59763d730302d5b164e8d59fe1961523145ed8b6049c84b9765c8325311973144e58b54c374508548cd6449c96531d5f3ac0a35846c8db0af9b634d531cc6ac28c5f4cd2c25f4af23ec089c8a3514dd0dd54c47cc199714618f605ab1ab2dcd92743028797217612e1f4d919a6a9f21fe0da648d50bf17d2841629c8f915230664bda6686286497631c55c2624984998ac096534c275390bb1a6314a92e44e45484797d0c79467f99a0a13fcbb33cef034c7d2a4274bb0f90f95842be7589d17134c24cbb2e443c698db54c1765c85d9327f98a05db024e953139514dd15f31e0db54c9d10f1732be49854b1e2dc234db2e4605610499524e43225c8b71424b88b0a92bc1525c8952ecff364e7))
(k 9 19 0x5dc3643e54517539d6730218a6cc4aabe0af28ab38e797360454cc797707759c62aea18f07fae6585776044589d0cd31c7919a18e4e9522dc704c59a61a9192c5ac212a23ae798ac08c584e8ad1ba1a666b0225e628ceaf8bba8a1526a43fc3fd5f16e3153959c2be978c50c563cbb8364a937218a6e4f159d756ac07759c372b398a5dcb9aea25e2ea34cd586adc97058157c65c62cc0abe9cb3e7586d85cd6d0f10c925e628f957c172b68989e2b38d997d1e21973c5675dc35660d6d54d750314f10c53ad6715331e5f57763418e11f2626997d2e418a69ac218a334f10f15d55f048c8b17334d5f31e1a6bb8b6aeaa9b020dd50c1bc2867c9260d5b1e49b2e5b43c4a959c5b48f8930d30c09f249b1e31e6daa6a2a1e1612ec67ccb95e0af0cd324beaee1b20668c8b7a4695e7882bcde9b22e4e705799f39cb99d67f8648d319a35434c6e4cb1b9192d59e298ace32e2ec668dd165356b3ada31e62c334beaee4c4364a48e7356b6a860459fe6c8ef1ba1fe738bba1e1752ec13a3fdcf60c172be8cf9fe324474b76aceb1812ca262a48e734d5f5ec1a66acc90d336c34c5d4ef18e1a62ee779aa0c59530e62a6c09a615e66992798a99ce1b359c34cd9ae65dc5cc34d9713ac084eb0a3660d264aea2f6ce9e2988675731536044c5752ca2a6b8a3a1921a63cc668dd0a939d530669de364c70c50933646485f4c915a314b39a60772926999a2ceba9e20bb3d2d987cae205534dc92e56d0c88de034dab5f4f14e45f4dd00ee568778fa699753c4b90cd36c0b965cd30951aa5d8699ba334f951557))
(br 164
(k 9 15 0x17b2de2de356a19732f64758f0a1ade185474b6af6c18cf8ad1ba1b36146bcc2b2e1dd3c4c09a1085b5ecab3abb83c53132a6758f0c75b419d4dc33a7797b3358304ab06c7a3ab18515733565d45840d92ec64a3a1d60d22bcbb335371561ea6aaf611d2bc3cc475991b64690b19d26219766d7728a778c19995b419b334d6aee17665d1d1975146756d6ac674a2aeab783fcd3b7231eb98cb8c7ae6b785158f0eb1453bccd0ef0ef1a44a8354b7514bb1975bdaf065c4799a778970b70cd3bcbb2de9bac6b2833a5b4f148d57058d850715b4b10d32642dac089cb3232a6157b1792ae5ec8f9a611d0ff2c4713346e8996143c56d2cab1b660cd58cb78c09ad1baca82ca654cd1952756361443c335570f119ab196f5b469165066a3a5b5991a1356b7a5e30a6546143ac5a8b198eca831d8130a69a3a4aabe3025b42a5451452ca0a2b567f8c95b56f0b6ade0b7b5e75a8631d75047b1e65caf9a632a594a28af9775b43acc48c7a865b5750db5bd0f11d19751421e334f10d33246d8dd5b45b4e755c5e46986cd7532ac48b2abe32e624bc91f3065bd6d58d53)
(br 162
(k 9 16 0x32c8fade1265bd670b38bcae6be96d19a0bb3e4dd1c33365ccdb0a1b1e6ccb987c926126bc8608b936c332b99c13160b534c66af2bea3aab87f8abafa5bc1ba36c24cf15c50b07c85db923345f4f12de31a23ad7b2eb8b1eb1842cc797d1ab2dd670cd1baa18b7ada0dd5bd730ff14631cef1ba17639c9b0e72a57d0b99de3346eb2a1de3546eb1e19a3bc3758f2dc354668dd42c2fa738dd5b5634bc2c60ff58c5b99a2c66e86e9d69796f0eb5b4374b6ac255d7717303bd774dd0f3562da2e434cb68973046a8304ef32e2e6b6b6e18f6dc63cdb2f2668bc97d0cd5cd3958c3acb6860466a1e4e45c9a6b380f35e5a53024e4669a631e6d8e70b09911b35e58f0cd0db6745e4ceafabb8d9b2e778668c88bbafabcadaab842d3917319d2e65886097277ade0698fa21e42c5dace5bd7d05e55734d1d04c96a3056d01c48f1a65887786996e4486984bac66d99a7caca1e2334738469d63747c831c58ce71b919a304eb2a597073a1e126679770c08c59ce878ceac6c78c084e478b56be8674e70cf3c5790e48cd43c644cf5b5570bcb1ecb873a3e698698dd06eb5619e152879a6738374e73ac3756f0d30eb5bcdb50d53)
(k 9 15 0x3147797b0cd5e51d1795f4302b182faafac6668608c519219266814216a38ae22641bd9d3143345a8c533a2646093631e1972bed1b0a5ec8d3651d5941633c57d05cb162faca9812f2af89b8b79636745e8bb9633342ee66afab2a7233a988b2866b2e2ea19ac09613ac6250f057cd90e758d6555c5840afac2c58d5aee2e6ca85e8dd12a2b436cc5604eb6342a42a56316321e1bd5e4b3b12698788db1ce2c66e8d585e9a65bceb57d7d062ae61ab3ad8118134c2be2be62af2b1aca9c96d18d1ab0c757c58cd35f4ab811658cc53ac608c71811ab59ccb98d34c192798304bd39d575942ca75ade0a33c46243256f3ac33c324eb0cf1d6be8db1f216a1e2be8c139d630cd0cf3c4798e755d6d4c55307397d17d4bd630db5bc57c6d83355f3bc79878869aa673aae25e63cbb95718f2aeb785d8e70b79766d8c91a63325bcc157d7516f03655f246b7971654bb8a9b2248cbeaae2ae2aeaf98d2ee67cd30bba46bdada2da39c316bd8c7aa659ccfaea5dc6ad5f0d92be2f56f3ac6bc31e4985bd950b963cb71929786e873a5e2e433c7398f3c57d16f2fabbac62c60c79de648992bc3e4bd0cf19a3746d8324ef17d36cbb55c18f58cab97b2ece74756115f1612ce1955855f6345ecb79570ef0f134d630b199a6d8669ba0bd0dd6acb9abe758b18dd39d7d4e543))))
(br 209
(br 161
(br 171
(k 8 14 0x2bc66ab2176bb8bb898abe54c33abc8dbb42332cb850a2a14278ab2ba8365592de19a34c8f57cbb971246b0867867a1e17a334d33c40f934d772d20d33c46ea461821825c8779ab5846248782b4d3334f157cbb0bb0b910f3c4d5abe738b789b16a33c73aa6b68355750668bb354a998b5645d5610cdab2bd85855f2a6b6848cbb0bb354354cd0bb392b0ae22be5d4b08ba9615c56f474176c786bd8f56433cb8b362ea5e4b8887adea98334bb15e66c7643e4bb159334d35dd45)
(k 9 16 0xac99e29c1cebe94529acb95e16d2faac96119e19ea6976bb86c8524ab5649192f0be94d17d5b423c5e4bb0bcb6a6784797d0892ed1f0a291ecbab21765e5615dc2ea584c10d29ea4aabe69b3e17a52425c374ab54c48c3c45a4b88b8aea7a8989752848f8b09b213aa4abe5d8475af2d248caf5bc564d79767a8e75f46a906152699e20d326c13c8322c3c4a363c0f534d9f1592fa29a634976bc25c69afa7884b9cec791e1ce33ec79de12633c176d58cf3c434c67aee18f2ec679ce1e263d0b0e765caf05ddaf31eac94d0dd5f417d2ed8f2ee73a3e17d0c79b25f4f11ba4b8e717d2bd2f0bb83657169daf5bc05733d9f0f123c23c3c447815cf53bd9f0d69a15d4a4ade5d834e5d8cd2de4e4f51712f262ce70ba98d2da7a8e72927889e3560f53bc254788ef23cbb1cc2f4a48ef1ba08f3c4d922c0bb3d4274e75f414d65c0ec27976738f52e409b2ecf52921ea8f9aa292b785c58f1ce524f125d5f58c2b2ba96105784792e39cbb32eb1873aa613a58c6bdb719708f32e69b3ebb813ab0af6978478a4860a7225c2847a8d923c6ad7567c25cd5847b3e2ea67d9758d5f1912c254c4e46acbd0b6ac26c8b49ea35603499abe9161324e96352463d7557c57c3656117d524525536bd6f3ac0a117d3d45e8be99e39c3c46c8e724d6329297863ceb2de2d2b687a91f0678a72f2d58d5adec7a8aa981ced38b88d5afa47c18a7899e2fa5c4b963c6459758cb481aa514be99163ccb86ca5eb1aea60c58d7b534292b48caade5d45e434d951695f4655753d423c6a8d59e22facc83c423cf535a39cbab56b487a8bd0f53045f5755bd3108b06934c7396f3323664bd751613056d07894d2deba97114d14d3c56d0f12fab485b4f15256357d0f))
(br 166
(br 177
(k 9 14 0xff1a6316b69ab18f33aad8bd8a15dc2e67f976316af857830aafa6250b2e15e3fc5f8b0a1e1722ee65cff5cc316d584b99f65d5f314eb0eb0b084a9712bed49a632e15e3fc97926758c09611325a4548b6aa68798a09d2dc35662c952e25a457c7f8a12e4b098a5d86e553624af98b24c43c2bcff2a6cb85c8af2ec172c589d15f31ea9a3e14a2bc5499e6c9ce28a11f15e6e823e309ba5d8374af34c9d063cc534c5d97205f98a698cd17657cdb1ab09d2daa98bbac2514d90d911f2ec2ecaf354f91611fe1463da508615391524699a176594c909332e19723ccd161314126c790b62d690af97619a6985098e678508648a1334d50c509d17328c458772b675849849b1e1527385498155cd307718a0ee5088f2ec2ecc72e4ef15f19f2bed586999e19ec786c9311de2be63b2e0cf1ce978af96d1316258f0858cf2bcadaeebe8d5833d5f19f5f52f1b36bc57c73b4e65c32c679af16919ece8578d962c3546c91ec7863d2f2be629162b22be08f5dcafaae2947704b996348cea920fa23c23cc536418a5d92f10b5dccb8cf2bccd0cb8cb972988c69a131e2be1ce5dd7165cc50af8a9171314936ac3141162bcc52a4cf43c364c485edab1ab57cff2b22be312c6b1e0c2989644355311a4645452e2cb831ec4b56356858c6abebe8be8beb865cd5b284f1)
(k 9 13 0xff1731ce5957519f0b73fdab57c0d93157723e1495a439cbeb3e3e9315ec525311cebd96d25d5f2a6698d59972bc5dc5255f31c093306978be9776ac5b4e7b1ea999f2f631e18a5f9770ef25edb8645812e6cf85f9772e625c69af61c34bc70d9f5d55b0cf8255ab62c594c55a414209732cc567c98aea2d22e4d582859f12ee084ba6262d7b57ceb16d069aee5145d4b48ceb560a91f267a3eb6aa65ec6ac2ec7897b17534c29cbab56988beb3e1e22ead58e49a62d2d28bab3eb6abe878334ef0509b23aa0c8aca4a9f2698d08739b55a4d59772746ac7798ec583bd970f962c36caf92313163cc58638cd1a6acb863165d9aa2ee312d586f56d1ba39c8b0cbb02152604604f95b44e57719a698b8aeaa98c798b2f665c6056d1a116d294c79e6069b1e66863cd32ee5c9dea28578c28678629525785798edf8514af43c564624b8b5650831c564a126c28cef0a12a46290f5d43bccd15919a4e829caf1773bc19ab69811712eaa28c7aee478778d091ec58624bdada62cc09593142ee30a6255f15edf8ef4c4d33c557))
(br 162
(k 9 15 0x58c6dade0f91e25856363cbd9730b1ae62c6b88b18af2923656f17955c5bcb187c8bcaae3165e5615c58f47458d770bcade62c33c3226c8dd0ef5f50b58c0ef3546c8dd58c87ae60d919eb1857ae62eeb7af62c6374758b79633656d4bc13958c43d770bcb1e66d5734c25e6a8cf5ec3046997b0d3334b7085ade34c63869aae79834cb6866a6e7f82dcaf4bd7b0d30deab9ea2162dc16e469ea316b6ade2de1f41f56d0b7334f93641166c8cd1821b2cb8b782dc7f8bb234d90a716e66af65b417963d5b34ceb0d516d15a60815a8a8ab87fac65eccd302bc8d208b334334af21e34c334c12241a61a6569825f45f42de5b8af4dcc782c579142b989b9633fccd4e41826a8ab9a60ba2dc2bc7d16f23ccd3e4ef17717343c5d43e4c10b918277ade0c798277aae08fb36ab9730c0aaebb90f34c17e698518d317211a6086997677877a165b56336d650ef19d2eacf88f82eda719d5dc5cd8f3bc674cf89c8ce97d3c45d4b0976c7a162e62e6bab2eb18ba863537173674d78b9b2e77830463cb9b3a5d416519e5daeabe9dee087799d182d286c8c10bb2c2b283059d32c372cea721b21aab28609961966eaea85ade17d56c62cbc8758c173c584af5bc704bcb2ebd86f5770cf0f347c33e5d866a3e33d7717934ac79a631e47423463cad1aace833ad79735dc58d8f334ef32eabab20eb5bc6356308f0bc9260a763cf543cb182fca70f124c478cf55c33d9716334e65caba3e69855c5f85f4f512655d0f34c9b0990cf3046443056f1d643dc5060aae4d8132abbda714d31811bf1a62a59118f1b66690f1813e42d5731631ab34d7d6743e5755b553)
(br 164
(k 9 16 0xb096d2f633ab482ed770f1565570f50f555c5957b2ae6251d16f6746756d3646d82dcaf13a6e8b795712f5ec0c75bc87afaaf8ceada788a996f0cbade978cf8b0ad2116bdabe2de17d56c5bd614bcaf96e75b56073af6ce8bdab654c21ea9ad20c09795b55355c25e758a9aae568b29532ae9cb7a2ae0bb5bc23a4aaae5f55f09b2de5845dd9d5b456caf86e8675592ca2c2af96d3ac6a84e9b6b796e1e20d53c57d1ba8582dcaf0af2be5d8b79d60d528423457b3a1ba39c9d2624a8b795926e25eaf8b7b3a2be3ad5b15955c8b13725e13aaf83d4bb1e2142254d913ab7857d0f1652be5656f22c4bcb2897b2e33abb8325654dcaf15923aab8c6bdb322ee1a54bc65cceab2b78a986eaae4d89b9572ee16eac8ada5ebd821eab9365bd6d2162da0dbb12a99d62daab952ba8c491d19719ab287893732e4d8ce99723a5487f82bd6521ebbaf62a647cceada42c4e469d650caa3a32ad6af212ac48255576141a56d57d6303349b15a2a6ab99e2ca156a9a1e23a5f4b689c99aaf856cf12fc2ee58d0f0ac92367cc790f55c58c5ed613123125ec9caf243cababe3e8b18bd96333c8789c8c2ac613a3557b0cd55d5f4c454c878c7b3e21e6bd631c921e6644e5ab33eaf822cf521e334334f155c8f0e747cd3)
(k 9 16 0x1b60c157ce717d2da2fa674b692e78ac61b65185b55f25e38a19557c2f465adad3ade67457d893ac2fa2fa564cf58c6251f34c3343347c9b62be798b69e211634ce755c2c63bc664b198ab895f1790bb57d9530208d176ce9811892f4604cd2debab02af8bf1ccd918e2ec18a6c95e3346d8cc8af2ea77a3a0af24caf8c91b6b1aca0b2a1ec0824cc5033d8119a6295f594cbac6043cc560466acaabaa615e3bc3bd5b17517556d9f023cc16741ba508f55d465c19a60b82578ce891aea2eab298a063cbb3059d0d50c1334af0ad1723044498f19e5d8c10cf31ca10bb182b28af5d4ef1950f51c163cb9aeaafade0bb26ccb87895b1a72eacb8c49761e26798a19f5dcd986795b69cef1d332eaf8afadeb18b29bf0bf1762eab78cf0e72bc5d4f116f334c50c50c533c57b2e2de3c42ca65d9b3345d85d46088b2ec2ca5d99708b6f4cd15ec79de0c1142ba98557d575653704c59d6247355f0ef0c11a6ce87997a2c66c836d3708f5846399a26e2f4e75941b29783025bceb4bcb1b1e60c2c2c2aee19f5e55f03d437563302c48c74bc67c638d95dcb786c8638c52f27a86b4f55dd5f5d42c231d7712f0d35dd7b17755c172b98978db0cd3fd3758d6556c1de1733bd7717318a5dc6143159d0a15d55b67ceb0d398a18abb8584c563cbe8bea620e9b9aba97d57c63cafb1617d2b6c799f2eeceac60d90e72ec31a734c53167a97357c57af61562c63056518b1d373c9885798a17b3d4afb32c68af86db1a365751972ea6e898afa1e20cd604334bb3bd9d5bc334b2865ccd0cd654d28df98f595cd0c50cd3bdbd18939e0d31de66acace833a66acab7aaeac82fa9797731ec4818a9798f24d6316365c12e5956357c63c57ccbac66986995f31c2e64dc2d2c4b1e6287a98b34c31ac58e9aea14e23dab57c5d57743c18f34d6517e2caaf8878bcb1eceaae16a4c465cc698a2a56f54d39)))))
(br 202
(br 164
(k 9 16 0x17703eb662864aabe2ca4dc57c738d915f35457d372ea5dc6e8778e750cbb06a9791e2af99733e286c79a6bd8c78a9aee19a35e4bc34d3909f31d811615a55f28616960c5d45a54304eb1e69aa6db85845e56927225ecc8d357c57d7706655f5a5430a1a5ebab3e09d0d357d7d1fe514176af9754dd7b3ac1435a52f1752f6ac89baca2e6bb85a4d58d5aeac786ad8f50cbb989169356b6aa61e20c72a65858134c2c24e8dd0bea72584d35a44e42752f12a5a59917d5ed5f43c39c65dab16d3c443d7b1593bc3c4778dd34c7b417d34cbd1ba1324eb8a2fa9c88f9363bc6e8a131ca99371751755b4508bcafa334f111d0bb14e7a8dd275b30be9a61a6cd8cb99b5d448ca9b565ecbbb3a2986e8bc997334bd854d9d0bb99abe866adad58be8c709c9a6a9b7a2a63d41e2ac9370f11b33d57d65c355795d46917d17a3cc6a8d909d37465cbe9ce4a86e8b98d356436650d7932ea986e97d5d46fd7b1435dd4555c59463d5315343c63dcd15931ee185dcef0ef63c5dc8798f3c5230c199a454db8b095339c3bc22d0b3c434eac977605af10f33e5dc5dd7b17b33c31d834dc17a758dd06cb3a1ce8e87a9aa4e87a96a4a869d5f18f33e5dc54c605a71aa21e375890ff5d59713918e3755f74c6242f57513a21e5dcd90a135466af219f1a719a77a6e33ebb867d773fc48c698e7386c78bb99717767cc7a1ece9431692be8f8a60f51ba698eb18e04d9a6a993a1de2a69c99a674bb8a92f657ccd0e72f4274c919d3742a5754dc1a6758c19deb08177284cd3bcd50c908b354624bd8d321648cbd11a2ee668d6abe33ab69e2348668dd34e34eb29531651bac786e9532caba8acaf619d3357751563)
(br 161
(k 9 15 0x57863ccd0cf1ba1b215e6a97363c77863caf39cbb5641ea668458778db1ba4e86d8dd5d4b09762da4e4a29b205cccd3bc918d9584af5bc1ce5f417b63cbb5cc1aabdb2e19e2f65daceac9532be6acd309c97557c2745e84b85c9766aab21a6678ac99a09331e698b696928a584cd2de7782bcb48284bb5d5592da514dd0bdb1a13aba812a9cb1aaf96d15954c5d5613644e44e57d17b1995d41babdafaac8c795954c272acac21baa29ce8784bcbb8b08c7b22af97d5d415e1766cac2b782f5610bd5d4bea720bb172325612fa5bd6704e9ea0e74bd612deb480bb2deb3a5e6ca8a17563c5d497b6e31a31e538478a76ac31e9cb06878d586ad45274baadea985786fd5f3062eac78ba94565c5f40de22d8f2e57b43c63cc18a2acedb8ba8275755846fd7d0dd65d9f564eb05d97234cb78475753542deba8db274664d915e34c6accd1b53565d96f1ceb68ba8778e76acdb85da2a176b7a3ab086757d4e4354975f4e7392beb2e4e4d30d322c2e4a3034d1f23c1aadeb2e668584a517523ccb9b206c9e63748b45434c6f4cd2725ec8a93a3322f2b085ecd33326f4705755f4bb56434cb88d917d3340d55c4f9374bb86c8529e634c6e8699ab15273aa615e1613bc7999a19a5ec9d17219a6c822cd9146274698699762bcdd5654555c37473839cd7973364778d51ba9786e8d52deb88ceaee1761b739c39cdd10f35e5ccd91de9786696f35eb8977584af85e9750cd17abea7219734e7385ccbd1ba6345d48a9b76bc1aab999a31a31a5d8de8e747d7d63c31e668d942c2e469cd51b55f55f56563)
(br 162
(k 9 15 0x2a654996788db0ba9726986948a9a63c4508699322ecd50f3058cbd9616752f19d5dc34d53032eb795ece8ce9a6ac9e2085ac62b2abb3a1770f342d9d5bc6745955719d54cb39a60af2c6594bbb3a5657b3648d16105ecceab2b785659d59c42d572ee6c85ec8aab22ec3e477ade6a824cb51632ae4d86c952a993a1ce04496ace87989b19d234990d09525bc32ea98d0acace8bc9652647d13a6c8685752c25c8698699de264d547458432d572c61f24d81c57916307155d5918b2f2b09de34c2c215e599122a65482b29c94a0d9584890a51612dc698b09573bc711532a4356d465d6f564bb9652ce0ef235570c09570c799b65d6f564a993a2cabd82a42a57d59cab87caca54dab05f4285593c50b08f1791d9564a1165161564893bc35256489122234b71591124d831952b182c6448915ccbe9770cbaaea996534d9d16517d2cab195307799758cb78af56422c2bcb1a16b08b0877aae698638f907111f24450ab217615e8589b16e6c9aa2de2c6176b998f0ef3fd651735f45f5530f30d33c432eb989b97d2e6c598117317358cc094277ab29c8fa668b08b39630a15bc858ab9a62ea2857b0d3245591532b22c62a65658167425cb78a5112285750b7a1613a69ac26c85ec42d575c4216b8ac65dc2c669887ae65ec27c69aae2c65ed6f564605533e4dd)
(k 9 15 0x1631992ea58d790cd1972c6778649e639d651812e60bb09d3bd7543c0ef2bc6eac21ba274be89197a5957517517565d9d5bc26c778f10f128c0cf3bdbd0a5664cd0c52bc0af315732ed570ceb0667c33c5bb4e1761e2314e72eda719a33cb78b099d60cef1a716133ac1b661aa624baabe09b5d44e8dd31a3340ff78cb2b3a183675bd6159758d5909d0cd57c48d770b08d32f42f5630c716336ccd5940788e75e462db557d635f416119d3c4c519d3648d2fa2e655c658f519d1ce33a6998a1732dece9b24e8738ab96f4c418a9b96f18e5f57316318d5bc315570d92debd95f62c58cb795f58413a58cc567462cc797317365c5f55734cbd0f518b734e09b52c23165ecab8c597d5bc62cbdb0a2fa31665c63ca114ac2ac605098e858509de34c62ae6e4855d7319931613a69abe0ef18eb99852c2b1b662ac2ca60c2ed0b0c7b0acbac62c632ebeaae5bd9d335594e4163314eb18e43c66460d63584334b0aae0b19d66295756457d751631d61b221ec68548eb15955c62cbc8b7b22b197a1d6173634d92358918f2ca5d5b317363d0f2ee31a6756f0b7916cb8458cd55c1e26792f18f6cc11a67b2e5bc4dccd58cc51570738f125c63ac604eb5a1ce2f26cb1a334f543c19a6646ad751ab1793356319cbe9d6af8d98f50eb63c57c162af9d6d58c7b2e31e65c32eafb16b18df8cf2fa58cd599712abb8c583d4695e4334bc8cbafaceaae69a720c696d22c4e9e236c23a272605bd15211e39cb52da274d318e3c55704e48b17d2ce69b562d24e84e96d5bceb4c553))))
(br 162
(br 169
(k 8 14 0xe71b62ae518c71ab1ab6e4b791d3ac0a13fdaf58c69cd586050f5d43566f4beb1e644474beb32ab858c5697e29d39302172548cd17e23e24cad43c23e5c8538cd33c33cad0db2fd576cc2b45f49c9ab2c64791f65cd30ce9b235658c1e2abb5e2ae8786cd5707893955dc3066aaed5b1e0f155c9cb2e699361ab3046adc53321a6cd83056f03e4a96ac2a4c11632ae69aface83659d0d3ac655cb79825c42fa2b59d16f10f34dc5265910f95d56d08b0e707911678a1e28c17d4e48f0d5afa678356549ce879a60b99166a8d91b6b78739b72e643c5cd6f3ad43)
(br 172
(k 8 13 0x528991f428c9d0a30d318f2ec5bc5d9b6568518bb2de4e808f2ecef1e65699e608c68e68e73043e8d91a61deb19761b255c69b4a1deb7b3a0d317658d9d18d5bcf507317632e19ec686796f674ef2b48d05bdc50d36748d02bcd317631c34c8d75c34c15e698f25195a294f10bb0f134da562d5710b70c33e85ac62c6cb82aed28ee5d8878c7aae31ab191a23a6357b75c2ae8e8abafae086748e8ad2bc638d3176304cf3547142ecd517b0993d4b7981634304d283acbb34ade95a0d53651d047cc7b9a3b27ab1a31a5686a8b2982de91a5c8365612f60a321e778858b99de50caf09d157284569161a73bca19d61d62865784eaaebdb9e14334e508e691a316b086795a10f2ca69ca16756307134c28408f10e779425185194a0d2568a18eb16e106778249a63b820cef1a667865865d9d3bc8d304cd)
(k 9 14 0xd32c6be98d59c59cad1675b436c508b9354668c10a9199694ad5f41e656b7a182b6aae0e6b1a46ac22c20f355cd5066b3a2b442c699630ef2c6b79aabe82c26aae21aa3645f4d317d0af34ccd55d8f474176b396f1675cc50c19e7885d9de39d631973ac3ad6d1732c6b7afa19a6342e687ace1613056f03c4ad6f4c685d8cd19ebd85bcd55f48596d58d714bc16eb89972ce56cab8b796367433ab09712c66681e285ac634cb795b6341733bccd1631766a8eb2debe8abadabb82fc2b48e96e5b5670c119a2ec699971deb98b68bb9de0ef2fa3359916e6ac23cd363d5b0609d635415e7391a11acbb3a2ea8e9b21972bc6099a172142173334ef3fc4d8b98ad2dcbb05bace69af60ef4dc23435466b56b3a1e36619739c9c98122c6acaf0cd28c5db1e1b65f5773bc6fc6cc7987ca6ec7af62fa63c7c8419de36d0b04984995a316132bb9975f46db4a6043045899a69aae12f17d5dcbb04c97d2ec3bcad2dad386dc3fdaf12f08d33da72ed9d0284ff2ed970d50ad305150ad33a9c85d836ebb9de7f8d91f218211a6c8712dc0a33bca136ccd58d65)))
(br 161
(k 8 15 0x33233ab4adebe8d2aae54cc798b0c12e55719d6641e23adab15eb7ada356c68b8af615716d3c42c56f57d751ab2da06aa62d5ade0d557c5b56966457c2beb78f15b59f16f5d42dabe86656d57ca98a9a3a0bb5f469aee2ee1aa8eb3aab97b5245d457cb7afa69c5f4afb121aa2fa5cae21cebb94958c1d6c78759235bc67d772ce2faab83127aade34c6ac36d9f3ac67d7557c6a4754e6b12366d08608cd6645f5b517d6b5634e439c5f57106db1a58c67d7d3ac2ea19abeaae132578bd1d639d1d0cd2fa19f5f5635dd6116d08788aaf62e65d82ad0f2f678b1e2f6675970eb1e2afaea18f5ec57c6e43c4cf5ed0f18f67d8d060b4a674de8738cb8af37ad286085d99e6f59f048cde976cf99d0cfb926959734d7d1b33421e2c787358b65cceaeaab811f75c5dccf67d7d17d69c33e625c931a69d5f0daabeba99d58d59)
(br 164
(k 8 15 0x564264d30638af4751505d47902aa3a5098eb7834d5925c5a49d17613a2bc6d8ba9aa2ae156739a637abe96d2a49b97518e1524e8d33acbd15721e58c39cd307996f0f355cb1a3a6a96a13a0d295a5f4d51e46e4be8b12d41a62be2ecd56942f46d0ab2d434c9d2641b64e8c70c734ca93d41572debe9636e42ee295392c45dca997d6745dc1eaadb3e2faab8ceac6c48979832a6ba834cb19756256d1631575f42f56d1636742f4b68a513a17b26ca15d5593c4594624b7a3a34aab826cbd5d456431e8eaae19eb18acade09d34c6f58954d9d0a9b3ab6857d7b2de5b4baa5e1aa564cf9812ae2beb79992c62be2be8e93a5d55b3640d2588bd9aa17b34cb783556558da70d555c3c43727f8ad9590ff58c565573bca117d1b954ca90eb16e2de2b658cb29fe2debe9de34cb16742a43483ac699575f41feb18eb594b14e4cd)
(k 9 13 0x5b4c48db0675633c42dab19824b86d95f0f126cc712f11d12f315971812c65bd6d31234e6255f3ac16733c5f55f23eb18ceb02698698699150db335650629161a67c8f30cd3c56d55c2e49195f2fa0e76cc5846f4cd63c5855f2fa2c619adeae28e8b28b086256558cba9d631c6250f19719d4755754c33a6f49d15e1a756ca995f5d43c4c0a1e077a3aba86258f634be99d5bc3040bb39c66b7a62860abe15e32ede8d99825ccef0c12a662d7555c6745bc674f162456cb8867b3a6285d4b91e22de6a833cbb30455c67565334ef1751756d42ed850c4baac6abeb1ab29b83125bcf567462c62c36cbd19a639610e74dd650ccabe1de3663562e4ef1b6af8af9ceb1afa2f63d4d93acf52e60c73fd23624c0983056b1a17a1895ec3ad9f634f518d1a6c0abe18516f48c2f57507aa46d6b12b18c69822be669d628c2dec698e55c675631a6bb86645c95a6043acb18d39ea5e81fe778479d65899ab2ab610f1b62c655cf11631ea6c8eb62416531cbeac63322eebeaae1ea8782fab18c688d6ac673ad5f055a1e624f5634ba831ec5a1eb28bbafa18b57cbe97732eb18be8ad17d334ceaae69814239cc086997a5d4eb2c458c4c58d6243ad9d02c5bd2f4ce8cd594c554d39))))))))
(br 188
(br 69
(br 172
(br 165
(k 8 14 0x9f65c798a399e17b50d9b0ef3fca98678ff3021e6c59970bdaae605cd59455c6a8c999f1a5302cdac2c283146ccd355cc49932f465c7f95301de7fa8ec98a9b2eb286cccd0ff625856f4624df8c4b5e1e239c34d8157c0c53d5891deb7864db9302cbb1a0c10679e24d8e56240cf55caf9aa2be668e550c1726a8cf19f2ae2c6c999a1736fccb86cc6ab2e64d576f459432c559aa39cc49ca778df8c9b3e1de19a67aae3368f8354cd172af9a6be8cf9931c518b54c65ca98a98e51dec9891b3e60864d5339d570bd07f9ce54cc118d3646f4c699f34c72b12b686a9470d93cc26ce70c52bc51ccd16d3fc11a1e6b7982326de99e19733d6319f32e36a19ea297d51cd303bd6f2bc2bd9b0af136738b79fe173326779b30ef26ccba8e728669890d99a6cb8cbada0cd33cc554d9d)
(br 155
(k 7 9 0x1730af5bc39d631890c99b2ab96326c91ac643c334c99d6246b78ab936cb8d53dc758af58cab9ce1ee2466cade1633c4cf0eb334c50729762c6638738639e6335571810e675abe2ca33c55cb28e730447458ce71d6628788ab2ae64cb78f335464c3cd570f30e6b7963334ef)
(br 163
(k 8 14 0x1816cc7994308e9961b2ce8ba8ef3142c25b99a5f5930b2b26584ce86a8c9afa2fa66867c9d19f3359d0f333e56a8a23a2f44758b1530d94743ccad1610cf26cbd64d7534c674cf86bc69cef64c64d7319362cc78c9b3e2862b4f15d4314314d919e0ad474cf9a619e69477b3ac09ee1ca2bc2ca759820eb2dc559a61a66a83366a9651f2d28e75d4c08cd734bd0cf8eb69c1d6569e21e2668e18e73fc326b2973355bd05c9a6067b26739aa2ea31e6a9813dc514eb0e29d666a3abd86c8cd07ba3ad2872b3a6542dc7795f5f42be5e91d5d56f0b297a2fc364cb1de1b21b2579ce1ce2a6659ca19310a5e96f0a316f2bd1d1935f4cf0bf0bf2f45c84e8cf97208f354ad1cc6cc6958b326172cf8bf25c1365e8ad172c09a609f28c858d519e1ea698de9b219e1aade8af99617d2f4d33cc0c6658cf0b934ce533557)
(k 9 14 0x699892da3355711f6343943acc5216b780bb474d557c65ccaac667467466b0219d65c43d8f5d45d4bd97364c4741ca658cd1aa3dd7d0c99a5392728cd5b41e614a67b3663ca990b5d56f10b042d93364b798e39a34a2ecc996f674d516d33aa987a86cda535472afa13e1a62b4f32a666aaea4828d9b0a32c664cff0b318273819ec98579935ed670e75cc1d6394ff11d3cd6f1b358cb70c7aae4d823e59ace3cc39cc7aae21e0932fd5723e30264cabb1e65d530cd081172468c133cd30c10abb665bcb199e1ced38b79fe0c1172335573ccef0d30b3b3ebd8be8cf9936bd630cfacecb8cf97b63c3cc3ccd51ce1b2394334c133c1de39d630ef5ccbb173173394c70b915a334d355c1822bc72bd2b7a16a285799f31e578599ee2dcd908599a5d8c795f3ac3ac798d930455c6c98a1de72826d7d31a54c77867c5ed8f2bc2f4f73ccd51972ae21ccd98f12623a48d5f15f2dc558cf9570c1172335973ccd302e450b1a8788f98f18f2bd7b0b386e56766d4531663cafb3e11f31ebd887abeba83055f06a97a2e48504fabe48cbb0a114a1765cafa0bd90634da50cbb7abe99aab82faab8ab97d2e523336336c7b2634e42d6333d43))))
(br 162
(br 163
(k 8 16 0x17b36426c7598239467c4b9a62ca54c69b2e060b26758d32a439c3cccf0e734c5ece51de1a667c57b2ea5869834d6536434cd506caca69ccf6941b22f6729a132ae1ade1655ec0ef32cf135455cb29ca316a990b1aa316b28b12e47589b34c55ca995215334c3bc6a9a532c4c86a8759a672875952ce95a032c73b42bd8d09a665c34d53069b423bc2aed0b2e728778d30eb65d956749d0d50549573bc354549ce698eb064cb717e75863d9334c60419eadb4a7b99f2de34a39d573651d0f70ef3ac173354ef394394bf16f1aa608c999e0c9ab659ca5bb61522aed294b1c132ec9b161de758d2b3e69afa2162dc2de858528a59733cd7b0cf65cd90d93c433c6590b3941975cc518b095ea5827c6794618b2bcf31736cc85aae16128c858f35bcef1650a53bc5485ccb2af65b8a996565ceb0439de3168f87a95732e678cb8cf67c6c43e458ac22b581079b1626c8f34ccd)
(br 169
(k 8 14 0x27ccd0b89965882b49f2e460827c498b89fe294cb1666c86c99e39c25e1ca21e738eb59cabb66296356b89fe326b3b6662c55d910d9b22cb8ce9811ced383fd6706599eb78b78f765c738668cb3ad9b7143dcab85ca1e19a32ceb63c1d655cb7996394152759573341525a8a509b3946699ebeada16f17d1362e50f18b2accf0cf3cc2946686696675a861aa14a5bce51e617d32eab8335576bc5f56f055db36bd6333c33cb19ce858b39570cd1ea678ab9ce43c33c2fd6730e1812e50f0b947c2e48fb2e4987a887aae2ce3d4cf1633168f8d78b399e47ce710f09b39cd7b0e2ae3168fb2ebe87a85f5570b937ab6b1610e8e83cd8b33470cc09971ce4d83d50f0a719e4d84386c99e24cbf6cc23ceb63cd3)
(k 9 16 0x2ae2ae638ab99e1572e4d315736413e63c67cd99e6ab85b9b26685f5575bc16e66866972b08778be8d53c426ce758c15715a2aeb999a5bc69d633bc2a4eb15739c0cf1a6366779e61de858699ceab8ab8f75bc3dc85ab6366b19aa1b219a364364e755c55cad0284e769c8580de579e639a6785a8d339d5718f5bcd50d916f2162dcd50b715273ace0528b73bc7f99a33c63cd31cd35473ac2b8a3a31a50c335731734745cc858b7a86ca811ac69b24742e6bd9ce1d62eccd19f1735eccb63c2f6578c717b0bb39c87b6650c31d930c72f67982cdb31e616ea19d6b385296d1fe19a32c73afaa5811a678d95ec7590b052ae677832c69cd95ec19ebd9aa738a1830e4999619e739de1de85afa2161ab32c5d8e799e42cef1a73f678c85af60e747d6d5c5634bc3664e4d30e726432cb10b19de1ce6584d9a6608508af64ca132c2c4d339c858679823fc3fd4b394216578b71d632e4d85f8c1684326bd997176c78738bb32e7f9b209b42c16e63c9b76cd28d995e0bb58cff0af1fe15ed0a966a86085b8ef2160bb5ccf70c73ccd50c72167287998f34cad0d30589aa3e4d89392d4394296779aa5084bcef2165c86a8cf0e50b1354ef0ef30433c69a163686a86a9de216728d29a656afa0990990f27a8e51f25a82967396a1323682e90a15e0f332cff0ff2cc7589b234c114b14b23464c6fd4b674b10eb2e43946995a2ce66c59d930d352c58d970d30e752c3e56361c1c139c67b6642d576c56d0e71a60978e62c67f8ba8fa5a87f90b284284214bb05f96e4c91a6c8ad1621b25ca3a25e1573bccf1a632685855d8f1a60bb19e77a5e0d363d0b1e62e85190b067a16b18679a632e1a66785d87799e3ad2f6cc2c65b475a5e1de85afa19e34c5d8ab0d342c75b1e4083cd870bb1e614677af632e32ed3ac61823656d3fc1e63ad67197176b987f8eb56c2eccb9a758cb733565)))
(br 164
(br 142
(k 8 15 0xcfafa699532de5a8bb19616a6387a97a05bc7f8e277b620a912f28e429dece8ad3342c633a5b5531a557c6249d2f4be85948533a16e5699a2e62f4b196f1b12daa997e17a334d3034a65abe5e85b95f334c73ac33c699ce2be33463819ad9abe69869af61ad1a76ccad98e0f331c5a8cd55c2beed83cd5733c6689357ca3b66699de2ae31e5d9ea5bc0d357c34d572de778cd176cf824677b2a54d6305ed5f30e55cd32c604dac6af97673848c79afa1a6a397b2e634e2aebeab654cb79ee6a816f714ca953204711b12ded08a98513425bc8502ed7b32626eb1aca0a2a9b3a15b2a658c8115b684d51471871e61fe75abe176b28af98e0eb57ca3ade1362be61cb79d63fc3d56354c9915f2b62f655cb1a6e26ec98b1891aae638af95b2c67f96f624d9)
(k 9 16 0xf10d39de5b95306c4c757c205532fa16278ada04d9ce1cebe9a619e5b4f485e9a66e419e5e8d315abe85e85d4bd0b19752f4a933c2f4d3624f1079abe51ca9857ca9a721873bca9b3abe84bcceafa54cb69b93c4cd057aca51d572ca5bca9b3a0f157c578afa962eacfb5a0f161cc98cf99715e61d4b0ef5bd7d1652beb187b99f0afafaa58778f75bc54d5716558c870ef1470d9b0a409e62be3bc15ec39e6be99a6a83495f063ada2dea3962157674b6b120bd34e6aaca0d35942c56d14a2ca5b4c7936a99ca9883e8ad6244094717d2c45489d2da6585697e16f51caf96519514734d7d1952bec7acaaf9312ea69857db358c5d58154c4bcbe95f0815bd6d2f409d2c4528b68d32f5533943cc2f4be96d57c2952f31c5b4979650bf16d1025e8a554cd90d8ada2da2955315f2b654d2f034c42aa627c568b72056516551c3565bd3915f6542a69cb262a66559d2dabe99a75833c61cd55f45f4adb1e0cf2dac49952fa9786686397d52cad9635942eab495719359467d7d17d5bd470b30c718f34c6559726cc08c78c79360cf26d572deb68b29750d321e2faab8cd6541ee34c66b1e19ecbadad98655890cb5b46c8879a6334eb19532e61cb7ac6a99ea17551c4bd890c3b5aaf86695f65457d6319554c3545e854d313946c8779a70bd19735ad3abe668af8668919763657b04e4cd65c3355f0bd19ad3ac6caaca2a656c0f11d6c3a62af8cf8d55bc0eb6cd5f3346ac65d536557d14b2f62be3c4a9875ade658af95314b2de2dea99ca638b79b22a66745699a16f54c62466abe595635b4ff))
(br 156
(k 9 15 0x2ecff0cf1fe2958d2c61ab06c9eaceb3e62c33ab39fe2deb1a96262ab862d4b19a3ac62cad81de66a96c39673fc1cec387fb4eb18668c5a6218e62cf555d6503bd63077aca7f8e752c48d575f4614b28b1afa0c0aca5cc33d633bccd16336419e1fe659ea33e604eb0ff33433c6c8eb58d5b4bc304678e70e70cf3c4bd1ca1e20c15f46acf134c63b5a1ca32ab18729652c6365ad0ab96521672afa634b907786597310b55d6314b3cd7d033cef58c79aca634cd06997a3645cc6c96e56ceb18118e3ac0f30f32f4cf1a90ef16339d7d32dab302a5819a79a9658d653fd5f02f55f2fa2fce510b1e2294cd04097d1e26699e39c57c628c383ccbd1e2af9a62fa6681726997a3347b85f5ab31e674f133c2f4c7865448dad30eaf9895942ae69b3a72a6219e195312c79a60e76242b46f4bd18f334d3594654a186999730ed98c3b161361b239db36258d3d41b29b86acd6abe27c35ad5865ccb4bc4faca4086299506997a40a1e32a5d443cc48d332e0d5b025eabe498cd7140b90e73158d2343026c84099613632e409a619621e699265e8499812b46acca9972de66b1e2be3026286cd756245bc4dccb8c6abed9865b1eca94a19a17aca9a92c65bccb0ad3045bc32c2c4bd0a52a5ab3355f16318ec48b78bd50c0e7654b1abe1976558f34d7d3ac09726e669d60eb26c36475996394364c719ec482fa0fe5eb565bcc68c6858aca2f4cd18e758668bd05eaca639ca19a36ac69b20bd29658ccb39d5f3fd53)
(br 178
(k 9 14 0x12307799e19a19e6c9e618a73a3a1a60ff31c738c99d632669b0e18f64c698738d36cd57069873b26d98af9875f56307598a123264569a63958103d4d35f4c78409d6668334c08669d6af8758e73153754c0b933cef0813942e4f30e50e533c0bb3352f0cd33cef1ceb185e8ef2c616d54cd3055cd354c3646aa5e1a6738738304e70b933d6d0b934c930ef1a616a73afad98c382a669afaab86a97d4bd8b062c2acc161ccb9de32c6c8c59572ce67a467a8798e51ce16a3cc32ce71cab686a8cd1b21b2334f357c041962304304ce942668d51a42da608ad163354b93bcff52c1816cc8706cd1d54c9b0b966c699af54c655a532e3bceb1fe18a1975d42f467b6669b161bd3bc2f454cb0a3a69db33160f56f43bd1d604f718b0c59a6c986999a1a562c69c19e69b1666a621ce8e819ac59724dd810d29950cd62c65d931b1604b93ac2cc669931e67faf61a636454cc5a621a636698879b16668d9869aa6475811b5033db334d530c9b66304d2b167aaae1fe2c26686c8af9fe19a7782f59334d8b52d47)
(k 9 17 0x16d032c668d33bc738c49ca0cd684c49e23fd6d57c32c312788cd57c356af9aa0ba2be1ceb697a678d89a6be8be95f0b698933cf117d16d33cef1972be6a818234b1272a461a62c618f315b30eb65c858d992334d8d19d19d3ad1d16305eb12c3b5a0c38f1714d88e29b139d5f0c742c699895f40d35a5930d51caab96f0af99634ceb65463aae588b31a4bd1f22ac2f4ce9a633aca85e8b90a53e4cb0cb0cf1967cb12728c489904cb62625ab09b604c799d3c43025bcc78b7b4e27cbd15f2ce5bccb3ac2ae69814e4399e10e628af95732c2be699360b557cff52c5f452ac6152314c78c13ace75b553077b1e176be8af96e30e54ca59573cc2fa58c5f55f2a67898f2ae67833d5f2a6728af8abaea4743bc798f75f44bc9195f2ecd50b395748c48c5f4ab878a465e855cb924cb9abe2be55d5334d430ad06a8c997a34ecaace57c2be698f72f6d696f0b797aabaea2d25bc5c5573341fe66466ad254c42cbaadece86985a4d3326326695572de6a8658d33ac3ac6a99a8e832c3bc7599a34c34c65b2629664c3d56f1433dcd55a57d51c14a54cc782f4cd12f3659504f99abea861c35f417aca9935d4196caadea3877832a67a865f43663ac85afa654cd4bc918628eb19a42cc4aa6b18334ce85897aa394b0698cd6cc1753143158d1a6d99d6a9b020528b95f426cbd05195f3bccd0d915f2f42946248d6a457cb93020529e6af99ac6a9615f52cc98ceadea39fe0ef3cc3343342e4bb18a33cef50c55c3cd8f34c1a679aa63262de3166995719533234cb799a77a8e0cd50c34c2e67799f32d473ac30264c604b551ce747561))))))
(br 83
(br 162
(br 169
(k 8 18 0x6d99a31c9d1820eb2945f4cbbae2fa878182be9d6136879ce2fa6cc39d0f32e2fab78f703d49b33abe9d6e18738cb1b633439cc10e28c164cd90b113272a96b685f57f43ca59ab2e651cc98c7b0eed8ac88f15a63461d1d2fa0fa3d443cc793673b1632a2fc878b297d2b2bf9473ac3263359917d2fea5aee3165dc62cbbb1e0e75fceb65c55c3187f0872fc2ad1f0cd43c2a4cb99e09915a6d97f11f2acc790f0a59ea3c4cf1e42b43e41c48733a10e678b1334c687ca3ac0864cce86a865932d89391f4674132ce9622a4354b52343d44d8b5274e76cc55c408c999731e4c9710e4b5666431e67443b86193664e75fc7247a8f113633557078aae16a33c73b26bb864d7f19ecbafa0c59cebf9972eea5ada69867855ccf0c8b268f9a61a636cf730e1eeb784d8cd18f34d0f0c119a27c39d0f0d95bceb50c31ebe8639c308f8cd644d31c333c34ce70d319ab9aae61d0b)
(k 9 16 0x788ef07348d5c58d2ee6545dcd985ccbb63d9d4bc3bc694eb19d34ca5a8e0af50c3dc354bb1d615e668d35cd1d0cd0bb0e53ac812bc7fb3a4686c8bb47443cdb9935f42eccd5cc6cd7f09bb0ebb8d28478c9b2e668bdb020ad694be8c999a4b8cb8e73023ccaf0b996e11d3657b19a0fe3bcbd9a675a8e3660eb64cad05a8af3543ccb9182778d982c59351c1c451cf32b4366c3836aee28ecb87995abe9a61ca2e619e519de19e698db3354b59434a32eb9ade19a2e62e66d8ab1e6b79de42c5f42e6ce97d2fec99a631e1a5326698ec9a5335475ec5bd371471935ec37ebdafe33e5fd770bbb66ce85fcd317f675970ad1721b632e39cd3354594ce982172304f33bd4b08fb4e36e176cf8af0af34c34cf75dc3ac87b1e31ebda86ac83bdbd0cd63c2bc39c35456bcad9afa1b3354ce8c79a62fa2b4cf17d1a66d8be8609f2798c985c8788e52b460afa1423059d42c3946d89f0bda166799aac87981a5930608ad52cdc860b4ace86989f3341bd50cd50f7694c987bb3a1ee72afaacaee0679debb8e72163cc63c37e699931de798c9a161726d95a0db0e742d93063db31b642c7d10b2b4d30ef3cd7d0c79a61a6858858c79a66d99ab28608608d564c32c5c9ca1b65487a85693615a57856856a96136275931f26984d86c95e14b1523d59334c8d6743bc728c59d332e32eb98e4b860f7b2ede999382c983e8ad694d35f40e533ca30e536c3545890b0ad36cd33354702bce71e633a3ccd36fc147364cb18134a6982ec699726d8cf3e43cc15e5d8d29a67386d9426a86a94305c87392e2ecd515269afa173146778cf1a61966d99a8eaae1722b464cc10d33343fc2d4f31930b333c33cd30e73cd77077a1636c5f58f0bb9b6d18698609ce1ce858569b6d983e4b515a304f355d650342ce9b21ce608304ef3354b4bd6d))
(br 164
(k 9 16 0x70c48c9d0a55b43c4ad09190f3c4738d52f49b867ade1ce09d0da6a8e555cb7afa07890f2fa21e5a4b7aea5e99e34c6d85d98e5d8da34c5aafa16a2fa5e95e0af6745a91a2b4196408870639de34899274d51470a98c75b4569621622a6594ad056ab218e58ada3c8578bd13a509ca9885f42a6b79ee14216e9baca5e8a993a04d8a92f4b6aa62be4e9962a6698274db1652a62a4284c3abe5e98e1a62b45e82f44c4ad0b15b5530931872f41f4b157c2f55932cf115f159137594b797a0a53c443d535b4d93ac61c5d89d19e18954c2b55f2b22fa2c56d0bd33cf10bb36c0bb5f4f135430e7597507d17a7882a9aa17a4e98e17a2842b2b796e16e4e9b230e28ebd8b2867d595f54b2de059bca6557d57c2faafaa62be54c2c56516eb69ca7f8a996510f32621eba8b72f430e569690d316eba856acad685a8b10790cb2a4698cf2b4274274db1a64c82a83493a6aafa0bb19636c8d0ba15236458b1216e32c6d93211e568c48624b52b4d30b4aa6baada7a8be96504e9b62a6594eb15e34897b420af0d26aab22b26c823559152698478479ca1e2a38b71ea047946be869a8e7782dc8f3ac5b43ac8f3fc194c28ad2da529626687589d19e36c6a8af0eb1e6638758db3dc3dcab8af96f3ac55cb795e1362bcbb18e6c86d86d9ee2be2f657d3715f31ca99b2063a2a25cd2aae6a8ce86ab4ab7835585274a1061cb79de3d4c71d634c750bd9d60cb0f2758d561c5dcb99ee1b23549d15f34cb70b50c70c725c30e4c8d289d25cd32de1325d9aabe86a8a90a10e2758d908515a354b13351d)
(br 156
(k 9 13 0xd69a10db0ef3fcad1fe2f4f50779fe66aca62459433c5dccd2e6778b29a6be96f0789773d45dc42c7998f62c3d46698e4dd652faab859439cef3fcabac22ee55d431ad2fa35a5f469a6232ac6827c589d6668b998d5dc3fc6ac6ad8906794234c66bc67a83fdab0e72f466afa19ac087a85e9fe3343357d5954b0b28f57346657d55d5f0b11731735f4c7832e5eb66335650cd0d365c1ca5eabe315810294b163439c5e8cd5f46b5815dc6746287d5fc5f96f21e21e6ad5f2f4196cb8d35f434ccd654eb0e719e2be658608608d597a2ca668f3afaaf9d6302b7861d5f31c3ac3acc9aca1d6b7b2e7f81ca5eb2a6b4c482f4e518a193394ad594182738cf1a6be87599a0c53ac2f4db1ce34c66b1a9886546398a34c326e68c715ac499d1953162be408c3b12d686d8a598731c6550f08d136758c50cd18a31c3ad9565c13a3489915a152669a618a1b63ac739521b2608c393613a698cf6258d0ad0ad2d4624bd08117a62834c69335653d553)
(br 172
(k 9 16 0xd30cd6f4c98b6ade63467436c778e719d1fe1de669aade85ec77877a466a86c8469773c4cf0731262cce70ef3ccaf0a115f1ce136a999630a594ce84d8b91feb69b233c18e6785c95a274ef03d49d5f457cbd3541fe7784f9d6669822ca674364d2b26c58c118b2e56d09d15a62c6d4bfb263558d07391a675610d51b617b33d5f33462cbb91f18919767439d6d5fd530d50d539c4087d0f515e4c85dc91965694d51f439c9d2e43046a95a0ad33c6d8ab3357d34c099624cb9360b939c67867aa6698284ab0a333c33c73997594ef0594ad0cb26466b3a2a667557182b687395757ce552c5cc60d0f073857afabb97317767c1b25f457aeece91f52c33e8faf61a539c382cfaeaaf8db82bd755ec2e6bab2617b43c57b1ac78674c58c78e733a57aea0cf3c56d15315333e304724ba9a562d6d2e434c6d99d3346944e8cd0bb5d457a3a19f3dc354609a63943dcaf19a19a3943dc5c4d31972bc1f4409766a8678d519a60b7abeaaea186991d1a55945847157b1a567c3ad9d6045ec594c09a6c985183357d394334be982316286be8d297d39c918beb865786d4a9b7a1f26951d0b908f3546d99a0cd2e45c44e9aa2b4ce8c15f4d355c1aa1ce65cc106a8b919f274e70ad65cd35f42bebe8beb7a1aad299a0ef34abeb3a19d3943bccd0cd304182be8be993674669a6b2a9615f0af3bd7d5bc3c43046c8f155cc98afade11d32c32c6c97a1422b4c51827586942dcad2e4628a998223a4e9a60eb31e386cbb6e67cc985695334cb7b3abaa8e1933ac8787583054b31a64c2bd576249b0ab9ce15e758a98c08c7ade6d9ee1ce634c10f71653ac73aea6286388e8cd55c69ceb57d37)
(br 178
(k 9 14 0x36c798e70f318a17f34c604699ee1ca65d7d3162fc3e473b66698cd61c1ee136729b618a6a8e718b0f90b9605b334c36ccd55d311873fc1933158716933418ac3a6e0992ea6283353757c69b0275aa605199e36cef17737a1b6668878d8abeb684ddb12c2c09d61aa334608cb8d21d63c8be98b0a9999316df97d34c57064cb934c2b4c10792d4f30c98cd5b4d93d41933bcb098106d9de66b0e3163355f0624c157cdf9930eb0b936c728d9326335875b40af2b4ef0d51826683c8ef1b21b266b3a3563355f0a3246182798394bb1b2c9adabb9fea58316bd85c99a316baa6234a5dcad64cbe8bd99a5d4f50cd47419a5c866b26c087f93123a1fe4dccd3025787f8b90790ff2c2ce8cb97a5f59305baf6668d39b1066b22c9b021fe26e62ca98c0b32585b30c531e3bd750cd305b73ac34c54c6a99a19a0db334d32e4316698a999a7a834cf55f40f96042e5a50b1334d30d33651d55c3bc62c6682f58b64cbe9ea0ad5ec31477b1657cff07a9a61467f833cd31b2668608eb05c99a07f5f4f534c334af3bd7752d47)
(k 9 15 0x5b4bb8bb8d3474355710be9ce0f161cd30f116d1e2698cd55c172738d51ca36c699760bb1ca5ccdb5bc13e5e8ba8f139cb99d6af8ba8182ba9aa62c78aae19f5d4eb0e51d6b78df85b9a61e2ab8cd19564cb785dc7399f34d7d05eaea2de8e860afa172669d6b4a8e0918db19ac698319d28615e50cd518265c69afa35a1a63bd7d51d690665c50305e36acc38d4b32bf9b1312be8ed8f119a2f5ad57c48c4bd0f55c7290f1bf604394608ff39c394bd57c48d770f110f2f472b1205a9ce60afa64c36ccd5b54b0c70b798a354f71872de7583557d1d61d6c69821b6668ce8a5afa634d30d4a3a05f3266988e952ce8162ce8be18a34ccbb26c68cd0c9a1657ca188f99334d7d5a45f4302758e50bf2fe69b261b634c3accb3dc1ca8f8e299360432e5c5936746745eafa14a66a960ff3947b8eb1b632d6f0d31e2312674608cb32a7286999a1a664ce755d6d54c2fa34d43069afaa385e8cd18a34cc481cc4f82f5a71b2caa86af8c5839cbd316ba97d51c15f634e72e6a59d628e137093296628d354c13ac2a8e75b0217a0c0abe0696a5896354b077a960e552cc3abebe81d6afa8e668af97b4dc19ac686a58d6245f417ac698e3ad5f54cff0c512e3ac2beab97b18a9b834c3bd6f1d6a399a1a63ad530d304b9a61a6668bb3bc13eab9b617b2ece70cd3ad4347561))))))
(br 76
(br 142
(k 9 17 0xab8ac96150cc528a5d82b27785f56f1de24d432bc5642bc2eead8bbaae64c3fd6f19358cef524a298e14317b216a29490b1972ac9ce5d82ad490be923176ab94726c10a4d8bb56454c27547314a29ee6a8918b09575f455c246abb3eac8ac96157c1595f55730ec78cc8d53161a564cb28acafaab9810c99ce16a31581585470f50bf64c7c8989e6a9857c16a2bda5176ab9aa2a60499deab8bfab6246b19533542ac6a9533d4354bf64c2be55da516215e5a8ea15f2f4b75240d42a439b3a22a2ec6947b857a2a2ec58ce75f42fc73b266a873972a29a613a15332c50c32d47584b298a31c51c2c63dd5313a51cb09965e82fca19612f40bf54d932faa486049d51ca29a67582cc604bf0b33142bcb71769b8c70c9937614b6857855cd551da52a650c2c662943312c6869537286ceab20b726c7f8a509b1ee2ca5d8af18e2165f8ca176268564bb17e31c2b64d96e0652dc63942e28ac95310b09a2842bd472caec87d32c16e356e2ace38aa996528e564b30bb06595e85839cb350c2fcd335420c548d32160825b8e62bcb306990b0d4bf10b1a626869865c5d86a6591a15334c8f0c096e2ec50c859591522dca39663e83dd5728e54c2d464c7d5941767cac610a2c63e96e326ac9360154b728632ca99d6c38858b315950caf0599ce54cac8ff58c2dcb19f210a234bd9ee50b3aa285d82cc5d9ce3fc7995e2c66587597e31c7b87b81ccb18d2aca75a6e23c5bd990b32de4e81e55f2de274ff08a9a5594ac85fd9d56cb7a8a0a157cad9632de6396e06595e2fd572de17e2cc658b796e7b828c624af8e6508b68af1ee658b313663857873aae5bcbb1871fe2caa28b795e2de7b82dcb31964e8b296f6642fc5eaa675b7e14228c2dc9b17a0bd23cd304f9365d85dcb71366382749f32c564a996312f5bcb30eb3121d6b68e72fd93524d9)
(br 182
(k 9 15 0x2ae10239c639d622a2c621cb51816342d55734c2f45bd8d0bd6045f51536c16a698db3165a8bd1d630472afa0c53ac6daa618a6382ac799a632c6395e1533265f4bd0be8e72f4674d92bc5e98e2ac3ac3ad8d54c6957d11f33a7f98211a2a66998a1a118232d9d2ae72ab208d3041d639c6db62b29c52e419691831ccb36c2f4608cb3cc57c2f52304d996a99e215f33a659d618a18a4f8d3069972304305590c11a6a99960ff32c34d53172314b539d3152c2f455c15a788e517a39d5902d4bd2ae988f557ca99a61a62ac1b616a73a622a67a87a9d647836d592e4c10c10e72a6698ac9b63acc51533654302d4f50af394d306996a1d643c34cb52f42f4e50c99963025f9b2a98364714b53d41965e8db3ac72ade1a6558394bd09b37e6c9fe1d61593644bceb6945a8568bd10b246578296919bf16e5695312326cff394c75240f558ccb1b20a599332cc118e3226c8879ee0cb1b4569ca2ce65cd398f34c1363643fc75996608c704da3e63c2a50f34c36421cb53dd9b0b512e28c7b8eb1c507a96a2b59d0bf8b947db134c3c4bf0e51a66d87298e0e51a6ab85a9ce67434cf53057d54c33216ac98f75f465d4b07bafa1cac89b6191394c704d8b3714714bf365770f53667397716e3ccc78bb1f2698b10b30b526c26c658558b734c26cdb15e569ca1ca5c82ace51ce34c34c5b91a10a0ee1765591a6d85a8d31361ce6d8ba6084682dc8f17616e468af0fa0d296e34a5d8f91f49b674d959545)
(br 190
(k 9 15 0x1fe608af9470bd4c452595131304eb15333e654f51390afa72738af8609cea9ac61ee27454d630c1163274e756454c3acb7514cb1531fe594a48cb031c60abe9c863a92594eb18d0ff14a2dcad05295a658528cb2865e8c156431d4539430e7f8176988f552c4c43dc2ed63182395596249b03d45c9ce4b839d4509b1e6ac95e1362e4bb0b90ac8bb2bc9b3dd430b2a621572bc608f75642b22e54b286b19de6a8295592ca54d311d6514c10bb1f40ef564c10e73aca2832cc14c49d02a85f8fe272564ef16e4e9722b2514ad0a494a2c65c856ab214b26c9c9fe16f2b2a1a8a728274b93d45641393ac7a93126d89024ce50e5184c70e51d64e8ac9313044c4b18e525c3d4bb161272c3abe2722c6989522c62ec58ceb0b9274654b19593943acc116361d432f4db1530caaaeaf96528617a354738609432e4b18368ad0e71e65e8d28cba2a614ad8c12e54b5642ccac859a8e2fc7543489d0c596354c4d0551cab2972147354394b90af3c4ad073966087aa63e9652e4274bf21c55ccb8db06d39436cf91532ac29672a8e15370cf303e8b19590d8aca36a3e23c1b4ac95e6a8b539c9b5142cea28394568c1514c596307d18d2c65eb2aa98b08bd058cbd4e595292af85eaca14b304728bd564eb19f30e16a13a6aaae16aad867d672ae2aecba8a28a1445a8f9182a980c152cbd15abb8598ad514176a28d8a965aaca047b4a5e9450791e2568ab96307795f11ea59824e83089d0bfa965eb1aac9ea05fb66bf869439dab2a665d45272b394319351c5cd4b06c51534a3c43c45ea72c399f0c3a920f361cd9b563054b57c6243bd932fe675590bb92352c6ad5f0b28e757cd78bf0933168faa611f54c5fa8a2ee1ce3d55f50d634c4d3)
(br 198
(k 9 16 0x97839d8918157cca9d60c0abe6254b3fc1e2af9a7065cd56e466d1f31ebd83ac9b0b30ee4e84f9461fe4688f89d2e465d231cec4839d976ccaf87f8db1cebbac614239c6086a9960ff26c509b2578bf8ef073abe65c62d7f0d9b6abbb7e6985bd231ce36a5bd770b957c39cc495f2f67f9caa58cb8b7b121bf09f64d9719318232e47c9b1ca34d8952c8594354c58c2dcd916315e2c65b87b9361ca3dceb6742e46c8af16339c3bc5b9cac083ac579eec7a6eac8b98cb2ce39c356bb8bb860abe5c8b3a627587584c4d31ee36462aa6c086c86c85cc43cd33acbd13aa9b2a1ce36c6c86384e9b2305533fc34c32c6d8d356c1fe36c62b3e1fe6c8d33021b6c586c8d36555f048cbd31e6986998207f34c759961a62de7b9b60cb18a4e9b2a99ea9c86085bcdb0b33554321610e1b21667a9b62744d9a60c73946d8d509b1b60e226c549266995a0d31aa46b2a16e2b42dcd90ad0e715a7a9a615a15ea190b3547283c4609ce0f52e4578b70f1182674e734c304788d305598f2a6699ea1ea674af1533dcd507b8eb27c7f83b96e16e2ecf536431e6e4c10b70bf136608a16746a8e69722b42fe699ea6d8196ecb3a7291aac83658f2a605b91a6cb2a17b63cd54bd45)
(k 9 16 0x5ecaf939063ab2a48a481726d8c790275a7256498aa64bc16e3dc394db1ceb18a59a60609ceac8638d3604af0b198154c21e315814dc2a6c094b31c302a39392965c8585812f6ac9d63164546386a95e36c2ec5a86a95e73858d5330e758a9982988a98b53d5651492c22c226ec08a39371373ac60ab22e5651fe3167ab4a14b57cb799518558c0b958cbd30a9c82dceb58451c3ad530a99d608515f16e9b8c73ac2dd612f5810a9b02ca8305472622b69c85ea965c8988988b94e44c5490b952c0f92e58126256ac61aa14b62cccb4a54c5a9eab2b5a1433ac0cab6650cc4a725e869869a861aac4a62a98a48a486aa9624652da556455c355594c41e25a9473d451c2c6a49fe1d618aa5834cd52bd591472b2988ad92f29651cf52740a59cae186aa6eac9390e1aae6ad312b58503155358cbd86a9471992d4f5069b260d354cd528e55c639b54c455c52d37565650ca94736417ea38a99662a6bb85dab25ecd31590eb54c5bb2e2a656454c305593d5430eb0a99b27a8c12a41a66a869869885aca564d569416ea3869ab2728978d31b65495a0b728428c2dcaf26c146bd90b2fc1365b8ff2b25d843cb30f310b2ca564b32bc5ecbf0bf3dc3fcbb3541d6304a10a3859a16579aa2b242cbb3942dc3ace71f23957b0a5ae6cba8e0ecace3e42dcbb5ec2cab9b2e97858cb29472bd0b0d90af42d5909b1d63fd5332c54c182b28b1b2e32ea396e1d60c127c7bab2a185da166d82b4598bf36cc78ab1933cc3ac5796e1ce64c52cdb0db6955916542c1667a82b4db3ac3c49b0cbb2626d5954c23c5f8cf95215e32ed897b33e23d4b06f33e2fc364af6954734c8d5159d)))))
(br 162
(br 142
(k 7 11 0x2bc1e4698a48a10b11424d9ee1a65c9aa2149b2ee3ca922843cc558a49a6478528812fa668ce8ad2a433c15634c7d354b29727782ec0fa4d9a63c8b939c2ee54c8104db7215e2cc214bb0b334c8139c34c15e409631365b9ee0abb9a6aae26c85f823c730ce8ba549a61632dc6045847d34ccb1760d31dece99a0b10d4508b933c2ae1772fa26d9d58cbb15e2ea172ab9a608134d6139cf9)
(br 190
(k 8 14 0xb2a7215e4f8b714a1521e4388b1a72196608609ea1fe5699e2720face96d0b92b4e50f90af1b47141523e59d1743953916d3044e996738578609360e7304b90ef3341021e4ad1827a8b684395226c609f26985886999a2bc34c3dc9b1de2749f1ee31c42caf0b33cc728a39713bc7d0ef3fc791970a59621625d97126c668b20cd2042bc658fa0f71f4a13e40e0aa61f2b292612634c1a6738f3594ef0ef1a6a184b8479a62ed0b1f4b90dc8b91425c42ca5c902d283ccaf136389492b4d5)
(k 9 16 0xd5165694810b29021762091a0d30812ec8d1743bc798ea2ca15e34c1766a8b73dc1e6469ea3bdb90ef0af1a63dc7f8b29e66aae209b0ff235b939479016ea391a7a9520d51473bc594d31e45487a821c398a96ccd310f15763c9b1fe37211e40a962bc5899e3945ecd96e4694dcb527a54b34c790f52a41a655caf1367ca8e0d354c54c9b0ff28ebbb2a1aa2c6778e705d9366c86a97e21e3e4b08caac665a5e1ce35432c5785d9ea1fe13e289366c839d39304394102658b30b33cd7b07707a95a4089b166698f219e34cb15948d67439c3e5950f92862dcd90408b10ad9362bcf9674caa8e0288f91361b2ca9a6ceaa64e8ca98f19954c55d470799733bc3fd875945eccb92f31e5dc3cd6716151c1dea385cc79a8e85aae5785b8a50d93fd6302c4f9152204f334c594c38b295e2cab182053934cf50ef2c63662e6579630ef2c67f8f35942ae2f6b295ea387c8a386a9f2294af2c62a42bcb1961365712a62ca0815958f0f911a1f2478a951c3d55334dcd1770d90b99f2a395e1fea98858d903fd7365caf5940ef594ff0549febb8b2a1654c5bac61ea2c40af23c813e415aa395269b3a6680c12e4e70a53651f1671b354c7fb563220d93050b55cc786995a31e52c1ab59da50b92cec38c3a96b8831cab0e71ca4389b07c952366669a621ec583656f3fc304182659ce1ce15a47c930d95fcd308d15a72a961ee0cd34c811935c59154dc518f1723fc1f24087a8e51e43d44084d9ce3fc7c9b22c59d0728f25683c8b91f23fdb15956d)))
(br 164
(k 8 14 0x3263121632a48718e15f5b4cb3c413ace8ceb125b4e50d35f4654468589895f4d516d2a605eaea5b456aa6698548ad5f42a64098e0a9b7a09c9a656b5a408d8834c5b902ba8ad312b6856afa6780bac48b7102b69b27a87a82dcf55a4b281aab4a62be821433cad3d46c9895b4595632bc11e588e72de58c408b109b1e4c70791962acf70428f25dc7b8bb96f2bc55cbdb2a798ab9ce1361e4bb3541027a8be84084d8f2c983c9766a9a60bf1422dd370f30f754cb79022741c4289950d334a409aa6ca3a1de3540b728e778558b7354391b25787787795e2ee157474af3cc2b457ada15e15e479ea4085986389b05298ebb85f51d11d204b295e798ab0354b12bcb761c20452ac627228e5583d48154c3ccd534ccd)
(k 9 15 0xf30af176678e755c1f25c8e758c7f855cf33343543c8738d32045697d1e46c9ea6042045f4728e71e43d439c9b3656d0799ea1ea6c95e3623541fe7787f9e6569720bb3fc3bcd507cb626740f33bd772c66aafa1fe6c99aa585d58b14b3fc5f47faee1fec08394204f52b4b908f0731530b12ac2b4b964cd319d07ab72ba9b28e83bd4b0799aa364af0b11f2362354b934ccd51c1a55f47914b364274b91871a61fe0d3146779025c81de57a8e50cf90ff2866c8be8659deb199a2be1367982acd31e61a63ccd50b933d4305d85db26a19ce54c0853dc6687c8cd60417251ade7783c99339d474756116902c6739deb4afa1de3945f4b89a691897873ae21cebe9895b43bc6a8e50b91e22c63057d17a73839d7d34c1cebeb0aaf8608790d30499a6cb9893dc674f10ad33a7282c6be92e0b115624c1c49b5f4d30be9525e9ce0a91366983c9823940c15c4e72e41742b4e53e42e4f71893c56d54c5d42bccd1754745d4b88baa3a6985d51d654152304354698e70d565cb10f2b4b3a1756042a6698d511d19a5cb2615335428d8b55d651930d33dc3556f0ef0d29ce326779a657d4b5f5470a90cd05090e1267795267826c5934c166548c50559525f44d9a67385586997539c39c7a99e394668d53e43d4314e70e71ea678e51e42e6be91d2ea23a7387385d4e73e439d715b4b950d3105e99e39c2ec788ef32c3c434c2bc8f0cb165284579fe2dcef334394b28669651cebea620ff2622c42967f99ab283bcff03bd63334b10b14c57d7a459439a5e8788e56753117d2945c8be8c38f30679762dc85ac632c579de1e66c8d333433c6c85dc56ca9acad69a615334c63b3a0ef59454caf9a6669ea408528b7b2a0c71a6a995b15b614b283649d1b55959d3d46ac54da95f434c7283c4bd0c119e34d7d39d3162539))))))
(br 195
(br 83
(br 166
(br 127
(k 8 13 0x35462cd906cabe7886a9de0b32caaf8ef13672862c98abe33a36ca918aa98508cd2bc04f99acb8d92a45d43a99704cb125d4b2942334c50459b2d393119662cb28f324c4c4668a1316a98594c519a598638d48b719a284b298ac1abe7581de33464b1618b364c5312b28b297b1de18a1cad4b12b98669a50b95ec3946cb12324324c58c53bd610c0b521b24e4356c0b52c58d18f35fc3cc91b0aaf85c8df9a93646583c8753146486c8c93356d52c142366628b718e498595910cd5b46ac518e52caceb061462843bd8b18a0933142e4629b2142669d60a318e628a10c5334db5cc1493345c8c53ac2ca669b61b6354e72cd3f)
(br 142
(k 8 17 0xd386c99151436d5315e3ac36457cb6b4e2e65a4d518115e794335655843ac5c4b0bcaa98c285a573354635531531d6615a932e18134c668f71d6b0ba66282bd7305dd8955cb6b6a69c644b9a8a0c952d6119754d9d1530699de3dc579aa16e738eb0eb33531055cdb3dc5f811e799b22e4f324654caf862ad23246c8a99f2499a615708b24d693521e66c98e2ae364cd0a91b21652be4998a334eb0cd15f31c18aa995f3aca10db0bd9726c836cd30d324cc50c53ace762c1e66c8628d916e7582e56d14958457d5334c1a6798e72bd43)
(br 152
(k 8 14 0x64a9634e5f5810f1172e4878a9218e19a788e519614b3c4e71e235466a92649a71ab5f4c5b023163cd1f04d8b924c5b9ce698798b70cd27c7387397275abe075b4e5c8699f21e2a49895cc334798629ce3ad710629a62be728524c4abe6a8699920d357c7599ab281ce62cd357c0b93e4d318e09b15ecb8e7354f30699e22be63a46ab8a1817e69ae6d9865cc6ae6c589b062ae67597d0f70c90bf6ccd30c53ac66aca31ebb875839ccb9a63ac66afa5946b46c4395b31d6cb8cbafe6a5810f11ca1ca638eb0eb3359157d53)
(k 9 16 0x31e1232c5b31492945583645798a47d85185246c582c4558a542d9f18b042972cf87c95631cdb10b0ef2e4324c7156156698f12464d852c6494606323e524db08f32447cab16e698af0db31c31c3c4b095334cbeb021b652aee1e60b93cc2c26c96e36d4306da86738d49690f108d5843c589364c50638f11e669dd1674314a48d9172b282ca5cb4e0e750c5bac21ce788a1afa19157c57ce71910cd27d8f54d770b6985314e9819ac198a296e9ac218a183196629d339c799e2166be8af8c4ba62c236cbf8bfb2e62aa63060a1624beaa6ceb022a62a6172afb52594152698bf18a18a2be5cb52738a18e715f09f54c930b91a957c579e62ca54c644509a957c54cbf36cd915f0d33cc54cdb0d318a18a6d9ceb4b16758858e70d354c55cdd19a1a5584c89612caea9bf2fa3358b1cd2846445cd0b14b34ab0a3e1b639469a865c8a198d085b026956119155c395651524c824ce71b60a56fc52ada798e72a6458b89421b6b08a999a33a2c2a196e0e734c1662957b22c508a997b2a41711f4b950c668675652ddb936413f36c5b99a286db8b08c5ae61ab5854369416534c2a6b29b6c58d995365c59865d53675813e434cab8c899d316b983357333a3023026d879b42c5aca9c89f8d9a9616e3343cdb318d36d432162e63ac579b3356c789f94b0c79a636663cd90af3354314b356ceada1712e66986757f65c634b897550d536a545))))
(br 162
(k 9 16 0x1ba638cb99618e6c82bd732ee19a2dca316631e39d4310b18d50c6349d1431de668a19bacaac20ceac25cc6d45855750d772de19d5dca4afa8e86e8ef0b950c858a199a0cd2e47ca3a0af50c8f8669721cea58c594336462ca19f2b68c788f94342c2e47c8d939c50c669b6abae21fe2da46836d3f2dc1362ee69cb928cef36c558519fe0db28c36ca10779469896ed187f86c9ce16e7583644fc6c8f92e56d16d3346cd9736c1422dcdb15724cef64c3fc5586c9ce3ac47466875b3a5b83accd0b539c39c598ff3166cada1461aa559de1723bc18f3bcb928c28c3ad9d2dcdb5cc52c3bc8f838956bb89316e08f5dcb98ab63c1b2d997b08fb663bd4b31e5dc2fe316b697d6cc9caae22a15ea5ae6739a61460d318f28d5764cd197342c26c162659d61822b452c7c96a0fa4c49c98f29647cb934c34cdb17d0ef1a6a485fc7d0d32b4b91f26a8c78ff046adac98b69f21febd86956f2dcd93cd650c69fe5f43fc6382e9d6b882625c8911364986058b36c6343669c8f919a382beaca12636cbe97165d7f11e1260e762ca48b28b2b16e0afa878bb88f63cd303550f1a6356c7aea5dc1e287ae21e6b785c85cb1e6da86078b16698c742d53)
(br 164
(k 9 15 0x5b8f10f1156b682bd2313e2dcef17701a57d34d5f2a62ee11e77aca6d869866ada2de334d9040ada5e89bb2a2da2cc2dac49e25bc335610cd382be86557d0d317a3356d50d5f19d17d624675811b3286ba9650e6b2e57ca12f42f54318f67457ca19ba16536ccd0a15f59554ceb16d25e1d65f46982657d2cd5f1771952cd5306a9772fa59847adab29ea0b75bc73832463b5a33431d6d1695f4b786a97d2deb2a5e17d354699572da595230cd0e719a17e698eb0d50d532a698cd1d6bfafa19a0d33557f0d893a334d3b5ac28d396f0cd1cac28b79d66544e4668758d56257d73434c14a639ca33432c624c719a75adaaf865cbfafa16f5f589066aface87589b0ad2fa57cd319ab2aa69889f8c70ce9b23956d2de33a18e3956d19a306beac235a3cc4e43cda731223eb0afa19a1aabeb2a065b2a33459b6216660d895b55f0cb8ef31c3bccd1b2918cb82ea63b5665cb7b12a985e82c4ef16636ccd0db19531c2dc6d8ab334989ca0b72f4658778b7334eb0a1195674d90e50db18e394bd19d162614cd1b23256d594ff0b7b4a30ac08afb2a1d611a2dcd919ab2869cd55f403358165d9557c68cc72dcd9192334d89a5285652d234e1ba23d8919755d7d1a317d60d6d704585833cc6eadaa5adabeb0265c302b0b06d58668c19e6bd82dd6f16160c59479af6e98b7b861165f44797b19a16d5bcb70c4aca50b462ae5dca5a4618f5f419aabaee594d30c79a6a9b3a0b734c57c7397a2ae1972fa6acd316aaf9532de6a834cef32428c27ceb1a666a621aa1de39c75abe11e2ad6d2a61b634c3345e9d639d6150d1d)
(br 178
(k 9 15 0xf331c36c79a6e023c519b6bb89f4e49199a3169883149b1a6136c0834c635b318136d3962c3d42fabf8bf34c32426ccb98b5f4f31b30d55f4e70569a672a6213931c2acd30f54c4cd07a9a636d1d0988cd13126c6298e7f869826d311a6c4836d811894c46698a75aa606a9de6d8778af8f366419aaf9b22c2c49d61b236c364eb17d136c4ada3161a630423e5697248cd9b263358b0799a64cb32332c08698af8af9a66da7218b6346696d3645f44d8b5302c49ea1d617231cf3062d5f3ccd3062ac26845c97d39c314c49b68e83bc2e677b3abb8bbabe0e72e46c98a1d631c79875af61b27386c8eb0d939cc506d9463ccef62c246346479731ce64d995b43143246c8c55b58918518a2be58462b161b2b68b6b12c09fea587386db020b36055f30618e34c2726d99a2beca9ea1b61b2f486d8b9b1e1613143d51f6cd990c76256d0bd19a366d396f4c41b6698af9de156738639d68e8c98ceae60db2cdb30c4ae608b326c48c9b32b682e4c56cd4b1830b33467586ccb336d5f3fd3f)
(k 9 15 0x1e69185c97739c34cb485e8be9cea1834c5ea860f150ccbb5a1a631c75a3aba89f89f8a19ce7589f8e734d6d04749334c918f355d5f1990c13123545fd7d6942e58531a0f108b3146acff32ccc8b9304e70e72ee1166255f1895f4d31993127283bd233341e669992b6a962fa354334eb17d1a673839d891a6c68c498f0d332ebe835473afada865ceb3345f59537a2fa1a6ceb5a33a33a69a3a0cb394314e71a6c6ad2a986d8af2ee1562dcd31932ee2fa27d0f0f134a739724f8db0b69025b9b23343c57d18f1ce1ced597aaf9d61ba15e668eb15736c454479a60eb6dce747418d30a73abe1bf48c7398325e6256d0eb2fac082faafb163141debeb3a352352468af8ef334334c56341de978ceb122be60ce7246b69fe0d33ccc084c9893ac66457c6097233ac49ce8ea961896741b6ab8eb3141956cc3acff315534dc4bcc78738b31467f8eb036cd91ce24ceb0eb34c3860e7635b33acb30b33fd5f4fd610a98afb16c685987059118d6ccbf99d316a9aea16130a0ef52c55cc71232bc69afabb99a0d354cbe869863afa3355f2ae98832e63aa631a4fd5f16118157d4b3fd39)))))
(br 76
(br 162
(k 9 17 0xb6ace0f332cb68d55f431eb6ac618f16e46819685b2ac696d58432c3650b1a62960d53cd7b32e1aa85b4215e32c398cb1f45f8b191e224509b25b8698d298265c859b60f73547582dcf51ad366172c79e61ea6d9a61a61a65b86385c9a685863cd336ce52b41ce1aa364569e61ce2b4bb9a61672b4738e542da10f31aa1b2858cb16715a69b1e2c613943cd336c2b415a79ab658c1b265cdb1ca9b871ccaae658cd9b725bb1a1aa1ce5b81c11e4ab1ce1ce5c9aa172728d8857a92362525991b40d55245c9e6569a604d9aa2e4569a6366cb9b6be86fd9d0cb03ccb53d4d30850853acdb08d1ea26c22a704b71963e8b336432c1b6369361f436cad3940db234174b530472972cc8c085a85c8facc85a8e56c4f90c71a636c0b72cc2dc9b674d95256d594139634c8824c6d95ac0832ebf8bf36cc7b3a6986d84e4dcb66674a49a61b63026e4594ad997664a49a6e0afa2fa36d4309b18f2ded68b7b1a85aa609b3cc85832cbe982738798f905fd4956c7cafa2fa7385a873982b29a61967587598118e0b73ac63b2218e2fe2eead9632dc9b16521634cbf0a1302322b399602359d644b7634d947439c1562fa739e2698699b605d73417561394126698e72a442c2ca598bf1b326d6d0d797b2fc58c42d652cc34d670d9ace6583ac52b6633a284db0a52546cc549feecb220a10bf2a41ce528db2cc2cdbf645b905989b1424288e89b694214a91b76e46bd812dc1a66cd671675fc59d572b6216b19430b7216216658b296639c7faf6d08294c70e70d336cb30db1fe6e4bf16eb09b207bb0214b58462cb995b2c25b58134cb90db0b9394cb028cb707d2cc9b073b4a16ec095e6c8b08d29b66a9f20e70d09a65c8bf18e78831d0b16e08f2e4d3394136638bf1a616e59c7f8c89426585490b16526c26cb72ccd904d9a642cdb4e54d)
(br 166
(k 9 20 0x1262ca13a214f93dc639b60499a6778658a99a610a6d9ee6a868452d8d34c4286993a7384e84e873afa634d317e31c649e219731a595b13421610d373456b726158104a99109332ec29661ce478644d547c50b921437256d1a132234262cbeb0a9c9ca12219232caf86598a528af9723062e4b70e518a3725c831ab094a6c85c9929785c8789962c26297d39c1653149114a1425c97d36c17254cd31b62ca628b29922c26cb162b614ab9834ce71b222a6286c992b08dcaca1ca324e8a9210a3c46c85c992c8aee1de2dc644e99a70c2abe7897d1bf15f6ac34dd316eb096615b5f407d325895842a469aa6ce8364366b2992b0b1608b12f1ce8a8b70dc8fad2ac22bec586fdcd33a1164eaa662b02192085143694629922863063e8a51ccb319d32c5f8399893142348f364588698cb3956131613e12f2cd490c09ca674b3b12314c70e73c46ac39d4318a5cada7586285c9e209b54cbb9920d33dc09b755893c41967893a0af136c890a04d9e22bd8952c3c43bcaf15f1e2638918ab3dda535416e628df8a1b5665cc1869c6397d60c644c098913aa993e05c8ae28cc7a5e31263caf8c554c9308518e5b992758354f115e3ac1e2354559535f41626a80f4771f2254b924c5b9a673a622fe0b308b32cd53c428c65873ada36cd90b69b60570a993649966284b385995f47cc739429216657857859ae64f8c088554c54ca132413a16e59c50b127398a3121665c8599890a954cc90c093a2a4c5050992314a332c2ce5c84b966728628bb96e18ac08b38a129460c628cb17e62cb3ada6c9d67f85dcd318a24630a31a5c9911231fec49aa1ee2ca604d3172649de12316e7b98b19154c7f9b218f16e698c798a364e704f84d9fe1fe5b89331608526d6114654cc90d90c954cbf0b09922dcd30812ce0813fca10a12a659c59c9d2c26499612632c5188aac2312638c48d92740c94558154cc53ad1d)
(br 164
(k 9 15 0x4d97aa98afafa69834c695ad09191aceaca19d594afb0a0d357cb7afa6a82ee604ad0ad0932ee36ca998e2a665afa728af95313159454cb084e8b2a626559309d28d7d3245dc14abe99534ac48beac22ee2ee488d6b2a26ed2aca18e2caa997d4c42fa34d532bec097a7586987283cc614b7324166b29b62fc65ade12f07d16e6d966b28bf36450c1b442966294c90e72f5613ac5583245684fabe0c95dd2f3ac6c84bcbb9d65e98eb68be84eaa636c25eb697d15f54cc91ca2fa6a8728a98ef0eb57c54cdb0b79de6aafa2ee57c918f31de36d6d31c0bf47cceada2dac0995364ff04eabe09d36c312af95b34c2be698af3557d32a3321aad285e96a16abeaca1b60c496abe9a6b69ea12e659730ff2beb18428b7a62518c195f24c32a54aa62e658c498a32a6508584b796ea19920cb67432d3107d1962de9896e19650857ccb09b14227eb29266385ba865e87785b8c985dcc72dcf32f40bd24ceb54cbe8655531895f4f534c2f4e709b15e2c257c24cad9de54c2fc56cef32ebe8cb95b3d465ce734c5dc14223c7324622c284931962acef09326cc70559de24626d890bea465dca99a67b9aa09b59426eb296f6242bc5b85b8d50d51f460cad9fe31ca9936ce82de7996e2a66991e1772a6ce9af2fc30aaf82de6396eb283fcb716a1e6638ca9a5354b7b125081a639cd5625433651d)
(k 9 16 0xa5b321961ce3e4d357c1a617aa1abe18148c604eb1de1d6658658f118a73a96c48cc98955c624a98c4875b2a5e9851531531b32a625ea1b2a1ce74450d9557ceb63450c356af8364d5abe0c94bd890f160d4318914357d4b3ad6d0b917a674634af86295f6553f0afa960d95bc5bc8f98352d2f5b457d533fc07995e6a8c915f34d432a60c530432c799aa1ce698658ce9922be4bc7f8e7314eb52d1d5841de15e7985e9d60cb6643bc65b1273a960e711d2e43246d9d6a1839d4354c1432e56312f1d6b6847cb919639cdc84db123bcff0e70eb32d1d52d615f41e657cc48bf34c628c71920bf34c34c9718e1a67b9aa19726c624beabe31a629d61b60c73ac62aa61533651d4dc3bc48cd315b36c5f4e717715ac5b3a6b4bd31ae88d6879b165c85cafa0c5244674beb122e5630c497a0db5857d18ac085bcdf99366466462b625842cc2cc9b0c91ca478c56256d3ac172764d30be9d618a6d8d508fada1b65686db3a0b530a56afa69b322da634d90db0db634735b305ab02be8558db2fab6b127a8608c50b92a62ac62c579e61895f4579ce698c70e7196142639b21920c1584cb09b31c57cd318a75a3aa58364b50bd604584192d290a2beb78764c49612f5813ac5845c8d98db042b3a59c694c53ad995b41e6cc8c715f1a6758639b20ab34ce7474354758604eb69cb7a629faca0d097a0ab2d41b6e68d32f42a639cb50cb3645dcdb67465454c54d8b15a69873aeec69ea15339cce98d4c565065b1a2f4ff0bd1962be6d831e3bdb32f6316af9432e4284c59431fe6dac614b09317aaf83cd5f54c57ce734c58c34d5f32d315f539))))
(br 115
(k 8 15 0x2a67a83d565674594a99fe29232c57cba82055359454d9d4c452cff2f458c36465826cd32c61b25b8ff0b752565143216a9b3aa2832d0f196988659fe3d4578659612e54b0b38a51ea28a4d996ab84e55f296988f528a43ccb14315f60cb358c2a64c4b19963fcbd17e07a93132d4b09d514a198214515f65d5307c93154ca5aca0d54c56309314957c514a4aca7a8a58a48f9514af1532965946943554b13a60454a8a4e4b934d7d0699834c4156988609612e4116659fea589787fabe5853f0cb05c9b2305712eea28cb95f306a486254b0b307126c136ce9b229265a8a1b27f8515b106ca96b08d896155c214b0a7e5cacab68af8b0a8609b28659c59563365450b09652ac4da9619d58460cb08b95b42c2448b9594a29960bf1366a8c1996a4858cf91a52e423ca929232eaf8af81f5455953f0a4abe585430b92925145f42e55f58462cb097d5954b34d1d)
(br 114
(k 7 9 0x16e32cf918b4e50b17d1262c65b936156294af2ca5f4b699697885850c9331e69aa614a2ac6a4d51cd295450ad2ad7d097ac22b56d2e4abb3ace8cb4bcaf9530c4aa60d348d9d1452dd650699f2224bd058abe5c8c715624d2f065a962ac63a4613632cb75b53109c8c4aa61265983124d9265598e364ff)
(br 108
(k 8 12 0x14b27e7999a1e64fcff2a619a0af334f326e0f352cf50b90b733434cf54fc0c99369f9e652c22ccb3fd6505dcb316e66a8616515334c274b73d40cb2359d3fc26cbd027c4fcb73cd65335390cb16e1661612bd6d1962fc32cb73343dc2844d8af3cc5f8509968ea9218f7347156d09b5b4d9ac2598b6ace798b3852ada658bf1432ce58cb74bc2ee7b8bb8a19675c4f347434c16e5b4f74bc16ebd8c79a616e5856d3cc36663cf342c12a7983cc8b32cff5942166583f86a91e6986997e1664f8ff54d45)
(k 9 15 0xb10b7a725149f8a528c1024b8b18ff28c112518e61462929191618e56c9f94526cb705c89b16150cc195e4f8b282956316556d4514513eab93f0af2aea1a160c75b4b894507f9621125b84b99215e4faca192204638d618e5945844fca585894b1d452cc911ab295e47816523caf52c2954562c2ca5dd3908f5245289c93e5082dcbb95e27d433cc26c58caf8918af9615251d28a498ad8ad923594ab05957f54c21ea9afa63c54c54ca915f4e41bc4e4be854926478c09692fa4ea465e89f8af8bbafaa49452dc0ef52d650ad8be8af316a5aca9183663f8d9a1e6256518b23d532acf50930cb17e23e558bb91f17d5248f0bea92a985f56516e54d453342a61261f2beacaa29722462722eeb08be8cd515652bc11ea485b97d57c2f57d11a2be49a9655c2dcc7a7e1775f54907cafa126c789c91a27211e7c96ea2aca136156beaa67a84796127e18b24d452860e217ab08ad52452ca4945286296b095e8e9e6698b28b29630ef034c8f3cd6509faca4d992668584af1a6286b18a593f3fcb905c8f28e8b28b1a86b4850ca59722fa78852cef13f5a454d7d2ca6481a65caa67b8be9652ea7ca621633bc11e57823c8134cf30c70d312326c499de1de1de1debe936648698c49365f4f74c426c4984d9a62c232cb48499a62de312ad956778584af2ee11eb48ca98f08f5a449936798698f30f30f334c8f0568a13cc3bc9b1e47bafa8ea9223a0b73356514354c47423ab09712ca7982de7b8f35c442c77aca569720699ee3cce6b720cb54da92e214b594b7879ab60f734d535257d11d1c10f36a57d12f2fa1eeb2953524790b7ac216eb283cd655f4216beae254cf9514d5))))))
(br 90
(br 202
(br 162
(k 8 15 0xd31911932f65dd49069a924c86986996e3fd3903fd393948959451c7283950b54c42d630f92ae54c3e5633542dea98d531c21e64d532922a6ab9472c669afa1ce24c524a38b1afa04c8e64e4d317ea984c996728b08a497d2c26645917d264d50baaa630215e58c4da5e302a9b3a584d92742c65b85f5491f21675ec42ca18b75bc32c4daae6c9e62a621657885a7e216b189b3c458c63c5fca48896bc7d2dc19e4082256316f2bc5253f2dd9d1393fd651735f42ae585cd5c4332ab99d2c2a39de1962a451c810b0a8e778b29f26999a10207d1ee5c8bea926a8b297d1122a45f4d51572ca5c9de17d524e70e716732c264b28b2ac269820561334f90d4b3a1322ee1feb996f0f4a8eabb3ac09630ba9cd1f5711b5191675653651d)
(br 164
(k 8 12 0x17b0f11deab8b09a616514357d614fc2f6918579e63642c2798ab9aa2aea98ab34c5ec6656d3c5770519de18e5846a9772dc33c306ce9de11eb2a4654d630a997d1f42f450d6d33c5b4c717d17d1b35d44caa613217a5f57551c32631cbd156b29a616354cd902148f6c458cb28b18698ab594814e45897d334f51472be33ab49651692ae3dd530af953192788c75b42465a4705752cace9aa14734caf8af9ce2d26a96d0e71aaa9afa988a98c995758436a58d612d25f59d334132be8a186491eb08ab34cef1732be1933bd6319d1eeb08204ef0d30beb3a778bb1f5691571894fcf33542ec1c42ac9934c34cc73d42ec5844097d34c2ec33aab96934c6253f2c66a9ce33a18134d5308f5b454d633651d)
(k 9 14 0x3e5573322aec485c8214b79b21726386c8c526e2ace71928e83bcd533a6682ecd90d95b4354cd3fd3f0d90d907a9b2c8a3a23ab48b793f2d27f8372ce9b216f3bd691a66683bcd51b54759951c2ca2f42cd5f0d90d95956d4fc9b95306797d50c2da7fa7e54d631630579e6a183fc3cd5f3653f13f28e698a18af2ca2caab8478ce94632cab8d327ea39de668798558f31a62ae5da861762c61a6c9a867386aaa60a1b26738b48f70991eec0857ade19e24c73aae77a8e8eac22ca0e75a45a4d30d30e764c34c72b025bd65069ad23dd7d1690ab9a6738e55b55307c8c94fc16935464a7e1654fcb497534d1d2fa05c9ce3253f0b2a7e69ada16554c3956d0cf48c65c2a55334d5757c19eab8ba857cd35f4f505caae7382ae664a99ceb68d331457cc917539433aba97d3554311d19315269ad22d2448991693245a5816740c99a65e99d19315e6a8f75a57d0d8b722de3259d59457c0a91ea698c95f4164d517d3c5690b4afaccaeaa3a620ff2f4669570ab99ab082c666ae65844dc5e8799b30f348ccd55d6505eabe335430cd1991b558d575f43d413a7ab5a1651315a4ba963674d304d9ca040aca65cd33d431cff2f40810d363cf51feb299a2c63357d54d39)))
(br 162
(k 9 15 0x2fa14b5b4674baafaa48286b6ae25f4b90beac615e4394651916176b18a3a7e23ca196e1462ca9c82ec51aca5b9fe1fe196978b0a8e42ca515709cade55caf07c8b95953f3cc3d422ccd1572a458ca19721ee10e518489772ec22c4799a7c99e778bb9652fa2ca2cabe84d8bea86798baaa6a4885ac651c7b8bb5c47996107799ab2824c665653bc3bda92861ee4dafa5c8b083bd6151ca983eae232e2eccc83cc659de26ccd594f93542ed6f3fc5daf642d6513a0b758423d653022ed7710b2f6605472a62c2274858bd89d2ddad15315e1e65eca1ac207995e8585788f2dd651470479e6b2a7e16e5c56333423c60442c8f6742ed8b0930b7176b29711715d47d02bd573cd4347418f3cc7cac252c116204c88f967433d8b59417e66ca58479fe6789b15732d5314b0b71f2609615c56d364322196cc96d5f432d610ab17d0af2dccb057ada678234d90c74e4ff04e56318f5bcaf0b99632bd7d1af27e4da16b2833ca306794619e5d8579561b27f85d8f90bb5249cafab2aee302302ce82e4674f95957d2c2a38638beade14632c558c11b22fc264c75b431c9b065ada5f59717750d533941715dc5dd572b618f5dc5bac22b6bea3a2961b22e455cf963c0bb6cc811ab0f515ab196e21e55aee11f2ee5fdb319363c63d573cc15e728f942c69cba9932c62c67c83541f59d1db326baaeecc94b272beaca1bf5f458db330217f24c62cbf8e6126b1a3e316302d9aae1811eabeaee2c673c2fa7a864cf55b4ba98143c454f72aec78a198f0b1926bf85c56347d9754c47c1ea66ae233a5dcb88b899aab8b8afa0cd674674ad08f23ebeab63021b23e59d23a15e66ac2326584454a5b3a1de6682b4645b1131264b0972675b911d0cc971354b099a7c86659d3656551cd3)
(br 152
(k 9 14 0x57c302b2aa62caa38a3aca54c7c8389525e8b2932be82c61f2af91ebe8b28a5afaa981c5492ea4099e2fa51cb705f56951cab08f1694fc177474be96e2ee5a4b193628e69a922925f4aba8616934d533545a432c2a655caf8a4afa639366489916319d5a457cb49635f42fa625495d433454c8b3a25f4196548896256d33cf10cb5fc978c1abe2bd6d27e15f34cafafa1966a8afb12a5ad217d57d630c7ac631e216b7ae25a434d5f50c12632e69abeab834d5f5942fa2face8c118f1966aad22e2ab8b7866a7e27eb486697d65c2fa4cb02b2a8e778ab831eb4b3aa395f0811f20ab3e49c97a27e1aaa48f93124e4a9b3ab289795f1495945259d5d41022c55f16954c305d117215a19ea99f20cf17a32c890ab3e5890a4b1215a7cacab69ca09797131451d692ca18aa995605d5b4ba93614b2ac5c9aa1aa29233a116b697d54c57d4725c5250f1490b1afab497115f47451c6655f6141feaf8da88b2faa987f8abaa6d584bb06b6a966583154b022c932c6a586256d4fc58c6a8b8a965d51d14b2c6354ba9395f55f078ada474b896555c474475750b95f4b88be9aaa19761535942aea9822cc9aa649ada193595470cea8e5e85c89318b51c51cb89aa8e86a96e17758c54d4b0b92a6af8b197750c65cb2a9219f19f67460ad20af5a54b51d7d34ce7)
(br 164
(k 7 10 0x19eb685ec5dd572ca604af0a98ab5b45dc8f047aeec09a67999f57d7733c5b4d312f156b28678d35f42becf86257d1ad2fa6248f5ddaf0ad2ea1766c8cd17534c2ac176bb9a63357d50cf506cd653d5630af136bd9a517b584675892fa6a86a9421a632c5bc9f9aa3024fcb791e2f6624c097d28458433d6d2faa19e611e5b4c4823cc72a635e50d7d34cf508b09319e5d96109934c558c483ead26a85ecd30d552d7d39d1d)
(k 9 14 0x176c798119a1763bc3bcf31ce8eaae58c246778728979de2da73ac61722acc539c6cc6cd630ef62ccf2d2be95717d57c62d2334c33c919b27a86c8316af9a67c8978beabe73a3a2de136728cb0e52be5d84d9aa18a172659690896246c9ce192176b79690cf1929b828d3762458d5f3bcff52c3623e46cb025a45a42bcce99318155ccd0cd33ab7aee1693bc62d7b16f6046054b3fc5bc6757d0b99ce34c34c77b1608f674d9664c8839db10ab19123cd30d898a734d96051d51c5b41ceb68f33641e61feceada668b685d9b218119a5c9a67a839c5b86686c96e62b661b25083659d0e7314933fcbb05c9ce6985ca16b184dc4d826c479767f8739726c8c90c70c723c5c9a61693d42acef19926e0ba7f87f9472ace73141e65699a8ea7e19f0ceade578ceaaea384fc979536756d0d30ef1e6364ab9535b58b077a8e0cd614be897ada3648d0e526c2ece70a33bd8b0ef0ab1767398aa58c486298b57ca381b2728c55b466aca9f9fe27e31225e1feceadaa5ac61770979773ccbe95e364b199aa1812608f0af315813dcb7849aaea38518bb1a6a19de14355c699533cc2ec57c5a59d0c48ff315652fa19e2be5db16a585d8d350c34c2d2abb0214334d9319d316a5a8e73a3ab0861415b2dd631e6b299a06997a16e2accd15367456c56d9d5dc24c34cab1763cc638d962d650d915f1ad54c56855aca698a98cb15331cbd5d4f509919a50d7d15b0cb16317a6c8146589de2ac7999a1ca3bd8b5943643655b0c754cceaea0668cb3bd4b14b39d7d3fd39)))))
(br 172
(br 102
(k 8 13 0x1a65bcab8b6aa64dca18a19453e43e43e4b71563fd3f09f9e228a50cef42c3d4758ef0f509f3bc9d1452fa698e567465cbd8ab87ca7e1cab289fa16ec85953f674af8b9a8615350cce9495b4850c50c599d55c2cceb51c2caa3ade33aa4847cc5b4a18b55d0b5145b4b8885971514be98331aa1862d472be3fc4f8f916542d3f58434c8596f2e62461a6afa9214911e6999754c65c62d571971a657a8e2de55d370579a636c55cef50c2cc316a39a62f6316b4a1626ec18b4a8616650d5f4fcd515f16f584584c59855f4628c7a8609f63c1b6b9abe28634d532ca8a8a989fa163bcc710b1de50c69b3a2be3fc3bd230af9ca858b9a8613a395530a291a21cd365d39)
(br 110
(k 7 11 0x2dc2850b18b1b233a3e9360db0bda7e73976a194539c6488d28e648e714348c9d0e71e65088507390a4495e13f36447c890d913a509ea2162eaa189b0919aa33caf18e314910a29b267454cc511212262c2759d1645f463c9fac2176a28c7aa6a18469430a1a8a4dcb796e0e6628c7284eb)
(k 9 15 0x2be4fc2be5ca866c8c90584ba9b634c08536ce550cb90550d35d4c90af1721729f9b23e81cea18d91741ce3d55f4fcc55b463c57c3156f2f6cb89bb522e20ff4fc91af62f6af96f62c26e57cecb1679498afe2de3549f8af13f2e450ce516f27e364698af3156155c9f9372c25c455d730c9ae6a28b9865d735159f09f94328e6a885059395690e55bd9d1a522a0ff4fca19b21b2788e286c86353f34d612e42146c99d3956d23405534c05534cc918e5c8e704c8c909c972a99a67882a8a189b16e7b8a18d2a8e1548a89934c2cc698c93c442caf98e07b972a19766a816136d5715e2ea584e72e4638cb0c7132508a18ab1422bca28951326a9ca3eafa2fe51c5d55726e3265d45d8c733e272514a3b0227255c3fd8165d730b71733bcc4ade32eb4831c9f99757ca18989435a457c7287398a3553763434c5787387393236c34cc92e46745ed852621972f634ca195e4c4711753d47f8bd85789b55c5d84da2a28a3fd932dee09aa2c218ece873932354e55f49d0b79161753546d9762743146da7e27e63843840936112b69ca2865944e87b87ba864fcd91531e657c4d98e16d54cf107b9b26a83650f39c1465b87387b9b6a18989362a6639ca5c81eeba93f36c6a85d82dcf71366d93a13657c6a98e15f3546287393631c22c5199e789ea0a39b22ed6f16f31c2ca9b95f0b339c63a7e7f8272c48e51f2678b28b28a3a464598912343c7c9b2286286bd847a461fe50cbb3542cc28e59af6272a18a19e67395e2e657ca18cb05b9662ea5854315f262659ce2bec48a393f26eb28a196d54c2dec48c4ada13f6255f18950c57c9f8afa86738a1aa626e32eb793f594db050abe638c48b9aa657c9b857857a86738c48e74fc204308d9594c53acbd)))
(br 178
(k 9 15 0x1c1364648585a53153f2ae2dea985bc5cd4517b3fcd917b4dd391326245ccd90d35a4e51531536247a8ff2921ea6c86ca8a6a84898a27e6456d6740d34c43acb086c86c8bb57cff4fc18a34d532c21612a6629722a66ca72050b9a6ca8a46b1a1ce1892be3e96d394524b7b1ed9abe1026d84098a51d530c494936d3713f1692dea998e7582623155f0db0613154707f2bea99d65b4b90eb28e5783ad5326e1b69f9472927a8728eb1812be142dbaa60eb5ed47147272c98459471cab78bd8c18b357c60ce7044ade1125d8c90c5365730d964d3f3fcbd0b98d351431ea99a652434d5f0d336d3907151c3fc4e4db1a69f82be69a7e2d2a3949354f506a8ff5ec1aabda925bc2d2ceaae15f55cb9a721162bc3323eae6292ce8a39a6a285ccb71922e67f85b9462e66d8439a69f9de11267451cb114214536c6e4b494951c244514b92dc7d1496141692259d172284176bd95f1f44fc162bda92c29fe27eb69ca14727e5a4a490a28a26ea48a99475a59d0d909fb324489fa92b084686cd5f36c36d5315f2c457c9f0d31b31a6af96e26e1b6b9a8a9c9d6668314db19a0c09a63655719a5bc75aa60b734c668ab9b25bc5ecb79693ad470669375ec5ed9952419d2dc264d3364588b099d335451830bd5cc1b63fc4d9762bc624eb314314d315f31c5cc34cef32428ab985b94239c598c517334c26c758b357cd9042969674cd4fd1d)
(br 176
(k 8 18 0x1230395431a6ababe4bc36c34d4954c1dea186d9a62cc57d0b077ae697a7e27233e326a4943272698afade17e57c698cea46286b8aaebb833a374858b70b7335730a196eb7a5e21634c6eaee0ef0b934ccd1b2374cea8ea28b99812c46cb662cc272b9b160b6b16d989c9e95cdab2921895fcb6862b1e31a316d5abea9836d8d31e1ce27edf9756cc6cdab066abea9a862e61b6a1ade19f2dea1b0618b57c2d2afa86be8af8afa86515770c68cd4fca98a1ade515710b30af96e62ccd0c5abe5e86c9ba0cd2e46c8cb0cd5a4c50af966be8628739750d96049fb66ce818a365752946dcc99cea1a8e758624a38c4a6e16962ccfabe514eb1455bc33ec68afb4664ca383658d2da1de314cd0cd18a31ae9abeb9a7e7f80d36745a4c53ad470eb1ee069a8eb4b3aa4877ade19a3146754755c34d450b9ade28eabb1615e1de2bd57055ccd3bc739762ae39cd30cd0af5bceb50d1d)
(br 175
(k 8 13 0x17f31619a2f5435f42f42f5c118d2faa1aea1d62faabaee06c8c72744fc6397aba8cd3d45f4cb97f3167f8ab8d30bd0b3286668dd3ac55c4e4335433ad7d0cd5b413a2da9f97d1a6599ea09cb3e598e09d34fc23e5d93f166bd9fe0ab93a508638eb4fc3646693f0852ec639661661666a97d19a698bea868ea922865cd894fcab97b07caeab78b7a72604a48c096f2d217a9c8bd9692724e8b49390eb28e4e4bd139275755f409f9aaa493a5c4664d48d31a90eb68c34ecb93a9f84ea86bab5a292132628c96c4c48fa1745e839cbd3324285e85e9967283e53f05d665755b404c9ce9f9493543d47798e27e1e6ab8b49751522e4ab9ce604354f534c54c2a4c518e34ceb47531)
(k 9 17 0x1661aab9832e5ccd54bd832ee19132e1752fa78a5e988cd2bd7b0d517a39465cd319a9f8be84e8bd32e5f5313227586686b49d4c44c4eb64cb787a8af27e3341ba698f51ca3357d1d619a2f6759fe1cab7b3aa38bba7225e5f466466aee2fa334b7a8e2fa75a8619a6442faa48cd04e8d52e46c834ca9374674c599aa28788e51a63356951c52434c788524d5674354bd4c4524cd48c674364bbb022ee2e6334ceafaa48beaea2e6b88beada1995d448d6d16f1a5355714c46749f86997d19aa3ad28eaae22a1a664472ada3221b6b68c49ca3ad6f0f71a6c08b7afa1ce2ae698c48c93dc624eb02e9522759d0b697a72872872996428699572de6aad22d233ab6834d811695f4bb96d3dc5a50f0bea8625e5dd6d64c64c51cbf9d643c674ff5d45a4b98b68b6ae634d3113126c4757716d33434c989eaaba9219a0d3286758cd2ee28632e66adebe83d4b90f51d63dcbd07f97a728699433340912344e8cb99ac698ab4867421e39cbd634c51a617a366c797f0d35f4eb173286b78bb96f3fd754e43ac364be8d50b89b6668b799ea18668c72e6858356c898b5d46446759318f2aec5afa65c5d57f1ab3266e5771bf23e5fc33abf8c0a3eab8bea1e31a5d58f5ccd351553))))))))))))))
(vacT 144)))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c hl hr h0 e129 e130 e131 e141 e144 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e141, e144]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
