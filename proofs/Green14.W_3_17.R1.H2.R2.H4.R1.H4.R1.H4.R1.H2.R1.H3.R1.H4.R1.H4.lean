import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, false)] (rootF 4) :=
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
(vacF 158)
(brp 160
(vacF 160)
(up (br 144
(br 172
(br 161
(br 121
(br 190
(br 115
(k 7 12 0x17a3545fc2665c9f22d25a9a617a5a4cf1ba2d2758bf85757f5a4c10b51e22fe63c6242d4e6aea6797a1d66e863cab13a2d41125a9de172679820dd5fc33cb532a4ccd56f41a6b48608c1aead193a2bc5c8d58cf3c434cb51ba304c305d4cf2f45a86accf2fe51cc19820af304dd5747d82bd7b17b15ec782acd5186c1a66d78ba85d4d31821a62ac6089f3553319e0dd4cc65ccf30c7d8ab98d5e577)
(k 9 14 0xc188f8cb3066a8c198257a663062d5950c19823246988f99eae8a9983182768f08b50b55d45d46ab7a0d54cc3c4ed695b50b5153182768cea661f131eba95368c34c704dd575ab0ae9bd33d791671d61a635475afe1a659cf917f5a43b4b399e1aa5d58f34e33acfa663ec37ac6af233e1da266ceaead1aee2eed799b3065fd690d3195346b4b3e23eae8758cf6ac34c5dcaf0bb9a63b4bd19d31e648675830bd3b43b4cab1e67876996babde47823cef15a1da6582666593e758779922ee2d452cabaf26543c4ed33c1cc408ab06199a4e8999ee2bcdd29416a087296658fe67ca70599aa1962f44ed7f31e6991e0c31ba4b8b30b492e374bb82f515133346bb91e69a3e1661866e8574b335433437a54d9f14b63ceb0c1266b499639637a568c117a5a447d7734c9f0c323a27c4cc6546bd3311f182aea2a1af13366d571af6e5693540f726daf2e652c2f44f85e9122d4d35dc27c0be32c4da661825395d354354698ae26632a3dcd5674dd2bc3042bc60aae0d354cab97a47c18657b2a2ba538ae96a23e2ee699ab31ed18a59571a667460af218d23c23d753b4cf65c32cb38658d563c19634c6a94e3dd7f1963359718219614b32ceb29c32e32ca717a698f70cb4cc266658538aba66698bc9950d34cceb0fb32a5e432d9706598233455cd34cc6ab7ac7809d32ceb29c29cd30cd15d3ac29cd36ac7bafe4f83245c8b497a698699e216634cb48f92d4768999ba2ba1a69999a8f82f58913e2662feae899b5e2feb49aa099a2a654d563c0672749f13331e55831eb3a66574d5374af0cb0af2f25a857b2a1a61aa57aba1a6304ed33dc3))
(br 169
(k 8 13 0xdd2da1735d4ca94e6341890f72f49dad217a3dd7523d9f17905eb1a3759533a0d366d6d0dd31a6746556d5a42d4658e70a716b304dd0a711e39cd30d316635e459a93457506eae631a624335835a45ccc4873b06d7aba8f8ca8cab3e5e44cb2a624cd8cdb06ae99917319f55d752ee1951d6ba97963c4558d0d4aba30632ecab3eb493e39a15aba831eb6b1a18d5b4ed1cd1a6b58c6b2a2e260d5d15d5e467c63cd311f55d7566c634bb8c68ed32ab8834c7588b68c6885a88f3b5750c103ad9d60d75575af0b6b1260cca8689955d46758d18d2eab595d5a4cf)
(br 120
(k 8 15 0x1660d5274c31667387baee29c2d66a95e5e8bb99a1da17966cbb8cd8d35ac7697a678619770d52bcad1832f65ac674675af5dc56bba31e6bcc19692f259c39c67ad60af19e7b8d35dda50d30bdb4661833dc3336b586785e9b22b5790b388b2f4d10d30d333ced6258d0c6afe4fc31ab595e18f634a717b2f26786348f18f2bc14e5e468af6678bd96b4fda54745e4196bc8cf474c68bc95a1a315a6184fcd519e5ab3a31a5e468c67b3a68830cbd048986678698cf5e433cd173417ad497331e27ee68cf33ab581422446997a2d4cf3b575057b4a2f2678c786994b33c5798662463c8f8f71a52bc15a8f9a612e34ca598f33d77060d7734233c9fb4a7385ece731e5fcc4b8618933a5d4674769221dabd99e15630c6797505691e344d35dd9b2e63064cc4ccd15a56d)
(k 9 15 0x375330459bab598204fa666099618232a6999209f4cc1b4fb132142c491d11d6743ed8d05d13aca9b217533a60849873982b688e9b21b22b58d34411647457ad62d6ce9953341debc865da91796945cc75466b06d097f57415a304d48bab6a8eb32183724b897934233652cd29820d0ad6608d1b562ee336c7a662659909988fad62b4c15d460c305a30854cc695792eadaada0b69a233ce71d6156668d9056aee6986c8b699accb1a5c834a33257aee60c5dd710af5ed1d0b49ee1eebb859cd4aee698bb99ac68e68d78f96d4475a903e4d35dc374cc982ceaea1831995dda50c318d33c66c39d8d38657af60a75dc635830c131abf9696743dc73822caf1ceda88e8bd1ba608bf82d5b50f96757734d7568c16731e578ce9b211633ae19a934c70ccd634ba8e68ba9734741a6ba860a66ce98d6656b0af1c117b2e6dab7a2e65fc2d44cccd5edcd0679ee14e5e88512ada85fcbd70caf16b34c30c5987bad24e8285333358d0e69babab2a09f274668d08b330416b29d7f16923c66c9f34c35eb996b31218232e51d6916b3757f17f35ebd95e2d623e6ad7b33c30c698ab0ab7346e8c18ce93e6246757f30427cb31832d6352bd99ed3aba6a832ac497931eab97b33267411f45469daf27ebd8759672e22f26bd7b63c0d363c618c79aa39da55ac1b2d78cd1ab296578f760d8d17b2d623ebb8d59955ccc1ada0d196a39c7d8609a2d78d58dcb063ec34c75b2a5e58f073b461af3ed8f5ec0e760da35dc1af6ad9519560c34d790dd345735d561))))
(br 123
(br 115
(k 9 16 0x6356126c4fcc51a5049a7e27cd116a193434a998a34cb30ae993314699720f12ccb08d12bc3149d8bb93f284bb05acb3434634a792e29425c9f976868b08c190d53ceb08695d1e4b33144342f4b09f633a584bb07d2c24e9ba06297f3ac264b36343656d0c5574b9086a9e126bf8478ce98d10a24d0d15d2ea5c966688ba85fd6b2cc2e4d116a6996e0a12f44e85c85e932698cf5f41a52e65fc34d9b2e4478b4aa6b68a99ba2745845e4a989d5d59d0cf0cb9a76ccbf9722bc66ca991e34254c9d5745fc574cf5f4c10ae9721722744c9760b92ec9f15d2bc5a43458d1715d45cd5d26c1722d44c976be85c4b916919e5d8c124cd517b0b569c64c64cd165c1ba12e68afe26426c608498a133cb51fc2d4bd825cd10cf2d47f266d78574634aeb4ebf8b4b3617966d932a618d5fd6b23c18225c52b4217f33654c7d04b8fa5086bc7d274344a537466c2faa99bf1a9332b5b2e2d6bfad28f8366c696d2e412e5a5b316d64c8c97a2dc574c6ae22d4574c153ccb)
(k 9 18 0xbd12e1364fc971828f8af28cd511f34432a574d51a2b989f9733ac0fb35e34463567674af14f0579756750d1aa5e814e6a9465f51f374336868d52c26c86a9612fa1f6578345bf346d782d466cd113334cd547c634d91795cd770a30c6a1a6659b1f627e32c4fcd934c2babfae6b596e1a61aa0be9baaeae617a688d927c5d42bab985cc568c121cbb3746c8ae97d31a6a82449f34d1f0be843b1acb8c988723ccb0d30ba9ba06097adc9a643a9ea98bf88f1a22cc1a24f8ef5cc060b3a4794f13e5e9a62ba2ba5b9b229e12653d7b19510d57466d7d5fc3bd7332c5ec2ea658ba95d6759b19b60c4ccbcae6166bb95ea3837423e4b8d230447c7f32c25ca302cece96b67c609af23cd30654875cc54c54d7d1aa6e8d30be825cd560cb5b3e4797615d37465cd30bb0b495d5cc674609a66a8574c11922e45d9d6cf93e1921826885689f34c31a5297d32c2ba609aa7781bac499b1af1826aa3e5b82dccb1b205299635e5ba1a27c635613743746bc6bd155cc6bc971826a95e9d865ccd97a0519aa54d750973c43c41e4d52bc499a218a345790d79aa2a65eaba2ea1aa2ccaf2d430654c6f10633654cd36ac25cb682dc5e5930a559c25cb966c31a5d45d4ce92ec996754cd115331217964c66d6719b5ec9722c1e24698917554c25cd52d4cb19b1ab336b682d5952f25ad9d057b362e46a9535741364b85bb362e58d364cf))
(br 125
(k 9 16 0x2dcdd0dd13eb99761ca089474b698206d304c92bc31a579de0ce9ba5793b344634182bd8b9976b69b218d3946e85b98a33a6c86fd7710a37446846b3a1835fd1d304e70dd15e364cd0cc9ce34c3342b4e51b2179264e76342f2738c18e7684c6aba0d3199394ad073b4e4c86649d9de34a085664d139c2bce50d11a72ee4f9b21b239db53056d0ad0c15b5752e42f25d86bd8d13e9d82bc9f97663477ad65b4558af0ab2643747595a2da6086bcc11750d95b51514b3ac8f63c5cc374af5ac3bc5d4af19d2ea478579af635831a52eabb98618353c5dc6199d040b4a6e8d10dd15e69b1e31a31a5d5836bc4ec5e94f3acb71ab1760c13151d18331e4fcbb85bb26b683153f16e16ec9b1a1761752acc1374e75843ac0bb9426282858d35e9f9762ea619ce0499a64f9460d930c177344e502ed8d4fcd9264af0579ca1867595a0c69a2334a519d0bf86195ed797615e7285e9a60852ec72aea6e8ce8674ba9ba2ea1ba57afe5d8579a6b485fce71ab05760c5d4bb6bc27cc7ae67596e868728dd05e9d60bb5dce509f3061772ecaf374b702adbf2bc3959f1733bc2ecc681825d8e567d7937e15ecbaee1572ea4785dcc13b42e42963f8a31a6479de1ca15623ccbaee5783048f3ac2ec1825795665cdd63cc30cd0b737427cc49a614a6acc18cf9af65cc34ec1764085c98614a25419d2bc63c9f09f60cab3745c9820bb5dc9939d7d)
(br 135
(br 115
(k 8 14 0x294b58c996921583674c68af1e45acbb3745e8b55d449a1a0d15d4ae97232a1a23acc9b1a0d163d7558419d3745298634c5aafa0f11f416313a4b97a6182e4c33942ecb08c33742945c84d8ab3c4699a20ba972294cf0b199333cab2d4cb0d11a11a153cbc96b16a2bcb916b584ba83b4688cdaf2326a7aeaa986e857af2be98217534233ab4ad60ba96a5982ccaf33c2ecdd65432c304ab53c2ec15e34d975a42cc6eb421a61665782d45099d65d7533d5d3541792f65d4ca95d2cc5accab321666ab421722942fa6099617f306688c697d5e45f5972cc24c5999734d930c1059b2e6185844eaf2574d905e8b917d3057929e574cb3ac99)
(k 9 16 0xcb9ca8a8dd0df9660fe1866559711529ce52d237e608dd4ec2f45d4c696d3941ca539562dcd08cead23756b0a71ba5d431e2eac68c6b3ab58558ba9aa15e2eacd8c7ad665b2a2a65f57939430463428c3357d47cab0b51752ec35eba9572c651a1a768b68b18cdaea31e306c69632ea6894631a2da6958f0336de97ac6b3a31e32ecdaea0bd1672358d19d63c5ed6d0c35d431a5b58f18d6758932d6b18f33a2d61724d8c31724699654c28d9b6342d45cafa16a17a65aeabc85e8af0508a7196c686597a196baad66a9e2678a78d90ab0af30c55c8f0f91ba5b8bc99e72833aba86a99b1ba6e42bd9d0af33d8d3956b17d04fafa0bb27cc6aa617a274b7374182a9b2618209b2b45e8b74345599e769a61e217b434cf18d0cf3c4ba97d5e426443575065986b0b2a10d10d33c4346e96e1867894216e176538538f133cbd05396e6cb0631a2c22645f57b6545f4ed173306312beaba9d86197517318f6541325eb1a7684f8d953c32613ec7b1a5cd79183575533ac196355151f223e6756904f9a760c334b59a747cab8c18c12bc2ac182728ad19a8a9af0cd3e43e4142c6a2a6a8eb63c5b4be8478668fe8a8b594a5a475996618bc8b59792b4ae8658c31693458d06495d3ac3ad8d264634d51691da5ac5f57917d674c14ecef))
(br 119
(br 106
(k 8 14 0x678284cf2d45f4ae98232ab996b0c10e522a4746345ed995d56b073b1aa797d0b56542fa674629822d55d2ac266579150ae85cca35ad1515e5589719e6585f424c8f55c2eac7867b3a675752fa182bf91e196c9899ae6a393f05599e0b933cb517d17f574c139c5753b2ee33a4ccc685599eb59a617d55c8a867ac60a122ac797b0baa2ac18caae6ec86999d2ea7c8ecad22ea2aebe847aba608679a20a12face8d131abb88f832c8f94658c459561825a4ba9775cc5ccd35acc3)
(k 9 15 0x628448bb344654e507930419e5d4c1192175304d11a134c728674c519b3458d5ac0ad6359b1a15cc31a264ae8cd982bcb4a0ad0d35d51d352635990394ab1a534cad06893313b5acad142156bab323321332d6cc89a1a46944cc2659b664a130457431e7396b665735b4196998bc8998af5b46951d1335d4ad16d305b52e4156678518ad172304d319b32c32c7586587c9a632455a8e08ab1eab8c7ac661830d79346bb8346c491d63c55d9b3062f2bb99e47851ced0d18cdaf22acc133c1867599228e23c991822b41f49d30c30cab19e7285e4ad030d57276478af1966099a528b489f0d791e60823ccd3e4334eb63c3053b30c304ab015e34cc330466af23b57705088f0c111ec48bca3a0b968d7563c6597733cbb05aaee0ba9ca5296932c1322ac8f0998d799e479692ee6184f8ab08f266528735af264cb1332ba5c899851da31934cccb1792666193a609cebe82da528eb30c14a558970ab2bcd10c91562e4d30c519d16a294cf05082f2c799e5acbb8eb30d9d33408b2aca518633cd128c0baa3e4ec4b9a2558a30ab2766988a8eb2ee6195a0b539c47c619474542e6619d63125b4be88eaea67856830ca31562fa5a99e1ce4b8619d6ce996788675750f90a564c32c60932be867b1a3266bc63da533a5d45dd6d3442ae51cbbaf24eca71a517719d64c674cd17d4745dda52eabc96a19d5d460ccf9775f40cb4558f35e60cbdb1a6183ad3b1a6126678e706085c88b33c68b1e4eca399618f2d4bd8d299d55c6bd3b16d39c39d8d0e70a515a6799661b46061b4a39d8f0c31ce0e732d93634c1a9e1935b460c315a56343957d18319666b2a2f615e4fc73b1a31a659735ad61))
(br 115
(br 96
(k 9 15 0x1aa998a9af25ac6182645f1aa29eb097a336183674dab5e7681a2cca665aca78c30ab3b4dd03699611e5594b1af68cc999619327cdd3b4578ba87699e1af23c356d79bd63dcd0dd2bcdf9862fe2ae58dcd15ebc835e6596a2bc35e659da2febc93206a8bd6bc2cc559ba5784f8448579425584a9aa2e46bcc99961a63266591ec7a66be834c2acb5b3a2665acb316b2ecd50d535e156688c30559773065ccd1694b5b321aa37575023d9d68cb594f5841bac79930bb09f15edfaee3725dc6eb5e19612a5a86f58f35e61b46bea3a2fe63c29649b32df96b29e5e404547d991d311f5ccbeb1e99817d3758f4cca7b6a332d395629664ccd82144517f17f214d1132cc8234c329e33268b4a132345750bcb4a5a86188516ada85a9335f4b90d11a553cb5ac21ab66cab9932fa5a5535b40cf5e4d4b2e0d5b3ad796905099edeb060d2b060cf60d7969c6a4695a165c6a57f2e41665d5971a160cbf86bcb31bac48cb8b58b55fcc1b3a6a82d2cb99b346312d7afe2bc52c1aa23c9568ccf5f55d)
(br 106
(k 8 13 0x14f2662745a8e50c6ad634a5d4be96a274b18fa2d4b584fa666c8ca93325cd2af61f4688ce9752fa5a9952ba2ba9995e2f65d42d64cb1a4ccbe9ca598ba8a792e17a344af2fa4fdbd34a64c9995d0b3264d91330b49e2a78598cb15e4c93a16313a598caa7e5a819ea7aea5f433c68b1a19eb5933394ab053d9715d5fd691774cc13e13e55a662c6ae8aeafe32e16a57ad65985c4bf97553c2cd9505f5ad3f02e58f5c464d7516a2ea15e2ad8d33ab597d1532d666c2ccb5574cf34c2ea164b313f26c5c85d5690cba3ad298d5ac09b6bc6f0d7936578b59a71972bc16657b5ed0865cc195e1bd6ccc6857b06bfad2086b2e6a4b912a67aba0b5a3e5fcd79662d61253f2641a718d2fabba3e5996905756917c628bb8bdb5e5995e13a1e448863c9d27c09f1e45f1af2cc2cc692bcdd4ccbb)
(k 9 17 0x81186ce9ba34c266728b69b21332ec5798a1b239434d7534413a6eafa5581a2c6b8a1ba34c2d4d9169345891892d2b682bc69b12ae8091234d3091394d106e97634c729da27e5a84e8d795e63cc367439469afa1da29e628c18374793b4b597630c5a8e51a22ee1e4599a6baa1a14f18a21a688be90d099afa5e85eae269aea5c82e4f92ee31a65457b5e47c5dc9fad616d364674b689727e64cc51a65a85796b3742ee8f8ca9830d36341e4d1aead79a20b963415e6ac7281e4c53ac69b1a1713ac69aead78699930bd3ac6eb4aa7ac2153284166368509532ecbd1531a6584c50559666885d4d32e42e4998a79330bd156688ba97f2e4d325c102598bd16b13e4cc769762e49d17f193061185af4cc618d15a4bd133314344214a79335a4b911f2cc970c32841f4998c31664e9e217d2da5d4a517553c53cdd0bd19317625ca50529da5099e728c68c503f8bb28416e6e93a2ea1424e88504daa64497a2a6529da29e9982c2a78c25c8528b91420be8fec793a619d629e07b326ba852afab4864cbead2448172ba9631755f5691ca4b85f59716b326bf9662ea0932eca51932da5f4b933cb532c0d3ae68f8ae9bf65c58cba97b6bda11a116b664665af2fabf8a7832ce52ac314d9055ada5a8ba8af18d2da5f57f2cca50579a53326c8d29761666985e58f2fe6bc2cc6fcb5a1a34ca986c8d16659d6345fcb999b18f6956d02ccb71e2688d797616e6185b9a6ba87685ec1acaf394c304489999730ce52d57d5dc32a13e5e58d2da1973157503f99634d7d0be9862966585f4c32dc8f63c2ea6285f57518a5e8b91b234d7f1791ab5ecae96d1b95d54f3ac3ac654b51953641565acd963436432a2c2c69ca33a6c9660fa579a205c9615ad8d09364cd30d90b76945d8d28bb31464c635a534d6d4fc99)))
(k 9 15 0x991da53c53cb9b061dabb93b13b23c1755cc998c312e3f83e5830cb30d4f08e84b986c68d30a15d48f63c9f83b5730c193a434364b90d923ca79862e62ea4344357d0b95842e652ccb2742fa32d4b23cc363c2fe63c65afa17d4cc76ae6a387684b85e9a6c795d05f4c157467c5daeab98b4a9ea984c85fd7d5e45ccbe98d5753b27c032ecf96732cd331e17567c2ed5d5cd5327c2dd770d90d91a64f8d297d2f42a6a798f2fe6586653309f5d4bf9955cd470609b232c5dc8f08f54ca78a586e942161694d903f92e658296c69b232c8f17d17254cba8f15cd8f30c2ce2a6c798323c23c6f37e0dd332b98c118f17365cd327c34d7f4eca718321a30c788b91751533046f0c315a4b8bc8f152c53c4582e57b30c2ea62854d9722c648ae972394970e552ccb0448f13b4aeb1a608de1e27683b46f5d42eaa7916654bcb1e30c2dcb90ba93f1463058f29c2ea6085c90634dab08b0a725c25cc30e52eaa994b32cbd14b29e67454c61b1a18629d950f1296bc95d364cf)))))))
(br 121
(br 155
(br 96
(br 174
(k 9 14 0x1672f202dc4f9cebeb565942eacdaf2bf85b8e718e508284b76bc70c688e72cdab13b59c19ee1857c952fe73977065345790d5afe19eb3acac481b2d484c839cbd2544eaf22de6e869c9568d8968413abc8d58d79321ceba8d7b9213abcafe5bc624b58e1aded08538e71ab684595750ff4ccb7839da133d776743346396f6956531c778779ce3564f8619ba508bc8dd29c5945e4475892ea5099e0e713e33c59575266de9af0835dcc72846e85085099e53867936ce87f89d9772fe4f86c94e39cfb13b1771fc276b78de33a5bcd08b79ba4f84a8d116b3345dcd53fcb365c2be1c16ad9b55c59cafa763427642eeecb56b98ce867bb25fd651570b718ed58af8d5afe538b399ee1833c17533ca113ecdaae4ec6757765c65c3546c9fe57c65c669de1652843559d33d6b1791423560c71fcb289f284cbafe17218e4cc6194227cef17f2cc14227d3309f5e459abe2be2ea57cd513e12257c57cb92d4cf39d85)
(k 9 14 0xb982856f1363061b2b7ad62d65385ad6f30cc799f332bb9830ff5ac364334a15bc5bd674cd9d0c793e344674bf9ce7d8326e094239ace86e81fcc730665ce73ec64da30618b7850b3a5eb2e32eab83bd9d39c295674cc3bc998a50bd2ae678389bd0a119e264bd39d795f419abc8d917939c9f9a30cf2765cced067b463b42b4768cd5e419a63d7965d5703ed9707699e3357955cc98c19976656b0ce96755c4743bd7d39c64c5ace70c31ceab9ba0b755ccd03fc9d6746e9b299b0a0509cd33c66b3a16755c06ab069f9776959d070d3f2ee6859d166b78668ed6656b167344306a58ceb321865fc77aae17a3b4be99d5bc3447799a7d86f5891896942f47698f0ed15a678cd55d795941573b4cf0ed1866e864cd55ac4cce70e98cbb82768d59a3614374678b798368c18339c1e4d568cb56742b41fec186386a99ecb96f6746ead60d56145dcb596f6746ea665085bd9d2ca344739660b72f4ab85e8933441725a8d11ba73822d972fe39cb599d594fb0bd09b049284ed1ce1af32656864c693b4d15e575))
(br 123
(k 7 13 0x598594a715614eae84c8a72ccbd13f1a564cc295d2d40fa39a73ace4f9536341fd652ba5e9662b4d10539422ac13eae8d12d6599ba3542ca1baca97d1672a65acbf96f574b315664833aba97a2e42f42c259967634d10508285532d6c696f19d5d4bd5e433a5bcb397a10a5caba1a36745e56f16730223ab78ceaea5e8b59672de2e55d15d5f4b50b39a22ce2d5792b4cf)
(k 9 15 0x5183b449aca9f84995731a52827eb29262b4b311d1da4284296a2e456aca1a216a344ed15aab8a133c2ca4897a27e16b284116618b933cbd18d09f8faba84e88b27e5e94a0fa5982ad7517a5a9ce050b3aba8b58b98c296a5955d2cc2d429c598af85bd9d5d4a157422cbd1752b4cf17730a4e8598c19652d45ea7e6a8284c31f630a768d119715d0dd1dec68cb9336149d73c13b634bc830d975745dced05bb1e2f533275bd04e96ed5869d8516b33acc83ed992d67c8126cca3a4cd930c99852b41f277b3a37465cb587f9666a86a85e5970835ad9d33dbd02859733cb088e8cf13ec985c85694a6387f96f2be5985988f675ab22c2fed586799d63c61463561076b1abf83556b050906768fb675654fccd0c30ba98e4fc5d4c685d59718eb596617a37a4b94e6a8604ab98e1795d45e58d32a599a20932cc634b59aa116634508af87d2cc5ad3f17a639ce08b5acb384fcb52d6ce85e9da33a18d22dab5e42ce6acbd65416a668ed6141425e8618a767433a8e96a11e284ed19d1da1725eaf2ba99e7885c8c70508caace2ceae95f0a15bccf13a2ce9f8ce8508568a7112ce99eba97a2ca3b4b382e48f5742fa7684eaba5d44ccad0b717530c5d44eabace94219d0bd5d55d2ccc90b798614e3b42dc224a722c9f97a6e82a631e47b3a266c996f22c67457cc716e4e93f334eb0991ba674c286eb1a2d630ccd18d17f574355852c20b331c648998992dc4746796ace86e86eb3a1bac6b323c829cde86f4d1b3a142c49863ca1f2e68598f96746ead6c68bc98313e14223c4fa662cc0f939ace9896f4a71320b330cb56142d4c2859d852fede85398519d68434ebf89f65cb786749f19d69c69d7f6acb30991ab142c48618a7142ce9d619d27cc49baae93a31a61416ac18b099d5942caceade634c2ad60c693e598c698e614fb4fcd9)))
(br 157
(br 174
(k 7 14 0x35e35ecd833660af2b78cb8334eb165304ff10215e34ec29aab9865c59ae62f2d7969182a982bc75ade382b4b866bc1af5bcc15f4365a71672debd8c2abe4e8608599a22f259ccb9851d66c9fe34e33670c09f25dc32bc27cd359caf9aa0d15e40e7305af1d634ccdb2ea9b122de5b4365790b919a33a59cd56142bcb38be873af24e8cb97933ab79530d51ce342b396d2f22de2bd972e4c155c304346c28b2ae665cd50e71731666ab4e5bd6b)
(br 181
(k 7 10 0xb78b7ac23c42f4688694d9634274dd19d09fb1ab09a6c482de23ec295eaf8e188f32e699aa0a736434cf7635610d36641861a653b1a6a8386c695eb79f21e2664bc8bcada16d3c4ceb4265c5e9a62bc4e8b09721a62e5a709d66447ccb9aac69ce19a1995b4c11a72e66a84fc305a7695610b32d25ccff0fb5bd65)
(k 9 16 0x6a8c991f5b4196c28e767433a658d55f45a4c28ceae65f45ccc2b0263421650af6618c6847ada5f45cd9d29c2feb097b19d2d24fd6d3442ca598b08b53bc2845bcef30c30a6684e9e217a7b82fa7393a5ecb79820509165e8cd0cd10e614674539424e85c8ff2de274c13accb1af0b93e46ad850bd15a615811576941cebe8abb0acf82f49f1de3059307895a1261e25692a1f24e85c99ac69a6029d892de304b0b4a5e8d28c1312b685799a6c8c68634f72946f4c1345790c11de1a6538c69971995bc17a75aca1fe5bcb298242c55cc699354ccb0cb04bb3a668b29a6304b70eb0eb2b4674c1157614c33b43345b4d9057b3a3445b4d92fa18d2bcb7afe4782bcbd1b21a2568568af3345bc5697d19a60972097334304b315e2da634d93fc16f2bc2bd653342f4b68cd31a6886685cd991856956d0bd634d90614c69b2d58c1374304e19810c164cc68539ba2fe9f9a6b09f62a65f45ece2ada3a61df5b5c55bcc285f4995cc714336b7a7e132cc86c8bd19a374af09934c31a78bb2bf82d45785794e34d7f17b09964d853541aabf8375675f4334beaf219a355850669531e2e2adaab8454c99b23445bd3f1a52cc619e21e2658789a20cb3dc73aa60a73ac4fcd13fc29c7b85395e634d504a9e26ac6a9a65e85e8c69aa4e8458d316f27434c7b9aa6eb1213f2d45bc9fb4a0af5bcb68b6a7e5e8d29ba2746147583dd813757d13f11f5b44fdb333437434cc31960dd694d90b3186374d506eb5e688cd635610759322a6699da1920812f4be8ed34c688429ba085374214d13dc2c26995e17a0715f4dd27434c34469ada5f434c9d1da5a85a5b71322d2579aa0973542257d0cb95e2fad5ade4fc5bc57ad2668758688c35a4f167595)))
(br 159
(k 9 15 0x15a6d46bdcd0cd6141a55dd851b55d43556f674675610c10a157c5dcb49836756d0c70a116626cd518509b5842bc5fc9b6740e26a96630a1aace942668354b099a3e8788b30d596f734ceac22842cd672f43bc694b32be19e3346c942b6b2a2fe31ace85b8d318e585750ce8bab5ebf8dd19b1a6b385e85eafe12a2ad67634594b08cdafe66b2a073966166af8afaceca816f306bbb4ad1b3ab69a22ca3442d5851a733a66415eceade382674b7b2a16522c69c634992848f86696ac28332deaca342ce819e7fb3ac6acecd847460b821fe66470d656742b4e71a62b4991a7334182d39ba2d5852de1821ce31ed09e21ce594c71653fc74c5958f33a19a3051f6656d0b6a3e67463c64cc7b3a5b45dcc799ab2839cd105eace698c719a2bd8d585a518f0b36346158102bdc7635670e70c163d6d57d6b08f0cd3fc3342ce5e85099a1425a85e877aca608479672b4ff33c2ea2d4a13c4126334d117a3246e9560b5aca2da59d1f2ac2b44f97a698b385a8b69672f59d0cd04c9755fc8f0478ba98d5fcb70c2906c98cd6745ad67594c73b416d39cc11b23342da2e42f4ff3042f4558af91e5bc2beb69726c86c9ba1fe669662961b45bcbf8ab177674674858648ab594bbac266858436aca634b699d18d2dab897a17a334c10bd39c182c296b16f59c5bd7f0c1156b09ba578304bb95a12ed3831e4995e15e24d1f05c4932f46093eb09a610e69c68c64ccd5dc1a670d9d326b385956b19b5fc7f0ed1b55b433a2b5653342b466ac2858ce97f30a2feb296d0830831acd1aee2ce31a624b3adaafb560a159427cd29a22ca2eec696d3656f31cfb)
(br 163
(k 9 15 0xc0b3a08a9aa5a9931691bace82ccb50d33757505d4bd54cc982f4eb6743ad650d1354a76542ea608b7b2618214275b3a18e14e31ceb5943fc55d7d5dced0d53263045d46a8b294e33442d7d1baca8d10ba8eb1bacab3a2ea5940c7595753043c41a6beaeabb9da33e65c2fa8f8ba8be9756bce6b3ed49810dd6546a5972ea3046aafa1aad3875b2a32acf826c73afa6eb820d52cae196f16f1af5dce18eb2643adcd16f34ebab3aaeafe09534a1a6ceafa0605531ce8a873b3a2fe5bcc9aca5e817a7396a3557d0e994e6e86ad931a266b2ab0823cd52ca19a19a6a85f5af0cd2fa8fb461aa1aa39da319ace96a1821aa3057d039d83346132355ab5f57f11f5d439abfb3a19d11e6a8479b2594ff57439c64c1826bd575f4d39422ba3757517d33e3327798f0d569c32e6a9fecea661a61566682ad653043345f4c119ebb84798e76b0a19342c3b454ceb0cf3e5cd0d30f139c0cf6bd8f54dbd07b99e32669864d532ae60864cd342c2bc698669827c8cf8274c164c34cde84e982ab9cebe85d4de97a37a18e3b57554c85b2a0c13dc30407930464cd16bd5306397a73aea2fa7c8cd674334bb8ab9935f419a67869ccd2fa698d93e43645f4c139c060b6aabaee76b0a067b2ea986f42ea678eb60d532dece8675532fa2fabfaee19e1c355c5eafa73aba2ba0cbb665c83057f31c1a667833d8f3055355c31cb08d0afec087faf615a15a15a679a61a6674cd1ee1de33c6f433cbd19a3b5b73423fc4c982c98678b51a631c2f4b915a17a2b4c10c995a6881a2da9821fe31ceb3b57559579)
(br 165
(br 188
(k 9 15 0xdaaee1ab5dd7d0f10c1336182698cb5f4e71f21bd6345b4ec821cf10cf32cad6d46f5c31c515a31a768c79656f4b6aa619e34c16a738cb7157d0de8deaa6b286585399e4cccb832d3339c196d2932be87f9972fe5956d305930cb99e37ac786897f2ca54ccb98531c2f4c98cd15a19e57c5dc3bce767c64d7f0b913ac78d98c7aca54d973057d1c52da78aae0b534c0992f4c705a932698cf5f432c73b2e33c73afa35eb28778a118e4e8be95635e03f99633d7d63d53304634a989d36434c2ba639822a6559a2067b862ba689821827585e89d364ff05099e17a2b4cb09934c688c69b278b1218218233c2fad59bd67c635af2fe638bb8bbafa4e8304c770c0d5b06598cf67cbf99b17d1bd77d773c42fa698c10cf6f58f0c48b2b5ec186c8af0af33c688c15dc5dc2bd835fc6f43358d63cff028456b5e34ccf0bb99719a17a32c50b5e2b4cf6f415d6bcff3046f434d8d63d5367463c0c16ad65334615a533a196182668d305c8b3196738c299ad58cf99307c9a52f429d9315ad599ebe86ccc4b56356bf9932f619a33c22ad58cf32d8f63561)
(k 9 16 0x1895941ab1e2678cb996c4b0a3121fe60ada50832ca15fc354d396d15330ad58c2ba6356d49421aa5b4b362455daf1ab5cc34ec29af050aa6354d7b12cb85f5ab031cc1166d58d598960c65c0a139cc11bad5afae08d58ff34ed7afeae83aca73565b4ec8678cd0304ff156e68f12858518d1ab70d7f1736045dc274a165c60c6dccf08113acb86789d1822bc65d7f1a62fe33c54cc16acc70ef0ef61460caf0352cdb86cb8d3b5660d7f1c333cd506692e3ac678bf9827fabace82fe60aba2fe478b99770f15b46bc60d532fe0c15fcff0d49826aabace9a23120d9326d594233e0ef305830d90c139c57aeece81a6cfaee1dec9aae35e2ae57c31c5f457cc755c7fb820ab70463b4e31e2eeabb5e18e3fd93284304c78e1ad234e15e7faee0ad5dc6e8bb982cc8c799f5f59d6153319931e64cd386986c95e1b273afe0d32b4d3815ebf9a6be91e1b214e60c60d931b51ab5f5773bc1a6538d38fecf8c498557c16d364c115e18206b15d244c160ce70a712e69afe63825cc715d1a21423645ccd13126198233a33460d7f2bcff06e8a730463cd7aca63467433457bc2c18e998d1cd33ac18609bacc8538c295e0c33bc638b3334364e71933442bcdd6ac15e498c98dd29cd3584fb))
(k 8 12 0xcf819ab4b26326beb1e075b12cd830d9b63cba8cd9ce31e39cabafa508668be863b36608be8c7b36758b79c32fa6e830465b1e2f5696742fa6e8cb9a61862ae69b360972f46e8c119a18273ad28f83accb0eb15d3059b19a32666cd1055ccb99673afa3b255c4551f34c0c1344c706098e6c8558574ab344619ce0cb97725d1f34c25c608d595763cc984b8875bccb0c33fdaf5e45b4c789f0b6b1e304c15bc63cab32c5bcbd67433a6998947ccaad205ead26659d6e419a33a6098631c3745e9a633e18f5a59d32c38634cdeb2e1976f4675cb67c33a6999f31e31dab55d7d05ab3a18221ccb6bd67))))))
(br 171
(br 125
(k 9 15 0x39439439430a594e52bcf9068d8f16d57ce51a6a58529da17d1852fa728cd4dc639ba1ba394638d353cc32160930af30ccd0d10c795f614c33942fa578cd374614d34ec2ec614b5ac617f34eb18b19767381fc5796f0771ce2bcbb30da31261cec9864c689ca0cd3956318634c394e70e515e34cdd4ec19ac28f915f3753303366386395e73a6633664ce518634d4f2dc26e7785b85bcb75ac859ba1ba2bd3b1b251816d66cc998e738738b69b237431e6197d0d3326768b69b239c8f05847330d6f0ad1a62da7384999a1ceae9729d82fa0f630aaf98e998bb17f2c22bc9339c39c1cebe91e1ce1debb95f2e416d1cec4b7e5f4bb98e61a960dd0dd2c6b58b59ca5b84cc6e96e16e578c757c32e778af1895bcbe96f1ba578bb0af1fc74cef0e51b21b25194b0cd2ec8f0d92e58f1a519d2cacc9790dd5d4c2877972b58bc98518558d5f30c11e2bcc316e498418c717d2bc2bd970af24c126d197617116e2bd85312052b36578579262be638a796eba8aeaf20c766d7d4cc58ccb8c499d31eb59710bd197575790a15d4be9860831fc998c764ce74dcc1)
(br 133
(k 8 14 0x6a9f25dc6e8728af0ed27ccb16e0b923c5d8be9962bc53c5a4af3545b9ce12e182d798e0729165686e9460a32e6769822d22fabc9733044cc31d73614ed1b214a23c5cca712e728294609da6e9960768c11bab998e5b87287893332caf07297925c25ced0d516e6e823d793e433a18ec29793b4c134c2fe6c8b50b714a6384b9a611e34434cb718a26609764d792e41935a45291e5a8639ba6586986aa66578ce823d8533a33a08f2d5855f5332f22a61a22f2658c531ced17f574c139d470568618a5182659ca0c332cdd0c314a1a66e8a99827685f4ca86a8ed61461460af2b195309716e11e5e427d7d304d339d3b)
(br 135
(k 8 18 0x136614b0860af217d3043056139c6a9723c45a56d2c26146e8b78b592622a6f57964c5a46eb3a6cc23c11e274c3126bc98230a126df83558565d6332c5d88a946064c8f13abc9821aa7c8bc8bc9f2b08869ba6987783263057939ccb19e1822fad985845c8679e2e199617939d731aa61a961a632639d790c30609ab326bc99d33d4b54c30461a9e05f4bab1e59cc10f128ccf02858f2d6b297d0ba95a06b2b45f5790a7354e533c2b4ce86a9de1debe9f20ad05795a354e52c6679736142b4dd30d37)
(br 115
(br 101
(k 8 17 0x2fe0c13154f2d47695d116172e084ba1a675a31a35e466cc995f2f2e98d199729ed98458a10ef19e2f247afa6185e47797d6ccbfae60c55744785748f33cc98de8c133abc833d790c522acbb1ea985c8ce9120932e424c8f304d3057d9f23c2fa6093e182778ce86257d5e58f08f2fa19d5a41b95f5155e58f17ea98cb88f16d30a37427cc163c142c2abe3667798a17e18231d7d6bc64cba8788b963c32618263af2050b66d7aead3a9e99868c6895d0ce99968d850615a32d4ae9824984b8c134c6ec674934cca985c4c2b461535d4d158416a18e529de57c4f85088696a5f8d30c533a19d4cd7d305730cf08697d394a50c70930934cd7d17d54cc15e5470f10778c365ce51a613e5f45b4be9532c23f9820fe18660b7e0479a61a6bcb26a38778bfac627c1da3997e1792fd532ed3b)
(k 9 17 0x30ab097e31c4cc8f0c70e50d92fcdd0dd3e53713334c4dc9301bd7f25c25c8f03597244a8e2be4dc639360ed1b20af5ac39899ac60fe2bcc3375372ec19e5088903f98e274951722761de2e44cca106394267a6e19e17231d3353c831af0c79ba9b86384c9722fa4e9de1a22e54f0999de18ea7866d852e66bcb297908b18e67a6e508d631e674c2822ca133c31ccf0865084e9f2cb8ce8b2997284bc8f952cb08132a5942a989b857cbba96bcafa11626e1a7614c72854f1691855acb8854d5d5e4bbb365c4bc96b31e54cbbb3a39a0a14dd9d30a53d750a12a6b68d38cdb0a35ecb8af98f33eb685ab3abea662c25f53b23c2fcb68ae97917954d4b1534ec2ba5cafa2f2b0861852d5d31454d332742fc3464cc951731734cc4cd7d3746b04faba5c86199d0deaf25f430d9d30a678ce84fb0a6e94212a2ba4c8528af099b0a399162a6b286153327cc54dcbb05a9de12a3b45e89d14758431eb6aa62ba2d461afa03493a8e869c9d5742664e92a5b4469724784e8d11530479c12757d15316ab6972bc8a984796104c9166396a2d653c5e55d1655b4b908704591e4893e629a66086155d0a7972998458478d62ba6298226c30aa783797211e5a99e0cf1533745caba1854dd6b17319d1ad3313715d4ec9998a2a631431533137434bf2ecd5))
(k 8 15 0x19318958c182cd83056f2eacd8b568cc98ce86099a5756b4dca30b515d0c15e46934ccf08fb6a66422c146ba9422ea5f4c14dc31c78ada142a7830a67561376bc8bcb2e58418299b3abe8569e2a58999aa1793942845699e1796142b457867942ba8c28b2af2668bc9af5f4c10cf0ad182669f29bb1e0508cd33c28430a508594b7942ce99e30a669820c133cf94dd6b30c31c304788394c30e51b333c30cd313e60afabc861ababb8d18574c12f24f85e49f2b43465680932d4569aad191e2ba6085caf26782664f99a24c3346398213e698d18bc961304cf03d89f19714231460ae6998b5066b2ed185f58557424cd1354a30a51aa2660cd4cd150cd29423ccd98217d304d327c30a6a852af2574304ed1ec3045199e65a8e2c609917927cc115d354d316d2d230a2bc418d19792b4cd0be8b9304e50584be91e609a61a63e4b49aa618b48498cd94a27d932c62fa25cd30d33045bcc332d3b)))))
(br 106
(br 181
(br 155
(k 9 15 0x638af15d18a274c12ac2ea24d6533c30433a608ce99ab286295d5cc2b645a76177304af30c5dcb99831830e56359317f086a7e3058319d33d630bf4cc2ba64d7331a1652bc7293316ac28c18cf0fac199326611667b7e2bd9d0b2ac6574ba99315d09b395bf65c30ae18d0872b0ab193f1655757f2cc15e3e8c1a7e30627ece86355f1834fda70b565c33aaeafe59822c59a7e2bcc50464b36342cc37a59ac619e4fcbbb1ace9750c133aaeaca0b32fc6753f2ea11667a1a5d9ce1ca2c67781cac68b295e6795d0cf5d41426085799eb19860b1975674f1175304634f91ba518bb43c15e6085d4c69e2364b299e17515e574b199e15e5cc7b05eaea574c130c2ea6185199e4d815e6785695b634e51822c69f9760d622c6746155d27e33ab18b18bb93a23460b524ec65c65d8322cbb0235a930a2662659d6342dc635a95d45fcc28d397f6746159758ce5013ace99730a73973395931851bd352ba88e8674e76159305b15e193674c29ce4ed8d3c4b33fc17f58ca99ba24cc28614c6ac69f95b05ab3a22cb399e2ea54c3e4122ceaa6c682fc6792631e24d8d64c2fcbf8ef5cc614d09a735234e64cb787c8face8ce860b72bfac60c12fd332ac3fc2ca5ccef18f23cab15e0b29823e4931bf2de9d8b29fe5f82358d2ea3046c818ae691a304bab1e0c523460aca142364c296557433a5095d2bccf28cf7)
(k 9 17 0xc767447cbf0af34cf11ba2ca67431a578d2aca699ca06f1a505f66cbf19b19b26c326b299d2fccf28c43424d9d1651672dc22c5b9670face97a1366c9a615a4342e58d10d2f4584c28728538fa306b3b3a1468fb4a11e29e26c23d7f17759c59c7734c614bf99d0992fca366cab3dc66c314d319b0a734d9d18305785a8face8ce94231a62aca2c619d694a347cab3bc1652cdc33367f84d89316319324c1cc434932ac21a5591621a5d85a8b298a6982748e90d26464cb52cd850d298a057916c69652cc868c6b3a062b4ac6b26b0866cb75fce70674ab61430c62878956c68584d38c561418ac2ab60f93158d34c595730c157461468d1f16523ebf86299d1852ecc291f1ccab0732bd830ce97664cc18af9a7614614b4afe59859b2e3061663055d5cc2feb28af0af6346159734ce70c69ca2b6788dd1730cb56c664b7ad233a609de1635fccb9731a6614e743c32c5a413a60b0a738c296930634a5a4af9665d86155d5cc519fe1560b759c64c93146d2864cb492634e5197e30a167694538b3932c68b398563cd30dd2d22bac2999326b99ee9d95307fb3a59d33))
(br 176
(k 8 18 0x2965941ce59b4a14652c4dc678394cf52c7bb261de39c7ba7e1673dc579bac683fd3707ba7664c8f0f72ec31a9b89bb26a99471a526e57d3f10d18d33c0ab3947ba1a9f8738f72f431c5d4f73745d49fb3a688c497513f2ea5e87799a17551c2acafa7e8697d2d5950ca9fe1ca3754b14b3bc1f2ca8ef4ecc30c78d127e4ed8d09d996778c6a1628e4ecf71ba15e32d1d09b97a32c9dafa1761765a89d93f28e4ec9f96a344a33dc17e344f733c58c61460a96618a38c33bc51cd30f71de6590b674196778778779a2ce8658c33fc146689ee6289f8dd11e0c12d465b3a314e715b13f3dc36456d3b21628e7b92e39c678244f73750d68c1ee39d7516534a1ce23ecf9a5614bd8628c789f98a1a67397a47d7573463c3bcc50a98b7314f709f85c4d345434c45b0a628a99ba73873a3e59d8d06e98509719e699ce2ea634f74354f)
(br 186
(k 9 16 0xe68ad95a654c287b8d19ce86847c85afe5bcca95b674b505ba3e216ca8c18b71a364c599ce68847c35eb28cf28c14269c5ecb71ccc99ce15677b0634c33c73b1e2fe39c394b717e28c67a16a783947ba1a2e6cb8dd18332629c5a5731bace8674c29de3dc2fac19851a673aba173434ae828cad9eee681baaeb0654cc986eae6ce9a20a31962fe698d7b1e7b91f1a53bc18f326da9a60e635ec9b060dd64c6bd8f54ce753d4704e95b2ee618559ee2ec598574c794234658c28d8314f63c29ec7b267b99e1e23bd0f0cb94605199ec195b67433d9509919d3c4b30ad8bb995674f11953942bcbb30c0e568cbb166688675632e615e77aba7f85586796a2fe30ad08674b32a6d58d4b2e30a182d0ae6ae85a84d96e265a31930dd54d4f39d37026e5783d8b75ccb30bd304166858bd31c698cb394115182e7827d93196638558c13743fc31c658b3474ae8579bac2a8e18f27c5dc8f09118a2e45f9762e660c5cc5dcb564cc286757765c33a3049f0bb3fcafb4e59a6e37218a6398d0a10c169ca1614304c560c614dd11f5ec11e60b1e42c21c3e8c532e2d4729960d3b46af98f34d4f39c31e5cd4719614f32ce70674c14dcc33bc28c2fcd11562dc28e2dcab0ce94f2f4d323c5a4a399629e2e6126a79561632ad851a6739973dd33)
(k 9 16 0xcb8bb3946ea76326698ef1ee4dc9f87b8ff1ce09b3dc5098219a0ef3351f1633925a59d0cea7e19628c97435850c7ad21f25a473b3a1826754b26e1ce58d3b5f41ceb189b28e193086ac65f4c99ce9d9660be9ce9da2a3e40bb39cb34dc2c64d8b197628c276b18ce90d64cb31a633a16686a160e7674ef4fd952d452c0e74ecc10e72cc9baca276296738dd0f74dd8d073b1a1ce4ec971bad186e858c634e564d3b0b351c4342f41cc49a1a634e71ba1467b89d9de9fb2a68851c0bf51d9d28cc18c2ac65cc2fad19a67b94b1ab057857ad2ce8d7b2ae197d16936623e7057d24c5f4e18e18d7b2a6acc28609c15f4b360c704305a316916e654beb8669977126d4b2e69cc1966634c482bcb3156c2887b06306bb9a72cc15e5992e18e2ecdd674634c49850d3aee34e6eb3ab18629850ab0af2cc50b3a5f4c11a710d5f4d352c2ec5cc57c69c5f5775ccbb0c115e65db32cc0ae5989b18519d374608c52ed63059b66366b99a333649a6e7382ad8308f94618260d9d17d24c304d351cef5741691692ba62a8e7b8594c53bc1cae0a1623a306ae85758311530a304c693f34c63469b26629ce0e70dd60cab0594e74fc6e9a61a351ca34354f))))
(br 101
(br 181
(k 7 13 0x2d239c2d234cf70f71a65f8558931a677877858d8507f1a12fd933946ea1e1ca5cc5ccef077ac269833269b4a5ccf70f12e6364ff62418277877ae6062ac2779a616121a8783e9de7285ccff3b5650c296908b56cef1b23b45e43050f0ef2fcb995f15e5bce51ba618c12d25cc7f1e2b4ac2395851a7614b2afe60ac60676ccb196619f5ccf71a618208b30421cb33fc6150d0c1584bb0f764c6946e9851661856e5932e6cb9ce9d94f)
(br 186
(k 9 18 0x69c728cf9af16f17927cd78c32fc27d8f3ac3dcd354c0609ab6bd790304a16bc6ada753ccc97d63c17a2fdaf0c503b4c71bad2863b5ed398f06e98d10ed99b92d2a9a9e5f5932c65ecb99ce30a624d78634eb18ed3abe1ce3950b075afe1d65ec2f673abebc8868c757417e859af0ef20c6756517f66c738b29b931e14aea9e13e6bfb360f11d68e98f2cad381e28e90b1ded798f5841da85ade19b5fce75e442cec97910d6a46e85f453afece81ce2d50d33ad797d58595018ada96139cb2b4a1ce3b46e8eb6bc6946d439cf11bad7a3aa7b2608f99d1a25e4aeb3635ed5afe0b4b66bf875b362feb096e3360c739ced11d1ced9abe36623a42da916e2f2cdab633a69c3ac5fc7598e664ed0474c71dada9a753c5fca7ac23745859564c1d664d7f2b61baaeafa698758739692d48684c8bd34439cdd0264c513e19b116c097a0bd474a73ac13e759de0a73fc8596604fa163dcb33441322e4629d633ac99ce1ce474a50778eb6742c23fd9d39cc15e431c608638bf05eb361ecff3ac3ac518c118e34c9f03d94a304ef1950c114a63a160c53acc28dd0c7304e70cb8518b70bd31c5f89f66c2f4509ce7586394a06298eda96f305793b5730ff0d7b26be8538759dab98302cd9da18e3ac0c53b4eb6545bc5f9ba63d7373422ce6845ae6688ca819e7382fc8b1da758768609ce7fb261d6b7b5e37a1ced7b1e32639c2e426c4c8c72f43bece98a758284628ad14a759da1da39c3b4eb3059b5e4ae81cec7b5e07b1b30c73b46e9ced7b26a7aa617364ccb88eb4e11d0c10e72ac859ba21676ae6cc88e90b1ce6740f67387395642daf5f41ba3b5731d6b7836673b5e5e4ce8d797963d534cd47)
(k 9 15 0x19333a1a25e43459d5cc1ee22a738eb2f4c981a6dfa3a6956530a1a26e8d38b79736bcd2b3a35e35e33ac9b2abeb0216d21a182ce9ce0c164cd319e394778d2859b1a56c64d9d18d6bcd18c69de6883acff21e0c699d68d8f3bc68ce730c30c2e664d8f394394634264bd454598c98b533c2e4728c56142be2657d304e70234adb1a789fe15b1ce2c667b7e0698c1274e719e2ca63468d852fa61b1e2ca34abea8e7781b22e4c339429c64d7d30457cd30bd073b0a4e88698d39427cd3264eb5e430a7399319369c1d61cec298a0699ce30d8d5e46151f0cf3bd8f53d4b1850c2875b5e3758d2b63bc7398635e1bace95b19d0b36359315b1bad1856d8d2f664d6d3443443dd8d2de29c1ca2d50d1de3141a23950f1fe39cb30879665386296f3759316515f2cec6861ade758618b5615950739ee3bc3957d18157c9f34c56932c48c99ce54c764c3634b297d3ac132878d78e51a629ceb19339cb317d17d64cc11a701d65e8e5624991a21de67cc32a6c696556c31ac78728df9c3634d9b3e3866cd7b18d68c31abdb263261ee42da31a30c564dbf58d855e53b)))
(br 176
(br 91
(k 9 16 0x1730d93dc6e859869a1618e304ca8d310d17a688c9a9e73839d4f3757505e90d060b1e69439d9d5e4294a75d459473b2a7581933451d11d34c6746997a5f4e70e737418a2f4e729e3446c8dd3dc53c3645e91d5e4eb60419a6e8c69a61823646bcbd0c15945e46e93e35e6886e9a67b8ad8ce9822cc182374bb21e2cd890d10c130ab29f621e594d30b79f630a57a160991727d98672868c68d633743057b0bb0b5364b185c9a62c657cc316b1f66e8b18dd3058506e8b33445a8558b33642d4c516d2fa608bf9a66959339c63457da310d372b797b0c796f30cd18c52be19a6994e17b39c34c78cc363461461499624605655e459cc6862afe356af862b2616569461ade7d9d69d87b8ff07f9761a23fcb30b315f3fccf0b342ce51af14f2d6b28d91ee698b184ec4f9ee5182f4f72cc3dccf0b593b3dcd337417b0ab6bdbf2be5982cdbf58c31a57c7b9a23941f4c7694b319324cb1ad60fa1bf6bcd1172698d78bb0bf9a269b462c65b458d9d21a5a8c98d790d34d4f39c38657c68cd329ceb4fc3946c8b3059aca15e6186086098628c638224c32ecdd1630674892bd8d2ca6681ba619775d437457b1a594d13ec5dcb28bb0af30c608c69b214e2d4cf1651b2689fe2fa614c0860aea3865cd65018ee1986df8df9b30d969d630d924d8d060b262cc24d632e6d584e8ba97a30a6e8bab2618e64c6eafa0c31666c830cd93743646295e14a374c763583044b0a15f15e6196b374374c104998a9f976738b28b3b1a5bc2f4498c30cd594a706c98631a31c6185e9b23047308eb4eba9655e457cc09993262fe57dab2ea5bc6cd653ec64c346499ce57d4f3ad37)
(k 9 16 0x695893321a95bccc99317b326d2ada0d11ba1de7d8629d6b7b3a0c31ceb1afa2fe63c6746eb7e2f6694c9ad61f6264bd8c368d850d30e70c9966b69a31771ce31eb6b3a1ceba9a25dca533456b0a27d851852acd29ba33a1ce63cdd5d45bd932f61a6c7b4a356afada2f65fcc29990e764c1a6bbb3ab29f62da3646e834c8fada73830aadb4a5bc73b3a05e9ce59873b261ce69acab5a7e54c326bb97f346a383945e81d6bdb0a66866aca9d9750688d358c738ba8ba9d639d47675790e70e704c9f61ce264f71893a2724b561407db3a73a3ada89d8c31ce2d4392728e75e57d58c6956506186bcbb9865acfb67431eb5b4ab7861839c8f16ace8738e5073b0630cdd2ca7d831e39cdd3ecd119d1ca33a73af2baa6e23e2e61cac7afa19a695650e51d663c395936742ca5e85c8bf9932cd7d39c3261ce62ada3325b59d2f2688614c997d2fe5a8c32f21ca2f20b523c739a7674c33fc674bc9d62da1ce30d9d3bda30c49b247c47cbe98530c27c2fa2fad59791995948f17261b1e33e6accc86383659f0cd1cad5872b4e2cacc91e1b25c986c1857cb997b306b68b6b0a166c986886398a2ca5aa3a3262cc4797a16a64c5eafa13e30c599ba738b68d299a31ece8594eb47417639cc36141cec2afa1d636473b267f9f6a585d4739f62961babd8a596f59439c6eaeae680c53262754b6146bcc2aea73a3a0b8b0634ac29936acc78614ba9a539cc79653141f6a59a51ce34d1f5b54f))
(k 9 17 0x57d6d08f869b1eb6839cb9615a511f3366e4c7aea1c15b4c2aca1ce614b199f2eace8364678b29a62da23ece8af3bcab19b2da34a5948e972674bf89d39c23e7385fce76745b5651de18539cba843aca7698ecc83dd9d0dd5d4b2ade1b239cdc8ceaca2ca0c539d831cc1ee2ecc19ce1a530a73b3a598594ef1b2519fe9f867c5f9ee34c5b42f2bab1e738ff54c0e76943dc73af6b68c1985574394395991a71835fc6651f39c11e739ee072b0acc96d2ba779561662f632eae99d39cc482ac12a628ab1cc599ce624728cd61469460d6919d664684b49995cc2e655b261ee518314e733259aca7f8aeade9d80de4d8ff16e30c638538b79f66e8df98f27e6942fee1ac673b3a17e0b32fce731e3bc64c60c3759339d3f0d39b939c6e4d92761b21fe998e7675991bd1660ed07f9cee6b7ace873b720dd6f4728de9ce9d808d7344eb3ade9b207393ace96a19e13a33a8e9b21f66e9eeb1b0a0bd3fc7d82f4fb05e9867f9ca18e2dc579ba17a374f70cc99e2bcef0ab3b430cbd0a1274684bf674674fb16613a2f5791bd734274274ed614124664ed3143ec6289d183284674b319d68463d97374e75d433a728bb9ce382674ed0735a5063b4aceb069f80cd6e53f2eece9e530acc830cc18bbb32ce9975bc1bf19a3e5b7342bc86691d1da6858534e0cf1de39c5fce57b4bab3a32e386394668615b918e5dced6759958d6505dcd930a5fcfb18506859d6256f32e2fe0b3624af3dcdd19e2e62f428c30a619f65dcd93fc185284c315e4ecb99de33a30acd9771c1312b2873c63b0a5dc3ecceb462beb9b4233abf83bcc519e0cf284c30af0c53fcb30d48a158cfb65ce757537)))))))
(br 176
(br 161
(br 163
(br 119
(k 7 13 0x3a21796b575062ad22f2ceb2a4e829e5caea568b48cc85a9f2ce99a15615657866b3a30e758ba8ceb0e5acd3193044b3ac399615e34c6486599a14e758cf6551d169326bc8a32ea346b48b495632cb50648ab0af34c354e70b11ce6596ac38c39a55ac5e4ba85c8759923e5870a5172609323261e647d772ea2f2ab8ba86695eb494ebe8316b8865afa60cb90beb528a8669921752e4be9832f2678c88675951cec397d0e760d691873ad5d)
(k 9 14 0x2de2f22f232a475735bca70b706598323a5badec383b861ccd17332c654529b21b26994e052aea5e85c99a1965f4c11b2bc93e2f22f26599e2ea0c11a64fb160c162ccf0cf60cc3aba18727c3264f98732c5d4ca8cb33c61c528cb2dc61cae9b2a782658705984c9362dc75b0e6c8b9834d9561d1d061c7c9a6304346c39964c834c3e5af196c396abe830e3c4b55f56908e9322e4b484cb260d33e4b4b0e1d664d7902fa5cb0ed48f911d5e42244cb2a5a8c986599e17a7c8628cb3ac474c11baa7aea0688bd17d0af60cb3196d798234c2fa65587306b48678d7b0e75aba7385886a9322d66e85a99a30e30e5accd3a22ae19ac38c386695eb485e932cab3a2d668cc186998f04b9aa8f86984cb1e7382d4d56bcb4b7e16abb8479ce57b0e3725e473aaebe83ac374d31a22d5950cb08f34c32ace8d4afa6a82e4d3196738d10c91f26eb0e1a63445a4cb5e5750cd1b22bc1baca9913521d1644d945439ceb16f0af23ec39835a4304ce8cab5615e1823757d2e223c2fa698b89916accf62c6ac644af306b7864aea17a32ace8cb0689aa2bd1f1911961825a9cec3b5eae9e61221a2d485e86785bc993ac264b98eb5dd0d0d10cb0af3550d5a4364b48af196146a78ce8589965cd15375950af06a8e76bd8719e1960cf3c56967c61d935f42d2ca97906ab2a6881a2d48b91af654bd6ac15ec38cf0dd35aa78c9ade6585a97916f3457318719e32643432c62cd32f46ea9e73aea32a33a8a84ec8c8e76546c8588d51b2d4b5e19d61cc1ad233e1ced78c897d33c5f5151835a4b9574f7))
(br 142
(k 9 17 0x3262e263cb58c79765dcc508f13e3047cafa2947cb0e102bc93e2765dcb733416eae84f8cb30cc9023cc563ce73ac60cbb9a21765dcd506a8c339c659e2189304312538e73ac192759966e87383acbcb1e4f860a9e2bcd3179052b060b93058f2ee5f4e70b93546e8658eb3c41ce24d8f34ccf18d1f22bc5acab8cf8bc98363cab8be8669121a234c992bd151d6618344b98d32ad770ad1762ee6883e59d2f2668759a63553b0be8a363ccf0679a62d413a2d45c9f25d9ce1d633c39c5e4cf5f49d96b32cef0b7a762de27cc902bcb99565d84f832261d6b2fa4484f9925798615e5ac61cb597a18215e29cc94ecb7374698b58bb0f92765acd31921927584793b334ef0d79761772647598a30613e5c98211e689ce7d832a2d6ce99a19660832d990b10739820ab3056b624af374182c49a20d1664cf2245bc2fa30eb58d33551506aa2a6bcc1868ade608659d6186304454d5177345992642ee608608d12ee2d4be85baba67867866b065dc2bd7d0af5ad152e43bc14eab97530e5acd31ba1821572e4b533cf917522a19a7587cafa33c5f5770bd22a33434cf90d15dd875e4f3)
(br 157
(k 9 14 0x2ee60c32c7d84c8e519a31e6c9d60f73246c9bab78d89692f60bb99f5a4d316916967ccd1d6bc83bcf7069af28fb260af1a63cc5ece730c312c79f660b5e1f6c98eb6ac2d235e75af664c6bcb4b3ec1afa1ee196778fb06ccd1294e702c4d13dc6bc6242c4d367cb784f96f354f30d30dfad66683dd6b354be852b127787d8d139d6918f16b0738d3255690ab3642bdb30a74659510f334dd67cc99b318f59cc18cc9935bc2dd692fa16e6ccc797d5e4334628d31af0cd5bcb73ec1895bcbd852b06e28b99cb1a932ad7b1e17660cd5afa619d6c685ada5189183324eb8ccb2a1d63ec77b1e37e1ceca8ccb5ad297d64c64c798618579e6b78c98d33bc6ace70728c15bc19563d6f5cceb72c39cc18644cc98f3ec38a64b62322caade5ccbeaee2ee6fcc186e8eb5bc5bcc183dd6f324d11930c160cfb077b06d1ad2b68878c4ade07bb2a364122c49825b83746a56f6241f63dcaf65415e6eb06648374778e76acc1afad78182b784f8c160cc90c4b5e43cb71835f4eb18b16f064b5eb987b8e762c0f362cc96fd951956cc1aa16e738629de3ad9560c0dd634bdad65bcc1867d8d306d986ccca96f6bcb76b467c62cb3b1a19a655835f437432412e6896e32c6bcd53dc5b4c118d34d895a55d)
(br 181
(k 9 17 0x2f4669831b96a40cb63d871b7674774e6b32196cfada17a0bd5a43e583335c50cd03cd3f6a5891a96e43ec7796d63da54540dfb0e8a969674b98e75741870af5a59d6fc73afa1b279ada0d95b4f716d6946245b5a53bc5b4cd1a56b42c6bb96930ebe836460ada73835479b0e39cd3aba0cb61c122d4b7221e352559876245a4335875f461c77877ad233e678f757434ebe9913322fa5a5ad187674d29ce1f2187364f31ca3dc186668e1855946679de0f9182bd8bdb4a332c39ceb6b7e0b315e335872da2f6be95d19f5a473b068f8b19691a70cead2bb869b3ebeaf233a1de5cd690f31873bc6796960c61ce7077b063e6664bc9e62f273a3eca82acef066a2a15e0a730cd93ec30ed49ee10f1cad48cd33c5a4bb8354911ca558cb19e77b3a0b371c61dc30c315e19d374b73ec4550f0ce95d30cef0ef33d9501666ab5233419a608c39ee5e8cb67430e668c39eeca8674b714e574d9022a6a8d96a466b3a30e1aae1b2a579e6b78798df865b1e5790f1ce0e70cfb5a624d147c1ee6559f352b9834589675690b48cd1b2798e72cc3643c4ce8d31eeb48e733c2f4364568bd1a563cb90691e62c46c99a0dd30c3dd5311919f5a4d50f31f66cb2a1aabe86e8c38cfb1e0f7694d9b8e1de19e7bb3af286fd8733eb68688448799b25e85e962355a96251505b9a636eb98fb0cf0d12bcef0cf1893641eeb98d934c6686e8669aa31e33cd31bf1326c95e7986c8264b30993642cce52dc3124c82e54f2dcd305c9a63146cb520c4ada654992ece74fd8d)
(k 9 14 0x654c69b209710ec397ac785d832ac398d264d915d15a2646494f2f42f4648d30ceb0e6cb1e4f831aec92e5cc4386ad8717d19f294a70e98f2264a761c18729dd35d42ea53b56c793e13e5d9960c12ea378c99962fa698a78c314e0b9634bc996c78ae9b26782d45f4c32bad78182be8b514ad797733c24c52852b062eac9a9e32a32a1af6ad875f4232664be85e97d1ba7cb561993045db065e5751af2fa2ea5f5936358f39c2ae7c88a8c931e27cd905e5752ae728ab9e21826c99e14e324132618a515d324d93ac2e45d45b58f3043745d45a982be85f45f5951935b5ab1955e45b4ae97d1752ed83075b1e5f58d264e743c29e5e8931933645f4b996914f64c61c698d5a9e4399616932630ec69967382ecd50e50be9aa5d8cb1152d25ccd324c64ce70e75dd1f15d0bd3746a8759b205eaeebe8c934c7393e19633a4b85a9a636453ce733cf718d32a32acc8688b50e768cbcaea13ec38b39771752ae8f8d593e34c2ccf72f434c61a3e2ba70ccf196cf834ce70c32ea172ae8cb33daf1ab0bd27d875f4574d7983067aba8f8b68cf060a3eaead20458d333dab5d42f46cb0e648be8d5b2a05e94e39d7d11537eceb0e5b4195455730a70d31d613e6cbb2c386c9ba1ced78655af33d8d06ad951953acc316a34432c698648f118234c6acb533da30eb13e39a73b0e5e57563cf3)))))
(br 157
(br 121
(k 9 14 0xc90ca9a6be8be86eb2ac78ff0f71ab5e42ccd11860b92da6c8cd6645f4618be94e69b1a19231a61834d8d3442f4668d15e45a82d464b2a33a654d105e8b534d793dd690a51ba19a5943ed6d0cd675990d10ef3e46c8688e715e30a654d9294654668b7375ab0c594e2fad59790972f2c284743357d5e4dfad20a70ef24d650a70cd24dab3e41f6d58d1374d355c334d19bf2da33a2f22da688d62f2c58bc8d159c2dc8e99d0a71ab3bd6d2ca5f45f4e70dd17239caf3ed5730432a15e3dd812f4344cd16f6741ee6a8ca8bc92e698eb0cead2668dd17916660afa13a32a6a8b90bc9a6608ce97932c5e4d91690c595f22c69af211634d6b3342ccdd615470b48b49723486e9922de57aeea3aeed2ad6b7b162debd8b5b0a316be8c58995e46a46491f23a2deb6979624c10beaee13e7588f862c9767d690af37451c54cbb97347c2ee8f93e609a61ce32c62cd11a66b5913165f45f5af16d624c105e996364649d61893642e4d561412ad78c904b94e6a8cf85c92a324d31af3443446a49511f26c5c982bb85781f5af316b79ba7b8bb8c48d2aee6c86958b1775f4c8812a648ff6bc8e96d62436439d89614c10c104f9b25986c97234c2ccc93ac1af324af0c90af6256f375ab5746742e6778479a633a4a8648d519a59b2a18d59c4d8ef2d45e8b71ba16e66b3a23e518699ce0d947c1a6b28fa33a635672bc2f4648c11aa33439d6531a59ad60529ce598dd19a16631a5c8c11952e65acbb8cc9b233a6cd8d3346acdd2bc5cc5b57731e15e5fcc7a1663463c9f19d1655cc2e5b30b133ac68c124cd33ec3020d33246cb2a5e85b99a1321322ce5b8b134c24c5b97216e6c88f8d328c34ccd63434c5ccb72d23ed6d19517a2d65fcb997b0c164cd5ada19a5945ab3a19a1fe3f8a3634b33453f)
(br 106
(k 9 16 0xe51b30d363cbe84e99218a5b9ee1f28787b99613f3dcff04ea7e334ab9de04d8b92fc654488499362e4bb0b4b2a659ee1f22ccd30c297613f2ed9515b32c132729667f82fa3c8990ab365951727385589f9a67796a1ca32c1262bd5719285856cc931e2b6be9de2b65b9861e23bc609650e71663323253f1baca81fe9f932c684fd8d2e46256934418d58c0c52dd955cc634b28f913229d8d28eca9a69f8122b298d1729f97e31a1729f96f0ab1768f88e8b91a65fab623e23eb198b13f16523cad9a61a6618438c315e2acc53bc2be34c5fab665831a499de34d0f01ee9fb1a64cb4ae658c3dca305c9ca2fcb33fc674c28ceafa0664992cc3148fb1a0d2264bb099595951729f9ceb584b847c6299d56cd30d361460c674cd15b34d690b9a3e674c5851c8f34c6298231230a5c83065d95e16b51cd35a4624b498273851cc283ead6598c13642ac518932a61c95f4d79851772e460c5c8a32de2ce5bd8d5a4971732d65dcce85b8b4976c18644c92d2be85cb0a11d6bc192d799d6a58956c32461434daf624315690992e4c13dc182b4815e34ad217e27c2ecaf0af32c314a3324f73755d)
(br 96
(k 9 15 0xd306e5793ac34c34ca70e694a619de0c33bc759f66682649d1222756b16a1a67d8e52e45ac7d99a19a1ceb4af2d6830ce519a868669ba066aae56cc30b90a7186668528b939c294d48cd39457ceb5e419d51cef0b539d6b06199a3946e8d33ed7d0cb0eb15b3bcc31a91b23262cd891ad5a45797f0dfb12cc9a21a30c964d771ab38ac483bd6f3fcc78648bbb8a186191745ab63c26464afa3563943566c8e72d58955cc19f60f71ca37469834d5b3bc73a7e1debd9835ad6d18516e5f428e186c297d55ce705ac8f39cd31ee3ad1d0ce9a619a7282e67b9a55b4d903156d4fc8e9ce0ef55c55d7d2d66182d6b691d39c5b4ef11d172dc8d90b5adac49a21890c92faab9a50b5ae6324abb32b6861a3a0ff3ac2dd57334fb07c8b955d795941926143257706493e5ac3065789f2dcdd0c316e688649a67d84d8518b5ada57826c57ada2e4d91892ec6883658932c13e4d8b934cf707b1960632dc5e57d19f51cbf1ad0992f2b9853b067f8b986498370d6f0628cb3fc29c6296e0992ccc92ec60cbb8ad9832eecf8619835bc8f3ac3d235e614be96d18a694992e415ebe9831fe3564c8d7a3ec4860d6d16b28ed49b233a2c4c4ad213262c5f5850d7b12d4af27385e434d7d6a41a4699720cb18605d9ce5dd7d34c6297218ab69321a60d31a5a90ff5b5890be9892da699921ad162b48224b4b3a6443ed7d324cd3bd5d)
(br 101
(k 9 14 0xb49fe2fa2941a35e4bb5a4e70bc9ce7283957d0d118d39d693dc19d5a4be8b4b3264d790cf94e16733e53b2a34653b9eb9b1e69c3fdaf326bcb1a75834432a5f51d2de77ad23942f2b49ceab8bc8e70a533a72b0a0eb1ce3dd5337432ab98f71ce1cac28d317d0d3614b30f737434cbf96f0d7b0231eb48ce94eb99d62fa173394698b99ce14a4cb2a10d6543bc75a3a32ace9652fabc85bcb4b2a594d10529de39c39cf71b2166728d30f73756b64d4701a6b5862ae6b489739c19a618d312e77851caf1735bcdd1731a618934d672de75aba2ca15f68d6d08f0e557d8d0e50bf3dc5947b9a23bcb505f9d63bcc304b8f713e698ff1b221e312c6887b0a2ca7b8c2afa099312c697d294e5066afa0cd5f4ad17d67419abea3a366605650b923a265850cd14a30cc53bc2be69cc4b0a0bf35eafb5e68ca9834d5f474990996258d0afb8a6196506a58d6bcbfafa75af20bb0ccae66685584398a674d33bc6e85cca50bf96e2950f1861723bcbf3943c4ff0d30d367c5196f3dd6b05a8c917227c588c534c2c42c57d33454c604b99a6192c48d7afa7587b8b1b126c8dd5755b)
(k 9 17 0x24c58c3343465e4cd23c729861a26284744baf2699de1a21cabca160931ca778675850af1ca1deb199a344c302eeb2912779a61a66e9f60cd1926e8b784d96a8689d0a72f45286c835ec4aba579ba23a07b204d9314ab0b48c4b5eae89f94e5d81f4bb34415b27cd934cf704c8a7654bc82655b1a60c4a7e7f9a2374bb17e17f1324fcd32cc09934c6896b56d0f0a713f3446e9ee30c61430c8c94a374fb39427e498668d92cc3346754734c132568bd18d2e421a4c98d364264c50b297229ccd5e408f09f5ccd91927b89316635e59cd35742cc699f62f25745756f09357cc33ac3ac728b51b2344344599a62f658c598688c55a40ab26cd9172172598c316315e3dc699a205db5e4b96316662aee3065cc699d61896bc3c8559b26eaba1472ca6346ead61b22e6594bb1632d45998a34c31a5585fc7b8be1328f9a612e12225ce516531a6996668a7e0528e56acc31b242c224d328e1ba5daae7396e0bb92e13e9f87b09b172ad84f94a2b63dc4e8c90c55749f84e93f33429cae866a7e15d2cd5b34ceb2dc18a05f5ac539ee1af2bc5f8b113e3ad5d21e42c6187b9a615e1e43dcc93ecb7374a3)))))
(br 155
(k 9 20 0x165068d5f374594e53ecc32a61de6786185e9ca306b289301766e986afaae1165dc57c58dbf2ca3f9ab0c32d618a31cfb5ad8d0bd5943157160c60cab8574c51125a88a9b231c930b5b7e9f8689661362d69f85cd6b2c62945ad152ee62857d57374bb39c6790f0991ca3342ca5d9b27f8b2849b0e53ceb2dc33c7f8fb0679deab8d928c55c6e8eb0dd5d47396b073aaebe87b8ff1de12273b3a2f21d639c6eafa0e70dd5f5a90eb334bab3aa98738b91876745e45c85b96b3e4186759921f27299ab285cc6c8dd54c3fd770c89791af5f55339d5d16b0beaae7d8664c284cb3a574e731455cc919a1833ecc48c92d66385944998339cba9a2186678c99fe066aca61861d6554c5cd5d1ce758ae8e71ba7ba3a608678c1861b3a315652ee2e65956b16b05759d2ec6305c99e2fa5acbb54c136315150c54fc609262a6172ae89fad6599ce18a5dc364b28b933c33d6b43c32472859cb92ec324264e52cc31a394c336430cef16b16a2a65d95d0b3304e73fc674675632e660c594c798319e5185f8488b928c18a5199ea985c865553624649767b9aa33a6ac608afb0a1af2f2afaea19a19abcafa1a21825a85e4c16cc6c8d599ab28d587b9ab6042f223c674be9fe27cbd61c1951ab2e5b90c96a4bd0678dd182c18be9667385e8d15e57518f0c92f2ba9990d960463c3446cb5ec3aca0d91665e861cd91e2618d51933442cc4f8d13346387b9ab0f70f75e4ba97a678d585987b9165d4bd0b32f231ca50d5274674dd39d8d54c6141fe33cd78be8599febbb560d92fabbaf2a996b57431acc831d7d6ac2f58706c8c31993458d1876acbe8c3aba2ba5f57954c61c29c29d8f3ac63ccf06699ed58368b534a1a266982b2a9616b16a6ad850b31f61a26382ccf716e1b26785e8d93342e4c498eb587dae2c6833c688c763418eca86cb0e1b259d6b0c13ecbd05ab2ace8664b30f91b25a8fb1991b9364d1335654fcf3)
(br 159
(br 121
(br 181
(k 9 14 0xb3177334195354c126cbd19a6985699e7c8b7b120c49a6c09321360578fac39671bf604bd3659d19d1b26e8738d514a2d21b24eb2a2e46745a51f0fb1666c99a1b2c08b38fb375850e71f619a1ce3be5ccb71bf0d8b7ec395e6c839dc938667a3e3121923351f0c3b7e57b3a0b9857b0e8f9b23e467423edf9b2ccba6b68739671cd6748f8b88364af2f46386fc8d17215e7c8638f9364cd0668b92162c4c79812bc2f4c734cfb0b13121ce2c4f719a2e457cd93446242da5e85eb02698b90b931c47cd504696e2da578b3364996346c45b46dcb699acc872ce18dbadaccb3a1a23646b4b919ac68ce98d034cf964c6c8648d1182cc8d3b1ab68e687c8c90af5b5991c3332b787cb1a66b221aa32a605cd195064b2a6243e5b10b3604bd2d437e674d31993656d0b116e0f92f4af16d3642ce69972c681a2db96e1996443e4225991b2ce8db9b3332ca8d98f9634af335870cd16d33acc8e683e99a12aca866ada6485b4ce9a63042e4d50578fa1f659cb90af2b4cd3e41f6e683ecbd6058969565)
(k 9 14 0x30a5cccd3025a59d05985ccc7b5e19259aca5e85a4d50f9192625651b92d2bbb3a1f23656d064aca2ca6c99a17a192364624d4866b5ed596659d5f65433a5e85eb2a57cb686cb1a16628ece8cab1a1825b4c918d1665b4d911f33a63447d6d34d650e69661aa324674cd03e9a6738355752f4334ce9b2a380a3936ce9b25e85e9a633a64844824cf92e46943bd9d1662b4c90af364cd59433a698d95b4b561c2d26a4bd0bd3746247b8c1264674ce8fa699921a65c97a302568c48c78b734c5c8c76343246259d5b431a5e8c4b3a1feb69b2172364cd594364738c7066aca17a5946c8d598ec687386497a364b29735b4b30c697a12a61cd92cab3abe68816d5ecaf18d6ccd90c79726986c99208f34c578688c394b09f64cb99a60635b35c4b93649306fcbb99a7785dc5e85e8e65788f34c5b46698e6482bc44823caf324cd0bd0b931cd93fd650b39b23246e8cd0408ff5945c58d2ce5e8d9847b1e3fc5299a6c8c1165324af18f17a344609ce14a39c648cd0cd344c70b39263664f85791e31cd357cfb))
(br 106
(k 8 13 0x788e70655890992cd953642f4599727385cd9509961d770698a79722cce50b309964ce742c39cef19519528c599feb28b98b30d39265cc5b9ce42c69abe1720d319d0d3594ef61ccd1ad0a7464264d90a71ba64877ad20f27a43bcc90ef464b5654162b48c917268a8e0f218b17347cef3342f43bccd2e41de3fccd0ef0f934c47c29cbd3dc166b99fe16e73972c6817e7b9463bc858779562165987f91f1693dc47c1a68cb26738434b70b72ce314f71de1ee7fae6c686c871d9339c193332599ce8f8d89695cd470b395e33a635893320bf1661ca85b263bc991923341ee5e9f2315656556b)
(k 9 17 0x53d6d18f39c05fb467d8d183dada738c39d649839cfb1d6b98d357c2e6afaee0bd1bad48cd0e50e547c6e8d961409513ad4b3a374e70859b22f41feadb3a0e542c67a3e35a6257318917347c6fc47cab1fe2e447c992cce75b56b0b590d1ba335851693d27444c8b58a71a2d48cd675470dfb3a664394b905387f9f6758c39a619e3fcef3343d22d65886fcb98739a63656b05998f39d9326599073b261a6d28f4b2263c335993e41cec98d93fc1f6758699de648c78c7b263fc6756b6256d5940d11730caae651aca0cea8e624d12ccd92946e8b91661b22da635736dc1f4136b2ae64c86c992059ae66c98a1262cccf0a3173364d15acf70990b9ad61b2b29762ca2ec17a364ab126b59ee04c9562fd6b165132624ff2cc16b2be6c9fe2cccf3945ac2d56534c2d6049b3a2f457ad62d6bb8c383e9b2264264c396b6242e4f9594d30418d35accf3950b04c8d926c6281f4b30b52be5c4b298a2da674869a6c3864cccae663cb497532661cbfb2a868bb9810d30fa132c09b21a6166bdb122e417ecc9895b43323e8cab122e4b6ae6b2817ed996624d5f3442e41af2e4d318ab2a9e11f17ec98c6ac62ca63445845a3e29e2fc434cea8ec98df98d169315632ac1b2b996302658d5cc6dd6510658cc518d374bb05c84c885294d904c8b92fe729a20fa12262833a488e6689ee22c0bd344911726089d09d0fa13a6c85b47d2e4378c688fada1824e932639661064340fa4c89113a599a6b59ce0a372c1b2a3b660bd51cd316533a49851d9d5dc4355f1652be1732bed99661b26981a6d9a8e0d934c18a868bd31a598a359587187062ae668d5f0d330ea39265394f3acb7)))
(br 163
(br 121
(br 174
(k 8 15 0x1952cc0b3654c597a30519195364365a91872de5fc17ac3aee1b2c28be8e72fa5c464b522fad297a32215ec39853066c85eb2ad785c9a9067966166478378d391e5c83790b2bc539b215e1ce23cb318e11e09511e7bb5e678579ba29cbd62dab0af073a3236430a739723358b32aab867d571b23357918b1a217a0992f42f58b0fad797208f264d91773163acc90d117f364648324bd3fc31c6c8739ee6786c8c92bcb30d91af324559ba1cd6bcc39855e58105f45a9726a832c14ec3b568a8cf17711561caf187614d91770c897216e6ca2a5a42d45c84d8be972c599e698c28579665a46799a17212208d5c4b97942e25c92a116669853051f1811a53644545bcc0b5e19238a74462cc961d776a4302e49321b21ce608c097a3026e862cbd65519177185335790d4b0e15e2d63ddb71b761d955a59d)
(k 9 15 0x1b25a84c8698af16ec39360fa598a746466b9a15e2be62d6b3741b23c86a8d923cc08c0830e8c97aca9321b22443e8364d49692f5950af0d91873e48f334b50658cf2f4ca93a2444c9aa13a608c3981364568c096f3745bc2bc77b0e66ad6ce86a85a8b33041a4d918135ab49991ad6056b0d961c5a4ceb2a0d36043659d5e49d0a71961726985c9aa56869d790b91ad0d2bc88932c3561f2b495e2d25e45dc2bc81364162578891b27cb0e0cb5acd32d4cd0af0cb15e62ca7375850ca96a2f25bc34434579604ce95a34a5e43267b9ab0b334a3728a88f136698e70dc91e6c9f2c38698c99af3ddad6042d4d51a6364dca2a3025bccf1873acd6b2a06bd6f2d4c386ca2aca9a5674bd034ac59995e4ca9163b21160cc99d5dc7d2bd6b61c1dd2242ccc901d4af3e44b8b32e41f2479b2c385caf25a86c9790b16641a4c1344cd594352c39ad17933aca8ce869867b0232668af261cad0d887caf2d28598348cab2633d790a508ab0e5c864d8732a64b721a25e5a918717934cf97343525a5952f26059d2f432a598cab161a6689baba85e834c7b965694b918230e668294b9182334cb05c8c134c594744ca875b02658bb8c91150af302bb97a13a3025e9f2172609a61ce4647c995355872641653546048f8e187cb02b29a6375871870dd604529961693246a87597a15e6eb2a538ca82f42ccc9654669815a45c82d264b2ad48c59690cd674f90d319e1726083e4d33357908f2ee29408f3e5810c58e1b5e7c8bbb025785797a2ee2c51f34c2f2589963920b35dcc908f0bd6a46a51f3e415ecead26a823cf91961f46a87c97a73b0e5a83168a9a63e43dcdd17732633acf88cb2a15f34c6e83759d2ca66b161b75dda961c34c34cf908faeec398519d64da50578db996ce834ccb1cebc8db8ce966c083358747d695ad7d))
(br 101
(br 117
(k 8 15 0x5d4315650ccb02ce832acc985181674c54746bca9afa3b239c52a1a1a633a1621fe33cc5654790c521a654a51d307f98a5f5871956758129c52cb79730691b2528589952a6c98be8a5173654790d93262f42f4b116ec085a58f2b62b630263ccc8caad2b9831b0ed98655bf2ca60463d1d1cec986685d5736b4be9720434ceb26bab5e2d264c67b1e1656046bdb361d5322c3265e9952b6dcb26c08c39ce294366cf9956b5751b36141d96cd954343059d1950ad5d45d419d6bd7564c675872f4654c5474be932bc873854c69db361d8117918a0a709f265b32cd7f2deae839d5316e07b2a6d7849b0e1ce6998a05eaca655935e54f)
(br 123
(k 8 15 0x5596f1fe2bc1fe1ce3fb260fe6b41fd652fa0feca8b48a53fc2acaf5cc69b5e15b11d68cd308e8c0afaf188e956c98224b4b2a6043251d0b5b2654c8b1a2302474990890c95a47d6748f0c09a256c1a6ae8d9b2abf96f0e799f0cf71d931a6b58d797f2deb9864c6755323c57473afe08b39cbe9fe2bd872cc6542ba6e9931aa6485a8990fa6c8788459ba15a2e6649aa1951f4d10e71a252ad28683645c8812d439cc395d2d6654c7858946b4839c971ba2cd876a47d07f2641b21327396a16a7782d48f08f2645fc7f19d3bd870831020e65ea9ec985996e16b33c3d8c38cf54c54cd307914a17a4c9ce45821c458b116e39cb507f1de4cae662861daf18568c304599a654cb98ce9730d6b5e5cd811732dcc3ab60ad19e788d117f2d617ad1860ae673ad223a10d23adc9955d42c4474e76142f56511d1dece8c164c64c0fa738589e2b495d5f579)
(k 9 17 0x1a63459511d64c1a2b48dc95b17329da906884c966ca868b0ec9aea04499a5385c8d52658503265acd19a6b497929d7d029db92941f4c2859b2a35a434a526444861d5b1935d4599852fa5c9ca2ca57413a434992bac29b217930e654b319e6142cc166ca9875d433d794746a4679792d2be9fe1bf17516ad48992fa17a4598214a332448294cc91d61cba8ceb1e5fc2957d2651516b0c38c391659b6618a2fa5c8c114ad185c96ac285e4c3b5eb986285acc396611661da32fa78822da32a6638628b1172d485e96e172be8fa17a2fa5888908f2cc8b0ce97a6884796a69832aba96a17e458ba98e34d730b908b47447573305690ba8b12f43145e9e23041724e82cc9d07d2c45c9e20b91f4e51a63056b0bd11d25cba88e8b48b92f4d30a531c7288e9826885a4c38c12f41a6305af4742f57953c39462817a479a62f230a5c9e22741f4e52cc3144747d11d2745e97d4545d46651d2fa608d691d21a2d661d7d294990dc82a8c39751f5953022fa52844a3ab484088f8b59665e57d13a5c82f4b9af24c96ac99ce1ca3345f4a519e3526085f59333a2ba674c1164344518519952fad187285299a30460466b0abc8106335932d4304a367468c39c6311d2ac2d4558d4982ce8b4ad6182bc9a64785fdb30cd61cb58668ca89330e1267396a19d61c990ad19a688614cd2fa2fa73ad6c9a3e185274ce8274c393217233cb54746ccd1aba0f633c6088e94a4582c5691266698a77818e738fa314dd)))
(br 106
(k 9 15 0xaf1f43585e89115e364cf1732ac2dc559261162e44c88e8911725197e16918363c5f863d832bcb28c39b2518c99262fe2fd7326c16b5a47c8b49872d619eae9725e8478b588a91e11ec9b16498ae81f55d2e4d934c5cc4588a9691155cc344628b93047314f2e62fc3c49364c2e453cb5ad223c0f15a46cb2a2e593132a984c85f5190f15a46cb2a07d6a4205691725a8b4a325a4728b987d6645fcaf6541f45a8c14745cad61c30f25791d1b22640fa6c8bd6a418a614c11856445a8bd15e5caba5983268cb2a32a5ad9d23a2e416a5c9a95f40fad486797730a5caba2ea04e9663159516a8e97d0be9876bd5d0b51955759d5a4d339c0bd25d751661a63358516b2d2be86c9692fc3642ccb93946e81668e9850c12e4cab322fad484b8b3177574d90cead6574788349822ba588654b334c5cad2738c396b2fa7ca1617a1752fa59ae63642bc33cd92ca2d6b99ee3942cc8b07bb0a1e25987bad24984c8b916b0812d569169574e70b28d92e67b8b49ce4d9fe09323ec188f85c98ab985d59d31603db463e59d2bc3e45c98a34660c498ab63c5ac8e8b599562d730f90cd2e56517507c99ac395d3268f94616a5f4b29190cca3a4c99d61d1515b53cae85c84f99a60857460b166756b055d5d29e5c96b33c674574d799d39cb9ad20b5b1630e2d59d334f934cef)
(br 96
(k 8 14 0x1562fa2f4c719e728d30ae9722947286c99e2ba698990d3344f715d1a22cc698c73742742e4a9aba1732651d1ba0ae8d26891d11e5e8bc99d05c8de1b244aba2babe822c913745fc478ff1225e8ba95d0d12642656b474b317509167431631573116132c98b3474be8bc858ad2aea162ea30ece84cafa2fa5a55d0b32ea61c489325ad990b33e51d0f9122d485985acb3474690b50bcb0a4e82fe4c93a5e57d0bbae21a447c23c892645baba5c9a67385289f05e4cd2ba8f99e2646384686909f594d10832e60d2ce95d15d19e5195609d13273869073afa5c823cb49ce6a417d1565acc591e73972ae83b99a0ab132488ae9721a266a3e699de1651e46c8d6853afa14e5282b4a72e429cb9965335790c79722ea21ab2b0e0c94759d1875f4990629692f2738c90e726439d9d0b317239c4c8b73655d0738dd21aba8c18bd5744356553ceb)
(k 9 16 0x344344ef19e0b925c24cef1122f2678859ca374d30d10868d11565782ccab2f4dd05dd8730a868c39856740fa598a35741f43444c966b29b207d364d315d1ba1ba728792e61bcc730e688ba8e525c132688b986f31c8b13a15d5fc6e86897e0bd2444e98a7b821a594d161c4e84087d13a306b8aba14a14c13686b0e4c9b20d922432661c732f447c5f9661162942cd7f17d30ebb863ad2375732ac112264bd09d3642f45e42f54f13a7c8a79122cc5f4c28f95ac2255d2e42f41125e84ca3a33a61d5d5dc5751515d5a4d134ce70dd2ccb48d914a2c45c82ccd32d25e84b95d31434c5993a1666e825cd32d2578ba8931ab2ee03c9a2bfb265acb30b334cc739c1722bc2bca798725c3e5751ba69834d755cc34421aca9325ac2ea8f9a65985285d57f2cc6e9ce72a160cd5a4604b995f3646986985e81f50d364b30b332439c6c98a14634c21a6c8bd15f6ccb329c13e539262fa32a8699d60d870d319a1a6678738b92fc334c08bd10d3026c8364790d96056529c2e663827c5f85f8c65e85c9ce6984e87d14a6c8c092617f3146cb064caf213a0fa6983198361c61c930b31b361c2ccce9a6302c197a30e34c1915fc4f9661c32cd876cc5fd8339d5d1872e230625caf8629ce498364b2b5e2fcc39462e20bd64d7934d4f3acb7)))))
(br 169
(k 8 13 0x594a7053aca47861cbcb1e0c363cc391e65818d61caeb3e64ccb0c30a709d18261864dbf61ccb63c9f0408e515d3057918130659c2f260b1e6199e1721872f2d4b3a19f30ed4aba2fa314c59935b4528bc87d63c52a2a34663ccf6358f18f5f4b9af2b48c79a318d5e59308a99324d8732c2fad48c685aafa5c85a5a91695f55d354e70c7861b1a594be8b92ba2ba739aa31e16971464ada59433c6eafa608be9793ad0f0cf059c8b33c738ec8c30dfb0ec68e98a70cd665793accb0b90a72ba066b5e61aca758e71790d4af27599617939c264eb64cc13fc35ec18c90c1b3a59d8f1675f41823127faca5b43fc365991a6c68cc94a2da34cc934417ace8cd0ff0cb63d8d065b52be85e98d6057919f0ff60c312d798b6ad5d0e5afa2faaf859ca733ac78b28595672f2306ce97d454e58bc8c1b3ac993e11e2ba64ca70c132cff61cf3)
(br 142
(k 8 13 0x304be95608f2ac931835f55d60d695f4af9aa598ae8c12ece70ce9ce08f2ca75b1e61861c9f0c357c30cd5857c992d218774cb924c574bb39ccb0c315f166166be897093356594c10478b93058f04c8b924ccb39cd306a84782d4c134d8b04991e2ac6a98a2cce70449ce2e464996678b381a2558cb1866096939c32c5cd5d0c119a325873ac33aad8cf1826a9fe06eb061923ad5f04d9927f81cc3445c9265785c98618a5d84e97d2cce7304fb1af0c167433ac187faca0b93345a8b398234d8f3440af11e5c8b294e698cd0c9989304d10c115e6e9f6356634265891ab60d5d18d17d2be5383acff31eb2861859d8f72cc998b33a6bdbf07d96735e618cb15e1a63446e94e1a6374f96ac2bc5388f0af6bd8361cf3)
(k 9 16 0x1d61267385297932c6a865865a3e568d9b0233235abc9834345e4f3181183294dd1793061aa3e51f17955c30c6a865b0e15e61cf3364cd0fb0dd0679ca39d8f0dd06e9ce7d8bc9d65e9573041fe47cab986166739aa3461ad312758e75e4c39960c11a6334455ab5e46ac6b4d33ec6ac7398361c6ad813cd7d0d30d310d68cc399660c2cc1ce499f61ce0d591ec19a73ecc30499ce6987c8dd32439ceb0eb18668cff3042fa8a8c3b5679ada0d11796ccc387f8b49ce3ac9332cc18d3863cc39d621e7285b48b19a364ff1871ca7399661822cb48d105894e759960d11867391e1d63549934c1d63fccb1f631e6046e8e51d6618d32b41b23a665bb216632ce70e1b62302d78b330c2f432c738578d363cb91a93643566199a356c0af217a374738598c31726c86c98e1fe15e34d8f18e669f63321ceb48d3344f36341867d823cc33bc13e7d811ec19b324ceb01de66b06648699835f41f2324cd1de15a5cb1e6182e57929e364334e50b92fa324ef33c2da2e4c30779f62bc649de5e4c3334624334b99de68867b261855b4c99b217628c15ab68cd17261861af211e334a70a764ceb3fcc10be83e4314b930d8f3bc3342e4e53fcd50910bd059afa6656d304c08609727386195f0d312636611e0fedfb1e11e539860c314ec799e30e30e5cc609867f9d60c930c61c33462b662f2345733fcef0c9ada312c08b92f2739963b231aaf85e55f1a26682e57933c5e4608488d2972604bd1670c2868b8eb39723ec6ad8163430c7d97909323c6899a0d12446688f6758f0698d5624354c38c58fb34cf905c99abc87c97933d7d0af0cf61463c679873341a267b261722f2668c9ada60861c5e98619a5e4c13acff066866866972d5823caf1a6779f23ac1666698233cc93cd65))))))))
(br 178
(br 121
(br 163
(br 188
(k 9 16 0x61ca915a6686789919d3e4d305e8ba9da2d462cd125c0ef62cf50bd344c10c13641a24b8af3345fc6c9665587587c8c9a3e698d32b46099933a5d433a5d46963ccf0cf36430433c33dbd5d58b1a70ab63d810bd65431633c55a3e1a64799aa98de85799a1161620fa548cd0cd304cb3ac2d66687a8cd3042f4304cc99a3dd9318b2be0d276aea6785e85d5813dc25c2a455982669a219d33c609b27f85095d15a3b43ac7d05a9a607934cad15e19337a568bfaba37abe8ae8de97d55d8b304f53320b13b43ac7d1b90a16cc64c50b16684f55d419eba8ba9da675950678ad3446c8578d30cf5d4bd062cad6f4ba9da1daccb020a115a4599a6380695c4d36f468842812ac090aec9ad15a14e0cf3acad6f4bd0b50eb2b467afa3422155d08b0d10f922cad16b0f92d4c38de9b322c2ccd16c4cd07c9a63ac688c726414e6787c824cd11a41d5bd334468b582356b335ad0cd5f45fc34a4cb161a562da109969d5d30419e11e4c9a63443fc679d61936ccc70c12d23262c5bd1d63e4ad0c59d66855d5d4b9)
(br 197
(k 8 15 0xce8d29932ad6f5ac335951d90cd07c9aa745e16747643e42e47a8cd0d53e5d9694ad61c6e4192c3bb27682feec9821aa32515063afe75aba1aa0d96559d0c933a36468b0e2de1ad7657f14ed29bd5acd501f4d56f59d61c734ce8f53446ac166689ee34c3558737aca97a0ef61c1de698fa33a304d13342e46fcab8cd36419a6cb3aaeb423b23b47caea1a62de5e8cd0b50d51ad29d9361c3545eaea1d96446446cb3a1c3675190b9232d38d7aeaae8668d3064b5632669b3a304325753b57104b9a62d6678b59875d43dc679a21cd5d433cad1d66486997505e9a6c39f23641a6b581b234c75b9ac397a16b684678eb30a5d55d0eb0c733ced765810354a71a230e669950ab1a631ced64c61c61dbd0579910d3764ad6b433ced5ac3b5750d11871225682bd8715634c6899a1a6334ed67599)
(k 9 16 0x3265bcd13341a6c98d8b3219e192759995d455cba9827686796f15e32e609755745743a6e689fb5a066b6ed6b5e1fe7687f8ed47d9361c364355150d55a43665c982057b62c381f257b0e30e2bc8b354608d3334302d68668ab2ccad1773b42eee08ccbca334c0afab582a6c7b2a34eb58d596b2ba5d4be98f16b64cf506ab2ac383fcb797d3d4ca9995dc364d286895a30e11a8caba0c7694ba8b53b5d10d509fade61db9047ad67c83fd873642d65a9871a1345691b136e3b5990ccb0e2d6458355691873e42ccd92d4af3359d1870b495a1b11aac3969334b50c119a31c2b44c8c7664ed0b49872d4464ed332ce8b799d5742d26a8d915d08b334768b48be8cd6642cda105795a7c9aac383057d39c65ccc8d3999674d35ad850cd056b7a23e23ebb8344cd74429dbd64c3bda761c2ccd791f2eaca86642aca123ec99da2de14e5a4ba9aa19516a29cd50ab54c2bccd61c744ca86099a6886a86c96a187175304654f72ccd13fc1421a266b2a6388c87f863a7e30455b7215627e63b3276b3a1fe1fe9f8de95311f69c304354b33fd8719d23e645930c719a0ff2ccd50669fea9ad202cd9d3fc638639de6141f222d9d0c88fa8f95e669956656b5cc2f41a63549937a37239a4c97a1c31326ab3a33433a698c11d63a24c8cd5f5870705c33547fb5a6746697d2bc324c08599b227e6689f9a6e6832cf717d304638ce8c3ade6c861d9d2f6668be9a6d0ad6047b4e6987f9b230e2b4b48d3334654335912d26a8b4afa326192192dc9191b20cd354f92bc354993c65d59d2d4604b482ccf70f5304698dc87b966e697a2d227ee699a27e195214364b499a31da10c7264bab3a688f483051930ac88698758d13fc644c297233464464985355d90d799d3fc6742cdb370cbead2ae8668668d306d3242dc1f4be9a6193604c95d45f4996e431d193b57f)))
(br 159
(k 8 15 0x26459c6656d344126598c73ec32459c63b322aced0c735e0ff18e15ec38638cf3b5bf59c33c2b47698e192344d565c285851a11da2ce7fada19731cfb624334df8334cf1929b8b38649f615215a648993b4c70d91da2ce284cc99e1892e65dcc198e2b44f9a21b2334ab0d59bf3ecaf3fc344d5674664332d9b2231ab38c89b517a6c8c91a631c6a8b78ff5b4b5031d910b33fd1d18759cc6863ada6885bc7fada34cfb62459c2ce638c296d33c66cd3624ed0b68b68b33fc18eb69da6bc2dad5b22c4b4eaf96b)
(br 157
(k 8 14 0x7f8d517218235462cb7b221873fc304668d55bd9d5a45bcd92f22d61a232eb5ade1aa1aab5b162de648648d52d2614758c15f40f56846a9823ac1825b9b216664a6e0b39525e8c9060ad2688c287a9826c8608c5ad26a9fec48d99990d92141bc738c91a24c8648cb1b2334af0b39a63666695a2da574614d95745bcb70d31a28e86899ad0829cd31a249829cef18b5bd6b15f1de39d7d3042d2ae8689261265786541f55d2bc779921deb59aa1912f21852f25b9b235427ce73042dc2f25b98266a6eab8b786993e2da574be8324b49a63051f0c91ced7b1223e1d6b7b3a192c98b48355890d10cd675692cc09730e30e609a259b2633a19b22ccb0bd0dbb126594e2f2c99d67f87f8a702f4ff674eb3b553)
(br 165
(br 196
(k 8 14 0x6099e19e77867b1e31e6a83bcc595a1aa57875875b02be8c087d5743443eb3a0d32bc77ada2ba6799230e6c8c163c68865d8f37e156324a734c3bc1866c8eb1bf2ad8f6cc2b41ac454a763cc29aa2ba08b4dc3d447af21a26ab1e67860a3a2443e8bd31c31ca70c723c29cab0d11852ceae9aad08638bc8c7304648cb9bf0c711e6786494e69861c911ea6aafa3789b8ab08b2f20f5122ae9aa6785e4c58cf34c8f0c59aaaf8344cf31c32e23cd515631caf24c31c1851524898e6784f8cf05e4b398b1a47a99e9b8c78689de55826834891344c730463c27d9735e0a933d3718135e639d67681aa318df9932e65e464d6d0c71a129d67344c10bd0d1244d1574a770c689da3b2474a9345670ed61437e7695d2face8b3ada1ea6f5790244b69da31942608af33c6045b414eb3855ada688a1304574574c1614d90768c3304479813acff)
(k 9 16 0xb38a7053aa614ebeaf2c786498b2fa18e18e609da0b95f4b68be99a0ab304ed5e4ef0b305696731c608c5b3276876b6216a15acb8be84599ac785b466b325f4c59260a70f52b42b5af31ced5e4cf08b0509961426782848b334ed05e94e19659c62ca13b40cf62d792d4c116d18219e37e53b1637a5b4568cd5e4d10c13ec2ac74c29cc10c15e4cb61cff0cf15e5ec3b42855d62c1fe19e76b72548d58768c934c578d546462c8c8d563c32457433dab0fb2ba609fe19a34d8f3642da2da68a3231a68a3a37e3456d2ba61cd90850fa6483e9aa5f45f42ccc90af364cd68419e362df98f5f49b857866afa304ff0bd1a2685bd18f2da3566dd770c110ad08c198f36e182d08d099ade819a6c9fe5f4af6d5790325bf62cc78dfaa615e37e15abc9827f86846485999aae9aa2f2bead219e1b22ac5c4c11a23166ab1e1422b412a618af36419e639a23162da4684495a1b234444a3a112669827f86a8895f4354304ab0af24cbe9321122bcb68578ad1a67d8334af1f434c2cc7798b334b6b0e2da689921a634467831d771d664846864899214c107f912669daccb3a19e2f262d8f0324cf304ed0bc8c5b365dcef0bc982664c2abe1775e436622cef62c5e4c0ace192508648c298b2f2768a16bccf31c3044f8b88768cd5e4c0862cbc982be99e1b2186664335791bd29cc163d370a71263026497d2bc3bc698618cb1a61a653b1e1791792b4d317d16a29cc133c63c29c63d9734c5f42b42b57d5e4cf0d30af214316ae91d0fb0af59c8d30434c996846f0579a639c5e49f0d30d92bd8f0d10c129c684b8aba6792619e316699925c8c78aeace2fa63d851a162c62cd135557))
(k 9 16 0x3fc39d7518931c5d4c48baace2ba5accc97567462463d755e41da638cd6540ed2fa60b121a233a638cc8d58a1624ed0b95e5750d9635af33c5f46556b0689827f96633a654624ed189189189304ff067b2ebe8ce992ae8cb98b60417a192c485999a7fb0e0619667f98f18e18657411ec885e8a162ced0c31dab387f8ed5e4cf5d4eb1811995ac37ac0b1e1463ad873e46855d16e2ea5c96b1921aa3257d08b2f41e4ad01223c8d65684894e768de842b32668d58790c9172172509165a85099d364cf19906a916669f20ed684618b396e18e2e57918f14e0a107359d1d08d2e45e96e0b9574428bd31cd915d0ef5acd506b05b9a23f8c583fafe638bf84596e4f88e8b924ce70d107f30ccd16703b5671ac25c5f4a71a215276b16218688b58c4aba332624ed16459c14e26d6b1dac58b91ac8b0be82f4f92fa3356b62ca30d0aba1722d61165c9065d4c5b7a3357905757d10c1ac37946093574649160da5385196a199614625bd5ac335790c29165e4ed284cf30557)))))
(br 171
(br 119
(k 9 14 0xc29770c10ad63cb91b331c63cd5066ca30a32fac7b2618e15a5c8ae9aa6985f59b0c76cc33a6a870d79172beb1e6199e1b35f4304264b934c574d539c0c10cd2fa51851b3ab199e16b5f4ae87c99a0af454c28e519e0cf284be8f91912f266ad65686a85f46933c6f46f4ed2fac783e464b3219d6658f09b08f33c6656b5e4cd050afa5c982618172ae8fb1632ec7698273a6e0bb91269819a2d4d323ccb0499962f26c40de56932699722b626e1ec2ee3348f2245c8f92b4c30668c92fa61830cd1162d397717d58c4f99a32c32d9305d8a730c6489934c8f0e70e734c5f45e55d30cb9304394b18cb84f9922d6d384dafa5dcc31c119169c69c5ad7730c14e7cb2a0935a55d34cd54ec0538f66a86a86a9821826399e2d62d427ca30c75e4cb0d11995ac3957914649b2617933c132bc9823be1826798b5ac0a733cad06f11a39cc12e418a0a35dd9d0f962d6b2ba6a85c82f2be8ed3045acad0769824599e24cc734d47)
(k 9 20 0x63823c5f99a9d982053a6e3042bca591e1826398624c2feb18578af8f92d6b1a6e5b86389364ce504b8ed0972dd3b0b718e609a61862da9d8ae88d2e4d916305ad372bc2d62da9dac624cb93040b95fd470cd8be9f22fa44a8e24c8f29e13e2fe6394f0c5aba5e4f551c438a392228e9d96b29e478498cf2fe28e15d51c9d8de5ac8f09353cb9304d31370dfad64ec7d8ed06f34c57476aa615d2e4508c51a6a59825d84d95d2d60b92feb486791e6245a860ad618f6154f04599e4d9a632a2ba674910a9aba5c9266a8a595318e29654c474b6afa4782fcb92dc2ba688e51f20d624463c5754f2e41bc5794211d1ac5c99e16e3b4be8a7ad63a6c791e60a6e61865d532be1262f2698bc986c785f8bcb5e5fc31c3048f34c33c63cc8982a9a8e05c9825f817e5c9823f83f94723c4f86a97d5fd3b1931aaa79967380c159c3b58b2ec2f25d95aa983165e4ed54ca30cd1ea332568d502bcad3945d407f152de8d2569da1b26a9861f251a6e1aa2a6619ce1aa0d54ec264b70d558c52cc339418252d7d39ccb10d05ba1aad8b68186d7af21ead8876ad643473afa608bc9690c164d530c1354354f934d0f0cb01bc23db93b4c106646091e76aee3e4d30878a715e6586a8b734c619ca0c11a6be8b4aa61821a65fcb72e45f4d539c18e54c2b46a84b96e699ca15332c1795f4cc91e12e1f4c734ced01222e4c112e4789f15e698c7aa673a8e53d0b))
(br 181
(br 96
(k 9 14 0x19e28c1ca364fb1de618624bcb42186cb8dc9a11971ded8b0a645630354bf3dc33a5d5bd0ed664cf54c6f4ba8ef56c3626f476ac637aa997b39c1ea3fd895741b2344f70ed07a96e156d39ee69834cf733c34c34c51956778398b33fc6c4644c1ade322ba8dcb4a21ab487d8e734a6e59316f6254f4fc5cc4fcab19627e518628c3b4a0ab2fc65b2617661d993fc64cd30f75a40c3b32558d521a698ff43c33269862ad2778ec85bc7f85f96f1fe5c9b2d086f43fcf53647d86a9de1de698166cb9ea73b121a63165f46a8b939c186b79deb4aba9d85cca31a62f2868ab36423c6c9962ba5c8e505c9a62bc559aa4c86c8b90b92fa62cd31aa5a8518b31a66883d5b92f218a23a48b3232612a2459931c2d27a9aa1695fcc9afa1913722d2bc9eaa985998b0c5b42ae88eafa5c9ce18e17218e8e97d39c7c8488cd3b50b0bc9da116738728e71793b4ab05f9ca1622345a4bd1694745c9ce08d17a2c4e73dcb30668baaf2768d928cff06f4ab22c1223d4ab18e31637a65ae6c984882fcff1aa668b928c08f39c9107057d23c6e58b3d4354cd08f2e42e4c51755e4d33bd47)
(k 9 17 0xb981a664d7d3bc3bd990ab3941b2b99fe2e634cf756c8a87f966066b325f4ef1fe2e62f4674d339c7b8c38ed076ae66381b45c8c71935f4ef34c6c877877b02728be9531fe7bab619d3bc5f4e74542ac10a116c99fe3266381f4e547ce716f364699662a61cac987b8e51467787a8a79727399ea3815e559de19e24c2aca33dc3bcc309339c2b67f8f90644f92fc679ee39d5305bd0d0f5574669b232419ac39f21f2ba8ae9a65cc2e4b33260e72cc7d0ff3d4669b20bb9ee33cbd0d3334f907f97a5f51968418b6b407f9ce599ca869bd2e42e4910699de66834ccd0d33dcf9185655990675733bc2a65ccc71662d4e717d1ea1dece8f90bfb3a5f4e734c1733bc1de6995e3fd9d3342d454cab17310d33ac994618a6446857f0cf674d33dd6951c39c39cb30bf1960f943cd31870b743c5fb3218a644ff18d19934cef07f9ee3bc34c778b73d58956c3bc3fd5b15b3dc73ad21ee39c3bcd30d91fe34cb30f73e43fc314d31ce18a674f75a5474ec1b25a4cc96630a6985a4d3332ce8ce8b4a1a0ad7043dd9d19acc8639feb982b47ab3a1b23dd0d0cc9de3fccd08f19d664664cd16669b2219b42c644b492a39c1a6858699ced987b98516332631c678d36243dcc2ad21eec88ef2ad4f0c70558fa37a2e46691e698de8cd28c09b2dc731b70ce91e2d2664c516ee18c6ace122868c983eb22d39a633234cbb0c1ad22e6c98f5193624c887a9a7664a33dc0b7394d30e533d0b0bb3fd5b4fcd5))
(k 9 17 0x3224c94f3ac604ed21a1821ee19e7787787798ec98609fe1ad3261e4c098e1163b4ff3ada70de9823027582b45e8a93ac6098e0bd34cb999315a5cb6a3420b9394214638b13adb30e71d6c9a1a18132a5886093236669cb987599566c3d43ad950b16f5af22c30e1e461d813ac608e79ee1d67285c9ce50833dcf195674de8d39cf336da88fb221bd3b433c768458ed2c44c9d61d67a87a8b113273b5ec9aa6bc8434ce9953441ca32a75a1a6048eaf21793acc09dacc8604eb1730adb02c38c3b224c839aadb0e674c896a1825fcc88ca9ca21a7b8549ea30233a8e9de6882a6c3b4e0bd3146d5af64c2f56f53c3043acde8c1302649da1872b6d997b0f532ab99930d7b2a21a32a7a91d64c14f61ceb605531a718754c53c11675b5e39c735a71a73fc2b4b964dbd5e5b90608628f27587397d32a5a83042b4c50c114e31c5c97a7585e9cebc8779a21d632631e73aa6a7ad20394d14ed5b26e1870f934cef07b87b97d34c4647c9de10d6548c9cec393232a6448c96a0e73428c9a20deb3a578a70599723d4d15a54704994739c24c1ccb732631d830b728c11e5e8629ce698cb21e31677873839d3f34c62cf942d4f00f55a45c9ce5981ea6cb2219d1dee1ad269a8eae834273ac630c3fc8c8ca8f76242ecc954c21a2b4f714f1de39c35aa99ee4354f19339c2b4b52e453cf5086972689955a418b654569a2cc853cf71de7ca8e0d39a63fc73b0e169435950ad2d416e17273b06172172d39a610d33c73b1e0bf8b739c568f934d0b53d3f5d4d5))))
(br 161
(br 169
(k 9 15 0x5c4c58c5b5e67c1a6cb8dd5f430d830d917334c644c10dd1a6b494e1821b21826e860ad253ade0649a632c970c90cb29c34cd5187365150d92cc8f0b48cf88ab2e69833e69b126eafa4f86bcb5066b5e4586a8b908b324b58658bd5f4c10d78b930575029dad1ea3647926c26c3d4b523c5f4b90b93258b1690b917a182624f55f426c43ae2cb85ead66999e0bab5e3527696b2fa6085f4306a39828f8182a39a6a78d7976b4828e5a4b59aa0b92d26aafa698cb9976bd7d37a5ad97624bc8e6b0635e35ebeb161976a4bead23065a4c5304176d799b28e176c19795d4cf39c3742d66997533c35e699751ba19e618993b45a4679ce87827d9f29e5bc5bcbe947189196325956441975f465d891975e5bd0d31cec899e19d0d56a58706ab52be869ae62fa5c9794542cc5c83047997d67cd30674b328c2dece9962da609ba2e611e6598b17209f34cc535434c8f86993e19f27d731731aab797618253ce70bd0be9a6354f50be9767399eb49ee32233c4c81826eade19f21c4097516f23ccb0f51321465ea1e0dd18235665ade6a460b2e5cc6a58b2d20cb3059167c9f1ce0738de608bc85eb125d4f533d7d039c5c99e5bda90c8ae261cd90e75a45bc678679cebca8e08f34c738cf05e93e30c6585499e19e32ce76242e65186297532d19073b124c8678cb8cf34c629731ce19e65af27685bccb1662ec2dee185bd3b5f45c46251561c1bab7ae65a49f09f09f356658b7867d8727d3b23c61cbaa1e17a364cf324eb)
(br 157
(k 9 17 0x23a23a60ccd8799e55f5c91b20d51621a61e66a992beb520e71debe877ade2fad987b8f31de64b1219631613261cc584f8fa6c858cd91a662cb906ca1a5785eafa7382045bc9d364364c39727986c8f708f9ee698b78c585bade16e469a23346593e34c5797279832d1f05acab47d8b16b2bcbe9ce05c9761a22e66996b2ad8b0559ea3345c8698cd67d7d06696d324bc9895bcef305a116f1732de3165797d057afa5c9910af132c49ee16f29c4f85c95e15e15eceb121953259105e8b962c2f57d0b9304324325a917d624d534c61c1825bda12e415eb78c491d17262d8723c13ec884fb2a0fac49aa6c9e68a83dc42b2a3043dcd50b69826c97d0cd3163cc6082dd0d16d304d92fa18218264aded0860827cc11bcb7830ca31ce16d3dcc143428c739563542bcbe8ca96d434558be96b07d15e30eb5a1a2aca903e8e7434d92dc1870cb16ed79ee2de15e6a9e6ca861cf75b4c9624dd1a10c127c13e1924c8648b911e35abc98211e3258967c6246258743d7d0685870d96250f02c4cb65c27cbb0c16243649918923d9f43468432cb98b9982be864b0677820da11a13ec325af0649891babe86186e8cd29c5d8b764411d1bcb76bdab1970dd0b1324bb0b96b408732c51b5e2dd893dc6844741b28eb42e28c1050992c4b0eb79d60f337414e7988f0c93dc684c134c156699de182738538f70f72bc878a39ce306779aa1a93226a839cc1684b90d48c58a3b527798234662d891a9187306c586a5af2bcd5077982bcafa30e31264823cc93043ac7d8d69873cccd0f70f3304d116d0b5b7e186d08c3b5ace87a96d0b76b4be9821821e6578f7624dd0c121e35218732caf07ab82674d49767b835eca8b92bcd498b3ccd55bd69)
(br 163
(k 9 14 0x2fa354d3032d6f3343557d5a4344658be9a634216a34da91575a4d545433c32cc387a8cb2ad6f08f9565c8589693225e59b32c55afa11647c2aca30a32bcd507a8cf0b127d9b19b23e32cab34cc111f15e1a934ccf0bfb52d78bcb42be84b99e5fd7d1af2cc659720beb422f4d52ac162322599716bc2c459b4227c9d166d79a12fa478ab17f1262acb934d8b304364dd02fe698de196588dd3043742bcb31a319b5fcc399d322699aab49ce15e2e433a608bd5bc2cc3645a4cd5bc3046758b2ac97304d11962d2668d919e5c91a0cd3757d0679a65e45f5691a92f2156be8d4ade609620779562fe4b9821ba5786096635267825cd3175182678dd5f4e70c89a91660fa668dd1a9304c9015e3ea2ad48d499e0f50e7255a108d5c4c10cd1151f44ab225c857857b222e2684c109734217b16a5e95e644b319e6c86b59d1a9322b882bc4bb3ac397b0cfb52be8d486ecaf19a3059d5bd69354f30b91de17a698659ba1a666c6785bda127cd90c90679965c8d08cf364d51691693745f4cf0bead217f6a4b49a66a86984f9ba2c4b33d43446c8518d91ad32c810b789f3749d0f30dd32c31457ad2264304d93540a33746bcd52bc66c6a82bc5a9aab499686b3a1872cc5eccf2d20d52bc5a57f19ebe867823cbf982698dd04cb5e33cb362ce73dc5ecc38e709f352bf9690e71e618727c27ce719e6c8c91915e58b17f0bd1a633c32ebd996548990cb32430465af2be864830e13ab4b5a5eb3a2d27a8c39b2b7826425c7b16e2ea3044c98727cf50608de53c4f8cf39c27c62cc19872c4645ad1911716a4e70cbb5218233ce75f5ab2e4eb)
(k 9 19 0xe716f1ce7587599e05cb4e62cc106a8de678ef1d63163166096f1aa19e5bcd93cda11a104a8d49aa738bc8ef3d4cf1c10cd19e1710f5684b9305a90579ce45454b125e4f302649d304668c93ad7d0d91ce316678eb0ea9ce16f3ccd90e762469c73af2d08c90c89ce5e57d60c324b7879b16192d697d1aa37a37adf98d1cb65c23e306739976f50d0e711f3cccbb163543ec7badec486759718b644b7847c65c4a9c92e5bd5f460d7119519f18b65dbd2de2ac6ab126780b92bccd3cc152878f310f3d47b85c9a621a5bc6ab3a6786a86286a9762bda91970c897d65cb933c2a45f4c3966c49ce03e9ce33cb30739668681f4f719ed38df8cf62c61d6f36461c7a9aa674ab0ab5cc2accb1f62dc3d4d30cd972678d90cf0f50cf2e4d53dc15e15e70d1f1c35ccd519d2e6d397d1871876756f0d50ef5ccb93cc364352cb9872e46fc47d8762c6fd7d39cc116f23e3d40cd5bcf336447cb790f2dc2accf07d197624e7043d9d30c6a886ada334c9375a1069855b7e5790f1de33c3126eade0579e6649aa01f464b52624f335467813a15e55b12799ba17d33c30ed49913126a9de8f8374724d53cc684ef070cbf9aa578344ab058857b426a972778699eed4ae60dfb1637e62caf19d5bcf321e2dc679b28a8b7830cc119a2de658c599e778d30f33125ccdd0cf0619821867d8cf1eeb783456f1a60af2acc10af19e669e619e86b3a18d2ac679730d316e5ccf718b17f187386df95e33437ed4ade386b99e66a834cef0ef15e6a8cb0be96f3bc674d5067cd366cf733c2de7b96e060962668679a619d2bcd53ccf504298916e1a66aa1a196355870e097a38e6a41ea579a1266705973557d02e4cf19d2bcbf97604a8af21e6ab2e1aabf88f34d8b0ef1563422ada90cbafebe8b89973425c8678ce8d0b52578b916e5f4d5304e75a56b))))
(br 121
(br 157
(br 181
(k 8 13 0xb4819247ad26a8b797b06ab0e518c286ab16579b218719257b525a4c48c898957cd50648b962c17ac4afa0a757c579aa6982bcc3985354d906a8bd0d52cc5b8c31921aa65b0eb7a2a0d362c3dc57afa0a761c3342dcd91925789b9eeb787b85ccaf95e648d3354dd1e917d15f15e6a86aade30a5dcdea6e3fd890644d51fe5f5bd2da6484dc1b28eadec48ff6842642744689312a2bc12a6187a9322de8eb92d09721922be3bc57b161a157c77afa14e3bd370c897b29c6586a9662dc57ade1b2354ff039c46b9ad088e8e72543bc7f96f614684af2ee5cb520ef62c254668c95bc334ff057cb35bcd50d4991684b95a4c1)
(k 9 17 0x1965e84c8cb3042f48f8af37426e548bd61c254c10b31864e8af36415e54afa2fa2a65e82757d304d30c3166688de0de05eafa3793759db30d31821852a4dd1ab4dc13a23cc39b21b27584a9ad304364cb1a110e68ade5b85e8cb1820b362cbd9b234493060aee4546c9691672f60c12657d61430a32eb3926d99aa0795af6a415e6eb2ab78afafa07d70cbeaf617765c18265da95bd371970d532ee182bc609a16a56f0d094e9bace1b23742bcb31ee304454bb84d98269b1623e0bd23cc384796ab7ada64817b26c4a95e32cc116f0950facb82de3e99230465d8732c11a304a717a14e5b9b27585996935417b6cc658469672de5b9823dcd13fc32c614bb9ad334688c10c10d08ff1649d0ff204a98658d1342b7ad21a634434c3fcc15a4791a91af2d20cd62c9d7141d6658b499a2a66990218b305d10ef040996102668d15bc32c2ccd13fc9bb421376844dcb70d13fd892a41c351c2bccaade126c4ad26a8274a99963043fc3dc7f9a2c484e9a61fe6a93213a23c6443ad95312264374af0815dc6543ac7d2da335a15bc15325d1f2de2ee778af62c374758ef4dc5a43ad5309d624ff1150af2ee15e45469b16d483fd670af5dcb787d6242bd6919a6a992ce86e8c48324af674d509f0b73741476bd8b2bc15e51ade15e2e430cdd1672ddab364186778b70b91ba5a4af3342dc2dcd10b72e44dc930be96e4d85bc6896e4b8689461aa3646894e0a13bccb0284cb5f42e4a396e738658668cb9671bda10a716f4dcb396e1964993e09f364658e70c49426a95e608538539de65c6e85e47d94e316172354a73bcc10dd18218959c305795f465d531aa4f85c8dd167354af34d57))
(br 163
(br 191
(k 8 15 0x654264c164473460822a579b2ceb523526e8644ce8cd23c3d4ce966b48698970c8981454c28eb2e41465b8972cc374ab0758c16f4d58d5932356af8608eb34c6bd7531da70951ea2ace735a264b91a212a0b12bc699ea4d86c8d51a60c934c6c8ce9aad4a2a2f2352182bcb7a3dc6b41ce3ddd138ad4b4abb8324af06aa2a5dcd90a591e0b531c52cd52bc5ec6f39cb30738de0e71bcb903059139cc73ac2cc5785799235415ed4857b223dc739566eb161aa2cc11a1793b4cb1aa35268b5e1a26698202bccd674d55a414e2e459b5a196604b13ac3b6d796918b2ac6acc5a96bb9fe1913ac182b89951d13443acceb5ad78674c3b528a85ada961478c37ece95eb4ade3220e7305190cd11f37442c47d776c41ba8faea1775d4f51750d31961bcbd1ba1725a9ce1662842e4e7305a91a9182b4834c7baee1a6334c10264f5304e75e422a304b93821ba734c90f55a4c29913557d)
(k 9 18 0x1a9302bb9752d623e6045ec6fd6b6a5a716b03a6b5b0eceb52b78b7ad206a95ed4afa0c13fc70c2bd8713a0469b2325a1132609aa1aabe95317d132c085acbd8b4b0e7f8668df90b2d2caade30e306b88e88cd32ab7aa60af5acb7861d6b2f65bc508cd36411e579a15a4654993559d0b910b35eb7870cd90cf5ecc29692de6a85accf2dea9833db11823557d55c23e39cd086ea161aa5c839ca917b47dd1192d4aeac88d68d09bf21630ed6b4e32e61d531575bc1875ddad3061af6b5a70deb2e37a335830995dd530ff17754d710df8c3aee7f8c3b86d086b5a92e230ebb8d4b42b7b3a33ebeaf20cd17b2de6c86cae223e19a5bcb89b2c88679912de614bba32ce8bb9952e22f617a758d30ef0c134c6e8d12a4f50dd1a233c39cd99712e42e4608dd2bc714d99950e70b923d7d2f5ab0d51ce34435e6795217d17d734a915e6ccd347c374c92eee98bbba27a4df8e9b8a1771ef01b5a2ee37f01b4230e22ab8b8637e356d997b34232e33c4785e8d13fc324ef5dd4b1b30d5ba2f1b4ace8678bd9876743546986999e8fb4ed4834d1f0d7bc6755ad5e4644a59873421a6344be8d6af235a5e4be99e2fa6bcc95d4674c2b4e1752acdd6041923046e857966c38cfb4a37e334365a119ec8857ccf0578b93651530a375810b51a11aa608c9070cafb526099e0d52bcdd0254af304304cf3642bc57ccf3351f5ac4546e8e719a1ba1ba579a6181454d097731c17734c73af22f2578668b90b931c57b4260829da10b908b2845785c96a7385a96232267c5e5af54c644284d9354cf55d8b))
(k 9 14 0x302352ba8609770c92ee50b122aeb48ba8648649720cb325893ac32439daf0c947cb5982312b4b223361d6c88b7b5e5a59d075afa1ce478b488a9690d33757d47c1a65d49711e31daf0bb98e356d79fec586bcd91d60698eb3d58919abeaf217933c0d5afec49ce33cb89822fa5e4ba8bf97d0b72fac4862cb9684316d0af2608d09ba0b709339cc10c1354668669ba33d8557c33cb89810b318e31667b52d5aea0e8aea67b3a1823546bccf0ba8c133ced6243041bd55ced2ea67af2186186ce83658b1776746746caf217a5e57533c2f46ad8933a599fe181075b3abb8cf17d55d970b35cc0bd3fcb313623c2cca70beb021912857519d5dccf6acc954c3740a1342de99eab86cb0a5dc33cb30cf099b7a18ec5851b2e0b9684644d0b7a678d0adeab982b5a6e0d59833fd7f1852d20c12d27383ecc1132698cd1aabfafa2d2614d086a8609b232c5dcd13fc32e0f52a44c9ce6084c9aabeb122fa31618e304ff1695f4f51670769a6c5b021ea18ed79821fe6bccf0c16848a84f8af3758b08a98e1fed0adad58608d330e18e7685f49339c1928a81cebb982be8c49ba6bdab0b919231d810c115e60c5dc65b567fafe30a33ebc8d2afe17267cd786786994e3a657b4212627c578ec8d129c5e4be99ed5b16ababe19760462d790de9a967c678af96d0cb33cc90cf5e419e7a87aaf26bc1ea609427683058b05e4d114e37a65982d59fec48c4841af232c204a11830c19066782d26699ec599219f6249f0d90d117729cc71d61b216a458c133c5cccb3fd9d54d4b)))
(br 171
(k 9 16 0x153026d892ec3424d9b21732ec2eccea6624d6939c1916147a9890ce98532273ad24b8614ce8c896951ce71b2678dd34c2bc334c90c8ab62e4d31770c34ed8905f4d351c2b669a76b49de0dd2be18968c6e8c0ae63123745ed7930ce74dc1ce3644dc7d9ba61a7643c858cf0ed17d3126e84b9ce6983364b933346738cf146a396e02d63d9de3b46ea6668c5f4d351c2d217d274933bc2fa354ef34c5e4ed1ba9d817d27cef3469d8c49ba87835634d5f2e2a58cb8b49a69d85a4be98ea39ce15f17e33e8a8a3b5e32e6e82ed7933ce754ccb0ce8de9422e4c319a16f33c6585c9aa13e336be8b10bead26a9a6a38a3813ec5a8e698c35dc5bcbe93717d3545dc65cbbaf21622d25f49f62c5a4c49aa2e4d34ec57c6594715f2fa316b5865d7d2d665a662f25dcb896b2fab998b624c89970bf1babe86bd8918965cc8942314bc8c897d2e43d432ebeaf23125a4bcada2f25f4b932d5313b1892e29b832ec49714dca10b5a6ece89b85ca76bc86787696b23d531af0f2b0a644a12f2047a666394b2e57d30c354a98bbafa2fabf85f54b0ef4eca3b1618b54c9d8c2866d7d5fcc5a8ed78a3812ac8a8e478c5852cb4b16beb425c4b916b2761aaa3b3a13b2e42c5691975c4c506255302e22c93a4aafa0cf54cc705f46951c9d91e7a96d0a5abe1769d81bc9951cb8972bc9a67384dcd3ae20e74dc684bea665cc6986e96e1794dcc357c30d770ef1895bd6b1790b4ade2de3bd8916f5e4be8d08d92e4c30b91262dc57ca734d3b3ec15f4eced17d2a6244e729e09115e73834ced5e54742cc1)
(br 181
(br 157
(k 9 13 0x17e5cc379762ee558b48b499a2e4c33bc3345bc8f864864956579866e8778779a2624ff02ee55b425bc2bcb798617e5c9f66c8274558bbafa2c4ef0a757c5f9a61bc5f8b70f55bca926e5bcbe95e34cdd069344316558c93bc06312a5189b1265f85ccbf17a55823d9f34cd93dc19762cc1b123fcbe8b918b17d58c274be966264c51f62acb91862fa2e4d30c29720ff2ad6d365a10d911f2ac2ecdf9974dc2ac9b9621a62a4a3afa1661b22cd853fc1a63fc5ecc3b8ad09852e5a907b85d8f7275a13061732cc629fe0d362cc297231634d7d5a4e70609865cc3bcd30ff3643bc1913050d34e5bc56d73364f70ad992768c481468f9eebe8c4ade6e82a4dd0ff2cc5cc6258530462430cc4982be8d08428c8a3e614c12e42ccbead27399606cb221a63168a985624e71890bb56cff1ba056cbf28da33061ba132c2ac622a36465cad9953257308fb1230623eb9ab61962dc558579928a8c48c4b5215eca8bf37591047b3e699ee1823225f4bb9921a618660b1277815e304c315b34cef03c93a28c5ccc11de7f830460cbb2cc634a39a6738b98c594634c1dee0afa5bcf75a4d5)
(k 9 16 0x1961966e9567b8b49fe2ee5a4c89ce17e0ab6451f06a56962cbe99139c0b35a4c89ce66cff3040cf3d4ff0ce99e3fce719d0f517e7b87a8cf33a0a333cd91667f8cb8ff39cd54dc0b3684c59852fc62cd31a166c6a59d364f71713b4778314b32fa54c6f58b0ff0b334cc58429565c82ac3427f96634ca9b52ce9ce3161a92cc459fe33c6c86a4ff1ce768519de8f87f82bd330bfb526444658b18b2e42e4b498e5982cdc1316be8644ab54ce71693bc1de33c3bc679ce57d8b0d491962d7d047afabf9a67a86a4c130a051b362fda33bc7a8d919d34c6e90b06e97b32a5f4bfb8e17e3fc375a72fa5fd810d9302c288685faa634d9d3dc5f40be7f8c72cc37467aa6166699ce658166e0859b220c8985304e7059afe698c290d3dc614ef71d690b30cf5a4c298b18b30a6099116a599ce0679a67a9de0739821a667b8e7b9723241a67b830a609ce2fc346c595e33c7f8c28c599e56cf771cd9073b52146778c90322685c330a7396654c519b28f8454cb18234c778cd0a3374352644d08d30c89663e9ce0d08fa738ff61c28c678699827b9b207b9ead09320cb3bc31c578c139c4cc579953dc0c139cb33d42bccd0bfb86324d35a59d35547))
(k 9 18 0x5198e3062d2be9cea5a3a1cebb85a4f50b48c285c9696a57d1853fd4b39d5f06148e8e1b2a38662d911bc4c8d48fa599ce32c316c88454c59ced49a63fc136c89771852b65dc56c7d6a4f73641268f8f50c134c6a4644b89821a6c29ce1335f43057109b644f72e41966441f4d4b3a7b8609de6482bcef1a619d24c6f45c8e1b52386ce9661af32218aceb86699ce33a28c699ee26612665862847afa6981e4c70b88c770cbe8af39c699661ee34d9d3d56951c1733dc779921710699ea3dd530c50c1166698739ee1a677813e609ce1a6778af1ee7aa8ed49720c11667a8c90304f515f6149953d890346c28d19d63755f216d385b4c09d6654d79790739da366758366c09d664b222be5bc1bac8b5ebeaa6181322a98caa1a21a0e71b3604c73ac754ff2de3221d6cdaa6bc877869ca985bb02bc9d62f25097d2e42be1927f9d62166e8758ff18e7385c95b039dab5fccbafa354d30adb4e5186055f21a354778bfafa5bc858e74cc18156c73b365f466cb7b2232a66cd99ab61d536a54732d75))))))))
(br 142
(br 172
(br 161
(br 120
(br 115
(k 9 15 0x5ccbb9833563269f8e1933065a66508d9326b185c86595a15a5a8b89aa2c65ecb8982be8c48265931aa10a568c99821822e5a92fab68688d50264c9a66599821a25786094a10a5697d675991aa558c1186664434b50d49d137a6d57b5c416ac79a10b564c2d5170b568dd50bd8ad182c99a20b564c678bd9862f6658fe2f63449106d59753cd1850b425dd570cf18631ebc9d6ba82ac5ac4b89d3553309922e6c96633c2644ccad1332e4cb17d30c45cc16641a65c87596a3646a85a91733c1d2679861b217b4fc3264e84b942999aa2667497507913334cad2cc45cc15c42f25ddbf0eb6a42ee2acaf2ea14f32cc15ec2ccbb8cf58c16a608ba8ceac6678b1aee3aca1069ad61a6a7a7e1a62d434c9934617b3054f266c997a27e0bd1724b8b513f14a2f659932c98558b316a2bcd50b50b50fec995730429e4b89b15e1fcad345a50d104c972266558b51933441a22f53332c5285295ebb84e8b51770bba66658d513334c5f1336bc2e299865aee5086aafa13215e5e4d11af11e8b84ea66c996612a2e4528ab1862cc5ec6197504aa9e699632f42bcb50a50e690a254b345c16ac99775e42d4c98cb344cf0bd06597a618b53ad8d)
(k 9 16 0xbd14b30ca112a31e45852ccf186539330cf12a34a19eba97abc8304b6822c264c10c129d7b6942d660aea07f2ad8d344116658e91733542e62ea5e9aa17b1fc24d33344c10d51824b9864fc16a6a8ce9822c615658da532c3056d0459962558d08f196579a22f65185e94e196146508d12d466c30c47cb552c2965a94e458c692ad185a99d2d4952ea50b1e36433a4a9995cc364579a22f6182688b197518f1265a91e5ea2e0ab32c63465b3a196ba85185cd751fcbd0d90cbb4abd8b531ab882f58d14633a634b52557933c1961965eb4617a65cb89862e23862e6cb97abc9d67f8454af16617a608518c132e67853ad63acd307f16b32c284568b517926ceb1732cc4fc24cb32ac1335dccb1660bd4ccd30d31755e4d10bd1a26192e17a0c1344cb1b22ae12a8a89708111ebb9a616a3546c96608f32ceb29c4fc26c538ab9a63a46345ad773646697a27e2d4c69161b2386b5966081166b5b321aa4a95e31a2e260cc7b462cc2f65d48b0911795ecc303f9425e4b52f40b9634b52542945d57917b2f2459a216a17b22cba84a96ab88d319b18f0d31722945ab1a4a95e18f2e2de8a5aea2e23045c53f2da17b63d751a6d29792f4296ba84187f116d298d3454f33cf3025cd10bd1932949f8d516ace8688b917ab985288fa7e649560ba97a29c6894622c2f4688479422ac1a25185191e4996a6782842843c88f28c28cd133c33ca530c30c2d4cf3ac454758c695617a6796b19d4fcd30bd08f33c30d99058cba94267ae22ac0d22e25a8b9156679a21562f56b32cef))
(br 174
(k 9 17 0xd511e2c634c2fe5ccd31915ac664af3551517616b34d3f0ba85e963354cf18a669de146116468c51861fe7d865a2a182698699664fc34c38667c65d7b3fcbe8b9304cf0ef19e5d811a619fe22e1865e8b333cd93a433213e6a9b21b2578d58a98b73328f85b85b8b30b32f4d11891a2314d90b532cff04a89b16660c629aa5784e855cb99aa11f3459116b34c95027d973fcc198ad086a8b9ad612268ada6082845c97918aab8142be86d3545c9820388973fcc1050897304304af1666aaf63425f46696d2e65f4c12ea438b304d8a7354af244095304b91aa5a8c682445a9aa2f25cb2e23cd30790ff16657859b3213e699b26782645e9a616a60833c6298234ce90c5059b32166609722f2a99b20970bf95ed78ab1a68f84f8b595e6c8b69821825b5570cbb2260cbe9a10d966573355150d7b4e19ab58ccb061a61aa6097a0d5b4ebf96b0ff14b6658336433c698c48ff364365995953f3cc4fc6784fcd5079122678be2c65fc274b32dc23c488e95f4306d78c483c9aa8f8d3834da72cc3226aac62ac3542d4429668686ab32678d38d99912cc176df8d39426bd8309d306cd847c9d17f2ccc1ad62feb1a7e6c811eab90e58c37ebd9830a7997166bd9aa312694b99830b312a60d911915b5a71bf665a10b71660fe6585989d2e46a4d098a39a315990c53540c52d4b35f4624d18f30beb522fa2cd89067afac89721867f8684d498a166c49aa2fe55d99255af17f0698b32d46445fd6d355a716b3067f8bf8d96653f304e70bf99660c2f6244bd1971833ecc13fc0c95f59754c304b385d4305ab34a664c917a31418a6099ac18197166d79fe60af60d79fe608d35fd6505fc7f93a13ad78d36ac3fd3f1826c84f88f19e1af5f55355c1965fc5fcc53fc2f67fb2e21ac185ec33262afe60cc15f4e70cf2a639c39cf317d60c5d80cd2cc5e9fe1fe3049f3cc8687f99954c7387f90d33d975cceb)
(br 186
(k 9 18 0x23c55b3a2fa7988517a7c879a7e2e217a7c99e0ab434679710912cc2dcf939cd309f18f2fe5b865c9f95a33a42992284738c78e72f2678679961225e9d63462dc68c68c9f34c3454f0d32f6b587fa6612e5e8a76744fc9f19d2bc5ad6d16612e689aa0ff5ac6994f266658d182d4d329e6a99e0cb0cb5f5a30569f67f85cc5e9fe34c65a66758568a98ff2c2309d205a9f2be86bd992ac68d61050a662e25a8d13fc3fc688598998d12f6cc9aa5856d0ab0b32c23fcb517216a2e4d514a275b50478b51f20c1b825849d5c57d0f92e417f5c57d2ac27c34c456642da5c961344346689333fcad39c2f454c5ad995b41b56116b1960d5afad18be8be9fe998d2ad636864c269fe5eb821562dcc985583985b9aa73b32116a98b58bdb264cc4ccb73fcd1374c10759921763cc778798fb354324eb7041aa3743cc65a66578579de2ca32ceb6643547d8cf1de3acbd04ccab664758f90ef2f4d30b69aa3a4164dd305150ab05ec659332b4489a27f8d304b89f5dc60b6a6a8478d5674304ff0d319e1a6998c368c34cfb00f2578c119e6ab6a584a9a9e15e63cce863ccc95e699735ac3fcdd0ab13e29eb088f0c10ad3744b8b33fc27d533445cd793cc6642ee68cad057b6acd8dab4a2ae67d7314c33c6bcbcaa6346b08da8d195acc87fb4a0ad2d57d0f32c2b98fe2ae34a568d79a5332daae21e645cd18679aa3465ccbcac21a65e4688bba2e5ad530cf3fd9d3bc33ad297d29616e7d82f4c7b46618508bd2fa0be8ad0cb6d58f23cb54cc695793accd)
(br 138
(k 8 14 0x748699472a611e6185b84798330ca993e7585d97d04f97618d2acaf3746683758f2e63045e9a62fe27c3346491e7584f8bd354fb013299b3213e5e9d665812a68c61a362ae17d55d79332479d637431abc9d267834cbd86aa663ac354b59b2cc82acd93e467c1aac78cf996998a5b562e647c664cb19ebd8d98af0679f2de895182abafa29e332b59795940d54fcbd0b38d7ac25e95e30c6595e2944ccb90af3145acd919acc85f4315992bc2f4eb2541322ac4096b66416e6e85798a4a8bc97a69b1a1f22ac4085596b66434ccc8408bd364b909fb8234613e99b322ce13abd9772f45ecc10af5acd5694f30a11632e42d4c50b297217d584c511f264569a61a63325d9d232c54c5cd612f4081694a995a332b08b0afa668568c69a6102664af0812d45584fd8d18d5acbd354ef)
(br 108
(k 9 17 0x6091b1562d622ec481b4c14cded13322e4282ee999ce6a84f865cb19862c6659fe1762cc3fcb70d10a5264ab0b18b1a6611a229566082cd33214166c98204b35dcd539c1713445b17763c599e60ff4ccc19731a60ff4ccf35ac14e2dd333ad9d16b16b6741661ce6ab3a3ac7fa661bd19a3759d1d28bb6a0c53444c839d6b6241bd345bf6740c3374c119d0dd18a609ce8baca05ac63cd12c66e97932c051b1ecd9ba52c0b73445e9ba5c5af30cff0bb1a6b58b33465e461b3a16a4286896b09fada22ebb89fad65dc9f2bcb1b7e68c6456b6750d0619ba4fcff26427e869930bd35e5b8d78b76658905e469a2e5c85d9320b3434c31fe7489f81762d5914fd6b04fc5e8e2274ab53cd539c6bc1672e25785799e6aa9e33a624d10ceb325c42bc2ce578bd96e9fb3634d6b0ceae2bc9e60b6a1a0d363cbcae25a8d798675b1a1723122c67482d6da94f5c4c896d3040fa748a510a2ac18a2e51705c91a294479a26086e89f2659909b1c1099664d0ad615e34c55b32684285973061a12f64fb1e05f5ddaf15e0ef95ec79af11ec99669985e8d353cd539c624608998d10c15ac18947c2149f4ccab6640af3324ba665ac538a796b3045ecb3027caf53ccf354f30cf46c30c2f4266cb8ccad6345773cc45c7982f4ab5acc104cd6305b993344c10c1264ab39c18609f65d172d6cc84c81e4996641964c8659562dcaf0bd9860ab224cb0618d65b8b394e2f64d9826881325b8cb664810f30f33045185589b17b59cc32f42ac658578970b732c2641acc12acd1146b19ba7f8c185c5832ee1cebd8cc85a93e29d331972f4ff04f8618da2f4ff11b33d793ada5)
(k 8 13 0x448bd9a2658a317b15e619fe2ee2d68f8bbaca1022d647b3a14a658ce9735846a9de33a594186295612ee7782ca6e84296163c595775ec5dd572bcfb17b0d315e2acfb1a330c10a156b2af667d6b3cc32c3fc5b87f90a7d9d60af14661822c81199344cb0cd8679062c64fc9728c33252996778354cf34c5dc6e85796e354fb0ff1f633c3ecb70a9aae2e25088d97a32cc32662e22e2ceaf2758488d98ab354bd6d41c9354a136ab885adb5664584d10678eb584cc8b09a2628b09ba0891662aca11611fe578f2b88b08d524416ab89792043fcb09a23463ed99674f3634cd))))))
(br 155
(br 120
(br 186
(k 8 13 0x354ab98d0eb5e42d6458b596a668c6b3664d9d3521decb98505e9d230a73af26385290d16a0fe3a4bd33c21ac28c6ab617a0b09d255cbd33c2b5851571853cccd5e4c30b305e8e73ccad98f2aebc9a215e1aa7786a824cd13cc528ef31c3cc3ccb50b51826a8799a27381cd5b0a10e70e72859d0bd3a4c130c2d474852850850ae25ab3a0b22d4b88fa13e2d4a70e94342d43358507f1d25eaf21e628cab97911e434d133c2d430ca11d21d52e25ab3a16a868639320c71866685e8a133c64af216a434a73ada30f315733c30c35474861aae3cc6099ec78749830c73045c4609853cc3059339d4f)
(k 9 16 0x1cd0cf1b25e9e62545c45c4cf304b50b543417e99b3227e21a6c86cb320c99cecc8bd1b2355337b466839c679823cc46cc31af66430439c4a8a515acca66ea80c13cc7592a434b504a98299860b325e42d4ccad6335c90a1179294568509e635433d1b063af22de5e45e4c73cc8b0bc9e65386786091b68c18ec08b7af27996a17a31c30cf319a16630c64cb8860ade799aa9983fcd518e18e7986a9de1930b52ccd50df98e609ce0b339c2ccf30e9294d95adbd0d919e1824cc3cc9d6046688d89985dd33734f329e1ce3266a8d95ac1b2334f35e5bd6143ac116bc99e2161ce598eb3643645e84695e33258ca530c25c5ac345892cc16355cef15e624cf0678d12d6578b342c16b2c6459661912ccaf136738c49ee6a83ac664bc99e18f332b5966458688cd19d1aade8f218e68c2e45a8d919a2f42ccd15e5ab0c30d52cc6693a17933c3126797229c3342d4cf2ccf73cc29e678b30d10b89855e46894f33c2f46c8d129cf306796a758d198f03c99e29cf330d1b63413f674e7039d8f0ff674b330a2c6bb8cea7e18e6096735439c28431d0b30442ccf05298677833cc13ad570eb1a3186344598c4af267a361915c417a509710c74cc2e65bca130c4cc738992b42844fce7186b586385a99e53b3a2e2060ca1675a35bc5bd4f0c75ddaf19d30263463d6f2cc30cb586c9661aa2d66c98e2d6688cf59c364688c48bd33c335850d919a193364bd6742b42f4d95c5793cc16618e4588d98653c3643ccc75ac31ca796b305710e71e633c6f48d9630c0963674399826183fd6313a9983b93e2f25c54f2d65e86c9571825ac0e72cc60ad6638598c74cd993a5a5))
(br 108
(br 174
(k 8 15 0x1912cdab31a7386086084f97916e5fd7739c5e4bb9672fe7f857c7f8c35fceb3a4274c286f465cd5b0a4e8f72cc1a72cc5bb3239a2dd810599b36ad9118a132c2a7e30a2f42144c9663142dce93ac1af5bd3f1c3356598ab16e9fafe1ee3869face3026ad771ab1aac28bb85fcb32eed59810ea966c293ac48bf82fed5973302269662ee5fca109d13e05093a354795975fcaf966c28386bfb0ab38285ab32e594285812e2629827989f86846042bda13a4b30e94fce705cdcd09d18e2f5850b298e2ccc539cc10b33dc5bcb28f70e6989594684b29469f8d09730c5594c13cd6b057823d850bb314c139c0a1614970629852dc30a6394213e61467ace609e608f1ce4e8c13ad57)
(br 210
(k 9 15 0x16f3dc2c630a4c9662c6558b19862ec2fd9339c374689633fc0b59ba5d85d98226c284344b71f2619ce0a130c332af8b51865b9793ad57031a58cb3163304e71feb59aa0578c30992cd6b0dd16b5dcada6602bd772e25982bcb32fd3364c326578c99661324eaf2738998cf0bd09f304c30bd2d65d9fe0b34cc3149d2f275885a9e748a787b92627c166af9a32dc57cc318e3460bd30ceb29e344cf46c314d7857c29d6f674c49f231ec98c0aee2ae2ae6098916f46cc3067571634b79571710f72f59315f30255cb79f20f7675855e46241f2ab9935e426cc1344352538ab1ee0ab6445dcc9b3a304b7342c9b465b9990b372c72d7714e645d35bcb71862cc538f763c7f0f73321665dcc985b863b265dd9d0ccb3ac7ade4785382cca76140b7bcece8c13e4b70a532263abe0bd304c99feb581ba4c88514a099674c52dc314ab091132618429720539f205bb4e4cb32ce8d51e41aab8831c8f13e1f262b662ac2f2c4b0a4e8f74cc31e5bc7b99e64c624dd062ae260cc48b5b0a64cc153cf3)
(k 9 15 0x1570f32d661813eab8f33053315706d3cc9908db061bd60ccb86190b5bc3fccd5ac15f2dceb2160f93047b8ff5ac3ac6f4810b3132639d20f90792dca50b393e608c7040ae2629e699b3a0c53da32e27eb39856243047996f2aecead6b281d6aba660e70e71676f56b3048d88d9325e4132999793cdc508517a0de8eb182748305bd3cc3cd1b68cc317917a5c439c75aae5a8c990b063a163e55705a97a3a4eb0af3fc7b816e4786093e16eb79f209b27c7b9995c45c4c7074ae213eb38f73565e9e69987c8b518e2f4c110d17a749ce46c6142cd7105b90a7c88d97a2de4fc5e8b32d4f30bd08516a609fe2360c12ac7396617f2ccb79e67bad6ce80d1644c29e636a60ad65e5656045ac2d6c99631912cce70758a30dd1d66196319e5b90b55c5dc434bb95b2ec09fb3256cbb5ace70b595e0ff374ad87399eb198653c1322bd0d3325c50b1793ace90b19833265589f1792dc638c307596a2f26194f1a267a3615729c55c6ac7b932c29711712f216f0f75e4f907baf2b8b3a5a8cd8ce8b7a36d18e29793124e9862e25e4d106287c94a2ce6e94e06f29c63c7f18557c31e5391e5986884fcb32d4664c339c2f2615573123a416f46d576744fca10f91666649fae25b8295990cc9665dd7f2be19d2653f31d6b050b12734c88dd36a5c4c28c50e95e54f3cd8d)))
(br 102
(k 9 16 0x6188f29e18e998b30c75ac29ebb96b2d49994619ebc8678a797a0cf2f4b53cc71411e5e49317919d2e2ab9426795b30cef0c30bd18e3bcf33ec33cb591b1823ccf70ad1a721a3c8bd0cf2b5a30932dc346ce9e65a849979122538b98cb850af2ab96517a61855da33ec28431e5b8639e62f2c2aae9987d933304eb05e8b33ccbc8779f6304d1048b8206096e7d8f3344dd0b58ba99d30cef0ef3ec1865942f2598c312675ac25b868c4792630c18658ce49f6344dd17933c858d50cf3bd570e186cd8f5e4c9863cc368ceb46c3545856510a2ca344931656ac0d561440942ce819e5089b1842243ecb59aae486ad8533a48830c9d33a29e9f9de0911c4d12f418e778618dd27c2d468cbc8c5294cb99e18eb583c8c5185374b70b734430a638d116e3ecbcb56ab9e6c6868cb719733c57cbb97346c5d48d96b3dc65c60860aca30a594a10a1166305ab03edab2cac297a30a32e678eb55cf3030a67aae6a817a79b0aba9deae85bcaeaca12654c7d83b8bf30d5715716f0c355c2beab95e7d9ba0b759414630cfb55d6b16b16b55c2dcb590a24c3055d3cc1f65683155718e799a20fb2ba15a618498f35ad573bd99)
(br 96
(br 174
(k 8 15 0xb39733024a84a8b32ce5e8e6831dab16704f98e50aaec29aa17d0c7615572ca17f2ce5ac93604c509d0d0b9aab9731cd2f417a7f86055733c6041e6cbaae6a4c71bd0cf5cc57b224a86047daae2ae6798a74859d733dc2742745e99217a312236c0992594b9864aae4a985079ade0a155c254e965c2be65ca161418155cf359c46cbaae667824c65c5bd6516aab99e629d60cbaae186bf96b1972d6478fb1342fe079b222aea79424e98e4ccd795715e508638ab06b3ec910fb2245c89991e6ab0a1732fe2be7996b614b3059afe5dc9999705990a275cd3a42ee19f2bec2aae0916157f3ec2be0d624d7f3cc35679857a6619e4cccb9862ed576bc30a7d9a15ac65cb59910b3126bf8ab99e7492a04592231d85185684cb84985f46b06b2dcf319b594594b306387d922c28eb65d7f0c296566cb59a309f30acb97109f30ac081ab2dc6b3cd7f1ab34230abe9975cd57314e7)
(br 186
(k 8 15 0x38250831d6b0bd2d414e31ca14cd9d0c73442f423cad11e6393eaf98e18e5e94299822cad26618e5098607994230663b0a18e56a9e0a131c2fc2845a8ad2be63b3ab585e8ad3446dcc99971b52d4688da85c59d3545684cb0a999667385194f2d64cc2cc999ce7b856826d9d15a5a8cea667585e85085e85e865dc11b4a14cca78674bd5ac0738f769d335acb3133344993744ccb582f4c30c74cc6129e74831c611570b58f7674bd3541aab8999063933284bd39c3fc638c33ac29eb889f027cc7664e905098e18ec997a3acad04c97a13265c6396b2842e4598508b91931165698e738eb61439c3fc4f8c713307f126224b514a738348349ce568449aada9a216e55c2b42ac8939c61465cc28c299939c68d812c21ce5ada91b4224ab9a24c82684f91209a5b8abad6266688a70b72ecbd374fb)
(k 9 18 0x5945997a0b72ced28b596649859c509860c3675332c22c23d27045ad996745ace199f5fc585850c72be18657aae7d8266264b35acf70458b32f427d5704cb82266c29420ee34a5096e0b7664853ccdd15733c177322bea66312d18688639853ed6107d96a306638c19862be27c2ee999560b55dcaf8d78bb93e9998e79b3a18e06393e1fcf3163594fb1a230d7f06388f0932bcfb08b42c5d8d78dd0de9a7614c50dd13e2be638bf6753316534426647852cb18fe24c254bb3ec594a130d571c315b322d28584ad98a5a86f4dd10a2d53313f16e215711776644fcadb82584d1859b7adf97f0ccb3ac882fdbf64cc707cb4a55c694c898e3461f231d9d2d5b504cd996f42ac598498df98ee093ac286fcc7161314e0acab59ce2de23c614a10b70b730c7f8b095f1655fce73ec5bc7d94e1260ad9932eeb096f67428456d610951e673afa0ce99eb7aaed196a19d57c142ce9ba1b359cb985a85fb7ace8d395f615574cceb079b7a1ce31da50d29ba31c03d0e731d9d75455c6397d6f427c27c5e98e0ff13e5e9ba33ac8b4ad198614a254368ab8254b732412a64b7a2144f83ac5197a664dd07386195e2f4951421ce4284a93e05d25450ae263b3a36a0b318e2289f0c70736bcbd1f2ce869d5765cc8b4a7d8498af0af39c508910ea2b42e215ede8de9f27398a0bd3d2de9ba0e71e663831ce7664854cce9)))
(k 8 14 0x618c797313f0a30bd2eda3266ce9ee3ecd51a2044b3a284112ce8fa2b4d505b97a5e455cc7344f30f30998f61429f88919d21a678999666a86a8f316e2ccd139c33a678c915a236869d607d2f4568678c30c909d3e413a6497555cb703c95a12a5e85098a799d6022cb098a75868d613e4b717908b27e568ab2c216e509f20f76757131413a629860f2264c702449531c33ca12f4f339c1935d4569e61ce5b9a2c0855c2d633c93244998b3354e70950e72f4628d58e735418a7386a97a4e9e60bb17533c5acb339c5d55702749f315813a4c706a9ce7b8798b399e0c346cc906ac2dd81126302a984aae66493a7482364e93217f2ae2dc9d3a4c53ac3cc1e6bb9aa06ab2218e3145bafe9f9ce09f9e6c49751751e63dcd517346ccf0cf23604992a8d99218a142314cf3cceb2d55d)))))
(br 163
(br 141
(k 8 14 0x3022f55d1810c70a133c674ae95e2f430ac997f2f665a2e608c083457932c2f464cb32f22f26599e7886599d3541a33a46059d45c689793641e430a5e9af2f58145ca799e32c615793c464438ab4adac89852fe322bd863d9d166b48e09851856945bd9d6051716d30aa78c0af26c95d3dc2ae2f4e90a30c72cc6a982334689f62ae31e6756905fc791a53459d36409f1dc4d9822cc304428911325f86495e08d17ace827ce9614d960413e615b318533c3025997a2d24a85995630a609e206089717ec09267d9a60791e22643c4a716aba8675a536415ac28539b2c08c086997966cb699106ccc1644cc99b1a636634d815fc2da5eb06ae80635945e8930574c16cd81324669660c62ead985e89317731e5fdb3604cd9a617a605833eceb)
(br 171
(k 9 14 0x788c11691756cc5f427c9d6144d8b0afac095d30412a12a2b4733059d3a44cc5a8aea2a0be91e30a5d4b94cc688beaba608172c2a66182689793c42748f30a6bcbc92e33213abeaba2d42b4cf17f16d04593aae93323c1cc9f304d339c35419e478a51a2664cd0bc99e63839c2647b16a2f25298e0b993a999793c42e699852a2e57468979334cb0cd1f2574d33bc3044ccd504793e3c46a8cc95d1e2304d91ba6585a8c12e609f3041824796e2be6386097d1aa1826395e999ce2f20bf93e6097917d574e908f2f219b26647982738dd34d0b1810791e2ba8d91a50ad5d4392ba863b02ce8c092a5a86085bb6619b604615971975e5535742dc6743c5b30c0b3aa9af23026094e19a08731cc118515a19a3659d1731855f4ba99d1755b4c12843042fa7397e32cc50bf18e7484c9b333a1e256865aea13a74af218218f5e4ce9735bc6396e999d61993ac1150d3b36bab0a65cbca66638354c717e2665b99a2c235461453869d8521665c6498e1855f4cc8c92fd330dd1d6519820cd1d65f83f8669d65b85c8e70e72dc2dc254bf354c15cc3ac2f45b873172354c10d5182668b534cfb)
(br 176
(k 8 16 0xef05b9ce698ce9d633a366da8f917a31ec28ce98512a638a309d61431cd32fa74a2e35e3ec10e3ec73baace97d68c2f41f2df9ce5a833e326638674b331e5ab7e68ce7344c1060b0a196bc8d13c581060aca344cd0d319f0e930517060b3e3c4d11172d43c4698d10d13043047c87390d64cb50cb23e2fa31e5a99339d9f53c6bcdc8b55e41e28b8fb0f15e42ca7d9ba35e77867c6159353ce731c14e04cb2663cc28a732cf119d2d5793ad751810dd0cb3bc1d2518748c131c5a8beb8669a2e19f5d467ce753c1cec28cc985304b7839d85332ba839cc50c717a6e8608b734d813ed15)
(br 116
(k 8 13 0x61467c3057b2de8a819618269b4645d7d17d3ed690c1060b0a7db320609fe8b8698b31f663b0219634c34cb48699828f8c185f4c12cc31caf0c134ce70739661d63fd850c134cbc9b2095039cc16acb370c6ada3306cc8d19b31fe34d8157445c1813ecff16f2d21667d98e60b3a17360437e5cd99364172608609e2196b48778ff5ed8507f9b213a6397d0c0afa14b604b49962fa8598209330432eb4b0a6986c8305991a6b4b3a8b839c32c704e734d7d53c1fe54d851813c57964c1825ccd30d318131c5e8c23ec614cf0bd30a6384e8c734cc10bf19e34c639e28b88a85c8d50d3275850274658d3614613041859d4cc17a18131c32cc11a62dc9d6155d05b8e734c34ca30d32bc6147d8d31ce608cb8699ce63a9e0cfb0a1661ce658c75ec30a435b93acf15e575)
(k 9 16 0x59af633c2ccc73c40c72b65e8dc992789d60f12f4674eb0eb1ce8696a0eb34c304e75743bc2f633cad9933c4778cd5e4d10cd0cd5a4bd88a9ba0da608d11a68b81ce63b66366788d386d4e73c41cee08dd5f46e57964c3c477aa6a78ce86382fca554ceb1a218e6e82fa60b6a1ba13e23cc1664e74cc05f4c534d4f0c12fa7d9855a40e75a57d0a59f65ed854541821152cce73ed990beb5e644cc9691ee27e23cd91d52fa304614b304e92617d67cb360c5a465cd9966d48c18e19bd6cc614c164464425c85afa2fa16ed99666983646096619b70cd30c160d9939d5d0bfb6617b2fe7796d32eae8cbae60638c72cd7f2dac18be9a6ae8b4ae673860873aba08fb06d29a95b4b5063aba6887d8f71de0d2956da8bf9a6306be98f39d4f0609ee14f30ac79730d365cfb0c73bc2acbe860860b6a2f660d992eec28c2b1e0a1615971771c160c1827db36332c7ada182b99ce99aea0f71af0ab5cce717365d751852ea3bc36a5f46d5c121aba8c2ad273a9ec98166608c70c13dc69868c930cb1de518d31665a8a75a428c304d307b8c299939cc14cc1de9982f53339cb5011e1acc139d3334575674d5)))))
(br 159
(br 181
(br 121
(k 9 16 0x29e60b863865b8d30d3a9e31eb6b6a18ec28e99e2635c739c39c578ab1662bcd55b43c4b6b522da39da30ab1aac2a3e36a5b56517b60434c5a87898531c668da9853059d0c706a88747cb28ce98e2ddc30cd11f34463857857a3e6a956b38735812ba15d352b28345656945ecb2b6a38ec6ace0b79a7604d2bce70c46c578c76359d0bd8c7ae2d286d51f1b2594c7b1aa78cc8c79656d48f8bd93270c594d90d315e33a6686696733a6395d0cca2a4c8d96358566c31a63cb2a9e3865958504ab525a868d6f6756918d0c761461430a60966c798102d4b339c634af18331d9d18d09336ac296e06359d60caf10b33a634366c098d332c198e2dd6757c216c68578f72cc34ec6870d8d694e71a50e7635b50e95bc5bc344365996f4132344d96341b25aad21e7386c1866b1a5bda56741d2638d91a20daace638e734ec18859a61a61b2638d16342dc7c87cb4ab7b0233a2ac5c85986cc4a8de2acaf3541562ccd51ce5a85c8d51ce608609ba3020519565b9b234a789a21062dc22c689562cccd47c2d2664d51850b7674d90af334604d11c316e738608364a13542d4cd0d930268966181386da8f719d5bcd363c3043fc669a20b33045c85a8c1344c70668c1674d30a118d6741267396611e1666393209b0a12dcb32acd959591)
(k 9 18 0x23e68847cc705995f33615e6998ece9aa0ce98f3544c95e182674b7302748698345991a617f664c52ac1264891f0ba96a5a4b90b916a399661663326993a70c359932b660c594b92ccb18358c534c19124d652da5fc5fcc533a132132d48b719122d1f66409d2dcb30b32ac6984e8b30b3254930c2981694c5175675b531c2f6598558458ab31c31cb347c1422ac24cb331c5ab3a33a699e21560f116a364ce93611f6443228fafe55ac60b71ccbb0bf15e23e58cc990d2ac434a119d18e4546d4c12dc66468d1f33a1b25a50d2ec9331a3c431d85694cc8c7b6a1b2ce86755b5a433a6655f042b8610a66593172d2ada5fc15d2d4c102851f694cc8d29bd674f11c316eb483e8ae94214226c5596a1424c9b238e33a6cb26c896618d17c21a26c614c8966e382f85996a16660b3adf817d5b64c674b734cd50645632ec58cb715b1912ecb30d92bc608364459667886d5c733a60c264459bf306132ad966638644b30578fa264b915a0ee5b8c6857a16a78254b75fc2dd9d09b18e2ea5699d16e6055b06396e60869c869690c68d969d9171cbb34ce939c36423e1326c8e72cd990b30b7364b91e219d2f424cd90a31633640bf68ca347c1bd8f2dc2f4bb0b71b26986749b05f97a558c88b72ec6748b05d95a2acc989b17e2dc50926739aa7b828c14e66ca30b3b0657cb367428c60d5f604b298e1b20c18b3374c11b26395616734658ce92ec0c998ead8f72cc2ad6307306e98231c6a966c18bb39cff05d86993a3c4e711f058d1f2aca30b534c19d64c9319d34ce7354ef))
(br 167
(k 8 15 0x21605d58f2de18d63d7f42cd33a418231c5a89d2ac2eac99260b48b74357f31e1af5d59334c18d0ad12a304b75a4b89a634e30463aea64ce939c1aac68c187558369d5d2d22f61b52ce34d1f31e60da52de5a4f116919131da7575832d26d4e7060ce73a58d06c8c13a5b90c52d2b286a98d63d7f1af0af0cd6951f0e71a616e36a60b1ed386bcb29b560cc717b0dab06306c297f39c3058f3c41b56bc63b06b7aea1e263cc282bd8f5b418339da71af1cedaaea0c79ee34c669aa2ea63b1a322614d906685a8cd31c608d969d650d79a55943659b5bd933cc5ecd38c9aca2cacd83224995e2da5ecb48d29b55d4c899e1b211e6996ec78644d95bd1b)
(k 9 16 0x1910f10d31c12da2b634d0d36aba8858d306998d39c7bafe3bd9d0f72fe5196a19e1d67fa363a419d31cf10b797f6758109963418ece863982ba8bf99a0daaea2eac09896bcb48c4b223365a4bb95f30615a16e216744d35fc2f4c75bd9d0c133a4542d2ceaea33a1ce7c8ce9a20f90fe4797a1aa8fb4ab696a7988587f8679deba8364eb46ca768c063baac19ce19134e66c5b8c8b5616e30a645b363434e624c6870cd99a7365912cca139d7f0e72fe77873cd9434ccb661b360c3656f644644a31c30ff644c11632de5b885ace1996cc60aea1ce36634ac18604c71a63ac274c1982bab0ad386c8c71a63045b8eb0e71b3644cd8c142d7f3a40d791f60da7614af9972de32e356af8d38d3b0a6bc645a332e5b58308f9af11f35ed5b22b785599b1a23326bccd9c3304355b359d8907bd9160c30acf99b31a3228f9ce16664439c4f936d5847cd304e9b228cb919118331a73965302364ab07392e1b22ca6ac971465c96619a31a52ccd991754cb8c49850e09ce2cd911c166dab30263b4e0cd60c25c60c645a72cc0b769c4f9b2638c895ed59816646bc0d9182b2b52cd83546acd9625915bd7f3cc2da356bf868ace5e8c28609852ce5fd651832ce5fcc93ac34c608c297f0c8982508c52ce2f4eb60417a322648cf604e946d5d)))
(br 165
(br 121
(br 153
(k 8 15 0x33a694dd9891fe3125a45f577376af87fb2619755c3ec47b121e230466b3a19906a88a18e4caee70caf6bc67ccd66d576d47897d157664634ccb3a332ba8e38ce8bab8e7387391e27da709d19d3c58157c33a64dc319d23c365813fc5a470d9d16954c6757d2ae3865c4beb260ff5c5a70ff5d58f6142da5f5851b52e263465c31469b36beaae0e72fad9af616d39d831850c1326be8f163c304b4873afac48b895d31a60c37a60b0ad38cb97b0cb6bcc198f0e08e765c39c60b2613ec7b4e1977057d5d54f)
(k 9 16 0x342ab8d2b062facb8678c19976bda70d0999704d4aea11e17267c4799e11e7f8c0abe2ae6242846c8f223c3046c8e9605af06659f804beb2e18211e6bccb98666b0a2ee34239c68aae5cc5cd830a98d0b4e508d5966cbada1810eb2eeb9b2e17365ca70c6b4e7b8e88cc9661d139c39cb3755830a11853a430a6c832d7731cb30e71af354748d38a1365151853341426c8638638be9ce508d170428468b5e1c30c769d852e2142be9993026283524a9861a71bca13a4c16ad7f17532e60c5d5650cf57418e7385a9a23346c8d3aca183595af05aaea19ab48d91832e25a41966a8d15d5af14ec791e1751b2788694d93046686095d2e219e29c29d9755cd50d537432ed79a132c3656515718364c5b4b8b4e34eba818e6798218e574baafa365c139c6bcb288db1a30a7057563ca10438b2a36236345a511b6d446cab13a2fe61469d97306594c73042bc39c991690e76d4c1965157574c15f42e28a95a2e25ecda9933062f6cbb0a2ae754b89835f5151971a1614bf9835740912f439d5d1025c5151b2c68684d48c7b1ae18cbafab49aa17f2f664c7557d0e76346bd8f0af60d15584c518d049b1ae985c8cb1a631c17a30ac7b1a788b89b26784e86395e63c6cb062ba60cba82e583694614c1b1e608b486e466d575f4c11b3574275a70d3182c787055731ebab2e74a9e04398e4b8b315e15a14f1a65798a34a14f0ad2bce73145c8b097a34cc71ba0e704fb5665cbd31c539aa8a8688a70bd31c618af0ba9a218e62811e3598e6a9ce15e1f22445792629cd32d43fc6bcaf2be0c760d4f1830973061c35fc9f0fe0fecb98e34c57c6e87f9aa5383fcdd0b918e7395e22829cbd1420489264f9a639c374af1c427c1426a85e8a13fcc31ce0a7374af63c46c0932e45193e6a85398e1fcb33041ab34ccb95e08f354c7334fb))
(br 116
(br 125
(k 8 12 0xc189f1ce11eb0827cc31835a51b17230a284c330a5f58119330ad285e9765d4ff07f0509927f91e26c508c092217f604950ea618488950c328430d6316673864864aea122d293e6383fc5c9822fa2e4d30bb35406b30c30cbd13e508c504a98634a4f8c29aa4898eae834c5fcc70af1767f8b91991995d5613048508b9a61a65d84f98e2be13e5d92611e08f47c60860ae64f88d9612bc34ac18afaae6398606290217127cd52ec584af0b33065fc618618b3304c739d15)
(k 9 15 0x32613a2b44f8a795e35eb9857b2e31830465cb918c6c99e15e324608518b333c71c9f0df93ecbb0209f18e0ad34cf11223645f45f5bd0c769431d75304c30ab97f30c604cb97327c2fa4799eae9d618219e2b413ab498a1b25a4b91692ea1165689f304d308b1692ea3c4c115e172304d31a507d5d4c716934a6c8459632f45691531c5d8569a62c66c83d88f2bc5d423c4aafa17a25458cad31c5d5610952e4c168cc30b08ad5d45789d31d150b32c616616658cbd33cf10c98f6326478ab986326499b21223646185998e1b234e19e60d8f18f65cc323cc10478c71852e4c132c1e2244ad13a364166788c99b25c84989f304d345c2746386a95e0b369cd305d8b369d7515f05caea605a73042bc57c5787f12ac28186af8af972c298218eceb321a616634d9d06249d32c638509862ccc9b0a78a663062ae70c6cda72fa312306d3982c28b197d17d55d9706a89d614274c15d419ed3ae63465cc2644996658cc18b1823cc12ccc35fd5d39c2d28d96319d5fc5cd891896144f97b69426cb4b7a608674b8942c68bf8c12441d4508bd5d43ac33a5e8b9142678c288f56c58d710614a12ea5e8ba95a609e20c1ad21cd30cd49823ad7f17534e6243057f6155d08f14625c4886c8bd8d928ccf15b32c33c6595e0a160447847ab632611ead8a332c2d24d83648f30c2f6509963025846597328ccf30417756c284519936bd812c263a2e2ea0c15d55b060aeac2830cc16743ad934ccff))
(br 141
(k 7 14 0x9315e0a715e599e22ec166166c082f4b3674f133c68c6886198218528417a508a76741965a84798629da305389367430c4991e6899e7f826c2d46348517a5985e91e16a50a2e0cf32c6bc23d7733c15eb9b5e30a6758f2cc23c2ee679665582bc59aee2e6c7823cb333ccb45cd90cf17627ca99aa1695cd5d02f465b266ca9e7b8fb)
(br 171
(k 8 14 0xa118a305330a792e2b42b48f0cf17d17d09d3e4b93e58122c53d7d093574c523c1332d48f674c134c0cf34c64c933549b013e60827460b0aaf862a9e3da662d22d431d151333c430a3c4a10bf94263853c99b2647982498ae849982699960c118e099142638d99c365d4f2be18261469b1e5fd7d23dc10ad04798e5f4c1674c339c2f432c674614c7aa66093e18227cc706291e0c523cc739c1a6b68c109f1751a618e609ce13ea9b465a84797f0d1a662fa60abe08f65d53574142638cb91e15a32e6096a6785f4c11c10cd4ccad09f0a99826397d1e25082faaf847b1e4f878b460a1304c7674629867586981ecaf0bb8f6639ce0c798a738d52be4986386e831cdd3055f0be83598e609ce3542e58f30cfb)
(k 9 18 0xd319d23e6785d437e7fb02302306b28bd31cfb3741565ecdd3dc31c0d353cc517b18e7d8614fb19931cb345459464d9d30ac0823cbdb461f6a7aea2fa31eba87db263261f6c79a3604604c9b3a5a9ce3322fa39c8f18a11e63caf8ba864b027f85a97539cfb3ac0ce9a2788c13fc45c5a9ee0d334430a6299945416a435a30b52cca79e20fe22e53cc71812d4c139c16ac69d60b50c74cd5f023d3363cc319e15e0cd45cab1d633c63d533dc0a1305a30c1169182604b52ba759fe19e3048f17ab88bd31cb090d22e16a3acc368c5ec18e60abe63d3308f17a18263a9e11f614598bd21aae88b94f2666e80854cc451322d4c10c1142a78bb985574b905ca66166638609a6689ce0ad8cb9d6304678c7ae25a86784c875a1a739860fa304d168cf15d4cb0f71f6091060afa60c7d98e8a8c996a738678619fe0d353c32c59869a9e789ce0c709b1225d9ce7d87b99ac68678d106899e6bc6e9862ec9995d06098e34c5d9f605d8f622432ccf1825a831c931a64354f0a105db522845a85d823da72ac599828f8599710a115f2ccc7982cea661852e665da90a1306b690d57430618369cbb4545dcb50b31421664f8b187b1666388f14f64cc13ece7133023d1f4ccd317619a1854cd5d16a65839ccb1fe33c3fdaf0b890d2d58f68c34cc98cb31ea78fb3dd750659830c115e14260cb198e3126c9660559663057d34c2d42bd9334434c5a4b568c24c3048699334d4f39c61839d5d1a202f48f304689e2364c33fc11f25c6383194e6081265996a0732ccc139c668609a63dcfb5fcd5)))))
(br 169
(k 9 15 0x29e27c274ef32c6658f0d160417127ccb041982639b231e1d6b78658669a6334d31ee5e85e8f92d58d19130a608688c16640a5645993641d6658be99b2166e8b79a6322664d96041a6365bb09f42c30c6cb1e08163c779961a63041858f2f5696743c45a46ad8d274cc87f88f17e6082ec598a53640f33059160432c69963061305690bd1aa34d8d674ae9d211f33a7b8c71ba0c735422a748cd30c5d9de2b6614ce98f3bc12e479ee6a98134c1a23a4ff1ee17a699820c369ceb0374669a614a34cc147c18e34c8f0c7294bd11f3443442f4d3604f30b1b5e1de31cd13345a85f982d78305af1eea7b72c987982fdaf3ad770cd0c29de374798eb182d799963c33a5dd930c2b66664c9b1eb4863d4f5f4cb5d460433a18ec09de1ba304ff17933a0d33bd853cc30a7982f4d33bd8f66c0c147d850d363ccc9a916f07bb36cb98f0ef34c65b3ab482fcf719919b11f2fc2fcd9304ff1de1d2698668d915631c699e61e611e7b85dccf9ee5f8ef0ef34c34d8f32d915ac3341de15a4f8e925c7c8c134c354698e92fc334c28d330c2d2186c29de6386bc34c63daf614275930cb99a63cc9ad27799615a30432c698c30932b4ef19b1a6538294cb1322da13ab398610e648ce9a3326bc97e1862b4664c99a308767464ccfb0a2fabc97e33a5e4d327ceb09f18e8582f2c9860b8632e345af336638bc9a616732e66cc30d329c1ef65c9732d1f0d51a23645a8cb1a6c78c7863cd920c5d46756925c304b49a635675c32c6e8c770c67c47d9734d7d27c04bb3663b0a2d45a47c9a60c7aea668d35e4ef3cd57)
(k 9 14 0x1853c4b48c10bd9853c4b7b260b764da717d1693046c8be98f06a8b698231ebea2a30a5f4614c15a4e71692da312da9b2c98608658b68b6982196bc9cec98c297d312b49e22d2182c9ade022a738d96f57964caeb4e798658af9820e717a1ce559714546e879864daf11e73839cfb0d13cd5f304d50cb16e1e657cd31de1a234c16e608c28d32acd50d52d4e702f260982ea90ec98f6419e630c55b06d78454c2b26375a539c3cd5f31da70f31a6b7832e659a61a632ce708f9b5454705691826a8dd5f5750d318d2ea704c2af25c5a71f20c1574e08ae9b36ed7d1af6fc2d265b2618218269861969182788182dcad25d4c68f11babeb1e0c2ae222abe83557d5a4c70c7364788b686f57d5741af5f4c35a4c117115d3046156d097182b49a6cd9ce1933547883346c8c164cbe97569c2cebe8d79a52d233e6bd7d2cec786f57931ac9b6616e0a121cc70b798e1babe839d151ba6a95e0d51e2b88c72de1ce3557d2743e4d316d2fa30a5b4624beabae88c297d2745c43c56963cc166cf317d0704704d79ce60afa5bd691e20578d339cd51b21a6304f1614354dd42d57)))))))
(br 176
(br 157
(br 120
(k 8 14 0xbc82f42f4ceaf265845cd3304990b114a2fc5e8c3182748699171ee3aa7782d4bd3acc90cb19d3126086d16a688c945cb58ab9a21ce28c344b7aae608d799a33e55d950799460d1675572f6c98abb422f6b68ca9a104c90a19aceaf275b3216a1aa5f5170c928e688658518b10b7a2e369a615e799661e6192598e9684c931e60cb596d0d15dc2d5c50b91d2d68619171a2d083690d5f4c10e92f21866486096a75b620da0b95accb19d059ab651d173542b4ce96b304164cd05e48b0e945cd30b333a2fa3bc2acf71a68b9aa4a8658b6a2e5ac3259d6642da2b6ce9aa254668c92d4346ad96d0b68b2ca8668b5674c31a11925ac5ac64b2a19534c1ce8b8c327c674cb16ae78698cb19a2d451cb5832d4773d956b432c5a8658ef1cecaac61aa2f2699ee16ab697ab48bc816a5e49d32ceb1ce1de688b48659722d62cc2f4eb264d30e71a134425cd33cc17d45c5aad22d62d6c48624955f55b3558d)
(br 174
(br 96
(k 8 16 0x3245f4b517d1af644c29466641af5bc6bd8328c5ab1216ebd8c28bd12a3156902144f8e628cbf0b7aae325692fa192b982746928c9f0c51172fc2d646a1a1572fc9d2c408512ac497d27c30a4f9f6478ab89111e1dc4a8b11811a12c48d2dcd30b988d27c7d9860bf11e2bd0b32ce90b72ee5ac3125b97d6ac1a22e4d32ee14e2cc5bad6b782e655c9f03992a29d6f34c3a4cb17213e624cc9a2d0825cd52bcf30cc8a3b223525a96947c5dc58dc31772d460d692e655cbf1990bb97b614c8859b16d0947057b42c184a8af0af2cd7d1770b35ecc1b12d78c59772f65cc39ea3b0615b264d08b998ab58d08950748b96842fdab16960cc55f41a65acc2b4213a6ad7d306c4b3e73828e68464aee68cb9864b065f81d26258106f2ec9f16730656c8f0951ee0b3254bf3242644f8b328e73b3e16e1ad342c8831b1213a13247b32698c8847ada18923c30cbb254c95bceb)
(k 9 16 0x1d2628b73859917a07498a2dce11770ef5cccb0cb0bb2dc3a42ed993bc2e6255992fc16e4a91e3066ad813249d0264cb3bc136778bf3a42bc2dd6f1813a42e61d27d91714e70b3e08f2542e4cb15b18a254e90e12dd6916933e7396619f55c32c6a8b9177324325693bc67cb79e64b8588990951471a44c97a17e2f26649931425467cb31de1625f8b796e748b78ef0a36045b85b91e649d606bcb739cb32d20b13bc8693a5a4c2873ab62e427c5792a2fa5a4c52cce90f30f32b64c8779724b86649915b1955bc5bdad30218a479d2759226986482d211ead9aa23e659660c967c325772de2de5b9d6698699e65a8254324c50beb1266425462ad2bb83ccb59bb5a45a58961412e62ab66a8ad87391207d3549732c3246a8658f325c519a62de0f256c449aa708724d50e71c21121843c9aaad82acad9aa4b832c5d8fa324738e11a6b496a08f32c23cc916f2dc0ef2f45f4c532c324b7274eb3dc32c5bc29b320b7665691920eb32c3ad690b78eb5a4b738416e759ee16a322649990f75a4d50314bc972664cb09d17723c5c8ad9aab4844992778348b31d61ee1a63c8b58d2b486cc972e42e5993cccd))
(br 180
(k 9 16 0xcc87398a2f4614665950bd30ccb07d85b95b30d95324c79991f616e618cc92ac6873a2e31ab58b58204c55e4c88bc9c2d68598d799f1636b4ccaf219f724cc9473ec32263dad366b5b0a1e6204166409aa2c43224a8b5ab67484085e4eb254c90691922cc3eceb2f42c4162ad9d27cb2a6983bc74af230c8b8cfad62dc759760a7192658e70649961965e87596e698ad9c21760ad0d3614fb2fa315471176343155b354f70e10c90c53dc17e5e99675817abc8d698a11e3149505b92a649d617a598bc9f269828d47044a8e28e4bb3a0a30b18b2ceb5a33a5eab614739c369a66a96a1993ac698ce9992fa614fb0409f60bf28c2049319930cc28bd166758204598bd3acd3081374b70164815e4204b519930c3143156b03142c902458b917abc8c33bc6e81a57914e709960a70bf68cb59ee30c0892fc479c27d8698c30d33ecef35434ccc834c8111e102ccb3a7999a0cb39c7986a823d9d3a412abe9ce1d269a2e17a2b65bceb1aa5f447cd31e608f1544e9ce09d39c75b5a6182f5570bd0bd51c3ac6990a398ab14735431436afa7d8ad9830bd02cd8956ca38c497a3e4e71e628e13e23cc93ad9d2d416a62c738c568c2f4cc86d0bd1aa39cb53ed6d03358317f34c2dca385b947225573ec3067d8a768c0a316e6a8cb1a67b8658a39a67485fd5b39d170e90589ee6a8cd14739d6b614c1)
(k 9 16 0x3245b93a15a0955e42dcc90cb2f4869d61ce598f934c196758d30cb324f70628499f2699e605b992ab8157274fb2fa698cb18530c30c5f85f49f17e30a4e9a68b9d216e19f23c45cab1c333eb588b96b2755b018a688e6858ab0d12cc6149d05ac579f25989d2d54739c196a384c9ba1466485a9a67b8b29850b796e5acbe8e60fb34c9d3cc3243465b8a71a31b45a89d30c14eb786285cd6d3246149d51cfb3acc160416e3c85b8be8d2c98798798d2c28af9ad1a230a384b756c12e6584e9d61d6698c29f68c87d84b9de5c86ad9d1ee7c816eb98bf3ac7b8b98d33cc4dc799de1125e45996e0f2a38a503caf2304933ac7b8bc9de5382863ccf93bc304d31c20d0b461a11e5792dc274bc94a2be23c93192654eb30c3cc7b8d35ac3e4ca8a314316e758384a308f1de2fda71931b95dcc5912655570bb98b55c75864982b280a55dd9d23234260aae57d850ce9b3146758f9634fb016cb33cc5c86d4f30fb6748909714a77855cef0d33cc519f2304d1664cd))))
(br 155
(br 171
(k 9 18 0x17508f19e5ecc332633263453b66758668cc99e77864c930b73ac58cc797616a1e27487598f2dc33c6758f304c30749861bf30cf12ba0ae9d26199936a60b667386cccf0c699e6683e4cd294d98e71a2c69950f133d992ba304346c7aea798608788c16645ed7542c05bb1a79879b32668664f31f660863c63d99179324cd0f35d431ed9a2a17b674b3839d8f3ecc130d651931932c630c3ecae9820b1a2a6195d0ae98660b6673819eaeb5630a684c12ea604f30cd0e730260a16be87382d4b719e7585e4538cf3ac19911e5d4b73ac5d8c10b533c3e68a8c130a176cf97539da324c0e924cd182bcb739d150b55d4668759e20e92ca6fce73043c50b0af18d334664c12ea0f96743358d74cfb30c19e1867887898ed78665791726687d8bab4660833ccd332304f90c1614f357c3ac2fc24cef33417a7598e19a2d4cf1e23541de618619e2574e91653042d433c689e23326686185e99e60868ccf31cf307098e19e788bb42d53)
(k 9 13 0x3bccd061aea788799ee2ea608dd454ba8634f142c24cf71de57b1e22a5d41f2374cd3cc5d4c15945f45f57b0910b931c5a9790c73a5750b196a5b864cb72bc244639d28a8f76341933cd8d18e2f66345d4c130cf139c6743358d030ce9634f10d51a23a57517530419e778f10eb30479b3231a1d66343cd87665650678d50a52d6748c93c42f27999a4546743ad87175594c29825eaa6167324cc9853ac59c66485374324f91a26080bb30cef1e20c33bcc724c2d6499827486e8304d13cc778649d60c3304639d25eb020d51731825acf305f8c93ac5e833d73304e91a70c10bd31c61c64851afa758609fe748f36055309117d0c12dd7b1ee067ac66adb331c2e4bc860afa5a9ceae8574a799e15d33cd515d05a9a26a8608f90d1664c50cc986ce831c788c195e618609761862cd5d3a4e70c11262f4181305830cd1826e8e12bc3145d8d518f1835ec664c4922608c198e22a2fa7c96a739f61ce1ce67833c2ca6798660b1e75815d33ceb0d10d6618d11f6c09ba1813ecae85c98a739821d617530a6098678830c5e9810beb42ae98219e789d21ba3547599a7f82ca68926342ae8664dd19e2ca68b0205c8e9634345873c4304688b5604ae97a068966788c09993040b96c4c116aba95d39c23c498b29722f4cd3cd4b))
(br 161
(br 120
(k 9 16 0x306689325c4b59a10778950d11962d66997a4c8265d562515173068b42bb868b065acc90305772de4557734422a68b064c86199375432d1534445c294d133c1e66899a448c19772e2bc8c18eb1170cb1a633cd15dcc906188a996324669de39d6b6646243245516a19286823c738b96c433d89754b8afa11534c17abcb3a5c419ab8989192ccb6a17d1a63bc759923a45f5790852d6334bcb32d686499917318f075992d8b0e21abeaee3326fcd497d68453c2e6cca2e0cb664d119939c6a4b564c342624d49de14a1de34d6b0af19668b328aada18f6ac6ad930d194f6e48fb221d6c38dc8eb326bc834467b420b53042d4cf11764cff19d2e62ac2f5873bc3264884c96a7385e4cf3ad8305ab261172f2b999e3225983bcd12f2658eab0e1a26b4d317932661c5a9ce36661ceb51c342678e73060cd352d882bcef196649a235e16f306d79a2d18748c90eb43463c649a2c3aee3b26a57d0ab8bdb326c45a8eb155715d41aa6199305e996156264264c3196624d10689561a252b26778345b12d60624bd2bcd5454f308aad60bd2d62c51563cbe8499a12fa4b9a60d11aa32d9339c306254b91833a43427482551716a58b1e1170a53a58f1a31d21d28b8b558c3a4b30d08a5332468d0ada2d4b95c415e46c69b5e31eb9b120af10d2d452b122e57d2f26786686189932c264b50992f25e8e73ad8d)
(br 138
(br 121
(k 7 11 0x17d304698c795e1a6bc8608d315eae8d315ebe98f16e2ba65b0e0cb3ac3ac9d1d24a972be9772bc2e47c99a2ee1f2be9823182e57d0cd1a67c96515e17335469953306ae8375656647905a95e17a3e4bc99a196758c795318b0f963d7d2de16abb9a64783e4cd3321726794a17d304664af0c8b1a6982cec695eb98698c69b12bc574cb0991f2624bd61d6b)
(k 9 18 0x15e0b92bc9303c95e538b993e708b59d21a613e51c5e94e2ae2f4b73ac13e2dceb2ec53c2cac78bd11e758af30c30e7086893e17a19914ec794714a4f8c791e7599617a0f2bc83ad79172708dd0af1d62f2528bb3a4cf1750b50ab2bc5acbb1a61a661a3e1a23546685a9f2ce85acd307cb3a6681725794615aba98d3456516b2ee2d658cc4868b325599619e3542ed631862c6658ab2ea0975745595e0c78c79d2c692a316ae8cb34d7d18d28e172678b19562de5ecbe8ba97b12ac798631a1f2ba97b45c45c654bb849af6c7b3217554ca3983196ae82e4af0cd176ba9890cd6645d4bb9a632ab185a8d59992c65d8af1a6c79a2d78688bc96b306c68bc8f917aba8c18d4aa65ad5d0578c33a4c492217521c1f2ba8ba972c7863cbb15e6ad7904c98f0a33e42b4b6972688bb9765acd36c422c22c28ca3956688c30c513233c951722bc60cad2f2689632ec28cd5068976658708c51aa4e870c254d128cc696b34c196d996b18616b2059d334186659d6ccae60932ec0ad5dcbb1892a660c4b95a23cbb24cd11aa3ac6685dd1f0a9b1e4996b34c60c2fad7a3e618a396b05a98d354ab0c7b5e6195e18617656851c49b622b4b59a6334244d52f40d324caeaa6392634ae9b15ac345470265476c46256b2f4294498668d3176b582e5b113aa3b3265b0e77857816e5e85e98f2bd890c10891322d65b98f2bd9937404b95a578ab04595e518578bd16524c61d6b2ecd11cb14724c5cc5ead62d6619a60a30f923cc3334ef0a7047aae5b89f0d32f42f4c33acfb))
(br 174
(k 8 14 0x95324598cb3fc5d8d305c4c49833fc5b8d5afa608679a6798e10b519a7782c6be9221913fc2d45f57b60c255a93322fac483fd7b0ff6acc485ab06b88bea8e609ce0489ce1890b93a57d33cd30ef0679727999a0d12e474847ca315e2f42e4f333c13a3fce932c2fa7996b34c3a4fb0df97d31653c4e98a352725712e4b59835ecc483a5830e95f42fa4a96d6249102e57d62cc4aae73982d085b86499e32c645ad0c3a8e196a9b863065d833d5316e306192334ff19f1836bd536b46ac679a75f41963bc67aa630c5b976b98a98478bb5f4a3aae0599fe608cf39ceb)
(k 9 16 0x17d1c23cc3fc55d79061a32658bd3ac6e8684f32e460ca396b0af5dc324ff01e4a564c11268aee32423cf93bc2244887caf631eab8bbaf2798d78a398730630c14e42af2b98449967585783fcdd0dd2bcfb0448fe0933e4a3196778bb9711773ed570893aa79831eb8aae0b7215873ad950ef0cb3ac3acff06199e798778eb1e610a6eb060c36bcc3aa60cb3756b6341e4588c90f30b73e470824cf93bcd108f0b75bc344ff0dd2bc6485edaf5dc3e45c8c915a779f62e66cce186bd8f5c47c8b9992ca8375735ac69d79595993340bd33c33ce719d36a12679879aca2ca5f4e702659d3bd473e4d30c194732416e51cd32145d8594c930c5e8478bd19267823ccf39c2646c4c930e19e8c996758324c30c90852dcfb196061995225990fb18725c34ccf2e4648da840b3a2b428ccf08f30654cc33e4ef030d991a2448674896a460c24d6535e61c598ab0b35ccd147c2045c89d55c294bd09b1ba2a9f22e6685793cc6547db5e664d894b1951f6b29f21653ec674b53243e4674c90ff30c51c7f9833ed7330e362324bd08f1863fc55cb74640a721464cad17ab9af223229ccb3accd0618cb03246d0cb264c317a344dd3fc15630c3b22ecaf27c5b8324bb2f4dd18f3446a8d33ec5c4b930cad14a25c4e9f22642e24f8f90bb9721965a9a23f85a97a1a24885c59918f344665a11f21d23427c97abd82b4f91470ad594d116528e5e8da99d5c453d7d55ce70ad1a2172172d0a9e17217257b461aac3837468b622f4ff0bd31e17ad78689f22285bda317731e688b79910b9684c5a9e61c870ff1a216a5c9660f92b49d3cc2b46c4bd0a719e296d199631e7382f5a319639cb518316f1b163cb70b709d29d470c93fc739f62de2de21ac793e23c63ce761ceb30575))))
(br 165
(br 121
(k 9 16 0x7c8e906693e09927c5c996099254c78f90cf2e4e717419e23ce717a2bd83032d8f17239c5d6842545983c58f2b43a4d518a1825c83a4c12f41f2738bd2d46f05c4e93c430274982334ff0b93021fe63c594ba8b917531e7cb626083e5756343fc664ba859b1ab88c6abe31ac4864cb3342c18c48624b36bcb38ccb3a5d58f3c42cccc8ff18e0f9635b10c59f2ba99a6882944799631e1962f4b534c23c6acc18a51dc5e9861a632c609a20cb1868a8dd9e23163149d0c698a6758f09517262463cf92d4e7065bb2196528b51ce0996341728a8f92d48f2bc16a305d90c13ac314479a622a6e86e9a25387c8be8b28ff6ecc10d160c59c23cb563c63cf113ac0b0e14e04f9ce6286a860caf3a4c716509323cd345422a5d47c96939c24cd30f9344b50599ce1a62742e4b324c39c7f16518339c97059afa17f0eebe93a294c70d515f34ca709314e13e6985c9cec78b28538c72f4ff0369753fc738b918e579820f908134caf334fb06986987f32c3045c4ba8cd16a34cbd33c59c33cbd3dc16a5a4cb29c1f2da8e2ad25c4ba8bab42294cf1263ec196679d223c59ca71eec687d8ba9d2c195ec7831ed89a736abe86998f684c4863da15d419e7c8952e23458d55c6141f63a4c59a145478afa18f685750be97530e8a8b511516a6985c4cf3c462cc79eec68608c713a1825a8f118f5d58339c1267c85e8f934232662cb94545f4d08d891963d755954f1ab1156345cdaf17309317ac585cb0ed08344668af5cc316d99a139c332cfb02c18668c13067f865aa61af6cc604ff0e7685891670c50af3a433cb49722d434ebf982738bf98b55c62c304d598d6a5730589d2305815f55d)
(br 115
(br 116
(k 8 12 0xb329e22e6984e869d7d13ab18678c1afe598ab96916619e34e5992269aba0c5126578bf8910af06f5fcc72cc678cb04c98e619a167d7d5745f5872be60c61cab8cb63c6197604098e628be8ae98e4e8ad34d150c71765f44e84e99629e69863d1516958cc30c72b44514a2c65e89d0c33e4275715d458c6849d3061a12757109d0955f5895746146157d11631c67d5d0d398e6196660830cbeac60c132d8f0b92c6304d313a30611ec795f1895f431cc32ccf1)
(k 9 16 0x2e60f930cb50619d62ec930d13c45a4d3018f624d1454345750b35748919d3261a26b58130a574c71d627460cdfabe16613adfa8e2eac785998f595990ae9663757d05e9ba31431e698c30bf98e5992a18e2cc3f9a20d35f4c4875966aeb524c817d6845f5a72e26286857d28ed485997d6255d1bf35264d990c3056a3e6886185f56331cfb166ba9721a62ec4e8c30a52ac23c2acd101ccb51d66985a9566281ccc53ed8104e8fe3ac63d6566423c5c855ca508f08f30cad16a316559a2ba81b163d650c5b02be96a6642d5752ccf90ff18511725456cf95f45f4d0b1263c08f18e599f6a38a3aba22e13a31cfb17f30c5fd5d60d6930423c30d1f13a1a2788ae96608f674ae96a2ea2fa1a6c7a2a2faae82ccc1214304cc860afa4e8be9473c43045e8f1049a2a6895d62463457ca397d56c8a85eb265a9320d319316660aea04993abe88f98251d5d0a7b26166ad9853c4b90b90812d46cc9d18229e30cd18c4982af8c6869a9e45c618c163c434aea8eb49960559e20f12ccb50b55742cd990ae999454bb0b3199244c122431cc48b50c7b122f4c2a2a17d454245895742d42d54731e574be824cb32fac498230a30a608c194714731d1514731ec9b324c82faae8678c134c910b895b5d46a55d2d4b917f1fe29e68c7fabe09318d62c5998357cc9b662fed08c18c19f6c787f98f6242cc306639f6a385a88a9a618a4e9630b530434cc1aba33e63cae8c12cc166608bb3ed7d5a4d5))
(br 123
(k 8 14 0x1925985e9ba1c26683fc2d414e7fb1e499d608f0604b561cae9fe75aa63c4cb14734c12647831e2d5df1712d4b30b35ccc1b5e8d86591e8b8b9aba2b463d4f33c16963c9b1a632c54c5f4a999227c15eb4a8e2d27f9ba0a754c3fd8317f1661a6c3a8e3021fe65aba08f574cf3acc117f1762a68f8a987f8b4aa65d97a14734c2ec8f24c31e5d94e2e647cab1830f65786989317626c63c8f33c54c7f8cf11722a31eb482249333cb50c791e33d4732cd5)
(br 127
(k 8 18 0xc488d99e3446a83258116730c3ec852fa6141a730ccf0ad324214cb5d42f4ce9730bd96530c6d2bc30cbd163215810a307735259cc30c329c0a360c5e9864caea21a59c28e8b83a47f30d8114e186b49966e8478d8842992c08cb0950c92f4bb5743266a57531268817a61aea6a86585d9f630e538595810cb17aba8b2ace61821d8108517a64aba759822ba17a346346ba996302ae982192305872d41967586588c8869926e868ccb5a4c316a0eb2d2609f6196ae8579a2354cd0749460609aa5e86a95e2ce17aad9a261822456c8f1813a5a3185182c38368c691268996146302146c784a8a714626d730e913624c4797a8b85e99617a11e658478d38cb58ce92ce6182d4c4b3a1962e5750469963558d344cf05e8e930cc384c84c97a19a2ce609862d4cb3acf1)
(k 9 14 0x19f27c578b997a0c162d5718b21a6b58f0af1666882cc578cf51d8105993e0b56cc8ab1e58cc99665782ccd515a679c215e6e82d569302304f907c92609f3045984e95d2bd470c931e5f4cf3a4196698be98f5d45f4c198217557cf119a32c2ec23ccf5d432ca763c31e749a62ca2ca29d8f19e6085fc3049f24c5d4bd60c56c24c24c8f17a434c118f06493e498bd3a433c3346093e274cb68cc309315f32c32c34c5e8c93061926083058151c9916a4f857ccb14e1b36fc32ca763c34e3a49f60c59419a4f99647986c38a38c5953332147605872fe4f86094733c2feb986099ec1aba758a78759151824f8334e10c13a4af0e129c2f4758a718e31e8d8c737428c748b5324688669c25786aa3ec1829e6e9821d62e43ac8f0dd46d8f5941c2578699d61d619a3747495e4545a85e8af304165374c91d2639860c331c2ece11aa0bb454598c134c3322f4c10c12bcdd0c13ac9f57c34cae8b506498f29c304c71572ec2fa6095e6e8ab97335422a674c69816fc34c9304798230263b0674a2e1821ba3067498e2fe47c47cc70b48609f2748dd0c114e7593e182479a61a60bd17f5ccd32ba1d65a93e31cb351cfb)))))
(br 120
(k 9 15 0xc59a63ac739ce31c6993274867d876642b46a88f99637274ad21ce3028b9660d355c53cc09d234645c3dc738d363d690659d21967382b4e934d8775416630e5ace932c758c38a7ad273875860b0255c5c85195716b302c99d21b335e6b469162b49a64e823ea7ad211f5a587334604ab96911b3346e4588d7999264cb5e461c2f5a90c91d9254ea85e4cb6b4764bc9a23a434c4c8d7af2c2b022ae3ac25d8705eb5e61c8564c30ac9baa454e907d15a3427490d115615b9075b0e1d617a8a93230e454e903a587132ea8d7b1e5cd936a5b10d9aae1b36bd810d16e432c459b35cc5bcb99561a266828c9722a1a6334649d6c3b3219230255c33ceb1791932ccd346c1a65997335434cb317e5f8d33242cc5799e302638bd45c30a69a9e748539ce29c58b0a2d647cbc9163fa34cbd13ad6829cb5992cc8fa11a17a4ea1a0b20e28696a19917a6495a65829ccb0696b44796b0b3354cd5a5951693461ce5988f9a62de2d2c78c1b0e10d32d730c92d2c09160bd5a4cc91f19961c3ac65a1a1922d468999605a95b42f2c288f8ad2da2ae11629ccb0d347d850ad1aa30a609ceb4832c6d0c12d5810c11320eb23e55cc90d316a47d692f23892a1962d2758569ce86afa0ad19adc8668cb5e422ee49690cd6e432d8706595abc831cd519e19e3aca72f2cc88a117614a79950b99d22dacab5a1963ac5a8cd332132c2af22c833c69a3e116598fe859ada4c8b905998b6a42cc8b32461c53da93a43aca98d0b52bc862ca70a761cbc8b533434c73834dd51d51856e49961c304b4a2e1963ac4caf21926d4b564cbd0cd0eb33c31ce708b14e1d65a8bc9ce1cec3996868654891d50d51731fc1f4a36a435e63b260c764d792645e415adcb62166b69572e432c42ca30bc9963bcb518e55cc934575)
(br 174
(k 9 17 0x46cc93ac3247b96e1662fad68d132c708ef0be996304e90e92bc25c34cc11fe33c638668ab1961155fcc39771c35a4d30cb2d4ef0519d20244b725ce90b7304d33ed1f07b96e16e698cf04e9a6658598599961af32c990d98c532c5a81964c93a70af20c3ada5e8708cb18a4e8b68b71965a9927588f85a99230a61cd1af27784f8bd1661b4638ef1d64e84898a23e31cc10b333c1f4699965883bcc70bd3ac31cc50b12fa2dcd326431c1964e9d60be93e2bc9d34ce103ec6998e25c384629d63049d324e96043ec748d99a335e5f433ce134c32c31ca30a3196668679a677834daf30235e35e665816cc316c0afa75aae0ab31c758664ab354342608314c124430467cc5916306d598e1825a46596a1822244c8cb3ac1aa244c10af0d5274264c8982638bc9692d4304eb70cb304e8af08a93a5a8659825e45a463a1649b4617217733e4788f96e1723a4b4afe0e1afe67c6f5acb30e90c116e132748b515416a478598eb2dc166bf8b73042fe60aae302b58de4e85a4b32f461c244e90b31a134660ad28586857730e366cf874b1668d7934ce7)
(br 180
(br 96
(k 7 15 0x539963147d85ccfb2cc28c2f4fb31c28c2ccdd0931bab982ccba9ba5e8cb3dc2d42e66e8c917a7d8f934c32c302638c911a2243a8a56742c58532c6786e44eb0a5d4d32fa8b8c18ce985604ab8ceae618e5e9f6748628ce94e32c1261fe64ae60d993e29d8f33a31eb997a55cfb3ac372d18d19f230a3e419d2ccf92d56b04a8ba8d193ac284e9f22f4d317d1122f59353c22c6cc5ad852cc22d8304f89d6641d65b88b2cd731733e431cbd3ece7)
(br 78
(k 8 12 0x1f4569927585699a15a14e3245a9d6658758d318e748d502cce90c0a2e4b9a6588c917a2e62cce11aa7d85ccd51967b85185bae612a6cc7a58155cd99f62d4538e92f42e6d68a7302659d61c21d24a8c79736b46641a67492aea83ac956043546597a77b2a1963148922c568b532c34cb7069b427485b8cb1a670b2a0816544a87db322e6d69aa7383bc7591f38660cc998a1a663cc19aa68ce70c9605ad0d31ce1ce7b8ef0e7354384e90e72f27592a31e1d639dad0749ce18ac0b522aed09f2be87787795e3ac67ceb1c2ab96b35a69863cef0b73ac7497a1f63bd1f0a71af23e778b59a60b59a68b9d23dc29ceb32c17a698659d20e4af2698bc98e1d614e698c7654e16042d6638d1a9e3ac3e45b83e4b722c22d6b34c3acfb39d85)
(k 9 14 0x7587099634c7f8384a33bc3bd4f06ccc998f30e5b9d63bc64d8718768c5e4d32e6778699ee0a518f1a4c98d9ae6bc9873ac224759c2658674f73548b02fc8f90e1666aae619d31e6a97a0d368d573ec1a633a34caf46c0933dc61c8d9f67c96e12aca829464d77674c797a8d849824cf75cc2b455c498bd254d32dc2c44487f87f97a33cc91a665824cb70d997eb985e90d32d873ac32c1022f4628b132ccd0ad3ac1d6659a6778628c71a60d320434cbd173224cb39c3bc11e7b864a1a658c78408796746494617a7d8e11ce34c17a408e12ccd52d45f4ca91f17d314354355171dece84a8bd2d43545a8cd1a67d85ad9d1ce19d5acd361432c67477835ec29de1ba5e996c98c99873ac23c2bd9d0fb6045acc097a6986459d2ea1d564ccc9af6542f4cb5cc870b99963345a8708ce9de14f3bce934c34ca78b533c15e6a8b70bd34c2d423d9d18a659ee16a2dc659ce23632c314a73ac3a4478dd19a3547386996e7db1e35e0d528d9d0418bf156519de1de2f4cb1833ac32ce705197a7db7617a5ac658b516232c5ccb917a8b88b0e129c2045eb2a1ee5a9a616a758698cb17a3545a9ce1a63025ac39d7f6cc3a5830e95ccfb2cd15)))
(br 138
(k 8 13 0x1c27b8e71de3ac2f4cc828d993557d33a57b325b9ee31c604cb384664146cc8c7374fb061cbd0c7664cb0b11966a9de1822ac6645a8bd32c664d31992cce7061cb702fc6296ec39c2cc85999616e33ac3865b2a5e9d64c8c385a87daae1873446bd8532c18e65b327786a8b297a2ca709ee5c812ac097e3ac68870cbd15e16230e5eb0216f594b534c3ec738cf1d6ab8498b31461266784a9811653025a8e734c64c2fc3ed87166699d65b839839966609f20c732c15ee182c46094610a2642bc9531c5f4c297509f17ecf93ac08e734c53c354b914f1a66286997e33c6146999631cef052996758664c298228c0b1182c09260f92fac0ae6698c09570b339cc73ece9)
(k 9 18 0x146b28224fb07d9466e96e32c3ec3ec17e7d94632c679c21f669aae1123dcd50bc8a71773ed570d132cef18705384996e28d87594ab8cb3ac1d60f738431ceb254324bd2dc0da648738eb07d5e4bd32c2b6699a2023ce71f6274d32dc30e34c4e96e759f2c087f9571ee0b36e43ec6385e885b3e13a63868b7e30ab5922598b9aae2d4e70c705998e1a2488b539cd319930a2546e85a9a62f4f726445c5acc70c73ecc903ec13a62c735acb30b334cb52ae7c828cc718518768c639731af30e5cd9332c126c288515719f24c9d34c2cc614910b755c5182cd8531cfb09d5f4e96041ba366648498bd0e6699830bd1fe6b57318e0b7614628c9275810c09a6ab849839816a3b93e6986497e1924eb021a624ca71961f273b0e75829c649d60b6a166b45e9326142f42f4372c898745d853a4264f706992a2147d97d3240e6738399a233c2ae39c7334c7b9f205e885324192399f27d87c8c918e5a9d6c0b626087b8ef0ef1d6538a7b620ef3259518306e96eb98d31de354fb0ad0bd18722c5395703c9992dd730a532ceb5e4196779a21323446986a44497a1662f2658bc9812f4c93ac0f2324739d633c6886043c8479ce5b85bada699f20cb2e432c32cc9af2648f93bc6a43bcc9354b50af85e9a6d99830c91a6748e70af97f6ccbe8d7b16ed85f8274c93ac27c4e8b934c6a8dd1ceb983065c87cae61aa5b4996c4d10649ba1f67483e4d318e738738d364d4f0c71f634c18e398b999617d60cb99462e6c982758134ce905e9ba7b8699f28b8264dd1d21d21d269b621a22d47c9ce0bf3a422e749961a673b3e07d93e698990c92fc21a7c94e21a658e73ad8730575)))))))))
(br 196
(br 161
(k 9 17 0x3cd992c635e579b23fc39cb59a616e19616532e658b7364ff0ff3ec0fe68b521a26c8bf99659cff05c9a20b511a689fe12a344d32dc3fc6a95e0af35469afa798d59b31ab3fc1fe59aca0b33fd8302e565266354955f42ec8f9b313319668c6aafa16632cff0ff60cf539c0d93fc659d22767d8598d31f62d660c6658747c47d6d17d52c30c5d8d30c332da339c5ecb69ea364d92da5c8b69a6c58d798739a5b59904f9a6be8698d92744cc6896d1912da5c8e90b73656f0f51b211a2e46caca3a4ff02bcf52e42cc95354f3684c10c11e616a39c798698e90952c655c5957b39cc15f4336738699e66c85ecf31b266cb70a30bd92a798ef0a31567a8798689ea6c9fe0f31ce1aa2e455922698c1854afa45c7f81a23a96d191254b90911527f9e61ce7498206a926798cd94b18258cff1ce6cb422ce2fa17d2a45a8c916eab847ade699750b396f3fcc18d316f1b21367f9e65791b028ce90bd11e16a689b27f8ab97b1a35f4e70f512a1522bc26c9716a59cff05caf65b816a7392abe84a9aa79982d799e02cd6b70cd885956b34c5ac609760bb60c6082858335469c6ad7f30e66cb716516647cc18bb5ac58cff364e70609a62f412a34c912e4304cf19f1a66a8738d32d416ecc8d5ade2deb58595d13fcd93cc2cab59de9f85bc0de708c119f35ed1afa9d8be9e60c15fce70e71ea2f418273afa6786087f1e623c3641b2c38d34ed6f1ab13b0f33656f6bc9f8cf2dc18768c306695a135e0b713ad7bcab7a762366799235e0c94fc2dc9d1826c8cb0d794b32452ccb06499e32cb51b217d1f633c9509552cc159432c609ce7f9d60c360c0d51968f956b582fe4f8c395e708ef3361deb59a617d336779831d26789d8ef16534cfb0b90b339a5b4d50d51332e42f4a916a304d305a982354cf1990b35ac2ac5e45996d2e4b7364f31a30c916eb784e9e619233d833ad15)
(br 157
(br 121
(k 8 13 0xaf16630c644d30739a234cc10b30b31ce8a8579821a67b9aa18b34c598699825f413a549963444545a97d0d92cc5bcc13544b0234b968413709d5bda130c17a2de4f97257823daf0e75ac5ad372ccd90b91821823a4688bd172b79870e915f2de60afa1824fd6b34c6f06096a2d635e356afafa5785c8d53162be13a4f982698538af8bd93e6bcb309f166579b21822e425cd532c166608d3344930a71522641325e91e0c1274e91570b797a2548f9222de8a8b7a7e2de2448f9825c8af823c7f30e1d6538d796614260ade106234c127c2345492e1529f88a8972f457cd79665c85986656f2746144f8c2abe60a6e6c859874afa65816f6bcbbb1635eb39822cc3653f08312a2344b8b30c134c23e608b34fcb9344b7)
(k 9 15 0x2cd6f0479a62fa32e9b85db16316c18c298b47cc10bb18b3323062fa8f997197635b32cc47c5d8c8966b1865cbb31a56cd3354e709b85a9aa739f610d19f62cd31c21632ac43419158c6d2ac5e9824dcd90bb17e1692fc930c597e3ecc393728c1f6c293732e346c8ac619f23c5f8d49915bcd3354f704fd6315b19162cd3354ef039cd90b796e7598613739cc104dce7304304cc9d63bda31770b762c614953663ac2de2de39d8523c868fb3046bc5f58565c1ce60860ad23ad6d0ef06a9de6bc7591e1ce86ab63663ac67c5bab6bc9a6ab86081665b8c5ad6b78930af65c17e5485786c8c39525b85b97e9f85b8a90b73642dc912cc2d21223256f2fa4f8c28952dcc142cd30d30bb36460c6996630a34cc117b30c1a61a64a95211534c5993a30a34cc15f4644cbac61664d9b232c1666c986166608d09971c356cd35ac12a488b30d34545d8454d32c636656cb336411f34c45963274c12dce70730479826985f827c519853042dd570b7b22b49a64e8609521825784a8ab95e30a6445bca334c6aa2a7d84796b0be9523545cab6778bc9370bc93e64849a1a16e0d31f56f1790855bcc93066cde504e9a632456cb75dc6cc304bb8ad977274d35f41464e864a6e1825f4b70c316e32c60cbf435a33ace9))
(br 159
(k 9 14 0x386b1871dc311f58d9119160c62cd315b30634cb511f5942ac5b8b30d939c649ee0a117e2bc59cf71feb58435830c1b66bf868cb19366396668d8b6fd6b16e738d9873a163ddab0c59a677863837eb598e2c65d8b739c6985b8b59666c8518cfad66345acd93dd1f3540c142d830cf324b58604eb09bb66599d658cd923e5b85b84f82dd8b60422c1f4b747d0b34c324ef0c12c628c324b30b76acff16b2c61fe28469c614c896eb18b19915acbb0bb8c596e5fc6f05b98e7f8e19811812656b04e98e3048b2cc08d2b6b58be09d1aa31d6b22c18b5dda131a2ee8f8c0ab65b9a6739d23020498c73045e99e0a12ce1fe59aca648bb8648649fec185199e2ee6987f8b768d813ad1b1972de1c33641b257b0631d670af1822cc698d10d131c47ce70af1ee604d90c29b234c644d10d959d655ac1ce2cc8d98216646c2d45996531cd111f35447c47cd52ce2ca68b320c71462d433c8f0c71f5370d7afe60cb596616552c75ace6c9260cf1aad585e9a22ce19e9b9b22ce5b5813fc09939c5fcb30e72f4c70af1ab31c31cbd11f17a2344e982748748bba3e6984b85e9670b947cc10599ce638b53444dcc08329851371f5651813a4366bf9666bc594e1ace2ee5ad1f09bb5e47d6f15f2fe30eb69856acd92dcf3)
(br 165
(br 127
(k 7 11 0x2ceb2856d1f39c47d7d23cc118e7a8f705c97632ce716359cd50b197f31c6584897632c9d0cb185694c11852feb18c947c69c58ccb0c1196bfb560c3146678c7163735813a418e7a9670e6b02748489a28d874874b0219e1825e9a232c2d4316689827a8b3819e4aace316639a2615651a908f14ec5831d8b0be4e833d6559c06b6a42144894ec587a98159cc1364f3)
(k 9 18 0x26e73813a6c8d339c61834cb933c39c67983186639d215e2cc4e831ca91b26082758b26e5e831c6c952688e914f1af166df8b398b167254cf3065c9e60b915269833cd33a51b1cd0d91ce3cdab0e755c8f9aa02847d9867386cc12a3588f2e4e762d571663ecd33040b330447cb939c7599609934c5c85c99e09d0a10cf2e58b0753ec599ce0678993d58b34c6598279869869a367082e8a122a0b334c4f84f8e71e66393a30a132798798d317f30c39d691d60f31fccf0b19cead8fa548ab8cb3026083accf18e2bc2cc678c1056d81304579861852feb189d34ce719719e615570d319e8f92a74865cbf82ece917f6ad8505cb422ccc28bfb5630a60b16738c286393a2cc6acc13d40d09971d256cd3734e719709105cb1660b9a79aae13a2cc4895f47cd55f42ce0cf9cead9d29b861d3709b9b231c68ace798739aa1d219739c8f2ae0d316930a63a9e2f61b255daf06098e759150599c13d56916535ec299e79b162ae53cd49af2b6306cb8d7b0a8d87d87bb060e9604454b4985364f3063abe7586f45b56909d61455b160bf9d23cd8b2cc9b9cee2873813a4dc598d1304a90a92f434c62ccf060b16739722ce62c62cc3a6e316599b2798cb1aa2c67487098346da108f2be3d41c123c62ca11f6ab9ce236236af97f30a7082e4910e716617f39d6325434c3042ccc739c5fc60867db3614af9961a632d17274e905983a49d32c5a8bf98239aab9ce6a85a85c99e0f512a2cce716732c12a12a3d4b962ccb97f34cc10d08cf1664a85c8b31963049d3a461432ee6aae3d46a4c5b566a9e6be9260f719e32ce10f5354384ab9f61772da16d3055f55ceb08aa3e304ab822e3acc16a5813a4c9))
(k 9 17 0x738b785bb16b48698f30f31c22d4614d539d7d0c72fa3555b009d1eacdafa62d5739c3ece917d57c57c39d690e71aabea163dc6bc34c1a6cbaae1aa31c18ec597232c21c7a89d284e75f41a6c5818e4e8ab62c62d0b027d8b5f4f539c9315709d09d62ce71a25b9e66080d93a4e756c7987483dcb53cc58cd92366787a8d193339c6c85ec638b717a364c30e73ece916f2ca2ca39daf0e71b21b2b2b0a3aa1b2b2b427998212e1c27d85d95b1152dc18ec295b3166bc5acc5976609ce1ce7785f95f3ac0e73adb30649d608f119764eb35e33c4ccc130a5b8304c6926614e757c6fc77ad6d183050b28c0c722a749f622a09d70413ac28c286b13323daf284c11f65e4304bc8be99e182ad9d273860868cb39822fa7499e182af9d62b61aa8a8eb3bcc3034446cb51d22365499e6384e9b20cf62c39d7d0c719e31659da16cc2be316cd9a332e59ccf04d0e92545096730a639260d91b23a57f6ac6796f18b345af2ce074b1668dcd6842744684a97f39d852dc30a65d6f5acc10bf9421522d429c4d859585284b3982678c08cf3a42f4d93acf355d37)))))
(br 188
(br 161
(k 8 13 0x15234e10acc96f364f31d239c4ec559a62fa0d93cc850c50f534c6c8be8a99a61735c4d93cc70b625d4364e90749b273846d976c433575594c886c56566c5cc5bb32799725bc2a4ff3643cc6c99ab886691b60c3cc778778699e639ca95f5a133c51c7f84f8b796e33c32cff1b274860cff28e19a2857d71433451cf55d419674858832ce9215991995d473433d7d30e14761dc51835d4a908508d8ff5cca96c438ac38ff365a11470e728ebf8699572ca33d7d13b1322745f4c3aa67783ccb993b1eabeb3e2a616a17a5485c5973657309939cb29feec9d61b23cc30c678cc98b19e798eb60c364385651decd83a466cd09b2798749f60c561ceb4ec18734c9318719e64aa61521726785c9a61f63bc266699e616e758ab8c68f35cccf3143ec26ceb3241dec683158d3ace15f515)
(k 9 17 0x34656cc718b2b66982cdc334637ad38d30698c52758b19b2eeccb0253c9b9d22be0c747c5eaa60c93ac54cc74dc57ccb0c2b023023025b9a618e758758598999d66385999919b3acd3165075b0233d9b54c66996a388a9533cd750d30d096eb7875a1a1e6be865ceb1e6a98e28f30b90d36cccb99238ad98d9b3265865b4215b34c7391516f3acb74ec850afb661a664879afa10d0c954ccb0a99d6d98cf85c9e6bea760e768c3acf307592a6985fb665bb621e63665f4eb0d30d356c8a8b79531a60b534d7d3ac5dc8a8b79d679a764c9750b48a16cc15e56cd91a60af4557d17d3322fa5bccb9a61926cc2ec34c4fb2ebe86996f6849d3ad3b3a40d362ce753c19957cba8afb667584cceb0c31d64c9752b67390b15f33c1b26786cb422e26ccd0a2a1b331d7d1a304eb66af9710c954c54d7d3ace91a12fa13e10a22cd08d09d26384599a5d4cf02dc61b326c8c704596a678cd3acf34dc3166995b0bf2667585fce721604a97e699d6d99a30d333c1decc8e70cca66758665b334669875afa1d6a99960cc9533adb31a31af665770a99d634da70eb18e31669b420f193a70cd35f4e951d570eb0a91d61e67499e1665fcbb85485490a758cbaea0e899ed887d8d33a47ccba8659d2314c19d612a31432ce104c9c2698498fb0b33ac628bf1a3166658759a67493ac087d8a982fd816cccb9d6ab806d3249908515f32cb11c332e5a9d6384689eaa38b28f553d1b))
(br 180
(br 141
(k 8 13 0x31a6fccb862b42316be8beafe7983cd7f2ae32e60d851771fe684a99835ccd50c19f63dc3dd7f0b9966679c232e306302af9f63022ae4f9e632e614cf06498531c6797a32c33d7318130a7f9d232e5dcb7966608e1afe384182759a60e93ec5fceb55c0e92c59132e1d63042bc1a6644952c4d09d24e85fcc89d20bfb524a9d61d262992c082dd912ccbf8f732413a598599d6638a98d5346658e117f13e699eaa38b28f71d23420e919e355575f4f30699e67aa9e1766046385d87aae66a834c678bb9925e8a395f17360c930930d351c51c34cb9aee5b9ea034cb76ecc1191324bfaca7582d66842de59ae6608b53545bc5b997302698cb99e0c534d653cd3f)
(br 171
(k 8 14 0xf30c10c59a61a6cd8cb8cdb0a6a9e6be818534cd5185316684c15f4e71b318b18b34d9b32a2dad199916d65c1aa778698d53cc5f4d79d63a58554c39cc09971af336be8be82fa60b7a6659b07957d33216eb6b3669873b466cd7f0cc8c116b32e6a8dd8738d566d7d2de998cc82dcfb5bda30ef0ef31c698eb0eb30553615470316698c717d615170fb30c679d221a5f451c7057134209d34d7d3a4684c58d9b2e66cb89a170461afa608cc8af99b614d539c15f31c54caf9964e84f8c088f57c5f4e70c918e30c478cf3a4d308f15327418a4789d1536157d18b0ccb8265d7d0cbafaa98beb42324c70cba8e8698275819a5958b24c2fecd99f2ce366c5afa058858982e0afacb8cc97d684f352c0c5684c1027cc5684d9b32316c68a9b0218b3bc62daf5f433ee1870d9b316162609a60eb5f5531b11d23542dec59827986a999316d1b0a1e6b3856d9b34662c6642de798e762cc15b53b)
(br 181
(k 9 15 0xbf5dc1fe3bcf50c11e68f831d1f3a5973021a36c41627799a3d42a4429ce38a7085f838afa3bcd317d2de0ff0753dcab16e1ea434c93641666441eae0afa61469332322d09ce60869831d7f1fe39c7b8c89a6e082ac5f9ee3bc698fb0c8b8661415ed1afa434e771cd50af1960a33fcd90fb30409d2ccd9182738738b796e698324ff2fa17e5f4d3604e951c3165b822cab18331c62cd30c704eb4231d8b2cce70c53fc39c31c869a63fcd90b718b21a698bb09b2ac648e719a7b8c58558519fee384342dd8b3dc5985b9a6b98b99de0c55cc868b318b18b614c8b7e739aa3161765cc63862cb98fa1a14358134c13a43581116599ce1a6778648c098e364ff3a40b99a660b320b72cc5a9b23346382d4b3354614b29915bcf34fc32c748c1062b1a6a86c87b8fb3547485488b314c10e911e698c19aa738699de23e3bcd09e6c58c58c59825f5a30354ef70d5b0c6b3217e1aa698fb0b31aa738ef08b9a61a6738ef3a434c6c8d516614e354c13cd8b0f70d53bcb7ab6d48698e71de3cc60cdf9d20951dee18e09ea6a8698c11ee172304e71de1827987a9aac587b8708d33ec7783428b9ad34c779d21823a46a9e6b7b221c21ce3bc0d9715c11decc8fb3541e638434cb1354e91993041d28f8ef5f437e7b868cc11aa7382dd1f0d36fcf30d33bd8b02c4f71de6a86a9a60d5714d886a982058982c59a6798654d33a56f6153b)
(k 8 17 0x1ceaf8b736618d3065c4d93fc5954f14b5f409b3dc434698b36b4cd97d1361666a5d570c34c70b460c72fa59b0673a8e0ab1a92fa5984994734ce71fe3cd4b0f32be0b36b433660dc37042cc6b4d36bc12e698738b31a660afaa386f4ff1a63dc5f4f30e72cd4b3d43247f8e72e2b985cd771c15c42dce70435d539c778698b32de7aa8e9f9aa2fa16a28e7a9c72e62be5c4bea662fa2fa62a9e6a99608f96e9f89fae25f42becc85884e9bd33237ed2ae27f8af9833240c72cce711f1e6698c191f0e734caf039c7d34ccb5f54b05198331c758b311f32c37a32485a3e69842cd33061a60de31ce10d35f4b339c2c58151ce9))))
(br 140
(k 9 14 0x2be7582be999af3ac77aa62a6a787786055b51c51c7f8e72cc17d32c3153f26418123c5fa8e09d39c5c96f4fcd30b68598d33d47f9926c982b580be9329b982738fb1473bc4dc39d7d0c9137304c5abe5dc067b2e64982a99d6047a9675947316b7abe594bb8c918a9b9675f4eb08f18a738fb304173316af9653ac7d8629471827396ecc87397d16e2a62ea5b9d6b8aae2d62d69985f5850b28eb304de86099e17533d710d90d933c314be96716260b3219e304c08cc9b2c2a6eab8ba85fcc5abe60cb89262ee304758d119e7fa962e23054f3cc60c0e7364b75c40ff37a6c9e66445d4e733c2e6362b7866aeaa98648ff60c2dc1fe5bb621eabaae215264466afa7585f4a99653ac19e738739a62a6758324eb594953041ea6c8e11ce1a23647a8b29832fa739820c139c69a7e0c93fc5bd530c90c93fc1927f96e4297d0b118332575047aa62e67f832c7aaa61967f8e75f41fe6487a99e39d83304eb66543)
(br 192
(br 116
(k 9 17 0x1855ac3047f96b644192758644c75ac304ba9fe3cd370648758f357c7cd716cdc1027d5f704b72d668413e635c115331c65cf35f41ce8a8a995f3ac6fc3cd7d1d6d0854cbe84fb7ecb99ee6a6e6155717d0d32fa2fabab5234e5f5910c946c61cb598b069a363fd7f02dceb17f2cc46caf07d9926098e19267860869c9d2c446cb599269b224a8638af9870d90c11d64e82c5ad18263afe1626b459a36d48b58abb822ae352b5ab6be98a03bc9d31c698274c946d151d61a633c57c7f9661bd5f4eb02cceb31c5f4d30d333d1b62c13a1f65998e46cbb8de8deb16664c38d9a36758274970b73ac62cb323669afee682cd9919b30ea98bab161662f4c71a946c30e4f857c644c71756bcb30eb46db30639629988f8c718b2d65fc3851b16ed49a6157454bf91b0ff35e2c4c168c9d615470704c7055dcd33da12a419755dcd27430c62c33d73734d492a0eb2b63764dccf55cc509bae25dc1ce6095b15f3ad7d1bd3425dca98b8879afa9b99e23618abe966378af9c53062aeb883cd1b68456c57ceb15733d7d10d15f3ac67aea35ebf92623654c3669998d57d850614c71a63167393a33c5d439d7f2cc3acad8cf5f54706398258c364618b89960eb57c58d772e263afe0c71824e8b18d38759964eb0aba9fe0ff46c86831cff1a62fe7593a13e2bc0bb3fc9d43434c7598ae0992a585fc5d4994dc2fec5ae21ab5fda72be26e69c2dd0d6845fcc195f32439c778eb05bafe28c2fe7396663a8e04c93a2f4c71927f8868608d90c69a6314608d927426e644bb15b34cc70549a618e5b8244d32ec2dcd9434e70c898e778cd9910a31b29b8c29a6798518644e7336638264bb364ff5ac33c33c2bc599fe6484e8eb16628cc709f09f2f45cccf18a798d346d3f1972fa0ef5f55b1150d36858b1a7614254628cf98215e196608799b228e684be85dae6644ad9a64e8305bf2b69bad654c3acad834c3655b39d6b4353b)
(br 108
(k 8 13 0x16535e644c718b0d5abe18abb9fea582ddb31c51febb95f13f5c5370a115e45c62a6e1565989d91e3224fc5098e274e70a9a16658738cb27e7f8a385e8c89532e65984fc9d9562cd0d304f70c70c59ce18e39c7fa7e336316a39ee6093701325593739cc11a63853b2dc0b31fe2e2638ab28c314d34fc0a36647fa7e0b34fd373049d9e6b58798bf8bf3ac1d6a998b0eb2dc2dd0d34c578c28f317f2e2758cf6641d6a3827c5b4c93ac79aa62761eaa9b3219f51c39c79a9659cc716718e30a5ac35eb296e68459ccf3cc16e2bcc511e2fc509ce3ad370af93e2dd0d30557)
(k 9 18 0x3ac8a8bea3622a2ae7599628e1155acf309d55ce73145f4315471472d62dc55d3b0f55f4d3051cc75acab8a38ff32c7a86149dad616e2fa4faae628386a3ad655c9dada0c2ad663957254e73043cc9f8594c51c52ca12ae69ce5b43fc9f9ea608b5a2a3bcd103ad1b382e29573844fc5f44fcd1b3e09d67d3b15b23ee197b2664dc2fc4e93f31ce716b0c51820ef5acc3aa63fcbe8ba8ba8c1615a751c2b6bea761823d43fce752c1333463ad9951c7fafe658b594b0a987f9827599627e3166084e97a698b28ff04ea7618e39d3f5acc50c71fe54cb59a27985f8274e11ea6982be384b307a8e117a2fe4e966314d351c16e1eaa39a69f9d60799ea609a28db5201b53f34427e628eb0d13d5d90b58f323662b0a4c86eca39d612632c434478c521c276c293a3d4eb34c6144ed8b18538a629ceab83ad475fc2da6144dca398e4cce75ac2ce614bfa960c5764c2a6e2fe67c75a7e27eb685b5574ecf33040f51a239c75982e089f9a128eb6813a758e7305855d470446cab9c1714e10f713313f31ce709996539cd107a95b166a38714589a12faa386889305e9d67f87f9eaa5aea17d304708f71de9d9962fe316e2831c9ba7e5b82964dc9f982689fe2ee69c7fb425f41829d869831d9f3053f5acf304f9ea32c6787aa96344264614678eb6c4e126e06998e7982be51cf534c254599c275a7e8db525485987b91e1756446447787783e9d62a6b6aeaa393b16d1eaa597f32c0c13d4d31f605a99e27c5b8a9a8e7a8c513a060abe9b9530af982c5b9a0d351c305535b4eb0ec97556c3ad533bd570285156c4384d30ba8d39b16443ec285831af62dd90b315f34da91af56c2cd970c71916cc27cd35fd470d997357c314664b35dc1af6ccc8966a384e9bf2cec1a7e54ceb46cc9)))
(br 116
(k 9 14 0x6cd7f2ae694b986c8a9982c8833da10d0b1a665570cdab6ba85e88faea39d8b2fe1ce738cf62cb9839da756c608e0aae0c30b339cc52b6bf8bf9d6be81cebab162eaad8364738cb2746fcbb860ab6d28eb5fcff52c5ace38638d92fe304e70cb95b2a4548c318a73a2a0a931c628cf3ac33c19e75b42e68de9b215b17b342e6b361cebf8d9862afacb98232e152ca862afa32ad088a91b635d90deb9accaae9b81fe379ce1fe8b85e9860ff39c6c96e35e5bc18a3fccb0c514f2743144a9fe739821665d82548b8b713e47cb798269b421992c634a58cff1661e645cb73642e46c9a608d2e46290d0cb2f63645e9733fcc133c20433c33cc109d32d7d09d2dc1972a4cb3fc19e3e8c316f1fe5b9b275a861731b27984f9d61b231ce707599e23e342b99e62fe85834c608c7684bf9ce1ce3ac699b237858cc70d950c34c34d0b5fc5d4332d596f5fcf317f2e67596e02eca90c52ccd90d92bc22cc139c2ccc706c98d18e22ce734c15e8f9e60e736463860b4a1e6b996eb58304bd16b18273850cc88fa2dcd905e8c131c8b3fd3f)
(br 108
(k 9 15 0x2e4b68c50c73d47f82acb33dd3f3042b6658b70859a69f860c499ce16e24d0b2664ddb30af8b76444996339c2ed730c50b71462fc47a16698b99ee2e67fa7e18b09331463a7e3fc4fcf74dd6b3541d653c18aa5982bf8d484fb2e5bccc85b96f0e9b3260c7fae6b58d58c530614247d6b35447cd596b1fe2d60d6d596ed3a7e798798799957640e73554b0579aa3ad37684664c10609ce3ac7999924c4dd6b06658d19919b3ad7f4dcb755c1d65b8759fe1667985a8cf3d427e7f89f9ce35e5bc2bc2cd991a6678bf8b99fe1fec19991a95bd3f3cc0b54fcff1a134ceb6c412616b2bcb33cc58c5088f85bb4e33cbf84083e926d79667387982cce724c16632a409ced084d8d31912ec578a75ac1a68f8bb1365b87999e0af3ccff4fcd519922e0449a22d4ab1972fe658688b198a739fe0ab1662ece71a6b58322664c5a3e176d19ce5b8234b7062cb7342388b31ea558d09aa1264e8c39735ac27c274bd3fcf30b98e73fceb30543)
(k 9 15 0x5d9aa1ee27e50ce714333cab87391b0f55d4ab9d66084e9c20e7266609570f55d4d11e5173296869573342dc7a8668c510a2e8a183ad7310a47cf3075a8625450c8539c5dc2dd7f55c2ae18e4284a8856c4e70a19d655cd89a67a98214339c3ac5aca19ce42873aae08539c68b62356724d89eab697502d54332c50cbd062d1b52c3d43441a25bafe79a7e11e46c3893f0e72cc2dc7f9732fa75a86166b5b620659ce26e0c7684d13cc4dceb1f414b1974fcc73cc296799a60b534c75a86286659eaba824c6582acc50c531cd308d8c734d6d13f095344a19ea18e50ccf3cc3fc32ea18a1a7e798799ea2ca50c57cf52e654c9ba36196ba9d605fd3f31c4e9e60eb62cbf8d798b5ecc384cc378693147aafaa18698c713350d6b07a8b33cd3739cc16a4a907f865ab62365d45f4cb33c3b2a59432ae5b4d52d427e5d432cf3174a915714335443575334079942254d547c28c1466a8b53cc638cb19e1e631cd33d46ccbe81d47f0a12d4c8862da15b5430a113aba8c887f13319147d435ac5ec9996e7384996b1af2fe382cbafa342b68b71ea2f635ebe97f2da79aae6087991b28616a3340c739c684ef1f4a90c713a0d33cc659432d4f55d4384679750688d319e798174f546c5dccb2d45ac7990a1e666b620890c43dca10b9b62668356a5aee4285d4bb95b1775b4b51e4d507b8d33d450c34c254d12d452ca30469a29f86998e23e999e62965d43fc8f9fe5f4b534234221c7f89d1fd4318e18b50d3314b0b717f24cc72fa1265a9333cc286d09332b6b59ce60b5213f2866987799a1ce2ca10a639e650c999573045942cc850952ca2d655cb69ce0b69ce3a87398a1a6429ea6087999ad8855ccd06089d286d49eaba85b44298255cd5664b9))))))))))
(br 140
(br 174
(br 161
(br 117
(br 169
(k 9 18 0x60c444beb2e19617362c5f5870c11b22d27ab065d8c398323c64434cc11e53247a8cc9baec869b9abe8c4b160f5316beb0e60c5f56965c9f0c518b176316cb867460b2e62867cbb5d5730b997d3d411e7ab2e364d30c139ccf062dab0c5afab2843838afacb82c597189254409ea17d3d58305184a9827a8668a9095304a11b232c32c5d49b2c2b999267b5e03d48f34ccf12e27c2f2d5b0e316738e184fb0e35e61d892d2312312b28618c394e88afa0c31893d48f13e738b48e70cf1ce62dbd18abcb2e0d930c284e70c49ea67b06a7847888867b8632c6c8d48334b11badb98b0cb1ba4c86eb3a0bc94e6598ab98608cb39d97195088afa2fa7382cd7d59433259ae65c5970b9b2e39d8b0429112e6598cf1b239d836bcff0479a616a658cf1fe3326c4bc829ccb166c8844464b225e4c10e1b2e3861825f5bd644d7b12196362648608f5624594ff7346d17d30e6bc5f4b982e4cf6bdad5d4222304d78da2e66bd752ec152648324b32d432a3d4b5152658c897217d11e699822ec9904799e19e352479792e6132cbafa2f2768cb8cb2e67f8bb3156f)
(k 9 14 0x27c29cb90c5b061a69996e08b2d42e416a2e4956258319a2a4cf0c91973164f84e8c9172c49fe1962e45485c89f9666c9ce30630e7389f2fe106678419fe618bf816a69aded385d43d46f11e2cdaf062afa19733d8b1c35bdbf1890c13d459b4e19e214c92e41726197d0182c8afabf8c897d53cb70304c96b4204bb5bc1824446257516f664b923618b2de35eea8de3326bd7d1752fa5bc8892e192a591e67b06152394628589822ea312d38d3afe0b6694244609ea2cd8b088b5ecc97273832cb50fa2d59d0f7765d96a4a9214c49993244882e4539ee6c86e8e71666a4de859972608549792d21b2cc8910e71626098a0ca9bd6cca917218a4885c9821712a4cc8910b9305af5d4ff59435e6782dc5c4b997f39c39cbf9e62e639c9f19e5cb4e0a744416e60aca11e1722226e93e17f32d890c1594f3088b06678df831461a9ec185c99e12a3741324098abf9cebe85d4c918219242832e619ba10666a220c160c3057f6743042746096e166619ce17f39ccb1651a70c1595970cb9ba73826ce760d733fd59))
(br 159
(k 7 13 0x31a0b08fa599b219a364ff0c5ae631a6296e6c8c15842cc2dcd90c896660972182634df95618b2ecd3b067382ac5c9ce678b98889561ad3dcb3182336624d90b339cff07387399d2dcc4b1a5bcd31f6b5831a489ce33c3846e8e73fd59)
(br 138
(k 8 15 0x186b59470b09866c829c4f8b91862ca5b9b22fa1565656b2e4b95ac5caca5b8b2a8e6c8b0859afa6186c98a5786e9650dd54c6a56b17d5645c98217d5646c99232a1531a4d904eafaac8b932cf30b28af2d60ce2bd993646099e38427c19554c5c9922d22f4b2afa2de5b8b78d5afa2fab28b29d15fd471532fa34ebf854d972fab9ab27982dc5bcaf19e17232e16ec5ade1726797f5945fd733cd6b34c1f4594b92b20b55646d1596345acac85c97ab481465a4bda8eca98914760c0fab2afa1872e628cbeb2a28e17abe8faa98b08beaa6b58b48b48c15f5593745cc5b81fccf5945f55928e54ce516f11e09967c9f0d351c15e2d49304095e518674a328428c8f33c0956345a969594b7384f7)
(br 180
(br 115
(k 8 14 0x33a1891749d2c2658399332dc2f45c9110b91621965e8659664e8888852a410acc89716b62cb08b32dcd30be8f311e69834ca913a5b851d6b584af11116e5d851cb5b7e0af3324a8a913a888664ab0853125c8ff147584b71532ca28e594a990ad49b22ca5f40c33fcbd98b3067f96618ab085e8be9ba558be96b27491794de8c48c4966274be8c52e43fc1e61566e9a35f45f5534442ac4e837afa588cb8694cbb16be88bb7e2a63fd83266c49ea1562a64387f9832cc54cb918327434a2fee09ba3157d564c1)
(k 9 15 0x5ab125c4cb3fc15e15e8885659f2d62fa54c4e96b2c423415e4f9eabfb12d29912faac821ca72c4c132c19a15e48b4a19a2bcb31590b5a2234aac99a2bc9d30c1ea658b2986196ca860b126c9fe6e81ba4e8c59532d6599a615e5d85842cd53274588b90b794714ecf8af0a728e5bd6b161314ff0368c50af14e4e9fe2ccd932c2d45c859911024c8f46c444674389892bcb31ea5a8d93fccf38430c6981ecb7334182cd989199594d93ec182be860ad616f5acb70a99621626249d0b73342dca98f515e4f827c4ccb13d42dd5930446c564ff040b3a1962dd952fa549612f4dd03897a32c3045c9ea678655470ff2e262d9b1470cb3fc5caca0ff2deb2b120b92dc6256f0cb3fc3166999e32ab0ad609334c28ccf196a99b216b28c5b8518ac9472d6334b70b59665842cc5b9ea5ab3a2b216eb59535cc2dc2dc59ad6312479b205c99e2ccb5023ccf1665ab3ab29c27b8598a98599fe2e4b51892a61665c8ce8c518354d5930417aca8ac93a2ca54c2dcb115315327437a889655f55916505eafa54d590599fe578558b33d491304dd0468c35ac6fc5c8f56242dec4b2a0f537a6a4ff055b7e35e5b9a95bc2ac5bcb70d13fd8b1912e5651a90b362c274c486298b2ccb91eab88618f51e30b33145ad8b182d4aa66c830c5894e1955acaf088aca4f85489d2dc5f5590912ca2fa245531533d4594b91890b293e5fd7d564c1065d9f17d5bd532fe2ca5785eb164b8548c117a2bc2f423d533d41522e8c1314584314c12e4cf34cf3))
(br 110
(k 9 19 0x26460afa65c5f4af19709d27d7f0f514e25c156beab214ebe9672fe4f8594594a727d6f0ac93e13ebe8a747cd31591825b8c88c12a45943d4caad6564af0b9aa616eb285b9955acd93cc67cbf8ca8d32b2153564c13cccb0b70a90d3364579e646ccf059cbeb3e3f85581fcab19f16c1fd7332c4b99a0c112e5988884b97a6192219a54830c9118d16b30ccd2bc32c608ac86499a2f4c328c54c30d830af654b58b3b126c9fe191594b5834d910d95cd531c92ea31ac4afa2d60d9644b9aa6d88bf8b7866ae6a98608f55f4c48b7aca2ca5cc5cd955ad990bf9964cc304a30628b72758d564f709d0b09892224885785796658d95364264c4afa16607d2acb70b09322dcc31967284cd99062517224578359862cc91304e70c11951465f4609571b2a98bd8bf8e7744b7869b5a1a66097d51c2a633e7f9822742bc6096717a08d6fd1116e6c81568b9823957d6243041895bc5bd7d0ff2facab22a9b6232e1fe70c5f557594595890cb9115cc2e67fade5f5530cb1e634cb78559ce594bea8ecc83cc7b93a334274739820c155c5cc31460afacfaa616e111146214baaf60658f259b3e668644cb84db4a15ec4af632e5f59f2ea609feacb7a0ab2bc2dcf719e152334609fe1762cc33c304af2ace703645f5890d9664e704d95e304f32ac0a3624624b71d12de6259136436439c624c3244c13fd650bb1910519b2304ff595831ad16f16f19a245ad0ce9115bc6cb2a1a6cdb221ad585831570b15857d0ff0c162cbeaca1fe584be9ce0cb1e634d7f1952fab798717f39d9951c0fe166728d9176738cf17d09139c6c86999e7986c8c30f52cc1664b99a7faa60c13cc1e6c49ee1a6a982bc618bb2744885998254c5b9ce0c12cc182be99663432cba832cab1892cc644cd9972bc37e558af16673982bd8136619820c3304739660618b36fd7b2bc9102f4c3304cb94607393ac68578df966bd8a33dcff565af)
(k 9 15 0x1652dc16ea39ee2b2619ca3a21893fc3dc7f972b295336451c6b45cc4baa66881fe2dd893442dc688b52e56507f859972b287faa66c8cb85b8b918654cd12faac9e6197322ac85657b6245655328e3623fd7d04891e564d285f55958c244be8be972186ac93a09922ec49ea2685fcbdaca322c186fd1116537e7f8ab96ec48b0a8e3065ec5ecc49feac8166e18d32442bd7b14732eab8314af4cd7d19ce70e51722f66588f073b165bc2cca316e698ac8a99ea1ea5c8d91ca608594738d923c2e25d59b2fa182b98cb54c1b2658b72e4f702bd732d42d45d5733951b0518628e12f22cd1b0a33d4b511f08b3845e8b31ea668385790e11c416a519ea6c87a9827f85e9651960b50b554d591ea16a3d4b93042a64087a9821825c9a616a578a38bcaca1daa9876afa304a919115328eb785bcc5b8666cc1857ae659c5cc4baf67f82bc7d1713d4b9364f30e10a903e9666c9ce17d14232c479ce5d4e50be8be91e5849515e5d462972172ac8ab39c7298246c2dcb08b909b28e564c11462e68d8658d90d91835bd651ce479ee0459962cc28cf72d4578a90ed14623ccd0e1171095624f53642bcc59827f82a64daae1621ea5c8b098a4882bc499725a8b28c487d2b22e4b53dc3d4648ff1752a6ac8344911892d4b93041f45c81b4c49fe2bc5caca2e2c194718954c26c1ea5c868936b29530b50fa598698f523d8b364f36bccf))))))
(br 155
(br 121
(br 108
(k 7 14 0x18218253cab8b7624ce99e0b730475afed98c299d18b0d162462d81304ff0b30dd0c492a7a8b3304c90c28678dd09d3ad990eb6ac3d43a2c297260411ae892616e6058919260aaeaf9770a719e19e59809b624c133cb08ce9867f87a8cf0fa50aa61ee302594c4b0a5dd6b)
(k 9 17 0x2be7398e2b230ab28675592845ac61461491284614ce8b912a31468ab2ab8312509221f4bd050aa62fab2862b3a2f43d4508499651653d45098122c5c424d592c23c8594af9262851b2d4624a98322a9b5646cba94f5f4312312cc91646cbaaca1dabb82d57523617aceab24898e678678c49532b25acd13dc2742dc2dc5854f27453c29e4eaea6384e95f2cc53ca931407a916c49752c25c8255652ea3d4142ac9712be356a99165a8ce9611712b2126408c0840ab248aea6283b5532fa2eab2832eba8baaae62ae25499e1722de20cf50f523c31c8509326c598ab87a86794255d531753021ea674ed2de26431c5b90ab295214232eab85bca111ece8c48c30a795f284c76049d324eb0c09522ca564b305b98a0ee538428e72cc55c73986759ba2ae0cf55c325813ac688be8b70d7b12645ab0a7b8abc9ce18955c624bab2e6042f58955d7d1813125b8ff1621422cc67826ceb02e86d33ca13d4c9173063aae18155cb76cc0b133d5719930262afa73817249aae3fcd114f1ea2fa488648b70b760557375650cf5dc31c0379792544e9ce2f4c709f0de62afa17d0e72cc6f374688c29af0f5302356c4b165e46284583d4872543d48314e12a4d992678ba9890d119e5e85ccb32ca428f53fd530b79ba18955ccf2eeb585a86d2ea04a97ad79771660bd2556718a24cd119d1162cc6045bcb32544d86282e8c522c368c095732e4a8cb926679d613e2cc2cceb04c9464cc1ac912f42ce5e84cd6718a5baae1672dc5990a6e8ce827c9913a1725585fdab2665b98a1161b42ca5e466d9755c6155f2ee5d424d7f0bd2be5fcbb965674c71332740832e4488870931ccc7037b5630a9996e266558489166294213a09f6ad5f2cce7564c1))
(k 9 17 0x22c344628e157c15ecd9868a8312c0abe30cdd55c26c72ab21763944fcd92b6b59ce3fc2fe18a2fc47872b02cd9651a32e61ba25439c499161bf2e2ce93a13ac4b323366ac565a35d439cb99a30bf30ce557d573ac0bf3245cc5e553112644bcaa6be8498beaa6c499e2dc20c23d5330c063b162b22e4beb2ea9841986678b759430c498c098e18b604bc8bcb465cc5e4c333c2c42c49333626644d892ca30cb757ceb050ab22b2be865c6498613ebe86197918b65c26c5d992142ac99ea99de15e13a2648982f4a130cc71ba0bb186a996219e3325e431c5cb8aaf82be4a98e3157d0a9b022e56524c66c22c604eb1763d4618618c72e55f2dc6f431c09331c15ecb99ebcb7a50833c284c73ac5fcdd674046942275bd3ac5d98a1421864e8dd16505098e4eb3a17333c63af20bb27ca998ac28638508bb4cc32e67aa644c22caf99b2bc66c508cdaca06394247b2e0c72857930daf564e71590b954c2b66e9fe2ca56cc30e51ee678cb85f9161321224ccb130215762c998a1624bb0d92665584785dca1674c31a91fe3129f96632e70c69ccd99d32e64533564e70cf1761c318555ccf62c55819aabab6594c305e99e334b295967418955cac97b33c266ac99a19e6494277ad630206e9fe4c8599891775e4c92fa30a30a2cc5dd9d0933158106e98a6057d744364738624e76bcb915733553584c113f04998a3340d58b14fcb298e4996f5cc5f85ccd59265385085896524cb357c55cc319d0b5182ac8768bd5dc304302ab8ceaee336b9ab27585e4c6866d591da5e83ad8124c5796544c31a4982ca4d98d24c284c13ad7319d05388f55ceb30d5f33c2f45dcb55ac19b5cccf3dd1b))
(br 159
(br 136
(br 127
(k 8 14 0xeb6fcbb13e4183649b1a2498b896b2ac58c8b08313619e7794635e5b86899a1ba4e98e33c33cbd09b14e2ec5e9b21b2688c185ad636fc7588b0c70cf3bca362c304548d11b21b25398b0991a2d796e0eb29c22cdd1a2668d6176039d632ed8b3643166c8c93ac62c2e4bb8a73accd0d90539b23742dcc93ad9d1f40cf3ac1d65a9c21c26682d89d1926cb06176b191e06694e758af19e0eb3126ad5f2ee5b8ab2d6b381831ea565691227398213a5dc60c3d9ce13a5b98e146668b982444a89d6245cd7731c3125a97611a27c62cafaee669c22e6236236bb8bb91e2b65b8c88e72eeafb6608f33af18478cd69c274264dd19a19a3e8a72dd833acb3)
(br 119
(k 6 10 0xb8858cab1463245c8d2172588c59ce69ad60c715673b065dc0a3183284c72ac608739771852c4d351c11663860ad604a9822a45898e518498d32e416b34c8b0b560c8f020d6f18ec1973284cf)
(k 9 15 0x62c2dcc596151ccb96f5dc08f38462cf516f316ce8cf9970b762cb351c9f1470af9c20953658b1753b4b90b99771425a8b899a176332668ac96a768dd0cd14272a360cd6445d5590cd5c46ed5f18b0cc99a69aeeb785dd471773956133c07aafea396e2ac5dc598ba8a12de62c8f059aeeb38668a128c16abb96e6798e1a61661a62be5d8fa6c85c58314f2dcb19770284bb60c69afe6386884898231a304b91630b18fa16b306c89732ccc29726c857cb19771bf60c7b2fe17147c4e8b99665b86094263b321471766083e9b21710bb8fa10a599631f4bb6fc5b9b25c8598b597218d274b734c16eaf8d31712fec18376af8f60be5b966306bb859a8e6382742c6c18b33657102758316658c34cb91c2dfad655b161b207d364b30951ba17e2dc16e59859b162bc7d3649d1620698fa13a2e22e251cd3b226245c4b71f4b3364b9584e717f2e662c0c5ade5cd7166ccf16734e19eb785b86bcc919e3351b0b9664b785089b19e1af2966491e2cc2dcbf62c2a45b8548b724cc75c416e63831cb905c9666cae273b061361425f8b3069853ae68d8cc98e306306bfb4e18744c6dd735846ac5cc5fb06c582fc69b16b796e1130b75cdab0b32cedf8c5ade65c9f1d319b44cc18669a64785c8951465fb163325bc2fc52ccd91ec5b3a08328413ec5972cb8142518b762d7319959c6ad6133d7706ccbbb165996702cdb32dc19d2cccd0cd33d1b19d30ad39a3634674d584f82cc9f6ac35ed596e356538cd98d33d1b5cc31c2cce132219e19e6ec8f04e9853845a4890c4b025a8dd989644b762c19a2848f066a261cc3249309318e5085098b11e4d96e126538bf016d8b23c5385392667a36c186459b04f88f08f6ed8b33c3766745fb1630a674b708f16ec8b0630a645a30b75cd6f57ceb)))
(k 9 18 0x678a2d683749f1815dcc90dd2643bcb10d19b21b2698599ca3027096e0bb98b6cc31c5c5c31b361cb72cc3662e4c596e264d339c04e96658cd90d9314e70bb394166739c233c28c39d630ab17e598c6ae67b8b98c59ce674d30b32c61561567b8ff05199e778f61b21667f8e505199e58cef0e50ab364fb2343fc5588f84e9ea779622e62c47a8d91f66980b11324893ac58488732c67f8b68df89d306c58c095b3fd890d90b1132488698e1adac48c8b02b08598c48e658c5d8629a65c8306cfb4eac9ce60ad60ac97a33660d811d60bd44d772e66781cace9260c5b02729661c2b981da1dab999a1266493e18319d635730c92145bc6496a30462b0618d24c5999a7a8649425b8c185381c58d24d7333ceb1832e65d8c18395811d66797e30630216714ed59af5cc6046bcc1ae6c58d78a711ed99261265998eaf817f0b562c2445a8c16749f3d54703d5475dcb717728e679a65ac1da13e698e151c34c2fcab5ac15e49875966af9f60c70a333ced0d89c20af3856b5cc09d2ccbb04e8af9732cce131d8105a9c21c25d9ea05398e51cc496b2ccdd0a716619d1ab33d73070b02c1926564eb3fd1b))
(br 153
(br 169
(br 121
(k 9 14 0x7509d19d34c2fa5ac22d9d34c39cce98e628ce96b364364c945417a65826c6595217a4e8b109d2e4d30bc9a63dcd116f222284d904551f34c7b8509b26492e2f214e618c708523e23e6590e31613e04e93e43af2b798b2ac648cb9812742444d8c093aac8b947c35e5f58953cd317d1af13e7a85e57d2f48f85e9a23245e4a38c92fa5ac509967785e8f70509926386494e27cd90c73d58b5f49516d65cbba22658c5032d99444c08a78c2afa32d892846242ee8f8a1444b90ef51c12a4e88733a2ea5b4ce84ab0a508508bd087275790a790e62ab22ee69ccb8cb1de18547cce986b59ce60832cc101161fcf52acc118673860847cc130c9f17d19653812e5f59147c1915bc65d7d2ee8f8c50488be26d8b27c5f54f34c5acbe9ee6e8315590a918634c8f0d929e11e65d6f2be538b7862cbc8a13042844796a8898e1793045083645c91e09d3045a8d95e467d8b18b6fc32ca14449f08f18e2e4628c309f32ced08f0f51722a4c718632c34c6598b30462cdd1573157d08f07a91e2e4c7324eb)
(br 136
(k 9 15 0x5bca716608b34430a5c8ab3641564385592223e2ccb909d1725d98219f27c5c8369ea27410ecf9666085995233e558cf972479a6738768598bb39c39ce109d16b39c519ba5f817e338c10b323c509ce61815f614a105c982142614c31852cc8f0bf55ce731c13e47c374c297731c0da0da22cb32f27a85dc8f2f23a83d5795f457ccb94f1971ead788fb3e2fabb90e1660ea8f9721af5645c977284c10b3156274548608b3284e539ccb0931420a131ce70c319c18b1cecf9af19cb31893325bc21d9719715f1ced7b062da3126759167c324668e716634c284c30648cd57ccd94b0c5b3e6993ed391e19b1a75bc2de6384a9852fdaf2da35ecb91e2da5f418ec2b122dacc9421853226642fdb335669d5f05db5e68d6f16f65d790be93e1c20870dd275af39c4f97ec5aae0a15dc61467cd3966af8274b333a53d971975bc57ccb8508cd0cd5dcbe8b167c1a64fade47857d9d1af68ccb84f84fb862eed7ade04e93e668a169d7932ceb)
(k 9 15 0xcd47c5f8d30c8a3e302645a717d322cf9ce041a3e60458c4e9ce618c584db3a699de0c308f08f2fcc916f191159192cf91e2846acd396f5e452d97069afac593e758539ca0c28bb126d797e2da5e4beabe1765f422c4f84fafa6985c8a130d9f39c13e2855909f0b493e09f66d855645899a5ac5ace70cd2d6618508bc8d7b22669920a119b2de63b0a32ebc834c9f1cec5afa77aae0bb356afb3e2bebb84fade1622fdaf3ac564e51ba13e13ebb9a645c6bc6bcbeade7781d6615b357ccf8cfafa2fa6bd7705891e3143aca13b435ebbab27385f855a3e15b1691a95f5971728f8beaee1812fae1847cb3182c8b3e738ad8182ad9ce8f99d0ceb3e69cbea2a0e747d693bd6b0af8c2b3e33e6281eabb91ed782bebb8a3b3ec299728417ed7af2738508d78c0af2af85dade2de65c9f0e73146bc6ac5f59f1856bd7719f65c30ae5ade479d63225ac6bd792fa2d6c28a3852ceb2d261434c8fafa4f87548f1425f4e765cef55ccb)))
(k 9 15 0xac85fd5f22e65875823d7f19d57cc744417f32c9f0a10d4982af98531cf30f316714213e2fe638af3cc31d17156bb8dfb0605999675814259d11179126659d6638618cb05c8d1204768c931c579e6afb3204fafe22257aeec5807d704bc98b274ba9d6316b48738618b90deb065b9d63746bccd9823060c760ce70eb625750758d330cc48df8b4b3e60b66ab85c8dd1ca88b2e73855c609e60e539d1166c3ac6e86e8738b71bd2ea619d688b06be862437460b3679adeac86588a9e622216e30d7f0bf982638604b95d4eb0739ca31267c798c499f39cc11af0649d6798d199618a3d4c10e7375755f55f53cb5816ebb8bf32c302c59991815f4f70b11967786458b1815f4e71691771c2322729f619d274dd17713e658ef0d30265852f2be99662ce709d18e322162cc863af2658d7b1609939c7447393e698e88c596b39c34d9b3bc2dc2745f4b939cbb8bb9920c739cb13ecc155c3644546e91a2c4b5819631d992fad5aee18e172469772d62c4c11691ba09d2c4c10af1995bcbe98b5dd5717d15e5ac55c6e8c162ce71d10d31a2b885b8bf8dd2bc738ef62c3742dc6b4af1826c8479a6b78274970cb1ec6084098539cc7674f30dd16216ebb823d6f16f5dc2de5fcdd62c5993e1852cc1825acb30b934d8b16b30a2d6c59563065e43758b0ceb32bb8ce9793162cc50b0a639ce2ee0d91a6b7ad207d2dc699ba1796645e45b8af5bc2dc63b162e4664a1304f344547))
(br 163
(br 121
(br 96
(k 9 16 0x3788b62c28c4594229c146c59360b10c754cf510e26c8317219e2ae7ab166389b1560ef2648f9720752fa7785c96e31667aee0c7594498cf3142ae4c9de5bc67af219e6284b97747c2fa7786399e1ea5cb16a98b683bc9d244b134c47c2b2458699362ac578a13bc6299612e0a317b2c48b08328d1b47caf06295e5389d0ac98a6583d49d2ca19d595572dc2f4c58c518b15e459561913d448a3e191234af46c0ea57b1612ea983d49d15eb78b79560c66042645795f6442d2c2ad634e1465a59d2d6b68378af62cff0af0af32d612ccdd0cf16e2acc58648b686493a3d448b5a2225c8f616614226cc917aa9831cab0c70da498b704a9ea2de509922f565095234d90ab17a23e2544290e2f24c8628ce8b759447c6295608523e32daf11f5dc990cc2da156bca2222207f444ff2cc444b90871662e499234d106293a31c2742c42f64a94f2742dc49942638b3244166488c5132564ab0698cb274398ab97f5f419e508bf96e2f42f4b131c2f44c9567a82344aaf2156508b32bc1bc244bd0af5b56115f09706b2558b1f62845784a98a0de598e891a0fb0de4983796e4e85fcabb5e316c288fb22584991570955fd592e4e7)
(k 9 17 0x47c970b35a424454c589a22e4cf0cf3142cc21c5c87d33cc922a32c0dd2fa584bd0e731465839d6133d152bc2743143c88b0b117a314911ad444c08796ac5e91b1261165096a2bccf0b315746c4444999e2221268d8b15a4d105882e4852f49d0c897d22c6149d0ceb0219ec8b163164557f6ac2ccaf08b18a2759914f1ab2f56139cc717b0b32f42f5690ce95e1522ccbd3741521fe2bcb30af5ecdd16a6584b8a59522c25784996a6782f45e4a91fc2bd69169274bd9ce7b8b085b8c5afaab84d8b928c67c6391e18e2e45884e8b72f5850bd1722c41628f96e488ab8ab8bd5dcaf0d104e9165ead219d0b51c5a907a96a3245e85a4a92c2628b11724585bc67553162c2838aee5849105caca2c4b71610712a57d33c2c2628b08c925415e518c72643243259d2ca548324cb15e594b50c92c413a3258110a584b908b08b3245b97a8a8bf82dcf507d27448a3e53c2a4cf0a913a1325895e12227561374d305b9a61e45fdab1693dc598678c717162c55d5306ad8b2debb8b791a54db11c46643dccc89d1febf8b3063aae13abf8cc96eb485c8598ce34d1507d0c962c599ba428c28638ff2de30ae68bb96e41859b6e13aaf83a91507d2ccc507a99e33e33cb7966c582f8204cf1f46e85a91a1ee5e85981665eaee2f93a1662044e8ea1715bc5c58b2dc710f518a1532047d0812bc468bb93a508bb8bcaa662c32240b2a153454bb8bbb16b8824599594856741ce4e8598bb95e0af37462c28d992cc5f6fc2ac578b50af2cc614b919e3a8274dd2ca12eb484baee172678bb9665ba2216a3241d4c506295e4a8c71bf2f419e1b9661ab6b4e88d5b2ab7832c9719e1026e8b79665b84b8cf1772dcd31151113a2df85985eaee5b86fd775c4b9584d9))
(br 176
(k 9 15 0x16a1ba738578b905c8de598ff18e6c8ef0bd1ba3645a99e0dd1665f87398e33ce504f8d397f604b59130d293ebb9c21167785886c972739a607f9465984f99e18b3fc28cb33747299a23e33cef744728dd0589f6306322e8916264e71a64e9322cce71ca374694bd5f413e698578be9de648e50d337409f2746f39c5f431cdd1ee39434c5e8b339c996041fe6e87b9ca1b27d8ef1a50ab166df8698b3264e75b41a62cc18e69932738d92e447c1a6779621a65e85895e17734cc9334c10a3322169604f70bf09f33cab9810d19ee579c21ee3ece504f8b13847d8dd34d1b03168993e2ae365773841c25185189f3642ee27cd92cc11e27cd934cf70e13ec2d217a638d960c1b2c5860af2898b485c87d0c535670cc398b27cd918e5982f444b4a3042f4448c1274599a67396e0adb5a0bd0c128dbf16ebb8c2b4ec087799a1de394708c09a7614394708d30d318754cef67430e4589939c132738cf8609ce1ab5f466aeea9b5e47813ed98bbaa6778d90e50c12e4e747c1fea98d319a0992e4609ce1a628cd91c26287f9770ff61c5dc3fd8738447c678af39428c69ad61167396f2cccb)
(br 136
(k 9 17 0x2e4599c216a3b5850cf3941f46942dd9916b2758b09d2ccdd0cd027caf9c22cce11266458b2d4316769793346ea360ed06391e3165193e2c4cd664578c10cd0a10cd2cd8b3940b527c578bf19e8d8b90cf17f2ac66c55af26685dd9b06e93e17723ccf156668bbad6b785889f22c236bb96e23616e478b916509d6446649f37422c5b91213e608b2867aee27ccf966c59a68984988b1422d660cbf8af2ac1f44586f2cc22c5b8b334c6fc1f437966284b90cf18218e13a0bf374c722d130d896e1ca1ba4e88b1822bc1b44e86f31dbb0d95acb307a977304c285b96b2cc679a6c5860823cc722c22cd30274c122c6399635e1822fc67cc59a631c8b2cc2742ccc5979304304cb08f3642cc659a6ea86385e4cb304a154ce717717e2a613a2657731c31c6699e16b196598558c297730662cd39666386395e13232c10e6085bcbd9836449d31c3e8264c10c162cb30bf08b31caf28c116674c587d28c20cab03e88b28c5ad69177564b3334dd0cf04887d19a5189b1966e9b2054aa60c154c9d32c23c3456b07309d31ccb2cc6c9ce7f856ce50c733c0c7264cb13662c21c21cbc8b913ad194605199e39dd560cc11a73322b62ac264b931660821cc11622e5850c2ade6c577060ade56cc591608b23c2d6459562e4cf34cef)
(k 9 17 0xa9828ca98b31ce7b839d1f395b10b7966314d308f8a156c47c7aad24546e834d5b0f51bac89664281fead99123ecf8c0af622ad89322de1ce2debb9a669c5a4c3aa60c3946a98b33fd9d0ef11f2c4594dd0bd3645bca98ff6746a42fa1a6b29225888f972332b69ce2d22c4244589ce2d2699ea60434462cce9a60915f4dd0c889d39c3fccb0e73dc1667f9ba3bc698698bd96539c5ed7d3d5812645dc604f50cb1ee6e8ef0d31eabe8644f5594c93041726c85789d116638e8813a3d4b122d7d153564c118517f2ee0f525d8b44c112132224cdafa2f2c5afe7386384f8b1274dd19e18b0f554c314ac93a16e5c9ce11e177264265133d57d22e1ce6c8dd09923d5313a2de4582f4912f2be8be9362e45dc5e49f3345945897d08f39c5f49f2eec59de609a61a613a0b125cd30e7304b73ec3ec0bcaa64d8cd33cc106ea263ec27ca98c713a2e46e9826994606bc8b0993946283148b3043057954c54cbe8be91e699ce1262e4b786788311526460aa60c7182d18669a654d992fa7785ad7d0c10a12e4664c716b1916ad7d39cb7a2665aae197316638b51ca16a0e131d812845e85a9962bc57cc106395633c11e2fc2cd6513e4c99d099166659c2062afe614ad93e2dc679da16f2ac1a3336bb9695bc31431499316bf93e2fe6384f95e2ee5b9ea69833cb50b32bc13ac0859aca638578162608992cc594a32fc2ee5195319715e598bd0b30a967460aca639ba16633454c17aa998e346264a3374cb0bd8a98428c12ccc7374f50b50a318319154cdd31c152334a316a1465e8cb33ced3fc16a31d771ca30a1ca12e5baee69857c933045dc5e96616e709f62a606e9fe33d7b2cc14b2ee598cf3846896a3620b3374384cf1a2ce8c15a41921776c4d789d38581067b46192384dd0e160c374d1674a33dd1b))))
(br 121
(br 169
(k 8 16 0x13a638dd19f34c32434cbd1721a665c9133c62c18263abe47b124a89714607d34cd915214eba8c133c1a6678c13bc3acc49771975cc6ad9f56435e2e2d5b3a66c5e5890cb61c3441061b247b5667b1635e674c4aca7fb5217519e758ba8b532c33cf719f0f533cd31111fe6c8bb86ad7735ecc8d79ab61cd38bb9af65cc1829cc1abe59bd61865e46accb0cb5645ccc5aca2ee62cb984e8c122abc99231219eac8ef65da91d40b533cc719f05a8c12f46599e16631daf3443044f8cf3741921927a8bc9ab35eab99e11e29c6259767cd322c27c6c8478ba8c116aac8d933c2ea09146c5c9752d4cf196768638438b9192609de50831c7f8ef62cd48ab98b65c60c77c5a4ef62cc38c5b020649de19267b16cbb3a18132e665bb0dea22664cbb622d20c73fc6c9820cb3fceb0758ed57cc399727c454b49dece8192304c70ed204146bb9fece82bee8b3ad899e1d3664cbaaebc8ce98733e35e3bd8b585bf)
(br 172
(k 7 11 0x758ba8f71a6244cf0c519219e6887593a6ac6a4d331c27c594595a930663810e63981284cf30419e3add517930a458458458eb386bc9822fe5dc6ac6ad7f0c15e59d2e60c15dd656a4ff0c298aab8a10a15dc6099e2ee634d10bb99eb98618cd9a6bf85a8d160d1b)
(br 175
(k 8 12 0x2225c85c9a2598dd0b93ac1828d8eb29c24ccb0b51222222ca27c91664549d62226c87a9825c99e0c130a4986c99201f4b362cb933caf069d81304314324c16643066493a1af62c62d7707d04f902d985c8bb94e8885789d325993642e4598c30bab662ce88aee304b49a20a70c514e2e4605752d429ca933c759da638274c316a059c9530cd91a2608618cb3ac5e4ba8c29790d90b93058b6a43048b0d90a73056733c2f2ba8bf975236316594bc9823564eb5219e2ca53812267aeed5ace1693448b31c29c305ab0a733c634dd2bcff)
(k 9 19 0x2f260c32c648d36fc2e45e4c188b0f53023165cb7e5a81163e88f324a933c3ac2d4c72840d915edfb5e598678d131ab48758c119932c16a6798e142302d59837ac1428d8ff5e433ab6827c9d5e41d636468af22f2b69fe16a16abca3632e13ebfb4edf87587798e0b927c2e4d30cf35616a5c84186b10e688a131c59b7e37e0fa37ecb99e57b1635616a8d867b1618e2bc6fcd59970c733c9f665675dc53c53d1b0d30a13ac6898e23c778c48c12366785a9720b315631c6245789f34d8b0a7aea22a2d4166c59b2305890c12844783587d2e4688b36241a2c48c166459cc5aae1822d4b8aea6399e0af5ec5a8499992ea6745d46659d06a450b162bdaf624cf31c19ec09893325c9921a90cf6fc62c62ccf53cd346c0b30be284c711e3122e6d48a79735c45d4c92e4cf69db30cf0c10a93446c86786792a2c4549ea1b219e7a92207592ac089109a428489710795e4316d3967604675692d4c70dd1661813747a982558d78c12e659c0f2244548c09b2678679820d96bc75b12c5859c3e99e62d992e5110ef0ab3742d40793124a96a1225d4b91672a46298e6785d4c709f664eb3b437ac099935e6a4c287a9790a96a436442b323324887a9a93042f4488579822d5d167459c69ceb0a91d6d78678eb5dc6e8bc982ba8352d7af20eb6ccc28dfb5e1a2cdace181122678344cf3046e8eb1811a22e433cf71bf2bcd962d893fd65))))
(br 136
(k 9 18 0x31c9f312708c699a304728c6ada37ece8d7ab65cc2eabbb2e35e1b217978cc70cd1ca0b3334e146c65aee0a15dc5e5bf5c5992c237e5c424c51b5e03d8e52cd1b11e0e16fc31ccd28d7762c33a35e316ceb1a0b55e424d8d66d1b57ccf0c30af9a7037986bfb06332bb98e34e0b393a595992f2af93e06657730e6bcd1af20e531d8b306af8618ab93ecfaa615f3344a823ccd152ba8d30a1304b382546684db163d819a3949360c306ba986478b39a66396133ceb070b3262c5dc2ccb39ba4f865d650d362c5ccbc98b31c384b92c2678639532c265a2e0b998266d650c319ec1808f146b2b366782ac1825198e678eb60d8b0a117237e678306df946c5aee306b08cb869ad225c0d35a462d776fcc10e52841965886093e0bb55c65992196619d6a99de0bf8c594659cc704dafe13a1f44f99a09f334b2a3e2b64596730c57cad8acafe659ba2b60932d46c8a333c5782ec9d32c32c6e8cf33429c28ccf18b374b398e7085fc32d772b66885e8b29825dccf3bc664c38c109d06b304c394609930d7f0bcaa66fc3044785188f69c31d7f60c5f0cf0c132c3246091e3a813ebc97f29cad854b06669673acff)
(k 9 16 0x1a61992ee648b959419a77819a5d9de678cb8931790a1324cf3ad530316cc9a3181594668b93ac931f6af80bb17530ca1197334ef54c0cf1de27d9754c19e2f2dfaa6639d6ac83accf22e1b145d990eb57c0b56accf18735e7785d8cf0eb57c3ad875e48faa617733cad8ed15f2a6624ac8b9aca334dd0679de335790d795931257d791d56042b2bc99a2e6b29d67f86782859918a8b95f18e1591151753049f2ee1595d4cf1927791315f09f3bc304478af9752846299e75aa6ab9961890e10c53b41c2395795cd532b21bf3b43127695919d2b270942bb8728334634e524c284bc8e15659d1ba0cd0cb2d59d3b55f33c3064f8c7065d773b4c18e130cfb1530b50b49260933845c96a325650d79735dcc1ab2679ee1655a433a628a95945955337428c9718956c264c131c0bd57c579821853056530c2a6594dd16a658146549ba2d4cf0518c3374b895933430cac86eaa668851829cb51466785a84599e6581ec4d8a718613629ca333c30ab29892a66e8bf8cd2cebb8b3ab66384b86599e5d9da7fa360c10cd19246ccf1de06199a778e10c13746fceb3fc2f2b987fb0e324cb54d61))))))))
(br 114
(br 192
(k 9 17 0x11b2a623631c8895326411eda9795d446d951b50fb2ce1d64c95a18654c9faea04c98e8d84c99611e88b0af6832a889752d65984459559cdd05a8b70eb17932c68c39ca9af2ab95a3757517944425456c6d4c1a9e9b9956bc306a791b7044dd6711b3ecad0a9863a224dc8d83cba2568c15e455c6097a16659cdd594142ba8c1615bd17914714754cc726e2f227476a362be8881f6a3b466fc274132e891abcac20b0a962964eb46346a9860cc34dc30c69ccda6ebcaea0b54dc1de4dd796156b17536a0a3b0afc9f1412b0b2ace8ce8a38a39572dc65a2e2c232c6754765416e46c65a8ed188d873911236caa6e1d655c30468c69a3655d473ec64c64c39c55cc319e3e8d36bc3ca8d9a3284b38fb53d7d0cb1e51d6375111725f42be889a752c3e4196bc8659667382b59509d15a265791727582b5791967785b9f60bc9968b86599ea5ac21ee3ecd1a362be19e3ed1b11b68c39c2fd1b5ac29c244cdb2a344344e73465ad114fc2c25e4cb16e2be8da9e14f3467585e4eb1ba33ce70b51221321932ccd139c0b3374569ce6185e4d119e77a2204caae2fe9d98613212213a5c986166689ce33cb705099e34415a759863dd1b4dd8d)
(br 210
(br 96
(k 8 14 0x2961573ed470fb4ecb38b791b5e40c739c0c21b5bd2ac33a2899eb286396f2c250c1ce67a6eba8a594717933c7c8e7276b6833a28855d372bd651611f2ba85e54b15e5d56d30cad0ab16b17b2ae5b8ab3ed771772c2bc9171ec3ec558b70fb5ac8b8cf1d67c8758c296d5848d9862ae1b4d5334584ab88b8ab9f69d809355cc751d790595575e53702b4cd0da7d8569ce1ce758cf50c0ad55cba9ce19a6a81d6a19792b4c353d7d04c8a11611327d91713727eb5836af2c282de584996743bc9107db3a4485a8911341b4ad59420c5786d0a1a2e30a7d93214326eab8a398ebc873a9ebe8618a11671cea7831d772aebc89f8d55ac1365e46d16a1aa2966193218e489f6b697a1ce1ce53c1667b956b08739574dc1acc714f3acdd)
(br 72
(k 8 15 0xce9ce3dc4eceb0e70e75acb3061a767d89d94722e3ac6787593730c1a6a38759854dca79ce0cf45c2fc638450fa6bd3730c4989b1a6738454c31425dcef02fce74dc2fa73a9e26e1674dcc333c9d9d631a18eb689d94758428e99ade29e5857514729ebe9f656aae16e31a5682ccd31ba0a79ce2bc7598629e29e579a6568b294f2ea2bcb7073aea67afa117156698b719a1153ec4eceb30c2b4cf19d0759863757d0d30c33758d0ab2d62ccba99e73ac2a18a391727e17a17a558c708f30cef0b0a861562ca338a791e2ea52cc32d615e5d47b44c28447823d3730cef33c4cc9f8ce8ad0cf186c684c8b33753718d1ba5b44eac216633c30d4314353c6eafa738a785cd9517d53d6118d13b29ebe93a27633d6f17d27e16ec19770cf52cc73ad11)
(br 60
(k 9 15 0xb98b99d64ec5aca78c727e73851cc704eceb30cbb9de12e30cd314f13730c5d8d11a6738b285dd6f3ec584e71d653cb706998e51c0a13acad17339d3733d5716119d2743bcb08cf2b46745694227659830d4b15751c8f13b2c2b5869c45d6152c73aea6589f811eab9a62ee65a8e15a55c2b59d0ad594d085a8ad19629653ca15d4cf1570cf52c659868d8a38a78ab96e4fc9d9f615b2b45b4b082856d5ad3f2fa6741669b94f23ce70a119a29e32cb58b59ce5699e17515a738cb2765ac2b4678b555c13a5a855d752b499b3a17532cb58cf14f2aca13bcd5076aee0c752c2c2a595a678b2a9e08f2c2a59861869d89bb1a3b54b6dc3b53f1651aaa7850aea07b5d4b533c33c33cc751c2fa6796730d1314b1652ee69a2e156354b68478558d5284ad0cf1d6618758cf5f434c568cb186bb9de059b1a5d499b3a18d4dd7911e2daa785acb34fc19e9b8569aa50833c6ea6ebe9ce8887b82747d9860ad30c5c8d139c2e4594eb32c5acbb8ca9d622e3accaafa47b1e18632c698e705c9ce31e5b861b0675813a73afa6ea9e0c69aa73a7e19d63c2eace98d584382568a15f42b4d533d43)
(br 48
(k 9 14 0x18f53cda850a6e236a18c48c35e57511b14f6d4b7859cc34dc4dd795945840d54cca1b1e4457533415a8d88d8fb35463cb7aea16f2b51104ecad3edb50ad14a265615b455c5951b1af444c28c2b122ee284e08fb2daba88da8676846d4314319ab08584ad236334fb0d50bbaae32c739432b43ad114cc312b78b79aa2ae1ce5dd114dc2b44089d5843346aa865784a84a8888d5089584450b926e46cb08d50d48a95a161275852658d0a58b2a8eab8a394f27e888b2856ada222ba82045e4cf2b4668b70c328e52aaeda8a393b26611eda8a18bb2bc5d47d2b45ac99b3a738634ad13f67433ca144c34ece9135b42d6c684cada5d45d4cd3ecd518d0ad2ee08914267b1a88856aea2ae3acb70ad1331dece8226cead6c69aa9b8618bf17726ec794f050aea50ccf0c305aaea5b4bc99ea58635114fc2ee5e56506a9f6b69851856745b469932a3a3618f2ea04530c6a8cb15eb58d52045ac990e75e58d2b41aa30c7cb1a4e8c699a1aa2944c89fb3ab6ac2fc8738b906d0af2d4d507395a4c86a89f8fb14219e355616356b05ac7795e0fa3bca113339c4fcfb35575063ccf2851b09913b5acc4815a4caf2b0839d335d4cb0cb11b33c7389f89fac233cbbb1a18d39cd511b18d5859d0cb073a665ec14a9997b63ccfaee3e453c63439d3363ceb17b2ea67afaa1823c509da334284a1844943132ce8b597b58419e36af2c69850eb0a79d6a18ba99e6157d445c9)
(k 9 13 0xaf112654322ca95a0812b5790b527407395abcaca3e8594bbb5e46cad36a615751853ec6145d4a15e446d433b40d24e88910a2b43e99a1122ea2ae6aade0a15bd111ab0fb51c31d4b46c5ac346bb9851027dac2b685789b96159c39c7d2866e833c739aa0d533c6eaae0e7354ab9322dec48c2967185284274b31323751119522e3bc6bce70e75e56113b0f955cb09f61f68d8598354e74fc5acdd0af33d43634296ba99d050ad616a5d45ac77a66ce8b69753ecd50c697939c7d8a79d61d65a8478c699d5e4cb5840cf63ca10fb18e33cbd14b32d1b0e71aa16a2bccf1aa39c3accb2b48105783e9ceea97233a1664fce70e73ac6e9321ce33ca150c0a16146d0bd0bd284b50769124e8ce8ea0ef2f44e8dd204374951771de3ac7393288853c7d98e2da5a85c8be8af17d39cad05bb1ab0a861435cc0fa5b5a12f51b16b040af2b0899aea31216ebb8cf18615a73a86658b58ef13339cba899afa09fad6738ef5b42bc6893367428e4fcbd1425d4584ba94339c6353b3ecd50bd2ee39c4a89d1ba1852cc23cef0ad16673912345110c5c9)))))
(br 138
(k 9 15 0x36aba8ec8a1b22286b0b1a2cabc86f51b2c2ca95a11b2c217e2b4d5224354c6942668c683edb95d56d1330993742b45c8e88e895a6a5e90b08b3b8a568658c3374992f2c68e884cdd1354ba84cb52b68214a19962ae1ce9989d35455cba95ade8b68679651962842b4659651ceb08ec9d119a15a4c8a13558d02b5573426a8274569aabab7afc8f22fa264372705570cf46c19e30d7d1baa1aea2c216330c6132a14333c50cc346c236568a1b125d439c7dac25b85bc8d9430c7584ad1ba4cb1a488999431aa55c584c28990991ceba9ba0bca3656856ac22e416c999aa0b71ce30cad1613746a932c68439426a96b5848d95a27666850cad0d78fb615b963c276e29d519a285790d52ae39cfb1335e49d95a16e33c57a86da863cc6aeaee85686a85696f55c2b51b63463589039d7913a32633c19e6a9422dd8f2b42a66599abab7a3082b51b0c72d64ccd50b962439c54d8f5d41327dac21aa093354619f61f64c96715318ebcaaeb6809955cad0c70e71f6b096e19533c2dcfb18618e4ca36c68a19ba0c32dc3ed575b4917844fc186779330ef5ac2b42856b39c13b142b6afe1325858d16d5ac52d752fa7d9aa19e3545ec53d8d2fa5e863ae68d8ba88f2d62ea5aca126616d284598be98d1e4990590f22a652ca1276bc99616e2bc5d4f709d9f6c685b82b57533c9d9953ac3546585dccb2dc7b8cf15ebea86e4826499afa18658cad17508f3bc2eada8daaae2b42c630b0a30a9d9f6668739ba14f0e74cca104ccb7186c79f62ea26499966b68dc97536a5f431c39c11e73aae31d532365f5bd5e4c1)
(br 198
(br 72
(k 8 15 0xe70c30539727d8d34ec58463a960a10eb2fe5ad9d39c77a6e0e74dc26e619d624c6999e186186598d31ee030d3755c8f0c32cc509d60af9d66153b3ecb709f96e13a758b315a0eb26430cbb95a0c3156569babe85acd31d60f72f4739ba0b73ac0af6fdaf39cc358417515e56ac267a8614e50cc297726e29ccf13716655829ccf2bc2ccb50bba6e34cbd17e16b4dcc318e898a18caac22fc50c655612dc4ed6f14b31c52c4794333ceb06e93a11e2ee598c719e1af585432b433ca10a14fce7031c67a7ece94b0678ab23d370cf284ef44431c34650850b3a678594c30c31662265099e9b8679a619e7b844c4799e34c61a9e08f05dcad3b45a942678c716630d4b0f71a633d430c317750c2f53f3ed1b)
(br 60
(k 8 16 0x1ce63d750bf979061aae2f22cccf2b4b298e18e6586188ba22186658ab0cb57c11a5a8ad33d610478674ed28432c56977142bc8bc966678fb46c33c508b30c33bc7d9aaa5815a2cd1b05989b2b4594a116a8895733c5b88d856a2211e59c6797955c224ab9de61af223cf916e4e8d11722f2374c70c333c2f26197616e1792b45c986b086e86199e34433ca14442be888cf2cc2ac2b4b59332cc5b8bb1726a9ce9b8674cf1ce16e2ce67867aee39c39d6b444444778214ce966344a78499f62dce73553f0b71960b71fcaf9861960ad5857913f2cce70b32f2698b38e745c35419ab08d52dcfb02b4bb1a62f265b5e5f44459b0569d62f2888d530cef4ec11e7d8659ee2fa17613a619ba7387396615a2cc5d8d316e3dd3f0b08d5236ba99e13f5dc5dc2758f0b7306479862fa9d860c63cc35841d94cc274c363c725755f4e70bc97d5d4cf3ad43)
(br 48
(k 9 15 0xcf2ee3e470aae2ea584cb23626433c19e9ba222de65875a362266a94216e22ea58c78d54cc1d66186a9ce22667a6e1aa1135d499a6e222f2899b0a2268d9421b52de4dd572c246d796bc26e8989b8afa764cceb59c234998cd14b0d31869d93f2b430a9d96e46cfb030cfb5dc0af4fcd52c27389d8274992dc132b09ce7585d57933d431772ea2dc56aae7d85a85a9321aa56b3a0cd354ce91128453c67591274bc86745e5c53b2d78738d79aa9f819e32c8d15acea96b08ce96129e2c222239cd54fddf1610f917553c6753f23c5ac2b55716e7d8b0af2da82dcc31421566a8112888a133d130e70ad11e55844986284ef06196e75a6e0d796e75839cd54fc584bc99ea1861823c354a12f2678c344c52cbc9a63ec3065dcb719ea1a36fc85f47da862266a846c6a99e5085844797711b2854b0619d633d4332c4dc2ecd527e0b915e6a89d09d18f5dc67afa27e33c33d7d1bf6bd6150ce707d9aa2843549909d142659434ec0ca4e8758cf11e17933d3708f4fcad08f08f26e5691209d6746a839d372b41ec6a8e72eef297930a50819ebe9ce1ce33c4ccb73ac39ca150c0b734d770479d63bcc313f39c99445c9)
(k 9 18 0x39cb914f2041422b4cf14b142cea3616e30c624be8568b9584e733a15e9d8ce942a1846c64cdfac2a58b0a7605d8e72b48903f8af6fc9d0892c2368a150ccb0fb0fb2044e85a94232c19e14257a2652c998fb63ca185084a95f3ed3b0fb2864cce73542f21ce8b8738eb4cc39c8b96e5685397a1372865dcad2d411ece833ceb50c2f436966448d14443dc678b70b31f66a84c95e0fb3543b46a99e5081425e4cf1795dd4b32c32c30c5dcfb1ee57a860fb354a78284eaafa19ee184c9af58415a4c89d355430990b32d66aa6e738e186582ecb739d610bf9f66a86ea869d8a185e89d1122851306d0a12746e84e8ed224e709f9ce4c8c2850b5e13733c9fb3a08133d793bd111431431a69f95b09f9f6598a19ba0fb4ec4ec3553f63c59d3709ba364443ecd52240ad4fc1ee39cad4dc8912a59839c679aa5089f8cf50d9509f8f914333c2b4fb2045c8204ad25435477aca33c9d8cb15e5691103913432c889432343ec478cb26650c5797a4485b8cf15f19e5e9425a84dc50b5e11b26e5099e3ec46d433b439c9b89b9171ee39d5b0739aa1ce63a7e09b39cdd09f94326e73873a665984ecb30e718e9f9f64c826e50840a86678991431324ec739663e57978449))))
(k 9 16 0x3bc2ad9b1b963c30444465b72ce86e5a70c107799adcb1ebc85e45094ac28569856742ccdd39c19d23ce70cb0b30ad5e4e71865f9d60ad19d5e43b58531e659ded7839ccb0c99ce60c32d536d430c2b4e716e375a753c66c615af0e76745b54f35437265818eab8cb294eb15645c5bade0dd6a418e7395731e1aa7d8dd53cceafa1a72ee34e61830db52f2568c115f32c23c608ad33cc716d1de6745b4af9f66a8b68608cb18f5946ab3ab08af8439a329e5e46399e1f6aba3616619ec786bccb019e5691e758f763d790c9a2233ac7833ca155c68c63d3302b5af21c558c319e31eabaf2659dea9a960d533c778fb046ccf63c63c7d9aa5085696d182584e719d0ed6242dd771aa2c2284e70e72cd114fc63c30cb72ee2aea98618a99426782ee5682847b2d4cf1aa1aa54cbb98e30d130569770a508f2b4c130c304654d52d65582d5111822a6354ad33cef0678b2956609ee2ae23c26452b3a2845986382dc790af16e2cc993741866e8b333a4e8d1142888cd98f1ba31e67867bc233adc8ceac22ccad14f0d794f2b42ccd16f40f222533674d50ad33a2845984cc6b374c107595a19e19e5685698e768639570c33acb70eb18660af273a6e26618615a5b8e73ec63c63cc3065b1e66ccf2ee8d87b8658ad2f230ceb14f19529e5e58f39d530bc8dcb2aceac20c33ac698bb9a31933566e439da333e2eecb95a6a45fcc799f676110eb0eb29e739610eb6e4674bf98f5ddc90cb0e49ce34c659326e8568eb1ce0a79ce618c79963dc611326082f67399563c11e769d6304cf5f543)))))
(br 180
(br 96
(k 9 16 0x19e1b51aaf48b52f415a6846288d3fc5cc2b59154c1e69dade11a6a9a20bd1ce354fb0f90b52f54f03ccb370455cbf9431aa10ace97a234d16f450c37e7f94319d354d103559d50d6b29e6e8ab8ab9de0f31ce8f873a2e1aa7d80ef34c758e754c1de5e9aaab9114cdbd0cd1aa1ce70c8d8354449dea997a0c532ecd9de3ad8f37e9996b13318a79aa616a7f91b2759d04e81934cc6296b6749d54c13a99b6a355e9375850738d53ec4cd1111b2fe1f61f6d0aae444236d097f36a3559d3443fc7d9332cc3ec2682d4568cd3ecd18d56743ec8f95753cf90d511f0f34ccb529e1671aad089991e6886896610a2d46685a9aa344fb2f56d06ab7a3740eea6639c9d6743ed6d1bac2866863d53674b69f22da19a2d66e86ea867f864dc13525b4ceaa62da54cd534575197039c79b82628758dd1f23dc65ce73520d53cc7584e9cee0a86a785d5431de8b8738c50c54eca18cd0bd12a6a9f631e30ace8a786bc9b66ccb99d1970a98e76bcdf9976f58555c53d930e0a9eba85e863ce71ba3cd8544466cd1997352675434cd7d)
(br 102
(k 8 12 0x222c28c33fc2862c6234cb14330c50d753fcd10529962dcf7024446a227f81a250ccb3fc5ac8b9851962ccff15668a2231d8d0e08f92b455d9d1964457d3842de7c8b7133322a983154f32c5cca993b065ae2bea8614b27ec69754444ccbe8a9aea08f4cc6382d4ff4fd11614eb16b1a36145c59518d30a7d9aa14b54c1335d55323c5f42eebe88f0f92e4ad0f913b674bbade06989d4cd9d15aa9aae0ceafe3e827c6158f4cc8f0bd2667d87d8caaa653c9faea0fb6356b354ef)
(k 9 15 0x2a63e43e84ccd57a454ddd061afe28e54c54d8f0d51bacd9a322eab91b0a9a661aaa78dd5d5bd14311b61450cc2ad636a0d31ee1aa738699e6c283cd853ad532de998374cb1a631d176745bc4cc618ad3ac31ce70ff30a3e4b916f2d64448d8b8a867087991b1ce5e8f489d8f95bcdd1331332aea7839d3f0e74ec618a1a662d6386754e716763d4f34cd56341e63548b8a78bf9aa674d351c19351c51cf30569ce2f59719747c8b9a6175314708dd3dc75a860cf94f3ac57a860d1a864d99f30a699861a63363cd6714f34cad0709a6ceaae64c39c2f4f36240cb53c704f31d6628dd5d439c6e8e14443e4384f70d30b71a6628408f732c578bb39c704dd1d6a1877859c18a79b2e6155733a1e6c78bba266985d54f1972ee69985176739aa99afabfa3ed199f32e1f20c268b1229ec099102ddc1594688f96940f27cb2a1aa3cc6897a236222678408893558511b2865ace1704704d50d314b0ff50cf7344468778a991b286698778af354bd0f90f3344c50e10f354c1c2a3a361534cc469aa1a63dc54cef2f5850d123632e6a85ddc113a32eb88f96d4614a1aa6bab3a1e60a19a679b3a3ec3ccce9433cc7d9aa27e33c33cce91e3ecd534cef1ee13a75b6a0ef1d6888cb1e66741de9f9aa1933bc798eb4ed6f0e11ee3cc9d8568519c2a1850d713acff06299d0d150c50c166a199e568c7a9e22223e628af31e9f9c21f65fcf31433ad1b63432c4fc5785d4224bd674d3354758674d308f1892246797a14b69446cbfb1e68831cfb1a62bc34cc791e59cd50d12ccf35b4b516f04ed6f34cbd14b46c2fe5e8699330e117aa1b123141ce62aeabe84e8204af2e20b327462afa10246c6389d9a60d320444afa5e9e62c65d4c69de0fb4ec4cc2ea62a9ebe9ce6a85f4ba93a09d5f44cc5acc532ac29aa2b4312c28ad25454c638a99ee5f43ccd52f4dd0b50b913b354f95b515)))
(br 186
(br 96
(k 9 15 0xa19330cf31c7faf25f4ad034d335f49d0cf14f18f5e49f334eb0ff2a64ccbe8658cf15327c7f99a778bc8326638eb3140f21844898a998999323ed7d39c2bc6681e57d734629aa13f2864c84dd972862fa54c8f94326533374354758e71af6a434c3ccd50d539d6d0738d55b53f05289f1aa30cef1d6668274599324fcdd09d055d53334b0854c4ccab93e6693a778e68508ab9f6b6979011ec7af2a98ff2c2ce9d61861e6998799f66a89999d0a9b02e69baa58458b58c533a4c8b5877a663749d02bc30ca14ccb59de3dc7599a0669de4eaf29bb0a1a71fea58e70ff4fc296bc99d54c27c1867791633a3a879b261af326a98b928618e9f83159311e2cd3739cad0f31ce1f6369aa15327c23ea993730ccd0a7aa63da326a9a865bc5ad3714b0b339cc70f314339cd5374d10a198a17967447c598ef3542664289327e266be9a633a28633a9998a7393a1865841dea98b93441d6bc99d2de584cf0a794354c4fd9d39c286e687399ebe95a0a10a99425e55752cceada04e9de29e3bc8f17224d570a99868f8af0b92a6428d5334f9)
(br 138
(k 7 14 0x738f30da354e71723257d0da95a18a3257d5c45f4738d30be9e634cd53e41e67383ccc534c3ccc915b2da6a83cdc11f256aa60ca93ea98c30bcaa66155704f8c332c0f2a996b354ef3340d7b0a658c29e6a99ba1f21f2648b68579de3ecd5077ada31585030ccb54c2a64f8c33bc14261953354cd06aa6653cdd0ad077b1a6a83098d3357152c056ae2738ef0e75ac7d98f3553f0648c51a12f2142e099a758998569a66a86a95337543)
(br 90
(k 9 15 0xbc9a22ee32cad052cc72943e4ad3348885699d0cf4fc2a64b8568da33cc298e0a16147cada2ee25c7c825d3323c50b0aa98cf0a153c2bc30ca119d14249a6e23e9f99a6a9de0c70d3224354b314b102344a199e1aa3dc679f2568bb8b31f219d3e4d32741966154b1573e56d3cc2844dc29e368856f4c91020f208152ca1953675c115712646c2048d89333c5c9613e41e428646c9b8c1ac261899aee54d710d1a7e30ca985ba6e09f445336145bc2f2aba3610a5c9f2668c2824cc914332cad1791922867c9336749d17327e266c2ada758224594796d4c08c50f30b709f3cd570bb8c313e67a221160f6758cd2843cc2242fceb34c9ba660cd3fc33c65b4e4dc18a6586594247d53067aae47c658a146d4b050875a224f9894fd85063ccb19b0cd99663d530cb69c17267a36a585e47da96c4867844ccf4453718f0a74453f615d519d1d5124e688db0a11232c9d0cb0d315731d770a199a3523357727c4dca189b8b92866d59b33c3fc22c66a962229b85298e618c998554c790c998e32c5bc3255334d815c4ed)
(k 9 16 0x2ee34c47c659fe768d11f204994e17e518ad171284579aa16152c52d5b2ee659de1531fe768c29f60e0aa6c28674cb5c42aeb89792b4ef0bc8a99da30ccb1372dc54d110ad1b454c998a19332a661850ca9986a78678b70ad30ca9aae35e2cd115c4eb02b5cd3ac1aa569de7c8778658dd2b4d10aba364446587db0a14230a30a508a532c1f4cf15e508cb5c413e1866aae2569de37454c0bca6665aa62dd8530a769531f6336ca94f0b09966748898655d9b222286658ce94327c3b499aee196a9b9ab89d6143374779a211b16e758ef0ad354f97e47908f9570509d6a9a860759af2eec7aa665850a2215a6a83ac46ced5dc4dc3ac9ba36cd830d3735418f3ac6bc529de3553354d850b9a36354f913f01267caae569de1fe6e8bb8ef2a63dca5345c90d5077942294a583bc3fc2f2a5aa6759961d68db1e14232cd51531da2d66a86bd531aa99a3e1721da50a22c2bc21da13f2a61866e9fe2367db0a3dc1774fc9b9da54c6184f8b74cc4cc768da7583b4ff0c33ec7b9a21a2778a986ea8618f55d1b3e491))))
(br 138
(br 190
(k 8 11 0x132a998932c39ce48fb354264325891ba354699e613635464c61557302798dd02554f15ec989d2f4628d51b930a638dd55ce7304176354609ce3ac3ec698578d3654608738d35e4f34ec38429e30439d3364c31c30593354f30c15fc3547384c85b42bd850a131dc9355330cd09b09d196738738f3355331ba60aae1a60e76bcbd0d33ec7c8b9aae3aa655935854709109131a7984c86692219aea98d3ac634186ab93b196758759e61e66a8e09bae481aabd8cf3cc698f730543)
(k 9 16 0xc31471330fb65d5735430cc15e47d9811774fd610d55acef0a108f2d426452c5ed3b305cd0c3266638b595e33c51c65d4b0bbb12999a6798305330609aa2ae0cb55c6aa665ad5309127e30561734e708d9ee18632c18613e99982ab87d8c32c21474cc61aae6a96b3bc584eb3341e66a84cce75ac26679869ad6a98598c5584dd0a39de1deb591b28613f3bc75ac2064d711933e4f32fe569430c96240f32b4f911b5c415a7cb921473bd85355bd02d6779aa2f67991b724264568799ce16e3cd610993bd8102bc9fac2738cd244bd0a315e31ca985eade13f615611852c2c09baca82f652cb798227653d813cc2c2608d53bc584e70b7a9e1615ed6b3026e869495195031caf3045ac910c15e45ed957342c2e693b604bd2b43246047397a17ac48a782364197a698a99ce608578bd354306604bfa9e6eb7ab285c4e716f05e9ce375933ccd38578b7aae6a86385fcef1f66a816a6a8bc8f733d8f2beb08d58bf8cf2bc7b85e9a6374f30679ee2fe798d346d4b017a698bb5ace708fad67797f05d9ce5acfb0f706991f29eb09ce5b91b4fc17a374346578d9ad62d6699aa798799d61162ec7d9ce9d85e8e10d30c33ac7b9ba3554363446cb08578de9ce1de1c73cc73b4a644ca9a13720af3cdbd7e4d515732408f27e5a85a9121127987793227e3cca102cc6d264579ce6a8c49611aa6e83ec3ecd5334b96140b92b4624b533c69869ac215a2f27799a14b46c7793f19a2ec634d316b0abb927995e6a9f214233469855c3ed613342d4d36142345088f8999e6266b586688d3ed85354614b08ab933354e70a9ad64ccdd3056d))
(br 102
(k 9 15 0x2d645c4ecfb1ee3b2768dd0c291f1f630a4fd7f354b09de05795a714fb1a63bc1127d9aa7c827ebb9da14216b27e509aa27e32c893bc27446c9b96122416a449aa0fb354b908da7e4dc4dc9fb3a444a16141d69b83bc710b5224d5075a7e8d9f207c8e20e23295a2e4d17243bc07da7e4dd6b3bcd519d3ac27e75a221aab08a193f09b93a584a19d61d67d827d6134c32cef0a19c23ecd55c413a9b865cef3542be6a8f09debf847c4fcfb3556b0618af3bd612367c87c8569114fcd118417727e8d818675a369bb3a13f2765bac233a186b09962865842bc3b4578eb674619d65dc678d355d1b0b08ff236a58bb87f9773ad4332d71032e6593ea186189f55c30cb096b08333cef2b413e5dcff30a0c73b4bc89f9435c4614a58b306d50c9f266296619d6888429110853847b832c8d2865987f8a193711661830cff234dd1de6887d867867ad630c266abae21b44fcaf3bcd504dcb098608f4dcb755c30c70a3608f2d4674d30c32bc2b4fb1666a9f23c87c8fb05c830ceb4dcb19f2568569a63b21764fc7d8d319ec286754b38457cab9d62963acad46c1ba68a860b76156104fcdd0bba7e70b0a13f13e769332ee30ceb44491)
(k 9 21 0x1d6de8799a6222625c10d30b09f231c584af07cb9a7b9e65e8444166689e63ac3cc7592a1d67cb7a568244799a61f20699e65e99e2c20cb264b093a1e67c9d613728e4e9c2ce81a6f6854cc7675570d30c719e2a669b3a79863851cc722cb187588f18e698d3a7e889dac28a58444799da3dccf0c29da16e264b097a3e40b94ecf916152cf334c1e43fc52cad1727b8d3036a2255c2b4f33bcd1161185444e109d13b34c33d7109d3e4274698614e1584584f92dc0f29b8a593b1f2699e61a72767693313f5c5110f729e4eccb3ad8d16b0e719647c186b5bda16647c4cc7385acb345ded1b42c28b9a369499179027d3b34c9b866d7954c6fc5e4cf31c2a69d93332cef15717b266b589dac2738386b59fe4dc47d5313744454c9baae11731561375cd09b0bcaa60c34dccf3bc5e431ce6aae738df97f3742f2779931a35fc8d93ade824c18a798fb704d313b2660d34cc9d0325c113e998fb1b4eb0999e65e82cd3322e15a724dea9e29e266ab97a0a51b4c50bd3ec644cb84ca220a513236b2617ac4b82738738628c4a666987389d0e709d4ccd31844cc3ccaba9ee69f21322f4705673757d1470f968c1a65e9f617a9984c9ba1322a633c5ac913bc0aa508911ed2c24c9ce276659172665ace70b09ce6187391731c7f8f916b1967b8bc8bc96b39cf30b089932cef0bb8c35848d8f91791de4ccb5aa62d67985853b27e739a64e816a32d791f64cceb23431cd193309d5ac2ae3cd372d609d5acff2c2e69bac28d167453c55cfb18a2ae5e426e67863d795844ecb09a65fdcd2d61f65ac73426cd35e4734d13cc7345f49baae5ec51cc739cbd14f1a50bd7041a65e8c49ceea84dce73e42b6c49a23adcd0fb0950eb16a7c8bd1a2a79796f4ad0d122e382b59853756530581)))))))
(br 157
(br 121
(k 9 16 0x1963244e8ad16d315990c93e42f2a999a1923655d17d1b22fa0ad605790bd5acd30579b223e2fa7d96b34c3c4ad6346e8b3834d895bc2de618bd18a2de6993a0af36469cd32e4172c8b3219747c67c9f1795bd53574950d57856f3023c4bd73427c28cf70c49911a96556f2bd5d1672f20bd605730f96445e41aa4eb22aeb7a39a3226f4735895bc78b4a0ae9aa5785799a09f2bcd95943e436470d5d1e257ada19954cbe9992ba5b4e73141e25f4e72f4574be8eb3241023c4af3321bd5bcccaba6c854d111992b4cd1fc2ba7581e2bcafa62815e15ec489f5bc625992a6ae9b213a2bca99ba4abbe2ba069932ae888af26188f95d2fe5e59b09939c31a64d7f23c5e434cc91bac48664d90c91b2c4817abe96d624ae8c4ad6698274c917a1a6659325c8b98cf88f8d365d5d1975e42f273b5e15731abc99563d530c68c69320bc92ac69cd624bd0699575e57d0b5932b69e217a2fe5ad8d16b2f62f6de870caf635850c30d91ee538c28c32bd6d17315f5b41572bdc36155d17b17f5b4be8bfad21f62feafb1a2e65ecafaba27e386c697b17b66469d5d5ac53355c90cb15e18a1a6748ae9ba3349f2ca15e13e7584f9a619727cdd62457cab97f39c1d234c9d0bd09d32469b1259427c27cd91651f269972d38698b50b9b865798d0b515ebe85a4af0c695e53b461ce27c634a73ec34c70caf95e2be634a75ac2d6578b30c8ad64793f2be2f64faba6a82e58d0d51f6be85acd53341692bcd50b934c3547599215e2e4d918aaeb3216a5f42f45ab2a1bd2fa3aa6258d2f5793c5b30619aa2a6b28788619aa5e4ccada15f5ec39d795f414e27c17a4bade6a9f62ca69c355991e25bd6b0cca3e13ecb8cbb5e061abe34d7d15739c9d0c49975e4374618439a64e96b5bc09f30c578b73644e8d32e439c14e5e84d93e39c3124b9732cc9909f0b329d5f17d31416b614bd2bcd5574c1)
(br 125
(k 8 11 0xde95d3a428c3945acd91915bcc116b2dcab0d91431ce5583055d3a48f07295633615e34c8f182748668dd1ca30473aaebe827d430af0b755c67c30d57304e50c12d6698ab8608af50cd907d15f3225b8ae93e1a6468ad3a4b91992cd6b16b34c6185a8e518618d27cd35fc5745fd5f18a5b8a76349334c4f85a8d939c634c997e2be2bec696ed986986c94e2644b8a7364b48a32cc618d21a5594bd734af8b79575b4644ababa13255d7d0b313e6298208f86651f2cce70599ce478f716eb58c52acd5)
(br 123
(k 7 10 0x1ca37416ad79aa578654b9b5eae8bc9c22f66e9761aa658ae8c134d1f0bb0bd1aaae97905a9765748f0dd11e354a70c134c2e6374574d51825d8b98c134c9f67c39432c63ce53c42bc708d31cecc8ad8c15bc5b4c28b79a67c8e50bd34cc2b1a33e47ce71855a4116558e76442bd733556b)
(k 9 18 0x2fe15e2dcd917e1c2be84faa65bc0d92bc66543394ab05695e788c105b98232e5ccc993e5ac5f57f0f12bc5756f3a429c5f4ae9c2374bf2e4af17a1726189f0e519329cab15b1792ac8f44412a2ace10c69722ad970ab444a305594e5686e8b915656cb796e304156538a18e5574d51a7072956c68558559ca25460b325e4b7ad61ba22e5e57d1632e665c3556b2deae8b5ab6304e906a96f574c285ad5b2f21723558563447d7d1851630665975ed432b62f2b78a196f5acab14317d31abc826543574b59720af5745f4b68cbaba4c832e53a862dd6b354e51992ba16e1f44689f2e45bcbe8aeb324e8ae9aa2fac29d217b2e6ae96b2b60cba2e5749d17a264ad8c15f4274adade6e8634b6ad62fe11eb598631a5f4b68bd13ebc9e265a1e28613e5b83785688b27c27c4591e2fa4e9861320e55f4e92ae5f8a197d0bea86a994e0a72fa2866193a2de07f2b6cc9864786584c89f14e63d431d2a98f16544446f56f2fa17221ea98f10d597239a35619672932a9a22c682f4c6b565b435ea9b7a31abe8d997d3941ca2b58d2fa4aaae2fa74af218668ca98d18bcaa61972a65bde517d332d185d9532de6eb127486e84e99634c274c319919634cb91832e665d531e531a374374bc92ab7a220c1b3254c1bacbafa878664878d35f467cb927d43574eb05e96365436a5f595182c2843cbf87f23e2fe7299618a23e32c5749b156b18579a62fe5cc72831a5ab6ac28bfad267cbd8b9aba599aa31a1828f86c96631430c6595a0d92845b4ad15e2be65c8b0b9aba5ec57d8d264d56656b1790b6986788728728bb54c54c9d32c32c5d98217962407f394cb2642ecc15f454cd555c0699368b861b465e460afa3742d26645e49d0d1ad25a8c15f41828b8c33758506ab22322c18b1b2e1b2bc8a998230a15ec8ad655d5d3a4e7))))
(br 163
(br 174
(br 161
(k 7 10 0x34666cb697517d644758fb46c6a8d1afa2ac3adc3336bd8355951af66435439a47b561aae19655f41b2e68e195e355910d366d7f1530b917d54ceb17d33c16a30470caf354594d31652ac1a633e538608d333d7d54cf30d33ed97)
(k 9 14 0x16d16d65c346b78f30d31de3cda70d50d539d8364457c60cbbb320a139cd50bb9696eccdaa6c28e88d397b354bb8c089d376738cb6659b17734e67ccdaa60c56542fad7b3ea78d78ccb0acb8356ccb0a5eda906a8445776654b089996cd8af99b39d6d5d42f6dd8dfb0a332bb99118e748e10cf394614eb60c60cdd8699136159b07db0a3dc1a6c28d53cda30d517b615a91853225ec5eda353c3ac72ada8d8b786a9f639c1f6bea666cc65d131651653046cc275711826a9e61e646c899a30bf54c33c46ca99d61322f4e70993746c8778fb1ce2bcd572466c354fb1ce68c898be87393a34e6a9e62268d85f4d7b2e2ea3159b54cc1614644d399b19165c66c738609131e66ab422a666c6ab2a0d53cc75992b6aae1de3dc302445993ac2dc2dd1134c68c304d3226658b29e633634c799bf0d31911e6d9aca1113843d8758fb27cf31d21c24e8c53a4598cb0d93cca10b31964c85998273b32638e19a30a360c598658e944c79ade17e31c6599b35e658c5384648c50c766dc3302598c7099166658c56ccc19d618a3a42cae18b2b665dce13461d2cd9a613230a5e9ca1773241d4d33cd1b0d5aae1ca32c3acd30cb3851b031c9939c6984e9ba0b313a73982594f311f17732c608275bb16a356598af0dd18a608d339c060a26dd9cecd9d2be8315951a761457cb482bd910d315ed4b861ce3861ab39d7d336e08638cb1a60af2ccf31de8fb923865a4c514c724392638798d32f439c654f32ccd9b5219b734caada18e69cb48beb92c28e695f15ec88d20c5664e080d92cc791d55a4c52dad4859b22b88cd873b3e1575f5c12da33e3759915f09966469d750b333257b0a1ee3bc2bc489ce364c5185644c13557f))
(br 182
(k 9 15 0xb8afe2de5ecc13cc3cc304e755c3cc0e732eb89e6ab839cdeae23057f354354364c150c1e6b89435840cf28c3546698e778779a61432363f8abae2758cc8585991735d5530ab614665650d55c4f30758fe286559ca11b6141aaabae25fca19612d5950609110c15fdc11c12fe46d7b08995f1ca6a9c12a61851c160da51ca738f95d434a66ce487c9821de55af6a186e5750ad31e31e6a8ba9cee08ba9f2b4a9e182664658599d60c13bc0cb374c70a99967286931c699a62dc639562bcd5199304e70bb95332c32ce716e75aea18254c664355c10c1060b32629ceba9e61ce0cb63cc8867ccdaa6c28be8f31d61ce77b825083cd110798ef5c4d51c15d43cc7798262aae0d53bc3bd9908f2ee79a869983bccf0669de32c6794a2866987b96623c4459745c2e455cc72361ce1bf664d958446cab870d1b0bdafe1c35fcd96641e46caae6a8698335a355c739730d336439c6ab32b0ae21f23bc698c90c73747285dd61364af91f2dc698ab91e11e6c8c791f2ae1a62dcb8afee18bf98f4fc28447d750c7364abb2e1722b459865d732ae638d26a84cc0e6bf9752cc5f9aa0b758422d570b51b27998e73b921c31835d4b99aa1aa5d4739e62ea60d610ef50cab18f0c73bc698cc9ba17e2dc638b33945c4698244bf3e4728b318e6c8b0863b421ca664995941262864ccb73947785298eab831d570ab97d614d514b17355cccac25d4e7304fb)
(br 190
(br 125
(k 7 13 0x64992315710932d464ae2698e53a44c8648c519aba9610ba9ce63ccc85099a6a8bf8e52c255c784b49993541ce638b8aea334f308f50ddf0bd17532450c8d8f3334264e52c21753cce70c737417547c8f11f65c2fe5d48f17f65cbd0b313e18e26ae632e23d5703e8bd132638911ee2d4e7355c90999aa1ce584f32362ca3bd432ac1422f623cc09752f41de5eaae4d823cd52445282dd572ca30a2cca117a294cd05997a5fcba8a539cc1)
(k 9 16 0xd5ae6a999b55c6151b2fe2a623ecdaea18ab0854ceb50c0d55c5570d5aae1aac98c98d554cf30d530a8d8c28bd2642f5430e71692e26049d3a4614b8ac21710da5c4f31964e9693024a877ab6699d21ce2e2698f317132d7f18a31c6787995b34c3ccbd60465ac22b65fcb09aa1d22d2b895b46c3cc34ce70c5284614cb1af2f4c10cb2d21e64aa86d196a18215eb4869a3e1e62feb4855b26c78a1aca0d79c17143cd910f3305930c79a6bf9ce1825956f09907389312a698e53a43a4c10f91af1f27b8e906bcbd64cad874b1e68cd307c98a6083adaf3956117b33668cd387487cb5ec985e9828db0232d8f39c6ab5e5943cc3cd8347c67c75a8618ac08da98218a54c47cd517a315a931e306d7862b2e304e719f0c55eca9b6ab88cf873b6a392392e6b1e33e6d5810609ce47da93e4302da9ca182074b267396531c594c78e71b90c739d935a460454cc51532f454d8f2ca18a739d6e0aeaa7839d731733bc2f43046ab8237431e73ae60e75cce5173171314ef32c3045d464ce718f354c2862985305c10c098e2bc18f5d4ab182614e76bcc89e630a30a6088f173173704704c131419615e73b0a1de336b9982d78658f31c1305970ef1cec8aae0b73ac27c778c132c6986a8c7aee3bc55c6bd772bcf350d330cf2861ca608b296138450cdd0dd32c54c65d7515358427d430a9b2e2ea2a6b0993604e90c10e90609d2b0b022f4f90b3286b29a61af55c6982cac799e2ac2bcd350c594ab8abaa63a254cd1a862863156132c32c2d4d30d3304e93bd17))
(br 110
(k 9 15 0x65c7398131c0579ce6aae6998245b53ecd52de5841567db9a54cbd0b9a66728196738d55cc265a91a973439c1424f98e352734d53ed9915332e8b8cb8e71ca1caa9a9e18a1ce604326c098ab08df99b69c39aba97b3545d4c996954c579966386396633255855aa6738599570c732c748b73ac54c6a9e6998738898f3354a996168c0eb54d3329c31c0e931cd36fc34d530f72ad1704fb0239c7347357517569cd51b51aa2dd5709f9b218e739812aeb08b09567db0a15618563cbfac25bc6a8c09852d25bd4f0d529e1f62c2c097a1f6c2b9a2a61ee558b318e2c27da2eb281f66a8f224454d752de2a66c8b499b15739c55c29d93354558638ab69c55d530748dfabe6bd811816dc67dab2ae64d6161422cba9111652ea156c08639ceb08cd8c719b2ad6f0f317355ca18d7ac2a98998519f6132244f713f2d26983495e6a97a0bab36b79652c22c2738b097554ce516f0d99d21428894366cb28d9ac217f132639ce2e61d2d994354c1613ecc70a33dc286615332bcd52b60e71e6b9832ce6ae66a57530a1f61f64cac250cab66595)
(br 102
(k 8 14 0x1f22a61973ece5063cbd2e647db3173304f96d445d990fb0fb46d1729e4cc5d4fb23cdf85aaee2ee1e65aa7e3a26fcbb88bb32cb864cabad222ebaaa6c28cc88db0a54cb0975654584568a729e30a2b51702e6b0b32569851827daca1570e546c1b26aade0d55cccc9832fe332b78bfae2dab2a18e17abd93314f17f0d553cb99ca1734ccf917f5c5b532aba8628aba2e22e55c45d7518415332c284d53bc55ceb1e69986a82b4d39aaba99917546cfb0f31331f66a89fa3654cccb2a2ca44438479b4e5fc1b279a360f2ab96ac2b7a1aa2b43ec2b4eb1a61fcadaea6842b5910fb66428655855ac2336bf95b6543ecd09610b0aae60c27e6aaf62fe1b2b0adeca8284fb1ee17256cef0a71f67587787d245752f44443a2d3aea0fb354bab92175725530699f63ad610e134e5840b55dcc73cc3cd991992eaa98fe1aa16a53c5ecfb3cc354ba9ee384ab1a329e45d5b615cd)
(br 94
(k 9 14 0x1e26946a9c92fe4fcc181fd612b631e57c1a6b0afedf99b062ac2a9b0211b286df89f91b0d53dc75b362fe73af62fe3545cd570799bf77d615bc1f2444724d55fc2543549d15eab8698d917b66ca98f91aa302bba361af55cd28af845db318f2eed1b5ec091f0a9869a2ec096627e39c2ad813ed616144fc46ca1af6185655570cdafe5cc5cd615bc34ab08655615fd81594286678e71af3aca119e73a9e34c1ce639f61ce999e60c722c4cceb14f3c431e459ce30a39ca132c0c753c23d333cc7b82854f3527387b8e73ecd5117133165286a79d62a6738fe0c753c18e28cfb0c753c3dc73b3e6a8cf9a60a139d332ac1533ac7386bcf13554f56d7519729e6a46bd811812b4609a10c506a8c2604ad02cd932a6b999b6d45fc5fca1af65bc284a19575cc88b9aca85c8d50b96041973543e5733eca1b6a30239c6ab2a1973022e245c7db6a2a64cce7184c50cbbf2724c08999170d553db514f3c454c6d54f1e2738fa3c23accb1e62fe6ab9260429e458cf1ce3f85ccd51ce55865cc7a9e2848b9e20d553d5b7345eccf824831ce73c47d22ed4aea1770f3354df87d9ceab86297364c2e26a8c15fc53c608449f61ce45c7d98eba86c889aae2666086aa22133354b29e60c13544cd9b5d5a70bd99335453d753c435ec099b1815ec20c354c50895d4fb18145c6bd951132d51b15722e2ae5a8b8a6626653d7517360553615bd)
(k 8 13 0x1d67499233c724d5030b8240845d7f19f1af63d4f5c44cce094f3023820e7705331f6309ca1812e61e2c8ae20e73926a98117354c39c888f21e6ab8579ce6a8b9875aae648e9205c11710d52221aabf9435cd99078b2217b2dec8b3654c1e2c89572e66a81aab9a6633273975704e56543e43242ea728f2172c08c09f222ecc8c17056517b17b64cd38bd888ae69986291f29c8b83553355c5ecba86a9110d55d5330c529c8b8e97343146a8c73ec22e77826ca139433c53cc73a42ea77a6615331c2bd3339c2ae999d611b3ac5c9f6308bf9993264cc354cc97f19b69c3ccf119b46d7b0d539239557654354a98788c9aa67983e4f31e21e66ab4e34e3c46a9d21e22f63c4d50c72bc62afe27e8d8758639d2355572d585)))))))
(br 159
(br 125
(k 9 15 0x31cc11912ca6a966b586c877ad6165322b59aab18b08304e51b2b58dd06156b18eb29aac98578ef0778d95957750c09f5ec695b32d62d650c3dcd558cbb63cab0d50d508d9b24f96658c0bd05793ec6a3631eb59b211b6cc2cec6926c09a6af818a6e8599931561752f4579ba608244c12b5611ab0e916b5fcb331c0bb5fcbdb66126af8df8c8b862ed6b06c8b518249b262d6d18c982cd6b61423e55ac22d661422d912ec366598b51822ed7f58cd539c2da609650d90d9afe59c63c63ccd5ecd517131a5b55f3222feae9b21aa574c10b53146e93e5981612d56524c16a2e25e8ad1824993e15a2e47784baee17a5fc8f1a53364fa3e06cae24f8ef06cae247ade698ae8b08b93345e8c118a31e28c28d1f0bba3e5a827ca366447c5c48fb1ab085e89f12ab79a618d2acdd11b18d5bc2feb785ea364f8f915f31e15f5b49f58423e8d96f2c2bb86082f49f172b0aca1652f4aeb126c95e197055942cc9aa0c25e8c105bcd52f5ab1652bc324c6827ce957464cbd6045dc5c4d53120a11aa2cdab312ae86ad5d6141f56502546d2bc488a56342e2584c50c52e2b788f171254bd1611aa669b26380b52ad613141e447cab0ae9661565a8bd364d50d53042f45595e1932b40c52857f17f64c5855f6acc739cf3)
(br 174
(k 9 15 0xf70d799b2d67b9aa1aa0cfb22b59de558c70a19de69831a2acef664146cd98e2ca2d6779c32be10ec8877ac62ccd516b1913bc59ade678604e944c32288850816ed3afe34ec89662fe3220b72cd7f60c5dcd33a4614b68748665b30e970cb36456b31c24cb1860d63163625a70c75d40ab47d915ac3a45b8c52d6698366d78d32dc50afe37669cb18665cd3226cd7f2ea060afec1860b4e57d8517f5b43061426851f6456b2ccd539c191604cf0b299e708284cf3a51b0322c1aca5b4afb123363222bd1f0af13e2ca638599ce136c8b06bf8599655ac634678d30a3324354c519f30434c6a9720c55fc305110ba942305650b5b2259d8131c2bc3549b0a11670b3284d517f166624c71f4d96643245a828c6acb511f634af19b0af6456535435457ccf3042d433cc1b0214230a6ab5614259d6531c11e678c8a3e69a3616518ed78ea8e6b226a8d59ce3245989770c23e6a9560c75942ac639aad78598e198e1aa34263b2273b060d5386b29a15acbb8d48122eab06c282cd651115dd971d503e98ed5afea584e98e2e4559911856344ea22322c08c0b2e191734304bab520dd305c159418a2dd7f6ad9b18131a6ad5f69c5fc599650b76246bc2fee1888baae086eb5235213ebf9b2cd813e2dd7f66dab2be31209f3641826c95ed58608dd1b288830669cb33646ecdd59434c2ac609a15945ac6095e1661f4d9355915bcf3)
(br 181
(br 121
(k 9 15 0x16517b1a70ad6658d1e265431434c6397a4c86a8e1b1a5ab0a23e1b2b38cca860b896ab388fa9ec697514f2fec78b38e90cd47c5ab0ada835459d996d431a4cb0a6e8ba98d0c6a3e74c47c9916a3a5853520bd634d096531e31ec296f0f96054f1b511f5bcc29655fdcd0b52f65b4192b6b3e5bc39c3548890e36439cb363419a3646a8f9634b7aca0dab1ac2b02057acaee9bd39a61439cb2b1accb2231a04597a348c2b126784199a2de6e8f92ca17130a5a95ecd8a3057b36c783051f2cc2bccdaca31cd50bd057a3e6a82bcd50dd5dcc50dd32415e6a9770f917ab299a15e778c72ac18ab78c092611629ec79432ce5e8bb98944459c6385eb1ab29a629e63431c5a89911f0d5314314c753cbd0d517a3022f4c503e4c52f5cd584584305853746d4302748b3634608579bac88508244d52b46e8488b898e34c5798a2d42b4c15b4e769463c322c696766c615890c8b1a5b4f90604b718ee985099e19e5998339d5f)
(k 9 19 0x1762de5a8b298e163286c688f8c728618a31cbd06aa3eb683551f2863958d694ab0bda8628664d8d06a98d1d20bd30263b465194333d9b05a9430cf2b450cbd44469d6534c04eaf62845b42dab8b4a5a8509b26a8444dd0398852856d31c0d51e424891234c895a18e2da5a9822c227417a275b505ab1ab08cc8b896ab6831c6c98d2845c4b5644d50ad9aa4c98d38664cbd9993544e8c73221267895a1b231c34ab696a60ba62b63226a8c11a15fcb72cc18e6e82f5631bf31c142638991b231a386b696a598694b32ecd50c71665686c8598d91762d4d52dc6446456312616d644b33051f0c698e11630a558c69a62b6599aa0c6b4a45822c615a5635115846343645d8d366466466d85354990264ab166d2ada0af34c354bb0d331c5a95a18e36458c59ac25b8265991ba1a62cc5ab0a6098a1991e20c15ec6c8bb3758506448b132b1809258c9b2b4d30d52c26641b2c2999264614b896a59b1a749ce11f1260b5615630c12ccab0a10d52dc2ccc139c37433cd5077a3e5594617a31a7396534c1ba684b701b51f2acd518215639cf164450c55826ce716e59cd366cf7))
(k 9 16 0x1aa2f67799e1eec78142d29f239c19ec184a833d7b6ccc799b3cc3a469abe03996e2b474ac25b45857f1aa73b1a19e3267381aa73a221ce57ce91bf0e73a561236c68d998d3cc3bc7988d8d5136508509ce5e831d1123618ab099a1a53056d6145842c27981f4f33543dc79b0a1ce57c558c1a860d539d5b2f5cd18502f4b89ce3c4d55fc33d432362f62cabf8b2b0a23617adaace3362ad6f0cd9915fcc2ae279b7a0f31b25e85e9de17a584e70314e75848d8bf9673ccf906bcc51e60c53cd5f5857163407998f142d28af354f91ce1f2af9851a55c56d654b509117528cb78898628c69d2444a1b3631a222cd86a8bd96f66c50d6528cef18d2da142728519d231ab09751753dd8f33c1bac1862869c1f5b53545b4c160d751af126b08c98c9ac22dc634e934c3157f39c6bc60474d65063b5e34d6f64c32ea5afe06eb0a634ba93e2f66a9652fed98c68498cf18e18a31c6ab1abd8b6b4e5fce70604cf1930c15d4e73c42fe17aba96d39cc72de3e431c324ab2ea3046bc375c35bd6511f0ba956b28b2a960a15d430417cab64c64c9b39cd560c3646e86eaca15e23630a5caca69817a5591e52c933060bd50cab2bc23e5593e11634ccf08b17a60833c57b7a635713546345b8b698d34c161634bab5e579f218a2c25e8b68dd304e706aaf634eb696533e6059163c2feca85fd651952f56f07cade11b7257b2ca5c5bd19332a69c5c4b296a2fee6b0a0bd5bcdd02f56f6ec1ce63db50e92dec8b2669c355436359b3cd4f))))
(br 161
(br 96
(k 9 16 0x1531611571b234c3ecd4a36374a9853887ad62ae58cbd87db12269aae697a0354ef2f5cd3345ac66b3206eb4ae68deaf22aec8887b32568798d485099e43cc49e22c2744d49891327786a8ef0d53c5b50b58a509a585cd063d53734628778d56d4cd3e45e4b08bd2b422454cad0bcaa6669ca1532f4b09ba0b099a6d5dd0a10a13343350f734998b59171ba4cc9d15accaea1d20ab4cc1e69990f704dd3523143ec7b8990f718619737469a663bc9d14a0cb45c7d8f31ba66b9a08f7346a9de3cc6787798aab8749261e63bca13e436a2dc2dcdd3ec43ccb0d53bc679ca1e62746992a1a333e4782ccf30a13dc284ef354658294f10d55d4cf07b9221364e87287291e448bb0cf295b50478bb3bc798778bb34c9513317b1e64cc878c61e615e5595365c1aa2acfb2ecdd2f57d17b0dd4cc3cc63cef5ac0af3cd6b1140dd5dc798d927c779f616b63c0bdb1e539860a10c355d8f0b92bcb73ec7b8658618bdad68799e0b09772bc5c8a714a2b4c30c354c21ebc88d2acef3942d4186678679762d66a85e4cf2acef0b599a2d6679e61ee3ecba9ca126698618d30a73ecd93e56d06c8b296e2bc394578d91ba8b96b3ec6586c99e2e654c54cb5b362d6c88b59a13226a8c186188767d9919f306664cd9a32a617a254cf0cf3157d3bc1aacf85f4cf0bd13e33cd55ec28d530c52d4f70dd19730c69865c65d9f3326e8be9a63bcab0beaf21b25986993a5c85089d13e2f41364f9ba2cc274275a93142e6b5ada6a866d7930633e60c33e4fb2e55c2f4cf5f5533cd5d)
(br 85
(br 125
(k 6 11 0xc317615e2d6254af2ed9963c15e5dae615e5e9ba1ba668a78488bb09996e23ccd07f30d8f15e728c7829c4fb1e2c64784c95e5d831a8d93e2bcae823c57b1eb19866c82445a9aa2bcef)
(k 9 16 0x2e4cb1992645ac6358f15ea784c8b9364e50ba9ca678a78cf3c44f8459752c6629462e4568bc8b196a2c66658d0cc96b2a65d8c5574e10c32ba578bd0b595e2d4cb0ca8bd2d45dcaf0a316a22c2f49d08b31acc8c695eb58322d3ad660d5d3541915ed6b0911631fc4444c97617a1763063787f2d688af62bcc30ba8a12b4cf17b19e658a796b0b58fe658888cb0e6618cf0c32ed9f3945e4a98beaee574574b4ad62a60be16a4385e85a9122e44cb5237e57867916b5b1a17d5d45e4b196a2dab48beaba31e47c88b1a23e568f217a0da568b5049264b4976699de18f3c458cbc9331912ca2f2cd9b934e3326e4b29a765c1653322194e31ab3b1eb5828466ada2b45ec635612345ecc30ad18f2f25cb128b9ca0a117529c5d4b31975e45f4509961865d45395a7286f4ba98d08b0ba94ebdb1e19a635633944aad614232c2ccd55742c65b4d92ea7c8ca872895634635790a112a29c65aba2c62bd7d384cf0c78af0b71e46784c97554c2bccb8ae85cb1a5d4a719eb58b58ccb2e64c58da723ce50cf1792baa986695d5ace134c2d65e8b90b18af0ad2f42658f30c30cb5996728a98618b563447cc78cb15ebe9c211214664d5307963c6442f672ada069b1e21d6d66469d5d0f11222bc31ebab6a5ead66a9de87831e53d7517b0b5274ba9f213a08b335750b92bcbd09986d2bd9904f95e17a488578f225c2bc8b0b52755d35417a3359717d574b5866b326e8578cc99a2d62bcdd17a161254ccb1a13e2d65cd1f16e33257aba6c8b484f88faee998baaf22d25d54f0813325784ab1a29e47c57aba0bc93e5d59702bd97574bcae62f219b4cd7563c17563d335dc664aeb1a3c8b496718d17d654635750ccace99b1e0951963646651f17ae5aee17731ec6af217911f2cabeb2eae91e33231eba84a8a797ac684ab3e0bd634cf9de5756b34cf3))
(br 217
(br 121
(k 8 11 0x8b13a4793a5e881332668c198a374a70c533c33432cdd27ceb04e9961666e9ee1862647487499932c664cd11e578658478cb3ac1225785e95d3accf059b32634d90baafa2d6cc99a5c82ae669f219e1757844899a5e85e9ba35615ec69b231accac209733c2845698627c5acb306791632a5f49d2d41724b9b21422f4658b514e7b8b486353316b1b5990b585a99e598ab99922c5fc9f5745f4cc8beaba332c69021b2574be8a79332ba348bead22ee1bd6b2f4af3546341d655dcd0d488b33c508bf9972d66ab1a5e8678d50cf15e355d50cf2544cd995f4f1)
(k 9 16 0x17d07f1e223cc313e2dc3c56b08d17d166749a116b5d45f4c69e214e32cb58b597617563cb33541667485d8e95d4394ad54ccf0bb35e35ebb90f0e5332a5afa07f32c5eaea63c728cf92a4784b8ba99952c9f5dc1e2bca1e31e31ed7afe17963d7306f18f0beae6bf99727c23d0f60cc315d3562bab98c305aafa18a734de97514b635790c52eacab1e11b5e4baaee6784f8cf0c69325ccbab2a0dc97563cc9a1e2fac6af22e633d5d54ceb04988f54c66821d1707f24ccb0cb27c538584a985e5752e4bb1173342f4f10ad1965a99e22e32caf0cd0bd2ba2b4cf196758578f103e8e9196be98d3944e85699a2a6584b285a8af0f16f415eda8953957d07597a395750cb3345f4a9983575d90d384eb5ec18b19bd5e4b298331aa582f54b5d58f1792c66bd7f0eb35e2f2a5aee4785e5332c6b58708e50b9aba5d4c68ae8e55f4b90734e118a1c24cafa4e85685684eafa728bd09d3356117731e2ee31ebab5e2ba5e57354cbb30cef06695d31a5c8ad0679aa578a70cf07897a8b867d5d31a2e6b4aa62bab596616b2442448f8a9aca17ab5b1a1de33c634aea3e2f4b50ad2d6b486656b2a610e33d5d0679aa4fae65d82eab996527c574cf17f2ee5b9d63120cdb2e4397354c1ca8baee18d54c93077ae6b58b715d17331a3f86e98d2bab48eb16a679967b80bd364668ad1325da2e17a3342f4579ca37431e5e85a9695945d9aa5b87285785e9ba18d3947587295e478b19b2b086c9720cd28423cd909f11e3acbd0bd2bd1b0a117a364d530cfb))
(br 74
(k 9 17 0x1d661846c5c95355ce51532ee3cc30c798b0ad6579a62ae47c579ba2d645c4f88d9f61867583cd61374d90f12a6023cbb46cfb3645dcb08b595334cf315337434ceb2f446c748710c51a446c779261d23c51f11b0b93c4a116b17216a7891b2bc43c3c4ef1d60f12bc699e61d68d97a2a66e84791b2a62e4ad33c0bd3c4629de518e515e678b70cf2ec6e811e4589d1762bc264e53bcc30bb11731e11e6195e19e54d1f17a698698579ca374fb0cf18637430c6485099e54c6eaae089274728cf1ba8886791b1a65e9d629e5e433c7589d2f42d46e95e15e15e6e9860af53cbc8dd3326283ac8b16a274c90c7baa2d25e9a679afa0e55e45847086c972056986b09cac685c8f319e1e654c8d9a611646ceb2f42d2698eb1921a6708e55f416b34c57ac2394dd1910dd58599594364b98cd9c95e4c882ca5b88f3ac30cef1e61e6698594c491e1c25799ebe82bcf33063065ac644f32e5990beb1a31abc8bcb126645943cd736a5530fb0d797f60ceb46d5d)
(br 63
(k 9 17 0x16339433672ad627c574bc96b2f45d4cb0c3664f11b23e46e8a99ca6781064f8d789717543c2f4cca96c79862965dc30d4f2ba22cb999e1862ea4f8c786195d5cccf54ceb17322e1ba4f85a81e2cdaf245c5a5532bab98728ad16ab299e3365dcb73dc2c26c8dd15e2ba3a4758dd0b708f2bce530c2dd6b3ec2d66183e85847894a2e44e8cdaee1a5634ad30ce516b31428c5d8cb17554c332b08a995a6199a15a29612635e61ac65ac8f18d1af3365cd7554c0c363c65a966844b97217a1752f4cb3c4cf3bc5fcbb863c628e965c574999ba3c2da97927419a11e5eaea69c3ed992ee5ad610eb1b217322ccf1eea98664cf0be8baaf217563d8d33cbd3c4f30e905ad8d664d919931e2d6c698a15a33eb598f39433c31e33c629020c35ac99664dd18d056b1a5b4364678778cf5ad5d117335992e42eab093a056856b32668664cd32cef0cb0cb1ba679ee0cd3745a9e635e5ccb499331a0c7ae6cab321baae9d62e643c799b20eb30c6786799672aa616d30c30ceb1961867486c83ed8d30ce50e91f23647299e8d863c6cada20436421eb5996c68658cf394f17d42a6518b098615715e5ccc79867d85ad9932c7b8b084789d2a6669e604095a222478b9196778b09533cccf0811b27882b4678a999a133664cb63c5dc5755319730d732220da2c26695d364eb0bb96e09d077b1a56a220878fa5c8a713233e4e8ad32c3c44895e61861861aba6c829575179284598f115e679ca1772d64c89d063ceb15d3cc6487993245c394ae96e4eafa09958481375c9)
(br 52
(k 9 17 0x1664988b9760ad45c24c4e8b691e1725d8ad3bc43c9730c3c45ac618a51762cd7533c1aabe8619e224c21e7899e579ca37a0b499ada9890da9e2deaea1755846d5bd65422e1d661996186728758cd9170a32ea584c33c4cf0f118a4c823cef1ee3ecd50d53757d0658518ad30c33cbb3bc31e3c48d9862f243d533ac32c6e88b2f2264f71790cd5d47b8bc95e1e299857ad679b1a2a61226e831a458a78b09865aca304daea4299e0c32d6ba9462ea4b8509972d64599e659e219a3249d1770911e2778679e64786189d0472bc15e778cf43c7d8f71331de33c478679162665acaf3ccd507895e6cb9a5e82ec77a2e1b24f8f309f09f2fa758b08d53bc3bd6d30c19a3acc50ad1955b5750a35f41d6ba8bb9752fa6a8618b35edcd33cf90e91ca3748d8b99af3460f76a59f54c5e43157f2e654da70f72a62bcf32d619e2f43bcc314627c5acaf66d5d077830c6798a758b91533643dc1727b8af33c7d82e4d315e799aa0f3354dd5741532eca510f0b91b5274ef10f25c5b4ad30c30cb3050aea1795d4ad1752cc7899e1e21de6a86a99e579ca1795d45d5cd0314c319e6a8758d55d57d0da8d51955d5bd03dd75355cd2b418f394ad0c317b5acd50c53656d3e5c9)
(k 9 16 0xad1733543544c91b5b43545cd535d40cd6d46eaea2ea4c84cccd1aa375115f45b41535d4cd1b53846eafa1e63dc7d8b9aea266be9aa368798fb0c69c24cc7d8999c33ccaf1764f8ef17b0a3284cf0bb0f133d0f10f2bc34d335cc3cc6343850f30c15e79a660ef66cb9861a1eb5a3e1e6334384cf09d0bd93a798cf374634ef4445dc33d53133444eb07d9aa1775ed610f3624ca852d6d634204dd3659902f65cd9515ae6b322fe2223324c84cd73355c15f5d50ef0ef19e5ac2d4f33545f4778e696d079a663157d2ea6aa3e0ef30c798e10ad33d5717d0b53545b4ad2842d663cd32360f33548d99a6c9f20579f63ad8f0b745c4995316129621ec68dd027a1e365730eb1de09d3757d4445f443c991b2579861e20a163d7515e679ca1752226186e9830c19c23ac728dd1a73ccc35f470cbeb121a61a61b2798cf2e59b17330666d1b1730c533c728c90cf3655319b0cf9c1664ca8cc9a7685731732a666cb5b521a7306b9ada1de0d92e6d39e666c5cd6b5fc3ec3cc578579ee43d730f318634c67a3e445973555d)))))))
(br 165
(br 174
(br 141
(k 6 8 0x5cce92bd7f5a4639c21c25fd8d0bb97344ccf09f1aa2be728ab8c19d2619f61aa16a678b99c27b8c28e91855dcc18342664d56bd731265e4c698e18d55cb99aa08f3a5835fc5cc5948f34cf3)
(k 9 18 0xb698566d57073b0a3ec6a4f362434660cc49a939c7d8c19e62e23159b5fc1ce5c4cd8c2b060952e2739d22e23366fce91711b2c18e730c314619961ce1cecf9820cfaeed48d4ae62ee634cd873b06509e6bf8bb98308fb0a879971af2663ac60d0f5cc3557f5d465cc49bb087874b7e618af93e1ba2744a8d51827385c9e6bfa22cc82846f57965c3565b58d5dc5e46a4d59115dc6a5976241ab352bbb1231a18222d8965cf31af0cf68ccdaea060b6633c33d8937ecb99f3360d59c93bc879af66c66da30d5942cfb0a1d15b472865cdfb56bcb1aabaa635619f305792be17947cd59d21773ecaf857d1f3a4608cb0fb58cb98d3126e49711663043a2c2b0666c186dd8dd982182bc8c1ac6306599d2738cf869861824cc131c3dcb339c304ea98d2bc5dc60996d58d58c1b3eb99e6bf863579332072b92305795fc1c965d791975fcd19997046645e5ab1cd67c39cbcb4639a5e597625110658b99e6cb8cc879b2e1d2cdafeba8725790de8f35e4b9862b0a6085cdcd3121e667d7f6ac6ad8d0f31ab6159b019e13a73982e08e966c182e08cf1c13cc1ce65839ccb30439cc30f333d796cc47c0c56f49d3bc22ccf1ca1de33e7387799e60aa6cbaaebe8be8b28e09cd5d59708f9c10638cb7050f0b333d1105c99e79b3206aa1ecbb423561828f8182e39ce35243c7b8cb0c33a51f11f6ad751af2be19ed59e615f23e33c7d982abb0a0bab42635970cb9e61e6cdafa0ab186738cf1e6c1a9e18335632e43d730c71968faea1976846ad8d0e51bf3058955c5dcc482e5991cac6a22b6813e25c748e53ec31cd330c11e619733ac7b8e085a8c11862cce90c31661862cc9d2c66581964e92660c28474986182698728e92e632cb331c16616a166509f63ce58c5998ae48d4ae2304d539c32e619d504e9ce36413e5098217a39c6c9862fa69b560e70c16247bb5659827dab32c35232c9f5ccf35fda7))
(br 182
(k 9 18 0x22272846ce518e34cad04c9e646c60d11364594ab8d92225c8bb8d92ca55c3cc5dd9f3328899a2ae648a7877a666083c467d530cb355850d5694354395336348d8cd97714f33c55d1764c33e65c5c466d8553d570c2839d853054f2e2665933cc64c3057131a2f664c39d17665110d39ce4cc7c8bbb32ba8a78bb95311729ed3aea5fc3043057d15a5d5570910c7156395991993045ca221ca8db82508758e70cf1616ecb50af98636ac1b4a0f357c704be8beb261a757c2ad93614e70c11935c4798c155c8db4a6ed9b0f31a5445830f31ce7ca9e1de0c139cb88ef55c0beaae6a999694f30ab9ce66511088b3632e7995f6ec32c7585595e1ce778a78d28873bcf364d330f31752b43dc29c579e66a9921ce0f7584ba82ad752c2779961e28d873818e4c9ce34c6cb3288a2e62860cef0888c1ac2a786a96a738182738cb5d4aba668f844419687b4e1cecfa2e19e266cf872b2ea98444e722e5fd83088a66af8f315333e60c65d752c20d9445a72363ccbf9865988d859467cdcae2798778779f23263e4cb9e61f273aae608698609ce3ac6e446da5365110f90f9365891c12a6ba832cb2b1217f32d7511b30431c608cf0c9982a9aae15a182a98a995646cbea2272af20c305a9f264d893641ba395572e239cad0d918357c7388d986b08b8812659b4e7386ac5fd712cd8307393ebb8b88bf97560caf9866a80c739d99161365710ba95731c15f22cc739c31caf1ba236326b09893641726c9a6e49e62e618611b3646a93e31d5f1752be166b091b60c11e30cc1ac23c61666198331c6a9ce1aa0d92ccd2b0a5c4364a50c739c15e6e8cd664f3304fb)
(br 190
(br 125
(k 8 12 0x30c6983bd5717266827c31cc3584dd0c905a9a64f8cc8b531c63b0657a3e0fa2e58f0e555cc3182748618638bd182728cc992182668628c796a304729a68d823e5d93e31c6ccc2877b921762eacb97a30a6cd9909914e728ab8990ba93e6e95f30431eba95f5c4c3354132638bfb324c8bf9125d8bf942176488c29712d431c2446a85998e6e9821ba1ab1acc71331766aaae0d51225d85998e2d4254c13a4e70cd17a314648284c72e26a86385c4d546cb507d19a57827c7797a6086a99737411e4986383358f23caf1c92d212acb9711825e9a615e18319753c8b0e92bcc709998e374c139cf3)
(br 143
(k 7 17 0x74867996352332b99970d353cd186182955b4cccb0d38ab356d38bb2cc638d3196998b99862ea2d54f2f288863ccb29eb085a9790b52f265afe1762d25a9793a4e70c7b125d42ea73afe4cc614ab85e85e9721e5110f119e74af277829eb08d539cf7)
(br 116
(k 8 13 0x789692c6326579ce57c39cc10cb9de5fc2bcba9631827395f31e618b199e15f0a16f43cc4c8c2996f08304879162d4e727433c27cf313a30c30ca10af3147d0738cf745930c4b6656dab33eea8754c55c431e55c9530a395e10cb634f15e40e53bcc31973cc3ccaf1a61e6658628a1172294444af072bbe5e58f2ae678c798214a37e64c30d830e2b66cb95e0932b66996a09119634c5293a609cea78728cb0664a532cc11661861826cc619965784998e1422e42ae7894a304cf18f1b365c609a60c53c43c4c30c981ec9d69cb331c658629a62d218a7896a126374c139d17)
(k 9 16 0x19b0cf54caf81e667aae4454f05c5112d419f34d610ea9aac98deaae2fe64ccb1715d45c51105aae2614c153ce717314f32c1de53cf364c33e57d8532e5cd570734e735265d4f445330a78a7aea3bccb2360ab1a6374c15841a95c4e733265c584d3445170c530a2a6758e71853843bc7b83f84939cbd0b931e14a3c8993943126782658f39c635533c431e77845d9f2f443c5e9ce32633e698c48c4b3e33e629cee48738b9b3ed28e530409f1b333c37a669861976f553304ef1713841e24f85ab7a1a530c6145e84e8c527ccb3041864eb0a6589b12ac483126597a3149939c5c4eb0d28d299a6098913272aae3aa1730cd55c4c9de32e66d4f2be2e2bfb8a0cb166284e765c658d299e1cecf8578cf1dec98d30d35fcbd065a6613aab99a608578cd16a0c2b92d58738bd196f0b3e1e167da91c91b97542f4315c90cd755b564c6ad8d073b26594d5973695610b90491f21ee4cb921722ae5e9e20e71333bc31ccf2f4c10bd325893cc3843842d4c49ee304cf0659c2698c48d33cd1b0b185e85e8b5172779a637a7585e9ca1ab37a629ce0c31e4b89c2e4864c7998a3345e85e9de394c1445790a7b0a2266288b8c31bd5e4738c53bc30a999ba0e723ce50bc8c53bccf0d593237a0992f4e718a33c6e982179304e51771995cc45d8f3461ce594bb98f65c69c6d58f0c11b35959753d750e73465e57f0bcb920c9725752d26640999ce26677aae5e982c499613219339ccbaea19739cc1062b261cebab061975d4c1aca1ab7146f429ee1b2609d39d57305790bd1920ef2f4c162465caf865d572bebc8bc9df05eb12304bab2ec7865d8f18f336ab86097564d4f4ccf30cf31e3bc3be7390f4cc166878d31d619664cef56c1ce3bd5b68cbf8738e10c339462a9e1c91e57904c9ce5c45e84c9ca17a77982888264e10e48c15e43954f33c79832ce10c53ccd346dc1))))
(br 198
(br 110
(k 7 12 0x1171930991d2ba91118555c53c7dafe6384446155731cbfb6a18e2bcabb0a34c5d5991e69988f89f1995fcfb0ab0d32ead986d5751ee5ea9e6a847ccb1aa3667495754c1ce32d170539e6a786588b0af30c2bc99176748799176bc3067391131e59465966073b1e5958518f2cacc8bd3ed61)
(br 94
(k 8 17 0x5daa6186639ce3c42a6bc9ca18e394734c28314e7045942619e21cebc862bd66bc5097677873a3ec2839d857345e5a954c2e5b55d42eabcb120bc9e273afe16a09939c34d750439ce7b8e51243bc23e4c9ce3081162657939cf1584cb1b50af2e2c281b539d4f3144cca7863d4f11229e4c9cec2831e7398353c28477a66e68b89f6ba88f9a30699ce3dcc50bb17139cfb58453c7dafe6a86195322e3ac6c84c8b93266d42ed611d6bc8558ad36a72a220a13dc5c47b98a18a578629a618f6bd750c70eb5d45d4cd067ac257857b563dc584a999734c55cd59b22ae5c4f15e415ede8deaf22e22bdab073af2ba8579ab0c71aaba8a9af2cb8c48bb97965c629a6998579751715845c4d509534cfb3cc3dc5d8364615712ec4a9f62e245c7b8cb11733c53cbf9e6e187985a85098629ccf44d1b)
(br 70
(k 8 16 0x1790f12d439411e61ae239c19e72956c7815672af25c5530c51b22f272a2e0cf1f21726c8e55e4cc86785998a579ce34c658628cb16aa9827cd92e5930cf16634cb1b4e17216a6586fd9930d7f0d316a314618529961d634c45ccf072a26619b215e33c5c4cc98616a658bf97134ce7584e90c518615e3946199e0bb6ac30ce554c3941de39dab5c4cb0cb2e433c6185799678aae08bac2728194da832c792b46c9cabc8314b08d95e4d385e5c537a69da336ab888b8ab077a2e39d612fecca222ae2e230d610af2ae998394c31ce7d8618624e72ee99ab62f658439d830658d930c73861aae3dd7153c56d7f3542e2594cf06c99ebc8bc96a31e2f25d97717929ec9a2e2f20a11ca67a26618b8870a2e2f245ce532c1966788f86ab5ec2867a9e5fcf708b89f2ec15e508cd1ca61813e6c97f2ecd33ed1b)
(k 9 16 0x54c3cc7d8c70ef54c32d990cb5e575072aea8d816aa99962ae16a32d8f1b2bc85a8a508f53c53ca998a0795e4c33cc3cc14e6c8c19e6619f6b081616d4f35c4cc8cc9d615672a2206139afe847d4f0c31267d97f6d42e2a7858463d756ccaf8f33ec55cbaa6656c31ea791f2ad853547543c5710fb0c7b2669ce923e778e514f39c47c3c4c532c63ce91f6ba854ccf15339c618d555d851d51ca1f630d855fc24cdf93eb299e34d8539c4a8668d55c439ce553c0d533d4f0fb39da314e0da19ab8895196394c30e519e18a738d31968bac21ca53c7d872b462543a430c739ca142628999e63dc4cce71b33ec8b1426a8c99a60a1394cb6142cc32c125a358462b324c82cc74ac21aa0c519a3c8f1585710668cf1aab091b3e429cb19ab16119358ce906f54f64cf314f196354d1afe1aa3b2d5aae1ee3ec788e91a68db0a5a8354ab86aac23c8558798d24886ab921aa8d81a5e13921884590f1427886e57509146ce907d8c51e45c83a5331f65089966408f55ccf1993a454c2acf33348d8388578f71e44887b9c9332369aa7c88d91729e0af3a48d98e2c65dcb29a64ab9a1ca1ca888f30bb0af39ce901e4c3394798264e50659ca3c9ce0af39c618e53a46fc6199ab08395612e41e439c32cab8f2628e91ca1963a58954c444748fb1ee1961a6678c33951b11f18e0c715e798c31d534ce71711ce658ab865b12729e20cf724f95e4ad))))
(br 178
(k 8 12 0x8d846d930e555d850f91caba869cfb624679ca3cc889892ea12a175326679f22ae729823268daf231256cc2b3214f2b4609a90ba8f36245d4c15e43cc8d8d561463c182355852f2ab8c78b90f3196638a79aaba853cd517330a6ca360d92e65d58f30a356c18c79755ed61734bd199063d755cc5d54f2b4d48b997b306b088b8c129e0f364c3bc79aaedeb0a2a6615790ab96163c585830c15ec29e3ac7d97a3e57511b22217ab087c982bc8c79612aec2b9a668d386aa9e0bd734d08b35843ccb0b0a0c135430a694c1584fb0c11aa1112ac2ac638b330517664dd)
(br 194
(br 110
(k 8 13 0x18e608af22e33c6195f3a4332748fb585e90fb3cc2c2f486f58f19e47da354c2667995613315ef49aa23e2ee14f64ce72ae63889853c8b39d610d4bc223eccaa609d2ea7395711f2ac3a46acfb58431c7d8af29e2be53c738baa66609aa266a9bda4c8749573560af53c15e73a660a153c73879a6660813e608e7284fb0bb182879aa1e639c618738b3073a2e74ac24e8665bb0879d2d387399b2ee65829e73982ab87395f21ec488795f2ee60d7f1831863ed6131c55c244d58c7a66ba9991171571e69990f30553014273a66ba9612adcd)
(k 9 15 0x1b52360756e43a4a13041c4628a1182248ab839d570fb5fcd51e423e6a86a9d239cf1069312ab97f1573bc7d8eb0a13cc354f11e1382748348e9624310348920af2fe6a86aaae3c9991827cb9a0cf2bc3541f66ab1e50830ce947c13a6382d4af3543557f39c394758ba9ce31430d1f32c29e89a361ce182638cf1aa0c739c75ae2ab8c217539c1d2739e20e764c1d6ba996a9867cf10f354d891770cf0c118a738609caa9aae0f3386c78bb46d790e72a60eb284879e233e69c5e461b1e45c63d530e70b51a634a6c9f260ac21861161825098e0c3284f10cb54c186478609de182182ba9e2678ba9d6365570e72ea11e47cab8305753bd330c19ce63caba9e0e7314598f9584304182509ce7d8e48a78599f660afe6a8d28e792a6acf084886aa66ba8c48d5aa62f66a97f06d13a54d7508b08b3ed617242ea348699721c4354911b25587c8cb8998c339ca11660a7354639f6609e61173e47b8f30d93ec33c354f32851b1a31863ec1845e55317231e30c5394f3c45ec60cc7a9e0c2998fb35431c274309aa21e788354a11792744cc8939cc15d42b46a82a67599618639cd5724394638779aa1aa1975e5531f673982ab8ba869a661974cc5e4c31242eabc8a13c432678878aeaa786a9f60a99ce14278af22cc7d982798678f314f44c5da36de97a2661333bccb18e5fc1821714cd533bc75aae46c65c999e631e45cbb8f33ec3cc55cd50d55fc3551b2d40759af32d7519331e65d5754c3851b5e42ac5d5532ae1ee1b27da361f61565a94f3cc54c45c7d9de3cc99982ee8a991b0e12ac2ead987dac279863d4f1613761eed387d9e611f7647e5975d5b33543548dab629e0c335411e61ac22ae5d5533bc28cd30c31e67d85ecd53dcc1734cd))
(k 9 16 0x1d21aa33c39cc70739aa32d33065a9e87957157266382638c2729cd0e73121cac198f157382a9af2072af222e67aa646c1e4d53e46d571189183326a98628e495a30443cf163c31264d5374415a2f2a991b18460b820bc89205997939d7b3c47d6a4306c98c199354c43d8f1e20cf1a41a4f10f8b925e44914f5c47d1131ce65c65cfb2f22f25ec3554f0c73ec18e738c14cd930cf18a7c8c2da8678c1b2e739b917b33d8f3360b9b4ed294219b31e196bc9ce2e653cd543c39ccbb8221ec48a78135d165c69cf195368c305890bdaf2cdb5214f1f64ccd51ce266699f2e68638d50e7734ad8e68e8b2e1e2142e68f963c0c363d1f38273a9e1e21e239dcd45c354fb7b4784788c111b2c21823e5b50f16e4c4b9a39ae0bba5e8bd8c71d12ee2ac60b6a46c68d53032c75b466194f5842f47291b1f20e51e47d0729823c23e9716d47045e4e532e0f93cc6ccef17b18e222bc9ca2a6354c12e2da8c2de83ec999793cc186cc8244bd3cc6a828599304ef079922664eb0cc9de122664eb7043bc3ac931992bc304528912f463ccbaae7cb9a6687489110254c05098674911040932738888cb0c46098ed38ab1611cd3541ce618cf68c5dcb9830ca1182355cd1e60c356c264ab1b520456dcd39d330cb9d219e56ccb18f585176641ce658d518314f354c4845c6788731da97341f41a5cd182da8a798f2ac1cec199358445c99aa65e8658618b09ce4c86794f2ac33d53394dd)))))))
(br 169
(br 190
(k 8 12 0x11e45c6189f34c2cc6a8e50b3304304d31970c1132c786093e67ccb39c2b6778eb5bca79af33e63ccb0a791e1af56ccb19f1af63cc139d750cb1af0639cea7b821d61ba394bf17931c3143146598218a5a8879660dd6bcbf39d1164c3bc39dcd0e50598952f4709d609d3045a9ce88b123561566a865982185354284629822d43bcd798e182614cc9967386a86a9ce1672f24a863cd335e5597a1af31e73982c486e86099a1932d46bc62979304e704393e69869873982c4a220c16bcd48c998f35209b305a3705753cc704182e08658bb0c308f31265982d7b0a0c563c6242eec798932e60996bc85e4b393e2f2888bc9672fc2fc394e723ceb018ed5af2356c799619619673b2e19a17930cc71af2f24d9820cd3046aada778638d51823565b4bc9860976ac305c30c16bccb0659de32e638658c527ce73cd57)
(br 215
(k 9 17 0x356ae9850d331e19356ccb0bcb1258ce763421e2b6698e76343121963a470b1a698728ad16a314ae83e88d13a2b4b1b7a64ce70d3b1a64ceb5e407491e879a606395a304c316a2cdbb23c624cb0a11666645dd8d69ce717921ec98c99d6c2a2231a0f9332c6860abac48bc8c115d625850ca98511f5757969c63477830465b7a5a4e764cf30f0b2a0ef1cecb8ec9890f91ca56b2ade85f8c71c23342ec3a4c33942f4b18624ad394cb0cb1ce31cf36343ad670c708f1632fc23c17a479962fcc139c22ceb0c6873b7abc830ce758cef6155706597e186889171bd43c32ade9930cd6a419a5e8439aae69de15a39a32cc997a1966e9ce0bb43c28c63cbb0c332cef0bb3ac34c659e61a63ccab0a1177069734ad034b9a5e84e8ae86597a508e395ad98508509a9196ae85e96606397ae695a608314f305f92264cd50c332cab0f31966e9cec28758ca8394cb17a3059304e8c33058339c44460c27443982739e60c306597a374c139c39cd363d4f0ab84397e758304cd0bd12630ccb3bc574e90cd18f34c294c73cc18e7985e8c7aae568e90bd2ba658728f917a15a5287c8bd27418f32cbd73460d5d304e75e575)
(k 9 15 0x1ce1cea78dd0e7332b68ccb0a30a39da71a72dac781c2d3af2166374b69ce8885a8b317e374e90c6b526641aa8f873aee63d8519f0ef63d6d07386ea3ec296d0c7ada2da8fb3260839c60b4ebc816a69b1a74ad61d231a374e764c64c314a79791a71a75e4c78a688860aea30acca3e67c3558f11f3156b06095b2f25b4cba3e1d2c798655c5bc634749466988f847c6989b30463ca35ac2d6698b5aba74827c7398f2da61aae77869cbaa222f23a4ba96d64c171614ad0bf3147499755ceb0ae84f9a72babaaf2069863b565686997a335796341aa5a8d90ba97a2d66e98233469821c619ce32e668d33bc27cba873a3ecf8bca9e14e34c735750e9aea5586698d5e58f61413e2ae638ef304c78c7b3223eba88f9a608b3326186293e116304cc9752ac31d9339d6d3cd9b0665b532e6a5dd1750eb16b2ae738558d33ccdd614614b5836677b2e68d630dcb2e6d5990ab98f615750cd1112d5a963468cd4aba0f362464cc7aea1892ac63d750c5445995b569)))
(k 9 15 0x7d82b45f4f918166c6ab7a1aa6045f58f2bc5f463c6058566c7c8d52da609e616d0c515a32cf11855f5bd0c710e31eb69820c7182bc96d2bc10e56831c8b196789d20e55ecbe8c7ada6a9ce2fa3bc788d506cc8b69cc983a5712dacd86596d3c41e2c295d3046cccd8990c998e63c3ed9b1ba60afa182366336b88b8982458be8c124c2b463d7132cd539c5f4c98beb1e1aa5f4b7b3634e2f2d98c7afa1976ccb8b364e866d6f1aa1b365c39d9b0ad2941ce74b02638da8b8b661d2b7873b1e5f4af02e273b4e66cc70e28e966d6f1aa5f49d6f40dd6cc64cc79cebe85a86a8dd5f59b19b0e75f432ebe9aaae86398f2fa64c31cc79ceb698279aae0b7063b564f8e4863abecd8639867585b4ab15702ad6d3142757964db517930215630c65abad385a8c10a1066c6b30cc131c2dc509ca37a31c374e52ac28430cdd0ab314af5f4e70dd1b206295e15e66ade1812bcc70cd27413a6eafacd86e8c709d376b78cdb4e618638bd1ba5b4be982179574b684a8de98a2bc6eafa739e68882dc639aa12627cd30b71d23bc75b060eb1a65b8ab3e40ef34d8f18f3ac63c758e960cc30759af18f34d7d074b066396f16f0c79a613e6eafa30263ba213e3822e2bebb217d19a34d8f15f30663d1f0579225e91e31e5f4c1047caf18e558d99a617d63cc165cd50be99a17a69869ade15f2bc608558c314e3058f0af34cd53e4f318d0e530ac98d7b2e1ba3cd831b93046cc14279b0656c21e568bd6946145e9a5382c98182c98992f5b969c31a2f4f318269d5f04e8508fb1e65e922d398e2fc1f44889d0fb394b7060c48b4e1b960d9331cc79561711566295e0bd156d39a60e697a32eaeb5e0bd6d55f304d506d57160c5c5970c71e632c6e4c15ecc98d98d31cd182d7b463461b33cc65b2e0af3cc63b063945ecc19aa18365cc10c71a76e5937046bc2f5c10c1057956305af0c5705df63d7d39d75))))))))))))))))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro c hl hr h0 e129 e130 e131 e156 e154 e152 e162 e158 e160 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
