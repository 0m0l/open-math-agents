import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true)] (rootF 4) :=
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
(up (br 174
(br 117
(br 136
(br 99
(k 9 16 0x15227458a321bacc86ead213a5c84d96e2d2ce8f52741ba4e99a1165e93629c66922136464b51692c43b42fccd13a5487a8769193343347a93a5c84d8cc84599a214b91525b8d616e27444c9f8668971a65b89d2e45389f97e17a0cd13f3b5991a65c85c93a79889996b385b5a71b11b13351919d0dd5fc18666a32e48274bd1ba3d589013a5b9baac88c99acc8664e52640499e6cc99a5c8898850cd4644fcf30f32e42b25e96e4881c51b27e30c5e85e93a549420ba05db2a6e99d1695649d0e52b25e82f4dd214176ce8a12b25a8a90c4991274b93a434e7f8cb1e657c2c40fe899e613a61afe0f51ba214728de3fcaf96e13217f214531e613a2d4cb04eabe5b9ce0b114c6584e9325d82c4366bf9ce2984ca3616a16a669e604093a6e8cd2dd3f2cc2143324f8b72745642ce408a11852e5192d2264b50b50da214e90f51225a4244ed2c42445089d394122769672da2e4a9060ccf186508850e227413ea985a96e33c619221991224f8af99924c678b70915b4b9065071142c28c28912e42859d56433c4f8e48aa2a68d87108321c2c45b966274a90b099d4fd693348f)
(br 73
(k 9 17 0x2360813b4b9081027d9934e46ced2e4910c1942728368b92a41ca748b31422a45c89d30c08996d306af97346cb388db1633ab099e5e85e85198b54c31653a361ce4e82d4f513a5c83cc5b972b38d68b93a43a4b39691522dc2d49d172479a617f2cecc846ce92a651c59b0a61cb98d391b5fcb39722a67a9612d41f45a8b91660c893aa99ea1b4b10ce93a54cb097a2a41dea988f13a584e532c5fc284bb0598a14fc0ca4ea265485383ccff2fe23c8d966348538b10b39fe54c2c55f2cc3fca911327e54ca115f3063fc9d18b16d2a4b397f0a960c54c6794247a323322c229c3167f9612cc69152b4856449050a32488a90f319630a60c22c678b70ed14e4fb1661c6b1675fc44c9f83b9762fe53942cc8cc8fa1fe1876647993e0c644cb71475fc16ed397f4fc2fe9fab2598af9832b230a2a59923cb93342dc5385a8cd23c2dc2348f1992c2b39722c223c594af97f2e4cc8a99ca05a8bf8fa739720f32e49f1612dc2dc8f4fcb305c99a316468b68ff2c2c38bd0b917a698e569416ec588f2ce316624b38fa21e2ce9f88f584322334ca8fabf822616673b4a208658c3164195584c59663e827c7d23d9d274d9)
(br 216
(k 9 17 0x37a4fccc9691953a41b2328b7196548b51862c4394871f42fe8c88cb22364cd23c364c89ba1d20e517733519033d83464245893b4ca91ec2819a34d1923cb48d95b404599e8c9691965a8dd17a0bb93e8c99a7a83b4b68cb34a5fd8919a1e66c832c8b05d9ad5d47b0cf4fcbfa3213e39cb385996e334ba82a4668d222c3646681eca92d422c11e9f9524887993e8c99ec58bf83cd192fe13328e5bb66c59a60b30b7335751190b36ccd308b1a633cf50d30d362c6c86cafe9fb4e2e621e6685b8cd1e639d851860fa17f44ca199a19e7a8668d903e99a3649f186598fe05d11a548cd0cd1964583e87511a116548488750fa6c93e0ba19a3e88d18659a3209f19a488668234cd1258508f11a17433c752a4ed664b9047b3a1423cd8518350c50d8b05d4e762c13e39d8b5b467c6ad8931a3ee62d991856bcb68665750e734d9d5dc19667c9f17eb985f90f0d919a47b0659834cdd0bf11e728cb1892f42a413e478b1464cd21d530b927e2ea1e64599a16e6e9a505b85ba862d9ca119334728669ba119334cb21c22c2e42ce47916668549ca4fcb33fc3b409f32d1327e5e85c96a17227e3b416cb916d33a5e87691e5499e3742a40a1614b514315f23cb933c618b48b92f42fcdd0d32cc9109f8b305bb16479522f4588679421a630c990bf07d17a679d27286742846445bcafb0a5c9dacc8c195311317316ec1abe17357dab1910b16b56f15f2cd193351b)
(br 47
(k 9 16 0x24454ca90e5152b783b4749525b85893a16f1e68c8999d22de548e72d423c236509ca23639446ced2a45bc232b783956f60cb48a923c7f81b4a71592843ea365a99e05d4cc9da6793f17617327c599ce488699525c8274d30d330ab78699891d2b08548c39a65c97a05d9695bc644bf9672e4f51951727483d5890f54641623e9d21d2ac8991725a84e8c389d54c5c97a1726545e95217354c5b56f2c2729960408ff1ce5f9322ec0992fc9117658828c5993e13e3167393b2ec1872e6a993e17f51cff0438bb27d6f0a9976539961622de28ec595327c2324884c8c67f8598bfb167397e4e8469915bcc59892d2664ca8f50ff5649d0e5284274508bb214b70912a6584bd3742fe33c2849f44c27c5ba7e2361521525b8548cf2c58313e31a5bc27c9d57c2de4faa616f27c27454c8b2c4598a93fd1904cc5993e28c538bb15213e588cf1a56919b2f65cc2f64d98d46c60d992a61bab7ab218d2a43fc1f44096e0a3b16d68b9a7e4f88f07d2ec27c4599e27e27e4f952cc8ccab22321e63fc5ba7e13e306c291e13a5d827d9930eec9225c99a0bd394698c189f8d3204332bf96f27e27c1ce69b0e5c8bf8d309f1852e5870bd395a51142dca38cf17e29c4f8b530613e5e8bf8a19733949f9873fc1f49f8548bd34c50d872e41e69fade2d839cb50b72f41ca398c191e4c82e87d11e19a27e3e96e27e4f862d872f4b92cc2e4b785b8b798b1f5fd0e707d1023164fd6f2dc5185b98b2de4f89f94e28e39c39d952ccdd0a38a762c28ecc98d5fcc1b9a14727c798bf93b2de2dea39832dc2fc5b8b939d6113f30e14e37a998c3a8ec58bf94731acc8caac260d9d274d9)
(br 229
(br 84
(k 7 9 0x654b511314e5e8bf88f2ec33cbf189332684b94fc8d8b92262ce2e49d91e226b684e8b939cd30b90ff654b68e732c46cba9735d57f39a36851d756742268d865aeac2b3233a332bab9239a614ba99d68434c9f89d5a4cd)
(k 9 18 0xd9069a1e4385d85399630c7f10f25c3a4b38d397233a2855313f5bc8d98b2fc2242245c9690bf2451b33c1ba6988d97a1ba6182fcbd33c2ce7a8b399d2f42c4699d25d87527659c2fca31a629c2c4b3874976658b39866e93a232167464d31d25a8cc83d8768ce23c5a87d33cb918b0a7316508c38fa50c2e430a8d848972509671991851242859d23d590911a446c584cc96227435647853a363fc23c9d24450c57dab2665c8a993319b1fec58b998b57d6f46414e2c4695a4cd1a50f334ac38b782d91e698c39720f32e447a7e18b2e4584bf99931a6245fd8b1995ddcd18b2ce30c539ba1332fc5187d19a17e5e85f98617e6582fd3323c34a62c8f29d9d274d927c4ec284e70748cab16df93b2ce5f85d94e1762fc659992d2588b519e0cb674564b52f45c813e4c8b114e6e89d9762d42fcbd1992e41993b4b917a6792217e2ec47813e5f8cb5a4691720b92ec2e4cf0f52c42e4bf664cd0b90a317629d8706797229c5a8bd34c1762fc9913628c53a7e17f27c2fca30fa26c658ce96a29c9d364810564bf2841764e9ce2d429c5d99e1764c85f89b0ac97e32c8717629c6797a09d1c9654479d2588658a70b51624789d9323a460c7f96f59cc339417660d5f09f51c53850ce728e3788f08f3cc24430abb9733166985f86991e668c28e4b222dac49ca14243c6148c99aba86e8508b13946c85889f335990ccb221bf27c668e762c28cafae64eaa60dd1a617a6c92227419962cbfb7e1e6b393b6544ed6d0619b21b223c9f0c3464cd58421e6186680ce3e99acc8b51220fa0fa4e9b24f8d30d91861b26986983a90f3659939cb90c30b513e33547027d5f334a746c0631ce4e9ba2e45a848853a361724e88111a2d20b647962668e50b5169334c33fcb3))
(br 34
(k 9 14 0xed11e5c85c9521d22a4cb19d19e1967a96a1521727497e1521222e4cf0c4ab24e97a2da7285886342fd9d5649d1592f4dd0ac97a1ea09146c74b3a5a99919d274624cc97230a5b4734c2972549a609f734665851671852e473434cccb0ac5ba217a2759d04e8c29722a62e49f744b31991876847d09d02664eb3a614ff2dc5a8bd172ac9b23162de5853f18518546ce6b3213e1365bab215f15323c284b327c7f85bd3309b1526642a58557cb70e0b1a31ab08c696f306cc83fd99614b115f08d94226c44cbf62ccf46427e4083e8cb0b726c538bf18b2cc5e8c58a727c9d364664af9596ec79b761a699b8238262da7614d684658531a564ccb9a5b4316c29995845847698768469469cc19472cacc8c3b42ec9726682ec5f8539e631669b760b734d7f1690bb665430e50a913f2d4748e533c2d2464b534c464cd23c1ca6c86c97a2d4364cd584332b08335616346acb09870d319a32d99614122584b30b35b47ab120f52d4614cd0bbba26c8a96755306c9ca1b25a8489a7286364cd14310e19a599527f857d6519631203397f33585664ed1993645dcc496718b5fcd306c86cb069f8a903e9220fa6cb3232c34e4f89f84fb32b099a1895dcb698534d190a905b86ed6527ccd152cc82d55f32c30ae09ad34a31611a5389f664d9312c39720a12d416aaf9721da65833ca92f433ce50cb2fc5dcb496d0ed614394751726984c9ba2c2142e49d91d90c5ade8c84082de47a3248869cb9285850ed5fd99015f3cdbb614a197f6646659517f2ca60d9d2a4cd46de5)
(k 8 13 0xb91b21022844889916a7286c99a2e4d91b25e9a62fecc972668ce9872d42fe5ca7e1ba364614b506ca7e14e699721a6b0b761a62d42d4cf1192fe66a361b35fc54d871bb1bb62d772ce2c25fc67b067282f4910bd394244b91612de2e4d90d92d266b4a2d8748910b113e6e8b085b8619428d9532f41864c87497a132488749620bd54ca13942445899a4382d466a322a6b48c497219a1a630666972cc9ea0d954c54c30ea9a8e69860cd915f34cb905e9b23353f15f0bf27e23d61394334ff05f9ba62c284e5072b6630d7f0c32d4464cd46cb3)))))))
(br 141
(br 178
(k 8 14 0x6e8b48469ba3b4a90cf2d2564bd0bf19e352564a11965a844c4798e5dc6e8af8afae62bec18479375dd99173564cd0b3172177614ff2be44c57c8f1a95c4b91873165dcc1912ccb3a668479ca12630cce9692d430a2cc2f59d34c638478ff27e66426c26c93142af85bcaf91e2be5dd136c4cd02cd5f44c5dc8f32c3cc7f8332cea7e498c3314a917428457cb308f17a30a0b75cda931491286122c58245a928e5657f1190d8b0a46462b525a86a447b0a1bac89a107f30ecc9524c82e4cd1fe64433d431695fc5648c891734284dd1591ba3840bf38469a321c2b496a33211357ce118b5a42f43fc3fc81374ccb52548599593359d0a11d962ca18dd26485091322322549590910e0afeac8a967464436e9f87699ab998b66575)
(k 9 14 0x4f8d31262cc665435fc6b57b11335e2a58751c35eba87faee33d531ad3461996b45fda750c332d6aa6b78d897f18d0d8966c8b5a17554c5fdb323c54cd6ada3825fcd7b86af85844cb5219e74874ab22fe16e3a4d8b5a1326b46b4e972437026c2e4976bc9b99e38e1a61362dac499ec593757c2dd6f09f1a630d7f18c6bc1a528466a8e5dd7f177074b16a399e35ea9a260a10833ccc71ba30a5bcc198b33c19ec585b4a9374628b32dc584cd4fcbd13f13f33c2dc678d9b066846fc54d7757d7b68513079853b42bba7e2264fd7f0c717e33cdda8ed495228e31667854b42b4822ca395331c61893050a8e4f8cf3a419ebb850b065fc27eba96d2ee6680c644d7f57c14267aee17e33d832445fd695646bc54d872fe0e1afed58498498896accd1132b214e33dab2d470cd5b7e6846fcd99ab2a55f0cd1af2fe57cc3a2616a13a74b5aa3996ce8d08b78934645c8679d21722659909d2deb481e6d099e2a63fc16ed8abed58c6809357cb7765ab1c9332172d0ade1262e4749a133c2fe4ead2d689a23266427c5a4b72741362dc638a757dc360c3cc1665b99b1fe19a0d09427498e79b5636257c7f94e0b766c798ff5bc19b28cbd142332314748b909f26cf333c0a11ba28db1199674b70c73cc2fccf60c2e4cd9ab016ad59666686adaf31cff0675ab05ba322e58d3346989b870b5e29cc757c6342a44d8a71726355f33c31429ccd07133d8324d3f0d899d29c3b4cf06c59b33c79daf2dc19629d5f17e6bcbb8628ac97a12666c16ed8aee5485c99a67b4235e126af8bf159244a1126214548cd093136d799e2be2e24e85489d284b72fec181e666cb70628e966ccf0a760d3f17e17e33daf0935fdab44d73))
(br 121
(br 108
(k 9 16 0x9f2be14e204ff0999ab4dc7f8a316129c3fc9f18613e33aaf966081166b088509f624b96642cc62cd9b56564a3afe3327f8d6ade5b8b091329c5fc28cff09f23c538a39cee5827cb309f2e45e8cc8c4abe5fc57d8317f5bcb717c26eaf98b11e16e2a4ff1672fe17f2cc2dc8f62c9f08f5840b357c4796e5842e49f39c932742dc5c8ce99e16e4f8bd16619d2fe5b8bf94e1366785b8b927c27cb36b433c33c9b13e2cce70d7ac22646bd895bc2d45c833a4096e54c5b0409723144cac213e4e8c397f4dc5dcb384f9595fc5fcb72cc5645c4b75bc8f3dc59c5b867ac20b762d7f2a612e1965b8a75bc0de17a2fafe2be5bd8918933c5bc67ac25c85c98b2fe2ce2dd610428bf9022a4b72b2b7857c930b71ab24d7f2de4e91e6983a5a70d59ce0cdb2269dab2ca5ba6e03fb625c4b75bc5bc9f1833424dc7f85bade16d30a5c86157f1712dec896d2ddab6242ce24c66cacb1a126b2824c3f90212647b565b8bf97728c2d45e99e1992645189f16a2e2549fece85e89d0b728c2dc4e98a1025c84985189d16d264644912dc2e24e9ce598598628b3204b50b71fe356d98b38b96849f5853f)
(br 102
(k 7 12 0x2442e2bf971204ed3d427c659421dab99655d5990f71a611e3fc1eaba8a13b4b8b32d88b9999276b081421fe65b3a196d8868451b3a6c5730ce8d36c5656a4ba8314498a16746589f8e08e8b3ab28b297333a65aea19d23d3b664a9050d7371462cbf9996c43149d8b35842a4c383fc6962c2a5531656642cd616745c4166b28bf9ea5b4851b3584b95a450cba8619421425e8508488a11fcb30851852e6ba8d2142126598c76745d4615d92e559)
(k 9 17 0x6788c96113f2cc5ecb29322f6594cf31414226ccf0c7264b497a18628c2649f14e13e5e9ba27e232ba847b0e30c3d4624ed33cb90b916e16e9f96f14e1026786e8a727c2e46298e1020b7174629ea3b48f34c34c1664c8d33142dc699d210a3a4cf0d319ec487498933a6581da5099e32c73aea0768c50baaca5c9426785bccf2a65e82dcbd34c2de6993f4ec11ee199608f1665c8d0a6e374e76c42e433a5d4bd18a1375d4b933c658d324c366685730d49d226e33a5097a9f8ba8ba9dab28ce84c98a18aba9ce11e11ece9750e71675948734cc72a44fc0fa5bafe1612dc8f1264ec479733a4664990f55a4664b78ac89323c22cff0932e24f9720ff13e5c9da03b893106599fe16e1fd6f09911624c8f314312b78b7ab21855bc309722deb4851d7f1475bd612f434e49847ade11e7f9526587f8e730c33a2deb398b2f41bc2f45b8be5c85b8b93a45383b4a923c39c9f88f126629a60e73141fe624bf8d6aded499618aac8698b309f30c2de4f8bf85bd6716cff32dcb13b0b75cc5fc264589fe0c6ae657cbf9fe5b85987693e1d270c5096eb78a732c5f374126748c50419d227e628a72f45085c9ea18a3a42e42e4628a96ac8f05491ece8bfa261d22fe89ae6658b482a4a12f45fcba9612e44cc23cbf9965ecc539cc72741f4428a10a14fc5d424c4583e96618e4784c96e629ce1d228410674a7e5e8739862a607a93a2645cb5ab78bf8b915954c6ad6105b93a5656f1593dc22ca923c26427423c8b3a423c459722a4ff32c2760eabb91e62c6ad6728e0e96443d4b2b165cd5f1614fc18a638998b923c24c2d263aca51c5e8a39cec58b9ac2bf83b48f0ed16e7a8bd2e61da9d8d89755956f34c2043149119d1ab625190c533ab481dac494232c629523125c8315c909b97a3d589089ae65942dc409ea8caea17a32d6133cb5)))
(br 161
(k 9 16 0x7088f2dc7690f39c0e75fcb727c2cc27c7a8598b739d7f51c61c4ed732fe0e12fe5bb0633c16e18ac19ce2ea67ccf62c1de1ce3146cb32bf8668cb27c3a4cc99ea382ca4796e0fe27c1fc4f93235618ac19af23c6fc1ac4cb06879ce2da5cd3b04fb5a30e6b4b751c3d4cf69cb905887f4ecc382e53b3b411ede8baae261c23ced0f5356595ad1ab1ad1ca3f83f9760bb6658707f19961c8f1da9d96e3522fe698ca9ca644c38d49690cb3a5ad51d6f05bcbd8ceb0640a7633c21e36467b427380e56bc6643edab6856f4ecdf8b790f19ec19b32dc33cc396f30619e5bcc39b232c73a8eb08658658f533c32c8f1ab2e6d982e6cf85db5e23c73b06635591690cb3bcc18d4ade0cb6bccf1cea3aa60b55946284e97226427c518b90b99c26749d0b5264cb0708c52745a8cc99a9d83947b5fdb327413a6cae62eab2862a765b86c9322e64eca30f72ea22c2dc4f84c96222c9d16a6586598627613a5d42748b10a3324c8b532c19a42aca5989a0dd2dc9d813a4b85b2dcd904e9b2618bf820c9d16ab79961ab274668c3276598c62fe0f75fcd59b259c6acb29964ec8f0d386caf61a513a6cafe5b81eebf9732ea659521525886c96a17f2dcba85b93a13a5498a0dd2745fcb995216a2a45ccbf93a629662fe2ccc339cff)
(br 116
(k 8 13 0x28e1f45cd951722d5b10728b56440cb654b56741423e8ce96a0d0abeca8499fe4eae6e48e6833cafb2a2be69c7f30e37a684c1b66b9832c7d674a90dd1b36142759d0c39fe356bd8ceaee3226755319116eb796732d8b2ce306b79372a61ca7f87fa7e2a613a7f8685bd4dd9d03e8d9b0a5c8498a127413a5ba6ed59b213a5dc564734b730ab79531873569b85ed852ce5bcff4ed890ff34e2dc1cad99a10e551cbd0931fe5dca3996099394395834ec2fc32cb717324c5bc6cd831696853b02dcc71965ea8e4e8d28a39ab27451cd31a139411e7293f30e5a42f58916627c3665b89f93e4e9726cac213f1595d4c71fe4dc4cca396f04fa8e9f85b8c332a729873643526e8c18a3a2628e4998e30c16e1267fabe51c51d612de65831cb71a732c619420b927c6145c89b89b9712e5b11265b85b9fe0934dc7fab26cb5626e30c6344ddab3fc30ca12de60c6ac9b86ad375dcc19611fe5bcb75cd7f)
(k 9 16 0x5c4b92d21325a434c899896ad7719d60c30c34cce8bfb6661d4709fb62226a3aee19d59c598d99ca664c3b0619959c9fb6661cd78ff62c17e34c2fc13a3796689b16a385f94760c316d88a392660da10b6b9261c7f9a70734e15ddb304e8732cd473064c823cb7b0630cc56acd917f1776ac166d59770b334d3f0b335e1665f834dab2e20992cc6a4b92d2d9afe1bb0e16acb31a6366e18d9926c3a8e0d9332bfb067386189f87f97f6adb31ab36e6bcc3859d3f1af17e7389f9ab1ee2ecff6cda10930bb685a72de16f7a4bf9b360d7302cd6f69c34dab0c30b35cdaf1af5ec6bcb9b3a27e31ad78628bf5edb31733125bd67034db121ed08ccb5e3a6b7aee60d3b13b0c55cc2ccce83dd3b5ecc3b423663fd53061b5e6757713b2ee1fed98b99776645cd8759c19d5ccd7aa630e2ceb99fe0e76cc5cc599fe2dd776ac33c1ca274c313b2cc2ed732dc5ccff5bc39c3644cafe5bc2cd870b7966d787398aa3815f4cda715f6ac166d59af142a996f2cec4857ccfb4e30abb97f0599a70a931d5f0e4b663b4334ff0b36c5536ac2ee5b8cf0c53fd6f0a9322b2a3202857331c5cd531735bdc95641ea2e6ac83e9672249d0b78e0aa6448479621622851933416e7a83f83d567274dd2641163d4991422de6698a38e35ed59652de13a334b7827577089aee66b56c28bbac20f5113334284e56ad7f05fd771fe565ab0b71f4644f52141f42ecd793a166274a10cd3157317710a2be5dcf52ca5cd672e42e46288999a3662cec8aca5484e827dd12a4264f50cd09931559675995d4cb))))))
(br 110
(br 108
(br 136
(k 8 14 0x31c4e815e4f8991632c25bc6396e2ac4885b8992f4d345c4fc6984f8b72ac5784896662c08a27caf0af34c33c5796616e2ac59a7eb0953065c9f30c2aca70cd18b1f456414ccd09f9023e8be5b8748952bc1fc2accd0970fe6186194e0be5b85bb162bcb3274f30cf17f2fc31c6694615e264cb13f11a5b81ac1dc5f1365b8a71562fe16eb98a30ab26cbf1331462dc4d98e50cab2865793e3324c8b72ce0a650ccd08113e3e81f49f1560fa4cb2a65827ccd11f14cb386d30c9d1432d63a41064c89713a5b84e9960d631c34261ace2dc2de6256732c2d641b16167254cf2ac2bc5b85b98e51ac67f8558c1ac216307d584bb09f2bc1a419c810471364e84e93e59827e27e5996315e27469254ab0599023125583913a48b7e02149131cb696618e17e5995618e124b695e30c9906895631c4e8c597e06392a1f5bd0c7244b69663a84096303e93aca8704810c70852ac99112ac96d2dce7)
(br 116
(k 8 13 0x3129b8b32556b10227462c05bad627d912056f0810cf0cf1ce57ad633a624b74dc2dc9d1f42bc61813e658d22fc9d05b99628c61ac67f8a98658af1ce2fc9d14731c0fa4084ec8128efc98958420458c9d0d30e09ad2756f0eaac62d2d8ac23e834c7d07d39cc72dc2dc2a4cb18618e2bc4c814ccb2dc264a327432c618132c4b3a4e8827fb2a2862de2c67f9376240993fcb7b9a2de3fc9d02349d3fdbd64426e5e8c49911024c8578625371fca1050b125fd950cb1a64f8e717e9d8caace2846445bd952dc9d7043127f9536146fc5085b9fe1672c6c48af05bb56634dfafe9b95313709bafe26e3fd896fc2dca118a2349d67559)
(br 121
(k 9 14 0x59c912ad6d2a642c598f513ab587a89d2dc2d62ddbd1ea9b81d4a112254c30c5e9ab07d2dd370b713b16e59cc32755905b93a2547a9fec48b585accb167314618af05f2dc9d051c815fc2447ab320b31c92dcf55ac16ebfab213a2b25bb12b788f84bade102142ac93e2de1ea4e96e2b27b84086f09147cd308118a2dd3f0b72bcab19d0acaca9f8ce8ceab21ea356aca7e4f89fb0e16e4e83123e9667ba6e16d26e1f430e4089f27e7a84f89b2bc13e2f959274b7017c9d27c274a703e93a0b65796e13a1f4a932c67465c9d30cff26419527413eb38a109d2ce7f95665840826c7a902cc8c389f27e9b85bcd59ea3383ea7e4c8a93fc2322f8a127426e102558ce2758b2dc54c33d3715626e62cb72f42dc4fc4e8f702f93a5bade27e1024f8408cd3dc4ea6e0cb275530ac93e19a4e85ba7e3dcab2cc8510b27610259818a59902102b682bc9151c24427caf3fdd105f0d5b7e4ec811671021ee598af167275a11feca86c47d061102b684fc6646adb11f5950612feb683e9a617a579320fa4e96e0972dc0be5b93a30e51811a5b8c527e4085b9fe4f8af33561)
(k 8 13 0x598518d321658c2fe3a8852cc990891892da4c8ff2164c88959c26c204bd2cc4684c93aca8674bd1660f72f440b2a31233a2bd9d17f62c7fb92b69af2642649d1f40fa3fd950c72c6b698a1122343fc810ff314274b3334342614a9a3e2bcb79567b85656f42c28c59cf519758cff1862a62ac7f99e19d2ce3e84c9663145cc156b38c558cff5841592ac7ab325bc31cb793230c28cb19fe1ab59c59cc55857f32c15e7f8254ff30c698678bd3dc0af5b44eb163dc6bc4f85bcb33dd6116133c274b08ab34c1022d654946274619fe5b82345483448d0b715e33ca9146b18c508509f0a7215d906d13e58d89274ff0408d13fc5ad6f0b19526785acb7234f732c6bc1365b96339c1568f84089b1ce4f8b595e598579862de6585b8579af2dc548af58c1fc578625632acf531231831b2e0fa6246d0f516eec96b274cb0b728c59c2545b9670dab19867f82045b93e2bcd326543))))
(br 114
(k 8 15 0x4283f97b2f4a91895ec5d8bd99e548c717a30d1f0679752a56505585f93a244e70912f467a220d16343622862f47d19a3f8558ff03eb128daf654815673a32998c72dc2742f454ccf0a11025d4ab0678fa2d6b791b175334b72a4cb1990a15d466589055b320b339c910b30ab2fc678489867fa22167444bf9750ff50c3325d4a1911124a11a25bab22b25ac2f45fccb2dc2dcc3059caca223528f9862ce30cab11112223e1a7564b6891444c72ccff07f23e18e28415c688b593a598cb186888232ca859ab2888cc8fa5acb705996d1af1f4b7196b08b184d87f922598c3196a19ce0ff11b5ec999662ac58439c284ab1fc8f96f32cf714316e23e6591b34c990b702debd8fa5b85ada90bd584cf42c2ec5e85e98e0b9976584b717a17b2dd6b6a418e5e9867d86a4b304cb52619fe21616223e2e63f84e92a5b8bd3ec42ccf0b11327f833c69ae64ec7f95206393a284b7152264618cf32d950bd564e9)
(br 102
(k 9 15 0x15e33209d5acff32c2d62dcc704daf66788f94632d1b08f9022ac439fe2ca33abd9028d8558ff28e408971fe2bcf35fc2047994604567446d652dc2dc8d8369fe6584e96518d2667b8f347c7356510e7f8f70813cc65b3a5588d965081674cf0cb0ca28c30ab290e274b75ac7105acab0559e6408cb2842059d5d45ac16eb5b3a28646c30c46c3856b32c5ac50c659fe51818d3fd432362496ece88d8cb5d418d3fcaf0e132d61664890851621fe61956bd9fe5943fc9f1ee13e3dc9d2cc57830ab5ade16b2e64e84e90a7f84e855902ce99638a30e2bdad32a11ace8c58bd8cb3fc9d07f9621944685987f95627c81615110c694718d3dc8599613e18a658af3cd61061a3e1feb083ed611613fcb70812c213e1f64096e1161626587d96e2c2619fea19123625fcb29430b5b62286a98bf9fe6587f8a998b3cc0e27f87f90227432d992a6a1b3a54ad22c23dca387ba8616151c2ac589ee6582c45b865ac21668d9ee1462dccf5ac34c58a220af28c28cb31862141522259d0ceaf638844946058af61a72ac911c42242247128d1f0b32151b05894630c6145bd6b2ea214234a92cc628bf96f2d6146ba82c5751b54332c30c598599961225cca358450cb18c694308569cb5966166588369960a62c4c308b19627ca30b3345113fd1916f02ea409567bad62a631d9d0baadebf84082ac8127431cbdaea224ff0b70c315e0d2156408674af224cb19916b634b4842af65fcb70915d4ff50c156508598af16e4e832e8f8ab2e640848855b324dca12caba80fe5089104e93e349662bc47c508912ac8504ead21565d44289d2459d3cc2cc2aca10492740f628cb32c613e4e84e9851c44288d04f9662745182ccb19220832662493a558b7204ff44559)
(br 72
(k 8 15 0x47cfb06790a7691104f8c30ab11939c4f8f64e8559420ab5ac2ec55ac615626c9d02a8b58face916738ff13f1161422ad633ed5935426c564a39561561ce30c9d0470e209d39c6d0ea214b3444990274b19fe1eab4858d593ec47c99354a304c8b5af604c966c885acb35ed1f0e15cc10a5485aca92cc61963594ff054a3e7d83ed7b2ca5e8679428d98e2d60853ec58c5ecc30872ccff0854441523ed1b1ec47c8893215644c4cc2acb5a26ac84c9866a82d64c9fe464a331c7995e2c22d651c31ced1c42cc678ab2145fcac96b0f515928e5acfb224d51131ea47c8d93215e51c8ba8616b33a2cc6fc5ad6719ec5a26888429111ea1aab282ca42cbd1624b89d47c1da47c88956156ac829d1158418a17a4cab26a88895918a4e82228c9622a48127c2b22f91b0b397a6a84f93a578b48464b12046a86aab22a4cf3ccd3)
(br 84
(k 9 16 0x1da33c26e274579635ac3b57f39c2bcb7020cb710e27cfb06f10e10e274b711333c4f9760ff4fca31f415e3d8a32fe09d39c5796eca81667fae613210e5d85d8f613a5b9ce708b487699e16533ca31690b58fe2bcfb08f9f65196e0b75ccb2833c386b58dfaf68f96616b2cd7314616627e5b8fa166388a316b27e42b3a16ebaaca7f8b2847cb314610ab99832ac5e88f9651765b9f663a363cc05fd635ac2041a470ad64e9ce0738fa4e8af2dc20c46cb597554c5182ad1b2ea2ea738264af5acb30e92ce6fcb5ac67f98e6585195305cc739a2598cf3fc0fa55953073a861ce50cb30852cc34b621a95ac990b36246d0cf19d362b58a358c5b5753fc0d27f84c8fa19133a3ead65d48132c2cc5a4bb0bf97b39c5d9750b32c64cc58d6d2deb59965b8cb8c3ad62bc2bc204cb17a16f5acb72ac3446588719733d5316b16b0b332db106918a15e6781dc4187f1165989d32d973fc2cc28ccf067b52b586797a9b9e61a133c1967f88128c33c58da9342bd82e6319fe51c58cb73442bcc48b317a15e624cf059b3a688b75a433c5b8d088f96eb49760b995e5fd9d11f11f2fc678d485fa3eb98628cf0e128c6a5695946a4bd14211f1fcb496ed88c2858c50afece84e8b347d7b5ad1b3dc23e0facc9e623e2d60b65b95e50c4cc5b90a2864c88f8af2d66642bcb73cc2148f9964e81766591f276748624b4a76a185b8af0b72744ec873cc1855a49d1561565d56509d3856b5bc3cca1867ad6a9809d2dccb1635cc8f9d26385acc706389959423e678ab17da905f28c31c31ce10ab5a4b746cd3)
(br 123
(k 8 13 0xb58b732c712c21752242ea4499d142519aa1960cb16316150cb72246858d6241ea658204cb1462cda9057b2a5f9321567f96f26630ac69961965f86a84099628cbb56416b2ec5ba322360812cd190fa658c68f5354519125b9762cc5f82ccff32a2dccb624143634d09757345fda90a1b3eceab2e489211b3843d47087f84a96ec49123124c8c20ab5645d4891621c227d430ac8f532c5f83fccb2cc990ac9967984c84c9ea146ac9aa16b31211a1322c881674354438af285591430893544c9c2c68314f316e2b20b22659d0e7156449aa23e2bc5ad7f32d336643fcc29431591a93fd7f1430f5664c69a930a31a614ccafe6a8a19851e61ea1ea449aac488fa36057b326a95308b0b59fe409963cc47c224af46d9d0d51c21e6384691a128e2dc2dc6a9ce32d9558569)
(k 9 15 0x47d691753521ce27eb587fa225d59d0e7655892d646cb33848886558947c990ce9021112c2408b739c70a321a947c2c240a3219d3fc1f4598c596e739111891ce8f932f086551123e2d665832c690deb92584d4859b222a9ce16639ce13a439c8f8204b70a305b9760d2659ceca8e13a43d470a3230823ece8b59ce16e59d110b316e28d1920416b2225d4e7232409960ff0ff33ab599607d2cc558c30bf96b2ace10709965b9ce18621ccaa224c8164d504932ca16641ec2266596e21c4f8748c29962b21d265afe1968d8caac217365473a22408674739d270873827c71444b091b1a56931c5a44fc0991255909959c59c695ac3843489f1322dce91f60d508716e749421562cc9939cc72bc2fc2dec89613123a5c91320991731968c9c26a4355596342bc4ec4f88717e27647c1f47095e5b9d213e2dca38589e68c87a9321aaac9461c215e1c25b9d2998bf8b994716e8f842861a3e13228cf51591461ea8ca22cf84c8384855cc2647099647c88b1a2863cc23e448f53542ac16e79b3a3849905ba3288a66cc840845c2de6590e748e11846649931c13b354890d215e1624f9e632c13e6a9ea14732c0af584b70f53542dd1b07d32c893842fc1625f91f1171e621c4695e31dbd07d0e63162bdbd2dc67419723ec5b3a5859507d6a49f2b20b115e2dc3e85b98eca854d9d564cb05796e5cc61d3b384e95a4d3)))))))
(br 159
(br 141
(k 9 14 0x18b444b994e3142ec28c6758d334c1857d6d1ab18b445772d466cc298359429cc18518ce99a2eca10518bb2858b18a2e57333c5942cd470a11c562c5955f1735dc5cd8333ce10519693525cccf088aee352b998331ce90cf0b30cf18e18e599d2888729b359434431a314933345d809d314c592663866824dab2ca362cb98e598688579612ccbb38433c10a265a931ce50cf3a5733fc63409f3a4a30e95ccc70c73446a8748768bd19aa389334c1fe2fc668af5cc594d33840936a431cab5cc34d1f1b118eb29ca7d8c49590c494247cb91593142d2888b4ae62b28f9a23a43a40b9594b323e2858511f5b41e41e5691593a59d3542f42d25e850aca16d5a573354314b909d0b55cc2d45ca2213e2e46a4b52f41f4ac8b913a508b89c565cd09855cc2f4a1222142ce9527485c8c88b895227c5a4b55ccd131c142c297f0c296a16647cab354142638b5122ce88f8bd34466430a5a8c2b86386ccb3a54828d112ea1466a88898e1855d4615111aa5a9612e4cd1970ce95e2f8488b509116a2fa3e1363145caca18a1a22b25a4c51728f830a4898a3525aaca3a86a8cb90e17c67ae61a233a628679720e2444a93345ccb288f973344b734cf3)
(br 136
(br 121
(k 8 14 0x1721722a4e905c99d3a4b502a459cb5614b93b42847497a1662e41e4548b92d4d10c2ab213e2dc5d46148f33a63825c5989f2e42cca334599013eb096631d9d5a40ba90e5cb3234459952668548d11d20cd3444d95639a64447d992e619a3a58509159cb90f502d4d11f47ab823122e5850e4b22614e95bc09b5a4bd17219d26c5c99a3a56134c07d1a2254c2ade1a2b0b760c1b0ad897f16716e095644af13e1f4b28b52bc678b79652dc2544693e2d8a36ecb90830b38a62d4b90549723e85c92a4e85b8b519b1855dc33d73306e89361221855acbb8c2b2e12ebf97212a35a634d097209d2e5890c493e69c9104e83a6686858932a3eac209f6542544f8c897f1916fc7d05361424c4fb0e5c84a82999a12a5c98e0cd25c27d672ad992ccd9)
(k 9 16 0x8f2ac678d50c298b2e658cab07a94b60c5597333c2e408e679225198e07ab22b79730b509133a559992c2116478539bf3546fcb95ac23d771873226146156f1850f56756b0b787aad6dfb163aa6c57f51c5bc2ad6b0912e45ac21d6f0b55dc8f4ecd30b319e2b26a8b58bf9a7142c1850ac61225ad632ee60cb51223956b17462c9d0a91ca3d84e87a8ea06a8ba29942bf9663062ccb731c3542c4132ac96a2a40b26a9222d22d4f502f9912c2615bf2e43d43689d28426cb731cbb03e8932e65d82e4ce8e90b762cbb58c2e41f4d5069d77584172d39c3614615830d519558469cb95fdd51c31b31635acc1b16306d384e86a8face83665cad658d6106ab062325cb0adf84e86a98b2c23e96e599b23163162adbf05a82e56151deb1911d216a264548ab13a5859d059b7a16a2743e8ddb0a5c85a8b93d58b6fd6b05845c8757551f0b9316665475fc1d213a5caee316af83bb0e31661cb32c61d22cd730891472e43668f966bf96e699ce0ab664354639ea17f3326a82dd992e47682d25b8cf3d42fe7aa8ec59a605b8b934d8b0cf584639d28982a44ec2f88f0e92dcbb156b181067498b58cb987498b69c39c749660b3644c282d4488f52cd8b2ce2ceb986c956b58b70d928c2cc5a45c9ea172748d91464e98e0b75cc23c6258b2ce1911f4e958c0cf2a5892b2599ca0791ca598b48e51b25d8a3334ff))
(br 121
(br 108
(br 176
(k 8 13 0xd10b516e4d8c48fa0fa62b2a17a16e6883e98a2d56d0d109f136276d397a10626cb707d19d59cc524415e2e66789f16ad5827caf3145184dcb71566899a32261cc28a3b32332332b4b1a2d2b78635732ce332b78275995dcc3b420b713a9d85b9a113a8fb120c509f32257bb23326786cccc92e5b8f2b12d59723926340f759cc56ac6ac6ad6f2da07d32a335b35cc5b4c2aee13ec3b420669676857330a62b2ab397130e13ebf8bfada30ec4b56498d9823d776ac6445cafe5bd4703eb7e1565cc628b53346256d1892dace857a760cf70d675ac3665cc7d0c517132261c7d1465c8bfada17a1f41f45d14648814c971991f4cd2dcb3)
(br 181
(k 8 15 0x8f9661567b8ff1a12ca6385099e191664af05087a84dcc7284832dc4789b9361066785bc832ca2d4af18733e2cabf90231d736cd65354334cf16ec88de8738b76ccb9b0a2e6b68638cf16eb3839c578bf98e2fe9b9891f4b3b3a5988f8af2adc306151f1735945cd9d6641bf47d99644bf83dd7319934230ec885b8b31876fd9d5953719b2feb78508770e707d2dcb92747d1223b831c7d1fcb305984c98ec88b505999d2dd6520c16a5942844e8a22ca674b32dc8f1371652dc9b03e942166594911366785bc59c4d9aa4ec1666a8ff675910d5132b295e08face2f82dd672ccab70c5b05a9aa33adf87ba762ac6643a4b92dc1ea19e5c8af66455ace13b23d6f34c17a578ff26e30e5c4ce96e11e4dcc709b9a215e5e8b98bfaca638be15e31c132318418fa5b80fa3795e6a96606a9229b91f33ca3)
(k 9 15 0x1ea315a72dea382cc2cd372e44dc5998e1665bb663926cc16e366598fa18e5089b56451db11990f56cdd926419919b5bc9f16a0fad3932e28ac9b107d0cd734b6b8a0a12e2e29b12dc6cc36651d9169c51d991a7655d92142b2d598d2de1421361f4b705bb22acb4e748738c71ee27c39c4f95e34c7344a866dc10af6cd8503a946628caadaac86adb33060f534c25cb369c930c539a5b469d853323aa15ed98d304b8af2cc63b56c88598c73354735475461d3b13b59c216478c71662de4e85589d17f2ccb91676646ad372dc172bf84ed9959db30d5ada366bf89db3211d6ad3724c2cc5dc16e9bafe3be6ecbfadeea86456f4ec25455ace091614c88b32762fe6149d9720b934c59ace6a85b8b912a09d254af04dc9f6acc707f0d52544e8d58d9b0a9b8c72cc2e45b95650ab230a59c9b9fec4857c65c3eae6312b3b422be3a2bf98309f3144d85b47d1835fc13ec1ace13eaf966ac8c88e484d8b325d830970972bd8751c13e6687a85499a6383e8579aa628d99471b33065dd5918a2b2c48cd24c4c8af1672440ba205b31f4334b3ab263966052ccd18a2bdb3183565672ac31425ccd0b32ac31425cf51364e8679bd1f4b76640f519ac285983423e966c1ada57cc718709d1223347ab0a1660fa3d54b5b4d50750b31ea6a86399a0d52cc55942bf85b46ad5f0f53361f57f31cb769c36611a2ce628679aae89221731a15dc7d6f42be2d44e8d59320fa275a118a5b8cf3d424c5b85b89b19e1262dcb3966d585b94666831c594b75fcd099731a1422ce5998a57c16e2cc2ccc56acd086285098ecb8cf5dc6ac142d5aee59d8956537173041b563564d84687d09b24417c9d16c518bb9ab25cb717116e548315652d43446295607516e59dab1876fc31466a8e146cb95e1a22bc344b51372a4cf3fd9d)))
(br 123
(k 7 9 0x172cc85acb54dc2d561314c68b31fe598da5485496f14b16eb0ad226e51ab25a4c496f0668f2b085c4b32e4b53442e42d4cf3540da558b90b10993140be2d9724e82ac6d2a42e40da4e98a518264ba9892e4558b49aa09b1672e569312265612d4d3)
(br 105
(k 8 11 0x18968465c674bfaceac8b999e2ceb58b299d19d5ad470bb97f5656b2ca19ebb8a3afe6386393b3a44ec8f96502fa3ebf9721da5643d46ed1f2cabfb2ed381aa8f90a6a936668639a215262b3a2ce5c87459d5cc2d2578b70bab425c9ea0cd674548d8aea18e314990cd18a2c4d51bb066ad6c89971755cc6c5672e5656642e45fd69664acab23ed7f30a16b6a4c517f59d65076b4e2dcd097747c2b25ac5ad87644b683bd6b614cba761d26c5735bc6246744ead2162276674b53a42ee9d84ea3e5c85c8b55cc4d92e688b10b13145aad216a23e688b398a4c89d8d082dc9d6cd1f2e47457324416e2d4558691732e56933561)
(k 9 15 0x5cc1e4f509f09f5cc674bd0d495e2843cb567482e8285991ab644b90830b73145fcb90e917c9f39c30a748598cf1370bab7a3e8b93a5730cf2eab28598428c533c508d49d22bc1429b97ace86288312a3121d4628b71f4314b31421911f44dda93a40fa9b97a312322749752e4e72a42f45d56505497ace8628b93b426ec88b313e1995d45d56b0b30a92159d59433ab49ea688b985acb13d45645656733a6244c97a2ce314af024cbd2ca6ad59284142b28624a1674ab354312585d5060da77544f9475fc5642558916634eb68d998961434ebbac2d581423ec59b56bfb221590d12642dcc51f45a4348992f42f4a9674342c89835cc6142e462ad635eba8688d50992f59d594e7244214b08bf96f0d11aace8b9ac22c25cad22640cf67473b525486a8ce8d5594508bd0598c55fc70d6b0912d2ce9ceac86bdab0a96758907d03eb522e450ae619d2c23e85cd6f2c25797a28e5640d6d58fa34e322acb06739d25a83d4d50598558b3664ff19931c23c599aace8e2ade16f354ccafe11f7142fe5785791f2ac2ac594558f2599aa06ab0a8f96d5d4156488c72d215633c5b8598d531c354af1e59d5645fc5ccb2aea1561855d4c70af1661de9b967594bf9851d126eb98a115e638bb863b0accb525a59d2a42d418a689a127d6119133261c1ea5a9655fc2cc5fd872e22acd505592231c664a30c6a765cc55ad2b080ed31d7309747c6cd65665752e4cd))))
(br 116
(k 9 15 0x16e8fade39c5ac5ca766742c29d97308fa16c682c56b1a716b62c6d39c42cb08ce97313b2bd6b0e75fd6909f28e2768594616618533ac596f1a958470ad228cb72742bc738739720c29ce5d91f28e6a85aca382e56b28edf9ce47d610b0a7647d6f2d419d69c51cd30d35cc19d634b597660d6339c89860c3d8509475ace72cc8f89f17ad48d496b33c58cd0ac62ed635ada916334ce72ce16b2ec6791314650815eceac65ccff0b19ce5b82d44282492a2845b9ce1cece9665484f8c18b31733060497a458966b58a397f34c25c1bcb32dce70b71675ac31673ac628c2dcb5ae67f913274c7085ad627651cb90b088128e5c820c698fa09d1422e8b52e56b39c2e4a38b38698c897628c7d5accf0e705d34c19d42c698fa0d309d42c7d0b944d896f4b709b8b728c33a0d22e5892ec276c4946b19fe2fe0b1b165b9850b713634d7f39c2c634c5984493673ad60b1b125d9fe8e837ab7b2232234c5099d16ec6873b063861aace98d0d32161a673b22bf85fce709f3ec1667388999e9b86142cd7f39c9d8b196ed3885ade18e59c5b85b9467fb12ac9b20264b99fe6c8ef2ec5f85a9a60b5ae67f98e0564d93fc1f5732ec598d32dc1b23e8c297a6a43527f8b72c2b995933ce5)
(br 106
(br 181
(k 9 18 0x5c8bb2b21760b616d1f30624c7d1c326c62cc184da765d8b09c23862ca5d95e598c5826c7d674674b358cd939c19a5182dcbb0acb3a07d674bb58c31660dbf1424986c8e191f2841b2f5b0634e5b8d398b33e3eec1b7e599ce63851d9d16f4ec2de438ab28ec584d8ce8d92cc70c6659d51c2e4a38b306758d17cbb62ce708b13b04597651ce72446c98a59cd303e966394698668c50910f2ce8ab0ab1a61125c4cd1592d4a33bc156598931426c99e18a2ce684c68c55cc31c3d431d9d1de3e86691e03798e6c98a5185cce50c73d42d4e72ccff16916733a5d89b85ab3a2ac931b118a16a314674d92ad63095336336ce93709d2c65594605198d22466b320793156905b0b728cd95cc59469cb49996741eace9b21b26280b73d4d96656734cf702fc9128458c47cb317e6c8598564b3284c70ab28c2cd6717634c2ac2c67297e2c66c86c9660b90f721d8d2de69a760bd34c638a31762cc28c9319d093635710b198e2ccab334fb)
(k 9 14 0x33a47c5baee1a658c34c63428d8315c8e828cd9314b73dc284ef18d1422b24982855908f8a1564b318d23e18e5082d463942d5926d982cc58c3aa6c9992cca1565830bb0638e62c6314530c53165db060ab60c931a63561b231d832cc31c34c59a3e60c7b8bb2d2d996e7383bc28cf719d32273ab233a7245b9a61ce16e69839caf6747b8cd5a433a698b71f61a33eca30f544c62ce18c51a65985b9b3644ca96d07d6745bb8634c2dc9339cd906c94239c698cd0ef1ce19a7bb3acca8e0cd22419a5c4893d41a6488c767434c7b8d187bac6332c1b3a3942feb19a31a71996758339c6743bccc82458339d856cd590ef1ce394664a316a5c85fc47c39d9d2fe63ab2e48132638b539c39cf711f395895d42144c99d1721ce2245c8ce848972d0834cb91ee5b8598a31727fb121ee2eeb98d994717313ad09ce16e9dad21ee1eea38bf8a3834d476cd771267d85197305c9ee6996e1ee2dc2dcd34ec1eebb99e0bb96369cb9b4217637e408d397f24db30c899932abf89351c9d84d87096623e1f4b904b9666296e7389b87dac62e64dc3ed632ecff36561))
(k 8 11 0x6ac5d9feb98599b20c72647f8625ab12658c644d30bb0b958cff364e5055a76156728c68e12cc51828d7334608f33470aeed98b96ac342b38a30d1674628ce9ab2cd633641b2b386ccb947cce9a67b8d589d17f2e65ac674b9b664982450b0fa0d942cc50629b25dac616cd589d1b325c3862d8fa3563dd633645ccb58709b21732c66c8ba35670cb193a6386c8c709917f62c5fd872ee366b9b56356b19ca59842d9d10b0be59859afe2e631a316a39a75fc2cc488b95dd1f34ce7))))))
(br 103
(br 108
(br 136
(k 7 11 0x1590951523e8b08ca8ca9fe2deac90f254204a958c0fab18bd87925427c5e95e34cb909508f1aa0b5254ff1f45e9ca0911560ce1fc879724a85c96a12a1992555909b5b42546388f1aa488da1665d9632542c62cc952bc674b509516ab08b091e0b09772ccaf05f10615e5988f58c23cd32e47d39c12a5982cc2cd672542e4cd0b913e254b509117216e3eb323c85e8b78fa1fe4a85398e18e5986684a84a9663e9725785e87d34cf3)
(br 121
(k 8 14 0x2ce30c1426a9661735acc497210210a5c96e0c323428c5b8fa17266ac23545c9592840d51f4a16742cc16a2ccd5674cd05a99a6845cac2382382d08d0ac25656719d2c25b86a88cac2c28538ce827c7d07d254d52cc5c85c96719ab08b08ce90a5bb323c8b58b5972126564b58b716f2d659cc70952ce2a45b9fec483e8ff1d2ce8a187f846a8e1fec4ae22e2b58508cb664a12044f8539223e84d97a05b2048d6746947a839c3c92628c4d8fa0fa33a3c9662349535414b2e65bdaf16f51dab03cb5628c739732d6bb85cd9959d612bc1ea0face9aa1360f56842456b254122b594edf83d4a719d1021ea499592541aab2ad6b387487498e5b85a96b16e1675ad652e42164a8b916ab09a60ff674b78d2b120ce902254af17a6a8a186bdab624b908f095153356c4972598b99672d69b82ce4a9720b9966ca8b98b72cebb85c8b36847d0b93345ac1f5a116e59cbd584f7)
(k 9 16 0x4741aa4a8639532de508598af4dd5915f18b58c58d372a649858d5909bab2ce83795e24d670af13713758c2f4d51f4b711326e2cc698b705ed59645632e458c4a9fe07d07d172738559eed08d39fe166a382cc791672e67b87b95e1c26987085c87d685630599222f4e52dc1a65b83a87b96ebb96f1771fe16ed0ac61fe3dccd03dd77216d59830f76856723c2dc2dc599c2518518b317a3422f5630bdac66ac699727481667483e9ee5c8b685dcf71f4b532d610579523d45bca99ca0b35ccf716f34269c684ceadab18ce8ff59c2dc2f4488e13942dc32d673dc3348f584083156df99651863881284af1660fa698df92a14e0da5986fd8b254e111f33a1262ad630951ea69806f1f4951427a95e878579630c3254ff08fa1e72857833a3e92a598ab06997a17a3e93643c58c4d9427383e88f0a3284558950a12bcf70b31a60d3384951910d30e12559d2bc728f70af1991991b4f51ca3dcab59cd51731a658c322bd8bd21e15eb385e9731a658cb9015ecb9896753708962cb985d865d3728e5bcaf09528c2e4b79a658d911f5bd0bd895644c297333aac9d2b5812ac59aa62423c214b705adbf26cd503e9ce8f96618b1f43fcec8cc8d32dc85069b1633660d992e26540b5947254af1f59d35412a7fb127a80fa6a8b92ded29d21673fc3fc451ce02bcd5564a39ce5985c820cb72cc106599467b82f65584a9467f82d4ff2de3545ecc196f28cf73d5af0b309533a5b4c59ce2c234ce905b85195eb09ee0d30b92bcd53d5690ff19d62c6fc0ff62d9d69c5ad8965cb785ccc68b8b3a59462cb999d69cff18d322675596bd630b70953548b8b088f1612cc2f4d50b312a5c9ee0a32ac3d4af3fc2f62d6df8fa2ace70a10fe0d516734c7f8fa2e434cb3254e90950b59ea878b09ee1962e44a865b3a30c214ab3fc1bf2d6cb9aa1aad788f39d6368543)))
(br 114
(k 8 14 0xed10a66432c33254ccb2156b11b6242ca4283fb320af6f58950c46c16ec4996ba8ca8b28cb322cc8644c58fa37650cff296598b6ac60c5ac65596f43d896f41f42ce3e891625a1076b32c2a22548428a9aea0a15d439c578b996d5d4ab0a161459c953126a8166ba8a15cc5cccb1755951b0911421422d659850abec28e099930ab986bc58cc197366443cb315e50b221aa5bc7face888645631912ea5b44a854c836bcb30ff15657a86ac86385995605aaeaa999617ab08b082d4d344459c658659423357523c5bc39d1150c594b9a3618d11b286584b53dcb74642223e863ae62b21a42bc31cbb1f415e8f91a2d642d7328428659dab2e62d66a4ac8d2614bd08897330a3f851cbd1a443c4692a58832250c46d731fc684d49912547d2a4e9)
(br 102
(k 9 17 0x8c96944409b14c55ab25a45942acb4ae65c8c58b8aea0b98d367c87b92b582cd6b6742ac2ac5c4895ac17a44b3a1122cd435a421e88887aea156b59727a9aa16b2842a4449591591c4b30b30ff50ca316e1666a8214ff057c634cb95e598c56745aca11592151b1712d2564d50b70c50af2ccff1695ad615cc1422ccd50b33fc5a4ab0a3b3a19d2ac62ab28d82bca919d18aac86aad2b5aca7085183d48b3fcba82ea5ca262b2b78639131132a40551526356544c59cc297327cb9665110bd038ada6744f94217a4d848ab217a448ba8234a135217b285a11120a35dc8f17b26c2859967409b44c8f332c295223e09b57c23d7544cb905ed9d113614a90b9332595753151b3b42ea1ea7f9122ea1ea4491e1a6665691752d658ca9044a3e3d41975d467d6b5659d0f52d6b8850c34cbd674b98f55a451cb9354ef05849b071314598f206d16b2cac28d0aca26c50a363dcde823d1b34d9d11f714578e215e1da8f867c63aea50b3233ab49112a45842220654442a58559408f444c7022a224893ecc9da0c5b7ad89612ca18eccae21aab49722ea2ea0fa3b4491756643b4790b98b696a675c9354a109106922230a5a99d284594c516e0ba892674a12f48f0579422f49b0b50b99426745cc8114cb30af9990c296a5ed753b4b9564f3)
(br 72
(k 9 17 0xb117215605f0b93d4ab18657850c4a8b93d4bb0628f2224a33545b85582bd6b35435ea196e584e1030a5a9726642dab19528885594328ced03bc146ceaea093226b588f39d590e7165173674b0ad25d4793541722f473b12354464792c21ea0faceb321aa3b42e4bd10a17a5083491939c6243b5193d4214cc919674564ce85ba323b5655d41f4538c51426745995e7987784a8618439e65c8a93b41e411e17559cf32e4ed3d423c5643b4b95d45797a2cc3542e4bd0a92da76ac68898e07a9562e447a860b23145a43c92a2243225949509523cb9044b0a342b497708f28e56439d430855acab01f5a95ac50d5923e1ce5ac751164a9de2d670851cb58b585eb3ab2ad205b97a4a8ab2245c9ea6a83d4a718a1ea0d22ee8c9672f45d4c503b4bd2ce389522dc8f0b508f2a4850c517a2d4810b558459c21cb492a12a3c9aa12a0b72556516a5c9e60890c5b0a624d09992a4ed1620479ea638b7902584bd0ef07a0fa39c5a4b986d30a779566a83d4ab2e51134c214674bd0b312a8f8c707514e26c5ac9516e2e4d302e64ab3a6884296a17a08f615112e42da1d11c58529c4a8614a92dc5e9a62ea33a614a931419c674c2bb2444c28952dad88925d5191112e461447952222c48445850e2459e60496149328458caf85a8508d61944a8b90b52ca478921422a4852eced1590f20bd15eac92a2e4d50af9661fe344628674b31af3446296119d3549319d214176ce942b982bc664ac942ce88519d355653851b)
(br 84
(k 9 17 0xcb18a0cb0b8ae6d49ee5a45d4c7214c4863a220933dc63b3a68859d7534cf30b917531c658c596b18e23c664b9444629ce11e0b934d110b932c3a22e4d32164dcf30f328e2a64dc5cad628ea19ce5e8478ba84390a2f4c70c498e18931c55ada6651105eaea2ea43cb1a225c8172798aa5b8684c5ac63141865588f34d4318916512a5d46297205c99d2d4a116e6256d33215f18ace831c5a8638d2ceb160d226c5caf60691c5850bd625a946ced008f2342ccaf0fa24b3a17367419d35eb998ecc9892d24283fd9d16e65a360872c62e2e685c92ad49991ab62416e3fc5715ecea867081f48105b2e40fa88ade14658c58d730d0aee5ccaf98344cb48b49a65ed1b0af1731f45cc0fabdb3a2f6624b5b52b19850bb12630c69ace0da1422d6738fac889f1910af13e5cc7d07d58c2141f49f2e487093175050b42c88fa12609317ab591b30d7b050986578ce8ed27d370e72c62bce10708b9254ce8c52ccc71370ff2bc67488ac615e1ce32c88ac63e8579c217132c5ad131665c8638b5aa65bcd343ce9)
(k 9 16 0x1ea0f52ad111962da8d85e8b59ceb085996b10e34c778ff19d3dcd511b2d61563d488b12095624ed08531207d2cab59470850491f4b2ae2614d522204aa22c48cb3b5b10f3196309720ab1f43cc5c54323625485085584c28ed1e42224785bcf516e5acd328632c204a99610458889a640845942638628c72bc2ea4783d57504924c5798e0ed1a659cf50fa889611e41ea3c83ca22284578409a65c9e607091e5845ca861262f4579e62ea584cb3dc0bd222248791f4173226508ba996b69da11104a98544465abe314755753b4b90b69da6985e9ee0b32342bcb08b0966166284715cc785653851b464444b9821e3eb3a3121753dd9d224d50ef0674439428d9da0798f71f4a15b42bc5087b8ef1f59d7243bcab30a6a8d49851da2224a9720b350c6751b384491371ce11346ced11b17a4488103dca15b42ea3e830c4997a44b3a0be55985354354e11891aa214b9184352b6823657b063159d143236675950a1b5e5b58d050ada32c1f4f318a3bc18ece9daba87088d888972768369aac28f2ac81ea2dd4334c5cc1667385956b3bcd318503e9667395e6a8248698f22da674d52c20b08f26395e2c25c9e60cb0b33fd431e62a66a816e7a973196355435bc51c346bb98d2ce5ed9d18d352674caae6b09ee1ea1a63d59d2c2888598ce9ee33a2da799a223e6287997215e584b28851650598f2314af674e146d69))))))
(br 89
(br 180
(br 123
(k 7 12 0x16b16b3320c52d56106293a7f8b59527385ad1f16123cd90315613842a64f9b2518d98c4ade2fe5bd6b0a19ce7f8684b69721f4bd16b3346849d173146629b209717f1f4d939d612dc2d465847c62973584b685a81e4b5584a9b3a688b59890b908131a6696d58452cce8a36642e553364f311f03c96a274634cbae6594e117a32d1b)
(br 121
(k 8 15 0xce88891f3441e4af0d52e4274b99d21a25e85798631415e5a88884aae60b72759d3a45847498a2fe4441fe5bcb696ade862b3268832c9d1ce19d3fc46c7f96f2d5730793d4b29aa6386758b2de1fe2de62d7f0d9ae6b091133a595870850f21652d6c3b0a1972e56d0cb9472bd9d3541871e41e4d52227a82a44888d146214d16759933467467d8b1af2ce35e12a6ab86578354af30ab7824413e4899ace8d98b72e43343542dd9d3d49d04fb3a1026a98a1ea4a857cd50d55fc2744886fc5d3359d06d62412266a22c2865813e32c81314cd09d09f334910cb0c5174b95859915f2beceb426a9532de18ab08cbb164f84f8b38b647859d7b29c6bc9717f2de5b84f8b728c2ce4f8b90f50812e4b69aa32e146df96762c624b59615bcaf61cd9)
(k 9 14 0x6983649dac23fcb71430c72a6ce8bf9872de1a6a3ac213a33a61cc285dd9d2c2b599a7f9962de5940b595e5d84e98e7f8579a6ce85b94706393a7f9968d9c217f34cb082bec2ad6584334acb3acc89d8b58448af889274cb19d16ab28af34c2e44a89d027c7d17f2759d16b12ac28a3ac2699b215e59418eb9857b3a4e82bd7f19d5acb099a7f9c26a82359d0d32546286386386f4c70e12bc31c31cc69c265b3a7f85c8ce9fe31d0f0ce89f32c13ece8b5967384af22209530ab78b0a169d9a64e8ce89d9c22764f8cb0d531c27451c564cb159444628c6ae68d9fe5a86985b96f09f5846a9bd65434ca996f56434cb908517a16e4e869972c39b2748364cb0b7085ad6659a62862fe2fe668cf8b999a61d6b3fc2d6898b796e699aa0d513a698ff444f50659111d2548af0bf9430792bcd51861aa3a4c50d55849d0d5062c8b152b58cb6f422254b322d622cb701c2c59d22dcce8f5183615bf0796758b2e6d49aab58204e93322dc5cccb5fc3a46aa2216a66470ac24e98e18b44437e6a8b75ac62c62caf50c1022459d0fa04289d2dd9d50c13e384b7584314bf855b0a1c24a83eac211216e37adf8fa13a2665b9c2ce843d6128637ebf8af2e4d5664674bf91109d9aab58b08b099d2da6aa8613b2e65c9d217f5841f5992be62cb761cd917330e1a162ce90af996b5816a65a8eb081f4a91532d4b08b1065b3a4ea221b35fcaf8b997f2862feb59762862ed6516b28667c6657f21ecb8bb8dfb2e99870cccafe5dc5ad9f30ea39aa1c316b664d9afe2be4cd8b30e5ccb734ce7)))
(br 187
(br 121
(k 9 16 0x1592c223eb984f99d44433a578acaca06d172d48c2ab28f9aa049344bd19d3a41d4509863140924e85793217333a595591e44446585a95e2c25ccce9110992bc9d3a46aca38c1abe14723c60d755fc16a4e8c52bce7067473aea2ea659112a40ea57ce710a488888b546cd131c25c13acb99915e5087f8cb99925c5c4a30b89023323a95e332ac9720a11c92d59d19d1f431cab0af0fa5947a9723c867cf519930ed48488a318eb082eace9226645d4658852223cab26886f447c65b32ce86387f444a93340da628a90d497254cb50b0af614b634bd9520b912427c7908d2a4b096a17a1528f946689ee18a624c584f88a57cb7865c37a8f9ce17365c6cd1f27c5b9bf2deed81f4668b912a888408b391ece8ca8b919ab0b5616e0b92dd1f0fe23c3ec9f28d9916119d57c6146cd6147c28d6f19f23dbd12e8f8b70c31fc65cb097f27cb7bb634e5fccea9605d2dc16e3e93e51b3217f10c5654714e2e25b88885391e1725babe5bc54c4b8b091e29c584b747c2dc638811fc54cc595905d354674669022dc2dc5bda55842e46a8b0b4abf93ed58f213e57c614b0a3e5bc16e37e5bccb0cb93e5bc5ad1f74ddb0853125fd4b04fba6518638e71971464f8cea962dda766451c6155914713e2a64dc285a7564d0b3a32ec483354758469c23d612a61cec58c74441ce4f829cbfb3a4dcb089bb4e3c8af98e5bcb76ac674624ce93e3322a6ce8c2b4e8f96f6f49d04799633a5fc9f0af9473542f5110bd6245957f62c6f45658931c4ec6ad1128eb08b084cb32b58b59bb35e65cc4ade578a582f5472e611e2ad6b5845ada708517358423d6b3122d6d397216b0b76ad615bc30aac85388f5ad533dcd9)
(br 141
(k 7 12 0x1ee1ee55857cfb2c61f6b996e30c57cc70c330abd98d47c624c70ac98eb988896a30a3ae2a5a92b2b29fe7285cc11a5a9967f8c50b530c08515e6a9fe2c4618a1196639d20578be74831a8f96e7d9a630a30a2bcd50ac9aabf830cb595e0b52d6579533fd9d0bb19d3dca11970bb3fc6bcf75cc152564d99136143fd730c29fea38b732ce1)
(br 136
(k 8 13 0x2c20cb96715e8b93b3a445ca9a1e09d3a443cd927c43cb734c3665b86a99654c639ca0b597f30c18cb70b72fce50e505649916e7493a344c70e91726a8ac99a3127a9fe01e4d51593a45c98e4e82e49d1965d85cd5905cb16c4863b0a172b096a15317231cd12a4ac8e92d4688b10d896a5c86ab323324887488c9992e44e9520e92745496e698ac86919913a4c84e952152285193942c63664fb4e16113a489bd1a134a754b92da3a8316578b097e1856f5995acbf860c990de0664096b69c6cc9f6fc23c23c254c3b0a1aace861b2ed396d16331612accafe30658d6143c122c584d1bd1892e462cd53323e851c7d584b7364e7)
(k 9 16 0x17b18e21e6988f9fe728b986897f0d991258ccd2da26c5fcb917f5cc5cd6b364f704796b3dc28cfb1fe7084e8911a61ab28e62d7f16b2f62f669d832e68f858cf734e13a7097b6bcd906b28e6386ca1e73847c3657f2acb98d311f2dd993dc5fc8f863b327387387ba3ea9837ab999a16a31c4e9ce7f96f0b70b71ca6983959911f54cb78ff3dc394356c291f0c7675a70ccab2bf85d9fe30a47c51d9d54ce75d417b1b20fa699732dc34e2e51f2acf721e3fc1993fc5bb567083fcbb16b2a68f94739d6132c2643c832d1334c6742c65ad9d564cd012e8f87715e7f9321653fc659722fe3fd5939422e2dce121e6c865825c5fccc9727f99a31c6c8bf85b97f43cc485bad6699ea3125ec998ab13a31c2b27099a3b21676846859958423d470e2b3213ed3ab22de66431c5f9ca34cb1ad613b2deb5850ab2c49b27d80ead493233a176b68724bb5fc26435ad6ac8264bb0eac48b58b18d3564890b58c6afe19d5fcb58924c82d61c2bf892e48ba8638b56745ccbfad63cab231a2c22c6bfa1e1a69984c8e10658e15fd5931d992740bd9655accc9891f499015eb5b522482e9611e42d63eb325c8274ab12a5b559394684708d0b76102d38b98c38c2b323951f15e33a32e18b6f59d2bc62d6516147dbf5ac35e18a8fac25b8ce84b94716ef985b8635a730aac8cea8e625ab09539451c675592d6cc874559332585635fcd939cd50d915e2de9d86cafe5642bc638e50af172142619b21b25ad3b0c72dcfb19644c32c2dd3b43c2d667c9d16a2dca3847a660b128e478a3afe099b3a4ead62fe584af996099abe4e96e638d08b72b23165fca99528786155916e16ec58c586255969d7f1335ac18961cd5972b09b273806b2dc0f2998f64e84ea1e2d616b2747b1632eabf9760f6384618c52a4e70b3b3a1ce5fd0f1675ccaf0b519d1065cc9d21e658255a930a2dce53fce9))))
(br 194
(br 108
(k 9 16 0xb93dc6547b93a306668b39831ce708b7870ace5acd309d17a17a5c89139424ca385b90b5ac31c2756121e7285ac479567b9961c22e4196498b76243eccd0d99593ec8b8cca8e16e51c3851734c69caf98315f6cc5b94739d7f1c313315e738739ca17e23a8f8669f65bdbd0e734c2fe73a26b59aa16f16f2b2bf873ad64a86fd6b0d39596346acc75fdb30bfb562d6deb3a073ad65cb0e13a1b43482e4e50b7972c3bf2b09d216f5cd5f3164ec47b662acd50ab11f6cc99146b586ccb958425457b120d52042444f8cd1759d0d399d2beb58c196b5fc3662b2ceb8652d670b75bc3664c866b3ab98b58b585b6cd3b27451c2bc39d6b6fc674c194767c6241756b0478af5acd509554d1f16b5bdbd11f0d526e584b79995fc6541226556719ad08af96e2965ed476743161bd6fd992c2578578578cd3551f1612dabf87153b37ab7ad6c386756706755959cb9b322cec5809d6cd595fd372a65bc26e1aa8fb82684cc9bf15913abf96f69c2ced98275bf2ce2dc57a32047da76cccd05eacecabb2b082757f2f612a2dd6f625ab16f09b564b691d07504f8ba2f44ab6209f1022f5ab584b90ceb3254c9b96f0815842a6ce96f2c25a99a7b9e602e55f2a6232b5b0e06721e4a891664578b739c2e413e57cb90d2245870b097a578638b96642e45784f8c36641863395615f27c4b81e4b92bc51b0e669e60ab2b25a8bd34c1222642442692a738bd39511)
(k 9 14 0x142cc972b591b132624ac96a19a4e86655931c1720a115e63ab25a827d1f15e57c4fb6618eceab2668f26a82dc664d52d64442e49134c3665ac28c21eba96b225993548c99a7a8b59590d32d611266b3262445c5fcaf96f5ac3326682acc75acff09d624cb0a915e3dc3dd730a395e698354498ce95e2658d02ed8d5ccb298e7f85b84e9fe2a4cb46c1a6232669964ed613842e6638674f32bc8784f90f10f2bcd310f4ec15e30670b3a0691c2ce9964ede109d91134c1261728898e33a0f26396f2bcf30c71721fc2e4af21e564cb0b90e2126254c38d8b3a249fe5a82bc46c6584e95ed491d31c5ac888cb2e47090f0cb276444d32a4e90d506d4446ac6cc7928e0c71e43dcb93cc0f26a85c88f8f265ad6d482e8708da06d354639531e47f9613a4356354891322e589153087aea5fce90e92dc31c749e611d17f384e916b0d35fd5921e6a8ca8639c2465611750c73845acb90d303c98eba89984c98eb58baa1e6a831ce15843545c9e6cc93a18e172ba8e10b92ea799890c51e64c8b709d17214c2e4b510f61cce8638b9254e9187444a90584315993125d4f331c888889a6489ce0d32f4624e72762ea2c28590f11f17b43c54d5f39c5857f1611ce1ce5851f0a131d6b32c12ad88ac8aca1e09d564e71e42d650b321ce4c85c899624d50b5a762bc348a11962f4e90e92b22a68784c8cd31c2a4cb04895273a222d60c6abe5bc28430ca947d6b3eca98cb14734c132888911b159454830ca947cff46ce5))
(br 108
(k 9 18 0x59c4756f0bd96f734b903d4ecace334df859d5f61d8b08faf623eb981e5732da59d5f15f62c62cb3b0e6a8b3a6e02adbd06f2bd6f1ee61cc1b2232215ebdb1636637a4a85799930e7aace37a5659d13b2ce3dd6d624f306388f5ccce88f39cb784d8fb19a5f8729991f68f8b68c533a578c5a260c5abe18b6fcaf39c7d9a66a8df9132161ce8f96f2dc2acb79ee0618b398e5c92a30e628afb3a74866470d8b2bc2bc61da70b915659d9947c32cc397b57c13b6f59130e65d6f3cd6b0e50c5b0e3220faceaf606715f0ab47cb769d730c8972b59ce1aa3956d1871ab5cc5cd992da16e0bd2bcb913e15e4786686695e638ceb0e2ad8b3cd1110f04d87497231a6a94b2bc2c6d39872da60d0f18723c5ac5b4b91731a661c664699871f4d547ce70b73dc34c7b87ba3eb78b99671890fa13ed396d2e447c47c971af1af51cdf95e6a82f6d78dfb0e57847b3ec58cb87f12a16eb984e95632ec396d5bcf350c254255a518a3945b8658798c57643e82ce4ed731f471d6f07d315996542e616f755890f70e73a4c48c49e64ac2a2ce31260c3cd8747c8784a9895bdfd09573458cc398a5c82e43ec7d0b72f4e50b998333e1f6b7b92d5887ac62de2de5b8b1b7e7bada05360c7d96b216392172274b78790fa7b9870812bc3145cc7d664f333561)
(k 9 14 0x32c18a1fece9d217631618aa1862ac24e9ce8786647d07faca23642833aaf8fa739e62ca0b7264e7314344f50658ce9d2628b5879162314b92e67999d0e72645ac18aac9e63c81fe2a879674e93541e4f5274c704c98a584f70991ea0f56648904c9ea5c8e90d516113333eb59ce23a2e4e91e447c17347c879172645ba8617239d11236489a611f1ce1961967398e3e8798f75b43cd9d05d4990af3cce73142e6628b6a221562e54334c0b98af19634c9d11ad4b3a1720bdb16306172b5b22739731a9674c72542745c84eb2a474c53a4a90cb0ff2e42c2714b90a939acc8ce8ceaeaac824851b321972d62bca10492e41f47933aac9aa798cc91f34c1e65c879b3233a8d9613dccd1a9362332b09890ba96f5ccc897b1f639c3524c98eb59aa0cb6458918b30e354d48488bd6246a499584362af96f2f63dc5654706457b47c5ed73048aca639fe8d854a223e83f9d20ff0429fe1727391f3556b1a90878ff1ee5b97227674ac20fa245112546a4354354992c246c54b920d57258916b0995843fd1b07d444ab5b4e5)))))
(br 180
(br 61
(br 141
(k 6 7 0x1731e62ec274f717a27559564f3444ff2a660d1f08f9e76a5733a4c70bb18e5942d4cb89d18d5cc2d565674e1)
(br 123
(k 7 11 0x39c5ad530e75846c9960cb50cb780f27398a3345e81f4709466cac25b81f459266658ab1462ec8907399d225610e715e18a5d84e9963c85d82bd99089584a9b3a2a65599a0ab2fc65844a6628cb51612da5eb4a159204c50b715623a384c50cb99628c7d2744a8f5364d51650cd102ce81aa4095e2c21025e895694354b093a6c86a85e84096a3656139cf3)
(br 87
(k 8 14 0x778e11863a42e4e704e9d21432747f9c2584cb0cb0478cb0f3314793545ec6287d0fb1e64e83859d1e4274850ce8ce91e798618fa5a9d21e616e629111aa02f9e64e8a93a4e731c0e2ce9852e66746a99611e798b78b5b3aa19de4441122e665844b3a77ac2286584fb0ef11208f2865acd52e4f516105bccb3fd430fb2dc6141a9aa7099a18b0ab316739aa392b78384e758428c749f605b9fe0fa5c9d23161c2ce8e199d6146756d354354b69855bc27c748e11f6b0b4a2e2614ce8629aa1ceb08e10a19733fc3cd6f2c26593a0f33a42044687d17a6a8b90ff0e939c7d8b79e62d83a59d30a33a6a93ade85bce91475850b0244c709f3ccd53d43cc18a79850ce10fa2e43ccc532d61161079956c2848b3a0e71e66293a1227a9aa1e627511664d9)
(k 9 14 0x1e639c33a5ad8b3a4b50518e15ac5bcc59de33a7991133433470843cd533aa196121e70844cb721e7499630c3845b9f60b51530b927c5ccbf9973fcb79966c9e6186584c586a85ab1616e628b92c230cd939c60d1f0b95cce92223d43146a8519d2444b09b21064cce70d51e61727496a11e33a5cc799d219d364b39ea3862e6b09ce6587383156b32c39cb99d21ceb09c26387a8e11432de6586a8708cb674888f333408962ca197630ce70c58f530ab58f322207a8f31e4d51c316b62cb98f33a465ce1674c71850f30f3675531890c2ad6cb820ccb18e2ce5b85b9734cd9d3fc50cc49855bc3d45ad851111d22dd9d0c73cd8b365bd2742d65fcf51de0b9354e707a8b59612867087a9725d99613a58432c779aa3cc11e2fe3c83cad66a8b93d432c274c507a96e1ea55824c791e64e9aa13a5c8629527398e1962ca798d9973584152798cb6743bc62d9d0890896745c9ea6a85b8d516110a6583bde72164ecdf8c6996ce835543594e1334674c28b90d53143cc3cc9f18518a73b761f63cc950dd99d3765d8dd9566a9ce32c2fcfb05c996334619e633818a334ab3cc518b742c17227ccb18e18a31cf316e7a810f32d9d50c33a4cccb1ce5b830c6587a98ace9893cc18e32c7d1bd254704f50634b76749d98a1eaec82ac8912a2d62b2bf98ac29aa196888708519f63cc384cb5849d36599))))
(br 75
(k 9 17 0x5b96a8d8b08b73dc09318622c4e8b73fcc721e18e196b0a2209f0f32d41e64e9521e65e98ece9d222231c2d4cb3bc584a188888b31623cbf8e93cc88961274c70e930c31cd104e98e13ab0996286286658b08d13ccf739c1ce1ce5da1e19d2ca3c98e17e1ce3bc890cea367489d9652e4b50bf98e3cc1ce32c9d91216e0fa658c51e4f705da1e5848888784389b31c578499331f59d3a416e7b824cbb1e4638f33d49d3541e45fc888d517f0c51724eac27384d8950a93442f44e9721726a9e61e6354b088b2761aa889de11121c858af97f0cb15e1f4bf95967439c548b71722c51f19d4449d3a42e413a5b94750c8883bc890f26a9ea6982ecff1a64442dc47dc51875fc09b3d57f354888558549a2ce8ce8d15845947a8b782751f11e548790a95fcb0996102584549a21ea1ea2e8d52c25c9a6798344f30d133ab08bf96f2a60812bc7f95316d5bd430ab33ab09aa7b87f87f8933cc11724c24cf32e4a986a9fea186853b2a65dcc1ac27799a18a1f6c296d0b69eece8698519fe7a85b9ce0b3b66c282758b30a5b82558530e34d7f04eb2a32e5fd59674e908f9ea0b76242cabf8fb354754e961423e5fd990ab30eb7ace27608d6645796e2764e8b2afec587a97f5b411e6696716713a2dd8b0cd16e7f8c5aa60d13347a9676659d3cc3dc7983eb4a16e2142dc7fb127a85785cb4a7483d4851d24e84d8f531a1ea3fcb7b4262cd51670f55fc3dc5797f3fc5fd991a161c275530e71e6c5b3a0ff2de7b83eda51ea6a9875b54309d09d2a633a09b614cd664f31a55b46645fc9d39d1118d0f75bc68d99079aeea38c59773325eda118b36651cd302e4a33dc658668f715e7d8d082e4cb2bc32c5c96e1727b9e634dbb0fb1e63dc3ec32cf33343cc658d20e71f63dc65b2a30c7d0d09d217a5b8f32e49d03cd6716e51c68d6f65461d6d0cb3350b584d9)
(br 141
(k 6 8 0x2b25a8b993e5d8c30b532cd50cb18509f6748f8be69868869ae6152b2834d9d32ce106149d3422e6ce9aa344f7)
(br 116
(k 7 10 0xfa61454d9d354bb09d1875bccb0b0a1609f32c5847f96e3ec2fce7274d90e10c316e196b08e70e762c0a188a234cb274ff364af0b10d50a92056f06a96aa98478674a92041f4d516b3858b0ce8d2b2a5a8951c2b09176744a89f0cb2bc32ce70ce8578aa564b78be5b84085a89f3545fcbb96e102b08fa1766744cca396f2dce1274d3)
(k 9 14 0xd313a1a54ec34c5793a15ece8d93843645e826c619b24e8859a22ee699ce1fe19a39c6ca3e3d43847fb3a0af3fd730ceb321fe8f88faa65bd850b516e19d23ce10ce861a3e669de34273ac26581b2669f63dc2ac384c316a33261c3fd9d0a395e2d6c3ac23d4cd3bc618ab2de3d56b0439dec5877aa61de3856128e69819a7087f9ee6884e8ff0d7936739b20f717f39cb91ea6996e19d2742a62dcd31fe7a82dc5589f3d42dc674e1274174f71a5584d905796a1875842e4b79472c25acaf334ef09d2a6342b083e95273996a186c9a6274fb0fb2de7b85948f1f6778ce84708f2fc7d9ce19617a2dcd308f2ec23cab3d433eceae617612626c559ce19a7d8669de21e09517a879ea16e7d8bf0e727619d2ca48956334ef34d8b0559ce3ec7a8c297309d34ace8ce87f9b27ab3213e3d4ff1f63bd9d3343bc3d43d5733fc73b0e2cadd8bbb4a62ce110f3d46ccbb9de36e57c6fd8b39cd3051a3a1ce3d5e316f5ccce8658d91fe999eebf84386593a0f75ecbfb4a755870bb624558d09a61a161c274ab6645c443c77956d29ea2fe5c4685871734cc6945d86993a3dc9505d9ee5e96b3166845b9a613e28c5d8b7334f56a4156698e71ee61d6d0ef16a2dc738f70b73fc1eeb58e70c33fd330ff30ed082d65e87796a2dccb9a633e5fcbb62d9d50c43c3164a9b230e7f8558d0b3a7d861ccd14734cef0c59a6738c28c2a3a5b44a855b3a0cb2744a96d33a33a5cccd684f7584d50b085e9aa14311e5e9561aa588a90cab160d52c22f9565a9a602acb5674d32da688698d50d52d434c585a53641a6ce8ce8ce96e6c93a73833a878e70d3274274ff2ec5882743bcab16e6997a2de54c4e96a344354cb3d511)))))
(br 75
(br 194
(br 141
(k 7 13 0x1e623e4e83cc9d2f417ad495209d3cca131c65c274bb1f60af14e172cb96a79865c5d8b92d4f735454c5643c9e666847c2a4e96a45b85c99a5bcd30c717a2de23cb70a9284f3088abe638539a614e7f99a0bd34c7f9760713fc6998a2b22e4e919676847cc3054a3e24cb29fe1767b8cb0c734ce5)
(br 136
(k 7 12 0x768a91d21de176739aa276779220d2b7952cc922768f50779126a85e848ace5c8e934c31c2e431d593a46243bd59354b50e709332c618619fe1d24ecb39a672828408d6648f2ce5c9e60f31a6cc9ea21e3fce5334172578d311f32c1992c211e5c9e6578e50f33fc738b61fe34c31c469721725e95e17a6987f96f0af5858705c99acc82f4af254f30d339457ce7694d9)
(br 121
(k 9 13 0x33a33aba8cb0e70549ce7485c9964e83c9ea0ed32c2f45fc3c8a1274549d21223bc5485493a1ded7850afe73b56116b283d5b12c28c8992f40c717a478cb264d51d212213a7a83d4914ecb284e8f25c815e748748da4e84888f8d224c9d8bd3b4274b92a4d30af16a1525e84e9a67b834db13325d426c5087f8c73bd9d069057b325084e8af18e2dc558f2ac8d59612ca15932c7aaea5c99a0e91aa3669b85b9feec8579190b3a6e1ee8cb5623269b6235615661cd99673546cc8e9d2f486a9a70f74dc274e95642b2c19a3095232d5b3226e5bab23b2744690d52441aa4889d2842dc1325b93a7a82e8b7664654488274cc84e96ee09a13d42be6bcebb3270d5959c15e30ca116711e2a45099626ccd6745bc6c45fcf288f8b933459d95765ab09b1727b8ec8d090b59d8704d99a2544886cdab2e5991953a5611672fe57c5dcd595f1ab5fc59c2f46391ec182bdc35bcb70930f52dc24c35ed996e8e96d684694695a717f1aa4e85ddab4dc1424eaa62ceccab208f2dcff624d9)
(k 9 15 0xb932c5e8b539c122335190b39962f4b913272854cf70c48b93942e4e72265b8a33641de39cc48a906ad774cc26673abe51cb90d794739c728ef23e0e73628c9d9312d5aa6584b78768224d31533bccd152172284ac9cacc996ba86cc7f9592247f89d3dc739590912b2698e52641de39d591ca3c8b28f52e4266d58e50e53fc1767f9ea08f51c7f84796e7b87b8ac9f6698e73646ac2be51da31331ead59c36745586ed5960cc3b320890e72a6ac8625ab2e447c73b3212219634d991727ab66112624224aca3e6646cc275893d4ab02dcf52243dc73873922acb3aba84899906599d6648904499a3124896d3645cac26a8153356638739a64e97203b4e7275a71ca0b5705535641b331c9d47469c47c274e711f34c34eac8ff364950d599762c3868face19743c39d4b69c5dcbd9fe2eaa9b660bd274658d315276b121b26a41a612631c698ff6558927454d5967479c142d599d04eb4660ce769c69c4cd5f306e18c38ed5bd7f1f9172394754c4851ce72e49d1833562e41a423439c9d2e5f936439d1d584e9))))
(br 176
(k 8 13 0x3761e6c582d46685b9b2798d32a6332d9a3e33a23e1b26cd9d1b339cb760c3cc1e6669b239c39c1aa669fe17a5fccf8ff3cc810639a235e735d93ccd90831863ece50b19fe3cce90bd3622c66c9a623e35e5fd6339c5fd132ddab0ef0ef1a6c49af32a624ceb5634cd90d38a3365990ef19634ce50b719d60c8f9ce195624e49d28883646586c9a67b85c85c85b97a28cd90bd6a43dc5a85e996669e60cb2745a8ca8d596e6c8d339c2dce50ce93a74a8e0d51e61aa314e724459c878c566439c7558913b664b91891992e4e5044cc71e634c8793a7483dc5c911664cd0fb1873cc7f4e687398a334911991f439ac19891cd664c38b392a1ce629721bb25458cc530eca8c4ada3125b59d365a1)
(br 141
(k 7 11 0x6a46a4d319615f34c659da0c347c638bb1d223e699f616e3446383165b9a65e88896a2a44e91131c578639867484885796a31cd50bd15e444595590796741aad48b52da2feaca3e1a6344a9334f305a99d0f32c6bf9aa7b85b96318e54c47c7d98634ce5)
(br 136
(k 7 10 0x1f47a9962668785647a996ce832cf33345dac617661858ce765c39c61b061e360c3a45cb567981423a4c73cc87a66d381e6d596e3346185b8cd35e1d261ac67f8668698e71523946cb121ce1e6668509ca1ca6cab2b686986c84f99f1c174cc73cd67)
(k 9 16 0xb70a95d43ece513a638af23e31a654c48acb3a6c87d84e9760c18d930da75fce709d09d09d69d7f0c713a5b96716717f2dcd934c1de39d9d133704564a38ed6646ac3d48fadeb68768e559c16e18673b4e748c4aa665812a4e8e5356c58ac83fd3716e6cb3a23eb381fe4c9ea2e42e5cd16708933474dcd66469c5b8ff172b68448449eace85b5971563927449bb3aac817687b1659ce95d40ab364fb1ca33277828cb19567b82dcd319d3326a56339c4cc658c30f73642dc8f9a639dc50d896532e635a9066b3a2cad29b207ba3a6c8cd1ea1d2d4b921ce1a67ab1219d634cb9653564dd596cc3d43d47b9466cc3d41469985a9761767bb3a0e69b27db56b186c9861cd565653fc4cc594d30fb06c8cd674f71cecca8ebf9aa2ce0274af0dea3ee68579eac596e5b4d906651f11e5b96734c2dcc707a9a6768344b73fc3d4b2acac68cb137274c707696531d8b05093a31a274b769c0d66389d18632ccd6ac1ab32ccd09d1370cd275ab3643fcf5664354cc82cad5b161eacc9b25786c8d3a6626665832d33634cb8f50f53168f88fa8e316b29a60d53fc3fc8fb327bafe0d509d34dc117f19959cf50d51a613ac5b9a0b559439abf9ce16762459d193d4c707a8d5b9a2a5991ab2fe47d5933459c564bd0d347c23e48865d1f724cd1893d56d5d45d42325e95334c54c639a21d256431cbd27454c274274bd1a2639520e913aba96a2a63fcf71c90791a648854834ca92042a49d0af355a93341a66586343bc7f0a128ca93343b4264d531c244214cd3459915916e0af3d4335470c72dd8b2a609b3a25b9fe16e61d370b71fe0b73d58b15916e3d53705eb16b38658a13349d05499a3fca38285371ab59d5909b8fa3346889b1833d4b7664d9674f3)))))
(br 101
(k 9 15 0x2c27386987f91d28c298ab564479ee15616e7b8fa0ab392c48558b7664f53542fc5e8aca1e748ed07493e2c2879c211716e6987099943c43cba89d09d3a4e707487d34cb19de0bd39cf72a435411e4388f956698ff0d358451c5c8ab03690e34ca58a6ac84387d2ac3fc1f59d6241f4b9354f70b18b1956acb4e6a8509a954cb081f5a92e42b2445a72a65858939c34c565532de3fc1f5610ac9fe8d9d207b9ce34c8c91e59cf507fa367696a2d62325ad6f16b54c5ccff0778ed5d4d8b322ea664768b99febf8cc858c768579c27fad6ce87083845a9fece8f746c5d430ec2b32087b32bab3a23e10f6659d2e2bf8cc85f9ee384332ce9deb59aa1c233a43c54c69a3e77ac2668a997f1990ab614c487aada6a82be58c999aabfb3a0d33d45091f10f1feb382c628cff3d59d0429560812ad9d0b796ec48558689fe5bc990bf354f7185159674e95ac1fe5bd952a613a6255944423c34cb715e1024c8579a22ac748e1584d9)
(k 9 16 0x30c73a223dc708579d23326685581027f89f3a4bb02fce926c55827cb90ff16b4dce92ece716316319d4dce930c30c8894633a27462d1101f4bb3a4619fe3dcb701725e88f9467b8bb1865b84f89b05dac617a58c4e9565b8c339c748fb584d90b90a3384878e70204a954c2dca3ac23642dc6c96f2c213e1a94cc6c96e5485845196e7093a7485e93b18634e738488b73d40e767443cf562c9d0ef0f519c748c487250f62c21e5cb0a4786191728d530ef30a312c5ade1ce13a6c8489deb0a22698768ce8c59da6982dcd31722f46885e85e9a66185d866aca33a698674bb5cce13ec2d4e91733dd1b04f89539c39c7a9c23ec3a43d41d2999ce878738739362ac27ca30a31fe19d6649b2fc6a4e723e23e51b0a332b98264d0b1a5ed9d17b1f42f6b59ea5d9ee30c9d099b523a4ac85b8fa3842dce70b72b22fc2ece143c43ccc9ea13647c70873b3a2763167392a2767d85acb704fa220bd39d6b16ec485e9727a83b83ec632e44ecbf16d2c4136b584d8ac9564797a1862d65fcb998b2ac7d3bc9134c16e5580be5e93669867488947173159674b287d5acd314719d444a33bc7f862429976312698a30ef2ac0fa429720ab6147385eada11f17a17a55b92ceab27b82b2234ef0fa699d25a83fc9f09f19934cf5061c5faa65ccbb0b52665b8ac836b32699ee33230c34c5945e8d35d55905e9a623e6186659d23e3d4a35acef33427c2c24f9c212a7485b90f22e27cd31630e12ec254d32fc156584d30ab5ac2d65593619d2fc4a8ab13e5181cc9995623e5fcd32dcf70ff30c1725c455ac26144a866859cff2b2c4b3a28e2c62fc334bb3fcacafe09530cb18b197627669ad67d858c9b0b6ab25acab13e2762fe3c83859d58cb59761762da1f49b1566987b89b2da2c65d8d32dce7364d5)))))))))
(br 186
(br 120
(br 101
(br 117
(br 163
(k 8 14 0xbc8cd2c42be439da33c5c427456a3a2e42b4ed18a2e21663158533417e4c88b2f5d915f2c22e43a4a185c8cd584b6b7234264db333e655612865fcda8c98cd1d2315850cd5b5690c79af286315616647546ccd38cabaa17a668795cc1162c85e9d226414e668f2dc84381e48727c61c5848b3bc1e4cf63d796b45e463863ca729e5e85c8539662a4b88e927c31cbf44c0fa15a408bd6bc17a5c98a0ff64c459663725ccc78c299907f2f4c38ed64ceaaf211d14ca90b48b91f42e4b318a14f6f4a95c4e7)
(k 9 22 0x1fe498b08b09261261b324cff59c5dcbf9a75b54b0bd11d10f5b466a965380f2bba961ceb998f0bd29d5929e2da1da3d42e4cd2daf399d57c1d2564bd1da17a5883b47d2e42f4a933c1b33cca70a754c2f4cf0d7aa60c297b1b366de7152ce8d699d75444d7357c33a5cd5f2a67385a8b915f2f4cf24c0cd54c811520cd204c28a967467466baa2965857319e7f82a63f97a0fec285e99eac84987f87f8e724de70e713e29c39c811fc678bd0930c51642645a84c8fe15a539020fe1e757ca99265e85e99eec81e55318724cef63c29c30a2044f99a2b47909317a5c82f4b90f2679dabc8b68ce8ccae63a4334c2af2af8c78c99ce3bd53069cc39fea5839cff17e19a77aa6e98af83c91321c44d710cd2e24794e16a1da39cbd0bd2a43c99ec687f8ca8d995a3342059d0932f476bb2bc8c4ada11d172ecaceaf99311d0bcb663b2b39a357cb6b1e16715f585b361c47408e8f519aecaf2d9869887b66f19a357cb6afe06b5b36845e45e4cd1e759c3359d1daecabe2f2739135ec0ed5fcb68ecaceafaee1fe1991a15e4c490e0ad1e4664cd17a3b5d907691673abeb9859cff0e76cd4305e55f1ce44cbd0ce98a50d9930aac83c95f1ce17a3b4cf53c3fc3e8cd22630e1fe3b26656767c764764791ceaf80f2439fed78314cd3bc93077926ac83fc9317927ced09f0bc8f22f2588a91327f827c790af8f261cff24c66457d793b429e4f88744c44c314795646141f4629161fec99ce3f81fc8b09f59c24cb389f21c5e4cc9130ed764a70cd3bd8f07d0932f42d45c9da07d22ce70ed1e45499ea9b5619a3fc2048f0ccaa630e664335c91855c4ff6b43125e55316d57ced08f5656f))
(br 103
(k 8 14 0x2d4b905c8fe28c2d45884597239459c811670a5ace5c9a22d62d27248b2a45a42d481057ad232ebd9a23943fcb5952c986885a49313e5ca1eb6868835a344595a45e4a92b25ab3a3e810e5188b1c464c7690f08110f1f47f0b510a43ca32d6c996721e3f97110f25c7d5a4591590ac9472d63f8b5ae23e85c47d08b26c813a421e4b84b8fe17125c852e41fcb4826d630fa4b842a1e10a458ce946d288756427c5387992e2d251a8e146214ed08b14e25c64ca316d43c34a4b8a314eac902348409471de2ceb59525e84584b85c48b2149308b1d428c16458c8b23cb10458a31f4bd02e27f8b2b482ceb88d124cb92d43fc298a99de1973fcc2ae2548c284597207d39ccb9523542a4d103f92e0fa518a92f46e464cb09972dab48c99695e4b551c0b91f4d101fc7d1462d59309322cbd5651d)
(br 89
(k 9 18 0x2ce35631e654ccac22cecba3a32ee681328e8cc952b3865d673a4acb3a1fe5658d1ab5b434a1e4d11ca6642f411e7b8ff0fe5583f93e5c86189f224cd0ff1592c6cb91f2de8787a82e5611f41f4ceab207f2f45c8f519d0b92f47d0e71fe63d1d22c674c787f5b41eabd83557b4741723f97a2f6b688e8c515f23a3e98eb386285dc9d3d40c32f59d5642e56d43c1622057905d0d15b44e8694bd3322bee096d1f4b91991ea674b690f224cd68416ace8bd09d3d434c688d516a2c439c5e972156548fa0e728e47873abe2bc0e65ace747c2b4275792da7f9161ee3cc3cd5f2162163dd8f0d532e15a689feb383dc858cbae269821cf72f414e3488104f8930ff2ac7d2e427c799126899a2ce2ce5e45b56132ebd8d98dd9b363c74d7752c3fd4318f0ff17139c3fd8f65c63cc358d0f5a442c73873893216c78d685c856a3a5b4d12e27f86cc65d0f39c126419ab31c3458d1525c4e71695cc18e4996f43c21c7b96f2acff0931ee43c3565a90f39d8f58c21ed397708792614e55b1e3cd4b05caee6546d4c79af4745a42b46bd614757f28665c3aa63d615e432ab4ae62c2b8866adea38b1ad631a3665e45e5af17959c6359d2d60bc9ceb5ada8f8b5ade0b4af25b4e763c2de8598f13e3cc7f06389f10e418bc845ada274e730e7faa61ee13e7390f11d0852962bcbfada0ab1e43f95a6d4d106687397a3e8c57540b91fc4c95642c878879ce728a98cbb3e13e5e90f15375429c74cd13aa42d8f67436a8e8b490f675995659308788102c881674568793542b49909d314264568812d5590c68d21464c9710b11868797216205a9024c873912569ea0811326246910f0d32ac43c811321a55909f0fe43cb92f42a443d590c99ce35569312b681fe2d8458fe28c9d17a1520b64e9ce1120b22049d18d1460f4990ff1c4d547421e3c843c7913a21e34c71172ac8cc89328e5ac891591535a46933585)
(k 9 16 0x64c2a4ccb3a15233264c810f71cea396b47464d8d0b93b4b684f827d1f11e33aa18eeac2cc99a16b3cc768f759c2046196b43c6744745b47d03e91e2d4bd1641525c851cb92f436a5e82f49d675590bd10b6747d0bd1611c95e47d0d9aa6c285eb3a8e9d209f2742b4274b943c04791f1a49d1025e8ad22c22c22cc2a3a33a22c7d2da54851c4597a0f52b25e93a1165a8ad17117127c639720bd3a4274692041f415a8e8a630ab888e9725b4a964ce701f4811245c99a11d19ac688597708139d970a9a3e23e558c3056a3e7390b07383454b30ddf163664c2b2e1c16348fadac783e8618bb89327c4099a33a5851d0933d40fa68830cd13346aadad08ce94f2e665cc287a8a78fadaad60d51528e8116738fa1ce8f95a2c26688f8cd18750d6d51c895a466443d6303f9cea98898ce9ce3cc7397a27d9316d3942f4c99a20d16745e8c32da87ab215310f58d930a1b2654d6d2040e92f561064ce7474e6ab25b5470b91022c2a382f421c559a2e696d18a17a3459d10f30d593342a657cf319339ced0f31d263c768c359c3d48e8cd0f307922615a73abe1de1e4898b69cea99260e754c2a677af21533a457ca79535e5d9312c78b3989332172bc9da332172478c50dc9724757903caf26682f4b923a74a8e05a9ce2ad93073b26a981ced7a8e18e79afe1e67547391311f54d7710b28e28e8faf60f244c22ce71d55ec34ccd57c39c30d5f43d5961439cd08a9b7a33aca8afada2a66684f8b19561a6858152ea9a62a6c98cbac673887986c784f88595310b2a6ebace3267383dc77aa611673b1e0ef54d43073b6631a65d8f58c43c689130b915273abe49822c9d16a1165c8bc99a1e6688739522862e4344f31525683823ebaa0e74747ab26334628a92f4334bd866a86b6a8e33a3aa2fe65d9d08f1a239cc7ada5e99908fa9e57cce953615595a497))))
(br 121
(br 115
(k 8 13 0x25c48ab235433a6a9325c4bd1b51590b96847d30a8e86a8b32742be5a4d096b4742d6a9b7a3a8d0875a8e5ac0f2c2875863966408b68d316630ca90b327e68b8a0b51363153f0c518b2f5691473ac7311d0548fa2c451cbd0fccf057c3eb422bc8f96630654c5b55f0ac97aa399e08f57c26ccf3adab22c2c2a386797f52c33d530cf5ac51c4fd6b19ea7852c930cf29eb5ada06993a0fe5684b95616aceb0a18a18a5e4c70e933a5688f31c6743e98ad28628ab099674d519719d5dc674628d534aef99e5e82b59d6642ccbf8d799d4fc1f45c8bd33cd156593)
(k 9 15 0x2041aa8e9d210267867952a596b04c827cc73a4668d319e408679522d55f0314c719e0fa668b52055918d0c51aa5b5a11590e92ccb3aee1d259c5985e4ed565850d28fe34a34a34ab20638faac82e54b62ced0ed59c59d7133c18c3a427cb914720c5399e44ceb0eb0b31a63ac214cf19a19e306a193f19f5acafb4a1660fa9f831c67b262c9aaac8408cb9220eb204a716b2b234ad219e54865cd59160c75dd932d6356b384087d2d6679d2ce97a2d206698e16a4f8a73541f57f27d5951d932ce7f8c19474fc1fc334c714eaf9a25984f95f34c31c628638b315f2b2d599a7582f25a8fa16a5985a99a19a628b90b93b43b4a933c4fc598629690bd8f209f204991991f4b33546988e99e0b933c9f8890691122e4b3334af0d302e57931ceb1660769525a8b10a92e4cf040b3a5b4d519933434c44867421d6d33427cb687f1f45696633a679a24283f8cd09f5a41472d657853abe5985993e6a8539d609b3547b89f1669f84fb1605f14e65c4083f92662c17248ad651dd91592f2768c99691d26a99e5eae60891931162d2d285cae2122b397a2ee22cc982a4b52f6b38acb9a3e82e57906909f1e5591125a4cd1793122eeac8a92d2569a2066ab25998a1021022d53f0992f456413e2be57af62d8bd92e19a5a9660b35c4a30b329c1664c8892acd50bd034559244224a35dc2be54d5911212ea3ad229e584ac8d386f2ee1224bb3e9f9a61672a4bd83445485488b57cff0bd8d157c9309116aaca3a02cd591a48b14764c6756705c8b351d712f42f25482d8b51225c8488b92f4ed0449992cc628b9059902c283b4b92f4cd33d1f))
(br 141
(k 8 14 0x394688d50cd1aa5f9ee1932cc1ee5999a1f4b51aa8e9223b42e4cd1462a4cf3fc0e92e4cf0ed19a628af8ff19e539d60cf3ac33c9f34c5b45f8b49890b6972382549994747699e27e27c679a60a91da678ff18b27ceb0b30bf3fc2047299e19e224d31d66690a09d056ad23a8a7b2628c53ccd15929ec69a617e17e688cd06748b09b166c985c99abd85c96a679fe19a022cd11c47d07d2142245c99a28ccf1aa7b95e1a235419a2fcd11aa16a18a1165a9da05aad2b6b260815645c99a679fe34d1f0a38ac96945c67b2604994a0c9926d284993e5c4b33446a84996d16b1663488b16333a33a5984d88719d12493116ac8b895211e2cc45972679ee14727c34c3a41f49b24c24c4d91609322ca733ceb0489ee1a60b3136ce88f0d229ccf08f2e5590b3143564eb334bd)
(br 161
(k 8 15 0x15a65d0f31a688528334af30c15e1a2ea9de558f70568578975ecd116a1a25e8c519730ce71d519a45c63c449ce0bd25c519ee69aee2e60d10d12b46286a97a558b99860b998651c89334ef01f43887525cd118609b564689aa738bb94722e1932f46a9ee09d3a45688939cd35a41325a96d31a204b52f6acb260b564d691bd33a5b4564bd43c0af5ec2b50f16915a5ab26688d317b17b47c5788f0e943cc539c47c2f65e843b1a6882a6439a23fca303e9a2628cd3dc15eb38cd0d543cc32cc3342f439c688bd5b56911d624334790689561ee5e85e8d12d5590cc8c4ae22a468a3a2d2204548d6b263456d03aaac9612a67bb3a2d2b897a1a20b55643497a878564812f26642d43497a6685e979152769460738fe2e251a3a0b308b5ed0f2f4e933c3d45e8408548116a7b1e7497a17a1ea14a5e946b999e0e933cc30cf17a69834cad39ceb)
(br 116
(k 9 15 0x1666a8628c985ec8b16c3550f0892d4b31721662b26a97e7382fc588b95a418d39c5b2cc2cca31d66993a0b32cc6394739c51cd364c674b885e4816b5691d61690fa698b18c9a8e3fcb598e15e39cc36f41fe5dd9d7441fe638699ce30cb919d1ca059b0a638ce9a632662902ac8408c317e5295a0eb28e5acc7097326136878a988b31c12e8796673851c4096609910259897564779aa1ce3acc319d0eb18f21656475b565ac8b0b314611675b2611e5ad6701a49f2c62c6d394a16369c2949f63c1a52959d564bd8acad68799e5e828c7797e12e10a5998e05b18e6a827440856ae26a8a91721665e86a97ec99ce18e18eea96730c7581ce2cca51aa2bc58ae20931b539c674af2942bc54d1f1ce3e9520599ce24c17c5495e52b0a30a1d6c98528930b31d6ac91659cbd33c2a45c8b307398e9f8499d62a6584585b533a0ea2a58575414f45caf14747c25c931691661711f4c70972d2569ce3ad9334d1d)
(k 9 14 0xc282fd7719e558b32242cc618b58892ac112d9baac28614c71615ed930f759d1d069b82614cd0ad0fa1ea448c785dd8f32627e64cff19759c994742e2c799a3261667a858cef1ee39c895ad9d0c993f1cab684fd6d2d6684bd059abe5b51d0b33d43d4b6b0a1ea36a8e8b88ad614c68cf8c69a243d6d2258916b1ea1ea3d828c7b0a33dc6997a23a1971f42451d6742145eada0479465e89b1567a99e0fa5b43fc9d17a598568cd0ab16634cf531a0ab63d6d03e8f53bc2fcf767434c1634748f0b51f46895628e28e1cd9321e19321e5689d3d4b339c895a41a65984fcb495a738ea98a0ad1af614e70e734c43c69a3e17a628c36cc6645e8698e74fc2e62e62fd933fc878bd0c282059331c791321d5264b521e739661a6186578bd19339c9767427c30cbd14e28c204b30688712ccb50d130a2985e98a6783dd9d0ef11f34c60c8f9ce9f81cc4c87909943ce72cc1a68f8b303c9a20f2c29ce23e5e8c50d117ace92e0fa334cf2ad59))))))
(br 114
(br 182
(br 136
(k 8 12 0xb3b422cebb8bb8cf073a66c9b1230e7586785d9d65e8678eb3343bc678c49d6769520de942678588e887d1da29e6699e1d652833cb71bd2c454cb319b1d639c678cb29593069dc57e4da9d1684795e42641664898b2945d857ca9976508a9099152698c59536c4c5942166284911a22666a836abc98e54c624912c2528c98a9b16549ce30a2ee3ac6794277a3218f74471577024ccf3fdbd1ba3ac0ab26466ba221e529660f2f08dc9e134a1931ba558b31dae892216629450851c55b4e46c6a96f2440f23ac8f3b5c107fb2601667f99e3adbd284326284c7294795e559)
(br 101
(k 9 16 0x8d99e3266f454c878d205099e10a52b1e558ed5642cc1323ac6eb1ea1843d8f055b1ec98eb342bcbc231a382c2850aee5e5b936206ab0e1ba558bbb624c84c9591da31e558b597a2946911b16b6c4374529563b4a1624326bc8c9bc22cc19554c75963285b102b4e720450850b62362a9a3e8c843c312b3b0a15618e858ef19343c62487aee528c210b0bbb1eac8fa598c48d0966166bbb6231e232d89d65c854c971a12cc1a476aee1da758d395307697234e50b421da6ac2aca9b1ec9af20a133c598738cd142758c28c28a1b267384b8a51662858f1435ccab049153284ed059a161322e454ca51427385dd6f43c6956447c678685ab3ac478739a11792a66c4eb28433c8f9668c8f22d61bd2ee3745594232a2acb323ea9855a962a6b39870498fe6545bc8db0e54c1ba2cc9994255b120bb2cc372569428c8d3873b262a62ac1fda13262f4cf0a99ce2eceb5e4a902947915f18932aa99428c84796f21e2ee64cd08dd284990eb1ba2ccd08d59975dc2cc85b26c99531665dc2cca9a66166bd90f1d6c785dd5352d5911b0b30e716675aa65481a44089911b2de50842db50d563c46cb7b42654795645bca97045bcbf8ac98d30e625bd18f5dc2eeac95364d4317b1896846e8a99522321de549615dc584b595364d1f0cf16f63c34ec68d19ab3ad530a99956ac21ed5b4e1cd36a68d532dec7868d8f5ad935e5c9)
(k 9 16 0x75a32232738578e73627c87c97a27e2142cce70612f5d30b99a37242bc53c619ce8c8bd3ec3e4244c68b51831ce638599a68ca3e1420638cf28439cb51e44c96661c2cc4c8de93f61d890d33721a63dc7d8a10599a65eb927c8284b39ee19e2cd0f1de12e3e4fb1591f22d64fcfb0792cd730c48c496e5c9c91892647042fe5cc508f22e4b30b33ed5939cab0538b71421868f9f633c156509de3264cc156508b331c368c886d1632a62a6acb7a569ce8c9aa1a230c47c508e75dc2d42ccdd3e424c06d3fcb314a688dd64c54c69861987374bd0564b339c724dab1ebc98915231e1fe3c855af22f654b7a67869829e23d5339ccf186758739930ff1ce5487fab26e8678c48a99422b26696763c39c61a3ebb833ce70b92ec2a6739863ec2a673873986759f2568668558ff37431a2f6ac9fe678c19d65dc47c2acc39f2b083e5611c91fe39d5964cb70b90a10a12ac18f39cb30b32ad930cf5dd590a123e2f4559f26aa8630e19a17e3dc759f2a39a10a7b0e5b86987f5643ac639da0fe56462ca9069316e48ed33c2b26797b0bb3ec29e5b97a0f924c11e5e9662ec32611ea99632845999e7b85a9a60b72f4679d6c782cccf0cf19362c624ac9667f8d31532be758ac94b13f30aaf9f61931d6ac85991968419e48b72067b26684916243aca92140ab2fcfb15f3ac1a47699e5e87b8528bb33c33cb707dab25f8679890cf564ff0b9057cb5966d0ab2464c71532be33ceb285730ed0fe28e5acc71762be5f8498bf1612dcf719e2a664cdc8599721aa33c6394b624ff0c2b3629ec79773063125e4ff0a933cc30b71da24cd347d1b)))
(br 110
(br 172
(k 7 12 0x1020c69c9584b32647d8634635c95844ca8631a0e7264614e7264759668881fce70e08ab264b332c0ff7049936aa1850dc12059903fdd3444222cc86656f32dc12843fc1862f5c12c24c859b6a186382508d30c30993fc326638a139c30a7fb2e59a22488e9)
(k 9 15 0xc71fe31217b2a4e91116643a59108c98e65abe2ac7fb222fc34ec5874b22c68f70b70ff50c50dcd18d32e6851b5ec46ccb11919663ac623235e1ee8fa361d6a18e908cb320bf2ec7595265aa6091264332332d5983264244c5a32e680c24cb32c68e95843e44641227ca3e5951b0b991f3e5431421d6888cb047cf92ca8d875a2232c6908fa3616e65857b16196509526680af34c91052abe595c16643ac33c910991562f45b8bb50c658e90a796e46c1c4409d20eb14ccb294a90b70308a92dc5f8c316139ca503dcb318633d1b1a6156739227cba22c6176142678fe3ac07f50c691ce2f4ad0e6af63ac528a198b0c6ac646d9130adc96e2c6156b7851db90a163414a739d6a999616f50c11b6e5cd08dac662d915ec75b923920c33ed6b11705e9f65b90b0c31427f85b952b18b79371fe2742dca959c0e20fe54ac6152a787587f196b394a7486685497a2846186194a14a39cad16508d94a2747118d19a548a12dc14a8d9d27c8408e7073902528408a52dc14a4095a19e2dc8d85d99654a32de8635651632de32d630ff68cb78fe57dcd03f996698cb15e39c850e7444b2ac229e2c6b9854cff50c0c252996356c8b122c616f1471fdcd2cacc8b28cb585b910b0cc8ff7356319957dc90dc99154c5ccdc8bb3168d8b28bf8afb8265b3215329458c8d873aa62de51cb2b22dc8689893fc2de3fcc8ac6e482ac39c7fac6e6965665432a41775fc705730a56455f0b998f3ec2dcd32167656307fb227656707fb6661d530a5584e90810fe18b2aca996f2c2a18a99d207f2dc2ccf70b730c678489a68d8b78f70f746cb08a19ce529f21565bca787398b28634c65ac659c32c7591b57c1666591f17328673aa60638c31f4990c7294294888e72456146595))
(br 118
(k 9 14 0x5e42f267ab26141f4678549a215230a638619a25283e9851a2ac88c8692b25f8c5937284e70a7854b9a5282a4a56145e429585142ac852852986186548bd1f4ef1992a63324782fd6f0bf54c54d8b1428c8deb120d219a2de32626d53294508f2185745995e414231d85564eb0cf0b90a933cac9fe2ca26c478a10c32e4eb054ce716e7588c83ad535e41bd5e55323cac83ad793fc4642f250ab2244ab33cad50c3445288f89730c5d847c5e986638688614930a547cc719912637ac485096515f0b554c5cd6324d791852f214224d73564cf0a98cd2ca5081631fc5a94267ae65d833c2b57930a8f9867f8bb93f34c17960d5f1991725e5730bc98e222538ad1722845e823ca163d530ad0ad5cc2845e973615590a933cac95a2d41a6ac96e2e45e8bc99a0bd1f42dcad31c2e42dcad30d653ad1b0e7063b262846148f8f2664a50a1334c480b395a2a6508d229e5bc54d8f1e5bd079142669d61022a634e2e6af9d60d264d0b1de3c8b18758f2cc94abc83c8a11990ef1e485850b0a5286f429cc291e15aa18c29423c9d6ac830c8f14259c2d46388fa162163c839ca12f259d850c730acc94a08faa63bc645632ce30c975dc15927457c93124b7857c5cd7924c618af9592dcb3861ade3c80fa284e71a530d5f0a12f2a3b3207d11e50ce719917e1e57954ceb2e42b46145e8b515a11e15a558f2ac84d88c96f11e46ca11a40f21d6665192042b23ca362aca533ccb)
(br 102
(br 86
(k 8 13 0x3491907f8bb3ac50c53c690eb464cf1850bc99e1566ab7aac94216e5c8b09f21661d6509520ac9221d6cc9721c1564791431a40f25b821ea1b7a3accf11b39a2f631dbd332c9af23725485ec1e4ab0d22c23f9f60a190255a1e11b6cc498498c361ceb3e5650792322e44653f0933e41e43627c8e22e434e758cf1de8cac20fb1565f8a984996e758ac875af22a4ff0644692322a41f4eb24ccf0eb0acb56644cf1592fca146c19f1ab0ff67dbd5e48c99e28e14a7f85d99e30ceb1f2a1ae631a0b75e5851b36145496e3548c96616e9f81e454b0a618176c69332d65b88d98616b2662ecb71866a9f20ff1a43bc1f6c9af23c8479f2528464a7b921fe2f68d8d22167c8a933d1f0ab159124cc91910f087956216614b725c2cd770bc95f2b25b9d629e18e7788fa162ac5850f294790791433acb90eb2a4cb)
(br 230
(k 8 15 0x1a6588cb029d732c4eb11133c33c63858a3632ca111137a53d112e65944299e32cab11111119650b0a22252830d1b0ff3323f8b28594ff444ab0ab50c14c5dcab185664b70ab053294614598fe16e294eb32ca90ab0589d633c3adbd14a2de54c758a532c5bc888a9614a1af2348ec93f0bd2cad28c285b90f15610f2ad0b2cc2dceb32c0c29225993f2ac75a3610f1665593f354b916f2ca1721722a6b99652ac724710b9156489aa09d1b31c4b71a52e56116b0da156bd8b991f2ca488eb46cf90cf1332dc29457c930afac25dc5dcf72d63264fd4f2dc67a3e14210e0f25b8930509f6b5a3e6a831ea995f6142dd7715f07930ceb0ccb0a584a50ef5accb0af8a5061a9e54c91152284eb44519)
(k 9 14 0x57c7cac24fc6784647cac28f8638ff18633c244588759520f91d65b97249a3623e1361f63e4932e4d50cf27e354af05b8b93ac549961521525e4b09f2564bd0eb0cf18f2ac24d3f17631c54ceb1968d8c89aa508488a105b93a1361367596219e50af22f2705591192a51100eb2e4cb645b908f8c8ae68d854ceb445190910f22e5591c166446c6f4879961fed085ed1b0bd90f2851133cd682e5ad0de8f2888bd3ad7903ac5599618e3acb7075942678878509d688af207596e19e50a361d633d111913551904899e5dc245a10c70a133d795642e4ea8a9142444565c1322ccbfa3722222dc2e5a1464685795847d18d0638911a6d9a3e2f457ca5232b79590b718654850b320b725c0ba1d4b72ccb90ccab25bcab0ab10b2cc758549861b92a4cc959199464a554c31a3c919584cb07117223e4884897a1725842e5536e4156508b90ab1e448ab203fc659665c8f96cd9902cca11727da326a8ac823cf961c2cc2945b8c33accb050ab2142758910cf2f22e433ca12b219e8cb1ac7859b1e3fdb916e7d8f957c54d990a119657d790d9abeb594b0bb0a16f5595cc3ec3c8bc8d20a557c5ac91091584a9a328f8af96b2a51b0ab0598a96642b2cc942248488d21e40eb54ca96e41422dceb14a2a5190745bd1e57944585)))
(br 94
(k 9 15 0x488a50ad2e47c8ac8ac8e494ac98549d61727caf20ab0d21527494a14a7c87cb626e4354f929efc8b5af2179184a53125c8286488b9625596d43a45c9590713e5610dc9725642d62a65847f0d2372ac86595630bf21725649103e427e309d25cbf2d881425c99654b0a0997e4ca86151b0598ad46cc2922584f91956246d43e87c8b395f704b0b2a74830c638b70f762459461a8648846d851a63129f88d9f21d225c529863088784b8a98a559d851663accb1891963a4e08699f230a46ca9bb230ab0b625cb5a18919e3aca9033ca51d6a79673a41a41a4ad3e433c33cad1f20fa2b5c95640c31a4cf0a132c1d218e54c7f33c598309720e7124eb1f43ac3ac7d2a456463d532ca1b358cb5b9207f33c610eb19e5483081a4eb19e248b916f2a65499656af20cb1a40c31a4f972459c0fa19e34ac6e49d20eb124a18e91c91a5590d2af2286ac9722861776249f9720b932d790b727e748348e933c31a5c8a53e4610ad08516b27ec489f8f9184b91633a5b10f90c31d246c5b9d61371fc8d99e1d63bccb2a5b50b79d246c5288d83bccb18652952034b62248b58294cb54c6103aca132ca92e41aa508cb15a3a4125e1565856f4034cf96c48507d1f23097221e528a10611420ba294b90698cf1963ad5350c2e5b10758cb19ea38758de294e91a47042d646cab62415a349f2488185244972ac678a39d60d27c8658cf294a907d1221522dea3854d473a42b487ad6196528d2e4815a7396b3e428646c529522367c83e88f23658423c5494a7499e2f20b71f4e931c18e8d8619d25c825c3489d07d284e913206124c63c3096e51cb5972153236678eb2a4cb1fdcd)
(br 198
(k 9 17 0xe91192e47c8bc8e91f22e4690d324426c6594a1194fcac839d3f2e42dccb18622232c61865aa6172b09590bb1ce0d265b9a758ca2326243a45e4b90690692a5896f4488e482dca96242e59929417265859a2235474ab23e5b50e90a51791a630d1b7e42942c2699d25b8295610fcae639cd33e42c2529530558d20d252af265829455996cc82be5b9728c87385e5dd0b3464cb0cb28463ce9564564d5614a1aa65ac47ca199e2d619ea999610f54d8f0a999e2a6659522c659519021ccb64c2d6658ff285890c7ac67488d9f21f20cf2c6584790508d22d657cb08f2bc8f97e43724c8f96643a589294174308dc8dc9ce19e5082a6dcaf22accb1e419633ca10a564c7c8a78a53a4690cf19654ba22ca464704a93123e4910a905499ebc9991220758cf54c8d926075aa6bcb1e3485e51b11b33c3ecd53e424cc78914640f95954f0f957dc113f122b0853dc10c9ac657c285535e4c48284996645e474ac21767c94aca82dd5f2c654c5285b96514339c659d615e1aa738cb6141ce594ff0792941a6739d632c6ab260b0a3e5b9891d29f8429651d639cf92e45e44dc6a9436f4a78eb8a1b92744a119303559350cc4b6a73833ce5b1e2ccbb8a1b26153724dc8c79b90cf2a650b7a0a563c7e5ab64d7932c31e8c821ceb27e3a27248cb263e4e75843543558f0af87f1e43488d99928463d7932c6e473bbac2965564ad)
(br 86
(k 9 15 0x614bc9a369d5f15f32c3e4bcac623e32d670b70930af96e65832cb7186b28a190f39ceb039d7b19943c196cc98e528498cb1ce75b2631e1d2b98cb614244349f25c861c32d850cb3accc9720b3b0a0f2758d2bc8679d215e47c584e719e7cba216e43c16e1ce67a3214f33c699d223e2c2738b098e52b262a659c5cd610eca32b29d619e5bc47c75a3618f33c52ac27c88c8a399e3263268c94a28e0f2529d6658c4a7eca830ca50e73e42a6619760ff1867396610f64cd30739867585cd8f14731e758b315323221e63ccfaf2558bcab20bc942594eb0a143d6f0daab20c21731fc284af1241fc5582cca11a4795e43ac2847f2a4ff33c1d64987c8d22ce64c564b731c69864c5cd673fc5cceb21e1673fc34eb19675cc63d371fc21eb1b926785bc63a9e186b3a3e7482848f9592ca6386396e1651425ccc717e7d8cb9790c747cc30bdb26326748b9863dc92855903f8d25499e19e1725b9a62a62f22a5650b28a61f4638a5284eb46c2ce322dc854ce7284b2a323c23c83caca5cdb51b52043eca10610a12e6594797042843cb0aac824c2dec8b7219e508fa564e90ac9f67c85ed3f1f25c9aa19308133c1e4a54641d615342c54ce70cf3ad932ce19e878d22d62c651d6f1930b388b294eb54c795e428e7582fceb1660fa1473ac6933c61aa646ca90eb0b75e41d65ba8647c3ad6708f94315c31c612ce529722860fa678b308117b18e2de878d21240e73ac52af270434942e48bd8a51432e42a673942308a78b315333c778bca1e0c35bc53cbcaa62a6679d6166284a98599532ad851e55932dbd)
(k 7 11 0x1f26556130c232b08c72e4b711f0b92f27f87fb0a2be7587f9868d8b99850933ace902c27596661a2232a1f416ea191b17323e749720fa889a6392614879d230abc989193664a501e4a53a4b09996541d218643c79294cc9d60d2312614a50b71e42c2c296608794ac9b321992dc2e6cc92614a0a65b8c31e4eb2e4cb))))))))
(br 102
(br 121
(br 124
(k 9 17 0x59ada2144e88d8b6ade62c51d532ce488a9877ab26c5850b897211e779521ab15e1666aabe59c354664af56425c25d472ce061224bd58411e77aa6ce80ab53d91286d98cf0b931629e8d8ce87915ab096f2dc7759932a684c6ac239abf8bfb82382cb8bb943674bcab20792d461cb919d1f62ccbca3633a645a7067aeecc8de9cd0af674d5161322b78c88a79d65ed8b51c59cc5834d8b50c6c47058d6456b594594d52c20b52055f0d55bca992e1265ad6705a8793549f023cb51362da5c86105b15a2b25ac9b1e4d502d9aa25d472bc3545783c99725cc303fade1028d8309563164fca92dc54c236ac8b58b5a36af96116b54d9d0d2678b28ad1725bc61c6cc975845bcc30c354cef08f12e2ac10e1cd1e4ab102b78204ab2e4644bca3612ec58314810812b444ac25b8116afac225c51c5ed5f2d68d8c396716757c4b91e2e42de4b9672aca996668a3e3625a433c598498872dc1664995e15e4e8c39461e84f8cf1a43bc4f8518698cf24c3d13f30e3664396e30e5e47d95e08747c5789f2ac2cc6185c99e2bc691242dc28e7797269c5584e9aa19ea998b19916562cb7953156bcb9e1592be30a6ab6615e17957ccf16e8d9a73161597256f0b796e27cab0872d6a9b360b316e2bc13e498758872dd610ad354c5b662a6195774e88d5584c5b3a15e3365b9562a6b5aceb98224bd1660972cc3485b8d36cc185712f25c8a585990214b07596eafb665c96b6642dcab0b72d60af10e23db32d62dc34c5b956a78d9a9616a33c5b89995e0b95949751d8b061d4f2ce5b8b28af51c51c598b691e30ed0abe0b333c5b8a35ac2cea7956b784d82d54733c598ab54cf5)
(br 172
(k 9 17 0x39a136284628759663c8e69692e40ed17250b325a413e1a51f1ab2cc18e888698b747c5988a4882ac6583b49f4446659d5dc5fc32c5c8af25dab0d51965982bc6794223c658509d615a2d4ef19d09709f32cd52cc311e45846a8479970cc8d52a68f8cb5dd9d0cb3b48961408fb0a30a59922348694c28fe3b455b3216619647cb51cd1370c33b455b0a508c182cccb0bb9568fb0a069d7747cd5b0ad295a0c2ba2585cd31a6282f627c734cb6e4b295a0ab3b4a16647917323e19927c6790b34c2847056530c658b48478d5704b5025cd52b4c296d2cc46caf2246d04fd1f08967423ccb5841661f59d15a374674c55fcb583a2d596b6757318d2d2cb8cba861fe664a985a8c512266476448875b32d59696744dc5dd9d1a423e6e42d448b3abb8b9969372e28dc85acb9ba6e2874d1f5dc47d9d6646e4cc8b0bb2d5b66c280c56151f4fc0b5a3e444628a1714bbb0a6e9561220ad17b2cc5b8610a1664531991fc4cccc8b515ece91217254d690a119626e15ad597731de71772d42cd9f1374cd9d1995a42eecebfa2e62d2bf9857b47909115a32c5cc1e4cb3ac54c2b56f172698af1a40fa4b8bd969374ab704810759421ab4dc3e859ada1737f472579284408478d2942205851245bc6a834cef13e3ac578b588f32e678b61424e83825099e2dd370d52cc32e0d56757716648b0a448184690e69791f4704225776140b648ada7681a63e89216e614912acb90cf0ef23d692f41728884897a0f2658bf9611612e51f0b92ee1e48885bd7f0975851f0b92f53f19d0bb9fe25d1f2221566583fc7f1564f832cad2044284b8214972441e4214913fc244245a517b1e49f17731c6917b18e6345b4912e4b311f1cd33a2c2196e6819643b1a31d9d5dcb316122217b5851f4fd9904f8c3244dd02cd436743483fcab2a65cad207d2cc33abf9370fea3e332ce8cb585771ba122b6969224d1)
(br 180
(k 8 14 0xcfaf26bc779af615475ccb29110453da7ab660a90813557767422454ae21472e447c5953f34c4449f2ac5cc18553db324c3451114f2dc1a6a78a799eb5b160c6b8ac29791ad152ce8c69975dc674f517316730ae299d0afb0e2a56d0bd97f19d5cd4750c51cf57b45fc2a59d19d19d5cd992f2b28bc86659d1977056562cff1b90b968447d8306eb66684c19a228e37662cb6a3e4440ef2f5a16757706d16d6b447c634d135a408659732b44e86b5732223c86b468ae630e8f972e2815631ad9ae65ecc1b5a1fe3328f9a216d2acbd0bb9a228ed6868b422f59d50d6111f2e623e67c67b3a5e450c3bc224cf3d434ca78c39de658d78ef5cc33d1f51c27c5a8f718d28e6586899d47cff062af2326b6855b0a6645e8d10d12a43d59d44553)
(br 188
(k 8 12 0x59cb294b19954c10a1e4b90558791f44968451ca98674930ea47da12a41b923ee28778fc98b54dab15359c366e2abe2ce7a92ec28658c715a063a265488135a2485c8a92f40ad1248114f2a5c90ff09357c1266596518e76824d132a5990cb07f5cc3b49f1d96747a96519f0e2ae6af8508a3996b78a98ceabe7a94f61454c31cde9ea1eadc8628f567437a7a8d5b0a675110b393e1421daec87f0c51965babe18a0a6569feb99020a624c13e63827c9332ca12ca548f2758cc851c7697a348498349da07d1f47d124a13b47fb2e12651cb295a1da23e3485eb3a0ad6f56523c2e67699d1a6b59520fe15ece8ed06995a11e2ccbd1bd2a4125d930a34876972408ce8b98496f4532b4c28c2b1a348d59ad6742b42b4deb82e490239215e444b28a11fd990d59992e431461462942409da0779262cc4d8598ad0a650ae62a62d51f0ff594a91e4cf)
(br 92
(k 9 14 0xa795332216b6156d2c21026b445050b0a5acec97a2da6b453da13b21771dd6cd1105987a174f50a10810ba7a867a2222b0a1661a62cd8704b96e33ced08f1662ee9f89f2acbd0ed08f96e558c89cd1a15b4b316d23e3d49702e9ea5845dd6d224d1244055734d10b32ce2046846898d53c7355370415ec3852c57b0e0d2de9022c2d9832c33cf553ced614790694eb0c52ccb28f2b880fa584a31225e8b690209f5dc5dc5b8af204890890d217a7699e308e09910875b45c41a2b6a9611f3164baa62a6b39375dc59c25cb391e44cb585bd671f69fb0a30a17f5c45b26e7581a97103e9da59cb291e1dab585305311e5946933c2daa59532cca90f51615945ec57d8534c6157b25c5ac25d8563425c3bc9310e2dc23e5b8ef5ed3f0972ca12e7a8ef31db30225611472cac88c89ea635b339a05b0b3ae6c28b39eabd971354b30ff1ea6783dc7faf66341a251859af69f859b0a1ec5943445b0d305853f24cd12445192e558e686849319e6acb78a61ab342299ea1525c5653ac18a0cb3acbb8cf734c8819ed7a22c286583ac7912e638bd99e224f557c5fc6ad6752c2ac284cf08930a7a8bb8eb32d531ed0fa645653b599)
(k 9 16 0x62c3fcb588896b115c139a15a0da22b220ef54d8515318e858a78b78c5ad6615bb0b690ea588f8678d31ba615bb54c374374ad42c8114b2cc2d6445534dc60c1834456d1febb8638ff6ac33ac8864571734c596d30aa38678689fe1563fd1f0eb1663451154c6ac6ad4b19d5956774459c3d55f2a604991f6cd5f2d654c77547644b880da50b0a2c4614b73b41a16ac408b71ea3423f87a9daaf8d9ad616b7745ac76b1ab28b5aa6e089f85305b89f1a6d985b8fe8f84095e32cb2971065b72595a558414733c8109f11e1ea4096e15a3accb050ae25acc304796e68827c23cd56cc51cd1028ae211e688812dcb5966051ad61fc812bd9d031dc117765cd5ace1da2b413f3fc75ba231a55937075a3644b3a33a6e8635b333a0ab174dd1dae0aca35e3aac285989f19e47baa1dabda3e0ff1b4cb09f31a6446cd8539a09f314ed4446446e8ed5942eed5965048a363ac614c714d9d02045333a6789f0c33b4a10bbb3a73459d655c55f0eb0ff2cc3ac9f0758d799e50833ced222c2ae62de1a223cff2d651ccb0ce88919e2cd771ba64c5ac34c558cf3b58547d532a599))))))
(br 106
(k 9 16 0x408b71a724c4dcafad6156cf84491928c33a7c8b92445ac28c558409667c85d8449665ca1e172224122cea262a6b6ad20b7172cc96932c16b2b46d2326383e55f28e1f2244cc844946678bb8f91465b8678b3040912cc82dc4991e11e4485b93e1725583c96612210a4494e7ca1e17743ccc9532dab49a60f2684b8850b0a1b45c432c812e41b4c29715a4ff0acaa624c7f8a98658ff464ac854ccb14728c20419643a8e28eac9a62a634c3dad62d62b23697117a61912bb840824cb28cb7045cd851ead983d5532c2c38408658bd2243cb3a2a651c3d454d9d22432c795c56908133a122c283ca8e63c6196b644b996130a29912cc814640b3a3d5691720a31b46656b16b2a6585854645ac34c892f428e5c9191855ac5947aad2b899e0b1ade29cb988c85eab26785648c97333c9317151ca315912616a332b4a8e11e51d6b34d3f19d15e2fc23cb912211f2b4b98f517e448358204cf1260932bc5ea8e479a61472866982d56523e2f45f83d4a35cccf5ac1261121c4bd23c58c479435ac15a3c8af2d615a51a3e618448b914e17751cbf04894e2b4244a330cfb3e4ef02ad6d2f42aca108f8a16143e9020bd16b2665b84f834d772fc5bb321ea2f4cf0bd5a59d15909f162cc8658b50cb2ecb49021731a6675992d2c28a602fd535a59d5c4890bb1a62ac3d56907a98517a4883e8409ea122c2b320fac38ccae230a3d5690248fa5a41f4912ac970810f56145c4bd2242f62d5711715a4cf2e409134c5789363cb2824d8559c59d6d05ac711ac4782ec6b0bd23c539220bb97e26c5397a44b3a13639a5e86985e936ce834d9d176b2a8616e0a72eec193309d54cab043aa6286b58932ed1f3e4f7)
(br 119
(k 9 15 0x1a630c5e4205591712e45ac69952678bc95929454c2847a8f22e428559152758cc867ac21a6a98ff1792141867faca0c33fcaf0c32a68f87f9ea2f21867f835a44902b0b3ab4808523ea996124cbb024d732ec4b99e27c23cc33e462c62ccf18f0f92ee618c388951cc191e10251c2c2a38b2ad6cc8cc95231ebcade1473e47584faee5c87a85eab21123d4c79913e42b233c6743d4ad664892f21767c9020f919eb58a52a46646651f2d223e7c8c7af23323e4bc8bd6740b524cf93d48f02ecf924c3d8b890e5caa608f91e5aca91727f9460c751cb08c31fe5ac23e8c9592f23562325e4a51e419d314a52a45bcb5b32a985e851d6f1431a6b082d6439622b25eaa64485e8b11ec5845c83f8c2b1a2b269aa64f8b1851aa646418ea99992863c94a19959463c4096b1fe2c45ac7b14b2955308f58ca9044ade54cc35dc179286b084f8b09265c824c52ae663a8e16f30d7705d88f24c2846647d27cac9bd30a27ccc8a92040fab998715249af22f25e83c98623256414d990795e4a554c2864f8c7aa624c2de14a6f5531e579047aa68c830d5314a5483c89f102ac9fe7585e44f97230c102ce8c28c29af6344cd9d18551c8f18530e5ccc7b0a5b58d33a628c699d50c28eb98205b361c51d6b0b91eac7af22ee2eec7a3ea983c8a38478f6588a59532864f8cb95233a33a47c2057917150c79294ff062ae633e61d5316331a2f2b99fe28e47c54d790a53fd8f0a3b3a28ea191f5dc54c54d1f30d615a4cb)
(br 117
(br 136
(k 9 17 0x17a7346b56d0c1ade59c6cc61c9f17aa9b0a18b52c33a7face07fb0ad999d0c7a26674146598bf2943fc8f1fd532a417a5b4915845847d4810af832d532be5889f6ccb3b0a1c12ce1eaa9b0a64454dcd3b457c674b719e2dea9854dcd0a167454d851cd30a479da03eb9ab98a9b0a2a6c88b98a39ab54d9d2de0fab28a59530a9b56ceace3f952cc8cc9911c157c14accb3a332c58e6a9ee48c59673fa584ce8e08f214e488a10e0b32d093316160d5f0c1abeb785855f59c31c30d8306191ed596f0b331e1961ed331675bc9f54d8516718e136b0824cc709323c31cb308f3324fabe13e0c296a2449f14a47857c9314a266284b793e63aa614e28454cb0966362c28614a1664ff1b45cc735911cd54c63c4385c9992cc30c6793f28454d6f6142a62844f89990eafb3a5b4326a999959c23c5fb1633254cb6a9630657ca9a9e54a32079306d68bd1530ff2a4b098b3322f59d1d3152b68af859a8e3fc166a398d54c6359913362cc1b0ab48508b997f073573285991b44085cada13e43c7f84f9764fc27ecc94212212630cb36bc60c54dab142e08c682cc4fb5663d5309319e30d830a99af5dcaf8ff4cc8f6141e4114408d58a71e58506196629424b322e60346afb0a5cc9f115992859d05d8925eab209f6640da7f857ca993e50827c4090f54c6bd6129e332afb92166615691ad185204b924c664248295ad1a4b48b9199614c70ce9020b9205bd3422c2205c916d5a46b47f5c90b9abe54dcd169634ceb322ca0cf46c102a59fe5bd8f061aded38c688157c356e6b322960b769d4f2bec183283d5bd2043fc4fb2631accaa6e08fa9c53fa6f446c27d5318d664664c72c2e8857d1b332584a785299954dcd2d2c28f22f579)
(br 141
(k 9 18 0xd88912da7c83b5852daac8899521fe15a4f8af8bd33c2e4232c288c8ed2a433cbd284584a7ae2e682866993e3fcc18c35fc284478bc99157c2e5610a1565b315919e54d9963c2fc448912c214a4fd590bf2be548a98bb8c7aa6678ac8bd51caf942ce8464c199e1f22325b8c88da8c8408a76645486acc1a322e4c70ceb3218e5499e18e2e431c810a71022e4cf152bc9260da2149f1191da33c191634cf13e14e588c724ca10b92f55f15f059b0a14e1e467d132849f0ccb8a1793b5130bca26c787149331e3c85387928429ca533c294bf54c214498548b954c0856acb7abecc85286392635e285535e42e43568c81e519664bc926b09fe16d66c126af84d87c9266788c8c29da4f8f23fd595cc3fc33a50cbc93e2b25fa8e0a53fc5e49f2b23325b8cc95930d6f1470a1a8e4f8a396ea78bc9731a630a0f2ac9710e8ae254827d6f16f63c5bd794643fc4f972e681a6cf851d8f2a49f1871795ccff17ed985bc8f0c29795bcb993e0b67f8478ce93ec78bf6655319d19d6842268c9a12b230a185685995cca70c886147929c54bcebc8644ce85989354d191b356429c29d912fecc8ec8a75e46b46645ebb20f26645494eb9b561992b2d98d9af233a89a8e2a610e27d735bd5f32c7045e8a91716445c59d0c7844ac250c3fd73316d98c89da17757c9f8af8af96e33ca39123ce5dca1b1eceb32172316704c389309763cad0c7a8e4fc29d5f6cc0a751d7f0b314e2f4bbabe11ec7b3a14f24cc53e41dabf9731432ee31e5fcf917a2e6ccb3aac86644906cc1dadbae661dd96b46659d1e463ccc9f20afb66478ed33a44ca95e565)
(br 161
(k 8 13 0x1736b49f14a13e5eac22f26656f05bccb27cb91650cb17ab09860699ea1723d4a303312e18f664d332c40b5a294284cb17628d7327c2f44f8b78448791024f9961a64790e1420a525ccb30d531af09f2b28784f84f94ea583c94a0a743ca58b1047942618b49791ad6645a571152b285a4cb294ad0b2b1e2a452ccb28c704215ad14a11927c2cca71b413e769023c88c969294294a932c2841fccb30c102d6946b99fe081284285731ea1422e60532e2664792848117928e2e4f50f531e5ccf908f2a4ad17a678584f917120434c1125dd6123c204ff1dc23ca905690a5c851c172448d9902c7ac2152664585775bc564ff32c0f27f87f9992de659830811613e4855cc594a78bb9832cab785cb327a83e8b08c62c24e8b09022a43e56f2f4b7)
(k 9 18 0x3c88166457cf904fb1e1a15ed5f34e0b93fc19d14d9957c811f22d23e4cca8e60c9303c959204664b90895c41b32b46290210a5c9f2b287c87d9692241f6489872e22da366b9ad25c97a2de0632cd611590599121995c4790795bc1123691eb098617968c3964f85989f2757317311e618498ceb465644645fc7905eb3a615794cc294a902ec565ab68c54926cc8548d09852f23c83eb561da3f8499760fa59c9f08c93e538f22a5995cc2dd6f31c1da4f8498a95e45c4b72b20631da5d85e4b3b666ac3b4d9a26176d181dad587f13e3c8bb5cc9366411e5bade5c82ecb71b30d994e5b96634c6ac6cdaf1b32d2564699a3674204cc8d1b0a2f57924c1124f9a317a618675992ce1022322e5995e42e4bc97ab9830daf5bd6157c6442e2cc9662842dcc51ad332bc8ac8998a7b2629e89b4e33214aaf8bf5ccc707909d14e31cb30cc9123323c8fa1792e26647d2e416e3f98ab085b9730b9af2336664790c52f25cb5a1665cca55bd470bf0891422de0fea39622fc5288f21c53ca385485cc6bdab1e45d98eaf85483f9ee15247b1e4981e45e8a929cc31991661192cd71057cb35c59d0a95e45d85c8b69475a42e43caf22a47d1710f2112368bf08134c5e41f5712a40acbb23c2ec2e48b2322e22e6cc8ac947332c28f208130a3c9995e4126c79472a4a127d5317319f734c68205a30c55cc5cc61d53725ad15310215f2a636881284dc8deacae0813e3c95a0f23141e5c1204c28d230a2ca40840a8e18d204b89470b328eb98f2b48bc96d0a1186356b982ed7318d214b357c2ccafade3825ccbc8b98f22e62da3cadea9a323320508ad186e08da3c85bcb7205590a11621265b8509670bb1f49f19923c13e5d84fa8eb48458b711e2e65c4314810c5584b6967076b32bc9260b3204b896727c792e40da5285987916559d711420a314ea595f23ca93fccb))))
(k 9 17 0x2f51101a5534449f06794b28e54d112ac15627d8f1795acad18b1432e443d6f2dc10f2ccab0b708943c10a59a16b78344ab5a405c91e5589f2cc2ac85ad2a99961a216640814a4087b9a2a98274558a513e408438a534431aa9b0a7f99618d1ad5b43459d081614619fe888568cb3822440ad19732dc13fc81111196143196ce8b72059908f8ab2ee6acb33fc629964446745592215632ca16155902c461a36cc8664f7216294618cc93e6582c27b8a308d9a27db325b85081fd612dc7dab24486583328899e0b146cf71b42cc3889d3161110b128ccf14327c4445887aa86558b5996369fe06d0490cb664ad14a14a429fe11b3fc913451916b2ca2847d857858cff232558b11b933c5cc638675995947b08f8a114a7f9468d86795a18b5ec638638a347c15634caf50cb716b0cc997284ff06d2c44f8a532ca904e83ec7b95e205611611025596e08730c7b8af96e11f3dc5f8d35cc2ac5391f33c2243dc67af61563685acfb28caf08118b09733d7b17b30c5ac6192231e33c5b94608f9ee4096b2ad6546cf93744fc1febba861726142e599079081167102cc9724dc9f17a30a24c5588c8b1b720f62c647b329b9520509563c8c28bd5645ca1e50c146284a93fccf09f94e17a4b811ec7a3206d2857907d2e25c8498a316b09b57c645634442963d8b1946b98dcaca548558930c526c3325494219928462af218a12ec29724080d4a11725e99e29e0bd2a4cf2dc2ecc2831d734fc16331429d1f31c5094a2ca5b829c68a3e2f2528549426185944894e3325088116505f14b2ac619420c3284a708f08f284539265482a4479420a91ec479265c99e7f820cb70a10a52a42e4bd0972258511f2ca34429cbd0aca3e594b716531d7705198e9f9f68d847c6283c852ab218a5c88f912c2a160d14643c9fe1fe6657732ced)))))
(br 90
(br 117
(br 101
(k 8 16 0x176274815a430aac8ba1b45a5ad30e6156d13a0b15a47d1e45651918d0e7186b69721192be3c8594a395f6b451d6d5bc1e5690ad13a204b92de53dc918e1191b47911936667585047b0a31d6915f0be39c479023bc31e8c99d33d533d41127a854cf55a42b4b95c40f208b3fc9316e30a1f4b88acb3a6393a74828e3fc674bf96963d6d31452856972474a90b71e61d2b8851c892f20fa749595845c4284ef2be53c2a4cf052ace5e4bf54c284594cf46c17ece8748a95c47798e5e811e409ea29414f725531855bcb69711ad0c70c759c19e59dad0c7615533d57900d5ad5e4a51e411e7a96d22431c44b120f20f211e638a1615590479025c40c6458921160f2b3881081285b12e414259c892f4ed)
(k 9 19 0x1b315ab98cab3a35a3e83e8ca959674bd09b1722841e451cac84793a629e6079564a395a0ad1fe628bc89f88f3141f4b93ccb30ed0ac98e2b29b9431851323e561314b705ca220ee628bfa865d8bd1112fce7013a7c80f2ac9f27998a1f2c285cae2286549ce1d25e9862e61523e4ad16f05d95a408564ed3fc5c94216f28c5bc8f0792e4f507cac213ea99ce15a172564ed00f254972244429da1da56aca0ad3e42e4b28811852ca5b448952769421720792b5470204c72ca458a111e1e46149154c3923c8815bd1918507935a40af208b2444f879079204b93b4f51a728e674102ceab25c4e73cc1da1027a8548fab287cac25b8382c699d10aaf8244368a92b457cac9da0ad3e40f65c8afada564ed2842a4855cc0a92f2629da6741f21f2acb3a232548ed0c5972b895ab2a36023c2ceb79027aa320f516723c795e461463ab214a5482ce54b6a1522b23db0a5c9da8882842a5373cc54d43081584284c702c9591f21f59d2861853b43e4acb3a5086197e8d97a678564ed16e3cc7c862c27cb346c519431e65e8314c58b90f917a27eceac2798b995f1734fc47a3635a749260c72b208f6ccb8972798478f354c09d3e45e9e62b256ac22dce70a3aa618e57c31d470ad1025b4b91ab2f214ea3aa67984f8cf0890f251cf32feb78b78c72dcf509d07d1b4122a9989047aa657cc2af2091615593b4548675592f25a45497a8882865859d2f47a8488f52b45e4ed02fcb497ace8ad5642b4b9594d3))
(br 105
(br 124
(k 8 12 0x1b918705cb625a4f33d450c7ab1e0ef584244d5236ce80af314f318750d73061d6f3cc5acab3d46d15316117232e559e62dce70af0c539c5a448995074972c689a1e618a3a559074ab273b3a2a611e316738a9b3a27c174a73cc518b73d49d18f16e089675590f31563a25659d24431e5643559d24454b0a059b0ed885988f236e495646ca18d89e62dc892d2344286a188f3bc5f9aa2dc3544789b3559d0a1ab25590b3cc8d9220798b75acab2a56d0478a3ade11ea984d88911e559e628c2acb73d4bd)
(br 159
(k 8 14 0x2da2cc5491916d3b4614e0ab218a33a6aad2172382ac9d20a91d2799ce1651ce6a8b195944423c518b99e6b08635115bc30ad3b125a447cb93cc6e4ac9115bc58d8b0f30f32f56108891e3cc599ab008ac9d2458478b90ef0ef674739aa28e3dc7a8ed5bc3dc73ac21da42c739d20c6aee33a3b57f2deac9891b51b56745ead2798688c51da3a51b7543125a45c9e65842e47b9aa5ac74ace31208131a624b90f526433d19184314ceab209f0ed1ce368c2748354e71593cc564ed1d23c839d8d23a161236ceab23b48c8768f3624910dc9da17ac48889ce3a4a964c46c564b49ee0ad5a42ca2d2bf9a2ac9e618b2c26888f81f4d162c8939c564e91693d4b7)
(k 9 15 0x6346899d11f0fa7783e9592c223cd519650c3e9de5e8b58cb887a6647ca38b096e73ada0ac9aa5e8c996b28e33a2f5592ce6583e8bd2dcf70d10b6b1213623e558af564bd05597a21c7d15a0bd5649d3cc5c4549d2119312b6839ca974421c43c9b17e1532f4ef564ed040a3217a5b45585e9dac48c496e7a8b88e498d17ace96d0479ce1967b91f18d3bcab0ce96d51cf50738ef2f47487796d3dc7796d2f4488e083eb3a1563bcbd0e96155935433e559eada839cc696d354b91591e62dd1b07d17a32ab38b907995a2f4f50b5b3ac985685e9ea634b718f5b58b0d118d0ef1cea397ab0ad21531568790b1532b23cb261562241e4d55a454d792b21616b56964c81047cab32c2a6584ad50cd10ad1693543c8b95c4674b683c95a0b92f23c96932d8509915a444a939c42ca98196bc892738564e722439c08f354e7225692f42b45a5593a439c39c0e72d247b3e1ce21d8f54c23d610ab5bccb13e7b9660932ca1228f9aa4444643e91d09111f2242bc792b4f31653dc30aac83e912159204449851695c4ad39c2b27797a0ad17a448368f20f26382a68c95a4082dc3bd710ad205432acf511d1710409567a95a5c87385b4c5172799520f218a2ce56585244236ac8c721c23ec28851ce2f56d0f32962ca2ac1027998e1e6245534647241e4495e4f53b4cf)))
(br 99
(k 9 16 0x28447c284459865acd517714a659de08c95920c6182497a5085092623a4582b2ce85cc28559204ad7046757109d1712b5691695b4634b699d614122285591325e9aa33a4fc2b4b30fa15625ccb0510da1f4659261222e43eaca44433c5c9890bfad2b69ea689e603c94e55849a362b4618b708f2da0f5204b92b21191c97042ced6af2614f52b23c859459d112e4a91d90f52f42f4498f5614913cc2e45287932ced06d0cb16e1f464cad3441ea798a9996598a564c444cf5e43cc0f532c79b26b48b76b433ac98b75c43d5850bd091614990d107516e3e8ad0b68ea628a12221663145b47917a6595219d07d0359661e66795a6881665a5c135465ada0f3344c51da3c8b687d1425e8674bd18a4c9855642745acac9692c28e96d07b3b41ecad0792d2659727386d4ca859dbd3fc7d18517aac8275712e41f447cad17a07d6d4c68ad1da32a0fa5e959675770bd0fe6745c85649d3b58525c03e96eac9760bb20cff22628e0872a4739712e4ce8da97a744674b4ab279a7e15e35473899195674564ad2cce9)
(br 135
(k 8 14 0xb30c294a1f45c4c2b3a658c507d2de5e9d21462f4bb82ac28c8911f30d7705698d0ad2b2ce8b591f5b4c30b1aca2f447d6d2acf9354748618bb85eac655996778cf0e917218a5b55918a40971065ab23a4bd06a9562b21e4cb34461aee1123121e42b4b9354564529d2c28224d50b69aa3c8658569aa4082b26aada2b2569a23123a5710b09962da2e4d56143a42ad5907d32cbd2cc2b2568529962da33a344c28bd06d16d344ab564d50cb0812b4b933c13a12218f2ac2ac9333c5d8c50b930cad50c1566296e7c9ce028c889eabc8c2ab22225c99e3a4ed)
(br 123
(k 8 13 0x488b08816745e47d08707f926598598b919e5a4cb1a52f56d02a64796133ca316f031ecdaa652c8f33c2f5610cf2e4559967784e8a99ea1665e8a5264b4850c2ad592f4ac8a50fa5e851d693d55322417a3e8ff2a4204475711a22a4b932c54c23ccf07d2c2204d10d14dc17f5b4d12e4156a98b90a91f42e44c93a629e60f91a2b082865e87d5a4528ff1526596e7386cc2d22ad596345cb0a0f9654244614811c13e45dc5796916926c382bb9225eab2ce8ac99d0895a51d19d04fcab3825e8177724bd6742f4ab564890ab0cb0ab09215633cb18b25e833c593459d5a45c8fa13216b33cbb8449561564fd892f412247cb3956c284b9720a38a9b1e44b3a59c32c6d42acceaa6448b97056914301262cad267824464d6917f2dc7d2259d0892e4675673442dc2ec36926163244bd0b761c23c8f9672bc2f4a104d912136488b92acf95b4d5)
(k 9 16 0x1e424c5684898a14b24cb91932ca24c810a51726584085c96d2a4a10624a92b25097a2c62be54cb2a32326bc8b69851720f25645c9962ca2da3c89129c8b0a11721465384891f23c15a5caca549fe6785d83263e82cb3a2a4a50b3614cb18a1da619d22b215230a205110c28ea29645926173614a12e414e049614a12a42e4810c2942459220ff2cc1225987d47c2be48b5ea599e3267f8bc8b329d7324c889a209f95a6886751f3e4b296e2bc1f44882b2c296d2843e99e13e31627c910fa5997a3a454c6ccb58ff57c33ae4ab25a42b56517a0ad079675591723223e96d47c15a22d850e91b41f4ce9025a45a46147908cb0a1f48114b28eb89661665e819d5646749147cad19d2cc47cb90a71662e56d159091274a13e4af08fa321f48e8615195b463571021c499f22b25795a1f2564a11591f59d0489f25c5650ac8fa5e99e6a888845a3e16613e5ac59a3e1422cd653541426a97a618498b713f2d2b685b41644082d888b0a549720daac9da1225687d33c578e9314f3))))))
(br 84
(br 117
(k 9 17 0x14f19d05d97a3e8ad6540fe5c4bd2e46751d04e96d6845b49328e639433145b8bb0b698a5c8bf0418b73ccbd39c3cc3a45e98e6188d8594bca365c9430fa18a0ad14262ae62a63cce7222b691d08e90a07d284ad0b98fa153284ad6744749322274874b269b9e6294518b78f351c7f05c8c71fd110b28fe5b8bc8d235663c79ae22e6594c599d1532da674b283494e89863d135c452a3615339c5da865e8b38b690a2265b45c93f2844fcb39792f462c2e4ccabe172b3860d4f2da59d6f4443325c823c9b8c1af2de8a79912ce5e444d8b2e4f35942f4a98c78bcaa65082d8a10f2b98a798b2e6b28898a533a2f22f56d57d1b0790b917623ca108f17273a867699e0ed4445c85e4ed59446c888a795f2ce5e816e5e99d46c2dcad5943a41dab298a0b731cb3b3a79a7e22216e33c889da2224991e1d21da88876aca14f46c5b97a89829e638773144d9110f32e40f92e4f323c2e4b7079b1614f51cc7aa6a19ce6985a45087d2b463c342498ff28e34654d8f2de3f8284ff2dec38d391b1673fca9b3ab685288b1421532d2cab3a4e8a3863c810bc942a3aa606928463d7144c5d851c6923a4e8328b398e5285d85daf2b782dc67a268d97a18628659cbc8739425e8508bd5b42f4b889d1f45697207f9532ed1d1726742ecbd0b391e5e4674674ff13e4e863d712f47d02755325c63479294e932c4fc57cb70c727e2dc2be5b90e5e89f831c7d2dd650594b72265e85e889a366394218e2f4a515f0e954cbb04e93e15f2ecb714a3fccb0b308b0ff2cc63c7f9421762849d0b3326284c732c5b8f339cdd)
(br 123
(k 8 14 0x18a0a99425e9960cf02ec7d14a65aa64dcbd0998bd0fa2e454d6d3cc1f45e8a99695b42d2b69726598a73812e559962a60e725ccb2f42e4a30b92dc0739724e9f20b9274bc97a799a602cc6d2e67981b47f8b932c54cf316e73ada688599430f33fc3cd6b07999e5082f86798715339ca11a22de3fd972ce7f8e708133c39c4084099e50868aa65ad6314a658b58cf1e63796b14b2cc628cb0cf2f4a10cf34452a360b354c51833ca33fc17333c214a52cc28cbd46c19eb5822d5339c52ca7b2e34c3fcd13cc8716f032d63284ff16914210eb1a365b839c54ccf32c08554c1eccf2442ac6796b2a6b485298f0ab142b1855aca51a362d20ab17a2856328cb72ecdd)
(br 105
(k 9 17 0x8b314b486d4c564d6d15307512e638b698a658a98ad0c6b2662a8615f12e3e96927e62cb88ab2dc1f4314cb0c58fa474b713a12e569723261722a65c49732c31c2ad8b2dcbd0b90674850cf22e5e8990af2ad1b0b4a365b9ba7c88d8bd0a3a364389f11b2dcfb0c517a0b6b1e51cb58b92f4f915a08897a24c9732cef07393a1f23bc892dcf919e1b4658b28ab3bdbb0ad0cf08919e5cb168582d2a3867ad63e50b5c432c5c462d852e4ce93a1f23bd792f422425c5b53f1f4569a204597a2da3e8ad1791656756733c2e453c174b963410eb9854c6d39d6d0bd674b29f262842c812d623e32e6593a3165b853caf0b759487374f30dd1021624e8d391b316ce827457d731966e858cb398e46d9d0af16e28e7395aca833cad2e47ac5a5933aa3aa6cd850bc98e62d9d4742b40c775458d9d6f47d15329e33a6582bd1b18e6e84e9476151d0f40b4baa8e93a67465cda851d696747d0b490233aca84089f4746188e92632a29e8e96e16e16331ccf2d25c95ab89d20b392e4fcc511b1e66e8b71931ba568a98e7372c287987991b25c678ad11b3744447998e1a23742dd1b2a619e4788116b13f274b290b2c659c39d7931c5acb38a7ade1891ce67aa6cf8fade81d5850f316f18b3ccab0679e658cc70b746db911b1e6e4829e5bb1e58cb3b1223e2f5795b4ed)
(k 9 16 0xab2bc58c519651632beb496e6e8ff19611d32ce90a115a2f415ab98bd0b196d33e3f8b194b244a117316e2965b4a128c66451aca768156c7ac657ca9965374b486e8bd06f1d2c79f26788f8a794723e55868851cab64c2a68f94a7f8b28fb284284bd0cbac654c5199e23e19eb18a303f9a206b2f56b1767d96e06ea3e2f454cc99630a9b2657d1f19359458cb73fd1b3b419e14658c753b4ef09b17223c11e768369665a56d13a0b32d23b5931c536a30a285b95b4c539c0b32c64c9a22da59d6b13e2dc28ca5034ad627ca10c297a0a52f47d1721631663e8b897a5b8ce96316647c2cc4e96e6e85986d2e23a8b30da3e8b6b3a54d632941f4b696d1a4528da628314532e416634ea79fe5ac40ac62189d374475711712f59304e855ac66e84b9532f4274b90ab2cca139c314294bd1427799616d13f2da33d93166284e7021432c7d2cce8865af2b68598518349666782cd9316e738cb2b439d1d3442f24b84b9421422d6b88b72ce6797a06d4fc26e3151116721cbc81b4935942da4385cd791f44890a2ce5e4bd33ced3cc59c5a49d0b72d616e5ace706199e3aa779da07b2ec1eccb14630cff58c1835e56951c30c2d67393610e518679e61ba65a9e0fa28ece854ce7374166798dd274674674dd19d2b43cc6185d9ba5a42847392e3e8fe14f2cede99d2d2b8b2a2e213ace8b895a2f5d1027c3cce74fc21c97073ae26795a10e1ce3bc7f0a79676f4c285bad2b897a0bb2c63d8f314f2c651851d9722247c53c619ce4b827d732221868f8e733ced1665c82d23e8bd674166739ba2f21764e8b333ac2858caf8e098b53ce7073ac65a4bc867acece85a57932c5e4598409d16744eb0a2985e447cce9896155f2de236b4879a9e0cb12627eb59ce3fc2fe7396eb187d8cb59c7f1c112619639cff0ff614614a796e36ab585b83e9fe5ad9d5c51d3a4c7))))
(br 105
(k 9 14 0x2e4bd0e9196564704bd1aac28ad0b892630c5e8c2ab262817a2be53c975847b8b099662b2a15a30e2e67c8e716e5c42e6c297a5c8204e732c88b2a3cc748f931414f1965e97915aa98a39531962dcb93327ab5a1aa3aa1ce5ccd561427c8f8e704b9d2a78cb2b4614b90799727a854ccb3165847a8b92f51d17931618f704f505c9f262c74853d8b28e6ab0a0bd3d45cc738a798f32c6a8f523ec287a95aa98568d51852e27a8b991f1712e41e69f8a19ce28e8f8d21aa14353c50d0f1a159c4458b2245c9ea5eb6ade8e08c2ab22b25586d48130a31e8d98b153564691f235a3e5950d51991ad1a4c293e2dc7c9ea6e83accb1e631c3cd8b2363a428eb89aa3741a12f25eac233e63cbc8bc8bc97ad9aa65c446cf913332ec5b2a1aa1ee1127387748137462b323327c83759930a63c7caa60c53cc7b850cf754c23ea99965e85e85e9d62ee74a36ac8c297102d6cb9aa2cb3208795f224b89aa1122dd8b1111e632d532f454c51c878f3354f93d59d)
(k 9 17 0x11652865ca51855845ca1e1621fe7480de599d22ec478ca95a1612ecb716132cc50ceb165e85e9867385641763a55967415a7f99d6f46743e8ac9ce6581127382259d32cbb3d50f35447cdd08116e32a5642dc1267f8b927c5ecce9e6b98a385d8a993e2dcff21e8f9d204093eda8e94443ecce8799725e8f5173045162ca95923a2e421c5c97a0528b72ce408693fcdd1ea658164de9fe18a799731f60614b3164f56745c42f4b8b2a1856745eab2474e907f89f5cc888cb1ea6e9aa1ba102ce83146597a5c84ccbd0bd1727988798a32a6e86e8c998a3ccad0dd444690cc9020972665e9725b82dc6147107d704ce9aa2e464c32dad15921ece8ac98d29e6b4b73147910f0fe5c45c4ce8fa0c2b6a408bd2a6ac8c28ad4742f4b8972749ce6382dd1b2c254c2f42c2c7849ae65b85582dc892a65d9ea1361ba7c95e6a8b904d8ac95e147674b1ae66a97e0872c4348de8b196e408a50c7912116156449ea0face9aa2e4cb0811593547a8cb172628161346409963e45b83e4b72ecdd07a912112b097a1612f4b90f90f92e4c519d04597619623c7d96e1f65f87d956449aa739ee2f627c8899d0c50c72b41ea638f92dc18e5b9762fc5c9ce1d264c8d8f314f2dc7a82dce7314bd0799f22f4c307f97651c22c930c71f45cdb5063b6a7a8da8a9a8ec29616b430ab98f54742ed8d2c436636654cf5164b919d36a3d5710585ad1ad31c790a52042a6408ff564102ca8ceab25c58d172628738618a772c54c931532e48d8528e731c16e539765e85c46383fd9d2045c98acc9960b1332658665b544462c438ca8a514e14e4f996196738c51762b25b813e2945dae6658b39994441a4e731c810c71762dcf5031ca532c5cd5933a3d585374eb)))))))
(br 120
(br 182
(br 141
(br 102
(k 7 15 0x6359d0d12e235a344b890a1615dc4797e67452c9b33c9f8a99613acbc85fac614b33c10a449ee3ac658449aa59b726c85e85ac7fb0a6856118d21447cad0e55e4b90b93621612e444b4ad483459d03cd5f34a58d9d09f5c46942cc2cc895c468ac20bf2245e833c812ccd5365c91730b0b1a1aad2808f2d6e58a56958d0f34fd9d2f42cc2f62c2c993f74c568bda86d297905dd8d6959d34414a6f51f0d52cc2eeb593f31ed28ed61559)
(br 69
(k 7 13 0x169344c30598af3446a9ee1732cc579e63ac32e1525ea963425a55f17e1360d650caf16623d8f0d10b529c5bceb624b4b1650c1b4c68b5314724b78b8989634675592d2598b58932fc674c58a9966cbae616a67c3142d4b917ac685e8cd98b32663cff156b48b08b490a6757b47ccf0c296928e2b231aa98b9b1e19b63d4733cf70d115f2cc52c2a6b4abe2fccf3fc3fc63ccf2be1895bcbc99354c44d473accb)
(k 9 16 0x892d454850ccf0ff3547b8d363c0933dc6a8214d53cc759661666985a8d518f50c50c851da6782047688533c2d42d56931a688689aace8678d51d662ae60674b52a42a45a4d88da588b88852e4cf09930a5c4d50d331434c5f9ca8f834469b3e0599a643b1a087634cf069ad619e76b621320d15dc6985c99eb0b4a28e1a6c79b15a426463d433ac5c44fcb48d231a1525a4cf1a23ac496746744c829659932c28cf2d26a97a0ce9a25c4892f61aa0896746a9a2b4844c976142a67b85a4d1152614ff2cc2d40fa5e8d20b49a25a9121e42bc214b52e428e5c4b197b6f4b4952678408bd35a166c28c39525c4eb32c0634b332c2fcaf344628e50bf35417e4f8478bf2ac32caf36426c24c6a88524c2e2b09665a84689b2bd7317b2d252d1f0ab0a92e431eb191e15e4d8bf3642d42d4d1162143344b19562a6296b89632a418caf0b195659996679fe2a612618f2d627cb32f45acaf0ff32cd1047ac6564a5a2e13ea9855ad65987f9532d65f9b205592e659aa1662b226c54c931665c5ab0345773fc49868ab25ac54d9f6746745599b2d6b98b98ab29e2e6b18ce926c799e7b8cb85bd590af63c678a7b2e29649a2e2b2a996b34c29c5c91f04f9a65e8c518d2d22d22fe4b97a6885ac29d592cc2cc4993e6c869825cd32f4628b59662e26a95e0970bd5851f0d8a9656465d8d6ac2d4564bd152ce8e8ae62b22b224d4b2cc5c4ac94b29e5799e7985e82fc5397a24ccf09319d54ccb0b905e99e698498a932c33ad297929c54cb31532fcd93ad93)))
(br 121
(br 180
(k 8 14 0x9f859afe64c584c99893dc6b462ca90b362cbd0bd31a628d519a6b5a11ad32e6f47b8bda7e7f834c3fcf70b34fd4b3441665fc5693f345596742d46a8685612f4334564bd6742f4cebfa17a568684c19897f434cad19d2f4a90d09aa0ff57d9d312e083646d17a334ce86995ad6b9237e0f61a61669fa962bc2969f8af205a11832e61ee15e66868a7e2e669afea386a89f91f1b55fd851a56744fcd15642bcff2ac2deaf9791662f23fc2cd6124c5cc2bc2bcb350c5cd7f51d87)
(k 9 16 0xc393f53c5fcc597b30eb086a99d3263165ec5ed7717b6145ad9309361d613642c26753f0c3ac228e4caee1712e5930a396b265856a427ec1870d6b326c28614af1853dc615770599eec98314b397a3b439cab4fd7b19f13f64d9d0bdaee64c32673a7e68ab2099684c9af22d63567f85fcd15640bd2bdab068ab252cf7684c382e4d1152296d58ce9a633a5acaf7048f8769a65c4ce9cf0932e25ccf714b6ad931610bd564a58b595ee599e2b257c674675a108f3b42257134c52d873ac3b4c9859ad623eac8acb8a585850b31a61da3fc3b57952c1ce578d357c3dd6b1ab19a0669eece9a219ac2ab2bbb1a2ee0d317b5ad770f764c1d652dcb2eec389d859b2659c62a7e6c8698d2aee171364174678d32a53f0c39b216a33454aee15e2cd930599b29fb924484c84c81a52647d7247f1565e8559721932cefe952d08b88ed11602cd87354d93342cca92cec282d42ccd50b323ec28da30e614bd0eb0eb1dac2869a7e13b10a7396630a214cf2a41712cc7695233a0ed33dc12e230cb51aa1aac28cd2241d6152698cf19a3b48917a5cb520da2965486583fccb1b5bb036b5ad08698b599e8583fc7696ac28b79930af6849f86849352c1aa7fb0e59b12d881fec48658d91da34c558e72d6c987f8e499e1d61ce679162d669b1aa98c48cb9c90d15bc7145adb15eccf30e614372c19894fc1da8fb26a78b39d10876a464c6859d2cc6e4166d490a2b4b91ab1a118319d6fcb324c6eced1bb2e67fb120bd99ece8ceb560ed6e46acbd19f2ceceb12bca960713543545e9a2059344851892e4166248d12b433a27e6a97a4088f8ed0ad62585565bd))
(br 161
(br 180
(k 8 13 0x1b23ac6295230c204c399a0a923cd30d919d0bbb3a7b99e3121ee479a65e8164214b133a6789d98638a071224812c26681647131434c6797ad68679631472bc23c3d45dd9d0ef5cccf15e4ecf716330c126778ce9ee699a21a62a40ab34ce72f46186b48133439c39ca9344ad13b0f754c1eea999b2b2679ad336458584f734420433cd12bcb19fe2ee738b196a205ad047ab25e8a919f2ee2bcbf9a21ee5dce76745fc73a8e35a2a4688d31ce17f3fd632ac336498e761ccb1a10d32acce8d08739632acbd0659ee2ac1fed0ac62bcd114761cd5)
(k 9 16 0x3126981b4659523342a44c97ad0852cf71a6394b78a5b0ebb847cb30a99d639ced058ca90a9624cf0f72c6738c519a2c66c8e53fc32c558ed392d0b261631aa64c392c782f6689b2d0ac216164d592cc63cc99830d90af1593947b9961ee51af62f22f23659358ccf0a38d49712e41963dcd11a62f4d9584bc8c78688e55ed595dc28e63c73a9e2e2b09872b275b4a276276698bf9ce1ce19615e6a8392c797b58ca93825982bc2acd30e73dc1b2ceac65997a1a23aca568433a58433a624bd1b20712a45c996fe8a7b8231e6885e8d1355a133c18f3561aa32ce515e7385fce73dc1ce7b9590d539469cc7ac67f9661ee342658b18cf99623ed39fe19676865b1e3123fcd5072cf734432ce5564cf0f70409592cce734c32c33cd32e275b261ee1da6998719d0d334433a689eeac8768c78cb564e51730cb16b3dcd319339c30c33cd31aa1ce659caa9aeec68778669d611222e598eb34c2943dcb33446c44285486c8a917ac69596743d4ce9730d92e663c5eb1a31ec9b121ea5cc6cade29e5657b0ab18f0d15cc6cb1238e17a77b3a18f6757b58ccf05991e53c5797719a1ce334c30890e72ccd313b1ce1ce619d6568d499d15a62443c2acff17739cb30e70e72cc970e704995931e738739fe59b261590d13126c96a1a25c8459620c7af63e81a4ab0ab2d63e87f96b31e3dc6d624389522b22a4768c4b6216b2a4acb3a5e8c68ab03fd932ac1b2c4b1eb18548c7952e2b522ce63d9d1b216b715795ec768bdab251c8533c6241cec78ff28eb88c4b5a0b939cbd0ff1ce51ca93accb0d48d12e244815e63d890af0af63d5939c326395593fcb30c6ae217a5ed59068ab25582d459ae22e25e8ab364cf355bd))
(k 9 17 0x6345ecc7b422debb8cf97b05c98ac7ad21772cd8709938e2a6629ab614614c384f92e33c33d710cf1d65e869454d8d6ac5dcc99ee30a64ce50c99855bc72af61fe43cd0ac631a64d4b18561c63cb19875a4b374c26418f565932ee10e06963c9315e1667fad2688d098f6b4625716741692f4c2b1e1a6b79772f661c35ac78c39fec98bbae20932e4e547c54cb38bd839d531592c2bd9ee34c47c47d7b394045b1eac9ce1ca8f8498cf96123c39c39d5347cf70739593dcff0d357d8d1970f763d631972f6264af0578f71fe23b0e5985c4850bd98f58d9d0d931ec48b18d9312d88b18b1b62c982b2429635ec17ab1b3a2f6b0b4a2b20bd564ce862aa67b8ac95e1eeb08bc8a93945e41525eb3ab1b1a67ad60c7a3eb48b491f25c5a593034d1f585850d8ac62b258c5658563434d771595a4b19ab3c26c4e4b5a1a158c9d9a22c67285eaee31ec9855987614b8ac25986997130e75afe0896341b2e0857cacb1a6886cac661c64cd0959394b31a54fc6a4c79470ff28ec3859ab2c28e08b18b185a912688d327e0a3344f7382ce9851a1089344ac9c118f614705472ac71457cff61d6909fb92b88694992d22b2728b486c865a3ec78c28c298f1a2b4966326d4b0e0b230631e306b4b72193695596140b2b495934421eac9ca558c6969099684685591591a1352112b4b1a68b3a34ab8ac209939424cac98f2ac70472b0e2d2ce817f63c7f8b55a433a478b1966c69122ee4c9a2342565850b5112b8b121773261fe5dd8d30a5984fc891bd166b1844b0e1ce224bb8cf6358905e8c98ceac6b88ab33cc2829cd34fc1612c6c9985049b2621426c895c42f53b39cb33644fc72837a394b323ec68738cf64c1668fa7e5586f468a7e0d16f58d675595acd5))))
(br 194
(br 116
(br 198
(k 9 14 0x16b5c54f0b784988d57cc506791ab585bd8f022c9533d6b2f5a90618cf364584e704c8b2c995f1e95846932d7152c3655f0cf5cc8d24c11a2e2c9aa62feaf9613fc11a1327396615e67ad60b31624e87f8c79266792a1ce568af98f1e639c2cd6b11b33c31eaf8d4ae6226a58678cb54c932f4b90498b59162a657c2746acbd584b339c57ceb17e16139cc302f95e0a32bd1f0a7b266c84590f2f4cf29463cbf8d48c7a36386ceabe5bc0932f4cba36a988da9e11b57cceaf611b5a5930d5b5a1a66b58f024cd32545e9ceb08c99611de3ac2be599ce2fc6194a16631e47cceac22956b4746ac6ac9d0798bf27456a363941b23ccaf18a34c34c3541c46c95e3142b4d33567396611f2b45e98e14a1ab22cbd15f29e64cb595e6792a1ab2bec1819e8da96b48e89a9236bb8c191b356bf844d1b1ce2945e5ab11b5dc698e7b2ea9833c8b0cf46c2cc9d1a62956b67454c898de9ce57c67470d7f236b48bfb2e1ce2265699339c8da9e29ecb861afe5dc21ee791b57c970b3236b5827d131b27583ac619b2314a56cd59)
(k 9 14 0xaa30e5ed9516f2d6394b88a598f2d6ce8bd8c796a585952f4674ad03497a2de2b5950bd1725ab5a18765c60d4f1975bc0dadcac28e831e32cb957c27e46817b33c8d57ca5046a7eacb3a6796f29e2f653d6b17b29e35a53d6f2946b5670cb10f19e5299d57c61c5ad7b6a446c1e69f96b6cc1d63cd772be59cc74fcb5b3aac97a0e72bed6839c610eb2059d07919d30ca52b45ec366c996b0c76753f17b11f61c17b2f48d1772b59d1af63d5f063a7e1fc6ad7130e5bd4f475a518f32a17a33c6c94a0a52f45c96a3122e25e8184cb1b25c86c9a6172d486c94a4e8628b51522f42042f45512a13a5a832c7f93a2f62d4550cb0c31965aabe468ad65454c0e773c9d4cc13a6586196acbab219746c9f8d913a2fc618ad17a52b3a196254c315e32ca399e39c952a464c4fc8d2c4254d51870eb46c28e3648d0e29f97a2362f431e5eb0e254588da15e236598bd17e15e46cc32943663f8a7ae217aceb4a0af36446c39cd52cc1ce6c97e1b247c47c6ca9e39cd317116b17170dcf0c9aa6c38c3ac232e8d9964ea3ab4823e4e98f18f2b51b11b2f43cc59c69d7b62460cb98c196959d9d17b33ab58b585f8d5ace27ec196b6745cd7b64c1933ccc4ace2d2b58c996b5ec6243cc63aee312b3831cf35ec5ed930c71ceb5a7ed9ab230631e66d9d11b196d9863dd519767463d0f6241a68b8da98619d32cff027db319e498ff3cd671890cbad22666ad7718f5e59d2f62e62f2ce97b64c2d25e59d0bd97322c32d0f6245e465b26d9ab2a581e66c95e31c2bc2f4f333c6988d8c494a2dea38b7ad6b882bc8f9e6326738bf0b495a698c30e75ac65b661863cd8753dbd))
(br 141
(k 9 16 0x3121665e4cd0cd19e6345f9aa2be5e4d30b48e2354c506ab1a3548d2cc4e8ad17e1aa6186798a172564cd0a315f31ec685e58f5a4d32bc0c313e6995a3145642d6ac96a0d2628a933c37a3dc5186796aac97b0b5ac24499a2b229619a4fcb5ac2678c18d557c5a4d305a8c533c624ac9693542ccbc9593357324d9d05993e132578629ee362674628ce98923c2d6ce86745963d690488c68925a59d1da2d634ab2023cf362d891612ccb933c728ce8ac96619d2eec68ac94f6ac4fcb5aded48674495a426c5c8b0969169354c509f12e568ac9662d662c9909923d9334c2ee5ac5ac932cc16b6758d23c24cb9334bd05182a4cf2b27996a31a1aa16a3558d33cb315a15916908b564cf3ccbd0a906aab20e2b49e63dcc505e95926c568b498a6987f8cf1a62b4bf0599e62fc0792ccf31eeac8b08bd8674f36355933c27eac9a61662b43caf266a3e1590b3474d502bc8d1692be4e9aace85c89d18d2d45f8b30b5675610bf26447426c8e8c591f0ac9022b24c9665eb7e2488e8b918a2fc750698eb19e2658d17e1aa5983f25658d5842ccd527429c244679aa19e092598eb1ec45c2491e14a3acac9325e8a99792e65a431eacad62a611aac8bd5859d64c136af9532b21e613e2fceb09f1e63fcc30bd08f2f2b88ab33d610af84d2044481ee528c6b096614e07927c678892cc3fcbf354cd36454c14e27d531861eea3966113564b096f25caf827cd35a415f70ccb912197355690b323cff0ed16f0cd1e4c305493e5689902f46693e5382a64993e618635532b2264af9613fcb30bd18662818d29db357c8f3ac56440811e408ab32a3b48d2d4548b90b94741265488111d15f565690d22e4bd33ccb)
(br 121
(br 206
(k 8 15 0xbdb329f8364659fea98bc9890b354c54d991873b56718d1873fd730c9a3e0cd2cd6118d33c6653f5ac59c09d3659713a634c397932d532e64fcff36611d19acb9615ad6919b16135e33233ebc8ccb56b3b661b2585a106cb42196365ab0cd634bc8ad3fc32ced52c069694b497a2d4c68698991aa4e8ed04cb520a96a58d13f624235690d50d32b476b32488694d512a2a43558d09f96b6945ad8d2f422cb395a8e824c7fad2ca8634569122f22cc568f22d62d4d901123891a40ad266abe13f59c34ec1aee1a72c29f87a53f59dab031dab2ee9f8b3859a7e27e5e8950cb2b59f0b51773345e8ad52dbd0d51a937a73d772be056abe2a6668f25dc2f4995e473d7f0cf5ad8d0d31860f26584e93331a6a8274d53640b315a4e9023b4c50628f266b322be0cb1b24eb2e15365cbd0d517ac68ad5a559)
(k 9 14 0x1aad48cd15a31a57cc698a23a6a8ad5a5c10d51ce332afb5e1ad51c664c3abe5982b5990629aac6ab2057b1a664cb1a64b8c3966af96f15915ab4a3e3562d26651d2b23b56704799611e7385a4cb47c59c3328e8deab26a8d48af91f22ce70448d9354cd2cc33434d7304596631c564c539c6fcb385999a6ca7e1593545c4cd0a93b4cf5ac16b6c4a90b5a3ab48c6ab22b21a65e9da0b37145e9790cb564cd07faa6166b58d28d5b1aac9320b994f3561daac9d6658548a39592e6638a396b29e564cb0bcab2d59ce27e13e25ccb0972bc5acb99ce2b2d58b4a3e6995a1561bd59cb9ab2156166acad623a316c69735a46acbd8aca9653c5656b0b39962cd696cc2642ce669b223ab4b0e16952c6f5475c4d564c32a1a65c9592b45ac53cab09d12a2b5591730cb18631d672d615a1d5264d50952e5596cc2244a8a917237256ae28e88e82ee5588f9c735623e9fb66d2ab219e0da06922c9517923e6ac6bd736cd596f45acb38d08e63aa0e68fab211f166b591a16723e578f729c2f6acb56378b486ada50b90e2deab257c932f456419eacae619e8f85a86908f2e4cb3b5890bd08928e332b79793345a8d69876946943dc9f8d9b3233227e3ddb36e4b88d097961ccd04e8cd5a4dc866b4ad68cc959634d90d297a2b264d8d0b3474dc8d285a5af47424c60d59332c6baa73834d69034d692accd0910ac9691a65599ad285a43fcd933587045ab2334c3979634162ea98d18a1162cccd19e19a6cb328f85e8cd0c316a19a5bda50cd147694bd3642de5caf22f2c698917b2ce4fd9906953f33460cbd97f635596ad61))
(k 9 15 0x5e8ad0bcb1e6cc2cc6cd8f2f2af863c62b1aa997209d23a1d65e8cf2e4ceace2ce09f226758ce90f68c69abe1a636644c6999359d0b11323ea999a0bcb661d336668cd7af2a9ad2ca8314cd09d0b32e42acc391f3356905599a6c86b4cd0b96957911f1692cc47d8718f5e51d0b917715666866b0ecca8e15a6542b51d04791230e11e459d61725999a7f8334cc91f1d62cdb30cd17b664ab17f32623e52c3ad5f18f54db30d23265ecab63429654c3cb1aceab219a23a16266a3e59c1b23148f865d592c257d9d0549bd1724e85c95a152cc85e9ee73ad23d87b89d1320cd29c1565c9ee72831e559ee698af0af44c7f85645c96a23e728c509923a3682f88f0992b25a88b2f43d4ad39cb31610b518ace85648b1ca5e85c9da67ad60d29221d9224cd3641662cc8961c5582cc89674cd089654334a393acc8c199d5a45a43fccd6340ff0c9932738cb2cc32c7389d16644b3218d224dc8afb3a112c7ad28e87389f9997346659d0b304b8cf60de963559032c51a3a19e7a8ce8479961968f973334890678c7334d9034c7b91a47c62b1aac86759911d37a334d90c192634d594fc116264224624991b273a3a3322665ece73d437a9f8de9ca6f4ce8bbb5273b1a18d15a73b32366bdab2146564cd0c7ab231e578ceabe899660890811124787f966668c58afb3a1ce3fcb33d4156c58ce91e33a6f49f8d32cd1d0193164e72cdd3067b1e37a0b2ccb2e4fd9d565695ac69451c2ccd91995ac11259ad22c2e69593343fc34cd28b5b32187694ccb526255f066966ac8af9975a59d15f08fac21ceaf95966432d670ff1993267396615f1b24b86a4992ccc4b6232e2cc15659b3219ace8a38b3584b79675a51d0d915f564738b58970d933a564c791e315690c399a2bece91f2241ce3fd990ff33432c7f8c991334d592cd8d5fcd5))))
(br 198
(br 180
(br 176
(k 8 16 0x7984a8b934c5a86c98609335a6996b314c516a2e4254d904a972b599d332678d50b1bca2d610a2cb32332ca99632a0da8c532cb9065b2a6c8d566410a5883a4e731439c2e4f33646a92a4e819e39cb933a11a4ecb16641e65c8589d2126166224e731e0597a56b3549547409334ccc972654ad0d90428469b222b326683649503699e7494a30e58c3dc4ec6f09558c1a60b2658e911b364936cdad1df0a72363781722c9961967b8779d2d6b1e0b231e61c6f39c17274867a3652868ccfb6a6b46751d039cb31b533cb96a4668da8e929429e5c8f711b29466b4ab597a17a18719616663cbd1a5a90bd1c531e34b2a0d225c186658499e64483cc893fccd01cc9321411f166da86524c16a8d85a8b332cff23424c4692a0b31a6468ba1a511af299a5c87b8ff05c97a518cd294214294bd2b4d1)
(br 206
(k 9 15 0x6cc52bca5e434c34d6b1d23cc5e51b474474352579870e1966275991a6798e903cd1d14a33dbf3528db161992263447158b3cc61d6b3341968e8bb87f9e6474658224f333419ac79aacc979376bb87f9773cc50c5dd7367ccd827457aeec586bcf31de43c52b2e63dbd0ff17750c3fcbf9e67b8364689220b3345bd05e91a244cf0950cb70c186c7b2e8e8678ff2951b52c6ec5989d0d95e427433cf323a32e32ccd15a33263cd55ac474e90a5197474d497946c2f202e952bc94af2833c618e73fc6f56b0cf17a3326899a3323dc8d94adda86a987251d19a0c7b9217a4ec48bca6a4664cd5fcd50d10e70d13fc9137a3422eeb887b8ff5accd16b0cd3fccf0d10c319e668d91ce52a861710cf344ff05acbd31e678d50bd344f711d32d1b0c319e14a5c51d35274ac62c646c0ef2f5630bd34c1e6c9a36f48658739aa3ccf711b0a51ce1a6e197a3ddd505acd932c164d56642d45e8234b346c568f31aa68833c6992a1861ee156658d233c43cd9344244428a5102668ad0778cf1ceb18386bfb9667c39ddf5ac5fdb70debbebb8feaa60e70a51ce3dc5f5dc5dd53754bd0cb18a27413a335bf36411a2c9aa2b59950d59)
(k 9 14 0x5657f29e6585c8713cc0d2214f32364e85656b0cb46c7157f2b433c32c6995a294664568bd565430654c536415a2554318a3322fe249972cc3144a9b2ac9aa0f347cb588793b3aa23637e79a3e0f7565af5fc3fc58c33d6b1fe5c92a46c77cf71a358c3659956465c38ecbab24edbd05199e1b26194aa18d98a1ac6b9b12da8469d511b16b1fc7f5872f433c75543564c796b2fe7385cae64a8b5862afe50dad16b28614a6ccbd17f7542ee17abfbaaac85cd971a95fcafb5ada8879b91bd2e6c4ae2748c394336a09d36a2865acc7a9ede85ebcac4875465db562414ac4bca8d8b589d0af17e30ca518f14f3121622f57f4745a850ccf295e509d0cf295b53a418f5fcc48910d928666bca6a82944e9a93a46a8cd3141e6354b599a2961a27f8738cd09334469a861fe8d8658639ce3445ead62fec79722942e4e92b5c1052c3ac8fbca8d90a1727946299611b7957f0da9963cd6b0b9085295431930b591a2d65e9721525fd870588bd152c7a3a1b32e4b58628cf1a6c792a045a365accf0cf64c19339c8b314a53a41a674846c971d6294b92b579)))
(br 172
(br 117
(k 6 9 0x5ed433522cccb5fc6296f1fc5ecd7b66b08df866aee5859d6641167391303149d694f30a51cea18ce94334c44c27c6593a7482cc9f1c33065dd9d14e33a24ccf46cbd)
(br 103
(k 9 18 0x2f65dc47c58d9d46c17a798c4a9e0916744a8c535465ad6039dd532ec483dca5754738f32f417aea96a3aa6599908532668b3a12a17a17a2bc950e72ac5f0ab334d55dc34a73446cd492a58c35265b1ec485585e9a9254d55ec12a1a22f5cd6240d9196cc8d12342442488b21e5e8684bd3359d03bec799b386c4b7adaad6a18528c9af65ac18ab597704597a1a92f4598b92557b14aa183957732618ab58d4af6cb85acbb92a2ee58cbd674e90579161e646c674f72c65e868a1e1ca6688d8a30d13641b4cb06a92a29428cd1474664cd0f30c51a43cc952f57b0d15bc15e4683448d2ac3a46a8f32546a4c519a0f36ac4a8bdac65e86888dbaa3dcb5b3ad08674469a21ce15e4692a0d560cbd0c512a31e5e85eb3ab586288dbaabdb26b08a186f4bd06c8d117ade85e9965dd43236ce8ce9e60d133a8d8ce97b50c674f321411a6c8ea8cb2e45ec5ac5c9965e85e9e6c485e8c786ca3635679b2617a1b46748d32d6104685c91d14a5792a3941e6d58e52c61a32863f8a192a3cdbd2ee1e622c2951764cbd3a579)
(k 9 14 0x674f70e939c312bc8755796a4344cd3261968d85e8e53a4618d318a47cd503158f58ccb0e73a41a234cd51d239dd5062ac6cc8c99e6bf8ce86a9ca1a618634c6a9ce19610e2ac579ce1ce698beea8e6873b3a68863ce764c0a72f4214d16746a8ad335430c98e939ca55dc19d2f4f319d39c34c60c60cd539c34c898878e737eb19963aa664669e615615639d6b1e67bafe3120bd63d9d1d53cc6a4669d51ca8d8729d2bc821cbd0ccb52798ff11734c39a394bd99d6fc354ce862b52cc8c18ce9eeea9ce11f3cc354ff1a666a862ee3aa58c18a5dce717b3445ed636a543068b3ab5839ccb1e62945e8e5625e51d21997343fc8d3546286a8ff1e61d2698e525434c7b8cd37e1a26a8234d132c1ee5e8d17559d5fc1ce5e8738d5734135990ff17a6281e4d50bd364638b79a64a8e50c53dc3446286291a3945e9961d560d9d585a109d87922c62862baa2fce70af1ce6982b4e731c3cc699b24a8698a188db3a32cf70bc97f5dc354a73cc34c2c2c790f58c3dd7f1b565ce72f46a43557f0f72c631e31edaa362fed58e495ab080f262ac21323726adc52b4172dab12bc863d6b18358c3fc6aafe23626454ca597f32cb58f35e468454db90e7196fa9a53aabbb3a68839d6132e5fcbc87f8d29b539cbf839c791b9265792b4e564cb3)))
(br 176
(k 9 15 0x2f26897e1d22b4e70629ce31c34c32c34dab42c5d0d2244355a90c1a862e2d5a3a738a50cb2a67bb1e0dfb567388f9a63dc2a67b8689e60af2743544aa3a7392606c9d2738bf11b3dca56cc42c156c79ee14e7981ca47b3e47ce75ac11a08b234f315a688d598e163474d508eac61162b5ab1ee738e50b9334ff06c97a0bd3143645e8d32542f4214d11a6469726540f72f42f4f3344728c516b2866984a897364910659cd1a65c8d51cd3a434c1e4d52543a59d4740ba5c8728f218acc8ce91266b425988e8c488d2e40a32547290f3a4a517a16a25446846caf19633242ca317c3a4bc88d972294bd1950e92f4d485e9724582bca319687b1e0956b4254d105a8b9156689ad2342366c8ce9d2474a53fc3a46c9953521b25e85286591a08b2f46985e9e64a8cc9a92acb907f1d5306558cc8d4af62f6c58c1b1e4a8dfac61d2b783a5cd5cccea3ad084486c9fe11b364a5199199365a13340892342543cc8d684b905c8d11aac7a3a33423c2985e4c49268d874a8621e5194a0878b98d33cc8d2e4314cd1a967446ca55ac2e66882bd73254ce8748bd95e6742bd792342f65cc8d2d68f8cd05a8ab234ca9b22e208d2e4d132cff64ccf030cd90618b91fcb799633c73b320da08f18e196778b993ed682c9ced9865873b5e1d20ad665af6b58f24c13e658a98d7abe226b992618619a2e49f3642b48e9ceb88bf9710ad19a365ad0cb39cff19319318e33473ae24ec2364f86d364a50e904e85991a5c84e88d19a588a56642ccd90175992e4c533ad087491b0738991d2365a1276378d5815ad693e3bdb30d944c9304c9791d249837b860b91d26794a0a732d130cb39d8f2f4eb)
(k 9 14 0x7b8658e750c6e4705ab0bf34c3a5cd62d530e90e71fe31e3fd9d07bb1eb9966b18c58e6a36332ce9890f7196b18b198b2e62c6ce86c8c3294e90a50ff65c64ce70cd58cda82943dccd58d9d50c5ccc48748f36755f5dc2d674863d437945acaf83cac7b5ea7b123142beb98b996346c3cd4f0c494a36217a7498958c172b19daa1866d892c6b5b6a0d511b53c5cdbd58d890625bd53ce963c58c196b18cd214ff0b93b446c64cc5973087ac6a185cd6352c6f54f3a4a5074850d891d2a7b7a1aa66ad6e68625630d9152a185a9fe1fec4ac635eafa3a2c6b58748f28ab1d237e3a4bbb12b1874ad615f2c6428e946ca50598f32865acd93359d33c1d2c58569cd5cc6255f0ff19957c624332669b28d94315f3a59d1b115a14ac48e953ceb1711d6326b587f8cf0ad196d3b4e66869b2ebb832c8533d43056a86c9837ac7bca1a64a8c511f0cd32cad46c1d6568ed0cd37a64d6b3cd5311b0ed0cb2e68daee5ad5f06c9e646c332bb86ca36b182f553326b58798cf57c58caf8a987fa361a6b58af9e6205632be214b59b259811ab8a363cccf3342266688d85c4793355f3ac58c2b4791b219a3ac102678eb3651b0d11d630c992959d13b37a50c57d1b06c94a2a65accb0ed2d6b186fd630b95ad1b1bf6bc6a454dbd2d67999e0cba36a982954358c2a6598cf5ac2e25c94f2d679b2637e43c6582864c94a3ca1b28d9721725685c4a1972658769e6a983fcf357c172a9ad6bbb1208d2c65c8a7963474234b18bd12a675bd14f17ab582f4b897231ed48afa3a6f4eb033ca985cbaacb9fe63c23aa9ad6bb86bcb18a19632d64599e19e1b2738bf5dca50624ff34e0d38b51fe7394a19609332ce71a642db35c5630dcac6b584a91f09f19e2fcd90b192a2c6529ce23e39c69ccf0e734d711950c51ca5c9960b52959d54d933a579))))
(br 210
(k 9 14 0x65ace067b3ad79a15ec3cc5fc9d8ccb3a59ceb61cc98afade5ac0a562474ade64d4f1770b30e75dc2acce99ea182ccd906cb3a67a363265dc679d2b185dc6bccf50c64c31e6797750c0e9214bb9feceb2e1b23a5671af33a2361ce74aee18e6e4ceb26bc8798528f32f65e59d0bcb3a8d97f57c2362369fb1e23650ca553c3522fe7499d2ce9fad6b88c599d1561ea51c6c87b912e09561632f4665976757f2e2055b32bc8e18699aa1a6ce8a39ee28ecc8b597958d7f32c32c738ef0890e71de6aad65685c87f03fb82568b58f2afeb8869b3a1792e265d9d58ce90ad09fb865bcc58224ad6655f3cc64c1f54f05e8749723558f6a42f58b2f231e568bcb3a8dad21a314313a2945c8ad6d4354354996a431c658cd0a196b264d90b33542cb3acc826456a8659c132e28ad5e45ec6a4c9a860d96d5670995e58905dd4358cb58bcb260cf58d670489e69fb3a6882de2c6a18798eb59db514f735891a91a953cb79692d659c5ac79943326bc8fe1833cc1d53cd3f5dcbc8c9ad632e624bc99311b60d632d2ce8286d4b12312b38c4af20ef58cb393f674ab2f559)
(br 202
(k 8 16 0x1996a433231665dd946cbf8b1b3a6c8429bd0b19fe63cb3b26748ec81b2b1b262de1fe1b23a4cf58d1b6f57916305c4e958cff624132224678cb6641733fcc7b3268475ade3621ce32ceb61d6101f4678c71963e95219e4a8d517ad496364c2e2428c3842ac65e9d50ff6f59d01f4cb1aa5e5932746b435456b320e924cc7861ce91962b5472f5610c1ac2161316d9b3a29ed0854d9d2f22f2569613fcf30569962e61d6659622d42cc32ceb2f434cbf0759966185a9710cb2e610abc95231e0feb08cbb3a10ea397a08563c9533c65cce9aa2f235a32e5e59d17cd946d69)
(k 9 18 0x5e90a10a13f16364c812d40d4cd36432c7495232659c2c654b722c664cb59673646aca9b52de82a4d4a9657dd5066abe0cd57cd90cf196b18b38214a958d430851b21a2214a93cc37a5495a0bf364d51935ad990cf08d06891a3c99a2d661c678549d61fe1fe0cf2a4cb1773bd430a914a2f4e905499e3442a4528b33651b58dbd5e40cf1335dd71276b181fe74ac63cd6706cac657c2a5671431e61746c8cb10a2b42cc569aa44b32c486a86a85fcb3baa689322344a88515a3342366c94a2e616b4fc2f41e65e8d31a29faeecf87996b0999663ac679ab32eb98748cb1a2bc8558d10a50ab2f44abaabbb260a1ae659d8f17364c64d793062cec4ac611b14a6889515accb7aac84c8244890eaaee4c833c22577754d115a11a1126899a0cd33cc994a08d334eb664d0ac217158c6685a9b20e72d4a90e71a65e8739d50cf0eb196408ea8fa5e9a658d792c663996659d62c66797a1525f85495e0cb2f4b32145ac30ccb1a62cc24ccf0cf1d632cbd2342ce61852c8f3266794a1a64a9d211237a1524285e92a30e58ca53a4a316311215259827ce931c698cd2b417a2c8e958431c5e4116659ce13e204d90a933cb50a907488f2d65e4a90b55c4cb1a61972a4cf2345e42cd6b161684ac97a0a72f42a4c716a4a84cce7039c8b2a4cb08534cad0449c515a4088d08d2f4cd3cc2fc2a45ccbd2c616a10a6caf267852cb5b422b4d31632f22d4cb0f3054ac62f452d7317331ea999e2c652cc315334d9746c19a1773348112231e18958d712d5970f712629c14e2c90a07ba9659cb0baa3e837853902126b19532d6565971a11b211e31e3d49b164912f411631c48b2e0e23a4248342739664490a4a85a839cb52cc48839cb3254102bf8e925c5fc4b8f32d62ccbd1871ee2d6b19990e72cc2cc952253335569))))))
(br 180
(br 102
(br 136
(k 9 19 0xcc83558534c61469048863c810cf18632d6313a6c8d88595ad08d345a90d10d15959d032d616b42ac659653458d0af0cb166458c361469374549fe31a08d6359d1791b7584ce83fc3f9875e461c2be3f9875e4d4b1a1b20c75dd656759908b1a6b690209d2a66c97a16e33c5846655327c22cff061c9fb1ab096617f4fcc71472de19957cc3af231e5bc7fa662be87857dbb1875e4c7869a1ec58878ff31654cb30bf16f23c5987f96f4cc2dd8b234810d92f58518b15f2a6ce8a38b7abe31ea9b0a33a62c3fd8f0ff2cd65047b0e34d6d2a4eb0b78d254cc5999032d99314a90ab1992be7f8a5b161bf50ccb8cbb16a9b3a1022f41e4b505895f2d69f84fb0e6886c86cba6cc86cd991bf3aac3996b086c8b09531c5664665e533a1b2664c52045e81e446b3261caf8cc95f25cd15e411a1a63148b1a6588a311a2b4234b315e408d20ab234791790c5196694bc91a05a98a4095e0812d4b336457c59869aa6548b79533327ab0a0ab0d91527f8a7b1630eb7b0a0b7b0a0b5614d330e31a60c635876648117a1734fc7558733268ac2ca8cc8a917931625cd109f9873441b20f22ccd1152ceb325e4235853fc33a7a8bc8ccb16bb98e37a30a344549561eac3adeb280972ac478d11a4d317a11e344599161b21b24095e16f2a6698bf9a22cca95b4f3)
(br 161
(br 178
(k 8 15 0x3520bfad6e0b1a1de17a57b3a1716a43ca4285795a15e6a862ae25c87d8428ad3cc21e1ead48da6a95636e15656af221e10a578d50ad3159d6643542dc2ad0f34c3742acad0af674674b59aa7986a9710cf674ef0b73ad8b0c5b7a062bbacc9716c4d698d1990ccaee6dc664af6c4332c597f07965c5fc385973165c4af2b5c12f21b75acc59970dfad62bcb76dc629022d654aee3666fd8b66416e2b4579021bb2bca90af081152ccb16e0833c758bf9ba40b5a1b21661de384af32c2a4224538a92dcdd0cb18625c7795a1ee2ee32eb5b3262cf33446fc6f59b0791b22a4cc98a0af5dccb96362d716742d6cc8674cb1664081eac5b526342059d5c4d53fc32ed283fcb595ac68cbb3231a354ccb1668415e5c4d56a56f)
(k 9 15 0x28e2e464cb98c1b62a985cd470d3326a995a07790a336374ad0ad344af1c135a344f719558cff0692c6c583fc9db261a664d7719562c3458358415eb088f17262d871a11877045e9aa0dd32c3d4cf05b9ea6986a9f608f2bc47cd32e62e6689e6558798e19473426a815ec3a8e39e51da135ab08c58bba8ea985782bcdd0af3bc799a22c2354f705fcd1685630bb902e08b08bf86eac640b5a7fb3a0ff62c805533323829d8e0ae633235aa985cc9d95a31633256aa6e08428c38c390a9d847ca5b326cbca1a254c1a4a930eb6b8a0c5b829d8b6ae66a8b586c95613b67db306d1020ef6cc5590a15a3746286e8da34b5a2de30636baa16b3cc5b95330633258cff0f30659b2cc86e8fb2bcab0b70ef5cc798d919f2e665b666887585cdb33cc3bd531995ad871870c199f4ec5bc7f0f32ac685877946856d2f5610ac8ac95e684bd056902cc8579995c41f6708ac9e6558578ef0ef1e66983ccd533c75b160cb9bb5ac2ee314e2902acb3232e52d710cbae20f75fd6b2a42dc2946e9963dc549962944986595632e618ad58c664f316b2c6599a27f8b19870f730e0cf67cdfb32b5ac21e61de332799062e232e5dd9931433ecc99762c5dccb862ab2699870b305298a658d53dd536758d))
(br 121
(br 176
(k 8 13 0x13b0d12e6d98cca3e5ad8d0c1b72c2831a9db66d2847cab30eb68d689fb66c284fdb36548113f034b5a3648163457ca3bc228e9f8b5b1ac2b3a1951956e4813642cd9d18b2d68fb0ac3818ace8f22165599d31a274c50d9b1a5c9b2cc85ccb5b1a31a558204d917323ec6b0e15a634174634f713e4e8c696ace89f9875b4f902cd3f0b90ad1a51f0d993e16e7b8b54ec1a44ec79674674349960a3204d9634d17146346359911f34c0815bcd91ba1966987f93e5795f35acc9a10af51c2ac658af95eb58b395f1965ac449a6332688af8d1b1a5acb997b4fd9d1990dd0d93141bf57d9967424cd319d0c55cd3f6344ec57d9d15f6346746c97f4fc67547306c2b6617a0d979432c755733146e8df9c5342ceb1a1a23146e8598c532cceb2a15f2f251d9d0ceb1a5e4d916b47d850b9b2a11ec1adac391a0bd67461c898ce8d297a9f8d15b577)
(br 181
(k 8 11 0x332a9b3a2a6bb82becc98b17954d9d714674a7b5a2f25dc54c7f98b03fd9954c8d67466462d5f2f219d1deb98ccaf2a994f7144ec2ccaf85991ace8b99772b4d563447c658a38b35cccb0ab30e8f8598599aa6c857db330e9d8bfafe51d9931609d70cccabe54d9d714695bdb1634a3b3a33a6aa3e6aabe30e7f86ab3ae186755f66453c6a85ab3ac5847c65b3235553234628ab30eb78deb1667453cce9aa18ecc86759954cf56145e40f52b5850ad5e5991870ad2ad6f07a95ac58c588f16618e2bcab0af61cd50235993fcc58d567565)
(k 9 15 0x2a4c2a3a694614a9b5a29e54c53d8b6342a62d5855c4316c295361c2a6e48b995661d6d332e2828ec2ade65452cff31638a52d6d061d853fcb6aa630ab2b620ccacabc8715c163462c62dc51471ad7156f0d330ea98dc9c566434c22cdd3d5850ac9a661d6d2b46941962348f0ff23ab88cc96f31655847b0e33228ec396618e7db0a3d42ad6d3545cc18552dc508d57c8117b51c19edf8345a157c6fc15e6a8d357c57c9d24c31a4e96ec58c597932e24c63442cc698e1266aabe16eb28bb8ab51c63459ccbaeeacb3230aa398b18d57c811ad2cacc8f52e20b3664186a58cc98b57c8d34451c62d5f2a457c5cc59d850cb57c8130e31a2a59915f5c457d8b18b345c5033d6532e296c6b32bb9fe2ee63447c199224c3966116518f51995dd9708d1976ec5982a5c52eecc8a59a2c68628cb16a2cc568d15e4ff05a9336146bccbae661cbba8ea9b3a0ceabe56481059adaa385e45b85bb1aaf8c6b4251c6346341024eb3ae2ab2cc8ce8bbb1a31a0639a2c6abee28d0ada15f33ac696d2dc2dc3559d5958b1a138a1ea7140b35cdc516d3d5ad51c51c6aaca15e635595bc5b4634a915f614156b69710bc9025c59d13a1ad57d8d0af31a6fc33a57a8e65cb7b0ae78568c699728ece8afb0a5c5991b32e2675651c50ab5b4c6859ae65942d4468d1674bb9ee1962cc3d46b56d16d2cc3d59d51c2cd8d15f595873fd7f)))
(br 176
(k 9 14 0xfb3742bc6c9f21b21feb18bb0a72cc699ee166166688b993b23e18f3fcb5b3a44863cfb1ee2d660d7316b33a8f9f21f26c9c236660c2cc40abe31e6ccbd0d9674176c7ae61021665fcaf9836cc57d9d4eceb0679c22e675835a4986759931a9d9d634c8119d2f51d04084783d9567b9b21f619e6c9f21a62f461cf907b674eb5b40713e4e10d98afb1a5bcc19d63853b0b319d3e51f15f6649f9d643c858d99fe1933fc8598f2d61d6a3b3a16651c7f96b18642d870a71667b9b219d09361c61cb33ac7d8598d93dc2e4d32f58505eb3a1ded99f62cd994ec204d90f71de5e89d9f21021e411a3c85ace11ee389f211a2f4896741de7c95ac683bc634f74ec5e87b8af17a558558f70ab3ecd90d961c21e708c398f3bc29cfb1fe3dc2cc5e85995ea3b3ac287c8b31fe3bc28e7787d97ace8448f90bd3ecf75b4d50b98d21125e83bd1f1c21c243c8f0eb0eb35ef2a76478c995347c650e12cc2cc57ceb11f3bcad054cef0a513b1265b9d64086d31442c7b87f8f76bcdd6341d64082f48f224c68634816642247b8dd1de684d16741d6d68f719d23e2f4ef07791e2ccd15b418a1d6ce842db32bc77b9e1d62163acc6b662de6e8b59decc82f2c68c517ad98b33dc2162f5790778bd63cb395f2d6ce9a60a73dc0f2cc8d3384ab06547bb26a38ff21628ed987f8bc9d618ad199d57c674628d9af235e6758d54c634635b35ad87614cb)
(k 9 15 0xff674352a395e57dc32de2beb88b18382afb3a69b160e18f7674bd19d2be5bcc59f21632b263c57c89674384ad6641c2ce8c7a9e2be56b82c683fd770a7b82c69c50ef2b41f6408cc9ee37eb8828e779125eb3a8e87b8999c33fc1c27f966166cc899ace38657c364448b33fd9d06ca662bec68e199929cfb2dec282f59d19d1a67c8ce9ee1a62ce674f716f3ecc59562bec3ada1fe1560d33bc2acf754c14a224ef081374ff67402a4d13fd9d374152e29c229e674ef0529de47c2a470966568548b18ce87b54cef19d3dd7963463c3dc77af23825cc156408c7952386ccb3a15a2cd793fcb7aca21e21e34c3d4d910b3759919d2de7b8528b92de778c988f94631423c62ab230c564b306e966af9fe08f8c56c447c6eb3a7b8314ff38423cd311f30e34c1ecc53bd536140bb9125c4ef0bd1127bb3a056abe31ea7b822c638434c679f2199316b19533bc1fe70d7f3dd9d634664774c69877043e4778ff1f315eccb3a1f217ece8b19f6c5aca1a611a0ef2667c94ece8778af43c62cff13315e7b851d9d18e33a779ea18b3bc51c8790f31e57cd33e59d18b44c30e779fe1a654c2ac65a667b8a995f3167a91e0449fe708af8ff3d4b30d91472be3fca71715bc57d8b3ed853556b)))))
(br 108
(br 142
(br 116
(k 8 14 0x6347f8a799718d29ec9a3654c30ec6b8a6f45fc294c9a3654dad18711b2d6694532e2714deb16069ad646dc105364c46da537a1bf46c46cc50ff23618a4ead6d6af2326ca87151b06a875a365bd8f18b2dc32632c8d989274de9fe34a53cde88d5ad7109713e17231a9fb161e61cec5853d8b34c758c727462cff0b909f1d41d49d0f316631e4fb7e29e63d9346c0eb46d9316b34d536cc42cc7851d1b6f418f54ca7b266ec39ed9ad65fc9d069a365ad8d61d8502951b152f683e8bd31c1523a8c3acea98798a92c65b8cb17e2ce5d9fe2f446c3fcb199639ca516327e13e8d8bd31c214b398d54c2fc628bd2ce29458d930c72dd8b20416e2bc5e85e9664083e90a16339c893559d)
(k 9 13 0x27c31623c62956197316326ccb3a386b68ccb0a599ce18e39cff0ab16f09d3158518f18ab6862b1a1460d351c2f56370c245996742c665ace7b8619732f258c16e6382a59d3fc6342cd893dd9917919d64cc2aa627615e2a65eb3a19d1ecc517319d62c2ac57cb3316c2834a634c56759939c32c5d828cc531cc59fe6aad634a2dcacade6145b4c29fe30a5b58b6242f22d42e4c3ada428a971430eb6b6231616b54c61cff214166428891222043a88d6659d0b896a14e0ff674b509fada5c9021726389f9992cc5995f2a6ce9950b35b46f46f4c6b3ac29792a44e8ba31a29e7a8618c697234a5e89715e5c879112598592cc4489b11e2fe5aca72758507b08117f274c9b0a6542cd8d3142d42d5a50d28f6628629ea0af29ca997a0810ea664af27e59b3a0af674614ab0599565e9875b4d53cc2dc7059319316ec2819652b7e2f59d0b71b164ce0816e59b82c69790b70b375463c62b6232e4eb0a10216627d8d07b8eb0b89ee59979664a50eb2e21d63ccb32d46fc2cc5f8ea64c196dfa8e166295791472dca96745d0146638a93fd9d0a9b1a5e464d6d05babe54c204cca8e2bebcb3a758d28c5ada5e429c18cb30b55e59d3cc850629ee0b717e0fa679eece833c63b160ea629e60633cc27c67b262dcb33551b))
(br 182
(br 136
(k 7 12 0xd158c2c650cb398b344c294a0da559a20ea6283e9523542a4688c998a6982059d2c2354326314a91933443fdbf2ad6317f15e2a4b739c35463c156df85796e7386b4e758cdd61c11b69446d8f6745fc2ec5eb1ec38c38bd5e446cb33ac2365e85788d96611b2f5a56741a6d28b31a52bcab0af166c382acc397a17a3448d5e4f3)
(k 9 15 0x7d8f71a157ca3b0e63461cb534ae08afb0a2f417a1b42f58b39c3145dd673dc2ccb19f608d08d2d4369a63ecf92ac34c51ce71a531e5e857cb53e47a82d4f958c2dc7c9eece8698eb19e3dca9867b163fc51cc58549fe5b83e4a39a62cc3d47b8a39f2ce82f59d2bc2f56307c9a6166738d0ac65585e8f961cd550c1633fca98d550ccb19d0b762c62d8705a8c76753f08f1bf2ac2acb906d31c34d8b0f53fd890598b798b34db11533163fd9d0c70e2adebfa7e15f3fd8717428c3145c93e2ac6741b4ab6941226146d3d411a628ab04698a5785396a7c84fc6d15e598d28ac8b328e559872f4d53cc6c4689850e2b5a1f63ccd1214068b4242b8a1772cc47c6d6245dcd08d08ff2159d0f362c0f352cb7b8ad28ceb1ec98c18b31762be3cda50f330ec596e2261565e8b7059956c29aa15e2dc2ac28e62b3ad2862ac633a3147db1e33a2acbf03e96a598628afb0e16662c2cd5f14731ad08afaf2342b1b3a34258c5dc5eda12cdb10fb1d63dc314d563c5d3e51b0f7166166bf8af0b70fb64c7ba3616e518ce9961a142c2d4b33cc3dc3ddb908d3cce4b4a38a13b2d59532633e60cc48a3b6234662db96ec4ecc6a161a36e461cd50c523e65b1e31e2ada561464c64cb331e16a3743685a9ee658326858c9966369e60d1674674b52dc63c6fcf2afe58cd88bf83dde51f6b1b425ec684c7b9218f72593695ad0354355b963c50cce8ce9aaa38d29e611a15f6747d2dcb50d29aa3064982d47d11a5b8d899d34aa38374ab11a6743eb426287b87b8eb46c4fcc390b1a53067b8ab0f758cb7294f905799d1951896758d10a5b89f98b2f65fd3f2dc64d1b06d3dc73c9f8f711b2cd8d2c6d0815ec396e5a85ecc58dfafed08d0a7657c46c68cf70b7725776945cc34ad0afe614c18df8b761d4719d0fb2ac34a58cf70d32c6738eb2dc1ee5b8f946d8f2f561))
(br 178
(k 8 13 0xda8a1b4215931e2cd8505b97a34a6342e446b0ab582e4b88650fa5e89550dbd3541a6c596b236236705ad31a5e48522214318e2bdc1091794de8c397f6d4c58a1b2a0cf15e43d4302a8b55657f16b62c7d35410ade8c78499f2ca842ab20fa64c184c9ab26a863cf71ad27e758ac9e65ba365e81527582d4eb27c61a36196286758f53fc18b19557d1b3ac8507f92216ede87f9ea798548de9e68884a85a85eb422bc634c53dc654f30b73d4d52359d0d09c16f4c288d88db7a1fea18f30a92dd9d16b33a1632ac152b19fea186849119d6551b0b70ff3cc19ece8b746d8b2140b36d47992a67431ace91a16e564c5444dd)
(br 198
(br 110
(k 8 13 0x444c499d1b558c53ca99630c5ac6de8286a9bcae296332c8da3664c7c90a07fa86b196e0b73fc8d9d2ce81fea1ac653c2366d5bf795891bf2a662cc28b18ff16e4ede5444b094a052a9e05d3dd9d46c3fc7c9e6444911430e964c1fedfb1215e6842ddbb36a528cb0b1996c79a11873fdbf0cb31e18f58cb72765d8f085bb8ac5ac20cb5bcc38ccb1657c32d634459505b8d13fc16e3459d32c674f330a2fe2a6c289d03fd9d36adfb328883fd853a559)
(br 94
(k 9 15 0xa784a8a7ae24eb9e2d69f8f08f8b4a62c255a158434a62cd0ac28d8598951a50d32364fc7bb662d655b0a6a862d612863421cc5849f3a458d0f03dc4aac279a7627631654c58458cbb19e2f9d21d68d94a2c22c2ea869a1e1a55853b35443d1106a9ce3dca78685b31aa3dcc589d98f17f2d6d9b4a28607328673ac633c60ceb0ab1027b94ab096e2862dcb597eb194339c62cf31a553c6cc2cc5fb4a7b85bad658ca794339c7987985ada52dcf717d610479ee33a15634ce714f1a158cfb19d3cc5f35430ac788db3a7c922f28b583cc619635ace917936aa1843c5ba9ec48a99432363559d222de853cb705286125458db5236748d52222de1ee4a83dc7492a29e3dcc518f0695b7755e518af8868dad0f7315e114f187755a173c61c9f8194b718a5d8629aa3165bcaf98f6942de58da53dc97016e7bbc2354c5312daac2ca8c98629b908d3a43ad1170c2d6c28bf84687b94ee19aa2d646d430c9a3663b3a30aa996f0c522216e234e90c503098ace9aa3d22863ad111853a47a59d392d28754f3057bd26a8e906d1e92bc6f5b750d896d559)
(br 70
(k 9 14 0x5640f362c7bb4a1eec789d0488e13dc7998a6a8c78dea22bc85c8a90f319e4a8a9834c6192aa99b92362bc9fb66296f297218b2e5bd1530cf25559614e91711590b9296565bb16c3849d2c60b928614b2be5c9e656450ce1714850a796e1ee53c70b4a143694d514334a7985493a0b715e7bac6c488787fa962f90f2c65c9bd1716545c4af96e1b9615593a4294a99bd0d21d6aca22da82554304a97e3151b0f90d319e4a9aa3cab18c29d27f87c87b96e3851b0eb62c43c7caa65283fcb711b1aa708aa09558c1ee3a4d098b58ca56f418a18a659c2444798d21533e4708b72443145b862b32236445851a118a2be664629d6408e9031481614d506a9432366792a1ee16e758cf05acf75fcd53e55967418532c6184090f2767594a1851d26649f0cb0b73422f263d993ac811a219e30c952e413ecc8c50cf0956b4e96541fe68827657897254688ccb662761fe1a25b95616b4fdb330ef297217253c6885b8b927c913cc2bc759b518a2946a8ca96e18a799f20bf624cc8a319919934c7f9aa089664cb38561)
(k 9 15 0x65b32294cb2047c8369c22f27482e4408f95845d0cc8b0996caa22199384d53e20a62fe4785994f1e448b821c11931bd704a510274911199585fd0684628d56541aacc9c938a70ac23a4950dfbc22d60b28d8c58ba564b911b6f41f62cce10c51c2c98366e2ab21c2afafe0c5564385a5122b59bd35432c7148db1e31e5b8d996b1b3754e2b321a50e92555f1c262cb9585851590c515f5fc615931731f23c8513156b15f25431459a867082a457ccb71450c6a9c24281f68f8cb1e6a78ac9aa2363cc384d55fc43c659b70c3354578b750d8902bed9b3216e7256b1992d6e29c2332c48cc8a51f23545cce13127c59558414a2e654b2a0e71962c8b88ba254b9185102ac9d20cb32a549a51613145fd59445b51530bfbaa0b7354878658739aa28675b7ecc8cc82a840891314d50d53a5850851aa314f95641526fcb8ac618ec58c2ab25285b8852e216630c62cb70b73151b15f18a214cb0cb33230a5b8950b73e46658b58401bdbf25449966166628f21a63dcf90c50fb3e4510b7224d53859d))))
(k 9 16 0x28e13e314f30eb0c53cc810f51a53163151b6642a44099626614abc899aa662c79a220af34a6f4813a41fe5a98b0ff15f3ac8594729432c6912219670ac214e1e61ee488aa13318a7b8f95640f96954731e7084a8c53d4d506398a18eaf95f2a62dcf505b9ea7f859caf9feca8cbab2798b88e193f15f54dbf32e8d847cf30f365d8b1532d63c219670af20e132d475842b2578c531654c2dc654acabe2be598384b32bc2dc7083c9f2102ac98aa38a58a9a8e7a83cca38ff0ff5acf50f31feac8af8ff655333546fcec98b05d43c2a4408892f62a8205530813fc8dab22be196628b72b25287f8b5ab2de9d24e808a0eb27c8d044b2a2044114716b1c75c56f0af46c166caaa65293a74870862407598adfb1e675e16543cc654cb16eec818f784ec98aca94a2d663c5b8cb312196ec9c24eac21d688b5a0b932a7491b0afb4a0f70b746da51a5245e50e916e2ed95584244caa220d2a8e5b89d0c52be32ae1829dc316765d593541aa7b8b51591e61e6564c5274afaa61222becab162f22f2ca8ca8d551c28e46922b0b3a36a5bc2666d4d50e95bc43d530d562d6b07cad651c5ad530ce9aaac9e61593cca9a221e61f257a36de97a1d2444ce8ce846b06b082c8911892242046ed111e636674851d9d46c3a48d8b7ac20ff63d1161c557b415329ed9862c8161c2948d64c13b314a5074b8ea398f16e31ec5ac208d3a59d02c96ec493a0dfb3a2fe654e91226245bca98a98ff38ac786d445ed7941b454c234ff275590599e631e47c102c7b162cd110c71fe74851caf46c2deb591b3164eb7a3d4dd)))))
(br 78
(br 142
(k 9 13 0x1a6748ea839ce9385a9059079af246c710813aa2a418e4597ac594f0c75ac5cd1b2fee0847cc72dc2045eaf27481ce759e61c20b27596e1ad2042c9960e7166664793542f4165d53a416e748458c596e32ce707935497584c50d50e718b2f2698eb3a42f46597346cc482dce70c53a41731a4c532c3a45b999384664d503a4cb1a639dfd0691963a4c52f5616541aab882d674ae20813a45c97a6286a9ea1e61e65683d4893545fcc59d20cb3a42f4eb46dc10ad0cb1e69d8569eabcb4a0bd1967482ccbd1611e6628e102dc8f0a72767d9121e42ac5385ad3b1ce5f8cb16425c2547b314d53dc3ec18a658b08e2b16748408590f26a9ce03cad664cc49aa7a864cb09ce7098e0e9057ca396e63ce75848d98a15a3a470d7f0c528e28e74ac218f3a51b3126582765b8c3996b085b97346ce13ac624b78749aa32e2d6b79e646c1ce3ec2c8f53541ceb9858a76748a996115665870a365986a85b97f16163c658e73a43ecac9e646c970a99d25bcbf8b9a362dec487386597a0e963d87584eb34d85)
(br 198
(br 112
(k 9 15 0x758bb0892558b1f667462c4799d19d3ecf90e70e762cb309547cd307392a63831c790b92540712ccf70e73acf931434c5784ec7d8e731434cb31e434c7b9121f65988f21e1665d9ce1614ecf70c531c2cc3dcf92bc6d4579535cd6b0ad0269a61a63ec9507b31479034c952dc5d8b32241663759d12a276478fb057b3a7b9f2bf9aa0d50951765b82e439cb32dcc53dc2e2629d61592d68798610f0a71ee9d97309995a73873966b5855839d992555934d43057d4b6142b2c2ad6296b88698bb9ee7c87d8eb1ee3165b8c706e98e7f8498ff3157306e9f63dc7581f2e08b0b0a1bace979166579a60b73dc7f98ac78314559ee1ee2ecb71a630c7f85c98e8fa361f60eb3fd73093058443d5f674b722e2c25cd0b11b1262dcb78369175842250f0b092a85b1e579a60793fc54c6a4c99fe5ad7331c13e698af0fb2dc7f85cc499fe63a3e099864c7b5dcb331cb58b50872e4598b1254254b70952b4326584b592ac2823cf916e2a42dcb36746d4c299d0b764ca1ae26981e9871435c40f27cac233a5c4c72ece73a446c674332674b323eb088798a354790c3875a364985d9fe18eb58d218f0fe6f5b306990f57ca9b3a10f675873a41d6da99d0dab12748e0b2661431e598639fe3ad1b1c118e23e5cdb533ab5ae218a0ab5654303cb1e2256119d11604934cb35ac2dc568cead6166314d50cead6b0b0a2e62d6e087fa8616650d9d16b6157111423e459a90790d23aa39ce9173584c71731fe578b087916114a578a196122447cc70d2878665590ba24cd31b454c53c2e6da9d208354cafb3a23e56ad61d2c4833ab5ac652c1267fabebf8878eb08367d432a4cb)
(br 110
(k 8 12 0x1e95ac3a4a52223121d252b82658b71123a4204690c70d2548f9674294798a7ad6c285285283a4a51fedaa8618e245112c2040ac246ca53120c76b5111a5f90b09e611215e388b13551b665611f27d8f71ce6a8a92dc0fb354f92441868d8b59533cc2d6658b59e6b08d21ce1a6578c73a409f1d634c5d8628da348e96b5116a446c6254338a0eb294e902047f9d2c9b521d2664314cc9020d31eeb987ba7639cf95842c240999445950c523e038ad6c2840b3a6581ce4edb55fc5fda90c50d31eeceb0a6a8cea2208fb0a698ce98e748e2888888922225b550d59)
(k 9 15 0x33a2d431d590fb12e12eb099d1593542e4ac9113140b7584b92242f4ce8a709f13b5645798a2c25a84ed612e4f934c2e42e4bd16131408f3e42f4890aad489d98a36aca83e41e62ac9b17e5eb3a19d2bcc50af062ad6c2a76ac9aa0c5354cb3dc186204690ce902ac84094a2e45499662814e798a985bac21c4cb0cb2b4c54ec888238a195f15f585b51a61a563d8515335215f46d596745646585bac26297a17a5cc44415f2dcc514ace8b932cc73ac2e411e5cac22660a5675532862b22b2ce9e619d14a654cb0cb18e5c94358434c34cb91965b97a2b2152a18349593cc2a665854d9533a798e21863c8b50793dca7b2a3cc21e5b8796a45ac5b9723522946a4b932d6106598e065b32b0b2a1d30a932cea8d2d482dd99565110790cb1616547c8d22865483c9225698a0448fb614628556a4314dab2a05992ada85acb361443ce28b18d31ee16a59afe0b3664754bd50d9d06d1a930a2547931559354e70e797614a4f85db2a15ea786299d0579ceac9aa3ac43cb08458b79b51875850f16a10f1612dc531167588db3a528878a96a41fec285d952236b88294309d65e9720a9b3a1768db0a0fe5eab26582e8658d48bab98738378936cc3f8b9ae25e8b885b97a8f833aea84ab7a2e439c87b0a2e816e4ab525a85ca9e2a8ea9ad17a2f25849529e5c5950366bf9532d673b0a0d521ec2b3a33a5e8c2a9eac98e04098a53d870e725425c584f915a2c24a888b6aca8569b530ade81f2738ba1e64681758515a254b71852e2254b12e461439c50db505adb52a65fce76148f92aac83e2c28bfa36196a98f95659d34ce9)))
(br 110
(k 8 12 0x1b31d6a38eb1fe39d8764c6384ecc48c4a3e3d4d308f9962cc629ee7985bc63cd56a46583fdb31a961ce907b9aa3fcccab21aa7aafe0f32bc70959314f70d51a61a67a96e0d534c8f9961b332cc70de9f63d4ad0af0a3ae64edb330e74ad61123ac6387b8d34ec2dce107ba76578cb0e935a36634c7bb2ac7ac22de14734c7d87d9ee578658bb1862ddbd2e60c515e559871d28fa362b20e914eac95e39c7a88d99707498a65d5347c32c664d50c754c385610af91f34c332699612bc8d1610cb354a70ff3d547079b2ec582b257ad618e7a86a8c33cc354ad0d52dc54c34d6b32c54c34c8d14a62ce94cd9d)
(k 9 15 0x31ce70c596f2f4d31aa1f62b454c32cad39c14f62cf52b20c739c799663ecd510f3856b0bd0d317ab58c59891832d6b898e7485e82d6569a63542f4e92bc1a65eb168d8af98b0b094754cb0b8a564c517a07916a639ea7982bec58a395f23ea9862ac213f314ad3cc51c2bea385ea3e65cf346cd30f32c21792f42c2ca8f528e628bfa66758664b598a2beb08449ea7399618e3ac5787f96157c0f2bc96b28e5b8a383fd1f15e628a3863abe65852cb595e18a65865abebc869b2e8d9c217a1e611e7b95e36e738709591593e4c50d30f356434ce157c2b26283e4e132a0d329d592bc5ad0f15362d9716b15351cc595f3d4244244f30ff6543cca3857df35acf50f31eeaca666a851d5911b18a70933057c57a36698659fe1c25648f81ecaf23e0e157d7946cc713b0d347c34ce7196295530d518a32c708a55842bc654628d49a68f8699c2c5b8a09994a564eb1973547088d8a5b1632aa988d8d556415265865966708caac26991a1ce54c698d518e0e74ccff0e1584cba1e74b3a15f069314710f52b4c481a4c55849987a8ad153075aa6628b93cc3145b862996b09ce17a1ea46ccb0112a997a0da2de7c98a388b90b916f3d5890449ea2e4ad3cc0eb32c6cc51d932ce5bcf31b72dd95584d30d9abe2f259d9d0c72de2b4156e7ac20d2c4873d61674cb1a32961792bd6118a18e34d1f1535cc3143fd532becea3670864ceb2c243c46ca98cb162584e118e10f11b2c269857c1651b2a63c2b099652b2a31c54cbc9972c270b3a21e18a5c85acb99726387590f294bd3a5ad))))
(br 84
(br 182
(k 8 12 0x634c539c39ccb0ff0ff2a67b9a214754c2a6659562dcd300e2658b33fc5b9ee6e86f47f0568ff314c5b3a28ec39d60cb9566988f95f17f51d6f19754c32c4fceb1a27f8bc8bd27e2bcc73cc5bca98cb0d331c34c3fc3fd631a639e2feb199331c34d5339cc50b32a62ac1b4b198e0b331c559a618b34c18a69aa633a639de68869825cd3344f31d6888658674872f418a5e4f319d3e4d31b131231e28ece9ee34c5d8b747ca51fe51c5b8ad2bc65bdac59fe3887f95a62454c61d4767451cb71a158c15e15e6990e62c54cbb63dbd0c79d616e638bb214dd0a510a63c3fccb0bb2dc799113451b)
(br 142
(k 8 12 0x18d0c69fe6e86387baa63bc39cff6745fc7f9530b316f5e42f4738cb0ff754de98d58cc711f1262dcb58c697232a5c447c9db0ab78b5aa6699d206eaa6de86e864cd33a41d26ead6c683fc3fdd5615891536543fc6387fabe1a6c58bcaa6ce9e6197614bc8658614d30bb32ce90af1966e8659792fe75b1e179615730bf9bd2f59719732c34c5d90a6e8bf9d630a1fe34c32cc765ce90248ad197214af14732ce11a30bd1d2a587bac6d08568c50813a5796751b)
(br 198
(k 8 15 0x1de34d9d1d615367443d430a9b3a624ef1d66585c83dd893440691227b9a2ce9e60b795e698254d318654d1f08f9c2ce858d5332c30e58ccb3fce90d10ca98a698a78bc98e33c5bd891a6a98ff3846e470ac62e631653d6b6f439cb9b2a0d354cb1b3a748628a99c26582d669aa60a99a6479c210e1d2b19792e42ca5b9d61a219633a678eb384ff50cad02b5536d4ca879b5233a52815f614cb234e918a8882b4d30eb3121712b4d33cc18e798738f354d9d16b0c739c31cf319d3dc50ceb32c2a658cef18b3ad11063ae233c22ccb1531721fcc3b526542a66785bc8b32ca53a4bd0712d6156286a98a19fece8294709662c6a1b121c231219654d9d156a19462860ab50d9d18e5b8b595a1a954c5bc33d5334c758624f73fcf30b195329e65439c58c3296e7098e1765ad6f14a0e131cff3a4dd)
(k 9 14 0x1990d89fe79834da932a2b51b05c9b532aa18a19e65e466c705994028d832eda9c131eb996b0cc9c260ccd99717a3661a132a66d73306da9ba32ed4a86d8b7a0b717ada9990c731655831cad0dd234ff0d09ce3bc79ad607b9a27f85dcbdb7a2acdd0dd0b53cc75b16a18af85689f95f3acbd18a1996a4ca95f0fb2ec31e2ecb599ec58685732d6705a115e665770f32d63fd8b30e16e62c67b1ede9ba8d84286e82bccb3fd430316cc91ade82fc6591a1baaf8698c71763e90a16a2fe5d87f8bf2bef18428d32bc2ee33cb731e16a2ec5f9fe372b5b1656a3670b3a0ff3bc0d2de95a888678678d31ce3a59507538417e5a8c302b4e146ccf1960c59c22bd1b05a9a6a99d246831cf305a9a6a9851ceb46cbd0ff0e946cce8638d31a9055654f30bd5ac1d22ab3a1561768f8afb3a0716745595e14a65a36f69ba15e66431d8b05c9d26742dcdd0c71e65eb120f32f41e66745697a698e10cb14f62cdd18b18e51ce95ac38474833cad23ec58cb079b165e8568a399d38434cbd18f16e6cc2cd471892acce9ba57a361473a5116f585))))
(br 142
(k 7 12 0x17339c18e738d307b9d634c3ac7791231a5c99631a70ac216d33a1a63dc54d8d18b694698f730e738ef5b45970439c4fc244e7164448b08b3ada2b251cb5844ac2ce9ee5e85683dc73ad6ceae26a817ab687fb3a08f244d50658759a6ce8ce8b3354811643d454d9d1aa3c832c5e9ee19e69ac217a3ac890679a65b4b93cc17ace87984482f49b17e7b87b8b365d9d3540bf19ece8b32f4eb0af18a2e4e10eb32d1b)
(br 182
(k 8 15 0x31c314679d634469851d9d0d48f96749dafe15628e1125597a1a259855b0a27e2bc369472acc59a633ab19875fce70e72ce28e5dc578a58af04497a99afece9ee6a8628629ce26657c578a38af3dcd50c533a759960bd19661ceb0f739c3ac7386b54716e7a85b97a1467c87c97269834ce70ab1962145cc65ac2624569de688778698ab30e738d10ef2f42f4f93554307f1561a23e59d0344af98e3fd9d1aa18a55a7e19617f3fcd119d1966a8b90d52acf70d518e578738cb1aac381a22985eac20f52f59d2243543545330e584590810d514cc3840ac27c8585472e45cc584bf8b71472bc354368ad564890a39125c8ac9f2559a6798ce9730c508132ceb0ce95f3acbd0bd3442f4b98f73551b)
(br 198
(k 9 14 0xcb0b3354354f31111aa50cef0b719e1aa15e798b08c5ade585a53cc911aa489592c2122565433bcd311b1b72666a9613dc8919d2861222d650c5f0934ec61428c24533674f735450c18e48ac20ce9a6614910599362861b499956ac9aa196529ce2c8a18cb088aa65848915f0d362d1b0cb31ceb15309b11e16b23cf70d13ccd519d46c295613e4564758bb8b596265425433ac28e2ac87395958cc73a43546781f28d87cab26884893b354f315939c748778e72e41b459824cf933c33cb7186708448cf1e62dd3f166224910799aa276102449de5c8e9079b0a3bc2cce90b934559074ac217267874966709a60cf3e44885cae21727086287388d9f2ac8b9204eb2b422c18a499650ab47ccf0b32bc3e45c97e30c3442cc33a689f2314679221662e6689727985c82e470b0a7f9d219d4fc6585c46299e0bd57c5c86798a65a360b932cc584ece117262b0e75845cd50771592bc498499f247d1b0254cf2e41025c91213b2e4f90891613e59505f1f233c913cc0b36158733a2c26745c85cae647c950bf1172165ccaf0af2b2ce9f21725acda8b733ab89d20be112ca8910ce985354a9ab2316224b9159156368798d533c6745acf319d1e6bf9613e4ef0a70e10bd46c2be8d9f211ea9b3a1223e4d48749c2c383bc53b665c846d8533ab89d66987087f8708ac98a8d83e4913cd9d0acb3a2e4cb0d32362b26588d8ff344708b9624286da879b0a0164bd4cc9117f13350d5913338423caf674d53dc8d)
(k 9 14 0x444f50793fc758c59c21713851b08d87987ca36bfb5a32ea198b16b0f32fe32eb583ca22d698b0d697134c708d99d6a1b6a1ea1ce3adbd1f238450c8d972bc8698d10539e6688799ea3ac7931c8d8e10eb3e59d2b41ce4086782bd9d2b4d11f20e146c3e4afb3ab88e08799f21de37a568f35c58b35435232ea19aa0d4ad66ab161d63551b08d912d888db5a075abe698c599e0b58b59e6c59a632cab0bf9ee0f75fcef02cce734c5acef62c2cc1f4f92bcaf9aa0799a658c8d8b263b3a5e8888564709a6748409e61e670c4cc579ee6a828eca9a61d270ac21b72666a8c519e384749fe0e92c2698e11aac581953ccc534c654ac9d21226a87c95f38412238475acac5a361de11a748e70f31ce488f90e92e42f25c8dc9d27082223c98e32c33c33cab0b5aa6448b934cf50e70a99a646d590ef0af1de6a8e724446cf908d089564e90d52c23a4e10c71fe1b334d533d59d04ccf31ce3a5591f216b31c5ac6d5110f30f35ac8934cf50d538413f19e3e56b3ccb90e11590af384e91f23161d2579728db7a56854c7b96132c2aca3ade2d6a99e631630eb7a221e62456134c1e62c98e1663cd1b04cc8956426c593540b5b7ab889531c8d9d20914cc4cc7b83cc7ca6669aa62223cd8b13f092638798c59d68d87c83ccd31aa44846922b083ac8d3a59d2f585))))))))
(br 114
(br 198
(br 176
(br 195
(k 8 14 0x1fe34c1ce6c8992cc65846d8b1ce47cf90529ba7482c639cb30b30f9335b3306f28354b309d2dc950d30990ccb165b9661b2748749966eb4217668ce183a474da130d8f0c32e67f953093186c18375110b32b447859b42739d622e166738c19cb2a62643065b8e714b2e67f9530c332a384992b42e67f95362ceb11b0e760c60c73b6658c4ab420d962432ce91f26a42cc7392233e176c1b2a334dd6bc30cd98659ab0cb0cb2f4699c230cd963c16f30ca5445790618f96cd1f0858e734d8b0d98bb386af865a163fc57c52c274b9122d99ce59832c5e4d9294e90699f23166845c8699197e46c8b2b32598529d2b583aa6accb1b24457911162d5361469c5b87396b2160d539d7b356444c79651b25b8cd0428932dcaf8ff3ac62d0b6ccb30e718b2dc7582ed1b0b35ac2dce93fd7318b0b318b2dce718b42c39d1f05c8b742ce934d3f)
(br 140
(k 9 14 0x2ec1025e8b30b92b43849d39c23e23cb5b0a2769f9de1c214e2b4cd03899a5982766c9021c4bd097166364b90e115a4e9f61ce19e758598739bad78758b302bd592b4cf64d431851f22cc3ad430e73743e4c32641662ca5f87c98634d6b0c360c1f2618eb57c23e6684d97a1262f4b515a67a361433740d313f31d932b42cc2ccbf1766e9ce1ce61864c9116a2f4cf185069a76122b5a7e7782b24e850dbf326569ce2fe9d817cad33ceb0cf335110b90b533c2e46784c8bd15a7396613a0ad39d5f0cd2be618468a195a6787089916639ca1a767585ad4319a6e9961ba1f2bc94316b47c47d8f16d684275852cc34c5d89d244ad34d1f0bb26c2742b4e112259a7e0d313a30cb93e4564dd39c2f4cf0568614e12744eccd5e453cafb160d6b9857c57c5c9265bcb9b16c1862d5f13b5bc57c57d8b60cb313b31e12e5cc73b06a19d6067ab23645997a19e488e111f2862cc684c289717a6c9720852cc4cada31e2445cc5fad66684c866a866e9ee2de18f5b457d852d62d617a31d6f0fec99661ce1ce1ce61abe0ba3853b0610ba235653ac2e42e81c4e12b44681c42b47905d2e51f15e668388b92f4f93ecb7)
(br 63
(k 9 17 0x63cb79863340ad136d39d6d78738639d62fd93055b2667854daf2c647861a3e0f21791e50f10f3642f25b4793fcb315904e97232612617a7385c9b330d855e4eb068d855e4cf23e1b20a730c7909d2e45585599e02eade618cf0cf58d0f0ab3dcb31ba6587b8659110eb63c3ad735e43642f25ed116bcb99fe05cccf1c563d6b3dc63d53153126af815aac891444b29fe598c98f718e32d1f05c9b2166688b595f2fc1665286c956638b28364dd11f31e5689d3e4c33ed1b0bb17f58c30c08895a61b5e5cceb1632e66780e634a41956528499d61b27cb260cf5ac63c5adb330c6cd93615791730bdaca5ccff1b33ada510e32d3b0d297e5cc3567597321d5f1632e6678b18b19fe31eb793b08757d0f1655ac63dc3366bd97f1375ac5ed930ae2f62de659065cd0b18f0d92cab58b5ae67b96608336e12a1e46cb425986cd791b2c2885a7e16b30cf947c564b685fc7396530c594b30b6b42b99d618629459869cd998627659b32172755796143ac1e4276669725983c94ac9852830c99564dd0931ce14a2644e9862d6366176b59868f8174c31ba17266aca7c9f65b8678e716f18f30c678e73ac3ad7302b5a529e5599e2cc2dcfb0e73ac65b1e54c5b4c4979059b9233d5969cd987585bb86106678ab0b73ec19e2da6e8b92ac659cedfb261ce196598668264d3af62e4c30b3364eb05e9b2678b99593743ac5b8688cd1ba7f8cf5bdaf50c17a7c9f90d96240f22a8bd055375a906197a0612f4cb0f217a6c9720ad30c6382bcad33c6585b93a1b26e8c78d913f3bcbd5640792b4b71b22f45f86c9ba0bda223c84088f364cf294e9)
(br 85
(k 9 18 0xc186c9996145645c863c9daa609339c2643c9ee11e2bd0b64cb994a0795647082dc659733648d173334cf5e49f8dd0364b72e6bc9f20489b2e49a906699ebc8274e71fe14e698cf085888ac65adc716b216b28ff14f27e738c1a761ba33c7c93f5cc6b16510b34c8f2dc4fc45cf90d92225accf3558b05b9af64cb1926df8c4b0611e7b8214e72fc2fcc71a61ee6785c89919e39ccb1652e60b2c7a3608d2da2947903c94a5b8d91621ce4c829432652a96c78c7ac60a72953b132658ac8f91a2668b943c2f64dcb72a61a619621d0f0d931d6f0c71bc2dc8f0b990a32ccf17b18e33c34ec59a69fa160b596f64c39c88ac6ac8568dd1864c8b93fcb31590b1a769f8274d92cc2144e9f214a0bf244639663747c96e0d53e45b4369664fc6eae61663e42ccb702146d3556523c234c286886e98e5b85b93a4c85c93f13b1e42b23cb261724c8369f256823d8f0bb0bb22e1ee2ed6b5cc365832142646c9260912e463cd92f464c564619a905c9b2c9ad65ccc1aca8d9f62b235e1ce3ec7f8cb16e6c873860ce76bc2bc618b714e7f9326e852832ca5065a9edf852b062bc1322dc42b7e53cdd39c43c6e9a631e2dcfb1fe18f4442bc214795641fe46832db518f234c58af2943fcdd364cf64d43)
(k 9 16 0x1d64fc4fc3acd92941224c8e90539d62bcd914ad085b8d5564bc8e934c2be749861d214a8f99615f564cc9792cd850d33e4614294234b33e42455916524cb713f4ec24cd50f9214578cb2e4cd0408852e45287593f13f294295a11f2166264665790a73642cce96148d1743342c4334bb3ac166ac866af23a585057ab262474a7e3e41feda8748619b2276ccb0a528da1ee0e94fc3e42dcb334215e9f9f63ddcd0638b71d223c538ca7589f8af9d627e598598b73e5b5057c932cc47c599aa27618f5e4d914f276c58fb0af9668f96e14a2e4e9614614598749d66593a2b20cd1963c8b92942e5891d217212e0e757cb3564294e9111332bcb0a30a30acc8739115e4c485b9d21fec99d61d61653ecb7186172578e73e41ce3ec85ab22e442ce91f29f95a1f206f3322bc6a4ff264c48f92cc166c59b21d63fce919905789d2dcf92b22e6748599b27d8a7a866e83356d0888c49a9754990599321323d88113a132488b73641b2529d26e85b4364dd294cf04cafe222b798b0995cc264d90d916d2cda11d275831cad19a3842cd431ce32c7d9060792cda115eac8ac8b20b2c482cc2f2638d1295111ba1baea93216e1326e8638b31961bada94a0ca7086a8dd132b69b215a374e964c374375890dd13a2647dab21ba1ba5b88593a6c8122264b3564ad06794a14a47cb996e74a7ee48ac81ce6182885d34cb91c24e82e4c305993a0925c9a67c8991891320b3275591721667c9aa0b734c618c71732ca0f66c99e3dd1b1590af36434c5b93a294e906997207f8f2ac83c922598738c73265284882cd591e447ce933c0b3124e4ab23a434c295892e53f05c89215933c528f27c95a14a1b231c18ec4b2a6a4990b73e42947f9d216e0c72cc990d93a55937495)))))
(br 178
(k 9 15 0x8f98e2cc15ab799e1f633c364b307f9665c8c8b3219333d190a71563dc67869a1e7c8b684fcd3956342c29973ecc882de7d8ff2cda95642b260d85185185352f08d4b6217a6c9661e93645b46bd855653f1170d0ab20da6cc4ab62364fb1ee7cafe6a8172558ed5b4cc8990619fe37a5c875a320eb3fd591910ff2cc1667f9d6cc8b682041a4ff2a455b724644659933cad07385b5595dcab0d933c2cd191910e88daac86f5996a4953541527f86c8c8b32d89baa18284d90d923416623c912f4cc85c83cab26142d6c2b320cd1e457c679d67c83ec2d6e9b0a50d590b9049172c8985664092664fb3e6012b41ba19ac28668eb2b42b56d3e42b46c97239a322a1b720e08fb2e55f17ac28dd12a2eb520c8972569a91b330670d856642ec2dc2ccc30b750ceb199352658d496d05d2e4fb0b70f923c5991f34c996c462c176ac8b90a70ab2dc5f85d92a7c9f616e2acf71853fc2ac8c99e1561f67fa7e17e2de618b596e63caf85c9fe32c254d319e599aa8d824454b8234ec28b680b331ce7244dd0ed2a43b46cc996142a434cdd665a90dd2da6c81d130c9137435e3742dd77050ba2349bd704c895a34ec28549910b36a56d46416b0dd5dd996442d659830cff1da166374ab1aaa1ada07fb6e59b0a332644284265856a5af56511)
(br 172
(br 136
(k 9 16 0x1b32c665c6ec8c97f5dc33c3fd7f1996156b07fb963a2c29bd5b4365911972ee6d46156b0bb96b615a907390f1fe57c790492964c8a58ab36439c69d5f19e48ada2f616d365771b357cb5b221ce6a43a25ec2cd996dc665332bec28c2b46185132cc8598dd0ab33c496440ab245530a519e57c930eb4cc6f446c7f8da244b35b4a174c6a439c375e55fcda8d38f2b32376b79831995ecbf8d96442a626e618284e74cd772f6c286e846b6a65c36591177332c2835455b0a65c3fd915ecb36bc0ad7e41567f9ba2ee2fe1567f9baccb221d6177265e56a41ce3bc2dcff19ebb87f95e0cf5ad830af5fdb507f9ba33c1867785d9ce3542dc2ccc33fc5dccf0ff1ba33cab77c236528cf3b56d50c6d4234da85dcbdb22568c2614794da87f9ba36623585364e90b582b49d39c668cb1a63c8739b20b30b310f19a3f9862dcff1a617a7786c83fd8f2a6568568b3274e703c9ce76aee0264ad1842ee638f2364e72942b45dc7f91b2a60a12b5c91843b4c330c870c33b431cb72b46688d06195a3f2de9b527416e568ed2d47906111b1af57c3bd531e4a502b49d72418634c8d95318e5689d1e49906d0652745e9b2758ea8b5b1e05aca5b7ac795a2d4ff0a597764c6f42b5935adb71af2c6af8b189bb6e57ca507f834b925685694a2f4af33c2ac5e84c8c9a661de6d56b2f657c7961579)
(k 9 16 0x1ba1322be739660cf0e72cc6e591284ad0b3177166e28c799e615790b3057b1e36abb8cf5e5890da82641b47939c1b4d95b41193663c89539cccb0a644b30d91a324c24cd305d9ce30a9d8d932e644b306c94e2be6153b16e7c9f66a8738dd18f5dc70d850c327e3e415a73885132614e7342558624e76bc7f8952cc2f432c59b5e508568156b68ad09fb4e9d89578c6d30a2da1a75b4c297ad0839c4a966af9f66aafe06986d4f91bab5b1e5fcaf0b50c332628469af207f186bc97a6446cd851846446f46d5935e42f667ad65fc6e98532c27e6d56b0c8b6ac98235b55fc2fe528a996f0a13fd913741b5624eb1b564c2843acbd33d7902e5a71aa326a9b66c28678b30cf2ec698c3254d93a46142a656af23a430abd87497f5dc2327dada1422cc7d92208f45c1d6bc9af54c3ad5f15f2fe598cf32dab0ad0ad6bc2b457ccf2843dcd5050ada6bcbfb1201b4d52acbd3ec0eb19e5dccb625791171fe74b1e1f61323559105f9f64a828485132bc84cb0a14a7483aca1052b1ebc87b9661a67493a2fe132c297a1f6326356624a11f2bc8558bd2cc284d55b4d946c1feb586eafe13b1fe758cf5b42bcb18364dd2f26a416e33d891d2da82bccf1d25282bce71fe59ad611b5e4d4af615e15615a7f9ba3556d0ff0508b9179364cc9a92dac48679d2c79833adbd0f71911ba276d4af660daf08d9f62a66582acd32cc7f854c7faf23be15ec797f5b415aa98a9996529ce3220e96d44ec7395abc87f8bfa76b69d62c61fe39c54d8f5b4dd18f0cb54c5b47f95e67b260916a4da8d50cb16e3a21c56dda72a6569990cf15a5b4d5073919354528326e599932cad6d466439cff374364e96e45e42bc65b6a6646a4cc86fdaf6d40b72ed1b332f09a56241f5625792da6a4990950e76d4b683fca70cd65cb692e156679aa176142cb9a93a58f5dd43))
(br 182
(k 9 16 0x2c6326a994a23e54cdd15318557cb31790bc9ce3dd532ac2b459972050ac69f9530f90f90f93ed632ac29e7d8d31f21de3ed634641b25587b9f2464cf1191561b215a8c85f8872ac5c9ce156a98ff2cc2be59b0e2d62d67c93f0d927e2c6d09871633e43e55f72468469cd08f913f2dcc7ac61f6a795613f58caf94f0fb45c5dcef0fb39c8fa32bf9aa32634e1fe6e87fb260ff7258f58c1c91933fd8f04c9fee5ac60a553cb962469c15ae49fe2ee69c2b4ff2ac32c679daa5831eb19660d92accf3545e46edb90679de39d6b0b31867f839af1b7ac78c7b26061aee3ac9931233464cd50778ff5dcc998f0e70c499e34b7a07939c6594a56b920cf3265dd791967684794f1931aa6791721e19e77956a9a860ff0ff61c990ff62461cd906a9ce1d66458b4646a4c48d498933c2fe464b319ed08a18c59ce3fcdd58c31c99963326bc8558559a92a424443cab3643747599362436455af21a72ee64d790a5624ed54c64c54854b120c72941fe559ba0dd39cb30ff3ac730ab0c49566c91907faee685b90a96a5a71a71a76843fd775ec354a9996a5a222e63067b8cf1112e67f8364ff19ee587c9931931ba2fed09fe1a132633d891aa7bb1e3a66445a94231e8f88c8ed3ec33d19392c886796a598cb5cc06cb42b58d4b0a342d587d9f2e99861860eb2cc618d32d433ccb70c72c7c8cf58c0ed2d4c79d6c1abe22e342af823ca186a9425b85698933c61b1e1422d6d88c79aa32628589364364285892f231ea199612e57c0dd30cfb5ac67a3ea7822e4cbda1566a8ed0ad187354ff0bbae63e466d790b316a166d38f736433ce4996e2831cff1562cc6186c99e32d110c322e126444528ed33c3648f9733fd8952c1890bb264f70991b27f8d20a16245c8759321d67c8fe050bc6132e48e49f2e28e48d962488af20b318f32cf70509eeb99112ac2e4ed54d1b)
(br 188
(k 9 14 0x1fe0b914a56836ebb95a18b2b4cf6f4c9b8a34e6dcdd833cad6f432d93625531a71fe19ede85bd895dd630cf8a918b29ee295a0508cd71553312bb86794f1a954c5bc6a42b5c554c54d856f423e2941425d99e335535dc37263c31ee4b12a987398f53d9332c7cad62be2ee50ccf16b0d357ca9a3e23edc833d1f6ac1ab57ceb32c2743683ac691962e450b7a2be678da8612941b4de85b82693a528af99e099274529d66cb120c9a3e33d6b0428ad33d6f1fe2fc5086699eb987b8c718633c69a3e1d6294679961d66244c9b2a983668f865ae6bb8b98725736bcc79d60d96cce19d32e67558557dc546c2ee2ee7f8f90a50931775ccff33d631932c629e67ad652c3e45e8c30c797a23eb585dd6b5cda90f96542e6678bd2942f4ca8a53642cc758cf14a2d6c2996a9863cca85e972759771771b22366794a18619ed39f231eb5867853d6b63c5ad736155f3a414a0d2568cd332d3878ce6b4ed78d3b2662407933256b7ab599e1bd65419ecc99a2957758c34c598b199e39c33585034e66aee364bb19e2cc166bb98939ca504ccc72e66142dcd92946441e4cb30a5eccd0a5654eb03ae7249db4e36ac4bf252832ceb0eb166d398519e668d38d3b92d4b5eaf8cc83c8308309d61e4ad30a13a6cb7a15a61469c2accb1e4cd0326da8d2265c90cb1fe18e778c99d61de618cd1e46bcbb84cb0acc84eceb364a554d11)
(k 9 15 0x23e1aa1aad483749947c0d53ec85a3e1aac78cf1ce7c8364d3186186528cf3a56b008f6a432d992646c8d49d2b7a220b99f217274b9a23e3a2dc85288f9af6c5733524ca360a947c5c8d90889bad487f91104c8d974d8f0889523522549947cb306c9b944416688b52c58598d53e418f5cda90f97e4dc8dc9732e4e95ad5311f35ea587f843d8f1fe5c87d9c31ce1667f9aa1872cd9906c98e1322b4b90b919e1c239c66a320792cc5cb520c316e34cfb3e4d506790f1f6d48d49fe09d71c5e87fae66a4b93a56b0d996660c74860cb71a93fc67b1e16663ccb0ff0d9ad61d2528d49fe618d4b8631ea9852b0633c69a3e0e12fe6a49915a38a6a8e90eb9662fc7f8c719e34d6b0cd0cd2ec7f17e2cc638439767d8b79833ac24ccb09534c3aced1a933db15cd1b033ced6642442ccdd07f3526382a59932c9918b17a23e468c3b326c8d88a9043cd91fe52bd274811ed48a13ad190b30b308f3ac664ff2a4cd4455f))))))
(br 182
(br 210
(br 136
(k 8 13 0x1330b794a1ce598639fec98cf0759935bc50cd39ce18e7f8c796f33d931d6bd8a18c98eb4cd7777c284284b3ade7684c859b6230a1664c922d486786a96116362ce70b0b0a5dcef1d32de16eb38b0b1675a320508cd17ade8408ff156c999e06933cbb94a30e264eb0ff1b560c2cabd96362cb78698b326631d770c59b539c33c639fec98235b5684236bd8bd96f3b46f58714f1ce4ec18b204ad33c7fb26758f2bc85388d0469961a22962ac9b3fc7394a09b1ce34c1b4cb0e72cd771596145e459b264c86997a18650c5859308d08d94e2ccb097ac39193acd9)
(k 9 14 0x58c2b4598c769c1ced8a322c6e4a7e372724b1839cb1a329fb422326e5851191563423dd633e42f634cf919e1f29f8e187b98f365a11427fb166c99eb18ac8ab4fdc9034c59b3e9f9330ef059b8673af68cad62d62d69f8b59f2c386a4b711963ce48ff0d32323ec3ed4f18f58c6d463d6313370cc595661d6b64cd507cb0e1f664cc716a364d30fb58d1911930e6184c84c83eb426c83c8739b28c858ce761cb30c29a668443cf916b64c27e3c8d92cc51c498c32c67d9562321b2528b90b50d90d929519007a3e9b2e49322325c84cb52386326e9ab25999604c9666c93f17b2cce4b8668c7f04fcb5b865984fcf962cab1c9342b1823e4c8bd0ab294b3365c91f213b3ed5964c63c36431cfb059a76758bba3e1f63ad8b5bc17a47cb311f6c45a85998e3ad3f4641196acdc9c92cac5b0e5bac21c95bc63c9336458499364a50b71fed484eca55e42f6b08ff5642dcc18584ff2b29d9d62c2354bc857ab267b261722b2e28565c91566a8c5857ab20ab354d933c5e45c9c9179193565c51b275b7a2b22f65942b54b3fc3fdb5187354372a5b16352b78c987f8d4ade5586c98f352c3ac2bb814b39cb79561225c95a1722b464d8705bade55ac20d59b2c38ab0bd2e461c594b930c2dc6cade4c8b790f0fb21e47dc91ee61cd53e5430f909761c27e638ed09317b2dc60cbb9868f859861af64fc3e5b15940f92dd7b0fec78508f90c717e18e5095664cd93ec6585699e0cf1aaac8d49a127ebd97717b64d5959430d1f16116314267993364594e2af20fa284993fc2d41fc5a96e2fc5dccb09b36447c2acd916132ca506a9425e4a199e1636c4196ac8bd58423c7f93210a11e4c84c9612dcd92ccf716f15f28e0ad5bd590992f456461cbd585ab15f1a328664d4f0b31872f5612fec78724992be326b08b097f61cd90d918f5845ec60d8727e56864d876c5653ad1b))
(k 9 17 0x3741f57f2cc99364172599850d91f2c98fe1f23645c82f4f907397a3e4264dd3658b2ac3647c97f0f90933ac598d59bac5b0e16b2cc1b2598c59d618b2ccfb5bc39d870599ce3ed6346432658cc38ab3745ecc3ac21ce54cc38d482b5191e4264d930eb083924cac2bf839d6319354c232c9985584b92cc58d8932c60c186bd9f25dcc9869a7e2be5987242acf90fb2ce8cb423fd6313f0b728e5583658b0c29ce3fcb361c51c2e6a3a7e64c614b70b7a8e30a739668c8132e48599566c848972d08498b70fb46434d873e5610d0ac6c483fd930d09b2678284d94fc3ecf90bf0870fb58c39cb34fc2345987933c2c6879f25583ec4fce767c1f659af61f639d634643fc7c8b98b097f39cb296658d875acd506c9fe19e62c5c8b19876a46c8b30b32c6c4b7a2de6a4c48e48ab2cc2cd875dc3ac6f4b31567147f858cd9312678678cb3b5930b78d92c25b8408ab2d64c8c48d93fcdd0b92c258c51d6f05bc992dc23c5fcb762d873e5430b998b584af9830ff28e5996505b8b32d67b8c19d6306af8ff057cb33e447db959587065a8e5e8b719633c618e216e284870a3ac254cb307596e3ec59abe1b21b25bb1614f2bee4859a8e0fe5b87d956d08a99653b457c2856506196a8f8d93fd6f1653060c353ca198b7445dcc196b5845ac3fd651c351cb35ec684b58bd9730c71f22ccd93ec658b599e17264c284d9050b4232ec98c9966b99feb1a36232232d08a9b260bd264dd08d8a799e3757b0dd11b3ad8716c08f3ac3ad870af9a66795216f6a4990dd15f2ce75a3264c870af8ff61cb29930bd54cb30b998e0a9316de86cb1267859d890ff2cda1061ce71a93fc99312464dd58d11))
(br 194
(br 216
(k 9 14 0xb398b061a367c846cf9384c4830cb919516f53c625531a4e909f97b30eb596f16b59c6647cacade8245111f21f2349890afa3616657cb70912c2ca86946431e51c693a4244eb5ecfb1663dc2656546c658409870d212e12ec38c2749723265bc5ad670c9b16445532cade81243094213f184175192656f1562f6d99890f93545ad190d90fb0f746d1958488922061a9e54ce91a5cd2f411b222559615bc2e42ccd6ac2bd9a9332236236584b961c5ec684c5b0e23eaf8bd8ab16b61cd50fb0eb46cad06a88f96e2b57b30eb09f223e284af8244bd0910712f4b75845acb09aa2a61a72cc8f8bd584cb0eb4451933464cb983fd3318b23ec9ad61fe196b58e9222b78b791b22211f5bd6b53c2deb5aca1528db523e44459911146463c7f91116ec48bd8bda36bf8352488cd46d6b0cd32c0ff61c5edb36a4e957c2c46b4990d917a488e90b719666ac26e80cb19e30c5ea3219e11e759521961d6619728d8d48cd0509d61d648a32122c4a22af8b7831e549d68896b54ced)
(k 9 15 0x2a6266ac8564a116b24c6591f46cc4854a222be2ca57caca2216f2f6355652a623e2ed5f1591532a51146c21ec38598d9ab20ff6cd5f5ed6b2c2668354b58b78489d51728c88cb72b099a19a88b9a132312af82cd5304c966af9b20c7264a12ca1895ec2be4caca5bc2cd6b2ce0b31a64caa62f6aca221a61a65985488f9651a64ca365682cce70599326c8aca22b080af294b796b2642be52952598312529b22a5670a52841564c87f069956b383ad112855932cdd0a50eb14a24432cb92b210ec4a360c712232d530c714aaf81793ad5f1e4284a933428559444ed0b795f15f3651b0910d0bb2624bc9723b25e4e158419631d5f0d398957cb7852ad66c8e8ac2748bc8bc8f20e67487484ec7958465972092708509b959cbcb260f288874b125bc2f66dc99ab238e0d28f98f53cc3ad6de85c9112445ad992b430eaf9591112d61aa46cc48ac9932d674b662be5ad8718417230ac2161232156c496e0ef464aca22488b38c4abe236ac8af9592dc3a56b19311e12634c5996e081294e958446c749592642e4489aa1d616f3aca537a56511364bd1610bc95a8f82f2665b3048ade8c987584b715f0b35ac2e43cac2658584f90f924457cb0b322ce57cb08f22c28c8b5ab26a861c205995e418e48879332aca226682843acb946c53caf8bd8912662855944423e99863d592de57d1b04cd592be3c999444ad3b5a5))
(br 210
(k 8 14 0x32ec19772f6ac88c8f92b28d99315916f1191f2bd8b9705430c597b46c38275a86cc8b39990b3ab27c9cd16f2f65dccc8f97056b01a4811632f63ac79444c38408b90928d888b260eb46ca1b32bc83543886a972da8286185b5382ac9792b41721f4d5364354568184b95848c8b08b95e42e4d486126415a7c8a18ad464910b90a19616a4f96c41aa5847d365cd2f42364c8bd8a194b3acc888cb7216f33c33d1b3e4286c885add964c7cb323666bc0d23ad116f47caf25681f2316cab321f25c87cb720cf64c7c8b79d68c95a5e5616b43e43725cac25e409b244d52f20913e5a911b0913545ec1fc55b525e5612e5cd19919117b50d590b95843ba679613321d60f23ac816f430e75972bc85bcfb05fa3650cb0af6083316a1a1e36650c61d1b3acf92b4cd055a8612a8d8245a9095142aca220fa19e708910b7a9e222b399156423644475b7abc95a27e186759726c4ed)
(k 9 15 0x3b5912e42362d65846a972e68b0932172172de99a0b198e8896f03e8921635acbdbba8d839ab796b2f62d6b1a365485b98f584dd1bd00c7aee67a86e6b7a549dad48b09cd1ad0fa32a488a1b7a6e9b20bd5ac7342b4e6afe6681c45c97a32a334dd0d6b2a56ac20fa2f6668bd83f97ae681f4bd6b45ec6cc24d873ac6795a1863dc1ee3e96e33c699ba8d8e68da9cd2f458cb795a2f65bcdd50cf90d51c13161f2a187caf2152b595a1528883ac19e43d431d6da8738cf0a943cb31d6a1b821f2bc82cd7711933c464eb1c15642cc7586799a54a222ce62c19ebdaf2b595ade8758738ac8f6854b7a3e81f4a96d4cf05b8c31f4eb444444da996070443d791d63eb7a88819ec9bda1d6dea36569da222119244668584993842e58f5842f6b0b662964651111950c46ced0c5a36c39d61433adbd0488759c28c83cb7a6782f2a191b30c6682c6a1922679f256b5a1950b72365ac39c75a22d493215a7c8345111432b51917b1fe152316334d490a23e4ca361fe33c6d4d4abe50db10b1b4e34ebd8438bd96615633d6364c2ac9b8eb60c69cc9b0e888d89a91a95ed6b7743648c8e0832d6b23654b620cb94288b5211a335d91592b5bd37599)))))
(br 108
(br 198
(br 176
(br 110
(k 9 19 0x1f268431c294565852042fe5bcb766426c6689114a2643346927c4ec950e71e67c98a16b2c69f8408cb236c78daafe09974c204cb1e6b79662d61d616e73b1e53cb7a861862864c87f98f28c27c5796f3cc1fe8d983294fb0b5ab20cf60cb7985294e91192da6bc6bc7993b56466846c2acf71ec13e4086919a1fe29c913cc204cb3141667989f17a2ac5b4ac9327d82acd10ab166668ac8679a25e866ad6a18da8bd3a46d05296d2dc668222409ce1027598a0c53aca30812cc34d1b0e705b9ced7a861467d8cb042c952945e85e8b194a5b9d25d8798c1ba25ac57c34cc195f2dd590ff58c18f2c65b9f2b68204e70c185526c52ac64089d039ac64c96e16e2c67fa3634c32a8c84dcb715e27e4f9fe7984a8f928c0a73fc3ccb196e408b198e0f31a49f32cc511719e13a888488ca96d19a4096b12a79839c8db6a5287993210210a4c807358d5932a464810aa4e84094a5b84282bd5919a1023493a294cb2cc0d25e85eb1236a38e39ee89ab3420ff254d5bc2c2ab219e2ec4087397a1cec294a74833da11636bc32c798e772c2b2688bb2d61ce5292a392408528cab124646d5592f461cb187f8e772c60d950cd2de655af0b1b5e72ca56654305197a2ec30aac8af0bb294e90a51fe8d85ad1b11b3fcab057ada36a488cd1fe799f6df81a4b685b99a7c839cf92943a4294b761415617b5b5a119a7c87cb661f2528b1ad704812e529a26b4b68cd7246b4689fe2226542363cdd16145e8cd16e8c85b82be5b9d63ec27cf319e10254cb189f3fccd13f16f595956658b)
(br 102
(k 9 15 0x5c467863b0a2169f85290b1125981ec4799e14a2ac6896e1bf1855c5830c28b733c33c244b72ad6b18554cb302d481166c998532c6a9ee33211abc89b0d1068b565e86acc39a240840b320d21b3665ab1ab23ebc88fb22c28d685e9a22042dd851792d5af0890f735668b2659826cbd30a11a23644ae21852cd990693325c99e17216616d2cc970b36745316a23e2e225cb33444dcc54fcf306a9261fe558639e617e1266a86a8664d513a2458530c354ab1460932bcf32cc1a130cd509fb4e7989f9fe4b830d1b0c73fca53ec21ea995f1e607f244428a509fa7629c528f2224b7027469112b881e4971b4c3022b3209d29c4785d83c88a1a40d2478da598b28ff1834658b07917227432c29c6929579614294724790d2316448c293a0690d579172b893e065ae216d5c4bf16d2cc14a5b98a2d5c92f219e1342f65ccc38a6fe830e5cc532dcc50c55c427c44b3acc8598ce8b318a3ed593f25e58520450c7d8c1b3a2ec26c538619f6e489704458561d792f4eb0ce9122042242244097e7d84492e3dc2ac30d5f10a1e48f3060f24e859902758bcad642c26c8f87b91e29c224b31566796e1123ec759462d663c5c55f1ee1ee63cab13e13622457cc785a8895acb314e678599830ab2e2678c32dc63c20c2cc6309f30d5f0cf14e2fd533ad1b09d02d46312e59902234664675590c28b5b3a3189716b5b4b32241024f88f12e19d2244696e688c53ccf9)
(br 94
(br 124
(k 7 11 0x12a5b45ec7b94a36a294690529eeb585ad6d3cc5acd503094a5b4b70c504485da36d098f5b4176ce85d94a33a0b339ca562cb70c592eca82ac59ada254d58241ee528f35e43cc29c5b94a234428490d523e1ee478fb1832d6ce83f8af3ecda8d32ac4a87d9bf34acea362de5ec7856b0da674694d53cc890cf02bc8d9ab255a513a799631a559)
(br 201
(k 9 17 0x5c46d47f462b427d40b20973146d75457af658cb796b0973dda518907bade31e72d6b6943a46d6d4a508d94a0f7294b75c46c4b887b8e718e528d21263622d6d29020fb3a4a561436a18ad287b92a52985245f90811191265e5850d50812f274b1e23236663d792dc3a475a22232d08c29120cf3ac739a50694af39c679d20a78b558ce71d634a7b96e528798b706abaa18ada98b0c534231ebf97b6943547992a17b63d9d724917441aa695890c4b4a528624a531eb886d450ca56cc2c6d996e14ac7875a22bc86b4d09664fc6d4894659503ed8f4fc3dc798e72cc396b59a70d5346695a10d5059ac67b86a9f6c7b9216e444b5b0a2d614a37e69cd2ad616ec7b92b88368c7ae2c4ada0ce94aea862b6a1d16dd850344895bc3ac678185d539ca507db1e1f6b7ada1eebd86ad4f61433cc2ad6d28392b68b6bfad29d56842cc9f8d31ce3dc614ce8e71567d82c63092a679aa3fa1a63dc4eceb19e3cdd50976942cc77ce4b4ab687588b9f63cc694ab6142cc798cf1d2226758558f33edb51b559)
(k 9 16 0x3ccaf1461e64d85189516d2d64d846cfb0b93dc254f30f35b4b368413e8d85ad593a426c578b93cd3f0b90b35643ece91595e58507994e68439d631ee0e72865acd51462c6748b59e66783a49f19e39c799d60cf30a7494329435434c599ce166859111462d67982de5ecf32bc8d14e9f85c8cf0b90e768433cc29226a87d8679d227e3541cd8539d591171130592cc5d9ce529110afa221ec519d618739c678eb50c2bc6ccf717b11a9f83553f684f37545f057d593cc0d6579ee17224469559091172112ac8b8966e187b8916b45d9d61d2464674f7039c798f726d5909b5b4564204972321ee4288c93a5c84c96d0f33164b922598af96f18773c61cd9913694245ad1ad62c244bb3ada10599ee3aca504696b61c6ac53d8f2d6bc9190f31ee4485adf918f5e49d11b15e34cbd8d9a9e166b58b5983356ceab22b21127b8eb5b433c314ce8ab564fc8b324417620cd58b339c758c19ee52b0a0bb58c5cd5f0e72e21ace76ac539660b339cd307f23e14a5dad633a678b18b31d6748748ce8e957d131631aa6cc315710d32c62cd6b3dc166172698a539d0b0b90c49725b5bf3cd3f2dc18b2dc355851f65982bd1917f0af2fe59b56798b79ee1ee528738a194e3dc5f87b96e0d2699d61631a617e29cf71592d6739aa3562ec29cf72dc444eb1891b3234f34fd3b)))
(br 70
(k 9 15 0x3ec5b97218b3f2356bc9992e4f319924416e74ab221e5644a84a8da3425b44884a88cb425c823cb96142d45788c97230abcb267981a64b92a18f615711862fc05f2e414cc98898beac8bda1e5ac952bc614b73a4cf05c9a630a13b2bd990970ccae25c96e0b92dc57b127988f83424a8c9b0a5c4b93a4cf0a309f34c578bb05c49f2e4559e67d8678ff3853f17911914e07929cf30cf25cb904b8a72e42a8912dc2b2c296a30a3cc9d0358bf114614748cb0cb29c564b72745d87496a11220c3a53f3162be0b76cd7913f20c7d8b8847a32c5b0a18b46461587684b927ceb02545326c418c315e7487491e0af3a4a316e6785e5850792dc2f23143065b9d2c290213e1025bae22760891e4b718acc9d613e05ad877e4e90e95e5850409d2d78c28eb68418a2362bce96143a5711a2c9844864c9f164e132c2ecfb2943162bc899173542b26a98a5e42da5647097e1a657826cd50e62bcbb3ec08f46c9b16b1aa7086a95e678629d619e314f30798aa0aa7596e14e0792dceb294f9)
(br 78
(k 9 17 0x1c2355590e724c32c5b9530a539c79832ca516ed98658d30a52dc858598b739d8f0659cd2956b5c432a4a8e111931414f3ecc5316384c494ad682b2798d504b8cb314276798d52559933a18ad6966d086a84f8578b539ce908f93b17b695593cc2e4638812dc04524cf31ce30c1ce2299905d464b70cb1aacc85ba366acf31a61aa694e70b71727bab21ce1ceac8d593b2d6276ac9e6348738ac9e61ce3cd19244b30790c39712cc61c7e50f32ce918e2f23145c5f90b71962f8933dc3a4fb29416e56423e2dcc7a367e4d5af23541a65bb32598ac979332224cb385850628da0cb24c0e132c6d30c4c8f30c5853114b766463c4981e4b7295710e716e2f22dca50b96642dce11ab1836749dab2c2834233ac296e0c517ec29ceac99502c8412dca52046645c436b6a2be62cccb3a07f735a10ac9e62fc62cce84caf25b8708ceab219d30ca532c564529f93a58527ceb0ab13e3dc3a4e703d972798af87d8d327c31c598e90b534ce7216166798af8e709f42c6fcb89e65c8be06a96a16a74835585264e71bf3567982ccf30a52e45fa16c982045f8559f639c3ecb335427ceb0b509f095354b31c9314f34ec3ac384d31263cc628858f30e11bc4c8448ac98b614a7044b162b2384fc8acba262d850c5912b888a3664ecc591321614a738f7164b301bcb3136738c597142c2e4f331c11f1d2c29b518aac82a8c5294ca9025ba7e12618652a090d314a0d262bf20aa798d502cbf2314ca96e16e30a47c5ad9d22434a449e602bc691a51e4c33cc9504096e1e60da6948f1463498a1126aab216e13e0f209a614b598b224b70fb354b303b9321a4c5384f9)
(k 7 10 0x9f8fb294cb3a264cc8852b9214ac49660fb29431ec98b73ac6253f5c43162660904b902264c50f70cec125b94a354f909f96a23e1566a9f20f33e4c5030cf93128d91119652819f3ccb564c9f81893dc8fb266594a16a7cae236819f784c89a12ad5914a3e44fc2d679879ab25a89113b3143dca51b585))))))
(br 178
(br 136
(k 7 9 0xc299a5a8cd6742a4cca8662c15e4dccd314332614cd0da5985c8f498a1b46a9ce38227e7f95264c9f2865c91a2b25a8b316d08f1665658533a669d62b204fb1650c5992266864c5b90218639c7992262831c9119926e5bd59264dd)
(br 106
(k 8 11 0x1f6ac919614c38369e90245592ac8cb0a2e8b19872b263c30c3cc9116b31ec38ba7c83ccc78ba50d710c733a0b3142ce90210213f112f4ae2b68368f21b47f976409f61b4b321e3fd6b1733dc0f25986d15913e449e6c2879815429cfb22448b0a1222e2674895b4f93341b44a93f13e6193f13f13e5d84fd632fc17e668a19724b9f632e6142dd3f3dc27e2545b26e79850c7f92a5acc282859d2e21724a9ee12a7999e468674952e21592ccf49664fc4fcb1ab2bf82d4564992cd4339c4d8995b4b58b592218aac89f96b17f2cc67462ab22b2264bb8cf50ce734c5fc5c87c93e5d99746c0de8dad61662e2b68f912e2be63d9d58c0e72e57f0b933ab58b599a9f9f61597a4ac9f6314e0afe2ee3e48db3a19d3142acfb09533ce0ad619ea19ee05b24c1f2d2ad62da1f2628ceb4aac86eda12d62feac99d4dc11e2a8950b92142b23393f224b33ccbd)
(k 9 15 0x1b932630aac8b6ad67985b8614a116eb685acd098f5b4f90eb0b72f48d46c1bacc87a4bf96e27e19a7c8cf5ac5ada70cd1e57a46156b4dc174ff3327983acf31fe668bd7a5e91fe669f60af9fee8ba66f58501666698a27eccb0af28385852642ec614a11325c5cd1e90a13e47d8c296b2cc1665d9a52f47a5715b419a03fd85204c52daf48ba1048ba7c97a3d26e857ccd132ccb828db6216d0c1ada2daf286e895645e90668669976cc6bcd9b226e81fe63d7765cd7bcaccb62a18334f71932c67f815e6e8bd39c334fb06285b8cb2a44a9ba19619e3ac6e9bd6644a85b9a24685484f8856646899a7fa860cd66427e214b599a2f4c719727e57c50cb593f316dd88534a7f86ac60ccd4fc335994dc5ac665772fe3321855dcb59fe508508254a13745ea6e695593cc332468b68b8b263e46dcd0ab25e85b4ff18f2b22f4142ac96e7585a8bd12a2da7c9863a25644a8d212a2f42b25e9f22dc9117415f7a58515f664332798509d64f87587fa7e0b71e65987993e44ae217e5e81e64fabe7c87a4810eb16637462c816645e8f92141563cc4484098ac29991f21f242ab2668684bd13f5b42344a8bd3dc33ce116d3e45b4dd0508851ee598cc8664a13dccf17117a448cc9ba0bf224f93344946d9d)))
(br 172
(br 206
(br 181
(k 9 16 0x14a3cc6a8cf64c6f4dd0dd04fc9d224264dd1771ba669660ab3fc32dbd1e62865b8cf0e72361427983ec46b226a8c54fc3cc5089d6f4ff19e34c3dc6791a2648e90a2343cc9d0fb33434ccb77432cc55dc810e71e64fc67833cf31326e8bba1e4ab322360af9664e8df8edb8a15ede902f485986286a95e15e468d32044fcdd6e43fc63869c698f7204599aa26e63c0927b9668db4213a684950334f318c888cb95f0cb966f49aa1423744689d12a2484ddbd37626e79da33fc17f70cb332c87b32c282acfb1ce17716d684b335435439d6315e46ccf0fb1ce33cbb0bb1ce3cd3f0bba3619e0732ac89354f718f11b5dda509d1a63e27a4264f48c508d122e69aadc86a8d3a361aa4dcf768487b0a5e87f91b0f737a1ee8d82c6264ff3759927e5b8224ff1531fe7b93f334878df8dfa3631ed2b266883dcd381e69f8f75b45795f1636941027b98ae484dcd3b420a1234af2bec89aa1aaa982743ec5791a57c629aacc86a85fcd30ab3ecaf84dc4e8ba6194e2be3ccc791f2dc2ac34cc316e5f85e9a115e14eaf99e15637e5f99f1b7342678df95e15e5dd8f0bf5fcf746cf9)
(br 177
(k 8 11 0x1567c9863dc7f8429370f960ccf0e744415f3e4c987c87c9eebba36bc87b97932c46c3dc7d89564444457cf95dc2f5893540af33dd5193057a2645c6199e3067d90f2f4e907b846caf3ec15e6a9ce0d539ccf5dc3aa102345995dc33c953fd430dd22246c3448ebd26a8d345cbb9ee39c6e8c72f41ce5e8d14fc1ce4e8e188d9a12ec6a97a0bd3553f0c9a3668baa3967da22738e11ee32d770ff1ee8d86984a9126a83dcd54fd990d08c52be6a8b73e57f)
(k 9 17 0x6791a3fc236678798cd879b668d87493a1d346cd361434c799f2af867b2650c6f419e294951a22f5931933ac0cf63d1b0a13cd85063db746c629f2a98c987487498e32c274639e60953ccff0dd34c166c2844cc31e67c9aa1e644c3cdc30f360c13e60dbf3ad1b57c6cd4327ebf83268da9637ea985fcff14b46c64c6eaa6688759a111b3455f11b1e69f8af86aaa619b31eaf93f19f31ec18afafe8d9f2b68d58c30275d539c39d9960c6ccd30e744cc98699933dc64c6ccd30d33dcf91851852844fcea8d13fc3e5b50a1204cd166d3b0a19a5e83153f3e4d504799773c614eab56062942c28d58c29466aa7e9b86a87b9420ff2849d1a6a987c8cd04e90a16627427cc317430c5599a508314c493a166669aacc9e6113153332cb9e634a689961bf6641323fd99374758cc9a53cc345d5199062ba26eb0a1e65ea220c72f46ad8537a1a517637a6a97a614af06ab0a6983549d0eb0e5a6e5d8799aa5e8cd8ff6153f3a46945099917a05b9d6598f73061f6c987baa6528af89bb0619ea98bf9a65d847c679e634cf187db2619b3cc63b069f8166694509d62f429cd31965b86dcbd05e8f919646b4257ccf13f19e63a2630619327cd31862dc638cf1fe34a798cb04f96632c5b8cf3dcd146c3a2d29531761e639cd506695e1ce3ecbb1832dc334c50e71561422ac6697609f6ccb711437445c7b8eb274274a116e10266966cc87d82bcdd0fb1cedf89d664c992a0d294a5e999046cbd3ec759760d32a65e811599274e77543dc3dcff19346c3fd990ff334d150d77)))
(br 74
(k 8 12 0x1662742e4614dd3cc2751b0cc9f61867f864cd319e2ee64cfb46c64c3ed1b5e453cbc86e94279b123122861f2b5b463cd891c21665e8709f21f246afe0799f2bf9430f95ad970fb17750c27ec4a9e1f2112c48bd0fb1f246afeda87d86284e9c2bf85097f3cc71439c34cf921ef09995ac276e8862ad6c9b0a1f2384738618d319e46943644d50b9057af2de85e4af64c2bcc31a63224e842d9104995ebc8d305799e618c8a7e5dcbc93e3549d0d52ee1ce27d3f14abfbaa19e42c7d8ff1861931427985c8b5166284c99ce3549d6145bc3fc9b95e274142bf8c99fe54d853746d45dd791791761cc9b9762fe5989baf27386e8cf31dbf1b51aa2f2d2b262f61e6bf863ad654c64d1b6142ed0f2f4e9)
(br 85
(k 8 16 0x8d8810dd39a2d6dab321661eec28bb18631c3dcb31963fc69b0a08d6159946c5dceaa861f62866e91b34428440864cdd0b71425ac1b593715850cc9ba689e64c84c8cb1432dc2cc6847557735e2eedaa86cc84699946c3268d8b72f479b1234239a6d4264b318a3683147dafe13e2dac99e618ab58b58739c20da7d89f89f2fe2d68f9e659b0a17f1976d4c2aee0fb6d434c8d4fc50c7dada31439c7d9665e87d8f30fb5b46443cc7db0a23eb6ad616b2da449661663ec2cd6d5fc15e469421b529e614790792345098a7c9aa16b644b68b5b0a2f24e82f6a1b3233c375630579bac993f13f614ff05b9ba5e4d28bd96b614695933cd11)
(k 9 15 0x6d48782cd7964c6d57f0e950c3ad1b0bcb267987b8c993219e3265b58946c2c66ea2217a3142cccd3ccd10bf8e96d42f5790bf9d250dcd18aea8f91632d6222066b32bb97b50d9729e0c51ba2ee5dc9d6241b4889320c51b4d573599111132688e69f2bf88d87d8a118a2ccd50996256d04c9a23e488af20dd1b52f58922234b9207da361027993f3441b450db50f323650d916642cc8d9f207fa361ba658629e66883cd7f236322a1b322da5e8e29a332613723664dc53cc71463ad6c29323320dd6645c95350c1b424c7d96d3451b0bf96d46cbd0bc97a1bacc9e6c4843c57cbb9d65e44fce717916e7997a32636ab58af96b2ee8db0a7481d6bf86fc9d0da2359118a1661e66684c8a19025b9bacc85b8b69ce19a799a23562d69f91b16b66446d536142f2758d28d2ada799852f5111fc2363a43a5b514f6942ee64da519334a3ace95e43ac54d7922246c50c3ace90bc9d688b6adf88d9760c55dc3153f354bd024c7db122651b18932c888bb9e6688166bb8dd50c5ecb58da8daa2213a58c599aabb8b588898e6eb22cc88d8cb9b51cd08d10262afe0a113591354f90285373cc5e4af8d30b73dc234fb1e68d8bf95f0699135fd770fb64c1ce9f8f90c33ed6b0a118e142578cb11f29c4ec274f9314f3079a7e0de6f4cc8e71f634d6b0f32d6c9823ebb9e65ec2be7991f5ac708fb46cb33544fc5e82264e93f69c4fd6b31c5ac5fdc334e64c39cb58f34fcd509f15f3ac31c274a113e79a360d78c75e4cbb26a99d227e236af8bcaa61a64fce92d61a66e864cc739c2d65dcbd3cd11615b3))))
(br 182
(br 169
(k 7 10 0x39d8f1fe1fe18a658344ff264f701ec6299617e4c9eeb5839cd32c62d63e4c79ee6a8c98bc9fe798678598f67bad63ac67c2656b16b35467c2fc93674f90599793acb88a17145c58933a7b94a32e32ec984c99d5e4615bb19d1aa5c4cd2c67f875869b2638a7b87b9f2c7a361ce06d64cd31e623634ceb0dd58d11)
(k 9 17 0x5a8c3afe2fe7d8c399d3e4d50354af614c487d8b72d69f97f0ff0c70af355a10c70d52cd3f674f318715e1ba34c3cc75b0e19d30ec5966f4869cb31aac497944432c898798fb18f18f3544c9f20eb392d28d89f25b83ed7334a3d27994217817a678c18932dc284e198327ceb1833366ac615a53cc3aed896b06996ece8ceb1e7c8b606694e7586a8a519a1f2b98e99427d87596e27e232d09110af5ac5b9e6598d58f919d3ad7946c5bcc78cf0d11467f86782cda10fb1ee7cafe3fcd50879562fcf713f1867d8b30b8966738674879f22f4674f733cd50bd31c354ff5ac4fc33a314d51667b8689ba1a60c55fcf73e4b718f0dd0d11ba679fe354cb0bd0b30ff17a6e86899e19eb8b3a17e33c7b9f21ee3fc990f72be1f2c78ff1f62ccd50d12e2c4a360a51a2d08689ba31268cf4873b1ec9a22b1819e3acb950c42cc486889fb62055a7ed8885b12d0ade19e639e61f22e258cb70c73262dd8919b22e342af96b31234a5b8c48cb63c9946c17158d3f0b1ae263ccf0ab31e2c62c611261ad63cd713e4d553c0b3316798c997f69dc51851f234a354ce83553f1ee599e6d08152678c70a111e578b887bb86d28ce993344625793ccb19fe0933cc1a2799fe6585298b0659ee0bc9ee65b260d15dcaf2c67f82acb91ab0992a42c6c49a27fb421666aa860cf3dc1713dca507995f2cd857142944c9f232634a2ccf31171e62accd09f0b315e799f21f2698cb0ce9e632ccf0598cb2945fcd13dda10cf1730cf3cc5b2f258c66cbb9a70cb33e2ac47da75c433a638cb19e624d164cff46c58c6fc372bbb4a5e42bcc9966798598bc8d3b12c98c3859b12326bcaee3266e9ce30e3fceb4454b))
(br 184
(br 181
(k 8 12 0xcb2a6c987390f16e16ec99d22be1c357d9d15f0f3334d50bf30e6f4e90bf1635bc6f51f19167cc7b26599422dc798d50af0a9734b914a30d633a42c64a9c20b72948797a0f767453cf333457c3a54f6141d2644bcac661432eb1b3ac999e0c31e62dc5d0e699a2c657d9d21416eaf8af99a09d384dca9e1c2b18b1b7a6a9f20b31d23cdc70d364419a474d51d2385730a30c78fb354d3046b6a3542bd913cc28c19e3cc8d61434c2bcf3644e953c3cc3327999a67d9d0fb1e56743926e4e962c6747d8e49b93a59158d3f)
(k 9 19 0xd88d50ff1a61fe9f8d507598a2146ab3227e1fecc89f98e27416ecc90a11a224d533419acb9b92f2142ccaa631630a18b664cd57d4b674a7830d5f0cb23a14a67435ef48bf1fed593a23a698bb873b661ce5284a99e11a34e33c5b8cb294295b3734254d98528b716f45c7db9ac898f0a519633cc88678a5734ff0d7b2260d9d58c35658d8b0b1ba2bca96c99d21af5e4655730b9aee2ee3fd790c78ff5dd9d0ff16e9f8b986e5a72debcb26b194b09f8da96e8e9953cc2f2ca8f354c16e63dbd1e639a16e234f34fc75a9ec48c78b70e93fc63c2bcff0639f63dc7494a1fe6183fd790b99eece96ebb862cd533a2545ccbc9af0ff6746bd8f3dc2e47f9d267863d9d3e43561af71465ae6e687c8e285bb623e58b6d43acbbaf213f35591019ae2ae66a86ab1ec28d597731e35e5dd7362409d2e430d1d284172295732f263d853a42dc284e909327c5e94e1267d8bb9861f632ca51631867f8cf08904fc9f2cc42bd233cbc9e6668669f20cf2247584e9796145e4f9095166529c21a605b94e0a71429f92675b660b362c2dc3225992629db33cc3ad8f08516a334ff19f1fe52a3aceabe1d63a4c482cc8e9ee0e9614eb23e57c14a1ee59a3a23a75b3ad98ce8cf1791852e4a10a564c274f90538f3106ce99ae286c4cd11d64c58cbc85e4cd13aafb3a7faa63121af6246251f0f7354b708fa7e30a3726a9f2d98c48748f7362d78d88d39d2c293f0d53e427c749893ad8f53d1b07394a64c43db30cd33c62c3ad1d177326629fe1893fc16ed398f39c15633ac7a2e3dc738d79fe6787f87f98634c354f71af1fe5b86a9ce1fe67aeeb18c78b198f1d2de8c188db1e294eb53d43))
(br 188
(k 9 14 0xc28a53121966142f426e5e9d2678f95ad4f0f7042bca758f28950a50a13ac7c9328d8c985094a236295770a51d65099346d853a430a708eb1f2177285431d2ce8bb8cf1d6326748678eb46d890749d633cc49e60cd3acc28528eb5bd1119318e39c2f463c5fb260bf64d8519d30a50863c5f8853dccd2cc3cc33a668668da8d8cb1d267879879b3a264f95ad531d514a2dc5e854cb596616e1fe6594ac9839c3fda329432e295b31bf3fdd51fd02546894a7f88d87f9d232db3755776242d6a982dc37e7f83fdbf744a575437ea1b321b3664665bf5ad776743127f8bb84696e095234ff0ff674e90c48e919d254ff46c384748bd19a332bb8ceb26b599e15e17e629f217739c67a22b187485b8c48c492a67a3611b63da711b3563a57f05e859b3275a2208899ad98e12c6ce867c284cd2d67987d8f30fb294678eb46c46c11a8eb3a43ce916b1a717ae8867427d1b3acc399a88b0a1ab2fee09850eb0bb3fc2ec674fb1d219a7587499e528b746c13e2742046149f3345e9d60b93acd308999a678314a539d1106fcd16746647f8b7714c48468bd44444c27c4b9a2669853cd770294fb1e6668e13e55f)
(k 9 16 0x1867d8cb5ac16b71de91832d6dc9e6d8833cc78669f209327426ee39f2d9819a9bb66dc8955ac23e66c65ad6bd85bdb931ebf9aa1e918b0957a5f51f923662db30c5b66dcad674a9e1b91971323558f46c6e4e9033c9319f19e47cd7b3a1d2674a509d3fc24c4759d362c7a36b98668668f362c19961cc55bd110668e96c431421623e5998ad98ce8f31d23551d0d993a1fec3b16f488f9116441ee61cc50659ee46c69b661c24c9bd1b362db9073cbf61c6c44cb720e721632db30d52de55a3e0b3335110c397e26e7f91f6743550f6656b54c19a6a85d9131a75ec43cd33a43842344e8b9a3a7484a9aa8d82d64fc27ee8867dc53359d174f318b2fe16b73c6cd3f16b61cb90c3859b66b5a3a23ace9d20fb3626691d0a50b9284294dfa3a748c19d733e2d660dbf0a70a73343eca56859d71cb323e2ec13e9b8a5966c587092a366c7b620b36c41c2d892a5085291d3a45d46c13f235b308d9d611a7999a382c38538890a9191204cd12217a52823631cbb316528539226e88f8694a53a4c582ed831b175d9d235d1445e90166758619f6668334fb09f3adb11c28d8ce8ce8b946cf302cd6b3ec7385996b23a7997f35463c17a5c9661222346e82ed9d316758e7745114643843ecd08ff0f90fb2cd6b35423a23ace8e1174112669aa11a19e668ce96e294174142ce96e294b30ff1f66aba223a2cc5293217333a758fb4dd1b0c58d523418b0a11749d0b72359d0ceba2d883fdd13549118b19d1720f262b621b36c46fd9d26413b2cd6b33a6aa3a1876c46a99a7985985c8ce9d60a91027599a1321ce529ba19a294b3745116655f)))))))
(br 210
(br 142
(k 9 15 0x58c4ed7738ae48f497707997ad090a2d63821e668aeece8c9879867b262ee7b97a6a84096f236758758e716b16b58ccb0738739a2a1b120d16251b0b795f624f30214f308546d5f7141242c657ca56645eb3a29e332b1839c5eac62c6cc879abebb861c0b7204599e6ccabe2f4b79d64c80da758bd1875dd5f2ce2ee33a67867b5ab19d2bc87f88d87b99622e1aa7396622e294e958c19631cff1aa3cd670ce9fe59c3927986896e2fe738c48e91aa294ff57c3fc3fce719d46c14a7f87f93739ce958d7708529ebd99d57d1b32658c3cd432dc6a87387b94f46d8f058cbd2dc4dca53a446c286c48d51d2b18b696752cff33c2fe17f3a45dd9d46c5dcd7b12af9673ad7116f1e61a661cc997b3a4b386aada5ac354674f3031cf3236236748799aaceaf62e2b787f8d98ff3cc3a56b1d346d8757c18968453d711893fcf32360f31873fd673a41ce3cccc9aa3a48dabe3261aa8dadaa5b0a33a354644bb85eada5e458d9d0d56151b0bd11b6158917710a2640c52ac59932cc86456b2da19ebd8e09990ab04c9662e462b3233a5ea86bb82acb333ac29aa738ce857cb7932624cea36758a58a5b0a0b710ace8ce9aa1a2c48579992da1a7355851856254b5dc2dada9973324dd9d5dca79791af59cb5b26081332345c51996242f5850b5a3e0c56657719e64c2cc69cab2d665cd5b0a6aaf62d62cec482ad91664624d15bcf31790c50fe40834ec499309d31c8db66c2869d4b2c6ce8c49932c65ac5e425c59b6679858d771e646d9d11b3acbd3a559)
(br 182
(br 106
(k 9 16 0xdc8a398f7a4889a732632659cac95f3cc3dd611c13cdc90f231c7a90f1f61e6698bb0bd65c30e5e8628da34ce709f0c194b61ce70f31a67a8ac8a58cbab25e9ee44aee07b956232c28da0f36748c9020f32bcb08a3a961ceb183e98e0bf2d46d2beb88c98bf16128652c59d635c43cd192f4cf073873ad651cb511232616b61cde867ac6738c39773cc7d1770f364c57cfb3342bc1cece9715ec2ad6f30ee08a585a88c8fa578c996b61c326de9a158c61c9901ce40af6264af326236a58b5b0e7988d9932c67d97a1612968c8a595628e57ca5b0ec29661ee1f68d96f03ccb31f54b0598c534c2dcf71f6b18a58a587d51c314afac6326b5ae203ca365bd590f758463c33c930d397e33c314af5ac2f4b758c6845dd5952cab1472c20cf5ac33c698f763d63065d6b58cb095f2b2468b196b2c2c9b3a15e0fa5844b82cd6529d4718f08d8de204bb1265ac5ad971972d615e79a8e698b096318f2d6698bf8c52dc58cb095e65cf761cf9)
(br 136
(k 7 11 0xfe2cc1666b49f61c6d0f494a30e2e4cd2041871b4a511ac285c8758b3334102628da19e296326c3966688f48c398a10266b0a798ce8b08c98b746d8714e669660c25ba3631c46cab05c99e26426c5c9121020da448992ccaf3cc2c27596f30e699632f42ac18e599d12941665dc81314e7)
(k 9 15 0xaf1f2a18668bd8cd0cf58cf91428d85a9a20e59c92b27c8c5b263ad1b2f431c64cff19e0e2aeebf862d4b0ff2de7bb261a6ce86757714b64d873cc344b885dcc9ae2196689fe1fe5598b16316362cce97a0bd30ed8adea18bb8408d1564704bc9a12ee326b8a962f62e22f4bdaee316c995f6742b2ce95f3ad1b2142960c31b4689fe15e638c9ade798ce86d0bbb3a6884696f3e5431770c99ee1021b4f32cc1427b46d61461c369d60fa0b72342047d6c42343ebda7ca361021b161cf30b58c3bda7c8c38b78c997761db12c62ccb746c6399d2f49930e3dc3dd632dc7f8fb18e1a2658b58c78c7ad6d08c996b17f51caf8c997f63cfb0c39632dcd09ce59850cce9ee1a22325eb42678d197b02951b5ecfb14339c684d587d9435bcd116b1ce28e392b597ac38a1ae2bb82de599ee1ce62d870b33268d8264b33ec264cb6145ec5c85794e2dc64d591872de6ad850b75c4688b7866b0e23e33433587276c28a5868adec992e11f64cc5847d7b5dcc299e1775ec6b56f1a11775bd1b11b1ab236b7b0a2de2ee8db260e75aca58a5afe30a1565bade7b8595770af16b615cb11f64d872ccf31b90b7b1663c6ad931ab5edc90166b793b295190b30ff62d876146acc98c3a8eb88798bd96e2de8d85dce5a8ec39592f4eb07b8c35bc2bc2bd7b0559eeb78d33cc16689b9646a8e2d6408b717f24cf30af16ed18df8b596ec9b0e17e11ad08c558c5dc6987b96e342b185bb0ea1828e34c85b162bc2bcbf96f23e798c561c1f4f70f7055b425bac6518c594730e51cb2b0e6ad771ab57c5fc61d5f52c3cd6b0fb1561d6c3b1e30e31eb79772d6c985ad6516b6842ad6f5ec1eec7ac68d8b78594c78fa3565948f18a50d870c598751cbb83e91b63cd0bbe0da558bf862ddf06d2ad6f2f66742de46ca188e2fd871872fe63d636e4993e561)))
(br 194
(br 102
(k 8 17 0x9b5ecb88c19595dc32cacad611213e13a619d61867f82ee559667b85e59d30e13b34217e5fdab6cc30cd191361ceb0b59872ccf70ceaf261d930f7044ae2618858f72cd6f2dc2163ac9d0cb6643ac204cb61ca3075b0e30eaf82954b3fc57cd0af614752c0ff23d4b6ad8f07b13e68c619135dc3dcc38ff5ac3fc3fcc7b461ad2cd935bd1b06e57b17b2ada10b5b42c382d49f30e8f82e48d102bc8bd89f27d1f12615e5b9bf6cc7f95959ca5b56356b882f6ccb5616aa39796746646ad7130eb79e6b082057f059a8e5648d85c4b357cfb02acbf1bd5bcfb5ac44c2bc89ac246ccf16112630cff14f2c25644cd6b3dc15f32c6755925c3b8b90af26c2043691e2e267825ccb19e266b89122ee30eaf8225a158433c57ad62bea386cd7b564b33ccd515906391b2cc584afb3a2ac11b6755f29e5642be8d8d9b56b09d6bd862cd09d65dcb5875ace0f314e7584b8eb6755f61c3ccb095f5bd11)
(k 9 17 0x5ac5eca51c2079b060f535452a66cc8e99bf0d53d4bcb0e187354659c2af814a99b32356b08c98af9e6c3ace1d2ac8384490cb58419eac9712be584d50af18332eac9d21ea79a9611b1873cd5f2ce5e446c7984a97157c46d4b62435614a5accb16f2dc2dcecaf27082f6d091f765d15840f53cd6707c9ea0f93cd6b0f90af18e332698cb3d460ce13543066aa36af8bb8bb8509aaa585dcd559c8d8658598f93556b5640b76ac3e5472015e4e114a565616745bc5ecc3abe2f2b08584a5674236bb95f2ce5ad593a49d061d6f3a457d1b0c484c902799220f359c5fd5f7443dcd59111d12dc3a48d96f16f1d2e888d9ee528c78d2b085bc64d8753c356c99ab764dc8b7a8e79864c9dade5185edb92dc7497958446c584afaf652d8906795e61c2362bcf35bd112e41566a9110e963ce924ca38b75842bebda363125848d8c7b26b887484e8912be5b847a8eb787b874966b58d52225c82651b1610b09ce4e91b3a48894ae681a42a9e61f28d8b087baf62f62551b6cc4446a956ac822252abe5ac5ac625ab18751c61d7958418eb38b0a96acb3a0bdb264445ecbbb121e6236bd8bd91f6cd6b137675590c4ace26eb58c496b5bd4f6f4bd))
(k 9 14 0x17112a15e18f6647f9ea1fec5a860bdb7accad6326b08bd9e61e66886192a7f8b704a9fe43d6b1e6102b88d12b20d16f47a9591bd1eacc92e3720ff3847987f9ea43d990e1564895dc62c57c629027586549911936a31665d1b3261876d56b0b1b6aecb7a28e0eb315d158450c8d89936231e5ec2e5933162b2caac216e18b3d23e8bf9612e4b31612d62dcb889533c3b23a2f4b4258465d7164c654f902492aac9aae68b18b18bdb16a1816ec7af61f6b1a36744354912c22f258c58d771772ce63cbcb26acb3a5e85e42f6ac97973411b2cc813140fad99dd156cc8e6ae21f2c3ac23d42365e879b323447c88d8a111b62c810678eb3fcbb95e31c5f8ff0f933c4f89b19e5dc5faf675a3616617b2e28d9d6658922f664c665872ee0b5a361125baf63ccf95859d1870f96447c96b33c7d8f30bd1f22d63cccf6dc204af17f1e6afb3a102b08b8b9a0f9644b09cd0fb1ee19e3dc15e27d7b3cc3dd633e41eebb8f92059d033de96740f333de9734c89615c47d35419d2ccf3444cd))))
(br 142
(k 8 14 0x36a8d97f0679ce54d431430b1bb242af22c61522c64e96e36ab3b120d51e664d710519fe3545dd890599ee1febca36b183ac14a2f2669d6b898946c13f3142cca95c45c45b8851aa669e6af8759792cc538a917927e4f8991aa2e2429bd31279ace1772941932948519ab88b885e5632a5bd312b584486e88d0552642cc9f9aa27eb5bda6f45282ad431e631c50c374f314a1ba5d9021126a90a16350c58d1b091112214f3079902758409aa66ab2ce87f8675592d67b8ce95f13a1935656b39c5643dc59d73276b5814a3fdbd5ad9d1672d613aafb126585dd7f06cd93355590b31732740b36cc9d564b7b121fea988c8dfb0e16ec48cd57c2a65651f276b586f4a91592646a82242ac81564565531595acaf99ace9e63065e4166a5ae630e2ad6f2d616637a1e62cccd6744c86acb33555946d85)
(br 178
(k 9 16 0xd527c27ceb1523a23d53f07fa7e68833c5d8b71a2a185d8cb09fa365788d93f1d65b9110af3542bc9f9e63e817e8d952354e10951a24fc5cdb7565bd0b71e617e19e659c237aac90a1e60c73cc4fd1b2142ce1e62e537316366bcbbab081eeb1bba6a83addd444342b09f518f322322b9b66342c393731e1c259ac22c26a9430eb445e51112865ac6a9bd704584ee9bd5e47d16b0b91221563ba5b8cb2041ee40879a7e3ac7cbdab089fa226282ad43055a8630ec89aa7a8c985c87bbae3fc3141f65990b224488858b32e5b358405c9e69f9875856b059859ad63ccd56f4584de8469e688b0a0409d64483e58f16658c2ccb58fb62c284af2be6a85996132c2ac43cd51f619630c2a4cf3fc3fceb50c10a5087d1122cc2be5986aa7e214fb0a90a93ec429f20a91f415e599427b82ee5cd711bf142c3abe30edb8bb98f30ec59d60f73e4584eb3151b01126a966de824ca131c6885b831cc596e3145d1aa5649f1370679aa23cb318e2ac8509f2be549e609f234234eb048a7e6281f5bd1d654a22ce99a2222227947a9325645ed61046a2232216628d61222eb861cb709b9fe8889b8d89fe11a889e62c2a193e1fe548a30ff1751b0a90af50cb70b732c79862cff13713f3fcf327c1e60c33fc7993e468468812451109fa1611a9b9e15859d16b04f91a888f09dd18ab0b5a66851c7f995584a18991850c2943245d10cd654335372c688859d1104699ab0b5aea82851b22218b2ac2be2ad63316ee8c5b0e286e085b87f8fb235613346b47d16719362c58d4306891ab0b2a16e17b2cd112865ac3229f932ac83cc62c7ca364887d11b1562dc2dc599e62362ad8b3359d2142a45bdc130a0af3fc3342bc2a42a4af316b19fea182345b9520ba62ccd12a8d8db98b3cd9d033a5496e27c7d19d33431666bb2428166675590c333a3e92a335116f4dd)
(br 110
(k 8 13 0xcd18a1bd334618995ac6cc584ab33aac87f9612940893346284e8c599a59ac21022cc6ccce8334812cc62ac2ac96e153142b3866aeeac96f1742bcf50b3245670b70a10b364c6d564b793213713a5647a8cd6755f04c88f93aac8ce859aa67a830d9d6f430c5b8493356b09d0a112aac8f51592dc1b4488f52658909d10226406d2cc6293a6755918b1f6224c399d3343344e8c5245613cc08d112af95367416e2cd5f14a15629459aa62e84088912a19a48859b2ab08548910b31b42a4a52651b15305d88d94aa995f744294264529ce3cd370a993e13628c5589f2044dca5137244cd15f65413e6682655f2d6584335672444a8a52cc6ccce8eb16b11f0cd2cdb30cd675ed56462c669596f511)
(k 9 18 0xd998757c3ed7f14b59c5ecbfab264cd505991b60c2344889d065972244b314a8c88c9aa09f6cc28e59b0e5e40893ecb31ee3fcd50d988116638ec39d6384306599ee5b81c25990b2245e42ccf7204cb7756108c87b8cf7756116147cb99790cf1733ec3dc638c31fed987da3261cd50d50e1584166b09ee5b87b8584f72cccb5ac57c56415e44d672960972cd3f5845855f063a7e2c2578c35adb305cab254cb087f86aab24f84fd612d63556f2ac5842cc32d6127c7f96b09fb425b8b095e30cdeb0e798234528815e4564af95305ca32b0966179584b395f61c2343144dd612a65bc530cb8c3775873cd11047c87aa6b583d4a39bf16b60cd557c09f5fc4cc4fcc9afe738e11f2624d55640eb4fcb3b7e62c27e489aa1c265ac23066fcb985b8ff28ebb857ca71973fc5bace142154599772d6998c70c318e508509962ccaf8ba0aa1e92047c8ba62848b122ce12e2ccd50d516e44932ac854d4b0599aa2dc2247c932af9ea1ab355613cc3164f9531475ac59cbb96b56414279abe26e5cc47ca398357c5656b04fae65acafaa68d815e79ab20af5643ccac902a58b5aa61f63cc539bf08d8f35ed8357cd50af9533ad1104893e38a244750552045286adb71bf57c1f659b1643c3e4a72241224f8ee90262ac2668444528d50bb3855f11159c57c54cf33d4385610888d50d53d446ca51c2af83cd6754c625610e15aded1d50cf18a2fe5acbb1962d88da6e42d590b5aa62d6acb7a0c50758993145b9ea7985acf51c22d6ac8658af186799aa1c2b093a1832e61866aabe4446accb95f3cc57c79ad61112d66295f54c5ac16c60d3746c88ab21793ac408fb04f889196409e60af224f9584cd2359d))))))
(br 198
(br 136
(k 9 17 0xb32c5850e48da13f31c910b3615611a218616e284518419564088d12212266440b0a345590548af8f21365e45cac615206157723cb957c57d732d65b42ac5cac605c902ccaf2898ccab2679da2be1561524099e4fcd300792dc44c9f46c7f827d1b09f23cb303cb321269f8b331d8557c5cc22c69ada30e4646748c843b3227e32ca113f08733acc91e34e5fc5b966c2abe52c0f2cc859a7e332b7821c5993f664c7594a908d1e51e44882cc2ccb51e423c13eaf96615f2cd8b2458509116a34262c9f18b2c46142c5992cc6d5842b42a4cc9a9244d788d93f2846cc8cb16316cc8c38cca36366665a70e1b0ebf85b8cc93e8c966c2abe1a957d6d16d52c39a0b36655f193166c5b0aa98c58b30c5b0acc88117ab097209f9332be54c791b70836bc54d332be4889f879675850e68afb0a11ace8bd9772fea18f2cc8bd5640ad204690369850812e55f0b9585991990d230832cccade3164f84fb3a2a6b69591af58454d850e1b3a2360b944ca76146148f73cbf87158532cbd89d9773ee77cbfb4ecc8ccb5e16a3664f8ccb8a615c157c795e4eb0b30710c72cc33d376143fd4b0eb1a65b55313f0cc9666886648f5bc558578598874fcc71994dd651972d6344c28548af0b31d61a2bb8cf52cb5869aa60ed1a2b2abe0f617f61c694d30cf27e76abec2b5218a0a126e2cd8506786798e25d853b468abe352a5876aa6cc972102344cc8d9b0ab080bfb52644558559026e942cc8bd01fe4dd772c22ad3f1ab46c5dcd32442cc40b32c28cc83b5850d9b0a408c297a4897219917747c5ddaf166c28d7afe50c34ac2ac234a6659d1e410ee482b53f05ca7ee68438b567479345590ff11f46c565ab04099925c065aa64b84b93627c79079664d15dc0f24bb0a09f664c28ac96f16f54c0b523cb716630a638cc93eaf8f2758af85685dd5f2e4b0b322f45dc57d99614cf5e4f3)
(br 121
(br 172
(k 9 15 0x47c1bab29222ee3c83c93f1ed11b245b30d32ad850bf96d3229f91b1656ac6cd3b15e7c8d586e56b5dc23ebbb661655acbf8fa8af50d9139acc84085e481172664f930a30a20430abf9791e4b5996054c796146d1852042b45c89f3e53b1990bb93b73479345c50c99c52ee57cbf8598285997156b16b08fa7ebb956c282ccbf9f20452842b4916145c85ad8502cd1f091595855dc2e4bd17f3e4ab7343e42ccab18569591059a3e142244ab04fd1f245855b4d51930af3e43566899634e2dad597a3423c21e4f927e8f86e86117b2f6c2a7632c615651e416ee296530ab58bd16516525c659a203492e688b28b30d347d850ef2f4916cc59457cb5b66cc8ea84493b344694bd72423e306688930d12f45792e166374cb1fe55ac20710af0ad6948106a8e24e9f213f5dc7c96b17f2eeea8d12242045dc27420c872dc10e12e6a95f154b30872b43bcaf2242042055f2859915f0af97ab686acbd2cac1850cbd5ac408a997f0bf9aaaf8c8ad67c846d1f17a3541125ebaa204724ea86aba22ca9b877aa67caee2ca17a47d771d165c6a56b6143e599244584e280b33551f196d388faa64dd770af0b5977204c566457c6856b27e5e42ac428cb5dcd11853065dc4dc6a8c55fcf91e59d)
(br 124
(k 8 14 0x25c3544bb66af9532cc67a3e15f19d2c24f9669d822da12961aa6cd5f29e5788d9853162761b34fdab1a21a69fa76bf8b2a9634cd12cc9f10e13f2bc519de33d730b315ec186148908d13a314790c5664ce8ab685610d0a96b686cc6aaca5854f24c17f5953f1370852e4b085c8fb16623c2cdb12f423caf57c2363321fcceac2afa3e30611615e47c532e2afae62be36217a2b5615956f0b2b7e2de594871b35845858b2e2a796e1de1068f86a8ce8ce9aa5788d91f2dc354bd57c15e3555f1de0810b367d531aa67ae61aa9d9650d996e33c6c431456bda15a5caca09d47cd553c7947789d85b8ef47cb2bf25e40d65b8b30af24c2dc28d8747c3f8698b723c2bcbc9de30e34cf715f2ca47cb999e3182bd9d0b9595995856b)
(k 9 17 0x6a87f9ba1666882cc62d652d618627c67abe32c594b715eceae23665ac6cd43165644ce95a19d0d52cca9a965bc47d6b0b308f9665fc36659ad66a82bcc1aee5ad9d57d850b108f90e3f9870d16742049d0d12cc13b2cc770b31b3614518b724c674518b747c6146e95e2a89f96b18607db0a779622dc204dd1a21d616cc28af2cc8d5840d13fcb59612b42ee68820468b92184ad7142cc56b0a6746906a95a0931862dc468af5c59d06aabe2a6b5b0a0354b379456aca07596632c5791a3459d5845ac54c598429d6614cb1854ec2dc47cbfabe19ea996b2b41993ac235851855dc31cd157c2cc678cc8b35ad536741536acb319330a32ceb06b5af5cc5ad1f33d615e4790eb102684594b715f2ca768c289b9533756b16d2e2372a995f0b70e0b52614ff18e4dd651651ba615991770b296e6ead62e864d5311f2dc2da7fa9657c27eaf867aa6b58b58322b5b327faca568a796f2d633223e3b59307f9ba2e667ad6a98e19790dd27eb5abee280cbb32b8ae67f831d3f1b327e758d5aee70c8987911a60c7157b6644fd776155f0eb19e11a44c61475b5e1d63fc768d35dd5f5e45e43fd535b46146653f17719e375535ac57c1fea9ae213f3fc3fc599d16e56d0ff5e54b0793321776a4cc96b4fc6642bee8865b762be598ba7f8314ff1431c4ab0ff0639da36670cff665375959d2a45c4e68c515a0ed16b0b593b2cd5f354a113b58585062a8658430eb08ad1aa3b5850b319eb5aca2e21a138a3fd6d52cb58b59b31fe2da0fb35e2cc5d614c8b62355651851855ac5ad6d54db91a105ba3e9f88133230e5e85cc5cd6b6145e82cd6b664d51615b41e448999152b28851bd30a2ee1c36cd5f5cc5cd6b01a6afb0a225b315630a76aca585b16a4344b68b89770afae64eceb30a2e6b595a326276c2857d3b3ad615e4b9)))
(br 141
(br 117
(k 9 16 0x59b3ab8856815a65b8a3c8b8999675790c52e424cc79f22da232c29790e28b913e2f25095a09f4645c889985285b116d2f24283fcb316624d713ae5b89f61519079332bc8bc9023e59d5cc2e2ce81e59d0b78a71e4ad5e444c3564797927c27d731c304fb3ad99732cd190899265c99604f94a0716c4b710a7c97aaf815abcaa657c30aaf857cad5e42b56d63d4f18515f3e450c24c5e89f57cb90af9872e2cc85b9b33e4ad02cc8531e0d31c35cc214b3224284428ad1e4c1b32afb3ab2832cad2ca1962045dd6517f0f5aca32cc1aeecc8bb9f22a6122af89f8cf5dcbd675590c510a1722322e4a705cb5e6789f1196841f6d98b32f2126d78d9b4242abe16614a10e6ccc7a7e499fe0d6926d7aa62e2c18d88b895922429c6907d959184b92f433ab898306ccb70ad2055f3067c8b89fe1fe17a2be7c82cd5f13f3fd996ccb897233aacaca13e5e417e4384993e56427d8f54c366478d99665b811e4fabe2b2b798611923c348b915f1a16b479079294ff32d61)
(k 9 15 0x136284cf0b930a286112ce8a9b0aac9762a62a68f9f21536143e57709b33d970af17e2a614e49a3e33c7d844942b586582dc8167458447cb71744287f86590256853c2c25195e47cb70a30da15eb28910389228f9860850e25585991f2dcf716b1562dcd319d1661125791f33cf903dcaf23eb587b96e0da5b4c29fe8c9ba1aa5845687f96161c2bc9f9a20c7a7eb08d7b3a658af10a354d8aee0cf674b095ab883dcb308708d2ccff031966b5b0a0c2348344c2b3a30ab08b08cf068b3a5e5770b3196c2b323c8678af83fd5f5dc24ccf0cf53d7113f2eeb582d619d2d659ae67f8578b73ed5f6141ba3329fabe1feb8844c8fabec284f84799e0da6588f3fc2e82eb0a30a5b966c7867b0631e2cc664c2a3e5cd6b5851901e4af0d357c354b08569c51668f98f584492ac4486aa32c28568bf9565841967147915f2248cb0a3689f8893442bc5297730a04f8af224d115f0468792845dcaf88d244b314a225856659d5646742fd7911e15e598b983895a2cc628af23e08f2b48533c17e4989f11f2dc24c5f95e16e4185f91e17e5585b8ab0e2628ce9610ba2d41e41e4b513a2d65789233a16e41922599ee0631262be598244b72ac61a3e17e15a5b8a3156b28584b70ce9264488d0b72b42241b4ad56428c8516129410a49ad6579f67c9c22f20b712ed88850b714a2c64b93f674fb0b914222457c8515f0b71864497913f09161559674ff024ca111e244bd05e4811b12f4a11245e48533ced))
(br 161
(k 9 14 0x33d990bd19eac85e4ff1ee2e244b32116b0a327f8b88ceb7abc99e0559fe59ab22f233ca506a9ee0cb27c594b19592ccff032cff6743fc893457705981b57933cad07faee16619e56af219915a7facace9527080cb58cff5dc1023888533ced054cbb2047f86746756d6a46a8ce9652d6cc858d992b4890ad0ff6745acd55646645d8409a6564316ce88108f102bc8569615641c434d6b04991eb1952518b9028d7166433ab5ab26a99e2c615a0ff58c28d535dd792b2584a53bc3523321fe2e5735c5530ce8f2284204690cf2a42059d2b46743c90aa9af22a6a787f91908eb3a5989f1862dd1932c54d790ff09f32cb90b79732325699d2242dcb9306cc9794ec5eac22f65845848117a1776659d56419e2dc811522f6ac822c569122b23c8cc88f0792b4a93fc314645991b358456972b29d61fe2441fe6748107f8b2b225686888e8c52059d5641961fe6887f90244ac2cc84ec658da56519019e5685685d6746cc5dd9d644ff05d2ad652a4dd)
(br 176
(k 9 16 0x60d6507fb3209b9a2205993ec89232047c914641664887956585199224564d7844b26689c215e2ca858274af089594fb0790ab0f207947c1e4af274fb0ab13a699c21831a64784e9660f2558579ba7b9f2024d8f3fc810e4b1eb88679f20c25e80b924c816646bc42ae23e43ec184b90698c27c97aaf8b88d999d2f4c38d0b32c18cc815ad99027c8cc922093204316309993e433accae22f4890d99856644dc4095f3e417163c599f2c18f256565060cd98f20b34fc69a32c28628d9859a32c288111905320489664166d98bc902366205a52e45e4bd4eceb03c9f63fc568614ff4fc6784ed3f09333cef023ec29de3c8f70614ad1e4fb1852cd590ad13e1fe598664d330a0d316b6651f0d32f4cf3bc6145ad9d3327b9120af1a615a7d8e266418f6c4db98b30a146d0b62b58618ad664890bd15e30c568e219d28c3ecbf13b2bc813bc09f34c6791e1de8f89b1661de7d8f216b0f22a647b3a1768f9ee7c8409710cf27e7787797a2cc4ec518fb1ee7c9726a83fcbc959089664b313b1990f2529de3dc5644ed190afae230eccb3a16e5c857d710b9ae27f9851191192b4465856646a4615992e433a61479564b303c83cb3ad783cb0a0b32b469172bc82dcac8c998533abc8f2186294c28d216e5c98a75859959374cb)
(k 8 13 0x2da1f2b195f0599a60f96ccc39a130a4fcef59415a7c87db3a3fc2c661469cb1a7e9d9771fe77ab22b20bd564b68a5b0abb823d9d23e7c9ee1fe13f1662259d057ce1674f90f92b40b367583615596641127f858cff14a1992c652aa6778b30a90a92b2bb9c20a90ac956cc8408ab38ab79ee2322a654963044b3215640985564ff37415a7c84483ecad3e5590fb1fe1664496e674af8ce95e2acf915f61c33c7d959465850891f2b88a98644fb33ab1830ccc8619a6ac88faa60578d661ac67c8699634fc1712858f15915934c66462cf958d9d2e647ccf3bc4fc6643ec558d34fd590a99330bb1562bc6b6744cc5da3e7c8578a115619d5948f33cf73556b))))))
(br 142
(k 8 12 0xf28e69aa1433bc23eac9793cc5e4ac9d656848868868b0e44856af21622e63c8d5912b88a96540f31ba68860c725ab5ec3fdd55dc759121932bcbb93f1d67f9e6bd8afa363543bc7998e09357ca98cb3adab063ac6cbae22ee15233c429c23cc0ad2a5532c27586385693b3ac46cde9935ec795e43545dc9f9a22c6778102cf9126e8eb5659d0bd9ba3bc3dc2f67bad63bcd503855f2bc52c5bd5f0d55657346c2be5ac5e465d53674674b9a96112ac8ba2f260c3cb3aaf96b19d54c0af1e5b9091675592b42acce82bebd8a36745dd8722424cbd8812e4d53cc51cb385ec7087960c6583c8815e59d17717b32dab0eb0ce9d63cc3ccd50f33bd7b4ec1967785ac3caf661cf30890ef0b32dc793851f58585)
(br 194
(br 136
(k 8 16 0xa313f1b42cc54ca324452959102284284f33743c8b90cf2a41a61feafa3219e34cb93d419eaf86aca10a11e413e638ab14613e0f26388125c5944f88133cb90cf04799e17231c9757ca93cc2be67a1e76834260d1930eb08b3aee2cebc9731b713f3425c98b59431c31c8daf223259869c5323609f1e43388b0cb204ed2325c8798299665488f69cb11722842e4ed68421c599521a71da5caca1bf5959d19d60d3f0549651615e5dd0a92f2a38d39bf28e2ca54b3ac3abe19658451d8b54c284408b30ceaee5ecdb8f239a5c83b58357d590316479da5e55f5bceb)
(br 176
(k 8 13 0xe11e62055911f3e45c8bd9960c51c29d9772de758ef32c32c684b79833acb711b1de8f81967786d2c43868f9126aa320d5af61d61d62cc658d52ccaf9af1de5e4f35ed3b06a877a7e4883cc29ce11f63bc895ed1f775b30488891721774fcc59d62be598af26e449792b20cb3acb93a6bdbbab281728c821ed0966448468810eb2241d65ca6e42c51c9b90b3e41de5c8e15e5650878ef2245ecf30799027ca3eeeb0e0b7232488811532ee5ac2dc528d51e6276758529ded393f1b91771d6e69c518343d591e41de354518eb20469c4ecb29835ec793e42ee57cd30f324c3ad8b18b0c33cc70870abe8f83cdb70f357d3b05196e16e708ef08d17716cf30811fc8795e0eb57ccb2259d)
(k 9 14 0x5499d15f224ff18e0d1af62beb79fe6e90f1a63627b8f51da3bc0595876c4bda8eb583fc6988fad67a8b58f96755f0fb17b5ac4fcb5b3aac8b29591ea3ec5acf764cd5061d5f2965bc3b5530c559454c76859abeb582dc8904e98a15650889564274f91670c55945ad5339a1fe31d5f15f1562be639420c73bcaf91f62ca96745d1652de2deb58b58b5aa651d870a393f0d35ad652be17231d596cc1f26e9562be594b59531652ee5ac5ad5309f9d634d5f2a454caf9f20b757ca38f20eb1e43aca10c524444875aeeacb3a5683eca3aca15eac8afafe0a31f2c38c715f5ed6b1652d6146c5832c59af630d5f0e6aee306af8af56428eaf89115928cf9674d53cc23e5cc3ad790ed1d6c1abe11217b6acdd1da2be7586ddb11bd5ec284eb5dd6515f2d6a98518c71da3ad59076b9a5ac0b33cc69a3eaf86fcc1869a3eaf86ac8fae65ad5315f5659d075bda0eb1e447cf90ed2242be314ed0f334c4fceb2a59d5945d05195e32c2dc40a3e2842be5b95212630c4f987156674d305099d1246741fe298da448a93840a1126b296f61c14e5dd652a65659d16f32ceb2b41fe598594fb0d59653ccb324c27e1e63e55f316b2b3a0e12cc4095e32c2b42b49115f22421c3a8790a72345ec891467c812e44abe564224e12cc3e43cd9d2051f063a323ec12e598cf18e2bc558ce857956ac9e63dca13551b)))
(br 206
(k 9 16 0x3846e8810e119e4fc6e8eb6dc16b284c721e578798c73b244479abe3b2469b718a1432044f95a7587587995a0ad764deaf6678678eb43c64c758f390f5dd5909b9e61e636660ceb5dd3f1e431c758cb09b9d624875a860cb3ac9f8ab07d31c3fcb33cc1664fc639e643c61c28463a7e75a22062ccf1f476a3617b385430ef17417b46c3fd43384ad18b0ff50ceb0af27e2cc678c59433acf30799da1da6784198b3ad116f42bc628234ff0ba19640a860a30495ac5ec57c7715e5b8d61d66985b95a8d827cab26e3fcf3374a906788f3bc70847857c57d3f204c596e758689e61933845c4eb15f09f186688174b32a416caf3cc5845dd5f32c386b997b0a362cc98c58c7af66dceb1b7316bba861876c461caf0a362cbd90f5acff0eb05b9d6b0a6e0a90cf3b4a305ad772a476af61523b4d30ff27e2f662cbb8d59775ccc1abe2bec39d60ff5ec3fc3fd8b15e518eb3742dc5186989f2b4bd9711713acf346c32619e5dc7d8ef1e6bdb1657c879aa448316b583bd6b28c5ad0f077a86bd9aa0f724443d432ac31e408204629d6384b70810ef224d55842242dc57ceb4dc244569aa2ac2bc5596b5ecf30d3041b1e33c6992230e798b18af922d881c28f95f2dc2fcd51ee2be6186295f33c5dcf35ec16e9f85c4c596e2be5990a13f6ac51ca724ceb46cf9)
(k 9 15 0xb32141f2d4862c89644d50c8aee1526e843d8b354bc95a0c75ac0af4fcd68d6b261d6f6b222d6bc95a0b3b26d4857d87645b10b58f9644d53cc0ff61c2247c8644892b5d9384768244f9191152569ba2f23ba268dd1710ee9bd5e4b98afb22c395a7581d6c895af683146e82a4dd1d656ae60af95ac38508fb1c23b563645b11a90c59f261ddd3551b0851d61d63740ef2e5e51ba428081375c13cade9ad5bc7f06e90a5586f57b1bd5dc37ae0ade2e41e67c956156bc8c89773dad995a1f26ccd5043d8f2ee3fd8b1f22bc63db107c8eb2147a8c78af3545ec878eb62de52f23622b475b5ab8a860b734c678791590639a227e55825cbd9a2c397227e3cade8d32a4679e60a9172b99792de18e16e4085ed5f2e4ac8b99521fe2dd8b6cc35a40857c813225c8c8952c39d634e6f4316759733222e6644f30f31d6d6875b7a5c862ab21bb3143163ebca644a93b40ab6a4a13751102244681664681248d2e5b33ac2240f234cb73e4e11f41e16cceb03ad7b6ccf91b33167786ccb89127095a1b35ec0eb6ccad3e41d63cae20a33bc759726285bc27c70b66449bad69870564dd1245dc7c83ac5696e1f22b26e892bd9796cc2ccbd90b0eb5ecbbabe2f6c58af1f41d69f846c7f9c23ad7b2b44dc859ba3665dc3fcaf87f95e1962b4815ec7f2241f224956075aee0b7794568c51ee27e778689e6bd82bcf31de15a759f2d983e4d11aa5597211f2b4f283ade52e42242bce10af912759661e62eedbb5e1660eb3847990b2258b18a08111a758f35e42b46a8569e61662e4428ad2dc3cc5b98a7c84490b3758777561))))))))))))
(vacT 160))))))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c hl hr h0 e129 e130 e131 e156 e154 e152 e162 e158 e160 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e156, e154, e152, e162, e158, e160]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
