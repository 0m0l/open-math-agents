import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false)] (rootF 4) :=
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
(vacF 135)
(up (br 153
(br 154
(br 120
(br 117
(k 0 0 0x0)
(br 127
(k 7 13 0x62430e30e5dab65b541199142275592a66282b25e95d149394710e5173575a51ea04caba729661493a54d31c31c312ad9490c7535871ea2f56d29a394ac88fa925d8ac8a59766085656f0ab2de156b897d56ca99162a6798c386259d18724d5b0adb0e5b5491825645e98632654ca687282fce56245bc8b16f5655d2ccd1)
(br 122
(k 9 14 0x9f216c38c12ec5984f85589f574156ae8fa15718b5fc9f53414ab78ab0ab5fd7731c30ebb88713e17a609962de2fa504c08f2282524c086f4c6b125254d61c27c294bd304c31993020518a75fc5648f62c2cc59c7f15d0fa47aee043aa6c485f0c8b125048f17d524bd0b90c4ace11237e59cc7b22ab822d9f18f13ab384cadeb58608b917a29c4eaee4782a46f5fcc342c10e10ec4aa6564322ac95d2de51cc591e2de2a6c4ace3162b21723045f14559cad8ce85f18131ac4aa6bb862417d59302bb9368f84785657747cbe85dd1f19d5656763c51ca98aea82534514a08605771776255d47c535495fcab34c23e6ad9f31661c8b13e59861c8b1892e4ab0c39526642745348b62463467599564c502e46713ac48ccab25d85e81858d2da62415227d8916b0b967d59574c53042ce282cf8b695d6245b4c09732f6ac8b99531592a6b38d3abac58304ab17a0672acb91522ce5986094ebba3e06456b2faabb3e19f2e4624a090eb38a095762c13a5c8a908d10e59856487304524ac97abb91e698314ef04b9572da4fb1e6584e8b397723c458c130ce7)
(k 9 19 0x3925c81a6abb72c08ae86097a2ceab8448a197a55c2f59134c2a45a8d311673b1230e2f6314d3324574a98ae9ced48abb3214334c528bd16a3246f4d152455c55d6732c0e939d99192344214459962ba2342ce1fc4991a25427d932ce2858d2ba6288539c638b6876b7a08b2ce468b39776bca5b1a4f4ae88532cc104988747c4f85d84299632628431567304a69ce3249d0559960bf2ace739455c17e2e65ac458bf62d172f61cebbb3e2da54cc08d49bf5acb9847aee32cbdb1e19123c2f4bf59c55c5dcbd5bc12aae8749892da3e86946945f2ac8d18b16732467cb32f424c7393a8f9a617216f11e468bd84791a5c8ab932324d30499a6628658499a21265c89922c664a10778bf34cbd89f2f40479a24687709f24d571ce09f59ccb0992f413e659426085e8699820ba628778cb32417eb99671825ece7274c30d118e16f0bd18d24cc1344cc89d30c0f2cc8ce93a1a230cb69827385e96d394a50c31532d623ebd8c30c30bd47d7734c0c910e2751f2e41a65cb1e658e526d590d31860b69961b91f4ae85fc7d534d30ed305812e42642fe5c85caba2da2e58134c1672ba8f932688c78b697217243996167604c36a430ce909b0b685b5672142146e47d534d31a2167304a69965c829a5c9a6748508e719661ae21a623e65834c31a63ce71966091a1346a47d0598c70d9b2265982768bb98f534b90d12945cc6598608d30c1ee304d1294294e5675590ed052adace8728a55f43a4c352545))))
(br 123
(k 6 12 0x9f274bb9baae8156a4b023022ad533854d564dd15e2cc1e66896e13a344cb18b31c344c11a63940d12157705faa659c33aa9ab2c09c2a2862cd32ba21c4f8a28a99822ba2a4dd2acf5)
(br 114
(br 127
(k 9 14 0x29217b2a4459135bc428bcb262f21ba558eb2a55b1870b35bc6e870946a982a5791726255d06648528433a64d772de568bb96f375592fc5d852c56a22534bb8bd5e452c5d96f5256d19717a3125dd4919919365c2745e8b3142b7ae6ac83e8578bca224e8b99112d45c8349792f42e6a08b92f26251f5743a449856a922925dd790a5af2122418ab2f45cc332c4b0e2925e57f058956b78524b995626d7728420c4985fb0e8fab609314e28c2949b5e4748a115d2cc0aa4185f9468faa66381265b57952c16d5e4c756c5ccc48e731e166bbab216d5e424d892b2a998218d54c0c6af2a594916689ada2922fd5b073af20bf47c2f2bb9ce0fa5e4b6a221775e5732cd5d15b05e58752c2f2548c3a96ad9ce22231273aba08952cae95e2b6a4824d730bca968894931cab1730674baadac484456d5e4a4a962f23528886f4a2b3aa481323dae62e6588c39262fd1f2daad852d1119d5e42f22f24cae68faba5d85f85f83a87d2bca48bb94b39cab173177524bb0d2a922bcb3564d1)
(br 117
(k 7 12 0x2b659cb78c782a58f2fc1c2294bf17a17e5b8c115332d7721c498b7264b69732ea5f432c3f8b79412bc664898a52fca916f2ba7485b55352428a54cb79a6304274b71532f42debb95332d79172a382e4be8b68b71662e58f23c5745488f054aa65e4acb162a64e94508f2e4bf15717d18b5749d28a2e4ac8c495928a2e5672bce7)
(br 137
(k 9 14 0x28a3f8a485246f0bb8debca8e28e5dd4b5bc51c13a514cca8e2de5650b294af14d28a2922babca8e5f82f2ae8fe5e57f216bfaba5fcf9312b595e16b624bf07f15d149664bf5dc2bd671991672a58f07c9915ac575890a2ababc96714752c1bc4284297e2ee2147f18f2bc2bd4b5656f2ac2f2c89772b2296c48574c8a2e5fc6bc5241a5175bc5357f6245ccbc8bc97e52452c1a47f0d2599795256f5dcab00bf2cd6b5245dd4b29a559620a4ad6c488b962498c3865845ae62b25586bc6f17a5cc558d7aeea4ade29abfa166381fc294af42c0b7a92bb9561495bd0b1266397618f0cb17d6f05e8cb5bc7f0be9995248f055b222bacc8b785dcab59caeaf2a38c485e9495bc0fab791e08f5245e8c216f564332b7a92428b78b3aba63caf14d2f26246a457a92548cc8ab0ab5bc5890eb58a385bd8952ca2874a9a16752c2e458a9a1562e55d0b7a965eaf21562bc5bc63d772f55945c5bc588588b798e23d490c4aba2deac8b7a92558a39492f50b34c0a915929657454a8a2ba534b90b90ab5257d344574bc854ada564b39a62b2514c12bc5ac5f55d16b5145e45e55d51c2f21cd7d0a95154917956c055aee50b32033956bbb16ac97e14d2a4ad9592ce159214b902cd6d67cac8bcacea58316bca8e5dd5d23ce7)
(k 9 17 0x33a698244449a22fc6086e8c16646bcc7996558ce9730a506f42c33262daf2ac5baee0a142d572ce6381462cca531c5d8bf15622e2f4d30a51c93325599618e608725890d11965596b0f95d431c65b3a304b75bc2dc2dc598309567382b4479ce19939c1123e95657842d732aeb78b78e72f4d317e0a59ce2bd8d2da608142ab94a2f40e6b796e638cc95731e076a164397716e06f214ab5bc304bf05b90b5bc2ad992bccb2e42fc57421c2a4b796e4e8535792e45bc5f91f54cd315603d8ab16b1324eafacc94d0634a12a431a5f4c3aa6c99a52962b617e34c6bc7b156a994b5bd791410991726946c4a699d15639ca15e55d32c5242dc55af2638a982b553031d9354db118d2a6b795d5e45e4a99522f25c9490ce90a1cea4865865aa615a5f8c7445995b4664a694105fa22ae85b54d0ab1ce5cd5d0ad23ea9af2c5863862d5731e5bc2bd9d34c5045dd6f32c2e4e7564e10c5aa67045d4c7832d752e56d3520cb54d991b10b6952ba8d497559d911912fe352b696b2b6c6832cb99323a55d03490b2bc5bca9a3e0b339ce111f07f15e558a99662ecd1062d5b2ce5d9ce54d1f1361ce0b92a51f15326dc91772d657873a9615eb78858e70e747c15285ae6ae9a617e2ee39d1f07314a4989b0e75dd1f17e548b3987172b39ce5ac30e52aee2162948710b26cbb18752c362bb814a4394b5dd9d5bc2ec64d67296578bb89b1c221657aba65af218f0c898e63d7706396f1763059d42caf05faee59c5dd8f060a162f26458f060991294a588595eceade6587785bcd32bc63cbb996b985dcbf06895634c59b3e1725d85dcbf10e64d8f14d1821a6a58664a11822e4bb15a579ceac83bc1525bd5347ccb054996688bb8bb956638b796d3841a6a990b26c1af33e63cd316f32d6b0cb564af52545))))
(br 99
(k 9 16 0x2a6bc855ab224cf50b688b96b564a9ade6185bcf55dc898ac85fd0b16d2f247cb7aa62dea5842d9d23eac8bfaee7a8ef60406197755c1268f8c32ee2155338477b021c28996a16b44cbb8ac9e637477aea15723e1e65c96716f2bd590ab8bfa828b8b70b5ade2d6579862dea99c216f17e708b70e130c22e2ace12bc3a4ac9babb8126c5aa623e59cb79560b35fc57ad612a23e5485fd532d64e98615232430d6f1572fe57a161561865785e4c5a16b7aee7a8858e10f52fa62cc4870af22fd771733a45dd671891c2b7a26ae85b5532ae56455c2f2a98bc9862dd6f1535dcb384f9531fea59590bcaa62aebb8a5ace524b5604524748c917a54c4e94d2da799770af30c5b854cabb5e4f8ff2a42da549573022aeb78a996f2eeb38bb8ff52cad9593057508f0bf05e9d25e43a4b50e1274609fe2f230c624cc9793fcd485e5535f5af0af2dd770b71863064face2ce18647869464b2a62c2e6cc92274979226b7aba75859cbf90b0bfad68b862c62c3d42a4c0936bf956302b38bf95d17f604c354c5ba3e1621412bd170df8af5acc31e61821866ea1619b30d535bc2f2708e915e3d57734d45)
(br 105
(br 162
(br 143
(k 9 13 0xea0af695670ac94d2ba5796e2f253459c5691e5d84a92e2a45654d63c5e55d30c11eb78971795755315902bcb71564285cadebb81dc1dc9517245cbbade618b3861adea985b94d14105e4ad63c4e986302bbace14ea9952708c08c58604850d11725d8468af2a5772ac304ac8b7829cc12ec6449763c2e45bd8f2743845dd812a460454aa6619ea1671795bc59c2fb7e2b2534c098b66cb9057446acedf95e0b9182ad8a926c26425cc095615269c5fd8118163c9b54c2b4644d113a09d25cc10c08d1644a90b89520de2dc2a58f18227497224116b78a92d4c33cc2ac688ad2da564aeb165ec12a6655d04ab3e275595cc67c2ec4a8a969d5b18b18d3224a97516d6cd672e42ba1825d85695d21469ca90851812554d08f5d44e972bb85745dd4d2da5d4b90ba972172a6b02488122ac8ac8b960412a5ca9a428b685b8932a65685dcadb3ea69520b533ec085c9532a49d38454c5d2ec4e98163c63cb535e278c895d59c15aac84685c8ee23d670830c129c5585a91ebb8234a914d1dc47854aeaadb3e0174a967c234c10c12759125c2f23a5671a556d8730ce7)
(k 9 18 0xc1187095296b38872ee5c8c339ca48b58608b92b2182366c8af2b38b3b0e172bb9ea12e29a548b6873a9a428e91490f52e4ad1a2159274c10b59ea5db1e1671b93025c8c302b58159cadb1e739492d48f17b2ee5cc18b51ca9172b68cc9815ac6755914b61c5c4c89592d6172c08ca9812b2ceace1495ac1c23aaba5d58b18b5ad4702b45496670a2e0b33846e8f91d25d5770b90dd45d5908d186159674214e745c5ac2254722e5dcab1e6b3b3e2fa0f96545c98b604604beaf217d2d6a397757407538517564352ce8c699d564ba8dc9596442eec697d17757456af2b3b5e33a292b58aca9a0489d23e468ab22e4bb12e15a5c42dd492a4056b5aa498b5ac5ad4d60414d724a914d6056d0a90855642ee3d46ead61f237270b622b5810f50773a4bb59d8f2bc3a45ccb9182374758c08b3952574e12fc524bc8e90b58c11727a8a49d2618234ab162a38a48dd0c10a9982559ea0ee12a2b4f530c254b90564ad3a45c8f52bd0b0af15967463cc099d5e42eeb5a928bade30e2c417273ad65bc5bcc33bc3d42f22ba5ad413d45ccc79d2558c08e92dc2d62ba7495e6185882c4bb9815ac24d67384524dd45d7f))
(br 174
(k 9 16 0xc8959028c9917d29cc117f23e549ea1527582a4e11921d6798ac96e1521792a4f52b23ad530889c254c8996a0f55e57d2042f416e3256f3ac09539ca91921892fa216449525e88597d304f516f0b539d130c10b515742c44d6b2ee1167aade6185a860860ade2a4f51d6a991e2de59c312152c5b3e6642bc5fc5f19f23ccc9d25bd1319f16715e8f874adeac8bfade54d891ba6645e96f2fa2fabf869c6d66489674d097752d892fe5e4750cc9164c9820ea648cc8609223c8b79531926645790a12e0e759cbe97733257851d9f2a65dc8f13d0c32a6889b1342664bcade2a68f9527a82eeb78de16a3f8548b52bce12ac19f39d1308522210a29a3e8de2fc579c23cc55cb39772de1ce479d61562225e8853d454c17d2bd13113604e70953022648998611121c5597930244c6188f9cebb870ada1ce152798c33acb50214ab56459c0becf967564156b395e5b4e71593cc778498b71ce604eb073b121ce6245d07516717f23ed48ba5581bcb59771a739ca9b12264bd3d49107791a0a9a3e738f31deac873a2611a2dc2dd6f3ac30c5bc54d1f11f17cbe8ba7a9825c8d48cd9535e462c5dd795bc33e738f31c2ac8b78e71a91ce564a09c2282564bc8ab1cebb95e0952bcb78cf8ef1163855762cbd8dface1c2b78abad654d5904a9c2bb9862fe2fea986259d08f23ec8ade1590b311ec59823125c8ea0ba205991530c30c15656f30216f67cb5b3228e332b7b164584c8c10a913233e62cc1079b4e5cb12b38264ab189304625915f423e5fc578dd2645cb521ce15ecd8a3aee30c47c5dcd498b5fd535e4f50c098b2e6cc8ccaee13223d6f17718b59c2dd6f192c48b785dd471cecfaf2758b38bf0738c323cccb3e1c233ebc9995f4182bc8bcb1607f385995fc18651cf51793856f44c9d)
(k 9 15 0x1561815bc4e88f3ac2a6759360892745595e17a39c3025e8c0ada759721720af2acdd0e95bc2f45b9d6047a9a52d8b19f2b659c5797273a2615616f23c4e9d61de3acb90569d22eead8a58a939d130ab0c5acea38b6a9617239d572a61672e415ab7a9229227a5caae0b91fc24d1f54c52417c5fc8f8fea98bba96559c209d52c2755716f54c5c9d6c096a047ab673823e73868ade3bd6d30c11eb68a9854aae52cb93ac664cf9913161890ad2e557296312332c8aa6312b3ada2da2eead97d15b5bc1915dd5359c54cbba96bc9ea12e23e55c55cd392e5c88f89709755d8b0f51de5d8c887aa7a10b55c2b4f523e5cade23e1864b8438c35bd53296ac81d62e54759c156a5ada1729e8cc98b04e8f54f56f56414e3bc4793d5bcb68ac81f2274c32fac891e7a8eb013a61adec6861ada5f41ce2d56710b23d3d2e55711f322b6b162de7587aaee1d64898f2fe5bc5bcab13a7a90e33a63475863cf55b45ac9d5e42fe47c559ea4d89e82eada156568eb2e416f23cbf8b6a3ec88b530c47cb396f565536042f46049d17213a47824c4e8b72e415a558bd5bd590b78b793a13a5caae1675b45644ea3ea99860e751d135d4c1)))
(k 8 15 0x1535b4cb0b9196b8865873a96bc865ab20c9316ab85e56f54c192ab95359c32c1795bd53172b68738b7aa6b38b38ceadaa38618b6b16192b3aae16eac982c085c855c63d532b6be96f3242e44e95332c54c2e4a996d59c53454d7d15a5b454d6f17d274c90b93146e9521522a6a58b915360452d6d1790cb5b430d675bca186486eaa62de3fd6d0cb2e5470ff17754d5b0649baab959305750a984e9ba03057d6bc9d32c67cc927c22cba8c09822f22ee324abb1617932553274bf070b16324af0c90cf992be95323c1571de59d472a63fb5e2bccb05a9c25f8a398a03f99f2749f1992fc2fc8515e648658b38d79664f8c3304b90b51162bc13acc9ba7f86645a8a91762bcc90649ba6086086646092a6498615e186cc9c22ce5e4bb99644d6f5740b756d8f0c79b327c60ace16e1812f2d797332cb78bf51d45))))))
(br 158
(br 133
(br 120
(k 9 14 0xac9712e42b28985e972638e72ee5f89b16b2e4ac9632e4bf54ca6aa6564a68bd5dd310b5a260bf58caca621424db1e15763c61d812ba5c458d692b2ce9de3e8b306055329a988e513115659afe2b218f514cf9770c15642fd631ca5c85659f3d56732c55c1824f8608bd25c27cb332c6398614d2fc6582f55729a574f52e20c398f5ac58d7d2eeb4a8a2fe5c42f56329a55cc3089ae2cc8b58a697144c514274bf5dc5dccc9861861865c56958c2fa4785ad696bcf5524332a98ccada5a4a6a6207339c2ec1ccb318b1691ccc74fc25c5db1e0a1166c787330c778618e72fc30c44ce76f435e665490ef3d473af614259c77996ac9aa021ccb4c428c5aca705f2ac2a45990e7a859887156898304f5131302534ab9722ae898fe14e12663986bf81eaac991159535770deaee6456b02e5712fab1861ab222658c322ac97230d6b07aab2112a4aeec785dd5918d2fa60444b1e1595dc3d4618ac972c7b22ab91e322316a68b38b1a9ac09870f55fc1eaacaf62ae0b95654d66c6759519d63c30aac829db911e31cf50d491e31d6307a97a488c58c5972162c890e2b298ad60b19ce5c94917ab8a7e0b1524438cb1130b5ac65c97a17a524c32fcd3)
(br 105
(k 9 15 0x15914917a2fcc7afa30a2f58b14d13f30255d590ac9723d58f25c21c578ac8e92e41aab59ea604850af16b0932bcf5055ab22e4e916b2ee3a48f1592fcbb0c59775a45ad812fa13117f3d58112ea983a58106353f2ece706348717723cbb3d432c738b39ea30a5c98118e9f87a88f63d5725c32c5ecf518b31ac78b4b3205cb1eb4aae1eac090aac98230214d0e155c16eb5ac6638bf2aebb8af1ea4c40f56754d58d7d1631ce08f2e4f50c08559ea39d4d3843d45ad3f0e12bc6448f55d8b5a42fa7aaa65483a45fd490f52fa5485d98b2faabad254c55cc59772e22ae1af5256b5f4182b18798e90febf85c97ea9b025a8ab96316b15eac85785e9860b8afe4984e8a919d1aa3a84eb0257857aae708b48bfa8237e2d6b3b125dc2bc31c4ea7eac9eac58749131860c155cb39772fe7ab321eaa9aba2ee16955cb5a2631644d5d0850e15756d16b1c2b185d8c597b4fc70ab217614162cbbaba15d62c2b4c715d2ae63cbd9aaac82b5595f415670952578b58c5aae59ca996d05494d5a563024d8b4fc24c5595eac8a68b69a517731e55d6918b66559159196a090a5c9ca18b30e1c2b3ae22fa5742bcd295d0bb177182b1ad235e6956709d182be867d776055967463c2fd8154c1c24c8579d22e411eac85a9260f51672e53f39c65874863d692b2bb8b12bc35ebb8dd162a49760ac8c0ad27a8438b939ca4a7e2fc60423cf563c1d2ac9491f25786e8b90af3a45a4f9694851490385814fc62dbf32e5dd9b1775a55d1710e91ea38457b02302ae833ac795e15e5f834ac7b169fad20d7af69f8c0b3e2d26058f19f5dc2bd7d524a95ad45)
(k 8 15 0xc987715d2b258c932b24dad69f97f2c65dd49159292428ac858d495ac58d7f284c71132f431cb7044d6b2c6514bba92050b4a0a15ad9d4fc0996bda55dc24c42aaeac826e6a8c7564ef1522b23041bc9b8ab9375645597731d5d2bc2b29f8ef31e18eab8af2ec17217b27e17b2bd8f564292564af514bb1592d215ebbaba6a9ce2fa2262d6a2ad22d214abeab215d5dcac98f187156bf9662fe5dc156ac9571c328ab595e19d2bcbfac65082ac7f59ccb)))
(br 139
(br 114
(k 9 14 0x34a16eae8c5b1a0ad9766c85daba7f8b38a98b598f5bd770d29a634a6596d5f452c2dcb5aba5bd8b0a68bd6742dcb696f364364b697616d2ed8f3fc296bb8abade18e0c76957706caee7f82e4d35bd5d0bf09b31c73ab62b6a685358b2ae63d6d44d8916f1aa24c579a639cb916e2fc674c598e18f2cebb99606aafa4e8d90af1b15f4e70d91ceb585dcaf2ce658b79772d6c7a8a2d62fa6985585ad572c42bce717615e638d60c71962ec55afe1a631e65ade18b5acaf1f447a260c719d2fca695e14d28cd917616e56d8f3fd69017ad58549cea9854cc4b62694ccaaeb680c761d912f61721572a4d318ec6ad63726256d53418b5ac6256f55cd28514cb63d694c416e4294d2ce0c7624a185796f34c34c5f9892dcd90b71c21365e8c8889070aee5bcaf34c17a69829d6f17e2bce116e6c82bc4e86f3842bcb70ab09d2bcd3070aee59ca997e2a677996ce80dee19962d6364674cb17a6982dc559962fd930cb177057b3ab79a6428624cb18934c34cf90559a63fd772ed8f0e115e1462ecbf15d0be97e4d96f0bf3bccb0bb057ade7083e489b3a15e5d97a69aae0c78ab2bd431de384093224568664b92142655d2bcd339d59)
(br 108
(k 9 15 0x2e409f2ce28427c2ee5d95ea19ce5c8b70c70f95bc39cb917e244d30dd27434cb96945d86e95326eae9810dd5bc5bc6998e61ab22b226eae81f4af0ce94e10257ade057ade7c9666996d02bcb926e7382e4e723ca915b2dd1317117114a6585dd6930c32c61ab20399765285f8a19665c84798634c15234cbdad65642d634aacaee63d432bce75142b25787d14d08f2ceb698615e5d8b68528c960427d690b698ea683249f624324c32a4624b48c3aee575433d45045355b09718e28d892d60bb0bb1d2ae874ade302b896b07ab16186bb84eb02b4b12548578c71870830c322d5b1465acb71772ed970b717631647ada2eea19fe09f1feb49a532a2deac8618b498e3fd5d0c32d65997e63cc085f8de31e7f85f98e14e2cc5b8c35bc1fe0924fb0218e39c5fc6f0a33fd5d0618a3166638cb5bc9d6f431c7f97115d2da296b896927c27c7f98f0c5ad2c484f888aee3fd5d061aeec093a2fc30c7f8b397e302a9916d58508bf0a906aace5ad5d16f0d7aeeac83d8d52eeb598e16f31d4b0951aa28ab397e5984442749bab2bb89bade618639772de32e0d52858f2ce3786a97e1775141ed6f52ccb2bc5aca0816f6b4d55a54932a6445dd89032d93514a5ae22da16f1fec4a92d28b598909f0a32fd530319462ccd9aeec0b0e1021020c6c58ac986538ce96e59c16b29d6f053adebb82ccb716f31e55ca762c6f0ae9725bc3e46b16f2b2574302b5ace336a5966578695670468956958b177152598a9967604bf34ce1)
(k 9 14 0x5dc2d67796f54c8982aebe9533bc3a56f5645c411115e638b39722dea585bc9d2a6a49c20625534c4b93bc2fe5bd531535ac366ab96b2a6bb9d2c096a2621d23bc73ab252c3bc7484a86746aadea49c22faa596a2622e21266385f8af2de5c9c25481727796f17711a3e4af1ba0bd2bce70ef30d590f944c0af674abade18f3022d6bbade2debea921a9282604b795ea5831ebe8c7b16578ab9495bca93849d5a41564e8ceade30454c0c9604bb9af54d7f09d19f444c095705aa2212aab86a95e2225497ec58888c4a22ac95e4e8a96746582a589524564ab8bba924a8325115c56f3841d2c587495616a13a709aa7385bca9ab277aba1670bf04e90eb799616959c6c58163c5fcbb96f31e2fe10eb78378b72a4b3524e10c7ace2de1aaa5863c79302b887c9712a418c674ae902bb8ae8604b30b12a5495ac1864c8ad07967559384af0b102e4cb5f45f4af2d66a9de05a49d384296568b32d4548b897717d2eeb38c0ad663cb90b9564af15919754c29c578875acef39d45)))
(br 136
(br 108
(br 174
(k 8 17 0x19b1722ee15e60cb91a51892da65d9b5bceb2dc18eb38675a535ebb8d29af16e5dd6f16f2eed385dceb66c34c579635acc3064d7f09f2fcb79d6a98b785bae254c5bd6d16d2e25c8b895360413634c5b9d6bb8618b91772bc2bc9b13e3366449f96eac9e62e235460c6aace172bb850c5b9d630da713f1776fc458579a559c1776fcb3972548bb8af27e5bb1654ce70bb85e89d5659d1632eecc84eb2a60cc0858d9d564325713225b86389f96e16e578a36fc2bc5dcb71772749b0e916ec9b2e1d209d2fc274a909b2bc5ac8b6fc26d9309d0c74fcb88d289d5dcb76240c92c66457162d6d0c4ad65b4c197150cff05a8c93fc3fd911710ff6456b17f35e6455319b33a6bcd2aee1ce0e7274d7aee15e5c4ff0738c762c6fd6f1feb5845aa6c480ff13e6949d5dc2756f674b885c8bf16659c95564e1)
(k 9 16 0x63c37ac5aee50c54d671532cc1fe748598ff54cb69432ce19244c50cff166a58a18a91435bd635c454c2a5776145ecc48c898930a60cb18599a75ddb70bb96d2f62cc9b079a7e63c5f8bba6e5bb260950851a627c469724dce71fe26e5b9761a60b6bda1d2de89d33a4096eb7ab22ee5343fd531ce1530c713a618e76a5631710cb13eac813ab1952a696e1525dd671372ee2745e8b899956c4eaee59c39d4b0eb33aa995217aacb1219b2dc564e75ec17e2e454ca69d65485b966b68bb85b4b93cca983cc8f30c54cb693e2b62b6624a58c4aa6b896b2da7f9361e618e19d2dd6f5dc24d5307d11e2d45bc9d18e1166455330c2cc2142a49d166c595339cd309315307d22cb50b527c2c8ea9520eb13631c6585c966b88a92942d431cb31b46541f54d0a59532cc4d8da4e85f84589b2ee6185f89d16a2bd9d1d509b1acc70a9916598738c359c9538581016eb1967504ccada5acc485c83a5bf2ceabb02070ad65ed8118334e16e7f98558c62d6d0b1b0e5fc35ab1b022d6c297b2ae5dcb6b22a685f84dcaf2dc39c31c9b95e0b71e65cb1e2d67f85bade298468275772ce5bc5bca56642958516f0bb96eb18d32f59d09b05798659c18eb396670823cb90b927c5acff50c95565a5))
(k 9 15 0x52c638bfaa65bd6d2862dc1635f4cb1535c4a915309b0b7952a9b120b3afe5bd531ceb68b76040c356cb88abb122ee0beb0ecb87fac654aa617730c30e7f89f16f30c2ccbf54ce116f2dd812d43124e8b91892d431ca918918b3125fccc830d990f36256f6441893253f2de31260818e60b12ccb36b882de4e9ba2e4608b399613a0ff2756f3855906595215b274609921a52de5f8acb365b816e6497216e6386e84e992152d79fe5bd970a933233660ada1861971812bcc70952fcff0af62c30c65caf5bc69563385770b796d32c648325af064942bf854adec48624b793a58ce154d5d0bfb3254c3d42a4b906d6a57d0b92a652c54ae219f5f42a5770b95c45dc59d6d54d8904c8da21439d8516f5c425c19630ade5e87398f2ee5dab21e60c91e6649891527aafe05490e7a8eb5bc2f454b1ea982fa5491e738798e72e411eb58ce96756c22c382b7b22a99861861866386197a08523ce70429ce59ab215b39cb185e8739522e4b78ab98ebb838423cf530c798be9ce58d6b02f4f50b939c558c31c2c79e62ac3d48717230c2cceb1d23845fafe10e11e798cc98917a156549ea15259ce11873a56f54cb56044fc664b39590c30b737e2e5415bc30464ae279816a579ce18e6182d4b70c759cf319b1ce5fc618ce8bf2fe79b160ceb36694c30ea2b26243a59b2dd6f5dc39c4581ce35e70a7edf8c4afec58708c309d1160c5b12182ac9ea55b7e37e79ade02e5892ac5fccea82c59af59d6b07596d15930d6f19d2da3a57f16f58c5fd8b16f0cca82bf9af5dd53574d3))
(br 166
(k 7 10 0x13f2ee39c2a418b3d4a95ac1ea5498618f274e734c31e698b59960b915ec58a59aa32c3845a49b9525f9ce1a52fc5d8a498e17e624b69692a4ff3943246f4d518616d2a45b57f32c524b49960feb5afe4fc23cb5b1e31e6182cc5cb1e739a60cb0a939cbf0459aa39c9f5ecf1)
(br 160
(k 7 11 0x274316bf9a6bb8c586a98b15e2fc32c2acf5316bf9a616b5fcc75a45fcc785b8574c323c1a60e64e96e64cbf5dc0e1312bb97e2b22da2fd632b6c78c795e738c98d398b6942dd5d5acaea965a45b8ceac60a531c6184d98b2c65b8d63849b5dcc71521c22c6c596e5b47d0b71892da5491e34a2e2c49427f9b205245e9366aada17e2cc116619526c85a53118f2a4cb023cc5ad6cf831a366ccab2bb830c8f156ad96363c63d7f34cf1)
(k 9 16 0x6c8bb89b93f364bf19d34c34d8f02f432eb78c485099d2fc7f32ce50e53041ea3c5b70f5196122709a531262d6f34d772ac19d3856f05a55706f5bc579b22d2604bd82f59d3c40953d47c8e1674675891bab79a6c786c834c519b21ea11e6c9821a64eade0699f23b48f13e5d82741a6709b2b798e16f31ece96d34e5ecf15dcc318f0bd13617e7084e8dd2dcd90bf06758326c5dd5b31e5bd8914918e17e6c9c2729fe0e163c3ac3ac7893a17e728c15dcb68305770c5aba72b1234ebd8bb98f55c5a42d21995dcf134a624b191e1820d923d811e2abb1e699ce0185692ba5595715d32ce10c791e574c489923c23c9d18b2e4304c5aae514a495d23ca75bc2543549d16a578b798b15e54856c605452b2b785783795215ed7b12644305595bd5d0478af56416ab7a92429567a87096e2d22b22ae2bd7d187515811452a4ae9ce0c39824a91661cc75bc5b48f30c1526195e1161362a4c316e7f8578b732c0694ff2845991618128587384bf1453166044795d0a70af1c13124788b3d42ee539f23756f14517f62cb734c10a5b816ac7a8a186c582a440b522dcb934c1cc62c63cbda8a4dc8b0a90732dcb32fc1862dc29c11e5b97ec39167f81bd810abb725489baba1426e95e739b20d90549b273ada0c3ada45986152658bf8d931c15ab78870f529c22c9897e159159644bd23c2c4214890192a4b1e478b49812b2644525c15bcf50c795d644bd0564c78face93132cab0428beaee0fa30c565bf0c1172d4b1e479ce6985f8599ce2de2fcd35ecf114915d624548152aea92708564e10285a5365890b79a5384c38d2b12a498e0ae9a62d22deac8a932d9d05799615e69b1e0509964d8574b498e2ba284bf3842ee658bd2a41db65ccd99f2ccd288f35e1a51bd8f15e69a925582cc5f8cb2a4316316548c5aba2ba9b97d2fce105a98918933e5c8d490e479a61892a4574d32bce73956b))))))
(br 160
(br 120
(br 182
(br 179
(k 8 14 0x61d6f27e1636957f1bd1eed889f04996b30cbf0bf514624d88c49b12fc3453f39c0c7294d903b99567ce71d604f98a2ccd91ce6186f45a986294bf6745dcb78b796a14a51c30c6245c9a6cfb7a3dc39c5acd34fc33a9f98727c156698c71eebf9ea17209331c4b8b590b3723f85c97ebf89f072b7258cc3ade658e785e59d0bd1a939c6cb62cf82fd0b1e616673a7e1e62cc24cd317730d7f05dc9f2f2cf8548d309730c85afe65b5639e1a56745f97f6e470cdab1213e2fd9305f8d36f465ade33a1723726cb7a1cac4b0e0b3364344549862fc364d3072a162a4cb069869b3a598729aa2e4658bf6e5450b186ab0e6184b98739c1d65a97e18730c30e618e76745fb7a372312478bf34c364d598727c5fc30cbf13e658f75a58f1892b210ed89690a551431c39cbf9961ca365b10d0b626996b0d31cac497217734c5d85d8d99a6738c73d51f)
(br 69
(k 8 14 0x33e2d6d982edb32d67fb0e2d62d634dbd0ff1bd23cbc8c556c2b67396b2d45cc7393e2e66581a7009ceb1b1e2d6a38c384f8698e52c6c78b196b16963d877fc2c61de31a61b1e4fc714c4ade68844cad186186588b917a698c72945189f1762e25c8c317e189174bd365bd19317933a6245c913344728d91865aa160ef61c1767f9aa36435461cd927ca3861c30d737fd9f0d95bc36469b1e0b79b26382ecf51ce2f4bc8891b26a8c7889844986588bd2de2e4d36f41b231e619ce3942145e8d9354b545c61c66c799361964384db1e136b5811269a2e3ccb58cb67c3646382c48934d8b04c97639c5f8e53fd1f)
(k 9 18 0x1871892d469869861c2fca33441b26997ade86393e2d2524b516b2e631d3f6743accb0c39aa0ad5ccd305c9a6394cb4c434c172c485c9ce2ba6c8688e517a614c7ad2de8c393e27e5ab1615934d431ee09b1b25d84d8a91622b439cf534c5dca996b30e1525c99618726c7a8d331d1f0bb18727e688548b91461ce599b230e30e2fc5c9b21769f8c39a24f89f84db0e6386b5891523445c9a60b93645f86c98e1ea54c518c4972688ac86a8569fe638b91a2728564ad1b22f458817ac48ba5c9a6de8e48ce9692d6a493f0f52862cc9893f6243542e4c7394b50b907961c5a4ac9a61362e51f131394cb09b1725647a9ee2483d5c50e762410a6987a98f08d524d515206191a2946aa92112524b510a0b52eeb48c32a6738bb8bb1662d22e8b53d4d167434c3f89f0fa33e2e26b57f0d15bc30e6897163c72af265913354618619a2574c318e30e6a8f218e2fc58a7e1863d41f4b11aa698ce8d5089625bd0d108934cb90e70a59ce3d4d10d14fcb50ff3947b830c7d2262cccb70430e34ccb1aa0b19ce32ca92d47b98a0224f52d4d10e71565c8bb18a34c63cc385c8d11aade8b52ee61868adea182d4ff0c79626984d87297633a342bf98f514ac85d95d3d4d50ae9712b2699721aa6282a47297265a3ed486391f17732c32d7f04faa63558f18f15b0bb3fcd10ebab66ccc79b231e1367f9aa31e658c48c791f5256b11f0559a23626c9fe32d4b61c312ad8c4aba37aaca7e18e18e7f85e91f0c710a7f8e71aade81c954ca290e2e51f32ce516b3dd93)))
(br 166
(k 8 14 0x354574d11a62ba3d5890d33125c8a28689eab485c8a93645fcc38adaf25cc5cd690899a6c785487ab1250d770c6949312688d50e71732e42e4f534c51439d8b5a5bf10b0e714a31c4f9792e45fccf98628a294b19762165f9b21632f28589897961cbb98f32c5f15b0a2ae2b595d076abac48a28ff0d11a67aad2306b89872fea4b2e5fcdeac6b89776242ee7385cabac28dead22ee2feb49853d461d6b1feb49b13425744c476b12615737ac0932e4519a613e30e7f97f30c3fc2e49f1a5294c71452fcd907a91328abf9790c55dcc78bca626587a8bf98f30e5c4b9a8a2d20de69a2605e4b92a5973120de69aee4c41a2b894aea8ea0c4b2eb184c4c4a2e4fd7308bae654c3d47fad258d8b1716141feb495b33ebc8ad83fd455a42fc7fac6c38bc96918b28a67d73062dbd5c4d28b8b3a2e6c68a4ad232d6363c61c4c4ef33e3fc9f862cdf9a665d8f5ac8b)
(br 162
(k 7 16 0x9315d32c39cbb08511f574635792d2688469b21ab574c30b48ac9a223e588acb1a0a90c33459d5e48d1bd17237a17747c8918f32c7996b2fe448cb08963dad5a4214b4b2a1d2c68c59731a51a2ceab25e4ad0c5ade23eb386aae215624d7f18b2ce5fd772e631ab5aba698c69792fe1a65e4bfb3a7785e42b59d2ba634d30b9b1a2b40e564cad5e42f2c3b3a65864c2fc9fb3aae9793650b)
(br 174
(k 9 16 0xce86191659c524658e76a41de4c8559a62ee4681e4b1b3a5ccc505e9a639c658ce9b24e8d08618d38d339da911f2e64c98930a5c83b467d9d30c910bd1961b25c936ac8bf93e858639b22b2558d515932c59cac9a650d1f2ce2cec1969167624b18b189d674c50c53545ccd3196ac9ce060d9f6755930c19331262ab234218934aac95669aee19634d47067ce73142acc711f26cbbad67a82b66184c9766a8c51ca0c32a458cbb0bb314d90624d2976548c487913a6280bb65d73344b304f8992ecd907284d93ac48a716a326599aa0e52a44e81a49d314bf09b0a965c07964d99314c747cff1d60a49aa6389f97a17e30cd91960d931c524d10c339c5ac30cd916b2f458ce762427c5ad8932ca90e719d1ce33a6a93e3d23d2739636243546c830cd96245acbd74c33a3a4e71ea126116619b25a8564bb93e0ab5fd472d66598a1a22fe6182e8b99a25fc30cd92fc1fc5fc9f17e6589f96716b5fcc742c0deaeeb58bba8ecf862d474fc3d57f03d56b2accb34d13)
(k 9 17 0xb59670990bb1862ccd5196cc8858d50b532c2cc589a6de8b39770cb5ac355596940bf364e904d8eb3a4d318934c5f94b44c988ff2922cea98628d35ac18accab26a93a159314858196899aa698b59520c51966c87789135444cb595934c8d5a4189264262b383acd36f4e915b6940d2628d95a49d6b43a4ce8cea9207934c54b322d411339c8fab652434d596942d454898b5ab48564f51d66545a47a95944c2a65659d34a33ab4a622e4cb0d51590c31ce3ac4734c1862e4d324c12269a3e05ad49172559a60ef2de69986354f5044d675647a8b310b4c45c84da3e65b7a56844d5b2ee22e5dca39532ded88898a49131eed89775ac16a33a65a6232a674f55a409f5a47bb3aac8898eb16b11356c5aca38699ea62c75ad22d2ac8be15b44c54c9b16942c44d6b22c2a685b2615911332c32cad34d676f4bd02a4a98b92b2629ce1132b2858989596242b4b932ced0cb97f2ee2eec78d7a262967fad208f9fea9ae218f54c17ea99feb786388f8cb18a30c69a621874c58b0c55dd6b033ab498924439ca544c63cb58628354c547c739fed4889863874a26d497231e1aa7fb2a19f16b1d2624ceb1e17abc8d4afe898cb30c23ed485e8d49ce89aee3ad5b05fb562d2c78eb877b1eb98bc93139c31e4e8c78469fe31e858ed5cda90ce8b5af2d4996b1827579056b1eb4850d8f5ac315770c795a6985bcd31430c7a86bc96f19728604c9a6ceb12bb8ba27c7b97a085b1ebc8c7b2e5bccb0cb09b2ee2b662c625792e4d31991a62d64598a1762ee62cd350d1f5658d)))))
(br 114
(br 133
(k 8 12 0x31cb71731b2398bb0c715a574c69a22de698b695d31ac882b45598d0a55b56f32c2da738b698e322698d907696d5d463d8d32c734d317a1426596f63450c3563faea56839c6bccb5d4ed06c8af39c284c70e934c2a4cb5341ced2863ade322698b79960e759cbb5b5632e42ba2bc568b939c3164e95d0af2b2559a62f216659d5d32c15e59c0de6c8af62c2aca1574c715318e05092a638e72e6c5a9a0ad32c32cd10ae88539d8b057ade0b336464caf62c5aca6af2156b398e1961963f8ef54c32c29ad890a3161b2b7b4a0a71564294d5a42bc73b265cada70857461cbb15d2bc2ed73163175142c58565732bd6f31c2a42dc479b22ba579ce27e2bc2e6578644af63cbb0b595e5cd5d0c797515a5785745695eb9ade698b68d7ade2846bc77857b1e2d2284574b35bd73056b1a153635931935b4a6af22da35a7083794a63d6732d45)
(br 139
(k 9 16 0xb784a9fe0e6508a515e2da5f8d118d17309d6345098e18eae85b4c72dce1058d732da689de2da2861ba549ce31c0c4ab25b5732b6574c72dcab065cbb97f2c6888ada3e6393632e15931d3111f26c39cb90c8a862a4af1de16e354ac956b694d2dcd10d16245dc9b16d0fa5484c831d4b15b2fd6d1522dd1f08f88fadaad9592c6c7861d6d11f56cbf98f2c64988f856b2257817e46ada30e5b9b229a509fe5d8bc96f09516e24d5d0b99d2a683a54d63c5bc5aada11121c21c5f8ad2145d8a689d15654858d4d163173534a92da2ec5cd6f2e53105c8ad3bc5f855adeac8a182fd1115347d312b24d8b78c888898f5bd63199564af09b1522e45b95d0b69772ce52cb92ba738a69b20ad2a45d8b51915bcaf51458c15ab798d514515590c3b1609b61cd52a631c5fd455b4364b78b995e2fd5d384d31472a616d29577153654ae84d8c996f3842ba284b93bc1a45e426ca118959cab2bd590af1ad5a4b6856864d776342de528b95b55918d0bf152156b7adaa994d4c426cb7815ac6af2ac8535795a45e42f25fafe5dcb7ab61693841a6579ba2fe5d5ad59c284bb8bbace5bd5d0bfb3e322b78cf9915dc5e46cd1f65c5dd8d17761c3bc5d96f63c2945b8ab64d6d514cb)
(k 9 15 0x9b0344ab644d3055b221563f8559a6738255770c998e664b7b225b8b68558c72dc730a128e3062acb732c34c0d35dc631471ec6959b3065b8bb88f0cb51d6d0d909d1ce6983b49d30e5bb1617e1915b4cb07f2de23c2a4e734d5307f17f17660c61d3f058d8760c5759b5bcb731ceb05b4ab02145da7e27e398c995ec18c696d5bcb731c54c18e55ada2dc5497e15964ca58a90a954c63454ade14718d5bcb396329a5bb4a1470af10e55ade3540fe55855952a9ada658c396f0bd30a1565bd6d51c23ce70e71561565496f2ceb58b68bf152156b7aa669a6217635a14a35468b1a5758915d1ed7334e4997626c31ca330ec6afe5dd4d2de31aac8b7977575a518d1955755b19704eade639560569752ed6305dac6a695b6cc274ac8b79772b61a255aba2b5892dc2ccc695d16ea18294bf18e2cc52cb10c72ac2b4688b12ec2f263864c9b14a6c8d10d117654b220a35dc5f8bb0ab67c2fd471795fc2acb30ab166c38e6b69fe28a31c52cc69c22cc5f84c58b14526c5b4c59c2574d304d8b68d9b1a709961965990e29a4c4172658a695b15e574b79a62de1a6ae8b78e4b6665a8abb82ecb698e2de3129896d32d6b2dc34c6a8039976b6952a294a0d52ec16ea28c694d2ba5b4399526584985db1e28a2a6b6b662ce574b6b1628abb9a65c8a994b0b5a9a2d6b68b71cc5dcad854d7753431eb4967514514a9ada6586ccb715317956c63d692ce4985baee699c273865cd2952312ae943056ada0bf5acb4a9a7081cd4d2ba6a8a30b58bf5bc5b85b55d5cc2bab99462d652c9b31c534574d104dab62b6a684d8b911aaeb120c6b4aad8b585d1455a54d0bb9ce1a2b9aba5b86c8a684d8b72b4588d9152265c915d2d456d950a69b2235915b4bb3fd1f)))
(br 123
(k 7 9 0x1521ea5a82ee699ea1561a67a8b53545caba16e5b8f32eeae8b91ea18e1eaa9ada6c85b9770a954c5b4d938417e708bf956d98872eea982157713612e499a61aa3645583455b2ce34aac90a16d364698dd1a2ae96e2b65dc534d109b02dd7f0855dcb9694d30bf9772dd6d3cd45)
(br 117
(k 9 15 0x179332624a98ceac626c5342f4c694d34c63476b1232ca90529963b56d0a985a8a95bcd30569d213a588a931c624274c596f34c152a99965e8a5943375690cb0cb2e42e45496f09f95213a5b98ec4826599122112264b50b53a4664b90b389f96ec58c72de54cbd0c596f6544fcbd2a4d30b79a62e41bab7986a18548638a92f56d5742eeac85dd9d5746756330e19d275672de15367454c5d4b92f42f42759d0ca8ff674b716356d5d6245dc2f4564b714e23cf318617a29a564ca93a10233a382624b71261166193aaeb162de694a68bb96730a2eebf98b574b90b791e1525faa6698ae96f50c5fc694b92b62eec3859d5323c6b4e099d15256cc39fe2c62f2adadeb69b229a33a364aeac61c21c2ae8639ba0c5aba5c9b29f862cbf63c5a58718759c2a45d45d5a50ba972b39b217234cb718a385990b704e96e69b16ae96d0d4afe2fc16d574d91965b85b85b59b574d35142da1b234a34d7f1ba5ba8ab4a8e17e1722d21a6ae98e0fe9b89b95d15d1425c97e152478664b926ec796ebb8a28dd18e1962ee639c24f8549690c5574574d915d38423cd30274b7364708c78bf15e628579a6c586c831e5f9b22ce65ada15e69a8a1c23141c2bb8af5753739d13)
(br 108
(br 174
(br 112
(k 8 14 0x5acc71a66bccf96f10b1a639d3f0c73fc1aae484fd9556c5a5713140a131c6ab92514f51b10699327a8b592a1835642556b1ea3fd8919f535910c5b627a425462c2eb8a28a5fc285710c556c2fc95355990d51522fe508ac96b3162fe7f92a16e5ac7fae233e5dd5b62411a2758929ac8b9a2fe5dc3559507fb12142cc8599aa4a95b52464c6b4d59932fc7146a9662de17e0fa354b362db1085ae2216c98ac96b2cd890b32dca184c8b89aa628d898959d6d0c30549b72dc30c3393e22e2c630d6b16b1a65b98ebf8ac8e767c4dcb19530b1ad62ce459aa0b3354b59a62d658cc72fc0c3274a3b1617e9b8b7062d7f2ce5dc5b93a63860d47354af05197732e26cc704198e5b8af028d6344cbf3fd9d)
(k 9 15 0x19718a2de0fa50cb705bb2e468cb98a6186285ad632dc61ada22e0d32dd5905b9aa27e45cbb96b31d1305acbb9a65b90b5142e44d91e2bc5f856d6f2fe5bac617f0b95bd632a6ca82e5635dc67c5acbf09547c2556f5642d65bd0b514c30b185c94522cc30c326c15e3e8459452d432a3e9520fa468b9113274b705a9a71725b8d39a53122555931458cb996f50cff3a42cc1664a8af3142745c9a609d674b718b18b68d0b0b92da2dc858ca96d16a33ec88af34d450c509f9665c8478af34c5b85ba8ab182eeb59a61266285c85a98a18ac496d2162d659cd318b2ce5b95e14716b4dd0b1455b42d4c52ee2dcbf44c1a6bb8bf0c52bc69cba85c9a65151f0a998ab685ca861671bcbb91f2a412e5151f26e23e4e8af2dcc31632d65dc23e5dcc30c312e17257b2e5485bada2c61122ee5396e152b697650c44c5d4bb314ff39c42c32c50cc305189d15e618bd34c30c4f8bd26c0cb2bc4f85093a8f98a18b26ece96e32a3124a8b72e559013a61ab2698c5a162fe2dec589b09d1a6bb96e1935dcbf85bd0b62caf5142864f8b50b68ea0af5acb79166189f8b88e4b36b7841aee4dcb706f314274c73fcf30b597632c7987f822c8312e8f98618e30c9f16d1756c4312638598b59762e84f8af32c0fa458751426183d0f30af32c618799424eb3a13e3cc2645098613e7fb921fead98a13e3065bc47d732ce5ac4d986136598b9976a1827cc70ce9892eaac81bcaf1892eab7ad661a1616a3540755dc22d5347c34eac9775bc5656704cadeb58b3afe61879a8e0c72bc9334cf5))
(br 162
(k 9 17 0x1b51d216e3b665cd3069ace5ac4d83b869cf95fc5196ed2832ca59a510acc8a938432c31c659c21aa24c619a60c317e17eb3b1664c64d7342c25c5ac852ee2150b34a216398e16dc382408738e135acc8f964c5496eb4834ed28e166454b220b72eed289b1c216604d142408f92dc694bf21470458da525c1a65987095ea5ab2ce84b8b79a60f318ec596f42c5a47c993296284a95d40d33cc1c2548a595e15e85996152618136bf9f25b8bf0859f25d85b8899a6688a58c30a932c34c7c9761c2578bf044d7f32c42cf31a25bad21c234c254254bb30c5f8b75659d2343444685288d0599ce35a674b732c5b8bb17e1e6b891a2c82e4f32043cc739a205296a7385b9e65490a1691792a5c10e70d33d414e708bf2c62cc1663162ecbf5a4e72a427e7394ace879ae22e865816652b3a2e85987f9021c2468658fae09ad08d3449909b1720bb674b88738fa0bac9b820cb1ea4091a6a8c78a58f315216e3265c85d8f32a45d70416a73b5a345755b43a4264499a61a6b8817631ca9196cb8c35d434cb891a26c5d4578c3054b3a3a4b396b0bb2c6664db8bab261a2b7ab216f2045487f91ab48bab22cb8549975c4b70a51752ec6996f0b71764f8b998e2d25c42de52aea618bf42c59c326e09321a217e2bcb198f2a439cbb10b31e58c5d96e16e11a688f498f2a5936743162ecc79632a452aea326b8ada6e8b4839c27cc35a4bc873b220e71bab48f92d65b88d1962d24db2e0a95e45e425c54b9252d97169694d31730955a43fd710a92dce10187674a934a3e4d6b16b597117164454d790c397e2bd7342c29447c47c7f8c3977675912a42cc5d85f8d31761ce59952df85c8ad9732c65dcb59525b816e7094ad6839dbf2f22dcd15b54d)
(br 186
(k 9 15 0x1aa7a8bd2263fc564638bb8852c618a2dcff275a50ff1131ea3fca9b26b68638638e71baac8618f54dcb685b9fe5d8658529ea15e8982d56d3fd4b18b14b5342a6629fe16b42c7989f64cf51893fc3fcb72ceb6842d5365416d314699ea14d33a628a916e136b69febb831d6b0e752d1361c09f314cb0295173145dc9f09f9932ce528c3ade8598e34c27c1e64f84493a1cc31cb7b7a1aa65ab216eb195e2b25b47a9872e42ec64c5d85d942628528a30c55b44e8dd16f12e7996e7f82f4e70d32bc2a47396e2ec354cb059d0b1365289317a2c65b98e2da1ce6286e96e7fa26298b38bd1fe18658c7f95213a7c8628d11592f42942948997a565d51631d53fca91f2e48b486e96d54c3e42fdc110b18a6e83cc73b82b6ab20bb564bd64c5fc578ff0af0bb3fc9f1592f54b0a510b5b4798ff0d68a19bab186eab22ceb6986b78d228628632e4d8c518b2dd4d054ad2ca9130dd0dd3fcb78b958c59c39d632f571)
(k 9 16 0xd52445c856cb39ea16b61ca59fe46814752cf559c6f444d9f56c296ceaee4e82ce5ddcf67423426cbd6f5590ad9ea2b6226b387aad64e85ac4e8a53fc27ca59eabb8e096b05d8c31967a91a1f22757706191ab3ab229616b65cff19d1327a84b86397633a31593222ac87fade6eb320ca9fe0a93fc9d0898e9274274ff1aaac82d418e62c972964e8ba0c5274d53d59d17a18e44c2a44e9fe3d4dd5a413e2cc548da6b42345ab0a1ce5e82ecf685a8bb2a4ff11317640858cff1132058b1bd31c38458cc79fe16a61427cd13d5891741a22a42a58f2c67fa2208d37a1e6408aa13ea48538bb18a368524e12d45e9aa16e3cc1aa899ce0c727c31cd53d41aa5a8a918e7082e87f9a22a4b917a42888879879b0e56c70ade524cb1ce292698bfac61e610a708816741b55b0adb82c387a85a4acb663695b61438670ae211339c6197a6a8708a513227c79858d7f16b47cb78fa2f4c70468675592963a95e2de33aad91623e0f364d5b0e719331d4b61c22c564a595e1767386287d31c5fb7e08b56c56d8704695eac96e18a2dc51ac67fb4ab68c88b59915dcb88c88c70b73fc62c35663ce9644b90519fe16e39cb914ab8ac63163cc392c39feb686396b2e25dc61c6a98b1feb69c20c51c2638b70c730c5c98f0c79aab18b6aa62a63d470aee1726f4152b58b896e708618e15b427c674f91b5254f562c61c2da2ec5b4c32a4891971b35fcc79871875dc9f0c53d45c4b903e8bc9725b89b1761a2b6b7a384ff5a54d))))
(br 162
(br 143
(k 8 13 0x2d2c597f1675d4ae8c32de0951a213a344970952d4c363c2d45c82e55d16a428ac8d130c2b255976bb8565171262b22f25fd5352c31aacade2a659c1bc54c9363ca938405489d30d8f5bcbb8578688b55dc852dc2e4ac85c8b789715261b1e1a52bc2755d2de0b512a2de54986c796e0c695212a5dd6f63cac84b95d08f2a49354ce915d068af25a4b68a956c15a5b57f1526742a5a72ba2da2b2d2b16b38d095915d19d5645bb4a2a5770bcb4e2ba66cb72ee0c892ad38569a2ac8d0adab79e615a31ebc95d2b629656d6d15b56432ea995b17530e15a15a5cb4a3224b8bb152b3b660960962ba2a4b924d7314b14b2d40951754b14b2acb90b91025d95d05d102244172499c2548709732dd8b05499d2041025d9a530ec782acbb5642b25caba2dd7703e9521161e4368b3b4a56817cb91525a8cf9672e65dd5d16725c2a49d30ce7)
(k 9 15 0x558b7a1630ce915d2de708ef0b493a748d12bade8dd1632ce5fcbb96b38416f2ee574e92dc52cb7a8e1765756b5cc2ba674e106755d2a4e96441770e92dd5d15d5ac45d4b674b52bc1d23bc850dd0ab29a549d21d2ce96d224c88b50d53bc2c65aca916b5bce10549c25b42eab79bab395ec785c8b106f0fe2bc2bca91a2ce94d2ba2f21a22a5675b4850bf15e2342a4ab1b416e5495a1792d6b78b396b16e5793a7087085e4ef52c4b8bb2de1c2ae85343e90a2d4ce9f26a84285bce10ab2bd673742bcf332c0af09d3a42d25796a384534b9215a516732216a2e48f2a411cbb0ca8b90d115d2d25a85c9c2428bb15d2ce5aca90ceace5dd912bdbf0ca8b912e1725494b23c1916956319559c215591912ec5b4aca96578b896b2e65dd5d67c5b4bc85495d296cb98731e778b885c96962cb69674fce71ad2da3745c833ab499119d5e48505a8ad2145cadad2830cdd1473445c92e2fe33e7385a4cfa8e55a9614d0b3b3a5b4b50852b46ea161a22e456ab25d8cd99117f59cb98b78b7a8e37ebf8d58b93325fcb4acec5977574f5))
(br 174
(k 9 14 0xb90e70739866284a9722d2748dd56467c15e5fcd53a42e599057b166ea2616b31c31c7496e0de5996731633237e59c5bb1657873a7e292b79c21021125e8ab12a3c8539026a82cc792d22647518a18e2cce107512a5c8614c59734fc62c61ade1ce2dea9a3e458c299d0b5b6217f1e4d5172d48b798b30ab48c5b122d67047916b224d50d52645acc51c21865cb32b39ea04994716e57831c859265ad73292708b68ef0d53a45c85f8b7384c31491670479aa62d9f39c15ec58c5a8e5ac33ac58b75fce944c2920f2205995acc486256b224332b597219d1e45bcbb8af664990c5ad2116a485dd991e42de59c55b324c8664ab2e5113d4b505e98618a54ce7073986688628254c32ee799aa0b52bc10aaca3e2b2799112e43544e8c895e6e85cd1f10b34e216ccace0ab42d6f02ce5c9563cd1f5dcc5ace7999b2d439d7718954c54c54cab2e5111670af1a962c31c2acaf59d7f17717767c8f0c71729f8bb99f08b62cd4adeb585a8af2d217a6a9491a92e5473d4778ce8ce8b3857986b598e1ea5256f0e754c2fcd513f17e2bcb785993a5b8b797f2ce5ac5b8af2ace12443cc7786382dce92e5630b915e0b72bcbf92651c15e58cc75ace105b9c21c2b38c50cb37428e738c88e92bc2acdd1733858b44ca9)
(k 8 15 0x1ea2ec2e4ccace18e1866a85696d2e563039d1f59d4b11f54c3e43d4ad0b59ea5e8d6ac62c6c6859cf55b56f03e58d29a5c8dd0c72a62ce2dcb95b41725bc8b0f31de5e8a6874ac65b82e5633e439d674c423c5acb39d215e5e8534e717a7c8639ba899521ea2622e42145d85d9eace889a9a17a30c62cf5172448c5a96e985c86ea263d44fcc792e316c29ce42cc796b2ee29ac59763162bd4b0e09aa62ca6985695bd1591ce15e7a9960f56141bd3d58530d6f11f02dc8547db708f92a5bda50af15947cbfa9611311f1f2c59772154d3843d42a62dcad6345e8558739aa0f5674b598d62cbb0ab0f32ee54cc70bd3545d8688bb2e56d16b31228e63d6d3165dcca8988e16356f0af11f65ca397f0af5dcb7a965a873839cb958c32c47c9f9ce3bc54c10ea9b1a74a623160b523ce744c2aca996f0b731c63c63d530c7ac6b5831d632dd8d1770e72e62ee8fb161562fd53534e12a569))))))))
(br 152
(br 114
(br 166
(k 9 14 0x1561732b2c68b6b0e2f65b5a53fc2a55328a1fe624295171622ac2dc294ff16d16e708ac9492ad770bb9e2b58708f130e2aca5aa66385dd8b28a51cb582dcbf45c2fc59aa618e2bc5f95666816d3fca50bbae661cb70b72c4c70349fe558e70a50bb94a8b88d1622ac7397e5d8638639662f6049ab2d29c21e26949b1a51e25ecb32fc13615ebd9fe39cbb0731732ecc396e15e1c2739566a858d1f0ab972bd8c71722daa296208d5fc31d732dc1128f8d0ae62bcd545c16d45caf2fe5585dd8b2b20d555d750c595e2fd730669562e4564a49aa1aa5145c962b68bd96ea38ba8a28d50a96a455ccd1451aa5786a8b93e5170c585caea514af0b99e23f88891e558b75ac35458c21c4995e2dcb91560b72a4568b923c2c65ca3e7388f85fd632da499772d610e39c214668a92c455a22a99a618f5643356b16b16b45c58cb716b69c2dd8735422e2dda727445cc71a72ac634778bbb2215716b635b35e42e56d312a9861c8131a1262942daa99ce2dcb915327454cab2a42f65d4c6ad60f231e61ca91122a62f2bb972b6a8a0ab5fcc78e73c4cb)
(br 172
(k 9 17 0xa9a2205d963235af29622e2b469c5bae615abb9796945e854ca58f132c9d0d53341b34fcdf98f62ccc877aa6b4b3a14216e34ca585598e568b996b2c631e34a63c612b4bc9aa0d31367894b2f41563fcd516e4e8559170c72dccd6f458c6597b0c72dc779da0a39972dc778d33826a8428c70d51fe31cbb0b996e34d6f19d1fea597a18e32c22eb79a62dcad0d322e08bb3a69aee18f354b799b1a55dcb7335750ad19a0e131c52852ca998e2ecab16f2dc2845697e2a66088b8a99562ee5b99a8886388b95334c4485ecc708915669a225e870854cd345d570cd63c1425f8a989f9a6568bd1827382fcb7aa624c16f34d771de8b8b71532accb6341feb798933e0ff35473b262de33654c850b734cbf176568788a58a594a55856aa6658598a531c112244ab35454c468e716e354c11732e5990ab87fa2232d5303fd9d1b32fd915dc172698cb39c1a6b7b3663d8d05fa8e54c7f8b70b728c2de7f9470d539caf0429022e43c4a999633a6a8cd63c18f54ccb0349961964497a15617aa999a09b2f4578bb16e2b45599535439cb90cb304871472ee54c354ff2de19ac7966b4818ec996f624334d52ee52c2dc5bcd319acdaea18e01ce469566a97e48873855aee658738408204bf2ace10f10ab5dc739961a61566596e1126a8c72b431c23c6a8ab51c8b88b8b7156355773345dcb96956d)
(br 163
(k 9 14 0xb381526995e33a668e70a98e7674d6996b48b58a98b787faf619677b7a2a635438a6ab32ce8355b5196d6ad22de54cd287885596f3345bd530b7aa6ce8a9b5ab49a6c285b9431de35a3547785696e65859c56b4a15ea5866d9d5bcd304d8ef35469862cd32a43bcd09435bcbd0b91573e4745491561116b56905ecd35e4b1335751691693545a4cb0cb0cb5a4a91721966085c866d6f1963365fad20f13546156f524694162698b49aa1a6cdade3c45e465a97009162148532cce87f32ce711a5fa223041966a912cc866c385992fc355a552434cb907395617a2fcb316f17e17e52c54a226983c98f1ce65ad2df815e6a9ce15e372444b31726983f855ade2965799131e658665a50559ceb497eb38156888cb0a9b3a54af20f12ac2ad6f0cb0c897a88aa62ee17ea99453842de699452c432c5f8a71662ac579aab48428d52e4196a98b11e21566aa92668548548609aa2e432d455a43365dd6907932d6f2dd6d)
(k 9 20 0xc8a8a6ccd314539c5b83846456d32c5b42ada134ca1ace032dc533217a335b95b56952435a7f8738cb18eb6a9622eab85cd792da0d31e2bd8d8b2617b6c56f2f42f569332c281fe5d96f1525eaea234638cb5ec5b8ef1c2065cab6156f2ea698275996259d0ef0c7624ed1991a628a658b99aa1763fc2ecd51560ab3126a8cb6fc72435455b12c9b0e0b361cc716eb681a6cb8ef2f6c296d2ea66a9231e152152a28a2976738a296eb182cc5d8c48b731c334d32daa49634fc3bc2c6b69692ea524d350c39c698cb55d6b0cb0ff292b49672c60b79963b4614cd0ed654ce8063b26c4b62c3adaa4826c5b8e12da639634fd6b60c18e32d890a92de334d31de18f0c765c9b1de11710e668cba3e19721d6f34c62477888866866a221e24997a698699ce0cd6e4445ad1793ba568cbb127082fd1131e55b1a1de1e25bcd30e116b34c65b1a2de6358965569016b32cad0cb674e11de2d624cd35e434c4e8708d6b2e568cd1b332d695142b46687094614617f52c498bf26cc70e707f8b38e65bcbf38424ca598e334b316737e23e2ce4984997e5fdb30bf8b310ea58bf2de3345485e8cd152c8a2237eb59a6222222bf96f31e5584d969156156c885dcab5bc55cbb8a52fe5bcb5b2a1ce6545bcab63ccb5b553))))
(br 120
(br 166
(k 8 15 0x24cd37546ccc699a1876241025f9a6bb8625771916957f1776041ce548d35cc614a48eb1ce2ae19a778bbafa548cd30a524beafe1aa51c498499865f9a63dc5cccb8bc94951c8b0ad0d2a926a8b90d3324524524c910a32ccd14915a314528992f21a664b5a1a654b0eb68ab86cd571873357931e302bf8bfafa2ae604c6aeea987b85f9a66f5590748cd614335b91857a41d2c098d19ad69490e90bcb5a2e48b0ad0ef335496f4292bd8a4b0e32c3358d274524e0854cd517230cbf08531a26c549de0855cc5f4cb1ea5257f34d6b0d51d62846157d01726399614aa4a1630c2926a8be9a68b8629ce19239ca92fc61c73873b3e4786a8cd2fac78618629ce31213a5f9aa324564648b9149294cd0bfb0a63d7d3bd63)
(br 172
(k 9 15 0x1a509913a694cb3b42f4332469aa1732d256baa1532d26a858c8b34c9d034c9d5a5a56742ae2a68f98f5a42d26995a35454c7789f8cb42d9d33411aa984e8b4a7e6a830c4f98228e6594915347ccd31259d932d65cca584fd895a42a6c48cb58c45c31ce911f35460af65e82a666a3e31e5e4b596326c47c34d495ec28447d5317a628a485c9ce5cd0b2b42d6608c79b92e6182b5a1616339c59ccb6242265accb312bd866b3a76b7a3c258c5ec1426a85cccb3041aa658ad6750b28638a62865865972c48d28796245599d2641325692a132674c493a31450cc49721de5bcc134d990b7aa652418a2de8595a6246ab262e6153614cb197312738bd3041aaa3869a92d3863ce750dbd0e70c10c1332c7b121632f42f4d515a17a66b3a1dea1ad2be8624d333a3041894fc60ade33acf867cceadea497b14919639cc797364dbd0a5b3e5a4ab8e786ab7ac983056932666b0a2ae0d32b4ce8a5195354674cd525a50d302ac64ca713e2c92213e2147b9326a8a5039c8534cb918a0e72b43c8851aa0da694429323da5c9960991b409327c39c8b6fc6e56732642982ccada1bd182628738930ad15359cbd93269838a4598aab96f34e5acbb8bb8beb2e5bcb5aa61a732ea9ace698609d51726686689d27cbd8182a5ada58cbd8ef15334ccb2f4182c486289d11a748312136d3aa68f87b99155cd3045ada312b3996cc82fc0d35ddb347c858244668c716626c34c7498a8fb2e3fc39cab9de196334748f763d536158d)
(br 169
(k 9 16 0x748274d5674332c4847c8b34c6f50b2b41895acc09962d4bd065a16768618d333432e6981de6588585ab126a8d36646f5875ac6746756b6057d1770dcb3261d6b6546e43548113a608c51d20cb274d508f99a468d888f98f32c2749f2f434cad09d625ad1b11821a64e86099a3542d663c6497ac48324d331256b7a30e18e1de658d35acd986a9fe09b42d8f18f10b1a6b599ace822c348ad39c2c622ce76246246456b1ee698b5885b1e6583bd6b11266b1a15237a2c65dcc4a3e698c498a0c294935430a658b52f4bf1ce3164f96f42c1d76cce08e9ad6c398933a18e32c69b7e0b535466b1e186b78698e765cef5f56905c8c96446657d31209b16632c64c3dd7d675990f72ac16b2d57d166b184d8c330416aa49166a8eb0b537a1166a8c788fb325582a4c52fc0d230a5c8a9314c10bf30c36659cb197747c2a4bf1162fa779967383bc292de99d5bd7d0bfb7a354b3a3e32e51c6f4a3ade4585a4b798d2f4ab830442b72c084d8b31928fb7e6982fa33ad6ad21e458cde8d35248111f1ad5a46b5810c89a6304bd0449a6a499203223f9a65e90a6146a8524c917a13e2f4558c92142acd56c42d22d2b190222432eb1a92ce864982dc99ab68be8cd04097d186568bc91a26416f5257d2d26a8b90b963410e6a8c311f2accd34c35a608c70609495f45257935418e32d69334156156beade69a161ad2fa63d692f23a22441a63345fccb2043358f2b4528e896aa48524ce8a49025accd132294524b51822e5b95b416d39cb599609b1a423e4993251c2656b0ad204d32a545)
(k 9 17 0xef31e2d20b1ad25e4d506aa3e2ce739a6bea8a1aa34c6641aab6b0e2fa69aee2fac18c2ac6a48618e71a66355718d0e75b41d2e083a4b19321ceb48cb6b45b42d269afa54a8a0cead231d454fc16a30c65ad230e34d950ca9ad19d34d692b40ab5a4d30ef196d699a15ac0809d624cb192de8cd1aa0bf5dcc38ef1771775a56f14537abf9a60e72b43125a89d10b13a50c779026a8354c495a69b32be8c38649b10cb1a6de99965437ede85ab3a5f45ecad0649aa4e86999ab48ca846b7ac48638d397b16a6a8d799919913a7698732c5f4d319abfb0a1963546986e59b33434cc08568bf9aa112c4b32be8156bd9aa08d39cb50d530c5f4d31921921aa8b8f3186668558c332d875b5490c88b5196b6832d6d1a6ca96931aabad60d519a1b9664cb17d089afa5685599a69ad60cb1922f4668859996e5bd0e909d19a2b460bdad68254f515a699aa1aa5f8eb19a3563acbd1132ee658292899a63dcab10b3023d45dcbd304354de8b3997286d58d339d7d5a4324699990d55241826a8d69a632d690d30d3056ad665b320c0b623dcab0ab2b42d4d50c9305695f45cc24c5ecbd0bd524d316939c6586aad6458de9991d606e591604b497a2de17ebf96b32cd318f3542cc67cb91693146598f17e73ace0d3182085304c91b12e4bd0bd55c35a2056932c29c599770d32ac5689f1aaa499ab68b381aad4acebe9792da1962a42a4d69b95b4354354d30cb3057d0813356951547))))
(br 123
(k 7 11 0x2a4bb8169204cd5dd5900b934d593cc4fc2ad4d2dd75177514d50b8a8a604b49260f524d7d081334514b48cd2acd30be8ab19224cd35b55306282a4ab31c2ccac859a8a19d21c55ad26682accd2fc2a4559a6a98a29592dce1)
(br 117
(k 9 15 0x312b396327e172a18a9aae16f54c1a6a9aae2a63fcc1a96b6854d931535bc5d94b564172dc8b68a9b0aac8ac8f3186152a9ae22b2be8b18bcaa62a4aca9a66b1a0b8aae798e71fe0c356583066d5969c2c46b4c909f33473b163fc5b45b4648b766d6f51c51d7d06198e28e3cc5c4c393e30ccd1fe0fe61c5493aa6aea18d09b0bf33454ada2fac4830cb6ade5fcd354c34ca987f83fc4f96f305535b54b29218e3fc2a64385498616d54c9f1632dccd1532ae4ea9a2ea2fa275672a65345e4648a90a918b2e22f4bc99a5c8ff5b54760430627c618a5afa5bc7f8b398f0d365c3ba5f469b2ec281925eb2e62c5bc54b0ac485c4549c236ac484f866b1ecbb1a1571525f8608c95bcc7833a304bf63c182c793e18f21d6f3356d54d11034cbd1963844ab1a614222b398f5f44fc2f55313e3cc5bcc331e668779bf1fe2a6d7866b2e1ce9f866b1e17a2dd6f3055919706498f2fd6d05a9922f4ff0cdb2a548b118a2f42c4a998331e668c15b56f1852e416a5c8c15f43623057d1ad2fad2870b3a2faba8beb2a4ea8eb4839c66caf0b70a127ccd0d30d59b35fcc7ada5bccb51d45)
(br 102
(br 119
(k 9 13 0x30226d530c396eb18cd8bf28a5782e4c0a9a09f5357d2920b15acb487c8b116b15e5bac6a28534f955c2c6b896b2ae5656f2ec51ca685f8354bf2bc0d5534a2936c3ad62d6ac85acd513eab8398a310e12e13ec3936a99962ae5bc2d26b4f531ea28a6a92b186aaaec38be850a8a5f8b1aa6564c309b28e13a25c196a28b5ad2589021455acc686594915e6a95923452422451caf2c42d233e58ad65bccb21c112a482d54926c55caf153604c917d2b2618b686154719730a196b599d54c51ca9afab48cbab2153172b5b1a2fa13a21d4709d565752f4d30b4a86286c393f17518731e2e54518f5a57d1690cb51428ac7b0eb88ba86089f844adece95e32c5d58f564196b4826d692fc0d533abead219d3556d0b8ad22d2be98b5d45c5452bd4705658d2fc13a5fad20a12fd8107aa8a04f97e5e98f5a42945fb02c385f4ac93a12e1fc399822d213ed9b0e2de146c797f58ccb54c564448b88548b90b958caf0a554d810d9b0e0c3972c098d5ac3225f59f30e28ebd8c6afe578c3aea05b972c38c0952b19962ea31a604bab0e18d302c3ac6564f55350b)
(br 112
(k 8 12 0x111064b72a98b3834d535ddad0ceaa6c78a9b0614934d4719d5646ad531532045aca92966598f0810a32a4ac94b444081675531565651f18713e20c61cab15330e2acb598e08b61c5797e1566ac22c2a4bf112c3855844ad6579860b71864e88117721c2bc449aa2a65dcab34d495f43e41867cad65e4b495913f08f87f0a92bd6b534a59565bc5bc558ac8568ab152889a627c22c698b8ad66b4bf0f90f91fc61cab07f2a42ac4597e27ccb54c2f2548ab854aa6b48b18af27eac98ec687c85485ba3ebc8408a9a3eb482bc538bf42c558b75cc16b2a4a104d95219d54d6947cc31872c62bcb5857b3ab7ad62d6bea2e1565ac5388754c5c4b596e698bb8ce8d354cb597ea485c5690ce97d54cb59695245498e0816b4a482246129458cf91522c65b45c56917d54c35ab4b3a2f2a68f21492bc75d790bc97ed785f5495bc2fd7f0af63d6b32d45)
(k 9 15 0x16313a2bcf95f4a4850d7d09f26c63863b0a08942ccb5a463c22e638ac93e30d7b15927e2b232caf42d750b7aa62b22a6b497d35461415eba98d5acbe94d17f2de23eb4aa629a3025a5535dcab0b49aa2b20872de558d55a5470b4a8ea2855a9a0fe5fd5342c0ab5aca295e2a68f84444497d192a996b23cc334c0c742cbf10b2d218227442c61564af1710c5ad6a68558be972b683251f0a92fd530c151c47afa2d651cac9562e433aa39aa17a186c286fcbeb2e5dd1f54c2faa38888c58c947d5311f27eacadab4815ea58b5a9ac5850d59296be82e454a2223ebe8224bd17eac97f54d8d1591692965645fd4914947d7d05e97e23c5dd1f62c4fc28e564ab89b2924097e08132caf11e6aaea69834ccb0d79775acc386aad2578548b6aa68fa8a798b18e48888f219660ae25b42c65ecb114d5b45345344289d31cc916d292a984d82dabe95326c5f4b752479058d8b534bb9472a611131c2daa394d2a665ae22da5e972c08448c72a62e454c32e4f88f17e608659724fc1e45c98ec28458c110b67c5f58f2de4fd715641772d6b6a925f4a682fe304cb2e571514ed)))
(br 162
(k 9 16 0x694ba967152604b795a5b41713842b4e758c2bc2deb8839d6d2a4e159d170e931a5b42b5172dc3025bda70b18b79aa778b388f9495bc1528fac670a2e169384c096f1f2bbafa1821672b5c12fed397b3a4382ca97d31a5b4b516d2fa5c8b38c08f52c6be874a92548c0b920e11522f2568e95242925a45f5c1384524e96745f4f55bc0ee5a4f509d182778a49d21eab3976b58cb97d2fe18e1d23d49362c32ec597d2ce7383a51f25c5a447cbf9265b447c7a99d5f4a90cb97d34e5dd1f1de366bfb020ef6056b0cea920cea3e6c4e11963e57d17d10e30cf55bd531a50b11f2c0866567099604bc9692b435a1ad3546091a32a548469c216e56ad22f22dec0aa6ce8708569ea1ea4b8304f31de3d5810af52c384578ef1ce54afa30227e2cecf8a939c2145a56f152708ef5b547073ae22e2779751222645c5790604ef0b59521815ac8539cb99727c8429ea1872ee7397316b302578bb8c0aa68f9d21772c62faa9a3e2bc5f96b054a1639c2156d69439d4b3854d)
(br 180
(k 9 16 0xc480cb664d5675590f32962b2b58cca8e19d296c4aa6c28a48c2ab251c3bd5316b0e951c355592a63859d6542eca39850f352c2ed6b2a6d68b585ac859776646fd8517aac94b0cb8e92965bd59058b02b58748e12de2f51154d8d0b5853b36a48384b7a92564f529618b38421c708c35bc5faa61772962de579c2a38a197f147604a59e62de604ef5f460455d6b06e56b5256f1495dc32e8f84e9de1c242821d8d0c4870b1a2f51119261ade1deb6aa605699d2da579132eeb782ac5c9531aa3bd6d17a42a8e070ad65dc7aade0e10e16756f1de39d472860875bc5bcef0bb8c35bc738c2a9afa06ab3a5b4b887aafaa497619d2faa997717d51d4b2d42d6c697717b28655c971750f31deb6a8e6042da8f830a378e92da8f82e59739c7792e088b1a8f96d1dec0aa612ebe82dd8d1860a9956c68c33d430d7d2da3bd6f09fad65dcbe9572ec1d2172738ef10e5bd5328e3ccbe873aeea598216b524a580ab3d48d2d45eaa62a6a3863aea1955aca993a35e1752bc8faee17732c36eb59c2bf87a85dd6b3856f17752cb181c2ceb2e62411f30ce15bc0da708bd2fc5bcef54c37e578d7aee5bd4317717e26c7785d4f31de384738ad2bd475f4061b76b8b2e2fc59d89444b58ef1a90874456f16f11f1dec4afaa988896b50c3845dc5bd534454b63454c54ce728e05ca3e739475f454cef1472fa28e5c8c718d54c62426d112ace15b4a9)
(k 8 13 0x2e4a495313a2e25e8a994b6343d47787797151c5c54b5f45f4558b91deb685c439c7783e96f5f4bd3d4274e95ad490ef50c6745bcbd0b75b41eabe8e759d471470b397d2bcf31cea583e4b90f516e16ebd8cb31c2fe648c51eabe8b58ef69c1f267cbe95e5fc8f956a68c096d2fa0ef5f477afa1de63b021aa5d8778f50f54456f5245dd6328616f1aa8b9470d539d5714752cb55d43cc3a439d7d2b45e85f54717f1cea98ef5b4054b7ea994b3cc54ce70e75dc55c33e73a9609339cb7aa630255ca194b3a477ae2664b917a31c85a7e58cb392e5f4b788f8b79d223e7984b9ce3bd5309f9ce5f439c779725d82ac73a3e5bc5bd771e6a5ab2c6842c2f4e72deac82f4c09161deb78b71ad2dab3a8e50c1ea564b7a8ebe823e73ab25dc59cbe8ef51d4b5d4c1))))))))
(br 162
(br 143
(br 166
(br 105
(k 9 15 0xcd9a73344d8549862ed8f56c66c6ad8f5fc56d4b0e75cc2dc2dd5b0d10791cab68ad8e12a4cd5dc30c1c23698b2a4102c799a0d5724c6afa31665d4b54c3dc24da717f1525dc724548e765d7d342ae8618bcb66366bf8d9b3e3662dd770a98a997d18b63dc12a454cd15d45dd730c332e34ea985baeeae87082c4f31ce0de24ce116e549ad5b58105dccf96339c724f33025c8890b93027082cc689ce2a65dcbf9e62ee604bc8a9a96708dd0b718131e4a9d23c82ac9b0c79d21d25b98618632232ce716e5c8f308d3745dc24ce70bb9d25b8beaa6709521c21e61e63025baee54c2dce72e42a41522e8548de5c98610263c9536571075cab54c8b865d7d39c2c5770bb9872febe9862963cc58c738ab45c61b421ab33615658ccd9ab1a562caf5dc0af75d7765cb705482a58b176738c596eb98b88cb97669470861b5a2c430cb70618e4b2254861b4a1912e4bb39d630c59cf2a4254970ab3355302accd3dd7763d69017233e3b9761a2668b192e6188d0c32ac234b196e1866ab1e1761752ecaf07521408d67cbb2ba33e6898608f204384d13346946681a22bc81334ab0d130cf308519a574574af1a5344574952dd7722e17256c2e40428be6897105f574b9176cfae612a19f2ecaeae66183225f4950b73458f58c1724a85591717d2cc2e49567d7739d59)
(k 9 17 0x575970ba8af27edcb227a4658a993f3cca95b4708574c3102152638b719615616e6185b58f316a9832c815dce11430d596e2bcb6aee79ad21c231e5dc70868ac6618618d52ee2ba7696e2ee79ab20f31755b45b9aa0ab30e30d770bf3fc186d5aa670af209d18f22c57ae60e763cb8ac62ba1dc5ccaf5dc13e548bb9631a103792a294e92a4c31962c62e62a64b98673b2e2ee58ca98cd18132c32cb71791732eeac85498f5a4254c0ae2619c22c60cb9feb98668a95dc58d8f30e61858cc30c88a3116618af5ccb70618af5dc5b9e6a187f8658c363c62d7913f60414a598f318e32c12e5285295260439cc0b0e61ae21c22e2468996b431c798cb2044fc2b65cc8b0f328d8f1735fc5c5772dd6d36430e31eb985d4b19fe5487f85c44a8c356458ca550ce705cd9731e2e6bb86194a354e919739cb717109f9525c4e75b4d92ec0b95dc5c56d3cc334e10c7ab61ad1a55c465d5d1226c8cb1c21962ac204b33346a820569345772dc3645e45f8b3385533dc54c2ec45c7f98e1b27386a8e72a665ada1cea18498ff0a939ce10cbae62eeb696e18f3842e4384cb39c7f865c5faee2eeb98bb9ce66cb75a4e5))
(br 169
(k 9 15 0x19c31a5f4e714a658d919a1361467f83fca327c3b49331c31c668cb2ac574669862ba302574c318b2f25a4f517f3024d8bc8d5ace0dd645750569362ea6199d19d19ac5ad21aa5dd6f63c5742acc72ee2e463cbb93612e1d2b795d30c0f762cab1812eabb8c8986354cd5641eab797f1bf1676ac5d5e735e2f2bfb160bcb466adff0d55bd775f4316b4861ade3220c5ace49b025c5c50bb89b674674c35f426c3dd8b186186302c58c8aeed3ab2cb85f4c69722b25c4ab15932e2f2b3a963161262acf126c1e22757d06f26c970c6af21eabe85cae25483b2be9720be2a42965697d26c488be972558b1604634e49812fa61845d7d055aea408d518666b6669864c558668fe5f8b303c8ab334172768439ca3f8a532c3b47298e1b25fcc30bf18e2ea618dd0f132c608ba8798cb374768c13342cc659ca548a48a499a0c7292789aa0c730c30cf336465cc78529961772fcb33949b0cbaf25fc335911811693345a4ccb3a37ec88c0afec786c426dc565c63dbf1b30b962c61ace3666fcc7afe498df84dae262c2f2d89993546c4c30c3199354c5b3abe9a6b6819ac58b79a72fe3989b31c334bf01febc844ada7297e1262ac36264c5fade65cff31c39cd908715610ea59ee598439b32ee5b57d3225a5931792d2a585f8458a58fe438ab3342f22f24996d2d2729632a42da4d8d397f2ced996313e638d997713e6c9962b231e17e58d7d2b26698633616724ca90c0ace5c54b19a14e2de618549ce30249b1e2ee3626697f0c5b2e316bfa960b1932638672a430d6f5f47b4c694b1670ad65ca5b3a1b934e61ade15629c29cad3355934ce1)
(br 172
(k 9 17 0x65863a2e13e31cff03f982354598cb176738f306c8e91ce458a30409ba102738e92741166c9764fc0c33745cccd65cc10b99062accd98e2ee2f6cd9ee5b87482b4f117226cae90a704204a31827a8e92ac2acd51810955bc2b4e90f50cf91e68aee6185188d45c60411ebe9793543556f2f616e11e5c8274b9254156518cf9862dcd15dc5dc382bbb4a1862e56f2f6cd9e61775745682543d45997967d5d09327415a4a8bd9772344eb1a5c8634ad173574c30791ea2742e4c35f4e734c32c2ac8b8bc85bb1a6042fa5ca967383c89d30c3546199a6985b9ee1fe638d938430cbb8689e60b9b2e618574c33a4cd8f316731e2cecb96339c2441ce4093a5bc344af5dcd90568dd1aa3362ad975dcf70b31b215e39c5b89b1ee2ee6593a0ab3dc5dd63334639c215e0d15a4e10f51c234a67ccd0f51e2384b30911c26887095e558c7857976bb96f254ae8609a219a5bce117715a304e91770952eeb7b36618b38c5ade18615e335c11c10cd62cd11c16cd7716f1c15dd9b081354f31771bf16f10a3344e8c35dce145c2b412a2e98230c30c7d0b31864683d4c12745744b9220b7214a59c2739a6ce8b98b9b365dc66cf71ce1b22ee2ee5b8a4b361563ccd53357b17b07a8d11d2559170735c10b7344cd3cd770972de1a2bb874976044aee6899a6185f4ad0b9045b3e5689730ce70cd18e2e4599aa69aea0e70af374b70811725d87499d0c7977374bb17525cc3015eb98e765cc31e6ae834473d8f0d12eabb86e8cfaee57863d730d15dc3d49758cc31770a4aee579e6668304bb05d9aa598f33c4149334694334810a334466c9b2dc334b35dcf705c849b4e7387387397d16e316b99262ad8f17d66c39cc78579aa79825c25d7d63ccf85dae6334c30334539e21e2478af2ac172344cd3cc738c30af2dc334334d16942ac2ad9711e34419a559e639c5b90a0ee15e5d4ab2ed7734d43)
(k 8 15 0x1a559c50c334e12b63322ce72adabc8bc8d0b4aae85e4204c7b22b38bcaba6986e8e106996208134cbf13e1a67383d9962ac61b4230ec7ad20e7364196668c338461cf10669c26ccc79a619639c39cd916934cc3adaa48bc9965a4e111661c579c261861ac6186ba8d50b189b30c549ea292768b396905b4e752c264b482b4a95e5670c35bc15a2757958ce11991ce6a9a62923b4b48ad9c235452cd30d358cc70b68c75e473856d7716765c7256d2d2658bb9460d558c6754b2ba12666d6934ce505a57b344668639aa0b33445c9ce1322ac39cad1493542accd34cf15f45d42dcc10bb0bb29461858cc695d0c124cb904b9aabe9a6738ed1672c61722f2574c104697216d2e4b12b4d318e14a6c85b4b19366a9e21aa2de2a4b48f185489315ad2ace10ac08b696752cd338571))))
(br 139
(br 108
(br 105
(k 7 11 0x354c7831c6e9862e5590a71c2b586196e17f2cc5acc716a2e25b82d653ade2962ee6a9775bd5d2da599c214e4883557f2e46f1791e205ad9d6948d17f19d302cf8b3ad6ae9c22dc5dcac9865f8b5813273ada16d39d751f450c8d0639775ad5d0c095d1bc63840ade4683e932d0aba7c9790d55a4c093abb8b38355671bca5a8e1962243e88d5659d06a8933e46183799139c5ba9a16b3e44c8c3374af)
(k 9 14 0x11a13e171284c0979384a312629a27c534355790a58bf5b4bdaee5648d2ec28c5d96b2dc7f8930cec39751461e2528b69321ca5b85dd6d0a717ece8a99422fe2bc5645ac6f2fe4e8b5ada2ba5f96617e28ccd384284384b31467083795e1ba2e4a516e15e0de70966b7857857aee478c396316b384bf15327d0b31c644b38b6a965dc15233a70aeed783e4a916d1524f8c396e2ba6bc27d87384bbafe12ec78638970a511a30e708de2dd6f0528f65ac5356d04b5dc508735dd6703da96acb3a0de2346f6bc1bd7730eb59c20f95ac468708a51ec294a694727ca906f30e32261cd7af608d19aac95d5bc63c235af07d13a2345290661d6b42c1f2ac947179142b58c7ace5b95e1b32d659c3997706f2bce10cd08d1472a65dd5d6747287296e5097e6582a4c0a9a2fc304a142caf05ca164784992e060a165085b56b2c67089115d2bca98b6ace8597e4582bd7b2d65385ac708174e11ccbf14d06712e47b1e09d2162a5770a531eb681cc9d2bab5870ab20e62e54d2bcb305dd430ac93a70966216528a99264f8ac94b0ac9babd8cf9710a5534564a695e4f85b4d78e6b58a684084c9522b24684a88d42c50cb68d7af6b595e07332a234af2957717b63c5345ecaf0b3972b697e5d9ce1fe2dab88dc8574a954c5c432eceb72b68b6b1e2c8a996d1c2639ab5e4c787cb3a31e5e56d0ff5a439c39d716442345ec9507891a50d710931713fca96e429412ec39fe638b75342341af42d9d19d384c72ea18ea6ab21435a414aba8c397f2c6a68a69422da2dd67182b88b189bade65c33ab7a162cea18d78c7a8653450ce72ea2fd7b564a99ba05b50b1632cea1b1e478b693e17b1c231daf1ce5bd590b4ab2176384468a939c33a28d594dcaf05d2fc18167428c57b2e548c3ada50cff5dcc3))
(br 114
(k 9 14 0x6bc724b5b160cd63c63d472de18f534d317e63d47058a9a63d775b417eae94b2de2d63eb161123bc5b8bb97e31c8f0d330e5dd436745f4c797759c17d44cbbb3a5fc21654d9d3bc63c8595e3722de3797709d2bc2ad8f0af2dc21cbb97eb39960568b13bc9314e2ac5d88f0b6952384bf0d7afa58ca68d7ad661c2acbeace326c795e7385f8ef19d2ce1de17b2cece9a6a38dc99abd98729630e63d692baa681f2c799b35ebd842d9d3856b0bb10b1326387096b34c0cd5359163d772bc5f45354b0295af2bc294bf5dc3bd530cd0cd176b48bbace17ead8a39775bc29ab4ad6c78b5877aa632e1bd7703556d0a9385772fc2843547d11a5acaf0af0469775bc6f3e45dc65c870a913661cef15d2bd0b674cbb66c3aa659c2fd6b16d5dc326b3b3e0bf334548bb63c5acb48c68cea9631ac9ace5782fa52d975dc14abbada28e216bea26216296a39772d657adedc99631e1a25585b4ab2fc2a42a4e11532d652cef2ee6584983f8b13c4a595d34c2945f976163296be98f0549a652cc98ab0732ed770a9326b595e73af20dd2ee5d82ed7b19d5bc0a10b66685598ece8569a6858ce9f22de334c98698698d13859d09931d772bc2f663c5f5772ea5082eec7a9a31eba8c78ef3042ea8595abc85b98f17eb382ee859421a6b38438304a51930de2bcab42c284439c2b78b78f92dc1c2bb97e2de77b3a65867ccb15634c2e4bb0699e22ed8f063cab34452cd302848d374bb2bc1426094d1de384bf39d59)
(br 120
(k 8 13 0x3d461c9f1872c61622b24f9ea669760ef334bf0b497d54d5324c5dd7d1775a4d108d19aac9ea2ba5c4c394261861c534b584f926549a2284c70608a98b4afa458be92e61826cb6846af27f9760c15a48596d31c15d30c5f8c75e4a13546441b43e9626982ec17eb198677830cbe8be93e17ea996b3bd870bc8b8952638b317e3bc33abb986688b1861a8616330cef0a984dafa77b0e2a65dc31d6b0b55f454cbb93eb69aa15a2de19a5885bcad30da70bf92663c2b4214cd5ac30d7d2241bc7787797d0b11bc2d65997e449aa69a920c12ac598bb02ac4ba862a48f0c112e61815324ca9634609de6880ba53424c8509710a3e97214d2e4b118f049ae23e858986244ad3bcd3061cab3449f05e48b58cc38a51822da5c8c32fce7)
(br 105
(k 9 18 0x1632de2b2448ce8891f45c4c08ac8d7b02ceace5785a4b7b3a0de13257ace658a185b87f1860991fc9b06b2bd9d5242ce54c7f17f2a62ceb59792fc54c5fb3a2d618b5ad6f0b68cd5ad8f0e0ad25e42e4a39776041c5604d2b1e5756b59c2346a86689d152be85f98f5dcb5ad213a2b4c7af219a16f63c9d5646b6745ac5659d04eaf213a31e40ad233aac99a15d264b58cd6040c611a3795a549660cd5645adc30ac99ac7a86578b599108716f2ee57857ad61532a4ae8cd2fd7905faa62cc2cd695fc21c264548b316e13a5bc4b2bc5dc438af2fd6732c5ac2d65dddd2fabf858cd2afe61cbf0d2ad6c785685a58f1636956b18f34421d815bc5bc2344e90a0b7214ad2ba2bac082b4b58bbafeb49813342142759d04099a568b70ad5f4a95e42da2eeae932274274d502dd5d2745f54b0af2a59d02bca95dca595a15a15a5785697e0892fcd5334b319f0cd5acc38ac854ad6c7a86a49c2181674604b904296a57819a4da922e254c136a4ad6408318812bc32c6f16f15ea384e8d114d2e4932c4302498a4ab2286579862d25ac3e59d1530538bf3356b0b55f45bcb897d2bd490af5e42e42c47d15a2745e48b0b925c2e426cb51792c48715e659aa7780fa4284b840a962a4c88bd90a688bc8409726a86a8b695d2144e9810b9166a58172ac90a244ad0be95a59ca93845dcb89811712d2a5842899574b52bc186bd987061ae215ebe86cc67d7d5e4a698f2e42e42ecc1565630a91592fa61cb954c62c6bc578c0b16cf98f18161d6b3bce7)
(k 9 16 0x2fa61c5f543027c9b5f4bb84b8bb9767fad213e2bccb16b29263827c5b4af0af42ccb03c93625c468a130c5fc2850b31d79026c9f1525245798e18e054ad2564c72bcab0c72dc5f83169b96e31ea185dcff2fa1fe15a4fab22bcf50b198750c1ac3b96ea48b88af292509860bf93e2bd9d0a91750a916e4f85b95e7c857ab2b38a132cdd0bc94630256454cb5a9245856467451a925098e0711591125f9660bb8f65f9465784e96304ea9263ca12b21634dc5b95e6182ce5f85fb3e63cb79160bf2b2b38b38a5ab25aca12bc16e5f85c48b2ee4f8b395ec39967080ab2a4c76040b35b4851432dabaa922925d55905ba9a304644305675645b54932ced017eb1b1eb88c085358130ca915b30230d790c12ea6755905e55b27cac861d6b2c4304ba98130e54c58c9b8224f91524ddb91876357d30cf51812ba2f2b18588bf5a4635591630bf63cac89b8bf51c9b16d2ba296b4963163296ac85297e5184fab2a58a5ade5a4ae8acac61875a4294c3b02a697106363c2c44dcb75acbb0aeade1b95656330caf18717e0c61ecaf0af13ebe858d8754c2d2162235635c4ba827d7509f52d7d018d870f62dc61c8d6b4578f95acbb1712ea5f4c78b882eab4afadc95361c5e4ad8adb1e5fc28d532fc2e22c65bb0e58986a4830d8f09d182bf99f05f4c356ca9b0e33e2d861db352c5bc61d4b2a64b8ae9811522fe565710a39522b2408d5ae21825d56b19f575791ab1aa5ac5ad752de574b895904b93aa9a925082394d14213e1aabc95325c5e4524a9b0e60461cb58c3aa6b495967412ea996b2b2d7865c7b2de2dea998752c7d32cef)))))
(br 133
(br 108
(br 166
(k 8 14 0x5cc5d94767c5a4a997161c2d65c4b18ac8728d35e57767c2d6cf8c8aeec091e14762c5dc5dc74af62eeb9b2232262c3345c5a5070ad26955d5dd970b905b99ab48b8adac38ae9772d63222f6c59632d65cc674c8aeeac840ae661cbb98b2545ccb69791523e8bc98b2343847999ab8b3e0e71e632d470cfad6c38b9979322bbb020cd2ee2e6a3ad22f2b58b997b19719a695775642b25acf9605af2bc5ac6457b0af16e2c62bcb939c2ba604af1692e2604c89726985b8af18b2c62bce72ec302384b1b161725b4508c5b22674598548cd2bd7b31d3f06bd8b5acb18c0ae65ec2745797b2ea2b258c5ba7ec8816e2044ab16b4833ac5ad26b56b0815b41d2d99a12d62dd7161c046ae6cfa6ebc8152378d19c25789b51c2d26055d191191384a92b228eb88b49792e2384810b59aa638575592d24a8b75dcbf)
(br 181
(k 8 16 0x26e618b90ee32c3d8832dc5d8274b734c1866e8b909d1ba2dcc71960c58b49c26393a598de16a2cc31cdfaee34cb18b198e7086988b30c3849b57438433a709522ba214284899ce4583393646831c8b3341167393a374bf0564bb2da604a51722dc2ccd30b69c25f8d38e10a12ce2f8d7ac65b4c70bf26d3f0b31690a9234899a62921ccc088d30c234bf0f534e6382eeb48a48279f21cd8118e4e9716b463c598c717e1ca31d9b5b42dc7997713618b5bccf9863164fc5f98eae91e16f5a43a5811a51420731bc4d8705a55dd590f30cb565931a50cb5bcc98c15a42d2b78b48b48e6c98b4b0207360431c618bb9123cc658735bd592759d1791751e62ee7cab22ea18e3ccd55c4cd0df99f5dc5a431d9b1714dd7b1376040bf5a4e185dd6966cd2b3a5c43858162c604c98cab3eb9aba17731ed28bb15d64c574cd5b4af)
(k 9 17 0x1722eab189b031e70b3a39cba902bb85c89b18e478a518b2f259c32d8f27c5dd6f06ab1e1672dcb789b19a06f5bc142b396363cc317e6e859c7996ed6861d671821ab33eb398f64d6d0e2ae6342bb93f1a15bd5d5c459c2e6c99915a41662dc658bf59c39c5783856f15e6982bc9d09d27ccb04d93a5fad2ce84f89f96f2dc5f9ba0cb25c6745995e1e65b8bf3342dc2bc9b05799d2cc62c9f96e7384b96f32c27e4b8b798b2ee478af0af2dcd3039caf5dc4d8ce979384bf5742f24084d8bf0ae9ce3327096615e4f83843cccd5a4816742bc34d6f2ea729715b54717509b17532cf92e20bb18ec98665933041cebd98118e9f85ed3f0e713e3046382258f2dd8b5d414a30d750c32ec5d4c75bc5f9ba062d3715e51cbb97e1ce2fd9f06395e3cc2fce10e52dd6f16f4fd9357467c6946945cccf873b4a3e95ebb8df9470c09c2bb86fce159c32a4ab3e5f8c0a7e18e0e91963e96e3cc316df98637a32c61aee15e70ade0b495e579ce408991c26989f2cc15e448b31423164d96e15e378e12cc384a113e25c4d98e31e1815dcae95e06f6fc3cd8f19b5dd6f17327cc30c70a12e6578b993e658214e72fc9d09f97616327e5289b2dc27e5298e12a2dc1425b8ee31cc3061b1615d30ccfae6316ba93e1865f9ba0a12dc2bcbb0b734c1761dc2de5dc5d9424095e2e64f9960284e122c5dcaf1767397e2ba25459d8b17363cbc83783792ab785daee6191a18e58c0fa2cccb15d284af0af17554cb393e1423cd3f1632fccd67559)))
(br 114
(k 9 17 0x5ac35407323c538bb3542e4d367ce7073a8e5cc5f5631471935dc70d6b2e6b786bd4729acf9961af33e5b45dc6bccf97b5adc9534c98bb9475741c351cbbb3ab795e16739c3bccb15ec78638a68b9a8e19d5bc5bca907d14e6685dc5bb3aae9a62d62e4c706756f34c5db1e578226ce97351cb586e56f1ad5cc5cd6b29a07d3345ad6f5dcaf06a8bb2bd8f02a4935e428e4d96e77996166152698b697230464cae95e07d3bccb0c995d2bc608cb5dc6e9ceb482ec6756f31c6982acc70378ab31d6f1912dc2b4c116f2d631c4499a2ec1c22b56f0893345dcbb34c2dc68cb79aa19d5bcd3089b7e2decb98e19a31cc98bb5dd732bc2841aa2ac34cb73343226697305991a2d2c89a62e660ade0baaee6997657b1e0a3af233a156c79935dc19ac797732631ecfae657835ebc97363cef05db3a6a4528ceb8619d2bd8f060b1eb996b179173705755bccb0c68f12e4708254568708af674be847aeec98634af2eeae89f9766a8c787f32c4fcdd39d5905bb3a2debe86756f19d5dc245750bd97d2e6c99772b4c70bd98e15ebb97616f31cdd15d0892f63856f34c32663d7719d35eb782b4af5cccb0538bb95d2bce713735e65c6f0a55dc9f96626e4d8931770de126c98cdaba5797331c27e63857ade374b706f1932ba2eab7aee2dec79960734fc2bc4d9962ee32c9f88f3544dcc72ec2d4548ad16233a2b4e111e63c9f85d49d09d5f45695d15d2a45f458976579a6b583bc638be95634d6f54d49)
(br 120
(k 9 16 0x16719f19f2e2b396b304bb854cb496b3bd8717e17261c01856725d712e59f2ee44d8f027c63972b38b5ab2524ed05c9de2e2bc9670a91425fac665832cc10b894232d590a694250c32d6907916208154d872c6bc8a6850ae2618608ce93eac8a53bccd060a8e37ab586384d9de2fd530b78e719f5cc2fdab5e415a74b1eb88498b585a8912fce70bd861912d68b793f574f50bf1de58ccb0cb2e6b883055d177674955a413f31c619ea2c611a609ce17e31d730c70ae98631ca10b997e73b7a27e3bc5f98f1cebd8ce996ac8ce8c7ae231e2da9fad62c6a9831d635dcbea926a83e8cd05999a488429823a4245591592b41f45f46195aa485693219615931cad1720b321c638a74fc3345c9491865f818e6195a47bce1820c79eabc8458f2b585b4f52045bc3cafa245490c33a4ad0cb31e2fc749620fe196ac99a17d1f45688d2a65484fcb7ae25cb9a0810bb1822e58f23c5642ac58b025245ca7e27e3225e54d2fa2fac79522921526597ed98738598bdab2304674ad3d4166be99d15a2c54918d1712b4b9254d3)
(br 105
(k 9 15 0x1e618111ab585cab21812d4564b951cf50d516b2d4234a918230228e4b8a92e4e70a49d210a16d6644a97209d304a939c524c305cb022a4b483059d564152c5aa609d172278a90b967d6b3d58f23c2b24e81bce12cc5645ace116e3ccad0ce9c2be8378e12ee2dcdd01bcb30990de63d673840875e4cd2ce799961d238419d3848751c5b98f0e15f573054a8e33aac85a4b31562b421cc7aa619615a3059d5644704c89d52435a4797d33af3856af2b5823c59953524ce9963042b4e1322ac811eb595a15aa9af22d654ca90b32e5cd0d79695ac62c3859d564c892a7aade15231cb38b697215d2cc60567059ad2b68b586cd6d59cac8c8a9a5c9ce16721cb498b1671722bab4ad62da19a3165cad22c6c8a9a33a664890bb166b48b962cc08b39c2316bd991564f50ceab21af6043858f32ab5a929f8b384099a30c12630d733a43a5490850c79473321875a56b17116f51cb5af20c75ad59087604855cc2fac78428a95dc63cf58bbafab5a922ce2ce549967097e2f210a5a8b78bbaba0fa5bc2fa5a91e408538b939c15d5ece72540f22ec4baf62d45a4beaba598bc96f3e4d5031b162b22045496b5e4cd06054d2cc2345649d2d213a5ec274cb1e45ec9105da9a5c9aa17d564b595a11e5485c8b311228e5482347d112644813340995bc5a4855ac6695d2d4f50b510a04689e29233aac93ab78b49592d62b24caba29a2645695214909e4e85696a10e54afa5982042b2418635dcb30ad2a4cd0b509f93aae85249d16a2d22d26a92a2656f02cc9d264a904097e29cb689d214214a498116b2a4ad0b30ad2045499a359c20b72b4ae80d6adeb48ceb02a493a0b762cb9aba29256ad60a90c8b3ab795d5a5470b731a5743023849d0ad2459d56437e6457b2d62d213a2a58112e152aea8e34a605871910a96045a4c09912ec2a55d5dd4d3a4af)
(k 9 15 0x3b4534b897917958c5c4b1ad277870ab20c30f258d790a6a7eac85489f3b46a4bc858d7128e5ad7317315d0e7ae6b8982ac8b88a3aba2b2b5827ca6ae25c8a99ab30ebcb02779422d60f209b5ad69152638598c331e6745fab218b286c78bca8e28e5e4c0a9a2e263c575815ac61c6748161d4d2fa63c2fc3e9af15d5e54718b31eb8ad216f2d626dc115d0a13045ac896745d57117b2de316b5b02142674704a396b31e1126188631d73564ef0b30c099d4dc5ad7902dd635e45cc366bca8eb484d84fb3aac8fa779f228e5dcc78c08c096b5e47d18f2b2a19e657825cc30b996730c9f1771e62d65ec1e450986bc87c83c966b495e0d55a45c8c889f16916727cc8a7e2d257ab2102bc98e0f91725e56b029d6b61cc7ad22d26445ad79316a38bcaa617920c5acb7a6e2f65bc970c318b18631ecf93e29c63ae606111a644af1460f24f90215e2d66189f575593bcf5051ce12d6564af0baab2768a39812e20579021deaeab22a4564f92e21d72b25acef2de15ec7ad2b98fa2e22e2c88708c79de675590e12a4a105295238403f9827687697e5cae212e1fc3049f3e451cc7863d472e23849f0e12fd6906e98258d5959c097204ae95e0fe27c5f81e55928e2043e4a52d62a4af384102578793cc2b2b785fa8e6ac5acb98c7aa628e5acb9adeba86cd5361c366a994730461cac96b58cef5e4cb)))))
(br 163
(k 9 14 0x16963c2757f0ceb1e5fcaf3643acbf9962e659c658af3340e516a6895216e6c84f8cd1692ce2feae86e8579ce27cc10d9334b73ac1d6b383f8b493ebf98f17f2dc2acaf32d970af0c13ac2e67599a376758e51aabc852d7f2ccb98c086aaf2b78b497363c2f2cf96f31eb39960b70b997f2dc7b3ac6585784d97e2cc5b9aa6c831e658d517e18f5e45aca9304f1169152728578b71692fcd939d6d0cdae6152574d90852c427e3e8bf85aad26c83f9967c83e48d1ba1ba5895e3022c4e90bc8c89673a4af3020fe6585fc7045c98f23cf51621122d25895ecd85fc7299611e0a923d693d45a423ce52bc8d2ac1722deb491e1692fe7a8de1b25b84a86d0d60d65b95e6a8394b11f216a6a8b795d3a416d17e78ae62ba748f921429a788579d2c082fc5b56f3c4728b78bf15e6a8b79f2658be96f05a8a915e469560b31729f85e4b31725b56f0cb2bcd53d4870e78366b3ada5c462c5aaba372b582d56752d9f23c2c425c5a4a90a9694aeb222ba5d463cbaad25a85a4b55acaf39cd3)
(k 9 16 0x16e2f233426e1e2b99162757b1522ec57a9a374d13d45ccbb1e22de57b3a2deba97b0af2b2a687aab611e32257ace6987887a8ac95e69afa14d5ccb3869adeb884684d9aa11a6183a4dd197674b70b998617330cf116917b27e58c549e23a4bb06a8a12fc2f257ada728b717f15263a9a7f82bcb72f619608b214d90b75ec2bc7898134d8f0395790c89a639434cf15cc34c394788479a6b4ac6c785648530231e72830d8f1a669ccd9e2bda9a2f25a434d595f40d3534c982a4699b1695631635b43657b63cc39675c4e705bcc331c3346c9fe2bc1ca7c9961ca1866c8af39c19662cb39ba1162bc1cc5f8af2746695d07317e1bf1cc6595e6e8ae8dd31cd92dc2fc0639b25b8749525796f0f12fcc31790728d92849b05f9166185f8459ca334b306e89b3546c8549865784d84db0e6386c96e7f82a4a717e0d52cc574bf0bf2a4e51790c32a422ca71666c83fc8b2dc3c4658fe2ba0b3aba64c8d3645e42346e95d364a92bce75ec3c45fc54b0209b152618b717139cd918166436416a6199a30e728c70354ba99a365c10dfb0e66ce532e598728c39b93c59d52466c67d6731ebcada02145495d1bccb1eabfaf261ccf9af0e965cd383786954923cf50bc97f1bccb5bc2d259dc108d0b5335490f55b453b1e31e07490ac7b4a16ac08acade0bf8de6a96711aae82e63b8b563ccd2bc18f2f20d6c58c7b2e31eb386691a7c95e2fc2e615ec08cb0af364f95fcb702fa6a8255972c5495bc0cb3c47f1d23d4b7afe2de2145495e2dc870f11670f10f93358f3d43c4ae9b20ad3a46746391ee08b4b2e2b2c586697d5e45e57b3d41bcae8c71ba6cade0f51bd7f17e18f0de5bc7c97f1ba3585495d3a4af30c2f22e211a5a8beb4edc8d2987634382428b684696d2a5b9054b4e2d4dcb4a1876958d63c8f05ed8f18159c8518157420ca92bce734d6b)))))
(br 164
(br 174
(br 181
(br 143
(k 7 12 0x1891aa17b3545b99a095364c305edaf0a95f42facb96e668c35dc16e66831da530d631933065fc619995b42ea3c4ab354be9850c3624c197f0dd2ada50ce96d67cbd97e34e1cabe8cf9b233e5f4bb39c5fc39d972eeb48598bb1361862eca905490626c5d8bf2bc26c26cbd97e7285498e15617ebd8798c32a4cd6bcff)
(k 9 18 0x799a65ed7716e2ac564d5069aeed488b8ab67c35ebbb2a6043cc2dc66cb73363cd9d35eb78cc95619d55cbb8bdade6a831d0b4dd59159604af0c91c3354668f15b434c5b821669ade4dc2dc7397f26ee195e6bd630ed0f1332b68cc84a84e895336b79b21e2638b79a61a666ab212a6bc9bac66189f865434ccd1ee5595e3bc16a2f4d79a635e6384a95e1a65d81a4d330c34cab23c222bb81d4d35fc31c254d52bc3553f10b1a62ac61ade5989f869adea19ea0d932c5f8cb8bbaf65fc33a5790b1664e8b734c334c30e55bc9f96f5dcaf2cc5dcbf16e2ee618bb96a3dc6a46a4bbb3269c2fc59ade2dcd305faee15e4d99a6a8699810d519a3dc27412a599aa69aeebe82cc619b21ca578cd1ee9b86a8579865dc15e30c1b28b89d2ccd51bc2bc6189b1963d8619263362fe66d9d072b3a9b82bd370e19775bc284285991cabf8de4fcb30a15cc70cb783a9772ccd3034d7f2dece97e8586a96e638658d316f31c669567086a82f4dd1a208d354bb0c4956639ca16e6c8354bb17e3742ed7700d24e956ce98e286618559e6668384cd0f10bf384c70d12ee31c344bb8c71d431ccd1160955dc63afa729667f86a87f89b97e6c84dcbf0599367f9ca17e3fccd07f9b22141aa659365784786a95e0ab23d9f34c070b5e618c497b35a5f4cd9a6335e55bc5f40b31ca70b325f46bcf12fc5f42fdaf34c1c2558c319d1865f838ab4b522f665d9b1b735e382558b35f430ccd34d6f0354394e12fcb31867faee1ca2bc1d2618618698c33066fc6f3841a5394e11973365f4d32ac1c2598d299b0e15a41669b8d33959d42d6f0728be97734cab0ab3541bc5bcab3844982ac578a95bc70986d785dd6d1522dc2742ccd5384ff31d13))
(br 163
(k 8 16 0x6045e4d53320b3156728b3394ea8729c23acff0af2fc778e13fc3fcab334d385bb3219a78b060ab3543068999f5e460d69302c98d78d19af60c136c18f31bacbafa05f956166669fe69c9b97d5ec19b354e10b30af1ee5586a8beaf269877b5e7a85e4bf0bf2bc599fe1c275afe2f21a2cd9830e117b2fa69ab210e111156ac8f32bc342b6b3e66821c579a635e658b33d41a2334ab0bf3cc599fe0d2b265597d3066bc336bc98534c66c698cd9c242cbf44c16d66c5b8f675ade1c217ecd8cb9d63a235e699e20d31c2156578ff1d6cdb320674e134c384d69d6cd870b0664cbdade22617e7882dacc97e33a578cd3546b4714d6b3a5ecc1870b26b786756d0eb15ecb97b3fd69066b2e1ea1ce72a1610b67cb787aafe69870af6be87084a95e1662fc578b73942cc5f9e23342fceb4dd77)
(br 166
(k 8 14 0x306cb98958c22e40b3e157394b9ab2192bf8bb8d91812ee7086c9ea19b2e6bb8768ef45ccd69c2ee274152bf9c2698275773ac5fc67cbfb7e33e605a7077a2ecd98306bda91ab704deb2e1ba708c29c15ed773341d617e898bd99a12a70aee72afa19745c7790b06393e2fc0bf39d9f395891ca5f4668c916e384af5dc18e85861b3e605570e51d63d4385815fc2ee335135ed370768cfafa898eb1ea0c33646a8e50c30c1986ce91aac87a9920ef2c634d1730632ebb99a7886253f0e11590dd605730b36a59706acc75cda713f17d50d9f17333ead86a5a519f5cc69d815fc65cbf8bfb121c2c1870b5e17f30c5ccd798e16e5db4eb18d49372fa26e2242ec9f1bf26ec48ba8669ca37ed5afa0fe6245f4c769ca91370d599a3957d2dc1892fa5f9ca13a3946a98e3645e4ce9d670aee0b33023a24dd853120cd6bd9d19d5a430a59afabb97f5ecff)
(br 172
(k 9 16 0x1ba2ee284e104f98e16f2dccb18616f1fe0f6bb8c331ce127464866cd50b75dc5ec2ace10e117a5bade1aa19b6756f0ba9560e166d9d5dc9d1a916e2747a84e9c2d383d4ab1c2be9a63dc2ee638bb9fe5bccd87fb4e19534ee09aa31221666cd519713f3558334e384c49af45c17e70a1616ecd82bd9b3cd6f032e639c223469b5e069b82b7b36bb83857729637e26c345431c232e66cb760c2dd633fc58cb7870870b82bb86191a1cf5dcb70e117718e578bb98685a6ece842ca1ae664c33223c5fa161c264cd3b2ebb8b9977614664b18c1b3ac4831c7f9c234d811a75ec2fc5986397730c3a4694cdb3a8585ecc31c2468d38cdaee69ade4a9b21c22bc5ecc489d1b234459b362fc624bd19b3124685b8b33556f3fc58cab93739c2de658688599aa2f42ccdf98e136234bb17b1c2be9fe3366982ace10b33fc578d304a9c2be9ce3461aacd8bf2e65baee19b31c7085dd3713731c2ae6597b3542844aafa578578b704a96e2ac7a46aa266382ac57a2665807d2844a956638bb96634c33a5599670ade859ca1b21432166c86c98e34d9d0bd3942265dd9d3443acc90b18b79633644e8d1674768ce95661847cbb91a0f7116ce97a11a2f46992a27432ca103fd772de559ca0a31421364f8fa1365e89d0bd13e4a9b21da64b121662ac61826d891775ecbd19274842c3fc8d1a627cbd92a11a558bb9851fe6559d0398cb0bf5ed13394d53c427c32a798b70f32acd516f30c69c68cd7aeabb8c199534e214bba2e079a7e22ea5b061e2c986951758c34e61ade66c26ecb89bb825b5776742eede837acbafa15628575784284bbb0a6545bd9d08b870aee3cca172416e11a7f9ca1ba618be9da3cc790b997569cc28c187faeece8ce9aa33a16e34d755bc91444cd)
(k 8 15 0x13a1cecc8cc8af0578e15f49d11e18e324709fe336b7b2e13e16e7f96f0a91c2beb1217a33a54ada13e2ea2fc7985789d2dd6f1aa0c3374344549e62da758758b317e709fe1861ab3ac769521d63b4b71c2be99a19711e7582fce139c66cb998e2fa2a41a2de9a72dc2cc4d84697633466cb75ec674bc8b35b41665f8c71bf34467c4d9aa709fe7286a9a71861866bc674668758e12dd9b5bc3ac708478eb1c261854b125ed7d06bccf91ebe9ce08f5f42d423ccd19d5a4624cbafa5ed6f3ccd3056c649b2cc819d342708c9352cd9a6b7861a6e0bf28c30caf1767f85485d9fe5b4698b7b3a27c5f8d36842bc4e8409a6e2861a223fce11da6387a81866c9523246a96d3fc698ed3c433e5dcca99935439c5dc274d5384c09a6be83fcdd0b31755b4ed1a602849d674c716335417e7f95e1aa699c232e384384d50ff50c26cc09de34c1aa34ce15dd7d33517)))))
(br 186
(br 102
(k 9 19 0x1951d61d6394ff15358c3cc30c7585098e32d970ed2cd7715306aaf631cab1d63cc1dabd8dd30c9b043aa651c4f8cb9fe33651d6f07fba223c54cb35dc35419627d8f19d2f2bfaa64d831e5dd9d27c54ccb16654ada1d61865bcadb8258cb68704b35dc30663cadab234a5c56328e1fe1aa122b7b362c65bd371375ecc38bf5dc2debbadace8a386a8eb565792dc51c7983cd6f02459d5bcb75dc16a47986186186ac96d2ac244438ab0af0ab51cf51866a82accb0b51563f8bb91e2fd5334c0fa3e4dd05598e30c3b4b196e0f632c5b9bacb87693609f05f8ff2de5998e32ced0c95e46a8559bab681fe58852cff26e4f97632c1fec38b130c52d6d09f09f54c3e4bb3e44f9531aadc85acbb12e588564af52c66c6ccbb0f95ac8b16326c14b54d5932c4dc3fd711365f426edcab226e54cb130d9d0ff0ff2ae5bcbb1535642b2a98d5142658ab96f30daf1a72a62ec69cb115926e54c9f058aa6564c3061aa64d84b9870736cc5b4d52de65af2778558d51de06eb3e619fea18a18102a98448b5ada6a97d2b2ce84e8d55e4a19de69a2e1d61963ac2a4c318e26d970c316e0ed534be9710bf5acff5ec19d5dc2fc5d9da7f8bbade1ca6aada03491e618b716f0af11eb58be9ca558728618e523cd534d1301cab596e6a8b58e52222d61e669828cab1a65b82adc11a655db319b0c31eeb599f32655d4305b8f35ad7b5f416e698cb8ab5ada71c117d50d6f5dc07697b5dd7d0f919b30d6f2dc32a17d654f72dc799aa32a16e3dc55c66d7730d7d50c2de2debb8ca9aa799a6ac863c6cd7d5dc5585dcf3565530e50c32f67685ed773cc2fead8d299b5bc2fc6a8b15ac75d7719b5ecb71af33625c5586556b16b5dcb78578c32eeac9e6a19fe2d617f2d6799591ca6a8888e55dc5656f17f3261e634d9b19b5bcbb8438d563d5304f9ba2eebd8ac9b21625ece50873b4ff5b51f)
(br 114
(k 8 15 0x1426a9892acbb86596e05d9422744896e738698d91aa0692b4214b7922224d108913a65a1619b6245d96f5ac2dd770ef54cc70bb2fc6c8599a20ab2a4624559661aa4d8c71de18f336ac85daee5bba62b21ce176564d296f2dc2ec9b65c565891ded385f46f4ca9a95aca696d0a1564bb05d9aa2225659b312d285da96bd9fe1fe0a598e2ecb682ac5e98ec49fe4d8624bb94726ccb1ce0fe13a1125595e27e0ad5645e97d5bc498ab31c2bce70bb8cb564bb42c14b39c3fd773442accb17a54868d6f31e2deb582ecd51590ab5dd6f17a8586a85f4b6b36b7a8e39cd344c2dc588b6aa616f54c7fb1217d18e5b85d9fe54d770b71a62ec54ca939ceb)
(k 9 16 0x5ecc944c32a6a8a597a7a8a5aee09d28e3022b56b3a42bd7d0639532fac085dd635bcc30bd15644d6d08f2ee2043cc61ade09342c5acc331c5bcab023cbd156b7a8e0c31772ad6f302a99ea5a84e858cbd98654d4d17a37430d6d2fa16d1bab594729a1665e447aa61a363c156bbade30e06942c8f1692de5582d48f54daf05a90e599435f4f52a4d31532fa2de0bd5bd532da50c5baee2a6a3828ebe93a3fca9ad217d17a31c0d7b2ebbafa54c6954d3242ee3e89d29a2f4d31535b5112a4eb05bd175dc18e3cc5dad67f826c5b9fe3acc0a9a54c44c5ad1729a1367f9530ab8a3adae8889ad6216a981228997a274f916b6949b8d299b5bcb70d32742de5bada17a5b49b0ff50c5bc5bc9d16f3750b5659d09c11e638529661664f9430638ca9aaac834d591e6b795e28614625cb78bb2dcff1d62d233a2f5771c11a521634d9d5646745e87498eb585bd791fe674354e75b51314c09f22cff0f92b2618eb19d0eb17444a2632e50c4d97b0694ff2de61ac61861869b85b839ccd96e509feac8eb3746941d36a5a5176604a19fe3ac1a9284ff26eaca9ab8856517066c5eab232e564dd3125b9fe33a3745eaee0bf44c7a8c30ff26c5bcd35ac47c30c4d88f9872e65b9fea695356cd9)))
(br 182
(br 120
(k 9 16 0xc3ad662464ca58695575f463d4d1c91872d56b0c98b5b0ed8aeeff830e326c7ae230ec497d5ac5dd4d6f47b87f97f1b11771aa1fed8ad654ccd1bd1ca18163ccd17f19ad28bbb3ea68deb1213633475b2619a19acf9bf5acc797b2de51d131d62d65bcc30deb0e5bc5ad7b3fc8b0ff31e5fcc49590e530e28e2d2bb987534bfafa31266c5f58715363c5ecc398f5348b0bea263123555964c51c5357707f1875344d8d345ccd794b30acb3234c694b196f22c065aded2ab22c65ecab9771775f54d19906a91e30c69b3e1ca184bf0b331e1bf6f5873fd6b44c0bf214ff0ef0c7ac66199a18604da9a66b0e159215990c399ad293e31e2fc6386c98626c2e22e94a18630e7799a5a8d307f8b5977334bb0a999a5f8669872ee6185989b10b10a6898e39c176469b218631e5acac99a69b7a8bb3a2a644c6956b1bd5647586997a2b4a68c797f625bd0c316f6f46a8de9a6d28deb0e6647bafa16f5f4564beb1e1627f9ca2fa16b22c72b8a19344cd53125a834d770b12e22ad472a6336b58c39691472d65f4b108508f34cc91bd2954d0792e222e534810c3156b581e45d079214a52b20d345cc797d2d658b3a04db0ede9630b11866995a040b3ab48ab1172eec385c547694d53357918f0e718f2de61b7a1865a81865a9bd19ac78d30bb0449a6668324b12fa619de186664559fe8ba861761aa638639b21b21ca6a97e13630ebe9921aa16217f2acd50cb2356b0d29563fc8bb2a2d622e6ab1e22e1ee5589f60c0c961cbead65a57706591a0cb27c799362ac1964084499269aa66685f8e70e515315a6698e5286c8ce8234d569454cbb9a6669995651f)
(br 114
(k 9 17 0x5ed9b0a399a6ab6a3367f86a86a8234ce9c10b347dbf5acc49773fd871475bc2ac2bc479ce31c5345689f97f31d0b0d3055a8e15615632c2bcc76750b5656f0911322b2674c797d1ce5ac5bd4744c15661cb314d2b2ce8923994b09936442847d6b28e2dc913842bc244b716b2accd35451c2acc3ad60535872fc564b714b2d62d68f97646b7e08d2ec11a5d8ad136ce8299660b3176b59952fac39aa27e1662ad7b0a961c5d8dd0b347ca59ce7fb4a1d6a98ca8e29b95bc372bcb6a09b2dc28c4d9febe82a46c8bb9a27f8bb0bb9fe6685898e1763343fda53554d044d9b31e5dc65956336ce8ce8852de2ac22d130ab0ab674cd3542f25f85e4bf33416f674bf19d156669667f81ccd519a17a2b4588a96757d51c1c25f870ade0ab2fc75b1e1268f8888ab28e63ccd051b3a2de599fea9ad21c22865cc738e094314b675770b30c4b82858dc90b6756f5642fe44c67cbf97e15e44d8f2ac39c47d8716e2fc428cf8852ac5d9aa34a63ad605999615e5fc428d29566a82ccab2fdbf1bf5bc156d296f2dc1aab78a95f54702fcb33846f4296b78ef07d5f45f9c2ce832c871ce8faa62e6286ac8dd0bc8490f20aa58885345bd17b36454c4c98e0c717652c993542b4234a904cab26888504297e5b8d915331c264d538416b47cbf1ba3646883656b2ec893fd99)
(br 108
(k 8 14 0x31eb18cead61cf63d5928e2c6b886fd5730e33a2aeb88a6b0e6a8708e758c65d7b0c31c2b88d996b61cd547c5655929a6ccc391a6ac30c708cd5c58f6d461c63ca397f16b61d9d0cd5e4a18535630891c2b594b0c3ad6bda3e7f84fc8fad60bfad68f85d8cd9875acc4b8229abc9fec08d281a3564b1b1e2b2cd842c6a95ec1b4a22ea5b3a61d6f0ff0b891634d9b54c0b52bcd519d5bc2ecff0bfb3a1d63856f0bc97e7fa8e33a3246688f8c915263847d871870a31764099a30e549fea6851d9d19d3fc384738b333ac7864cbb97e63db3179325535a42eed59952fe2e6f686aaa61c26945aca59537b5b317706a96f69559070ad2d6b3a28e2f6b595315352cceb622863368f99d19d2d5890d519308d23eb5b5a1fe16647c2d51735595047cc7059a3ec98ff5ad8961d99)
(k 9 15 0x3846185bce12ac1c2a39d63fc1c2a689f22e6385dc102368ab384d35f417923e429c2a98a99ee1471473542263d5475bc5fc6a870b3a28e56afa0fe2ad5334c17f5ac4784796b5f42cc47b1233a3855319d3121c2a996b2acd36047596a1da1b52ded89537045f4382be966a68a994d5e42a61de3dd7d23c5bcab07697d45cb598e3825fc2a4214b17b42bc429c22facf9fece856876b3a30e66d6b0568a36757d0b5afa66c65ccd8e154d4d47c0eb6e5870ff1e6578709aa0811c25ed6f1aa6982de6a9b53d45bc204d31fe70855ca19aa0ab2b4dd0a19aa778779870a58bb97e579c2ce8559770a19126a9a6bea2e0ef1e630ec185f86fcaf31d776d422eab8578bf0f323d771773542ee51956be8d5224c358ccb9832f65cc2bc5f5b95dc9f867440aee2cc3751f61cff5341ad0d31c2cd8ab5e4a18758e11e61c255b3a33667457aeeb7815ebc97e3ac3ccab0af1d6599fe0cb1a62cce11561a6778f31ee6aa8e2ee1ee1acbf0d33bc3360874459d34d6f1631a633a1c2deaf2c78618ab09f3ac6991e2ee2fcb798f2cc5f4c78c90cb1a6116618459567085f8ceb1eb18649ee1fe5dc61861ac6324dd47d535a4cd))))
(br 166
(br 120
(k 8 14 0x3025f85498e0e718ec39ea0bb3fc61cc75dcac86387f966b18b4afe5ccb899d1975a4c286f57f30ed2ac60c4b0e58c4e9523bd8104dac6ac986077916b19a618730c2fcd3065d8730a675632f25f430ece98f5a4ac9de17e1872c4ef604cd16917967c5c430d6930a295630d117d6245885ac76afe2742fcd330d811bd0b1946c0ab285822c4f89730c5984f97632c17e6a8cd07faf62acc70b5916618cb26c1712c69f98e1ca5d8b497e356618cf8bf32d0b09f98e1a2618c916930258ccb1ca5482fa3358f0beb4e2257723c30c5997e2c651d3f34d13)
(k 9 17 0x2dc4f98718730cb99773847796317316b47c31ead8d32e62aebb8ab9775ac5dcf77042743d4d31bd5dc674ab95e2eec39460bf23e4db56be85ace131e61c5dccb8d331ebe8ef54c30e549732a61e61426eb4a2ee70870af63bcff0589de2d65b97b16b385370c497b5641eeac8eb5c40cd5c4d505b9aac28c38709aac4861866b56c78c2afe074afe398892861125497b1c27f82dcff69d63028c4fb12548c4973077694b72f638430e26cc3074ac61c234d6b0e142cc769c2dc3fc28d590ff58da7274366c38d30c338485aa60a31ea30c274579c2858ab96b2a4bd8519ab2dd376041feb18eb15326e3fc58dab605b136430a898ff15306aaf67f89b8b19fe1a6a9aee668898b99fec486a56b0d5070b4e0bf16e548bb3fd8958c44d7d0b19fe4dc0b19aa9f9371cc659a7614b98d3af62f6c48bdafaacb4a72813e549c22ee3ad131773d427c558bb9c22ee618b71de669a911718342cbbac619a18f2f65dccd1ca89845d7f2ee2eecb877b0e1a16bcd48cd60c30d8f58cd50a908f952708eb18f1a6898478eb0c715e1d61ba57a8631e2fd7b0af38417e6a88f946224479a6668f75dc18f44ce10db9810d315e2f26599a2f2639c239c6acf71971c1384eb5dc9d0558bb5dc1a25b8ab226669cabe8605972fa2c6c183bd8161c0cb9a6c09c2c7866865c32c6199a7086059734d1f0ce9c242cbf0a911f0cd27ce163d7754c37a488f50c316ed48e104e96e385810a19ba1565b8c38ab0b35dc2ac598b591661cbf3845b93e28c558a930e2fc5dcaf3cc374d28cba866182fd771e63557b0b19867799a19a5d8548548c93841022a59d2f22eea199a758559bd1aa37a5dcb70cd5ec2eece9a10cd1aad4854afa1ce355a5384e53fd69))
(br 190
(br 180
(k 9 15 0x34c2ac174b516266823e6982499ace93a19a34cad05498134c604698694c3b5e6a9e20c39deca99a7a83458713a3543cc1ab674519ba5b8a59de0fa17e598ab38451c6f56f50ccd19d0e11121764e8b11aab58bd98f30eca8c3b66729fe13a654eb0d79a61cace8eb0a59a616e698699961749d1ee0fa3442e96ace8ce8ce93a729c219730e7856b057861b0e708d31e28b98f33416a69852cd32747f8709ca30c758f50f303dcc965ca92f62dc5ac9d32c618e51ee1465f8ab38415738455a2e2dcd3334ad16f16f3847f8c31763467583cd8719b724cd32637a7241c272834dc93356b0d35fc3941caedb2a19a274df9c2ce8708cd64d970a932650c52c2fca93843843747095e09d384ceb5661ccd0cd18f384e50a917e5fc334ceb1e69b660bb19a7f830ccd2746bc2cd9d31c16e4e9a6bda220bf8598ab5bca59ca0951c16b4cbade699c23c4384c30a59a62ec3dc699e27a8a18d30bd2dc15e4d84093e2f21f49d1127099a6aaee1a61c232e3a6bbadebc835488af210b5e59363c1e20ad0d3354f10ad1aa72ade1c21c2b799ab58b7b2659839432a729aa858eb19a17e13a75861ccd31c5a85f8888ad196b787f99a729c215a3548884446aade2de23cad0d515a2fcf10bf15e66ad669b5e18f1ca708c09e216f384654c79b33947895a1475bc5bd6b2ee3fc2bcc3b1e6685acf12de19a728b78728d49a6335773843c4709fe366654784c98e09dd6dd7763c9d67513)
(k 9 17 0x5580fa70aae3d413abb8c709d1ce23d130cab5e11e2adc13d56b19d1ea47d5334c758ab8bbb4e15355c54d6f0cb870b0e3bd1756c2ee7bab2ce813a70b0e1c27b86e84e8619161567b9c2568ef19515a54cd35accd6041a626c1a6b7832c698fadc8354bf26c3545bd0b31c34ccd5ad130568d11ba312638cd1892ec0e6143125c92cc4d8bb0f26aad67f80d53127086e96eb79fe51c1fe3c8bd99f296e49ce1aa0c7354e114a13631cad0ad06395a355e12bd0b56406f15331c2de858fe1668f847c952fce106a9562b4cb384698b70d31ce8590e0a95ac9b0c72940cb1aa1b45bcad5ace12bd770c71962ee3545ec5b9ce578579a62ee54c9b17716e31e739c209d142708d50af2de2ec3985d90e5689b42c2b4a5564564548549660d16f423e569c25f8ac8b7aa66382fd6f2b26a8344625595dc16ebb8ca9aab59767f83854705dd6f34cbd8698cb0d515a5f8c73855906745697e32c698c738464c9b5ac564196acade31c31c658d35ad0b44d993941ca3d56b1571d6ca8b58ab9a60d35ad872de89832a5ad873fc7a84da26ad86998909d3542166a8d11a6bb8ad8d397b5acff15b0bbaae5acad9ea618eb03d42b4a542d570d31ca35e2f2cfb2ab586996b6251366427456de12de069b4a33a3c868850de1694392b434423e6495a28589153355991ee0568f2284d50790792b44e8a5142cc9caac8a985e85e9a617734cc90769422f4e513aac85bc31c9b1a689834dc13d56b01c4bd0c91a24aab2226624394ff5adc50d794731e2161ca6bd895dc64d7923e18633472a86ac8ac8c30c342d6f10b1591fec4aa61a62ee6685f830cd35bd1309b3fd6b2b5bd0ce9523bc6ad0b07117b33a5e8a9162274669a633a30eb79731531eaad833a5e89534c28c4a84594a68ab22262a67aad62e6d5b1207a9ce2a6689ab42c54844c226bbb5e6747d1d626c6683e8b591e619a615334434ccd47cad604f1))
(br 180
(k 7 11 0xc788b99a3ac89889ade0cd3bc549973fc1bd6bd950f12ded682ecd507ab5a788638f1335631bd1de37271465cc3b2abd9fe1ad6d47f8858dcb7a21665dad5bc2ded299763d135ac32a58c89bba5c444c216335c358c7f96f6b5831ad2de16f32c372cead635ad1ade69a2615acc8b79d61de5ecff51c674ca830c6599a77830cc78ef58cd30ef0cd34db31ad42d53)
(k 9 15 0x5dcb5a262d67a861aa6698ed1d60b19de37469ae251c3da6557b0b13bd6b0d356447c2c4cb8779a6ceaa605b9bab59591de54cad335811470eb1fea996b31235e5acbbab215965c5ad7b0f542cdd153153153153565971532a59d2f61ea3a50b0bb96e34c5ad7b0c342ca997a2a60d33a5972f61423a50b1526eb0228e564a997b33444c758a519a3fc33a3fc6eb021fed483fda9302bf8bf8ff1ba7a8c09132fe66ad62de2de3fd6b51c7b43fc8f8a33743dc538a32f46687485e9aa16e3fc3dccc9aace91aacb4a6c8658d317719962458cd345c3bc35446876b12b18b194734c3b4c786956344d0b5c41a6898ff23e1a63bc6b48f8cd1c3675b10ff16a1a666834ccd2b476b927a99318f44c7f8a117b3342f67fa3ede8624ed13accb2a043986b187797b3fc7aafeb58618e919634a6a8654d52745c4b1a2630cd30cb235a57b46549d0cb0eb32433e618eb34c34c8d6f4ad0d331237abd9c90ef11f34c47d7b7b4bd056992768778d317b354cd56430c2cccd047d9926c58dbd62427ca906716328c699de3262cd0b54cf11630caaf61baccad61dea98364bb6f42dea387f8ce98e32dbd37e33a5eda93c4354638cb64c1a6625bd5bc3b469b32b5a260ff2a6bb9473ac31c6584682bc8d2964c8ce94b0c717e34c6597b6bcad6645e8859ba3b55905ed776c4156698ef05d9fe2dc55af6b582ac77b6234d532b2668222668dd05b9aa39cc490b58c39c5bc7c9a632c6fc7f98e1563fccd08d2de335a944d6b0d91961226a84887908598e3095a1636749d17a1aa6687f8cd5ec42c15a3988d5ac9918919a26eceaf21221e44c90b37559694e5)))))))
(br 114
(k 9 17 0x13a1966e8950ab0d118e4a9533845fc366bf9976b45cce731e5ec44cb1afa0ff2dc2fa31c668d13fce15dc22665c689febb96b38419abb96266c34c708ff2ac2ac4e82a4d32442ac4e9c21c25ed7d39d8b0668c71b32fce154d9d05b85b96263862ce118b334ab0638691121cebe95a1ce364689521c211a5599a7f86685998b0be95ace9c22ad535b42a6558639622fe5a4c596e18e10e5b5530cd62ceb0c70991a72c4d30c75ed130ad1a92ac508c596e2a613a54c638ab1e462c21d535a4cd0e718b54d4b0af0a12fccfaba708b485b4d12ec5dc5ed4b31c3855d05591a18e2fc568a33842ee3c96e1465dd6d0bf2daa999a7faf217d0d354da914a0bf54d6d1692a66381ce549565f42cd370bb96e638b48b496d31a54aa62d231cbe953574e10e126e1690e134d8b1695b4ab16d16b2acc72fa8986346dc2b5a55a4a92ba5e45b4dd01dcb715ed295d15228c294b69766c8538ad15e0e65582cce70b49a92fcab15e5482ad6d2ec2ac294a92dcd10c5b7e2d2d485a4e15dc12a2947b2dc3855331cff0e116e1772042ac4091a7f8b10e1156a98b49531531695b4ab05bad22acff2a45b423eb68a12a5a918b1170a99c243854ce12ac234708ad3fc690ab1622d22d27f858b6234adabc99ac884fc638af17e558759472dc1856957b1732f6c58b5b1a18f2fc3345d8bf62c5ecb75a416b4fcab66c9b91a18e4dcbe89b97d18e08f34c9b95e5b866828c5ccb3384b68b996e638ad95d12a2dcbd97e1c92dcbb3fd770d30ab2ec2acb70b715d31a5a4e12fc2fc5591e14217e6c8558b7344344b31767f86585585d9fe5bb4e0af2e6d28e14dc2d26887097e13a2b4d30af2ed7d39d59)
(br 108
(br 192
(k 8 14 0x47cc33844f8bb84a87d17f3ac5fc3e9c261825d9716e5ece70eb27cb91a518a152699b32f629626c538c5152254e10b693e1a67984f9c211e1bc5b8b993e2fcbd9862f66fc2156d0b89c2d48c396e7397218627e5ace11e663b160c31e634a2bce731431c30c9f0cd2bc15e6197e186739c22ee2b2618e12dc3857b4dc30cbb8bd93e17b6141ce2e873af615e61c275631166192a0ba5ec2fc9d19ace8c58c333a23e73ada5484789b057aee244b995b27c34e3b83bae61d2675776945c4d9983374bb89b674294e91ab5e57b0a32e6b696e1324fc61ca915e0da0da27e4abda2e41746949513224b5215e13e518ea122344b719a13e254334a9274c50c716d29c334bf11f2e428c95095314e13fc3fc18e7f8c39520ff61c19ac2b22b1b2e32e17e759a62fe09f65d1f1fe1165f9c21ce3845f8b19fe19a17edf8d9972c797f5b553)
(k 9 15 0xcd296c597f0c519ac284b8bf0c334d790eb6441a758dc90d10ff5c4645636a4bc856cc50b71c9335851a90cd6d571565971632b218e3fd850b19d2c887faf21b3564b8b16bd8548c2ab219a35aa5af2b6830e1723357b3fc70ad61576bcbdb160dfb0e7fada0ce8e15b4c71722da2ee11e5b44f97761cc519d5ecff5c4172739a72e20e763c30ddf34e5dc6b42dceb1772ec738688b908d3744e8d492a334c3644ff58c2ea9b8ff7244a84a98b58d852da2c61855ec39cc2ac64ab220ff58dd504a97b1a6c89753440bb18b30d632543fd850ff3459d1bd1975d42fc8f98e31e47c5d49f69c27c32eba9635dc2545c9867fae2acb4a1720e15e5771cd095322d297933a61559050d791c26859f1430bdb7e1166fc8d16e5c8cf8a933470b220cd674bcaee0bab2ed28b1973644bd8de99d5e419d2dda5615593fc5e4c8aa60cd65cbd8e118317333a172b8a86334d297b64466c709916842864a8a19cf674bd97519d5c4255a50d36155909d0e12f666cd7baa2dc669855e58b574564314ac96b3842a56d0bd9865dc12a5dcc33845dc9f070baa1c21f4a90a93342d6708eb17b34a385775749d62c32e7588f8c5b1e2fc13a4f8bf5dce104099a34454adaa9827c891220a32fc6185b8bf3445d91a09f0972dc811a262813e176738c31f427c696a413e538618b73cc6299a1ce3dac3ada17e709521921365b8a30e131c5ec5b89b30c33a2dd5d29c26c5dcb72fc1f4a90b73149d3fd69))
(br 102
(br 112
(k 8 13 0x214d119d57431a578ae93a34cc3b622e22b4aeb923165dc7f8b596e27c4eaee3fd8d08d0ff574674ae942d896d1e41a6568368f2275810be9862e27f9771710a53458118b0fa0bf5dd9d2faaeab20da13aae82cd815c4c91e513626e07d1259d07d5f432c9d6a45f4a99912b41a6a9ada36ac695d2a418627c27d5d62c60ca384397d18730c62caf5acab0558f65dc6189f31c5cc18eb5afe1562bc598a92340f61d6d98628bf2ac8127c2045f85f8b33ac51aee7f8156c787927c31c618d347c3acff0d996d1872a48b08134cbf54d69)
(k 9 17 0x2a454cc3047d8130e62d530cbaa647854c54d6923d8f18733eb58479862bcab17705658b2045a4c59a93225493a0f22f24082bd8b2a430d592ac574322c595222c589721021e4648b90cbada15265d776442a4cb54c34c5c97b1775d456c2a56b6a462d6d16d0ba952c59a90ba9526a5775c45b430eb68d303ab824f98aba84391f11ec884599708b5b423cd36a49f952c08bd95d2da31a2e454d8134c50c5dcd316e604790619a63626056d5d5790b704f8ff234ab08f2a62eebe9620795dcad18d0c508762cc8aea1fe458bb9a64fca91790a322c23cd35b56905ed3f0f24f8b71a61a6bb856986ac9a27982058b0bbaf630c204bb93e7f95305ec3c91a68827cff205b502ac2c91a68850cff2059119d1fe11ac5840b5ab68508bb969204122605e92eac282bd4314330c6986191a33a204b75741fe469810c311a27c7934559048840854cd3345691a5a916d03e93e5b943324dd0b99696742a56304eae611e5f9875dc3246457715d2c6bf96627e5cc2457728e61d8b0a72d213e3e8b9af217231c4f91e0c33fc648b1840ad2bf96627e58cae8cdaea61c54c23dc11a962cceb020ff2cc4784eb82c883fc27d8b1f447861966b495228e27e5b84faa64db2e0a9b565d5c10b18a995240987302ce85c4c3b023025c8c3ad2c58baab23821361e45c987604b4af2b68bb88f0b718b2a4f315321c16ebb95332462ca9962152619a62ba27c177204ff5a5433ac2eeb185b98b5ec27c2a64fb026294303c93e2c4d48c2aeab68bb98517b6041d42eb2258c62cb18c6aee16d186bab2230a64461d6d05f9561366385589f23d8b605b90bb98a65cb68cb94363462c61d7d08b54c694cb9532daba861ac64fc4eb02d49521d62fa62c9b83ccb926e2ac8b27e2749f0bd84db164f98e26e0bf5d4b918e18e58cb713abb85083c862942ba86289b91648963177274c3564ed))
(k 8 14 0x1d250c408a1b5a0a998e4a8c338418b2fcbe822cbf54c1362fd8b166254c70254e131c2fd533a465ad21691860b8b16b4aee63862d693fc5a4c593a316352baaa6649520dd1d24e8644e918654869c26cff2a45dd7d316648ac9691221d2548c969412a5c99d0c30a9604255910a9b222dc9d3a42e64e86749162d5903fc9d6442758b5a430c7f97f5e4e105e49d2c664a86ae82ee54c816b40c558c23d1339c156352a9b4e1536a5913d42cc3258b3ac604c89533a411f30c5b98e0e15f4ab18e2dc739c209b38415e70986558274e10fa748f30c909d384eb0c318f2acbb88f3d58b0ce8bf38423ccb8f564432e55adaa9ad254866c2dd7709f952739721ea5585c8748b72f2bf98633a0e967415e5b88b3846493a1525e4b92e208d1ce4e87a8b49c25484598655b160b95fc2a4192c09795fcf52c617e22ce154c1f4b48b91772742f24e9c23757d574d3))))))))))
(br 123
(br 142
(br 162
(br 119
(k 8 13 0x3165197329cdb09d5e407d214a30ab24c24cbb2d41811f4b532c05ccab5ac53af24282ec911024295651c4381e5810855ac5d9265a8ab8b52745e43e962698d28970972d46bc564a11992b2ce9735042c6b09715ac2d43c82e5991b75248504e8f22b45083c972d2af232e1530ab5ad4934c33c55ae61220915ccb736d6f05cc224b52e6558d32e5af04eab2c585b8b916abc8fa1a662c9515917968c32c36d4958c1f57312a50aba6a85e4a10a313a5c8489aa31c2e425428cb921431c2e46392a4eaba33a172bc8bc942a085082e467942b98b9af20852fc284cf28c8b0a393b2e6559630be93b2ad53054c4996323ccf1725196a7085f8439a62f2b98524a10cb08333c1964196eb19530cf34cb50a98a98a136c6994ec384382857309b10e6994eb5854ca7574276276508e6147284631795ac16450b3a62c33cd322ccd)
(br 112
(br 174
(k 6 10 0x8b2cc27569214c896113b1664e972524724d894217236428459a924c89a1aa22458411e4ed61724b913b0b35cd690c09422cd4925408f2142148b0b91664e8cd0851165084e86d1472149913579)
(k 9 16 0x1c32dc594585492acb30978bf2ad5304392f3345b8d28b310a1566697eb982fd8b2de10e5988f34c15e27c4d8558a4962204b30cf0ba5099a0d92cc23cd318e2849d16f2e41725589d136284d50a48a31f2508284bf19428c9b1b72de5c850b3a4286685c9a656af216e3642ca5b8c0b1e18e302698275812cd6b0b35f5490bf16e2cc5ac2dc2dc63ad62d65fbb22a6ceb02cc85bb220d35ac524b596e3325c8c0966b0815a4eb0215e14631ca10a334a16706ad2b320b72d6a4b025f8b921451c5584e8ad2dd6f5e4990c71725a419a978604a490a6daca2e663c674d9ad219a172429b60f91126696f5f55318f16f4bcbbac205c56f2e4588b98a99465090a1a66a85b93a0d3604ad0558ba31e11e569b62de1e4b7335791730284ab5cc5cd6f2dc2acd30cd0d92de63cd30b928cdb18f1694ec930930bf5f434d8f06c98e2de5c9b6a9b0e14225e638284cd153244bf17336c2fc604a998e4985f97f2de3862fcc799f17f5bd7905b97e4fcb78214593658b1811975bc2dccd23cd30a499a1424e8af09d364b35aca70a319d15a3e5790bc92628d491492ca17256b4a1495cc5e4284cf17219e51cbf28c65d5317d292b591f364a48b4a3ebb96e51c2548717710e559a610e2ac5f4cf28e59ade056af25c4ab041956b789b0d928c6104794e2ac5ac5f9a614734c9b1422d62f2388b28f92d2525612cc1a6248ab1665699a30e584b89471872e2be8a9ad2a581772d62e885764951d939a2c932cc810ace8b2bc8b0ad25c45dc34d7d0ad132a98bf93b24c2a6518d363c63cbe96616631c2cc69956b5a9219e2fc264b59660990d41dc951532964984a90a699f2c096a0674b398f23e42b32b08a39775a42e4b4b4a0db6cc59c50b4ab882d2b88952e46cade05fb3a1b4665a5214b896f5e541))
(br 105
(br 188
(k 8 11 0x3e90ad28bfade0ab91f2e4db0ab11f2dc6791608f2ac3acb7204cd047c8b334b10850996042ac23c5590213629cb13344996a1321622d422cb95c4668b9132d89691a51e48116f0812d45f4a713233e5bc6791616b16f5dc810f25ba920fa17f26c7957415a3c83348115a19a58a920f22143e9721762ee51da52ba4cb326a849842842842afe398d28b794e2cc7d2dc2fc1021163997e29c2d65394d1f4b708b0fa0fa4c9664e85b8675810479f23e90a0fab7849aba5a85c45c41f481355a52de085694b78b78fa5b8ec8bf9aa5355d2e4d9)
(k 9 18 0x5c8c105a95a5accd594302b59b2302ab861c136c799f5acd919a30e5c4be9aa1021a44c95aa486a8c11b21721bc4aaba2d65745dc05912a4296eb58bb0792c4dd0a4ad6568564f92e41a55fccb1726c8fa2fa204214f90c78b7126a49570ee478409b25ab5e0f96043e491149334264d90db1a55dca686a8b11823357d19754c334d2b1ec38668558bb17e4886683c9165687c9821366c8568c11764c8a48a49aa3040e65389b3648f031d7f14e398c7102254dd2dc5bc5b9aa016ed290a4c9ba558b7962132374589760bb244ad1f56b05d85b9b248816e409b22ec99162a08588810cd0cf1dc658c0926b486093218731e4285588f604b79f213626428e4d9f22de1f481364b567417d57453ab26041f2c099515361c56427e5fcdd16ac0847976b585c84a982ae9261f25c41ba4a8538dd3e41367c96a57581047ac25c81f2abb3622cb987c8c16042e55d0489aa34a574b91f46645f8b92ba4cab24287c854cb7b0e53823d5905f96e1e636c5b94ec0834a5b94eb7ad605b92e5c83e93a1824d84e8534b91f4a70b72655d05c8b48fa4585387d0f32e48108b26cb53658b0498ca9416cc2c6aeb2ea98605571952f6b7856da52dea086a8cd182ae86688b31e24cb516f116574990b51822e4953cc2debb8bb8b950436419abb9e6ae82655d58c458c715d254b7031e3c99a159244d50b713a6c94e14d65c564b08fa2d25c452d6129c14e4683c9aa161664ae8fa2544ea825c9b68f83041812de3e8429322de58c735ac5dcb596f16f58d410bfa8e13a1f56b047aee4caba6c96e2ac3644285c82156b334a7032ea68fa6c8c157458c4ea826d82454133cb3))
(br 91
(k 9 17 0x2d60759b2b795d2d659822cab05bc8b2ac8315d08b2ec930cd15e25e4599610a0c61e4bb182334dd08b1266c84595d2ee5acb30d909d574608599222f266981179316b781baa09065d9b61b675ae612a1495ccbca762cc05a9aa5d96f20c598edae60953542ccd92e6aeaee16f70c2ecb795d5ccc38b7af26d8d7ad6b1829c428ceb02574d9182136638dd0a715d15d29ca31762762bccb05db0e6e86e9d6b981792ecb79aa276aeae614616f5cd79173574d920c5ac3346a8bfaba3748108331c1025a84aaba1bab59761b2334ae8c73ac2ba25cd91ba51ac616a374374b599633c2ce294b79815e46044d96a29c33422c4db025bd6b3640a7604d92d6ae9e619a1c351cb7875ae658c5dcb1aba29c5dd6b364b35ec0b3215730bc90a29a66972304568b597f065b5e3e98b33ab48b396b6642044bd490f2bc8568bc916b882bd6b5657305aad21e4ac8b902757732cb993b2d6bc8ce97936c5745aa9212f20ca498731d633540b95ccb19aa504cf03c88914e668428812c632cb505a99a2844c98e36ceb05dc51d6517f33ab79690a117ead95d28cb5b4610a51c534b7a8229c2fd6b2ba2f259c2fd6b2ee5bcae932598bb8d79951c32fe675791af575671770973368f98f56c1bcbf8e1b1eb5832c47ace2ce6bcc597f5ac6757919d2f2adb0e2d62e46089933a1d662ccd8bcb0e53ade798bc85fb3a5743323e59d2d42b2ce94e04bc73674f907327c39abc9022f21ccb595d2cc990a49815ac59d872f2da859d812d25646741f2ce932bc8cbaba2f26a84c89790ab58b595d5347d5cc5aca6833a42ad65347d06a9025a82fe6a94d204674db14d2cd410c70a118c7c825e4d8a1204639462ba5acb3265633645a4508264f904bd732645956f524b197161c0af264509f227e5cc79ab215a2047cad25c40fa7984cae6a485089958d6b375a5)
(k 7 12 0x16b2e429c5d8c13ac33431e5ac8b0af3e425ebc94a6c99614e2ac28cbb0f35acdd0bc8a69722cc8b16a678798b18a532c579e61824c8c70f32cc2ccae93e6c82ac588529763e8b19426e82cc529b2679361794bc378cf0970ab5ac6695d3ccd5)))))
(br 159
(br 160
(k 8 16 0x2ac5f8b71630db59cbd11f31ca905e952698b19aa0b74ec5a8629ea2965e85a86a8a48b52adb70499b651d4b0a48d32d4708b918ad28c485249d9561a67a89535447c9d98a4eb3228e5ac6d8bf9d61d6c48d55bd690b711f1891726d97a0b79b68f9732762e67598a13b18e6289b0c72dc314b7ad26a836c9d9722765ccc516b306639c20ab34c34cb91891326285b8f331c2e6e096d354b50b72e61729d8624bd1731895248fade276cc9b61662f4d305bd1f2766d84c9892f4c52a55d04e854b3a2ccb714b2c6306b495d2e434d6b19d58c2dd6716609d624c5664284538699723262e45084196e4d85089b314d50971632a4aea6e17558ccb83156319963d895bcdb023cb934c5a8c71522dc7585494216e6287596605b92e2fec9ab2534ae8a695d60c2dd5b26cf316d0b75d436cd52dea385b4a30db3541065b8bf15d2e5994ecd9)
(br 174
(k 9 16 0x364c196336c47d6b05a8b19b29d8c996713b60c59d6336d8919f0db28c1366d8b71a62ccd919158d590ab02ddaf58c398bf862ac629cd30d333656cc99466d826c9f15632eb18eb60c0b89d654b026aca48d93ccc706091f0f518263ab20c75fd490c1a925a8a48c998347c9db121a60d326cf32761a6b19b26a83245c8e10d91b638466ae2428604c90cdb3e55cb8972ba855817e9d95660ce11b24c8628d305d2e46481f5c92e26c8b596a0d1aae1c255b0a5fcb393ac48598d315713b314b196736c34cb993b19a559822c61c2559830d93cc3646485389b183254b895233447cb3972314609b6638bf89b276558c9a3eb596311f60c3d4609572761826c98a306315730ab59c2d2cb8448c16249511f1635b4b98b698ab89aacc86986bc59b8e55871cd32c63261916bd6369cb99b60a72e675b361730de58cdb60c1a6e396916d3ad470b28b6b06564eb3cd6f05f9e618a5acb30599c22d6b99562e21893023e8b9966cd9a70d298932e37ac61e658d6b36d3702dd7318117e1732acd51b2498558d92e659868cb48604b731cabb420f52dc6fc5bae6c69a6b58c194d183156c48cc9a91a95a42ad590b4b0247d892743365acd30c5136c19b20d9302df87a84d9b2605a70c0ad65b87a8d39b2146c0ac609b2745e8508604a152ca91bf175284a30c0b7e0e613649b5e608518a5b0255b0631a0c15a58316b5c5731bc1b247d4b07aae2cd8a58d9604ab8a6ae602f98e2ae6046cb1a6989b5ac2e2b98ab0b352d8329cdb1810d30ab1821a62ad4b605c118164455da51a35b5470684e11833545ccdb5a43542d270992060ae6b49b63649302e4ab5b4306b482fcab5cce128c36468ca302ecd5037ad26d8519b2d799b60d894ed8b)
(k 9 13 0x199594cd524183355495a45b434d470b685584e9b22de70b02a39894f43cc9d8c099951d650b7ad26642b45bcd916f5a56518360431c6ab12a483cd3d0b48d516934d312ca2dec0a8e26e5a45ecb99571731b2b296366549654b51911e90398bb2ac69b82c581a58b2e215631c9bb02668382b488b5a4699562d2b8b162ea16eb498e4dca90cd0c76046057b0b8b16b49b214e1566984c926639ba1326a8db0ab18f3021827a9a61a51f4db27422c22cb70b914e14eab8bd34ccd0a71e61e65b82f49b18129c214b92de6982dcc70d32e49b96f2ccd95643542b24c9a616f34c558698f331c6db020c496f34c31669992c096a1376045bc36d372cc3166385b991634b79a66c82ec2eca685b8ab604ab9a658c3d45e8549b259b161e61a534d8b5bd694f41b216a2fc2dcb319ad7829db516ad29736641e66c8b30b79a63641565a85b89916a6998ed789b99a2de4dc1c234c7996a63b4a26eb9b020d33346dcd28cd0d291e2d4ce8cd355990f35bd695256b)))
(br 165
(br 160
(k 8 14 0x26cb919918e1a62ce23eb6b125e9523661aa19ed688f51c54c2c6cc96736c54d770d2b621b6c4ade2de23d472a42f447cd305c863ace2ccdb384384d50b197759c15ed9b0a6293ab486d8638cc9b65a47598a34c34c28465cbd36ca9093054b32584db38454c1a6d6a8e5aaba1e61665289f0a5126bb9872ce2eeb89b30cf58cdb05d27d990b39b3664b6a8e07b2ce598294b35dc26c19e69aee1c22a462b06326b18a117759cdb1b306791ebb859c5095213e6295e7998e09d14222c5398a51c4f8bf86293e6d86999e6a8b6859ab20b923c628a114e2ccdb023cdb58c598af33c5b5475bc0a114e534db19631a664d896f08f1b651ccf2cd7709f0b32deb69d62fe33a2cccf58c64db354cd9)
(br 174
(k 9 17 0x1672da2aca38cc96d3cc2da629aa18a3aca38a39c2b08bb84d8d90b3385230579b20b9acad39b608336c36cf304e8fa2d4b35dc172bb859b16302b0b0618a584c597b48c9f0af16669469a8ed7836d231232aca9829d573cc1ab48d7707d36ca98f32cc2646b4b5156a3848d8935218aac94928417a2acd315931c3cc2a5473ac3646089d1526d854ccb1972a66d865cdb6041b67989331ca11971e62a66d9230e12acbe8db2a6cb8c0b1abb8ac8b52d2665472cdc118d1a5059b0270a8e246c48625bf34ebbb5e15658d670b317d3cc4984c8d91aa918799565780e1285533ac3166c8539d679826cd919a31654cc5147384b318116618a18a2e43c9b2604548fa6d93ebf8478598a49423145a43f97a6d8ab8a110a7081fc9f14217a4d83f8a9136598cc95e6c8508709521524d86a95e1661662b251cb92e2c58a395e6c91608f2e43844d94218a2f431460c91936508953042e4b18a9981292478a9aee1572e48717d26e4d95203195234d772ac3644dca92bc6f0f50648b962c950ab2cc11a5785cac662cd918a3541724a8584c705d2e4b302844996663b0231658cbb91e1ea214498b395e559c25a99e055b2e698648d55b417b2ecd5152069afa6a96a19334cc10c498a26cc718b0d3354c919a9185589b60c13627c34ca715e2a669cb348c31c4fb066c83046696d0c0aa65490e2fe5f46258332618748c31ce3b0664da71a765c9b0930beaa6cb8cb8548c71b23e8a73145a469c1826ca46c499726c15214e6cb7e59d6d08f03e92629c55aa61892e2604d907d31da734d8b36d1f)
(k 8 13 0xe102c269afea389f0a49aa9793608f19754c678b7a8e19ebf9a662411eb78cf3848704383788b10e6784391e2da594b0a8e6989b176c584bcbe926b1812620cc7136126584af4bc12654d2f27ceb1770a904d952638af5342bd650c70bd34c65a9213d0bba7a69875ac2c09822ca09ea46c497d2ca1a698982c688f9311611360919764d9aa2c2d4a463ccbb97d34c3cceb304584cc854d4d4c42e4ccae2192b287588f9b6246bd86d9a6a499a0c0adea48c1ada2ee30aa996d534624192cca92b285b52f2de0db5351f1492845ed8b5c4d929c5c448c635534f43557516d069a460c748ce113e246bba7ac08c49995943cc918bb8a99d624634c499c23cd811531a63cc34d233654906a9261c22ed2318134c34d530c53cd612d587)))
(br 174
(br 157
(br 119
(k 8 18 0x2fa15e2ed370a68fa25442855ad21d655cb498a1565e82ad770c555d5336c29abc9892e428429c2d2479561564a9921725b8b597e708628abaa62e4cb0891692f62ee2ee5b85dc7d2bceb3242d66a97e2e45e8bd96906317e758bb3141e417b1735a4792ac31a55932628b90731fcab0ab18c3d81ccab1bc1bc8311e17b2ac9f15e2d254ca70b724cc93842f41f4ab16e10a5d8ab8c48fa5c87586f2ae2461bcb9ad26289188329cdb02c8c52645082dcd519317b354ab1722aea98fa6593a02d97b32624ca995613e5d9922da0c9a9232ebc8fa1795dd6d2acd50de9692ac5d98a07d2ac629965a829dc91571163f95b0c52d4cd)
(k 9 17 0x628b38e10f32c262b3215748cc38e10b0a46629aa3325582e4418a111e26c2e4a33643142ecb7354758ab04786caae28c8f2e423c5c9922ac3145c952142254b718718155cc11bc1aa6c8c904e87323c694792e42e43248f2a4152c49763e8b98abb26cb9b60c109b2d4d509d1aa304cb0519923041f4d5314668284c90eb05c92a5198a354e103eb1218a9b89b89f354d92bdaf03e8b936c10a5d864cb1b2e29cdb23c6644dceb2bc3543642bcd53425f5792d215e12327c5856b0bb156479aa11e75856c4b93a1e63645d84e9464f8a91821e65847f36d890b988f13e79b2e6284f9611b215e3ccd55ec10a3e8a918a2ac36ca70478c507d28c428628c919ab09b64f8af3859f0bb0bb3145b86244d9762dd7b05b8b926cb50d50a303c9462b64db4e2f61e628c5e982c596e6c8cc9530972dc648628326419025b9aa6586a8b733430469d930bc9725f4182b996e1525595365c316664b90bd16e16e6c8918b72e49d09b30e6085597d17254b122d23042ced3985316172146634a95f5891732a6cb828cc9182b098a2e654c5ccd909b15228c6c46c90a5c8cc8d91aac38d59873056d36d1f0b08b70c95f5891572d22d25b84e899116628b53542b6304d5192b686a99a1720a31165c98b2dc30a5b4c5b4a4d8d295213e2f46a851b164dd8909b051b1213e4da6e354a998a6c8c98b52c63ac2d42d44a88b23c2044584792a42946116668518758a3254b695215211a2a48b18128cab384bf))
(br 160
(k 9 15 0x6d8c9a8e2e65b854cbf5ac6386582856f2ea0fac481f5894dcdb1a65e8b38678db2d2b98cb2e42ee34cb5ade54d1f02bcab17e19e599c21491667098e3ac6587a8a384795633cb323e6996a32e2ee5b9470e0a9247d6b05ca3eb69aa0cb264142b597223e2a62d6b49891c43ac9929a5487a91f1e4c51890f50ab3145dd1f34c23e5c816c37879314b71421895bc312b79122de214b92a6584bd1890a1314a936c15347cd309908f98e3c98a18e2d6b18b50795a44496e6a8284db08f0db284c71af2e618e5096e2e6b38638d32cc2d27a98a7093a16b173346bf96e16e59c166b9ad6798685772ce6785645b99eb18c98b30cf34d4705bafe64c2dcc983cd1f61d6b0b75cc33c2febb96eb18b198759c645716640c6698a31712cc2f428c479723362b6614b6aee5b8478b714625cc51712ccdb1850c2aeedd96d1d65dcb70993145248f2d6d2866caf1af5dd970c516e2bcb33cc1a547065cb18af2dca10b92a44799eb785ccf30f35ac315474dc1935b464dc15dc0c56b57f3ac5b56354cd9)
(br 155
(k 9 15 0xc09b2304cf2fe4da4603058133c9b51cb586c8cf04f9b22e267879ad629a5ac58d5306f5c4db65ca902bc5a9aa2d66089186f18127c4984f95b3cc3cd6b3642745e8c136c9b04f8931e66c879ad615727c55ccf2de58cb59b654b1218e0af48cbb1e6285571ea2a42a49f055c9d5bc6f16f304db16a11e3cca99473ac668ac826cbf15e2b259a461e6b595309f51c23c2d6b78de13e23cb1b126d9b21722a44d87d19a354cf31406f142624ac946584c50b91753125097a06f36c559921753125e8b90a99d62ecc905e5753125e8ab86f3241bca698a6d95219e51c33d530cf314b502d5730b5524ab0b50f24d9aa2ca604758bb1b6669de0b533c5985a8af16b19a2d41424a9525f85ecc58de33c33c9b31c624a6966918b98638b5a4667d492ac5e4478a4b2633e382bf98b0ab15ebdb02136584b30935ad470c4ade2b6cf84dafe28ec58b085c8c56b4cb96b5cc2d651db109d58418155cb595227451b12d18b318958cdb1971971320d5b5265dbf2fe6386cb9ec084cb320d6b8265db10d92aef28ab8a6b02302bf98e1b6e7af21cf5e56154ce1)
(br 164
(k 9 15 0x1972dc5d8e485d8f22e65adb11b45dc2f2b6a8e5acb517f2d658c2f4694b717ead9af0a15cc48c6d8b72d6c39b22fe60c5ed2319f61c5e43cc3bd232857711f35e5fc2468fb4a2465dccfb0eb586252317e5fc6d8d796e1b6d286d877a46c3ac66382d4204a91562b2668b58b596ab58ab306638950b761cc91c2428a38e115912358c3846bcc39b2b598e4c8cf8c197705aa8ec99732ac55c65c6bda123e2dd6b61c4a9aa2c612355c3646387996a2dd6b61c23ec3956c4b3217e31c3d43d4d32d42543849d0e11d65dcc1952648ab870ad62f22fead8f52a40c756c67d6b3849d0c9ab664b12334142458b585091f5ec3859f11f0bf26cbbaae4e81bc1f5c12745dd795a416e26c9184d9a63cc2b6408e13123cd771f4b53557d0d305baf66a8bd1c233428e708cd2cc30259859af6306c496d05b8d35b51f2d5610be9561a61e651da51a52fc34664d775a5790f3142b98be86d8f3624bcb0e1b62ee6986257761d1f1870349b63cca10c48b761c7991e30e5f833c6a9421422a4e116918928c8f19a0bb91e34cef2d45f95635a326152c185a9e6c48b5af60d35dc7996b65c956bc2f47086d8d31e61325bb9208f3846d95615631c254384ab2d4cf2cd6f)
(k 9 17 0x56cbf862469b3e302c397b1792d6bfa4630e5ad770b59b223eea8c0b7e32266b062f6306bc989322b382cee7869a3ecf8eb1593625c4c0aeeb9861cb73225fcb3ac616e2a456433ee0b021ea47c47c9d5a56b1731690e0ad27a952b385496b55c2148f99a0b917e2cd6718758cb88b8ad66cb162f61813bcc911f302c48c49721262ce579c223e59c58cb39962f6b998a14e0c55cd7b3356106499a18b1817057f1661b25f9c219a302648ab9871a95fce12a431abb8cdaae336bf84f8bf61cc5163187352704e7b162c61d6bcb4e0b9af2c3aee55cef0a90698cf19654ae63162f2b986ad735c4b9075ae6598bfb3623ec88b198b61c61cab65d530cb1aa3343166c96e1826281b2c28f233e594595850e0b16ab91e332bf9a65ec3656d06c5932d4758d398b2a66c97b1931b20d569467c33cb55bcd799b3648f18331664dd92f6f19ea1a55bc346d2b3262c694c999f5f468cc9b5eab8d899f19b5edad5e469cc9834cc176416f3acc597b33e594f55e59117d2a61575e4b3837855aee1565798a0d5314bc9360af5bca99663c8c996f0449ea31434cd90f53324d8d596a6a94d06496a60b5a18519f5e55707aaf25b57715e1365dcd90c15948f5a43bc324b697a33e6bc5799b1931af316d199b3bc23d6d55d610698a9b8e33ead97f2c2b48d916166411e6cb22b5847967322060b824e97b62c34c7783bd7b146c586c58b16a69cb49c21c5385992ac6fcbf8bfb462f268c644850d31564c9de316b685a57773d530598c52bc3846487093218b2542bcc52d4ef0c15b56160547)))))
(br 90
(k 9 15 0x6ccc49952dab48709990e112aa38bd070a8e7cb02146b787789d9c234ccd0d52ec54c9d98913b5ec2a67598a1923e4334ceb3270a6e1bf19a654382cab26bc9892da15abe84dcb78798d52deb88b5a8e624d969438448cbb96b31c0e148cc7664b788f99d58431cc399d19d5f55309196b6741c2ca96b5e5370b18bf2ee518519de2a651cd90bf3ac19f21c5e87a932918918bcb1e136a39262c635ebb99e6991ec0837844b2e0d31c2c3b82584704d51b30ad5e4cb91f6542c26999324c668c799e51cb59de08f34c5ac9b1766a86cc378549462eee091e246cb8e0ad670b3a0b7ad62f21e6b5afa568bc96f2d62ecd56941264781d6a991e548366d1aa6c0833c8f5bc6a8c79232ed6d5a54915316f18e678324930b918e302a999e778b78668478c73244faa6758324b78b88f20612b4b907918f1260ad54d2327651c8f2a5693841a6cb89d9765d4d54c43bc658c70c933c63ca397d07d12621cc934c2eea99c232e2c25bc8f3162ec192a98799a651c2a6478ef33c24c2a53b2ee54ce16043241d634cc9604a3b32d182a4e10cb1a61969db02c38c08c7ad214a63d892fac68798648bd08f5a4182c09262d27998d31269ad62d22d2b79491490a95a59909b1521d626c6991e275813653d)
(k 9 15 0x14d0cf0a9384366b08bea920e633a524a92dea98a98605532a54d34c0d25f9a52de6aad228e2a64f8152a39a654ccf1534ec136678c715e7999a18a3cc678638af0469726786798118f54cbf0629e619eb999aa685c8d52a61a6b7a8e1aa31c6586a891a6e5e86a8cf0f631ed989f12654ca397ea49b20cb97d2a4152152b7aa69885849d4ed690e11692e610e698478bb97b47c50a46a48d9a76668d28a9a920668a1524c713d54d812766c89e8c68a98db4f4a48a99375d4a90d505257d5a4db1234ecbb0d307993a584a9ad227a4ec9b8cbaa654b023122a43cd3714d316c08d9863a4636cc79775244f44789eb0265d530c298a62d3b3640eb316a98a491f17723cd336c9d84589b069a925844d9b69199ac3836d4d05482b4c09525bd534c42b42b4be93a34a6aa920d584eb026747259754c63952a6ad205258f34c9b93b36c0831c323cdb38430e6d8833bcc39c336c45863106cb8cb08d10e69aa66682145089d60553123354b78cd5243b6a987cb023029d85f9733354d09b18b1d626cdb18b54c604b78a93cc6053b4dcd95e4a714930214d292d284f58966448ca69530d32769eb02c38628f30bf0c71892fd231e6366246c4b4aa485287c9236054d0a9b029d86a9532dea3af209db029e9824c80d55c4d90e0971354bc99a19aa98335795a4364548bb0d3334bcb1605dcbf6fc6c58f54d815342fc799810f35645bcdb1592ed3718151c3546d8d3069ab20db5643cd6f694d89b213a1765f4c2b862a42fc69b160a736c29cf35bd6906389d32434c11e699326087086595217e699b215213a6086d85f9a66c97ac0a7a1c236c36c69aa66641925f4db0c93849d0db1a61527098e1a62ecd504e9a63cd6f04da4618e798730ceb324684d8d30d31365ccdb0d32464394e6686384d95e1aa2a4cb0cb09b22c24cd32fc18e7985f92636c698cd29cd95256b))))))
(br 145
(br 165
(br 152
(k 8 12 0x2ea1361366985595e2ed6d03d58b10e55cd31c2b88336698bb21c3bc6a9360588d55bc6fd472acaf0c5afec4ad21921532ac5b4d55bcab96d0af354c93c415a5f4ab9a6608e11530f137263429599302b684faae668708d50e52cc292708d5149394c095609f26c5b5772c65d87a91f17515c47d8d14923e3785dcab192c08b19266996a054d3d604a68664f15b4d30c1634664d52658705596d33cb93c41527898a152708a485f49d15eb49aa1662ec18b1a45599e578624af136639ca2de1922b58d2ae5dcd30d531cf11832ee1c21e26aafa1621ea6d8e12a56929c284be98231a332614664d53c4990bb9ca6047156926a3061a6354ad5d45dca98ab8cf624b8b1a1ca1362bd571831a65c51f0f12d24d9aa2d2a9977332a48788e51a6c0ada2923845a4d516934d7d2d579)
(k 9 18 0x594ae8d91656c42d4362548c713a1265aaba0a75bc5dcb302a66258162d5d33cd90b51776046042ee638f63124c86391e0b3b124e8b55846aaba579c2069ae2c58365710c4aeec6b0e1b22dea997706c56f34c5782ee559a6778c599e19e2ccd92d581189316b48bb86785a9dea996918b594cc87786a48f35ebb8cf0c5af6bfae22fe0d562caf0ef15ebbb12ae9ea1bf0679cac9af215d15d31ce515d365771c32f63657f1773442bc688674d15fc23c5784fa3e6fc97b6612f1c42ac5b26c5794e16613e4d8ab2d58709b15eae8d88598c76746757d0af35e1b6778ce8ccada68b0e33a664b686a8c73bcd397d575770c71775ecab8c1afe17a2b4638af16668ab2668778688d296d574cd58c34c1665386996ac385dd6d1aa2f65a57d34461cc48c4b061c15dc5ddaf664d38bbafa55c2ee599830af166c497d5fd5d0678c9ada7897d17d36c2a6c397f0b52d2bb9a616d116789693546caf27a811e59aee0b55b457b4615b5dc33272ada27a177675531a75b423e639575f58161c1776641aaccada728b697d17d5dd691532dac0af205a4beaee559de2d20d55dd7d2c2578bbaae156166b085aafabfaba70a920e16042bcd90d93d54d157177157574e516f13e678b78bb8b33c4d10b3153524ab8930ab27a5785a8a48a4b0e0b35e44d8a10992d58131c524d139415e61ca9857aeec08cc95955d5d3841893445fd5916d1a6648234b333cf118917b62c1a636c64b12bb8bf8c68c15dd5957419e2ee5783d976788a69522ce1896357f2aeae8788a998b575a30688f12eed8b0ec08182be97b316ae84e84eafe33c1532f4679a6344c1635793d535))
(br 174
(br 154
(k 8 13 0x2da604c11522f25e84f9ba1b67282746a57d09d5849b9ba5e4af1612f213ec49a21520a33c4d11a927cc905dd57276648bb85dc9d13d6a4c918b13b29ad495216a1ab2d4c9152a9b022761615dd5713b604a9b3233a0a366c28cd58ceb3ebba760a6b0ec597754d7938414e4e8bb8ceaa6c099b66d8d16f31d9d302336ab82ac9d0c73943c4cf0f134589068ace1e2ab8bfa6e4f8ce9575dcaf0ab95e15e9b89bafe2aebb9361e21e2b39372ae9dab21592a65e8bc8bc9322b25e98936c31431499384624dd04dc992a6c0868af213766ca9a9a07d2ac698c503e95611e6999208f54cbe8c58c54dc1b44eca32ac4e9b6c4952034c7d3246d95233c4dca99a24284c8c518913e2f4cf01662b95b2a64c8a334cc917135212e55c2ec9f0c928c224cf624264ab84c946ac9a2788634be84515b1a4d313e0a327cd10870a3344cf304f5)
(br 164
(br 122
(k 7 12 0x9d8cd67cbf8132698e12d45e8c48c396a16aab82f4a9051952c4aee478548b5112534cd0dd0db14337469aea0bb375892757d0578ab14e5e4d35dc599920d35d4bd04dafe67826ccf1664f9e234611e27c6857b0c916a1ba3c44e8b52ed896bd370b4aee17a30e6689d67c2ec55c8f0bd9764f8bd9562dc55c16ec3af6578d96bc2ec5b85dcbd3c429cd910abc82555704789b2ec27caf1692dd8750cd5)
(k 9 15 0x5daae4e84d85b93a638284f1392bd9aa3242dc639ba1570ab5eca117a22455c99059aee136ab98e728d10c09370ceb12b59361aa5b97b36436c7785b9b2bd8d917a27c4c85b95622c47ca735413213e47cb7354b50ca96d2d4b489b97b364354e509d374bf0cf8bf354254f10f127c47ce52ec0bb976bdafa58414e2f64d9761425b8136a1976cf82844dd6b26c1f48f0992acb53542d46e89b9ca5f8c38bf0cab0e564d516e4dcd90bf0b53bc4dcdd3245849b85b9aa6895e9d8ca9ad157684192c399f0c9342d39d160c2cc2ac539a60af204be9615eda126c5f4a905a5610b35f57b2dc6ec374539921e269cb31577442d28fb42b68509af2c2675a126c29cc91b677aee0b351c34cd08698699de64aeec085796d15609f50cbb17735664cc396e0ab5b4bf1871b6cf85dcad936778538af13e2dc0459aa40b3a16ec384093e4d84f8bf2ad7b4ec55cb98dfaf62f65acb99aa33a47d7f19f28e5fd831375940fa6a8c98e09af664d3aea6757756467c638bb85fb4e33c23e4d861c9b2ecd55ec0ce9363e9aa17b4dd6569467c47cd55b5633342fc5acab17916d2c6bf89bb0ed68b19992fe58461d7d1612faab86ad8117b2a431d630c70b36049d1812c66ca6ec487788f1662fc6996932628c34cb518917e2cd7d0b30d96b4c39810ef5ac1ec8f2e66bc6b46acb59631ec342d7b12cc85995b2f2be98e0cd1b22fd9d0a308f1693bc5fb3a5a8364bf08119a2544e95e59ac2bb83785098e33a0de22ca12f25f85f9a62d23341246393a13a284d92dc30e5dcbf93632a60cad8d35ac2b64d91e344b50c70684855ec6685097731d6b16b2d4225690b523cab354e1))
(br 122
(k 9 13 0x1b61524f9651652e43c57706496a6346746099ea9834d9f66427cb29531c233abb9b22de304679823558d3046e8cf1aacf833d370c12e46aaf615215cd32e434cdd1820c1132bd9aa4e823c23ccf172708cc8bbade2745dcb92a66996abd96b16b61c62d67153172bb8698b7166166b5ade2862cdd919931619e9b953604d96243245c8a91b2182b28b7862d6f2d6d8850af62d6cfb121472d64d966c886a8dd07f16f5ecd319d1aa788bf96f2ee67cbd9460dd2741164e9aa1a61a64e97ac68cf869b1a5ec4f8c499e1436a4bd99f1766a9820b3302ce8b3b1205b936ce8b35ac3024f9826cab21922a43246990a19e10a5c8af16e6c85b8d915334c679821de189324e116f0b96245dd9918d54cd30c49c250c2d6409a62dcd92d571037eacb16302c4ace0d562d871ad316bf86a8b5b16bb8c38b886ab12cf8b3afe19359cc4aeecc86a8cf8e7b16c485aaca0c134c6d989189355770ce8c13124786a9890d51a6bbad612a23cbbacadf80b53859d5dc5dd891775b5ad5bd69)
(k 9 15 0x60418e509811aa1813746a932728c58ef3123aa5a45bd7b594c10b48c73541f4ef06a9de50ce56740b76256b1815ec5ad43364584286ac8b89895dcd917b0d916e3126983e9deac96d6042de182d2ab22b27794316f2f6c4aca5c82fcd90b70dd2f44dc6e9822ec156bd96d2fc13e6c8a9324778559ca5784f8bd8cf8bb50caf17b2fc2bcb70b91695dcef3543bcdb18b2d658ccf8c585f99f0c49aad78cf9b29baf62c217b2fc5b9b23266d8c49aa35e675635dc27c3646a95ec39369d8c48bb8c91325a83549d11aac8638c485c8c954c54cc49325a82e40ba5c96ac49420bb98754c67c5ed8b4dd892a45fc508c49533bc9d0c913728ecd8b38b3b1661c33d376241565aaee57b0218b5c419d5ed892ce312b88a9ac6d68ce97f2e2ac85b834d6f29c578579662c20d5224e4b3a5098b33a36c4d8b316f33ed5b122deb4b5abb85fc9317e2de538bb867a6e5fc9b0d2ade26c33cb313704096a599632fc5846a93716657b3ab58b089917f1ec62c5ed376241665182e4bf69d7718754d813641aa2d42acc93bc2ac6c85a992578284b392a1727284dd891893025c9692d44dc28c8f2a42f65499f2acbf4ece1))))
(k 9 14 0x5bc6884f83e94633cf10bb177344e51611ca18d18d2bc7297678a7605e9a63458119e05dad629a5399231217a698af18d2da11ab88d298d564bb344f13d43442d6ac98e7084e81a67cb026645486498eb6856ae21769d96a1e22ee27cc71922d66785d878ad66a84c9810bc936b59ca286688cb9aa6049b11f17709f26cbb6540bb5dcc7ada6d85dc479b621cd305f49b1e61aa69ada1e62ec69aee5a8578789762dac78cf30e6a97726c37e5f8bb95e33d7b0cf35e0cf354d791e69ad628611e6986985f59f50d6d344cd13718e354326638bf6645b4d29520d130e1aaca85b49b5ac1a6b58b15f59933411ac985399a534d90c71773446c829cc71924e82b4d35f48f17731c624624c72a6b68be93a5a8538b088faa66985893666b0216b33463c5e4bf5dc18e35468b2606daee538af06396a4d99a179534a95b431e6555304db7e67c705775f42d5611535e5815a4e10c0a9a2d661c34cb55f4ba8b585e8688a72ec679e25d43845f4d32d436c29c5a9a626ccd23c0f1344beb3e1a65a8ba97d33c354af50c1532a5690d319e5a8d90d93543545884799e26c33c5e9a678af27aa922f22da53426c31c5da9a6a9e2026cc739418e5bce53840b11725d9ca6aaf23348b0db09d9b62a62a45bc870c68ad2ea54aee69ad216f654d50674c6b2669827cc99aa5d8a698e7886997930423447cd30a1aea22c9f334a716f17e142788384bf3943349b0d50d55dcc713509b3942445b53b04f8b15244989926c27cbb96550cd52ec61419a2a55318eb485d8cd3542ee334d55d45d4bb84399ab79810334e11324789d634d32d531)))
(br 162
(br 109
(br 160
(k 7 13 0xd12ee9a89b1b2384b30d912214d3648d1ca14d364429c214b3944a93a0f35b49b2e419752db31b34d44d98e2ce1729d9352ec1cc17c3994b18f5bcae9720e615d2cc8f14629c59cab2debb856ca595d2e49b05f2ce63817211a6891ebb976698cd8d35fd3f32e34ab38d9ae663c15d0dca9ac6b6eb998f4ec11ecb8699a369468c204b990a2e6aeb6ebb89d83869db2eb98bb9a65d85b57309166c3cc5d5a35dd6f15b26cb7)
(br 104
(k 8 17 0x5b5dcf31461590d51cdb33163662dec5aca36ebb811a2053b28c59b2eb981652a63992214e1532448f5dc4c96628c23cbb05a4b28b4aa64091e5684894d019a40ade48aca5b84c84891a19b29a4685399a1f423c4695a16123c34a5f48f55cb7aeeac83985748129c29c3996628c5d415abaa9649aa616611e29617552cad30e2fb660c795a4784888d19a538b7146c58338ab9025bd77594b934c19a2ec2eccd94d67cdb96f30ebb823ca317624c214a734c29c8d2e42ba5c96f2dc2d25654d24405b214b71825283382957716e4785b93e66b162ba2ee66ccd1532ee518bb1535bc62d4b21c342c39792fa2d232edb851b3e61d730b4b6e2d2cfaee9da8616e132598ac9222b4608bb8ac96e304c394a9a80d32b4912dc169534910b711e569661652dc3025c9792b44890a0d61125b8564d32a627c8f08929429a4883495a294469661662b4a7334e1)
(k 9 14 0x19b52c5d9350e129a3365dd356043942dad3961665650bb166a48568a51871a6276469720a56dc56c9b1c23325c90a2a61ca354bb14d66dc913517754d6f0b28b6b362e8e514d1f461ca98cfb364e87295a0b7395736043945dd6f5f410e10e70aa62da5358b13631aac8c099b32eb283845c93a3957d52d7916d0cd364b88b68b8a86d4866ad23021c226c334cc9a65c84da925a56516f4d40bb172a1ad22e6b2a7616e26c2865c4b690a5c8c08a99722a6b794b39434c639c22e2142a98c0a766cae6594385430a554c50c7f13b29a2ac8d0dc8bb8fea98cfa86b68b70b90f2698a18a526ccd5e42cc334b909d9065d9872de046a92668991b215a27466972698428cd26c584ac85caca0cd5956f2dc11a27466b3619a63d6518f5dc5bcc08a499a30269aa6708264a50dd24470a6aca94e0d33544c8bb8c73645dc6c96e1aa2b2594c11872869d97726c234296a18d35645cca1a761422dc53aca17369411265c7d136698b9adabb869853adaa999a1ab5dc0815cd3b1733565bd7769406f5345955969c29ca685654d2ced29975dc1aaac8cba9a3e8b28bc982274990bb9a75345dd8103e89962d9754cd30db9a70a34eccfae65bc2f29db0e1a962d4b50c54d6d2e55d)))
(br 121
(k 9 16 0x29c4d852aee5344594108d29a5749f26c26cb315e6c81f4ae89550c2825345744eac22eebd96e15e574534bb96ea19b208d14d2825b9b2b697214a2ba4682b2ae93e5b8d53045ec5f45f55d26cbf0b69360815ec8d08114d234386b396f504b717d09b574d532c15e468a696e2942864084096e594be8a52d42cc5dc2cd732dc684ac9652fabd96d574cd0bf0c088b2bc668a561c5b9410c10b73355d3740cd5e53b0b490213eac8478bb8e6b284694a14d1cc0ea668a68fab283664bafe5bd41048a9a468214815dc5c4ac95a5c89d89db1e276cd89dafa5c427662c4699a3164ecb959466d770b49612ba9d902bd84eccd2d4b705290e17322cbb96f0e65b8c38b723c4985b92e2ee61c9f0b329d43159056b363042b4be9612644494a52415ac694d2fa2d5794d4d10c101324097e12e589aa2d46c8c126c54cb28a689957434ab286ca9a06f16ed2a822fa5a92a2a659454c2dd77574be8604bcaca09126449ab2568bb869479122498b10912354d3440ba2554d15d0d1141575a513454c30e5fd412baa696f2342baa697916a2447d15a0f2be9025c85c8ad16226c2b207325c4788d594b70a998f29a4b87f2c4d1054c812ac5baba16e204b5334d3)
(br 157
(k 8 15 0x6045ecb1aba65d6317d5ecc792e68825d430d12f22babbac66c9460bb8aeac66c9464184083045648534436ebb92f28234a34eae93e6c869d5d394a35cc2862f66c9462ba2ba2e5971814bc728e10851b26e87099ab99160cb9a2b1865cd15cc9305e563364574e51aa4d85b97314a2ba35466829ccd3027095605091670aa658c181385732c64989b2fc0a55ecadb4630e32e5e42bacb9ca5b8d11790d51a263c5a4b714ace9615ed631592daa99961aa27c5298f09f5643342ba5649f37457413eb9ab22fa2f65cd590b911a18d7920432ab98cfaf24985f55d61cd50e52954308d0469ca374930e52956d0e528609f564dd4d4294204102a190e18750c933544f9361462d2375430e558c5a4204cd5cc608264e5102658408728812d45394114114eac9aa065d6314c9712628c355730e60cd25c489022d4d12dcbb)
(br 151
(k 8 14 0xaf0a55b4689630668af344539aa294630f6a189a9732c66385b4728dd1a21a2235632ec9302054305f49950c631265d93618e51829cd52e62865cc669a20d1282b49ba05c9aab98b99ba558a186cae61cab18c108d08d58c58cb9a9a688695632d2504dd28cb70ca97930e1b219a6886894ad284c8c39cab6ac61564d452aa6658c7821c40b1e5a8a514929c638b916319a5b82045299a2b4294b5081234d106693e13ec78334d115322c1ecb51425284d9322e62f2b18bc92e504b73645cc4b8cd0e104399a5b85b92e294469a214a5a8b994b5041b25297709958d87394b3)
(k 9 20 0x50434c34cd514d3646e90a1ad2fa6985394118ccdade1a6668698698698d558cbd8c61b234d735742d4a08a71ba5d85045a95d34c608318d337434cae94935420c9b0dd28c9505394120c1e57313219757420c9932c364a339450c5cc630a18d619d2c2b18b516350d731633964085c97e5182d4a32342d86317b2e45184b1592bab190a2ec6cc730a73340c6478319461cd6f34c132318731a6659a21c208529a5c82e56f3846e8f119a6987085a45cade6992a5582b452891146408d98e62345bca70730d9214990cd6542de6997350458cb9aba0479e25ecc08bdade2e6ae9a632c574cd2acb30688b79b20a53445a8cb9a519d2c2574a69b25182d4832ec28cbf58c364b78bb50cb7163156598f62e62ba1cc16a7290608d122688990d52d4bb0e526d630ae902394a315616e5990e2e62ac50c5cdab30e5993e26a19a1b129cca83982349152cd121c14ebc95608152c5a4cd2c65a8b9384608bb96d36418b141132d986ea6a14e374a51ccab31c1666c94612614a9a8ab0b785399a55963384bf0a50724c090e374a54d4559960bca96d9997052c812e58b1972bab1855ca5972344c09623660e25e445b162f229a2b4d160452cb52c67098f1bf2de2f21e46cd8169c3664c8a75fc2f2bf8acb4e23c1bd9762cab09519a5f57734d53)))))
(br 152
(k 7 14 0xf129cbc84986cc66af22d4d30e521d530e5017cd329cf35dc4f810ea98b9aee728bb99a264db0394d519a15670ada5a416f306ba969504504a736c1e230ab486db1aa08e5182334638b50e52a4394e16cd790930ab1675e47334c2da0d32ad970a736d7962d5352c4bc34c78af214634c6cc166635b31a6a9897afaa593b16e5aac61b61752a47880db5b4c760ce51596354106aa829d858d3b2d53f)
(br 154
(k 7 13 0x3cc559ba0bf2758917b146c59ba17728cf119616e7289b0c5152146608ab36d3b0c3a7613a31cdd09d0a32a4ab0ab54c5043165597754c5b9a618a09f28cab0c4b1615b624bcafa17d624bd274274a0ade32660cc705498d2ac6385498b34d5336cf557436ce1)
(br 160
(k 9 16 0x6cada0bd3658d15e05998e529590b684db1a6ccd904dadab49b6708438baa5e2d2564ab0baada38eb49b67a86346395e3743545dc799a67885acaf0b92de5b9b2043b3eb986ab0e16b354354bd0cb17e6c8db26c364658d12d636ca915906aab2584af1b66284d8d91561735dcc18c49a564d612dc3c4584d905a8d926cd55b42a418928cb73942da5a9aa1871875acf313e18333264cb9ab65b9b205ad4361c60d672b6cc84a99920c21ca19615cc558b9aa66d9729d85b4d90d55dc5dd6f0d515916e2d4d32ac1aa55ad61a215b364b71aa9d8638559a6a985dd53166312102cc89f2e427cc71775bc0e626d992d60fa5bd772dc1733145ca760a11694ecc516ec189daa62d26245b9530c9ace69aee16b67cbbade4e9b67aaba2d21565bc2dcb7b1e6d8598d95ac18f26c4b96b2965bd8d09d09d2e5692ba2da574f15640b69366c96e08516d52cb79b2306ae9b67a81b2b096e18916e6882d94d13a6c8d53cc2ba6a95607332641973354694c69722e65e9ca66460d691611995cd5d156172549b617231a728f116d1ca5a8a31615a4bb4ed3f)
(k 9 16 0x2d6694d93cca581b25b878956c18f30364b71e6d78ab5dd5d04bca994e2965aada06d9a61b62d56d54d5703557b32e29a69aeeae81aa60cab0d561d6d0bd9e61872ad6d5756b143055ababd80911ccd52acb0ad69f9690ab17761d5d5b59512f069aaea68a5aa6c086898317b5743065bade55c3446bd5d5dc2dc0c7355c30b367c3557b2ac26c1564d96e50c5ed5d6bcabad61a6a9860d5d2a6a5ab20c1aba5b85bad6b199a0cd5ac354b085856b1cab6b4a15936ca9a9615952cb08d7ad654cbe8c197d2a6b7b022da5dca9ad216b2a659ac6027ccd34410ea994e6d96b55ce1185181584665650e15a4156d89c30f160d6d07989b2fc5d8a35ec5ac1bc4f8b75ec3246a9610f35f57717d13e13e6ab0e152354ab0bbac21932d66bcb730e6a850cd55f432c3c46a9e6bd8399566686585e8ab36c3cc4f8db16e61cd90b50b55f45ad871772d661cd90b717e2acc3af66a936ae85f85dcb70c93c42d416a5b8b5936d79aa61d5d58d3b)))))))
(br 120
(br 162
(br 139
(br 105
(br 189
(k 9 17 0x14e26c851432c4534c313230226a5f4214b8895152679723546045c8b3ad65885f932dc866810aa696229a6ab426541b36fd4d63c33cc318b51c26d6b5e42ee5c8669860b933c26cc1234568995641a20ab214b90df90a59cb105890a4ca9a13518c408b38de14d2e5771a4858b385f2c4ab0379721a4214a6962678fa09b33c448ab33426c5c85c8a32c433c559521724c91a2fa564c31592b43422ce4c872ad6136b894709963d790950a71363ead26a95e15e2fc2a4254244d52bccf0bf08d564c30af1864c9b215e11a28e564a71592b4cd02bd4726a5648d2165dc5c4ac97716d63d611592165dcad2e42349b04d8b893528e5cada0b95c4a395a28e6696215e2a422c5b4850ba5c8bc8b92c4564448b93340d2548b913515d564c11624d99e1713642b42bc53a8ebc9aa8f816b174a911f0fe568b48ad1325893613612a4286c8bead26a8234a726406b264408fa688205792d25695e1de2fa136ac95a33cc305682acad1f45748d5645757717963c9a8569675ac264ac847ca1ab259c8d047db910aac95a2ceb5b1a11a3265acb390a2d2568995b431eea83fb7e37221425c5d1323e83f84c95e33d675341811f4990992541f48f8992b57d2e4e7)
(br 200
(k 9 16 0x59d872c62c6be96f26a2c659d591752b2bb8d1172254468d51322b5670cd1a92d25656758c3346a8992cc5342ad672c25654363c172a995913230c51cb10b12ce5dcaf2dec0812630d875c4be8a6b1e2ee2fec38688cf1661724a8ad67c214204ad13257ace17261c61d7f54c5f42b4d998f2fa2fabc9de11a1724a8b319f26ccf10b10229a4997d2bd630cf84c95eb38cbaa61262ec4d8b30b333c5fcad08513257ac6ac9ce0991522c461d432ee54c9b08d1aa5785e451d5d1325848d09a9712345e4855b4b90b91475a4c78c7aee5f4cd0739721672de116b8860aba5c99d23410a469a2167234bb8ceade58ccd5651f14d15a33431ac994d2da172172a6ace16266856afadc8468408931362348509b17424cad0ad5f42b430cd10a9b864d98f0d51865f932049bb219ae2ae2126a69472fa5caf211a14e26ccd14d2e419e63cb91c32bce704699a2e44c8ad30d5955c2a42349508d264488564c791a5341435342a4852342cc5d33cb90a70d15346a89930cd9)
(br 211
(k 8 14 0x30454cb90398fa26cb118616f584cb9872de5e4b11a2b695d0574d52557d04d84294e2de1fcab5ac146678bb16d0d5224b117e5f48116f564cd171187126a98558930b15bd6b153186ac8b7afa56a920136cfaf23f99735658d7f0cfad60b8a865e4b961c31ac3aa61261365d8b90569861764dafab19de059a9610a296152b38bacf8174b358cb916330c1721b87f26ccf39c0b317150d872fe5dc62d5326c5c4ac85e4ac97d67d670bc889264428428b8ac22eada05d2f25dd6108d3042ccbc932ae816d5e4beb3eb38d2ab2569720bc99f2acb95bc17d524cf2b2177564a58acade61cab1472c4cd47c30c4882da1748533c0bab79860ee25425c85234b9113264d9)
(br 222
(k 8 15 0x2ccd109b2c44a8c10548faa484d867ce730cad0ad07d0ab162568a99aa4da3e3640469823f94d2962f2a9b0e33eb185caee17d58d7f3bce717e1721b26748d08511a2e4234d91623e83e88d35430cad2bc5f4bb8cfb2616215abc96b61c6ad7f5245d42ac2e4b121424c5589b304234172499472c4ad1aa8f8e617217216b5d42c58f5a45ca9a0932c4851f4024ad258b3a4695e07d11a58a92304226a4863d492c4618af2b41720fa61a9a19eba83e90a6c8d52241532ee4d8c3564bc8176739366a8b684d4a6b1a5f46a55d08d5e45356d39cb90cf12a2cc5a463cb5af20fabe842ada31ea09721362ba5f4b69728f95203b9725585593624c1e42b24a972172bc8d094108d136bc952738549865681265497228c598953645d)
(br 233
(k 9 14 0x9333cb902a4c33bc2625c8bc8c32a4cf26c30c6a97e12656aae04d9de548c08a1b1a19eb3863ce50fa235790a68fabe9720672e4b317d1430feb498d04d9de30d792b4e70235592c258cb917726c2e55d15933426c26d636742a44c8498992e57d47c1265c8b79862fcd90c6ace62cb097d0a19872aea6b72b896935231ab0b1e2d258cae898ad655c162264af5859d0c3aba31a172aeae21aabe8bb8b1b3a5c4a3885afab4a3e11a16731631eb0972a68d509330cd90b58cd2c2574caaee33a2deb0b1e2d60b35bc5bd1f3557d061afab8a924488f8524ab0cfa9a2f25659d16657aee1aa5245356161c2b2bc847d9f5c456577179073af2ceafab180af5e5bf0e75f58702fa5595ebc829caf30d7750c5f41ded0839cef35ebe8bf0b956579024cd9b0ebc9a310b64d7103b95e0772bd870af6bc5242bd79316be858a3e1865faeeab8b08bcaae64d470b109917255c4a8b30d52fc5695e12630cd90bf132c0867c9331615e52cab3662eec9a3eb38ab9875ac73)
(k 9 17 0x16d08f9675b45b5312c2dc82bc1f58f5b4988a094708d63cceac2d48ba94d2c2282c695d36457455c6bd8f16d5f5c91972da15e1726cacedc8354d96a40fa234ae8ad2e46a49b2fa8fae21aa1aab8856aea2fe5d59d19d63c0b314e669aa2b461afa16d2c5351af19e58c19ed7b3e15ec38678af1562b4334b15bd6b52411f5c4beac618151c64c6cd4b47c2ad432a62b2534b897d58d8b18b0568d10b13358b1c335e1c562dab5f5790d50b91aa2b5793022f22657d0bf2c59355c5e4b085894d14d1bf5c4ab0af30d431712e2498be9866cd7926a6542b50b061b665f46cd715355704c5b33bc21657afa2fc8fac612617924c24d8d3bd5361c2c46c82042fc93534265351bf5640fa4c8d55f4569472bc58c498ab0e7b16a98ceb668face0d690b61caf0af216ab86c8930872162eca38ab06a8b92ec6c8689260fa539ce2c4af0e72f242c7f67d6b02d28fb46a388f96729ad98535b361c2ce8f89364c504a3861afa2ceae9716ac51c574be9875e4c6aa6172354535b32a62e25885f4ef30d570e730eb58d991f1b36ad635fc5f45c4beb724c45842b4a6856a82b48b4aface86fc618d56e459d8d2fa674d48b3ad229a6356163c2fe2fa54d9d5a4c69611692faae83055d5c51f0a699d5a41f4428c31aab89b20e0b1eb797105396b33456afa57549225e9))))))
(br 99
(k 9 17 0xc331a16961c67a9a182ae8678930cf28c618688c10a361d535f4292518b3056a92a98933b4574a688f9dab1861cb189957461d4d3642fc4181e44bd631eca30d944c2bcab0b49aa0f6264a315715e47d6326c55c5a4f505283e9b2a695d2fa2b4a92b261af6059abac9859860956a98ad9535f4a98995bc3d5690b5b26b78b515e2a6d5afaa49aa08b33c5785789944c2a453946bd88f9530af5a58706929aadafa54c7914a5ad791755645c99a12e66c2bd870af30e66aae0c3af25a4a49aab188f8b93b41770955c5a10995642ccb1ad6ae8618a30c32e4a996316323c5f8b35342445c5590b315e2fc4f902668a694a6c8564294ac899604a11262822f258d7d17935ea996947c2f6bc9632d2156ac8b92bce542c5dc64c728e62a63d48f8af0d124cab16f14b1b214a57aee326b58bb8ff54cb30a497917927cd10d1264504a9893365130a317533a264a09716a42a6598d089934447d410cf5c4b58598b90ff153294b58fa6cb2613224c678a48f55dc33d5318730c54d6315ebe9521532d6538729492b42de5599b2cc5a4a497e11e2fcd905f51f3367297117e5c8394b895a5a46c8b30d6a9a5c4be96b2e58742c52c5c963171172186294b884f902a499a0791fe5ad490d215a408a4af22a64c9aa17230249858d5347c2645caae72936b68b58ae96d0c15642ec23e76a165c80fab0959344b31572b657455ced2a45f45f4d11daa4b261ea2bcb79591a2172ab94930d35)
(br 103
(br 93
(k 9 16 0x2ee4dc2ac39473936a187a99d2ea364142ba9ce116d598615611215d20ca108314367c7730c50c61946608564a103f8d218c304831cea195e1ea284608ff0ce95d2842e45d48f1127a857a9208f3043357515e9b9862f61ca30c60b46159186d19422bc8316b21659ade2ea22c7f883056483304af03fcf528c3d43d4ff20c1825d5772844dd490a11662243057b2bd6f64c0baaeed989a95e5984d8b699724da30ff08f0b319c3047f0c616d5d460906bb84d4ff24c5b45989f046982bd95ec9807f6cd75182bb8cf8cf936c58318bb8f62ce4995ea1a9604997e316a584d906d18bbb26159356c995e041b1e4d84195e1756bd770af3162eabba96a18578c10ae9825f48317d5d4c355c162b88668bd9361722a56d47c4986696d364694b6a9217d26d5710b1435f4b3885b2e216bc8b897923408d5c4b91433456d07ab3e63d7b14119f2b263c6ca165f847cab8c624c17967cf52ae418af26dd709b11f42c1592d2ce9790bcb226757d42d971b25f465d1f0a163c2944695e55d431572f25f49791f12f2bd7b2ce4182850b2a5c30588b31427a8a903d95225441972091634b0813c1b972d392618f23454850926618bb82eaea0baa6833ac21161dcbe982528bd8b32bc5ac2d2548d51722e81f4a91aabe8a126ce717116b5e424c5645e56b6dcb79de19d19d2d65088f3bd9705759d19d2eaa4b2e33abd9529b8d082359f5c467c9b29a5f45dca095965c5dc578bb97d126cfa860c62b25f4f5177524ef52d63)
(br 81
(k 9 15 0xb88d10a3aba50cd914d14d5f56905dc4a8d12ad4356426c5a8cd8235592a65e49b3042f2a997e0d92d40a513637b5e608729532f25d4bf5dc6182fae18de31e66c216ac9795ecc990657aae23e2f64dd930f56749b8d5b2ec987aa865e42aea19690cd1eabc982bb82aebb96d2c25a543054982bc8ce8e5182bdb3e11f5ecbb8bdaae54c2c4a99524d8bc87a94d1971f4509795dc50c7a8b8af211a08d28468a9a286bb9b2197234bbab2bd95e2ee15ec9966a588581f4af2fa15eba8cd0af28467cc168c2cc284565350a111a85855ada578284af244142578b33342fa5795926a7ab2654c5d4668e50cd1ea60829c8d1425f46695e0af524ac8a48ba9ea478ac9421ea2bd7964c5d4b317510b304294ac9de2eab6aa6bb8c98e1854b36538469421de0b6548c154c64c2a5532ccff0ac9351625083d5712ba55ca49de2ae08d304a49420b1285791b4234be9a215d4dca930d6f17b1712fa5a8d10c7a16608b49792c4142ac842d9118f50d710a95d463cbaad2152bf82eaf228605d304448b542c54afa1422865e57125e31eac97d5edc310b060a168f84dad25e463cbba9219a6c85f4b6a3e1fe6c9492a41debb96d19154d572fc26c5dcd38bbb3ea18b897d5b45e4a49dea58609492f619d364a94dd63)
(k 8 16 0x5345a8cd0f512654ca1982064d6d5d4a1aee598498f519f11f62d4316d54c50cff054b1665c5c465c65d532a465db358c58cc5a861729a96636632ea99364589a811a54b865990b2da68c42c65cc78b307b0ac9716442e57d2f285906e18284c790630c2d4a18a92cc2544693673859a6eb1839cb305091a1524d4234832cc85adec984d45b4a696750c830a0a9a0f62d45f4528b55dd430894d42c63d8b508962d6d08923411a9a93e5985985041f49f2cc5ab1649a9605091a1c45dca1564564d11120f518c4697215d2e23c8b91a2bc84695d0a1534a915963d432ac33a5e4be906b18509432ba4d41424695214a1f4534a9344c30409125e45495926d7b2bc2a40e1b22b18c30c32f264cbe861ac6bd95e41893018f70d9158caf26d57)))
(br 97
(k 9 14 0xa117752456d372b22ea2d231e5f54961d6f0b497161c9d89b9421772e2c39595256308f0a52faa4aae16356458cb7a9257828c15e34916b197e2b607d4d424c8d55c2c2b18a750c4d56f1632debd89a95917d26a2dec3a9232e9d82348f26e25c5f9261593d57b13516f5644989a849af2c38bf55ca30a517b0d62da2c2bdade146498fa2b266824d632de5ecad2bc19c478a49fe15a49ab655c23c568af58c15ab1ab2778ad857ac659c29a468ad24ca905489f12e234ff5ec24cab8af30ea186a4b09751f4ac8bea929a9766884c88588595e5a42164ba92b181635f50b25d6f0ad13609b5ecff0ad14361c7f87fac6a48af2ec25c26c23cbb5f457aae6a8ab88f2c62fc1f42fccd63c5785c95d292ac8a50af0a517417b2c6a684bada7f85dc57a9a528fa5485844992e29c58c1a25d866aaec791e12e7f8b48bd9ce25c39d630a561caf50c13e1461464fb0eab87389f0970b68a52e49f09f284284ff0b692647b0e5d86449715d5842945d9a228431e5c8a50ff2ec8f08f28d630a50a15645489f2bc142bd857ac65bc8b234d9)
(k 9 17 0x8f849b3e558b793514b32613225d875b47f1525a44f94b0a59675b48d24c0fe2f24ba76bd8b39792f6141264a958cbb04c8a908d5b58711f16d2ed63296598a309a97b1f41f56d02957b07f14352c7d2ac1f4b339c1262eca92b4af16d2c6176bd97e0a10b30b15a45348d08d5256d2eccd03957929216d61ca5ad208f92eb189d91f15ec38b5a92292a58b4af60ad4ec30e58d3b2ee5aca5ada52579234bb04b96626406f2345e50b264af056857ad6bc815e26c9917b15e5688d5e4812ec0b32bd630b696615e2fd6308125ea1976342136bea96b482ea58cbb05996a57a860bcb0e5d8af0b19762bd975b54939cd503e94d1871595ec142bdac64684f827cd12345bcb594e2fd6d2ec03d97229a5fa1657863d4305aa86a59660b32c62e4534a542c5b415e599631f42954d2a415e29a5cac6468254af077294c78bc94d2ba5085094e23e29a9784695e5ca865d9ce6c85d85d4609ea52416c349870c107d5d4f52ec2ea7aade558ab96324c50c5d8529462b417950cab12627c29a558931635045f47b28c7d2bc52ca196308116b1491127f8c88c6b18a48ff28cbb02925097958c61c1ed4b50cbb16314622458d492bca507a9761772ed5714b2bc9f33429257850839969073524af15729c55a162f254c9b354ef)))))
(br 137
(br 105
(br 163
(k 8 13 0xa706594e5f84c8574991bc1cc952bc5682fc850548fa29c55c6f2bc5e4549965885f8b109f9522e45faae1325e42cca73d40fe0febc9622fccb0534b10f42c44d0cb1412247d0a9234af21c2829f8a682a5732e45749518f2826895e1a2215810504d38b2bcb3e5ac8f0d117f67c7f19f2bc1fc2e5410b92febc8a097923d4b0be96d5e4538d8aba3456f3d4282282cf8a0b262e6468b11fc162538469a22f23795d07f5ad6f31e15215d08d1aabc8ea2c47d1124c42e45888d152225672bccb2ac25c5f458aae3165ac2345584a8ea5c83994e14e608ad23c3444c84a91e0658fa68868982558a7055afe568b11fc1bc53b1e00fa4c9ca5c8ae92a1935aca91cc17229c7312a588b695d14ec882b59114b2acd12bce7)
(k 9 15 0x14d14916f3442fd575642b4af0ab8ab95ea695214e2fe6fc7f0de08d5bc8f08d2bc67c2e4af50415ac799f17e292458a765c225a52ac568a914ec7ade0a90a91bc892bc1672a48955c132244af17e0d65389b0bf22d7b30c2b44785246f1712f27041bd4906f32d6f2ac5f8358c32bcd516f07f089196196cbade558bf0bcade30caf2c459ccb8b494908511a5f4b10f530c1527a82bc890d132c8d095355a51491162ba32c4f4ae858afaa4956cbade58c0af2a48955c875ac12a2346f0b392a598bc8aeade2f22fd4d31e4c8ad0654bcab2ab97329c1b24a85391e13229cbf09e9322344a83e87293229c4888d1bc4395e0af196ac971045ade63d492b56b0ab94e2aea68b9a822ae5e4a71d2578b7a9215e1bccb0a719614e418b3116c785997eb58b5863d5729d7d2c431eb393f1591595756f2ac61c15eb5aae0b90a92b445ad6b78ab85c8ad15eb7afa0aeb7eb78af5641322b45f9160de57b1e61a1615b04c8b35ac618ba20433ead94119f5ac14eb584aab6c38b5ac6c78b58c355c8f0c337e65c63d4d0d58deb8825da731ea08265792b2be83f861ccb65ccf8dfaf6b5afe0a91cc1cc59af614e264e51a215a0d629cb312a0ad5acd156417231ea6868ab2ab9630acb66b38ab9bf37a0736bcdfaf658d6b1bc162b58d1039ad6538c79671a22b559073504812bce7))
(br 133
(k 9 17 0x3556f2cc2ba13240829d7b2cc16f5ad492d4d50d93a4af0204a48a108b5e56b2b230e5ac8112a26e26e63d6b2cd7b354af009b5ad87354364524a096ac795eb19ce2ec09b2045c8b32bc4f8bf3344bcbe9710d5022d4931e6a8a95ac2e2b095d2b26c863c524390ad1bc8b16b06f574d919ab795e1b24bcac97b2e62de294af1521b22bc54b0e27cbb05095e27d5730c1024bd6f0409931523956f5ac186b79612b20a91ca37ad6c78bc8bcaba5ad470b5ac2c38ae85a8409da26458aa61665e5610ed56430931097ade51caf28c4bc5ecb9b1e61c61c61c971af27d672ec25c6bc4baa65ac09939440872ad6d795e28ecf81325ac5495e15e728de2e261ca7176c784b85d42c5493b4608c36bcc78af27d5702647d162578264af10e508a495a0992bcb505095906f264af3942642bca12fc5bc2fc81162518b792f1ce4b8a958ccb0618a112aae83e94a2e20d96fc55d4d2bc17b1bf61c6f2bd6b1530b4b0e3656b2fc55cbd8bf5642bab8a7e6a8b58a51322f25c45c5a132a5f4b48b5856b7eac8564d39161162d4558dea99aab782e6b48bc9323645ad493552f13e1322a616b1bcaf16716b58d2f06f15d2656f3544f9960a99025089b0b594e26d690a11866c8a53342aebc82c5491326fc2bd9f0b308b284578cb5bd6b16b2ae16a5ad49196a98ab82855d156b78aea7eac864d6b16f5f42ac61ca75a424cb914d2652f394c7)
(br 182
(br 77
(k 7 10 0x30e534b88a59635045fd530c75ac30ea08aba765ac8f0c38b1165415a4409935042056b36439c54cd91ca548d093b2a6ae82bd6b31ea4b3a0c7b2e5f5492d2988c3857857ad661dbf13b3fc55cb5b3e13e3fd970669d60e52f69d97619a578bb204b88a91caabb1e0e55341ab5f5574ec3047296354c3956b07390a2a46cae20c166d5d5fd79)
(k 9 18 0x19d57430c504bb3447281665d8a715e6a8739ca1764ecab858c9739cd15e414616a4bb520a3176bc9fe1d62ec3055727c5e4af1a918f04caf2645c535aa9ade65819f32d711ca15e6a8658c1265796e4176a0868ae2196342ae8c314e186688bb2e2bc9b214e1e654c4f99630e738bb0cd1ce7286598204f996458205411874ecbb15d2bcd516f30c51ca0825ce704f91628ccb18614131e7f8c3a765d8b2147684a993b18727ea091268830d410c3276c7857a8e16a58d533656913b027ccb186518af176c7865caf0af61d6b1795c54903fd4b2ae11a2c422cbf9ce24c5fc5058f27ceb2d665829454d675c42148d0af2ae11a33eb3a9a4ec5c55319b5ad79063af23566a54b17958c9f8af50414a265792e2e48b8a9214723411ad08c3b36a082ed4163d693442ec25c579ce1ce659ca0ba18f685413220a50e72fc618ba2f21326196b2a614e7385994a3e85e499235c50d0a822942ced396b33663cf31ce116504c31631b95bd5367454c528528c31f430d8f28e5ad75364a90eb116b49491692925a8589475bc2d42d57916b61c9909f30e2accd0b5a92568ba88b30e3aca90b12bc2ac739ca6582b465a765d84f96916f17907290e2ad6f17955d4717930e9d8bfae26596b3041520b258af2334728e72fc3fc3955331c2a65988d08d26454c5fd410855c56719b1b31b359d4d1874ec59cb7a8e54c2b57d5a42d6cea921ce19b32d4b19b14b0f367c9f14b39c39d7b53461c55da13369d83045bcbf265530c75ac61c54cb5982b885fcba8b3b3aa59875057934414118e7f932132a3953057932b58658990b32d49314127651c29d532942fce73647f))
(k 9 15 0x14a25e5d85acaf0af2a65ad5730cd91822ce27c1ea3656f15e15327d5730c598a5827c7d2bc3fc57ac6739a21260a514d24d531627f824c579fe364574ab5041b2a99861fe2acc99635ac3047f857a824f98e18d1696755328e2eaa0850ae2282a68a39a12e2ae8ab99314216263ad60a98de4eca396b5fcb78639fe2bcb318111a31e575690c3282604b895a08d5c58d18d15d5a54d59c684cd8e2aa608d1fe1f4c7aa62ae9d9412d6ce8589412e263cb5b1a18639c54ca3a9625e75a9abc9961ce5740996cc3fd8f354cd8f35e431c30e639962fc7383544099617929cf30729aa204598bf39caf5ac2d663986056996738f313f196cd8bc95d3542bc738578a73556b15730d590bf16909f574bb19713e1625d9960b585a8d66a8bf2bc659ce30d3b0be9951da5e5492e21aa2fc7386198eb594d2c69785e4d10b9ace618cb0d1196798d39ce27e39d9b0d137ec78528b11ce30c14d6fc569861a230ce72bd6b1630c35341963454d59c39c4cad629ac6839d6b4f439ced4bc0d12bce71971ce2c44f99614a2c4bb05686b06b5acaf1ab25c5d9869d95215d5a41a27985d9aa66cc78c308b1ca2bce75e46fc39d8f0cb27c19b32caf0a12ec2bcc33fd591492f219d5e5950d10d516367428c5d9a2ca85d85495e61ad21aa30c2bd691a2a68618619aa186658bc94e2f268ae2978574af12e1fc2e64f8ae9791623f89f59c5e46b497584355593fcbb06896632cf317f0d52bce709709f2ec564af30d3b02cc4594e364354f30d516661822cc33341fecd9871871bccb2bd6b2357b))))
(br 133
(br 105
(br 97
(k 7 10 0xaf264608b10bea9211eac8992b40ea478ad09713223c56ade5c828cd95acc1172478ad63c2b4bf0bc95ac38568569595249a8a4ad61726cade45811a29c7755c2d63e9b22fa29caf02bd7d1f446ade05f11257808a5f424912578de2d64995a2fca9)
(br 87
(k 9 17 0xea2455d16b2c44a8988b3234568534a90a6952468bc94912639cad016c69234489aa15233a4694d2c40cf5acb3334a70c097117d2e2ca8348b95642048955c334bea8e2fa1e44885c4953a42e27494d2a408119e5ec9511aac8930a9534a39b211266aba16220419ea6952152ae8234559522c5475e41622a59d15a0b31ca5c9d23645c97b254394ad17b2f25482e4cf2242043a4a92c5bf0469520732540924a9475ecd50951d25883a53d0e512ab0972d481d2679522f60f2398a92542ba4a9b22da234439721ce0c624cd52b44f4548952da58b26126254548748b933c254254790d26a8408a90e9254b15f4224468813356b0a6952112588b9058a7e58ca38e617229a589962b5411f433a3e8aea7a2b42cc1ac4fc735ec1fccb112b59351590359aaae88d15aa381cac6859ac24c4c0ad615a12a44a8218d2a42a54d01f559674a69cabc89203e996ac9810bbabab081caacababc8bc9812b4196bc96b2ba1caac872ac2a685357913529aaeb22095584891d499)
(k 9 16 0x5385397930429c292b595a488c09a92f24c83e88d0ad244a90b6a822f245858812c8529c4385892610e558fa0ba1f49913514d11a29a5382ad73126458bc932428b496d1795342a57d16d2ce535351f5310e5163262458262a0926548992b41329a95311f5c42648b0ac8abb1a4f455d7d29d9504ca3e132478a99471265487291629a23e63c67aae1b245ae2bc88d47c5e59f08b2243268f99611a32d8f0ba0bac689fa9a1ca56a8207339cc08932ae12631c59829c9322c39ca94fc5f8598348870de11eab95222ccf5adb30214b08fa9e8ad0399712b54113d05ac479ce9eac24c873afa4a97214e24c16b234a9102524ad0a996b304575791524c8548952e45740811e4205492b57912a1792b49906d2a429ca08a092a5c95614e2ba448524a72445bc204379662ba538378a711eb592a08f5e4ae8aeb220b3575592640de23d6b0478f2bc8bc932569aa12a2d2564b3176159254ab15d2f260805d2cd5d254d904694e5c99e7a80f228e8f8bf5e415abcab22b25acb922c55c2ae67ad610a5a4b5a8e0ea5c4428590cf1e5790b899eac94e08b14e23559574cd)))
(br 99
(br 108
(k 7 14 0x12a0ce9421592844a9eaae8ba1612e4b8826c3546795e0de5989f254674564c30d0ad65e46a571354a119d2a55d0564af28254d5d2647d0508813545c8a90a92144596730cb58b99421a161c5096b5e427c619262ceb5972285ad04fcb9963564a15745e48116313e2d6619523e85485e4d55749953409f4fd590a15ac2cc5782c6b8942678ac93e458ae848ad66199a0fa0b3534a912a524a5)
(k 9 16 0x17130c7695d10254c4f9690b58ed5c4b90c3564182ae97130c1f4af0810855c4cd2ba19a14658c6d294574b8ab216d5e41755d08b254c11e42c4b58cd5a45d4b18c30c3304579521813cc17c5787b0690ba59ae6136a983e86f2e622cc3173186b1972678bc96b0af186be87985791608b1c44798608f5f5752d45cd6352428421447cbc96a1025685899a5240fa4b8a30b8b3e4f89b0194c14d499171132b1972768af32c2ac1592ad792842ae678ac9564d86095e0b133569034942126488b10ab2b5490ad0ab26c990a1302175504b097d47cab89a8be9572c65bd530be9262cc2b4a15ad490be8fa11e768d20a355ca48b31572b424cbbae62bc2b4a15640fac081f51f5b4579590b6a3e24c578b68fabc8a1012c2cc575e4a12b49929415eb59350de17932c644690a32a6c08b112f5cc2a62cc991462e63da3e7684a8c588f11f55c59cb1a5e0c9b36c09872c69f9da4985847d11e25e54c5b47d0732b42b57d47c644264b555c5094a5c9ca29a2ae205712a62f21ead0ad21672aeb88b48b99222ae50a9a2d2a99261622d4658284284574f522c5c4569863caf2be8ab9731ca0588951a59d0379622444a9ea2ee15ec3ae6b4ad625e12615e409535e41572c657af21792bd615ac9917b27e1ca55c659731a55c56b08b1ea1ca668af0c69ca4caf22e655cc305592226c578cd99119a1633d49f865c8b6745d17d17b66c9b8deae63e9421532c6694f533a47c2bd73254644bd8cb23e5cc99575590930930af116beaf21535f4579712d4ae82b57130c5f42b448b2a122284c356433c2c4b68c995a67d752f65bc26d3f0409665ec458798de24c5cc732bc55c2bd7b30c5dc4f5af58d6b524d5))
(br 93
(k 9 16 0xc3a9a15eb58b50a327c0a73957916a5282648d16a16d5ac2944aac22647d00e6bb95e3e84089f26c1f4b59322d42d64d91aae8136aeab20a913646ad628252a9a0815c4ca93b17d2e28f84c8a727eac8a19633263264dad62b2326b5b1e09321c408409225f84584c9ca2ba15a728568992cd5908d09b116b592a0fa1cc1cc9924c12a29c7309926c58902579aa7384989f05b49f1423e855c9f2c246ae21612354905a93e5bd5d05d14a11a579520285ab2c63bae25745cd6917b2de5d43bd635640e4ae95e15927cd933425c2b4af0568ba5ac8f16326cd530c5d4ae8ac96b2bc5cc5189f16b225570b98bb9665782bcb35ac51af61023944a8c78469d25f4a6942bd8668a12fa2e9061ce548be8c999d5645496b5745f4a558c67c57864d592e2b789b859af6b581422a4815f420cc78e75ac2f6b5ab229205d20c60ad652ac615e2fab196b0b19ea5cc106b59592bd6f5748b06094227c3b8748ae959284b593722c31e5cc6cae257463d49152b182d650af65783d4a49061423b8a3156159285731711494d44dd6b09ab3a584b5ab22925291616b28426aae850afa3e952b78bd830591284448baa6e0a120d7315227d5730c584b18b1ab22c6b3858c895ac28cb794aa08172be8a92923e8ab99a06730c8b08939433a2c56b0a95d43348105d295631aa5a99e276182b385ccb93945dd751732bc20d6b1611b30e6b38af2ee2d209f36a5e4c6ae6b385789f5753b1730e626c578b35ad87039c4398f24d933565d42c46789f5cc11f13e5c8d91735e49309f28d871af0e610e4195eab8498b1093504ac85a90208d12621c2c4a11025aad616aae85882b45c846962172509ce7785748147c16b204d52bc28c2bca10b12fa4d99e19e0ba204e72a47d161149204ed09783e95e7285f9524cac61aa16320cc3ad65045acb104399e12e6a96a0b32bc9909904cae6438669022cced5bccb)
(br 159
(k 7 10 0x5b4b584597e2d414d1f42c25acf3234b92ba2d4af0c39de0ae916ac8748d92deb58caae2a496a578438ae9693d56b08b26ce7073ad62c23cd5d2bcb3022c22d6b2cc5659339ca70b896a29c136b184992245a7aa4ad616ab196d29a2d65bcb1aba1265995e5f9aa08904d902798b48f32d4538ac8f313eae95e276364ac96b15e598b18f32fccd)
(br 177
(k 9 15 0xa496a4c4bc8a117d30e0932e51f2822e25058f39c2e4990978aba3e284b91362042645c96a1262644395a76826c8b162264498d919a3b45297e4b8cf04985f51f25e4384c949204ed1de17170cbe822cc119a295791622e232d4114119a5f45296a2825745a97e679460499b20d919ac78930d53d57116f5748b03658f22d4905f9b219655c30e45b1e1b263cbf5c42fd5d03658f5c42b559524a301f49709b294d906c8cb31e2fca333ca930c5ac0c7906b596a6a8c792629420c5644499a15a2b25082858f364364e92ba458564379773554907d11a549860a1116668a5024d6b2d408f63d712d65748b102254d52fc5c4ac81062b56b364a49790d9204a11f4234c316b07d364b535411a5346f2a4574ac83e9ca4c8408a91715e4a4962658548bf0728812d42faae96b16b2d48b354e712f2ba0ceab22de5dd735747d0bbaba5f46f06f13622463c5f5af32c65cc78be8c797d6bddf0cb066b1ebd95731a5e5c303e8cd6bd6f20d6b0749622545c8a9112a08408bc8aea92508448d925412a419725a8418418b88de5082846f2a4c333caf)
(br 183
(k 9 17 0x5991a2d65f42f2166ac9422f654aba3e8c997332217d20ca1854966ae8a18b32248b064d7d5acab85a56b2faae96a6785ccb590616607d5ed6b17d0bd8faac8bdad6ae8574a12d4cf35418c5cc8319108b5ac2842f65aca111245aba2d4cf334354bf0b511a16b2ccd515d36433c166b59aa29256af616b5c45ed593341aadc8b1524574d919a5856b074aba5857115d4d45ec668ad322ac916112234234d915a549860bd8890a914a5999e2e47d1491aa2da5c91a09555cac95a12a2cc28e5ad5d1f4468b936411a204ae966669e657817122cac9866c8bf0ef0d915d564c33344d42845f9162a41ca67430d59234b68cd5e4524ab85659f0368a9284c35e457afa0e52341b24599aca85f5710f510e1b252aa62929a96a15ea08a0861870d9d0cb9d2304c8b2657ab20e1b3a608579d29a8ac87aaf25257d574cf28c21c16a678768b533419c3c8c11842cc394549561da5897215333c76a6251811a7793128cc30c30cf5643785483546f19e59ad6112564574b5952d1816a2ace50cf1622d4810e5265a31665185986691a2642343e952798ae92f2822ba30c4cab22f2a3ae62820fa21c319e610233c264e528c25cb330e5ad932bccb)
(k 9 14 0x19a28ebe96a5341327285353b0a951d692e2bc85f56930c61c61ca50a55e5611370cb19a4dc810b3059b2665862cbc9aa334f351c9a83a4a4b26beaba01ceae9792ccd515d2fc62c7999a17923eae8a732d47186ac8bc9b9292634b09aa35e524cb8c9aee16170d8f33c32e9b961334142254d51325f86799659815a45b72604c7822d3d0b323456a921163a53519f37eae8524d91d22b4a906aa922a4459de618a485498f1d2ce9310beaee1bcb3161177525af28e1af6e43358f2d24c4ceb0e5e4f35ac2c42a4cf0cf3945c8d90e533454c1ca2a57933cc10a73cc2f22eeae99e7782f22e4e51521724ec28c8727c13e7999367c47d8705c9dac799602e4b554ccb3bc970c12ea060942678c7a6e7783646f0cf2ea9b93e19a2766cb0e05d4b90a1304cb175187284d907d3a49f25cc301267495930c5ac61a926a829a548ae8a92e25098639cd91721e630cc10539aa2644f99304c95d1b22f2b590211a549e628c2344f850952619960bd8de14e26c152b59963e9e62baa1820579112336286d597311f37ebdaba1d2254b9ad64185086f0c129ca30ae96b5243cc41879ad6bc84a9465a86589f01f5712a4890a520c2f63e89b93e26a4184dd7b1dca130ccf0f3040af22245cd595745c4a709f1025a8b8850ab2618678a7394cd2bd57)))))))
(br 105
(br 163
(k 8 12 0x5381662ad9f0cf64cf52aebb96d52d5d15a498a30f323c33c8b0cf0fe2fabc8995b434655abacf97b0cf55d772e40a75dccf156344cd1791931fc302334a755c3d4568458d11a5574b905594e2b2ae99a19a1ca2f668972bcb160c795a15abc8728bc916b68bc8469616955d2e422c574a71770ab234d13359f12c2ba2ac57449836956609ea5f41567a95a17d34a1715b5791f45048d0ab244448995fc2ac9504a9822645991a29664c93574344c998b2fed2a8226424d79162569720d12444b88b1aa1a22ac8d162668e60a72f27989917915a3557d1622d224c8d054a822646a8b116723433ea08d52b56d1411412545ec798a09561566a85c9263e85c84a9aa2648d5741a2558a7334af)
(k 9 15 0x8d16d2ba5c85c95b0b89d2ae9ce2c41f4749495dc0c139d5d2ee678335792ba14e1a7322478bf91a68d9f1fc3345cade0991f4af34455ccf0b312a2de55ababb819a68aee574254d50992f2354ad3cc1322348b14b32a53858cad02556737e5cb1a15abe9a20b30bf9326083e84c92a5cb4e2f6bbaba73ab21021b32ac9a98713564c6856f18d2ba2b4b7ab2bb86782ad6d2e44db1e31e2e4931a70cfafe5e469d9359c5b456b161bf15e37a5b5b359d8704086ccd12e5790b115d2e57f56c2bd731a75bc59cae8cfab2bb9e607a96763c39b3e2cec5863d5b26c26c61cbfab65cc5b4b695a634aeb4216d59d3515b63cacb3e32616d684aca964fcb9b16d3817226d792b25683949914b5e456ca92ce1260fa6585d2e56d6cc15a15a2ceb6b6619d59d7367c59dab08f64d7739d4102549931e12e2c4539ce1f456b2659db35f4d9b26bc98f1b332e63d632ae498738ab99315d58c9309329c8d03fb665bcc595614e1f4ae9572c6679720bc94e0c68e63fa962de0fa688bc95a639560ab2e4568b19662f2539ce2f22faae99e7a8bc867aba07f2de559a2668bf99118157439c26a12ec79ce65c67a8231e0ce31cab94e4989a97d575930e717d2b2c58beaee63c09914e738cf64db318b366cbaf22e25e40f55b5972ba366bc9265645e4575975f54b07393265d6326d53))
(br 154
(k 8 13 0x187264ac8fa17b5848d0bb5bc5bc7fade56c1627faa664ca315b6e55b1325c9612ec56d4961ccb054c3cca990e5c996ab85cc7d0ac8ab13e2c47d32c468f32bc2d43b4d11ca5f8769591595bc578d103fcd11ce469766082fc588c11ab6949b0d12945dca98a9162438f50beaee2342eeacaba2fa2343a4acaba2ce978d7aeebd95e2c21495f4d10e72eeae9412eccf0a90b69612ba2a4574e93fd931670a917b564729fe17d2ba7f9d2b9856497ae6678b396f2da152524ac8b93b41af6a59357427d5754cc7)
(br 161
(k 6 13 0x5e57d2b215e2fa51857956df8558af66cc79775657b12f06887b28d7758c644b9857ab2162beaae2f22c6be95931e5d99e34256461cab0c3ac63425f53b15d564bb15d4fce70bc959159574af17161c2bd6f17b4fcf3)
(br 182
(k 9 17 0x2ccaf33c2ba598678d52bcf30bc8b333c5f9462d25d468c57a9655ccb0b314b32c5e424c59a9628ccf17d55ca90cf0a599e51867ac63cc14a5497e19e2fed59b3326b399732c25c25ccb58c5fccb8cbac65183fccb5bc6cc798cf55d790364a90ff19b29422c4cb2e4d8ab5e4c70b19722a42a472833cc15c46697d5e431c166a599e3362c46699632655d7d524ed1b13521c56a581171352c896957553028ccf55cb7987176bb83fd5d15d31ebc82cebc8a3aba658a49aa5787983557d17363cbb0bb28d870cd1b29f8738be9aa15d684bf9b31916b425d8f1795f463d8732d634ec26c5e464c2648d3fcbb08115204d9765985d96a1765c9ce172799b227e5f8c3863c9364c54c3fd9328c1c4382c9af20e764ca91b31665c85c57917243861c738d39971caa9b264da962961e6b795e6586c8b90cb146116599520b128c9b0ff1365d86589b1661665495e67859c5e4549691b2c982cca95ccff0a90395971e49b0a95bc1523c8458e535a4db261521933949b2955331d41)
(k 8 15 0x2ba18258d530930ab2ec2a6639662a607f2ad4b39cd10e70e758c518af166282639b20bea8e574136c59b354d4b05f55328d5719d1da5756333c296a389b2a64ec61c31d6f3fc5e43fd532e2b184f8b32c6579960e561c638cf07d2ea264d1059a925e4b88cf0cf28c639da1dac68688cb16339cad05d8e74ec525772e2ae8bc9692c22d231e19ab198d1dabc9610bb19332cb18be9aaaea765c42ccb195d0af2ba4fcf35649b16327616629ccd09956412f25c9914e27cd103dab215d4ecac92e2b24f8a73545795e519634eccd89db1e5c427c55aee17958c76a5e15e14b27d9351ccb0c992f22cac95717614a51cac851aba5782ba57a8e5989797758ccf0c38c629c4ecce9a29f8c1068a76bf93b1aaac92e33cb306896658c8b0bb19e4185656306aab2599361162ec27668868ae69f95609758c2c64b966659ce16928e28eae8bcac22bab895e2f2ab8b09474fcf32357b))))))))
(br 159
(br 152
(k 9 15 0x2165ec739da2c65edbd0564d5055ca73549d0b52f457c5388b2b59505aabec3ad223e6640e76f46a9166756919d2d47688596916a66ad60d312f5a57b2e6192af86492f19557cb515f61c1de33abd9aa2f66983550b31d6b1da0c92d47699aa483b47498a3941b13a4c51ca5e834eb395f2d2d68af9692d6ce828e738bd59c2b5591475cc2b56b0ab5bdbd34c2b25ac34d5f6741b359cb4ab2de9aaa0821639d5919b1a92e6b4a8e28eabb2a15a13e5e83259d6555f1630e88ca96f3259d57ca396a312324ac8ac9a131216a64ad258cc48c4a92564bd6f40d542d591926859d3246a9922e4ad17a6543557b1ca1aa34c64ad2d68ac82f4b39aa8598e136346698459e62d442cc73356b0559a631408b24c5ac1cd672acd317e394628ce8b49a6524d52b422c64cc70593545a45acacb260ba2a48b34c624b4ace5ea82ba839d6b05e8459aa324674c716ab5863d6b61c1c51cec3abe51c3556b0dcad6324d329d6917b1da16961463ad6aca7a2b217b2b26991618e1a617a6a8c722d5f32632a1ce3254731219519d5a4cc860b126a8c7149334624c957cb515710b08b39c382f69991ce4c89f0ff21639cb557d8715915f3247284690b2b21e64f99a31ced0e71750649896c58737a2ce61c57cc7664d50ab216668664c0abe524d32e618e31228ecc959354302b39a6c8ad605597e2d2598cf96911a5d8c735428e292ac8c4949224524738f256823464c596f4bd0d3b124c8b495215917ad385a4bd174b934c0c793622549354355892d41ce2ea5c8baab2d3834ad22d4c55056d)
(br 158
(k 8 14 0x1492da66431d5d0c91763165acb30b329c5ac5acb318358cc75a4d50c90c5a8e654316afb420c13246aae2ae82cd690b311e33a539920b35a4324c73045ead61922f49934c5ac738c9057b5264c7d11e22cd30d32fc5a8b598e15f31ced58cb90a715d2cc5acad0c895e15d2cc62c3a9bf15d22caf5a41c76f45395ebd9aa1bd1bd5ac12ace8f50f52ccb382cc399ea1eac8942ae9aa1aa27cad31c5fcb48c8aae0fa29cae98e14ebd89f0d30c11aa2655d3d4769922ae324254458c914e0e55ac9934cb956461c5b4b485d8bf57d5d0a3ad257cb50bb09b1951da126c3abe7599212f15930e17f564cd983292316b4aba859aa6382fe5b55929a638bf3942da2fd470d505397a758f317eaf85f8afb0e29d2f3640c3aae2be6557b29c1825fd592be2f55d42c19557ca763c2aec59910bd0d52cc4caba2ad4734d13)
(br 160
(br 143
(k 7 10 0xb68af0ae9725d42655d2e47557524439c574de9562f56934c34c2ce4f89b3cc599b20b91a68598e15b047b16a397a18a2b2628d55745a56d2cc99172172b6849ab217ab49a673824c6a84c8d556415aac969314e72ec42c69885926639ea0bb166738524c385ead2599b21832e42d66c95e2ecc496d60ccb85258364c64c5b4f361c364cbae659aba18759cc998b0c55acc19730d50b33656d2fd3b)
(k 9 16 0x2da58c64c7f16d3142d2b69a61a65e8b68bd29a6c823c890568569a2365bd0d91a23166393eac8b52bc5742fe61d6d5a45a816624cb95a4b18e18598c398b27c5798316a63d695b463d950c1b3e2d42cc57ad2ae9a21672ccbf825d6d16d2bce714d2fc294bb1672da62c56583574d94ec132498c987316d58cc70c72bc2e44c9a629a34cb31691a26284c82cc34ad2628b10c52e45a834d691325e8628b915e2d45b4bd0b31a35d55d02e5a15a54d344e702cc4fa9a1262cc4fada639b27a82bc5e8ab2a4189234b68b689d936b497615957c26cbb0bb5b4b316d31cd51d62be5f83c82ba4f8408bfab25e98e748bf02764f97622c3d4b698e2bcd55a45a85e9d662804fa763ead25484ed6931427c1eab68b3ad2de8b6b4a2d26255d234312ae84ed6913b2a56d2d42945a8a925e0b524c9788b314574b48b4ada314ab0a495613e2cea696d24c4c8675492950b31c2945a45b4c72be7f9660fa2b413b2a4af92e31c5b47f2cc13e548c55cc25cbd0a6ae611a5a4b6a92559e6063a162a4af9660d22a4c52fcd10af96615d1fc4c8234c52bc1fc579752f418a57ada1675b46555f2f4b316a1665c92e15d2cc4484996a4d9e617a538af8528c28deb125b48d09b16d234993fc57cbd2ec18ab6849859ada16d2ccc53cc978b0826cbd0c3b7a52ada1522f44caba8598e10b2be5d49d95d2f4bf3642cc588b99492ac69c6c46c56d2ea574872f452463ca49623422fe372b3a8e63c28eae8ba5ea162da0ba5e85e90e5cd5f34d13))
(k 9 16 0x598bf2d56d18317e16967455ada2ecd10c096664cb696302d4c926d8357467458c6756d344ae8bf8e511a3462fe60ca51cc2cd7b534d12da0e6538675bd2daca8d28c18e6ae831c569a23249f564af16d16618532a18ea68a1ada6a8c914d36415a638bb14d2bc23cbd08b18e5986394e69ad62d43025fcb4971534b69a228618e59aba7a860cff25e15f0d330e57d6d2cc668ac98325e1a6afb3a285951751692e6585950a951cb693b05b46a8eb654b316d2ec5fabe5a85d8b497132a29a2aca931c42cd307d0b68b197b534c717e85857d6d0c70faa69522be5348d0c915669b3a0ac956728cead22da2a42f4d30b557c56b2a2f62da9d872b7ea68b08b685ed6d1fcf31a6469666882be6697616d23cbf057c7f334468e52cc5b427c57c7f11a5d8bf344ed02b25e9e65785e89f16a28e564d908b354759662be3accd13b0ff60c3555f0eb564bb1472be354c49592fc53413ec1a166381666aa8e28e559a6aea260699a219534ccd04f95e19a69abaac80b33cc5fad62d6c79830bd9a6a399ab68cb8d79836243cd871871ce2f62d26c8bd8d939cb3176b6860d891875b4bf4ed1f))))
(br 171
(br 152
(br 118
(k 9 16 0x1921362d5350304b5325850e73944d4c39630499727281964c96a5eb120f213216a388852f4324cd187205795b40cb1762fd8919e7289a9920f27544e824cb93957953427465c2b43aa4d992bc8cb99a2becea9a11a0cd15a3954d57c3945e826ce5284648285632d44eb1216a275356142742758515f31272b2a0624cb64ce5089163204b50658b564cc9089177336e88cd8729875dc61b720f24f99ab6a920cd1cabd86e4bcaf6629350b5b72135304b18518b939589079132bcada0c73946782757b26a6586599119e196728e71531cea599b3041775ed9158d5963413ec28e518564430e4f977324186bd9770cb135305cf09558c39c19651aee72ab20bb30a0919727293618e62a9a0e5534325871829ab1228e5343724fab20c132c3726597272ada2860b9684acada6157969452413e0c36fcb198e2f272a9a6555f0cb09b5258918a4f40c12d4c917939461d49052a922d45eb12b686243954d2e40dc90ab698230cc39920a1394c3a929ab021d606149f5655f09f292c48234b51120f63c9ca27cad1722b26084fb122656d1891822643049f4d4cb05b4cd16a5181e4a33043346085cb125d99e312618a99770b92924d935135136ac8d29636242c6a997713e4c98e30a26a2c652d8d2da5c97931599)
(br 97
(br 96
(k 6 13 0x2756918f18f48cb593b2f2c68332b7b3a13a23411a8b96b4d4d31426fc2b56727632cbd63454d855640a1564bd09d4d456aea1855642f57533416f19eb3aa60b959d3519a4ed6d0c90d35653d)
(br 52
(k 7 12 0x1351525bccb94326aba8bab021495d465d596744ed692f428450952615892ce4eb0a3693a33ca933a548c926a525756c45d5910a915f2d6638ba9aa2e4c713e13a5d4a96c5970a507d2a46289d6054d0d32eab693d0918b909d1692a5bf0b959cd31960aca465e88d33c6e42a42a54d6242857513517a48d59067a46b498a1632f459cc53a58d)
(k 9 17 0x9b33c478ef09ab7e27a6344c8931eaa697527aea95206f2a45face31a5e9a62da5345b4a6976668731d635637e3358d36a6543356d33219e24d7516d29a9a98e15e136568d50d523431ca50d52844d4578ef2d42d49dac637e69850aea274264039525752842bc69b7e31a2753b2f42bc2a4152578549a6ea8ea9596645f04e9523a854a761522d4604ba9929a8564992f43d01ca925e448c488790ef614a483c9a6ac8a49121de1dea499266b3a09d92e13623d5f18e15e12eaf88f1de2d6738861464fb2e2f60de2a4d30af2fc34c8f0e627c7587789f14d2bc34d230d31ce9ab5629a57c9a96b31c6b06146d18e2923a4bd23c17a31d5f17c11a3b81f8632a4af0cd04499a528c93bc11a2ea4da464f8648b388f34d352ec5ac669530c70992f413a2345f34d2314d33a4f475142538ba8c49491a51971b44eb0a30abc8dfb0226a2be639495d42747543d2a54d09d15f52413aa48d2952a697509d29a5d5356741aa9d8738eb1a6dfada4f417648cd31171de738cb6349361c14a3253b16a0fa549922e435668d75294152bfa7634a07d6946295e15269b7ea68a693b6342a43e9421a69e86993a1722847493b2ea5e8ac852a9a1a62f5230d35ac614c933453434c535bf14231c5e85ea7a3355f05289331c10e699521065d99e17633c6984d95f31c8f057ccf1763357513a4f8668bb3bdb30750ea8fa54858ce92941d49d16a1325e864a760c71e4524c9149224cd04d86691a2a4cf2859d0d31971ce2ec2f4a70c923c6686998eaf829491835ad60d69a8bb0c724dbf2bc5d49f0930bb334ef61c53)))
(br 90
(k 8 17 0x2041963ad533255f054aa6c4b3a16b5ec77813a6a9a53245481a5744492048d674332ceb12a4866866a2e2ee334658cf48c5e4324bd51c39d6b312ba8a498908d13a13e14648d771ceba8b789d6059d4d46e45a46582f4cb39c2a57908d33d89132c68409c52ea0caad2524cc9020cf2245cb72d986799916b2bcd564c66a924082765ad99165b909db2a2a64ec44b72b48659522465ac9d86593b19e549b95e59d1b31b332c6cc658a333c2a49d889675890b19964c832ce50b399628ccf065a26738991fc3ac2ec65aee17ac4899026c4c98e9196b2766a87593e17632c499cec3839c9919e19e5c9822922ec498cf1de19e2bccb1533acc95b45b46495328e0d56655f2d65a53d)
(br 139
(k 9 16 0xc70a69132bc5342d6539aa30a29ace8ce97a1aabc867ada2ee66867b1a91872857d796143358d0cd5b4d5aa6639361352a6534c715326a7284f85f94a31ccd17517528439426cbbaea18a57a9a5b42a65eb1a0e515e3f99a2542bc3242f4a1624668bd88317e2decd8ccae6bb8bc852aee284394cd54d9d1530a6942c4ac633a5d4334a988d634c133ca30524a5334294c719227c534d5057967142418a30a158c27c23589182354534b795e312b1a4614d58cbf33c50c4d8285432c6286b399e31a27cc539cbb05c8ad394c2826cc0ada9a82f66295e0854d47297217733cbc9812a4674ea98534a5686797ea682a424caf33c4cb1a1aa0cf1cea68d50c92b5a119d2f42b4a99922b45c8d519ea68bd5e454c5eade09317a738604bd33d8d1532fe64864972136678bb95ea68bd02e54d33c5a4ac97ac68312c0bbab68a69532fdbf17c4d423e579ab13523edf88fafe3bc4d56f17e5ad6d0468a73bc578bc82fd912a6ac989191246b497a0bd564bc8c8aa64cb1ac9857857ab218b366b6aa65d40bf5658d2ea9a82f65798a2ec2a4b90a933c5fa9ab38524c9051b0a29cb68cf31a2da6148754c1815b4c6aa65e85ac9b16b14e2ec136ce95e6791a1475d45dcb59755242b44d9872d6b68408c914926c29c89534d5334d3)
(k 9 16 0x1471ca2ea354658950d52ea5e8cd3cc29a26acea462464d99e3bc7385b4cf1890b6b7e6244a99e918e72ec24c5d4bb8b6b1254c5b5350d5535230cf3ccc708f10e33c578ba97a26a3029e860454ada5e54d6fc4d4ce93d64c11ecf89a93d2bd6734c15e34d4d064baa60433a549a6302c299934abc93d06ab3234c1b364c6093b2f40698e7714bd332d890abc8b5b02332d2ada332332bc85b57927a69b2a0d30d298e6a8cb53417a3569a9b5624cb981197694cc8625fd332bcada3326053d61c5ac6585642a454c4d97a91af217ab58e734d8d264332b699d069aa672854d9d61473c7298d534c91720da5486489f2741521fd4d1f448cad19d2f454c91b1aea8918648d50cb3954d0da2b4534674e56fc750a9b3a6341ca34d531771aa91adac9848d9d0c533a1fd4d1532b248d8d2842da3425d4b6a264f55f29a14d31c126a69a66345345d86a8648af534d36fc624a99770525895b4d531ec98a694291b0e13511310e3ad492f44d45a55328e2da23e5bcd348d93123142c6850a7a17a1caa989f09739c648738cb1766a84f98e1466785b55326a69851833caf1766a84d84d99e6384e85d4c911ab68605532b4d348c2b2659236345f65451c34ccf30e18261c9f33431c48c0d55352331c9b04d97a314648c7063af6679e61523945b4d512309b57cc732c1966399a27a1350a9535bf17c669a617705f35450a46334bb5aca7)))))
(br 154
(br 117
(k 0 0 0x0)
(br 122
(k 9 16 0xc30aeae630cbb17312e6582bab98b58ae9369182b291a2e574bb15913e658ac82f4a7324a318613d2fa5347d524af03698d33a5f42e55d6242bc538c714642b3217a2a642c48cbb09b1232ed8919610e62c2843c8be9922250b2ee11e4f946ae8ccad606d5745e8a53122e40b396d2ec6d6248930cc133c2e22461762ec9f19c6ac234bb23c2b64b8e613e5484798e6185d84b8fa6586583e83eafa23c4698651b1217630d4961c524564122225c31321c161c716255d31a5b459c604ac989754246c48c4b025655d31aa684183893e1ec244bb1861864c97a57829430c992f428c5d8cb0bd132ac8c3574c134418654833c618bd10b1864cb025c84295d29a2462da214aea1627a61b0213d604be95d186c889e9710dfb02aeb32648368688c31325e817ad2ae2ce8274c3132c68345b131aa68d88d12d6be842cc9087216216ad9320b79522e44488f16d59dc31326185e9ce12a3244499eaeb1205c851982ae99e0fa6485c8850c9304a70539ce688305232f42f4a983ea164c8688c515d2e41466891a2f42f49d30d5905397d324618bd524d3)
(br 157
(k 7 11 0x56415923cc115b093304575ab25cd11ce61967146dc8c90b9584186858bf946ac863d870b939451b120ed1fc4f8c506194231497664cb17e30e06249f61c2f45b48d304c3344728619ce0ed1729196732cbb06195d5845755904f976312c68c6ab2a683eb862fd89574132305592f4c33442b26889b17616a799ce1467282c2146c49591f4d132caf)
(br 172
(k 9 17 0x32a29a678bd11a4f472833cc50c139c33cbd1ca1ceca867992538b58859a64c8246df86950b2ea3a96753448cbd3442de4689f2ea12334c738bd3221752f49f16f216394738d32359d0d10dfae6645a12cea68649755b41326982f4c71a217a698be31e2466284f8c71ce5e8921a639d67635170649e639413a6489917a6984c8bd3445dc4699610b3449f08b831460b129191a1231f4a1674b88d118a142608c992a12a386ce8c16fd0b0cb2e6bb83e97737e3449f33c37e3449f079982bd84689d17a3459139d5d0ccada4f447c31c7306399e39d7b24618e4f94e048ce531d6b19616b12a859a64c8798cf1a619e608d0865ade08d304cf48d5d18d2da0fa34d4d14d574728b6846aba6085751f5d4d10c59a61670da8fa69b4a3954d2da19321472b3236a4e8df96704e976c98a30732ce17abd85eb2269b1a2da2e21ce609a629a11a60b22aea2e17508f394c709b39c304cf09723e0e56cd6711f26c664ba8e52842848f94630a4e9967697227a6747685d85db1a26e28d5d0bd32c2f49e98e046976d285d8cf57463ace6087393a05e91759c33c8d6344f45e8a106094246b4a1a22841825091a2f55d13a578264ae9722f45f82f4d1192314af0bf274d30c73426357518d0c5b9e5742f4608d363430476b325d5cd1cd31418229a69b0218273c4eb1a0bd48d75332ce85e8628b387130417ca5634d18c693a3b5b519d14d6d43055d06991a3158d18d65428cc78609a276a161a2182674304d16346349d04e98d45c34cd2891aeae697a2e20bb644c11a11c33059d0752ce68aba3b56f0bf977574275954f5d50a50d104797a2345299e5186889f2ec31c30414a2f4833a448cc533c658e703897a1f42f55d344af0a10e914615e304a127c284c76644e84d87d132324146468af3443443698a10e264bd05f11e2bc9d0bd2fcd36fcc3)
(k 7 13 0x625990c4b62314d31b462c332d09977b581067b325a8d598d31cba98a5d4bb0a918a6986295e2fc65b1205bd7f3445f8cb175182624cf2a58106857560461c698d096f5d4aeb125c8ae97530218a69992b385aa92189634cc8c48c48faae86496a3561cc344bb15e332182aeb3a1a22f4d30cf2d48f06982d4b92ec5799e39c634ae9a2a18c483c8af1a62498a3da5c46c4b8b1a0bb3042fcd315d2bcc08b599b6358959dbf)))))
(br 164
(br 117
(k 7 11 0x7385746493ea397709f54c25c5f849aba659522ec2749f0cb3323345e454b0e53abe179534ae85496357d890578d9b0e64ca95b40a12fcf315331e2bcbb93e0cbb0e79829ccb24c5e49f57c29c09f16abcabe658bf39c9b05788f39cd3)
(br 137
(br 188
(k 8 14 0x5dd5d189564394aeb026942a6e89b919f624acaea0b4a16d583a4a50e5564cab4a10b35474b3216233acc861cd56956d5f41963889d04093a29cd51992c469435599324d309d0d115932ced1cf6cc5ddaf6045d457b2e1ca1b367cd332eaf85d59f6254d0ba9daca87a95957467ccc96f0e530eaf861d5f6242c4d35f5d517d2da1c12ec32c619462da638a697b2ba694b6b563c8738a315f2ec9d189302356c299533a356be8b6b325745f4b6b0e5784386f0bd1fc738564cb2bc32c5197e1620d516257926294c7395bf07a95914a33ec4afa2342fa625a52f42745e99d0d58bd5f50b2f6625951da1da15e918bba8e33e5657d57445c354f31ce63c34c5a91e1e65f96f5b43563c89d0858bd344ae95e4fb262d605791a2c4cb13e22e6387989f2fd6d1710bf30eb698612e13a5d8bf187046b0e5d986af86a8c334ccd)
(br 116
(k 6 10 0x26c26c8b95d27c31c5ac4f8c75745ac6396a798ae85e96a738bb0af16f29a0ad6557d5ac2ed5d34c2b66648f15d17d56d972fa56d7527c5acccade17710b67cc793ed5847b0e15d29a2ba46af65f4af17d34cc3)
(k 9 16 0x5d58f10b10b6fcc38859bf186b589e861b7ec78919bf6acaf0c314e2ed5f0b506396a6897b18f34d6f1690cb1a61716fcaf534605930b56543b41967693eba8cb8c0b7e159246c4b26312bb862593654c3aba05189732d6f0c73457517532c4d89d3324f8738688bab2a175655ab42caf0e50659365dabe15a17a3f86484d9aa6242f4e72bc2bcc316b2c4d35f427c57c7f15e1866999a0971527998f1af12e8596b32c2a48b851a16638bb5bc6ac1975c5752eecf8bb959312cc8bab1e2749f065a1630cc79a617b2fa7292e21624c4f9762ba5f4a693a32ec3866ac6658c398632a16232e918b4992ea8b799a69abe22e2de2de859bf10b63c798e75f467cc786ad7d6fd2313d1bf65cb7ab232e2dadf8604ca99737e85afa1bf6053d17b196b78cd5ac5f4669bf31ea695ece8fa0ae8b58d5a46b6b265f4d319a2fc27c48d0b31c61c5b5ab0cd34cc30c489f31c42cc30c32d6698ba94d2fa334ad56c2de48c8b885aee27cc7027c8b936639aa33439cbf16d1bf2de63d0b19957cc310b15b48c2b4c30c3574539a6ce82d66fcca99342c4f98e2fc1d4c30ad326574619a605ace531d0b2be3121768598619230c30cbd30e574d35f434ccd6bc8f14d2ba624ba86054d1816946055d073b3e136c7aeacb830ee89975d4c08a396b19757d5d15b2ea2b4e6b2a34a2becaa7ae08cb98f0c71972bd0b06ab0e17672abebe80a342caf13624cb789f31c5ecbf0bf39c5d8cb98116b6542de1fc3544f9472bc1fcccabe61d5d29a3e86557d2d45f4395891815742c6afb2a32eba9da6584b99930e5d4364a306c9525785d57130e2bcc730daf1ab1ab5745496f0c32de27d9712318f17ebb857ad65bd7b0e517a1ca5d8e71860c72bc18e579866a8654575592bcc089f2de65a160cb981394605990975bcc38cbac66585498730d5f674a1)))
(br 122
(k 9 16 0x6c465d811bf624baa9a694ca8ca8b8b4a0cf2ec5c4af1891368b84d9a61975c4705b31236ad955d42559917761d7d0b1ad630d3d1772fa1a6ca891891afa64d895741aa5d469afa0895d55d1971a6a699a29a5d45dd5d0cc8d3246c9ada1876fc3a98616d5c4a697732a668ca833d231a6b6afa0d3604d29891d561430d5d0a318730dbf13d2bac9848c5dcd35d4c98919991a6d98cf8e4aeed5891b0ebe815a2f4d348c5185c55f32e5bcc3335af23c65cc495d1a3332bb861c604d8b66a68c3ae21521a66495d6259f32a33e574575ab0bfb660d5655ab30ed282c4658b52b5995f430c364c348ca9936186638c494639c5f4534beb0e5747906aafacc86593a17117d6cd0b0a92166186a868b1230c26ccf48caf6fc332568e2ada6243beb89952b25f456cd5312d28d89892fae68be86a8d32b585067b125f4ac8c39aaaeb261de2ec27c57c9b2da234c3335790bb9592e266867d7535622ecc8d31ab332bc830c9197634d875f4186be9590e704db3e618cf6255d0c31760af1a65d8619a21361a6618af17d344cf48c19e61af608f30c3125f4b894630ccf1ce067a46c498f1895f46c5712ecb55b543)
(br 102
(k 9 15 0x1a61b33bca6a2e1a633a8bb1e1de32e33cd35ac47ccbaa617612e2eccb19e29a69865d8530d5f02bcf347c678c30bb0bb136638b78bb30d5f0ce830cad23c53a46246324539462fc539955f457d5d1a28f8ae8a70f334461af62fa32d7934c1b33a657cc32ec1d37057d14a518136648e6699de22e1767698711730e0e9b66705995e57d2e2a1aee22e1de33cbb0a313619726cc748c14e14e568af17a2ba68a46698a184d8d134cf30688689e66988f8a117e29ccf5ec3cc5d8519de17b47c9b0ef5d45793e0a717a918870a117a7981368fb324f99619965cba826d9734cb7986ac85184697634cb7834cbb31c4793e23cbb0c730d9703c99665c7f0cb18e34ca704d98e30c57b7e16b14e30c9b33c192234c317d28c918539a68b8618d317d2a65aadece857cc7a4618628ed8ae25643568b9870f36957d50c54c234c3136bc833c15c678af48c9b0a71811128b9a616a16a8b8354b599e5dc56a465d86a8b117a6582042ee5197a658b59762fc870469962bc1da61c61cc948c9b27c1da27cbf14608d2d44f95e34cf347d6d)
(k 9 17 0x648be8d925448cbd0cf2845f8468d532c39c7992309f14248df509f1231e6ef99633648c50dbf67433c32c32d6d2bac983946799919691b7e14d32c5e5232856b1f43546488f8caafa366bcaf61aa5eca10d30d933c34c678bb35431c234cf2f5230c911f274354a10a1234cb29c0e20ea488d557448c246ce97964d6d1932f40a51ca5d4ad2ba858bda8619e34d235f4674be86750b6fd4d34434464c9f09331c5d83bc9f19e5185da4619248cd345c3b4cf8ed3125ec56aea11a698ce93abc869a7a2eab78859436fc0689dada83b4ad195295975d42e2569a633a3b49d5f43a42b44e8df89d5f59d1dacc82bacb93d66450c77863b2eba9420bb14624647b32332bc8d2891b3ad586945dcb55e41a29191ec38c7847b0e6645ec125232bd431ab1a615e6646cc246d5b7e332b5b4a35608942caf2d4c38d58b5b4a69b3a33a1236acd51a61aac38c38d35a42c5995e42b4694bd95e1aa2b45ab321a52f6d58b561c61cbd9a6a1afab68604d297a13a2d4d2b3a197604d28625b16ad4d05e99e3b431cbb9ab26ca18ef5d45653d58cc3)))))
(k 9 14 0x1855acb90d31772a4ccafa2fac78c930c29cc9857b0e2fab1862dc130d6b16a2765dd5d3d43321965e98618b6845e8c95745f4b55b45aca12ce3bcb585a99e19e6185c8b59a6c786bd6b31e57ac616333c658c33321522e45e85dcc93324c9a67a87695d30e2bc2e4579ca0a132cc105d8ae986749929db0232a17d30d6d0af07d32c5743a4bd30d3b5843942ce5c8e534c322728509af5ecaf05785c9a632c2bcc7265850c71a661431d99654284579951b3664c3014e699921a6264c13d412a6a86a8e964c1aa79b3a18b5ecc116d50c6744a9a65782f663942674304e91c30a12f6609aa61aba1911326382844d9ca27ccb0a330ced56421627673b0e1ce1ce698638549a67aad61a157c355771a15ad5d14d064b0e664608649a6af96b2fa61842cc70a90bfa16dc860b322d62859d32c3acc90a39526c8b5872a9a0bf4ed8b5b45745f54d0af0479ce5e857a1610b5dcc907d2c42bc479862fac5ad669b022164ecbe864b3a10b62d5306497a30e728c5b32afac21ca5745edbf16f65c65cc32d61ce57c61b460bd30c39d6b0cb32a1a32ed5d05e9766196315d34cb5abe17615aaf88115e5089f32c27cc917f31c61a16ce87386995e2166385acbd30c60461b2a19915e6c8e517b35469aba3b5af05ed9529c63873842cd51ce539a615e34d6b1da0d9234638be9a66182ecd527d8b56513))))
(br 152
(br 118
(k 9 17 0x31219229ac48b185a89d19e3255f52457d790508cb57ca699ac28b18c2b12be82e4b504cb0a4d5890dc844c892d4cb19e0d25ea9218e2ec31c7915307130a5a93530431d6332427ca9864abe306325b917217a2a6a4af266ada26a066b0a1967297230a4d4c953426a30ec984d4b56e4669920cb18e4cb121360c726d893956d0e50d09ca2656d5e430a30e648ce8c4b56beabe58c61c18e388b562466adaa4b021813125e5670bfb12534be8c558c17b47d7d26a11f304ce839d1f624bdb0a5bd590c48b9135312192c28e56e411a72af2564cb1890678c7325356042e40d2214c1060af2a999262432d592f41232b422cbd32c638b519e3354908b0bd6c413651b3a146395890bd8b922c5a8918d3aa6504a31c356428c5e8e5624cb0e8aa65046483c93e302c495931d1f02f4eb32c1fc4898a2d4e75b5bd03f8eb2cc58cc28c119a3f89e96a07f6145ab3a09d2b46083f96abeabe0a391a5186088915a2645c8fe13226c2244c821c8122c7f16f624b55b45b535044c9f2f2af889ab25b57b32c13657c57c5dc993129192f0cd27ccb1ce046ada659825d8524b51792b26245a8ba16d524bc959214564624ac9166099e2c657c2b460899312b68568b690a2b2608ac9323f8a48b69729a98e0b6b125c9790a1312ac98acc8b6829a5c8cc963116ac9ce628bc8ceb320c12f47299356423eb688fab2d98acaf64d4cb0bcada2da5c87fab2638a08b6860af6ac8b69122e4cf016a448995b4b19732ce534bc9960b9314e716d1725e4cf1993aa675596258d)
(br 160
(k 8 16 0x2da79829c614ba97a15a4fb3aaf8b98af2eaa3859c4594d09f116c698a1162b26fcc99671fca916718530eaf9166595a18931a2b4a918918922cbf81fd9d57ccb2d43123149e9525c8ba85498a0cb67c8b2f45345a98d1592d2b695e738ba8af0ad0a953458cbd624634c50f35b4c707f91661c5dcb697f26c5fc5256d28e578c518729214ece83fd9d2ed5f3542ce5b5471472ac39caf16d0b9ada659a70cb0febb8a3b36bf8362a38568c52041fcbd39d5f34c34c5ccaf84ead2ce832db12de1d2b38699895a4bd069ad264c638c999609115e69ace568b7869ab232eb4b1a1a618a2d269869abe19615639cd359cad0ff0ad5658d16908b56431d5f2f57506a95e31c1fe57cbb09b31ce50b3306c385d8c715e54d670af1360e71b326c57b7e598de9675e4d304d8b934c34cb317631c1725599d1a72d4cf16f19b33eb398732c8b0d51fe34c24c4586297616924cd339d935b51f)
(br 188
(k 9 16 0x2be3242a415228466b3aafba207115a648cd0cbaa666ca39770bab3aafba22f6315b96146f4bab120af524729990e8aa60e548d8964cdc8ce949153312c99920bd744dc98959c51c58d533356d1536342e4334811693247a43559937aa4989064ac6624a95f40c73542bc918d597d172af95334c57d81534cc817a919a6c6859c8514724624630ebe96a5e86b46a90a19d5f4b566428eb399916ac098d5b49915918d61456464c6e5692b2c2b7a31ad6852834d5f324ac99a2de1de34d590a157d9d0c90508bd6b55f09f0d573447d8d1ce09f1aa5e89d6755906aab22b2ea95a14a32434d5933457d895d454c1fcbd8eb37e1d6508cd18131d5f5340c115e34cef17750ccbad2534366de8c15642842859957d7d0a69592a6de98d0bd30433cb51ca15623ea385a99e27ccd159312246bb88faa6c986b4a4b7a61cf0861cbd152d88ce8996657d5b4a70698d8b1232e59cc3b66a98366698b79973bc355435a57d1890c71d167c68dc5664608cc9e96ad693aa6c57d1ab199524ea989362614ceb5aaf82f589189615591532b24bcc4b1a2460b919ad0854b3a6255f15f17b2bed0a8e15a1725e99d31aacaea1b374465dc51c51b17457d1323a213ebe8af899355230cd18e1aa91b421aa57c65b3606ab0e57d49054a467298d6247446b4e290223ebe8264bd292dc8a4b1232ec98226b7b7e19a366df99757d9d54c6745e8cfa92ac833c699b9302d8a8eb686ac33d811ceaf95917b2be61c54ada5cc34c728cf0ab39d675348b)
(k 8 17 0x5f451c102be838b726a867b36918e88b499917f27d7d17d19ecd8578cb0cb39d4726ab69630cbad226ab78dc8cb9b95a4a485699d1aacc85c9823324c875992b686397d19eb1aa61635247657d1d10eb1aa1aa6585d99e18273afa13232ca4b0acc86ac4e96308b71481192b4844ccb17619263aeaaf80d519e57afe5d5232a658c524ce865c8b5b55f6240c91b90fa2b5b1126635891495dc5348d34c524648a498e6aa46b69730b30d548c354d31e61e639c7f0e71aa3349103f9ce89849b3e1895246a5755ec1265f4e73ad5f09e99731c7596f2e6a98a981ce659815f45f4c9312af9351350c95f53d31a0be9023255f15f62575032ce50638ef524d50d5325230324d524c4f98957c3a2af97d39d6d2d418e5ecd51b134c1eacc8b395f32dd515f39c3bc2de5dd23336698e760447c2be8fb3215f0ad48d8913e39d81032d9930a6a9356e56d0c93126054d06256d16d5dca99a65358d26587))))
(br 154
(k 9 17 0x31adf9770bd2dab795e1832da3aa70c6758d5fcaf5741821664599e16f5ccd30cf0c11763f85cc5ed8b67caf9a6738a68af9262e6508bd31c3060cf3324fae6cf8cfb1a18e18e34c738bb67c2e660ca333c34c67b1abb8cf8cf9cebd8bb8a19ce17319e5586798d2cc5193e0a127cc765c624b697b5bcaf45c149624c09592358d2e45b45cb323122f65797a8b8c105dc892b26085586092a2f4b9574cf0c68c48c12e2ae97218966460ab25042ec17493055a86bd8b339cc50534ae8a32bc60a2e648cb0a6b025242b2624cf22c6ad5d31a126146558558a33bc658e761c5745e98217a10a1ceb3a9a3525dd5d15d31aac95e68854d812e214d325890c6aa62b21926c5995dc56d7119d1776ac67c67b1ac4aba046b1a488b795318d234ad946689a67a82ba3c8bb0bd2e617aac9ca3d4395490ce93d2858131c2e63d4c717a17a31cae94d2bc739491e62ba11ac6822c8d2ac2349305c97f24d810ce8fa2ba4c95e302564bd2e608748cc1a925d9a2060aee7a8518634b9089574f50a69ea50b122ee146c4ae63522e42a59904a9ea24c534a16242cebb8b11e58105d9ea28d4101464697a17a5db3a2a6c08518c70a324d735642ea2ec7f11630648cc717f3065bca30b15ed490574a496d2b25ec8d089189112b98f68b82256d2c41ecd1093146a085c96a5799e0690fa2e4b69da5745c46247d2d4172c498a3721813b58959c3026256715e2ce639a231aac9967f8eb)
(br 160
(br 137
(br 175
(k 8 13 0xd11aa2ea6296d61cba8b11b218a6a84f97a2d48b39c52418722c7f36413c62ccf88f31413d8739c2ce6c9d659814e7a9aa09907f59cff08d22cd92ec0a924c8b1cf29c0b95d48b14e338bc84585c952cc845ac6cf87f86294e3321d6ba93e5d829ce71fe16d2d45c8df9d608b29cd924c5db0e2e261438acbaba5b4d08ceb1a5e40c52758519d5e5cf05c916564d4967664744e39592da3d43d4b6856ab2ceaea3f996362292675170a71322f417967ca7166a38ac91e35216630e65aba1b369d6d30a5d48139cd3)
(k 9 15 0xab1662ec2e43e9751a128e6a57f32c6c8ba89f09f24c5298e0d139c1d24f98e32caf0e90c715e5e863832d873fc32c8b17f2bcd50af2fe738bf8459fe6c87383e9793fc32c5e8af14a6386394907d116738a698d32c2baa698d2bc3fca4aea688ba848b1a294d92a58915b0f559c634b48c69ce176658c73fc31acc85d8cb2749f0ce8cb59caf18d53451c27c32cf518e1eac99feba80933fc73b3e1673fd7f58c6acc68ae9fec38cf9162ba61c3fcdface5786acf55d5890e728e18e15e73afe1933522bd7f32c2742e4ac9ceae95e28c19f574ac9ce458bb1790af534c71991a9274ac8af32c2e6675595d49f65cc50deb0e1b2498c3a2e30e738365b151c1261aa4fa2e1a73146c89f081126579ce30e126578deaf279839dab0d8b1657a8e15e2f2a3996cf80af314b539c22c579a234e3160fec39a21b23d5771691b2b38b38d93141ea5245789323427cc5354bb1793165dc1366ab0e1eab38549b263864d770e8b0ebc8625750a96acc985d59b326bc866dab61d671672c634eba97730e64cc532cff0ff0d11ce64c63b561feba9871472bc6742bdb10af6340b32bcbc996d5b7e07f0936accb156356684c70ab2ec2ac51cf333657acebfada0812ce8b8b6a8e36617a558af0bb98b4f42bcb8aba2f2b6a8e1568bb3e05d49e95d2acb68fe0892da5595ea3869c6fc3794732cab07f39d775fcd3))
(k 9 16 0x1612da0c52bc2bcd30bd31c6792617618e5194a167684634a5534364678bd5741ce1deb99891a917f624baa3eae8678cb2ba7681a93a573574bc869b0ade817ac4b7a3942f5755b460c1a2354568c76f4730b916634433c9b08b3147793e18351ccb2bc17a638ab17633c2edb3244ef19e09d1cd1f05e90e2747f34ce70599a62744687319e6c82ec63a3e4f8bb86891f6f439c732bc39c5b5533062ea6655f32d8d0d10af39c15e4f99e2da2bc57d7531ca55643448b94a35422c579561a25198a1593549b0d557c2d42f2a68af112de8b55b4a506291618a57a8e15d664ba96d564cf05288933c1a2578a30b53146785cccf22cab3bc29445c9305d559126d388916a6797616d19e3f8b498a0a39a23f84598a5a85a47f274126cb95e16a22c5a4488b5314b315f31618ad98a51852eaac97673873834ea995d2acafab218e2be6ccbd03c98e558564ad1725a4e724c2baac99e33e0e6c297919f5b4ba837ab698567cba8d962c574b695ea39a632cf50286738fe14d3bcaf1731732bc1fc5b4af24c69caf2ce5dcb787f2245aa86678b38d115e33cc50a68a56243d4c516915e16a678e55b4c72ac12a14e1ea7788f14a5a85a8c6912588448b52a4cf05a8baa3e6798a16d0ba4d83989f3147798e51833c62a3e30a5d431ad4b1210e3d462adab98116c58aeb52d18d198a1b331573072a3e5fcc3b4657cd397f18a23e5e4b99b361da911659d6d24c152ae97511f2f25cd8d0af1793d461cd38a36ac0b92d4cf1893546ca3e18772d735b46ccc69750f5574ac85d45a56724d6d0d928cc564c5b4688688cf2bc6287a92611e2ce548c5364a4ac65d8c99b30a913a61454d5d6a4332c49752a6ac830e458872f2d18438e4ba22ce5c4365c15e59319b2de312b397f1752fec9aa6b69967f8eb))
(br 166
(k 4 5 0xc09fe3d4604a70b09961922da5cb0276969)
(br 164
(br 174
(k 9 17 0x678d59833fd6d0559927782ea7a9de3343fd435f417d2f265d77334d318322633e1aa7fafa2fa33cf56243a21aa7a98117b35a66b3e35a64c1fece9ad0ab2bc5d4d6b0e6699f5b428c19ad6adab18a197b2261fe6698117f3d57d0578ef354156cf8d55fc67832cd1095152678c3979344a917b3945ec489aa2f26c9761222f25498e2ea2bc4a89d324ff0459fe69cbf86a4ff61d6306c88d19f2ac2bcd561d1362433a5d8b30ff09f67c3347f15e6585daf60b6b0633aad97926c5498e0d127c7a85595e17936411a5d9aa0d5af2549a213623cc93fd890334af11ed587aaf211ead9a60668cb60caf14e0d526cc70ad99a5186a8ad97a698bc87aab60af3d5832acef5dd2300876a4bb0c760d23674be834c53a462fa5d8919661231cec3b3e7a8be8919eac086a848d87362061d830c72eed5ba291b3a3b4cd38a246c4ada19d1da3066a8c919e6698958c2a431c5e93608b136274bd07f19d22ca932c17d13a29dab33a3566a86257d5e5230d4952b1866b065d9fe3ac614bd987066ba2bc8bcb620ceada334ed2facb8c3872b2e1ca1cacb97634d8944d5f0af1432be1c35b431c75abe3bdd1674be83bd9d60419f674af1d6c4868d5f1de50d990674cd33c6984fa2616d1de4f8cb2f657b2e1bf1020ef2be50dd12859d02bca12ac2859d714334624bf8ce8eb5dc744c48e967cbd6f4312334ab1da6746a93a2be17a7f8c48cf8d9674af0ff33e0cf2f4af6f4364cd235790b6afe19933463abe09b31d831631bf0469fec4afe578558bb1bf28c66863b0630657af62fe60c6a832d832bd9747d59)
(br 186
(k 8 13 0x16d25e0f51890b560d6d48c226c4aa6c385bd6d3662da60d2312362497af20b7adaa99a22c615a2265e8de8bd3fc1fe4d8f55f589032e5f56933d7750c32e679890ff11f69d530c191e7f97664c674c702cdb32866785d9fe66aeeb695b32e22cb79561972acaf19a057a466697d09f19e7f8d128c19a58db31435f45f5832ecef0a98d596f2d2bb99a226be9a68b86386597b44c3fd810a318e50d630c49feb686acb797b16f09b5e5530bb18ec1ada668b79d6768668678c726ca18d78b699d5fccb9935e41cede96d11f3b5a316d2f247cbd9a234e50c7786c9a61775b4cb98e15a60cb78ed09b70d8945d59)
(br 158
(k 5 7 0x2be2bebe82cd6d16d2a653844d7d3625c5b1166674a757d8705bd135b4bd85a8eb57ced)
(br 182
(k 9 16 0xcb0cd5e45d9febb87686f5bf5e4ac83b55362456466aee0d154c69afab781cadf9b167432d870d198732cb518917627c3945a85a91613e6699634d790b4b2e32ed88ce89f19d2d4c4af259abe1a2362668e50f50c71de32c5799ac38af8a18a196a6742d4b361c11a57c2ec77aee0bd334579a6ce827cb361c57c7f8af50cd10cd03f9fe0cb1fc61cb33359d28676b561b157c18167cb4b7e3a26e5b133458d8765c57c355990af0bb67d9319365c1cb6f57d362c383446a8b51c15a57d5fc2ee7f84598718e688d895e38a674cf1993542c4ac9ca19333ede86f5b161d896fd7948c33cb785699a19ac1831caf2be5bc564af9a619f3d4b799e1aa0cf5dcaf8c1ae2d88cfb266696637a57c19f6f5895bc2dede8ccb7ebb8b7afa64c1695f56f1990d36055f3263325d8a32d226c699b16ad773341b16acc9166c38be8cf8cf2ac2de2ccc71a61a6afa262fa564af1532beb1b2e0a533457819e2bc89335b160d9d0bb17d6ac34d5f2ee19a17d6acaf61d430d308533c354c70850cc84d98e5a59d0796c457c8b15e66866b0e4f8678ac99731264c664c4867b26bb9876fc6c4c49932e2cf8c4afa1935c4744ac8cfae254d9d0c72a66c46995a66b7abca2e0cf15e3249b02a672b7e45cc393615326c8b156638459761562fe31c6c9462eca71bd19937a768604ed0d957d8732c48cb08d5063a4632d8303f99632e32c9b0cbb325588b8ab13e21cb30d98ab05d3b49b16328ccf19734d5304d98748c5d83b4b3176678409d1162658be891b6233cd357ccd19915e3b4664cd5651f)
(k 9 16 0x624af86b55f60433563066abe898979ea2be3355907a89199a6a9611811bd5641926a99abc8af8af8d55e4c49592742bebc8aca3e5694e0c3a46669810ad99abb8eb17b17930e19d61cbcb5aaf98944cb517b11f11aac833d810b3192898c098e3ac6740716b5872c6d8999334acabe1592ee136b1b7a44d893b42346c8ac9631aa1eaaf8ed31c7384599e056ad25d8b33341ea5649b19acb85d83fd9d2b25185d95a15e334c90ab3541466689197a19a5a99e778af8bb95e19754c2cd77056b3a48d5f2b2669a68b8f08e50ef2865ec5ed896f414a689176641468b97b034dc145cb497911730219e57c28cef1a6ccb3a22e0c72d28b979664d51875eccd5dc5843b4689765e52357c5e4ef18718754c3249b07d33ebc9873b468864b32162bcabe1a27798e13622e7794602ec9d675170cd5e56916f1775a428c6643456933d9f50c2b419e8fb026f4394ce857a86688af9bd61d7b3fc28633467a2e1bd624d11c161c57c33e8bb12598c48b49aabc9ea3ac56c2b6ccabe2bec3832c4d8669d60e56759f1876046656957c57b2e1972be4daf62f2698658eb17634d6f44d7d)))))
(k 8 12 0x7ab3a50dad3063062de5b553604bf8cb1ea44c6acceabe58d695f45f4afac20d92bcaf8214cf18232cf55c43bc3fd671ad58c56d7717f1de1ea698ff2e2a9834d7d2e2b68a9889ae21de7f8e75843525c5130b09ce6acb92da0c11aa539eaafb0e30215334c57cbb9aa2d233aa98d533cf50d6abe60c3557717f1b232d710679dec09fe2ee32e352b6a8e57c0d93542a4ccb3aaf8d4ada246bdae21715fc093304e719d1ea6aabe1b23543659d5dd6944d5d0c90599965c832d5f059996b6b322f62ce2cd6d604ed)))))))))
(br 159
(br 117
(br 160
(br 108
(k 9 14 0xb495b1670db6742cda75742b2c582dd47574ad8a5ace4e8c58ca9e60b762cdb5bc11ac68bf85ba8e32a798e71a728ec5aba5c8b194d0b718b52c9d0932a458cad9675141525b91e31631a548c5a96534b96cc2b6316b48c58ceb326354b0b99633fcb0976d985caca6288e94d169163634a90990b769c0fa4dc856c55d29631e60ca3ade708c19690634b73fc9bab62b6b388e8acaea6356f0ad9fe5643fcc688f58c5c8c6ade18d2dd611752d2a69761595bcb085089b18a7f8ba972a582dd6f1612ccb186acad9e6b396f31658cdb0d3baa6ad830b74ecb9167088b06c59992c22c2ad8c18f35bc9d0b79e62c673a6e18a68c2e462ac67fabac48b485ba6e0509e624c5396e7f8b91730b744c5982849319158cff0b89732c6c69754dc634b92ec1765847f0b30992ec8f0bd31a5c85c93e17a1425c8b329d4b05390632a7982dce90c396ec59a61712dcb35bc1a7634cab1616762c7f96f644c282ecff316316b7b0e18764468d8519130ab78314ff1725bd732ce3f8cd9af0a3a26c58c6ae6b88ac8aca6e3d469d950b73fd9d5755f05b8c3a8a408548bb171514ae8b36fc2dca297640b3a0bb16eb091e3142cc5dace2ce0a90a951d451452ecae96ec582e254b3a1632a58b1762d4b385b98a7f8b90c3b163164782ea4096e599675bd6d)
(br 114
(k 8 11 0x1852e630658c60cb498d57d8b2c22ca0e631a2fd732c6afade1733fc274b99635bcb0b1205095a7f8b1b0626c17a5089b15a2ba2b4b32dcc1963194b98b318d1653b5b51a568c931b15cc3b5832dec28b38731665a4ad57cc70b798b2d25d8a717e16f2fc5bcb0976c4817a4196357c142af926639ba33621c63cdb15d57c0db5bc5642dd6f51d7501f4b75bd5d0b76349d03185b9b6b791e316312488c6b52565610a718b24cae96f0b7abe24cb731cd3)
(br 162
(k 7 14 0x2a573316a398b2ba1eabfa8e594548a3ae61a516642b1e5bcb71ce69828e699ba0b9a76429c20579a66e8b48599ce2d2a39c25497e16d2ec708ad1662e41ba3845c89921433663cce90a2e661cb3a7639ca907ab4a4e96e15201ccdd214a911a2243c96e1ba4c82a4b72742ba7a972699b61a51ea5ccdb16d4bc5bc6996d3ccc7)
(br 174
(k 9 16 0x1d2564584471126d8c19c20e166427674b625a4b96946e96e16e28e4c84c97a18b51c5e9122b27482dcdb28e708ad9471e639cb934c2e639ce10d39ea39c9d99d694c519d0931692fc2345a4b72ecdd1471a72f42f56f34c1b65e9d2362664664769b65a4b916f17231ce109d973384ac8e917262abe0e139ca48e90b7b9a614bd15909b1a611a5d8ca96e6e8d897288b1209d18ec58798474f311d57c1f4ff31ce91da18e1a68897214260cbf8faa487f98b4449d85d5370b1a6ec486258b2be638c18c8abeb797a3523165eb3a5b4624142c4972769b608530663836c5098ea48a497e39c9d9c21b605bae6c195f28ec58c4a6e6e85b47f95f5cc534d39ce6749d98a54808f284db2ec5a44eca918939c4c8ccaca6285cc66565018b2848d614ed444db2e418b18b6249d0bf1426396f044b129b8af8ef2da316c49726d8c52f456cd39672de62c2fcb08ce98b15f2cc9d18b2ce638b398b2e4bd16715b2e4a90e7314d315f0c3abe1e66997e2be5d834e6393757cbd0c72a4624c52da6e8e49991da35218ea4a9a0b798ea493b624b09c2488524c70b397a11e3365396e17e23cf31ce11e499a61c25c870860cc71a65b9d235216e3fd991522e424c2c961172b48e9314b5)
(k 8 12 0xb72ecb78b78bf1372f42e67f8f30b7a22af8af8b760cc715f0b19427496718b2da31c5b9da14218b624b69da5c8a48ef163624b695f2f4db2a41262e4a9161172a3857cb3952b79a618f69c5a98a2c21262b62f4c1b4a2ecc705b9a6b785b4c72c25bc5c9c20ff1cea58739765bcc518314966436cc1ae64445e8695490d89025e85ea22b78499832be2222f4db15f5bd8b0b38e629a6383e9762cc629d26d8639ba384ff1730c1ae6a69725485a911312292af82e6c58e61ce5a98a36a62cb797a13b2a4444a496e5b95f2de16362c892f45c83d49d8e6629b618e13e204bb152314dd5ccc398f18f62c538b086355f62dbf16156c665471470db57c79ade698a48a596f614474c694d2a41b6b998531ce127569)))))
(br 118
(k 9 14 0x15d0599721b672acac485c95d5841c25c8b7952192b0b02614b79873060db4dd8957430aafb020a95bd7515f15f1b60cd4bce15bd990ae9c21c266872abe19ace8648b32dd615240c14dc4e8c497231470aba05c9c26d95f3955902ec5e86d97272ade1726085c9493345249d4c413e234cd05b4cd51c6052f2a44bc2cc5faca17e0856643d4b9335472dc1472a5812e2316ac8a68c0ab2524604a685c54727ca965c2e6a3ada19a142334b7172b29b6a2819ac0a9a574624152aea7a047aca30aaf99a2c6ae8b1aeaa48384bf0c11ca334b75656f0e10db394166a48bf334334b558559332624b094319930aaf86357108d5655d08d5c53d08d594c10a1b1a3c82dd5d27415f08d27d59614b285f82dd8157d4d0c6ab2a199a18b09f3354d15f29a6255d2a417112a5498516aae9c25c8b18126cda9a548708b70b759423c5485b9c249b0629a2a4ac9e61655252f18114d2e49899907993eac898b121662deae8ae8a713e66a921a7534ae999312195665492a55f31d11)
(br 174
(br 142
(br 127
(k 8 14 0x991820a68c48ba548d39822e669c990d5983624b89692d4e70ac9ceb298a106152b184e9a72ca244c52f426c5c4a92cc608a718314ec08535695ccb298a2ec2d26298e176286609d215214326c0e24db062744983156528c598de29cbd36c644352548c396ea48b395e0c560c28c9916616ed1b020b318ac096a07d2d42b6c492a28642aca16e52d7332415e1065d9520f31f4af96e15f62c5b94e1822a45786247d2f4648b896a60d430c5b12093316d1abe50c0bd16a325bf624a1b064d8c58710c10e2a18a18c1b164d9635b45942e6cb8b8881594af0b28de518c48c19365d8b89892dc4c8b98b729c2b6549712d4c53642cc5a85aa8617350c2cd8529c615750b5314cd)
(k 9 16 0x30e6d839da75643842fc0dec492a0952846694e6d86d89524c2547093e18136cc160c604cd8634e7564b70d91ce16616a699262d25b824dc56ac604d59693245658357c604ba983181645470b314934cc5866cd30b4aca6aca497357cb73061a634e3782b2cb94ecd983286428c1183625e516513ac69b62920cbb56b896536c2e2a19972dad085a8c513ac48bf8bf932ac9e6b780de5e8314bd56434c993cc64862c62cc957c930c48d5ae2b7850ab62e2604acb4e34658c2f43a4c4ac6d58549ea16362d8116f5255f2dc316304732b23cc316af926c18628d39632dc34e62cb6ae25484e866d7117169ca91f428465cc48c4b02524a90c55b42a4e1136c1860c66d8b44c60c930a918a6994e6d98e34a62458cb996e2de14e16ebfa265cc6345c4c4ac665da736c3563366bd13181356c59a32dc3c65b873b366acb31921b235eb186c8cbac6c58b2b466ac930b8b1ab9abe1d22ca5c4b72b216632a594594d3b021523354d2dc2dcb898a2fe69d5965c1a72a4db16f16556cb70ad96e1b65498e146165302ad97f2dc6acb30b72d4d9624195604d58c0ae61b2b896e346acabe79a6e0b334c708bf98151c51c9f069a8e2ca608c7143197316a39b2334b70c10b996e34cd9143334f30a929234e2e26047d3a432e1f4b70698fa548d3a866c8cd94d334302d39826d8c09734ed45))
(br 136
(k 9 18 0xd91d2c096f02dcb5604b7b1230616e648d905b972899630df8c19a72dd970c90b52e5896059906559932458cd90ef32e19224589604ff0cdb16172c09871873166c9631f4c08a1b1215218b65ca71c36259b02a42dcd91bc5397231d8336c67c172d3b021721432e4d9654f3058d430d7b06c59727386c8bd0b32e42bc2cc778c495b26cb519b2dcc90c18b36fc738c48b366ca93fd7116f03056369cdb0b7b227f85f85c8c118e16eb785c9fed7870b8629d830c1070b064e9ce2c6312182b28e760cb3b4a0b33fc539973161c2c18cbafe1a61a653adecdab2062cd35bdc102cce1199324698cdb165c8649fecb85999918b56460cc9695470c498359c6546559b0d362cc19631c3306b398e1662f43245498931c5d83a2ca89d3642d4c917162cb196e7f8594b38b3b0ecc8b3b1218965d7119532258cc29872ced381bf2a5c31c33043048b1951b17545b9b2b896330a60d8b2e431666d711d12c6c88674b29b22caccb2a1b66541bac5a860b762cd30b944c79b1205bb766759b0e9625595bd5f09f19117f306c08c88e758c9d97211a17250c9f1ce0d939c39cb760d5919b11a05c4e960c6cb5a2b233ab4b366d83259b19136c1224696e1d209d604d92b20936fc63ad24fabe09d2dc648ce93e5c5470a19b216669857cd92e424470ad273b160e127413e4e98e1b6548dd0c58378996b49d2ca6482dd910594912dd5f1ad08d2dcb2b2e0b965caf0b73242dcaf9766c85d85396e2a45a4b319219150caf972669fe35a32231633eb99876fd430b8a86d399b1690e124412a4e972335a55854d0b9a76624a38af8af8af987594acb363365958331c063b12afac62fe34a19aceb061e6c4ab2b78c485b9ba18e548de89f2f431227ca91753066542749db123e99213a1925983288329ccd3fd49)
(k 8 12 0x2e426e1b6b7acacd8384ceab20b5594b760c3d44fb16b898916f332b295702ca6cae29b879adeceabe2e65bc16eb28cd3cc66cc097305a9e6b7abe2b20e12fd5f16ec1a920b32e4c185c85c96d5858b2920bd57c2fcdb0db34c709495bd470a11522c2669835345fccb8364b297e34c34cc0b363362ca69b2e5b86983049f364c095929a16610a5caca698b99472b20b921466aca5b8335653345c8991d2304b7152d2b3617eb69b62fe2e62cab896d2b251cb73cd45)))
(br 90
(k 9 18 0x34cc91af2dc7f8a107fb5e5c8e91ca1fe6042148b1422dcd92d23121b22c2c0aca978624b79a52d2b285b96f2d2b096d57c3cc19a33ac285ba7acc8b29ad5a45856d57c738af96f2c297a921fe2d20ff5a466aca2de625752daaf8e70baabe0c757d652da97a623061a50c7675691695d55f05bade3fd650d906756f312af8c49bf62c3246c9fe1fec1ad21b316eb283655b3fd814f45a4cc860d9919d5a56531216d4bd815251d05bcbf05b99a798b49feb2a8a0d9514989614ec18958549079ade0936253d57c2dea48af83255f18e9e926199292638d9ac25b85b9e6b284bc59583604af8af863acaa4857c7fa96524b2ae2181624af97105bb02b298d19ab0a2216d2e424cc72de13d57cba9672da34eb282da64b06b7a5e0c1adea486396f57cb71ce0c757c57cc93fd311610b719a19a97869b1eb2a8a0f30f331d830639815b4ba8b69890c95bd3d16f16f5a54957c31c31d490f35bd7105a5a357c5bc66a922d2d985b8f363c57cc196f3249baca12632424c51a7a7f81c2a48409993641e6cead2b281e65cdaf594ab9670f350d715151d0b4a3a2ca675494ed870604a49927986c8b295b2c2a4a5e199524b498157c4f460433549585470b4ade1ec3246392618e4f8af96e29297a620c95a45a56519d5d4c686dd652de08f56c34cc3acec0a7a12f665490325810d916e31c69b329e99d31a0d94f4bd5844bcaf8b4975584cd4441e66c85ba5e04f9529789796e152a399aa282a57505e8af952ba9921993026c87f87f89d5bc3fd8162428ec08c0b1264a7a1c515f4dcccb02a48c1957066cd32dc2dcc95bc3066396f66417a649feb4860549046b3ab485b8a12a4604524b728633a2a5691755c4d90ef2fc2dcc71472de334b89a60c3a5ea48cc8d9292c09693854547595)
(k 9 15 0x3162f63fce50d896f395493120dd0bb18d6a54d3956106154d57c535616043956d1610ca8b796d6c4e5332a4aca15260457d492de3041fea4ada5951d0a58638b913aafb02988b7831eadb028e85b8e11b634a2dac08665a5142524b71664283ccc71a636c7318f5bc16e6c976b294d51460ca38b786698b19718b2dcd951d451611376755f0e509d60411a6ca8aac82ecdb10a0b957c5b9521b628a13ebaa8e4ea622ea5a45cc639575246746753157c5d4d2ac20664d30ff5a4cd05699ad2a92b285d4cd0950a13363d8b7aca13a739ca365594443022f628eb097116f302b2b3630aaf85bd5f2ecd90c6abe54a7a0e10e10bd275472aeb48af9b2332b28cd1811b21fe2f6cead2a48152cead23349d82866daaeb88668509b22d2ce8669991b2a1acaa2a3a14351434c599995942e29eac20c7a8aab9610a2ae6173674629a62cc04d99a2dd4563d13594db0b9a8a2e4628b32863662da31eb49612ca698c7ae650cdb53413712663da359416918aa6a3a29ab081b25b9266cd655cc534b09667f816eb285d4ff335490594bd8c53fd1d52c142314599fea6b069e9492c26745358b08f18d0d9534b36cc67cc5b461655249eb061b3534caa860b94f44f44696513d584db04f59d584c596e898b78889721664f86392639c7fa621ce1b2304c192644c31c68d6f34ca1a3aaf8a282dd655253b61ca7)))))
(br 108
(br 160
(br 105
(br 162
(k 9 17 0x2da409ce24c14e5c9b60a917c57ad61b61b64c8631262dc2da16abaac68596b11d1ba1ba26c811e624c5b88991ace84e8dd6d5691751976754d06dae65d5910db31e29a675872d258c2dd755b4a976c39c39c9912642c3d444ad6197216ba8ba98b2fe5356917f316b58b494d2c65ad6d2a458cb48e08c597f07d2dc9d1630ba54aea0a962cbfae20f95fc42d630b1a16c5ada4bb9210b1ea2bcb71b319d1ad5857f2e6316b5865c7496e3824085acb709b1ea4090a0fa49aea1265493a2c6374bf86ead6c68738ba97f564b8a3a2d61aab896508592eb091a2b62e2798c79ce07a9325b8af1662d50b2d6b68b688e9ce0dd2343945b4b958d0b16d11a3956b2ed930c998b0f35cc3465b8b319d33628e7a9b639c79afe0f35fda77042fec9893113113316a39a72dd971a11672265945b98b15ec38c89615c50b1a10ceb166454717f69d6d07d07a8e162c2dcaf42c2656d5ad5d11d0b097f28ec596b2dc79874857857b2616e74b1616eba85b98b18b3856142c31668ce79972da0e942da72dc31e31ec5a165acdb58d6f)
(k 9 16 0x5a84c9660a918b2cd0b1266384e96e29a57462cc596eae93a16e638b29aabf85750b16eb5862d5d332b388596b0c53cd6f5642dc584811aa31c0b523d0b16e70ada0b742d632bc2345d4b797a13a1ce5eac6176a68af84aab2ae8858254895645bb1611a11a16ea6b16574b19c22ba1ce8586a8c695d23464c933847985c51f11f62cb75b4b90c594b31c5b4b913a05d0811264eb1604e96ec994b31c36c5b9aaba8b68af17158d6f08109d18e6e8204c58b72743ccd52caceb321b616f42caf0d567c2ce5bac616e15e23c31c2cc3e93a5ba16c5aba7a87982bce91665b8db1c20ae9e639c5e8b195d2dc2dd752e5a70b718912605f174db08539c614e116315e5b972675990b51d216e17c8f0b70b51f43145a9ea0b32dce12740852dc16e6d9d21d24681f4970de73829ce70be498ba09b36c36d930a924c4585c4850fa5b9c25cb160970e958c6cca90b9122c583a56f2bcb71322f419362c9316b2dce118b15d2de13ac99022f43782748f18b2e4b736cc70e115b12e1325d84d8bb2cc5784594e116499ce0972045e8c50812b25ac4996f2bc5a9e61362cc22c4db1624c24caf51c2e45989d09129cdb062cb90b958c9716a24458c2cd8b2740963e8c58be5384795e5b9aa8e82745989709d29d8b0bf1662ec378b995f29cd50a71762e459ac21520ae4e98e37e2741fd970f556c538cb8cd9aa5842e2aeb16172548bb57c64cad8c59522c25db1e2ba3165c8316cdaba6a8574e11bacc84b9932bab0a8e5b8c699917a0bf0be2cc25c6f27436c708bd23c578ac96319d574b762c2645e8b72ba2e470ac20b909718b5749d2dc708a917a264c742d13))
(br 121
(br 99
(k 8 13 0xaf2ea5a4bfa6eae83eb125b51307d3123e89910aae856d5d274ff0bd0931f45095e16d60cb8aba3e85990a15d474a116d2f42849d64c1973fcafa3a514b6ade5b85081168996e12e12e4c966c9816e8991e17cb90a12bc2cc13268afe66cc19661264a85b9422f513037966284af5742dd6f42c6348e96d15916544c2bd9f2da16e28c4f9feae85c8d98b3b4e595132b20a113a4f95e5b54b16d15eb798a2b65c4c6842c598b905d1f5bd57459caead223a27caf15f0a12ea32e1b55d2d24e8cb98931a614c8a9a7f85c889966b682cd6d514a9)
(k 9 17 0x1163d49b15d04b88b2e49b0c992e6a96f4745b425c9b0d392e31a474aeb325c8d54ec26d4515f09310b2da5e92e0a3574b698a12e54857d3715f26e5fcbd1fd132cc326b08c993b1422f8b09731616ac13ab0b26166a2a26048aba4083e86127c344852de28409f326418fa16ca93fc226d58cc95d13b244d5a765b4ac936b096f17f16d16d44c4db56a285bc4db567f832ecd96f0d11426ad5f3fc2745a9362d84d93b16144c44cb6ae209b5c5450a115b5c4ff64c0b88fa418531661581bc574bd6ac9b07d15b4ec4d8b60c20ff5c47d2dac99724b89d8af8aeac2898b907f3fc216c3a8a089ace226c38cbae6ae8a392e298ae8b996764c44c9b15d3267fae232e624b6ade4585755916d1594dc5c885a8a8986655b2c22daa2a760cb9525b5733fca32dc0fa3f89b13b14526e898b09132742849b13b28cb707f93e28cb298a0575135847f11d11d26c4dd130d55b4972f42da548b72e4db0b91fe2ea01bdc35749f19752cd50b396527c27d973fcb096f07aa965bc8e95d2d4c50b7840814d5d59c534a92de7fb2e5b8b08a58a92de8e8ae9fe1362ba62ab21130b89522dd1d6643156f16f3fc29662ab2dd8cc96112e2c26296f15259824d1d0a918a7f8b7535890bfa265645c8ae9591593d56f05bade2cab5a8a8582cd5d16b42c5b8b38c391ea28499fe13e2d4594ff3142ce5b85a98ab78628b30b311f25cc99366a8a28b0b260b52043e88d166ae8ae9612f43154b06a9022f459ade2a4b95b4af))
(br 115
(k 9 14 0x58c4f96503fd7327424c9704d8c525d636242e55f0ff2c62e56d01165f862d1d2dc4db261525742dc26c7d161265932bc9330604884194a3f8499725b84d8a151414c499725b8bd09b2d42e4c525c1932e5671420a15148b0b92a4bf0b8ac21525c849b1657ac68589d8c78af8b6a9a7fa3a5149b826c629aa16e7f8224509fe354630d5a3a9b82950b17e14a2045b9362854511d0f65b41028e95d08118ab68a65cac605d23a34e3e9722be136b1847c9b5b4d50508b91368ea6e1612da2dac8ac664d4518916d2a418d3a450ac65955f3fc830c5059d63534b9062c85aba3e8a118aac85cada04f9362d47d1721fe1dc59c5a972628c686287d16a5c82d4614dca14740af1f42945f8c59672e56342c58c9b0c5ace50a8a499761c223a2d6a29360b4b56c48c694b57c57d591715b4354e162c214b98b5b269d82dcd50b899116a6a93631610b1936cd8b474204ac83796e4d9721832fecc864cae972d38ae99362cb0a760b90b964d0b136a292e0628379368eb061aa23a4988e916d5ac6050a3a5c84d83d8ae9025c85c94a1021362e4c53553b04da16a286d4b91893144dd5f0d55b429440936b197626e2e49d88e9525645845653728a2e50b1451723556d0475672764f89baca6283545caba2d651c5493a52ce12bcb3)
(br 109
(br 112
(k 7 11 0x4ecb72ba5c88f0b9274b0a2629631a7f9612de6285c88996eb182ba4fb160de508a68a12c2296c991e27664ca596f31407d5758b2c65b9462962a450850ac631a172584284991832dd5d16d31a0b72855d2a5130c998a1616fc5bb1632647849899284a331c0fe49863a260992be1325b8feb197e2c629a28c58c518de26c2763fac2ae85bc635451fca907f52cb3)
(k 9 18 0x10657c5946f58c11ac684aaba31a5756315d27ce91635b420c42c5988d18ac197308599362c5b8c528c6d42cd8b26c3225c8c48fab1a3a19704d94685b2605bb2e5b58b17f2d64d96632236617631d8b65d7302fc9b14a2e4638b396d17e5da16b1a8a0b724458c58c5e8892ca314a326c26ca917616d514b094a13e1d23f827ca918a57cbb2e44ba762c6534ba965041860ca3166c596e051ae660c534c55753b0c558c1065b84e8b95a464d4523427c1f4518972dc9b65c2ecc985c8c702f89f31cc9b3e5184d96619d193574a694629a574b362c0b79425189d2dc28cb798a28a5d85bc6f2e56342c2ba6756357c5d462c4b9aa1722ce163174b75d42e462aba638644a316658d6f04c82e9724285c8bb235455b4f505196d02ce3fa9a5b44f9525d8c716714262ae62da176284689522e4594c558c5944f8c78c526c2c6c48ae972314a90c55b5933fc21457d5d0ba86f30e13ab996e2fcb6a8a18a7f8624af97a2fc5bac216e17e7c95204c88d514514a5052b161f49d1ab4dcb703e89d65d4526e5b84dcb726caf98928413ac585ba6e5e8af94e0e91425b8bf2a41972dcb6a8a4dcb096626e5947f98a4b842c42cb6b7ac98314b68baae8b690b6442d21ea42d5d6ac5756304d86b0fe20cf50ccabac1b265b8b395b2ba58cc495218a5b407d42cc1aba5b4b7594c705146393720cb70ff1fc6348d0c1aba628ae864cbaa8a0a1574c759cbf8ba84b98e2e5631452242256142c31cb0852b1ac48362cb99d574c6abe10a1fe31c6ab7ab688585096e5b4548a517a16d5148d64442caf8b70fa0fa5e88d1455b5652ed13))
(k 9 19 0x689ea1a758ca957422c5a4e94740b73a4b38a15cc35e20c509732dd635345643e82c9ea4682dd133264d8748a13160fe2dd7317531a33ac882dce914259d7320c5743d4b70a563446a260fa3d49357c5a44698d17531aa68cbaba628634ae85b9aa2644749f3a589047847ace3445cc9f3d462ada226326b69891c23125b427c5b85b94d03d96eb1b1232e54854ada336709460c52c61f45096e18958c6254b0d3a96b682e4419ea274b765cb6aba31a1892e45b89514eae9c213a167625631c2284a944c9319b062ab67a8ad93a28c9b0474a115d29a3e96e5cc2ea7a8a32e6366b198a03e96eb1b121ea3156d2ecff0f5058c9b2ba898a31132cc5c4898bb3667a96e0c594626c575132dd6d11325e7081767a85b5135745796e2a4709260f52dc9f60c31658cb70b72a4b68c48b1ada3fcbb5ac1361c2b1a3a0709520d5ae2b1aba16b5c56f474b702444d8f52dc59ac61631913fd1d24cbb57c16326c59857942a28c696d2de5c8bd05f15e1362bc9317529a05d5143e844cb18ba18aa6aba508a69721462cc0a158ca31262cc5d13e5b48501ea9a2142d2a69950c5ababa9651f42e424ca11662e9221592ce614b492e2eab7825d7509f2142841bd8b174b1aba4e96e7a8ac8b38b794612eb1a8a10a2262b2518c996f58d753d42de7a8899765994a0c9932598c59132c60b91842fc8564cb38a115f2d2142ae9630a1534b3952498132b7b1a0997142558919f2cd5d5642dec694d294e142cc7)))))
(br 158
(br 174
(k 8 13 0x598d318e1360f3624afb320b326da72e43cd6f0699ce0bb39c69972c58739832d60b539d5f58c167116578c72cc2e2af8af96e1872e2c59ce6984e8478a30518fa5c89d18ec596336ce104d8a318e6d823c3e9b65c8518c729c578e706495e0af50caf97231cf30625591af5942cacaabe604f32c65b8b19767f8336598cdb162ca62d832dc2caccabe594a3ade5c42dc599362dd4765cc18a3ada1835658907ab16624316d898d33ae983549b96f675910d4ade2e56557c19b31d6f08d18ec58a3ac2709b61360f557cbb1722d4578b70b71c2316c498e7f8598c89650c1936598b562436c4d8a1045966608b5172af8b282d57f6243267fb0657cb73cd13)
(k 9 17 0x3d45b83e8f514524c74a8e2d2594b096d11d62c5858139cd311d28c16d24cd32be5f82d27fa262d22d2afa3a15f3065b4c49fe1431428e9ceb29760b79475ecaf050a3a51cb716f50c23d6d2be34cf30950b79fe57cc717e18133a60c38593146cd860d5f2c2c58af96650cdb05c5433b6af9ce392634b78af8af9c22de57d6536c59462d5f39c604c98c596ea39a62de58469945286c89572f650cb69672de19928ab29af1425b84d9432ccf317e12628a799a60b6b32db9451452c258d8139c3fca28ce9455bc1c2c0ac2c8858ce71e61e6b7abe5ab2a166226c18931a611d05aa3a5b9a644d5f05ca8651414324cb915e16a4d9a62c2599ce16530231c17659ac2899b60a12ec518afa260b744c1327a8c79ce4996a7f8518d30a311d34d9d0a32845a4b08a69615c424cb4abec58b8860cc08bb3266daca4bc5b8728ce9a633a6dabe0b0ae26d8af9fe4bd8b44c24c698b287aabe6d8e72cc5c4b08b88d30d55b4534db2de8e94550ca761c3fc57c34eafac61760ff2ed9d7b416e5d8b31a621434ca90d329dc9326b885e857cb71a65ed6f15f15f2dc57cff0b33129b97633630abd8bdb22c9ab2132624c38e132218e6445a8624c73858b0b31e6d3836c54b122f65b86d9c29b8bd8c48d33cd6f05db1216a799fec0830631d7b1e61feb68384b793a31cd30ff1494dcc5b12c08549a706a9ce16e638f35ec62cc096ab8b62073952bd8e12e25942d470826da91dd604caaf60d55ec69ae2a48c69432e231abd82cd7b605595143541a6a284e8c72dc7fb020b934c638bd8d487cb3a69a8a3fca90b906d8b734cb184d966a28c71633fcbb079af619d57c3a4af34c2dcb35bd690c09ce189604b90c596f08d2a4d309b8b918ec096670836ce1070b0273ac630213631cdb1632ecff4456b))
(br 164
(br 174
(k 9 15 0x63942c08c998307f5b4b30c70b32fc2fe18eb5a6e17f2ca4a9aa18e3cd6f2bd590b5b0260c18e3f8b797f3064a9660bb355433d431d6303849b15eb5a8a2c660cafa7616968c66470b0a3065a59713716b306e0afe2d22cd6d17f5bc3cc60c26c931e6638498db1e634cd52de0d1136798478e92ec519fe2da5bc5b49b50d87285633a4598f30e71663cd372be4dd8130a26ec391e2c61ce9b9872741893847998e15e31ce966457c3a4b757cf32d6312b1874ae60b7625433fc1632dcd31b63fc624579e6b78fe34e1631aa625a728469c1aad3b12748c49fe5bd5b0b5b322cac38b2b5268432eb99876545ad815151d0f30db15b3545ad870af5bd1d0b5b0e9d94518332e354b699a8f8d6834ccba8ecd8cd9872e6ca83fc6ab2e5b53b066d0b30ee9b06181674449733065bc6758757c5bc36c7f912c485cd3b0d52dea385babe5a8a38674b736228426e514b196e2bc2dc9b3a460cb365c26ec296f3068585bc4ddb119d3fcccb0a33ac198757c1b66385b9631762f4ff1874dc3cc3fd5f5bd895942fc354b09a62b2189564db1fe2dc36c28589594c738513)
(br 104
(k 8 17 0x66889ade1655b469a8a2bc3cc858b731c15f3ccb709f0f3294c71b62bc5d9fe05954519a5b90231c2167988112f1b6a2a260b731c39d452bc2ea57cc385298e27cf31b62ecff1f4534ba8b78ba9373cc8111d0cd3cc42a8a0bd44c578cd0cd515610930de152264f308ea26334b731cb313b1450528ff28a79b3a8e91e2c21a6a288598e0972265b8c715e2ecff0b728a44c7f2e27f96e27cf306d96e5186d9ce2bc36cbb0c087f2941325151d2dc28c5295227cc71750579132dcc72c21cea29a63e88e8812c223a63879a8a1651ea5b95f334b311d11d58c31caf0db3fc8f6bc58c3325b8b695229cff2c22bc58c7fadea184749da8a1e66696f15e31d1f)
(k 9 16 0xd33025947a8afac63342de478b70b691e79a262c25b53b0c19816743669baca2da675694744bc126698ce84d99a5b4b7595450c730619a60c28c36d1331c306639fe2dc59b363365f8598bb39c17f36d9b19b39cd31810c097650cff05ed1367431cb35a4724c0b32af87f9450852cc515432c231d7316928a15f2d26a96623a1365d838a3e8b2b3a8ea8a73857cd50d5594a39a623a15f2cc579e65148f05992e4e82be4d9e634d612d5951812762d2a29710ff15e2ca4d82dc9b1425a8c707a9262d4355432ec28a578c71fe518db08f0c931e36caf9366983fca30db34c34c8f0ff1b650869a3e1b65154329d1d18130a18157d9d0afade2f6ceada18e3ae1a62dcf51b6ccaca19d36c9793b5144ec2cc2c259aca6d834cb32dc594a10a13fc1a62da6daca16136d5f674a705b8b691e1652be478811aa599e65aa26c38c382edaf69cad84d8e160c65422cf33fc67469dc12fe9b8bdade2d47141e647863966c487f8b79e61c2639320855b433585354595431853a43065bc8508559432452b7a3541e69b8d52d43cccd6759907982dc7998e598638ff2ed7b0995941e69b96a19d5ec235655bdb11650a92de6986a96f5c40b734dc160434cdf8c094e0b291ad79872ec3fd6f5ed450cd0e119a2ecd51651c216e1aa538bb5ed4517b3fc1e62cc69af6b7ad21816cc6bcbb18e0e717e34c63b5e16ab482a47f6cc6396e1ba31cbb08b2fc5f0c767d1d02c65b8b534c8f0b708f2945498e2ccf504998e2d42a45097e2cce10639af0b34dc5fb260b331d8114518e5485f96a18f5145a8c72ec9b16111d3023024ea8a10616e698a397eb784c8611522fcc70a9175514c0831cb09a611a79adecd8799450d32745bcd51815845bcc75a424c59a6e57a1605bb02b08bf0c0ac2668af0d52ec1ce64cd519acc85b98e11d3cd6f47d6b)))
(br 142
(br 172
(k 9 15 0x5bc13e6d8bb3fc634c716f5145340b36354b39cb905bade052b1a8598e514a30d30a531c674a2b823fd81024d0b31c31a468b92ec42c499a630234ce70b70c724c6989f3cc07d11e8598e2ae79946d182cc0fa5ba1657cd30992be22c4d8a33fc39ac18c09cd1cd664c48fa3165fda9183614c89b62da3162bd0b13632662c57a86216b185e8a715ec18af98b0ff126c18579451832e5430c4b22b19760b92bc2bd7f0b960c42c42dc328660d8b060cc99aa3e8991164d8c1ac6598b28bf9aa1725fda71a758c5fd451bf1af6842da5cb2226d8b34ce70a38c8a166a8498509650a16443049f42cc715f22615e698d3ac63365a4c8860a8e0d33055f62cb709f14e2bc64cb18932865b8b69467f82dd710c5142a68a69720bb3245b8b9322428b68c1b826142e591354db3d4c296566ccb9671975fc5fda718131aaf96f09b60c64c598c499766c3156f19360cafa262de16f2dc9713627c27c27cb916e638a33fc2fe126b38c49975bd9b16714265c4d90b2865b442d9160caf3cd5d02648304cac67f9762c65945d9262fc58caf90b1363a4b304dcd12bc5982bcb315d58c2cc644af64c8b0b332610a459361932342bc3549b50c35446ac61932c641a6e2c63556916926e102578d51364986a9372cc11f1f4812e4bb39c19129d4313624c598d78c7322b184d8c764c6bcb48a72ecdb03f89d1427f850867d0b2de4588331c2dcdb0af98e49842cb726c23e1fc9b18e59859cc98c0b22308665651feae86a99a17f6256f2bcf30ae93a18b0f522c9d0a18be16e16e7c8379cec594e3164c8ba2de2decc85d8c59c75bd8d0ad98e08f6756f6041aa6058d2deaeb223220d5332738b72eca285fcc7604b7af6302172136608df842972d999d66458c4db4e2ba56c5757f514312644af5bd6534d6b)
(br 162
(k 8 14 0x5cd650a51911baba8bda9a6883cc7d37e5a8b98cd19755c32eabb2612650c42cb559c50d6f61c5fc62cbb18d33459c63d4318b725b50cd1c2b98c6b265bd6b062da11910b362d0b39c39d6b0c58fa1433823e9d26d857869b3e798d390b65c0b53cc6da867f8e69c2ae85d8344db2dc2e27f98e0f32d466d952ca4c8b2982674a69a21663cd6b5ec1955ad9916b2a43ccb596a2ceb881f4e71673cd5d42c2ba23cce98b24c3cc3cd7f5ac24c24c9b15e7385947d36c5945951315d62c594c895e5b9a608f1422cd6b0a1574da82ccd32646d4b53858119d18b0a92ca698fa3845bd7b0b30428d517e738b5966ce86749b3e47096a0d33163e8c59ba28e39c2d62cce75ed9d0f965c34ce129c32e5fc7056b7942e2748698e97047d57569)
(br 174
(br 184
(k 9 14 0x3264d8d342c31c634d357c57d131731734dcf30bfa265784dcf375c18b2da24cb318b1725bcd357c15b3545cb4e73ac601f4428a92c65b8a91aa4098e7a8314548628de638bf3850b0498b350c69cd32da1c162c735910c8b4e60d6d35442d3739c69c16ecba26172c889b1912de5786a9a75b4f368405098e859aa19307d1ea69b162bc62cc8ac65b842c379662dc152858c59632dcd33840fa599372c631a4dcaf08f9aac58c594d0af2ec2ed63136176599727385bc6a95e33e498d316d31c5b85a93679ad626e664899630bf9734dc2ec6a8c767c31c31d9f69c1a758d9713732ec08b1b12e68bf9991364dda916318e34e6aada3e83421c2c1b8221669ce0b523e82e47d2dea1826d1f07d6ad8919b37e3844f9a765c6246aadac58624cb9720fa58c58cc1972c582d65b8d8989285633841a60a158ca369c2858312c146c58c598e3164b8be0b742c1f4c089760d131372d660c58cd526c6f16d0b934c65ca18d362c3067a93726c5b5130a105096d214624a68fa5c8cd0813143125358331ce129cdb07d0bb07d11e79b2e32ec587055b3164d8478db08f3cc38e5cc7d3a41f5892a42265ccbb18b24c2dcb99e6af8c484bac632e7997319718353458d8914d5cc6259324c27ca33143145cdb13123266fd8b5b417a4b8548b91733065788b3cc738a719b15f6acb996e14e2f4a350cff)
(br 180
(k 8 13 0x2e644c30a478c51d26982bc8f18a798bf8c88af1a426cc10b3b06b69661831855acd515f2d660dc161dc53620db16e638c29aa7485b83cd672da60d876240b52e45b4d562465cb3b42324c1664684c1837e708cd60cdb0c19c29d89d96e1661262dcd357c306638c19732ec30a709a134d6b08b2e624cd18a68d08b95acd31a10b924c2e449976c19cec5851d0b306060b16c19b65ac34d5f1e618e1a65b85b96b3cc62cdb6256f1733121e66255f306306648c4ad6173314af989534ff)
(k 9 15 0x1ce34c7a8e10d1b365ad7f0e11a6518cd98318327c5b836c70b06c5858c69b16af8c38e099134c62d6d1c50d330ec59c2306afad61b62da42d830d35acaf89f18b2be5b81b67ab22b18b59e6d398e136147306b699514654869d9716b2cae0995146628799972dc18a344991a72a45b8a711326c638548cb96e79abe7f8498b31e60f564463432e5b96b3cdc10b71e63fdab1ab3255f0db384d08cb879abe1b670a9a1a765c44c26cf31ce3fd9b1a138466d5f0b31c2b5aca9b8302af8afb160af34cb1ad65b93b13e13631669913060b1631d8309f30e14b2e463937316e089b89d6a47d36c1061916ad632ec2ca6394629a58cdb3fc2e40fa648b79373144ecb195b28c6f16f16369ca58fe5c9b62bc1871bc7f1a6354b710b1b656cbf1630990b32741f4a90932841663e9928585193e2c629c26c508a71872b6518fa6d8af8adad65b98e70869862da1163316b58c196309d2c6d3869b166d8b59910933045b8692ccb90b329657d6d2fe336644c5ad62d62dd637245ac5b8699b624d870bf14e16e5c84f98a16e314af30436c5d8d356cd50af17f2cc6ad63326176ada6e0a6b46499430db29ac182edab30656d631872b64d9fe738304508b5966c885793e2d45946984f9992cad08db16e5c826c2dd3b09d684b969c15e4f9912ca69cc71ab2b637a89889b02126cf96b4dc1bc61cb7226b78b283156528c5b461d652bc594c71af2be187356b296b4dc4e8d5a9a5b8b396d604ff3cd89)))
(k 7 11 0x4987f9812ec31ca30b2b02698c0b222ca57c47cc5aea26e275810a30c6abe6ccd319d355691691262da519fe5383fc50d7533414ac6a962dc6d8bb3fc3fca526e1fe31c5186d4ff2a5751b71b51e6a583cc52b6a2ceb6aea5cb1215f18a7f96d0b362c2cd370a51e64dca31a726ebfb0268831c16e42da734cc70f34dd7f1fec087994308b42c31d7b1912fec099a191286e48645c96341912e6dab1a3fded3025d816eb88f962c644ff5a56b))))
(br 162
(br 181
(k 8 14 0x5741bac98cd59c5346683d5c15758b093136b68c596736c6e8c71660c71c249b1616a2dab29360fa15d39cb32bd930b905a972c58c59c20e162c9909915d2d4af34c26c34caf0d362da30b91a62cc31cb7136166579e6c08ae8f30f364c6cc385932cc2cc5787998e1726985785796e15e6987098e5ec990c71a62cc31cb70e72bc8b66c1cea186e8e162daf5642cc64c599360bdb025b94a30230245972316184af046b1a3756f0e91662e45344695e08d0fa739365d8458af1b631c5d8419662fccd0af1813855d5843a44d8604e10e163c1f419a57966bdac21ea26c0fabd95ece839d8750c18e2ec578e705d95d6f4b71f58b15d09b56c6698b2d569)
(k 9 15 0x216102b69433ccaf03e49b3ccb705baca5b4bb10b062d6d33ac096f152a39a604aae26743fd691610bb5a42b2ce9a65391a16a0b4b3a5a870ac2a382d5812c29d85bcbdb365a5592743cc204b317e08b3ccb714e17e7099a37595059cf91821f2b0ada2da09b42cdfad246834c638bf42c738ff374136798b314e6686a8e713e0db1fe5d8b9b024ca9a16f16a334b49e62fc6383fcb518f584a697616742c5356d6052f06696d2d41f2b694d1672da858e16053b06696d5940a1ada4998f16e8585b99a3fcb529ab8b0e0bb1472ca33ab48b1ae2668b08b391a5c58d12f2ca6e96e32e4eca39520a9234234db34c4bc675650b0acac3897ad2167235715b45349d8b70db51c2765b8d33cc50c699ce8f9a22763fc2fe6db361ab66d131365ccb19b64ec564b89fe5b8cdb5ab4afe5c4c085c4d51ce66d8b17f2bd4706ec59b366daca1655fc6a97131635abf971316a394d19b1696756534e6db2e698c5833ac88d1afed698b51cd39715b434eb8a863845bc384578b396518b69ccab020a3b2615e64dbf5bc0d35bdbf62c62d9556418b685471616b56d6441472de0d551cb564c1cea3b160de3422d5a758d915c464455c70ac20db51c5bab61c20cea26c8863b16acade059ab289ace0c155ccb9613162d57166c1e639c50c93066a8644cdb0a1b1626c8996eb88c09a15943cd3b61c56ccd8b38a38a395e15eacadec88cd8af1915949db0e0b75345bd5962c19b61d435c56942d5d))
(k 8 10 0x2f657c1a6c094627c27d8136c2e4e70a73fce11672d29d8e12a4c69525c87999a1b67f8b298e17218a57cff19a4ecbb1650db384594d3073b2230a70abe16631c584f31a6bdb02b589d816e73b0258c9d9721692a45d818a4f9e6c085c8bb36cff13b0529e610650c9f3fc28cdb334d11850e8b2231d5919118e39d6327619a1ce7087085d9ce5c85c85c5cd30a709a60953844f98ec586393e29c384c72e41c25c94328c65caf0f32be5b8234b7165322af9767f862c9d9c20b91c273ac62e6c0862ce10e7604d35855d))))))
(br 160
(br 133
(k 8 14 0x16f0ae965284c7091091574b498d34418b634de839ada166ba9ce0ad635652d22d21fc578bb0b385db16738a336c69cc598d0fa63cd31af1a22de69acab1828412676856b1a5a55917a5b56531cb916518d15959462d6723e156a4ada58da50af316564b1ade0b352426559574c714d152574498ac8c59262ccab39c29c47c35eb1aca126b49726d8ae864c23eb0b4a5c88f8c9aca638438af23eb7ada58c64c59c2d25c8b115eb094747c5b45658d6e45b58f62cd33841662ba5582dd5d5842bac595e688ae9de1a25da763265bcb29590b18e61ce30e30eba8e65b5931462ca23eba96d31c2c663ade5c839c50850ac66d88f8b38b696364ce718e5c89b15e5d8548b19ce2ca639ba08764c2b2584b92da5a58b17530eb3829a5b42ed752e42e58b59cb4870ade8f85b4a685d95a5bcb959464c2756f29a132ae85bcb95b4564ad1912a4af34d45)
(k 9 15 0x31a0e66a857c5d8b71cd8b03998d354ef04db1216b634ae9de19160cc70c2b7a2d6c699134c15a638d7b1a5a5651614ec39c638d358caf0ac98d2cc574af8d50a91aac69761760bb5a4830bb05db16b48b524c11e5db1a18d62457cbb16e599a218b142a6828ca12b42944e8dd0399765696e0b758d890a68932c65dabe0a51fc2b4b72cc5a430a59abe0992cd6b26cc73fc2f44eb06598ac9765b89792609d1665b95616e7f8565832c64d84dad657cc71892be5645496931a5f81525e93631258d8d18d2de31ab196e1daaf85baca6d862cad1592d25e96515918ec686256b28e0ab5ad8d5bcd34c4634b48c7a9a0d35345cc69b1a31a5356936c1725a45a41325cac2122214d539cd301fcb903f9725b8b31cc2e4d336c1365c8a716e63ada1aa06c4b5122a4989354e70b396939d8b0ba96952c244d536c60cb5ade070a96594db2d663a6216601ccb73125c8398bf384db17636668ac209d07696e26cb905cae65a4bb0b928cdb62c1225b8ad172161624b68972ba598b68b72ecd54ec1aa38463c316c79723264d8548b6972d99a673825c2ea635b334c4d8bb39cb703a5931752a47256916d574d351c5a4ae8bb0c899320c598a32dc2ecc9aca0a95cc17239b6664c2e5655b45a4549c21c22da31e5d82f8b68e6c98c5ade13aae97215d5fc9b34cdb5151f))
(br 152
(k 8 15 0xd504d969354bb06aaea2eab79a61b66682aec49b68f85b4db31c1aa5f8514ff16e5d8514bf17a13a3fd652f45b8b91fc5b4738a2ae657cbb0a91762e4a336c5bcb486a8b795a2e673aca15a2da5ba8e15aaf9a605b5a5525652b233aaf8b931c3545b5450568a117aa49fe2dc2cc39cbb0e734d5f0afad21aa33463aca9782cd5f4ed870c4a922eaab9591852deb4834c7399b312acb1a362334ab98d59436d1f0b30b33344e8d331d6b29c34c2da675493542eca19fe0b33545b45bcc98b7b4ab28b68b697252454b2a69a8e07331c2926a9cec18738ef17e165524c74bc5b4a49654ec34c3465bca58b48f92925d9aace93d06a9a6b685e98eaf828e698a495629239b262a43bc64cd32c62cd6f0d32de31c7f976b596a2920a4b126356f149594a29b631c334594c70db19b62c2dcc71ce3fd8d5642da609650db3025b46395a2bec49592e4ed)
(br 158
(k 9 17 0xc5942a6b025942ec638c7ac20a11692ae31daf36d810c798158474829b1669ad63025a829413634cb7264598599426384c96935428c594c70bb1b931e366ab96534c634c106458d2f65bb0218b31aab8b2ad22c2c09b61a5594c084995762c34d671662ca5098eb59723861560dee18b331c70cd35755902bcd36041363265796961cbd87486996ac08d49813b4136c3abab28ae97b5642b2604bb039b2658cc7059ce7372b38b116ec08c098759423d931812a4d3059b0e64cc7834d812d2c598d36c34cab96531cb90399aa0e658cc099336c19d604c3b2630ed78b32c6639360c0b36c99872c62cc5642c5610a92bab482dcb915a2c58134c1ccc10f92b22ec5ed4915d5a4d52bd6b5142d4c38a695615eae8292b5965149264ac9662b256a8a09960429cb15842d4564275691892d55d354604c381ccc5847a8a11e57b02b58c08a955c132c08c0ac2b28ef16b1520fa2cc5ad67604e72e41460e63b414e69b020fec392609960460473284b936c58c58c5659324c16b604992bc2b226581284306d784cb4a64d4904c98964c11e59c991676258105ac8f604c9a92308a49891492846255f0c09632856518b5a4264704c59aaac855ace2d22d660d81159594b3574c7384524525652d231e859893063fc31d2f0b498934d5f1420c7aca14263a160b919b29cc73fc316b69690a2b3a6045b46258118e4c969594db0db16f57d830b298e19d2ca63ac257d2f61c0c71c27f863a16b288595f0b2ad2cd8ab86c56f5958936c5a43fcb4aca16536d8960c18b42ccd88595663826c284dfa1663b0657c1666a8ab34c5fcaf9bf19d2be32ebfb36292594558c133ac19b6ac86d834d6f0d3166c098b6fc0af34c59ab2c9870d5928464cbf51d5d05656518b55c2cab7945524534ab94560425c2447f14a3041fcb9584db3b513)
(br 162
(br 172
(k 8 15 0x2d2316b785956f63434d812fe36a684ae86695d6a4374aeb0219a2dc334c7873354af0b334d6b1692d631e2d6c09bf6bc5a5b92ec3166050b31d9d1f4574336b5b1a063b2618eb7a1650c5acd36746759106d4ce98e2ba6ea1638466cb59a6c093218e3045b8bf1a616e19a31d6b0cd0d55745ac56b3a698fa0b7a16384b598e0bb5acd3265a305096e1aa598bf1721b62d6698ae85b95a638568af2ba668ae87256b16f2459d2d26a8fa0db574574d305993a2b4c71b515a6058d0c0a1615e699ba4cb2a33615d34c635c30b31a6c9ad60e72bac59435a42ba19ace8c5ad26988594250da31816442d6858e716b16b62cbf96f3025ed9b17b64462d6916b50d9529c6881572e4c08c094a2b4608cd6bc2ccdb42c738898b312e31c5194366ced)
(br 164
(k 7 13 0x2f6b09730ce98f2fe538ceb0e33a5aad230eae96d1a2669da2d2caaf65746bc858ed31ec986d8b69feb786cc24d9339ccd8db5fc6c57304dada6ccbb3fc73873b421fec78b716d0b3142899b31c26db0e0b72b4588ed0ed3345a8d15d5650ae95e1936045989b8e658cc71b61af39c9b9760b2aea31eb795e2de2a4264bb5ec16e579af604d35ac1875ecb9aca30eb499b0668dd1a25d8bf63c595952d61735942bd6b31d2f)
(k 9 17 0x10b2ed9d25e1aa9d85f9b751c346a38a38b71feb2ade04da16b28c5a76276ca8b28b566c67466cd1afe655475742bc8f8e717f276ae92f32a63c0d3675a323e5754716f11f19a5757318f5fca1aca53863ce70934bc09347cc78e734d4717b1de5b53b34462c05b9a6c58d50cd31d9d2bc14e66aca63d6b0ae9a639c644db0e75fcbd86dae61da3366d8b68e1076972738ab6cc09b2e4e72dc1324c8e716ed9b0e15a5a836ce957439a6d4b69a92e4ed42c5ecff59435e5b4645690ed6a436ce95958f04cada326738ef089b0e6d86d94d5cd3b1692de29ab68768d7b525a474aca97868d691c2304548e90669722e633aaead2ca81a62dce9574991b905cb366d9da0ca9b15a4ae85b9d23e4d31825a83366998f5a4d151c2ec6385bb3630e738b3b5e0bb2ce26ec996931c284cd1931871ccdb2ccd1862c598ad3845a48718b07395762dcd2ca366b38d9ada5c80f923ce162caf34d6b6040d7ad66396d6042d66395e4ec7386e8d11b6b28d316b1472d6ae834c60aba2ec539ce2bc2da3855d042d951647094e3445aa76b482ecb4a761a62d28595e448176a68c59872865386054d2da3356b1672ae4ecb28e716507f0e6739b676a165c82da5c9a60af29a39c1728596b5946054734c2ca5358736c9916b0fa32a15eb5b1616534c8f286538b53e4534a396b2760c0932858b52bce905b8db0db1f4668c7ada5c8e90b198e16d2e4db0db31e3022ece761cae8d1534384b49b31695b474a8e1b61dabd85c95d5b53b47d61)))
(br 164
(k 9 15 0x7685a565344ae8b59b60d50d518eb59b61b6b28b0a8eb686db021a216e355750c759431c67463848b0a6aaba2f64dc48ad6216bdac25bc2dca516e2445b4d142cc716d65442c4dcb78c75ac28653456a162dcd15d42f64c81669ba9a68b0232670c0ab31d0b5bd5d2bd5906a9612cc17eb58539873551f0d52b41a62aca73345b458c2ad6d053b92b0ad661d4d0d51892d470c625a726e18e5bc9d0b6985244d55641226a88598e625635745842d468ada575691471a261c57c8f88fac2b58ad19a15f31c5f863ada7699508fac234c35ed48399422d61a661d6147cc753457c9b9615758138424cb085a458d5d354b70b69aa15d16a39b065ccab1760ae966688bb0d8ad616aae9592cc274674912dc730b71664b85b9592ecd504b96636216eae96960cab39c0975744c8a72442e6d28af8669c2cf8b998128cd88aead2b09b69d86d85d4d52ec594cd0a90916c4a68a6ad20cd6a5651652d6ba8594cd0a92ec2ea5098eca94e30a2b2534c732a4c82c6091625bf2f4db1aa1d213a5998e14e1611f4b318e66aba1260c760d9d1690690fa498a58c70b491eb18b48fa24d9d2ec31ed896916960ccb96f50c33abd8cd18e2ca655b11655a4ba95d2ccd13fc166b096f156216ac82da604b568c5855d16d0ab3446155d5bc64d9551c3345089907f3b45955d07d0b12cc2c4a90588febd8c383f8fa30e5a466966469a215d42cd32ec2cc2ba599c20c4abab2936166384aea9a2ca306ae8a518935e66c930b30dfb065eca714d0ad674b695d344574b7942aca1632a38424c2cce134433abd9933065cd6d1651692ca70b0e9798e0b52de4784998e284bf15f0d898eb2857d6d2ea5945859519d55c30e5999d5a460cc398e538b78d50b30ab2ca539613345bc5d1125847f2ae34cb297a2ae584585692ec1cc30637ade4dcb097e0e160c3fc385bf594c7574166b08b795655ced36d13)
(k 7 11 0x38463932d284ec996340d16a4ff1c2335910738ff1ba36c2ca708ff31c6a4d32658107095d13ac085ace14dc352739fe5485b93b66c66aba13b29d6b0cd9c2688634d113a738598cd0a731c5d9fe07f91a538669a239c2266896218e146234d119a70ac2b48b58cd0b09a66883fd6b2d22f6c19760ab34c6685986997e26e579a22ba5b82fd5d36c2dc6d98ecd82861c22dd832acd107315e34cb31832fc3fcbb39d59))))))))
(br 117
(br 162
(br 142
(br 112
(br 97
(k 8 16 0x2746c82e8b4895534b89520a92555d09d152b782d56f12a2de4e822cb796a2545bc9d174302508b49121e45c4d916133acc99a0ad12a675690951972b5712f20ca29a5a4951a32b4b3b0254b1e1ab5ec61d431ab5cc5fc25447b0e34c57461d69274a70db9165744ab0e2a4638549732bc6b59c594b395d65c65d6305fb0e59c13a9dafe1525e4c0b1ead8c08b48b4ae2c796512f0b5595490993656f2dc2243c85091a2545689d9492741426689d36407961c63d6313a509526d8604a11572e2575990ad1d2bc84aad20c250c604730732742655d05d17f28655cb795a66a920f20ad5e42754928461c4e8b78eec084e9961de1423785093ecb826456b1e578c686f39ca95f45fc2bc504c797d0655e43a5711e4534579ce548585730c3afe30ec7ab608f0a93a4bcb1e3469d82fb365ccc5aae3665cd670d30ef61d5360413454c9557493)
(k 9 15 0x2dcd90cb88f2a4b7afa2b61cebe85496e24c6c8ad9732dea4b0208559459581664254ccb2225e52463d99584204194a913a1520a32045490a5f86c89d2cc1422bc1025197e4287913a5b8274569020de17e5b88f15e5496f34c126214b70bf54cc70852922fc850da588409472fc8518e508a688505f90a093214cb194a906516f34c4bcc71964e817ea688520417e9794d2dc665472c266866839c8116e24ca916f34c28e204a92fcad22d790c08a1ae2ab86c8c5b32b286cade1476746756f316b4851d691436656114d17e2dcd30a132cabb0254cbf0db31c850db28e2dd6f0a918e4e85b89d1a652433a42b3266854ca92860d234cb791e56af2584359791421612ae6991e24cdb0bf39c594bc847ad29d85ba862de126c78bf0cd0776049f54d8729c5bcad946b78af2dd770bf16ec782055327c1612dd6f4bc2dc538bf4ec17d34d5324c6042c834cb4b0215ab895217d5fc50cbeaee0bf54c54ccd63c54d2f0bf15273a92149674cc9692e26cb2a32e1812dc7395216e2a49d8e75a423c6392619d5a4714c79692a45a5992e26c854c8f13b1bc73847869b3a2deb19612dc2a6698c724c2dd43525870a92de1c47058127621449953764b48764590b72ca54cbe932cc83782c83d10a1549908528d496742920a13643c902ce82fc6d26435051ccd1e4c0ac216e34c2fc5b8479a624ca90bf264ad5e4b505b86c85ba925086985b98e32c0de5b88b2cc9d13b28e6689a0509b66382a4d32dc31c34d492d45f92aae861c54d7f32c638659ce1260a92fd3b05a8bf56c2fd6739d8f06cd632d210ab0b320bbb3ab48d5ace29a2145dcad5e4a90c9aceb884eaba5b8284538d32dc5f8dd0a92342fe5b8c7274569b6052db32642a6c98c9ac2bc85a8ad5a599079059ad2739521ceaea8e15e5cc264d95bd41))
(br 108
(br 161
(k 7 13 0x1862d4b795d30e2ea2f658c6bd571af5bcb99862ea0af294c78c30c33fc5bb465a85d96f11e2a630c4d96a2de53b0e15e3fcb7abab882bcb3abaac8618c794e2dc5d92f265672ee5b8978ff2d42ccc314e1596dd8f39c56463d6770c2bcd31535bc64c6fcaf0619422ee539fe0feb7ae60a51861634bcb72de36ca112f26c538284cd3265bd8f61d79)
(br 105
(k 7 14 0x5f84088f13a5984095b2c657412e374ae83590a40afe197574b29495bc51c42a8e102bbaba29a538bcab20fa2baa396f5045fca382157758c5754d2de4c93a5b822c9d30c14e428aea9a2648d18709d574c10a70815bc24caf17e05bade4091e28e5996a1e62b651cb71b624c618538bb96e302619472fc2d4498ad96e47865c65c8f3025b8539b632e61ade16e16e4c8c32bca9)
(br 189
(k 8 18 0x166166176409321662b67993e15b2b2284c316f2cc538b189f57433ac09791630d293eb2a922fe304b18af5749915d0b329c5aae21951646557118f25ec39790bcb26675491671676fca38cbadeae91634633a5c4a105aad2538b567468d7529a2141bc991e63a458c4dd5b28e4d84c96628e538ac97114eb7af2136694284ba96a1ba2b653579264b88b294ec3828ebf94d6ac5bc8b0ff2fe1e657b0e29ab1aba4096e2f21fe5bd5d028eae8a532c574a75e45755927c30e655690b514e66429d9d5e45655d0cb8bb2c65ba9a4086097909f30d7123419d535811a157433a61c51cc7aea5a859aba13b684c30813a4a6ad229a29ac585295d3a5711693360711d2264b714a9d8b493b68438aab96f2b6c78668a50c38c6186738a532e30e5d4bb1f54d0a30631ce59a8e07d535715e4a9)
(k 9 17 0x4289908b664578a3916b29691495640b233a428f320425e45952b39715e45fca70a48f32e2bc9735bc2b6bc8b395b5fc70d6f19d32ab998632a1771d20995959d5e461b562f2ad8675795bd630ca95b5e45dd6929a0995241765a9025bd6518f1495e5590bc9d25357168c2fe1d234eceace5642a55b5e4356b194d0a956c58d595dcb78ce8a69525bd690a529ab8a8215e7345244c99914d2eeb193a3165ccbc96f2ee2ca5dcb89d25347d1592e260aba3222e664dc103eab659c735731ba748a499158cc58b38bfb6668c59d731792e668d5b1674bc31eadac61d22c6ce9735bc771792921d2b88bfaba58c5fcc7ab6898504b2860ae2b395d1655dc59d731655bcb1b5ec38ad82ece92de618a497103e9492045d5712d452499654264382b28b9ad20857056713b58c8117317758caca921d2b896f5e40812e2d58b35fc2745a89964cb78578b79fe458ac9713040e95bda72feb1aba13e5bcb98ae92658c5cdaf0b8ae658d9512f44c5d41267f963594a68b3a5e1d25e53b2045bc539b6c3854ca68ba9b92d45355d19d14d684c35a461c2ead19861534bcd58af099274675756542fee6abac08a9814232d872c63e84182247d61ce907d5d4c30b497530d950caaea5a8a6963575710428a529b008990997445a45754d1f410a40899194214ba94d33ad085754d5c5792a597))))
(br 110
(k 8 15 0x18434d810cd664524a9850b025486758f2deb4854ca91531a6604b0b3a62c5bd6905b82dcd32de13ecb952c08698b79672a4b0b5216e305911652c2cc85f4a90a916ebd85bd7d16f2dcd3524991710992c2a499950d8705d8cd6644c9590951a52f6c09690955640e9695672c632eb785085d9d2bdae21125c4cd0499422345c48917b1764a84a9326084dcd5ade5fcb995b6945ed6332e1d21326bda51af5845bcd2b3ac38f2a496e0732b25086684f97665d491495bc2ece716f17657a8612631e579a6618264852de2bd41)
(br 116
(k 8 16 0x604cb8f312615ea09472c41792823c95a2de2ba57952304b70c78ee2c423c5795a31e4984a9826180f35f44e9a64c861cc33fc4f8508409492e2504792dc428498429de2dcb10b8a9217b265815d4ab8af0c3524bcafa2f24082bc992c42bc9f0b195e524b70c31322dd5d0c30c354c4c926504a9025465c932a4c306f15b2de6196e6098e0a10ee5d8c71a61862ba5b87fa8660861cef0792dca506acabb2e4a8a48abae23e8c08391535244984a85d1971d4528218398ff25410c7d19731ca15c45fd3b30ca908516e18f32a9d9520a90619523c9de508d3504db)
(k 9 16 0x1022c43bc4689f14a348638978ff2cc4f8f219d2c45286987914a56a9208d0b22c5991735c410a2b481056ae63ca925b828e658ca06332c18c7996e5684f8c39ab1965b8509fea683294a5485482347905d2a59d14a5e4b713eb49022a4588b22923883c86a171664a48528b716220454b3a448bc8a928426c5c4a91711490358f2b49021435c4409120ee1166583595b11e50d492a4b72b4b505f98727c5a8524548329124ec8b2dd5d0369fe0779fea9a924ec6654715207317e2f2b99de1fe33a2e8ad05d23ca91662e64ec7fa864f84594914914919954cb88f2bc8a994361ca50691de1de5085d5991871e4548a493aa183c9a66d82c84ed992b218721571159524790b328630e3c91227632ca92dca70ad97e50c7784f85696e3c8b98d18b18c71650e2674b13bd491711a10895c4275811741c8c08ca548779632baac8ac971234a10ef2b20e216f20c524a13bc8916e142468b78a70bc8a1973524ad14a29cb705091630e4785691230e4f8508892945cca73bc2cc5391a3c80e42e9160a7174174b711a3c84494a5485483c95a698ee0509162244388312ecb8284449de2dc2b427ca133a5482fcb759d5b0a929ccb30c2a4b484988f34c34cb72861692cc508cb5a5712cedc8c7971664638b3b021425b95965c1ce6045c4a12a4ac86591abd8cc95950c23cb79a661811ed18b7b0e698892d42f6658b294706b166c088f34cac9321ce60412ac09322861a9286b8952265990c89cd23436c6396e34c16665cd32542bd435642744a84486d8c7254b313b69569574c1)))))
(br 105
(k 8 15 0x16511632c5385796a5042a4ae8282c58c6c982cd411622a41bc4a8366c9a82408fe2822822c4812bc2bcb55fc1acc98b50dec78b28cb08b3645a859b565f96e066acabf8a3ade17951ca695915d05faba44b360d95fc214b92de2fd6526423c55d4730e17eb98234b908d2ca6c8235653356f29c15b2645cc5f93a2b454afe14e17e09d3648f56d8f1730dd17e2cc2fc4d9722b454afe63d47504db05b8811ac2ca172bc9320d65a94151c5386ccc59ab51cb997b30e09d2cc13aae9725995d15e254274b9264534a095228e5885f5473665aafe0ab8d5ababfa8ed78de17917f1f41ca4c84295eb39722b4588c11fc55c2ba2a5bf59c8f1790bcaae2ae4798717b2bca90ad8a71822d48f0b92bc8563ce7)
(br 154
(k 8 13 0xb78a993e15e5b8b69612de59d2f0a9a8e0cd8fe739533b44b95d15e15ebca8eb382bd470a954d8f0c111a2e466c1ed7951c588bc8c10a51ec29487162a9ade0dbaea21d9b0ed25d6f17961d53187584bd8304990e730e1166083c8c130e76af22fa22d8160497176768bcb0e504b90604c15e4b559d2f32c2de5b461c5cd471530e521c9797d5bd7932cbf0c10ae96732c59caf2642bcc796f56467454d8b0ed59c2bc644b69535d415e5d5675c541057aceae95215e304e937454c10a5bca95cc2b454a922645bc2dea9932638bb1872e62f27a8a39672a6c097204cae65f98227cdb)
(br 182
(k 9 14 0xdb2fc3042642657954c7986089939c264d95fc179295530365656fcf35bc30e4c82a666a92264ed0ed1823346caf29782c4569962642ccd90993045f8214b11b233460af2a3855c738db2a65f9470ed0b351c19a768bf54cc098264c5d851ca51b666af21ba3645da820c136d8763c5e45a86d8cc93e6685e5533043745f8db09331c991415a436c739b2bf82ed6319b2c61cecbaa6979361ba19a61c3355d0b5395691820792c428e4c8812d409932d532e2608408f509f25e3c99abc829cbc996182578c797631623c4c97e6c91a18707f39c6c86c95eb38bf1870bb58c2e2b1a82c78c38c386caf25fab62e25a42cd990bf6dc2fd5d0d92bd4705dac661c19a5e44c8b532c6086698e3742d464cc3842af2409b25c5674bcb70ed19b36c2f2769ce1961635ccb397f36c116c784c95e1b6b18b3aea6ca8214e0fe2f218edf9262f2665975fc5e56703048f13e08129cbf73c1025385f8ed23db70d9504abb1e043af2c78ed08117e19adc9b6b7aa637e62c356a08c119a2d4664ed5fc5756f0d91dac785b8d90ddafe63cab96f32c2a666d750bf304cd5e5470932de16a336234d918e2ea6686697e13260af21790a55bd8f2c6c382cccd292768c99790cb0bb3656318b51d414bca9)
(k 9 15 0x8b2fcc39af5cc2c6b29415fc17e39dab2e6564b2b1e08b5943a4c399d63c1ce33a6ca825957f56c2cacd806b76d9b35ed593e1ce16ac3b1e18e39c5a95eb382f258c9359c5d825cbb5fc2fa5e41bca098ecc8950a69265498f2e2054af25a8ed0c7505676ac0d966c6e86e8cd9b2335bf0951525c5ab0a92ed6761d2f17f25e25e6bc6f57f1fc0fe608b287f3341cc3f9b232d990668d96644bc8b25c63c63d731674bdb718f1612ca5e44fafee786e857593364af066c99574c085f55d5a45757105cae2574b385cac276813a6cafe0f26da82d5a8e13e1da5e4e7035ebcaae4f8932ba63c76b021b61fc1fccb5e43b5710c127d7f0b30a71bc4386db1eb7aa603f89736c334b35fc5e42aeae8aeafe4f9960d793eabb1e09f32c6084faba57a8e16f30216932c60af2a99710668529b2bc86696a3b5674bc15e1813b46ad794bc2bd5d59cc78c58d598b0cb5e52f06cace5785e4af5cc2bd8f51c1792cac983f8c11ab2bd5d51d7f022c658dd4bd6761c5fcae98756c63d632dd970b2aae336548658378599dab291a0cb996bf85747695929abc84d95b284598a92fc2e46095e738bf8bf8a697f6fcb39e62fed3837ebf9cecd82a4799963358f27c56cb282bcac8b0b0e336ae97136459ccb15d1da29cc139cb71870bf1622dd6517d066a9abc8738bc9321765ab2ab38658335655e4c094906cd871cab2949584ed076bf6b18584ed08d5e56f4bd7b)))))
(br 142
(br 160
(k 8 13 0xcc9962ec638dc97a1a62f4e92a40b19fe659522a66985a82bc93384c714719d31acc86995215f2d5630b52bcc51612a65e8b98bd0d31c257ade0b134c126708f531c3845996732c196af8d32f42e6c298a4ead218e17a1c26584f8e131c9d07f89d39cb998a0bd39c1ce4e999314a49522be1ce7f873a8e5aaba16629c5d8af1e629c314db5bc3ccaf1ce18762d5f16f6644f93a0285772ec59ade4782de628a39961665e8fe126af8a70c523c2f49f54c58c5789d0a92942945b49b050ac612629ab98658a158d870932bca90a157cbb05d8a3152c385093a1b62d228cbb58c5384e9962bcc51a52ba63457d69062b4a58d6d065ac62bc4eb125d4b53fcd9)
(br 174
(k 9 17 0x18a738b396d31c59c684f3306b094703f8595bf24c27d973cc62cb0b062c2a385a8a954daf09f0af24c18ac08d323c69434d8930650ccbafa1491c2152628d923c31c648628670c51924e8a4ac62fa6991e3e9b615923c12657a6e3421935dd975f4314beac230ec19ce3162bcb0a8ecf8738c39260a95f4bb8db2a65389b84eb4e14e34ec0aa6cb82c2d39b6ad8cc864aa62c2192a99a6a3824ccb9e607094ecb9b656cc71591bf5f46fd771c154c624be9c70a931459afa1b663824cc92cce136c2cd59605537043cc5cda73a5971890624b493a628a95f424cc756c1669b86984e8c11a6c0aa65a4b08658d916639d9951c7f079873afacb8638e76fc4dc0e16053770ccc96151caf062563332628c9196304584af0a49e636cc760c56c5ecc493a0c1585470c113ac18c38664b35b55318131c1d2a98a998ecb93ebf86285999216a698628d32a4524cd16903797a27d5930616634d4709f32465c2ea61c68ce1b32cb8c0982e0830559292bf83a460b2e34d690cb0c5087304e71261964cb1a30252465b06be93a1821a96fc6643057d68c61d832ea58c9309f1590be8fe609322fa594c19267998e185324be8264bd0e0b2e60cc92fac0aa6af865859ccb0bd16732c4ab123165395234630260d870e935e6159318306099274af60936258b26c51c1824db061b2334a716732d5f1470c923c3044db16b68afa860b513232457cc493a1262f457b7a306cc8ad8b6b06c3857c992dab1b0230e5c411a6098768461d830c92bc2ed5b5cc60c4e9870a70812d454926126579430cb0992ec57ac6738ad8625872c66c8cd09515e29cc10812d565314ff)
(k 9 14 0x628d323cbf8539832bc0d32c247b52584c5860afa6345857531d5f1372bc930be8ba8c10c924cc757c9f0be95e14960c524932ca63824cd997d604ba8cd5852f0cb98e1835a4c697519721d5f17518332ccba5e09d31c60864aea4f8708d318eb7aa615f4f456c625832deb486089eb3258d6d15f5d450cb4989302b281764d9922be658a18c5335613fc2f46282f4659fe2866d8be1021fe5d8a9996508c083fd832bed28b7b0a13e0c513a54b020b39527fb1aa68b794d5b4192a49815949917d189634b685c5531ce2a6c0a7a18d3cc992ca18d352c68c913a5e9850b1b1a595992fa4cac2608b0854c54c9f57d4916f2c2292b29710d9534db334132b08c68b89492cac49b211e334738be93e073ae2624d94f498864ac2cc85486498e5c43857d24c5289f153325492ca12627d3d16d0c94f4ff07084a98a32c9904f9360ee4a84998a648624af8d3324bd057cc967549585812d42a4c48624a915f1fe5c41dc519525aa6217a29d615d587)))
(br 136
(br 160
(k 9 15 0x4e8bd0b915f3b43b4bb0bb2f4db0c75b4a90ed1491930b9284a90a959cbd32c16a4e8b116f2f4d31ba1620b134c6398d37415ab298d2d4176634db18d31ca90a915f31a34c9d18e13a2ea639765ead215e13a13aaf9762b662411a6d9da0b332c224489b1073664db14327c9d2e43d462d5f2d2316ac8698b90a99126d85d98e4897a33223c6381f4e92ec36cbd08f34c2e4cb2a418e1a65c9ea2f43325c9965aaba0810e7274bb0bb29c5685d9622bc2da5bc5097f08714e5485856557c2b42b4a123cbb1666d8398b69062cc5bc2a65294e2ec2b4830ef2be5b4993fc29cdb1531b64d857caea6a26a47838ada14a3fc479364998e2a651c7782d4e757c2d42d5612bc1e4c70c39264786dade698c482da6394aaf8538932ee438528b48a55b5470afb1a60ca396139c1326396d1425852f32ce502e4ff2f2b185e8b95645656f0cb1532cc34a624b689f5745754d2e4750e50a51762f4634cc9725655f0aeaee578c3b061ec6d9761724f85396a1725983d8f30b927caf09f2f5430af1ca15e5e8cb0c3b4a574b902495e59ada1522d44d82d55f29c1025c8bd1fc09362cf30b939cbb95e1e636c61c9323c1b647ade69b7e25e27c5dc634ff0b94bd431892a42f462caf34c27c578674bc9762e4ff1a53125e5870ba9722f459a5eb6b260a51662bc27c4c8ba94ab699615e13e5b4b32f4624575a505aabacc9792ca5d4694aea9a12e1261264796627c51caf5b4b959cd9)
(br 118
(k 8 14 0x1e6564bb8c38a9534a399a2ee2ee61c9d09d6655d1470c09729e9822ca2e2c687997728e166a9abad7854aea1821822d42e4cd27c2e4ba99a1b6728c15b41967284f982c493615d2d4524cd3840de5c860a7a334302a698e19aa495215226251d6d1591472a61771e6b6a92cc99a159334a6b1a31a33261c60b7e1c15f46655365ca38cc8c15e55d1492da5ed751fd7f07284c4c096a65859982a98c69992c25640cb1664faa6a499a0cb19a2a54d19d2f2ae8ae8668c1abacca924e82f24e891196ae832c9f15260816d6649f4c4235593342a5752e416d3058118b2f21265989d574136a98a99dd24c528b3079152294c09e6cc85745f58124c66ac616724c1665f4931bce51795d4c757c5b472804f972668c15b5990e56046645cb1a98872aca2daba8ccac2978cc897b1a05cb32668639cab693d0a90c73941c25b4cb2ea29ccd5256f)
(br 174
(br 164
(k 6 9 0x70cdb13eaf86daee15f2a4f3060d7f19aac8c49591596655f0659ce3265ccdb15f3cc23d5b5dd7d2c20cb57c5d8bd15f3345b453866ab2bf93a2f4638bb192334b99635dcff)
(br 154
(k 8 12 0x18e1522eac58c12e462c55cd3a7a2fa1725f49f0cdb2e13ea398362c62caf85a95f13aceaa664b02316172549d22b615b18127cb6972d38b399737e37ebb98362c15e7989f31c3bcc18c596d13ecbaa619d5dcad98b0cb59cff62467430454cc90469825cb2e4db1661ccf952b68608ad9523257130632e56cb698b5dc61c65d8915b66ca998317151c3fcc59975dd930bbab6beb320990996745c874834c8f172648fa5a8cc8e12ccd317607d2e4cb0a71726384c9ca1725a8675810cb3d4bd15330230e5dccfb321813325cb166493a09d67429c4c9ea0ff2656d09913a5c85c86493ecf8b530579)
(k 9 17 0x4989f0af3841b26996632c2545087a8a9b3a5499205849536c69af2584d29b112a6493a13a5087511a2f228485075163254d90274e9604a92e40bf95f1a65cb027487049d152648172c08c3b42c5832ea9b022bd9d36415ebdac21921922a4d31762c257ad20af2be15e4f8e12e438467cd90b334c2e4cb09f3243246d9764e85d49f09f23c7f8af97666af23e832cd90d92ec13ac08b09a62bcc909d0afaa63fcc59b2bc8638bb56458c605871225c93209d18e708639ba0bc93e3499a13a18727ccd2e40d31a46e93a3956914304e99ab49521761971f4a19720a994361c9f334d929c1962f4a93320b32745e9d21966c8698b315e13a23c605532a4c918b30212218b6049d1d45dc365872ee6d8d31b22142bca92cc3024289d3a4a18e48e4b7a664c3b16df97216654cc08cc8b898962c62d532ee0b9664c5953605bf30458cc398b17f15e17f62dbd2eec483044e97213a64b325082ecc917a0b336c3165dc48b126c4625810de992cc93a214b90bd0ff16336ccc9721726986649d3245c434d8906599232669b32a995211e584a98b884e8ff62457b0e192172698648cb275991992be59d633647d0b30b93841812a4584c09727093a3742e4bd0a9172608cc836cd364c64c64d8b302c385c89d17a609b253851ca98699b22ca74834d7b1de5c8a96046f434cdeb161ad62d8715f58c5ed815c45dcc084fb2618727460b4e30e638c3ac211a6f4638a995f34d8b064b7a7fb120e734c284cb1432be34c27cef3242c61664d8d32e427d8136416739cd32a5992d53d)))
(br 90
(k 9 13 0x226ccabebe8c18b4b2e5bd5f2eabe8a9b1a25e54cc18a996f635714c4b08b7afe65c6056f54c739890a9adec18c09995f43326cabe9e84f96f3022bea492f5943323957d17d2622b6d4aea2ae0cb1a6a992f5bd814d458c394ba8af98d4bc336bab3a5c5310ad2a6b28728cfb7a5dd9d19a79b664bc7083357756d990978bd5a59919a2f469abe09f665711693053107795f665655f4b08568c68cc967264698c757d9d2b6304e50af8af95a10e56aa6b7b3a33ab38bd056abe5bcb38b96358101e46493ace85e8faba85687d182bea6abc82bea98ff1995942e4a98a993e1721b2479673fd814f4126728738ff604605655f40ff1c26cae2c68bb92f2a6ba82cac083fcd91ce325994f417ac0afa5d45c58d584604c6827c738ff6053d09f25e126c18af9fe39d754c433a2e57917d15315339c7faf27282dece85eabebc89e97d59d8113d2fab885259d0e91125e8658a997a3e84bd9d13e1816757d325754d587)
(k 9 15 0x18b2e6548afb3a5c41825d5712be1ca15266a9a988c085c9994c56d0b689898b33a5b5752a45c8c08b69b95d4529829a8738a50ccada0ff286dd94d166b88b6b266ca7a0ff5342e599312b2857cc59431660b339462d71534604bd36427ccd5842a65949f0ef0cd5bc7f8dd5d439ca984797736c2a6638bd1767f870975594e55242de60c989495b4b09650749fe152c585dac2a687f82be698c719654d995245b56129a0cb4bc2cc36cbb0b31d2638cb53581023cd31c2a4874b02b29ca14e2cc5d8cb1ba66498b1a4c831cad17a1022cc6394d1353045e93a13aba823c8709b35228eba93e1a661c0febf8a9abe34d752e2a6827c528e102a83c8fe4f962595991531a6baa926687f8ccb0e14a204594b11992845905698e14a1fe7099a2eab287383794a658f226a609ca30e5d4668e53641665cc608bd09f16d2f46b49d4d58103fc5b47359ccb54dbf2be5dcc987aafa9a959304a6b1a05697b6042cce10af96f54ccb4d433e5dd990cc9c29aafa0e1196cc8a98608cb2f6cca6a2f632d8d5b4b08beab21c25ec698d90d315a384bdb0230265a9a1992b45854d594e526579)))))
(k 9 17 0x1b224cc4abe5dca982de27d8154cb2861d7d0beb3a62d6117d5a55f2d42e46255315f5c46bc62d5f6846045496918118b5c4b916d585475741925a8a90a9172604c10cb0cb57ce53b43cc739711530d494eafb0230256462460ade1ce5bc5bccb5d4172608ac93a4f9da1ce54c32d5f13227c9d2da16f54ced1ca608c98a98498c157c57ce7395990af9962de57ca76345ec2be539962be4faeabc8578a9b0228e3cd6f0a38a99e6b789f5d42b62bce70cdadea38a393e5dc1e61bc43ade196baaa6bc8b681965d55317a3945cb0209d2de658e71532f4beb3abcabe5a8a3862cbe99909f624e728ecf861dbf05f5676fce7137172a395e32e5cd5306059d62c19930e658c167432d7554cbeabeaea6a09d1a6ae8395bf17951caf2fe1522eaae85e4cb176728cd57d4d0bd13a09d32c708f330e27c2e4e705e8cd182bcaa62d215332ce517913a196be98217d27ccd57ca70b9012e5cabe659ca1593049d029d7954c27cb93341ca43ade768b385c9812ea27c24d7d04fb2e172bc9ceaf8b68538b498124d5f2de169302af96f192438c096f23c31c6093ea983324089d2ea5f579172a396a988cf8669bf5bc30eb7aee27c334ba80e521cb54d45b4438a71da5485a9c2b7aa633216aa98be864aa62a66cb022fa33a625532c22ec1965f49d2f4699ca2f206996abcafab48664664a727cb097d3343355d57d490af2be2f42bc2bd4734c065b0e29c3f9b2599262a429cbd57c3126c85983a86c9425383fb7e56d5f0b35fce7062926578d38ccb160d92cc274cb1a6bf8afaea1a6664af51cb90a396a3742ba5e9a61bf61cb385984997a33ab3abe2da7985981bcb314e2f55f51cd95840d93847f18d0d904e8fe65b7e13a1b26fd991795d4a757d5305fcbc98531a0b9574384a96649d32c5785485d9baba93e1e627c2bd8709f15b12679afe19927d7731d41))))
(br 162
(br 137
(br 105
(br 115
(k 8 13 0x30e2d45ac99085ad614e51cb51874d4a69521810e6b59792ba0be8ba1cd8126459c2ba53a8e58c1322350b1bd51d6b2cc302ae952c08e65756b10b1612f2a3b2a0a72a58f0b6a8ebe81cc8d1521522b4814d4b567c8f0b5356136cb89714b0b91962b49751c12e5885889926c1cc4d81f49925cb90b59471ccb50d122e568fe2966accb9472cd7f1732165745e54b5948110b53455c5757f14b6fc575675642b5350a963c2e425cd10ae9a21a2b29322ba2bac997d654574a70aeb021cc2ad4b2d46443995d2ae2ba264264589355f59318b32637ebe84d8a765c2ad9f52c2d25a99314e5748d5e547149187584be8acace37e5fca38bdace63c5ec26473162cf84caaec08399871471cca395d2d4525bd2f6cf83995d1362b5af31ec985ec6f14e1cc33e39a8e54ad65782ac7d11e26c5682e8ad23453ad614ea682ccb514ea395222e2b45e4b552c0d9254b305d2a42ccb5574cf)
(br 109
(k 7 11 0x19a568b584d99a574b915211e5d88b97e172132564ad0224b3334354a71172b28bade2d6378a72b41fcb78a731e5c8bf85cade4c8eeb282b5590a75941bd6f2cc668448d529c5f8be8cd0de5683490b2a56b0bb03bade598be9652b4995242cc172a3aba28e8b81aa3e8b95bc5bc990bf166a394e04cb2655c2ec538b35bd5d09914e4e88d56417253833c61c6f1f4538b79325985985c91e5488b8a917929cbf5acd9)
(br 103
(k 8 14 0x11a1695bca594e16f2b45d8c79568b9790bb156ae8ae97d0a73e45bc5d95d224bc96a1f23a42c64da6298af66446945c2ca1a51756422e56912162bc8224cd5743344494e1025745388b8a751c29a5395d4d419363c8910b31ebd885b02b595210222452cad2d4af04d4b563c5655d056ade13666864ccd2f61aa2b45f4cd5bca70be8f90892bd6f2d43355d16f0ad66c58952b5a9218110b2d62d6599475749508f10b574a90af17e8b8b58ae8ba12a3e8a918f2f24694e07d51c28e3e90211a23d6b2d4d9)
(k 9 15 0x2c21d22bd656fd8718715ec780e64c95e29c47b3e33a2f221ccb0b319630ea49790e92b2df86590e30e2fe6598f2f20deb466bd7d30ea48de1651523b91ee0810eb28cb06915237a92cb82a46f15d0872926eda92f2e093505490eba866b1e57ade1520732bc6596a07f55c5f8abade12e52c548be8e6579620cda96578b685adc15a45b5795bc16a5b56f17e2c252caf574d51a32e666cc796d2d252c2241cc449a263c1ccb516f19a574a5aca2cab69672b2594991655ac644b2aba348ae8cd0e66a85a91a578326469651fca58a588d2ca67c6a95e10e6e4b495907f1aa235795bc19a578a9326c799655a8e2de3023f85c8cb5e45ac5b4a6af25f41bc39b02578234564f95bc14d132a3b222ce296be9592d67c8b094d2b22648d2bc63cb582bc8d05d17231e568c7932e084cadab78264af31ec98c08ba90e2ea316a695e5e54b594ab14716728eb78b7ad663c63c5fc5e46951c2fcc7a9a2deb5aae33a2ae58d4d14726a534225610875ac1bc5bd6b28e3884e932358438a683b86b264ab0cd5ad672bcb106c86ca8e2f22ecaeaae5f8539570ceac216763d690a75e4cb0a73656f035b360de2dec794d1690d6be8c6336a385bc6f2ac1c132eb496117b5e56f2ba15666ad6579aa8b863c604ab9322ac8f1590aeab2ab8c995d5ac438aea8e2ae378cf839b7e11ec78c393531e3186fd472ae4384b95d1bc990b594e29a7496233e2d4ae956578b68dd18f17952415aa4ad65888f09d09d1725895e1962ca598ad23421c5d8b58872cc51c51cac9661325d859aca2e4564ad23c584bc8bca8e16951c871a128e2c252443ad6b28bcafa2ca15d5acc7ad21955a5472fa37813aae89111a3e8ce86f265592bcd51912d21724d4be95e15eac85f5792d22f2b08a3aba2d2b2864d17564cb179524ab5bd0b))))
(br 154
(k 9 16 0x152524ac9a22ce12e5299614e5f89b84d8d79525756b0a92bab399e02fd5316a0ed5e454d492a4ae99e5082b25085647b15942c3a55d28c6bd6b0ac8c7ad69b96667864c63c61152678c12acaf1b621607d674599f228e33a858cf5742cd490cf22eac8d58bc8bc98d37a50b9a5fc5f46545295d7446790ebc8e8b222feacb5e08133c7685a95698aa621631e2b25e57333ccd867ad6182182ac8b39525285850b1475e451ccd90e152c7839ad61325095657996b785894906cd5b2e659cae94216745c1ed5d2bccf1ad1629d83e4234574a15e415e85ab267868a920a55e42e6ac9170b9ab2d39426dade17331e5f50b0b7a1618159d2f276bd9962f2584a484bc85ace658a49b657404cb7ea49b663d5b61cbb0859765ac678858509492c581049ace56c2f2b38bf8b92925e5532d6c08b38b3b0252424d5b2ed870bc90b61c5e55357442c33ca492f15b2c4a115b2ce17e4bd6b1a426465cab21625e3a4cf2bc65b2630231a5cd5905584e962bc90b055a16ac95e2b2173564db153216558858db10b26427450956bc9963362c237ec08dcaeab59791530690ab1b64c8568996e4589815ac2b4d10e95e57d10b17d54d6d5256f31c2de5585e5730b10b51422c57960454c588beaf2a49fe1628b8b78b7af21815bcbf866d6f0ab1f257af2a3866d7933a61c31a605a32ba1b95bd7918e61c6f54ccb0468bc9627f8ab2ec1da196ae8a9af2bf8af1812b23563fc45af21722a4ac9492bcd139c17924cc0aa611a6047c8c08a9ab22fa5ed792842a4ac8b7af23e4cb28c234589172ec45c684be9595e45655d0a9604af15316f5f54933d4b)
(br 133
(k 9 17 0xab8675591792a65f452aae14710e584ed050aca11c5593208767421d7917c564132768ab14a156beaa635ea38de518bb31e29233ab08b98584972ce5cccaaf62cec39760ed2ecb4ac69799611a5b4ae8b599f2c60fa254568b315626d9335463c6756f28e0fa408205790398fa21d930bcae661ca10de5742da3782382386f1f48d0870d90c237942b79aa1610731bc7d099284ab0a109d634558b794909929a2a5791bc1931f44bd8767426579584a532c20425ca50a521cbb2bc18f09bb1e5955723cbb0ad0c3b4e1425951707f0285a34dc8f12eac976142658b35bcdb1170b51595e445c0dea9af265ade1535bc3055957464c142b599a16b4dd5d14d2ba548a49172f257432662d1756416a9b86b06f0d52cc1aa575492c241af6b5ade2ba4bc5756f2d6b98668a916b5bc5bcb52f22de5f55d58caf1652de1062ca9b8ae83756f326ac9422deb3850ac68b8c7840afa294b52eccf02d2a6965204b5849ab2126588a50de2acaf0a10508b92d28b8b15f412ebe8b299b23cdb0cb3022f237eb099737e64cb35246da6e5a42bd9b30eb58b295629219a36d791490ceb2ebcafa5ad530d519d182ae8bc9560ad2ad170d7a2e5aca50552642d64e8cd8990b3142ceaba14a2acdd17d2d656b82acade2d65f4136b59420b2ade3b8a482cc4da92b5959159594a11e426c2b250b022b2b28284b3136b586445ad49284564c15746916b0af1362cd5d364cf0a50b50de33c408b995624c58ad20b15acb914d161654b59322e611666c2cd930b10b16bd815ad494bcc7)
(br 182
(br 77
(k 8 11 0x2f617e33c63ad6534a98aea8e14b5949d8524c75aca38bdb1e1ceabb8218e63c51ccf0cf17631d7f16b61cc795745c61d5d08d1762b4b523d3b2a630ec7a7654c55d6b5245ad6318f5a432c678b521c7d033d7b2c6b585ed3b2d6c3966ce8a3863aa630245c7fad61daa58b58ff1cec38c7ad298833d4b0bf1653fc3fd7d61ca382fc6db7eab8294a6a2e5ac196a5a8ecf82a4cb1462ae5789d9572ed8f02fc66aae2ae5dafa132638b58c766c55c2ec39d574ed87065a8e1ce51d9b0cf54d4b5fd79)
(k 9 15 0x3545bc2dea495a658ab1662f25f8558bf1792a68b85fa8eb78b78b51bc979960bf55cdb0cb17e5bcb325c5bc52c4397945c3e5475bc45c535792fc58d2f32c364b4854d6f52451cb294d5e4595931795746699e053996978a585299667947276599461795bca496916951c7d11728e988b5851c6f355791472accb0cb2cc574594a6a962fc574b5982738a497925e1560cb5e54b19aa3853a9a5740c2bdad62d65999e5787f8a48ed30e978db052d795346c8c7ad28b863d790bc9b27f8db1322c65cc61d4b5256505faf62b60672ca5faf22caa4b0e9d976073a8e5f865a96156296379575fc5e4cd866ca554d6f32c32c7f9662fc2fcb79b64b853463c2ad6f54c2fc37a8e24c29449a5e6585fc63c63ccb5bcb1aa6196a68bc8cd51ccf28c4ec34467ad61a233d470e753433cb30aba8e5f81bd790469026782aebca8e33ca514b2accb2bc1fedf93b14d69c6852f1572762c4534f90cb4bd8f2eca918e0cdace678b59fe2762a4e70870bea5e33610e55a8e262a99962a62fa10e2ad4732d790ed14719b54ccf2cc2cc6597e36d6f097ace56cb985cd611492b44caca0bcaca2cd874ec4bc7fa9a5d8e586454d4bc5e57d1913725f5532d6b18568990bf36c36ca7147276518af1652ec1a2548204a92fc6d8a719625ce755c162162bca9a19629258ad60c9ad65584999e30e25c499fe36d651652de132b3864d4930e30e4cad62ca5bd734bc55c5e4b4865afab799b1575cd5331c7f))
(k 9 16 0x6894e1262955327612ea396b31e378739632d65bc7f25e658738a32965981f4a69a225e2accb0ab224344b18cb644af0ff25e5d83f8378ff25c54d6f36c1475748b9631792d25cd530768c0a92a98d931e32d6f28c29ab396f14757432d6b039d6b63cae91758caf0c08cb25e8b8b9b1e5d99e06cd9533c6cca69969784bdb363c2ce658b3a5ecd89782259b1372cccf17eb585d83797914a65a7629625e4b93b2d614a2ae5a497b4266cc78598538de6356b1795346795e73831eb295915d1723756b2bc15e575791665f8b295d0692fe0d5574668739521794dca70539521a16bd5d1bcaf5ac2eced33c132538e70fe2ec5e49897e17d2d66a98e1961fcbca965f4cf85e4814dcc78668a95acaf1760bc9423498e67a2e14e040aba564d52fe15e29cbf39c5da76045d4b1375744dc285810aeb3654ad65799e15d354609662fc52c5959b0cdafe61d6b31c52c564b48b12ca9d9767f93614212f524594534a11ec58436565161574354b08b2a9a33ab386aababc86c8d55643642b4bf162b4a765d8588cd07b26459815a3d976132599aa578d386f31e1792ec63cb595e2d6b782fd65565170c6857987685612ca6445954903795eb4a5e6586695d0a50d55255d18d5e4304b499ab599b5bc5255d2f2326b58598813356505399aa68ae8b31932ba30ab25785692f1692f2a695214d45c2f22cd9b59432cb98768ff5945e459ab251a961b22b28b8b79a715eb292f17929a106c7b665d99e09b0a12fc284c106aaba67867966578a48aeab263c2925f95217e304af12eab8b285385995933caf52ce72357b)))))
(br 139
(br 105
(br 87
(br 161
(k 7 13 0x7f0b28fe5b85e473afa19d5e53504daf2c78335771ceac8be98f0b9193265591592f2a5aca55833e3446914b5956966c5a4e75f439d3519756464cbe85599a19eacaee3262f22244699ac789630e2f29a862dbf56453456871132be858cc5ab25f4b3aca392156c9b1e4982facf97633eae8cbac62bac38c6965169224ac98f3356b)
(br 143
(k 8 11 0x55d4d2161cd4726a146274b915231831932b399319355c2ed4b14b28c224548e206d1244e932498334812ca2de5e4b3a6a27446b3a3025a4cd1815b54716915a2657d19315a2645f4a91676049338422452ca70812a42c424ca926c1525ecb2af22fa51c49ad25699e12a0fa4884a853541204a39b20de18c1bd6126432ea38248c62965bc6f5e413a248b95f4d505049336619acd8588d558d670d68d132e2ed4119b4d4beade0e662c15ab49752ca5757b51cb7)
(br 152
(k 7 10 0x1a10e71a1326b298159c3025dc18ca929ad08cca6aab862d81326302b384b8cd32e0f9535815ec302675795bd470b92822deb28b70635dd631af092ce94d15a55ca902b4896bcb49760e2535810b932e11a1026791230ec699a302594595695bd6b)
(br 53
(k 8 16 0x4d8dd16f31e10b64d650f917b63c6a4664f9594378812543849116f2d62dc9d0dd264d90b11f244ac232655c3656f0c7932b1b2217613a5354b0c9b0e5bd6b18f58d690690b59266c8389522dc2ac51c7313a4cb0214d52c6bd5718151cc7855ade2dc6fcb79322deb1ab2c585b8ab0b0ad6588c08e21565ac990d4932364b4858c7324c31e604992ac6046bd9319a5bd593442c4408d50715acbf0b7ab266463d692b5670e712a27413a3e87512a6c84084092a1f41444093a7c828c58cc795a275693023481d4ab16e1244e8811772b4a90499622045185accf2b4559121b2584c083e9ba2742ecad2659d01954b1c93022696204c936588c08493446d0b69a23e83285b8ab1f4a90d10872a44d99a06f3541a4604711524d84c8d529c9d04e8a312e348a916e0e652c5492616f63c992b579)
(k 9 14 0xcb51c408438219020d84489615a678489b31bc1b24b8409522ecb704b04b51c12c7f1764c82e5791411ceae8a58e62ba4b839d5d2a42e4688e731ec984c8ad1125d92607126426495152126328b960424c488a91321326e8c692a1322a4cb0bb996449561a21265d8499321652658109539c2645c8892ad591af302126548b29812ecbc8cd2ba2ca5dd595ac1aa2b5692ca2d65bcbd86396b1269e8dd2bab082de9e97b584baab22d66059732663d772fa3362a5752acb2a822ee51c9aac2132c08584ab15aac835e4cb0263c63d615ac5d4388b293249ace0731b9594990b71655acd515a2ca2caa59815d42d45d5655045941b2398beaca4c8beaeaac8c08d916d5942e4b510b5ec4f559112b0b160992ee6c8399f23321026c8d106ca16224995843e48595211a274204d90731b25a8c795a3442b4858b72a40e62485699e44ad20408926684488d16e39cad0693442fa249320995bca59b20e72ee4cb02acb3a09b0e616e6595236427432c6935468828e4b9aa5c828ccf09d1726a8b70a90b5952b491a24cad0ae88595967473051da1574ac9572d62b464cab96b5b4cb07c8249aa65afa4c85b59311a2e4332a58c999d2d6b495a6046755d0b9335655e47d)))))
(br 102
(k 8 14 0x1472c60c66a96b09b19158c778b1b0e3f8559670c7afe564bc8895ec0fe568b158ccf1773025a4b1ade10e28c588548b90b92c425cad5e42c47c8a917728ecc8588678b12b42c46a9725ad790b1172c08ee1720692b4cf17eacaae11a21c5380ea2fd7926c234a704497e4e84d95a6a8ab0ab0ab0ab2e45390eb7859d6f2dccb05697e29c28c29a1c569344811722b49714e1024d9620ad1790fa5c92e2f2539aa0b49121125f94615a2ec2aebc8b49125893629c22c4d8bbb1e146a3840afa5499e0fe2f229a5c9460ea539b618b51c5ecc5ace2cab1863d635a462d6f2dd1f)
(br 152
(k 8 12 0x55cbb0bb2ae0bf2ed653e46345682fcb10792b4bb5e458cb2aa651cb58bb0ad10e6589e96b176b2b26b484484d9760b71e43495a14d47c738ab90e0f22ec58ce72ae4d9624b8ab91f0bbad2658658ad2aebcade0a3534388b290e5a42c44e9f2c085f8bcade19e2c426c5355324d8109e94d14d1749b05d29ce707d0a996326d4d11a2751f09b27a1563e8b691a2daa699619d5a42744688b126bc89105f0b1a3e55ccf26cad2a412e2ec2ed3d065a7ab79aa11f2aeb185bc5d99618d59ca996347c5bd575e425c64cb7ac65e5652b416e2c4ad2ae6049d11f1876c45499118d7242dc5fcf960402e9523289d60579534b9)
(br 112
(k 8 14 0x5a8be932368c585cace2653d11f2ce4e85b4990bf4f459cbf98727424cb38538588b70ba2b4931965f85c8b10bf2d25684993a1792d25694e13a5ba3ec98e605d1631022dc49a3e33d932b5790658ba2746753d2fa1ce28254cbea3e56ad211a1532c6b4834a8256ada16d265812a462c2e5670a733c32c5caf215762c255670d958c54854af25faba09b2c45e4cf0b49365a8b90b68b093a8f84e88d5e4a7073af255c13a58d6908314e22d7947cad52c2e4172ab8ee0bc9b95dcb497d08111ac594e22c1ccb196e8f831ec584c8d647c62c2dd1f274a708f94e14e6392a6c85dd790a731c5f48b1462dc29c8732d6f)
(k 9 15 0x134658b58bb1522e8659572b4c082a43795ac783f8a909912a58d5d2da1762c63f95abf86c8ab95ab782655d024d8f58424c0fe7389359c994f42645b96727413a4caf22c858cb0aba2a461d810d5077196438bcac60b73658b05b96132c35462cb7364ab8beb785857f0995e45e4ad1fc1655e4ab0b490e116bc9aa24cef1f409355c62cbc97709363c24cc7ac6739dea1813a58d5d2dab08605a730e05f19752c5d67c685635345e44e94d2a614e25d8b2ee58c991672f220458c52d4124cad0518971762962ec3d14b2a655cbbb022754d1631792ca31eb489317c5e4b496d1352ec732b4b115d0ba02f8ba538bb9461464aa9a0ba1cc9d0b6a8214b24d7916f176b295a3162da0bb1fd672de399650a69411fc55ca75dc9936c5745356d18f29a2ba63cb687d16d51c9758416d1e40f2b68fa2ce5683cafa4b82e89920d7904092e5f85f49716f29c3b9766a8a398b1652fab185f5b30730fec996359c66c1cd412fa5956f2dd1f0678bf2a42fc8103f9ce302ab8932c41fc9907912e2a4ad0c095d5e41c42e4d515606739cb117d24c3545594b5b4ce9812c4beaf277813ac09623f8658389265f8b230e30ea58a994b24c5fcc5ac617d332c082ed4b04e962c0af2176acaae05f58b55cbb2a61322ae588ad5ec316ab98752ce71ac2d455ca90ab14b282604b50972b4ef0b590224cbb0b51fc17d2b54b2ae574c086a8569022241a4a92eccf1f414b594588a90bb55ccf50c2a629ac0ada30229ab697219754c604a9adad48c78c085caaea6b222ea604c7b322f62ec176c7b32187534bf9772f663cb958451c5f5872f60cba9a33ebeb16a59535a45a42edb3049ad2c7849afab18a38a197b574a985c95d1532a5570d52ee322d995d58c2ec1246cc790d25f4ad05697d62cb18abb665c86d9530cb9ce4985699e548a98de97b6ccb152d7947c9b)))))
(br 161
(k 8 13 0x25cab8832bc0a516e579a21622945b99a518930972966696224c61cb714b2942dc589825d85e53b1aa18d5eca58c7aca354af2acef0970b90399970fe6881423faf6609560d12ac932bc1ba978b196147c608508b48731a44c8a908d12a29c2caac94224cd92bc24c2056116b18f1795f48135424cc12e4bb14b06a97b35e2f6c795e2f28f9764d9ce1fe1062fa2c62f2bbacaa58a59b25182f219d5ed4d52cc794614b594344a698f19abcaf6348bd9121792d2a695255867c831ce19f32ebba96b195e1162f22f233ebb95952ca355c59438663d6319f5ec1fce726c26c2b56308308355c5715652863c5f5632241b2409ce2ac53463dc31651125583589b39d7b2bc53459424cb295e2fabbad22c629a57ab215726c55d592ca0abb664daee1565285f449aca57af2a59766783043fac655c67c2fab1b1e5dc58c33cabaeea583351f61ca317713b2ee52d1f2c667c52c2acab977294cf2ecdb)
(br 169
(k 8 11 0x738c71de2de0bf19ebc96f22c22c5e4f95b45b41de4b9796cc4d97752c132284732ee1792fca596d26c26d9731ccb1af0cf39c558b79963166bc678ab30e196b798e85852ccf0ff2c6b78a76744c8cf19d1572b5791771775e4bf96f32c2c6c38acaae5f9c22de19e0cf5e56f32c5f56305dd6f5e44791f31d0b0294c747c32d6f0bcade558bb84d98e5f8ff0bbb261feb78296bcaeeab8abac667ada1592f2ab8bc8bf30232d770a5aaec982f232cc8aeeabb0e30235eab867996b785f8bc8cf55d633bca3)
(br 177
(k 9 19 0xa08b2af20af5942853b08f365370af5a42d2cab0e3e41a233d410af19e739521652bc9b94b13732a126568ac9427f8579ce4681065794b12639ccf0c747c9b07c9ba23e4ecff17223e57817e7fa7611ab5af219e988578b756415a578b709708d2b4ff5a42d26a8c718b1694c455c73afe106cf8bea3e6793616933c9887395e3fca95ec14159c2b5793fc47c9b0b731c15a2bc8d16a468ad15e2e4931412943549b1525f85b9651913fc2fd4125c3e4b284d9aabe8c68c597d2ca4486cb4ea58b5847d613fd870af09b33c6c8dd0a50a92b4bf0569aa2a4b939d6d0e70b919a5883194a15e15e668a1159594b70319622dc5298217e2eeab8db86314b3342fca5936b282b47d09b4c426ca139c07f39c9b24ccf3bc2f2508b70933842fd6d0334b69575e4ce8a13842bc2951f26c1b25745d8f6bd98e0b72841ec2dd1f12663b2e0cd12c2c432665de3594c785dcbf176ab83844699a508c618717e689267783bca585954b5b5cb14b1b21625dd1f0504a123e5fb1e1772fd570a09691575e463cabaf623e55d6d2fccb86c8af4dc5dd4b78c6302b4ce9424c4e114b19a4d8a917923e5745085f99a2ed7b0bf2ae23ea5ada3d8cb8b294b2fab6926679461461b24ecbb1ce0cf2b42b4bf0c726c4ec2fce72a42a461c7f2e56d05c8564ad2f2152ce94232e594cd28c1425949931c5f9c21763642fd3b02a4a30a31fc5db2e5096e6d81695952f1791b15f4b4a3e5bcc715e36c2ce0b2aba67af2eb9062762bc23e55c2a4b78cd284a309b1465745e4832bccf05091f33c5f455c5799ebc97617d2f2508beaae6db862f216533a498a697d2d28f98e1b2284594ef2dc31c31c5b94624c5d95e1421fcdb61c33c161294b497d47c2f28f93609b47d8f0b48a91f4b384d94267976172364678bc88317933a39942126c586a98f23caf39d0b)
(br 201
(br 65
(k 8 16 0xe71521fc1cc17e39ad62c29d94a17747c1a22ee658d565c359562f25749b99e2d2584284bcab22d6b38b0a6e5d95e1972bc9d9460ef17733ccb0bb99e6c8678ff5948f8cd8c65290e5093533c584b2ad61025ac5291a2d62e45acd93545b8bbab26585e4ac97532cb082a4cb3046a83099e5595e1fe2ca2f26795e2da2f6b59b21b28f857857ad626a4397732cbb02dd8f196594e111f4d4504508d92ec2f251ada2da4b9b6b78528af17e0e126a578be97747c2fc43ab615e72c5859b5bccb0b915225cdb0c895e10e5f5350af2f25485dd792fab68529de5daae0d91de21cbb0cb9de6585582acef1265d83199732caf0518be3fc2cabc8709b255c65aee26a26abc96d08d1467095e678cf85da3e26a384cf12e6da961b62ac5dc5bcbc91f36c28d570a32844988f8bf32ce10519c2bd88f89917224c565570b797265a6a17956c9786c91f5bc2e5372dc102708cf16b2dc498ab2bcc7)
(k 9 16 0x4bc2fc5e4ff56c6543fc3fd954d42e56531e4ec4ec69c63cb28b0a822745b5792ecff56c4bc7798f5ad8705b4ff21607d112284ff10e47cbb56ca396725c2ac42c638399651652256761caf0bf065ada4b8c70b11ce5b4bb15e2ca2ecef05c91f32c5f44798e12e7384397618e57a16ab82f273afa4bc69d410bcada468be85ca822fabc8c0ab232d3504399631ce152c0af42c574e131cbd85dcd95845b429c5f865cab12e65af69d8ac866d6526e2acac99a26aaea8e1a22e410b5659d087584bb98726a439562f8bb9debc93132c67426ec789709732d592841424c5771feb28ce8acaf233ab08398399960c1564cd2ac33cd90858ef67411a65ac2b485b8ab196c395e09710e6588598e2dc6da3eb788585590e26a9dab61c24d4584c88b0b028596d10b5e431c61cdb1de33c66c708a52fd7719b06bd1f42c7096d32c870bf0bf2da5ed794ec23e24d871de0961c23e4632fc6795eab832d770ff15e0aea6e15abcaee67850996708234af23e3fc3fc67d79055937234af2ee67af6177604ac832c67af2579574d417715abc99e1b27f867867af232caf14147d6d0cf17718c21cab0ab2bcef52ca3))
(k 9 15 0x9d9de2f255d3b5b4b496161c1fe4d587047b0e5e48fada65d5b2d65d8af1812ae2ecb598e06391e30ebc8c3a3eb682bccf1bf31d8b18b0c761ce132ea58bc97716d2eeb287789da3ead8adac231c276a69372ed9d3fcbb5e5650c0aca5356d06bcbb4ed5907d58433d5b1652b6176bb98ebd8668b6b3219e7c847ac212e2f666ab22da35ebb9de5b4bd99a25d7916d07096d5dd792a470af266c548b2863af61327094217edf85356d2b2336bd8e13340ea5fa7619e7cb02ab8b08858de2ca55c659b635e8f8509de14e2adaf42d8710b2accb1611429b89b9de0de2acc72bc25c33d471616541962bcab56431c6da6e10b5657d67c42c7c961274859590cb585af0b08ef61d790c70bc94267823996cd8639651790cd564a10af19e3bccb2ac674b082ac8f2ca2ea50ab25e4142ce9b29baee23e0c11c3674baab25085e4a1364ff5bc2d25659d08d13619ecf8578d93fd791570c72bc7f91e2de535813426a4cc99d594ba8cbab207f8ef19ebdaca56cb78cfaaebc94214d10eb69791e35ed1f52ca30578bc99d1370af6a5650bcac26c8ce8ceaca2ca5b97d5a42bcce8ce8c12ea508ce93d3642e4284e115e65ab2b793b0285770e132d6f17e47d5b28c2f20db644bc99b5bc5644d4a12763e58128c1f2658db25c5dc14277b5e5daae0a132e5e467c7fade11e33d5715e2da5ed1f28d4b20da3))))))
(br 133
(br 105
(br 87
(k 9 17 0xb684a93a2b256ade58c3a41525b92a1aa274b3574604548c0b262b20ad67d4d0c6b26ab88d1935b5790bbb26b18b08a3af215aacade2da31eb18468ad13ab7a8212a32c274b311f1472cc755745e4166dfaba08e2cc2dc8f2ec574b0854859ae6cf94119961c2cc4e8bc95a4f5af0930d6c7b260ea23c2cc1cc8f1964e8658da1761ccad60458412216ebcb3a594c095a1521cd8d0da2c25e42cd8d23461c3a8b75756f5ac990c0aca2d21d20d9675772aeac874afa4d45a4584ac8ea1d25b8cd2faa3aba16164cae862cb71756f4658b687495ab2ade16562d635045bcae8cd15215a2cab68b19522dac08ac9650b36855d26579102c789317b1b25b95730e5f4b48468438b75dc51d592d2bb9af0bb9ce5a59f1cc4884e96d3659309d04f0e64f4be9720511ccad604674674d515a15a224cf19d06b0e65696e15a2e57d5bc173193524b49aa196b08b7364132244b72fa74aba1aa1664699a0830991cce708133c6585ec831351cc2b46b2dc44952b58fa1bf2f2a382f2bda8e28ebb97d5745e5571732ba2ba9e8aea8236a57549056b3ebcad62ba1c45689915d0b11cc13ac988f056b3e4caee2eec78c595d61d6b2aec0833a63c5bad22683a55d0ad2d2574ba84eafaa4ad62ea5945956b0e9574b4a8209a132b5af217751c9a81c4732dc5591e0712744c8ad6056f2d41f40c6c7aee0c62ccc7b7e31e4786b1bf65c20c398930830ce5987c91ecf85487c89310e2c58116b3345e4ae84e95d19ab08b096b1812babc99d16162d9f64c5a4335612ba126cf831ae68f84799363c584605692bad5a8e054b1e51c4c8fa1aa33e63d6b16b264b31810cd2d6c799f5e45751f5ec2ccdf86b193386c7b0e17d30e3342c466af22ec4880b6b5af254b261525255d1491f214d47ca903aa3e4c8498bd8f92647d0f923d8155ca7)
(k 9 15 0x2cc5585daae19e22cad1652d66585dccf29c2a4b28bc867d475a44494e33e58c8b47c58421c6caf216b2da2647d19a18b2ce3795ab281dcad2542c64b9570a92ae25d8b0bb5dc0e64c8d3ad628e5acb518104c97649aae1aa0fab69b20a08be1cc970265771cd810ad29a549cecf85b456aca132abade4783e8b5aca2f2b6859d652b44a83659f18139c264b7aee59439d630bb2deab91e116668fe15a2dc604635650d0adabc85d98130ea69321655e4534b2b023023356533ebc9612d20b16055751c2f2c9aa65381449316d2642d2be9025a85698d2da15a534a919f1b31ccbb19f5bc61c35a3e96d64c2dd6f14729d8b5051f2e430216764ccfaba166548525931665399e10e29c5c8a39771672ee2b426449ad6c08e616a32662c365772cd5d18f15a5e4a0ace5dcad82759d5ac59cbba9a29256b3e15ab185dcad55ca923c2745a8a08c3993264274b9059b265f4b504cb0223cad1cc18151c7329c059a8e2a656b3a63455d7d1b35357930e31a535412a461c15253af266a3e11f67c5c85990e0ee56832c1ccab1fc2ccc70a48d92cc5c91e4c82d66c92aae8891622344e9662a45acb91792d6504ad1bc1322ee2d6b28ee2ee8f9662542ee58c772b4b55bce1))
(br 99
(k 9 18 0x1654bc334af0c59695945842e5652f25a5411610af675595bc67d5b13716961c574524ed5bc2bd790ed23d771260b29794dc0a519a2ed2f59d870c0b0ebb859ccd9370a1334c3af6b596655db31870c597235236430ec597297866da767d67025d1f67d5b02d98747c9b02fadfa3e4daae1596fc61d6b2bc12e282398ab59c26455aee039a5eb3b0e0a499eb59770d9584aca6e11615d365370b505aaee33d372bc59457b0e3161cc970a117732cab5bcb30ad86c977564132bbaba9b852a3e4bc1a747ce3ab64bd870aea6ebd82b8af08b14e6785748f15e33d7755c2643855d0973b432c708b914247d410584d95049518b156b288f85c969595871871162ac61c992bd6f28d9318709364cae8cd0932ecb784584f19334e11f64c6124c2cd5d17611f22ccd67c2f8c08c087d2e4598538b35745f4529591591bd6f19a5782bd935dc156295370295411729a95d2d2ca97d67c75c535b361c5058b47c1daa69951692925f4b3b26167187584a52ec2e4cd4bc4bc2fa97b025786459f16105694aa0935654524bcafa18b1e45d9492d2b2835e5e5bf64c5759d5656f0a10cd3269784c9932bd7705252f64c4bcc3b3eb58e6b986bd8b1361420e612612655b161262ac9b5e424cc08cd5a58705594228c335570cb292196c3b26bb80bcb5e528ae4b97347c5dcd797333c47c565af33a52432c64c519812925580a3294cb302bc96961d775bd531ad15928251852aa65ac1bccf8a9a3e0a08d95d5af2fa5a52f0768a5504ac9eb5bc9700cd5e4b717954cbea3e1bc2daa096532a5f42e5694bc9775c5841766c8a116132ccea5e2ca0cd32d2f0bb3642d59d5a435e4bd9319a578ce8af0ef595791671b26a45f5795bc5942952f47d8701dab7a5e5a4aeb2a172285790ef1931952952f15e32a69d6f5043b42e5412d25754d179176bb97d0cf2ee5bd595cd63)
(br 93
(br 177
(k 8 16 0xed0ed2c41f43c96e05099112f584ed057ae65bd41149142b5b5e0b490e2ddaf5acb98fa264aeb3a19516114aa0a5e0c1564295415bcaeace16a8f8d78b712e1062945b85b93b25d1f04091a2945b9411325785dcef5cc5dd6f5e4cb1792b22e60ebab241af24585942bc4d9791a4a48e90f23647d6bc12a3ead241ad60fa284294d90835ccb284195e0832942957363d410812d4cf0ed11a24c32c3b8933bc63c0ae6a8a503ea5e47c930a528ccb25c03e8c6408a0899294cb2bc0972943f8bc8bc94a59c508e624ccb0cb15e4d96ec383e88f2e6282c79871492e61726c9655bcdb0b52d62f25dcaf30e0af5ac33d4163c0bb9aa398472bc0fa4d96b33c1325782999e50b3e0ad1f405f26ca117518f30e4d9771f4102bc8bc90630e39839942584a532c609de2ba61c5945f4c385baee4daf21935e4a547ce7)
(k 9 13 0x2d25942d239ad60b35aca19b2579ce1b62ba14d36d612d2a1864c1bad99655cce759d1f0b5aee0cd14a2bc594a14bcc7ae611f1cd6732c0a518c5e4cb5cca19de1da5ac23c595732e42e5771650b95cc8707f2843fae64dc3b4a096b20c50c9729408b2945f0b55dc4399e15d3a445b22b99431912cc20c890ad1422cd652bc19a51866a8638e67cc5ae67785b8468873b408321ced043932b98d52e426a5045e57358464d5917d0e6b594a106bb82944c94130e64cb30b483eac2a09872bab995e65ade1da11ac38cf0af19ee180ce1ec354735acaf13b47ce71a319e51822ce719e28c28ca50b0a6e6684dcb39ce39b262d219a4bc678af534534654cf4d41de9d8b095ec78655672babe8c3820caf2dcbe98f1dab2833d670ed63d595cd7b0604578b965421c1066595eb5821c75ccf95e62d790dfaf219e37e43b66c8a9a36e584c89af1bd3222d4835dc386df8669de15e302b585285095e4599e1dab7ab2b98585952fa2bc5e4c7aca4ec2f267847b162f24d86a9792ba57ab20b518f39d7916161c76aeea18778db08f15c27626cb09de23c9319e14633c8715e2fa19e2bc4d9ce6bcc3a862b226a438ca95e15eb58c58af5dd7364d57))
(br 171
(k 8 14 0x31e14a33412e29cae91e1812e4c3a3e0ed2e56f07f14e669466d816a4b9aa049916c998130424c5aaba5785c8a48448a933449850cd516112e498a32e4af0b10bc8830bc916575592bcd5304ef01f48332613225c6699358caf18f28c524294a30528810ed1631f4a99724baf214a0de1f4a30a51025a9420831f41f4a52bcef0b906bc97594c39952ee5f5630cbaf264cc0aa60cd0b9604ed19157435ec99772fa70c6bd535e4594bb96361ca347c0a392ec987695d2f2438af28c565735bccb18119a3022a4af13717d0c0a9a588508b13348b16f1522e6c08b28ac94ec995ebc8418d788322c6bc58aa610e3263024195eb9ad62fa1522a6b7af2146146478af604b50b597d0b597d2f24dab2458cd85087d26a9aab25088922c564950ac8fa65ae62b25f5432bc2925794e1352bca19532a45f4b5574cf)
(br 177
(k 9 15 0x2ba3781bce113235a70ced1fc528ae8beade2ded78cb8de4399618f17932d411411f41965295d2d4cf061cd91965956f1411523358f36c2d616f5ac4996a6a83995d1772d6b7830e39b265745acbcade5085a8b2af216e5f55d47c2ba6a8548732dc1cc3424c8c6c38e196f073152d78b0b0eb58c999d1790e6ba8b7987584a51f4cb0b902d4d526d930b5574609ce1965042e6bbaba2ee5a99308308d19731e5f4831f4564a08d7ad62f2658de2822caa496ab799e18717919e1365b96120d6b0cf564cd2bc0c163c63ccd18f2de5b95e0a0b1e3796f1062f26682d8832ba1d25e420daf5bcaf0b78c60cd2ba50906b999e0d9142c39ce45812f59cbc86aade5c85e4b90ad17d1425c9da8f8af037aa66455329a5f51f161504284b391f63c1ccaf0b6a82654be9874bca532c14a2c25c8db3b4cd050ade1af142282b3a5e073504ac8c38a6b783c8b496a322ae8c89328f8b391f24ccb2dc24c4385a97919a5b85a59d2ba0fad79410a161c69ca98b2b0ebc9967785ecae99515332a172b2af20cb5e57d47c1792e44d9610399655e4b0a3e65b0e19626cac94163c1420e64db0e578db39c97)
(k 9 13 0x295792ba2d4cf18219e6686c96e1321ec30e8f9812927682cc1ecb936450a82161504ae92a0c39da5c85c95a3041427699ab29b603647d16a52b2605c8c093276ac25740ab64d612baa0861d8154c6bc3782d5b9292d185a99b64c2f2a9b0ebbb9a19a64c1debb8a116d21cb9594cb06095d5cc2ba564b58bb8970b4aeeaeb266a96615d22c6854919a574b0a6e598575730bc9692b2b999a4199e29a594a30cd0cd1473547301f5732ee5accd20cef0c38d7861c6f2a466ad65984eda35742ad9316916a28ebc9872bab99962d6050ad6379aa1592c23789d29415427ad6378ae8c621c9905c8de0fa156ae8b50870da2849968ca306317761c438b32d6c98b297905698d6bcbca8228e594b514210eaeae60e15645f49a8e182cc37b86ceab2ae8595692d40c65b4aeae6326574a315d2cd4106bc6f0d91c3292584494dcb30b0979286e1906b599e05a996334a30a391633463ccb5cc2d420d6b50cef5bcaf))))))
(br 105
(br 109
(k 8 13 0x1672a42b4b70c99871cc296c391e2b4549360605352b456ca58bb2debe8c0adabc8bc8bc8abaeec0a9a29607f605871812f2c996f0bb8fe23cbb594b90a688d13a708a593532a2dea98a68c398f2b5652e45dc2e56503e88d595953342ca29aa597761c9b07093209d3854b0708d4acaa59722a6b784c9762a629a54c5f15726c534534ab88d3844daee5482a47502e9c24699abc94e0bb9aa2a45dc4793259854c6f2fce91aa4d4d086aafa1ce2aea9a9a3225a41f5790d55f5470a3b023023024daa64c862c7d59439a5e4992c25a5772e414e6a81f4d5594a6859aa632e29d773355d0ad0ad5a42ba54c61cc997f52cb317e3263264c839952569360b32745b8ad0b695a634a68b72a4e10990ba1aa2ec4e8fa2a65a464d652da0696f4b2af25681bd4b53451c326cb96d5dd5d2e541)
(br 115
(k 9 16 0x2d4152a095a15a5245494e14e50424c29d530b128229c970792821a4ad09309954cb564c16aa38bc89754d810ad0f21bc498812b57916d17f32e33acf94d5e4b1067d475e4b519733ebe85959b0bcacad9b0ea582044c9630cc0492c4b50b18fe4c9265d8524d513a2345a85f5531264c86a94e1265daba16953451cb489aada5f4b18a3aee0ba24d4d039316a9af20935b464d5350433a2e849a9aae9524d8a38689261472a64d96a32c54cb315329c5b84e85694d3442b4c587319f2757930ec0811656af21671692b57951c26acf8bcb0ead8b69672d2a09630c58672c6bcaa609367c11624d9f5e4b1a9a548b48a98dc9a133a0ced9a8e366be8a6b3ebc8be8b0b66c38a38bc96d6cd4152ce10a393509912aa093a5f46c4ba98b2d21aabc8b2829cd5165265790bb0c3af267cd509962c5958f5056d1352fa4e8fa30254c604c394b594634b6a820bb63d691872824e84996917612626d5b08154c24d6504dab654cb392e2ce54d810b3aa651cb297d52d791690bbaa6bcac65685989d26a2f2326b0a8e193604990c0979265650811812655357460452c4caba504264479633445a426579093504aeb3e2ee63c63cb1926132cdb0e19f28e33ebea9661ca7534b9)
(k 9 15 0x7089b03985c92eeb870b1614e4d84d8634c71cdbf063af21fc548c8b02d3b26326ae831c588a726c282a68398d9997355792e42e416a2e47331c534bc94e70a961b3136385792bab185f55d2ea1c4b495a374be85785887d5f4be8af2aec589b2b5792ba1361fc4b84c8b52bcae93ac9812e29d7913a5c85cdb332616a1b32e49714ec58e61935e45c8be94e4d862ca711a16a2f2275411ccae95ea58675792fa59c2e4398af25c336bc8bcad22f2bea9608d5e4a095229a37ebc8c594e1625e4b6b36c085e5972daaeb3ea384d84b84d99b6059f30e58d8f05792e167674cdb021a262cb48af3342bd5d1652f215aa08930569325a43a55d1520a61cd67146578bc96706b2bc3992ec9864d5d17b3345b4688a09322d4bd8a397b574af19b149344ca8b2aba1975a45a56d0b331edca8226abcadebb8be9b31792ba5796f58cb702b4a938452caf32a08f224548ca8a9604a594e18b2c6a985f89b2341b4468cd2c41c42b431c9b1e46c817454ce117c20447aee1f454c9b0812bca929c296468102479c2568468fa5aaf21653345f4af26a2d219a2bd770bc99ab28bc9aaa3826cb30cd5e4b1aa6ae84d8bc8a3936a59770bb2ba136548549c2cf8a385959752caf504cf)))
(br 109
(k 8 14 0x15d17d0dca9ac5aa62bad385e48d173316b29410b3316534595790ff13665c2f24db16dbaa634ec3ada2caa18a1935135187187295432ca53850cb68adaee0b950d612cac39321676ccb2997052ada14a46b0e1fe2f2ada6aa097631e5dc3790e3fcb98b9a6a2823fcb9b2e2e6a1aa61fe63d8705cae6b2820d412fa5941655b541286c78a09655dcbb1530bb5054b5bc5942ba4398b17d316152cb8c5a86bcaa60b954c7f17619664464cbcada26ab98548cd50c326332b9a6a50cbb5dd57066ca59732655304e932be819754d4b5e4c3a9a13a2f2a696f5043fc38452c66c7254b54c9b0a35f428cc9acabc8d18a58cb946a99735356d04c9812decd8b9824d9b64cb7a823022ba50466c990b39a766c5faf2c98bcadea9a6a0b3b36c99732dcc7)
(br 101
(k 8 14 0xa59462a6b199e24c5bcb39632ae4b825d531761722956339c4bca395e25e24c4d95305c92e0b916326c932ece70b190e10e6689d95326cab9da1631412ec9b1632ee5799e2a666c32e66d5352c19aa5b46a38d18bcaae18e58c504bc952e48c98c9a8261d612956d19366d5724c598abaa62f25f56313b61c54d6f22c294345632762de4ed7719333ca395e14e17952d8d09b09b52da7052aa658c7b31ce10524cf5dc2a4294972baa9869c599cec389798e17754d6f4d432e6e59732a634b49772fa9d98f0972fad989d92f2cab6ac62c66396e13b0f630e57a5e3798f16e33c59ca59ce2caa39772cc28e6792f68c66c9d9472ee27652ce764c1792ba2f2c3b425f53b12f5946cc5a4d11da1ce585871615757709732a61d8f58d7b)
(br 93
(k 9 16 0x4994a2c63f8bb85dd435f450c9307d26c5285a9792829a8bc963282c799e4ec2e6b7963068a5e0bcae65a46cd63594bcac6342ae9611955ccb4a7617930eb09690538c6b2b1e2ca574b4aee46af627665c9b0cd1822d41b2354b5161504a691a16a079504bd91a568364d529c36461d3b14d15a3f93209317952cb28bda76c993607d11a4c8a099e54ada17e132b995b024c9958415b24c991612c4c761c2ce5ccae96628d7b0bc8d15cd6f4d4ff03186a8d10c65957365cb685e57304e92f5045cd6564cc709d8b565c15d4ec3a5775e4a485dd975a44caca16ab6ac60f62ce2e6b18589469d8689634bcbb859cc7af21fe276b9ad231e5e49db5e265655ecb70a59676cc29c6bcd39775744ecb3026c935054b64c1b352d9709d9655ec8d16e4d434ea0adab985a59504ed7b69d5d50c5ec11a7f8c64d418c5e4b4a76a182353b2cc14d50cd524d871492d21aa59425c6c932c38534ff2fa5dd5d0ceb2a63416e265b3594595771655f57958ce7)
(k 9 16 0x528285632dcb68d384e9352a658c16f2dced30eb6a5e1325e4c897330e2ba524bcade19354c9b1655ec142b79632dcff31c2a4334332b98b9b269a9435dcbc8bba9a2dab284d86e4bc94a21c6457d0ed26ca90bf5745f41da44ada2f2a199aa9876854cc7b2e4bca90594bf1527689796ab68a9abab18b693531c2e6a39a725e2aebb98f17758d7b0a4aca32e3fc5954734e4d87691215a51cb50ed11250421c5696a25e1b95e55308714aa089b2c6cb95225e5f543064cd0af2a392f5ed4b33c1531ccd13225f4a68b52ca1322dcc6922b189d9b31cc438b905c9362ba2dd6314b2f2a18b08b29635e57b3540de5c94b14b26cd925c1c21c2cd95e30e6cd630ae9412bc585875b428c578355633443555d5ecbf17b1471635dd5d14752c1ec5ed4b2e654c54d6322c06f54ca907699aa196d19757458c65d5328ea587faf65199e0578a5ac6679c20b61e434ea58cf24c9b0cf4d41c20b6274418a113525d791a42a65cca094d3845742856f4d4384a9ad23c83856f2c6a48c096f2ba2dea98c096f384990bf26cff19b1695942e65a44c9feb38b9ac65b8a09871530735cc3fd6f1490733b54b3842cec997b0995bd350b7ae65b8ca8b09693843b56d58d2f31cb3))))))))
(br 152
(br 118
(k 9 14 0x18b1fe052a3ec498ea6832db918e23ea68c15b42ce9a85bd9d0c74445a8b78ff2b431ccd1722ee60adabc82dacf95611133ab69895bc504c498e2e433cff56415318eb689d29a1962da54c5dcc726c528b119a2d5b513a778678a99969a8f2bc86d8c713d0cb1533056d26c31c12632d1f26c1964dabe0c726cdb11f3354d03056f32cef2e433c658c70ad03898e58ada162685855258105bcab0cf18948cc70cb1c233c0cf3847931c23e33cc117f1e49b0c719e2acef54c284608bd17607926cc73fd790cb1531963fd6d22431654ccf0e71b63bc6385595333d7f0cf1112ac2eccb9b6b78ff5641968f85e4c4848a82b69632b24d8ef2e58d1111b31772decb865d772dec487faf6ac85e4a4851ab26785256f2f65ccbc85aabe6586757931c31d574d41e53d07795f0a162432c678c738454c6d8cf18e56a922e42b5790b7b12a0870ab2c282adb90cb1fe0ad224811532ac32d59674304a48ad2b26386394915613631d530cd19e31d5944416a458bb07f912608559962b263b1207098e224488a5624b95b599)
(br 160
(k 8 14 0x638ac9aa17905598ea48f2568519521aa30637ec4b7a2f42f454996b49350bb1aa34c274cb0de8b1136b68d694a638b50912d22de5485a9d25eaea0b12dea99791a626cad0d3274c70e716d3fcbb1a70a934cbd0548a15bcbf9b61a63a4b48a92d41592b455b4e2d4cf056ab211a2da26cad13a3c8a995265b1a2ea5e454d8d5341b334cbaace1362a4bd0bd5a409b1a663aea1622b4708b95a5ad0d32de336312c19531feb4b1a18e18eba9730c72eab39791976354d0ff18e3547c86a96a392146c9af21fe548dc9721960cb2a42e4d32d434c16ac193663aea1535e4152bcb123e42f4658db2e58d0c1a5e30662d7515311160d93031cb31cc708cb625695b51f)
(br 188
(k 9 15 0x528931566382b4c730424c559a609b31c778d335434ce70e71b614d2ee6d9760cd1b417c66aae6983345c9b6102304cf28c5d02ac57cc72942acad1e454c639820c74d40fa9a88d54ca10812a4cb0c68af55c33a2acd35a42dece8cb17261ca306d8ab3345b47d1131564e98e708af9470af1463fc558c733d7b0d2ade2a632c1e4c72745e8665532b417a2d22d25eaa62759d0f92b4c4b0a30615a2f55f0aba4657d895d46e433d111b90bd1c2bb8a91f2919890cf0468bd6756f15a156b3a6ac6836a2047130229255b8a32626a24b3a26a60cafaea0f9724172dcad2664d50b10f22e4c112331ac4ada5a87f8b799e1575d455ccf8b7b2eb698d0d6aea5b430e7f856ade1fe60832d6f2a58d6252303fd1f30239a31c5497a1fe56aea33466491975175564b787086a936638678ad17a7fb3a1c239c678b515a2f4d35a4ab8589de6a82f49b33c1366a8b131263a4630e66448d6f18e6585d9feb6abe11f18ecb833d97634564d98ce9b3634d30cf62438acc8714d9b3ab4abee49b333a21c5bc24d1f31c5588f9ce1467f87f8ab8b348ccf067ade332af996b6aa60c73fc246c487fb3667455ade1fe73833a3127f98e32d6f54c5ec2dece8b79965a83fd9d0ff24cc719d2ea5e863982af8b6846ab259c6355333d3506a9d1332ce8c10cd8e89a13559d17aba832d7519d33c5599a2be19e32c7785c9a6b4b5a0a99a6ce8a997b32d3517b36662ccb9811b96ec54c2b4cd99f5bc3fd7b67434c5c8d51822bc7786099eab854ccdade2ae5c8899aa65adaa38638639fe5ec62d570cf1fe55c126af98ec082955f2ae33d5306cd5723ea9831d673fd8d5348b)
(k 8 15 0x17515f2de5d59d1752bec4860d756045d408b21d5f312cead21696258d16f032d23625694f4306a489a826ac4b86e88674c4ba2eeb325a46049a96f34e4bc614332ceb1a6055303058b5a47459957c65c48d5f6248b063b8a2d2609750c118e32d8915f2a660ca48a9b72246c49aa3a8cc98964c11e624d317615e6786a9750ad1aa97897b1219e559967cada0ff306306196c48c498e97864cff5dd6d049b0a1576656d16d6245ed7514931263abe18b2e47fa9a185302a494d54c2beba985097aeade86a8c2a9226ac09896742ae568d5524baba260432ecc9814d41237454960c60db90b7aeabb85246659f48c48d576256d1991b91672aec4b029e82eeccada1fe2da91b1254d8d2d587))))
(br 154
(br 137
(br 99
(k 8 16 0x5eade0a16045743a649b0e5e4bd0a7294ff1172ac30ec48525870b693217a265895e4ff0305790bc932c49feae8b695b09915b2f447b120ab624af1892b2b7a2e3488b8a733c179624ff07faf2cc8c38ff19b5e58119e1795b5172c42b2524ab3020cb302bca46106c495d30229ca316d2b64d8574bd564a48418a31111c22845e8a52b64daf22de2f25e9731875245249b2acff0a715919d5e56f1bc15637afe23c1221f4e909b1422d5792b22b62ad4933d770c08b7a9209b3fd7561c61d7f19e12616722c4d85d5870c159c9317729cff11e2da66437eb6b026356f14917a24c4d99ebc8304b999e2645e86795613230e498bc97f2f4ff57553)
(k 9 14 0xaf97b07d1265a9490a712317954ca30bc88728cab2f60811564396a0a310e398a331ab7aa612e54ca3851ade5c8b78a32ac6f16d04089d6757909d604264b908712e0b55e4ac93a2e58d16f5ed5f32c5ec2de8b88b956659472bc3742e42d424c5382f89708129cb554c5cabe658ae8c12f65785e4b51790d65385a8ab5fc172126b3b122f6bc9591472acaf0b507d26e5796614e2cd5f344e70738bd23c5c82ec5385f55d51c8f2ac59c29ce70b945c5e54705759f51cab2bc39c17a2d579053b3ea49815f439cb957c33abc85a98d1752bc2eabc97a918674bd57c2d455a8e3020da28d792b22f2ba84388b2ea156bcb128bade6984d8528c6942142142bc9812d42be5fd9f2ee4d9fe4dc3b42f2b69812d452ade0b5524c095908d294ab13707d0a12a4468ad05b26cff14abd8918c08cc8ff574bcb3e1820cb45cbc8d12ad8d0c11676cd7b0ab1f2524b52bc2de5a8624b51993025645aa2e16abc9566985dd171a22ee45cab0b9aee2ee559da2fa16a7f8768ab62c598a39992fa31abbaf222e47ada1561da2ac7b09b989674ac8acae646855afaae85dd991995e447ab611e304182bc8d15645e55b0ac942768bb8a111a4dc7c956b7829c60af22ac674a48b6981182bc847846af25596a33a564c48df8ab604604c1574142c48bba9256431aac98114d385793b55328ccf))
(br 127
(k 9 14 0x634344b52ac518265812b616f15c2c46b079079284a71792945ec4d8c39425758128c6b1c25645f4b3ade0bca46b794226c2945e5490a55cd5b183106539560508e95cc4713660c193142c093656426cafa929185c8e91425192663850c5e4b5344b99ce2be604bf8a487b2fe11ab3b125dc344b1282578498af2d426c2e6bb90648cc72ac62c5e4a3ada2ba6257b2fe193604182889495b5770548895b4bcae61daa98c08b6af2b785dd9d08d15ab9856b02173234c1564a333c24c6052308b09b45c284ed634284918932d4179525235ec0bbb3ab696f45c26d5d2820fa769461d2306bc833a91af2508564bc9461810832c5792b29197a09b48c30e302bba4630250af2a482a8731363a43a4509062923e8b924c5757331c18e2f21f5731735ed11026444af62d95e0c0a46cea921731f41342a4a08ba2b446b1a4983e8933025a9a25d82dacc9812ec17a2d85e4a722e504bb634284609221822b25088b95a152284a711715630453855af2504cf05d0691811755d2f4574b796d2f25c9462ba07d6245d45cd59285171810ad1cc24ce15e424c88949173285410a115a29d5331cdb)
(k 9 16 0xab0c762c5c862ca9b0231a18eceadebc824cc71722a65bcbb95668821d6f0cb3bc32ce7023d7728cdb0bd98157cbc85eade69834cb688f142b795f31c1ce6885c85d9565bcd31822f62ee4dc891795bccf0b90b79565097932c3123483495633a26c558f6504c72bd170c68ae82b58d18d444638c9b4a15aceafa11118ec6aa6052b3ac6adebbaf20cb0ad4443b4888ad2cd6d0b51115ec5b58d18e1495b59f02ac9d31c5bc6795b28c34cb517b5b456cb6b3eceaf21c55dc166bb99f09931d11575990ce8cf06795231d6d0beb9216aae8c68d0aba5b5995e51115d2f2a0b1631a199264568c5b1ab68c695d29abc82ba4089d31c5e4c18b31a6b785e4c766c45d9915d2f2a98e76755905e56f28c5bcab045972ab90e29ccb0872cc32c598689561965c95e0af156689ce2a625e51897a6e08b68cae8a68a35e4ab0534429565495e678678b317f2e4db0ad0e710e5a8658a70af2cc9d0d10a35e4c3861d531ce5a8b795e4782d55f15723cb797209328e4785e5115bc51caf15d33cab34c6745346755d07d11e2222bcb329ab695926415f1a4534aea22f2852ada1ec3496f06954c9d1a2294534a1674674349620fa1626656d0b12ee54cb7b3a4caf2059b0eb68b69da2dabca921ad1f45353d14d5b44f4a68ba29a4292f2e4c7604e1)))
(br 158
(br 137
(k 9 15 0x15316533c604b29fe2fa5952305f56134c62d6d0cf11eb4a8e2a65a4ab965624674ab8cc8be91ea498d0d333ab085d8d319633d6957c29270989152292af94206249b1a64786fd892bc674c4ade91862db339c16531ce10c7624ff18132e6255308b16624c364bb0b08a11c2ce8665492c25999624658467c91b1269abec382e57d1c267d7d0d3196af8bdaca2fab7b4a2ae3656d010e69b32b2b7a2be5bcab99d6345dcb2867832d895bca92f618962d6d04c98e0c75bc264ff6245c8e70c733ce10b2a8e2fab78cf34d810d307d624708638d33645bc5a9ce2f46094e2de638ab1472bc5d8578ab17624ccf62d6118909d03e94e708ad0cf1fe4d8bb95219634d5f67407d39ca70ff31c55839cd31566787f9760d31f4af62c33c5dce11ce31c8f5a5170c48302c4952524a333c2640cf28ce12be50870966659da2ca3262926057733c2ca709fe2ee0d95dcff62461c3fd770bb9a632c0b335450b3a67afe595230e12da6845b59916134c64cc097f5a547054b0219e2fe548bb9fec48c5adaa982d4d50c1196b4814e24d9d354a496609332c3b46a8b91fe538d362434c364ff2ec34ccf57d5d)
(k 9 15 0xa91de34d8116d5740af635890af1491b26391e0e7635430aea92598be9672862cd69039273ac20b9584d934c64c1b249ac26396531cab8af1a62be738cf0c70db2466c9652ae39d5d6246245a81267385699e13a579a619734cc745c14e6c9b6b4b1619619648db339d7d2face996b48ab8b7ad26da2e19676819691b122bd5d0c68cead28b8ed06795e32c73abad09490db50577015e479aaae96958c32c778d319e2ee312b798e31218e478ef61c16f2645dd7d61caf06391e0ab624cf0cf2bd5d0cb16f0b79325f59d15e5a4c70cb1b634cb902856f31c2a4cb09d0a131caf08f15e5cb121b236c14e678af34c65ac28bb0270828615250cd928c738af2e410650cdb11628662436d6528c7387395e5e8cf8ab16a15217f48c9b2bc3125859d169594a4aca574708a70e12d42a4ed050aeec4b023162ad6d09350c312384a1a2e2caa095e5199e312594594a10a329c29d81149302284294c08bb9235a4b2b124d8ae82954961c2ad813bc0c3936c09651b2c5ada1262460d9664b48fa2d2748529424dabe6382bad4a46282549610a93022842e4c09b21b22ee5a49b0bb9365758148cb285dd230c3a46d4891952afb121b636423c9b5b42f4ef2ecff))
(br 160
(k 9 17 0x3645bcdb18e136ac8574c6996778b794d2ba59477832c77b1a5945cd5d2deac91f34c36469839cd31b631cb98e647c5e4ac8d95946348f996b68364e72de28634c73aee37a5742ad6d51c3bc6982f56931a2eab7855ac2b282ad6531c2deb68a132d170d90d92b22acd318e0559a6ac8b498d3bc2b2c6adab28b515932cb92bc06c8af2e4d31b633c65aba316664b49592b41bd2b56959476869a9a1b31562c2a39591b6b48534c498b18b2e46a9615a4d3047cb50b52cd610af11f34cb90d316624cd5156d28bc946b6818750c5ab1629d1f05ab164797f24c678ab34c518b78479a633cdb051aee47ccb12f18b39c286698cb564678ab2bd8d018d47cb9926c5b8a16645c47c478e2abe54c679262f2378ab5b416d45c5346356d57c936cc2da24c5b58d2944e8479462ac574316b0ada534b914d284db0a52da768bc8a113a312aeab2639c216a1895bcbb9733bc3846356516522ccf1720bba8669c3bc5296a2862d5890ed5b42b463495384cf28c16d16d54ca526c5b42854d15a778284a31367098e2e63848f9652da142678524a503c8ae8fa5c8ab11f2740fa4984994e528a6942708384790d4abe5dcc3aa603c8ad5b51f64c294a126cc736c2ce8f8c584db7a0fa2a5a92b218d64c8d24c16947d9328c6356314d5cc25c479492e609269cad14e3641675a5bd08314ed38a32a4b28234d90ad47cb51bd23e3262d4c39a72fe498a326d6d1a9142364a48399a716a549650d79161d2d48a10c68b52d2d48cf94261c3449702e86d0fad498ed1926af8638b498d5342b42c4d11421772ca2d48333d630cf14217733d6528cef2ecff)
(br 164
(br 137
(k 9 14 0x709652d2b782ec5585d95e69826c57b0e5dcc748c364b48b4848d872da6c93616529c61c91936bd8a90344ab14e16d312bc936bb84d8adafa5b42ec538ab5dc1225e96d1262ac70acac398e7f809b156c39feb297739c2fa09b2f27fb121793fd6d31c21c7098932d5305f4688ed5bcbcaca1dac48b78ed1a2ac833a3b56d0ed6256f029ce131d9754c33abdaba17b26c2355d16d2a4ff5ed371a22ba538ae96a3b43b55315315211e709895e43b4ae937189152bc95651833ebeaba698ae8539361365e83857954cc75dccf046868854af2152ae9fe0d95e46786a8c49feae9365d82ba2f2b491a5d8a129c3446655d2cc2f230e5e4b3354688cf39c09d16abe94209d3b4b30d10931cc4eb3a2fa1ce24cb30d5091afa4eb3ac38598538bb3555d0b6b326042b2ae8bd2da2ec669aa2a64e8b6ade1992d4354ae99955c275695f57932c16a478cc85d91ebc8599790b523ce70bc96a6785f4d50d533d5d34d5f)
(br 127
(k 8 13 0x2f65a45e52316f50cd10a115d15b142919de246594bbaf26385099a16f5949189198e6785789957ca53b4624afaf2302295770c494ac398e2c431cc39560c0916678ab052a46604a998e5e9360bc9873bcae96d0e111f2649b31c15d70cc73025e89b9652fe5dc1375eca996f22d790bb91e3e85285eca1604ed14e6794602f4a35e4a70b294e2da1c2594a75e4c70a718e2be5eaba6d8674d90669a25e4d2af614e2f6688d95b42da68ad20975ec5395f5742bed185e89918e29d830c496d69422c6756d2ea625790bd132342cf9591f434a4cb5217b2656d3555d17718933ced48c9b04598e116c38be96d344ae9de2be3b45ed5d1b62da17948cb9af6688768db28c4bc2bac496d57cd92a4bb)
(k 9 16 0x60c688d30d55e4e70ab08b14e4d8d333c5e4679bf0be9a2bb85f57906c976bbaba15d664beafe918b2975043afa2acba9a215328c639da2be2fa1762bcd548c3546399e15e55aba1b633cb4869ababc8af8ab06dabe2ee91860d9d6855d0bb9b654c31d655e4196558c70ab18e918a534418ece863aea162b08ab3b56d1530c1a465dc57d6557421cd108719e67c33cc73b5630558a72ea3c834809b33cc7675230a736c5dcab574142679da246234559a2ac99a1532be769870639da0ed47cb7aa6c08a98675532be625635e431c142ccaf261d772b230e30eab953179246246ad8b7aa66042d439cbc8cf15668ad2bb836d990b31610b31a2ce98e1892c2674c761d810adaf25a45858134d5f1970559c91776059d199302599a23c2bcab2be8639592fa0c75dc5dced2f219a18e76ac6cc8675a31775e56959423c28d430af19e59859599664ab858ad2be867ade2ae365531532de51af233e68c5a5431660af48ca99772debc9562ee0face8c09992ee332604990ab2c57931d571b2604b497b39216628cd10cd31c31d2f1565386a8678bc9566884789197d5e4559a609b68c31291af26396a19944422c32c9357c32c6aa5e047afa698cb48c3026652331c29cdb06657948cab61c1812aca317917916613211f2652f604a50b32c4136389992d4c73b56d05a4d557c1aa59aee17d5dcb51770c19c32cd5f1b6638274e72bc32eac9832ac069d9f24c67966c48af15b5dc33ec48ad8c75dcab0afb0235656d775f43bc678af0b31562bc8f35523574e1)))
(k 9 16 0x2a55f32c55832d5f2cc32caf1371521525199e2f6136b695f1965d85e4cf31c2da60430268b52c5856899162be85fcab16d5f579058b3e28ebf88b99e166afac2698c38a984a8ab58408b2cece9a519d6858b5741bf674ec9a2bead22c2364364c70c7187584b48afaa6458ce95d5f58101ceceb0ec684783996615f24cc715654c6996623c658559a21561b2a994ec3868952c0854ca915e31c55ad2d482ad7d19e1a611ab4822c53ad24e847946598458d1065b024c95e11e33c659b2316126c08b69b208b13429c652740ae24c55aa652852aee284c75e4e11772ca2b416d2b4a314abc8181264ab2d22a4af34415d5a4a9067942bc85385e5831264d9b215213213254aee116469a25d8284e11653bc60c9b0604a757c7796d54c3a457468ad236657cb6af2bb98e7f8558a9ada61c768698ab0ab32c7f8c099e1562c431a5d8c68922ee384c76743fcad15318b2a62c5815b4795e42a5a90578b15e4558cf0b106d8cf18e3fd9d1732fe558f22a4a70ad19d36c62c8d1521fe62c5cd6d2ac2a6698c72c51706996221c2bc549563fcd15a4cd05799a2cc3bcbb0bd96d2ecff17932c1561c244ca333c658344ab34c19e316af9c26386992315d1a26795ecd81792b4d35f419abe9762bc3bd3705eccf1da4d8d3081384334db31c19e3064d88d2ec5e4db15d17615a2ed7928c6045d95e7faee1a61a64784e8ce84c956254d11b2578458bc9a6678b09961425dc575831793fcbb39d59))))))))))))))))))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro c hl hr h0 e129 e130 e131 e141 e144 e156 e138 e135 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e141, e144, e156, e138, e135]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
