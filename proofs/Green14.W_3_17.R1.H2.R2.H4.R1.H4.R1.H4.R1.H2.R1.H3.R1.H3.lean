import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, true)] (rootF 4) :=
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
(up (br 121
(br 120
(br 172
(br 94
(k 9 15 0x13d18927abd84cca7b2662452cc11ab5ed7d16d2f25acb986a8e75f42d69f8b69732f2c28a7afacf850476b0a2fece876afa312185304a15e54b32e66c654d5326356c48a09b95ad850c332628666d9731244d7d0a115a0d26aadabdb7a13e30a6a8c995e09d0d226585305570a58a585cd93625ab27eb699d19d55cbd8698354ca97b264c487b54b675ab37abea423922dac29950cab2e18230a69a66ce86753319d36aa08daad6282d4a7a0d30c16d54f0c14cccaafa19753c625330d5614a08a0ad65b4ce82758508b675956f56906295739c55ca799e3343a422c22d9b35e66c6912a2ac334af53c2d6348e754dd90e733a19e5c942de839c54d792f659c8b0e908b39cc70a597b22cb395733c66b5603f8d213e7483f93223c4b83494e6593a32622cbe9670bbbb255cb38d229e2bc4c822c9b33d6b1571322d6179755572cec497269b1a5e58f22c53da919a29ebe826ae6e68b594129eda8b584c8639d232d4118629d9d0ce93229ec48c4afa568bc94131411669ce719a1165f4a598665419aa1ad60c336ac78ea97931e2ace753c39063831c995e432c63a9e7382c86196b18f53c6933c30ccd2842641464c9821435acca831dcd53c6907354f1a4ab1692425b59d35422653873a9e0e75e46bd4f28427ca798629e6696b55d75)
(br 144
(k 7 11 0x2d25d4b995f2f66543355706ab2a1a619d654cb2745694e19633a15a19661afa6a8658ab9a65c88f95732432c4e8ce9a666a6604f95e3c8991a6658cd2b4099674cb19a4e8a50264d32b450d752e57919d0ab2e42ccd50ceada6698d17531a6746595ab5813e50b3a0990bfb1a614790c75accb2b415a4288f8538ad32d7d324ed)
(k 9 16 0x1576940ed52dbd2f632639da50999ceb4afa0a7afad28bdb7aca8be9bd34ace815a0d624ce734c678c5634354678c99ce0264b92b4e718d47cd313330453c18e33d4f634bc95ebe831cd5099172698c915733c60a7a2ae5f44f56904c95ac6b3aea92a39a34a4c84f8d517230c608c68c132c44cb58164c31822ccd50692d6354619a6ce93a0559326aada0f2055b265d47922c27c738738f213e0f27391665855cce95e132658be9331161e45f4459752642041b499284e731cab122116dea7e2acba94212a578e914f266be8be932674d51690b5ad264dbd193694ba839da563412ac6aae0992043cb3a6995a0e709967434d5731c5042489932c186b499d1a9122b59931934cc5cd7b09555cd504513a13a4c85692a5c82b44586a92a265e93053d05fc30557196a78a530c34c355931822ee57d9d4cc22c31cc318d54d6b0bab8a116608635535ac5d4c317555c6f4a9859675791750af2b45c99d504cd0c48d347c64d7319305ac4f8da5084f93a2d656b7a6583046693a6959d0c513a18e609ab55c0f234cad132c69dac286a97f0ad55cba989173153654738508438cb93ed1aae6182fa5c8c539c304d50a130c57cc7022d8f2be73855ce73124f88f32d330ad0d30af354738569969e9750baaee15abf98963541065b1a30a5d4cd10b166b6831a7395a15aca8658c118d26673ada335b91755cc19e1826aada1aa6699519b6358f18d55d6b06595a30a4f4638509852daab97d0cb2aec996b30430a63463972c49da2be13eab81964e84289d19a508b22b4ed04f98214230cd50ab1822b4cb15f31d3305699a13a6a84e932a081964e8ed304508458b3354204ad0284591026799a2da1966697531a63ad614633c504b58ed31c31e9e89d3049567599)))
(br 160
(k 9 16 0x18d1da624664c397b0cf1b953c47d9915313229e74b52c6ad624cb93fcc48bd2d6de8cd0b93b43b5a50dc95a4f466b32b38334f4b3a33a132d4b4a1da695890354990d31aa4e8c199a2a59d6655f61430e5147147f8714cf5acc4b1aa98dca9e0a934a3359d57c6245adbd0b5952a2acebc8c484e8cd6b45e815a1165e9cea799d5ac2f60b96b4eb32c244d50c71992f21d95ccbcb5a458bcace568578b30ad35abc8cc9726686cd6719a674bd57d75037ad88cd31a5e8b38cd615b9054a9617557c3542a4cb1a12f54b22c1aa3b54b64c47d676245d4674a919a1bd6fcbd5e56d0ad17a3342f42444395a7389f97f5cc166d98ceb3660c39c2b466b3a6246cd7557c5b46699d514930bf8cb4f40cb4f57f2b4196bfada0cc9165696d5d45d4bf97a0b94f434c2bccb2b45eb261722f4cd51c1523142a44e97265832d9d0812bcd5032ece9524699e7f8d6832c9d0d533223ea98d98ab53c4eb7ac28658b98ad6b45eaea0c318ea78a78ad32c2ea5e99ec682f4e72e69e82be658cf2f434c6395a17a6ab3a19e2bccd5ad69)
(br 163
(k 9 15 0xbb9da5ad81039c39da92e629edcafab59790af2f2aba8a022cc9352d6873869c908c75cc354a76b56b1a961d5f085afa2fa39d5f53c13a2f466abe17a73af214e5ad575d42f426468466b920c115ac288b6e45e4334deb725e9722ea0deb72604bcafe1c918b6e57f6c42a6c0ad619a5e5756b43b45acba9165f5c1324324284c78d8b7ebc97d2a42cc5782ac608ed264c70af1822d6458a932c2042cc63854902e884c9b16e418a372609ce1822acc39aadf857d955d4a10ad0ad31c15e354cb2246c4b90992d6608302b59ce54afa17922c7699accada15a1c74f56b19a5b44fd7323e6056b09ead664864aead686a8d696d39d870b590a2d62d65eb622d6608ad32661db916b1aa0cb182b59ce2d639da30e71aac3afa2d62f41ceb595a3542b464aeaca8468469d633c0d2c08608a99165d4cf2f41165e84e9a62b4c919330e16b3fc4f44e8c92bd7307fae65e957354a70ab0de96d5fc69b0214ec79570cb17d57ce74cc2a6c2975054d856e4cd0cf23e14e2b4559962bc2b434d870c517255844982738204bd3557d53d69)
(br 169
(k 9 15 0xd30f73259d06a8cb6746995a30e0c929c458d3674bd05accb274698f70bd196c3832e6a4355bf5ac5acff2f43fc1ceb5b1e56b7a06995adf8204ad4cc37a46b2e0cb1fe6a8d327437adc84e8c789d6f432d87654bd0a95e59d0cf14a0cb22c81335850cf062b260cb15adcb3a29ec48dc99ac78658c330e33cff02adb953c33a624bd0e72b5bd08b1a6cc89d30e19e66ad6c6830ece93e6f44cc4cd9d30e1522044eaf230ec699614e5ac634cb06e5972f58933ac082ac19abcb3a29cd30cd33d1f0bd15a0309a655a9e021cab34d4f61c22465d893042b41b4c11522942b4608e92f48b14f30e0fe33ca7982619cebe82cc891892e454899064af21fe1aac785e99e3246698647caf865b1e738d509f33464a661792f4639da0ed624cb0ff355b106ad8932d810999963b46ab321966488a9995e49930465c6e4bc98960410abc873885625691812d2cf8658e723ec98c8981073b266042658d5e4dc8c98c9b0219e32c76b1a296c2b12d58604b91b93248f93332c7387f9aa1da604b599ec48c08cea96bc865cc32f2b4b7a326326c78266c7ba21fedcb3a196c48ce8cf1aa23e668ab5f447c67ad63a22642e5893b59922c3545c8659821ce628c919a1ce679ee12e5f4324a70ab992bc85e8ab94e76822c408649a72f49b0c12e41a44294e6784c8634993b42facf8de1563b48127c26c679791813b43b4a72faaf9a6b685f4d304b9a6326539920d35f4d50b314e304cf0d51a6182638bc93e2f229c7699e0ed34c67a3e428b98b98b3b56be85c8a90c96e56d1875a43fc67ad63aa302754b595a17d31e5696b0992a466a42bc99631a2d2294b595a0ad5e4a18bcad25ad7d1330a95e433d6b5b4e7069af2152326699810c96ad9d1c92f2b698d55d45)
(k 9 15 0x13d66c30a9e9a6df95e05ea7a57b1e0b9169172578c917a3053d142334cf06a9811870638ff6e48f0ff63c578cf32c5d55717d0ff635735145f415ebeb029eace17d60434cbeb1a2fabc8be82fa569ce549850d51ce5eaea32e47c2bccd01ce8f97962cda9956f4bd09d0e71956f4c495e372156e09851c1624d32eac686981825e8ad6e4e730219e8fafab4a9e0c3064afa2fa54af2ce8bc8665336744cd8961429cbd8d597f17f61c6258502ccbd30d9d6c434c34c34c738c96b4ad0e89425e86184093e669895e57506c490b56c48c1b02664684648cf0c4b6219eccb56312c198618155cbd18e354608cb6246ed9d18132533073ba63a6c082649f19ace833cc93325d45d4d0942334cb5e417ac48cd33276ada2fa1333058932a31e2d223e6d4c0b52187685895f5751daa782e4362604c9264324c08e71bf342cc8cc9916256b5b467439c5ecaf10b19a63822c50ada334cf5acc1aea9f82e5a518f1dacc81b5a934a1da31e99830cd50812b476b3acc96b5f418e32d9d0274c117a34d9d5ac29d8f0608d26189996b5f467461957325694f55f)))))
(br 102
(br 106
(br 100
(k 7 13 0x1455ccaf88f0509161164d9de2862d2ac8b483eacaa39570bba422425ec43916a295e0a112e7797b28a578871de4d8568ac95e15eb491e13651863c8b2ac63a6609b3bc479f609b3bc564b29452e25a4af09328a2acb898ea7807122caf14f23e4388f2b444863921284c3)
(k 9 15 0xa2a8214527c6795a1535f4c32ae0b615728c811deb58588a09962b426cbd13317124c32c8118b5049f0ad16b0c2504bd33c11e25cbd18f27cc35a430c614a28ce8bdaeaafa8254c57d6b0cf09f12ea0ad2598618698cf13e48936204bd09b2c426cab03d56b22c7d96604f88f4ccb132c27c5e82cc7d0a130c30cfb664891642d25e85e8c119e1222f44e9864d8cb0c10c726623c4f9560ce0cf55ccc91610e4e9862fa61430d995d4a10af8fb284b304cc9d30416c204639225945795a15e658b89330c113f2acb8aea2ea40864cc29a54cd210638ab3ec2ad41664a118505098e7d8c32cc2e6598609de2ae6382f6ba942578b49215956b12430a15f2eaccae2508698cf09713334c9f2b41696754115f5acb30698a096b16c2449705999e27d69674bd0c30d306528c5d4a13bcc1225590bd0b297a4d8ad16507126c5c4b28a0b325695e29e30c2bc9b514136a28912ac2824b82054127c57c8b0b2ad6504205452bcb304786188f27c61c449365e8af08f2ac5ac27c67a8259828aa09664084ccb58b619e25c8912256aea7c8c384856514555cd3175159594af85948b51cab8ab9730f9595452bc21c498bd95e17528ab98a3abe458579a667857c50aea2d26585688f1652ae4d9a617121ca31560815142ea60ab21020c243ad257a9e2d61a72b25acab6657b159245751995145d5710dca8ab68b98b9b0ab4862c5b45b45ac7d685453e4c29712b217ab4acaa0824cb48b297a47cab8b291f2ae4b9a60bfaf6ac9667d85d51f0971852da1ec8109726ccb0baa3e24c0f61f49718f22cb499628c8f13e11e558428acb862b22b2ba9692ae0be26d4717d5c59714717d57c5f57128a40851ccb16d1755658f15953c6acc7abe4795e11e34c32cc79572bd6b4ccb9))
(br 162
(k 9 17 0x5dd1f2ea31e3d46b59d4cc2bd0b63c814ccb88c233a15ec3916b48ce8548a3216b49712e6bc8ed0608d32ea326c397f6b46b4baae21ea7ca9ea386597559c5cc5e5672e223eb68c397953c59c32d6d16d0f56b5691695cd7f0ee9a11ab3e5672f217959ca92da33238a38a8f8f50815b5ad5a5750a9040a8e077952a3aeeb4b3aa08a78af1de0af61c3625d4f9352be83e4b899931ab3b725e45e45fcc5b8eb49ea3325fd9d0af29e61cb4b1e2ce31cbf862d671675d44499eb9ad61f23b41a1332b69750b915219e7cb1acdad60c12ea15edfa8e30c5acf9076a8ec7af216e3bc294ed2d6bbaae1861da4f96b05e56b1da678c715727d7318f17d08163c2e4ed27cbc8b5a9e1332e44e8c118f2a44cca5187266b59de658608ad16629e638678ad23c192548304cb2c4ef0549023b49f3d41dacc84cd770cea66c798b5a4675730b4b3abe8648698ef64c1a64795255c674a55e51f54c1cd53cbeaea0d634cb89f636251d4113f3625d460ad62422423056b14f5c4b916b0d32a45ac609b10c15c46e5210d32a48b0d323e3bc34d750b59a6579860d32a42bc5acef4845d5713ecc917d11263c34dad0ef324324704c59825d4590c9061aead88d8a82548a38a7aea325710c31e914134ca9675690a90a096b2dc8f08f2cc618850d310a5581841de7d855a9e6490a0b71c4429222a5d90114d32a40f21927d8698c95ad9d214af0126548c316e15e559a63885b828c489a65c85c9661a6548ba09b1121924795e0c9374ab16639a634b9215b1062dcd1ba67541069912192428b1172166549160b9324598ab0b91125b9f61ba3bc224af30d753e415e3bdb12ea6741f4b91620e207133a33c8f34c1926995a1726083e9cd1de14723c3c9a6675750ef5aca90ec9722b46086986791e5496b48430430450dd90ef64dcd5c5790224c13245c4b93b565)
(br 169
(k 9 16 0x9f179674d88be8c2877b3ab883bd335b5931790c2982ac9710a9192ceaae2f25f5871930889dab68c9b0e5ac56411276ada2da57d79674504674ac9da33ab59116143b40cb972e89dab6863d6d5ac21d7119d29657cb8af2abb322f22f2c3aca09f2e2c996b11f2960d89da458679821da27c679a631d575b44cc32e4fab21da698cb15a2cccc8ab47c5e49f18e29647adace85ac76af2b28ceb0e9084cc6093e33a7b82949f61c5984f8c785eabebc823c9f18e9984cc9f18ea79d633a1571876753314a57c9f11e31cc30609165046199e09704b98219731655b3a99855a828f88894106097130e8885dcafa22cea661774cd5927c32cb28be93e5ad4f0c109b1722fab899d22ccf04d8ab93e11ecea3e1712f4cf30cd3187065b0ed8834c5acc32da999820b5a6660864ccb186c3afa362b28274c30cb1a6152c38c14cd9d3bd6914f16514ac98b696963c64cb2ab255c5f5b10699de36267ad61163dc34c10a67af20a555cc32821a62ae5cccf5ac1a6b5a9eb88b89591ee19e31c7b9166647f16b2ac3bc63d6961dc5042ae22e46c5992b27683e4275714cc5e4ed0bc98650465c5e4ef20c1563c9da17a3bc5dccb11f09d3bcc318e0f255a66ac83bd791da08f664564564ef274c363c2666184599e1de2b42f4cb93323c559a631d6b67416947c47d5917223e5492e0a90794ccc3ad2152cc88faf20ed13a34d975643b465d332e49f4458d)
(br 99
(k 8 14 0x1835d4ce830cd6aeaa795713309f53c53d5f5c42b45880795d5792d2589161712c54f51c15a13e50986ac8678b8a9eb28c6811ec2ab259c33a3cabecc86b4b28f2152c58b4b561fc14d732e267423ca957d991732ca5c8cc99d0bfb3247ab2baa820c6b32a081eacca822beb99655d53f1411695d4b583d56b53cac832d752ee564b58c355c5d40a93ed7551c142ba8af5ac3ed3f5942d255cc19775d455c5a5655ac5a5412da29655ca79412cab890a17951c3ec32d4b5a45956b16555c1c5591861692a541674ef0af972332b88ab94f6346656d2ca0be8f22ee488c54440ca5c8888f2c6885564ed)
(br 190
(k 9 15 0x57cc991115f08f19e888af979274c304f9a615237eb4ae21de61463c2eac7b3acb9a72ee17732c69b3eac86588f1720794445c85fc8163c5fd9d11133a4793eafa6619d3bcfb04e9de57c15f664c10b697257c635594449f3b41f2c982a571444af96b0b915a31ac3815a7cb1a55aca15209f32c3d49d1592ac1a6558c29ad17ac9aca608182c78f55fcbcb8a1ea305b11bd15e2ca3d4d35ac2ac3049d4456901eaafb5a5ad690b8ad28583acb4992b286b5111b3156b2b5219711e2acc30ab595590d317a0c8a3e4e8fe3667a8b28f561c63d710d8aca559f2baa9e3322eab585789f11153d6918634c7d8619d67c8c90d35a4768758c11da5c834db134a70cab0ab1dabd8559696356513329e065b3e99888a9e4f8659de26653c304c51da5c863c63cef4cc5954f5d45dc63ca793e0ce618b92bc63c56869a221f6b28ba8489694cc5a5210fb6659d1da4784f8af29e31a76956aca860ce85cb72c3aca352ba8568b4b623045a42acb88fa3e57553c64ccc8cead22d264c3e45c4b909d34d7553c5a4c3ad62d21ea69834d872d2b291e2ca53c5acd32ac8b0cb09b0c78fe6596e29e5588f0d31692c4519de1591c430ecead216b2adb11691a6568559821725a462cd59a65ad752bd330b285a4ef2f45948f23e698b30b4a3e559f60e213a664c13b547)
(k 9 14 0xdc8b28c1564595791795b45b4b597916d1f64ccb5ab228e30eb5aca9084454b2e25ac0f222248a822e22f4ed0ad3ec5c447d774cc33d6b56432e3b5712da59465d792d6ab85c56b1d95942b55953d8d17317aaca825aca594f0f92f2b29710cf0cf53d5706099e4cc564af96553c23c23d872e2a09d612e2d651c28d4f19755cd33bd750fb1a611f15e69a82040aeaa087d0c28ba8f20c51e58d50447c8b34c1222854130c1228f8a13ec51cc693f3b5590444222cbab24f869850ab257a82183564c30cbab25b4ed52c2ce2ac2acef156c6ab22d2b8a822e2ab8ba96d04f9715d54157c57c51d6d61c22c3bca0ab257c5d5575ac47c47c77ab25aca588fabe1825c5573ec13ec28c11852b2a580cf5dd1152d6d15951c6145044f96d4455f0cb96b5b45658d55ced2e599028288ad2c68a0857d69675850b4a9653c4458d5c45c4a09472d60f951cbbaae15e1ad2bd7114134d4f5d42425d4a18b4a82b28a08a095ea585a45e8a91f25b87c8d32d25789f53cab0d31711715a4b582a46486495a69acaa78498b49752da88a9617553c5d5652daa385a59d57c8f088b0a5942eab29411415a4b5a8618257cb68569751755aca08fb1dab2a8e1770af1dea3ada614ba832edc9795b5410cf5a4afa96060aca5c56907caca5c4abb1a2ca3ac049ad2d9aca51c5a56b0f955cd35d54f2e58b))))))
(br 96
(br 162
(br 169
(k 8 12 0xb28be98f1922ca332b69326183fd870ef62c4c94e08b0ff2648d0832b45f49d5e462c1ceccada196bca66648cb16535459cdd09f0e747c7f91616d5e49913e6584ba3e3bc6385c8ab18e14a4f9ce9986eb7e39d7d3060e0afab4b0235a1926e8dcafab284aaf2a78316d6b020c93d425c1364f9a68fae219932d6d0d31962f24f8659de2f263aca76b2630e1671995b5ab2e26587797333a63c67af21de3325a4bc93e33cf514f1a93b4bc8679b11dac7aca19e264a79cea18b2815241873b165689d073a426656d16d265790664995e4c09da106b8aae1472cc37434c132be9eaa794e0a73fc999960ab32ca78659fe3f86998e29e738638b991611a16729cad1da6982348b08b4844a90667861d8b07ab1632d7d17d4cc64d793bd6b)
(k 9 17 0x5b97d1870e953cad17964c1b919339d835f434c61ccd9961812e2d48dcb32372cd9ea2e20af3746a857996c3b1e2fa386c1ae6b38be9731cebc8bead22e21cebcaaeb5859c6e57d2d22cebcad6bb8ce9ad0d326cad27a15237a539ba35a7683b4ad5c43b4cf09095a0cb34a369213b45b460c60d7b32655ced5c5b90be8da0d6afa64db11b11bacebb212ac0ad66487d84dafa152b581324aad62d67da7a17b2e67d8548c92faa78b983699214e588950b170425454932b59ba06993e1de648c71b4ed6a42d6568ed2e43241ba64bd216b17d6e458b823246d0950da0588c934c6d2b446b5a14f0ab5ac588b716b324dd19d19e5acad0a796b3257d2a46f49eae2b48b59210549263fc33cc92d6568698cf30231e7396b5b45ac908324ad2a57d03cbb20a726426466d6b32c67a4276af2b28b883559d37e39d99073b3a5cc35a6996b19e2165ac5acb13745d4369aa538325731ba18e738739aa7d82c4be8ad2a44aaf23222fa3759317d1ea1a6568be9babf863d7f5b41a6d69b9675335a41a639c2a59d2fa1964c96d5e42b4368b49ba538c998b30e5cc62c2b46eb3a316d494e16d6e4bc9a92656b0b307796b2fe25cd316e4d8b68ba95a5c8e70ba9fe6e9f62f26a462d6b05e4ef34c3bccb0c931c4849964c5c9dab286e8d684aafa0ad5e4d4952c982a49b35abf85d49d1751d234abc95a1ea76ae212a2fa1963d57f0539a6c993a1ce2ca39d7f0b164c33c698e70e718ebab5a56864d7d375691813261a642c2c4cb19f39c6a9655f56b53c372c08dc97731eb6876aca0d31ce5689d0c58cb132909da2ee63d6d5e42bc3ed6d1dab896b55d47))
(br 186
(br 167
(k 8 14 0xa396b34c6485ac184e732c2ac538c793631e29c44ab26a97a2b239cb282e4e75c4b58274b9056abe302b598ed6830664ca595a15aaf8a131cc397ad38c48c92b26e815231cb4aca6b4b595a2ca604738c70b91920b91d263b5e52dad5c40e9192b8b5a2f2b586a8c730eb2874863aca5adcd2f451c3125e8a92d2b29bac58b48dab12222594c086056b62431ce9604658c096b39c315110d89a62d6638eb59414eb28c5355c11b431226451ce91b5d50e718e0d365c5c8c098e60cad0e93023d49d09d355710ad0639ceb486993a13ad48275b56242d210e6395ab28136b29566e952192192568549ea116324e90d327416939ca906eb2ec484eab21a66495616509965d8935209163c73ab22ca39c624f5224d52f57d)
(k 9 16 0x33617a0932f4d515a1aa3fcdd0bd594fb05788598e34cfb30610b31c6a9835ad5f0cb9aa69c5f45e98e3fcc78d5abe15a2f460d5f2f62beabb9a2be5c5870c30dd0ccada186b3b56352c197d57db119d30a1593fcbfaee2b2c186e814e6a97aacb1e19d31eac9675f429c6987a89d34e5f46498e1ba7f8cc9852e42bc739aaaf81116b49d5fc2bed6ace31659c6497a2febeae29983324eabe2b431c31d5f2f57952c5dc32e7f9aa2e4c58355695f436ab497d5946b4355a91655f49905e89939c858daaca6b4324538b11ce568d693abc8594d316511434d0b0bead22fa639ce2ca6b49d5c45c8c90b15f4d510b1ce355b10dd17d5943bc6788a2fa2d25886e89d324d50d32160da6ab62538d69710d6ae2cc8b4afa308699651cebc87385e9aa3526e86eaca2cabe932b58628d30bf95f31c18e73afa1ce558649fe568648b10cb3a4778d32742fe65c42da731cc58ff2f42ae4e829d691125e9aa3160af22cd506657f5a4ac9560c27f8558d51fe2f4993742ac778cc8ef17a6a8c70ef62c374509feb6a6608b2e4be85697d1d22f4264d331c34c7f9922d26b439d7d06d5b42cc488ac97d264448be8895a4bd3542ac4d84d9aa2d22144c9fe6e9f6a3836ac797319d16b0d566463c73afa31e7f986d185389b0dd6643557d17215e2145686e97a354ff3ec6bc6bc734ea8b76d58f1971962bc0d563d972f45dcc7b3a39d7d0af17a2fa27cce8be97acb96b3fd330eb5e55908b0739775f4ab9911992fa3bc7fad2998b4858af22b2be94e6c42dc699f62fac38cc8ff0bbb3a39d7d5ad470ff17a3165f466c5f4ab172d883559b5ed6b0b917d3541fcb48374c91b42a4ad17a7f9f60ff2f57959543))
(br 180
(br 158
(k 8 15 0x458b755cd8839da33323626a871db1070dbf68d9d5f55f0378c2abe538354952e2698a717a2e26a90a08b39c6d1c714e35a14eb89aaaf8ab029cc757c9d0af2be5cb6a1de09d1aaceabe0da57afa2fe31e13aceabe15f08533c4e916abb16b5855d5f0254a539c1d2ac95e12a42c528e913a2cc53abe2d655c29d5f34cc70e73165582f429cc716639d5f1de18f57cac93e6a9f60ef31eb586a8738ccaae778354354e76658f18f33abeab231e0f55f46593a1262dc648a51a3306738bdad619660dc30d79cebe98e0f527c2e42f4a72bc2bce70a731cd557d33)
(br 178
(k 9 16 0xc222cc5061aa63122c4648c553cd3064b62112309aa2be35a37abc831269b2ea798714f64c6b4738c55ad5314f2f21a6b585caaec58c58831ad57c53da50cf54cc59932fe57cac94731c559ce34a0930e730c588c953caf8da69afa56837a698e719ea98a7b16468568ab08d3fc63854cc3354beb3a1061d619e27cd31863295f16b2b2324af82c8459961d653b6a638ab06199e7f830cb30ef26c5385395e2d6a98ceabe6a82ac6aa9e37e5e553187045aa6b5b3ac583bcd30cf3fc3ec5ac39d930cf14ec5a9e1b4c718b1a6a1814ea798b286449aa17f53c6aabe28632663c64a9eac8c78698e719e5e5b718f19e14e7fb1657d535f4bd14f0a78da2a4ac9475f425457cbd16b6b415e5394f18a57dc314f18a2bcafafa29ec59aa03f8a72bca39f614ec3811ade887116a1851caf31642ad657c5ad590579f69f9fe12a2f465c316be94e10aceb0e0598a917a538c33fc62d1f5ac214ea85ad7d08898ad88559b53166bd896f54f54cdd)
(br 182
(k 7 11 0x5ec3ec1deaca66332bca96332675331995e54b14b2e439c9f9aa2f2ababe2b2a18be9990dd1aa324558b906797abc94e0da35a63cd515f35a63d9918f33abe8649fe998e18c70d53fc6fd9917b37abe9f6a3834c32ccf2147382f4eb1a65385c97918e088b2e5e5bd6dcaf98608d114548c90c92f46c48f9a63bd892ae17d57c7798f39c3bd931b41a68f8c711f32c6b58f1fe3267790a0ce91165cc79fe0d33251f1ce3bdbd4cd53)
(k 9 16 0x1aa2a6d891134a36a664a582b58b1333554f07154c468e198b1b5332a38738c497a1b931244839d892b53354db118f22217ab5af2de8c486a85ac629aad68a38a38b598954dad2b269bd25e49d1532e22a6a58a9a8e5642a646856b1256599055133234d5133047d534ccd30d68bd54cb89592962d6ab9aa1a6af8354998d354d8b2742a64eaf2ce842cc18de96b65c67baa6f43756b13a4444457916b2f46594e1fe39c6598f2be61837a889fe18f224bd1ce32c17a3ac658e763c9f0d3196624ceabe30e65c6f4bd31e77a66a9860c57a8628631ecb8a198f39c0bd65d532becea6632e39cfb56465cc58c4b7a274c2b1e1d6354ff18f06ab2e5e8c793a778b3abe19d57d7f4cc2b434c9d5e465c5fcceabe7da961aa1b43bce713a57c674c086f4dd13a7a8648cf089354bd0dd1a66594e1722c45e853992275790cb0ab0ef31ce71a632e5fcde9ba159674739aa19739cc083557f63c6d19d17a3d4c093a9983559d302172739f6a38ea839d6b6e45ac3749d6046243742c4b893a1a6b59ea2e2c084f8c9b021aa538c58831bd5accf0d52bc6258f2f40af2ac62ab2069956c499354c326a998e18e2ad6b0872e4e705e8d295a6387593a2ad1165c54c64cafb021b96d4af9ea63c16edf84e9ba8882e2c5b72312c298f39c56430a73a22073b021ea2f5bd62439d9354d974cc31c2ac569ce42c1b46e9620e7694b90ab0c70c52ace71871cec098f0c73d5530e71ea6a8678b58e70d364c54cc931c39c9995631e6a97a18f1a65e86a8d33d4156a990b1626593aa38de888b4a2a434c73873952324bd0d32757953d7d))))
(br 144
(k 8 13 0x296c2899aa62967685e433c2b5570c71fe659da1fe2ac2aced0cb274264d5675855641fec38c9a9650ca38a9ad616b61c6654b2a6af89f1963bc63caf19e0a165c4ccaf1cecca8633aa9854d332f2c986eae62f4ce8dbb2e32ced0ed33ae68c299d18f65d3305cccb69432ec4b7a39d7952d595f406e9426742e48566439c2ac73a96be85dcab8e752cb998e27e7fab217f32cab8e71ab16b31d3f055ce752cb957c33c664b58a5b3a998ce8678ff52dab03fd336742ce9984cca15f59967c0e763c9f23e1967fb261ce0ca5387393e2be638458c70a720c3255f33c34cb955d535b433cab85c867af62f67697d5e4b5834d790ff3245c8d561c0cf6f4d30c92f26186c5892b22bebc8af98e768739915ac32c3241b4cb3fc4f95f61d530fb0c73b45656b4fd65)
(br 192
(k 9 15 0x6b4234ed2e414b6749d6a43fc5c85e98e2d655c675e92743fca98b90cb274ed3a42aece8ceaa68a8b385ac7d8ed2e62e55f51c192998c30c91d276867ad6a9854818e6999218331ce95ac274b953d7d053a660b36646653f17f5e43b4c91a53124fcbc9fe1ce34c1da48a963ac99972af8b8aae1da6e48589910b35a39cb90c735abc839cb921614b2be4c84695f1ce1ceab972dfb3234e192d69791ce558af8df91a37e5885eaf27f8b5afaa38beb3e65a66cc8c4b1e15685875966085b323698e18f5f4bd1332d60ff4cc59b32156c79520852a41967f86e94e3bc6d07f8ef4cd711332f4214ed3244cc39d8f067b76b590b1663b4b904cb320c96f4bd152bcaa6b68c48b58cf15a5e4768bd8dc9912e42e5ad62c2b42b5ad0d395abc8bcada0a96d4bd31c2f4548dd0c59da14ec98fb2f2322b59921da5c9fe0c898b3fc639926a57d51c70c3ac1d6b89da2f2d69722e222251c648ed0dade8bcb5a36a5e98e1520a931d890bd069ad61dac998e6484a972bea9e05ebdac480dac486397a4cafa0638ef19ebe98f1fec4866d8932231cbead6548538769de14630e759fe17a28cab19131c2ac51851ad6312758ef19e0da2f4d316b0550da5e9dabe99236a3b45eaf22f231e61dbd1796b46257d1da5caa6b2818e2fad48b95954718955d3d)
(k 9 14 0x6c44cd992f62f55f2d62d629654d7906655f31c57c568bca66a98d515315f52c4cd572759d057ccca66a985e96b51c61cbda9ebe80c9355330619d263abe33eb5a7ab8835547099956324be8998cea8e6a97952c2d66aaae15211152d5f2ae1922a44ca8e638bc8c297155c5f4bcb3264c5e4c2ad637231e2ace718e33e698cb21d990d51a6c48698cb5e457cc94cd535b42e65edcd0d35e40e2638bc93a1aa2643896b354639422ae4eb9a5e8266265851335c4d51b517a1325cd852e263a7a10e0d563d3d13d275990b933235431ccc95a275a51930853541aa2e4fb2d619321c3747389f115336645c45e4ad31c0d32b5531e916b326999cd3544cb0ab6850c7d866d4353d7b2f22f21f6bdb560e75e45eb3e2863ed9906aa9e1cebcb260951a68886997a32c186c78af354374c48cc8658af2f46eb2673a66beab21571436242f42f557564d509109f19e51d7b5f4374488678b59865e55719b28c122c38a764d5315715a5f4b90ab94f2a45e93f31d65))))))
(br 123
(k 9 17 0x14f08f2a42bc2faba8326b4aa628ebaada102569522b22e4a9922738ba93a6282ca5fc99245451f4548b991a21416d5a4a916d2641655f4a90fa20575122628b985d51f3149d0a7aa6156ac8b4afa2a64f95a1692ea629626985c95317d2ea2e54f282678b48b4ab20ad5a4aca9e28a2e2514b4899adacf88f98153d531872a614e61d450bea8aa781e4ad0dab48a95943fc6053313204cd691fc4796d32d531810ad2e22e25155332d4f13322a485591790bea8aa78a9594eb056a9e6799232a2663fcb2a8630ea294b04a84d9521f25d5455954f16d0a2acac38b294553c2a4a282ea4e94532c73a66b4a8e19666433a658b1065aca5b49951427e196b49fe594a95043128f83fc4c94e648458811560811fc1fcc493ac78b296d23e548c382e6ce93aa29fe152a799614f30e8a8ac969634b2981314514cf54cdd04e9922b41b44e8c92c4324b28f92bc33c9102448b1f2b68a0987594b9039cb10e72fa5c84aaca2749108f08f53ccb0a7933564a08a3965192a295eb48a98a98baaca30aac85a56528a2057d0baad2b8a9e29e0b2ad245a8e13e326a7aa6c3a2a02fac799d5a5472ce15633a57ab2998b49450af50ca70a994761d65484d5)
(br 117
(br 162
(k 8 17 0x604d353c16ea79922da3fccb06398f4cc2c46985898e39d4f14eb482b54f33c162325791daab85d4b102ce908f2768a92b414f2d265952132619ba132214769752e40ed2f23c96730e214ff09913631d7f1671364784849918e9f84c88509518e56a9e15a22c484ed33c1f43fdd313629e6795264aca1521ea67451cc19bab48b4ada1793b42c4f519e2da5d4dd0d5aeab9ace1621a654854972b2a8209917d09f63c29cc39fe5485a4b99164c8c99523265b48571427da71d25884089f29e13e76829c768f27f95a6581e422c991d23b4cb30c5c853cb11672e6748b931c10a3560fec38c9a8e659fe53cc918b1923b4ce99e0c90ad172768648ed62ccf55d53)
(br 144
(k 8 15 0x5b42e41a6bfafa0c7604c4adaa597517d04e996324ed09f3742b4c7069a965e8bf8998beaf2a197219e31d3f56418e2be679fe2e56519533a30e6757d0b10d319617a63a662d23e473b0e0d6abe62cbd5e5750b90cb3243fcbe8baabe5e8ed5c439c39cb956419e13229cc72f430e658c73b461c6399206f26414eba8ad19ebc972b2a8e0bc95a3b58d0dd1870bd5e5872ce2fabc95a5b4cb1a615a64b260be9161965383fada3b59304cccb64c64d7916d63cc38ed635c50c6876adac99652641da5e58d18d302b696569c1da5b4bcb26d880beb0e7f89d32c5f4d30a733cbd13330e648c38c337410a6056d18159432c6388f3246784cc509121a64cb1a76b121fe27c63d331322d2548b318630e594c90790a13245498e0ed1a6568a1152678408c78991da33eac93e17313265865b0e7f8204d333cbd67553)
(k 9 16 0x18eb68b69fea58ab8275a753d7105ccbc9fea19410c730ea7aca0e7282639650b898ea785c42e267aca5e8c3ada5c82f56530e7fa8e0ff29eb294b014e7c8c75c473a9ea3afa2e253c61d6d065a6633cc18539330c49bb4ccb2b0e60c6797153c14e33cb951d7d13f07f1a73256d1791923a59d14733227e6495a13f2f49d1332962e2a7afa638d38c317932ca396527e1baa09feaf831466462d7531c51d7d0698459ce628f554c5c85f5331866495a1fe2e48d0a99961ce33c648b9032d8754ca39fe458a79470cf65c6385f4c739d751470f55c4d30ff4fcbd14f0c7902538538cb2ca196c39fe504dd0a794117d37427c5f48b2c4504b909513e5e8204dd29cd303757d444c318a0aca6614e6255f15f14edf822cb151d7d1890c5266c684fafaa98cea825fcb988b30ea397918606294e50587296df9fe658bc8588ff4cc2a665986648bc8a089f16457c2c8af97f4cccb1ad53c53c22cb13d453c53d530c696232533644618a731c9d5a429c2f4628c957c13aaf85485e8dd27c6785e8ac9ba53a9611e27c2f5892caa19470b11920b89963251109f60432c5e94e4ea9ebe86b5750bd14f634ccab24f4b6827c952be12aa594f5f42dc5a54f16933d470a71692daa389f61c26433c6997528e19e34d4f2f5652e42746f4baa9e2ea1a6a585d54f33a4e96d27a3025a4a58a72f55f15f55c5e457d330c917a618618508ad2ea73a9eac86497518b34d6515f1711815d54f18b5942f4a751cc704f97a15f2f4a798e0d32f4c3061c53a9e5e88f0ac97a4f8a397265813ec789d30c34ca716613a658ac97a6e8a78564214b922cbd33c30ebe8a7b262d2c78b4853ce731ec98cf5645645a4b6b1eab98a13a53c32ca799e61cc954d15)))
(br 105
(br 144
(k 9 15 0x1712961993dad59895f419618e34a5cb02a5ada36abaabe594192638b297a11e32c0da5e95a2fa6e8ce9333254b16b17f52cb91652966aab22da172acaae01f65e9755fcb985eaee39d7d0bba6632e618b9ad66a89996d2f22faba98d2e55950c1aab48b48b49aace9810c38cbad66741aaceafeb482b46aae2afafa058ad26a8b49723b5850bd172bc82759d2fa2fa76856af2ac81966a93a33a2b4be98b4cc4cc559ba3662fab4b0e0af354568dd3165f56b1331595f45f56b3165e832cbd15a18b2f4b95e57507d18b3b4588c597a14e2dcad05ac5ac7d1da6484c97abe91e05f4c58f22644895a76834891152264bd31c5d419eb595a0995e45f56b09916b5d58b2f4b90b4ad66745e85a5875f4d5595470c987a97330231a605bf19eb58b597d5e4bbace17d5ad6d14716b5d4bb819ea395abc8b5ae2ab85ac67436992dc8ab84d8ceb72c38fb19d03c992dc97f5acad03624c8fa5c8c91aa1aa5fc3546357f0c38d51f4af19eb5afa7c8234a915abc82fe5389f2642fed28b3af262c4895a76acaa2818151ccbad615a21616d2b25eb2e4f9da0a92b259c9f09f1ba2b4548b11922e56d4cc19227c4d88709f17ccb0479967a94ecf8588bc8b59575ac6756562c9b0911364a8448449227697a2e42243c95a09b2b44185c57d09120cb397a618b58a28ed1452b47aaae1eab294e678b28c48264bd172b698d5649d31a5a44c8dd1522b2568d56740cf17c458cdace568b28acb1a5e8c49627685dc970b492ec484b8ad17227581061ad26748f1571575b4116b9b3a539923161aa604a29690c962d9d5f4192b48132a397abc8264be93e1362fa4f97a12227c1e49b11e568568c8992539dac9a3e1da09b324316ab98130eb285e5875f58957d53)
(br 138
(br 162
(k 8 12 0xe71812d2d68a93320578ae30ca92b429c33c6195a4a9920cf2545497212a5a42dc679526eaca19235ab589997959d7704ccb11527486495a355710beb262b4ce992c3829d935a4374324589655a57f19d2ca2d2c9aee29e17f2b4c90c9ad26aae21f629d730bfad22a45fcc95b439c5f58133a5cc06d324b4b5a2a5651692fa6749d5ad4704c84f8a91f45c85893abe8b595a2d216b2c4891692b45c8be9326a8b291f0a91624f8cf3740cb29d4f04e94e8f8cf32553)
(k 9 16 0x16b30ea98ac97130ea782ac549ba0995945d54f2b25eafa27e2bea58afa8e0a75ad5916b54c15947cc0aeaa7830ca7aa629eb586e85f4bd62453ca9952b285acc517aacb1a3684fd6b0fb0c92ea64d6b51c444aca962ea19b5c56b2b234e31a5d58b0ab2eabeacaa785c42f57d6045f56509f64c5ac618a763412e6044f97a29c2f4cf192bcaa65185b4a382a56d5f54b29e1713325d4d5354628c917a332548b914f5e44f589302beabe0ccafaa3ad61713545d57d11f2be15a73997664b396b56459c35a635a75c4624afada1deb58604ab30e6243bd715f42f43556d2f2ceaa69984693d1792b46e85c93a28e2bc5ac5ad9d32c1bb2f54f39c34accae614f2f5653542ca254cea8622232cbca960bd674a5abe3021962f4d50bd5dc73855987595470738a9314354b11752e2354d98b2b0e5e85e92a1026e864d1f2754f5f4185604355651812cabe95f53c9e888a96c58f48b5877b0e65867833d6b26cc9a9e0bd33c5e4e70cf2e45e49f22c2745c97905495a29e4e86d324a719f0b914e314ef17d13e1921ba6594e39d4f0e733c8705e8d22ac124950e70dd444870bd2742e57919261aa6b484289e8b91f4266af9472b254c564a9ad62ea5c54f2742a6438a7afa33a3e95229e51cac9532b44f410a9e92a12a30c5795a28e186a78afa220af57ca5b3a27eb98a7aa64e99213214f132578b487d2c4cb09916b5ccb294e0fa20417c5ac812ce5795a6a83a457a9e2b2b68ad0b5afa2fabc86057d2f2ba8ac971152b68fa0bba966582accb54c2fe9985fcbaa96bc93e53c9d3141475a4690a9ad615aa79523242b24a93213a618265652b22be564c68a7ad219251cb4aca348a585e58d214568604c6aca56499254b92f4c7))
(br 162
(br 84
(k 8 15 0x6d4852e410a5c93ac686841a58b11a5d45d5b407d0438fa7389d174b95f4568b58538be95e2d6618c897d1b45f4970b394e6795a0b10f55ac26c42d6b2eab2afa1652647aad60e2b28b5932d88b2aea2f25694e15a09b5f56b33c7d05f5531bd5acad14717d5ad7527419e4fd650ad2caab81f467afa2b5531932fa15a678b289d3e56b67426c218c319e10e23c47c971f20865947c94e11e604b599e3e8568da0cf5e4855b4c90b594f5c4a99410b4a8e326a984a84a8578faa3ad6be827c54cab9322ae5b93ace82e2a7a1654c29e85a8e15e33d6b04c96e2045049313e4e95a7488f8a395e1655f49f08111f0792bc9fa8e588ab9650af53c28e5dcaf32d6b17516553c26d6b08515e5399e15e2d619e57ace16b275570cf1e71b12ea678fab2828ebfad628ea79ea28e1ac594a715e33c872dcdd)
(br 78
(k 8 14 0xbfa665d5ad32a6746b59351c30ea3afa1751eab481923e57551d8153c326a385796e5f5770c3b5a28eb89952eeb987685a4cdb5a6357517916e0b70b75a4e96b4d08b49a13745e4ed5042ea3b5415dc3d57d59c2b419f5f5670d0971634d69472c4859ad0af31a7c9a15f54f07cafa66d75604266bfb3a2ceb9ad61772eaca8d0ad62ee3e5790779da18d66d6b5c55715713332c2ae7794e2d62f27aa9e1862e46b4ce99219325c53afa8f81e4810b12e25f4e927d53)
(k 9 18 0x76aca5d5ad352192bc8ba8bcb1a7c84c84f8b394f5aca99473a46d12a5e4b116b2a65944f45682c4ad16b4f4c72dab889e92a6482d664ae2056aa674b5a5c8a7827eb59652dc374a70b92bc99162324f96041812ca6eb521022645c9d25e40b5af2469720359ba29cb7264f90811790cf594a995a5b4c96c41d27685aca383e8892c56d3541672dc993743a45895a15328eb693d0812b4b96641a53a451cb911f08b51c5ad791534cc22d9d324ad0bb9f60579922b581326162bf8b95ad3d1471333256d0ad37569042d6b0c319ea99d20c0aa61ce5ccab8af5ace913d5a413e7493207d604f92c423e1b44a8ba90215e7c84f8f9264b1095169204ad37459ca98568748f95f455d995ac28eccada2d60cf2bc15e5f4b5986539f2b283686395a30c39c1b5652c4594be95eb49aa1ad5ac5ac2646956516b0859f2b28b29ce6a8b59d2be9751f4c680f951cb587c90b594d51f40772bcf9264428d08abad659442cf91756d0b69022e655ca798d3e4b291a1535f429e5cd0b302b59652b4b924409f19e29e23eb3a160ab96eb8b4a749792b410b5c4e90b595a1625ad995e416527cb1264ed0c31622bc2bc4f8a70af087594b13e42b48112a2fa30c32cb11572d2a38678b1196b5b326e83e8ba90b2e25684087d5f42b4952e454c264ce89515ab28b99870710952b5815ac2543693d5a4ba84a9650a72b4b48c09691b57d0a197f36210a12a36bb2b2b4a07715708164d1f19632a5795a17414e768da39a5e47690a1620da568fa0ad59432d6b4f42d629e56b02be9755c433ab297f2e655c5cd6b02acf53026747d5f4f932479)))
(br 180
(k 9 17 0xdd0a7b1a32c5c48f2da6645c4ad31c0851a4bd2e419d15a37565504ab82e46495a2e21165585ad711715945d541634bd1baa78d98a0a2257d4b62c67419285855aee30eb28b58e75c4374b151cb38a3a9628e2966596557c224b88ba838ae21752ac892f42b44a99e1925c45d058981314b28c909b2e22b4bd1b46ea9ebe84cc21d710a7ae261885b0e2546d0c50c515a4447aafa2342ac5f461ae25e8b597d65432ab89871875f5656f42ad6d1871566e85e9791ea3246e85eaface8625872e216514ea784ccbd3bd6b13e1cb5aca0825455afac48de33a4082f5bb18a0da3a4870bd3d51104a99d5acb899ec6aa60bd674c486a8a39536b454cac9472b4564a998b675e911f15f059664a98afb16ce8ceb5a5cd412f21ba2e2505470bf99351dad14162c282cc86eab251c5ad4f65c0c56b5995e46741162dd9d19d5ad710748d517acebba2be0c557d415fcc98cead661cbca8e53dad032cd5675591570bd3d589058b320b7504810d56b4624a9375b55d41892aeda9aa2aecc8b595f54c28ea9b3a0c551c6eaea1570b747d4f62d9505c54b444444cc94f50462cabad618a2e4314c717aac829c88b3e1972f42f461a221864fa3e26677865877b3eb587aa9ea9b1a31213e6642c45e99663830caf02eeacb3aaba661bf2ee624e1b3aaf8c4971159504a3b326a83ed5f0ceabea0b169e85e47aaa617a32451d8115347c2a4f57a42f43251f2221aa7a91214b5fc625531535ac32a2feb8987444bca86de8a98a98c3a8630e6ccceaee998a3ad61ba0da648449aa539960b73268f86e9962f423ec697918124c47cbaa162d6a38e650c604c48d51965382a5713d54f5f49d)
(k 8 10 0x14159caf9572dabb9472ca55c16e4e8bd2daaf8b58d996b2e25ea9e638634ab96d14f2e228ebc9f22dd572f4b915719d57c2d6c9a9e28e33cab96e63b4e2ca568f955cbd1915b46e8cfad6a3859d411a751d4b0c68c959431d4716e3d4bd18d274366b395ab88c8ad62d66ea9ec58b586dd73356af8b2b0e0c8a66d5ae22caa185fc4ccb3b0e6755f19ea587a8e715f61c558d88d98cf63417a6799331d65079d650f539db3302b58634ad1920e2b022f59f6a4266c09f23d57153d7d)))))
(br 99
(br 144
(k 7 12 0xabaca4fc5e82e6429621325684c94a0e2264bc9593fc55c9f2be568f22f25649d32c2b4c93b42f228eac94b28e5acaf8d2196ba91628e2ea5c95e2be564b5a7e5e9ce099ae25ad9d28a192565750f515713e32d9d5a46644e85796532432d6909d09d2bc655755657d0b4aca2d2ba8284c326627eb5ab25e8a59570ceab233a4c9754cc2ea4c9595ac274c92b4d5)
(br 162
(k 7 13 0x1f44e81f4853240da5885b46d26412a9e8992445acab8a75cc658f50589ea2cad24e85787d12a1b455c9d324d516909d0d89651b4b499226659c911991225f4b29326a95a0c92b45283c83cb321711e4ad32ced0c92a413e5684297533c7397202b4e75acc0a9e0e75ad752e616b6045ad9d04fb3aa08a08ce8e71915cd472b49e8a3afab48275412e6b38999ab16b39cb9aa6064b02a396b55ce9)
(k 9 15 0x14b02824e84eb52ce97d57c504a3ad6748af8bba8eab813a62cbd31a302be9d2a781cc57d3331457c4fd6b2fa3325f5472b4b68c485e56d2fa53cc505b15f5f4e91f4504595470be8b63d54f2ae0b63d54b14129651d792f4e717501cc445335f4c50a798a568c9847afa29e2faa39062e256853d7d2bc2bcb72f453d3f39c53cb88b89752fa1025f59d141634ad18d33a2e2be97a7483169e9751ea55c2cc17c91674244ab16451c5acf52e62a65cd912ae26629ccb0559eaa78d216b3d57d1573244cc13e9e94f30a5f4ce8b21712b2c6b2229e28ec88c8aa6ca8c697313d164cea8233a13e7d97b0ce95e9989988332d773a49d5a42f4a793f1162bd692e613aab857abe2d2a98be953624624b4aca3122be9e95e2bece97d5a42fab494f5d49fad62e617357ca9932cc84f4be8af2442e69e8912fa4e818a488d25e8308bd0d25ac4eb924fcba8920692f4910fb2665ad992842fad98c29562e6cc932ac8b28a715e23c508362b28da568b893a649aa165091564b492a2ea6582644795e5d5790bd17d17a4c8634991755b42657d5642657931408b264ba97a50853cafa662fa3e85a5472f40fa6285ea9e5793f2a41c423ca90bd02287d5d4a93141755acbd264b105788b1c454d790a795e4fc1024c9166295a0af22cba852ca994f5f467455ada594990870d216611656a7a1932b43ec1f599266508509223324cada1162bcba8489325e840899122beab26a9ce2d654c2e2578cb302a78a78af14b2b2302a7aea3e8b58d567547674c08fb5a4ab95929633aa98a9afa322322c095753c9d14f6345aca58ab8ceabe15eb4a8e07da7ec69955645acac9ad0439cec6a9e2e2275532b451cab8cc8ccae2ac8be97b2e21862bc9f57d3d3a515)))
(k 9 15 0x51ca781144a8a95f4dd05a45ad89374a92f414f5aca932c2d23886d2426480da1695d57153cde8deab27398abe8b499247814b29e51ca906d152649ba5585a54f296266558b49ba0fa7498a33d8b0a30654ba992c59ba32c5ac6281e5691d2484cb0a79d2484c95f49d0a78b897d13ab58cc836a8e2d65489996b5c4cb14f30c1f415ab5a9e679d217732c5a5650d4aca4c832cb49a1162548c30a93a44c8b3b32b58b497d242067916428a7132b29926ea8a13314f33c196b5a8a2fa62856992749722665a463d3d16953c63d6d0bd24230e5c969594644a7890aca648664815dc4cc27d87143594a2afa0c957ca78a793d2fab4ae20b96644cd5718757c61d6515719617ace8b294519d6d426c409922ca5c94eb4830e4085f5872f5692e2a7a8e2861673865c5570a75a5950912d2a785d5c91855b44f571171664be82e4bd13e55a66ac8998ce9850b333a5ead233aab871d3d33a7257114f32630a2f55762c116a398b61c61cac8489875946746f57155c2fed4851d871d4c994f5a5c31690b4aca5c5472be2e2a7afa2fa29eb49212caa28a19470b9515995acd5))))))))
(br 136
(br 114
(br 172
(br 204
(k 9 18 0x1950ef15322c678a997e195434c7294668334bb0a52dc538469562548109510d33430c6794a19a19ab18869aa17e355332ac1cc63d0d2dc294ca9412cc910adada6146395665ada6142346e8c76353321a31a54c0612345599631d3367432c32c5b9ba1764690d45c1966eb2a31aa08b599a08f2a66586596e28254cbf19a769420915d4d28c4b2a6749d039d3318618e54ced0ef21e39ca55b454d852ea60843cab02ea8799a374ab10d2bc599222541c28686eaea67410f32c3b4ef3858d2745b41564d89519a3085b48d114769820e719e19ec69da2d63e8a18c2aa68b8679471aaca85f8cb0c693a374c705d8fa0fa55832d6d234c68ed0b707d32c5d9ba73831ce716e75a660eb3345fc7f97532a1ce559ba3b541284490b72d63b419e538679561fe5bb3615a15aa58cd12a18e528c694b274c30ab1a63ac7f8ef2345b463856852c7d5b4ab056956c68639da0a53b50d39c674768b6a666d439c7f8ef077b3665876b5ec698554c3b46d446b1aa08f22a61964e8dd0910eb163614612b418f30c5b95a2344e995634e9)
(br 210
(k 8 17 0x568bd95a65cb9b7a675652ea61465cbd9852f2c6864c52cab5056d08b3265688f09b2dc7910a27e186c2856ada6085692230a4a8488690e71e4a53b418675856a825dccd18d2ee30cba99d2745dcc68c28c112a16ab29da186294609ba1de1ce608dd5b45946199ada87389990f674504ca8c319d244504e7182b6899899ada15acaa262da779aa15619d2d467899996a386385b54714157c375752dc57ce105db06274c316d2ea679d614e2dc5585599e2ec34cc30d332d170d31861977258d18353d0f09d0c731a34ced0d514ab68a3b3a77ade09d4ccbc8b99852f2674ad0bb8ab1831565689f96e6382bd43166678e882cea19122ce3c93a6181d22243c94b2d4c32358d063a6609d634a5986304dd0dd3c21411762dc7917e0b31563c99e568c31aa14e30cc15b4ff)
(br 96
(k 5 9 0x133322b69bd18518ebc8b68bcb7ab298ece9aa3fc624e8ada0892f4450d52d4bc8b799a37575)
(br 186
(k 8 14 0x16a10d1aa1895bcbd2241964493a10d10d35489125c906749d3a421ac48bd0ce93a2acc496d3548914a334610599ba16e2ac7f98e1ba7856f16d14f7250d0cd2da6a8624e4a1a0ff725850d399b6f42add13c2b6831df916b2666ab3a3094206396e33c33c5b8cb09364ce71562ddc12d50d0e898e7856d18d29431c5b8c337433c758a5334382bb8daa82382674c3274790668c49ba312b6b6a1fd36a6eb920558c3274dd1413541aa5bd6d2f466b820738c32d5c1392868354f6b821bac4b521730c352dc167491)
(k 9 17 0xb686e8669915b4c4b7a17372434e568f0ade2de6eb7a2deb6b2a04abc2639531bd725850d78bb8cb0ad4cc52ccf17c24c558a9996c985aa1e44843c7f9c21767784982888d0c3434678659da11a559125a8cd03354172418e73a6619e2dc4e96a22619e779da508922de15a7f844a1a1d215a2bc2f4ab2246684696a418659a315e31eca857ad65085594103fd53224749064e863855821d6f3ac2b4e754c31c176449867fa660c70924340e754ccb18e35e86b12154a10b538433c33d430c33fc5dcb187fb365ad5317b2eea5912e48504a104796a23cc33bc59cbf2d41fc5597a4484494a3341de2accb0ef31c73942a98448eb0ad14a678449ce063ad6738a199e50a1a0ab0bd15a619121864e83f8cf1332aca13fc0fe5e8ad13a74bf2308715790c3336366a0ba20ab504815796e452c5e5a32821fecdb921c9794ed05289d3bc5056f27e43c30cff05b8c796a2a97b7242ce7f8bda961ce18652c5d9fe2ad8f0ed4fc3fcdaa8214a30cc78778c72acd78619fea9bf24186e5a703495a0fe509fe1422b5c908d1ba2966393a22e1ce698c713f2dc7f85396b33d0d0e70b39d639c8f0ad14e2cc5d9fea9b6e2de2a6758a098e282186b7a1e19631c568ab0a123ce704589d14e618ab08d2d4504b30c32dc1c24e8a116e2b4c73fd331e421c186738d34344e8738bf1a6a9830c7f33a7f8a596616e50cb789f96f66c39c34c619dea9856d1732a186b59fe3463bc7fa961fe3ca5ed9736a36ab6985504830ab1da2f45987599a0a54346a49d30c6d05f9ce11e16eb79a62de638568bd0ad2d4598b715b2fc65cc73fd3317b0c317a1124e8b33fc44c698c35bc65461917434af2458d)))))
(br 178
(k 8 14 0x15a14e8698d1bd0b3ad66bd8d0cb1861a635e6190657db115f61d530c32d62c423445d0d1d11af434ad63543067a1aa780c350c8d2a6ce86756f2a6668ca8bd9ce54d6331ad89812ea57c9f94f435a92a40b197b434b7b626f4c6a8653c58c67486b1aa9830c7fbf60ed0abb9e8696d0c31da2b51f16d57db154c1528686c50d352a983b4b5674152869532b46a55b15355d8d19d0769d6868d89fe0ad33c7fb1a9f839d0d53d8922454c7f8a7a1a147694c7056b4aea832c698bb1662ac55cc30ab285530a11532b47698ed88a986385fc7f8cf5ed4728653c31d576943346b4a395a2ae868639561a61ceb1842b0ea9815633d475eca99fed88f20669b52c45a8f2ba8639472a643418eda8a7a1a0ed6d4868f2588412e69da5a854d6d153434c160579)
(k 9 15 0xe70ff61c9f9632ae19d4fc6749f86550d2a5a90c719639d9903ad0d0b7a1a56cb54fc6eb1221aa78ce8739890eb1a653cb14357957c57c3bc334699523a53f0e90ff624a7979332ad9575ac21a6b429c3acd68cd31c5cccf1a65886786593a3481e4c719673af20c71a64e8698699ba5882ccd88be5e84e8589d65b9d2045cb599e86b3234c5e8cd2a5470b5873abe66cc7852d770d30b729c6691751dd10d311732c32d331670ef2ac66986a98ad94b68461cadb2acc8c88c690f58c2be44a960cb2ce1deb1b622ce32d8d032d9b6342adb164c34c44ccb0cb266c9952a9b120cf50c39c7faa61961962ad470899962ad5328431aa994760432c52cc7065a969995728630c1fed883bc7fb2257cc754cc10738738c331c558bb8c33fd4b10d56c14eafaae136588b319a698d398e336618cb22631e55aa618e31ceb29c5686795618e598638e72dc2dc568cc942658678c73340e6589a618e33c658589a60d33ad9b2a6d3a8e3caf2b680408b13acdd2741aa658ef09d3acbd15337a0616c4bd61458c1a6b193a1af61d85634e903ad756f42a67599a17aca8559730d49deb5963634a90678ff0698cf58cab0d354c57ca9996c4ada0c68d32c49d142142274ed1dd10f0c4ad1a539a2a6de8d39f95b434c0ab31c679422956d10f1d61d6b98274d31563ada73357506656b0bf9ce19630d0f1de1de39cab69d630d3b32b787689d15a69c142739961965983bccb2ac6182d4ef34c1d6b791f33553634795e541)))
(br 102
(br 117
(k 9 15 0xf2324548a784fa964785d559152868a0ade2b214ea788691e1a723cc70a791e5f8316b2a8630e2e230cb29591653057553c2eaa7ab65bb0627e2faa782e54b2f22aea7ae25942cecc8baadea0850d592ca2caa7850d0d30c2eacc85cadea0b1e1da0835e45956950c2ca30d752f25654f0638b95c54b1593322b2cea82c199e30e162be8172cc8c75b4664d38bc9691820b93b4bcb324fafaa586643c653c932ae478bb2c4e8b1e674cd84357929cc38c395b2d4a793eba82d5754fc4fc53cc91725e56516f16f16f5a41da6399d17933a27d75664790c19da0d590227d992deba8bd2e407f2dec299d664595692da54a82af8060af21522666093e86ad22e444c3362bec39725385c9dacc83b59931d6d0a79791ec2be26d692b24f8b6971199564b9058ad2b78282cc89f1e457d3f31d850182a797943457d6f5a45caca0bd3920fcacac5b5a564b8829c9f282cc9723322146e8cc9624fd6f06b4588f6538d681e5792c42c4d6a6614eb282fdad2caa796e29e172588a733c6b444ca71872d4a78d481e5d15e4d686099b5a53327d0d0b108b5945cdad19d027ccb33a3c916a094f113162162cb8435696b53307b29c53d7131d7551c2e4ac8a915f61414e2e49f18f31657ced5b45f4c29860c329c29c0479625390ebc8478c730c7917e2e420466c9116d09991eb798b14b1a6ac8f208b4cc4e9870bf62cb927c664a09a92a58d1790e498d5e5711c92a45b4c297d0d3635590e117230d990bc93ec3a2a17a053ade99863b1617a32d5f0bd2fc8708732461c29d4f03c94e2f55f24c57c18b1e4c115f61ca70d330e5a8c5a8253c18f1e4cb1ad30ec999703c9965db4673ccd98b1cf65cc79871923625491e0d36142758d55d3327c63c29c4f847aae998479572fcc35a553)
(k 7 13 0x5f54b28e1472a68b86345faa633a092c693aac8c90beb322a6c69522965942a64e83caca177674a905793a3161525f84fadea9b1a8b8a39172a6c2854c2ee635532a454d5945d7d5a4d33845f451ca98c75b454c34d1363418d27d5318d2755915f141634be9652e4ed05a56550c34d8d29e152b495b1995642e261a9655858d7d2de34c8f16931a10229654afa34c9d0c316b53cc73840ab1f4cb1853325ad591922e4d5053dad102b49593750f))
(br 138
(br 119
(k 9 15 0x30430cb9044ad26a8a38b931456c2eaadad645c619aa5ac5d55b14750d6918b0e131635569132a9870af2ce85c54f14f5a4ab8b88da8bab3ab48a9332a395965429e658d35a4245592f26285a4c53842c431c91354053ad2a9b0a1c24a834ca92b2604c52d41aab88d49520a95a58158d69152b88b49796655306998a53c5c4b5564176cc8708d50a995262ad2a1ac6b899e23cb539ca99b117153cc38ccaf2a58fa2b21795657706593e26cb495968c5a4d530c588b598ea7863cbc96917f5c4c30e160d4b0c12e26045c5991995e416a698cb0c518e708664c53556954c9d5f4186a99591692d4e6b1a0c30b5ab26296f0314e9152698748a92e25a85d8508b530c61cbf09916a629c2a9832c69ab2314b96348d0ba8992ac2aca991a2f212228460ab210207d204d32645a4a585ac34cc3665532a4c518904c98a54d992c408a2045498a33cb916907d2c4488b5982189304890a315e304b93556d0548b194b5f48f17228e1726784caa6758ac9772d651ca998e2d218b2ac60860ab2186ba9122e4d506756951c51c55a861475a54b0ab061c2256b62cb5186b88b91325e55305ad8d16f6543057d2245c8614c12655934cbd)
(br 117
(k 8 12 0x172f18b534c9f08f08f27cc719eaf8639ce08f31e21e29c9d5f4639861ce63c564bab0657c30c45822cc73756505c4c361cba8dd0b917531cbd0b896e27c63cba9864eafaa785b423d6f1990dd254b2afa6182b56533d430ba9ad302594b697266433ae18ac9650bd5a4dd0ba93ac096d5bc57c27d5904f99d09f6b53316ab485d5691835c54f0dd59466464ada63a8e0b896a53c9f0d330c2742e46749d2fc2646184caf2698658a91322e49f2f42d432cbd0d317a5685e93a63830c4f85e56931d9d30a16a13a658c313e196638bf5f419629c6185c86530a5f91ac69c20bf196b68c798634c5954f065ad2c384f85a49f186be93a6e82664fad267413631cad0c330e6eaca2662e25e48b186b68999791335b432d871931796749d09d30cbf32553)
(k 9 16 0x2d62960b713ebea9e658679662fc5d82754f31c5942e455a961865dc13abea8656cac94f32c2746e94b31ce1026454aca3a56b062ae25b429c5c8b88b4b3a7496d5bcaf8384cb1465f86596b374384a985cacaa186357106158d5c4e11baac8675530dd1530813559d19d615692b205bad24e82756964d7505bc274d55a4a9b3a594e12daa3a2e6981a6999522bc30eb88549715a4b507d06d2bc0da6196aa78c10c58c55b5715e4cc98f5654b2ca069a8ecca662d46097931ebeae6332b59630d328e28e6097d56c176305593169f815e628ba9692a57d09537460a9e558614691693a454854b320b50bcad253c5a4ccab262afa368b49656745e4665590ad5c49fb1a38231a5f5991331326b452c5656b665750e0ab2b2851d990ad33257ad26e857d330ab3746086e9862d637460a8eb698e15f2da1a62bd690c78c732c2ecb317d1622b4d31822b25b4af52caba662d26642cc6753f57cad9572b2b585c4890c5912b4844ab25f4b50ab03684495615663ad23057d53cd504c98a34e6bcc71a72be0ce22cc50ce8b4afa5a9aa08719cbf2cc634568a798e0d58da5a8a7ad6be98616a23eb1869d1f0b56bc31d4f30e30ac791630a3c86156318e61c9732c31a65865afa31c1635f569314b69520b197d1168fad60795dcb19af31e2f2c39960bcb561aac791658d572ecaca66cc89916b2a42b4c35b421d710ad6745b5792ca152be8658a9087166c28ccb5a35abc8cc8b6b7a6b5712ca4685b49916d564dd3040b4b1ad485c48f3765ad7d3261335f56d67c1f4658bb9692da11e32d7d4cc385791868f8b68b68608b55f48f57cd354ce7)))
(br 96
(br 180
(k 9 15 0x2fa166224bd1330615d56551cc7196cb95b26661a86be865ada36811427d7d1e421432c9d164266a393f5d599166618ab0b32343c8b9829c692cc8513a86832c592f4dd3fc224cf033ab88112da8c2d6aea31414e5d4518ab16abe8da6a88d039b162bc518296ba912618658ba9462ea2965d57d30ccf2f417750ca99865e56d3bc59431430ca99795b435aa385aafa2ea8b8c32742a6b698523462cbe85a9172fa5aca3aea5e9de374d3032d0d18ea3861861a1aa98588a799e30c5a95a0d308933d0d1fe1526397a0b1312af8cf18618f126afa9e15f27c65ca7986ac87fa8629e32c13e3259308917a65a6617a17a648c36dc32e4f8999793258b54d7d14710d10d54c5e95f5e421aa38bc98f54c7f8a396e3243243fdbd2f421a3fd4731e18e7155f0d354c54cd699242a6634a20c54d3330d6d0ad1ba17d2b454d0d5e443424d5331657c67a9e21a2a6db9861362b46397d2d5651790ff4cc5e433c854342f54f10d3743129986b4cc98f51ccd9835e4266afa9e4e8be844a1a5a816ab8a9661aea758548a9b0a3543145889995222465854d852d4614628b52cc30c2b2639661666a92abe854dad17d2a60da10a1b45903698a54b320da54cbe8449aad68dd98f1bd54cabb0a998ac95330d6d02a5993fc2b6448a90548de2241b49f2ca186a78b523d7d1a52fa2fa30ca90ce952b28bc8a95b42965657d33a5b46931c614224a795917152d7d17d664ab2b431c6f4eaaa65f42da428ba9652a6122be8da2fa4ab5a15935a6e53314761c24454c951972b64fafa5d599374e7)
(k 9 15 0xa79473aca98ef08d39c37a5c90d1ed3b5c93523162b6c98cc8658e75ac3acc954c1927587599e0752e4e753d7d0759a9332beb3a0ddb7e66d330eb1cec4873af20694ed2e4999ce16675861992b886e8d39ce33d8308531213230d9905eaf2778779da2fa1dac98cb95731e5ac5ac99afa266c9b3235abc9ce1661a6bc85e84c9a7664549891b4c784285eaf230cc905bd333241b45eaf263dbd3ad530548a9af22f2264c7045b5a61c5fcaba66648df972758cc854cd3b32759ba087156699de0ed31e2ccbcb7e7386e85c9da16611a5e4b93acb751d6d075ada1a76b4ed1ba1d634e8699ebc8759da37431ce753c3ac264ed28e13253cdd21ad4839c7595a5f46e8d2a1ac48738479d62e42cd4756c6246157921aab81ba638ff6a4c4876a1a9f86981b442a1abc8be99205495ac49792da738569ea054b52be979192234ef0d310d1171d669af2132739890eb1ce5c9da0ff0855acc903697d6a499375535940c953ca38ad94729e30a5ace6ab219ebc97a15951c5654b1aa17752c61cb5a8e4eb3a30e2d63126d4c319ea78704b52f619ea7ab2be834d47186b69de0c30c33324c84cc990995ad473124fc32e998c32d6ac9fe34cdd0346ad98633d4b2ca2b6306c38538c490d2d53f05898e2f47f8638cb27d330e8a1abcabe2f233c61aae09f1fe999791331865eab217d31e374c30bc98f2145e99e1a9312be8dd067b0686abea782be6e9ad185564c394f0adb5a4357927c6a49994f2f25b4434b6b5a588b685e8ada1a5b57904f9a6998c3899a1a6eb361bab2a8e7581d111454b32b697d14f18b1473fcbe932624b684fc5ad472645489996b5b59917d17d3142cc6196b3743157130a0dd4cc8b96b2faccab25e46d39d75))
(br 180
(br 84
(k 9 16 0x5596313aa79435f450d6f14b3fc52cbb9ea658a59861fe2aca587fa82678296be8a593a186c69c27787f8b19331333147f99932c384b6862941634ab19e0c50a598ac6956619ce10d3844e85197a3d453c5d44d8ba90e21e45d6315e1066197a1fe2c6c68c32fa5683fd330cb45ca093a74854cc50c553c28253d6318d2bc18b2d4b34fc2dcc32b41b45d5415b430ca7a1a7398e15f29670870a8e5ac275410d2b289d1d22aca394105f49d18d3a56f2be2fd5317d3245ea2e1c21d2b594143c63421e568ca965434c508f89f634634c521a5b55314b1712b6a98b28d194336261c6196b54c1712d4a1b4619699a9662afa19609996558ccb1f41654347d2cc16550ca5a1a21a5988f89f11ea995a709ce16b16abe832c47aa6468be8b718e568b2a1e7a8c68c6a2e30c3e86294b1651f4ad89d0b599218d14661828d8729cc5061cc51b4b554d7d0ab18d13a7491a18a51c315535b452ca385ad8b186a985a9172d651cab15356cbd3bcd31531652b421c59831d651bb57d954340b534d4b2a6be8af8c715f2a6be93a08330c55d330658ad2755363416a53ccf31a54c434c363c2e22b95f18f18122ccb0cb5d46ecc710d2e254cd30c697d6045d8a38c334c9d2f4266a39412a6316de86dcafb0e34d7d05f4c72f5750cea824e86198f18f54c3fca989d5058d3a42be13aa9854d7d2f4cb0af85e98e11a27c31cbd54cb534cf517509d67452c196af85db16a98c3a9e2a661d330b529ebaafa26654d6d324eb)
(br 90
(k 8 14 0xe90ef17f266b882ac568c339d4f0e71771deb1aa6be83a4ad6340c68c55c4ff3841e45dcef3a49d0c54340ff1841867f8e27497a15f28e7497d21a17d5c417ea9b1a11a2b5850d51535f45c44eb1a18d54c2a646b0ace9d22ad171ea0ab54cce8558c7091354ad10230a1b57d1530813546746758b2b42ac224ad6342b61eacb8a1b5ea98bfa96beae204889311a628cb11e26c490ad13644a1a73818b54d7d11a0892758d5c451c62d531875f58514314345c2ac9f97d0b8b1aa1ad65dca38b88ab30a5f5532f4ef34c11e698cb54c7fb0a5f41e4be83cb0a56830ea991ac68a993a0f2408325ed1021a630e708c389998754cc91436f4baafa33a4682dc708a994b27c2667098631d7d274187266708ad1e430c4e912c6ae21fe2bebe85f49d54c2dc2ecb79961767f8274bb1a6be87f99e44828ca195f29e13e54d4b5f4c909f9d21d2ba98e5e829ccf434eb)
(k 9 17 0x5986916b0ab27cc95dcdf8d565547186177156998a752c32cceaa60f898d204590d2a09ba133374173635532cc51cab19607b0d2598a595628c6494e70828ea7aea29e51cabb2a2a65f4e108b32cef09998d1ad504b88a0b3a28e644acb2a7f88bafa748a985fd4732e62d75063ade2eebf9952be1972d6a195e7084f8af09f2be2fc1027089f375535f4199355470648c55acab2a61628b8c316b04f98a32d535f42a68b97d2f4ef08b96b1476b4ca9413a4bea26698a983855f1412dc778c32d617d19662aa66980cf93ea18b595e709a68b831429d592be266a59c23224cce92827f97609f5f4374ff15930c32cd517d13e16b5f4811fe708708e903857d57ca094332c6e9761770dd1aa7fa660e2619410d6a825acac9d22fa17d5d55f53cc7065a862966185f56b53cef17d055872d7f5f5432b655d6b2be69a1e16e28e296634634a732c57c57cd32cc4ccbb14f28e266a982a64f94ebe98e29e10d565831b754cc3384504698cb2c419957c9f1622dc66cc48af89997351c9f162ca94118609f31c654a098628232655d330bf08b4ccc3316a98266ccab25bb1a6e80d7a6665aa60e954c53971306639410b89412a665c8918e61b1a0c332c74afa5e8a18a189997aa99922e229e32cbc8c92f462d4107a996324164bd2c42c4c19860cca824094f14f0869ad6554718b5049f17d0b2588c914130cdd5d4eb)))
(k 9 16 0xa08bd2961412f4619de296be8282518779865e99e3d41475acbe855a9e628a5ada7385b98d16b28e55c30d4b28277851ce945c5b426657ccc98abe83e972434e70bbafa3245acbd3d4d31470afa9617a33a74a8e28e64b0e2960c757ca397a2fa64a660c72f4624cb0b2868d5f6257d32473a9e17d30639d4f30c53c5bd5f05eabe59ce9332a09d60ed04fc951d676972b299d0ef30e53c3c8649322543bc738a79d65483fd9334e1de3522deb5877b2669834ce939c324c99d6a987785c8e939c30e618e73ad4f5c57d0724759da1b52f476831dc91e45c9d20bd724a900e274bda5e854b3a435a95c42e5796145c4648e91770c95c416326657ce734c7595215257c34c3a477b82adb121d22a431d89189064b52ad9713ad4f0e95657d0296619122a4649de18616f32c2ecd518e878a38638cb52cff3a417752ca397d3bc3d5790d51562644897d564d309d0c928e7f8c498e50432c2f2ce98e5bd5f0c0abe53d7d091564eb2f452ca394f14f72452c5c9a60bb2443f8ab392674a11325c4490992e43c8ad99734d5913f624265791890698cb57ca93ad0d5d42a4c48b903d5892a427e738eb1e459c16b79c599a60eb66dcf2c6a98a9ab60c71d6a9aae4fce95c41a666d591ce19634c778eb19e39c179724d497739d0d0e9312b8a96032ce9564bd50575634b5))))))
(br 161
(br 178
(br 114
(br 96
(k 7 11 0x6d4515bd2c40cf5d4ff2a6674b69860c35b4cf0c319e76a8a34833d0d5ac19e5eaf215a2ea4d986348b6886b525d4b12a45c8c58ce9a53fc2bcdb91ace834ada1de76a8a15e5c8618ed225b90ff04d8e8b72d8886aea2c489057b623fc16286aea1fe39c3fc7596e0fe3fcab374a902ace719e1da7f912d2830cad0ad6e43fc75a1a4f46c56d2e5891530619722ac83024cff30c738ab1b41172f27f8b9694af05e856af2374ff5d559)
(br 106
(k 6 11 0x695593520ab5b5a5112da90d5d44a8b5b3aac8565a515716adc9721562d6dc9a56246e54518422a6958905ad9d5d432ab6b4aac8739450a08ef2ada52e434a738cf1fe4d85b96b19d5646a54534c91)
(k 9 15 0x564bc8b90b9634548488f9076b4a122c69721ba1a936e6cc86ae66bd8d2a58928a030cff21a6a58d28a5486e5453e42842d4489feac81e454a8abcb3a0699861e5b7145172bc85c8bd3e4514174bc9721453346e8ab3e41ce5cb124186741750d10d73412a41b122e58d0d31f63fd7708115615621a41b121567f9ba548634a107f9bac49451892e4515792bdb102c5890a15650d0a91a62e4bd01348f3e45149b172162bc848ab26681f43e485102548b10851f250879079564dd5d40f221ebab160eb2f6678bd8bd9863c9fe07f962b987583c9862cc33cbb16b34c6951433cd31bd45674675bd0e75d45158b17b2ea7f95216e2c4514d30d35d43fc738eb30cb90f69910c37458d0745a530d7517b0bcb4a675750b30af6958d33c6347059d4343ac698d28ff1361a5244b1975634c32e43a2c6aa6ac86997905147f9062bdb133c5e4c311210615e244d32e40ff5e4c30559722dcbc9a61fe58cab9452b2678f2dc82c63f98617b10f5d58b2ac2dc7585acab0813accf08791e2dcc35bc5bd533e42e42245c8b9a1ac685ccd78d30c7b5e7f8cd9af33d8d0679fe6e9521a61fe678c369411e172738cd9af2ea11ed29fe61824824baa0a93fd7509f9fed299e2a6156ba9a6488548348890f910d224c36e439c2a45599e19e152599fec68634ff1d62c67397218d2deb5953067912769a61563fcdd6c5892b40f715e694ad2eaac854cad5e463434ac498d2e46355933a0ad515791895d4610878f72b418d54c896242ccc798d1630ed695b908315e0fe2aea798f2b4768b6a8abc830d0d5d4b96c45fc19aa28205452d41cea28b719e56864d452ac2b4b95e416aceb525d42ea19e7699543463553564790b90b18a722e30d0d2a62d6322bb8b5b12b7b622d66458d0c32d6312b7aea172bc85e4d88ad2eac78b71755ad452a4cb)))
(br 180
(br 96
(k 8 14 0x1a633c53c12a6784a9a626c1765c89b45c538fb1712d4d53dc13e08526cb706930c5e89530c1e45d96e1922ad6b2bcfb19643c2bc2aca71af22c539832bcb79972d61971c425c3988b2ccbd30c30cfb3fc0ac976578cb45c2dcfb3dcdd10d09f54c5b8c599e2de27c324cf60c2ea7d87d96a7f85d45d4bd2de7f95330ceb0af0c50af3557d0be85db16698c588f1fe6787f9961172ac5a8fb14e30c30caf354bd14536e2bd3d15311717730c186648c8962b5864af247823c9f1622bc539aa2e4cd3bc25462d3d1b912abe85697d18ad684295235a0ff2d654895624dd034c8f62c51c33d7d54c7f85f51717553c7d9aa5e8ea9530dd2fa3685d57d1aa2d6a997aac8c58a28ff2fa6dcba9860ab2f4658c512a5a86a869b528b8fb17d0bd6b5792c4316a78fb5c4e7)
(br 106
(k 7 12 0x13d2bc4f4bb1ba33a1ee9e87b95a0b59de39c7bb82368a38c90205bd2b4f70f71929eae21de0933bc892f4b50b7017cef2f435a778a99173dc2e4e7514d30b719e30cbaa1e11716a738be8b532a7b97648819e58a1e225755d44599629c578a09451915acb89a617134cc33bc11734c618b3316449c217153c2de66cc9a9e659413dc1767b8ef0619deba9f66682bc2bcad6b4704d699a3361b46e98b5f415ad6b3a18b2ea2bcef2f515)
(k 9 14 0x29e43ca708695e314cf01bd9719e699ea3fc5ac7f9ba061ad651cd30dd334fb0a99a62e45d87a8c51526787099215e6e9ee2ea54cb7847afa5e80b25597a5a9a628e5c85a8b93845d4b78b7b3a2d6a29530e0ad6c599a1755f4c53bc1ec2e462b9614f62cbcaa62ea6187f8648baaf2678ba986c19d621a3dc334ab0a95147f83dc5dc54a8a698ff3d40fac48dd19d5142a42ac325451766e90a0ab3751517112a314b5057b3a2146299a70862c9fb0631419a8689fb06ba8428bd3fceb0254bb2a45a85597a16218b254b51722f4d318a7396e1ba4347f8e70d33ac64c2ac7398ac99a61ea10a708c99ba5785a98a559450c56f45f46e90d2bd9b0dd192335916c42ee5a8c50dd2a45c9ee10a384335b7085374334b896a3366bc698a98d36dcb18d796f0e76dcf72a438428e708b59de668868ff1926e86996a57869869b6e1ceb197ace82246486d2d4454bd0458b59a67a8c91170e753cf716b58ca962420451cbb8668bd45c66d6b5f40ef34d7d0a917a7395619a2f4b90a93741ce7b85a9732f6759fe0f72a47596b0dd3350d5d4cb067aa643c5dcb5a8a2ac34c196a99ee081192a28b5ade7d832ca917a2bcff37433c5ad4515e5f4c585b86199b2bd6b2fa3345ad4534c34cb50b715e5d9f63fc6745586686b56b34d4517616b32c678ff2a50f0cf054b3a254b896a0cf2e45f47f952c685a8da5142bc4999a7b9c20c32a45d86e86e952176628548b532cf70ab0955f42e4869522e23265f4b554c16e5f4a91792e54534ce70b50fb21e5bc2dd3f0e727d830699ce618c19591925f4cf0a78cf62c1a66798aa9865462ade434a9a8e1523ec6186296a16a3ecc90bd5e4ff3acad)))
(br 138
(k 8 12 0x352d681f4a90f73124aafa6746746599a35a122408bd354304fb0d88f7624182be829cc1156c49f605e96e2bc2bcc33ec879921453ec16e7db123dca937428a6784c92a7b98b17a5b8d4ade2deba8a2819245a8a17a5c98619a6acba85c9752f4cf63c372b7a8e0c95bcc78d8afa2fabc8c5b5ea99d60cb5f41322f24088f047956549a61026797a17d34c6783e96d32cb905c96f5d42a59d3343345e46697a19a1565e8b90b951c2f55934cc10810da312674bd0c30c32bc2bcab2440896a42659d2f4c1354ef)
(br 162
(k 9 15 0x779a63dd770853fcb584a8b517532a1a67d9521d619a7787d87d90a6e8b5304694869dac887689e87d99a1de142c88d5b6a76982b88549d519d152608cd0609fe1ba7d8d31ee868255d55f41fe869da0853b45f46d19ad6b62064b3a4a839cf4afa608162739820d5982be9a61626787a8cf0d5afa0cf2b59d3acc90ad33a70823cef17519e7599a548d283fc73b5670d915b4356c89da0e75b476b4a609bd5c5791d52e20b5324ba8851aaec86695216d37ab88b89de37a5f4a9304b906c50d2145a8b69aa15a3acad0fa1a676869a1a5c4790eb0ef0ff3ac7bb62368b53241026a9222fa1de3ad6d1ba0da0d35dc3bccf1feb89da1fe0832843fc6d3750d1711da1d6869721ba3b473932608316d59a537a5b4c15e5b90a908538406d384a904c8fa0b72ea5ad0d214b934c3dc2d6698b72443dcbb3545e4d887b9b113237216e1cd1b4996c4d30d29226a9755f4b50429d616e7b8d31aa6486a845cbb3dc2eca31520bb93f12a27e5496e2ecb590a699ba2de2144996b05f4ef1bad89795d49f841867aea175214eb27e10a5e4f72dc2e44885d9ee5c4d5334f916f31a304678f707c99a19e548be8cd1626982d66695265854866afa608608cd324ef06796a0da16a9e84d8cea7a5499216226c5e4cf2a630ccd1790cd2fa67867b1e19e5b8ff0b519e2c4c3304eb04c8699523e4b517d16b4f4c139c1e439c9919e0816c445cbc982698cd0428f26c413e10ad68da1fe86982649da07c9a64884c8853dc244b50990739324a9820f73e4cd355a9)
(k 9 16 0x10d2b41d686b3a366316ce8ab0921de388ceab2d48b91c11f238217d39c6a9f256839c6a9f2ce97131a17134c5f4ab0ab39c7f8448f93126a8b89d65e819e0fe5b8cb434624ff37415a5f4869962ec5c8cf0ff374e708b85a9ce5599d0b5855afa778559ce5e81de5eafac68ad0ab434434559ba6987f861a1a0cb2f5b30bd19226cad067b66c686496f18f4359d073b126e8374fb29ebe9d6548758ab21a35408b8cf2a48f3bc3247d8c33ac6ab522825ac19d5dcbe9de30630cbe9d64782dea38c318f53ceb43416a185e12e233a489aa1a61f66e9567c82e26cceb3e4779722d60b5354f72fa1ee16e7d9ba0fb434eb156ac9793342fa758bd9aa0ff1861f6beb626e8b505eafa62c86a9e086b626e8ff1deb582a57d05f4b139c7f8ef1d65e875a1a22e17a6a8a78c35f45d99745c3ed8f43473839ca93fc1fee08a90ed9fe8697b5acdd624434b90ef03bcd310f2ee73afa17d3bd6f0cf3fcbd17d3ac192778eb3342fa2d46d07d93221e7397a6a83fceb435a907f8eb2f41ce5e8eb5f45ac1f65acff0fb354bd375590cd0eb3fc66c39cff2f57930575)))))
(br 172
(br 115
(br 120
(k 9 15 0x5e4ce9ca19d30c558b518953c33cd599665b1e678c32d218668d211d62d5bd2f4cc8a7862a2e5ac624b51328685a85795a2ac6fc2b4c504a95a2644697219d2645597a698166754ad124878a11326185e99e1420e51fcad07f21a5c8bc96a11a2f26fca795a1ca665332ac33c6984392e2d43f97a0c78cf5dc569ca5e4699633b4cb63421e5e4e504c9da2ee2f2699632b4b4983635a50c18b4afe1a630c65b3a17a694c16dc4342b4e5182d18a09323fcbf99615a304c50ef34c34caf156c98394cb15a2ae266c99aa22eba8d285eb2660b1e2ee5ac8b86a8cb1822659366415ac78d516b0c131ac799615a33c4cccb1aacca1e0768ab2144846193325c5d47296a65839533354394ba9820990fa30ccb0993542ee63d331325acc1664a15b431eb9887ac65a4b58266d29b76444cd8f02accb1822cd33186ccaee16a30c0b525458ccb97ace9915a4ab82b5416657f16960c1bf34cad16a33c0c2568c31322f45a996c6a7a0e9095304b319e15a1a35d458d690af634bd242182cc9862661822d4b33545a42d58d0c6a6633a2d5a358c2844c982346ba863c60a66cc9960991aace8bf95a19353cbc9332ac2b44c9821322b4ed34d7d)
(br 144
(k 8 15 0x3ada7634b696b2c6c68f716a664b685aaea8698a2da0c55b5991ba03c9d6628315752ec2ea5087698a2658d0e530c69a1a5b8c68d354c3262a65e8b92657d0a11a61755b4b9175099654618b88c7ada5fc4c9da31a2ed6b43453c6358f54c58cc985d82ad7f34cbd0d32e44ccdd5f4cb0c7ada19e3b44ccab0ba96a0a5b1e47a661632aced17514b2d49932c1af4cca13757d099b325e4be97254cc103758f4cc5d44c8c10bb98f1562ccaf05db1e4f8699de99afa32660cc799753c66434c5db2eb582ec2ec9115e264264ba96a868ba9ba18f4cd7d654d5)
(k 9 16 0x998429631665c87d9aa29e3722eeeaa66172354af09537432c5685589f15a2bc451b44ccc55f435460cbba6630d6d1a31333fc5ac45c114b32b59904cc8b94f3464784cd4b2ad7d0ff5b45b4d51b4332be8599326e8b58b30ab16632c619fe047b1e6bcbb8ce9129986ea9e35660c748cf68c374d1932be97aba82e2628bd0ceb6a5b4d50784e095a2ac699f20cb2acbd2e2be8990a61fc5f571156628629862c63ac6599e34c5e8ca8fb1965c4598cb9562d6699aa8683fcbd06d58f06d68d710e09b552c36a44aee3a4bd5f4c15d418aba97d0d517519e5d85d98a1635c4cb0c52ccf70d4aea4f4c6864571197434c6b8613d099a7ab88559715d464d6d355b51970d1a8ebf8618ab5dc5fd9b19b3265dcb1b5ebe8db8c554cd305997a15e326998c55f40da3157d1aad28be8be97a5b5750b8afa0ab224658449665eb3a15e5f53d305692d42c60ab0af35463c354af18f305770c7aeec49834cd990305991aabb97355d3d13f3261aa4cd77099983196c9b1e07faee1122ec2b4c3196c781962258f1145dcb3305336641226a835533186cc85c982abada1862c65c8bd10d3326982d442a1a156508c99770a15b4b5aa621e2f2db8b6a665c99613616e4887f17934c30d9907f17953ccb15e10616320c63d33664ab0cd9915acc18d78af322bba1a0891335dcc30c35ac2e5793fc53cc98a154cad6340b72b42b4b90ad122609861223042cc266e48ab0ab0891b4b509715e2dc2acb524463cbd182daada2b4d50284cb0fb1565acd55b46082da558d52244cc354896747b85c98d32cad0cb1fe6eb3229e32c6186188a1b368d631836542d65998f5cc2d47d94f52c68cb598f66d0d5d4e5)))
(br 185
(k 8 13 0x32a19e54d9f15e1565a4ba84f97567d9719713e5d57f0caad25d56b0332a0afea38c79862665d4b6b1e5c8baa1a4f8bc8bc9413c48699e169655533ac2ee5b91713e13e2ea332a096e16627d175fc2d26a84f5413c41e2a0aea1aaca97933c33d533dc16d0dd1c2558d56645fd7d29c60c085182559ba3f96e1990bb434dd0c93ac7088a861aea6a8d327c0bb3046685b9ca5582ecdd1a618672a1a579f60e91962fa708e51e28b85d4b75ac2d632ce110d1aa728f130c10d654c33ac0af394b4a1a2d26a86550d5d45d56b05ea2e332cd85d56b624f10745753c57933d0f0f706e9865ac27cb5b320be9866e8cb2f42b4cf05e9863dcd5304199186608cf17acb9d61971753dcce9953743546796a2822d4618bd3ac5b45b4bd305690c319633c2f66792a17d1865acceb7a2f2352b5aea5e9e217b33c16667aea2dc2ce56856aea2dcc305395e266654b59666a8ce8dd16b5b4bc86e96d694c1394ff)
(br 171
(k 8 16 0x6645d85db1a868c6aa63327882d2a993e2d259cbd97908b1ca304ccb1e05ab1e86aea6785fd472dc54c2e49f0c531e32e7899e619d606a91e69860975072aee868608bb354b70cd1822fe69a2e2ea6342ec479aa6183365ba1a579f61963121ca5c8634e11ca698659761ca618f145c354618ba99945cbc8c49170cb97a619e221acd99e878788bcaa6191336b6868cc32965dc679a730d7919b51c30d173c42ea5c8709323146684f982cc8698ba97730c654ba99e6a8c6aa64785dcbcaa60bd634618bb8c33349e8634509862f2678618cd97abab3a78bb214616954ccb0cf2a6608a9b3218667433467ada634f12945dcb49791330c145ca9868d995dcb92ecef)
(br 101
(k 9 17 0x31a6648b87fad222eba85e4355415d4cca8e1562ea14151d6931a2ecef0f13325a46a84cd692dc5a4cf10d634f70d51753042ea5e9e27faee36e1a664ccf99b1776bd8d54c1e2b4821a709a6334908879e210f38478b3221e72b1a19b5dd755ac69c1aa7b8ab5dc2d26357733d63013a5ad8d2f4635993c45ec694ccaee2bcf119a3944b8ab0b51461e27299e2a65db1a2fa2f23122d58d33c998bb07f99963499b3aa59de1e21792f46099e3743fc1f43c4bd33c5ac67b3231abe94714b4cc5d9deba82fa779823342e4e545c13a394cc861af636630c5daea4b833cc317623c4386793e13ea38df9fe418679b313e2ea1ca678a71b323cc352ceb02bc72b1a5d4cf0cf5f45d59502f5750f1394cf18d665410869ca3865ed990cf5d5170ab1672e5330dd17533c6a9762ea5ec4cc52ac62ce58cbd8a53744cc52872af2a59861ca2f21ca73db55d45b5991ba674ca87899919f394374779791c367433d6766d8d5ad0f63c14b099b32bdada2a62a6428e916b2b43bc1e4ad2ac54c8b8e90af2b476972c682b4a9b1abc9ca1822a62fa609de2e2304f70ff2a67587590ab484ccb69ca2daa985c8ab6646657d19517a1a6266729566a85ad993051502d2608c618d6f4b491e21eb18d32f4868b698d0634c363d0f39417f635411774cd9917b21e16343c214568b939469b1a21eb4860887b1a31aceb322f615ac69feb59e232a15616ecd8a78a71da6783bcf10ad394764eb30d8d17954c51c618c9aa6bea42dc84194b21e21a2e4a517511e7587897910f10f1e2c682b5673ad8f0be8c78ed634f118f4345c4d50d52f2d3af617963c67cd7af653d7533c2fe66d752da5f453c4b852b36bda8e1a75e4c78d78d33ac19eb39eea9859d0d2fa2faba8cc98d10f186be90d5ec34cd7aa68b859c13a304bd5e4bd8bdb327882f287af6182cd8a599b5fd753fdab)
(br 94
(k 9 14 0x9b634a33c4748e516d2ea5f4c10cf312bea2a6345f5750c10c15d4d50a331a0c13c57b051a1eb185d4c691ea598611517d3c45acc1354ab06099a54cbb3bc5b4678304304f133c7285599e3bc1fcdd1d2608304d52d443c609ca61aea057af62d5752d63b4a33c4296619ca3758d3fc35430cff21a2ecdd04c9ba454d55d42faba99a030c5d8b76f4d55d4e50559cac685f4dd1ca909f60ff19eba8b70f13a42f63c5bd07499e3358d1d131250575153394631751ca5d830c52cff0c33c5752a65b4c10cf4fceb1530ef24464c15e58ccf0a59af33cef19ac6877833cb59dec69a631a759e20489aa778869d6112244e50fb1de19b394ff0993746bceb0ef0ef34c7f85a9aa18675afa6087282acef3545ac61a9666c28daf6f4868b533c698619d678aea32658c33d8d0eb5d42d67d9a62f218d33d6b43d210ab1fe1de6190f1f611e354cd0c1175087ad65dd8d3c4cf1471415dc63487ad645c354fb0ef54cd31533ac16b3fcc1375696740cf1a6354ef5f43bd951d61aa3fc3bc60ccb986d79893fc3bc7586ab46374c4afa2f21867d8d366cc107f8ef1a62ecd519b3121fe6a98248aea048986728d319ac685043a4eb33c166679fe3bc304a596323cbd84783fb1e305753bc11eba98d3fc5f47f867b1a1823367faeacb8cb9d619e5298634cf10479f62fa6787884c9d634d0f485ab)
(k 9 15 0x618b516d354254c13c4454e10baa1a166789ca19a2fa5b4c10b5182ba85d4b6867a964cc8b5f4c117d14b23cb59aa3321aaba8cc99a19ac683798d43c664be93352ca330c1755acd50cf1755b4c10c1394ab05f4cd17d33ca316d0cf5f4c12a65d9de19e2d40ef35465cdd664c1050459aea3c4cf394ff0dd1aa1aa72872872956324394d50e5304b70ab3341ba8a92103057d3bccd30cfb06e96e324608869992ea13e3e57d1893c4a099e0ccaea608679ca7f86685ca423c4cc8bd99930452c678dd1723c47f86ea1aba98635ea99d616b10d1025f46e99a304fb0cf1860ad30c67a1a354e51973c41826e86785688916b304c316b1866a9ca2ee2d42b4c33c4ff0bb0c133c2d26e9921ba668568cd38433c5b9ca2ee66ca385db066a9ee2ee0b75dce528e17743455a2e5ac5acf134c192698bb99a2ee3c47f8ab3042967f9470c3282bb96b354ef0e121a17d2543559908d484869e23742ac6a8284d52cc869ca04799a6184f97219a324f11891ca558bb833423d7d30d4b2d66a9de0b59ba3bd750ad14b04ab1a5d4e930c5b830d7535429661982186559ca0b30b528ccf14b332619e27f88a86e99a13e1babe8b91fe6085dd0d2fa7087f9d20c32ac52c5b4c13fc2dd0d394fb63caf))))))
(br 163
(br 180
(br 115
(k 8 13 0x16a1932a4998ba8c9afa4ccb532c16a15e9e9aa1aab68c996d2e432c35e9986d35420ca78b5aea2ee999525acc39935c42cce10d7b3a112dc9022c4b55f45f43154f062afa5a99354cd30c50a095253cc38a7afe12e1fe4d96a65834c628dd19e5495a758d48bb997306a08658d561c32cb50558b532cc3869987102568c39aabe8beada16a53ca0aea78834a378eb1962ac588dd5f417a5b4b10ff6e43fd710368c997adc827ccb68c1667f8ab3741fedc8d506d2acb15f53306d032c6d5f4b10890d31965d4b11665e81a6cb9a51931a6d1afa1755f59d27ab896a1561332acd53ecc1)
(k 9 14 0x3fc7b83c4710c39a6748d3156368c5304ef1531620ad17a60b5a75afa21a2ac7f9ba0559e2bf9932fa0f13bc75b0e1713a4b54f433c6e8be9de3ac37475b0eb68669993365787d93e5bcd319633c33c6645e4cf6b421abf93e306b78caaa6758658679e254c6a835abf9aa578678654cb2bdaf0d5196b79ee09d32c5b4f116b19e1a9326d69d6ba82bca30baa2e2a45a996354f706496d1796a4c9b5a694c13fd7319b2a63c419eca9d619a19ab69de0d329c66cca96e7daae1aa3c4336b58b534c354d698219e13327c34cab0af1566a8698d19ad0f16e58732cef0dd19e2dc568b89aa15a3363554f09f30e998a996a699eebe861cb88274d53bcd36542fa588b71e265413662aa67581e2d69ee35a3c4ef14f32a61c8b8ef5f45f43c5ad3ac1161e26a8609ba659feba9ea19a0fb0fb27cdd34c17d45cd315e708cf0539ba7f85783046495e6e8d50dd1aa6783542d499afa7a9a615e5bc374c90af02c8699125a8af23cd519e2de529967b82f5750be99a354af0af2ac106608c982d57d4ccbd36e17a1eabeaea2ac1926a95e6986a8484af324224cd0cd2945d46989993a5e8cd9772a62f2a09522d65d4999821561a64097116f234a08b58931566a9532d4cb3bc5bc7f8c393e13a3fc4347f97a0692747f9ba21a668bc99e1fe64b5a5045cd533ad9d))
(k 7 12 0x31e5f4362b6b226646659d16d6541d690ae2b7aa619e3bc6accb0cb9ad3acc78b898f3bcbd1ad1d61a67c9793d42f43e4d4afa19e869ce3925acdd5d419632a699622dcca8cf0cba664f9d619215a678cd19634d790cb1a68b83553332a7381ba5bade08f2dd0d1aa39cfb5d419a2a66986a8664d50cd3e4d36941f2664a31a6cd9de0f92f21725b9a67386985b8c13946a8499de39cfb0b713e33ceb5b557))
(br 160
(k 9 15 0x9d0eb16a7f82e2b598b2d5631bd33a172738bd19d32ca906a9fe3166787f9ce60c6b418632cef67467ad678ad216e32ca988515a10a778eb0549c2e486986b5532d66585486d4b914b2a4cb16b03cad67398f16f5ccad3943947599a0ef1ad3c4eb1de35a7887895265863cb9996728729cea9832ca79cab5b8a0ef0ff19e3bcf154c5ac668ed58d9d5e462c788778eb1ba5e8ff2a61d26745dc67443ccf5acf10f13fccb0ff06e9967b82a6659fe60ceb2c6b982b58b0ad54c15a2c63dccb6ccf114f33243c2b4a78b198732cf12a6b58b19992dc314ff39d6963431ebc82e589073ac633d631a62c65cb165bc7f95a1726582b42b42b58f5e4196196c78cf28589635530c7972724d53942a439d7319a1521ce7f9ba3542dcbd5a431a6f4bd1ca0d33942d66997a33c6ab1272419e3359d18933a64ce731ebc85e98d0ab15a7282cc9908b1325e85eb5a39458ca90738ef31ab1b1ec4854b922a62a6c698f039cef37e549ad674d2af26581ce549ad3fc5e86794ab49e2b68cb86b4b8afe7f9b31ce366685830f5052ad23fd9d5dcc788786583550f33d8f2ee0c31d62f26595a5b46e9feb38bb8b78bb8ab3c5a10f10f139cccb6606a956778b7025cb93943346a9de618728e91de19a2f4f133c354664cd0e530cfb0659b51992e4e518d0810b93945ea1e2d4f10ab1ca3c58b39d8f032e5e9e2394cf0c68f163c674c7a1e7382acf118f664c58cf3bc1bd33c618ef63c394fb5bd6b58c39cb58cf0daad26a839ce51d6c78d5877ad6b78b598f19a2d663c5ace72f4f153d75)
(br 139
(br 169
(k 8 13 0x668d33d4739823561ceccb2e0c139d8b5c4196b88659eab396b514c486e4cb0b919ab8b1a0ef1a6664ce99a0f566c32db90d355c19e7698d39cce8608cd1ce32d7d514335875e439c66dab0ef0cb6ac264cdb3a39d8d19f5cc2ec7386485d99b34cef55d6d0e70c6a9e65cd30f73fc1ea7b8ef1ce0bd65c1aabe9ce698698be9af39c779760d363465d7d3a41ce71cdc8bd5f419e7ab3a60b160be9826784e8c13bc1c2a787099e2fa748608c93bcd305d9ea304374cb0c139cf720c18d32cff1a639c34d4f6dc30c698ff032ebe9a6a79ce07a9ee5185e8d522c2f46a9a63a41eabe979304cf3c569)
(k 9 15 0xf115a3543c43566195e7f8be8c12fa63cc697918f356b8a1e3366acbe9772d6699c217d2ee699da0beb326a869aee7b8c7979394cb07886a9766786a8ff2cc0c16e4c6afa176b897732c2ec6e9770d532c196176649aab89ee7a8c68675b30bb1dec7863d9139c21ac8b42ba8d9af210f39c31ac397f0d51c96841ce78b12372c6b1eb685d8729ce0af5a4d3078ada1466a9de32e678c483c5895a58d6741e2dc834cf134eceaf20cea1e6459718963d755ac578cf3c46e82bd993542b44ccd539c454739522d41bacc8f933433cbb8c69de2e63d473afe1a91ce6657f19ed58d88645ab6644cc396d1b561cec6b12c7aea1bf5fcd32ee6fc266779aa37473b3a33c0ef5dce3855b7ece95e1de3541766a9ce33cf55a57d0c31a65f4ce87a85a9ce63d7506aae60c69463859963c3dc779ea668b48c786a9ea2fa73aea60ae2b1833ce71b959c634558cf1862d5971821a6c69ce0af0d53c4e7197305b91790d32f23d5972f4156df99b2ea65ad21cec7835a39db95f46e58d0be8be9a67398f5d435a5f4c6b7231a65cf55a56b17919621a1826a8d1afa635750d50cf3d4698d08c88ed2fe1eecd97b6acc78708ed0ad2e58d32c1ab5e4c11ab34cba8a90ad634e751431a6986957d304658558cb3d5695c54f07383c58f1fcc314e1ce5786a8c10579867d9760c914a39cc30e51af334bb3bc2ea514a312e2eacd8609ce678a28e5097176779962da5d4335a11ce2f2768a2976698434ba9a61da2d45481da5b9a632c850c92b4324569762da6a97551434c8683b4d30cc8f9514ef21431a7095a674514d50324d53bd7533437aa28ed21a674c15c557))
(br 169
(br 180
(k 8 13 0xb50c31a95ad9717d5e4d3179304cf0ad2c5450ab3c4c382b4d32d57d65c62c678754ad65c34cf16345f46b430c1b49318a37455afacb982a782ecbcafa16d5f45a98a5c8a316a789961b52f432d6d305b9065b1a6356b192698c699a0fa33432c6a9e23125aafa0ea97a5a9ad304f50c332a5b55716b0c30d32d4cb1821961965e83044e9965a83244e9966182acbd29cf118d62d9d3bc1debe832c17a379eabe99e1ea4f821c34ccf2d41a667a9e64832d7d30c5f461867a9e739d61aa0b523c499791de0d52c46e98d53c12e4584196a16ab999e65823c608cb5f45f4bb810669b2ea799e7386b4c6a9e0cf38ac68a51925a85981a667ca953de30f1196304b50498e753c5e4cf33e29ec385183795a5ab161822d46a98abe9ea7b86786796a19d33c7585e467b3a6097a09d3c4bc8f71826585e45a9d62f216a659ee30c5acbc982b985a8c339cff)
(k 9 19 0x31e1c23b4668ce9924f824cd58bb32ce70c91823b4634304ed39c18207937a2a4a1394e72b4cf0ed1ce1d61027699e69814a39ed9ae6678669927b878864b3a3b419d1f4cb19d33432c851b9305913bc304768b99ca14e5bce10cb32412a518284e52b43c4a9182679fe13e33ccc861861cd58d35bc9f19e6582645bd8727cf50c30deade6ac9f0a119667ae61ea1aa2ec1e2408d499d2a42a57932c146bc878b52304f55bcef1a916f5e4cc868c2c5a92f212e67ade6583249f19e1bd19e6ad6f5e5733dc3ac2e6759962d432ca90cf1523526a8c93c41663ac67ae63d42f2b9854ade659827f865d9907699e3fdab187332b58678789962d660af273afa017a32ceb5bd7d4843b433c314ed3ac1a60ad5f4eb5e4674ef334173714f71de322ce8b92d474b1a0d31961da192c39ea5f57d3256f32cb993e192678b99fe2fa3fc679d2e69d61a63a42ae1527a9a6419de16a3fc2b4cb0c93d4f706795a19e2ec7b99619e1d22e54f0ad30c2b47496a0b53a4ed34ce70f73541932b46357d0ad3b4d3056af20f52b451a9e7b8a787a8e7332679d630e3a46a9dec5a8a16f48419275807761c9f1fe759961967b86596f0eb1da4f9a629e29ebc9ce1ce1733ac6ace733c61ccc8be8e76acef62c32c3bcf514f39c74839c67b5676906a299d3057103058f30c1da5d83b57370c1926592e6785d8ca8c49dab993e17951432a18228a72af2d59931ab6658f1df1ab176c7993634e70b793e39c5cc7395733cd30498be99e39cb50c68be8c95bccb5e418ab7ae67b8659730bd6f4061b725cdab324bca8a28acc817a659e21e239ca91c31ce7587b96ac6859859ae6729fe28a1f2625b107bb12c687b8e50990f10f131a7299636264cc1645790a102d4cb28463cc13947cb721fe1ceb58bc99b63d990f1054996a28bc96f30432c63d796657d3bd6d))
(k 9 17 0x1262ad7517d1971525e490ae232eba9a605b8ad34c5788696a3c58d0b88c117d51431ae0b163ce559a6cbad228a2f61e2b785bcef1ce5e5695f421e28a7387795edcb1a5d4cb05a4a33bc3042d27797543c6795631a2f21debea8a19719e55867b1ab48c48f95d45b9a631a5d45d435acb8cbafa0ad5f58d5a4d339cf50fb63c2fa7a85a8be8f928c5dc28c6aafa7a9a663c28ccb0bd30c1e232d6931ec382856d16933263c6fd6d2ea0a16e4beb1a658634ba96932c5d4d52f45f45dd75065b1ab49ea2e22fab68beaea2dac3861ccb63432c678df9aab4b3a5585c4c498d03c4c69dedc97f18d63d995b4342ba8baae24cc8f39e69c2ec57b8e38e6786a8cb17677ada2e22dd8d644266d88d1b1a1333c5990df9de5fd211c75d57d1b931a1aad699d2fe65dad1522e25a99d2b478853cd332c68cb5634316b8982df86085ab1a5b853d975d43bcc38d18778af0fedf860976bf8c6a9ebead27381fcc10d52ec2ec2ecbd3bc3547396e31a5f43326e86eafa16f334e10b7394304e7674af0e716d2dc5b4af0cd6345bd7563cfb0cb31a19e32d6d0b70ef5f465cd319e7a8c58b896d63cbe9ce1a63041876357d346664c5878b2eb48558479e218f354619de34c63ccf0d6861d33664679e2634e75b5b90f117539463cd39460dd2bc31a7a8f91ca558b734c5f4558c785e96f2acd50d52bc69cd3063cc328ccb3bc63cd38b4afe2e2cb8cb39c3c455835ad39e263c28d971972addf16f32e6a99ecea1eb18ff17d31a0ad0bab2e31acd9795cc579a62f21f27a97667865ccf30c70c31acf9b93865db1e14e2ec35ac68ba9db66c664dc9a12fa5e59f22c394c78e11333d43958d19e558c6867b1e619963865ec59874ccbb7a43cc30cf5cc374538f10579163c45499e304cb3fd67)))))))
(br 116
(br 186
(br 110
(k 9 15 0x1412dc55d6b34ca38eb07299e3ac394d305baae1a6658bb15f282758a794133ca905795751ca7851c9f16e7585ad4f2b26585ccd31963ad412756f0a905a4d31d6a38326a3a9e0c151d1732c53d5914f15f3ed4b2757d057851d9932c565572fa69839dad33230c5d8658a3ae669827c4c9a62c8428bb2051535429619261abe1226644e93f1973045e8e556439c658d68c0afa30261830d7d39d5f2b2a78264e705b9f6196738d311f1ce61a9e564645575ac2f41bc2bece94f0fe5b85b8990e721c4fb66549590674b72a56b18305b9766b55f0fb5ac9d5043ac57c65d69504b594f0a9132658af2ae5ac5b9a62cd171a908747c1f4b596e192c086097a55cfb0fb03e9526585496629e488c139d4731c60c3ad5b2b219917a564999822a54b11f1962bc2ee638599ce0e75ac8b996548c151c1526583f88711f0cb2a42dd73274c7504564758ac857a825982954130ce53fc16ecd8b39fe2ced9832d99352b3ae62b667456d735f4ab84c84c95215b2a4ccafa3e4e7282b5833c3e453cb743c618b79f6b58b595b3fc099152b598e7382d6549a685b2a21e29ee294163c17e39d6b29ec18b48302ad99663c73ad655d770cb1d61623241d65485498ea097d5a47d8658d35ac304698c09d6394738f953c2dd5751d45)
(br 94
(br 167
(k 8 12 0x33c618d896a1862fc5b85f84b98621e659aa33ce518118116a75afa2666bceb24ca5873893302af8c18c0926be85494611615215273afa6198e0a333c39c60c7317d2d6518930cb8872b4e75f45f5592ce6198e16e1465acaf97d1266393a6082dc608304a331cfb0cf42c18ea398f3ad8b031d412d451ceb18628ec3830d4130e728a390b1865acc1063b022a4624c15f56f05f4cf22e518be9ce17d60c658658b5946182be8be99eb1a16146758ac8c199715f60458ce75f45f56b023cc72d67398f2164596730cf1)
(k 9 17 0x3047381aa2febe838b527896368c3fc63982618638c11e206391e355a31e273819673b462ecff2d439cd38304bb3fd33034665afa5a839c63b4e99824d7d3ec69c3ac788c15f4b39861aa26616a6aa1e2d2be83ad871f6d4b3aaf865db531a392ce87797f3165cce51a70cb2de5cc6b4b5b4e72abe1725bc31c31cb78fe62cb8ac6548b18c724db3126b18b194a87863ce764c34eaf9935cc1636750f5ac58d6f3c433ada878878b3ab198b5a442c0fe7899e18e75ace0a533c49832d8f59c31ecead206aa1eceabe10f316458b517631c31ca939d4b1691ca0d5186738cb1de78865cc71a10b365cf10f15fddf1770ea819e38a1e6ab420389ce6a8cf7445acef10f326755d93c59d0599e2b7ab2a0818968cb51f6af87f8c785a9ce2d2ceb46ac8598e50e756c2dc6797b30456c69d5f31cb9ad61aa16e1767398e1d631c7899ea0a7e1262b24cc7d9ce33c61aae0d6ab66596f1822825acc73162d21812d23ec9d31c0fb39cbb98e548c395b22e5acf10b599631c8b8639f660afa3020e628cc71e20b560cc11170e72d513039ca90c72d4728b49822de65a662d23c4b798b2965985057f2ae8988991756dd50b58c099d60cc70c71f62d4c15f46746d4cead25bc45c5a475b0e31d5b1170c74ccc10c7182b5b262f83ac599ca7c8b78479821965a810e54ae256c608a08fb274c70c71f632ce52dd47))
(br 86
(k 9 15 0x5f55b5ac17d2d669a16a786985f4d32c54714f57c19d5f55f52c1a63c55f10f02fd6b1fe58acea28ceab20c11a6588ff19ea38618ff14133d4b28ab595f28e3ad4114131c8b99e1f64e9a531c5993e0c72c4c11412b251c6797e14745c27d0b0af94727c9316733cd316b28e5647c99242ae63beac96b2cea08a0abe18734c31cff1592d6bea8e30651d4b0de9ad5accd9832fa2d2a3a8a10b53caf9470c1a9e51ca5afac08878879aa53c5ad4516b19e1aaa08c314b514ff14542c296649f6c78c787d96b282ac8a0abe0b5564b58bead231c67854863b267fa8e0c73fd450c315f0ff30cc71a643c67a96ce95e0b735427c51c459f66983947c9f6618b786a8d33ec61a2e16e8782be5b9f613316e7da8e1a651d1731c17ea389f16e57ceb0eb16b53c8799eab833a53d5f14505bb4e564bea9e57c57c2dd672b2a08a797d51d0b34c2dd5f2d643983146a398e18e5f85aca928a618619760a796eaf85ba8e16e619ca13e6085b97d10b5645f55f09d216a39a67d8608a79415145050f33c17b33aaf9675045055916751408728cc751cff47c1226a8cf0bb4545487f8be8cf1665146191e2e4c10514459025985aca094f204ac98a7885b99315922616c44c8722c5ac64c57d833ec831132d6226c19362665d8ac88715f2b65645654b14521d7d30c69c306b5afa3325c55910216a2b6a796eb182655b2b215f4cd4b28a0813c464c5b952a08ac8369325f43269fad628a5f47f8ea5a8a08b4a662d5472ccc715714529e504c495f16b18624d7122c354614b8baa116ccab216b5041b4a0a8a28a40a1e0b35acac94b28a1025ad410812b2a7858d411635ac9364c16a1e5711452044889f95f2ae514a79525b8c58a78b5166a28a08b52d653d9351c1a357cb58604a9182b8a9e1d553d5914f5145ac5a94f51d7d34ce7)
(br 78
(k 9 15 0x3ac3ac3e4d5b465a88f9f623e32c698c08eb15b34d5f1a33128b8658c11a308147cd342cc7a9e1c13fc0d36ccc1a3e2b665a9eac8366a79a615e2b665ad6a282bc759920a7a8a578a78fb47cd30b9ba21713ede33aa1f6d583bd4f16a3ed812ee638326ad9735ac31cb9a2e2d244d8708f8b48a92c59353ccb51c282859591735ac55d170a78a0b0a5b83c469a9e8591714b3fc505b532c2b27f8a294111f2dd6b15745cc709f14a0c72dc52a821524c8ab9f21023498ac68b983c47f9963143068f97331d4111f56c31eb586d47f996a0a8a1823ac8f8604b722e2faaf98e1a76045f55f15b5acd30c11d6c785146096b42c42d4110b5f4c78bea2e2663acbeabe65a9e15f31c61428a8597d53cad9a634e18aa795b324324e69850c7315730eb63c31c326a094f34c356638c10b72fa699f68f85a57f0d3266af96b07d18ab98b4b0a1735ac628c393245d5b32d476b413e5d8b99fe1765a87795e1f655cb70bb0b73acc915719207f8ef394d551ca097e2d60ff22e6485796ebb847c5796ea082b2cc9664cca091728c5a44fd5f2ccaf0b71fe8f8a396b2be5049311755cd51411472be7d93e638ac8c90fb15712663ae26082bc5ac2bcc70872d4599aaa385a8bb83e4b551ca291f354514a39268581f257a8e1452bd0b32458c15eb4a8e564aba2e16916945d47159504a585aab623e2fabf8be83e92647abe22eab93e0afa8218ea39452bc18ea09472b28f87c8a39aa66c4cd7722e5ad572dcd30879aa27c2d4ff0eb17118e394b51930b734c34d0b0c73fd6b06a9a617d34c9b1ca1922e24f9820d53fc5cc9f31d1705acef3545b9770d342d3351c2d499856d7d15b6b56b5146142e251cc2ad26a8a505dabe16eb49632a43a25a5855654132d9d)
(k 8 15 0x68cc31f6da834c6585a9aa1ce604c7152a7b9a0c71a318e564e70c91867f96a2161627389107396a658a931e06496a31da90c72a5811810b139cc153cc50af0d89aa69853cc51326384f8b114a60839cc71aa3046984f8bb9923fc2264f98e18e5acb1314b551c16b196a796f735450e0819654b52196ccab6b58b88a28f116aad8ad831d5b754a91a317132269b2e60c31c705a92e234278c858adb1254b0234660d8f1c53023065ac39a85ae2548acbaa6b51f53c39c15285a3e5dc16b2a42a54f514b107d97764cb597330673952324c70b49a615e2c4549963065cc898498ccad62c4d331d150c714f32ceb1692ee0e72a4c72b22d6cc9e21ce1a6b88b88589a663818e739625496aa38694b1b3233ad88565a32d4664af9f616a33a6655f17f3ed7118961c39c31d5f2e2a78196e0a9e4085781ccc739c51c51ce734c30ccb2a54b1f57d)))))
(br 171
(k 9 16 0x2b4e509d09d15e294e50c73ec8b9ca30cb595a153394c134a1ca6742b4c10a3b3accb7a2f476b0a18554c31c8b8b796e2de6185f8d30bd3bc6dccf54ce50c71ce1721ce569a617a6784696730cf10f103956b6cc5ac78b3a59c76aa6ccb1a0695a731c5ad6f04e963734724ed54c69cb781def39a6a986395358d8d6041aa4e899aa60d52b45ad6f6f45bc6ad53635155c42bc28e15eb884faa6e7b3a58c316b599b0bd62422e4eb2a3365ad7131e1aa16f2dcbd51c0e74cd5928e5bc2742f5f915a2c62742745a9bf34c8d0c9997564a396b37e16ac7982a9b3ac288b830cf15ac5ad950d319562c7899966c66c5bd6b6240629a6b58c35bcccae263cbb878822ec99de0c722cc99ceb1863cc33ac31c17e999d64e8568b51952d632a1ce27cb55649508d1521c216a4f93ab89a6a9b1ab48cc87382d4af2c6638c29a63c56b0ceabe5ac37a13ada952fe87f56b1bd182c7b0a16a0c35bcc12f457d9962434ccca8e182192698e509d69c394c7b3219e1a633cb7a2e18662c34d6f3ec62ce70df9ce78ad62e622e324d319e0c166c66d932ee778ca9d61a673a8ec0839c1932f5896d4c719d18236a5eade1d667431cc166435431cb561434e30d85454117275691852d58d0cb332186698d39890cf16ebb8c6ad66386198919967430cc15bc186ce9aa72824ccb1d61ce99873ad630cf15653d1950c93ec7685f8699ce1a337239cdd33a8785f867a1e325735ac16763cc331a5ac76aa60b75ac16e64854c8b13e5a84e86d2c42742745dcfb1cee685cb326387d8e7304ed0354fb16a5adbd0739a65ad8d2b42b4af5c545)
(br 181
(br 162
(k 9 18 0xc718263415a698a799715a32c79332305b915e04f5c137aca9a92a4e48d68b3b1acc8c6b9a1cd27ad6982b981de76982c7842c7d90f0af33c664ff5cc6c41b43e9c16e46357106e828d0f0dd305b956c1fe42d736359905484cb32adb3a658cf9bd04a98210e1825998e0f254b320ed664665bd22c2ec8786598216632c619e2c38af18719767c56d8d3325fcd31710a96a4162d4b1a372635b10e0b72c9a9e73afa0d6a66ce8c38d313a3e8678d69773bc7fa7a1621a6305c11526e86790f1c50fb21e3fc67b3a6540e131c5d9fe21e698cf6b4850638d31822a4dd10f6b43fd3d32d730cb63c32a37a7f9ad216b997d0a90a33bc698bfa260cbb7e698bf42d9d19353cc795e02d4c9b82dc8a91f43c49533a1c21a6152205c10d33859d0438b32a4c79c16f4b8830c69a9e385ad2b410a1bd65db92e6d699d31e1a65f460b8232e2bd714f42b427e6395211661c9f97629e578c1374e75a43242b63c4ff0be88330456d873bc2944c87f9625487f86e96e878879ca658878990fb09d0768b1274cb1927fae62b643cb718663843c274ef32c0b72a447996858c334c3043946099634e6999e1de16a59c59ccb3fc5b83e99e42c3ec62c2fa69b4660d0b19ea78a78a78fa10b53cad14f374c32bc16e30c2ce2fa7c99f18b53cbf14f2bd0b34c6582b685afa2b50f18e2e643c7c99e0d35a43c57d0b52a630c56ccb61cef24c12634ccb22c4d8589662bc32c9914a29e5699f814e69e53ba6d41626e8cdb1ae2832c5ccc7182588a50a798e56b5a29e61c578a3858ab660afae08da0af0d32654f2541f46ec568609ba4abd20ad27a374990b10b17a57d2a4316be98d0b52b43cebe98d53c22c639dab88b9858865932adb3207d34cf939d81)
(br 180
(br 158
(k 9 16 0x15f15e4683988d61457d8b354b50b89966146748b8ef2bc57d8b3024e88b81f63bd9d302b88a3b0a2a4af5bc3022e273873ab65a88b8a90732ee5a95f32d7d0731a62cce71964785b8c926c34cb19265dc4fc4586195e5e815eb895b60456caf8a395e2e2b197d674b995216a4883bc7d95e17a51d810ef1fe658624ff35a62d73274c71730ad9592c6779962de1965f4638d51867795f2bc674c09733ec2d42d4d30b517d0b12d4d331c2d4da97d35434c63b1673a2a1962fa30e6585985e9364586395e73857832ce722ccf0568504a92cc5c9ce2bc39c930599ce6585799269856cef05197a17a73985152b187397d2bc39cd330c2bc1852d4d539c2045484097e30e58cbd32c2f445854b7a116c699e8582745a9aa33c6486a97a15e5182ccb993a2825484e94630e5799617a116579867f9e20bea2e3ec930c72bc18e6197a22e67867478a1631ccb0cf1921e261864b022dec79de2fa036b6a49865afa638f139cc1)
(k 9 14 0x1ad2e22e6cc84e8679baa98a98dd53c18e568569a606a95a698568af665470a99a61de54ccb0fb2dc9d67453c31e31ca997a5cc3fc3c258aa6c093a0c596f53c26647dc356423ecca8e568a08789970c35bd4f16f16ea397ade869832cdfade13a6a8ff51cac84cdc350413334cd513318e34c9d0c396a17a659e21a62751554d9d614274638cf83bcd3182cb8c3ab6738b8b0247c5bc304304c38d3314dbab66585bc950c2b526c4d6ac610f68c31c78b7ede8dc85aade1a35bd8134c60421cd319b30c32cbd3042d478864db90e0b3668cd6b0269821669b024e808b39c314d3605a307396a0c534dbd66c16ae0b2660ab602c5bd326609cecba9e37a3c40e76046d0e7302789a60fb1a6a78cb0cb1cede9821992bcc383bccb1ce604d34545c437278b0e0da2b6162b8b0216e2cce733a698498af0cb2c424c599ce6083bc7f8399ce65826cc11266397a5a8788d49bd1e16b418ead8d1ae216a58b82c0828c64b021826597a0e0992384d317731c16a64982ce93aa3afa1a617a275590a311513a2d4b799618b196b185b8cf28cc710b0bd32c739e2056afa7385c50b19e1725f4b10b8afa73b0215a234f134c31c1a65a8af0b19ce63afa1ce2bcb19e261a9e07f98e658bb0f11ce1e26586e8ad31c11f33a7098e4eb320bd31cb50d999630d4f0c71e2cb85ab1e2fa5d9ce2ee5fac60bf1ce788bb61c32c2e616a65a1630cbf0e1126678c09de0932d46a4cf1de372a785685a94f6057d39cd354c2a42ccb18b185eb3a23ea79521733fc7d93a63862ca9b3a39c42d7334c15e15a15ab198e738739a617a53ccf0cf0ceac65e89d32cf15058d))
(k 9 17 0x3c28a82f4e51951952f46f4e0b8618672818e5e9fe33c324ef0c139dad3c466c654bd5bc2d434ccb0cb3057d6055b0b50d89ce8aabe0d698e6f4768bd99f0c739c31413a69c0a31cbd90f68c315a709d66dbd53c34c31c9d16f18e274cb54d7d17d17d54d9d05f55b39a63a7a29e54c69ccd8cda7e54d8d15328ece8de9871f334c34d9f0dfb7a69dcd18a3cad398b6e46f59b05bccb1cee18e198ed48e28d4982cfa9e18218acf98711714f39c779a6a9afa17d56d3d2d5811950cb2e639cc08b998e9e84f55b0c895aa7b7a2be51d9d15b37a13a58c58cc516313adea9e29e4f4c15f457c1623557d0d56742e6ca97d6b5476642d42d4a798ec685cc3bd8765433c778e75f40dcafa7396a31c67b1a26667cc6b3aa9a2ab882f661dad0ff4f4372a9b1a31e51dbd1ad27a1a66a437269aa6c686993a2a6ce9bd3c5855040a9b220b933265b720a09fe3bcaf17628266ca999e21e65b1ec69ca05a8b932c12aa78e50cb4f4af05e9964e8878e530a19639d9158c172254ce9ce69822ce7196ccb1a13f185504b997a2741a618273b0a5685eb2a1856359d19d0c12f6c2a7ade9e21ba2e67853d1b933654cb88dc9cac68738c698554d9945559)))
(br 201
(br 172
(k 9 16 0x2f414a578639262f465a7a1aa3fc35573052b4ab795367417a6385bd1732c2f553634e50b1851ccb95b39cd32d42a621663c4f9a632c5e9ced196a3ecc10254ad9ce274d301b4d339cc7982a78dd06996a2bc32cc119916a305734f43ac2a6b1853c5698539cb89a65ab1a0a99d69985dd3331c11aa395334c54d950b99a630a65a821532f42ee659630ff28e578b19ce19639d5331c70c51d6f1775f4a99a65a8418af057a7a7d8a396f18554d171854ccc1675690bd0bd5cc6589996339c1cec29170e753c13e39d4b29e17a8bb7a6942bd995f4133615690cbba270dbd332ce83ac69ae632c3fc9321627c4cca097a9e83fcbd1a630a14f2b4d3163314282598c72f4e71530bd30a7f8c296339ccb634f10649f608bb7263ccda7a29e45d7d1335dc29ebe860b0aa988b971634cb11713e5dd7305c4b561431cb8854d8d13331d8532a568609ba0cb58c8b833ea996a698639f604a96a69a9e3057d39d15)
(br 160
(k 7 12 0x1fe54cb7851c34ccbaa6ce85e97318f54d3332e51d9d27430e34cda93a35ac399621657a8e58d3d5a433a4f56969429631e6d563032c7392669aa615254cff5a58d0c3ade72847c9d0f20d31e4ad1520c71a6e08638a39a64e85f82754734c2746997331dad0d316e1a6658e70b72bc2746998e6ead211f1da698cb63545)
(br 184
(k 8 14 0x634d30c59a6768608c59a62de878b532c24cc721634c7fab69e8c595b4fc4f56329622e22e0f1b465aafa655810ce8698858e7704e2afad186a87f8cb332d6a6613310b314ca96ac38cc86ab3a15ed697d45d690c70c5304ed51c45c3b44cccb51418e3bd8116918e7380ff31ca33b545013a769cd6058528a659821ab4cc8bb1a09d31c2b4609ce8a86042758d17a674cb3ac60418224c6050b0c139d453b44559d0609176057d195634d30cb0e498e18ea28a29a61a6ca9da0c1514372698cb0d347c61dc15a41a61a673b2e68c34ccfb16c0afa2963866999b133316b488f89999615a73a2ace8658499ce11e2fc778499815f424c870931ce4f8739da698659fe0ed34c3b47f8933564e96331d8d2d553)
(k 9 14 0x684d69950ed0d32d4305175f55b2c60e7075b1e372604274bd615ad0e71a630a658274529969986147fb72324b56741fe6587f9d61ce31c29edc96ab182d4a7b6669b1aa98638cb8e10bd18e30e738cfb2e4991e56ce734c13e346499a68f96a18515b2dec396a65aa613e12618a659de18134d1723e37e65c56c3c425456b1a6999754ce715363d4f0d352d7d1ad30a0af61cd318e3053d16f0d52bc54cc7182ce878b2a8b86086e4c11e231d170e732c8f8e756c608c0a2e674d30cb0e71a63ad4f61d7d031d85182d686a84e98ecea661aa65ca79c568d5b34c19653dc13041a339cc104e96269b0a11212e20cc90d1996588af2f447c42db918234ddb39c1927146d2c5c16043ac6e4db9965e97761d7d0304bd5f45f4324f117d2bd87057b0230adc9a69e8162548c3b0a15e5eafaca96aa3ad20768dd32c61cff59c1ad68c42d8704c9e23b59556ca7a8e15a374374e7061dc519d654675994cc5aa8e09d2e6a390b1ce3ec2754f6b42de658758ef0dd35a73a8ec7863c73a6635aa9b060cb0b998ecc86595e15e304e74cc6999519d0e754d8716abbad218234c2646e4f161c18e196c38d19a6e0ad219618e3bcc11a6768b48c1049b0e778e7073ad269a9e19653d6f0ef18e3ac6ac36e3c55b2dec399605a8c156ccbb0e7385a821c7d0b12d4cb10b47c32e56d4f39c32c739323b4d30e71b732c39c99665535f545))))
(br 191
(br 162
(k 7 11 0x5a46acb48b4aced6869b3a6343b46b58717132215a73a9e0e71a6cc878b0e0b89a673a9e5bd7d0dd3460d368caf0d36b42bd4f19d0d36b5412826f4ad0b12e6d687795e15e6e8ce98f1ba65a661f61a32bcb55f4504f15a547)
(br 172
(k 8 13 0xc168d3d030cff63d8d0c69f645d9d394296be8c30e753c5bd950c70bd32c1673fce530c69b1a29e346a5857834ce725472b1a6749ebaa2d485af622eb18b1986654a78a78e7366c6845cc6ac6ceb0a27a6748b995664f10daa96704b899914b07896a45ca7b7ac28305993742c6618e722e0cb45c73b329e8cc93d6542b432ce50e718e6cd850ad94b30d996351506089d0ff2d46fd9d09d14f3c40e630cc72d4bd6141ce6fcdab0a30a7f845c9d16313a5e96f09d3fdd5332c68d9857ae21863c469b3a18634c789ce33a30a7896f3326085e8b98c31a61e2b1b3aa0832cc71821ce69a2e9e87395f0912bc0a3b7a5788f97134cb50f1085b0a5aac615f34c579f609e96a51d9d0b563c7d85a863cb552c7d96339cc168c0d357ccb0c139d170518c31d6c78609a60c130c3144a8628fa2b4d339d4f5f569)
(k 9 14 0x6659d2faa58d38b50b50655c96b4354d6b32afa2a5f5470ad30215a3460d33b56f15f31d816143057d53c13337ece8698d18ceb7e618fb5f54b16f3321aa61431c34cd54cd9d0f119d31cbd0d515e6e8266ce917455ad18e629de658d32bc30436a16699ce1a657c739f6d19a319639cb522633a39cd361c32d175f547034db90e71a68b8d2abebe828d7d35a19f10b39d7d34d470fb1de32c75878986c7a9e1a6c6ad202d45bccca2a13a63ae23026086dd1518e3057d1ca8bab606ad7139d151ad6945c469ce7196cc839d990c31cec3831c65b625a9e23323fc3c434d170c3afa5a9ce2e21668b8758ff4cc17e658be96a698858e71e23fc5e986cead2af88b85bb0e30ebe8c399957c57c5ccd31822be09f34ccb17d0d317d32c31c6997d2bd712d5a315f1e2c3ad23b5474f41a9674bd86951f33ac3abe5bc27451c11aafb86ce8ce8196afb3a4e97a2e61ce5a8b998f2740ff32c6993a7887f90f0c33c42dcd32bc3c46755f61c35a7886b4f11a6d9ac69ead20d2abed69ca05b98e63c7fad21ad58cf12de0f15a54f63541)))
(br 160
(k 7 11 0x2758f0549fe35463b3a15934cde8c72d56934a3625ecb78d68c79b91a69e84e8ac8b7b1ede8b52f432e7f8afb1654d9d5a42bed68499691670d9ad25ed592dede97a0d34cdcf27e65d692f632e565bd674f16140e72b23fcc7b2e63c659e227465cc72dea7863d4b08b54c75563675690bd1973c4e5063d535a4b18f15cd8d)
(k 9 15 0x14b0c754c53ca99a6c099901172758109d3026099954c6644ea96ce854caf93ad6829553635150c6ade3166154b1bf1b568c58c58d5f32ea7861d5f56d7d15f4fc08b6cdad18f14f14a37665cff1a329ec7baac68649b318763c266c784cc8b6348b8274c9654635877559d1b51ba18763c7fb1ab38116ce9fe39ec7858cbd16f266ce996c282d45196333232da30bd0c12de56ccb45c1cecb839d9734c3c56f0f163434c9d2c6a7832d8d07899d32d5b18165d875f5535a421e1ce0ff604b50cb16a31d69169199604c104eb02664d0afa3951756c3ec31c30c69afa73843c71d7d1ced3ae619e30c34c479864ccc709d42c23d0f0b53fd9d0c91aa31c3058f2f434c63c675994cc61873cc3b3a5a99634a18ece98f0639523057d18731e5a8ff39d691caafa7a12a0ad6346e84c8b99729e85c8955f445c9d0adb7e116c689eace42b322446749e8ce95332a0894cc1863095a294196429729eb320cb17a664616346746653d0b7b3a57859cff634913940bd9869e8dd0c2a7a8ab4a29e27a8a97d6f45f454d9d664c117d0dab1a2e69eb321b35f5850b38b563461463cb55f5d50e195335434d7d382ce89e86ab0a5f4bd17d31a0eb2f59d13d0a9b0a2dd9d0b76342dc6f4ff2f53319d17a54d171d565431c69a9e4e85a853ce75f4c284a85ccc72fa54d8567431ebe8b797d4f42faa7b7a14b5f44f56f17d54d9d2f4c15a4099a9632d333466fd6927e58cd2b3a0bd0c73fd4b1a753dbd6142b45eb2a16914b755a30b79a66154f0dea9e58cbd5f45f46596733a1a61a6738cb2ceea858d532f454cce9ca0c36f4d58738569a64a8e553d8d3c559)))))))
(br 171
(br 106
(br 125
(k 8 15 0x2be9e92a5b412215a2dd9916d31cad2ecb5b3230d5f5659d0458e5565150cc95f564cd13d01b5a55656d0cd1724f5990b90e516357ccc8d299917273ab2c29821861972fe1f2c8861963675b1182728a3b4ab28614176304e75b4b1ab23242e461b32b884cc698699de296c7b2e2e62e2cc94f5ac5d8285590992d44cce50bf304498b717673aea0cd29c29cc10ba986126a39de28e5f811e3da8e5ac326b5a2e57cc70932ec254b88619825b8b185c48b2c65a86e8b9304e75a45b4ba85c8698b92dc3e4c9aee30d651ce08734c62ccd8a30d324c8f05b5c93325c4d365c664e751c07297e3bdb1342b69750d0adacc9715ad45)
(br 119
(k 9 14 0xcf04c96aa982fd6b16d16b4f4e705a4f12d55313253c9308f14b51c326b49850c75c431d7539cb5a662ca15933c8f06796abb8d08a29993125a5c308f51d170c12c6275530a599b2e29982d4a7ab251ccf13354d9709319a3c4cc97518233c1166684ea2e28e4996309eac66797e2d2378b7a1eb594619554c51c5d5a74cca780cd1f2a3b465a8335471475c53323c2a6ca9332daac953565691335d451d712cacb8a9aee4f8484bab2266c27466ad2b58b68a38baab208f51ca99265a89e8a29f22d2514cd5ac30a5d465d713354f33c2b25a8aca7a32622c57ad610f326b49752f45c4879333265ad6d39c1a13e56516b16b5156d2ea2d6c482cab193d5ad6916951c5a4ba96d16b5c4c945cd30b1aca06f192b2aee5642847c89999aa98a98b296d2d25c58f70c19a594ba97134c4587282ea998deb46a5ab243c2d41bca35c58f1652e25a4159614cd34c34d6d16d52d5365c3e45dc698cc9652da5d59b3345d4c28cba8a87863cbb975335695acc3)
(k 9 18 0x4a96d3e41f2b28bf9f2b2b421baca8c58cfadab5991514b88b2b122e2cc85ac6e9f2ba8a29753c428ece93d1713345acf11ba2ed69028a72aca5c5171751990b48f927db32041953c49f56464abe1865156b02fd7f2be4388f17517f2ca1baba90ed98708c98cd3c49f09f1f232a5f85f89f5644b07cabe6456b027d93384668dd5a54702249d5a4a296e8991f34c0c33e5651455c4ac828cf91725cd6b0c31995ad97061ad645828d6b24c24c518c32ec16930c9eabe564b296b072aca2d6ba95953c53d7105b5995acb8965514cb0ac9ca45cbb82b2728c2ad21babaad6a785d4cc9b9175684375955ac244b586e92a2645fdb12ee1a5242c5b72325650f55c54534d0f0b595e3c45acc70adad26242bd592d4089394b516e30458cb598e1a35644f45a58f28ab595e17e22a578f116a0b52bce513d31d3324c264729750c29823946147296a1ca31c60aeaac82665fab216d3057516b51599027cbf3045acb716b28e63caf02cb3a56c614c12d56922c1cc093624891715648b0b13122e4acac601a45fab245942112568ac96a2da26c56cb52e4e50932661267292e12e2d22b6ba84dab25a85a932788a38b4ad654cad85ccc2ab21cab68b6ae216b564ccaea9982da3697e16a2848f13e53c9331ccb0b5ab6304a2843c995d4b884c878ada17a21a44aeac482d6ba98527a7282d6ad9cab687296a16b17ab8a420b98e55b56b2ea2dab894f514b905891619526cb584d912116568b92d44f5170bb9856fc45a6615a16a86a9e0ad2d46096eb485b8af2423324856b1e22e22b45d4b896930a86a9e0b495a2259d19d5c4675210ad5d411647844ae229e2f9365a8c1564d31590d1ab2b98af95934cb182045157f34d170b705cae6a2ad6049ad22d2c79592d645aa61822ee13ea98a997e5ac5bad235e32c5ccc28ccada2f85ad3d0bbb32b996d2fccbab230a63ccbae25d5332ece7)))
(br 101
(br 119
(k 9 14 0x14658c63b1a7897527ad98bc97569ce70f114f33d9b0e75dc16339ced2f20adb4ea798e5bc0ed2e4e751565078ab22966691e78ab25bc43d4563c304a28284f1564e70b2a1e28466aee28a2e57130c1a6bb9691995b4b88e199359470c5dda30e1b36c993310f10661ade3661ca3246698618619a69b4664ccd1a6322e68bb95e30c60866aea5b57118f1a60b924d935954545c69d0f17e6193d0b918eb297709e98634d9b19b24c27a284f133c2eaad8f10b91169e9ce2ee39c64864ce724c5b4bc986a2ad614b16f66c3c4e768c2cad794b1851e25bd9b0b50935ac8b90639d9319b1651624982d45889964c64c9b17273822d6f1e24f866d171655ac23c9f334d30b89ce13eba8528e72d6b68b79992c53351c624c0819acc8e5564c0b1a33219ae29655a46643ae99ad2305710ed654634325712dea284ccd1b3abb88aae21ce5c445d7730432660ad6ac8b58b18b1b32ac8f16241ca548769725656511726618f68c2d56b09d0c12c6c798645ccd0cca66c9ad2078ab26658d2658516b31e18ae29b10f16244c83c44cc548619e272841872a663c4c1234394b4a66708c11e23244c93ace8ce8608f1302c2860aca1a63943c5af63464cb18c9982b497a1721ca6c442a8a3144e8629812d4514c1132769ca614cc9912d213e18a8b8ed3041024fb6218a3056511713e6c58d03c8b8952e68c68c693e5a5331e2ce83047f16b2fc0fec7a966199abc8c98cc878b263c8618c884fb266657919363c30cc93046ac27d1f09f5bcd30ed31e64d630ca8a3a66509ca0c16e41a6c88c15e4724788c1564305691170c53b461b3258c674608c363ccd5b553)
(br 135
(k 8 12 0x53d591755c429eacb0a346b68bcb320d19263945645649339d794345ac1ca8b89f34c68cc35bc0fe6cc609ce33c31217a619a35d466c24da35b55f17913e33d7729e186b59e21860d0986cc9e25a41815dce51ba2be434e745c2e4608e72de34c6e8758e7655590e55953d0f501ecd98c35e4e15dc30ce517717164ce708b15231a31edc869c6357136eb998f5e4e7064b721ca5cd7917366461aee3755b33a5b4605a1072b72c68cc9a1392ba8bab2a2eab8b36b58648c99a71a745c6ccc9aee326c7af20e56e56b59545)
(br 117
(k 9 15 0x5ecbab46172564a29865cc30cbf8bc8d3a9ec9833d732fe5d4bc82fd732f25d5a70b999e53d9b564e70d99af514b783047888f39c30c78861853aeaa593e2dc346a599eacb1e28a52c2f22f26097551431c86ab273830d4533d710a70cc93e33da309f1ced986ec4f8f61ced9a663664cc604a719e23cc3189076ab25c8ac9822da789b10ed0b90569da30ce513aac876b122b260b323661c5312da96f0c1665a35a53d57c29c4cc5e4998be126d58408899810c0adacc92630ca70498ed19230c4f25c29c24ced31d5f0bc982c795f24c5d8b496d33e1a35b55f4ccb785884398f0cd1caaf92653853986478af8ac8c90bd0bd564588c95e46190e0b6b3e999ce5f8768b7a8a31e0ae2e65d9da3125e4ac8c95bdcd08109916f514564cd3b4c789329c66c4c8bf31e618b7824cc129c604b996f053b56664325815b4ed04eb02619e230a3323056d2ca332d5abe3220f13b4c78c0982b68c8ae2302af8af8d1b1e31e635b305d332c9ad29993e11e2d23c9591ab1ca15f18a458ac9ca305a30caada6496a0e556423cd7878acec78c7982618a2872ab2182788c78f120416a6ac931953955f0ad093304c508b325790cc8f236e5a85e4acb6e728869821caaf8c098a0c91e45b4c13c4ed33d531790933c43c5991721da5b82c4b74cc5ccc718129c173604870872dd6f1731a60d331ed9853b26366b98c7aa6bc81cec2ab23326956d0f1172668b797f5143c46654513ac09da2ea5cc5d579053b1e5bcb98cc9691735d57f44c5b5811df18e738b798f54d3327c34cc98162d7af2a98768c90569bf6cc5bd535e432667d534cd810b71951da18e2e2dfb663263193e3666fcc99731ec604b48bca8a304b115f2ea5bd650f11325e46bd7354d130d9afe16ac984193222c20c20c8b5cc0f6639750f12e664d994cc2f245aa67397e0ed2daa98c79b35e42d4b78bcaa63b57333d47)
(br 115
(br 169
(k 9 15 0x72af2b28182bcb22a2872b0a3725e45e4e50614c15e4996045b435660a8acc833cbf1796bc604cc8bc9caaf82da4088f3945b4c163c1522c4afb5e18e3947f2ecb557c26ccf0851525886797a2645f0bb27c5e4b486acb526c4f863d153145a4b113328e1ca679524783b48f28a6088a85a96931c2a4e50bc92621cc111528a4c97f009162c633a374769822ca728c78b88bca8a594ed05a8a939469b2a2c64c8698cf45c67418f5e5af6343b45f824c304a5132acb5ec2a662f856585060b0a6bcc7ad20ed66d7115919557c1da47b1ebc85f95f10d33c564c29690cf28a665796bcc6ae645baa0788e55e55f1331791793055f17c176ef93e2f2165182c28788d593311672822c5f2ec60af2c7b5e0ed08b5e48b8be67814a3682152128a7699d17a17ab298530422c20c5b55f6ac22d471852da999ca28e5b4c723c0c645845b560d7916728c124c22ccf08b51c2e64c8608995e46bd632be5d85e58d06bced182bb99f61457d6d4ccbf2841e25482b45ab5e2a45c9ca17260804b2f53311660817a458ed5e4b58d7a665b4e523c2c6c2876845926bc86088b2e2a383958d2d29997e3be4f8564c4ada5c46154767d93)
(k 9 16 0xba96d27a12663453d590b5b1e2fd3d1892b23f96d04cd5953d7504cd594f55f39416b56c2b49353cb695f34c2e20993b49993e608aca420d19851a36245ccc11bf5fd5928e9e83b5470a3ab260ada5d4e566430aaf85e8ed16b5b46cc2f56b1dabca8e16a3b57f16b0c2ad26255f0b1abebfa7a18d24cb593353c30451c548a39825ad6d0b68dd51cb5aea6342945cced2b251c31272abe9eb322ca0932fd592d62e25e4ba8bcab22eab5a9e2d624d5f69cc7011e72999634284bf8c161559179312508c31bf1a324d7f57c57d9b0c2ab23b43b5995dd6d093061942acaea199284b4830ca11731732859131a1bf5b58f0b51dabfab20ed1a3142c898f332d9a6633d5915930d77199152caa7a0d9af2c697553c0931594cce50cf58ccc97528457c6784cce533258cbf6fcc9ad604c89f304694ad6146642e5811592d4b5a7a17e1ca2b22e4c10214b94cc3e899664a15b45b5690cc8e55b41cab6b4a655790b696a17ab5aeaa39e20ad0ac95f44ca116a1065ac6655f2e4e51322a40a1665593c45ac5aad218d56427caf9da3466fcd9864c9363cbb9715e54b1210418934848b01e4ad152cc9e208b5e45cd5939416abc96b0b49991b35e5955cd7551d0d0cf026460b32b9975045ae63c4c98c985fae6728c11b3326c78d35e5471931931ca30435ec7b4e34d795941a631cb116d3045a8ad0bcb1a548698569825c9755c42dacf86785d4568a91721764c97ecfae6326c794f5ad45))
(k 8 15 0xcd37e78b6605aaca1da2f5772fc58828a459da7697f2d25bcbc876a8ac983b5793346e8e127c1ca4395ea38ce85f8c71a463902152468b10b121c498665710ad15272854ad25f826657c9d15a2be66ad24f8c69a12ca2642fc4f8ad5e545384066b465cc6317128e3259b1992de5156b384af0102ca959274a29c22c44c9ba13d2ca608a99ca2ce2ceb79791995fc132bc97ea285f9453345bc5954553c31aa9854cc92f2c08728b799acc8538d0ade36654cb5af2a28be76a2e15f5a4769450bf024c5f2c4b2a8a19317166d6f126a784c83993a3944695e1da0ed5c54527d172dcd3)))))
(br 96
(br 115
(k 9 16 0x58c2b2ccad26042ec25c549a630d6d0a3ada3125653d13d2da7295a099312332acadaba864c6e5a72b43953d5942ca4f8999ca7685d45e56d1daaf83b56d2ea5dd8905c9da2f417276adab88c9845b4e19e2be9994217f30dbf16d24c2f46e849b0a5fc69d9353d590dd2d26d56b1852f4bd2d4b59795b42559d16d37434ced0b6af2c58b597511334a5e56d665471631a6172498c30ed2b4b58dd07696b34d4759418634658cb9b4aac8439636644556b189594c0837658d5916eaf9471472b22dc5aaee316b282fdbf08b62d6b5a53d31c2b4674bc9810ad0c32f5590de95a2f45cad22b276b0a2d22f25645c8b51865acad1792b251cb597a2d66e8c48deaf2322c09dab2875818a5c976126394eb0eb2d4a10a397e16931ceb0bf11e67817c732ec8b08f34c2842855f1de61869b26b6aa60768931a604697a509861da5685a8ad6755961431c6242d55904f96aa99d61d64c8d290f37e6184f9a6b682662d4eb19934c61ab260404f9a6998c3564b5ad29e80c3564a12f429e618931a656aea7885d4b593274414734d770ad08b0e53b46919708f0ad2c58f326e88c7932a98f4ad6bc876817e63c996656d0468ad54c395470619cab5af2dc8588990e50e52e5b95946642e56d0d305c96b31e106a3b7a568568dabc8ed5c545)
(br 117
(k 9 15 0xc2a96ac887a8a0ed0468b527d851972f44a9e21da53cc797231c564768c31456cd650cda9e5157133c43466c4f989332b684fb0a0c95fcc70bb09f19a538df98e1a66784799918e6185389f43579031ce530a14230c49b32ac89987a96a24c6185bd9b0f133237eb7b46ac89985e96a64ad29e8b4acaaf86655919107698f60463cc08c95e5b15945e59d067b1e31e61863d97564b282beb2926325795a45a4186cc96956424c6055f5e45e472999302768cb84cdc115f17eb88b896a3bc678af8cf1de2d4bd6041765ead264868d690cd664cdb1eb68618930d78f133c4c8c95e433c13e43579332a5b1e01a50d33d792de5b434c72b0216d26467b322f2b89daa2aa630a192c08c0ae20a9ada5c5bf66433278ab21bd5146f50d2ea1260d286b6a63cd3886aea2eacb889b0a4f84f8d35b5d10e99a631ed98a58d364dbf0638b932ed984f8c097ec9aca1af197644cf0cf18b65d851de2e630ac798b32e4f86f46999eb28899651bd604bf0c0932ce8d398b5b5535e42fc1812fcd32dc29c933ec33617ea9ad218e15a66cb8b7a3a2868bc90d2c57506698127466d7517531d9d07b0f134c334698c924c27c871de2f232410a78a265f8bf98b32e638639812dd6d4cd47)
(k 9 15 0xb586189eab25acf116b3d42e25ad4518157c5e4a72d6bc9362eec58bc89b2d64ca8a6142a636899136a28c75e4c4aca8b8bb8768c986499aa39890ccb7e37ea39755649f186153564a396b1475d413eacb3a372191372a9876aee5ad79515173c4878b69892ca564dd0b70b7514f534c24c588868bb97211e58965165514b70bb96e13d2dd590b751c58d6b31c27a6386e56b5145c98616d28a10d57c9b2b221a26d6515f2d6514af2dc09b324c70c990634cb745c32eac8c8ad6192564a114f2dc4e863b32192a29866e8638868b914731d6d16d30c604aca7a302335710c718134c5c8c35941a65ad170a31a6a3869aca5c461a8a769f6159076ab25b4b922e618ac94b10f45d7705b50f30d6b28e1e228a8b8a2aca0bc9712ca61a8abb8519452ca1e261ad60b128c4fa8e66861852831897076a962b25f93e2d264976078ab26645c54b0f118f20d696145c5450bba962d23c4c95b45acb4979594c3335530c299a136335790b6b02594a29da1e222c18c4591e6042b666b2e19a6749e854d793b4b7b26a385a4bc85a5531e2275590bcaa6b299a34e334bb8bd21eb59861851e2214cd0dead25e84e8c313259478b3a13aba85accd1daa28618b91655153d45cd3076876acaa98832d619b51c2f476854883335530690bd20cc72ea2eaa28ba99d2da4f42f4cd16d19a2d5533c4a309e94b22c08354cbd33408aaa6ac8c7179514830a5ab21595b5530835acf1284c30bd09f3b418a76841a7a4585e5472ca5ac2f5711622ea3c44799217254d59334d333cef)))
(br 91
(br 162
(k 9 18 0x6343e458b261625699b34ce10569a6678429da2145a854af2334568bb1da69829c34d931767c97939406b1a529cd317644cf937434cc71860bf9753e4c30b92fe6987cb2618b34c34d935e4e70a78ed22e35ebc8d297908b9f2cdb8622e5e5a7175316d99a667aca0c339d8f05c4ed1a30e564c3958b0a71812fcf90af1c2cd8ed0ba89d3e46044e9526ea2e2fe2d4264ed39cd309919b2a4648729992e2768b986386697e898709ce17e5fc2fd931df17e69d8b34d793ac1c2518595af2de2da5bd9b0bcaca3e57f1790bf91e7cb46698728ba8f92e2668c70f934c73ae67da8e186066ae6519931867d823d912fe5cc3468f8bf11ed78e708f1ce68d8b3266cc60473b361863b443d7917533664cfb594d35dc2fc132274578b987caf22a45c9ca2f22cac58990a75cce10e2b1a7aa1e1da899a63ec30cb99ce29e17e53c5c4d1ade39ccc9a60bf18117e5d55b17329cd30a70a71993d4d333d0f0d1ade17e64dbf15e53cfb66d6b)
(k 9 14 0x6149091534a0869c2374614e75ad690e10b49f6b58eb1a73021ea21eb88b89f6b59a60adad2699cec681866e9f616b45cd31d639d750869c23745ac868c33946786790d3ac4343946350d24c999ce1ca2ea634d31863ad6f0bf9ce1a630d6b31d5905c9a62c6668b1a1a3b43b493336699ca193394e521a5bcad9a621a87ad60954345c8ed33c1a65c9860ed62c619d61a61d609524c2ea54ab669972738498499ce32218673ad61a65ac618e73ec7598eb28638eb0f53021ea2b4c70c92d2869a618e32411e1eac4886aca2ca5acb934c45c5bcdd2bc67ad639da32d658c6758b57cc75a4cc9520ceab25ac2d6709f6095266c49b31bf674eb5a49d15f05495e1f64e9ba38473a2a1da1f21f2d88a9061972c4aca312bb84344eb123e434cb95ac644c484a8308b52b45acb7b3a17261848b12c686785a9a630c4e86255f1b515e5bd771ce63869972d283ecc70c739c678bb8e7172698174b930d99564e54f413a33413a4a84a972728ed09d3745fcc70578d6739a60b934c5fc6e98e335130b933c57c29d7505f8c624ce505fab6668ce9752745bc5a4a706e94eba8539caca88a932039d75314728ba99a868c0ade0935cc898d331cb509d1ca7685bd592da1923746987c98f5c5750bf162b485d4b11f2c08ec8c0aeacd85c9ce999d613a17e2e64e9d619b5a44e99a0b9b3a66b320a94ccb98b7847a66ac8669722b2639ca0e523e638b597e19b0ed1c2d1ade1cac591e1ca5c89e93a698638b89733ac5c4d3058863a663f9ca39d753ed47))
(br 117
(k 9 14 0x8783c54b27c634d39750d35bccc99e1751e25c86997508b5a50d0c31e2cc8d999305b5331edbf045a9e6198e73887876a262b2c981a624d79515b318b0a7992514d98729453b59b33c53cb78bc8c9514c30c363d651852e25d44cd6d0f11a631c13e69a1a2dac5af22b234a1f2c89891896c4e505ccc29a6ac9e20c719e1ca61ab2cc86186eb3213327c4cce718634a2749334d694f55f0c908757c3b457c439924785e8cd07295f33467cdf9a6498479865385e45f0c319334c8f0d591ec79ce26611e604ed1912e65e4898bb56410c564c317608b326aca66738998c3324bf0538219da334334c31923c8638cd0cd192cd8e70c92b23b4bf0cd1daaf91618e2e2668c91795149d17916a179254f1044926564cd0f10ac9e2c689d3b416d2d5812d26484c82f88f3245fa8a6993e19a14e14559c23ccd24c5e4ed0cd5640c65a8a28be649a60530f534cb50b3b1e61831466902bc85c440a8a7685a9923c82f4284b52045e45a8b2abe49863d990c88d259d793b4624b9979564e533d5303d98e13317320cb10cd29c4b8931a6af9453b47884d8773245c86997a1a6708699ba26620c699530d329cc708994e2f2514d33349f17f08334c4cc69abe738dc8d29992ea1523c5790dd274438ba992c082ea64b023d81eca70b893e2d258a663323c4564e53b513066c430d6a98638431ec22c631067397e14e2ea2d4316a99cabc8665533b42c4d333d47)
(br 125
(k 7 12 0x14530c3354529eb58b1aca04930261aee186af94731cdd08b88b3b431c6698669822d170932fc28a5f99a1a65386995e22e5d8528bd16b28e5898e16b19a6385e56b51427a52c8f3e4c33942bc564564932ca514514c32fc22ca70c30c32caa299a186514bb14716b0b92fc5dc5796b51453a2e09d334c334ce109993d2ca514bf07c9ca61886861a8a5d857cc307b0a130cc9ab21ca41841a8e326b58b58b4abe53d6331ce7)
(k 9 15 0x394176b585e56b30c30d655140999c237e788b5169334664708249e23354744ca993e10f57c0e50e55e54543c638579e2b595330c1522ca3d5790b59c264a8a6245ad772be564cf0b58acaa6c696566cb58cd0ca95286864849b162a4b91262f8a718d19e54af25f89f54c692bd772a630c588a993e4ead231a3242a547664af2a4c6857976b88538c95dcb296b5142a6ac8ba99227c5b54705e5532ee2ee54ca73254512617e24c538af5acf11790852f2c589912234a5b4c6840a8a7889d16a7685484ead26e85b451cb5a8acc8b93121456e5650a9ad609b0bb24d532ca5ad450bf19ea3af21892de69d8d1861226bd530c33c4ba8678c30cf126a9b32ac9ca8b9a614522a2d4c30ac8a3aa65f8a99262e45b50f29e2fc1ac418fe5c8ac91621e16518f5b4f954c8f0478f221e5c8a9514c303c8a92a661843c670fe5c8a299e4d9ca1ca6643a8a111715930cb588344c5e4514990bf2a6079394c35648b31c2a4b58b90b51635ad0d16b1722d663b160fe22a39597063ac62ca18e5a9333945f02f872b1e3f91622a2ee594509ca22a395632fc594bc8ceada7caa6087ad663cb8839476af25ad6530c1da5f854872b1e2fca154d452ec2a65ac579362fc2b2312122aca1e1fce51592bc624a91bf159284bf94f31cc33c42f2ac874d9119e8b835eac85cabe4989f4cc1e2ac9da1a75654f15315928eaf8af8a917c54c24d5f27c27d4516b126a791621a2d629eac85c863ab2cc8b28b1ab25ad0d3943122d445a1ab4824c76ae25dc0debf89f51cb5a8a17f1bc224af16b15e2d6498be0be4f9e2df8264a2a8e5ac1da5643d56b2b651d9f23c5e4498a295e2f8cf94528e4f83c45e54551d7f1852d23663b5650e0b1a6541e2359976156b28aa7b2611e2ca498548a79794345a45e54514524c8f0dca8a58cbc972b5853cb95650f34ce7)))))))
(br 181
(br 106
(br 162
(br 180
(k 9 16 0x2e66e8638459e22de4ccc59a6ce8878f52746084e87a9821ea78afa336654d18708f1674af0b98f509d32cdd073a821222f646b720f56e4890e720470b3a19739c578709eabe8be972cc85d5651330cd196bab3a29e1724fd652bc0ad90265b3a63cf10ad1934f42b66490b675731753ec2b4224c119d372091182274579de558e20e25885cc698d314e4a9e29e8c109b11e3bccd15a0ef34c6d3244cc368af1a60ef2ac598af3c48d3d41024684a8789022c45ca7a0d2569ce0ef15e4e8cd0cd13a3d4568da70b5a024ce71f4b519d3c43d414e639ba4f45d41f4f16b4910589963ec63c7a9de6687a8ef1623749e98233a5f432e5ccb16b49d1ad0c59deb2819a2b5870ad34cf113a5d434c878ef384cb0f10cb3342dc229a67a91237a0ef59473afa2fa6e86689d0fb2b41c2449ead68da19d27a4886e9820c71a67a87ab3a4e88787093a568408f50f50dd1ea699223c41b4c15f46906599a0812446695a5cb82057b5a5f419a1c153cd365cdeaea62cf5057b5ab998f03e96a3045693d39d71)
(k 9 17 0x6b47cae619206999a608f96b4cc9ea63c7383d4cf0879ea698fb0f519a658709336741567a9de30e34c7f8fb0305c161ce707f9ea34c7d84e82bc3693a699c20c156c909cecc9320cd3bc0b507d244a7b72698c139c665732e41e2484cb0d31826b4f503c46ea42658f56e40af3c5213626a5732e2648cc866823d0b10f2dc29e4899e698ef3d4508b994f1de579f2be85c8649e21323e4dd059cd33e42cede97b6a45f5990d49a6cd867865cad9a631d0f0c93fd733d41a65cc34cdd1de7c9c90678ff3d426434cf9375a971c724375991a915b664f532c5f4568b939c6b4668dd63c0e72fa43d992646b4c90f51a63bcf9675750fb1963bc35a67ca9b727384c82ec69821cef2e44c996dc8658659530cb9023bc9134c5d8e51825cb7273834cb9032e69b4e1a6659ce4c8dc8b33957305c9ca39c77b1ecc85cc659e25c4c90af0cf21e2bd733e56d0d88f50b68da2144a982d6830db94846e83ec1baba9ced486a44692a704c11ad6e4909320488e716d6c4811b135a72807d65cef5f456a42dc97219a3948786eaea10a2ee4486d15e668b51322146eb621123d46eaea32e654ce9a905fa162bd8732615e19a558c990f2dcf50389baba92217d43d2134c29c668b50930b52cc509ca7d85dcb695e0a32fc24cc30a32bccd0428af2ac2ac0fa1b5b124cc91ea3260fadc861c933352134cef3e565))
(br 167
(k 9 15 0xbd3c5bd24235a4356917b0ab163372304e709d2dedc8b115a2742c4cd6f4f50558fb6fd8f5a437a7883d44eb7a63d69505850dea420f510d39c39cdcb7a63d855a57107886796f3bc153304304b56f457821c8588e6996339c0bd34cb199a0af334254f16f43bc658778dd34c9d3d5695f430a8a81de5c8c94556318535237a72ade1633bc73877ade9088791734c7d858d7d3bc3ecc70ef2d45f47d8be9a62fc638dd304738da0930bf1ba33c7d946608de8cbb0a644435a958c17d3bc9317a15a5f4e70cd3d46e9a6c586098a19a19258c6686097a778f51ba1727395eb4aca31219a7c8c4abe21634e7d99147c19a7caca1dec78c88c4ac6352644d339c2ac334fb1a10558f12f5b556447c55b125c5410f50c139c788d30ef06997a738739e24343c47a834cbd39c86b124c8b90ef0cd3d4c907a99a47cf95f4146878cf1de2ac17a858cb9de698c98e3ac6045b460c15f59716e64dc721a699ce24262c86873b5a1f618e3745f55b34c6b4335c12ac6d4be90d3059759465d8f5a575)
(br 169
(k 8 13 0x16d07397219758d6d055a667399d2e6b68b6ab2cc82fcf9172b29ca31e58c13322427499665412de33a0e763d9b0ef23e63d635b46f4b1afa7882fa73b3258c654be8c2acab78778d8acac3a2a1fe32a674be9ce5c5210738ef0e70e733c1a65e828cbd58c4e9decea2a19619a4cc9d16a182c78cd2f4ef16f2fc7796a63996b79976742d465b1e5ccf10568bd3c42ec5bcb98ef31c3bcd327423c778cf334f5071d9351c3fd9719363ce76144cc58cf11ba0c53bcce8dd0bf053adec29e2658b185a88b1772fcf11762c6638316314cf77c779a626656c2d59d30a1fe3bd971ba609ce12230e3bc638cb16f1de6993a1de19e2f4893341873fcbb0ff31c2accf1a61e27381f4f113a77b7a7aafa1a619e63ce70cd31e778df8ff61c1a65f873b1e0b3304304a30c12ec1767396a7f82adbd2fa778da0e7304c559569)
(br 163
(k 9 15 0x2e219d5c5990c933e3e43e44c859a3e19a61c99ae6cc97b5b40ef1322e5993528a8cc8993c490afa2e639cce832cf117d39c17d304e70dd31c6b4f16a4990788d35cc334f532434c3945a9ce5c8538af0d32dc5f8cf3e4264678559de242658e70ef33e6984c8f93925a86657d1996441993c47393268573090ae6d498eadaea0f92d4bd8434c10ef33422e6982ccb53ece56c42ead49910c96c45ca2a026cef34c679f290aca1825d44f4d3033c779621bcd302248b16a58982be8214ab15a7884f422cdd6d4c98cab865f4af069b7a37a7382cc9d0e73045786089d34d3d1971a62e2c8aea30a5d418269afa2742ac2f57530a5f4f115e335c73d42bc6989f9152cc5689b224b51226984895e12a2243498273899815e999462adbb3bc5f4335332822bc34cc71821821a664d755c4f503226393a578af8af22a698b5171334e10b504988719a6995e1661a6b88c13d4c967433c898608b53266a4e70bf42c334fb05993a0b317a539e21c213a789461923c4af0f12d4326c29827fae607799a31db719d1de37a6b478d7d1b4d31151de28c6682f4ef34d750e717d21a375753040d26098a1de1c239d1519230a324b50c91c2668738b3304af59569)
(br 160
(k 8 11 0xb91125e98f19d614614224bd5945a46155918f2c6b6aea7786146153d1a71855b46d4bd5d5590b8aeab19ce36a6741966eaea0f55a4acb0a4e83e466559614b282acf90d366575069d9730aba86758566467462d69332b19de66877aca2da73ac64f4c28362c7ac6ba8bab320c363c2dcb19f6362b29f20558ff36ae4b1eb696518f61433c284ff332b9aeaac9ca17519acc831e9eb0a2c664d6321e5e873912ce8cbaeab485d4d498919758d9d26417ab49a119333a5ec2659961432e664c2b3abaab20e50ab724ceab258c5d4995b4f1)
(k 9 16 0xc38998ceab22b269869833a63a163fcf557c5642acef2bc9d063985172594266ad8c8abe2bcbe858c5931ce71330c736e1a699ab277ad25a81ce1ce698e76748513a2d439d8f0f531e6e85e9f6af8ef15f0b92bc4a9c31f60c316a578e73bd595a4c1017ee387fae6d687f97d6746b4bd02ac5990ad68c397adcad25b4614b48cd96963c092b486997a61472b3a30a5a5730b505a97a6156939d590e71c11a931ec2832c6493ad6ad2af9e22b633cb48b49de047afe3bcc3ad20ce96616669ad22655f39c63c39cb8b3ab1866cef2d218f3bc2f56932c7d8c29911850b515eda8b71856a56939c5a573565150f10f1182cc8322ccaea4c8b91892d43c42dcb55a428c5d42cd6939c19e7a8b49ce698b49650c92d2ba98e858c9864cab28c5d4b48cc96939c594f51691e2264ba96f332ce9a677831c73864cb4b3eb9873b0e599fe0c3b62c482cd6d22a6159905d8d3665750da9952d426c5d8b7675690ba857ad278829d7517533c6746498e7a85a478966c78b68ccaea33ab49ce858b98ba9690c19735d43d56931c728bb2ccff18931e1692ece71755ccfb57c1cec799d0b331e33ece90b0b33fc7d8d35d419aceb3214632628cef12139c39ccc890b3a1ceba9a6cd86f42bdc339c594fb11f30a675990c28c99ce31ecf97b6f4264c2b3278b2213d3c47f8bd0e15946742acbd3bc594fb0c88c11e29e8ce8c8916c28608b52fe2fcb739d695653f))))))
(br 96
(br 162
(br 220
(k 8 14 0x3b45f5ad1812f6302659ba1ce3756521a2ce7face31d0b3b43b4e70f539a2b6769a618e1967f8fb0e734c76ada3fc228cb0da6e8d31dabe815e72872996b68ef2259910d33a37448432cdd5f4374434ed1deb686d43fcb98cf434ed024cb5434568f534c284d196f3741b4ef604c90658b98569ea6986999e3fc7d9920ed2a6649de39d710b98cb34c0c742ccb3b42b6659ca3027783b50d0cb5b599076b324857d0669f634c62cef59410e42ced5c42b4664729715b45b5650ed2e2484598ad5f4e72e41fe33e59d0d12163ccb17331c5cc22ccb1da678579730998c332d0f055857986878bda266786dcff3ece50f51f62e6868f134c33c658d31ca778c9833ece91a3b4b69ca1cac79ce1ea1dade8738f534c5b4ef5c57910f1990438f51922e4cd11ad68ccb3a77832c6d3c41c12e256afa2e215a3688d6b416646b3a7385897d0ab19d39c468b1664dd013629cfb214dd19612632cd343569)
(k 9 18 0x37432cb299b43415321a69bd23759d0f52e635a326434dd1da3bd650ed0952caf4b02d88c0842cd33d477ae21535f46197517533c1766e9ce1ba19a7a86e98139c0e737466b9a1ea39d7d5d4b10c31a65cc142868ef0d31626e8d21ba1ba588e75f5650e70c0afa77ae21ba1ba7a81b4ed2ea12ab996f434698ef35a0da76b8ac086e9ad6741a660432d8719b63cb98c73b477ae20ff18615243c858f49f643573374434ed1deb2832c136668953d4d31210f52e6b89da1527885942fc579961fe6390f1f6549213757d32433663cdd0ed3d45bdcd2ea07fae63d41fce73741ba46b3a5486e8e725486832ce706589d1ea3694f34cbab5a1730cb0cb1ce6e89d0dd2cd817041fe6e8d325415b374cb0dd39c7a952be839d7d21a0af3ec738739c11b4869ba382434ed594996a41ceba81eaad8d317f17f6a4c59ba4cb025c434c34c2b66e9ce39a7696d264b8b0e1810c09fe4c9ba0b6b5a4c8e2ae2768ad8ed0dd674d696d1a75d465d7139d730659da39c39c39d812c41b439cc09ba302769320cb1ce254dd13ace8374a91ce0cb374992e27aafacc832c3fc69a1a33ced0b13941bd7a432d995f45f477ae2604f50f4b025f4e70cb19e39453ce763c1e2f08e50ef073aa6699995f59d16d1a65f42c4ef069b6a6c46c57d3b421e618b13956506986998e332264ff19e768675210ed2facc856bd273833d0d3c439c6a4f48d2728738e69dab8ae6bc8be8de8b2afa6e8375b109e9cebe834c73b62fe8e29b50374c739d9d0739a61566eafaf4952156868604b99e2274618f505697331e3d46d39dad0ad21a27a7799e2fa4f42a43686393d254468ad39c668254e73d438239ca933204eafa11ae2952254dabd26e96235a3d4578cb0cd3c40ee778cb13d0ad5f433456866a16d69ea698b29b10950af2ca7f84a9f6f481b4ff434dd3245f45f453dad60465856ae663c42ca98ef0d695a4f4e70ef334f55c569))
(br 167
(k 9 15 0x62d213022426056f013a779a60ef32c0eed1885b3e699dac082b4b92c673afa37aac8868435815f4698c2827423cbd42cd33d432c3346e464d8134cbd0ad92a5bc21ccb0c733c33432cbd6e4578658ab0cf34cf55f4ef0d30bd3ecdd0788558cb18b10e698c308b54cbd10f2e5bd061b7a0832a4528ab32c5a8588a915669832e63ae232ec486286398a6594a18e578b1956dc81266396a18a559623683d5bd1b965c51cb51bd33665c2d59356c6e5792b57d0cb95631cdd39d69042cd33d47785e9ca3162f4e71911865646450b3345e44e85cb4ed6869a1a21a1a642c588c31ce265912b26e8778d30cb1e22b4e71970c498eda9ad37486ad23021ea698d68f53bc3d4dd04c99f2a4e70698dd42c5c4e71620699cecbb8eb480d32f4e389d3d4c0b6a1eaad8c9adec4afaba8484e706e4ed6446e43346eb528a8625b13956f0b91ce3741dac89bd48439db1189395630b718e19e31cf50bd0bca2e6985b8d33eced1ca18e32418e649b15f45c9de16a31c5c97d39c1ba5f486b62c483d4bd0c71895f4e71ba39486a1ec086c4ef3223946c4c89ba1a95f4e75d431c54ccd030cc73ecdd1ad1530c715662cbd3bc42c31c628ab3bc3bd8b0659debaafa3742dcfb34c6242d46296219634c398c59560a965cc998e5e818e2f5b9162be862aa6568a98de9755f4dd17d2e4e75a565)
(br 163
(k 9 16 0xbe816abeb02d48d8981644c286488a981181172be8beb32738659991a639c9086f4dab022bece9927686f57d3bd710c397b0b319f39c1ceb8a16c09721a61467f8ef15f37e999ce1fe6e8558b116e698fb2cc39c54db96ec1ce5c8768f11ce4ca16cc8b886eb7264ada3320bd1ca674316c899b71581332b69855e40e090d374996a42c57910d0dd2c5991a90992f2cd873ae607daf2588990638b932ce70d49ba648738f134d5f6b41ea6986487d8ff264dd1de1326a4e75f42fa6645c9ce1927aae2ba85d4c70cb1f62bd7d17d05e8ab5f4c70b10a35f4cb3fc0c931c23cb73d4d30bd0f51961924986699e19e5e9a678820c8f8ab33c20c234bb94630aa99962fa1b921c648ab32c2665e8c91565d59d05eaa6324349ea699de1b505997a7f9991bf2b5bd1bd1f62cc22c9995a15a4482c48b32c0e65885e9a35c4b50890d208b6e4cb065b4632edc8c297f32e63ae208b0bf24c4496a588dabe8196638f10cb5f4bd1990b15f4ad5d42fa598c71566e854822cb898e2d5b5172049b4634c5c96abea7a73ad20fb1fe6e862d813227681815f4c734cef0d33262fa2fad8b02362435752f6d48b91810dd9de4842bce52e43fc28d811933bc18e484ef34c604dd325b91751733945d45d4ef34c5d472b265ed790a30a99463245c99a0cd3bc2ac5e8f519e5fd7d0ef5bc8b9a60ff45c22c8b8ab32c1567f8c931c31c5ba166e831cdd1a67d85885785e8dd2c4ff07f8b56fce1afa19e3fc368b505a962beaa62e4e75a565)
(br 169
(k 9 13 0x7385e831cf519e45cd30ff32467b025e4315993b461c7a8bf37416ab48cc8c39795a4cb0658659a6b48dcb7a5e830eadad2c09de07fb6a56d692f23321fe2243fcb519e16a77ad2cb9cebe8b78ce99319958d590b96040a72f4cf23e32c449a6b78cf32c674cd0cd47c10666b1e7785e8d30cd0ab34cef3d465c47c7f95a63c1fecb98f2f4c983fd975f4e75a41de3fd33395850ff0c8b2e11f65d930c8b265f59f19363ce70438cbaf2cc9de0e497931276996858ef18e5c8c917a5a8639793b42ece533c30c2e67f8bf32c2e67f98e6e86fcbe9de698998bcb4e336c997d189332cf9cec080f147ce765c32e724e763cbeac6b6830261ccb3b466cb78659211cac39fe1ca6786796f34c644bc8dc97263cc48c899758c3127f98f61ce70c885b58169c6058f2dee186498f072b225f56f0768cd17272ac634e324c799764c73587179315b13bc2de658b797e30c3fcc70ff08f96630c5db2e172c79ce2fa6782f47399e374d317d0d49930d362c832f462ccd0b5314ef5a565)
(k 8 17 0x39c34cb199d3222fa5a8e48d362cc70b33c45c9ce19ec78dd0639a60cb0ee639ce33cf55a4728c4a2a17a34c14a2acd485e96e7398e3742f667811a2b4e733a63c5aad264cbdb0a1de6a4bd3c43bc73a2a1e218f39cafac65bce55644541a633ced1ca2e277833c30cd31924ccef1babe8779e2c08604b29de18e33c779e2375690368b530e0559dec3b02be8c38992b2132c09e273ab60459562ece70ba9ce5f8b70ef33cb28c98b30b36647798e27a0e76656d073962625752ca698788f519e1727383c56917539cc742c374b98bb0b69ce2ea2cab49ba599fe0ad9ce698c18fb1261ce6998e33c3b42f429cf534c31234cf133c0b33c5893325a45c45a97273a161765bc2ec5d4e760cff57c2166e8559ca2ea394ff0b19e23b4cf047d630a128c5e99e778b282acbd3bcd30788c74546652106d45a98e9ead2322c984299b1ba306639695d4e75653f)))))
(br 162
(br 119
(k 7 13 0x3341926995248472870b322cac9af2b298f30e5fc9b1795dc5958d1995b42d43c4a90e1186668789213245e4e56745d064c908e56e5793022f2335b10af1a60cd3d4bcafa4f44ead20548da2ca5a9a6648548cd0cd0cd2a5690a93259d1c45a43245486499319ab49a627450468cc98ce99ab495e1a61a666b322ca1a6bf86b5691a9604cc8788cd6755b2dac390a0f519abe86a57d324a08c78c9acab48a0af25b575)
(k 9 15 0x1562dc668dc9530679522e5653946e8469673c414e64a9e2fa4c86054f5fc224bf0b397e2cabf8ce95e2f22fab4a9e709a63d434c0bf264d3664549ba17934c34c34d792a42bcb930e72a2e13316d2f2a39725e44c97533aad8a38549e22ec3c55b05cab62e6bc9ca5fb3e16a499a656c56cf115b664664bc9ca2ed7f02a66e9522f2788fe1161762d4548b91fce563c0bf3948b0e52d42cc728bc9025d8b91693322f21e2b99ca17622d752a4cf0a902a4f11864596a3262faba98e1621621ea548b924c2a45c854962ad9a6179634375812ea72a9e73853c29e538bc95e7085c9da6685f98e17531ce71771c23b41ea374b71521a12ea2f94ea782e49315223c53c9939c2a453d711da3845e4c75bc29c428ed0891da668468873745c8cc8e1264bf16f0e153caf34c5bc14f324a734c34c5d4bf31e53ce70a933c579e28585cced0c39322b46b4a988119e5d4c93c44e82b6458cd83eaea679e23846e9521920fa548bb1ba5783c854c58b324c82ac4cb52153264a0b3216e13a55ad26e8f51e232628c5f85a49d132132ccae6708bf8850419412a456d695d45d499153326459ce639fe17266c2ad770b9aee5b8cf177162324dd069885b32be8ccb7232634c99ad22d21a35dd795cce104599e788638ab1871735fcb719e7a8366ba8cc97922d9f0b92f22eabba661cac98568569622d467cb934c6646642ed755cc5cce50e564db70d30589a62ec7713323c1dc47926c38264d35fce7019edcaf23726182ad7963ce50434f133d731b934c1565dcd32e67a85f47a98f6645cc5cdb118d37a568395931b1635b95e4e11171921067f88999e30cdd59c5a42fa69834ce1635b91e2374c086e9ca1a709342cd3326326ad9cea782ec648af0dbad22e6579526e8d30ad192334192698992a4132e09ba7a8588c915a26433a32a56ad2548434d35e4e10ba9422d454834993152568890a96a4e55950f))
(br 160
(k 9 16 0x1de5e9a627a1a6c29ea17117a7387f8bd3d5750ba82e6c498e0a397f5c4af98531d9d384185384c73d40c733a70a161996750f19d374d35a49d0674c72f42b416e568c4b6a2a6ceb1a33a9e9c219333263aea13a1fe625751632d2cc8d33744f4628ce9750a9ad2b197a779520e110f0f534d991da172674675993bd85185594564274e1024aa62e4ef10b1c23bd991bac68618d31baba99a2a62a42cac6b620852acb916d1536358918510e58cbc98f66461c638b90a12ad750a7b1a15a266ac8a90b96c5a716d05aaf231e5e4ad0ad2e45e4a91791722a4b9b126a58d54c614564c28a92b5990ab14f36668ccf850b32638594ac98e2c6564b969d7539c312ba8baaf26e4564b198563c372bc98f15931e5c8dcac6c680d8b72d3ac65cada2eab2a1e728738e51a613a22c698cc8e50bd152ce86998a6257954c67433ac4af2b182f2569ca6646659d5643b43b42f5692f6c48698c3b7ace9692a472872b12234668ed6c4cc85a8d899d37253c675690c517aac8e2c685ed8916f5e45e58d17b31aac89d31a22ced1ce2e439c79152cc854830c8922c69ad2568c689d18d61c635992658503944cb62d4819eb197a274568b905dd9d58ca919d15ac2ad26341692b4bdb0a33a5eab29e85fd6316372463c152c497958dbd1b133abd858db9312c3815ac28e5564549793922c60d272867952c48738e519e3bcb18cf9a6a9b1ab68858c7a1e3fc0b521c7d18d1595e4b194f19951cad04c90e5e9ce1ca0871a4bd0bd3145499e1471f42e44c97a334ef5d4f1)
(br 158
(k 8 14 0x7385c95b17d15251c51cbb9922e4ef34c58c57cb51ba0a39653841c273ab65486385f4e72a4f516f3742a41725a9922acef34c11e45ce12ee16ec4ade2eebeb3a15f15f15f34d0b6745dcef31c42c0a9624e131cf50c49522fa699ba4ead216f2be5c9890308434e766d592c6c685986796f56d8139464b022d25682b5696b4bfad25bc5a5876746e56d1816542eec08739a6be85c8d493215a5f56963461434d8d0d32f4728698e539d5918d0ad5a45a45a4e738617a33c72b1aceac630215210a22cb916a1fe56ad21da2b4c90d3265470bd1721522bc698548ce97d58c2d58739d6957cf10579de3c45f4789ce02fe5e9a6be9ce0a92d2738c73c434d6f56c45c7785e8e52d258ce756515)
(br 163
(k 9 14 0xb9a662662a44cb3acc86e4f10b33943bc6c4f13242e4548e5665812f6242073952c09a619238515039ce1455990779522e4cd5c415316a31c54b021a3322d899f3c56d19d2e6ccaf20b78f118e859a60a7afa698d986cd5f322cf99331c2645a91f2ee1a62beb999331cf139c0b999339cbb952638cd1a66e81a4d31990f12e664cda840b32bc9ce7287399b30e5f4ef5d45d42f2ba98e1735d48a88a9ea3b47796a698cd069db9604e50c89da5f5936c464cc08ba9ca1ce3bcd348469ccd9150c75d4908e55bc4541de908e56e5871152ea3957b594156708e705e8c522c2f48697d5d415214a2f5751a427426673952409ba32622cef0778afa162149d384c706721a29c33ab795e17e6386659d0b12ee6757d18713aa98a9aca778be9652eeba82c48315361cf517d2ea31cdd3342ac0a916a62afa478b28335b92cabe84e917274af19211e54b3a2b4e10cd2fc13a3241cece9521ce5e8cd23c579ea19233a5e86489997a3143242c4c51b44e85aaee5d57d05d4b121c4999a7785f85893a31c45cab374d308b19a1521b9615875f42a4d30da699566646e5875f41a65eb0a1ce8685599ad88850548ca844b0a458d339cad0858409ce428b998e10a6485ea3e5dd753c569)
(br 169
(k 9 16 0xab334ed0b9b3e2ec9997e193594395812d21ca49a9e18e31a05f952ce89d18e1f44eb122de2ee5fb3a173274850bf334d35a4e102fd99334334b998e18e61c334bf484ed15924218e0a9334bf5a4dd0d30d310e5f9e285817a2fc54ac6788e533c67c116cfa3e2c6a786359f16d31e4559912158cc397617a2b68a817aada2aa79a618d58c58c53cc74842c661cbb454216c68be98d56c56c17d5c58d53cb6b3e699521a7634b498f12167c29eb498f14f5f56314f043ada216132ada9ec082fa62a9eb49a633e63d872d447c2fa3266656d67c8b2c619338e3f9992c618d22c22d690b6b22b1a3ec78c68c297d31a45a9e08b17d26d5b34c635873c42c611f6459311f18967d815b42e6e78c98675915659f18947c64cb9b1e53d8d05cb0229e63cc4b1a31adbaca61ce539c2b42e6638cc8c739d210cf9ce5a8be8908dd173384c727407f39245ada11631ec2ad218f39c5bcbf1590ce22c51b32c68ce985274f10f161cff1650b79bf34c5b45a9ca1ca34d9f6041422b610e63c7f64ce51462b26686693a1795bcad86755b16f5e42adbf1d737e49b2669b1a16d31a6685b5813326982e4d32c63344e98d3c40b919ad88c75943323c55963469c999810856356d3959116337a634d886245c8b797722a4c836952274d32c6c08ce915664664b19e2be845472aca615871870ce8678931465e8dfafa78ac6274274bb0789922e412656c7d22e5e8ce96a698ce8f118666839d8f1950a90c799ad8b0a19a1e227426c8110a5eb3a645874cc17a1e20fa5dcd30d331d7d0b114a6689d1c4c55a4ef)
(k 8 12 0x3bc9089d152334564e5634216698e560458c69866b22ba85587692616e23ec6ad2708b29ba2ca72a1e1a65a4595a73bc15ac886456511f5d4b4b2631a4982d4b486e95217abab6ab19ce638b18b1ae2c69a61a6699a6b4b1a19ab29ea374117604d33b466c61855b2659433d63185302594559a6778c48669de375751591895d4e55bc18d26464db145458c8a82f476856ae25a98934d810dd06e9521ce56cd362456c678548d339da95d42a442c5b89d15669831254ac61521b4d30af2c666887989274e10314ab34c618cf3bc2ac22cc98418c52b6699525d434cb50ad87d2a45a8ad1931e768cdd8f55d42d56331ce75a57d10b0c7b1a5bcc30e764c634d30cf0c28beb1267867b1ab18779a618d312b197d17d34ce75a419e30cef17d17d58c2f4cf1931a6ad9ce34618539db30e734d0b5d4f1))))))))
(br 106
(br 186
(br 160
(k 9 14 0x1b331e2e41565b461063d6d1f4910911f639c7f95a728f16245946f463d6d1b4675710c7b16c2828e2dce72d45d87799a5e8704cb17a5aada2e630ac799d3c43dc3dcf51961e25e93a1022f4dd16415a5a8cd2e56905e8c2956b69320738f75b48919a7542b4e732e658fa59ada274669420c72849139438256866b0a7346e85eb6ad987398515a0e75b4bd07d1722e6489422c8da972c7ada7289d1ba0cf172244e5334ab07796a2440be21e0ab34ce72244c96a5e858cbb97a3dccd02f5a7704b4b0ace85b4811cd33a2da8780f439c55674c496d264bd05e84cba23427449d1d12b59d05e8b2264ab614f156443caf8f558c3d55f19e45cf5514a38af97217158dcd0c1b1e57d9d33465ca38b899a28e0a3996bbb3a39ddd5a43d45a4224f16745c8e52b418e7f82c448ad22c9ba172030cef224cd0593c59d19d375596641a6ce8b1863dc95656d0b9848aca6e8b533aa287d93a0bb2441595ccb196ab685659d274f7024ccf05399e5ba1e14633c66c8716acd91ea38cf13e1ea409a60b526c679261121126755916324cc33bc14526642972244fe88fb0a5b45ccb2b3a7b99a1023ec33c15ab995e1f68f856aca668c38c79565e8408b985597a30e699222856d394f9)
(br 163
(br 137
(k 6 11 0x32a14e659e20bd1967885e917332564224ab3941ba7caca69843559060848afa3942f4b55642dcccada5b4be9821a6408be96a5c45f58f5a53315f172182b4b0e738538594f945ccf)
(br 115
(k 8 13 0x21a394b883064da1a448d48aca1a4c8b8886912b48449590af97a0c9b6a5ead2063ab2c9afa69818ebeab2c1a9e05e97d3042f4d36a42cc5f4d3306306b9ad2c384496917217f0b92ccc11ca1665fcb50508b35fcc716eb98598b724c356728b318e16660b067d8a798e32c204f711232e5ccd316a17a5f45f489305690a115a3326e8638b51cace8488a11215f4568d20912b45f4bd2242d4ce8bd3055919d15a2facc8ac9ba0cb674bd0409bad493215a1694857d1825c82858531e664664cb0c1332564b91732be5b866cb70b763d695b533)
(k 9 15 0x6a47787fab62ca8b87f8ef5a43bd4f11718b1af2faa799b14f5fcc99a6f1857cb49663523247c9990cb5a4d36cc3bc3e4bd11f3ec7a96960c57c3bd6931e1ee2d26986498e7aa661a63bc1eeadb521de3dc65867cd310d1dec9ad21a63bcf90ef6a54f1a92d2ca8658c70c99de182b98f128c5cc3e56534c17331cff19e34cb345c2becc8588dd0ef1967a87a912b485a4f71693d4c915f3e5330699f22bee48b2864ae6b482dc63abe5a5993ec4d11f1ea4cc53c4f91f3ec1667d81ec285a75653332659ae62e649835ab98f15a4b29467f83c4af16945c45d4f14f16529e27d7f3ec5651f34c0f128cff33c3ec2bc6382249d14f16ac995651833aa58c728d331590c9ae256cf52da0b55651f0f52b23e4bd06cd7f09328ccd17d30ec98bd594d33bd970ef0b4b0e30e326699de1467f94e2da1deb482f4ef1ee448990ef324c383bcd33e4b50a30a331c12617a7cafe1262f4b284999a519a61ba599f69f84982d260c4c9feca8c1a2e0f9594fb2cc169594fb0b2b361f64990b6ac53d8b0b49ea47c395650f92f45a4a7824d653ec658f523e668305593325a59d6ccd314f0bd66c13a77b0629e60cf71833e4a305aab25a44346391f56c2d265828d5b0a35a424c3e56519d2fab49a6132559de0d32d4674a33dd870a30f732c638b345c34c5a469996a7b260cb5b4af83bccb56465c5656d2be16a2bc61c659deb48779321a67cb3a14b3bc5643dc24c559771ded7ad22da3bce532c8585b9f6c782fa2c8698f71a46b4c95a4f54cc8f)))
(br 167
(k 9 14 0x48431e19a5e9eab48698e71692f4c10ef0e50be93631cef146648f90c128a7d8c721e5bb061f25f42ac7bb1e6786984885b9826ea161835f4d686097a43416a4348931e17a17a60afac485a9722c632e17a434569a6112c9b662c6c7ad273aca099684c78d7ae21a15945959131e7c8c91b32ca32ec7ad21ce197304694b1b523067398f26458c7a8c9ab663c204c4acab482acf514630c698af19664864d6531e7cafa8b8648630579ea3c50b0624d49ca47dad0b710b5fc3e46d56934ed69ea6986187287296e1ba60b5a7d834c23e68cd324c3d4b707a9a6638659868790b0b71267d91e1e23040b524286926182be8394b92dd891651263461a36bcd3266be856d7d2dcc7ad273abe1461972faa58fb30c23e15ab29ee17b3dd7d18e43c5942f4499de67852c63d7d3bc5950f30d8317d42c23d5f0e51a63c41a6d3856cd98c16bd930ab63c65c34cc28c157cc7b9a24230430439b9ac197a1021a65e98f30618a2f4c1197182b8afa040a421725a8b48ad224485930684b9356d98e0ab6489a663c2ac5a8e560d0d1330af63cdd39d59)
(k 9 16 0x35e5f47aaee1995f461b1e1f2382be82eece9f23826a4dd7e408534cf91ea2b5675946a42fa2645f4d089932c27c409cecc8d699259419e7a9f28bab60658c9aca3251756cc79832ce266bbad20be8b4b0e7aaceb88306cb91f30c0c2982518e530d8f0c12ec69cbf98f18273831ce71820a360c44c65b1ed390d1a75b463db318367469d5b0bd304e718334e176c7856c9332c3c4a33fcb519b0f3afec1889b4e23ecb8394788c1183674b51975a58f30da30ce8674beb2ec78cb3bc394c78c35dc63c39ac7b0a32ebe8cbb3230a2b45a8638b52f463ce50c797a374c169c2cccb98f5dce70d398e28c23cc30e52ecff4cc0b51ca44c9332c678715a7352ac9691596244358f0adad26257d2d46a4c48bd34ec2ab2172d0859849996cc8d3b1e3323057d4cce702f4d1a1e78868ccb19d44ce530c142608f10f12f42e4e50bf8e55ecbb05e8e523c5d8e72d415b39cb5056da33c4c332cff0e51a608f47cbb11f31c133332599ca3045fc5998331ce73ed5f17f31e4cc304304beabe33ac79ce18539caf8ff1f23bc2faaf99d19d5fc2c673873a3ed386582f4c13bc32cf71f2c7b465a8d397f0bb57cfb0f561d7152c37a4345e8c11b539cad8da8afb82ceab219d19d6d5595a439acb9830b72e6adb1233630644c2ccff57cb996916551415ab2839d6957c57d8907c9712b45bd9d19743467473ab62d26756d564b56542eeb295f16516957ce71de1661ca5d9fec38b88b8ad258c58c64cd18b4ac6738738b542c68cff56439c39d631a65cd5f3ed3f))))
(br 162
(k 9 17 0x196b482e44c8578e76fd991f20cb4cda1040b322664a8cc8da1027887798f3bcc71a67a9ea2bcce902659ee9981ea369968b8e71733edad5a43bc6b58f0d339d4f0cdad2674d09955bc2d478ab6a384c8c90c10955a4204304996647c9ea1323d5ab0a353c32c32dab59c1feb38b3996c78166ccab62b6b49ce0ef1ce3e43eda15b40b34cc1ee999a67a82d4f72265782ad331333bd8f0cd9a62d47d9ceb486a43dd991824c8c38a79a67888b94f6855b51d7d05b42559d51cc1833a999833dd8f0cb947675995a4b794f2cea08648f9173056ae663dbd1ad15e62cf50f7057a8e738f55f5690af4f41333dd171a630c7face0b9664648f92ceb6ae21ad2443826e8da06e8da234c125415a408374c125415a408da2d4214408b56a4b885dcad484c91b12e41823dc6d27e07ba9e1ee8b8609f636bc61862d4a094f2bc5bc73b16b4828e28e6cca70af3165a9de698b7051c5bb4a698b345c34c34cab43c45cbb06949145cd9869aee36649851b0630eb99ee1771262bcd330c306214cd1b1394fb3e565)
(br 160
(k 8 11 0x306afb3a27a1631a16c5b91b961d6d0d9aca2be3dd3d1c90d328ed88559eeb69f25642bec2b3272833a4c97b564c48af99d15f3322f66659d2da6e4990d2b3ac489eab2c29e22ca19a19aaf8af0cd62caf266266e195f15f6658519737e78b3a37430a2d4ff1de39c2d42bd590f557c1ea4ea8e698878950ac97aea8699876142444eb321996744a873b0a449e20cb3c458d330b92bc1767a8409962bc9d3dd3d1a531e28e31e2b263cf1614ab14761c1cea3b3a0f15642d54731e334bd5b569)
(br 163
(k 9 16 0x6658714f5c461cb88b8b32af8ccb0a1a33943954b1f23242e47b86fcb911f61cce8ab39439c34d871ee4c87d98214e0ab32d33187264f115f334394f96656d0c10a74843ec13653d210e52d4d33e45bda95943663045ed15242c28609215f47059d19f0b55bc5cc8a8f71ca4857b332ca85599d0f71461466986998e8a8af96a132614cc9820e76646655f2f6729f62fa5ed4f564274950da614779a66746cc77aca5cc658659fe1131a6738594b92bc5f439c70c3dd7d63caf0e157c19634ce70a33dc77b3ad18c38d1afa7896a17d32c5787bb2619a6146e8e18335c33d470ce76b43c67b8f521632611ce70ef1e339da35f4d31c30b51dec98e1b1e51a9e1ee1c234d5f1733c42cc789ea8b85e83347b8c178d6515f15f2cce73ec17d3bc5590b2bc204578638d30d32fa579de102708f767436677877b1e0da2042fa4091e7b9961c25b47b889b0ab9831c778cd99738669afa10b1ee3bc1a4d35f4334c96b4f54cd69)
(k 9 15 0x1870993421ce3ecce85aadad18738868a7484cc878a16caab224226657c1a6af8cb06996342ce718b1e21e2dc8b19ea8bafa37e2e2cbb1eb48c28e7034ce7435690336739a6146c7ad21cec9afaac85c8699f256430ab1845d7d21657cd30b1a2e22e6990b33463cc587dabe0953d50b0fb17a24c314d339cc10b50c79de66986b481322bcc360c2fa5a5633428b87dabe2b273a2a0d357c15960cab15905ca1ab489934ce705c9a63050b4856553c0e71ca8bb323c45cc1823dd331e2bead209d5f41a6be8be8e761c39c4eb524c8c90cb1923849998e1e2658859a67a83c4cb63c73ad208117d24c5f4b739c7f98f1870c95a4f12d42f445cb185a85aad2c39ce8a8b18e2b0e72abe15f61c7b8395876c422e6c55f3056510b2be2f622a16e7b81a6afad20af67460ac6738498c299639c5e8a33c472b465a8cc8ce83fcf15bcbd96368cc35653d04557d0fb335990e71a630c3fcb5192454b8872b129e866473a7ac281c25d9fe1e21e27f98634c7d82ecc199d1f65a94f39d6902fa738e545461cf16241e2878e71f63fd991f233ab4ada1835a439c57d6953c31eb4844da33c4c33323060ff392d18559a30c1b9286860afa7396a34634677986c28af839d150e75a46655f5f4fb15f1ce18639257c61a2a372b4b460e73ec59873b7eccada0b51ce60cafb461e21d168d9930d9d5654b)))))
(br 163
(br 137
(k 8 15 0x2ee19eb28b29775641415fca91722d45b45e9a617261cbe8d798e2b2bc9822665645b579394e715f2b2282b485cc5e9a663d790a08b6af2a58408c9a82b485a969564e73c42da7395f0e55648b9410c7264dd04fafe28208b136c79ce17f4cc66cc78b95041e2a594e67c9f05aafe61cbf14133d692de2f21af5e58f04f8a763c17e73878a82d78a099e19b27d6f5cc2645aafeac8998b994e35a1ba668a91828696f172998c794e366ca93e14e16a2de5385393ebc84cb0ecd85a5870428b5435792fa2f25c9ce09f3c42e5995055f17f30e2e4be90d17f31c17a10a54a1a35a5c8c75e461d6f594eb)
(br 105
(k 9 16 0x5958713e5e499866a827787b85957d5a4f50b72fa858e516d19a13e3265599b2822fa2acb13bc8b8e50b116e7585b9ba3c83bc1d6608f527c5f4c91622dc9d0a73ac9f117264588ab0f542c39427ceb18c5b95a04093e548e517d5c45a4bc94166410a7596e13e3bcb13346d43ad7d2f45a432ab4a8a31c2b2be9322fa558a095f664dd76457c29d6910b5e417ab482ad693dc3c4c92f27a9170bead26e8e50930668b493a3c463afe18e3c55f0b99e2bc8c9a9e4f8274b70f127cbf3ac2cad98649996ac5fd9b14f14f5a5930d4a9e18ebcab65dcef6b465415b6b49d073545156369bad485e9995f430e5e8ad3c418561c8bb3629eb287aa1614f3accc962548a797213e2b41e24f97a35a2f4b10bd42cb6831cbd5957904f9d6216788af95b29ebe9170be91e7b83c55b15b5f45e9de5b4c960431c1f48b11f29e26445a8a2dc66c53cac9872f2c98b72f447d990ca8ac9ad53d932665cd7d0b99e216ea29995b4e7)
(br 153
(k 8 13 0x2427b8434be9eed6ad2564156ac82e559294e516d0b1169504cd029458a8a63d692fad69de2b25dcaf85b4e51af2be638b6982cc85a5870bf5cc5a46ea9ea28a28bbb32326569723520b55cc674c1564b4afa73864ca298f2fa5cc57d9921a4f85f55f17d5ccb69622de29ebe96d60406093e2f45ccb15e55f03c8792044499a0d26093e21a5f4bd0a2ae628ac7962b483043326098eaf9322da29e5a4b9afa64b5a14f2be63857cc766431eb48bf19353d4539ceb)
(k 9 15 0x1ee2be7f8b4a823c46a42d478a82296bc867d5f22ce71990e756417a73873ab2505793943c47287f9ba5a4644bcacac3839c5fcc70c729d5f0bc93229c9f17b2825fc504bc9ce7f8af8ea9813fc5a413ed38ff5e56561ceb08b94131c265871a90e5282ac872ab622eb485a57d53c604f13dc2c45a4b293e1265899abc89932a1ad2de58a2e1696b54f3bc5a4608c72de858d799b19b2ca35a2d56961c67466c8b0ff594336ce8d7aca16252d8f1e456d815e45a4394cc9852fe3c83fc27d455a4ccb5aa081ec4992e0c11ec49b5e0a29622cad3926c3a9e7581ba3c56917aa08a0ab2162ad87882d50d5645eaf216a24cb285a9415a5870304bd28a638569e2382182ac860972bea9e73b2618e5a45a4308c393213e2ca20d170a5504c70f12822d4cf3fc728504e505894a14a13a295695042caec9326e85056919e2ca72b5a162c09ee08b1e231c3c43948b4343044597abc866d59179594af81fd7963c3c47f82850d28a4d8b118eca8d4afa5a8728a58bd2da7883745a4bf6bcaf8b6afe63a82738d48c38b48638e50ad2c43fc519baca8f232ac094e19e073654e73025a8434c113a3c457c2f4cf22c5f84c94e0b718eaf8af824d8f29c9f2de16266cd69fe35a678f233633257dad16f2f5810b51ca16a33cc508b0cf1fe5a8bf2b43fc6795f1f41ccbd39d790cd0e0b7aec99d1cd6645e478818e78bbe08b335455a4394668c5172ccb5a199394564b69e21526e8bd39d413ad73))))
(br 160
(k 9 16 0x16952cac99a19aa796317a0d69992045ba162f4af88b8933bcac9a617734cf70ad1fe5b41fe569520a52c62845a8b72b26397a514e704c95939c7f96f19951430caf93a2e453c3fd6d2a45e439cc72de5e85a54509f1ad0b9926cc8f22f2b78b7863b32ac824d991992dc2e25bade5cabe669d631e1deb1839c35a5b55f1563cb4e45c594b3a8a0a517aaf94f2c6b7af215f0a52a4cd0a96359902acd9b4eb1831ab196d39ca296f63c5b57709d17a17939c31ebcb5ad3861adeaf826cbb8c69ceb185e5b30e75cc66abecc9722da1cec688b85696d17a738615332ac5b4e09e12e5a70bd36a21e6347595a3923261569985597230d8f1c95cd6d5bc33599564e51131de10e10e5e9ce2c6734ce8e576467459cab2d217a678568c6ad2738a78668e717aaf82b473abec7853ce731e8585e99ebc9020c318f15a7385e99eb18d980ad5a4e721d8f0bd33d4b07d3ac8b39c7295a314394b515213e4e843cad67421c8997a1122e4cd57c930d59de5bc2265eabe02f59d3ac89abe4f8ce872b1e55856a160fa2d46299e1852b45b41fcd595a728990c335647c6797a0ad22cc50b90bd264b539d59021eaf9322b257c792b4b389d0811671e4c50ad08513a2c9721de549fe78889831e26631ce7216b1816e7398eafb3214a664ff2a4102a2999073a8a1ce294c72a413ac69653fd690bb0e731c7f8b48ff27416f284e519a67599564dd)
(br 162
(k 7 12 0x569672d239c3d4728cd3747b8eb1de1713ac7796a648728c799a3246e9860e76ccc9a9e1d621a739721921ca325950c32645a886af21ba42d4f6a429e568618c7a9e6490d19a1926ead2b28bb99a304588c917d39c5f45f43fc67952cc8cc9c15a4dd1caad834c2a57d069aeec098f37472ace18f39d710b39796842a47a8b49de39c39c77af231a5e4e564c5bd1359517)
(k 9 15 0xcf2fe11e6cc6ac67926c78356c79ce7f8678bf9ce56d9b0bd0d3b36678739fe336bf8608cf1ba19e778e50bd3ad8f30c05abaa73b363265fcff1ab0bd33c2b4e705a9ce3950d0f10459e2738c13fd8f5e418e2d5730cc97d39c6e83dcab6bd770609ce1bacc97d63d3302e58904b9726197919e728d3067a1e78815b304dd30cff1870678664c32faceab6d1853853853bc668c9319d3fc6784f9a30f133cc35e42f2c796714e60413e675b30c713ef188689d18ed692634617d68c9f1ec34649b1209f4345c88f30d333ac3acd98d98608b51893c4c36c42b67582f4c10c15a4878eb0b9394c315934e6d46ad7d17d2b2ad82f57d624b568c2d4cc8609fe0e556463ca94341325a8408992a443d6d199284744714d993218668d8f19d564674a1312569e21593c45c8509fe434bd5e4152d38d18758b92a42e4c15f468c24cce9990bd615a731c5f58f4cce757c21617a73b4e060b46312c99ce0c4ab63dd9337439cd31691711a330434cb539c788dd42d7d0568bd39c31a698dd5fdb30c49cec382d4c48c12fe73ac60dd58c1eed9b120e758d6963c0ab17ac49cec9afa06e8d4afad38312b1ab62b6c98be926d99ce6396f594594b78ef1ba19ec785f58f0d5b46346479d66185fc704c75f4704ad17d6346e98564db30f10d18dd5f4c163c3143c47d08798d2e43c5932966bd933465fcc71c12e2be95a1ab63c998d797d64c6bcbeab65e8639bad39ce0c11e273a16ac8498d69863ac31ed69ce1ca3422dceb2b21ca266758498b734da70698d3a665e868d33374e731c0c75a468c2a50b18ec49a60c4ab6d18c305a49f312c79ad1ad0c135ec4b02999d61722962b6d18b9304182999d60bd2d4d30b48bd34c5c98906291e60952126126608c4a66312b18d1899b1267ca931ce75f427c42c34256da339c2f5635f4f157d4f))))))))))))
(vacT 152)))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c hl hr h0 e129 e130 e131 e156 e154 e152 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e156, e154, e152]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
