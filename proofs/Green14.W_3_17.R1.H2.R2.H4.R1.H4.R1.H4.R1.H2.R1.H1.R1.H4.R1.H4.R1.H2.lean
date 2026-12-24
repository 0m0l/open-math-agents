import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 134
(vacF 134)
(brp 158
(vacF 158)
(brp 162
(vacF 162)
(brp 126
(up (br 186
(br 161
(br 140
(br 121
(k 7 14 0xf65dc4594e2f65a97922c2c4b5314b599e12a5d8c39720fa2bc2d45396b33cc104a84a956738bb31c21c21c9b32410e5a9960b13245c58f05ab1e678bb9652945dd590ac92a5c4a09996845c4295175a4332b4ad66a8b585e59b33c29ca48cdae2ac9ae0b11ae6286b9822b263858858822d732949f32c2b25a82c4a70b123c4c98a16252854af26786086099631c870cf3244cc6384788b1772e625ca716b2e4cf254eb)
(k 9 18 0x31cca8728fb1994cc5dd412ac2d43ad410cd1a12faca8254e51d6335416bc584ac87591b29c35ea4ab65058717d17d504ab18705a95b61da50cb21c6545c4564c3b5a665a50a721ce30cd5045946b5590a52b278af22f25641c4953959b0871931bf55c294c9ace5bc5658709f66d790e50b5684438718e55e54154c14eac8c9aca0e51732ee162b29d60eb5cd5929d950eb2c4a735e3943ada31aa2e629cd1ab2157565791792b21d6438b8962b296a16229c6a845ab2c381e5bd05295614a4a9ca37a6682a66694a2c4eb5058f33c1967285941465ccc53ad990e59b53c5710bbaca14e22cbcab27299e15933c2d46a94619e4f86799a6bad628213eb582ac658cf8ee61c9f1aea98458628ccad6418b90a515216154ca312e6b99e6482fe63cc713e2bc63cb31966a8334519aa6b8594b10bb9652d4b30953341162aca7294166b89492ca628ac829d590691811749515a3e83c895294e507b2ca394d70cc8e55ac3942acb329432d8f354cf45c2eead85f5af5845dd5917363c6bcb798f1af05c89b18a6a4652e6ac932c38564ab99930433ce504c99b564a998f314564c95e410eb28c78c798a4985958f6545a444855b7ad9863cd5182d08728c519ebe8438ad96128cc905cc4b9812642feb289f204136b28f22c4c517330464ab28b8bb8588951ca12e254c51ad2e57d1692c2594930664b15958f09f92e5dcbf98f2e6ac8326b28b2aee51828caf56cac887324fb0b10518753241545c4d52c4548ad12a39595504e7))
(br 139
(br 125
(k 8 13 0x15e609611492ca584d51975a4336bfab6638609ca15a7085785894a2f42bd7315a4fc7b14e9f89d112bb9da23c112768224ed10ebb856874b2e5293e0ad294e508f13e6a8528194a52bc5953f0656a4324c88b2a825a4890af27eb9851d9f27e63d610b096b28e4f95a7099632e2ec2bcb0857ae616124cad30431eb085fd77564971772c69f865d7d0c96fd690628c96bc2b53f2fe15e4b8bb0ad31d5b39c242648bd057b2627c67d693043266a9412ca19b2cabfad22d25fc9f2942e6538acb2e16565c934fc5fc5853f56cd7)
(k 9 14 0x32ca72da2ed69062ae667826c5983b88909726d690af32cd53cc5ac589533a43544fc4fcd52a6b99ae32e1695ccab8b9ab22fa5dd6127c4fcb98658ad33d530578cf22c5da5e7082d2798649666a83e8a70970ab15a5394a32ccf0679ca6b866cbd1ae16627cc90af32ce90c906b8af196c994a31e32cbb96618e5dc971bf16151c51d730c70af35c65b2e2ed690a71490a32a4ad1471573162ed7d58414abc98f2c209259cad25c28c418b31962b4c933ce15040af3057b27e628b99822bcc527e4186295a5583b8a115a5d86291e08f1ec65cb09561622545ecbe8d611e3d8589565699e1aa2ec23caf08f31c20c28cad33d5b06bd413225a42c2578b09c2be8a12ec684b89652d230eac80d65695e33d7d56c594ac8c710e2f45ccd50d533cab2cc19ec397f0f60c3a7e4097f56cb99ae35613e2bc1fdbf18b17f224bb5dc2b2cb85b4ac9922da6ab7eb48bf8bbb7e37eb49ab25c5f4cd8336dd86b2bc47b5e06b1da57b7ead8b19590d199215332591336ada7e4d9ce0b59122aca71d22a63a49b0b30b2b2e5a49b35420cbfab62a627e61ca38b29475cc61d5b354d709b0bd8ee2cc1dc599561ab25c579366a85ccd515a638c39731734fcd73cc66c66c4590614a2c40f63d9cb1ac254ab5ec63d910a5594a705a9161ecd70c70a52c4b35cc5cc1ec1ecb32b666c41b5e1aa29d470768f659452af616714e529564499e1ab2ac2e65599e1412d2559650ab565970579bf5dc9f8cb9595a4d59360d0b22bb99b2e259417a5a49b564136578cf5f55b39cf1))
(br 141
(k 9 14 0x332449de6a8a09ca1a9564b3866a8216332d693b450427c5d9f6708dd8778b28459c2bc8ed5cc3b57716961c6646497d2acc38c91da548be92e30ec985a96309558416a3959561c35ce15845dcb09c6718e11ae21d5725c58438eb18f6595730cb09519a5983e9de55b1e2f60e35dd8f2922d2b996d05ab1e3ae254e32d5af0b565c32cab58c15a38c5888725c35cc90d0b32b9aaecda82173504ac8bcaca1bd594970b19c625d770ac8892cac79562b263d8719ab28b538d572c6162b98c7ada1c62c612aacae67682d4e3112c386b4ed5e46a425d9768d9b3c4cf16913f0cf5a579051ad276816a22d7333c32ced3c42d25dc9f0d516f37ebb9de15615625c669932b4584cb08b19ab999e2d230e25c3357333cd7505530719da0bcb367188933c3b46b87699e3c43b57d3240b6962718c91aa788789aec3874813e65ca53b4cb09f15625c579c218e6a866cd795e718378970f105892ed7855d9b2d45858738c10e4b99633612e58c665772de64daf17b61ca707295a112539612accf0cd99e2d2c38528cf64cd75043547185fd6909719f5a49f32c6b95b3ed47)
(k 9 15 0x3841ae70831c9f3b5530c516616a5d85999a09f1490992549b2d47584a92e6b8254d729cf3054cb294a12a4c9ae33618f2b2b9af22e6c3856d8722417acb8b493f2a6b99715accf0891995cc33cb596a1362acb5b0e6a833643856956658b99aa10e24c51cab2d6638528a912a15620c5649509533653ae6679da78828eb48f654cd09dab495e1da5a4c71591475a4b09de6a8c989f3a454ca39931472a6b49ae055b5ab08ed1971535cd6b16b2d235d873ac14e448ed15a584cf1590ea2d25a85cc6529456afa1e618eb582ccf32d66a844844ad638ccf038cb51626786794a2d25eaf215e15e3cc5595332c11256569057a8ead9692da548a71567584d94a6385a4b50b538ccf3b435415e5984d9ae79825e77992758e308b1c611612a7182c4e32d5590a5224b699ec39e21c61ae3b5530ed0e31debb8a993e2c2c79aa3362a6b48608a9ad263c2ec4f8c75dcd51533acf34dc3b413eac862ac232c7195616a0ef564c94bcfb0bd0d29823157919315961c6497d52409b314af18e2ec5cc28c559c607d314bb3045dc26c2ac5ead26384d992448b48c709b0ab564c53aced02bc7b1af2ee5d82f5592da559820c9584ac9662ee5f4ac9d69985ccc11931af1266085e8935dc5dc1debbb521de3047517764cc903ab1ebeac20bd3146485e8bd98a5cceb04c8f212e32ebb8ca0ab64d730972f45f495305590579bf58c09b6fcc5565693ec15671832eacb0e5f4c89326789784b89f04daae5657f0895bc66cac8c3ada2b2718315870893ed612bd7704bc6b13e0d657af62c25b437eb6ab2558ca9af17717aac96f1932c22e6d0ada2e6b19f66085dce30f6172584ab17667851c26cc59c617acba5e1974bdbf0a3b2a28e5c9591592eeb695e1572e41c6dfadabf8b087b0b92accf1732fe33cbb5a4b539d21))))
(br 159
(br 173
(br 115
(k 9 15 0xbf35e5b8cf9196ec1461f53716e1662dc51a32c1862591195464a998369c3bc5f828cef1f62bc5fb4ecd8c18d4b362dc71afe0b317e166c9ada08769c232d38f634e5f86a8bf0e14dca304587d28c4b89335d830ae8e31069b8771ae3065f96e0bd15a2d4871aa16e5c8678cd946708518b735d890c113a1c613a8c84e9ca598224992dc166d38b725c2d2608b923232461c7d9aa2f4a303b8d76a4c28e317e25cb51a7146cdab2d18ac96516d0fa35c748e51720ba264c88acaca628bd5e42646b8b70b72fc5641f47b35428cc90c93a43156d0c92f4b50c92fe654b68b915a1f4c917a23262b4e0c961c8896a172315655742220a128cc199215e628bf69c23266da10c194664991191594205596ec6a46a5832b2bfa2e4d8384648de4dc2bcef1c61161167597e1921925b8298b7106628459d6628b91c20b9574c92cc3bccf0b70672bc348b92fc15a648b51c633ca313c30426cc5192748ac97a19131469cca8aeb061f65199234e3555909b17e5a8ae85f96a5b9475b4b11a711767422c51caf96a6b8649f60fb16ac285a9525756d1652162e217e172b899217ed08b769c3146b85a8672fd5308bb265e55f0b151daf0b50b5314524ae97116a649913a42b2325172f561)
(br 103
(k 8 13 0x628bcac24785e9c61ca38cb09661a15b5671ae314bd5857913210b3125ab465ac768b52d6458a98c53b46a8ef17916a71ad2088ad25acb28ca66457d6d64432c6a8b596257cb28b4aa6b997e2be2b4758af9ae5cc768b9845962778628a52fcc90bf0bd66c64442cbf10b61c5ad730a557c294334bd66da30c396619a18a59ca5199654bf0a561432a51d9f34e2bed19c6378c38c88a3b0ec28294b51160a96446a8b3b0eb58b4aa65f86ed6b31216b67ccaaa6b98578988b595e4a8cd14a2d45e823ca52fd9b47c12ad4852af20b5565850e30f63e85a9950b561cbc8529735ad6d2c4f105f8d218a2f275aa61962fc77962162718d185ad6717466c7145d47c7157911f2a6629611942f2a98b59aa2e612a2b59b654654629621625e4a56641deb98acabe1de47c3bd7966c314599793c41a35e55f38c7b1c52d63243ac7196a17e588588eab2a528c28c296a45cd55b519)
(k 9 17 0x1960991165f8e932417e779aa38457c4dc788fb35c26e6a8e30479aa0e32c51b57c6483795f3b4bf15f0d73c47d8eb1663bc57ad649805692ecd9f60c29f63c4d50614569f6cd9692e6768f60f66499638c24c7d8c935d47076b121ae708c92d617e5cc324b311ec19d6394718e12c42fc2fced30e57426e6b8519c614a306ac85e96b2bab697e5a9aa0b55a438d371793c43256b5941922f470af20e12c4c486b9aa1622da6ab46594b50d51aeb586a9daaf8588354b13c42c55f51c3ac334bf1ae07d464719aa13a7881ca5a8e3355371c209b0bf18a458991371f426cb5196758b996135c35c659c23a4c91370cb5a4649daa996e0e30e32be5a86a8589c67895e1c632c05a906609c69b8b28c5a6e162c399216a18271ad25b82946696a15f5649915d15f14a4c85e8b91cf0a9179316c294968ca51625a8529692dce30b599a294334ae96e0bd22cae9927584dcb71372f42925a94a5ac3145e475159264ae9927497e85862457c6b2e61f657cb482cc4b94a22c22ccd0bd05eb42b6936789aa16e57c5e87d8b68a5224de991324e90d51367297e08c96e438bf0b52f430a2e66485e8c958466cd18d196e5fabe05aa8e5885894a324fb3a457c2d2cd87b68ced0fb19957cb485285f8f2729aa0b115e274fb05895eb9821c4e9f62855f0592c24b9c2658668a99652e609d2d4a9965142af96e3ec16e5855307296e348931325f8595cf346528684e784db46788fb35428c13a5b8b31465a87d942708cd9612e6354c935d17)))
(br 176
(br 169
(k 7 11 0x64d370eb32a385731731c239cd7b1635e718dc8c93a4cf3163345cca39ae19e6593713747c7196a0b74dc26eca98706299eb998b32422c3e2d699a1c6d78c7ada655190caa321ad464cab1617e9193730e5aaba10b32d170ab066a165b8cb19e1aa3a46697e17367cd7987326236c79ae0cb42c3346598f33c63cd762c62cef0e517a2c46a8e10bf1aa668b538d41)
(br 177
(k 7 17 0x504504156a0ae66788b9ae38c22e559232fc4643541166a8cf16a29d5d0bd3a5230668b70ea23ca92ba708538539d25e8d548c7987099ea08bf32c2fc6b8ab31e2825bc9b1c61472ac458609c63164db7673863c2757729c5f8d515617e8b8384649962c46a8ab1c6a3863c48d5d0b317e56ade38c5594739cfb032ce148c0bd334bf029d23156659c23942fc669c6a08c597f39d0b)
(br 185
(k 8 19 0x19632a384c916e1975b46a86787584a9c2668ea8b519a6486ec953559548c45c38ce71c20c5adeca96e166668334b31ae354f36cc28239c7db66352352758c89931d161cbc9721d63bccd0cd0eb2a46ab2a91aca0a72f41f6cb85e94e75862c2c4eb29c599c214e8b8b796e0b7504b28c935c50462cbc8c56ec5188c96e7594e18a1165199647c2ca504eb35c1f4709ca678c58679963ecd519d1415e4c59c616619a658eb06a9926b835cc933cf3075ade19ec58fb0b938ce763c5042ce67827d6f3a4cb1ce35c5f8659562f2282b79d606597e6cc39c6b9a964d6f3ec19e8d8b52f23ece357c1a93adad0eb17932cb509f065af2d699222e6a8759ce1c219a64c3a58f32c63ceb5043aa758549961d632c1de9199a1d6648d56b472b2a1d51c6cb9b30bfb5ad48719a968439c6b8e3196c79953ed47)
(k 9 16 0x282b7977071aee678bb86ba827990b1cd1856e42d4ea8bd0b7504152ca99ab78335413525fd9705eab2c38658cd06a99614e66afec787dabe37a19a19e70b2a57d670ef1f629c5b87397e1ce858314a70b71925f9d61c21f625c4e94e1f675865cbd30a748755973bccb5dd2318f0c78b718f27ccb17e17e31e27ccb3ac27d951de162708d548c16eb882bac7a166a471afe2daca9ce1ad32a32a66a460d6a46668b763c6b56734e0bf59c2fc8599a39c35c2fd671c65bb66a08748e70e90e31d27d8b494e19a2de5ba82d98738719f6c78b48e744409b324bf10b2de1c2e98a0b2e354cb027ccd16e659d60b51f6e985bade73873c29da95bcef48d7762c0e132c67a822ac505910e11f635c778a932264814735ccd5046497761c2ee67a321f6af839d771410fb1cebbb66c586682c48745c6485a8bd17728e3d94e0cba2e5e5e327c29ca396e748f332c172779aa0ad30a30a3c85047532a3ecbc8bb94e2c4a932ce1018258ade28c5e9f6738b38bc9de67a4626e31e39d790519ce8b8648af9963340c9384669960cb394b759d4142d93))))
(br 140
(k 9 16 0x738af1ae1ae5b8bf19632a5b4c919a0cf5cc1d6669ae19a5e4e330a064b06758cb1c619e196758e70c935c68ce35cc3546b8b99ce1aa719f6b693757c1c6af82c472ad667ace04a9aa1de35cc95048f8ce8628d719e32c648e36545c89b98f19d5046499ab985f8ca99e304654c50ef324394152a08a09de47ccc99e528758c59c614a7787799266af207599e47ccb0cf3543167897e17e5ac2d6b98cf3acd7035c9b62ce70ab0a9504ef1412f271adaa981953047d0bbb5217e349ca5b422cb933c2e46799607514e4d8bf91654c60c7b1732ceb582e89533ccd07299e2dcd70cd1562e42ac6b83a84499a5b8b697e17e6281f4cd27c362b796a648648b505fada6a45b98216e6284f8a716a2dccd2c435c8f99d32e11f5cc648b562c2e666af20c12d56d33ceb0b99822e65c8c5962718d38d716f19d60c655a918b3063326a56f5b4c90b9982678e516f1b15ccd48d4afe62812a7183e96ed896d2e26a4b939d5d0624c1714d485b8779926681edbb192156bbace0558fb5dcd522e16e738598bf325635243761f671d6b2a65e4cf47c5e5a30ab1c619275a6eed8cd8bcb2638e1cabcad6e287399b2eea48bbb2e22e04fb2e9199371473afe22e2fe5b8d198532e524cf179324a705f96b354728a996b04f9aacd9ae1925e4eb1a326e5fc132304d7192bc9ce15671b06048ceb325a316264c57cbb99333c324e71230c2a467d9833543bd530d51bf5756b5b559)
(br 143
(k 8 17 0xcd58c334614a55e4ac9da35c60c3062f5791836159b10b1e63066b8cf61c12a354354bf0c535c65b0ab5833c6597f32ecd830a3356b32cb98d70c2ad62da65573173334cf5a5472ce21ccd844956768cd1ae3545f85f8106a3854996c2b362accf32219e2ac6aae6b18bcaca0cb19a2dc294cf5e41aa61cf30bcac662ccf2d40b190e658c51591126784499a2fd9b3b5490cd05f9dab68b5b2219e2e66b8679da2da564b561419a5cced0cd9365ccd70c599b2e65f8acb0a67af2a99e205f99a3545baee2ba798aea160b50ef2ac5f86a8bf42d8356405a4ab3b4ae99a1da748e52fc574ef0ac91662cd754d3705f84fad651cd516d2b23361a55dc5259b3b4ab1591795ac6a8438ad58d4732c1773166595614732d6b384fb)
(br 155
(k 8 16 0x15d1770930e129d5d073afe2debb97e57da32a60ac9e633a9195d6ecb989198358c6ec2245fb0638d532ac35c5f99709197e16a6b86b8bf39d8314e1e62f23cd591631595e4e70e70c52fc5e4d7594324578bc97eae95326c08f5bcbf15d1c2539d604d98a738739e655b360ceb265fccb8cdb0aac873aba073aba57cb368c5bd633ecbb9411c23b4cd1921415dcd514109b5dcb705ddbf28ce716f1d31d6bb97e0739a72fd230e760d630b75a45dc2acb759c39d490eb1ae2fcc1aa6c5818a538e72f22f2346738e92fd591770b75fc29ceb33618a18a738cd1aa5faba1c617e0d4a92314314e568cc296a61c524719851cabcab257d830bcab20c909b314e75240af3055912e2ee5385a96e524e32cec980b539cc51aa16a66870874b52648748d52fd5d2d2c580c599a4d9d63a46a96e182718a095d33a6442b57915d614719ce0e9192a08a0b2219aae985064b1634e38d835e4bf54d0b)
(k 9 16 0x5b85acf116b32ccf1f635c0458e95ad0b5b4bf1a3236718cd96b1f616f5dc568a1334ef0a75dccb17e2e62fccd3b47282b4c28a732ce11bb0d896a17ecdad63363858933d230d199b6fc5ac6499e1c22fd0b1c6afaba5a442c3559510b0dda465dc558b762db519d32a6b41aa91b1237642da15b4afa820df85385dca72b4b98bbb2e0ad6fcaf504cb0196ca8b3156cb82945599629d73079b2a56a8267832ce9066a8218921ccb3b45bcd50659da6797e9180b532ccf15631216e7497e36616e32a67bae71a8285ac61de62c7183858303e8e160cb396d324c482b4e109794a6488bb52334334bf595731890a559460c66af22c659421653ab20bf996ac8ac9ae59cb50668c90a526cd70a52fd1766c19222e6b8b69833cc564d519e8d98b61c2fced3c41dec18e4adac18eb99b5943cdb32eecb86bb4635e35d93070b0617967c3cdb3594b6ae61360799aecdae642c5f85f996b187149b3465dc0b72fc65992b1b161ca0e3294cb19219270acea08b18c91a32de5fda530e0c92c68bb261ae58c5dccb11b2fd9b0b1a2e5dd8b1171da324a3ae67da920b53062eec5b0e0a72fc346ac96ab485a54716f0b560d5d5cc2ba5ace100ab29d6338d0b1422c65f99a2ba195575732d62e62fd8b2ce1c614a55ac66782b4e52c61632dcb5062cbf156b1866ce959c6794a51cb597332d41019e2f4e350416ea098f32d632d651c5ac3bc6b8cb66c42d87564f10d73ed31))))))
(br 163
(br 143
(br 135
(k 8 15 0x26ccd0e515b0b694ac28cb0fb5841ec4aae65b8564c115e584b984987b56c294ad996779aa0fb12a1e4fb6145a8d498557422429476b0a2d56d09f0951ed732c26a85a84d8b48a3224ed33417315a614b51ec2d4970b517a1532d4b703cb0a4f9827498e0931da2d2b58b594e14e5598e0ab2b67d9790b75ac5e49f32ce1032647b366ac9b2d62da30a584c112e6a8614fb0951632ae2dc6156b1942d4254a114c5f45a866ad256a6270826cb1a925e41852d4d2ac698860cfb58435a55d315cc4c4c2ad6728708e532cc308b1731855aca705ed6b29c951120953146b4b681ed7b2d62d4a70792e5730a4afa0bcb2a4aad212a2b64396a1465595a15d2e410e56b56449da12a2c45a8b905592e18530caf1492d4ad3843842d4d51466581ed7b17932e5cd6b04592aad8cb394cf)
(k 9 16 0x13e3b46582b66598e6a8d7074b0a64c56c14ad09933a47b065983614b982f4e11da3a4615212e2ad92e1935ac558b59961caad982618b69790cb614b0876ae62b67299e0b599333c708358cb3266189f6145e4b6ae61ad30a61ac27582d4c117d56c2d4bb96a5fcae82958556c6642d5855a430a43a924481a43d90e17ab48b493e569960c29963d87493e15abb98a08932ce504395a1820ea284be98e2fa5cc970d798531c4a95a5ccc2ab629498856d9b2e64b96a7480a116a4387f32d5b029c4f996c2ad612ab99d60ea3065b85b985574b595b2fa0ea65456d7d17ab08be8b75cce530c6144389514635218728c63ab62dac284e8bb95b28c28c5298e0a531c5189f09f0ea6198218617c3a92ed28f202944ab0a56da50955cc254e51e4b70a511231c0adb4a5cca33bcc112e5084b85658531c21ccb0b110e30a4496e5a9aa1852ac16e4e8a915b25c2c4ab066cbd56c56d7731e0892624eac613ab590e6580d297d2549d664255851ca30a5aa622e627cb59d62b6142c28255852e6b496108712aa492e619c27d8624a98b5ae66b84486a57b614c98acae656c19b615312b631254ce8ae60b56145e8c4ae654c2f5995b56b1310b55b416ad699912ab9b2a0a91941324f9532545cccd052b0a54c54c53ae65a82e627ca7194bd162bc99e15e3ac27d7318e0c566c2f65385a827d9b2a6628a6b988933c14921cad0890c290ecd82048719abb9532d427cc532ced185052b0a56d490c71f632c32cb515b1bf6155966c30a7dabe0d76142bc67ab652587076b0a56c294fb5cc19676876843b0acd876ae6654c38c28c28cb5acc396a149304ad98518516e529733ed6d354f1))
(br 152
(k 9 19 0x5dd2366cb49931690f13ad830e505f49b30c136a09795a4cd0ab33d7b10f55c43d6b65c60c13632cc1a1e30661d232d230678ab2c38c32f21868784dad22f261cf10cd17aa08bc98728255830da52d25056d5ec0c36957b55c1ca87ad6dd9de0cb2ae1865e56948c246619cebf8b489b35c0cc8cb5e4c2ac660cab887887b06282b18bc99ecbb3613633660c99a1e504564162bcac6558678ab2d5bb070a1e087962cb99ebd9c603ca1e21e679ca3a42821565ecb133cb59c21c26386bc565cf1995bc7457f19363d23157504eb0cf1e279813e918a12f4618b50b533c1860a331d411693325898548c5e4589330b15ac61a1e7085a9ca0bd2d4a09d219e31cf10b114e30ca09e6658e70b509f22c798a30c526cd70708bc853af6678588cf32d0f28213316acd9ce71ae60b10b993e173664bf985152589c21853847797f5dccb0e916230a5ec2f45aab25ac3326145e93a2a563292708bf98539c2c4cb98506148743c14a2f58523d632d6728c2858b4a19735e5cd0f08769c69c69daf2dd6326cc31ae3765cc1de5bc39d8348cbf861ae6ac861af631e11e738d78b99d235d6f58cb598e7d85a435a738cf48d792d61c21ca2e27387295e1ce1946599e30e1626a4770529ca39c39c4aafa1ce329362e2509de9198604798639c678cb48cb51710cb2e2678718c499b1ca678e109b18e7384a8bd1ca196cc962bc87787085199e718519ce2dd870cf5ad0f0c719f39c7087788f30c39c394c31c632cb13ed5b)
(br 164
(k 9 16 0x2c61af3546586d4b6b5e6b8c99d26082c226cef30c1963d87798657ab618616e12e619961964f9791ae7583357933c1565ecaf0ac95ebdae6b98fa5f4ab1866083e99e778eb0bb9c64d8c198717913626613ebc9d6b99ae2c22eec3ab673838ccb99e32e1aa15e65ab62f2719da1962f26382b6639da628c91aa295730678c29ae15a778a7196cd8c28eb2b6b9986067ab66b866cd75fc2b66b8cf5cd171852e6177314649de38c3bc718b70d535c61ab6c39e22e632e38cb999e3acbba821330a11c2565831b95ec5ed872e6584b1b0a0e167c18614a2dda530ec29731c609d30c6aac2bfab63acbb9f6136326bd8504a519e2e67285cc25c52aee27cc9052ae6709d2658528c10a12ac305730ab17364ccd0ab32c5eccf38c1ec19a618c726c558cb0cb09b54cbc8b0b5e1af2f24d8cb5cc5657b304294638cb18ac28a086587699a65c61af6376d7aee77866d630c1058ced304a518a32c3943944a982618529c2c286596318666c16eb1b5ebb9f609b0a32842dc7d39c708438e738c3267384d96e628768579c66685a8b70c996e8b85b9c2658584b9b5e2b2264ae9ce12a09b19a1853a4872f23d96a15a78821cb55f4ed0314cd16a7694a0778fa3d85683e96a748fb32412a5b8a516a7098e15a32ccf56d0f)
(br 176
(br 125
(k 9 20 0xc343c1868793e18e32ab497d63c1925dd412d25f45a5a73bc061a1e5bdcf1ec22437817a4e89b5bce90e943c48c35472a1e4396e19231c6b8d51867782f46a8e748cb48c123daf0355eb16e918e5ad2192beafe19231c26cd5735eb3bcd09b930e3acbe9852d2c786383852323daf0beb9ebf8172779aa38c574c91c20d5304c343c5dc609855bdbb1bb30a17a2d425cc50bd00ce5e93a1e49f12e6584b8bb9411624e8cb93e638be84fae2614c33a46ec478b79862dc30c62afe7385b9c235a1963bcb1355236ac38413e30cc70bd5f470b0635c728e346c07b10e65b5e35ec18658d51c2bf81925fc6ab5a9186ab0adda661ce38432c6b8ab16e288479721231826b4c2b5eb7831c31c5b9aa44814e589ca3a4c143d630e50e11ce1461d228d412f42e4d50c13958f0e91922f4738c31af354b486482f4e931c26c4b84b9ce618cb05e8b1172779aa9185e863ccb1ce30c5b8ca16e5a9d6d6ae60b530c07d1725896e1467384e8a33543b667c7f1711ad3948f0d5b5211ebe85c96eae98530d7f0e108f1d6638e319639c6b81aa5a9261ca5687297227421ca92dd5f05a8c931c658e51c6196708384b719610e719aa878324c71aa146354c31ae1aa2f4cb3bd5b)
(k 9 15 0x5ea820cf0cd674748b7af22de33cc548dad3ac324266b995f0d6ae65a861cbeb0616e34a5a9532f263d7339ca09d60cf5051b35c3840956bccf2be5a835e8788796a0c139d7903e99ea0956dd8eb38c43c21e5f4c3b7a06288f30cd548c2460d6ce97330c62b565586282f4cf19a19a618c90c30b133c13a6199262a467585e4ab504ef0619d633c3ad6917338412130d733bc30c484c13a435cb9afa0bfb0a325331172f2b9abe17716333d972e6a0864d7f15e0a091e5e58f2fe7082dd7f17f5e45fdaf3ac5f4a082dc8f14e11e618975fc12e3257f27ce90c92dcbd3a474afe618fe2bc329d232ebc874b1e3149f0b50a9af2654c533c2c4a09e617a708ce8bd355730575bb2fe1162a647b5e6287513a2f464b3a6186a8b698619a3542da3c962d78bd09f3253319d5040c90c9275332f4619d207b3145e8e9282bc9de9182ac5dc67874a462eec9b2e26677b761af266778649d2d5830c810e93957343ccb1952e61863545ab0e03a48f1ae61865823cc3394708d50c31aa6ba2e35abc96aaf8658bf84babe748cf1aa1866b8ae9c2136738152629865e4ef3246745742d45e986478ceb0a05b98530d7f3a42d4659aa05791ed783145e91e11eb89855fce717d30a33a0ea7486698ad885fc3358717ad2839cc0b5ebe8c957419613a628e930c314c9654376738bd08b325793bd230659d2196708628cf17932c8b0b893632618a1924db2a738cf0e532c204678ca9623846a9c65a82d472aa633cc2b0e0ddb06be9970d08ef1c6c18578cf1962dc588c965433c6a84d99216a324b165daf035458912d7b4a0b76bc65b3e0dd95e73873946172718cf61d5d43d5b))
(br 182
(k 9 16 0x605972f232ec48919a5112cc83b5990b56247dae618a1aa7d8e91aec281aa5b9f63ac7383b4ad33c116918e7091b9e0cd73cad30cef0af9121853c47db9e5ccd70891421466086695a1ce5787d96e1d25e46b96a718de0e91c63b4738b743c67428cc533c2ba3b461b361e2d78e70af0439da658c28c495a61a4614639c678af1c6c39de1ce30c5b9f6bb82bd2319f1d233e519ce0ed0a528414a5099a39c2ba3c8619426a8334749da574bc992919de0af025d1732cbd1af2dce91da0b53b4e30e9146314e743c9b1a507b09b3343b4d50ddb2a3b4e90e914673a4607693609b3b473b5e9195e19a3ac17a5a8c93a43b4d50c935c738e357c2b47197918a6786a4b495d1aa3c83c9863c4152668e9324146ae8cb28439e478873ec734ef8c1b5ebc9de1da3b473b3a3a49b074b5e5a8568b55e46bc7496e14a718648b71aa7d80f24d9da15d1f66a9de05e8f65a85a96e748439c616a7391e0e93b435464aba336274c50dbb3667d791850d574cfb28c6f45aad60b52f42d51732d0f31c32c23cfb0659e215e57cb5192748eb055c30dbb67c8f1f657ce70cb33c5e47d8b538c30c614ae821d5d28411e658c714a30c439f6352bca462f23ec549990b9574c93bcb1)
(br 174
(k 8 13 0x33661d7f1de7d85fcfb5f430c1d123ce12c40b1335a50c3284354b531c12e4d8cb19f0c33ec25c569967085fcfb0a132c4d9aa5b8bf8a32ee0a318530d7f2c45e4c70c51790c35fc8f26ce70b10629da63839ecd9772fe76996186728bf88f35e7395e1851cd062b52be95a1948f33c19a5e4684bc942dd8284b909b04d9865099a1423258173418e604a16140f2334ed0af0a1376639ce33c30ed29aa2fa284bd087162334638bd325a93bd23025cfb0fb1924496e16e3249b03daee26c58866912778e3050aee17a16e668c926c23c5b83d95e589962f22e4658b133c1cf6a4625bb30abb87d8749363bc3ecd5354b51c2e791e17a3846a996cd8478568e36bd830e91a97fc20ce1196cb85f5bb5ec1966ec64b5e1c626cb58cb66cd2b3e638cc9831bb0c56a4ce84396a16abc8bc9bb1d12f2f98e3b3ee6b3633632cc90b71c633d870659bb6a57d07d9c232c32cef1ce38da528d0f)
(br 180
(k 8 13 0x33c294d70a51422d423c4497a70b0a1c239c385852b43ec5e8b538c3bc6b8e34843846a8a105ab7a628ca87792339ce7246779860ee5a98a1c23ac738ef6bc30d853845fce71963ac779f6e6833c65b8e38ab98778cc9c2568d6b2abc8ca85a85ab5a655790b73ece32c415e6490f0b519d35419217abc92e0953b4af16a629ce1ce718eb0e735c3b412a6b5955e4ef26c35a6f4ad09b1de6fcef1bf3b430d9f48c11e26ced43c354fb0c30c36ece76740f63ec73b3a718778cab3a32a0cb6bd7943cbfae60cfbfaa982f4cd0bd564ce99f1af1af60d956b4624ce9831bf0c543cd7b2e5fd7119f35a624cea4221e1a76bc43d736541da878f8b2a30d9f0fb08914a76ab21e21da879233343b4e1665cd0bfbf21ae1bf37ad29633edf10ed37a0dda1e768ed9f6acb3a17a5cce1614c7)
(k 9 14 0x39c5a99507389b3b5e50b9b2a35cc3ba617330c66c4a8c3baa5c4b51e51993157d06bb0e2e43bced324e90c31926a8c918632cb118a1621da4a96e12a5c825487baa5a83288918a5e9f633248466caf876ae62be8b8908e917ac39920ed324e71ad2fa2facc9f630e1cecc84da2e0b7664fb6959d0d71f63a43bc60cb718e2c55f1de7d8e721e1c976cb50cf95f21e7d870a2e3b4bd69445c30c2dc718cb694fb0fb35c3a47d8d761cf1614354354e71713345c4c90b99da0d53b4668c943c73b322e443c7397a1920cf30c23cc73c4758648c3a46778c28b11366645e9ce628788e7078b9ec39ae01e47b254c70d50b92546494624669cb70c72d42643245b94a1aa38c659621923b4a366412ab98e333216a4497a32e38d710718cb21cb186287897a0793b4b71812e460c5e962302724b5695853edcd0678d76146141aec29e2324b9865a1e3edcf05ab3671890860da50a53c4734c096ac28e79930e9306db9a75cc43c788fb1ce718718b52f4c71a51732d43947b30a30ac18b99d235a5e87d8b538cb10cf8d6afe0f2778e948c0cb2f473b4a17a32c718e72d50f0ef0c56b4c926d79))))))))
(br 160
(br 152
(br 177
(k 9 16 0xbd12ab98b31ae16a2946b97e2e635cc30b999e638cb05ccb30a535c5f99e669e208794a2fccd0ea94a5a8a48be866d7b2945899a678d38cb0378932d466cbf46c6588d92652b5e16214a5faf617e63c2fa5f8ca1a73c4bd85f906528668a50bd8cb294c7116879b52942e98b2f65b4b896a8597a033c8109b2a415e3a96266a165585e80b531d2f2f431a5e97e2c50b2dce3026ccb97312a3ecbd31c6785d9ae1232f4bf18f19948cb139c2d65f85f86c4bf0bf2da59cc71732ce6197a91815e658d730ca516221e17a5f96e02d4792946c4bd35c0c22049b16e2ce6185e94a6682d4bd1732745243c94a65a1609b0ad12a7d97331c2f4d739ce90cb15e33c644d70d394a5f474cc6b1e0ca2165292f0cd33dcd0c715639c31e4bcc729c5b8b798635c35a538d733c955cc16b29c2ad7331c578b98fb30c2d6b796612a21e499ae35a14e2cca533d970a116a0a933c2f50b2fa52818e18e4796a858e70cb2adb30b119a2d42d47395225e5083e8cf196558c485a92f2f45585595252b1e30617a9796e7185080deb394e15e7d9862925d8a48a933c15e439961525e95a70815a2fd23156658878cb865d231832ddaf0cb8ea2f56f0b714a32eb5a1e7d88799768c17e17ecba46b38b78b709516257ae6618408ad0c898b2fcb3871b2e12a735731992b4a502fca90f2528ad2c412a0de5f9522462dcb16b41673165497e162719730692b4bd33ce5)
(k 9 16 0x3347086556f42d730b799635e5bccd62c42cb9b2e19604b9c242c558b732d7363c62c35c2dcbf5cd832f60e532c71aee0cd62c19a858c79c22dd7b048d9d16e66aee0cd17e3a471a1616e1462dcc738435c639ce1c279ae69b838c5f8c70b532c30c658c73846ba161c2bb8394569961ca618bf05899a77a460e532c748d70e52fc7196e1231232c4e50718ad384b50ad0b99c24a8891626683425a9c6394bd33c2bc669e6b382f5c90798cf65c2fcb517ad087087297e1772fd8b34619e156668e51c20cf3942cce12d597065b1659cad6c415a1ca5fb160fb3846b85e9cacbb320bf18e68cbd15ace82ac316d8b9267867b326846859f05e9976c4362e28bd72468da163d735ac16b3bcb98f10ef3cccd1ce65cb984ab2a1ae4c8bf0669027196a15212a3bc408409c61c65499a528b115a678b998b17330ce90508b98c7254254cd0cb19a16b65c2dd7331c5d94a2e665c9d0cd2b59905b8cf38c19ecba4612f7f435c6792a19eceae619e30c6595a5481c65ab6a254ce850b322b55d3845cc29c5ece30a52c425c2c4b55cc1961a94a5eca916214a1e4b50a5254bf0a90cb0872fc692b4cf1670b5a1e17eb3b2e17e56827cbf19eb998617e739ca306336b3863ce3294cf36618f33cb71cec580e333c6ba36c7867af6cb8c59a30891ae0cf59cc597e878659672b56b16b26e2f621ee48e762ccb82dd7b0cf5acbf6744bc6796b5cc59ccb8679c65cda109b19a1b329d731663326745cd7b0e55e4cb97e33a658c7872b421ca3859959d232f55708d838cb998b33ca518614a65aae1d21993628599b2ee52ace2ee0b7384294c31ceab84bce10e31c2858f359db3033d8b038c5694a678f366d573260e31e63855716eb9814a1865a9d218e70a1610b294cd99e3cd677142ee0e31d236a70b128586688597b2ee66ce1665675f549))
(br 164
(k 9 20 0x1af2c61aa3841f42b4cd324b69c50cb6ccbeade2da58d0f10b0d9ade32487a2eb386a96f17d192b9a5e18e3ec186d78b78fb45c87871a16b18e297110b3725c5b308792f42d890871bd45c97b36b38cf8d72ce1ae9b8708cd38d532942f67185856335c31697ae61c21b5624dc94a1c676866ce132466d6d59c0d20b71a4be95a728e10708fa5b4b50194815f438ce13341f4bc86b96a16a3bc70ace6482b4669c61125f9da06bb36ab9670bf1a359c4bc858b3b3621666d5710c59cab62c1da5f8649ae31659cef1c6a98768ad1c665c55ac619b37eb3865d674bcb1817edcb16a9af652b7a0d73346b429d9b59c5f83947894a1aab697e1ae55d1962c62d9732619615a77af615a2fd6f0c4b7665c2959b052b36bdace1ca12a70852ba2192b6ae6e2862d0b0d714a5cc294bf58c69c294ef3361a7294cdae632d570394a505694a70a1632658ccb59dd702b4394a56f42d423d7b334166b99c2ab8859bd19a2160b325573385675f42242a6c597e76b5e6783a4648619ca3b5bd0e505b9d207530c799de354cd2cc3b56d0cb166166cb8e338418e768e319639c5b87396d0ef334c905b99a5b4d50cd1961f6648a9384890bf0b775c3941664099a3857d0ef0e159cc933c58c2fc2a633cbf6ec2fd1910f15733c9780d667aae5f9c6c5832c5f8e958d970ceaf662c19e30dbb0e9325533bc58c1da668c917ea98d50d51c65ba6e0c3346b18b1a322c67196d3ec2fc3943bcd546431c678ed1aa7185599b316cb8675b33ae66c2dcbdafa1da75db90cf0c365d896ec33c448e31bb28ccb59ca55dc1f433ca504f8a315333ca516d2fcc90ab13e153294cf1373165b8ab95330ccd16f1ae38c14a6497e85817e8596529433ca999a3847156d5cceb)
(br 155
(k 9 17 0x3247d6b431c1ce3a8594b51e4c90d23b4a91b50eb1945697a395bd01d442c952c407d48ce71d25698e0e735cb50ad068d5d6742cc758e91623e8ae9991525a4ad0a973475035dad1615747d2d4c910b3959509508975448c5985993a2d44c8fa01f5236744ab2aae8bd35402d573394d70b38c72d463cb738c5fa160b51ae1ae5fa1648cbd0a9835c5097354cbf2ca5bc35d5f3ac194e93242dc1e4870b76d45f8b11232546c478baa6a94a0af13e2cce71d648c4ea1653b1e918a95ec2d4eb054a1616aae96632e2ac75857cb342c770952ce3a448c4e8c92cc508a52242ac5a50b1791d275829d232c657d935cc2d2858a51d67198e08594eb08eb1122b418e919ce2cc16a858eb38cbd056891ac27d8ab1d616f5cc7198e5b8438a30b531c3a4508a35cc718ad2ec0c72541732c24aade2c2479662bd230ab38cd50a98b342c2a431cc58fb2c24aad26b9c20879c635d5306757b2f22c25e4bb316a9ad20b09c65582ad67199644c58648ed2fc38c6a8c90a133276b3aa98c58b71da2cc55ababb83bd530a1574eb0508b33ad5f1e61ae1c6b382f4528b138d690c997363cb78b9aae57cae96617335c22414a649aeaf82d4548a535d6f0b996616a4d96e29c0ea648a916e2f454ca52fceb42c1660bd29cb09d6b7809b5bcf32dc8f040859abab09191671d22de3fae62b43ac254ed26cc70952ba18e768e927c23c73411247b3a768b30ed28467447ace1612f4e9095354bf05f95d3b47095e0e6adec5961161161675732d22c2b28ce85e8c95857b16159c2fc2fc9b54cef48ccd)
(br 140
(k 9 16 0x30c15a4099eb38186568eb0b39532b4cf5e4690b3a46d196b0955ec59d8b1cf37212a2b56754c68c5ed6757ccf0950ad1a32ee1023792ab3986061c1a4aae652858967016632ca91462fceb5e422d671ae529921ca142cc8164e31ca0197549559c38c588264e51c63bc5299d59dbd3543bc1aea9ae62a6b08528d759c2fd631992c614a0a5142f2863cbdbca4ab32675672c239a675713541235e56317932262d530d518f33d6103e97716a2cc1f4a50a52b4c306916a2b42ee4a94a6783c895355673959506843eaeab924081467387597e2a6778ea2d459ca50bf35ca9324aeada0b533c16e598cf5cc658186b3a465dc48c598548a99d62ee59cb5966618ea2464a82bc598b09869196212a166548c92945c4448b103caf20d6b38b12a415232992679de0529532d6679921922d4508a51732f20ca64952759ae0893325dc33d7159c2f64aac26a854d930955dc254448a99620bc98b2546924c2557d17112a14623ca91532245cd57294cf38ccd)
(br 176
(k 9 17 0x3a45f9d65497a1542a4750a927431c5e95a35a07548cbd2c45c4b5075167594d699207530c1744099633ce50678b3394d56f46b4b886192a0fa5a81d4569022d41ae3a8d896ab886b8b5574c90ce93a2c463ccf12a162ae9aa07d0eb2d43426a92a3c86b9022b4589ca0b11f47584085b8811f4e52a59507797a19e324a91ae17e1922cca918f38c6b8ea192152738d727432a6b42a46497a738e32b40eb28c38cbf2f4b50c90cb2d4719621921622d41d4c96b42d416a65a463a2649a12f4e90d096a2f41b5575232c4d55b438c7982d4d704aa1630ce90ab38c306619de598648654d686917a4a8d510f10f68c55b1e12a63cbbafa718649de678162858a917a718ef5a40b99ae548ca1125f9d60b15741f462ccb18b16a5f9d612ab384d8368b30f259cb10b383c9863a85bc792e219481167324ad0b388f1941e4d88ea17a2ccd52242cc2b5670c31673165e8c9194a90c30ce98b1e4d50bd98633c8117a2a4953bc35a648b512a1735bcb385ec6495a778b50674751b4bf30c09531c5b90204f8ca1d5b1224bd3a52333421eb384b9c6196c58a70bd1122a4fb0b72fa156c787dabe59cb319d1f662cb38d698f09517a0b71e4e57242de2bc6b55f1d463c5b92a2de63ce52a4b364c1ae5a8d78bdaae5dc5dd675f45f49303687d2c4668ad0955dc1c43947935a254b5055b5e0956bc890da54835da32e659d9363c0ca54992678538e33ac1d97f4abb1e54c6c5671632bc35d9f1a31ae59d5f0e31f615a1d4bd18f2a62ccaf8d72542164a97d16e17a64ace17a5ab5a0d68ca35a4a8ce8ea5b8c92fa6e4372d6846dad7258f0568ea2243297a54ad215e33c5f4c78af29c14ee68ad19535a4aade0c70c32550b10b33c5d8d6af604ab5a67b162de5e83547249533cb7966b3863cb78b798f19e32952112ae814e32b1e5e85e9aa658ae8bd11e0755bc479520cb1942a4ad2bcfb48ce1)
(br 182
(k 8 13 0x648618ef1e62c4cd1c6123322cb86b9973c42b43bccd1ae194334cb8799ae2b4b56b431c23ca5334d68ad33c294b116e18e15a679da719021bb2c65f8ef1960f11941da5f8891965299e17e6b8e32a41521deb49122d62162cc1e25299ed086e59b48c54d772fc1da6595a21635e678679da64c63d7716e2be19ea9b427197a33a6b4c79af1cf0bdb925f868dc939ecb86790b38c3543a47996a2f5e16846743c2cb82d5e16ec71b42342daaee0d51da918e4aee1236edaf6255d)
(br 218
(k 9 15 0x17a3a4768c915a2d46a838c692a417a5f823cbd33c38c970fa354354b296a17e33c7196208f10b25c69162569ca0918bd3b46bbbe19e3542a4ef06797ed096907697ebbb7619e568918bb8790791772f5232fce50b19e21af342679ca24658ced1bb196bbb2e0c4aee754e909197e7682f4e935c42c2b4684bf33c3462c57315ac983bc32ccf5cc54cb197e0f256a4615a2fd77395f91630cd9962e635eb1a1662ccf0cf1960b52f50b5a421e8595f64c19eb19535dce30cd8e56ec42c72b2e3364cc31d6b0a962c45cbb2fc1ae748ad10b15a7287d8e50e532c2a4bb2165fac621619e0cf3942d46397a2fd0b156b1867aee7182f4e533c858c90e532c638d52fc6b86ecbf3bc216728bd38d536f4a50679122f430cfb16617a65863c8f21e24657857aee2ee6781f68798621e2bccb1c90a32accf2b5bb0cb35e0cf63dbd2d219633c63c66ccf1e6d7867ad2b1887b2618633c55aeecb866d2f08586b8cb25daf1a3324216d7bb22accf032c5599e12a57ac619619ec7b1619ecfa4625e57c71c58ccf18e67d8f64d7315315616366c2955333c1992945ead26f50b0b190b18f54ca51da2dd9338ce1)
(k 9 17 0x2a40ea6b817e919322465089d354574951522b4342648953a5950b3059902858598cf16e3cc769120bd3bc63c2ecbf3b5230e30bdb4259859b261c6bb84ccdf9121deb99970ef2b5231d428c558449422cc2cc254891421665fa46324d50ef0919de3cc891c6355653340c9224718975dc316e49bf1c912a568ccb2e91848cbb82ddaf6c432ab9b924a86c4952b4648a933c3be6ecad19b65c2f463ce3b5ae4ad27082a5bd18b5a4919b90bd1d55ec54b4239265cdfb323626ac63dc9342376ea8d5ae6356cc86f50b10b15633ce119671aa61c665d710cf1932165ece3071af65dcbf2e6af94a0e12a433c59467aee7286a8728728e90e52b56319235c8594a0f248c4a9773322a4cd2fc42c6f4cf0548ad32c32ccf0970e52b4b30cf196618bf48c31ede8ed0cb5dc62419e32d892a4394ad1b739e6f4c348c1ca54b42b18d09bd64d9702b5b93943b4798a90cb3bccd06595267c6c4dcade3fac79c23aa65468c549cad08b18b19c2c9ae62a610f25e52b262cc342bd8d0b3662caf83266bd0b2946258f1ab68476aa610b35ec78c9b3631e559a158ccf38d910e107295ade8c71ae6747182f6ca9e50a508b94a4a8bd335a137a0e145d632cc3bc31eb99973842dce31c512a7685e86fdfd33a7159937217a63dbd2956902b4ed32c2fc42c5e9960792b45f94a7280952a4c314a06930cad394638c96542cc6598f0eaadeb98798a90cb5a4ad3852304a85dac62a6de94a16aca81e4f11de66858c63dbd65c651690490cb1a4b2b7a6e4793942959905fb7a384a91e63bc394549da0c9294bd2b4394d08588c933a39448c7292a0d794a7295aca856879162254c986e56348c1dacd98f32a714dcad2708458951ae2b44bcaf98f2d6598ef0792fccd5cc38a64ca52c62c62c666b421af0e56845ba1666c6255331eca86856331e16e156c78a554dbd0ab3b4e333d79))))))))
(br 164
(br 140
(br 187
(k 9 17 0x13628d5b0a33ec1664dc7dade7589b99a32c1d4196594b78ea14a629d65f8cf0bf35431460d8114e1ce1667587593629c3ccef0fb1aa6590e18a354bf1930cb3ac30ce51c60fb28c2d4cb0a330c32d932ae6a8778cf0509d65f8a31aa6489987798661c679e652856cb32c633cc386196a17e3bcc907798614a5a9aa6682744a98a17e58cfb13656cc339418a1f4eb324678e318b15630ead858d1f1652fc4f9f66a830c9d302112529960b33ac618d5334b775c2542fcb714a5f91738c59917304d518e187354c30a710e354cf0b31aa284cb0eb2d419677862c8739c16a659d61d63545297e648658224b535430e5299e19d29429d6730c355a93941ce2fda914a62830e4f8bf986758ad99e354cd44431632d1716722e668b197b31659da318b2ce998719332de0872fd633ec58c3ecd52ca2f6abb522666ec1861861865b9ca39d630eb4ccfb0ab97ebd8778b362c26654cb194a2c6c08b1b526583ad8b1963547799ad78ab9a31a358cdd8abb1637671843871ac6334cb66c35ea9b0ed982bacd8ab32cce8c19a32ba29d370d5a6e68cb315d1aa30d1f0c119235458cc3061ac6dc9f63464dc8f8c1ab629cb6b0eac84a8cb16733c39c679c62b419e75826d5b39c9b98a0a50a566437aadb02758439590fb66456d8139cc9030dc933252856b5218a675590c3604e51870ef33c32cc3933192192ae9d60a733ce33357d)
(k 9 15 0x2a630654cb708730c7782667790e2942bc951ae79823e61ac637a10e61aa6728578c308f1de438b197e1aa21d6d39c35419277986668b891719b08bb12c5b5e19ab986bda35ec30ec58669bd66c66d7b59c2b2dd877992a999e033d9b564b68a515960d732de18645c30cf315939c2f62d58322e08b94aeb91166c295712b26aac6069d594dcd7a660d718b38c142619de1ae79a6652833d8b45c4dd8754d8513713754c54c2a65b9aa32430e59c8faa6619170324d72bc324ef196799822a626626e5583eaf645c3bcc31633ecc139c23e61cf30d745c58c69cb19f65ece72cc2a65b84cc77aa66a861d5330c35459ca9b0e2c661854cd74ccf31633163ec35cb28b19f66a8cb45ca50b98cb45c59d8733d9305fd832fa624b2ae60d7abacd84cdcb0c1624b99e60cd27d8319eb78ae85f84f9732ba67873992cd87398633630c6255d19b4ccdf9e61e60cd47cb998609f35ce760d5709d18b30e9b8d79872e62662665fb162d4c90ef1b132cc354ceb05baae2ca0c519abe8a52b218a64b363542d4352ddb5e45d8902fc8f8ef6bc5f4ac852b4a6288f996cd8b330ccf0fb0bf3947587785b98114a8f85a88f94a3025497e23e8895914a77823d7f23e5b85986294a5f9aa6185a9c617f1af2fc8f8ac9de6199a0bf1813bcc33242dd1760c0c39de6a98615930ce51870acb366a8668a56bc8709d18361cb70bf00de529867785297e604ac9aa35e5bb7637667828c314bf3ac3bccd187354c954c32460826cb29862dce52fa31433c2cce50d3b466a8be8bf31434e2fcc526c26c69c4d96521c5f9921823146a86a99263b520c571437ae28ba1921757d0c9225810b792a3542de5983d93660c5f98a1632642ec598c116e6a8c90bf2de5fcc53ed5939d5b))
(br 155
(k 9 17 0x2fc31c5f9d60a33bc3bd59354728608ac9aa718668c93843763ec58d852f62c23edaf3543b4ab86ab0ac48ac96127cb284d8769aa21c50bae5647912a6a8c93ec748254fb3841566a97e0ab1f6bf8af38c75aee5b85b8ed1aa19a09f30a639da38417e998509933b4d50e330a2fc30a7698e5a8639920ab0c29da4d98e10e5d8d716ed794a17e0b726c31c669561567185597e16e1ecbb3b438c314c597ec3aee22237a324990509c62fc2fcc94cc35c6496a0c597e668bb9c631ced1590cd2b2998ce8a519d334ed3026a982133324eb54c614c49652fa5642d42d4c507d1761bb0752bc4e9127d83b45a82dcbb09d60cfb2249b325770651972ca3e8bcaa619d332bb85584f9f6c9ab235e38ac483b5630c9584e2b0617b6bd7d19b2eeacb52608b997b2a6758be8a105995919b17698b465a8ac8609590bf60cb7a622a6c28bd8bf316bb8d7966998564c118930698af2889ce05851f1de3142c26b93e608c9992166668608a53548b0294c296a07b294295530b52c24f9653042ca5a98a2a664cc935c314e70c2847cb564cd70b523e61cb33549b022459ab2324529aa1da638cd0c7384ab0519c230426cc51311826686144496a6a97623e18b5956f3acf305fae62cabd8dfaa62b2988a9b5e17356430452aa6c98715931c52a6b9869d5360cbd96f61464c3aec9ace14abd81cb5fc9f18560d5917eb99791c506b5933365dd5913160cb55bcb0b4602dcab3acc50af1832a611e2624f8af564c51595f4e70bd9aa5f8e10584512547484989f04a9825b84d98a354528f22ce54c225590c196e55c6a8a52a64d96a2b2c28b785a8c52dc6a8a50c127cbf35c39c26c598c53ac2cc584d70d73ace90e728c2a67597e64a662b22fc2e616ae5ab2628e10acb96608b98738e909f2ce352b797b30470afa9885f9926143165a8e11aa1ce1d2c58eb17e648eb8b75ed775750b)
(br 135
(br 187
(k 9 15 0x2b617b59ce697f346356d497f32edf8cb9ab734db9a356d9915b6ec3b58b16718933aad98b10b3460c556d1765c57468d17584e69d2076ac6bf8e696d68cdd87d96d59c614b6b1605296a45c2dcfb58cc588baa621617e8bace748b18d1af60bf45d8b55db918b2ce0bf26d5715747c7d822e5faae658ef0aeaae216d19c60cf56cb38f62da19219259c0f26498ad68bfafa47da91a968c28478b0a23e3ec47da30ed5fdcd664182314e70e7264528e115d0ef39c5f99227c26c6384f9b332c6057d45ce966c39ca996d0769d239c708cf16117e5b4c962d8702fd0b2a61f65b9d20fb604e108739c17b2cd1f0859d21867297e1d245c618619ca19a7099617e384648e93ec54cef6cc3ec26d5725e18633ccb0fb24c3ec658e6b461869994a1c21966484d8cb2d4324fb0fb1966196eeb83255b09919e30c2fca5394778e14441c2c5839c78a2e16ed18ddb0e16e7dab61c239d331331c261afa1862ac0dd9bf1ecc715716e5dab64d9670499d221c669de11226cfb15716e16e335530bb33c334ab25e1bb2c6528cf30cbf3b5af)
(br 169
(k 8 11 0xc35cc7098b0ed11f385af0e30e31bb26d9b0c50c5a2e6b8c36141ca618618c93bc45cc98c335daf070b0a0c935daf61ca511f15914a30db91b914adcace14ac5861a3ec985e4d711729461ae6326c385f8439de2942dcd39bd35c2f6748ef11f17e7699a1ce136324639da2f261877a66b6b5e608385791da35c35d6718738c2945e4649aeb982d4619ca117294294b53c45ccb38c6b160ab116d7a3e768769925f99e33e17e3b435d170cf98e26ce70639925285a8c93842fc6299ecd8bd8e161c31c31ca50d73843b4cf07b136648bc8d6b3222ec988b8b5624324b0b0e192334334bf3b4b76bd5b)
(k 9 16 0x61dbb62c35c538e317e2ba65aae2aeb78c98d1b7639a575572f2b981ece30d70b529c6289522c5f8ac8bf32d630a50d72d4568c523e146658ab97ead86b8c4aae5ec2c219e4c557193565a72cab9862cb31c6b195b0d72c61ae33c5daae2624d867822c4dac6b995738c38c284224ed12a5e4628438e32d4c708f68c55c5a86f35c31c09d3b47b12e224b509d0f612eac83db7a30eb28893243a4c526d5b66ce7033c62473b16ab855d9b59daf070996c982ac30c709f6c987d85599e2959b58c18666d63163625850be99e19e3342dce90cf18e76b120cd9d2638cb1ae33c66c2d4c738416a6b8cf0668e12d43857d31d891ec3842e65b8529c26baca1ad04db02be84db36136b89892d44d98b2d425d7d15a72c5f451b3607496a63b1230eacb7a0ad31c62aca1922d4e139d5b45c3c4304408619e2264c51a935e1d2cb9851c65a822260ac655c2d55b73418256ce932464cad9110e92224c4b50e32aed9b3606514a385a50b39ca384184708993a4b504c4750cf2944096a30cf1624304628f107d2d4648649c222e5ccad94ab2832cb79ab16364cbd99b65c6157f18513364d732ae32e5cc0b796ae2b36bcab6ac8d78eb85a99e18aae8d7a2eb39930569c235216e16e6b88768c68ccf1a33245284a9c234634670b9a5a8314e709b31c294294c532c294cf0c73842d4274e135d1756c6bc69c1c2989af72d730e159d335f50b17f31617d2f2c5aae2f20e15e4714b54c4384fb0e314a3b4728bc9c2c281c2c4af268ccdaae1cd55d7d17907094e2b42fca516626daf064b267d8538e51ce62acab986685a9ca0c31a333ce52943026f4e55f433c346858c7294619e21562fcc90c919e768648638cf624e159d2f)))
(br 125
(k 9 15 0x9b294c982d4a5614b98c29af08f8a7196ddaeecd8b0851b0e2fc72a365fcd384e85fd7d2d5610a5615830af5cc352d399347c6fd7f6141cad38a32fe32cbf2e6cdab62c22fd671332c63846a84f9920e51c2c19865581c23db5e5786a8e147cbf821cd52fd5b0c95bc19330aeb9aa2dec48e158c182908c91c20c956d875dc35e1c28fb0617f08fb4a5f96160c302c18c1b521ca5fafa5cd5b2ce6196e0c1ae62debe9825dc2e6c18b0aee564c91610b7b26ac8cdaee6285fdb33366bc6bd7758ce71bb1960890c158452ade0acbae336709a7396b7ae6c986256f61458d771a530e66c2ee31caf6fc60cb0ae61120955cc19676912578324af04e9d2beac2d787397115918e13ab09861a972c61b123465cc73afa2fabb83b4a32e6312448a566d6f18918639c32ce91610c35dc739920d239ced0a50a560c648d38cb2dcd52fd5b45c0619aa325931d6d498517e0c50a535470b0a304649650e716e594648e31c216e6a874d5930d935cc64c728e11c6b38719675dd2f)
(br 120
(br 195
(k 7 11 0x12f6e56566cbeaf667b7a4c4334b889799b46d9359cbb8262539654bcd38d992f624c1ae609f5cc678c6867b1631633433dbd6bcbf0bf59c778e354c0beb12d78d7aca8b8678ef05bb9ed7aa635a30cd78b75dc17d26ca99862a664826cc322ebb85a9ce74845caf1ce30c1ae355cf2fc7791f60d5b)
(k 9 14 0x5f8c90859832fcc30528952fccf09b39d5b0618e342c7985a99eb3856c67a3e2eeb38bb9572b6c59833b418e3342fcd70c094a618970c704d8bf2dcd709730daf0c9b0225ce70d794a67ab606697e17e738cf56c62d7f55c33c42c2fcc356d6745c6246bd6718154c56d650e71670a55f459cc498616f13e5aab2858ac8adb12d3861838d315652f15b60da304bd311d43a26b55b60c2dd5304bdc5694d698556456565189074b1285867a5e34e30ae29b95646bcc9aca35e614618cf31aa994abc84b8a98c53ac529da2a659459c2fd530a5594be99e2b262435d650d769d9316732660ca995976429c29c55cb2b5e608b30abb5e2ca2cac6b1667b9616a33e14a604d754c2d55961426c69cd70c70c098ed795e2ca5f863afe34e31ccf56d175cc3ac56cbb9aa3240bf26cd51963ac71a161ae17ead9ce2e61c6ab9af6b46a8a5116b18d7ab65f41964097d1892fa45ace6782de6bac65cc69cab8649595bc5f4cf56c56c5cccf2eeb382956308f0d7136594a519a5f992ad8b19736cc5cc5f8bb9316cd671312e6e2b62618d7869d892ca528608cd13158cc9ab2193262acade09f35c2d4335af33c738c354c58ca99920cf326594a51b10d77153159c216324624cf75c33a52ab2adaf219e2c61d6a99572fc314ab9962da3145297759c12e6188f0b514a678c195ead812eab853ac6798668bf0ab13e65aa605792a448ad8ab8cb2fc970a5204cf47ced0618408891655cccf29c54cab8c5aee2ce5dc8917725c2e6529636146f4254529572eec58295af5cccf2fc0bf54daf052acec9862d53614d70d70e7192578294c92fc67855c6486a94a5f85f9ce1926b835e4d8972fcc308f06f2fccf75c1865f84d9ce14623c4a99e34a324d75f55b45d9b))
(k 9 17 0x678c31c20cf60470a164bc3a47792f60c19e1867794a2de3b4cd1c2a9861ccf59445c6b50b2ca2ca2b277a5e0cf5659b12f5f5930b709f1b130eb78618ed2f25faa62a6798cf17f0bcaae16ab79ae2fc2fd5342ceb1a30af1610ef6bccf97f30c5fb060af17e748d545c2dc658c39ae2fc61c5fb5e17e17e61b3e3bc67aa607f3a426caf19e1d25f8e142d5b0b7a661d26bc6b8ef54c39a888c919f68c5946ec2dcbf5ddaf0c90e116aac9d21116bc352d797e67c77b06ad87181762fc59b461d6d79ae3bd6f1970678c11d6d48aeb021ae70b1618b1d65f8e31dedd8bf98b60c6fcd7af6ab85a9810cd98a18af2862b3a60cce99931474ab21522d5311af13331498b7a16a33d816ec37a2deac98a1bb2d5816941cd2cc7196a07730ca115a7085a862ab22b25f85bca32b2605a90b315a709920af17e5a8d48e15fc6a56f16f0cd8ea9e36056f074b025f96a17ed7b460af3046b8b798a1ae678d397e336bfa2e85ab6be86b9832a65941a46bafa0bf42d81061dd31d22166b8dcaf2ac9890b796661d6564c54c3b48b3521da1de12a6bab2c98c98bf32417ed78d75f4cf0e98b30c15e46b84c9d2ac9633121c25645657914230e5baa63065646189b3b5850b50a98b53042545e4c996aac860afa324b29ae16a2f62d4bf28416a648bf26c2d45f86baa616a2fc9b3142fc68d7f1833966ccb2ade599d611138ad28a11112fc13e69cc556425e2166b8e317ec19a7038d597159b2d42542fd636241826bc5f8d198a99afa98869c779af60cd183b45a936c49651ad3462f268d9b17f60c734d28d196ad3ab21a94446b55934a2a6594c95843a45b8b79172f2ac84d9da638d18e930238434ed48639a3384edb5e0cf68d315f55b5cce7))))))
(br 155
(br 171
(br 174
(k 8 14 0x1a32f618f5ed0b0ed1923162ca5d85caf6738b995f0bb3363255368466c1ded398f62ca99a13cc1ae4d8e334a2e6be8c92f68598216e3cc62cbd9ce2fabd9824ab9618a2c4971790c176559305c96a4c096a3ae136b7992858e59bf54c39c5b99b1e662ca9b5e02f4953046296a2fc42ccdafa28464b4275866d652fa16a33e6fcd396e6841ce334c08e12d57d19285ab64c41365d83344d99d2f2638335a93125e4bf3b412a2845990b31c5382b45896a5d9c21aa7282de639360c917f3149b166858988c4995346b78c0979312cfab615a0de6a89f1f49b06b15a27c2f89f254684b0a424d98a2845fcb31bf2fe5f9792ec5fd7b39c1bc1361624798a3242d4cd2dc4b8b99a31362e6af8858d19765bc8f31c0b7142629ce1592fa629621425e8cd0a1324bf02d450ade31e4799a2fca73ad23)
(k 9 19 0x2ec66d233842ec35d9b1d6798c783c495192ea81d691b9acc97b42c3145f9ca246306c797b1590a99d656d610e74c5d5073b1e54c3150b1c22b2584d5394376396b999b39cbd8d7073ad2c58e348466cac8c487295b39c23e5b9215a45fc8fb42c1862ce763c2c42ec5b8b31d626cc7242478bd39c31c588e738418a2f4e72fc3362ece727c176ac8bf39448426c5c9ce384729aa9181c2919763127597b57c5841d6b0baa48447d8b3cda32d41e631e73a6254c1aea98c78b739c70ad217e31e7387395f2a662438c73b1ed7864b4224698af631217b594e70729c20e52fd231921996fc22cef39d8356c54cc78bd95357c54cf30df8728bd39cafb466245858f0bb32ebd8c78bf54d233ac2c233eb48e3342c181aee98ad0ad26d8f18f38c6dd7316960d530cfad2cc8c1ab635233263d6962c6a4b08639c6bda16bc8e586bb3633e72c26c738b9976cda4631e8582bed1890b0659c48d532ed6102f4b1332062b46332cd97e738dd99b42c2c4216b98bf33accb96376c78c7aa6ac9d656c1c29186b9e60bb35c60c5698a18a5f862b1e73a6299833a458bb1d6608312ad98b4842fc2ed211d6a9809b334bb17e38c75aa618b6d5896640fa908909362f2565991d662ce75a4ed))
(br 172
(br 169
(k 8 13 0x1ae2e66295d3ca1d61dec387995d35c7686649098aca876a3e1da5cc33ead8adb3248d952badd8919d2e6825c2ecef33e9986a8b55740f2cf8ef0e2a32ae86051926439c1ae5f8e7714c196a16a7698a37a1da5a9a71ae3851f61421ed38628e930acf86dd830b53a5951850d72d474b0eb08bb9bb356685811a163cc9336464192c195d0649325eb0e1e61926855d6542f42f4891820a57344f8b716933639acc9832ac79033452b323c97e18e38c5f8c53c40fa4d8e917e649da18a336c18748c2b0618acc8bd73460c60c7935a484cc8bd6e46e439c72a325fa66ce8146cdb7e12ed3869ce792ec395d04d8e33ac6855d63c306df8aeb4e63d8505ba1e21ed38d098547c614dc9a163d7308c83050f38de164c464176d3b0a48c6fc465a756c18e3351964c39cf115b2ba18a5e992193324eb3bd79)
(br 173
(k 9 17 0x34e6a97708f66c6b47086bb4ecf863b261991c63a4709621c568c3ec7687d9c2c29aa30e0f6c28998fb1cb6141aa8fb4623e314ed2f461ce90fb0fb68c38c5f9853b5995dcb71a30c52f23ec1aa76a421e31aaaf9bf33ed19992dd830629021025a85c9aa384648f62f2328b50cbb8a34e3d96516a62b5a0b169cd18315a71ec5f57702fda37159b3940f6d1b6e1db38a778ed9c51c22d59f6147485e4ef2be33ec2b062f469c708d39dacc9ce16a0d38b34ccef17e1ad30a779f62dcd50e905a9d2638d38c715e7787497e6485e85e8779aa3a5ad3326681ecd516e2bc16e6a97e7283a4bc98e11e598354c29f62c4b7384664665971972de6fccfa660ef3ed850c71d2665951a71a7615790db9662fc478b708f5bc23c5f9bb67da339d231ad09912a35a72af218a2f24cb0a12a16ee68cfaf207b31c254d71c60e3255d50599ce7286b472ade5b8d697ed18bc8cf8e53148f835425dbf714c19aec296a6650b)
(br 177
(k 7 10 0xaf9231e60b73547686297916615d3153139c29c6b9e64d8c18a72f4f35ccbbb76bf86ed7765c4c59b57430a8f9733b43cc7186fd9b39c1cecd97a60d792ac2deb9891afe2be2627388f9e6d18d0931336615791792622f2332bf8bcb36918d1aee16ac2aba14a304ed2ec2ac19948d7f32e336376bbb0aae8738e14c4fb)
(br 185
(k 9 14 0x68435a594d71aa798989ce1ae0fa4c46e4d19ae7385f93618a5e460cbe9970a322ce704d8a33147497e33a5e4c748c3043049198a3246a8cd0ae8c1af26b84f8c929c6691679b36326394718719c219b31466c5e98367466d1f35433a64cc10b36142d5312d27385b8c9abe66c14ece9e61c698b9631e1ce62863d9d30ec1877a464c41a160cd547dbb2ac60cd38799820e13cc2d4e7614614354ce9e630aafb961ce1e6c199b4c44cc5aafa738e119a0e139cd51d20b7384574bc9ce2de7495f31c2f2648d51ca5fa460e72d4674ed5a4bb0ab07b19b31c64862aca2ca17e6496e1920bf2dcc52c429ce148c396b28664d763c5882d4d723ecd8e98e116f23ecd94e7983f96f064cc55bd231d30c548c5a9791565f857476afed38628d763c2d55f39ceb06b5cf18f64c951a939a63ccfb323941d2754d492a39430a6a5d505bb0ae68e688fb0a3a5ad04a9ae614e568cb50db9bb63c729851d218f16aea85a99a43c5789f29dad0d09ae715850951d2614bf72c3958361c39c3acd6b7632a17d67dd7306346e5819291b3ecc96e0b339c675990d1b96664d764c1c29899d63c2d46a84f9aec2a6618331e5b87082d495754255ad3cc1d2c7b26bc872c27c708b54c463da1246dd8e28e2b76c28764e99d60eb734ceb9616a3845f4c54c4c2afe0b539c262be8c798e758c7b426145bcbf8eb1ca918648e51cf35c5fce372c16abe9d25b86a8c51922626086a897192e59a11cb1a9684b518f614f35750b)
(k 9 15 0x72cd52621d660c4cdcb3cc6ec989831663ace718f039d9d6ec665a918f5858319d66d931970cbb46e286b5c564c39472dad2ba748eab060e14cd9942c35465cce9ab1ab19372cfb0fb0fb674cbb36d68d48649cd32e7db3217a3bd7916142cb713231c4ccbb0b70b742cbf07597a66d791627590b0b739c5983a5ad2422f4c70e71ca4f839cc50bd3a4bf2d466c3ace129c2dc3bcc90478b773cc998e17664c5b9aa7db4614e61c6fc2f4ccb563361311f6cdbd63363edcb6a57f1c535617e5eaf20e717ee69190fb2f2755a968d5d48c29c5a83bc2f4584e92625ab4630a14e2f59d0bf33a352cc9856ad5d0d4aba32e68d9f0cbb366ec584cbb2668cef0ef614326584dd9ce6147095e13e0e927dab15ebf9f691866dad0bf72cb08ae86e59b63c18a2f4668bf66dad0c16659d0c56144643cc5bb9a38c5f8cfac20b32fda90f30fb2dc5f8d39c6c2b5609f14eb787d96e13edf85b85b85a9d28597e1e627d8f68d331971bf6a4734998859bb6fc7ecfb614615d506accd9da3edcd1bf0bd1dae6b5265cc2b320bb1cedf87d8e108f89f0fb3bcb3355a909f1da3ecc709f09f33e7d86aa3e5b8638bb1de6687d8bf9ce42ce305da4612e5b8998b542cbf68d835dc3e2c28c283ad5d0e51d25f8cc9612fe7db5608f326638cc9cf2cc3acb704f9923947086fd85354fb0eb0d542c7297ed1a461ce1d617e35c738739d6d198f23c2eece97917933a6643ac354fb615a31a130ac796e1d65dcc2875b966ada71c504f8b71aed1885ba6b08c2b5235274d9d64d330eb0fb34e1f6c98e31c2c28e58bd2bace97f66c332ce82423957f2d5a31a917e7685fda15e40b572d7f326c2838444b9667c16ecfb0a38cfb60d5f)))))
(k 9 14 0x35ed898161c0bf61ceb64438c5a8c90c7a32de8648b537a5f83045a9c60eb6f5196bc394464eb1c639c44435c5c99239c990a51c24446487197a5aab61733ac73a46bc82fceb0d733431ec589718b5cc759e634e718ca9ce0f3654d717339c71a4217e39acab5a17e5e94a42c648d69d61d65e85c9ce17a71838dad38579163050b1e48cb9187295852d439a614d51af0c50bf2b64b92a6ab5a2f4b90c18bd2fc1aa3e8c514a90b7a0b532462890890b3a6a8254c71aa71b2a3325e45d8ab13ee68fa59cc88d38e6b7e1562dc4f9676b45eb3a0ef5cc6b4c184a97a4d8e31c51e3376cc85b97a5fb6a6685ccc709738cc29c276ad20c539c314444bf3942e65b9ae0c139ce916919335cbd05f97a152738c79d6648718eb3342dc4f90f1a12fc0bb3a4d7983356c79a16543844b8888c956c324c10c798e39d2318f3ad792d42dc669c23bc738bf32aad8f22547785b9ae2f45fb421ae2227186b9c24b8c98e9b423fa1ca5b9aa16a5e98216a758778bb97e9188789f05c9d23346a8d72fc7585d9de64a66b0833470b1e19a608e2ab661419a79831d2339c334629da185684392c2b026a8da99d1da30afa9c2508708c5b021af62460573123354799723842dc2fd236058b7343b4758728e148c1e65c981305791bb1a70e16d4304f35cda11230ca98248c75b1e32ad0ac20d73047586bcd52e4734bd0c71ae70b0a5a86bc6042dd5b314314bf1ae1c52eec08c599d1896bd95304e719a8c82e6c0b421361365ec3a50b6741aace8c16ec2fc77b16bb82ec5088b0bd0bf42c9b39c26ced0ef33470a461a726c28cd718b0750ca5b866af22165197e5842e4ef3ac38419a3d89b3bc6b8328a12f235c748c52fd5b3255d)))
(k 9 18 0x31e30a38da10e35dc38c2edbb6bc64cc2b2211e3b41b96ec56996778dd85d90b6bc2959131633e6bced0870cb5acc59de5fa461af3421c6c9b56af8bb8b103227296e18673873b5e478284c09aa5a8c92ee6456d16d0dd94ac89af3a43227699a19f6ece71cd3227297e043942644cb09732415a508284cd26c2745485699a6498613619a5182f48732cbf3bd230e71c630a6b84396f2fcc383bc73b3e1ce38c10ecf97ecd97730e30e6bb9a0cd1aa324bf1ce38c6bb5e19b664bb9856450f0c299619635e67ccd8c33ac324e90cb354bf1ce35c39c5b9c6afab617e56c38c2dccb0d0ab66b96a59c56c34247b5e3bc56d5f61c2fc326659670c9ab632cd757c7799207795b39ddd15b6559119130e0e72fdaf0758d79d25fb160bf32d671af0d7996c5835469cc932d9330e196b39de9187283a4bf56c2be61d5b0c1324d70d51ce2c4559c630e62c48c64b4e778749bb316b3839d5b1363bc55826cef30c23cbf11115671b5e87ac20cdaf2608bca46246324bcb5e6442958506599239c66c8731e1aa09d35e6aa4612330ccd08f13e28c3549b1af35c5d8cb305bb5b40c2999354872c208731e609ce0bb39c528ab5e5af38c2c4c292306585f992758e71af2ee1cec79c631e48c798e709197e649de35e6bada24635e48d7905d9de43c5f9925c56162c21c57cc30c32fc05899a32452b5e619de16e0a13bc658668cb2fcc30439de2be658658b72fcc93ac62cd79aa0cb6ec2dd7938c1f4284d516e1aa5c85b979176628478dd97e6185f8c5324e756c15b30c5d9de1567286a8b71762ace359d19)))))))
(br 174
(br 114
(br 172
(k 9 14 0xb348d3b09ca4633ec296a30a0dfa46c2a7230abbafa17e16632caf98530e5a8fb4fc304d08c168c3edbb32e5cc12a6ab421826741aab9b4ec2b4a2ee3ec614bb9cebe87398a0d09797142bee2b1a5dc950bcb3668cd486a5775f45f5a5794714d089b3ca594be9773142fa5cda70b9abe8d8e88858b3724d4afec296aa48b397f2e6182ca85fce71493ec176c2ae648cb50e734e60c9f860ce755da54c41771d6628c109b2f22fc6098548d7d0af9ae24657c6150b5fc2ee48d7f30a6286a8c298ad3831573062a46bf97d2f2342c086ab1aab96a16f65cbc83ad0b2beb98ca8bc97e634bea4601e58548cb99aa246628b99233059d15f24658c35cce8bbb82615734e41eb2fab98be8bd1c2bca46d3b4a9b8cb81e56a58d5dc30c67b0a2fe6746757730a628af8d18eb39c39d7717d17760457d9d15f614c319e60a921c5614d2860b3a0fb304658d38cfb76694ceb0a3766943059d5dd7909719d5dc67b2e1ce30c32c32a614c56ecbca465dd7f51c05f9635fcc51827382f261cbf314306bc97f35cb717932e678315791796741965fc71922305852f42dc5accf59d3f08b0eb1a3304c286757f0b75cc16eceaee5e4c0891afa38ac298a0cea464fcc50911825fd852f4e74dd19)
(br 116
(k 7 13 0x1415845886093f2dc12e2fc578d72f45bab617a0f63025e838cb72fe5b92a23cd72345e8b093e6085a98a9b86045a9ae87812e5aa1e6582d5a132aa0a162620d494947cb996757c2fe59cb9abe599312d42cc524a092e4c4bf0b72d60c12fa46a924c40917945258132abea8e262a093b3ecc3)
(br 179
(k 9 16 0x65a922cc5242ad3f0d51865998f3ec33c1de19e56a76dd85882ccc30b733c224ef4ec0b1224cf55da90439961662f4cf4fc27e67ae62fd230e143c48c0cf2b4e1091aca624d09776a4c2a721b568443ccdb12594385830b70cf16ed78c4b42afa9216e4dc578cf02ae67b52614b348c2de5b9f69d8af96b6a4bc98533c5b85b97e0b757daf1a91f642d8715f5cc9b85accf0488f21a930a4899e31a578b932c6a45c9952fd234fcb510b0d486a4b56155f15633c5bc30a619de0c496632a385b10b3604ad33d230c33ed3b0608c31770bf30c42cb77940b57950f33c91165196314244b50c326457cbb982d4812a6795a70a923425e4b08c7b0a0ad12a06948cb1764d0861b0ad482fd2330a5ca72be866d732763ca6a57b0dd96b14e2d65f99e2dc25ccb1bb2cd771b1382196cc9890c495aca8bf05982a8912c4ad0af1326181572c4ad33cbd1aa3125dccb0912fda948c1620916a5e502b4cf48d951c2c4a7e19e0b11b52f56b66531091b2a1b51e41496d4796a4784b0b2a5a830c6792a2fca49611613526a92232a4c8bd6854104ccd195a5dc2ca5eda91771612b59533c0c3794912f5410be85ed7d5dcc306057b5f4cf0cf0c319e595772dd490b524606156b2445ad952d4504c499b48ccf4fd19)
(br 95
(k 9 17 0x8fa7e1ce34a9cab6232a98a9a662c2a08598eb17d062afa618314598eb30c69cc12dc11a2dcd72be2ac3ca5a98688847d7735549119282a986848f14123213648d7f2e6232ad91f2dc71a7e4889c82dd3956c8c97d2665c8618234c32dc2be5a9aa3b42ae618c15f5810a096e5cc5ad0f15b0b75cce724698858cb99220b9306918ceb2a47cbc8bbac29c8c59734c49b86ec9117350446579048a4616ebba6e246c0848d372e461c1bf62dbb2e6918b9a8258cbc9374c5530ed2461822e6bc97f4649b95b262488bc9312c4504488d20ea4c44c4b10d262862c95079232628b514e232674584c5244a08658c52b5952dc4647395f16e2fe5ccada2e3b44dd236a42dc769232e45dce34fdad02c45bb4aad949232292ab8aba6e5045f4a98315a54e49f89ba82ca86a86aa922324dcc1162c08685611ae2d65cc75b1608756ca0a661532dc5585f45e98a91a6e0b718a3acc315616e57ccf0ab824d8b196af95b2d45dc7398288833d5f2ee6aa923066a447862d792fe5cc8f8bcab64dcb717f3064dd230b995b6a45bad638d3f2444e416a0b748c618e76953956c2ac738c5a4657d370d28a7106464b72be38d3f2e42eea493f05bb1639cb993754c18b734b9aa6b58588244cb2b5414c59f)
(k 9 17 0x6a93638c28e878314b530c23cb719e9190f17911a7dab618751d1f1772a61812d42358563c2d45b8c548d370355b14dc5dcc295b222385991115844dda92f23c867a62e6833c48ce705c8cf48cb721ead830d5b16151cfb03ecc551d1f07184a89b2dcd503b89b2dcc54dc98b4a04d9d66287d9375848f9475f45cc98a822322161495cc4c49b0bf89f3ec478605492cd190a49663bc40ac2738489731367698a2be5047d83ac166489815249f8b08b091e27e4dab65a84ec6f3045cd3139cd704d855ae62fa26ce71ad5845f51931413b5f4e735cb905a941584449c22922926146babe16687812ea3a3e4e49d9733ec30ad28478fb61c30a7d9495f44e57356c2be5fc2d44fa3ea488f8ad8a49f6608ad92e16ebb85cb0aa3a321872e6a4a622ee4c54130c0b37350f0fb18548c2cd0f059a1e3ec9185b8b951c9fb9aad8adae61720ad96e7da8e4fd1f0709f6a48a4a826a85a8c12fa50430a28ee69aaad87795b0af2b67d98515b5ccc32620e70ef48d5b10f2c248c56d855f42b461cbeac27d9732626288782d46089730c30d393ed1f2c583)))))
(br 106
(br 179
(k 9 17 0x10b0ef0675732cd3f13f5845f93348c8789d89193b2ccfb0eab526d53902cce357c3ed735241f69f8312b18b32169fa461c2ab933070870b0a675892be9b830a77a4630a7da761f64dc70a921f62169b93907d95f5249d9821a116e9b8a49f64e577085a6e3ed3f05ba7e2fc32ad4a7691bc25089c8d4a7627232a9d89bac23e8d487d524334173685c50d715e38d951f435ecaac29f82fd2312361c878e4abe3424fcd798721e719955b45246782aed0a6e608585375dc4ec4ed6117e91832e33c71b42177685b12c2708d08e315eca8afada9fb6a091ada9f891833d232be9f9c21a161c2653f15e3561e6d0a6e1c54fd5f266ac87993716b57c7da76c296a0579de9185dd371592eeb98bbabe0bb3042ed776bd49137123305572b62929986b82c4ef19b6c59d2bc668d716e3625cae6079ae6bbb2e18a1835dcaf8b719ace97e2eeb0a7e1bb48cafada0fb2c24dcef4ecc900f3714e0871b5a635591c2c3a7210b4dd571592da16d57ce32e61a15b438c85b060fb5dcaf9c2da8624e12be376675596145b40fb5b5770cf16e2fd2362c5b4c286697ec18614b08bf48caf07730a2fcb098acaa7e1de36ab0857ce118d16230cef18b15e79b0a3ec2bc46d5f38d3b5a42de7996d0c3b6a3166642dc6495ecaad20cb25c5985adb532acc9ab0b336ab1aee17b6845b84a9da5accf1a13123aa1d530e4ab4238a31e57acad486a495384352c4ac23162bc31e112c5b3261c61da16a5b51d50ef61cb28778cb2c215e5f8c391217e5099a11e3166784a95e70b3a3766a41dc3bce78f361d9d04a95e61d610af2fd95077b0e2fcb1ada91867867ae617333cb3067b2ab08b705ad733bc5bccb16133caf0af0ab334bf4fd41)
(br 155
(br 144
(k 8 14 0x15f25c2ee2f6d095939cb30b996f675231772de2cc5ed612d235e63ce30b365cc2a762ee18934e77a46ad855871a7616ead856ce354c6145589d9667982b6579de91b0e0c09922d53b0ca8bd0c91c6d7aee59839c7995f2cc1f4b56842b23d95b614172244e716f2fe5ccb095e050b0a5dcb98c2b4e584af3bc638458ac95e1de1e4912fd236ac2d42f4c5a4617f31691b5e0b369da1091b5ec295b58c0ca2b2c299d2fc628194cd2841771dda95fcbd9692ee5f855da95cc34abd97f0d7624c7ac2276c28b98ce97e6143156165467433a91afe33ac28ceaeeac9ce2ae1929d95915763c5bcad96148c13b27ccd8f619b564a35dcef09f1851575ccc596631622c5d92a2ca246ce8b9b425a4c29721491dc6557330a50819d594ef1ae27de126cf31692a62a62dd872e62f65cd8f13b6146bcac89d9de33a6bcb70912fd771591595dd7f38cc1)
(k 9 14 0x2dc859122ee42d5b1af0ed5dcc10719562dd3f05f8ab08f2ec579da3cc0a11ecaf0af26c639de918b085a4b971458c5c97a16e48c693526544fcbb8ce8ca98a9192214961cb18af2b608d16ac49614fc13e798579de1de5fa460da2bc9fad266b5a0ef48c61cc5ab61de2dcc10ef1ae36ae68c12beb48558b74fc39c48cef1c61822825d8b71c6c38738ef1c645826cb5142324a0b561233bc146c58b739c71a7e588bb9850afa4645845a8221632a22d5361c31216e19a3a83291ea9b8a16116aa988f24404db12ad8bb48d570a35dcaf9820a30c52dc7192235c246c590b2be668216519ce2dc669361165ca7e5fb3e176b9b0e654c68bbb52604cb8bb95f6141c1605c50cd91e57c48cafb9ac298d0c2922caafe30a18131ae28d1b0abfad22ee24634217ae0aee246ca8c3ad2b98caafe39a42cb4847859ac60af1e4c570442cd723e3ed854e4604685730c55fc5fd6955c18748da51a50b739a48aee12261417ac2aee304112304e8aee0ef61d231771220c15ccbd615a51ab123122c3977182c091a2ee1875bc61d732fee298112355cc909b3465dc5cc1de9197a54c9db0e24657854d0b4fd6967559))
(br 143
(k 7 12 0xb18ad857b0a17756461428c304c73bd833ec306d097730cfb0fb614ad85199ec3a8e5cc242d4833d8b05f99abd8b1b0a30ac1a92af833d5b166664564af183159614fb0b6aeeafa7218b2ac564cb17e0778d760c1e65799a27c5b9922d62dcbf5cd3f)
(br 173
(k 9 15 0xc590b047850b329c93b18751d0f0a309d9de478c28ef314658a113691891871a7651cfb0ef32439d3f064a460b50b55fcb29a739c2a6b6ad29f8614b50d4a16614d6b9a18b0b92bcb52d62d650ada17761c5dcb6b5ad28caad29c8b287d8c08915cd77524bf05fc8f1421462bc1de3c9362859d51c26c2cc4d87914277a7610b4fca497e0bf28409b142a3a46778b31ae6486b8b319930e30e71a8e276b193343ccd05fd9939c77864b0e3022fe709f60af3bd9d15e6bce308f0791e45095e77a460a13bc31d0f5a42bcb50589de6482463857f1bb43d990b714615e26c51b76c3871871a1eb19ce0e328c23c71afe3bcfb51c069daf2c2919ce5a4af1f6157376614b09ce3ed0f059a1e05b5cd26c2bd6173c2cd9948cef4ec3321a528cd718738c38cb343cbf85c96d2fc5fc17e91b4ab18b98952da13639cb68e09c621ec2b4a2c2b48918d79ce5f95e9c82fc71ad205b5bb1c6e084db9a615690a32feb99ce9fb06173062ae6779921611896a45842fed2b52c3850b0235260450b0a0b50c526c50b5211e284618c5614ed51c0b939a34ad48d4b0a5a4af1421a92e4618b3142c39de9c830662d610ce98b2bc9b19e306599853bd3b48d21)
(k 9 18 0x3166956d1535a4314b6ae61233ecb90b71af1235b58b0c52bc71b2a9f8d7a6604fd8b32c51ca3b4a3c93f3bc5fa46065a7e91ae61234fc9d9560b348cb51472c661d0f0ef0ef266599920c5a467789197e1c63e85ecc5a464780f2254ef48c7081a51e4ef48c8919d324b31aea082ee5bc999de51c9f8a398b5fd23059a466489994743c34a1f53f13f2d432d69192b9b5a6682fd3918b50461ca0b5617e17ec58a08c928c15cb50bf3353f05fa7e60b3e15e2cc0b31bb2bd3b3bc28c9d9f6919730a3aee0c53ed2307da8ed0b0e1b136a5987d82bccd3bc36ab697e9187d9b50ef48c59b42a0861d4715e5049dad228e1de9187dad22ee48cb4a7215e43c2bd234ec1de2fdab18b1a16bd63097079192598324489de2fd232bd41060ad262b2a21e0bf58d23615830e68af1474cc5dc5dd3b31e15ec197b6bc1af2bd3b314b9832cd5a8ebf811669caf1829db169181c655855a46a3b0e27613b18aca8cd30451d875a52100fa5999a19a77b062423345f8ef5dc1de59977564684b28b18b1a425657716f16f3045fc5faee34ec29af60c222c1a7e0bb35c58ce31592cc62cb197e2762f6ac89d8c16143057716f306598b193b31667a42c39ce064ae6908ceab21855fce10b71da16e16e488ed18d1da5dda90ed5b4224d399ac58564c18669da608b35fcbf1731c2242c59960d1a4234669cbfab209913ed197e1592358d39c30a908cd0b32fca11570acb0a5b5a32fe62cb535c3165f8c5b3e16e132598bf60c34262cbf2d424c32da12ee2d4cd38d5f05a8b70b538d3f1662ee33c35c3245095e2dc5ccc19662ad3f33427ec197e67d411a515f2ccbb8599772fcac82bec197e6a4b69593042fd3f3ed49)))))
(br 98
(br 115
(br 144
(k 7 14 0x1870c5abe2eec397e26c26d9730a1850c15a43bc4f9f6bb98531691a7654cc394906bad261d475841825943ada530aa4afe16330e3ac69da116d1a1694c12ca6154916932a9cae60b75dcac9950c7ac25cc32ab095e32abfa462e65fceb0e8ae6197695591a1045b2e5fd592fc684acb2a1a5655613041d6d59636046945889903d9c5564b513b34a488a161432a564c15a537)
(br 116
(k 7 10 0x6b45cd3115b0992cc988c107b16e9f96a0af1b44b8605492b6598598af16a9f9920c0992654af0b327e2bcb54dc166b1898a6655c0ed5dcd0a72ad8584b31a756d3b15b0f6d39661f64f8d397e306bf8b74fc262564af0af6540faca9821325aa6ed286849d857a6e598a4b0a2c25fc4eda756c04796248a6e51c245493042fea495b4c57d)
(k 9 17 0x2f62dd471474fc30466461848cc122c8f0bc91ed5828ebc91ec382f24792e16a21e23c972dc9b0cf4fd5b15b2623049f9de3322ae608498758c122c304831365b84da7e9b827d7f04fa8e2cd612e614748cef26219530a17f5ccc2b4a9c8878c31612bc5989b4ec12e3048f1de2fe57a8e1de2e6bfa7ead85793b30a2e69f9310489a526c26d7d52428e2765c89db2a6057d08f16635cb52d2b085fc9f859a92ad851d7f3ed192558304ca720b1b069cada4dc1e5490af07916e15e5885889f30450ada9f855d37292c0869c6a4b8afe2c2caa7e0b74fd5b0d2981525830c154c998c0a6e55c714d48162adb06caa723483483a9575f448c9915727e49899845a6e5249f96e2fe56c34ead9e55fd4926ebe8c1860afaab829a7e0c155da109baa61873ac2c2459650de60a924e469469d194fcb71530bb96e594c1a7e1333055748c491530b72fe16e5a9834fc306bf9370eb2dc4cd574645f45ba923989183797d0beb3e91a6e24660d3907590b2dc42c3047590b1bd7d5248f24462ca48bea6e26e2462ddcd06096eb4aa627e27ec197d5fc665574c4bf15705a982674d3a9229230ab19471872d29fafe1395dcc7963047a46bf84a88b0eb2cc17f48c952ec55822d0b27c674d3859afe2dcaf5cc674ab97f65c1e42ec48c8b664376bf95e2a69f8b7ac64d85f48f0910790af182be8be9bf162356cd91611647a46bf82fa6ad7322c42848d7f304246bf96a5b8be97955cbf4dc24457c6158330ee29951375cc6049b9732f44dc2dd7359418257cbb8af2c69b860a920b74dd3f69c35c5f5370bea6e58aae0d599b38a5f5234dcca8b1b0a0589f660a8e0c16a4c29631c560c48d954fd7f46559)))
(br 117
(k 8 14 0x1691495cc0a3564c94dc558669422721922ee5ba6e5f8fb18319a8c8b716228cc924619219a9bad22722162b264a6e54cb497e0912fc29c8115617e4c8c9194162cf8a997e123335832844dc595494641472a6b0a465cc47d5f04796e2ac2dcd70ac95f2fe54d0b2fd3717317326e368e91372e62fe5b8cf4845fca49532fcc9054cc34cc2fd37465ab22c17f524678465492dd5b0c2afeaf96b1772163cc5cda70d397ea982f5532fab081232c4d3ae6ac848c22cf3565655fd3715b26e9d83bd612b61863ec5aa3ea3b0e01624597e2653715616e5080ea5b97e5aa1619a2dc638bf3b451c5f8a4abe678a48a9a6e8c9821462d2588324b096e9b95f1f6064ad28582dc66ad25cccf2fc04d99a9b96e2c25387799e1da16e648cf2fd230bf0b595922c5acac97e0b594e23cb1334cf0cb14e2fc6545f959324b74653f)
(k 9 16 0x2921654fca305a9829b85195916733d190b096728c136508b54dc2b2a3a32b486798503353b27eb382b4cf56d230a48b3a3e67866ab6878fb0b515b24663848c9b1424fa6e2b256cb9857ace6481e448b0a292af84fc5cd775a56709b2921774fc61ace6487d8ad9922a651d230ada8eb4a4209b48ccd32c16e48c6917733c093284cd54c054cc14dca493108f91e1ac55a7e5099a4f83489899a15f3354930c6497e768a38ab18648c48d210ed09f1692c422cb10b330c53ac2186568f215a50a4616148c988ed43c2a6918c32fccd0c335c0c7967182b09854ec5ac5a53956ca993115b51c6b4b3a7e9199e02c4b3ac21f4cf13b2a627cd725c09759c791472464ec9ba42578bf324ef04fb5a4fc2d5530cb17705b8f627cb53ec56d0f0b996e9b8be8992fc4dc9db4a768a483497e858304ad96a2be8596207da8e4dc98afa5e82ccfb0b51024b8bf30c5845dcc195f08556416ad0b02a485c9594dc34215f6856d1735654926e51c9705189b2dc0d3a76578b324c459de28e4b84993b2e66189b97ead85b83e8579f64f8ef09b2fd3f324e9)))
(br 90
(br 194
(k 9 16 0x48caf97a6585f95f33c32c2dc6bb562322b257d3f33c8b10b1862c42dcbf15f2b227e27eaf9532fccf0b72bec19820b756456435da71492fcb088fad667b0e04ca8e2caa484f89095926537119234d70b933cf30b1149304908cf1311f64dd5909c99e1313025b4aca924dcc127e5f8bf88f1495f45b85c8b4ac211e60c5b97e4a89b84cb06518b094928e9089b9a71375fc1a35fd835243056d5645642dcac97e5e9ae738638bf8aca924c89f97346c9cab228e9089c93b59ccf13b2421827386792651c69d592342b2484cf196558af94713b39cb11672b21ce4dc9da425b83169f9592724ec9899e59c8d97a11e4fcaf8b693160c32a6b85bb065f9212ce2fe57d5942ce315f15f2ee468a398e292c495315f16b3365dd6728e2d257d590acabea495332c2bc51c58c2624495b2bd4931ce70a39964ec1e54930c2b29f8b4ace23ea393b189524cf3b42bec393f13f04ab8a0c32cc58c8d9ae1865dcfb2445fca75242fe6ba6eac87189d9ae62c12321ee7a7215ea3ab64c42bc58c8dabe1867da921ce9fb063561bf564b598f2cac3833d230cf61cb4833d232bd3b2620af35663a6e57c2c22beb499e9face7082c4524c317a2dc28466c8716ea399617d51c5785ba92638a38b191b524e10759861866584697d0c5a2e5b8658c33b41666197f1ae70a9227e30d6757c4ec4c4b714931c658639c215b51c7085b9ae16e658858e14e49d95e8782dd5b13354c5f4b0a7651c98851c5fd8715958cd71862c66386b87191a31cc152435d3f39ce9)
(br 178
(k 8 15 0xe309d93f2e4a30e72fc1164fceb1c659cb10d4ace1c6589c217230226e5cb829086a4b4a724fc6a44e4a09c6b386a4bf09d9c6b394162c5a4919671234fd7f0af1232be9faf22728f8cb8795e4c926ce719a3846b8b185b95e5e46095f38c2dc3044885798b2e4e72fc2c6ac87399217e6b8608e738c6ace10e318b3cccd6a5370ac8c91c69ba32f28714911c235e2b66a45f9ce1596ecd48ac97e7584fceb3342dc21e57ccd33ce30489c670bcaa488c87182be9daee4fce159c61c9f8c104db167386accd0c399ab493f35c4fc6085599a7189f9c29b838c2fda93044fccd1d637670a92da80b330ce10a493b2be50421d3f384cf1773cd6717e4842924089b9490e0a929f969384cd05fa724fc9b94939cad)
(br 226
(br 141
(k 6 12 0xad11f54d311c228ead99a2fc5cd590639c24ed670569c27984fca0ae62ceb49191592ce7d8bf35c57c51caf99e2be8593b1ad504e30afa8e2ce9f864a9227e5255b2620c30c35ad31504e9)
(br 159
(k 8 16 0x2a61225e848a1647cd19975b43257f2f2ac9d62a65b4ed17f17e2b26b9ce0ca9922e67995f17e6b8ed05f97f35ce760c60c16e858af99e1227397e7182d66bab238c2ccad38462c4642dcac93115f5b4bf33c3044c4b99792b6679c603e9c6609ce0b726c739921c6709620e10e12d61dac495a678bf18916d504cb0cb3cc624d710b2be71ace0b3a822c4af97332c5fce70b11ce2644dcb738c324738af96e6b8684c91c65cce13a41d94dc9191962430654da15cc5b45e53757c284588569c22620b73ad5b0e159c6ba223cd690e315330698871875a32ad88caf22d256d3718b26eafb4e23e2e6ad8b9ace2b48c859c791d23acbf0b397e5cd5f5ac15e9b871ad21ae4f8759621c63cc575fccd)
(br 195
(k 8 13 0x1376055f4ed81316b68918eb6d4c197d2c466b124855b734eb3ad4116733c9d89dab619e9cbb226e47c669d638433ce320c4e4a0b16232afad213647c719730e34dc4ec6d539282b3b421a74dc5ac6ba82988738d0835d674ec59d412cc27259ab60e3316b497316d2d2b3871b42678a987199e1c65ac74967505311e459c758c084cb12ad8a993b13b56c5cd410cf17956d3976462c9d9410eb1c69b838ccd0f31666b89d9413ac5cce120c464b691f57d6906b8e799ead84d9674eca38718f35048f864a6ed08718a08a09aeb595b2ce21654d374c48b05bab651c56d3b15b0e726e59d3b282598352b395b1375cce148c47c51d5b0c4a76b3838c7996b59d4133c1d259d414c4af15b06ba6eac83ccd754c2c4e30d70ad56c4d8e326e9d8719594c4c1)
(br 213
(k 8 13 0x2e64e41446785f9cead828a4626e5cc9194918b56c524b399e1735ad6d6845cc7393704cd735f4b398f316a09494c430c9c94727639c26c4dd5b0e72fc56ca0ae638da11672b646456ce333c1da4e55b2e64dc18e9b9c2918a48b996b505312bc59c5cc7d8e756c1d2ad839d5b6049c92e18633c739662924dcad9d617e282b9a469c9a72e256cc49831492a656d791592e648cadafe59dd90c48a0ad6d48af96715f33cd791f5cc4dc62c4aa7219ea49412fc42c679c6d0839d7316b504b39491532fe9ba6245838d332be2f617eb9874af29b81aeb99971815fc71a6eac82be679da2b22fceb04b8933244c4ed3a433c57cb9a1671a920e756c56cfb23e465470e30af9c69b9674ecc1)
(k 9 17 0x38cc59730385890fb4ec9bbea3129c83a4c199743d4756c2fc26e4d86197e598cf0b310b56ce36842b65f8a0ae62fe7384a8ad9672b4e148c59cc18b3a825653116709b1c6189384625815249b8d29d94e459cb6a76ad839dcd12e1490e31cead93773417abc92a292505b52cc5ac39d5b5b459c524b3ae6504cf6844e49d93715b39c5cce10ad59d2316d2ce4dc15ab38d3ab69d8bf91f51c5cd415a469c1bb69d7331659d411732cea4a62f08b691f2322da464ab98331c6851f1a168d5f1815cc3066b58156c604d79a159c2aecd82fc73aaecb85cd57685595242fe1ced7a923cc58a660e32b69991f54c0b756cabb06306a99592ce9889898118954c6843ccb91b56552117f1a15cc66d5f56415f38c5fa163cd674dc302a48d7ada1d29b842ce359d3b0ad2321a339d5b2b2be91907397eaf842da35cd4902fce7085b46b9919525331490e756c31642da357c999c60e3464b991f54c39c23eb9aa69882bc67ab61366b8ad9c615f38d674ec18b2ce5bca99e66b86b9d20ad97e6b9ce2a663cbf95f38d377cc0fb56c57d4926e9096717e2ce192a48a99a14dc9887d8bf56c42d733a44dcf30af9ae3ecb98a9a621235cc5688597e9b9ce2a639c56c98a1657ce373cc1)))))
(br 210
(br 159
(k 9 16 0x16e39c22cb90931da2dce332a34248c5dced5b45845857f39a177584bc8539712f2bf8f21121e4d3ada316316bf87353717f5248cb123165cc91ac24885fcc4ab63b2b9ad262491afe2eeb08adad62ee685731a117a6b476ada5e4342a094903b489655a90d09c2b09791e43168c8c48c5ad6d48c4a9222248d612f26849102bd6b5fc5fd5b16b2765e5771112d665573177055aeebf8758e15accdb16b4b766682f4cb0b59d61da5b99e2be7185b9ce31e5aca08244a70a733c5ccd71c62b8b098b1612b6b58cdae6418ad93b2e6a48b697357ccd085ada1065b4cd0bf26ea08204cd2f4a316b0cd20c56c6c57333c648a39c62fe738b98e33844c95f2c59f0b30b69922fcd70d739c16e858ed38c708a48989c61aeb99230eb464af847c2dd8b3ac708f31c62fcafad266b0611f69c69c1ae8fad6b69970e74c49b85b5a7306a4ab2196384584c91ce16d0d7334c92b21965884a9c2d6839daf16d564b097a17a17ab99372be5b81bce12b22dc7385c8a48fa6491a11732c718e73b4e9)
(k 9 18 0x15b065ab615b384cf1e626e6b8c195b3767199a292282738ed2fc292ad9d214933474a620b34dc919a10bf4c433c23531524b5ab2070a6e4ecb31612926789ba4613257c3342cce90b35642cd6f68439c5cce148c38cac96117e67ac65a44dc6b5391391ae33c39d4761c5f54956c524a0a62137292504b311f1616bc5255b33c5845fa4614133c738e09a93b4a491226e39aad8668e95844e57915952458476876ad6b6b4226e316a097f4c5ab1e414962cb589bae6d0873b4e2dcc4b065ac5b53b26e1c6a3ab611f51ca093b0bf922122b0989524eb03ed47276ad93748c56d310c596d2c219eb9b421da30c678e31c239d5b047d5f4e45fcafa924eca395b3ac2fc17e768e756c9ba4626e98b56147306448335af33c56cb30d398952433474ac24dc60c5fab6d08669832b29187393728298ac64588f8b6b4258439d5b0b91ae38c992be1890a39f635eafbca488af9a15b42e6d0ab2057ceb2fc39d5b1d2565e55f54905c97e0fa524c70e72166b85cd575653705f56f39cac9574c4292d18b79496a456d970cf292c58b59495b42de6ba6e31e2da648e30d71c667ac29d9822d227652456cd72e64c4e71c214928e2c55b2627185985e55b2764c4ed2824dc6b84ed0b38c2cc3855b0cf35c33ce32d219e3b4896b43845a4d715b38cb9b06668306ad9ce1cea084c5413b4bf01af38c6ba765b428ebba6673ac205c9ceb096d4e432ca38e327635d5b0d74dc0d0ada608cf39c71a929082469b96d2922764dd971375cda709bae69c88fad6ac89b9412761594dc5853b2da5987d937304166384b6b42a489c8b98fb2dc4e4c32da1c22e43e96d39c4e5330648b743c1612dcd739c61a762769bab63165b49b97f0c18e7235494c4e92bc1c238c186bb9d2b08718e94c4216748679c616f3ece10e10cf38d5f5241ae668524af99e2c4e318338447d5951c38c33c35e33ccd35d614ed1b))
(br 218
(br 179
(k 7 12 0x2d25042bc449a117a61830cad324b3046a9230c589824c42dd3f3a4504cf13f0f627e5dccb07b33c29cab8524ad32c5f8a49922e61725f9691126691a27661863c6856b5b498891504ed17727e5044ec65541067ac2d08524b3282bb9310a099e9f85cc6ba7eb48a618615e3d8b491b25c30caf9412fe598a49414c49f8ee07b3340d65789d9492820f6579666782825995e6195a70855ccf11b2dc9d89f95742ce3)
(k 9 17 0x26e5246843ad235b42166b8e315f16129234e4e58b38ccf0c127e7392227e5c8a08b93b438c62ca9a3e5ccbf823e63d7f2f22feb4a7e9b84fc830e31125789fad215e999a158416333da703c88918b4fda71a758d775247592351cb59572a64cc5f53127624614961ceb2629b8b5847d4761d695848c93126e31e35ab4ae62d248cb9ada2322ee9bb521955a43b4b4a6ec59493421775a5794fdbb3342be759871373846ac679c619e9f84eca48bf95f4dceb1192e6679230bda8e5aca99312762c25253761c1c64eccf2464c47917f0679d65ad1913748c69d5f4fccd0c5a7e27eaf98214233c989231531a757cb591618b3ac3ca822621da35d4110b4dc57d4961c4c455d370bea160755f4e711a2da76a926084385e99a106524af9da1d63163ad6b2be122b9876af2678b59ae08b33ce70c5a1671a7e5fb3e28e6844a93f13105f95f3b53f33416947d47276684af94906b8585493348b6ac1233358b2be5253f0858c935cc13ac3ec6849989d95e6b828cd75242924893f1725f865cab9ae2fcbfa627385a4d71f627e3ed492627084c4a49c22be5e8e70d098f2fa98a1671b062be4ccd08b6981524685370709612da505a110b4dcb30a09372761923b5492bc166d396b61c4ed630b346c5f4b98ab91f57c42d3728e6089b96d13b6b4af912bb86097f15f524524a3a3e28e504a4b0e7582c457cbd1da658b08e735c4dccd06bb4270a7e1372825e86b953384684e714130c316a093730e1874fd7f2dc54ced0bf21eb58c58c5a92bea62748b08b68748c90649f62fce70e738d7752457c62c62ce7524cf0af96330ea4b422fe918609875a407b2a6649ae352304304b1b2a1922d245b022765789139c63c5f8af38c2242fd231875a4cd4dd21))
(br 182
(k 8 17 0x1611612b659c5fa461ced790f0b09635049fae627eb486856342c768769c619e6b8e71929f8dd9ad161312a0aa65a459cc12ae04d992738b088935c63ce34ec1da658cf4c43b53962c1472c4cf04fd6717e9189199e4c4725693b47984fc4fd6913f2d245947282669d61e66b8ad8b11da748c11871e14fc6093b2d21d2a0992418c191f1ae1f62fc7987699e9f8679c62b2738c39d215b39c324e90e735c71a761da988c192117e0ed56ce94e435c748b499259d412bc78cc496b2fe0cb5dc9193173c2e62e676996246668c917335dab12319b2465cc4530533)
(k 9 18 0x1c6ab8af27e58c55d8b4dc2bc9c96326e46c4dd3f2faad89193759c17e669970e159d4110f16748c1d66089db5e27639d5b2464fc1dcc90c71ae33464bb29b8b3a82d489f84fd8b13f3847199a1ce385830b49c21c6a0ace0b3122738c9484316578b194126efa88918274ac22d25042a6638749962ce6b8ee1ce4d88d9c6988505f11d24c456c61d971c64c465cb3a6e3422c46489f99ab99197040f2708cd1d2d48408a10b13a464bb20c959c2362bcc93a41d26489b9c21d63a470ac2668648e11c63a4b121458c58587177246579691829080c738467ace48474874992d487481e5a1385310e90e96b490ac216139d371c256c4fc6bace4c4b0b4227e758e30679c61694fceb20c192ad88f844ab6585a11d626e989d231e1313a4af4cc250b11170ad95e12e658eb3244f9d23cc67848456ce91212ccc939c33ce30b094e4dc35ab090619e719333848585460c748e313f1d96a42bce30bfa42564c14dc35e74a3e1c627e70ace1ce38428e5791b1674fc4fcd8b16b483a5af43c4cc608af4dc19a3a56f1675dc35d8350561045820ccd4fceb1c68cbca3e81c6708719a151c2bca39d24cc2fd3f19aad833d2359c48caba820d72bc35d630c499a9f8bf8bf95e638bf1829b8bf97727e18e35c678e11373355b09d9d24dcc108f13b26ed6b161ad4dc9f9415cc2469f8798669da9b874a8234270aced48888589d239c2fccf0cf0cd1373048d0f3204889ae21e1ae276609ce7186b8b38539693353f1234e49985585798b46cb4a824dce15840bf304e70770fb30ce1133186384d71530b3a82619d29882ccc59c68c92a262262708e30739c6608c90244cb18b3853f1c61929d864a82b38658e709138cbf0a099e2824dcb089fad27099a2ee1829b87084ecaf2662764dc9998264ac2087a7664863a7210f2bd470c918230d330c72655b0c5aa6505313a4ad)))))))
(br 178
(k 9 16 0x58846972b38385672f4246678b11d619e7185f8bd39c69460d693855b0b105baf632461c112d48324af19962d9d335230fb0c932c598649de38d7759d410b91c2a98648d48fb0cf1cead8e32c439c2e4739925a45ad1f2fcac8282679de0f335cc914138d6716705185695eb3992708ad923045ace0f367435c3ccef2bd730eb2cebc95b3246a5412be66a7e121324739670779920c91862ccef48c15e66a460cf48cad2fa778e11f6b3b7638c0c1282324cf0c91f6708e359cacb520a339c484fb2cecb8589212cec2a7603d891aeedda464d89d95a2f6498dd93ece957324cd0c597718b48c9f99a13b35c09b35ccd62cc13cc2fc5fc9f94e1565f8b742c7983e9626681945989b1e62dc5899a2f4c11ae2dda73762ae5fd9f0cd28c908ab9792feac8194b72165fc6d5572fc35c26c6b99ab991935221cb304599a61cb90cd28c1126686690a5f8cd9972322a65f845999182b9ab2ce9927582b22bcab30429c0af3059d2fe5595f3342f4b738c5642bc2cc5797956438cb9985185564d73040d71d4c12fc5683e8af2be588ac83e9ae5c8b18af9212b26084c97a2b2304af31c57cc5855d972fe17b2bcb4b3a5cd2112128c2ded499d0ca2e4bf0cbaae5fc5dcbcb3aac9927382cc579921b50fa598ce8b30c714e3e9c62d25699a2ee6149face70a6e0bf196488e711935238c6a4e71545f41ae5f85fb521ce1ce242bbbca719223a8d49191f42fe718fb0eb46430ad399d2fe73ab208799633c71ace1ce5f9212b46a417e26c599ce4fc6b8bf8853ad590ac828c556648910a0b328cad384c90469e61562fa234cf1865f83ccc10599c219e77ae62f62f6bf9733ac3ad5f32433c332648e35dd0f0c92ee0c95dd9d19e3ad4133549)
(br 74
(br 210
(k 9 17 0x4dd59048d612b6a39311634dcb90e32c4c714913742c5e87d9612253f2aed394717230663ab633e9b89b973564564bd95b4ec0de488614c75654915b4c4e705fa160e75245653731ceb3042c64dc4c5412926383e9591f61614ec9f9492627398274856c9d89d91e47c4653f2c428e8cab22b22b273a922b22462642c5472928c8fa292988c392115b1112465ac5ba7e5f898ab25c82fd1f3b41824fc912422425c83acb913f244a097e27e465592f4cf0fb13f1f6468be9a92b251c13ea4a763cc1731bcbea929889f94711ab09ce17e161484ac9ce2b279a6e1f643c5f91f0bf21eb08304e711a9b97218213b182d38b093e738c33a451c9b8ad8c728e47cb91412422d65fac22425045f8758e328491137564bd35c2c24689b8f25a45089b966091262c283067d9236155b0b95ccb09860e756c1dcfb2e65887195933c2b69c8ada8e524a08ab14126e3c84e5830a11e44dd5958c5051b31c35c3a561087ab64fca09c65cc27e749594dcbd384524c58bbac204f84c4b993e7685b9129f97eb485b88f98b2b66781129f99e2f633d4738c61860869d3f15b51ccf3bd1901a4619d63854957c2b6a3870a922b65853b0599775049d94914756c98ac60d0977584af96b5049894717b1c2ad877a7657a1e04d91ad38ad8579123ac2ee4497b2dc5589f93e13e79875abe7687183167596e4485baf62ac4f84f9e68581ec791d614e2b65793b2be718f316e70a6e26258462c558538bf9561365784d9760f2639da18b3acb097a09b2dc639e614e70a6e18b4dc11a539373ac998aca62b983853b28e2fd5b0cf0c308d6745ac3c98663cc6a764fcb31bb35e79867b16b08a3afe11ab984684489b17e7689f4dc3042359d3162c2bf89fae6266ad97a0dd89f3b5374c4ef48ccd)
(br 202
(k 9 15 0xb39c613f59ccf0ef2ce39c5a49f8eb2fc56448d6746456417e50aa624639d4731c3067386853713762c7d87397eb482dcbf28439ca38584e721627d375f4d704189915e9b8fb23233c2fa9d83ed194fc112c193f56c18eac8be9692ee9081bd215ec4845d4dce738cc10bf26e1832fab08b0ad22d2988468909595a53739c19e222778718fb39d3f07d9c6a3937464b1056c2356139c23d37304262568b114263898a821413ecc33a40af504ad03169185595ea0ace678d70af1675049b857ad26382bd5b1730c195ead93731c4dce3031257986a0ace35ca13841deb38675232b614e14e91ac2b48919421613bd470af09195eb0a1e19e3bca3a321690ad2c2b3a461da43d5b4ec0eb464beac259cb989191956d330b096631c20cb7156708bf59c6b8b38c599e079584c33bc2ac2256138c48c48ce12ae16748d615cc19eb398b1c68ca820af48c558918718c73844f84cceb2dd0b08d1990b74fd690bb1c62464ccbf28411e9195e768a08b48f22d21e4ab09f9995a48d0b4933234c1077284f34dccd)
(k 9 15 0xa49c9302608b91da17e604a38e31371ae4897a0af2924c42be9dace619c22726382442e84dce70fb38c7491a1f639c9bb0260833c8d2c44442e823ccf0c1ac26b8e923439d372e452433c6195b2342347926e708c08e10e3048a725f9421ceb09590e14dcbd7343023029b98214761c6fd67071aceac88d9591a4bd05e85f99e9f86baa698861839d2118f59c59c6bab21da71b0e2768d859ccf1ce38d3f2e42b215e57d6733c25cb097a09dace51caf2be6188d98e70ad21ab17238443dbb34e6ade556c43da923ea39332624dc35c7097f1634e4af89cace4c435d330fb51d5916715b16733ce110f35c69c6ba6e10f35c384cf182b0a7602355935c718cf05d11a1592f6f2932584e70e319e489313046a4ed05088d9f6618cf18e70a92be8608609222e4a38304bf0912c45e4598fb2fe1f65eab228e58c6793f2e4e70b90cf564589d60b939c2f4b399e2c418339c58922604306739721622f611ebf9ceac82b260d3f39ca9868d59122605472f42b24796733cc138d19)))
(br 66
(br 194
(k 7 13 0xe15645b85e9dad28758b39c2918768e91c2292d2ae60e115928e7495e878484b3942af856553070b32a385e8ed167384ac8c5abe9fad2464cb1371722f42e42e82e8a73842bc74b2a5083ec71a8e1ce5ea3216246c5c89b94723670ad26382342a698ad256c29d672c45a44593f2422d24fcbf2b227614e9face5c8cf83bd6721e39c57cbf0e7565692f4cf)
(k 9 18 0x19eb3828462c7dac226660d3126e58832d315644dc2c65093f32c67ace123087504504cf59c21e65962569c217e23638459ccb262a086591a0af31cad14111731c10f56ccb3845f94274835e90ac215eb48749216a45fd590685695647d96930eb09730b330e2bd3748450877ace2ae4fcbf0a393b2821732bda12c2f09593a59d1671690eb284276579129084496234274b6a13321c28e7495e5684d8518a12b627e21cb308310e5f9ce0c721c909de0bb4eca09d23321f69d94115b159684c5a7e342665690a38bf20c9d94161ceb0584b32422427d89997e564e71e627659cac9473b443ca09a12767495eb685883068cb3226e504c1b0e3169f9d61122cc2e626d3756415e9ba427389b8c735a32c504a393725c59c9d9371965784dc9d89b2ec4b8ad087a8e578cb56c276c39d6748fa028d4159c4fd6132c26e2bd772b674828d672b4e13243ac7790f2461de8c832ce11de15e15eb18cf43c15e778579366491956c2da7785cce11d60b3324ef584384678b08649de9182b4ef3cc74acea08578e10e107794216664ace9183b475a465f8da8ad9615b4ce82fd5b0c92463bd612ce418b6877ac217ead95eb48708b39dea08648af1c68c88c853a46246d683e9bb03eb5a59992232c18504cf067b5a60c33d6748c33cb13bc2ce5f864ae6768a088f08d142539c22d271b169f82c2918b082ccb3ac2a0969324879de38d3b14108caeed585f8648ed1c257a461532fcb99d62464655b4cc29c599991873ac4edaf10b56c9f89f9e609313e166799de17e768e148c2843b4c9216384af0778bf1772bdab4cc0b72242a65fa46768599d23847985f8ab1bb08b2fcb73ad8b4dccd))
(k 0 0 0x0))))))))
(br 182
(br 106
(br 164
(k 9 16 0x5dc578b998134a6091b27e2ee5958701e44896a0a51da685c9285411870b31a529429533067b425a8678b3224e30c33051917705794232ced1474fc4ccc11660cb35cb73c423e4d87996631626c9d9ae30e779926685ddc31861561dee1a661de266598b56bc6bd171c51da1ae45d1966c3b46bcb2a32c3876852a3238d5f0648bbb422dd191c67d86857b326a0ace0594b339c778e35cc16a30cb357c1365297727e142718b30e3304fb0c69c634248a82978c683046f16e33ce31665aa3232419331a3896a4b865abe8c84fcb52f6c28c2b367886185a9aeb98e718517708d9ae2cd853c434a60861446ccf2cc244389ae788e717730a326d29c65a85a992c38599870ef13a22460cbb96617b64cc14645a8c908f13e3bcbb9853c533078b0e57cb99da1a509b464518b30b33c4c10c50c9982d28b783e98a598f234a0a325ed28d21e2388b797b30e2be615931196746149f877b2638da50e3664792941f44d8bd84391b64cbb93f1c416f35cc127e2cc792d44fccc9920b71e4788b531a21c60da5244fb5643ec2445ec790499f634639c7d96a60b8a3063ecc92221991e45ecc13b433255ce71834645bd4111758c3025aabe23257c2d4ed0b3af6a08a0ac66787d854c54ce72f699a3234eaf8d18e71f65a82d55f2e676982d0860499ae6336768998b539c6ecb79174644bcfb17361c39e5a846ca53ec295170bfb1a2fec09da0ed62d8757c69434a7db06b1b0a2e630e998cc8fb316b78cc97319962d571193c2664c3af62e61e2244508b30ed2e63168b9412241daaf91959c9d18b3765cd870c914a2ce508b3959244af63577059d773ec62c34e85b46af9730d3973324564b561c71457da509f2de695a11c9122c6a8216e58cc18c945c5cced4fcbf)
(br 94
(k 9 15 0x2b62465fa7e50c35c5655b08cab65f9434cc332588c11227d848ca393f2c431e58a2eb4828cfb2b64cc2b67d87d85fab699b3e4bca10b127615b4cd5315b4fca392f0b31ae3ed592865a830d1923e3ec4648f14209751ca190e7d8c308b4cccb08da2e2b230859d3f06156d6b0adaa69997e26c186ac8a995926c31c186adb065089c8b5a7e5645097e04fd6b56c5ad392fc28c56cbf26c911191f61f6658a18cb26c5f962e682c4195670c318e66817c66a7e4e4bf2844288c89d9431661f6438cb5642b29f97e3885645913f12e5f88f1424896a7882cd6704d96224448cbf0fb5cc3ed9f25e50ce71aea08588cd0c22bc488a994259c2fc2fcadab22b6b589188cab29d84e8bf55ca992f0ab10e1425184899a4bd4714715ea098627654ca3832859d6b2a650832ab251d230608de18606f54cad942e682fc6093a2c4c388a8c8b3987505330585231594ec97849ad656d3f02849d09114260b0613a304b125ea394313f504fb3bc1662ed8325e2c41bca11220af1bd670b4a8225ea38a39412be8d8a081eda357d3f15f304584ad96728638ac586ba8e2ceafb0e11e2c44895e5a89f8adb0e272ac94308f03595e57d8751c2cec79a11122454122c16a284a3a1e05889b30451aa61825a8478d751c16ea9947285190b350533043c5f93f2e4a313f28426cb51821822d4913ece3)
(br 184
(k 9 16 0x15b6ac6f5190e19ad2ce8cb3216b326cfb3616757cc10b19660f2678778fb306bb99139230e6f567504ac9571414bc56c3ec8d96b2f617b694afab62d6c3b3e11b17316246cce96b6055b17761c304adac6c18c385fd871f6de834e7db0e11f61d1b2b6d286f587076a3e2367d9576957b17330e162294fb6655925ea3851c584cd0c99e22d55935c51c61460ab27d8588ab87d99156593066ac2bb8c0b0a304ef04cd192c45286b8cf35e2bcaf98b2d4508ac9f6304e30c3a325dcc2871abe3eca0ace1de3c4465af1ce1de564c1a1e33243c78b220c0946879f6302afab69d83ecb59e22c23c587067dc31e27d9cd0589e2c8851c284f13ecb51831593c58746462cc19912cea08a38b13ec8b8cf9da1deb588cb06ad8564fb47c0dfad68fab25acc9ab22d669d910ed2d6cf876b0622e306b58ed2fd5b3c45641ce7dab657cc10ef16b67c45dad0fb3046546096b5656169419356ce70b3b0a45cf10c3ace2fcb99da2b622e47cbbb265cc56d6b2be2beb39613eca0b921422c42845cc7799230b1a0ed5cc6451919f17356d170b1071abecf86498f644978b5ace182ac9f6cca7e2c613f3524db2225e25e4cce71da25e39cb55cc28eb99870ed0b9b4233cc7a2e61cb5b221da30eb98c3936ac88bace788392c89ceb08778a325e564b39f62ee64d410609ce2845a94138d43)
(br 54
(k 9 16 0x5f9dedcb0e644186b59e2b38b3830d6761cfb1231e20c566cc496b4cc07917759cef48c3c4bf30c1a73bc4ea4634e739f6ad8779330d3a46adac258c1deac8c115b5ac3bc39d5b2be4bc564aface99859c878ab3bc7d9869d830218f2d664dc9464c135631e724465611676e459d816f53354c48cb3a464bc6ad772be64c738d756439d8f1232be17e565a52ce4bda10d7064455b7e7d9670f1232644565a564cef08b2fd6b0fb2c234239d5b1ae8ba7e1f61a51e42c46ba323c416246cfb22eb4b0618a18e122618b91ce7d82e4fb35c5853356497a8e02753956ca994748c5ccc917e28e59c5f9e20adb0a56c44a7251d0f15677887ae613f0b91dc2ac893bc51c9f90f35cc91930d71665cc7d17330cf113f1863c4bf5ac21e2a691ace5640ac9ce91b4a3242c4f1064a465fab6998058b0a51a8e2fc48d672662ce9dab64fc34a58969147276528c28c2a8e0f261d390bf30a9f9723242fc4d8478fa32432982ac82c54750cfb09b0ef224294589c62d65fa82e089d84e8bf56ca9819ac390f3bd470d732456c56d3b28e7885ecef18759c1de8c8e70bb97e4ec4ed936941669c9e23255b09186b9e2c09cf0bf6ac312dc80fa779828c8f16f5530c106698228cd71c6a38b9a869982e55b15f051a46ad962274b18918bf830cc15bc3056909761d594ec5dc27c4eabe4bc684c78c928c09b3bcc11ae2fc648518ab10e1367397234a48ab20ef7a44d8558e713b28c4f8fa38cb14fc162638c319213a13a3e8638e32c4c1021d5b2c238ca32e43144d8639621465c8519ce1226bab24bd4714750cfb0bf059992ad8739f6161324d71730c931e788fb2d2a186447d9732d2325434bc56c5fa660599e2a1a7219a2c54745dad)
(br 44
(k 9 18 0x21e27e8c856cef2ce918448b3b2a78844843cef3242b677a461de51d1902cd95224f11f43145789f8afab67897e13b59c5087948c648518c89674ecf10f12fd5b05f966245592a64bc56c4e8a151c09d1e4334c925e778bf294c315f19156ccf93925e2e61735acc79e22224bcc79cea182bc78962a3a2e0a18ef67cb12b20ef48cbf0508c965c2ccf123212354cbf59c6244645ade92fcb381e29c9572fcb39736540bf224e72e613678ab2ada661234e459cac89d1469f85ad9f16b4fc4e567058a722955902ccb11468ca76ad8b98a550c39c5cc4dab24bc52a8e7d8224bf0225336544fca50d28f234ab484e9e232559089044a72295596455b25e1421361421424d95e47d4717e15e2fd3f334142618c71121e257830c528af4e448cafa7e5face768465591950b9ad613a61833c912d5592c619f2c457ce297e0fb16a8dab29f8ada667886b81ae99b265acf154c2d53b06597323e5a8a115b0caad2c188f8489f63a262ab27892f51c2fc2fc5a8fb4fc3ed470fb56430e1532fd3367c4e44cc4e8b567d5918916a9d86ad890b567d3f08f1f6a3ab6738a38fb1a530e8f93b2ce19612332d674fc9784fd5b2b25f9dac2941)
(br 194
(br 24
(k 9 14 0x7d9a548c919f6b487d8b1284378c32ee7797e2462fc2955916278866cbba6673ab624630c2bc998fb56456cf159c3ec30d231774cc1deacad6b0861ac60d7564564ef05881e4af564ef48c1ae2ccef43c2d4c1859ab27384cd592ce58c565611827d8236ac9c659d5f4ec246704b09b90d5ace67d810deb866bcaf99b64c43c918f1634162c483bd231233c4655192beb38dcab2cca6621e9796954c56c7191f17f66ce6862bd25bdbd2f62c60e73ec5a4ef6f4719621e22c5390b4bd22d2588b5b52685a560c1a7695c10705a76957b0f11e9695390d708514a304fb66414a304af9f635d6956497a8e2ce47c232b58589673c43c47697e458738ac9913c4684c8abe56cca97e23c38c5f95f59c3cc7388dabe5982fc9b1e66b9615a446456d6916b58456461dc52d6c88b3b12312c5b7a2d25846e4d0abec696a0918b76b4bf0bf67c28d910cb2b65892f45c29457cb91a115b2d664d59316314a30778e728c870cf9ce3bc719592c497828cef10eb38ad8b5ace2ceaf8b594238cbf3ed3f)
(k 8 15 0x1772ce0589e2c8ad660c43d0f26638c7916a5cc26631c7916a7d856d331f673830d5b5a430c5289118a14a2bc790fb196588b38850792743096678ab258c2c42ced59de1ce35c464e313307935cb49de0c348cc511959c664998c53ed590e71a731246ce357d3b05f831e8c91e08f67cbf62c1e25f98a16b2fcd74cc0e31de8c8558bf3c43bd2319357d332d2b38b4a5ea983b55f0875ac1e2778739da13e16b32c609562cc0f26849710a5c9f615e39c6b87390e5aab22d6166678b99e639c59ce30c53bc2b2918ab0b339c3bccb1c67d9624bc4bcbb917057d673c4b51da18a59cb98fb1261e23ed592463b48b0ab1531a568457d592d4769c616746cb98ef5acbf4fc3ec478579721de4d85a99638c1bb3ed6130e30ed38af9a50d7236c38c3afee4846da55ec18a35cf107db0ee688f8fb3d2d2a720f147c6b8488791827db32162304628b515eb4ab24bd47))
(k 8 15 0x9f9f62fc9185f9921921925f84899a288428911c42be9f94324613a64864a66608b11591332fc8907719a19a28635ca55cc3523bace1664484fced2b25f9e214a1da48c38ca517e48876912c88b393b1332c463d3f026cfb23e58a8e8c87d9110bf48c7696b091982644644978cd13f2fc911943ec166ac8bf43c9187192317ec883b55917e738f21da196b3826cfb2c42cd2f19a19f4fcbf32439c5f8e35a42cc59c8b88f9da3264ec589673ec21eb3a66cb84cd532b25f9e21670bf45c31e7d9629f96b1531672fd3306591f2c547465e515f15763c3c47dad61ae2be9f87191f1aea3878a861e24899a2be5f857d3921e4ec9f9431431a73ec2253927e8f8bf56497b4a2b648c878fb0c919a0f2ac859a5eb98648e75a456c3344cd595cc448d4ace7880fb51d9f2ce58a322d615b45cb5a7e4bcbf09121e3ec54d1938d95)))))))
(br 98
(br 115
(br 161
(k 8 12 0x4d89f92613664850a225f4102b09731bb2cc4d81f4c12d219e3229f97f1bf61cb9a2e358598c11dda919915e4d84bae209b64cbeae62f4b156416330e8b936191302b195a2c661cc0ae6136b4a5e09310656caf0c38be4fc4b9363160b52bd5b2cce909b0bb936584584c16945842ccb09771d62ee4dab2c38b19532ee32ab087585a99ec7826d6368476b222b20acb0e58c9b2d476ad21da54c7542ad935643045d8c39d6c7864c4db4ad08356acb2635264da11533ac74d770bb5a5955cd21)
(br 173
(k 9 14 0x57c5856f13b0bd4e49f8670c31162bc3bd3927e5985aade3d92217a15e408578f24d82049b0812de5984095e15e5e91edd8d488b0af4eca986185a8ed4e48f2624fda730c598c71995cc578b8b2e12630c428c76144e43ec59a7e27e5aac216a30c9b13f2f5930ca8971954cc812dc4fc12626d3f64c3bc654ac9832cc2dc9b4e43269d9471934e4cf91e1914e4564cf8ee18656867c5aa724d82dc9b4fc2dc61a76d38272598af19c7785796e272272ac89197d4cc2d53b19f51c8f0ef1362dd3f6ec17951c8f0bea76c88ef55cb10b4b4e3063ec23c5b98630a5a8ed4e43764e48f1532dd330deaeeab822cb74fcbf09c93f2cc584ef17d23c64d850488b718e588498c29224fc6196608132ab095725c4e4af14c1b45e8579021a42cc3c4812fa2ec5b9221221222bc5a91e6195a08b2442dc618bd4e42dd3f2fc306cf9852762768796f1850da5f830d3b55ca98102c8a2e34ec38b53262dd3f2622ae3254726ce9)
(k 9 17 0x9d1ab30eaf8ab97a614b18ac83bd592c62c65a59530c326bf9f69d8be8274d71663bc608c3a466f4bb985565330eb1ae3bc5a59554c342908afab22b2998acb0e2bec18998b2b0e97874921316af9832e658d1718722e97861d2f2b261830cb19362b5795fc22c619730c14ccc39de32e09d5bda31335ccc38cb8c3ac2182b99854844849b35c2d45ec5cd9930e58cb30cf6f42a45996361426c0ea59987245770930afb4658c8b0b561c5f45dd734cc769821733b45f4b9a6661c5a8c33acbf16315f1a15ccbf8b9b762c64d8b295f34ab0a4216f2f65fcc3b522be5fd611935cc694c15645bcbd85993616f64c60ae6978608b29d62debb9632fc17476b0a7da921f60fb182b0ab21873ece925ea385ccc5a2e3bc2dc8b97e13b1236ed591d23565bc4997e7d8af8bf2e62e660c5f8c5a5e565a55253f06ed4719530abf973564b185645fae6a48b9aae026c5ab1631645af230c999952fc1da30cbf5cc2ecef54d31)))
(br 107
(k 8 16 0x294519862165f85b96a15b30cfb1730529162dc274b51532fceb2ce2b65cc3eceb13b61c52499abe5a52108b16a5199213b2be9089daca2665e424d972e6a989f97e13b0c2acaa494a272b4826d3b17e14a9c94756c17ea9a6261864861a4233454cbf27c2dc2e6a49472a650c50d5b1365286d4b74fd1711714630ca9851ad633654cb599a336704b8b8a6b452965334326b998f30e5e465d71564b39211941162d54916b22e9f834a725f8ac96716b2a44fca394927252b0a679e227e2922fe30e4cca303e946b999b56428cc2ace1460ee262b993e2e65088b9732665285289f1024d99a788a984099a56451cc95a4f3)
(br 116
(k 9 17 0x13a2d55309f96a0812bc5b9f65884b8fb27ccb0b32462c42c55b31c2dc26d3f2fc2cc4f85b8b32dc28cef0b32b45fc5fcb70fe4d8f228e5389f48c2be56c910a351c51c9f3ec28e52881040a661029c89f48c97091b0a2b63bc3ac9887d1dcca8d69531955dd7315b26c811392c456c4d95328e2cea48a4ae61a4a53c46643ac1e4a50d2a497e6185b85a82cd0f13314e9189718512326c4b96a2c62bd732dc29c2bea49332ae8794a14e1449f32c4cc2dd3f2fc57c0578972054932cad9e22fcc342c30427c658639de2ec1e4c348c27e54c6389f09f30d2325c09faee8b92316e5289f14309f524c714930cfb0c706098e4f82a66098e5ba1e15f52426d531862949f97e7684e4c704ea8e4bc9d9f613948c9708b15a18e4d9e215b196a393b2ae54d0f075a725f97a2461812c26582c24ba3e3bcc310f15e4dab60c325c5189b16e7585f85fab617eab9614cc978908afb3260421e658c319b25e42c25c4f986b98ad2c22e62cc9b64c5f4c38f118748429461d2175465c2bcdaae636a52b32bb8b087d96e2fcaf85aae675a9216765c1de578778810919de4589f30cad0bd3c21e43bc7da421f6c0ac216e2ccad9369d83bc65aee1dead84f96625e75a861772be2464d82f5c958427ca9ae665829d2312e778c382f56148caf845ca99965ad732dc2745b8af13616e588b394a27cbf4fcc9)
(br 117
(k 8 14 0x4e414a85a7e17e30c5b8cc93f56c6196b2fcb98cc94928e8f99e32d5f05599a31d772a6768b70b742c42cbf0a49963bcc30c29463345acb1143162a1b22518a70a72c55927e0a72c45599ab98b585ad392c4bf0ac9392928f97316b0d64c45ad392925fa161791daad9492a64eca1a42679e219626c51d7309b56c1da8f8a19462c42fe99a424bc970cb058ab217761d432928f99e165162459691475cc5ccc33bc2e661cafa925f8b48ad96e57cb98b99de15f16e4bc8b2fd3f3242be619471620ab27656cef16e2ee2c29d85fa5e16eafa9251c2d655a7e649f62a62a616254d7332c2dcbf0b12feab84e4a388b17ed58a393a17eab8c113354c32a5396b0a717e7da7e19e27e77830d475658758523)
(k 9 15 0x2920ad294524b343cc3861d495cc509860ad2a6584c327e2b65cc2d2619875854748c5244597e14e2fc61812e6494e30d731bb0bf4e49f82cab5a7eb084e45891627661ab60668f26197951c30d5348c64c564b3ad64c4565472920851865888f861ab652a7215b23eac85a8ef1025a88b47ccd149294294bd16aacb0a116615210bb89daaecb89fad6b394319454c56c595432ae116a98a195f2b69c9472c456c4fd531bb51c29cb598750ca499a0d3a8ed191717b30ea18a1ad6065aaea3b2a30a11f615ab0b161c61452b322f5395657308b18613913922d6b56c11616a5ad5b2ce9cab216b4e5570a716a1628b84f9a916e334b3ad62953f0910a930c236228b99861536ecb39775e4a516aa497e78851c9fa461672c40812d4cd14728c6505a99a30c524a713f28e50cb1131272524a35ccf13cccf08f9431865789f09b2dc0f24d98e08f986528ad9368795f09b0c756d230a18b18a50f2638c33c430d0f0a71473bd235cc2e29883c8bb95f30498a9212322c57d6b1532ad3f2fc106b5890a4625eaf8b3a1e27e146c39855245654727e8f8b49de11e28ec293f56ca18ca0f117a324a4ab2a3859246cca7e1de51c81286286b88a195214ea499a19243d2f5cc1861ec54ca49462ac244b559c2ce87a5e0c323eafa4225e28cc92b41e4548afa7e0c31529cab60bd4c55309f0ab2e6bd82d4c322d492fccf15313e50c50c9f8cd9912d2a98569432722ee9f8afa923c831d2327e4cd8559c5f44fd8503cb0acd8772acc294a3d87893e2dc4e4c33ec52478ae607910ac2ad2173694c28c357c1363c969325590bb8ee26cb98b48a993655cb38a3ac60ef51d5b27e918b9abe6685ad39091986ad813e91a72ab8619731735255f1494cc48ca497354c45c6795350d2132ced)))))
(br 90
(br 113
(k 9 19 0xa392112f2ee578cb056d212926096e1472bccd14928e639530b72d2a095f17e066cc594aa49532c6978b1a8e15359cab063a8eada1e13f2fcb392f1c92ca69476824c793022be429721c422c229820e21e24287d2c571116c6a7e5f4a3965334b38bf25e0f233467d1b08b4bca503d87905d1f438b1e5f457d472c457cb39da548d195315b2864fca99461655647903da8e4c457d3f28654ccd0b29ad1ad58458cb2b76668795045049d95359c2b259c4487d3c459d5f0c8a36a096208b2c687a5e4081bc8f08f13f64c695612ae2b655c9f859abe5051b14150ccd0b128c22c282afa365f8ad8bca8e4e42c53b2a650d5913927e4eca0ace15322c8da5e5e8bb96514a3b42f26b45d1a5294b28ed33418246d9b2ca5dca9ab215343c46d7318b57d2f08b0ab1776ed8b19b58cbd91959d490b105589730ea1858aa61874e458cc3a862a8ad855a86102a48b12bcf1484cf04bc4bc9b31c930a49825189799e15b35c8104099e35c60ab20a9936304e925e5e82e65dcc12c62c667a9229230433d3b55ca986785e4cf2bc2cc654c799eb18de9932d25dd870fb07b6545fc6788f1692bc6b0a3122b98b99772ac2c49730543484e7014ac599ee28c384bc8117a2d2b3ac6a08d18c193b326326c3aceac830ab49734c439d3f0bd2e259d4154cab8af85e4af4e469c2dd3961cab95326232a5c419ac390234235eb497a9fab621e58c408b3afa27e58d5f16316331c930e72dc58c43d670b194aaf99e2c614a1969f8cf2eeaf90f060b26beaf20529967489f96359d415250b)
(br 115
(k 9 16 0x58c3065ecb18812cc58c9b524a3859859a925042cd3116326d730b19d231255c57cb1a72478b30af2fc2bcb18bf4c55b02fd732c6a482ba8e7d82424bc9b11257826c578bb4bd630b32743ecc150c2ec51858d690b0a8ead8a18b7977484af18b2b617ab482b9529f94926c1265bcc15fc584af0b2afec39635243a451a822c29f8ac8a32de2bc9fab610e15e5fcb7a4216f26cb9a5e15e56c9d946a19661731369f9470af50c13e12115c9b12635e5fcc1ac259a922764fc485432e456ca195a7d9920c12e42b54315b05853f272adab21122b54304495e90858d4315a9796631656c9f876a925f99e149174378a496e27e2c2ad8bf15b67ca305bcc3a76ad8e2aa650c56d3f17ec889f8518d18f2b9863571292cb8892c214327eb884f8999464084e8890f2a49922fc30a30aa48bf136205bf0b9a92ab8bb1741122446b2f5590e4981182324c69615c442c1d46496617e6096127ea48c584d96e2923db0a050c7b2623893615b2862cc9b12e304751421316bc892c25e9d217d0c2ab2afa7610b3065b8c91a30b72243057318b5844db261e62e64db42165224b099e18233c5bb0aa486096954c4ec5bcc116f5a41eccf09d2ed43484d7)
(br 116
(br 100
(k 8 14 0xd28eab920f214a788ea8a3ae6608a6286c0ae20c11d4bd18134a2f60c129d61085ae6598a6a48a1b4a7544288fb92a193f5cc1d6a1b0231a724c0b2e0757540ead2b92b0ae238a6945dd0f0eb186216659e214a14ac682cd5f1e5730eb0a55cc5ccaf966c08b991f304694c0ac2a48ee02c9e237a188790d288aea8e21e4c1143604755615c456ca9878981182a18ab98115ea3860ac25e8b79b52c227e3043a85912f1863887d8c1ae63cb4a38a08b144a563461c528c11a10c1187295931c45cceb6054926c171304c70c12462ccc32b405853f276d2982286c097a448a98af8a50af94ad28c109b07934ab9b420f2305775244ec4d9a556c27ca992f50d21)
(k 9 16 0x2dc584a72f42e29f89f898824a7e3097a1675c4b0a821daa497e0a15c44ed210b31d6a483097a29228452491294c31612e659c4e55b2a6504504a18438af2c430ac094356c2f49f0fb15b26cb745c1423e857c7da8e50490826cfb524750608e2284bd30c1774e4605472bead821d4911256d851412929889886054756c56d39282918c28a997b524ad84f8b71867d82f54748c56ca4abe50cc13b4c701e458b9216251d815c454d211ab0b14e42dd4709c9629fb0a14a4fd490750b21315c448d3f13f15b4e5852c4162b8a821631d49fa922a64fc59cbbace58d0f1636140bf59d0f5f42fc58cb715eb9a921c9302694725855255f0c2a924e5212950b07b14717e4385dd4703197ea993f0b1a8e54c7b48c524438a493f28ec2abe1471ec27ea998557cb70b7504ed13f2a62b6919410918605230c25cd3154c57d3f167504bf09cabe54cbd90f17b5048909b04dab69195f09f936b9a8e17d21c6b4bb8c2a722c62eec2a8e266a9a46246a0ac25e82dcfb12e11e918b0abe4c41dc4d8af08b2fcb9a662b257c3c8afac62be57a722c22beb3a821633ec5f9730bf2e6a08578bf163614b0abea498665857d3f14715f15f2847b2f42dc52aa60de4fc5b8a55043169f8af97a4f8a495b1124c454c54d332762b69c94a2765e85ac4795b0d1a92b994a292c2abe05f8f25cc5ccb75254106154957cab93e858598c28c38bf326a48a4ae6528a38a530a4b85fab60c11f43f8378aa05726c5247f1c4f116b2620b197e2c6b9a9252a821412fcbd30cd7))
(br 117
(k 9 16 0x5245645249b1472c23cab217f51c9b2927d8ac89b50c9f14314314328c286ac8f24fc9f2cc2b27d96e05cd432c4a715b0a716b4fc9c94947ca1ab267820d5929207da9250d5930450c9d31c978788ada7217a0bd5ac62d5f22c978b996e9f845a8223e5cd492fc4fc0f230432e45a7e1164384593f644cf0cf24630c8f12329c2469f96e5884fccf2d654c316a995f0b117a9fa462dcbf011667b562864e902286b88c10832be48d3f0fb2624cc2c5391234fcafb0a2620f630c5a4cf47caf8bf27e5e85b8c919ea4ab2658464d6965061d3b27d7f1475ccf32a630e30416927d4708b33c33ca3a7e27ea982056f4ecc916b28251ca98c3a924fcf313f2dca304ed195641ec6784f95f564c916e3c8a49531534fcbf14106097e61d5f42cd713b28651c33c41a8213e9986956f57c695491490d70bf5255f2b614935d3b03c9ad47d470b12ee5254361c5cc2c2b9953504ab8464c39ae9d89dab614e30e15b61dad47d4716550c464b9830d1f57d4922c5ac6b57316b51ca1885ab61a517ab08b0ad22d648c832b6c5862d731612d66b85cd612325ad1f15c2fc4d835dd511e5cc813820fad68a1ae27886b95b57c57d494fccd)
(br 118
(k 9 16 0xc72b648c988a10a51428f85a54314a4c48f8a120c14a50c9b0c3142ad91e03d98ea18a113127e8fae60f22a49194e0f64c4a18f32e42863d858ca723eb58a193614326d5b14146c23e5789b3cc2a68f96e4481e5492620a991657d8b2b69f8b3a825f8504ad09cabe2e42be5698559c8f1472e6224ac8ab96913957c9095a23d1f09d93f59c59d5918b18b5cc14ab39562cebd93b524564a48b9a8e8f8484ad07b3c428c5dccd25eb994150ca715727e2ceaf95b15b1161063c53154c59cb1a8215322cb983348b62c19a55c79186bda925f99e21c558af4fcfb1435a44c4a1ae6ac844923334af94919530ab38af9492fc0cf48460a922b69c93f6240cf56d210fb2d2564485732eea18b498551c6153f0c9ab2a489c8d4a8652491ace15b48ccd1ec246ad96b12359c336a4ac634a5255f0af292ac8a488fabeab85795919e2be8fa8e6189f84b8b719e78890ae61315a4bf06156719a17e67a6217e9993f48c24259c66a924fd5f54c1bd19764d6359c58ca1967334af949504cb)
(k 9 15 0x28e52461c614b8a76182998d29875255916f1594ec5a55328e4fc2de54d43484594c19591a150ca393f5cc2944d8b48cf22c5a48927e669922de16e9f83299e2242a5690b493f2c251992a08ad93f0892b62e69f84b851a62122598b9a42619020fa2a4326a48a91c42748109d09d1fcbf09b14727659d1917e3584f89b28213a2fc8d95b04e9f656c6b30d1709d9869094a292204b98c30b70aca765249f28c5a45ba422a651c64c245852e2205590619531ac44ace27630aa48b4a869094a13f2d24f88905247f2841948107b224a5334f318713e14e4582e93605122c3286129456c9d06119324227451ca91943883d8b3204a309b05993f26c7d0a3204cd14907b48451ca983da9251912648a98409495641463e88333416b5646b146538204a70fa5888584fd9532cb5846c644af204a49462ca23e59d9516716550ca72c42cc4fceab2a524d699a1ae1652cd5b29230e9c852a86909121211c4548539622ce0d3a3ea39672c44e5212258515b23c488a533427eac99614914665ace2ce2b23354929c61ca4a420a5322518cd149484891530d7564292ac94e0a520453889335730a50bd51d8519435c16b2cd3b292b3814746dad1877548118711f51cbd1974fc27e17452b460d716652b0ea4ab20912945e99a31647cad96705b88b32d4727658a321311312dd5316b15b2be30ab59634e459d4122c59caf8afa362faab845b0e58d49052a92608438548438e22e8cd16716e5285e8b5b4a2dc914fcbf33cf1))))))
(br 82
(br 194
(k 9 17 0x564ed2be9f86eced0e69da2cec58c8a6691876abe3165ad1954c0bf9da2c4fb5654703c862d5f2c654cbf3b5491231234fca994729208f877aceb5a7e0b122e598c356ca99310ac94ea3864ca7524f102c4a72ce7889d949464f308f13f28e8f8bf3ac2d25f93b27e51ca4862cb397e47d5f0bf2ce878312a497e56c17ea49472a68f9673c4ed33c1312ce19ea393b0c1524a761c2b2538679e2ca8a495b14957c9d93f0a4a1ea99da2922b2a388797b2be23265aa6999c609130c5bd172ee4e445d3f0c112e4e42f8b7142a38ac9490624ed5244fd1718654c99abe5f851c833160a10f2a995b4cc54d5f2724fd230bd08ba9285a1e0bda1e769c6748998a393f266186619d12cac3a32ac8a993f59c9084897a14618e3c97228e54c30ccda2e74854c3a4c33c4a11470f130c8bad20f23c474874986af8b594910b2922d661ab24ec18642d3354d0f14915f54c3a442d4945c3a4a49865f8242a4851a8e4e4c33ecd7)
(br 178
(k 8 14 0x1491924fc27eb58b5ace9da32119524a70a4966b98ad9671675242dd3f2fc33c564b3b262ce564ad9865acc94ec9c85fa7e6b85993b17e1792d69f91735c15933d8722ea499a06bae65acbc99ea18286cf99e0d76f567504f1061b0e1864842b6b599a9d878a861929f88c8b5ab617e56d3f2a61e2a18c3973186a499e0cd29267a82778a1864a9227e1e23eccaa865257309d853a927889d9f6cb8cc83ed5f30ea49530a74fcbf0c10c19914ecc099932519143504eb19b2be564859190a4a16292878c3949464a706f56725e5e8a196721666a823ece3)
(br 218
(k 9 16 0x67d7f33a625992c619a1da71b061bb334719c12c6588e925e074b061c697832c788c497e6786790b38c6b87898927274aceb1a820bd5a438c67a3219ea0864c65a46b3a7e17e0bf59d3f167167504e30eab063a54757c67c4bc45ccd32435c37e2c5bb19b31eb39e24bd631731c67d8b1a82a189d947121266b98a39d228666d43376b1885ace67cb11863a4b3a36236b983a5432ce609e20c1724dd867ace878a3abe16632cb9a46077a8e33ebc91714730c6f533335190c595f3b4748f13325faae1213b48b85ac8b08b5a44ecc32666484cd6707799a32e2fc99ace768eb19913309997e658999deb39d29185f8e3192af8b385f9d22666b8dd9c68785f85a4b19dab38b11923a541099af21aecf877b0630627e669d62824cce3465530538bf0afa4267c5f8cbace6b833d673bc19628d9f25e484eb32471897832d6730c19e718bf5e419f27cd719638d33099992908978c33ecc112f12f3045042f65fa1e282b392104f97b2fc5ece33c4cf15f2821a731264d5f484cb3b43ac0cb2e6242449a73b461abe5f876860d630449dab3b365cc1dabdafa2e63b471abe1436ed473c417b5f4f108705fb163bcb3b762ceb19da35c224bd8a72662f6679c68783ac789862ae3253322e8c99a21e3265dce3027cbf57c7d99616e21e2fccb45c57c71831299a1e6b8724cb5050b079075abe282b997e09f35c69d733c45ccfb30c4847598715f66459cabb7a24234e8582fda34bc51dbd01a8f21c49f3041e2c685cc7d157286e6b321f6bd9875dc14eb989b08b9ae3bda70ef21e2bcaf9960571dc3049b27c5697b64cc93a549)
(br 202
(k 9 16 0x9da3214e43ccf2161f619a8c9d619a16638ccf96713f2fc4499e788334ac9d62fcc903c47d8f2464c117e1332fcc91126b827cc90d71963250f0c93ec2ed230c92fc1ae788c917e1e4c33a40f20f27d9d206596e2bc5dae687851cb391243c48d733341333a55327e2466697e28e3ad190a199a286cf85cd433a45f8778bf59c27eb3a32648b20ab0895045099a24674830ce91425042b6878b3a4666919724246749632829c8b98c48abb22504cd1c62b2638588a7147464504539c619a59c8933cf10cf1bb0f130ce909da4643ca099a0e31da3c8719e21c63a5392b41d2788788e93b433cb1143335737041433a44cca3a4643ccb19e35c7184fd233341ae6184fdbb08951ccd19e1d2335730cd38cf10639628cb32408678bf0cb0659627784f93613f3acbf3241925989b13f2fcf10c91536443248cace141324bf35c282789c610f38c33d6713f2fced0eb11935c6588f1732324185ccc91360eb4fc30d3b19951d190ed43c5910f38c1da9f9412fc3bc598324ef26c504bf0cf38c4108317e14133d19224cd2a40c1276cb8609c65cc78ab24bc2b67895764418228664b9a2e6668879c627e5f82e6eaab27492f2cecc850864b322a44ecf1282c68658ab9d23346486495a2fc6455b0bf1f648ca0be248dcd1233246449f9e2246e1848d5769451d0f15b5f44fd87282cb8a99410c951c1d26495750c32497ab21473249fab6b982aebb9533b4e372459c64416278ab2d2a32b8833c891233225a4b9aa64e45cc6b8bb9d23ac5ccfb50d21)
(k 9 18 0x789570acad65f9732c61d21d217a5f8f130c0bb96e5f9867687699e1866bab62be42ce31331575ac192ab9d62b26783355735c08f30ccd0b59663b4cf0b5aee2d6678679862322665ad2321e669de0f11f6619aead833d1938d3b0bc856ccf1aeb591746417e30e60ca756442cbbaf23b446419e58ab6b59e248c1da5dc5899613b3acad99235cfb08bab62b676ad2216af8afac69f8304d719233e38cb10b48bcab65e8b4979065af261cbcb364f8ad8649de618989792c5991795dc66c33676979664bbbaadd8758ef1ae75471b060a71aec18e31cd72571334382408649ae066a463247d9733bc6bb3219e2ee33458b3271867856ccd26c2b6cb9961f6675730f10c3324d70cd1e28c8bb9c6b88768768c319e3ecef0cb9da65832cfb3ac334d70bca327197aac92f51c1924d88b8bb9173363ec9996b32497ae638c3a414e14ebbae60c73b48909b2c4cd08935c29cbb88905ad7329cb133c33461cbb99e2c4e33c54317308c93ec38cb08c9866b9790ac9ae7d88b8b9abe242cf88587d9d633e51c3ad7313b3bc9f0eb04f9ae3bd9330d591a71d634e778758ef64d830ef4bcc90a71f642ce30c9b364444bcc90bd973196758ef30c0f26183c992116788f34cc3cd170c18c333678af26689d82ae4fcc1a2e64864abe4f82fc7784fae61cc29d7b32471a5e2c657c4bc27c57ccb64cd3ae6618658f10ab9964cd0f0c321e25e5f4c1ae62fc19345d7357cc942ce95240e92fc38ccd524b894328e5a450c2166b8c91864e4e91491491aedd9e2191216668a49d22e2769c6b1838d432f541)))))
(br 178
(k 9 19 0x1c614e27e2e6a18b595327650c8b1591c650d7913f16b50ca733c56ca198e2ce2fd411411c65690a27e2f27386588b9ce14339c85694055b26c599ea18d745cbc92364439c9c97e11739d7d08b9ce38d5f18746439c39d391861869d93f3ecb90a4a3243c4ece71e208c8fa739f61c639c2ac48c4ed1933c738fa3ec0d2a49863283cc5b8fb13f061a76909ce13f39cbf35c4fc3ed4932c29c8c8b71ce2927d9c63a9821f657cb384fce75644fc664609d6484b11212ce4fc6525e12f5cc7da861d635cac8759f61f61f675a4232ebca921ae3ec3eceb0d71d61ce24cfb3046f579056cb312f3ece711911235ceb4eca18738b597e3ec538b99de35d3f1d42a40a939dbd1bd3ac7550427625e599864fc2fd4113b3eca182824b8a91827799e17e7895a08b1e2b59411630cc9f69d8ada7e50ce71731de2fca18cc9211f432ca18b3149286bc8a1a822e45f91618757cad92f1493322e53b2861662c53f13f2fcfb3ac8532415f39c35d4345c0bf33cf161c3c4b38b9a8635c3c4a19d6b58a1a5e22ea983bc3c4b330c538e315935c3c4539920b31ae648649ce182719f69d80bf246ad9e29c86794359c4e5630f157c50c50d6755c38d5925e54d791791793241de91ad645c0b995f2fceb324718d73ec17e29c8b8fb0bf5ad9f30618733d6702fccf61c71ab2788b58bc96b3245e45882157914e5f9e215b3c5170c93eda54fc28c27ed697e2be4fc33d4367c97967504bd0a4850d6b13f6544ed0f3245f85f8c95045ec3246656b4fcad9530a096b20c56c4594119932a539929d86494130d233bc43c21ebe98f15619e4fd0b504e3187064a7e52573071af2af8c5973504eb17922e29ca48a495a15a5ad3b16717915a13e2b56b4fc538479862b2a48ca1735ac33d1750c5240c9224cf50d4109115a2c445091b0e08fb3259c539c14fc2b5435ac15961cafa7e5257914908950d17143504853c4cd)
(k 9 18 0x45cb59630509623b417a768b91422c4e314e1da749172d6a383aced54c2b5490859621693ec56457db92d23097a3222851713f1530f1564b497a0f12f547292284ed32c2e4a383bcb95ac2ce78a2e0c20b35645ac9f94e7882fcf145c27e1e2a393b29d692f454c56d3b28e21e24278a922b22d2b389f9473c44fc7897e5e9da67873828e7999613f67cb382053f5642d65659955c5a5530cb1c6a393b282679620a958c2a4af0a1952718a193a12f39c0f2b38979ce54871a1e2ce788a1a4267827e679525f8b49967683c4579ce1423c428e7d98e10251d412c4e91e131a3c42b2d48b39ad7e5711712c2548b989197318724628647d7326d591535dd731d615a28eb9ab648ce912330eb391912316734e9f97ecc82ce99aa62ee1d6b987396633d434840eb5cc5cd7748439c75b320b3a66cc8f11232e690aa61661bb56cb391966456c9b1de9d8246748b99235659951c2fcb38c3ab26b53f282448b3854b8269464454ae215333eb985994323e2e67dab24645f9676640eb2eeb98fb50c2cc77a7690b4215e1623162c4c1a7e548779ad59c15ab3b32332ac86ed432a6585210b3a7e2bcab97eb499202cc510f248c43c78956d28d09232844fc50c9f936284569925048101629fab6c39470f10c923ea389f91750d731732fc56ca3a4619251c9da32cc83766255b2b227ea995725e1da9d943665690a10a19995ccc921e31aa08cca3232e56c2dc99ae6464f15c40af1de3ac67a864ccc91333c44ed23484cd65485))))))
(br 178
(br 160
(br 179
(k 9 19 0x37666cb7b329d9730386be9bf6a5991a96747159f5ec7942dda94e42ae0ebac2b79572dc584ab992c58ab9610ad50c352ab878d9f5858b5f41c2be82a82b4e11e252b321e25b83859932438c59979192578584ad2fa72af60c5b522fccbaae32e66cccaf6b58d58abb36352c58729795ac66d6f63dbd1951ab3764ec7999b02dd0b75cbeac21cab5b7ac38798b59ae31e718c38af0fb2dce105b96b6d4569ca10f12e8b8b717363cb590b32c2dc859ae31ce11493542be2164399636a6b8de98672857d0b38ca50f1056b32708718ca9ca40815a70992de842c42cad75c2b471a5e63c4bcab1e657cb719d10b6e4cf8cd8bca1663dbd32a528d48569ca6f46a5615accf64c3943946a8a56646a42b5bd64c38419d3c4cf1c238c790569c219e788ef0cf38caf0b71bd16e37a764e0afa569953957b5dc5eccb85f8b58b333c2b4cb394798649de16f2bc5ad87332668598ef15e2f45f9871ca6aa461792de61ccd99e2fcc1877a465ad3f)
(k 9 15 0xd78316bb9ca18362dbd0eb0678eb664ef1c658aae0e51c65fac60d4962c89835cc0b35ad972e62d61c215264a7ec88c8b160a913f15a72b621de27e7d89fb5e13f6d57367c5cc9d97b17357dad1ad37a31ac8b1665d972ccd79736dc3ecaf1af57c3ac6ab16c196233a1ae674c91c65796f27e57daf2765989d99e1deb583bd9d48c794bba7ecb85c59d5cc634ce97162c6b4548b88599527795a668ab8c59575ecb996f03357348d3f066b2e2e69fad65fac216a1ae14a14a5f9aa3947087589f946384c960c35e4fc4fd732fd9f13f2c65dcce8759932eec584fd9d2ee62d8335e19638c2de9d9dedd85f45f4b319256ae66681a52be5299e38cbbb162f6778294d518b324fb019e7283e9aa5285b9c2352384c96641f4d48e16340fa5999ab9a5ea48154529923849f89fb2235429418b32252b6a6a87d1c21b1073875aae3cc778faccb521d6529921925696214a2166b8e30c917a738e50a518b14a919aa5f84fd8332227ed68bb8cc8eb55c166bdac2f28ab97b3062beb99776745a4ad0ad16655cc58d6957675233353705498d5dc665930678cb3c41e26782accf324ef0cb38475820c1c25595a679ca1a95dc5299319938422ceb644b10708ef1c65286495e5dc674f11bc635730ad2ac4199e2ee0b195667b7620cb305697333daf05599e173106678c73c46b8b99c6c986659f5a47599a0e11ca5289b0cd5f45f433ca51c2334ad0e12cc31d8f4bd43))
(br 161
(br 139
(k 8 13 0x18aac81e4b95ccb3b1e5290e5c8b3952146569962d45e9c20af384b106394a35c59d6b3540ad64c6a48898a58827e599bf2c58f2fa0c54fc25d8f0c998a604bfb2218a33c4bafa0ab33cbfae637eb4ab217f314609730b95f45ccb317d059956b999e15a5f5694bce70459aa19e2bd932fe638b10c533c33cbd0c53041ce0795eccf302629ca2d26bab218e0a70f26299e35d9f06a95e304a30d507933d674643342ce334d70c531c3146b8b32e6c78598c88cd35d6b3541816458f0c55f42b626c8109b2ac638629620c526cbd182ac8ad9ae738c08b399163c6756b05e559314314a306649114a6296235c564b39668c824c5299b29c244578a314a2c4c516b2cc7384084098a19a59956cb85f4b5b5218a29d590b311b10a1aca729429ccd15935d7333cf1)
(k 9 19 0xf3027ecd9de5dd731e66485cccf1e64bc55ad20e333c33cac9ca2b2332589e6325190d70519ae708e31aa3945c45a4a906bae62b4539c22d25ccda8c53acc91710ac98a304eb0cf35c354e30cf395190c88c9ae6978c89621025cd5939cb504c8cd9c619ab999e15933c20c33d733349794a0538c55cccf2ac12e14eb985398a678ad2c45ccbd03bcad0ad65ccd0ef4bc19acf8f331e5dca73bc4fcbb85dccf5a4e119918f2a6669593ac5a52f5cc664146708cd1d6cb8709773261c21e666ad233229cef051a7e334eb5cd910f31c2be8778d717318a678a73c4c90b385a99a3ac709e627e5a4bb8eb3245dc2ee669d63bc728e32ad370a31915643157d1731625a85a89fae6979ce15334e302336ccb2638663c5ec65ce1aa6acb7a31e35ac08ddace665770718f12c56933c664c9052ad2564b39e617b1936055905e92ede9ce8caf20cd3ac59c14e58b2228c978665a53353f057af61c15cc56a7e32a25e70865dbf56465c19e6b8ef14eb999a19a11f15e6692f384ad665691991993ac70856973334b3afa15e14e56433c5599a315730cd224569e21e23246a8648788418f1664cf191354b11c10c53955907295b302678d759d195ac3ac27c24cef1c64ecd5062b3217b2ee57ab21d63058f0ac95e519ce1aab592f0cb384fb))
(br 159
(br 173
(k 9 18 0x5cc5486793705b9733ac5cc5f99e0bf33c5b9ae3bcc905ba1617a324614b994a564cf3c42c4568b08b13045e83a87d146648589c234aac9ce0ad3847783bc5b992b9861d670a92fc2fccd18519e588ad3c56b22c54c61d0b0eb0cf5ccc90b107197ebc8c957c1366482dcc92fc0a52f4bf33c2d65f9aa2c4f102e4c92b23c42c5915e4e72645a4c29730e7314568bf1c6c196e17e35d9b2a619a32c5f8295690c12dce342c3c42b278b3617e738cfae66785f969322306d2abe1372e60593547297e38c325532dc9d82fce30acb0a78a161e2678146598bf614166578fa3066b8ad0bfb06629ceca8fd8ad0b16142b4c29365842fc3c4cf47c39cc561c704c2856458b0a2b4f10cf0b72fd735acb504d8518d7644146488b92fc61435d832fe5a458587564e706b99a02f49b35430a6a92239e6b96e0d56456b0b314a24c2f49b334bf0b110233c6b858b0eac9e28b82fd5f1ce0a52fc588738579c235d5945cfb)
(k 9 19 0x6e58705a8a542d852f20a72d6658cb8cfb0a678156cbb0e19e3256b3bc3bcbf0f15e5230c903bd853c56b31ac885986baf21852d4cb0e52fc5e4e357c2d617e61464d973bcd51ae38c38d5f1c27d859cb52e60c50bbb4abcae65ac3a265470ae6c399205999230e376b599e5385cca730e18ab58d2af2758778b53552317f2e62e68b85f9595e4e706b9c217e1962d6ac9c28b85e9ce19163c2e4738bf48cd50eb0bbb5aac8b79462e65f8a70bf2f42fca92ce649f6b08cf8d71de0913145e8c905fdab314cd96217aac9ce216668c19c61922166a8e31ae34a15939c2e4bf324694e509b35c71af218a35459cc9654991ce6287297e6a4314cd0cd6bc58cc196659c7182c4608bf39c314eb1921d6668e35e42f24d9ae17939c718bc9ae3adbf0314912fc28d83062af258885aced88718a99d62a65f8d72c2c396a1aa2fe739f621653a6e0fb5cc1d60c563ccf1793cd7332417ec3867467567322c3870b0ac18cdaf22feb18b19f6ac82c452ab235459cd49790eb584c917e3325e45a477987614f10c95cd6b0385695e40cb99e5f8678b5335791930cf5e5853c4384ca8cd0cd17e5aae60cd5cc19ab98ca959614f15ad5347c15f46cb50e30e76ec59cb532ec189d98329c4bcbb8888a5744708324b5335730cd8acac614a32eac85b99ac1867856992539e21ab34ac18c90cd66d3718357c2941de64b321c2183444cd695730b738a44467da5192384294cd2b2326de96abc83366bafe19e0d7294d50f133470ae61835cce745c1994bcb394a34aac8e122e39c4bcc93ed49))
(br 155
(br 125
(k 7 11 0x588a310f2dd3b0d548c2dce734e2fe1ae5fcb08dd9de6485dc990b1b0a7885b8b39853bd2306d17a629aa15e4ec5b9c233e376b78d6afe15eb198326cb098a33acc98f05fcc567d8539d590a517739c614b1ab21c2b381ca5b9aa182738e160d490ad96e4842c2614b72c55f)
(k 9 15 0x14a614f35645ccab9d615742c5b9c63322c6ac8af384564564c117e7282fd391ad242ac9b505fd21182738eb05f89b564589ca6283569c96e23edd9a717f1634e4b489d95b2c6c0ab2c2859d850c2b02ad86055b0eb5bcc5584c28d71ca6bcbda720e560d810e56346bd6912358c2b2c2961305531611696d462854862a4259c6098b22c2a41ce5f8e31c135ebf991485631b50e709f2fc5b98a2b4e555cb505cc598c92dc778bf314eb10b38d590e30af0f32cc3cd851762165f8bb98538d5935442c2dcad9830c2b3a9d89d8eb0eb5ccf3564d71850bf0f16147988f185644d518a15b2dc6a8f31de648518f30ac9e664585185634d754c30a7982fcce9d6648d55243943cd490122ac9e6c29ae0489aeac9c22762fe8594938c11f0913157f5645f9d60b75ec91ac209b1e6584d709f04b9af3ccd71c6b4835d690b73946097e48c2fceb54c3c47585f9c635c2fcb388f0e130a6b8b08fa2b42ecc52dd5b2d42766141e6c2825c5ab0a85ab26b85b8bfa162929d9c605b8ab0b72fe858cea46b9ab20d718aaca767594ec38638859ae18a28c315a739c2c4e112330235a306db87198567467da756c485731a758d5918b10b5a4bd85ece748c3223358b3ac64443c8f8ef0b767d8316742c0c967cbf48d5b55c18a2b4b700f2629d65f9922e61d68c88cb0a6b8638c298271839c5ba3272870830a7094a3c838ca5246b182fd873ac39c38cbd0e32b259d853043146b8244c52fce52d42f42c4859c63ac0d61223acbf2e6629ce1ce0ac98a7597e3ccc905f9d66682a4628b539c5e85a57332415461cad9695ccb71691d6ab8c79851856bcf335c8b54c5ccc597b1733ac3858518519b5dd6352579))
(br 157
(k 9 17 0x1aa3025a4c56b4ce8778c39aa1323bc6289b30c718c09692c6634fb6155901aeab8e31f65ab2a32aed8a7077953654bf9865ac16b46487848cc50b318ab59de38d9710f1ad30a3152306a966b5afe15e24217ad6afe0e51822f5ad5bcfb564d8ac21ae30e718c3a321815ac16f30ce51990cf29c33cdf8ccb2e6eccfad677a460cf39430a31a679ca8c8e361c246598e33c5590e530a35c1ca918bf966618c38c2b02609f60679aa32a72a46ab95f59c1192ce728eb33c3543c4cf38c5646bc6296273828d0f19712126cc930a6b81c2d3b220e7644ad0d6bca19a56967654644b4987614162739870b333cc512109b654d496130a6b96a30264cc2abe5a4395232cc4d8e706496719a918f11ce77833cf11de08f314564b339c3bcc90bfab226c518cd48d9503399e57c4782cd1915ae78334af19e2dd7717f26d871211466b9862460c29622ce8c9ca18a7899e246bf815e2422c4b335466862d9f33d233bc6b828c669ae87ad6087182394464b09d638423c519ce598e30ac851959324e72bc5fc28c2fe62962738e51c615f624878718c567c4b8c4858b3e25c8f3547096e0e71bc7787095e0ad5fc30a2b4b757c394af2c4242c099f584479862c26b9f6ad8b38778b31ae788e717f43c0c326d5b0c31a5186bf9830cd6bcc586f51959cb30c915919243cc31594644858515b60cd70cf1ce718628e30909ae38c4855b2ce489831210ad335af2d42ce0ac9e6bf9ae8c8e11c6324a761c2d4528598ac94e1e46149b394394c50ad9bb2de112bf9613acc907d17f1873045fcc516aac9ce19931ac18c6ab26a8e13ed49)
(br 164
(br 195
(k 9 15 0xc986cd996145cd7715b2be4bc6c497b0a25ebbb3e314f10b5354758664f135c7d8c948433c7997729c56c56c648f3664c6ace25e674bb838d77634694ce8c956d83064b2656c2c2af9d615b38d0f1730ad1b36d4be99d64c2d4648c5a2e30cbeab62fa332d98ad6bcf115b179192b98ad96a29d773341e46b88885f91139cc51111114bc9099e1c661417e5aa2256cd50e50cf3544b8729d60bf23c6bab615a598c18598eb6b439c75a5e0f156d21314b70b519245cbb8c2abe14e6bc2b5991736952f03555b15b65c8c8e3674674c560c6d4c28694f13152129438c2f27795b1d66490f0ab2e636a2a657d9d64c26cceaee18675830d9d19d3255b3c4cd74462c2ddaf0bb9532955b0a55e4a73245a829593314f10cf16e232799ae2a6728be8a538d670c10fa16735c7587d315ad0186628c905a8ca29ccf294f11c62c673a420a53c414a679c631462c538fb3947383ac77878ace529929782a656d9d1791d7186ceb320bf59c718ca22e30c348cb9022d4c515b2b4f10b399b2c66797729ccd6f40cf43c7dace0a529c59857cc296638cb50d53ed2f0de8ad2d433ca73342cc3ec8716730651860d6729c60c5682ad7329d2f324e10bc8fb12219b58ca71636341c6608d5132ccb0a1bd65c2c6de8b08c1b82adb4a2ce5dc7043c51b56d991730788e356da75e42946e4d50c13c5857f459cc18ccaa61221ce43c78b32adb3a35a1c109b6ed5b32e5bc69d732c225e5bd9369456c5dda71bb64d99073ab6ce8ccb0a14e1792de538b53c47d84cb322c6332ad96f39dbd31559)
(k 9 15 0xe50cd0b5394bf314af95b2e618a2b65ccd529460c64d7335c6f4d9ace1365cc66cb9b6624ccd15b0bf2ce3346bae65b9e22de1a9304bb9de1ae1aeb98cd3c4314eb0bf0eb3355f3242fc909ce19e2e62e672a5e17329472ace2f65cccd2c687838d5f17e2b2738668bfab28782946ecb733424465c614d72e652a4260c34ed2ab217e564c93c461433eac9670f11ce978d29c219266ae61ce67c37a67ace34aaca1e1c23343855b0b538c7598557d7b5e456c2b2d2ac635e56c16e6b85f9cab18eb30c10e618a33841d6634b78acac661814ab3b325bc5656335415e58d8d0a3664e15dc16ed48bf0e30c90e32ce634d52fc1aa324bf67c3242e6649d69094a3855f061463573394c30b71c616eb98b9b0a6a82ccc93852f0314d2ab62e6b7ab2384e73ec35c33c2e6355672cc1f632e5cd1b64c6798535cf105cd7d2cc6b9ce0a521e39cbeb32694e105f94a2b4614d70614f117e5cca50b76a4d502d4b31f697887ace5f45f55938466caf90f2e666b1a19315f0d5183294bf15b334b70ddb365cccf17f2e6ac9e218a304bf9732422fce70aca1e3ece158d17))
(k 9 15 0x17f1de628708e53ec6b86286798635ccdad65cd8533a30e33c3c4c316a0a71e22fccf5ad0f1ad352674186708e51e21666a8c5614fb1870cf1b93bc599aa062b76578be9de2cc10e658cc97b2cccf08718a5f9ca0fb6145acb330e2f630a6757333cf148d6701e2b1b0e3ed850fb32ab98708759f60cf61d730bf0ccb52b99e2077b3669c314c3615695ad1f1792be43c2f6678e52fc0c50c52fc15a6785c97e1662fda95ac2d57939433cf148c22ecc8385bd5ad0f59c326394c5a2e1cabcac2ab85ad8b1236bc6e5732be33e61491b0e0eb5cc3ad8b1c6394b5052a1e0c797935d0f17e6780d5294bf614718cb05eb3a5e461c2d66b94a14a488c3ab2c299e78814ace85fb7217e5e4c296a728779b930e2d4d506156b2f2658ad3c52359d530cf15f3ac2e4e7030ca52fc3e87d86196214a21cbf2b4e516b38433c878bf0c539c2f44c8b10e73142fca55e439c19e628d50ceab272a466186186198a384132ac8c3946332629aa18a332d488d2c4fb1210cc9de918c1a1e17a2943bc7298a5fad6d2890858b0a1216c4d69a516315ad48385b1614790678679c6878fb09939c2426b587352af873858b0a1ce6b98a45839c812420ca5e8564e761430aac88795f59ce12bc5dc2b4bf0bf56430eacb0a0acb0a628b39856a44d8c297e589ca5a867d79614bc97e48c738bcb2a1ce7db7a45839caf1f61622bc6a8b92fcc31ad2425a85e8628c339c678d71c6162708564e147d8702dcbf38c30ac195939d635a416e33ca505298a2f460c2dccf2c417a67932bc830a52b067d83546794a3066b5953525a8c282fd8515a16617e678d7294d4bae61826c77b0e6a4294fb32a0c560ce7090b0a352b399e9186a8cc81a4bf704c50bd062b7a528deb2ac28c28cdaced48ad5ac18732a678588996f5991bd654d69a93545acbd6146a4ca96a0fb664332b58bd6a46643eda932a618b531430c38cbd675593c55b)))))))
(br 194
(br 164
(br 172
(br 90
(k 9 21 0x6055f0605ad64d7308fb7a0f16f5a35ec32690857d93605630c096630e604c51813ec2cded14a30e3ec8f9aa2fe61c302bfac60d75cc5fd81355cd17b137242c3afa4885e59719356cbe97f18d3263e61f6e7b0268d5f0af8deafad18618e11aa7d8afaf2bd89989997934ec087d98164d737141cebd99f087ac22c665c58d0f26e5cd932be47ccf857cb0b4a13164d634fc1976fc8791f6f4b1af63d85ec908991da21c618a561c29476af61dab19820c519b5eced3c5bd10f0cf1ca19e71b0e30e6b59f1c51da5f57b7241d95f4990e31e252b4a17e0be6a51f35465058d7b3c45fc57cbf9322be8db922c244b1a1c630e5ecb98309f638dc93843c432634a8898a5fce719605f9f65e57d3945fc61cbc99e718b18cb0cb0e52767d91f30d8d02998611f14c719732cce10f10bf3ecd5245db0b197314a5dc179295734bccf1791c62fe9b8388e33c50b07897333c27c5fcc994a6b9e61d611272a220cf1e44884bc718d71c4f123411ab18c0ae61f6bd97f2ee1f6979da2c6262b98d70d72c69b8fb384a7057d1b5ec57cd2ac611b3ec3ed1f2321ae46caf9e24dd8d1790916353f60c3ec1965cd171872c64fce70c32c67092211a29457c469862c614738d0f3b42f66943091a739821ae2dc619bd196186529e22f23c4bb852ac65ecb0861c23464ca557cc31ce48b1a2c6186788fa9ed5cc39eb997f7343041daad97373c6b4c9ac6af82c6bfb9a1365dcd1870a3ed6b0e39e2be295a708d585a5604e9)
(br 98
(k 8 13 0x37a4841c59913a2be6f4b18768e71aac385dc739da1da6ab323c861cbdb921f64dd990e4af658c3559939c911791ad0e92946a97e13e2664f9791a464c64ce934e4cb5a5ec0b31e533354e703947930c1e42643cb5a7383c9aa7db4a37a3ec27c27c4ddbd305870fb13e4cdc909108a26e3ec27c8b9ce4c8ed6643b4738fb5ed7d1ad1a70e727c450bc89f2b613eb999e236236bc9ae528326539331f65297d5ec30c999962c617b244ccb0e2b65ccbd99930658cfb1872f6999aa0691cc5289f0a55ec3548506932ced3c41447244ccd51863c830c6a8f21827594a08a3480cf5eca51e464cde8d21aa4a9e21bf715810e504eb026b86f4bdb8a60ce71aa05513ae2baa306d28d28e2b02608be8bb8c19ce2e8730e51ae4f86a8e75edc926464c2958717d5ec5ccc197b69413e6b8e50bf39d8124519)
(k 9 16 0x8c9a516123430e584d75f4e71e209f0ba31ce7186758bdae65e43ed7718e5842647daf67390b38c1745ec4cafa234cf0619c21c2738f1274768851190bf0a72f278814ebc9e25ccef33c27c58ccb0a7196bd983065b3a3ed993b410b3c49baf24cc43ced1f671854c5d1193cc3c4c30619f62f2789192be4f84fa160c34644695f1f6659ae15b1ae58d170469aec3851c27d5f33611abb9965f4fb0fb4dce129417732c13e6b87d85f91a186d2996af8d28fb5f413a65899a162ee76a1e04fa2e6b9e25287387885b8f1294d718e4a806fda557cbb9f66594a709d202fcc3b2e276bf97343c4cd37294122619f6182bc8224c11791f6529da182061bd287853a6e5e41e4fb2943ec9969437a60c8d38a15f0c32f6998cf2cc6b86789161c1e4489f6604a54645cc39dbd10b392bd899b4a1822f22f65ddc929c488e961c1864887d8e7264274ed6657d39404e966af97319d61c57cb99ae7888f9873068c827ce711f4dc16661cc33028c9321972b65dc3bd834642eeccb0e182166bba6e19f34e6b92f5cd331872be1634dd1f05f8af9968f9e27686355f2e60bb90ecc8911822cc194488f2c388dac61121e473439acc8f20b2c68cc98d19491183332194c16e427c608951965ec29460ac616e35c658ab15f2fc911772be599e23266345ccbf84cb266342957b7146358346457cb98990f158cbd846d7b1bb58d83064cd3af6c18e68b0bb6329822c6488b98f68995ec64d63665a53ecd5)))
(br 116
(k 9 16 0x5cc54c9b0a556c26c56c7b14a5a83d89f91a2b616aa994a658a998a3022d4c70af91b09b56cb194a2b458cad846846b0222c3587732ca514716e0ee4ecad94a6babe17b11f2955f5f41aeafae65a83945a852996af86655f5f4bf0930a3b025a812c184b71265a922122604990b52545083497d3141662fd5b19358c0d664d5f0a115f6955b15b5f4cb294fb30c21e23443c9896a5b856d0f0c9a1eb194a1420cf921392658d7179604c696a09d18213a5f9963146186596a8b94aaf837a52ade57d7d42c1991cd6049f9631532ee6246196a6594a0b560418962cb18b1a8e5ccbe97732ca505f4cb2955b3ec56c2955f2c631c62a1e7686044c97d3142344c82c8990c1174552d41c61c64a98230c604c51ad1632d4990a39ae4697d24416a64cbfac6989ce13a15f03588d0f6488244cdabe8b9472ee2eeb19f66594a09f294a390f0cb2dc3ecbb17d30c254c728443c14ac693f2c6af9791730e7a2eafb0206f13e2dd5f61c5857d0578a3a367d9632e60b32b68d96357cc301849d23656dc9163604c72d4e1)
(br 151
(k 8 13 0x2e62febd85f45298619e31ce12d47585cc61af662ce70ed1861cebcb4a52ade1aac68ed0ed6046658762c5e4604ed30ebd83c4244e762c728eb1a91ca2957b68c1aabd8e530e60d7f2fc0a530579072b1a61cc0870af25a8528e1302769c61862de60c4997e11a1666085f9a31fcb32942fc2fca50891664f9aa728eb0d53b47382fc5a8c1294e3052891354126489ce6281aa508c696a5b9c27d8af862ced2f2b981e2b899e35414a768c09aa262738769cab999715f38cbf0e73bd53)
(br 144
(k 8 14 0x60c28ec399e1aa684c1afe1aa3ec1225a88b9aa3b4e70b30d518631ca519e78b120c5b52c6869c6a8ed5ec3b4bdafecc8a38c5b3260ca53b433c768a53c43b46b8312659da52afeb18294768d562c28e73afec38e7876b320912d4528cb05b8cf32ced58c5f58764c196568768e71ae5a8664bcb4e6c43c59330e6285a8bfa2e23e5ccc58cb3b4d56055f0c09ce30626ec496a32c1f63b5731af3163963ec9d97b2dc5cda762433c768cc98b2c6c499618e3142dc529aa33c3ecc30fb3b41da7d8b50ed6643b56332d9357d6f0c085a97b2fe332604cb2fced06a97351c1da30c6aa8ecd866ced2e6bb8294768d39aacc869cd5052b4e67b0eaf9831c93326a57d3c411732ced05a9ae619f6ad81c6489821814dc51d5f35561)
(k 9 16 0x1c27d91956cc693f15b5cc4656f17d5841e21f608f9127d9aa38473b4a16a1cd294ed0fb385370529f68cac631ab985a81a4e71aa7d8d706b9ce0fb2dcd52441f6244b31d635c6a9863b418d2dcfb1c635c35d17027ce53ecc30e31f67694a22e18e38cb50d53ec5fc6b8394b33ecc33855f0354f145c39cb51192c6618ed1170c53b4a50e72fa7087086aa3e7dab626e5f457cbe9c24656125458c58d7b1da5f43558d34e0b70b539c61abe2f6ad85d05a9ca38c8d08b8c157c186af92e4fca98d2ab61f62dc2dd1758cd50e715b664b7afa4885cd5b1a55ecc68b9ade07d8c3354b70b7394718ed58c28418672a36236718c687591b27c634b50fb58c3943951b5ecb71a531a6657f57ca51530e530c5bce74c414e2c6989820a9214989813b42646046a5a70ad8a9ade584b19ce1773c42a5192fa67b7a348b1a62628718cf1d65a8b186089911b2c65dcb0b5ec098335419e60854c7899e182738c32d44285b869cf11d6678264932225f44456f13f2dcb19ce6283ed631c95bc624afb4a2be2ee584fb63454c3c48b98757d81354916b41731c68d9a30fb0a55e4e2b1a585811dac58bc9870d53ec618ed5ed5f046c68da9216bdabe4ccb9afa07da36bd9612664fcb9b060afa6ebd8728d5302999735dc46c6c4c688db0269d8b2c2b88052b467296a11b354fb1da30d5f1335dc66430d1b60d6f02ddcd1616ec65a661468b87285c5192946a9860e52946349130e604b50d394a0c32951b13315f2e68b8c32dcf10f130e57c2757326e1315cdbb3b553065049aa634a0ca5a99e2dc5dcaf99930c332bca16528e299b1c557cbbb0230e3ec46c930d566c57cc313330ea98888bc96e738685995dc910a523216a5eda560d5b67cbf)))))
(br 172
(br 155
(br 106
(k 8 13 0x21659c17eb3879a3e176628b98c535c650f323e1de9192218154c7884da465e8b49a32be31a5a46fcbf86bb46b1b9615f35c5a56767c245812d26b96319359cd18d1a3eb986b8dface392b991f0bf1ae1ae8f8ca1ae3cc910d72f5872d459cb98dead21932d2628ddace2ce13e6291f5fc5a48fb4e18d5dcb4973675db16331a376b48b38c564c5cda70f10ab4fd9d60ced077aa660caf82f8b70e31e6358b35dc30e598c39813141de62b262be42cc19aeb98b986b8ab17638d9f0e364c798ef59d331230d596e30ead89f99f48d77326276bf8bbb060ef18e91ace2b664c13e91b0e276bf862b06b496319f57cfb)
(k 9 16 0x3024a8bd1791634c4b509896a768608953ecde9ad714d696e58df72622c6be869cc9b4a58c2f5815e458c2c49cb3e604991222ec9896aca854cb9b9e66ced057d995cc778de8558b72b6d5857ceb176cc8245993059f0af8af5cc20c5589f67c77b269984f93f1772b664cef1835fcb19f66284885f97d2c44c8604990c0b5a5f4b51810991621e4b5122ca82d44c8f22e69c84f9222facca662fe7d9ce0beae6738588792dc5fcb994e16a4f87387934a4ca160919223ecbcafa0e748c329321332fd192f4244ed3942f23ece714a2f21ce1765b8ab0bbb0e4c8bb94e34e2a6c9af2888b53045a43365dca99a5394c11932d4ed16115e16e54c9d95f16a608bc9ce5e8609870604c164cb51bd16abca16718af8604b50a758d951933b4605793846b4314b9aa611230411e2dd330b7264294a72e416e5f98a11a174182ca94a0792dc992d50b02d57312e8593e1321825cd331f604fae6998c1af2728c1899075abe56c2dd730c127d331f6628b98911691732becfb8a2d24fc5a57360c5ccb49634c4b539c266264c113b18209f3042e57918e4cd9b0c142ca509f09f27e4b8a989967c3064cae60ba182b996e1532448594a5a8458ca94e14e27d871674cc1e467c6b2e64fcb51de629e614a12e9d82e9831530f342d8702c89542c5db2a30eb089d8bb244b50b5302bc8469f6708df84fabe11916abc93354c25c5fc5a8d69d8a99733364cce72f4d7))
(br 157
(k 9 15 0x6185accf0c55fc2f44cc619de6aa461953bc3bd6b0355816557f43c31a6b8e7186346bfabe1ae33c718d6870b7e30e394cf0cf29c1e47299119e5f4ef48c38a719951da2be61ad2b382cce50e6afe58c58d8335458cbd0d535c2c6619821f53726457f33e604b198a0af0af2be7098638c5f4ef1ae355673ec0c567c1cac9872b024fc2c474b0eaf96a1c25ac2bcbf8b70af8cf2c4e511e26cc3030d6967c6eccf16330ebf9ce2be16e629d215e2cc5acbe9ca34a5a427457ad66a86199e77a460c157c67ce70e71aa77839cc51de5782c4c99de2c6bf82dd8757c3265acd397f11e5895e584c31ae7d8478fb08f3843844b8c096330e5a9ae1aa2c4354b33bc35ccf43d5b13316a17a17ab598335c6741666aad62d660c5998617a354d73bc3546355f0d558cfb04cce71ca6282c6628d523c728ef30c25c61ce715f30c1ca6199e3261ce619de598cf8ef15e58469cb70e55ac67c23cc31dec99f6ad87186a91e0ef1ce2ddbb31ee68c7abe58cd503c8b192a729867d826ce51871bb2d258cfb39c5398a0e4b463cd870c1b4630c5e8f35a46f56305e9aa14a618e70a728d810b917a12e224d5634d75fc5ac15e7785988f30c7d9aa0af15f2cc5398616614eb599e302634cd9de728c38999aa1aa58825cd52365b85398733ce30c3a360b530cf30c325c6042f5693bcd759d19)
(br 156
(br 143
(k 7 13 0x6283a4b51ae5ac61c2c42fcb556c51d630bf5ac664c39955cccf05f922136cd84db0e5cc4a88f17e17eb38d4936c38c39630ef5ad912e64c9aa78832d471870d551cb50f114a3556b43c0b53856b0e15a4c316b0bf16612e5ccb70cb12aa39e230c2d4e90cb0b11630b32bcb530ce10244b71866a8e9314fb)
(k 9 18 0x2fe2fe2f5871c63bc5ecc19872d65fd0f1472c6be85fcc50e11ce59851ccb0bf996619d20e73145e8b59aa674314e93bd2308d0e72d47084898a16339cb116b17f166b19863066a9f62662ac5cccf0e11ae8b867ad61c22d4c305f4bd16a65845ccb38431c708b530c2e653861966678b59aa1aa798274b598658c2d410ecfa66186b599635a599ca1816fc99807b30c9d09d242489aa2f5b90cf266be9de91814e708c51c635c6a8678d70ab3845d9861c25ab0eb485f8e302fd2f33c15e518779aadf8e35ec1dc61c354cf2fc294e32ac5dc43c77a4665816a2f4cf30c48c598618af27e33c61cb33bc1861accf1665f9aa1aa6b8c385e9877b5735acf11d725e21c58dbf16366c3bd6b30663c18a294f10b53a4294e530c394748e31233bc314c32c430c6b8e30c33946a891b5a5b8578c301acc335a5796a1aa0f26185a91ad09c27dace1862d40d751c5b9830c35acd50b518667416a659d2858bd1730c50912c58732a2f4cf3c42e422c9113a2e63c98a332598c8ace6a82bc8d2f433c2c4d18bd30c2c45b8bd4ccb581e4c316231423c778af19e4cb227282e45fcb330ce10d39662ce2cc629ca1ca6796a16b2c45e8478cb06917a5ac3bd333144d84c87b3062f4b3354f117f17f32c11a6186596a314bf18e17a314ef3a5230588bd13a654c50c5071591314694e51c135442cd761c3159526430e478728bd33c58cc3afe4fc35c315871d2df861d9f27ed196a0d2b3ebd8bd9de1deb99774cce70b30b333c6b874b2a0e95cc77ad607396659cd51ae99a1e05896e65832c3c4b751cb58598599de58d233543bc62859afe16658c6297e16e639ce1a53bcbf87297e34a579671cf0b72cebf96637e356bfac6484c33ed5b))
(br 159
(k 9 16 0xbfa2e9186a97f5ac1de91b0e2fe39cb512312364cb196b3ecaf860c2fd6b694cc85f8af9c617e76ad21aa45c5a5871da17e3bd6b0b52c4f1069d6934a5a8ed0c8b268b9ce0d71c28b86aabe5ac588e73367dab637235a306ad8af9230bd3ec910e71613ecc1694336528ed1622f4f15e435c294cf17a3143b4cb1971695fcbf0e33462e2bf96a2d230e778b4afe38ce70e13ed310eb0ed02accb315471691de3556b0cb2d6709f60a505ac873b4cb2d45884f8ab1225e87698a1da35cb70990cb2d62a65acbf2f417e4889517a62856ca996b22ca516b2c424cb596a37ab199e19b1f661cb1877ad6df8b7354f147c326658859c635c3b4bc8adb0e5acbf19f16b0c52d46bb362f25ac5aced32c18a354dead6c88294439dab48858ab0c9a16678f31c635d873c406ed1b2ad7766c1de644ab5acaf9f60dd8b33bcd50cb18d2fc2f4fb39432c539c221617966c66dbb3267799f33d2359c2fed585e4e715332c71ab61ae39c71b063267d81e2ad99e0c564c1f6d285e96a29ce532c2f4c19ae1f65fc3155b39c6ec2d4bcab62c67d9c6a385f85b9ae16e2fe17ab39832fcd50bd1aa6582651f16a2d6538adaf268c2d4e51a335ccf0b719e71a362d2306d196723e65ccf15338c56c7196e18a738d717ac38d58cb45c3ac6785e99638c6baf22ee60ca705f97a17e6a8e31ae2b65fce73ed9f06597a14a13229cc10a72e45e4bd33c12abc9ce0e756cb399317f1f6246b393260c2645c8c986b972459a35acd53bd19)
(br 163
(br 143
(k 7 11 0x186c39ae19e1826a861cd530c58828c618d561cbd3bc2f658ced32c6b8e11a73a4b557c5a4bf8cd857ccb5fced0d52fe5cd9505a99e32d7905a9c533c0ef1aed49aabfb0e2e65ec5e46a86784399676b362e66a4be85a9ae0931ac519aac3b4e788708cb18614e678638c31966aa1e2c61691a51a710eb4ab614ab185284f98abd9da6585a8c11873bcbd8bd98e2f665834ec0b4a5b85bac66a84b84b91e3545382d28d963294cb384fb)
(k 9 18 0xc38b1833c62b0e1aac09de91858ccb30e37677a1e346af861c61d2368c9998318f58cfb0ed3461a52c26bb0e302bc8e905a99e3bc3145a83e23296a5282d5870ccb4ed19aa6b8e30d50ed1622f4c532c60c5eaf20c345ce93c42dc748beafe3c4c315f3842dc788b53548f0c72bc1866299e11e3947887296a5e430ce932c2f23146a8c72642fabd9690a30c511e6a8be9cac39791d2619de918458b70ef11e246579632f609530c5aad2dd830d811bb61c76afe0d72d59339c23c2faca831ced3a4c3865a2e16a34abe9810b117a78af2c98c08e930eb08c384697d3b418276ad2cea1e2be30c694234c3a1e2be18ecfad2ce8cf98758461c5ecb4b3ed38628d71a731c2c443996778df97b0b561d7f3ed5b062b7218acd8b534a067b36376bd9c6326186385a532c61c30d7b3bd0f05e4d29ca33d870618e39b964ce519ebd8cb07299614e67ae69185dcbd9de5cc5ece305eb26659e20ddb0e7797314e2463c5a31da2d5690d3b4a2eecc843cc361c69d692c67d8789690f11bb3ed875fd310679c6326372bd9de0bd32c2bce3038dad14abd99e0912f4528c38bd0cf64c953bda5032667982778528b538c38c30c9b09132ce560417f354ef02ac6b3bc604cb394302bc88db0e71b3a1ce0cf61c2b6c39867783955b2fe658c393338c0910f2659ca14a182738c097b33ce30c70c133c1325e9ca2f664ca53bd7923c19e13672823dbb09b64ce70cf1ca65ab619e5a5730479ca186658619cebf8a73145cc6057f0c0ae657ccb0cb58c5ccc3852b0258d9b18734658d1b060d7f2d4628a50c529c5ead26b830ca516a0264c114a11e4b9862f5870d0986bd8112d09963142dcc3604e51c633a13eb996917363cd58bfb3e30e5cda530634e5fd7b1c52c2132bf98f10ec08afac66a83025a4b9162bf8bf97a18f5fcc517f16e608448c3afe2d260b761c91825e981584e73ed19))
(k 8 14 0x2c237a1193bc7388c9ae38c48cbf5859706b861d6b394bf0bf24661cef0ab38c3bcc99c30cfa46c8996b385ad810c361c30d9905fa321962fc73a46cf8bc8e6a46232cd861b22186788c99ce7787186bb3e11e30eb38d73550f56c58c63467859db930ce518e31a679de31a67cc98ef2c665a461861cecbb0e17e5ed730d396a5ac3765f9dab482d25f96b21c4ab36679730bd0c516a7697332c3a467ace0cf294629de31a5a4c39ae38c18677b2678a6221e1de5a4788e34c52f))))))
(br 176
(br 159
(k 8 14 0x29c8f88b8a72d66b82e4489aa32c5ace13ec1f66a98a15f2d45e51922e28e63cc59f60e12d448cfb1170db9aa384354c53ec38cb51ec0e148cfb0fb2b68b862ad648b2218b384678b59de3947194e58873873a2e1729b91715b57c911ce3127596e3ec1ca5b94e0ad39c2a6316af9d6678489aa1ce6b8ef22c1f629cb90d565457ca98d51ce489c60af9ca3546b96eb597e1aa196708bb833d23276ca8679195aca702acd51aeb5829ce148cfb13b18b57c57c38523624b58cf9bd5dcb559c3ec2e448a4618b57cb70c51622dc5a85b97e304e70c515f11711a918fb2e45a97a053b169187dabe2d65a8e7384e9)
(k 9 15 0x4dc738694c89d2918c30b72461f6c88c30de96eb4b06246644644748bf61cb48355873ed6b0678d51aec88b5a420d5186778e31c235ddb0b52f45a4b59630e730d830bfb062dc718c19663bcd517a1ce628c32c43146f4a367c909f61ae2d4618fb058cb52dcbe8c339c315233a53b0d098f1c62dce71171861d2b58718e91c25acb50ad9d25b8c5b1e87862cbf0e956c3a5670e92ce77a461c235cd798718759c654c503056360c2d5675e53710f16e163464879370b55a5954ec17b6c4e531a24637287919123645ab19319f322c3872b1ae880b16e427479355bd1373046f4c988cb3e2cec398a18a748d21de0ef59cafb2616e2f58705ba32306e6b3e1ce57c32d233a4306e6b1a2ce61c6b8e50b56f5912e464c8c9911af1d2c38c3a46ca867cb50ef31443c9185ab0e748366445cd232cf8dc95f59cd56053354c31421e46473ab638d790e70e51829d86a8c317aad9f621e1c27da3e1de4647d85cabe38c1826185a4b191ead89b03798a7d87d9c673835e2c6b49ce7d83edaf1bd5a4ef0b547c2d243cfb38c38c7dabe6a8b4825c519867d86a9c6708b791909539caf9aec188f86b58156c718cb15f18130cb1870b0e7d82f45c96a5f40fb2d4c33840f217ab798a16e2c457cbd2d4b199691856c16aad9c2638b595b1c265a1e0c3163314fb17d56ce73a43bc5f4e306785c8d7b4a6a8e916f30e629de0cb35462afe1deada461d61862d4e70e7355690619d239d5f48547))
(br 180
(k 9 15 0x61ce118b6c4b51da1c67dace0b71c2c5a6e1aa30c5e86a86a986315831230619f6c199b58c30c60c8b18358d950bf92130645ad6322c38714b50cab12858c48d3b2a73832cd394a2dd5f0bf1ce8b8312b399e45caf9da0b76556b0b522e39c7688b8ed1c639c62b7a0d72e65b8e707696e42ce3655831c70d760c8f8b11832d6b99c29f85a8c30eb1ce6287d9c25ac2d614a7685b8629467d9aa2d6654cf2144fc9085ad9133c778af9863266045199567c67c5acd39de4fd8368c38c314619ce35c9b0919de05bb062f4c539c1232bc59ad616e5a9aa3163ece30599f630c5e96b384b14ed5b058b3e6445e461b7a19635c718ca85285e9725f85ab3e17e2dc628d760d5b4fc31ede9170f130c33cc7ac617e5aace19533c768e147c19e38d874bc39c6185ab0e3b41ae38cb51dab3a7617e1c639cb52d616a6182f25f8cb3ac6b825e5f8c35e419560cbf2d4c99ce628c98678a565433cbd0d719e19e38c6597abc832c52b22b5859cbf30cf10f10c718b33c78ace38c3bce71bb0da3c426d8b16b58c5e4b198a5f9da98862cf31a738c7586b8c539c2fc6b859c2e58335cf31832f27389f8d73ac4fc5f95f38c61ce12d42fc7183c4af84d98a62cc197e6a82e4d559c58ce13b53754c3ec7186286298627e6f5790bd376c38619956643846f5a52f27dab61f698819e659e214e70a3e0778e33ecd51861862fe7d9ce2f23eced1c65896e519f66a86a85a97216212a5b98a7384d8ef17f39cc32c67d8e71d60953b4e30c33bcc756c1c63ecc718a988738c714e17f56caf9f618e719c20e70a55e5191195cc4a87784a9e2186314e72bead9ae0af96a618b989535d1f60c30c6043146394a7681c64a9622b430cc51813543146b83bca11ae6a94a788509811e20cb3b51f06198156cd71c65a8e748433c778fb06ed6333ce34bd47)
(k 8 14 0x1ae529373c5530eeaee624ca8c38bb99567cbf0cf484e917a17a918709816b41c2d68bd62442c7d8bb99f48ca50bd14a485470c31bf48c87ad61bd3ec9186197a384d6b06d285e85a8a542c6189f8c539c0e72465eb3ee694219630c67838c95244de8489320cb0bd33c55042b2a3525e9225882fc908b133c718619ae528488d497ad69e2ad83eca50e91e212151c33c5f8e70991861d25e8a53c5771cf1e2c1ab6bc84dcf154d631af085b4ec3864c64d97142778604e962d23097b1a14234e5ab02645730e91ce1f616b2d4be9d2b18c1b4aa383225f8cb394604e919eb3862d534fd71)))))
(br 114
(br 160
(k 8 15 0x18325e0e935c65b26053ace2ccc35dc166b38b39962fd2305f9520cb2b5990d097738c48cbf15a32a4ab622e60ab5cc294bf6d42c4bb95a9c85dc5dcad4bd4333d6306f4ad33c15a67aee2ee794a504a99e70a922c6b582fcb39222ce5e8e10bf1a52c4f08529e10cf2c567038c5f94ab3a722ce4885f8de836e5fb7a919a159ca90979676f47917e528bb9672a4708c6922a4b6a054a924dcbf1d22c5cd0d73526545cc6b94a186708524bf09c8deb38b99626792a14903597eb39862ce524cb0c592f5242a4bd9991992c42c53959ca199e56aae0a96542fc2fc952442ae5ccb19476bca18d485a8ad12a7084ab2a17a255a159c2ce4897e678ca8ca99ec983a45f84bace61817ad89c90bf34af292232259d9533c33cb39c2bb8678bf3ad61)
(br 156
(k 7 13 0x4a9ae2663ecca8ed3143143bc5fa662fc2fdbf32e618b18c532d230bf33d6703c8995cc63c9b0caae66b8bf0658cf9863325f98130e9185f99eb3b3a51c39c564eb1595dc67ac21ce0b742c4f8589ce1d2326c19ae5ed3702c5234dcbf05fa6e8f82f62ccc30bf32c66c5d8cb1662d65899e91aceab82ee2cce7564564cf2ce3ed43)
(br 164
(k 9 16 0x2be56cb089b9190c31c6af88cab6186b0bca0b51f6618ed6045cc30d613843b42ae489ce16a5845cd5f3ac2ae584eb30c55c57c5e557794e72441861a930d7b2455b0952be3b4a50ad87595b57cc31cec0b061a3694ab97933c5cc57d7b5dcbf15f0a516abc82fcc096a06297ead9613ecc33a462cb9868cb5156186598d49f63525fabe97861cc12b61da42d812ee33c5dcd090b16112a42c4c9822dc18a5b90b16133217ebb98d30da90c317e5286349130e2325299e1e5346618ed0c31da67b02bd8b799931a19e2be2fc7d9862f25592221e2fca517715f6fd8132c1f66180f28c9869d8c38c366c5e452aee11930cb709798225e679da10f2d430c52a665e50b6f443c658c3057ccf2d4953856703b48d0c310e4dc9930437a60af218d2c26584b8c126c2dce319e04892e618b399e5f96a232286332bf9731bc2d58d0c126cb087d84dae60b330c7d8e730434e4d9a31c665cb09ae3465cccf64c464d18bf11930c4d8d28739365a96156c1c2e09a918131a1c62fd9979577254294bb8c08528c989b254bb8c08e660bd20e756da7079181244cb1613859d02ac618cf1da5a8f20796942cc768fb17761dc926426e3ec9917ecc85dc67932c08858950f21a4bc88c8cf1364c8ed3044644dc694e72d41868c93716a2ee5fa661a55ec39c9f16ac38d28b30da39cfb10b5e49131559)
(k 9 19 0x1ce42cbc8678ad8619633ec879d21bd15f2d4c31ae0d1b0221ede9866084a9ce1f6758619c2c1a8e1bd1d6a39674cc3ecb388785a9ce1572f6778d72ce56cc31f6c18e94ec2c45dccf1d239d4315b15f167465a32fe1333056104ca2e39c55873a321ce67a8632e16f63ccb99309917a50da55e465c5e58f584bf8e0830c9b5ecd1830499664326d1b02ada8e2b616e39c859821ae5e9230c12fc70a6e0fb5fc305790c3232618b73ec598cf0748bf9f661a8e0fb51cd19ae30ebcab60d751cbcac20fb48cb0ace4bc186ad8fb15b35cb99792ce998578c10ad9ce6ba862220b996e8586095b39cd7246385372545cc63d4326e0c9ac24f89baee2c27089ba46c3830d5b2ce1c29bade346276ad85dd191cea18e4ae61c2246385a34dc11a60979585a51431c628e50c56d3326c5f8a1ae6246b381324a9820e135ca517a2fd376641a32eea38c394726c5fab624668d670fb09d182a3ac20c13ec385874dc304264cf50d8167427448c9b15f1ceb08e099d0fb5857317915b19e5ccb092219e6086795b605190c0b460cf56cb9a2e2c2c397909b3b415e2f24faee2c4fb09f0609f6264e71951325e4cf46543073a86978bb8b98a19828c9910608bb9228caf259cb095b4cc16ab08ad9970af26d231673ec25465456d330e719e2549109f61c59cbd986e484a9821ce30c30dbd1e426430d9509f61d814653b05896e0b50b568cccab6266264eb1792663ed7739c3263ace72ac5dc664c99ce4f82642665f9225e8ab0b53225e45b9621934ccd18d69bd5e47047d860b3acc9ce918c082bcb095616a5ba6609b2d45885a9ce2ad950d196a4f84fb0e1935cd790eb29d0b0bf3b53731559))))
(br 98
(br 164
(br 210
(k 8 16 0x244c09ce2947597e1836a5730c096a5ec26234e7397e605ad56c6f4988bd98b09b1bb2fd5b60465d7103368b873986dd86051765d5b5bcb99d223245c67856d8757cbc9711170c357d6f3345e4978c19bd0c59ce56d170eb30cbf0a518137a18652a2e7485f92f4cc45c236978cb0cb30cdeaf22365a99aab8668489d209118627c6797e302324e92d56105aa861e239d7b2ae0b339cc730ccd0e932c7986190b35c42c3057b39d730e72e6dd835cf116f39c9b0c11ce8c85aac21e20ca7386198746439d6133d93179099aae60c7308f93a2be458c12c25a97317332c3ed7b1bd61ceb10b1e25ec68d7310b4ccc38c382653330e2d56f39d310cf0e90cb3ec1bc4d9e21d68c98666c19e78a160eb1de618c09d266c5e45aa16648d3865d9334e2fc4d9612d430e4c8b55ece756d59)
(k 9 16 0x1ce33c7599311966439d5b0ad90b6644d919294664bd9a32f24dd9917b39c5bdcf0e726c8c8998998fb382ccae61a3266b98b9b2e5e5e164c3bc192cc8cc9ceb7873af6adab21ae12f55ce717b33c306565991335ec778ed56c664ab9d6d4859cc11d664c17e7d8e756c32c7d8d71de31656ccbb263767687699e2b6758d597b2de56c57d1b2ced7b7e1730f364d592ce6bc39d5b4cd810b98acade9997910b59cc0a62073ab6ac8978a192f1f6738ed17e5c57b0e70e70d70d18f2739361ce5f83c5a365c65d7956497ade060ab2665a32e218245c65d5b0ccb36d19795bc56d813a435265d592f24bd570cb0f12326788c86197e6bacede8768ed9817246a5870ed19e19625e5ab02b38325815841825a8244b54ccc08c09da5e5571172661870cd2d476a5e50cabace1d239d610ddaaebcb7ada8b396122e4cc9b8ed18715b66dbb1572de2b659dbb0e719a8c848ac2f280cb3ad196746748cb8230e23661d9b6ec45c326d5a66b9ab20c3376ad95f2ee2be68c19a8c8bf56de5061b7698856cbb99b196668618ed4c5670989ce3ac27c69c452fc6ecd1ae61ce15b69cbf2e64c8388dd932324ed5642fc59d310cb3357966439c4c4c3ab61992aedd8ddaf26685fa5e16a5e4cc9570e714a609d20e93c40cd3b4679e221674b2e17b19a3a52f2fc6ed990a90bf30557232b385bc64ccfaf2789991772f60e76ed5b2ae5f919564b0b7a1d64bc4f8cf1ce0e9294c30a511b30c911591224d8ad10b1e630e678294bf32417e6b8cf7a44bcf485f8ba3d24a987091564e70c30c945ce90c92b26588a1ae3763765f8608ddb7aac9ce1ce61ce90738ba1ce3ad591d2649321d218230cd70d70bf1d23a85f93237a5848b39c35c748174b09822b2de9ce4e87395e1cec3842cc133c274578aca5e3a4c92d41d2608ab8e90cb59c3044cab2dd987055324ed605d5))
(br 156
(k 7 12 0x1471974dca189b9732d226eaf9572c65e85dd3345d4332ab98de8cf2ee8fab25aceb1da47cbf88ba863b5733521d29b873a86ca85f8e95e5570cf1594dc5654358d990ac99e2f474860ca939d6106f599117564cf1993a46bace0cf1165e459d632e60cd97e459634dd5717317eaf8cc9770bf1955cc664b195f2eed1a6e0bf5dd67564664b39630e72e6aca862b216648c6795e1d6de863d231ae33d63585d5)
(br 172
(k 9 19 0x15b204910f25984099e3ac608bd8c7b0217b5dcad95e15b254c11ad17ac392e136cc84c9de1369889999513339cbc8bb8e745c3bc5ec999ce1ce5dced2ac2f673873ae25aae615618e8b8759e6181734bc8bba2e678ad8ad936739e21e665c2d4e75a40e95dc7387398256d1725e7d866c4f8cdb2a2ee8b8c3af2678bf8b999e2e66558f39d190cd1923cc4cc17ebf97329c5a82d50b32442cbb85ab1e6b4cc9e62f4eb0a716a6b4af8538648bf4cc5aa162d24f9ae2be0952dd770b5192799da2c630212a608790f4b4a4881e4488b9b02d695e08a27c919bd0910d3ae657a621cd114c166533057c6957364c262b9b32332aba6645822c5d82f4cca464e84a9829993219f5845f8fb064dc1694b498168cb5027cb1b266b5a55e416a4a9da1235cc5bccc8b9ac612ac082c5995a5a30c193646464d7363d9539d3709b1da1367388586b8e76a43bc67b461ce5886b8e726d5b1ab2b665d4307759c2d4c0877a6665468c999ce3ed6102cd6733c236cd8c335c326584c30c32d2bf87db3e73a329d826da732634a1a561cfb15b6056109b181584b4b3a1de32ab0b2e13634a39cd6ac2bc8ccafe2c62ae58d6115b605730f11773ec7396950c64c4d8cb0cf5cc376c39795fd310f1078b4ad48fb0d19a53b4325951f6b9825ced1d61d67d936302b0a3e08b99e56c16267af230cf10f12b62863ecadb4a3042558117f5a4e746547)
(k 8 12 0x878b19ce50c31eca933030e9199a77860cc32ee3064cdad3ac30e2f464b620c922ed68bd604e90589951813a55b0e93ece751c32a1d2ad8bf99f2ce4cd576f41ce3a4d696219f654d699ad28cf9ad1932b64a9cec187594659c74b029d867830e679622ac5e861cb1324eb18122e748bd9972b62e2589cea1ac230659c19aad867ace8c9610e71791d639c5a8ed55c2f2ab8ed335370d711933c0eb464cf2c43b4664789e61e26799a39c97a861ae15b39c35d612324a830c5a8bf8c13ece71de08f936c19d6589a54c4ad8ad93650cbc8ad0c34645dcd6ac26692f51d69))))
(br 90
(br 218
(k 9 14 0x1633065acb895f075b5e13b39caf9ae1ad5a51f0eb0eb60c7482f4b1304fb58415e738fb24618329475a3e2c2b5838d871615a55f5fc12358c58cc10c1605615cc2e2b4a624ed2122e242998b49634dcb99791372c28f8608b193b19546c6092f5a56719526647cbc9732ceb88b38a906b94a48c2e56916133c3b58148447c9b866cc7a46b3baa9caae1c637a61ccd25e0af6f4738668d761c38cc1484382336b3ad246c59d7155c2c45986b8ad09b39c1ce979c6b4839ce30c08cd17290ad21ce5699e4c435a38d695c563057ad20970c72cce11c6bb8799821c2588bb83246095ed79ce1712c4d68e73ac48439da1106169484669672bccf585430e918f55c67d692d61d23842fccf0654d7b7a6796938c6dc38c2fc7194a0cf2a4e16f55759c25e14ab3ac655d731634dc2f4488d684a833d636b5d50b11d259cbd385610dd859c2452f1625e8a938c6242f5b12fd632d65c459d694c5410cd0cf384748c39210c3276748c9b06598eb1831a52446bd8109150c604e9304312709a93021e438c8f871b1634e62da961c3eda93a4e10cf3358d19361c2ccc38cf6045ccc992f1c65295e0b097364c7196633d1b0d19811213ed7b18161cc157c30ec08a50c3abe669315c46fc37ec495e37e608a19892c2d186792f0cf6f46f5bb222122c48dda86bb8cd8ab4c4af0c346d8d0c093122c8d8c167c12e30c98b7a2cc2bdab0cb1c6608d093146c6f4d199ebd87084bcc4b02d0873ca199e58433d8912f1e660b7a0e34bd3161d6706797e2ee719611670792ee909a56a43168bb020eb1972ce60a6650c59d7b12f18245cbb8dd8c15e58b6f414ad08679c26f51b55d49)
(br 210
(k 9 14 0x159392604265392d2179564b09825e828266ac24c481159181182b08591024c5d5056cd71971c639d431434cd590d48e332e3468fab24bc98a8e26e2c6a1a82e083465f9ce0f2669611c20334a52fd5b09d0f27593118274855d0b1c22f257cad99e71a922d22ee1aeb4a862b251d5b3522b251ca1af24e438cad8cf524324324c119e2f273ac2908ab941043c7d8d75654756c2b29baf20bf5a49ca3e0d756439c8f8b10e74bc6693638d430e118f56474ac22b62aeac856c7393609b324708cf1d2acb760b7244ac8b795b33c1867599a5f856d7b2ae346af9c60c33a49994119ab0a922863525e55927217acb9a92f2ac95f1435a4af08b0e915ead8cf52439d611692b252479071a921c6b08d4876ab65e49b8ada925855930521134286b18bd1d648460a8618746d5b15719356c32a9bae62e60c12bce750dc12ee8f95b1436b430ea1a424cc2af089211a3305375e5590668bf1c6b191b5a450c19aa1ac6a086b94328e23e32e9b864d475cc39d435642b23354756d310811d638c67c79466b5a488b90791cf67ce11ad1337940b34cde52f4a191f0bd35abcab23021a1385d50c12f4e902e4c139c2f4e9485610e913108d102669ae21671822266b5622cc39d61023344889915f1e4cf1592b62e661d5f2c20b3244585812bc186b99612748d9c20f214439c759311c64c85f89b234c152495)
(br 226
(k 9 15 0x2ae9c8d195b2e238c2b6c3a422fd6915b2624845fd690bcb1a484c08c117f346b497aac8635591212b2c093152457c50d5b0de96735dc92b259cab9c61bd2f6ac97e2be18622c6797e1c6b3b1a17e10b38caf13a19e38cc10e36a581042c649d639d590d755c71936a484c56f2b62b2718304eb1ce38c8dad22b24e4bf2f452459c5f99e2b2918a4ab637ab485c9590ad9c60ea325a9524c1485e5056d812720eb26c71ad25e851d8727254838d69272908ad943262b8809b30464d1f56c6bd5f60430557070abe262acb1aa48ad96917a6b49085e982aca6e1ae4f92f564678679cea18b494317b2d2ada8e28e1692f5594c450c5a5372ce9c832dc919e484af9c62fc56caf9d61c66793178426c618cb1c62fc2fccf6f430c2b64d9924c422ccf60417e2b6604e31bc798648e326cc152455c59d49505e519455c4ec9b9c617950cada8e2fc85a6e61c61d4350cb989bb825e5931823965fcb39792e6918d68705930cf50d813aa4855b060a6e30e705431953361c6d1ab659d695641914dcc597957cb39571875a53914728698846d575043042ae4d9ae2b67181d66b8cf794604c10816a4910749821ce71838cb9b2656cd70bc899304cf5640cf22dab17319e0516055b2bc2bec6a36708b78678e159cada62a492a1214ec59c708cf0e156c384adb7a0f633c99874982c0a920cf55c15eb4ab6a1850d690e31c239d5b0d7891302a49822b61c2a491f33d470c0a92b887487092f19eb394328e28eb4a6237a37ab39491674c45e569504ad)
(k 8 14 0x163302286ab8e95657127219725e62d715a428630434638d432f2b1839d4351d69065d6950d594840c156474ae2059992564489ce90ac20c358c58d612360cf58cac850ce71c6b4839cc12d2b0a421c648ca0b82f289a2c610b68cbca461c65e5934dd590b98eb565432620b999ea193150450498ace1475ec50cc9b02ad898855d7924246d9706693656dcd1312fc2b650dcd38d690b48e68f2baa59d8109d9ce90982222668c08a3baa50c9b9c2342a0ac24a850d631572862cead8815a419eb18de9b159d411672d24c57104089514730ca09c212a738e9584ad))))
(br 82
(br 210
(k 9 17 0x1da1d23ad5f2fc1d65f9f61f671a9217e5651f1334dc2927da865a49c8ac9432b61f6a48aca669884c4325436ec50c48d4765c1d65fa9221671af226e5e45e5632865254105eab23342b666a9219a58d4146426232ec1897897a865e8cb9435c490ad213158c9b8b1a86a09491792e252422ea48bca6e6089cac6079524a1a821435e450d4146d5701c2bcae6a48e326eafb6a2b62b61993351951c3ecbca6e24268cbd866ac625ecca8624655cd394715b17e26e71851d5b1932ae9bb2e36eb9b82382a184ec3c54333cbc8e0979335195640ccad2cb86bae6a39434c41da2867186b9d23856303bd195e432ecca6eaba8228e55c2aebca6e19ea1a720eb1ae232798e90cf38cc104faf213e8b84f8e930ca099a1375e4a09c2a492a27666c17e8b93126e7485ec7d8bf525830858e15242825258319a4bd991821da5e51b55cb582864dc9895b6ed995a4604b489ba7256c216ad9c65cd5f14726e4c4a197113152422e61d491492624d84da8618e26d370afa9256c9b97e266718a1933186326a4a32f4833c648e64e499038cb99f6a39390f10fb5c5432623829b9da11968c50c989372926084c5493c5795659d)
(k 9 17 0x5649c82d28daae548a19472820e951ca196725ec0ae2064b02ac8b3a82e0b3a28619959cc1ab63849c84e4f121e19a1c66084c98e9b8bf55c246b38e90c7384b48b397328646563504384b31de918d71c63ec38cf10639c69b8c08e333a60842ce31733343ecd71dc18e578c3181304678859c6cb8788789d219a608e30c135c9b076a6e5f8304cf19a8cab24a8ab94309baae332a1ad23823823a470ac61c158c9550450c2cea0aaeb8833230c952e2b4ab6568579311c21c6624679436f48d8718659dac089884bc7994173cc49bb6f4384cf61c1f634678986192336678f31f63764c4c361c38471a6619e5dc4dcddb7a242609dabd87246243165f870ae638caf19346d8d0e31833b4384624c99d2e6b0234e385875255f2d60c1b82286b882b461cc950d2151d690e93021815ccbba6630243c9b85fa427685faf226e242a1ad21cd604b49675c42729190f0ad504a1887a921ae2d266a6e2825249b9c64641da465492ce1215a537305bd08b8e11d2684dea9259c9d8788c950c19ea4874a86a0a36ab85fd3b0ed0f34dc38474a463c5390669215a46792f50c4844849cb465cd4712f2ae3469dae21d246426cb8831d2f68d3126e0af3a5730cb18e1e23a4bf0cf0f142c5e97738c33c68cbd3aa15671b761236c57359d4158db5))
(br 202
(k 8 19 0xc71ae78937075a6e708b1a861ae33d47058d3755c2aeb3a7623e1cead8cd242a388c8335bb56c9d93110b1bf56cdda6e2aeb3b321c639c2c6739da384242768cca32678bd8e1335435a42321c2a1ac6362b383853719a16618e3352359c1c62fcb9b3267aaea084dd930c356c759191432ce465690b7b3a0e74dd7f0619f63ece319ae08cf1a36744dcd756c1ae9bae6157695790ef1c6b38b985cce735c67a6213339c132739c61c67d867a32a19822f21c69d931075af259c5f8b3982588989ae28e669e21d6332ad9693b4334768e70fb30ce90b105398e23e618b15cc6789b87733415e589c670ab213e3a45dccd0ef19a3ac7498618f55c27d831d273859c619de2ce798e9504588a394326e31ea0854939302d189b94159ce116713742c7488599a0cf3bc6b8e930c3029d9432b23a4e70e71c63a4b10c70ab4dc738739ae3343469c98670bd2099a6e4eca19ce2ae5f8619d214730ccd48561)
(k 9 14 0xa19f61631f6ac8e616ea48d6ac213204995ea193728e7daf6246584584bd2b656ca194939c748ed60458c1d28bac215e1f62fd634e4b910b1473057914345c4dc63d432927d9ce1ce2c28b8c33a456c39c5ea8676ab20fb2f23b55905c8b11f6aca8e1cea49414c4c70e71224c42927385e5313cc21ea4986d387d9571492629897926eb9943564b493e179564c0ac23ec4fab22c227d3b0e713e22eb0a861cea38b9a621863ed690b09d6186b4a725c89b95915950c30c73ab61ce4dd610b95a4a097a6b8d89792762f2a48a49616044cab6bc8d751c719732f24ca9222e465435645e4b98bf4c42f2ac8a18d4a8e754d6af2ac9412c4989e23b42b6b487891950c50d3917930ebc9ae5e499276ad88c88c9321a33c473af2a1891ac209138cbc91f2e62fced564584d4943504bd16115b2329d8485790d72f235ab08bca3eaca8e4c41ceb096917916145c8c8ed565432e4cf11917a788bf14730d792d614356455cada928b8618789162bd331472864dc2fd313b42ccb59630cf584665772625a5410aca324c4232a3ac21314cc5a4ed4dc464b0a860b9a32618c9a2e0c39d63ca66a48b59770cf236ab8a1ad24c54127c2b661856cc3524b59172661c1564ad9313b433c6196b0b34cd610464cf0cf38d610c319eab8584cf58c58d69262a0af62b25cc1de61d594dc2c69b91950451c7543c2bdb5a3a5415843b428e619deada466682ae5651f65c65c18ecbab29b83bab632ea48ad89baf226e3354158429260cd68c1b32bc8f09491313b5590cfaf256539362b9843c74a8256cbf86b5615e4b98bb9572c657cad8aba829b8598cf14131d4938ce1))))))))))))
(vacT 126))))))))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro c hl hr h0 e129 e131 e154 e122 e142 e134 e158 e162 e126 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154, e122, e142, e134, e158, e162, e126]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
