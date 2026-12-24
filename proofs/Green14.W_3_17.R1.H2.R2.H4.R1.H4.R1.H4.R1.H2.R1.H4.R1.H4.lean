import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4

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
theorem closedS : ClosedP 4 [(129, false), (130, false), (135, false), (126, false), (144, false)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(vacF 126)
(brp 144
(vacF 144)
(up (br 141
(br 120
(br 158
(br 105
(k 8 12 0x574a097a09890e334bd54c51c468a6947264265533d43d42dec68b7aae4383d58d29248b2261cf50c39eabdad626244c7aad20b49eab596d06f44d8f0b78be0f55bc6f1412bd772ac316538df15d5642fc578b4966898cd51cd503348f15e7a8644a12923d456aea2a46a85bc0da4c9ea272122cfaea4785695e2ea4e4a397e16f51c57847ad617551cbf5ecbd30c10e0b4ab24a95e12a489aa15d4c4bd0d530c214468c89aa0c9234950ab8bd5d4c3334cf)
(k 9 17 0x55c578df16a3d4c90488eb37c5a82d4a994737cf530c16a37c5bc598df3d4c30b52ce7f82c4ff2accb0509962f4dd0dd1812f4618c092a18f3fcb50851531425a85092a9899e1aa1960f5354669661662c45e9d6a38564cb1472bc355772ac2d2a39571475bca3b6261c694813d43d4a38cdade102abb2a17a1ea579950df6956b09f17a3746745e9aa1aaa4b0a2b651c5f5571135244e4f52d4c305dccd16b0c79aaac82d99a578abac65985a8cd28c674ab9866783b5632ee3065580d53047a9be3249f1310af05995ebbac61666699eb582f47aad6306c395707a91e27c67aee6193616728e5dccb0df3b427c61827cc33d4c91562ae58ccf2a57b06199e17e304204ad10256b36304ed162504679962d637433cbf1313b47584c4b39da6597a4282c4df07f96726265854ccb30454d573b43b4598b39be52459d5730c17ab39ba0b330c55d3133cb509c91a1da234b50cf5d4cd1391673746582fa5a98619630cb137cf505ea62316458618ca8bbaba65ace1be2d2a396b0b52ce6185794933c3b4b58cf55cc39662ae33c32c6159115d2f5311912aec58bbad23162cd8726cd55b40ff5d4bd1be3740ff68cc39861773fc619da66830cbd1da1593b46692a678b69530c38c95dccd95355cc7830d5733cb5058851cb79161162657d30e6e8a90baade669860dd15e619872f461cc93d42ec5bcab9860bd2ae378ab33c5a458d412bcd550c15d4c47a97a13e6682ae32d5327c15d244b4a622a67a9560ab31ac9855d3154c930f5055aba578244ab29c504cb5dcd515d2fa0a329ccd05753154ca19aa6781466797a05eb0eae96b334504cb3fcef))
(br 122
(br 166
(k 9 18 0x1752845782f6519695dc28caf0cd5d4d107b8eb0d35dc1fd531464984c8af95306d29c152b4967234d321c2ec758f60a71a2bb83faa65587595f0eb3bc9f045cbb3bc538d31566699204cc9f234284bd1462bc598cb1566685795b2e657c266c3aee66866ac62fab48b4ab230e5a4bbace1222a5750bd1323bd8d2ec5a4b697b07f57c14e4699a659a21662945582a4d127c2acaf9762d225caf987314df3fc15f13e5d9de3ac658c38bb1566f9622b6334c685ea862ae5a4d11570dd51c17a4385e8812b666aee69851c8717b19655cb12b65dceb0cdaee518688d30519a61a2d7aee28e2ee498ba9022ee758578649460e22c9a2cf91e0d1634c382f2c3ada12ea18c398a668688a319ac88bb854ace28d693fc18a668469462a45ec5dd873ac9f0b12b21625a4548628dab385a45490e37a604549692c42842c5695d54717b0eb2c58737c1babd834ca90da142758baa72604c6869aae43846864ad2ac82eed88da2d2c68688bb19134d570b49a2ba86f85494e56d7b44c25c2f4eb037996548204eb2ea152b49be5884d84d91e2f21022f591302102c3aae0d16aca9aea0ff2f58d04b9a2368478b30812842f4a713e7599aaf9862c65e4c387b8da0da58d6711316259d7b02bd9b0c957d7b0d9af2ab858b0eea84f84fb223227785389f28eaf99533445c4f8ab18617632c699220fa344a4b2a17a3362f5b30c356c34d871a2ab834c911bea9aea2c606997a345911911a2b5af617a3446457b5d41767b84f8ef335876f42d62bc30c4d9bebd861cdf50c2f4d311715619aa99de36617630d6b31e176528d9ab21a25ed9d1530df5ecab0b119ac38bc98724d5f63459c314618bb1662ce564488da30e244ac95a0b39763685990a6484896216630ca16b45d45d5910bb2c415e61ace1ac2bcf72f42cc498970851224f8489563dc2441ac852bcd15a4d5)
(br 182
(k 9 17 0x5244fabe2be50cab17928614e698599be19634c5984d97727d3354c2cc558d28c516718a1a2bcad22d2af9960b315e438999692acd351c5ac5f466abe2de5e42d55f23c19abc96b2de59810eb39be3366456f2bea98be8b791e0c53acc386e96aaf8af05aabe6fa862be3342bed9ab60d319b335772fe57c60d675653916f2d2374628ad2f2b48b516f4cc5a4afaae0bd34d8144c2345a4711322b5590ad17b2ae6a8f219f59c2b5b95d42b42b4df1321beba96232a2b45dcd53354730c5242bca99492f450cd516f0bf946292b79a21432d468abe06ea8eb38cd354c30598c30ab51d6702d55f2d2a182d4c30c35a462a8e58826c644b12be314c3564df45c4fca48a314e1562ce2d2ac8bcabe5244cd3f2ec59ca3933133334a489c97550cc334429259c9c84699a689960b396930d4729250cdd0b11670b15e55b175162a38618b109915668ab22be2cc5f57952430c4ccb11672d5430a393e30c5a45a54705a87f25d432c4c537cff)
(k 9 14 0x1a2528b116929254cd50628c337c204d319518609f2ac5d34430c6f94a13e4c42f2b4a8e1666f9796b46182ad59345430a9b1aa49aa1561226a8c32c49d0a18b337c778bd95f0439aa20454a86618588c33142bcc90d51475ecaf9961aa12a324ab051902619a65681535acef1162ecd5147286618758bb13e5dd932a628cef1161431165198613930d6734428e68cc332c1466196b16951ca99a65e830cac8ff156a1820468af2655470ff2b2040b0e61abe9c82053954c50c6a84d9861aa2d6619a62a645c56cb59fe77a926682d55f05898645c7f8648ceaea33e30c30d812eeb3830cb519258abe0af962658d10dd19518967cb10875d48998616a30c3dcd132423421cc334d475a45d4235a51753145d419abd8c5abe619a60b4b3a346ba89934451ceb0af9861865e9a62ea1865685898a156689bea1ab215b62456c6256b30c66c56cff1866246556b5d433ec4abe11330c5d85d9622f4648bd8ef0df57ccb1ba17526655c5198608f30cbd34cad5257d)))
(br 118
(br 166
(k 8 12 0x8998a1be5d85d45294615d2ae628a33144289b2f4574d50bd2955915715d28650862857d5d55c9b04d94a5e99a6784985642a659aea6897a1362a626cbd33419a599921fe17a284871261fe51953314eb0c506e8c957c284c561461c5d55f574226508a32a411e628dd2be33c2ea6790e0409365299a5e8d784b98a18a67c8f0a933c26c898b6aea2f6ac99157d5730c17aba8ba8574d55648993115a2f4911313ad851131675d45d4b3aa63f8cd57c0eac281536151309f5647519aaf8334811312f48504893e2aeae9aa4d85e85eb4a57ca997a1166958544c2665ec9f60c21cb6817a67ab22a633c8b615750a104590a5d45d47f1fe5e9460852ee58dbd2eab38998618ab5eccd1412be5cc362af9572ce26d310793255d314cb)
(br 174
(k 8 13 0x6f830c912d42826792a272196a09361532ae282bf9966a8aba8e898b9ab215766c6aace09b354b999a14728247cb52e655d755b466c2b27585e8cb66c66a8e61cb99575ec0b33fd671ab30c1c32e6d49fe58c19e5a8eb5b451c61b02ba8678c319b186ba8d556437c504c302d5530c2aa66aa6265831661aae32d4744c26c3554727e4e454ca39392d4ba99aaf824c9510e44c598a38ff28c51cac99e0bb94733ca9a3e15333d5733424cbb11337c13e4b8a38cd57c55c3fc679465e8988bba8e508ab851a82ce89986ea8ec09861fe5f428c6ac60d472a62be619d628e7faea16d66cd289cabe5cd5909f9fe3024e4c359c2fa27c7f825d9b5fd472e613651d5f13108b08b5fd6d1772e657c915051308d11621c21c2acff2043fca9889abe2aebb89b27ccd32cc5)
(k 9 16 0x18b2f26145dd7d04d99e336de8a99d62ae61a8633634666d430cf5cd7b0d51862febc9430b328667abe2ee58c5dc5cd63314a18bb865ac61532fe65a26afa82057ccb66d591d69f857cd10ad8d4abe5e99e2a63525655f32c564a998a2ce56428c564c52f4c30afab617aa98674c317333d4317709f32c5dcc30cb54cc5335390bd0bd0a19fe51ca99752cc6e8c10ba9432f455c57cac9572a624ca52ccd11390a3081334ff15f166a3953314eb0644d15d4182315472ce6ab321aab88a91ba3b86e83885dc4f98a6894621c23c27c9b334bd1392ea286ab9260bd3358130c6f82d531186186186a085e85e986a18a1aae0c530ca097328d750c117a2ae6a975272ac8bb9530a350c0cea18af9592a6598a347c31aaf936046a8e50cb3136ab8af89b2f4cd33c1463fc55c5055344c2a6568bd2be55d3121423e58cab90e146619310ababe2aea9a265a84e42cc56aea428a993f11f5d5855643fc17566cc0a26a3866d1354c21cc313f30644ca9abeb38b38a38ab0baa8e4f853aa6898a38bcabe2eaa09866a82ad391361862ac51c9f93327cd52ea139234b533428217abe8b9916518cd9732be5045f45d55f51cb195721c13ea9855d4757c64cb1a828985d5132be12e302af9863367f8302a390e55d7d59c4e419951c9f2a6cd8a9ae628e11a9f86189f4e55f334c532d6d)))
(br 166
(br 106
(k 9 14 0x57455c9f2f618f51d690c8b065a4698aeae6558688499435cc55c5257b17b5ccb30bd34ccf02bc59cbd5a4870b3aea28e59d6930e5f8baaae06355d57d9d15d31a6795f1b3634caaf667d4917b2da2f662d5f32259d5756419eac85a55917555c875dcc30af8af8a1524525591590bd5d55718759cc358c27c58cb5b1e19e19d2455d57c21433c628ab986af8a99de2b25ac509a609632ab584299e18f58cabaa64d97e0d59860de24cd318a5face1b105918f2f42f4d1ae652575244ae8cfa6634a31e57d750bd644b3aae438558ab99e7ba62055b1e2bd690af5ec5ecdf14909155c274cf95715709f19c8d05898d2448b32c2442f4c32ec31aa49beaf85e8bf0ab93e6184f8af2ac27ca10bd17637d5f0df2cc54c619164d809127d5f156658618b4a8e578579be62828e63cbd2be438ab34d1316b0c8b4aab8abb1a33a5cc4ccaf8c356436857ccb51dad1a5061aaec88a38c356445d7530e18f362c89750bf19d33c77b1a0cf5d56d1916956b2f41922f689af20ef55c33cb5af6ba8c7863d172d6ba8cdaf66542ad795b45d4b6b0e32a17b57d596354906795e0cf2cc55abe32c2b2c6856caf0a133d7734c5acef0ab0ab5649b04d9775ad87574cd)
(br 110
(k 7 12 0x30232c2fc66b2a7f8518cd33c604c307f9672fc28ccf17b0eb57c28cab936149335432ce6194a116578bf14215e5e82fd6d204c318117a52865865ace30c2f4bf0a928cff0c32c41865f99e30257451c30d5d22c30c5f8ff15733c81334c5)
(k 9 16 0x1421662f62f62bec691a67828da519e77a9217d2daa490214623c5086197734aa197a0af50c28cef3442ac5391715f156678519864d81532fcbd19269828d170ff27c1dc5197a54c54cc93bc0812bc5e9af17e69869850aaeaf98614657c558ef2d6286bc8a48bd0af14e5e48534cae99e0eb1f434c6455345c5ac3e94915f5e4ae99e2922f4102af99e294c326d750af22e324558cf13622e23432cff0d31491a65399e1a62ae678ab26c850ff0b593e4282b48515e64842962778166bda923444d83362a6c38d623d491a22bcef29595010a26cbf0ab2bd3134c26caf84f9be0d111aac89f2bc2be658579a68983f814cbd15e438af9265f4eb32419a504539d62ce13e2ea8997a1692ce4997e1662fc8509f2262fc6695e6885cd5d32c25c61ca109f32cdf3fc3246987599619222e6995e1de668bd2c456c51c5d4d58693ac5d55b57c55861c5b4bf08f2da162579a6d597a17d2fc23cd32b215b2eebd95e2be59c56d775742ce5f85f9a62bd690b4ab237c6694219a564bb96732d9d0af08f0bd97a5f8bd95e6981b4ad8ba95f2fd851a4614a5284295870ee2ea589be0971beaf9960da574cd6042b65f98715e57c56ca38e09793566755f19b2bd7b15917d5b4af97727c57ccb55cc31812fa146244ff2622fab187f90a55c2e67f8af9571465cd311575e4136c78c795b68cbb8adababe8988518ab63c8b5d433e36850aea588c2824cc30c32f458cb995e4586958b19f614bd8c5ad217b615731752f6bc94217745cc2afa116214d10afb02142ab97d0af5cd5d56467c5d4a3036b025d4a10a3574578ad9952c65e46945e5751865aca12ba0b316c2048515d28caf5ec13e5edc155ccd33cc5)))
(k 8 15 0x14733c334ab02ad6732c668898a32f43045e92a13617a5497e1561566594127e628668a30bd18a7499e7f8508a3ace17a17a578a1133272ce98a0a10ea2f5476040e25e96d18a5a82d54755c3a54930c30c17e65857c9130e2daabb422ee2eeab8c1a3e49844c935cc2da89ad69885b5572e619d5b56956418733461b0e30ebaa62306b18b78df34689ad6175226b5b362da16360cb6ad612689abe0b5af63063a4674cd57d311832c6ca99217f5ac614cd9831a508d6157b0b199b234675836342f660cc35fd5f0af2be17b634d19860c3635632e667ab2a48ba855895077a66748ba97e2a67b8b599360d312c62be5ac196c68afb0e2bc930b9ad6bf8af96b5dd135041a657c57c5acac9564d8afb06988cd4fc5a45ec59d6d2ee2be2f6748bf2eaab98618a2de5a4ab9a62aeafa260cb5b45b55f2ee34647c33d7734ccd51cd5)))))
(br 110
(br 180
(br 162
(br 179
(k 8 14 0x3421930d117b5f4af23e55aee06996d17e7c85a9c2558559bec781c2ae86985a9932bcd15dc1b94cc6995e2da5ab1e5b82dc38ac09c212e6aa66068952708b56543365f8cb1aaae8df51c3d4658b706a9be2ec4995e2fc63c1c4930de7c81c4932c41bcd50499f25b8c098f2acaf0c783789363dc116a7c8a39aa5785797e28e6f90e69a2e05f9c258c37e7ab3e44cd10fa45cdb0b88dfafa604af33612e0bf38a69b02a38a3a3e23ea985f87c8bd916a3822d472245ec6f0b6a3e408a3aa66f8ae8df97647c6059f1815fd7730c3448b95d0439525b4a19b60932d4bf17d23a12628d7731c604638be96a18aae98637e66c22c658a19565898f37cff)
(k 9 19 0x18f56c2bd6b0d318130c30d1f51c47d63034ccf3847fae61be30c15e61aee2c68b85d8df15b34ccf06595216ac99391be7f86985b4d360431421c6196d34cdf51cb105bae651ca998b0ff1862dca9a3e3264e45b98634c9715e2ec6f83fcd116e2844093a1c5284b296a0e11fe534678d6548ce9c518f5342d56509d6551f0930cf2dc7fa86588548b716a2722d4c317633c1c25ed1f16e5f92a0e163c654604e151c50c2d4a133c31c284a1986286594b53fca36441812b4608d551cbf9873161c519e5fc9f942cd8b1aee1c134ab2850b02b58b5828e8b9a63fc2a45a8bb33c16269867ac66f942c78b186f8d363daf08baee61d434f41b319b5957f3fc063956629fe30c5eccf17f6bc694bdb3e1fe33a678df65c18e508bf2dd6b064caf2dc50416e429390932a45096a2b66f86f86f95216e5aad6678508c509b37cff63c37c37ccf54c33aad9811810d33d56b0bf19ec78658f91aa33c61afea3a2609b51ca182ba6aaee1aac78bf23e5b81335dcc795e2fc8f96e5585582d42ed6b28e5796e1aa2eca109d16ab69433e412a344b716b16b2dca998e16a5f9c22a628e1421f56b1e4142574b71c25a94333cf70c2ad661c5ad8f16b4fc34a9f99f14163d730c10c738461870ac6bf8c78bf06457366d3f0c799f34ccbad6c580c144c61afe2fec999f19e2fd4730e5cc61c3857f17e67d6b054ad619ea9b1e1a61a6152c78c7ada2dd734fd9d13f053afe14eb9a822c6c3853aba14e3856b0851522ec608fa2fe6198a0aeb2ea98c79535cc5fd4747c1a29f98750cdb))
(br 96
(k 7 11 0x1810c2b02758758ff0c3062a8e7fb02ae89e82b6c198636ceb14318b17ec085758136cff5943146d8b513d3542d451d671aa4f4c35b417e59d5f27a55ca981eed297a22c6d8bd6147506f956428950df3554713d316b28a38df3151d)
(br 156
(k 8 12 0x3fd5d018645c9506449530cf917ad2a9ac08a18850851f42c4c50df1b4b10638da508618eb2541863698a22e42b022d5650cb23e44c2ba6d9d60bd1f22c4b530c312aeb0ab684a8c796a10a2742a45dd331632be61b4aa681865a8c1ae66758b113314624cd95f1732d56d0ce9736957757422e4a830c5e98e3682c6a0b0618e898db214314bbaba16360c5dd3d1870cf58c3157744cb506d9d627a678bf05fb06578f715f34d8b594e117729a1432b6618b3abe2cea99262be54d8f1530b7a8654c2b55f13a6182154d344db0c315b0a15dc30d6705aaca59d430619b6af98e14330c23455ace6f9fe0b6ab65dd3d2b6b295f2a65a8c293a17a548af94e1522d4d12dcf5)
(br 84
(k 9 15 0x89860c55cdb3ac6787595eca875aee1472be33651cdb3ad810bd5b460c6d8628b551c226caa827f8be8bd14128e316b698161451cbbb4a12a51c13f31c851f412ab993f62c51d670b3aae5ab2a70827e638bf2ce708df033cf92ce8995e18e7f85f9431433242dcdb0dfb22c59d61b60f96545099e11f31c55d7734a26cc733c5f8679a517e698558b717731caf3842fc648ca97d1426d8d28caaba5b9d64a86d832d953fc1b6759675b45782ecf92ce8998aa6830ab394305e8956942d585284e10bd0ff50c615675b41d6384956053d050513146226c28ca87d185504db6742bec293d1835358b09e99d504a11951be4f4a6b4a0ab37d670714a11db6754119d10ab584282bd472ae54c9f94d674c596765495050b4a4fc9e8b098b654655672d45ac1cc214cb50432ca39be19e2ac499732d4ab8a08df54c51c7f8ab0b559c51cdb4fc1bf6542fda529ca088b1be59d4d3151d0bb8588cfaceaf83e45e95a1a21626f9176256d02dd895f457d1736c36da50ff11636d9d0df1fecaa8611a11a6886f8539b61d65b8cb1a6be8659671ee36cbd0b3ada0d316eb6b3aca83e4b56142d46f8d3475470b119536c33a588a39b659c5ba3a9f86d8284b397aa38698468bd2855b1b116232434a3fcb514345cbd1c445dc51c516a42a7a0ff2d63e87f91623e538644c745c1472bc7fa6614e06929cff61c4f457cbb45c36c17c5792a68baa0ff06f3844998e07d31cb71b60fa6586d9a61563246d97616e16e2ecc91b66890a162214df534f5)
(br 78
(k 9 13 0x17637c348c91ad3847c80a130ceb061a267c92a12a18a12a55a6634415e4a91f30ce10811f2b6b4a15e186b686197637cd51131c20c32bcc334a16e639c212e0e147cc33ac950e11fe5784096e1b65f9d61773fc47ce12ce6390a1865d86a9be0d28bb186d68df2041c45d9f23027098aca889833a5b9d616e314db6540db3145b9d6c08a383a9d6b686588d5b45ab2a325472826245ab0a29a4fcb70898c1a3e5cc81192629fe0c530a0db47d955045dcb68c497747c36cb3913675472ae38a65451cc56042f6caa9a618bb84a84aace5b42bc59c951feceb2a13f59c62ca394254c62ccea82c285b8ff0db3ac3aca318612a5798a30a44c2bcf70bb9672bc9f98e6a81843c9262ce578bb9425a9c2ae8354316698b563ce11670d5117614cb5b41c2d28254e13555705f8af30c28ed6b0ac0a7a0b70d51a6b386da3ea3859d4757c23ea3aae266266b3aa60f935ab38f70f92c41c2619b60ff67c7b8589b62d4d150c3dc1647c96d59c344db0d11621767c8e217636cad08b6746746755f2541be588588cb0d289268b3a1be3886995aa3afa0c334abe9890d571437c56ca116a28e59c9506916235451c9550dad0709c16246d4f4f5)
(k 8 14 0x282162c99c21d61b35dcb79c2a182daa094744c75862c62a262fc5b5673fc5cc31621d735043147158b59433c5faa655c18944d570bd5dccaa8e70aba31e55c6a8c30bd1aab38aba8617a2865bd650a169417759c5097a2d6285655742fc59c6163ce14f42c2b196d0c531aaf8d28934fc31460d3f2cead862b4a644a112e37c65463c9708118ad28b39be6585097aa38e28326b1a82ca9a50b6a82adae62beb285bc62a8e28e1f289b4a59d570df54c2b6d28354a163cab87095b594b3a7a8e834cf90b7a7a4fc254509f25b81e4ad30c0de1ccc305b8c310e1cc9511d214d318e70850c710ff16e59d3d1470b6a864b850a7a27a5db125e815f5f47fa8632a9f8e20df2b69e861aae54c0ff28eb79861566f82556f2dc37cbb50d892c4f5))))))
(br 175
(br 156
(k 9 15 0x28618e1867594a28633416a6686698ec3831c61a866d9ea1433d5a50c33141732d58b2ee58c1263fc6197eb68284db16e16a62ce12ee58c2f4c331436ccd574be852870830659ce124ca50a530cc719a0a936c668498bd23e284953ac5742ba759c21d6b1875ada0f261854cc7173574cd3145ec6385d8852542a65486390a6d8bd86fb0218ec399a0fe3ac59cbb06896e36ccd0528f2334c7634f55345fc63ccb98758c634cc95d30ebb85a8c69265ed8b07f98b0ff1c2b18f51875b4b507a9a630d7b0574e124c668668c33fcc70d88df3fc574933ac3ac3ad5d17f6c4db6ec47c16a708eb0eb30d8b0931d60ae98d6a4c33fc63431c851d66398e498499a6126618ad97e5a9c21be30d813a46a4142bfac61d63858b14130eb69b630e7a867463d430b562cb719e14330c508a1b661a730d633fc6357d1171866d99ad68334c318237c2fc19c19cff12e3d4b19861865d85087737cb50e11c12fe7f8c3ada33a61c2ba7f9d230e66aee58cc70df15b16a2b663986bd842836c8563418e2f44a986d882f4c32d46f8c5aba75b06063aee708c38df16a7a8c3ada1a65ed8b02ad7b60c1426198e3065a8618df50cff59d65)
(k 9 16 0x19e37c294c70c745d6528e0df5953f0b7157286568b11525945953f5b41431d28eb4a5b5490a103849530ca198e1865b8950fa61936638a116218e549ea14331cc509528622ebdaca14a0b13d5c11c136ca98cf0679f2254c5187595570a489530c12e6195361ceb5341b10cba2e59cc71d637d4359430a9f8a1aca55ca9ada16b5b5470e934aa4982066a3aa498514307aac62dea48a730231c5ba860bb50d6345c362b19812f66f8ceb0e302525530d9b0e9f99ab2850cf514331c2ae7ab3a185214335651da354c11492ca2869f96ab6b3205a8d5286b68c087fa2e2da9f8a19beb2861835463c9560c5f8186b192a74a3a1bec08c3adaa49821171d2528b72c215a2faa49ea31e362d28f51be23e14a74ac61811be58db11ab45d432ae28614a6faa62da1fe6fa7eb2861c8b90a60430c362b296e1652dd870b711ab582d68f9867088f9a23025092a1fe284558b11b618e5b9ea352061b3e7258722ea48d291f344525812954d3358d16d1822da5a8648b2b020bd16ec096d2fc2a6b68c2b0218a5cca998569cb29b61421b64e8b53a4eb0c51820a0ae66384e9d62fa549b627e182d49d21d25a8b98c716ab38b396d16d524b287596504998a63b02c19fe03fcc70c75dc951aa558c50639b659cc30a6ace34cb7054c952dceb03a5415cc0ff504e930659d6517354cab834d5751c3a5492d45242844a8bf0c759d850bf2ce5a9527085497b0c5152758c08cb51cb28b518b12636c18962cb696a53460986ab833ac29d6a9818a75996024ccf1a67096d2d418a548b53ac32cbb5cc3326c4e15954144c352b982858b0ab33a66cbbae66281d6d4ae6b28708c319e1b6b2b020c305bb52b2ac6604b6a922eea98b2a7e16e5a8d4855d131a91d2674cc986628619712d5473355d))
(br 185
(br 162
(br 127
(k 8 15 0xcb0a347c58d43644314658a144c21424d1f2fc748ae97b1b12ba65ace09365ca18769462ce3849d2ac59d430e128ce9093146658126ed96b37eb3b3e64410ab3832eb896b59c3d4b5afa5496d0cb97b6fcb88bbb4aaeb362fa2faae858d930e9574e115d2dc7256d050a266445b4a31b6366b1952a0864d6b14e0793155d11319359c384e92d56531c34458ca196518a344589b615b6748f97e15e5740b29c24996a638bf3a4eb0cf1772ac59cb70e10a33a4385672da50c74967594be9b12da628569525a82d4ab61c156579430ab191534a90bf196468358cb2dcd10db2b665c0b544ccf95667ad6056d772ac5298e18a5f8b703d98e51a661630a95359f16e0db534c511f286c894e66858d7d11363c5c456d8f67c67d6b19f5dc5dc55831ecb952314db17e1526597b59c59cae96b594c1)
(k 9 18 0x44c10e3a4d367c3843ae749a65783e4709972bd670af3dc6440fe274e13a4b58d53a467cd33222d635432eb59a6295670d30e12fa34ce956c5acbb16732caf0709672bcf70d347d770d31671cf19a126429930694f92156b16b1f2549a62d65d95e3dd8f06389999a7097e04a8d13dc4ccb1856dbf6442ec49ad657aee3160dbb2e18e2ec604d3356bbb7e1a62d6654aeaee2d6dfb5e57869a3e2fd670f70e78ce9a2b38ca933644c995e19932612618cf71e736e64d132bc44cbf5ad8f2dc18a1a67497e1c21c25fb2259c18e708709a68f85b9670eb2fc8986cd876458f54c15263d411da1c28f8548d167455d8b17731ea184099a15d34c5042156b2bc384699462ec116b599a1a63b5913a42ec518d79260a6ad6d2b1e0932bc63d8b06695628ce916b08550424cb5284e12f633a5fc6758f18f2ee62c7d5b40df90abb8bb345433dc34c3a4931a52daa1876ab60bd94634c66ab6c7863c5d9a71da3d85b4bb6cc3145385a943152c7926b180c76548515e34a5a8d295233469aaecd8cb8ce8a95b45b4d30b53343dcd15ad9f05aad618ab68b195232e5b553024caf0b528cb71393142b6429a61852d4508a095e54828cb533456cb68d32ed8f44ccf03162fce15743b447c3225494e7588f9a21da6558b0c51da2fc870e10e13acc5abaabb362feb189f91319530ec8aca32a59418e76868a3e5759b0439a65face0c533a38474afe0e92fc55c3857f645bf17f33c30218e54b6610e66a3e59d5316719567c1fc674a911310e62afe16e18aca8698c73842ed7f4fc5fc89869b3e67ad62822ca33e595415b41ee2a46699eb185f9910a944d5306990e1a6898534d367c7bad623e65d6763cdb))
(br 156
(k 8 13 0x62ada4fc3845791716d31c679c2b28cd50c5941b6226679b35954158c5943ac44d652dc65c7096d33d5b16322622636ccdada17d2fe7083dce12dc1ee5b97d2bd7702ee709a52dc36d6d60ceb0b719e66aba19718f366b28ae99e8998154c314b69650c718eb29a50d4acec2863b3ebb87b99e54c28cc699f18e604b19b6708c785954118a33e634bdb1e0a318e634b719aae99e59d1315d0b2a7e16e58d8f36cbb9533ad4d08faee31e6d857859d8936c36ccd0f90cd30abb8c6b065ba9a0db61d6516554cf5)
(k 9 17 0x2d6c2a92014ea1b2aa4a3a2a62a6b58b5a6633c61c2ad771332dc3fc5bad611f5acdb19ed28a996b3d42bc5b8b5a7e2d66d84ccc50a750cff0950b73e51f16b2ee55ccf6543fc1567fb2267c5f86999e8ba9a6688f89f9433140d316e7aad63143fd3314329a8b99ab6850d1d0a18ad9536756d0e947423e5bc9f98f17b45d430b522e5ad492a6b299acc850c3fca1aca54c36c758b29fe604b6a926083445a96d50ca983a43a59516a8e96d52460c3fcb5a7e58c31cc788b1b61b68ba8654d650ab22e50c29c8b9b618317e2c67f9a21833453f0bb92a99899a2e15e4fd6b0d147cb70b58ab0b72ee45d673e44fcdb34c1562dc254d10955ada50db1672fc2acb595e181254ff09514a8fb2a594e10d2ad609562c8f943654366b1aca67a9a66b1a19e19e0cab2e5a8a9505130b70db335630c58c516aa086d99ab68d38a6b2e5b435e62c27ecab2e5b9811411dab6b06146bb8a6aa6758c19650952ca668b2a7e1522ca152bb99a4fcc52920cb31c504b506d8c73146096516ad49811950810eb1965b85599ea69490cf234cd089983654b38b515b29266952cb836d410db62c6293f5b430e19ab3a9a292b299b5ecff04a9957141562bccd1c9274c08ccac6748749aa2840a330e669fe0d12bc2542845acd52bcc70af31409531cff2a432c2146295610a518af3357705184a952b397e0c744c28ccd33d4d06da9aab84989518a2fc2fd8b0c5316c1845d633a4664a104ab3a3fcc715e748ce96e0b734d8b057b623a5850b73541262ac7f9d2284b50eb18e6293a0c572435ac596ab68da96d0c7033c6db9242b3a62c5ab2a142255852a54116d31618e0b69d6c1a82594db19b306594ff0ff0db62cb6ad69f8bb8654d68febf85dccd534b785a94d2fd533855d)))
(br 160
(k 9 16 0x1aa1896c5c56a434c6386398a708314a49aa47d6d11f16d6a47082bce10ff226385a96c5850cea261d63fd890eb34c6b462c8f8c57256d0639d23145fc658638f70c73a4af674e165452447c6247d2dc6982fd1f292b681c47d2da628c389518a156d8831cff0ff2ee58db13a42ee7496d09308730d8b0710ab5ac5baca5e8b1a92392509c25a84f4ff0ce96e3fd6d0ce99630a5e8a116d17a62a2612a2925a98531618b033d770c95fdc965485674e12a4070afe5dd5d2e2e4869aca15a7246286d99147d6d08f9ee16e67464ca9a3eb68578a515a708c22e2594bb8c78c5acab5831565191385636645dc15e748d35f4315632e204ab622ee699d2071132d898a2d63a58b0beb82c8aca0ae96e1eec29422ca62996322316e4ada322322b695315b5dcb88adaca15365c69aba8f96a2a60ff1eebb8748db19d3857f19b3425dd6d5743a46743fc709d2be96d05ddc95b59f0e12da5dd9156c33a16d63d9f18f44c2bace9ee57ad618a5b5632742ee29a67c5b51317ead95d674574b188b97ec58c50c8a9a5c4c28c8b3a2c66d94202dd63644a11130ff15633d6d3146d996070afa33e64d6d56cae8c8aa68f952a28b185498a17a5a88f85dda91d658c36d6d0a318e274578b5384c50c31fe384898b7b1617a47d7707faeeceb0aae85dcc518713f051ab68f98b5b4a983fd77575850c558d4d05f858c9531c18e4a9467086f8bb058986758c75b42c458d1331431a52858c75b062c689ada18624c638ab5dc7f9d217eb186397731e8988b8b198630e5bb0617e679c25a858ccf1b630658c58c2dd871635dcc71432eec68558b196e33cb53842ee5fd1316a2c65b8b19132bc58ca303855b2d4bf3fc3fc4fcb79b67590ab282bcaeaee19f2eeb68b6b0e0e931e67d77614bfab61fe63d650d4aca5b4c883156d5f56351539)
(br 195
(br 156
(k 8 15 0x3154d1635f43858515331e58c5dc61ab6a295d09f8a997e44c56ca68bbb0a514ff17f06396e7f986c09260638d3694c28638bf2d4e10cea9a5741635dcc76142fcb53fc5743fc5f96a2a6c294d30cbd05b94a1561633e4b73342fc5b89f99a6d8698db44c0b5294514a137c1a6a2849ac65f96f30c0a554cbf0c72dc45c2d55334c2c6ae9b62de08b2d4518cd2fcc338436c59c2f5132c6638c306390a518df15b28a6082da558b731c59c5f8b71465e8c32d45143a4b396a0b756cb18c1ace639260cd5ec2265a9c22dca13fd650b28e128a6d85755b2ca5dc5dd4d28a618ad85956317e2d4930bf28c6d8c33fd1f15b0c359c56c3fc6face47d5b60ccd8adb1e18ebbada17f31d5330a0c35dc2ce6faa6a28c5861af62b6bb87f88f98636d630518c73fccd98359ca9a9a0a530c14a2acb50c737c37c2849b30cff0c354c2de54cd336c2ce5bc9f9532d4b7594f5)
(br 162
(k 9 14 0x898b7176668b73845ba7a16eb398f34c34ccf9be16e156a484f48996e4997e2ce1422ce7a85d8ee6f869849aba13ac08cd1be5f986b58618384c09265f87086f0a92fcab03dcf52cad9819ab2b2e619be2ca59c6296e16518a24cb397e2ad8f54c18a0fe2a6398604e124c6689b34c16a499865f81acab1a62ec2ac1424d9a62ecb10b130c5f828655b2e56c52826c7730ccd37d171671822c6176b5862aa63f81bcc73845ac2ec5bac659c24ca9b021d2a48698eb29c8b8c3314708274d3152695bf55cbf0cda8664c55db30b3853a7a69ad69f82fdab0bf24c5d8f763c75c30d6d2e269ca196731e8f9b606699129c7ba3ebb82925085baca63c31ce903e5b1594c505f96230d1f58c58cc8aee27a3025dc24c2ad13594c71be292126b291f2fc3a444cb709b16e508b298a18a8f97730d5b031d650c716e50a262fc67ce908d1ea284c311336c2266388996e36c5f8c34f56b0499130c5594c71be2fc44cc996e32e518b68604932dcc31131ab30d7b59cff)
(k 9 16 0x2aeb693d11d11d4fc60cff0b730c26c75aa6b28584ada3a54c226b59672c61d63a5532ee9e8759b127eb2b0a16e58436c7fada0db5b54304a8a519550c654b7474b6a921f218ab696111f32ab187faee32ab586d91755c6ad650df54c2ca9f8ff16e2ee3fcc30852fca353450c186abb2a18b2ce4aaca1627a8ab9652953d3344743fccd06d99a19a3fd3f5b4474618c088b8ff16e54c34ce95947a99a19aaba7a18547433a16e3fd7b5943a4b2b2a32a5957d0e94f42d6b2ada2da7a99aa4b320bb9864fd6d0c797a0c3695574f42dc2ded298516e8e8b19fe1aab6a9204db061362dd6352460d6d2ae54d6516102951d58c584b1b2aa48f517722e14a14a8f9861c258cdb055af67f858cf516b4fcb753411a7a9495b458c5853f0b798636c5ba9229aab953594cd63447c2f4ff0708e95acc31b61425bac61aa47d6d0cd0c196b6546b563254c29fea48c498519530aa6b0223ebb83342d4e11d6163334ff524c0aca2d62d6a69172eeab87099505bb326682ca758b71fe14261ade59dab0eb1630b7284c31fea48385172d65dd570c4b2a1c2625656053d0559a636c668eb0b69813ad831810b3926c485a875b02b28c188d28cff4fc16a44cb1aca2feab8624bf29a37d8154d5d)))
(br 162
(br 105
(k 8 16 0x5dc2dd5b13d5ac30cb595d51c2ee708bb8b59f25b8ce98151c3365ecab45c2748310e668732722ecc359caf00e9334af30cc8a8e15e8b8db55c2baa3845c3a42bd3d30d575acbb82d65b8705812f68b87caee5785745aa8e0e2bb84ea2e708498e4824cf513ac08a399a2d650cbb17e57986b3b5e09345c5b82ee55a661566887c88e9a22644e4b52dc04cb16b39f22cebb8b3aca8b95e36d8f03e4931670a95acab08712626455a2e22e5dc29aa388bada5dc51c53ad6668730932ecc32bc5245ad570c50f96756d0439f2087334549c224c6dace5fb3e2d6156b38438e951c59cb114716b28e7c8a39022d63b9866f81a25786899f2ad770ad9572ce574c351c2d4618344cd12e575472dc30cab96d2ba594db47c2ecad861ad610221c19d6b157534534aba2e1125399a4e45b4b58a72a433455ca92725a834abb9d2ae8594aeaf61022a55b0a90813356b37ccf)
(br 161
(k 7 13 0x724c0b1e18e33cc88f50b547da35dc334bba2e0af45d8f09eb1e6faca0db19e3e58f2ca6bc63d1f11f0bb186d7aeeb182acf50618d89ea594c70618c73d4df3fc2ac7f8db63c1865586fa2e66c6544e4c33fc3fd8f2bd671af0c766c3448b95e0a9694cf0cf63d57)
(k 9 16 0x2ae5fc67c63d7f58c1393e57f59430c2fc604c33a455cc7a262264bab613d5dc614adb1e31e5dd9d1810cf63cb2b162b68f83166197755c19eabad623e63c47cc7b52b18b198b0c7b16d4aca2ee5ad9d08fac62c6bf9772d6c286187f9a731e5dce917f2ae63d1356cc56940cd56cb59561fe58863ace19631cb39261266d8ad96728c56c5199e2ee2ee15eb595766c1392bc37d1366d6702bc9999a2ce54b822ee574b2946558a38618df59c7f87f9b64b98a2b6266bb82ad772d67f8a3b5e16b1fe898cea66b3819644caf59cadb1e14628e8999e2ce8f96ecb80cf2845f91f33453463ce0b3a47c47d936442d45f86698674ab618e6042bc7315218e29a4ccaf19e2fccd5ac18e2d447c4184397e669862a5570af18f4cc2bc15e6698628dc30c30af09d4cc30cbf14666b82b385245ddc133468cf706bd570cd94970d7f30c605770af64ce905f8b29812bcc359d5d17733e17ebf8534a916714d2fccd272c785898f0c35dd1f0c88f93fc2bc47cb75dc31c668b533c61b5eb19c22ca302a382acdf0ab3fc898bf322ad957067caf19f605472ca5fc3d4b2ac622e30d5762c30ccf98b19d4ccc9aee2b632c3e451cbf9865785faae33ebb8d5957302cd89c8ccb3ab298a3365ac6f8386b5b3e2d67f8bf1be6188bac60bf2fe37cc32ee99ace1a319e5a8a38ad96368cc30a915736cb39da8fada2666bcb591f0af031c7b95e99aee5582ad331332dc2bca351c2fc2fccb0cd37d170cf95628c5dc6558f58cb38b399b44cff05f9af58c8999e2ae16367c314bf2d667cc298b33a334c8a6656d770418a317e668972baa395e17717759d336bc2d6b395b02356767d4737c15e37d9b0668c12344a8a32ac19a5598a25c59cbf1d27f83c85595b2c655c5f99a2d4cf30d7b)))
(k 9 23 0x362b7a7a4a853561286284b6834d4d28623aa48ad88f9572d6a68a1ac27093d05259d07d2dc559f230caf0f962ca18709422b65ad1f535a5056cf92c2a6943314951a528e5249e8748a126c116a69c229a6296d1712c229aa48f950ca505887c912b683e5430449f25b8d3534535493d4cd0950da334182c78b382f4c15bc34ccf0ab47cc30c137d435942c24f42b4f50ca8ab5dc156579f216e2c4286bb9927aa9a2c21be2c54d294cd14715b0cf5b45b54314d19eb099a6295217714352423e7c8691c262828c5acb72bc5f8b5a3e11f3e47098a4aa9a1436942a4a54f42da569ea4e83b4c116a1671170cf294e9334548b54f46749e8b51820972ae0a368c5bdb12ac4a8bb8df6742f655a2e1172bcc13356550c17b0d4ade7f96d594ca8f5335496642d44f44f4b50f50cf2d61868b8db4f4cd55c13d2d43fcb7875b1e2dec088b9beb29822c25244f463d612542cecd86db1e1822ac8b117255651490b0ae29e8a4aca2cacc94a3d4cd50c58447d7711f1915dd630e119e12a69aae17b25452acea6b1a3522ce62862aae1a618ad4a3e38459c5dcc5aae1973146997747ccd0c52a42ae5dcc50c565d810335571af3162f5a969432c1e4cc8a955c32cbb9826281527598a3351f0758a90e93345dcc1315811332f60c56a4c599523e758e16154703fd1f0e12f6748a9654152cab0aa480fa7f8619772c23a5950c32ae898b099aa38a3816f2f4254bf18b2bdab05fa262de2bc5f9d2aba8e619c25a96557415ec78c098f5dc31c8f87f91f30cc7862d8f13d0bb19ac7aee8b82ac30cd368d6f0ff0ff19ec796f37d650ccada67c3566c5656056709e9fe1beb28b2a2e2ca618c799eb1862831c89b3eb385dcc596d59d7b02558b35e12a8f96d69463cb391f61463c63cbbb0a62ac6a686ad6757539)))))))
(br 160
(br 162
(br 118
(k 7 14 0x29a54c5345aac65499e2c65d8d50db17932eba98a19e0c53a4c715225c4e45b5751c23a46a8384ff31cb516d32e59ada166ba88998a678539aa5a8eb07f9d26390a2da16d2ec9716331cdb06d98a0c51c2678b72d42d66ccdb2eca15cc2ec2ea4b8bb142518b995344c0b9afeae8c7ac68986295318f2a6b6aea5a837d5318f58cdb32c0c73a55b0629d2a9828d6d5d40732ad5336d1f)
(br 142
(k 7 11 0x58cd516a0e90953848516a69836cd33141c2699522ec18a2d670ad21a61c2a3b1e57464470ac61793222fce10c531e2d65dcd33a55b2bc3a412e284db3ac33c5782ccf7574644b53262a4e1057aba3ac4bad663cbb8a11d21d26797618a549de2ba31e508778db5ac67d7715d54c384b718f33cd35cc19361553077aa6ba9711691c25c57f17f32e5dd5d0bfaa6b98628e158c2fc2859156ccb)
(k 9 15 0x20cc38a391f0cf3dc5d95d2fc28e4288f8af37cc99561532fc7b92e1962bcf90bf16b5942ea63cdb47d530af5ac5b5652b66f95d1530ce95e5cd5d2ca749a62b65ac15ecfada33a19ec7a261962ac678cead6196a391f3dc8d0c396b0af0af5ad9717751c5b42bc971762ee5b4a396b6958f0972ba8f9ee5b8b18469a62745a85b85098e1472bcbf0f71851a2b696a2da6990a18e15a5b4b164c0b5b3aa395e28e56ca9850ac6c78c8aca6f8664a10bf050ad657b3a1851c96756b28e74aba708ba9331ee172244d317f18e2a6699961a65dc48aca22e34caf14d2da2ee638284f75744b8d35ccef17f075ab61a6b2b1e51ca98428eb58c3bc574e115d54c67ae614245c18b51d1f2ca619be29a2c62fa5a9c21426f828ead9be1beb59a60ef1c2b587f8af0b5384618a39bead8c7ac65fb3e18737c30eb5aca07f8a696d33d6b2a66fb1e5cc7ca262a651c326b69fe2dc54c65c870755b42a651cc314a1866a92e10e33cd314d0975b465d7d0dcada5a8cc942588a39532fcdf153037d8f54cbb9962a62a6c7ae62d6b29deba8bf98759465d8f58c5fd530c351c1a958cbf90a47cbf0428ef2ec2145fcc792e75ae610a2e663ca392e10a2fcbb0bf31c7916505cad64291f18e558b698727e0b93e4beae62a68f9a632661c5a58f6145d5792fea985dad615347d5d1872fe4fd650cf8b59b361ccba9a5f43ad5d0a69763ac531392657307f97961c2ed8f18f5cccbac6509b609d5cc0971a63c8b55f413a63c25c795f412e34d7d674af09c8e12741933fc9d6b464d7d5cc5f57956c19ebe85a95eb181b65d8b55f5650a3b2a1933fc17ece9aa33c65cdb5cc66cb59770d8a8e5cd1f5f418e7088b2bc17f3fcb5b5216a5f5b15955d3a4c5)))
(br 156
(k 7 11 0x2b631eb1856ccf44cdf1de0a12c66d97d0cf0ab67c57cdb16530a2ad830db2fcc718317e579c20c32eaaf89f85e5a957cc79b607f36cb73ac3ac575631831fe558aeafa314c58b72be758c31fe2ad750558bf9d62eccb19e17518a5594614a0c517a7592e6dada23e1c2b985bcc3322b6818628d6d33c33cbd028d6d1723f88f9362dc2e4c532d752d4ed)
(br 174
(br 90
(k 9 13 0xc318ec19c233c2ee5fd1332c15f314cb0e4996b6aea0e261426c27cafaee639d21852f4a115f715312fa4998a284cf44c0a157c62a26658126708b931ce9067ada57d755cc5b43fc32d6d5d40df3153106953157cc73a51f0e116d1daba8618a3aee2d612634cc70c91da24cc316b3853115f58ce917315658c2a65ba62262b69ee2dac3acabfad62e61c267aee1c230eb5abe1d23dd470ab1ee1eec396e37c76a266a8a38af9963b4384bf02bceb0c53b54744c38476b061892daa39830cb5dc51cb72a67b8af8284cf0c532ced0eb60c5b5750d53dc33c6c462d616b418a678ca9c52145e8d49428985fb0670ae62fa2dca3861d5f2d6898618a11d618e6ab062266f8c38b719e34a624b68b351cf75251d05faa60c19c25b8c31dab781d6bb8c32da186c59c22ee62c3856d34d470e90d33ac3fcb58ad0ab6a45ad6916b3526a8bf96b2ded89c2b282cceb1da2de989961132c66a8a396f0bfadab58b5ac6708e90c915b51ceb5253d)
(k 9 14 0xbf1c234457c709b60ab384c71a623e674df03acbd1a2b68b90b91c24a844ccb1310e93fcc70b99567088f9be2ea75b0a768ba9851662841ee4a8e916d5d4bd06d98332cc51851851d67087098a226142749a62bebaae60709d212a5e83c9921d2d8b0a0db28e34ce11a2325955251d0649d63a47083ac7534c18e0c2699c24a86d8e95d53d11d0df57cb68b70a138415e709131d26985e82ee9e9c21c27bb3a16d2dc708d31b6b9ad205796e7b8e10e934c15e38450b3a6fa6613d08f8894c4e91ee4d87495e16e5dd130ed30c1832aca49735ac0f2b59421424fcaf96e7098e6a8ba8baae60eb5d4898ef0a136c12e47d6d185284ed31418e7692a2263b4778db1c25681d6988ed2266297a0ea146384852c2648d31316142dc429b61855d4a12f44a8c18db3141427683bcc93dc10a7b9c2177614ba9d61da10a6d98ab98342c290a0c7384950eb2f549474262050b12708779a63a97a17a2e45690a2553d2a430c3fceb0a133c5b8b28b7196284db17338457c6d8e116317716b62cd31851755b4eb1313bd3d2f432c778db0598b9b16284953842143849565434c3acbd09732c708b99b63125098a1730d0869a8ed59d636cbd5d51d0898ab04f59d2ac50ad6708284316578b5ade9e9c2142ba9a62ec4c4db18333a1875945b498850a26cead633aa3844c98942262ce9b62628f9be6a810a5999647c1c24297a1893aca11830db2ec950c70c318e5e8ce9560ea6585b49747c1d6c299d2857509f12647c31cdb17a13e226438b70b75d46d9960eb614ce875a3e5cca131418eb9830cc747cd53b491))
(br 180
(k 9 16 0x1762a434cb91de0a118632c6495219230c594db694eb0a113f65432d6d13f244df031cdb12a508ab38430c63cdf0579be709aa15216d2a4eb2f415e709850f714730a594eb06149d184e12f42fc698b29921930ab5bd650d30cf1a6b7b1e13656cc78a12a4e116305997a709aa1853841c234ca163c56c106c793e28e5995e32cdf2d53d02bce125434c3bc709921de18f2bcb99c24a8214bf27a36c7b97ac287086d90ad2819d2626586594275851ceb34c37a758759ee6d97a2e64a8df5d43ac3bc5899622632cd30b98733acdb0648db32cdf3142e25b85097a126306b78ca9522e634a5494212a214b9859ade5789e96d2f4e105097a0a397a4381bcbd24c7f82a4c52c45b99615b2f4b99c20a92be658b318a34a5e973324eb02a57932c32cad0d55b416230ccb314df2d41532beba850a8e5e9532b65bd850cb2d42dcc53ac5e46297f2be6f8d506a97a3061a65e8ad942c29c23261b6b78ba99318a2da67cc1ade16f54d853ac5bcf75cc32417e5e8db0c50cb57cc90c51962d4d33ac179324cb37c1666f8951a636cd50a10bd12a30a509a630a6586995e1427b86996a19234cdf3858f2751d)
(k 9 15 0x16e5b46f8b88bd50cd50c9286758d30b18d8acaa19d21732ee2f543064d1f32c32cbd1b93e56d0c91225b830ccf0c332c0cb5b4c324432c7494a0cb67cb90cb5dc314bf9d61be5b430a528bfada2e42eccf8df63ccb0b95cd1357c28c5dceb0970cb37d1354c37c16d2cc1e57957c5b8b699916d3e4c532c19eb695f04998a5cae6b19da1762dc1432be4a9532da67ae608757c5097932c324324bd04297a69868ae62be34a5b99332ceb05b9aa7b8344cb16d196ea86590a6fa3a0a10a1324eb1b61162c6509be1d6be828cdb3e42d45b45b4b530c57c57c33c5cac63145a99e2ec648db44ca163c1922e4a13ac44cb18649d65e85d963067a26b685a8cfada31c689fe1b675ae67683fccf0ff37c64854cb19433acb69312f53d06f99619628424c953bc5cc658a516a7586f851ae615e75828cb32f236c5e4ef32cd10a10ce93132c25cc30bf31c54c32d5f2842d46585a942699d633c3ac509b61de3ac509ee5e85d85a85aabe678324eb16a18557ccf284ed474a9)))))
(br 105
(br 180
(br 122
(br 90
(k 8 12 0x2d6ba96751c0a96254728e5493916d2158f2be5ace10bbaea2cea99920f95d42f49e98f64c64d670ba96763d5316711d2545eabe4985f4952ee51cf918754c54c4aa3aba8b394628e57d131135ac2d6a3a7a5b82eaafa862ee54d39064d8f59cbe87caa65ad4516712a11e5e91d51c474b597731e57ca2a262ce56c5d42dd8951d3d2ac4f4399673120e254859d6f2b43e42f4a95d409559c438b757ca28baa7a5acbb08708759c9e9be16f2dc5d55f4e4c3)
(k 9 15 0x14e498b3aa6474bb92617527a53a8e29a1a2a995664855828ea68da21c3449359c2353d3841562da438a727a368384df474474a995a29a689b616f51c61d4d1754fc9e8469a25b851851aea5e8b6889a3a315135b4490952ce44cad51c2dab3a8615e47c36c791b68f89515e2a8518db0db2ceaf8af1671b66f8daa68368a194d2b451d1d0db2f47116756c2bc59cdf4f42eecf853591112af8af97a0a3534be8bd47c6faea618cf8564c35dc1d336c30d675f437d750cfafa68abe16f14e9886d9be5d55317506faa6558931865ad3305ad590df63c354b6abe6d86a96e9f86a9950c316ec29591be1a212a618870618d1675590e115a345135f434abc82f2cfa3ebe837c7131e29d8536c266b3861a261f253867d6737c65418630b465e4539b633a33a6d9893456d06197a1861866f9b62dc2f467cc30bd3446f9f209b25cc98df0cf9f242842aee6aaeaa382545acaf15206d1c56f0638e223cbd1aa6181726da8e2a4df4f49d1530214b351cd5051cd531e5782ccd514726cb3274549be29c28cd12ac2ee688d515328e538ac93d5ac9306f8a751c59d5304eaeab5828cd10a929c933e433e4fd6b2a651c2eab394719754c30ee189f9975d56b1971f25ac2ecd52ca51c21d5363cdf1751752a64e94d344db13f08d344b70438db2a4b38b58c08b39bea38a68bb5dd9f06a8568dea38d2975302bb95e2ce1be65d5306d8c092ab3a8e12abba3e61a8a0bd0df12670aa60e163c5e95916729a17aba859ca9b1e68842ab229d770f957cab0534af9f2234d116f14ea996e13d23ebb84f5775bc2f4ac84d93aaf98613a14e5c86f98a14e5682a4ad13a2dea9856abe6182a642a9a274d10af98654cbd36d39))
(br 142
(k 9 14 0x14e2857b254b2824c952d46d8b10a98b714724cb53245d41532856f2be6098615e33e2beac9862de27e2deb294e51cc79b66285b8b28b51855655d0c51426182fcc361cbd02bd6f27430a33ea293a2f58115f186ab8cb51c5bc9f9b61aa30cbf0b99b6a2aba2ae27e6d84a9860a130d452a4274254a905093a55cb2a7a063ca15ec284bcb3ea39772a6a2a2e0b72fc4a8c355d6d2c22aebcb3e1a563d9151c28e5f95d0a12a5450d28b719151cbf4fc2ae3985eade34a54a7a10a2a4b12d4e102758516d10a5aa8e54c2fc5aa8a2ae5bca38ab8284bf254b78c530cdb0b916f2d53f3e42ae6a97d0594db3142e4cf0428a9314b105096f5cc575573542bc10e4a9426494e09d12a2854d14d2ca5e82849d3549e863cd5515173bc1663154727e1752ac43abe1625649f86289f952b596f2bc196a3b5630a162a286d8c33142bcad6045bcaf8354af19e26c438db51ca9b1e28a0ad2fc244db0b54f4589c20bf27a5a9722a6648a9959314564a985acb54f4c1594df)
(k 9 16 0xbbace44c30aa382dd6b4fd5913136c2b24fd6516d51cdf0ef1860a157cb388988face61847cc319eac9be1390508e64e857d9f2a461c57d5717b51cbf30c152538a10a75f4b282849d30cdb3ac316898bd98b5646d825457c57967574e11de1673848995937c9d3554d1472ee28e6f851cdf2ee8f85642c4a937cae8a733c14e439f22d654ca389c9be1be51ca9a3e27e5ac54cb5b0eb28b99a20a9a3e51cb593a61854cdf2cac79b6177574658b99773bc30e77877aee4fd6504297ec299d17e30ab3aba64c7795e22e16b45cef63c5b44e85d97e7c82ba5c9de6d85ac21c59d171b65093a14745c67ada0ae94242846851c6d2bc6d922122136588c795322e166a394236c9d6740c51b54d1875756537cd511f0b133c21416628eb6b1e6f870aba6a8ba9d65a82bc2bc509de2ba499aa2dc2b62c405790262b1eac9be6788f98609114730c6a9be6d8588bf091254e12b5451652b228e13a16f4e4c325445d6538415270ad605bcc3312c2848aca5dce157430c2dc61a8e5dceb0c91860b32ce4682a4adb125088b89f96f30eb58a2b1e286bbaca0b2b165b55d2b615d4e4b0aee2daa38adb1e5e8b09890cf2a4316b085eb12166be868ca9285a555ce116f0bbabaa39d65a82bab29c218611a2865bcad96b5942a557384b52b42ae30c2f4ad96ab78488b5177167142a393f2d64e82bc9d16a59aba2d60632bc0ab5658f5acb311336c2cc8b8674d1abab5aca6f85dcab82eeaeb26b5a621655ac57577514ef3553d)))
(br 175
(br 142
(k 8 13 0x64917186344bd8876c4bc843a7e54ca396a0c350ca98a93ac7483a8c78cb1ea7c82d5435f4df5d42dc618355492ca6f85ed172ca149634c33a4c10b9ab25f46a4c785b9794fd650d51871795ed650d55642f6b2afaa485a82eaca5645356b16f0a73ac3ad3f2dd8d11711716eb296b0e10bd3acc31651226fb02197286778b71861862ace90ab0b132c619be191192a698f16ea986f99eba99a033d492d45f49538416e9f870a922f2604c6a9a51ccd030d49334df05b8c5a8e30e65cbd99b31aa49c28986f87798a1493bcb982acef5ecd5564614b69792e62d57506685fb5654dad14919b51d130b9b0a315591472a6ba9d62ca2caa493f28e2ae2caa4afa1aa5d451d852ca4fca13a55d)
(k 9 17 0x31a5eccd0bf2b2708b595916e36c74a2622630c1926189d182ab8a998e1de1be509532443843a5531be5aa620b9b16708c58ba90e26d310c6b362aec5ab29f8564e118b33462ccda260913845aadaa38898be9d63e41366f8ac8db3ac23e75986ae8ac85e4db0c32f4eb4e409b3bd312262b259c1e4a1384d50508cb8ae2ec9b12e36cbb8314ba99e324524870429f21f2ab95336c31a6daca12a2eeae850b1a31a7c9aa538d282c56d2265dd75344618192c098d5946a8d10c30c95946aaba708c08b10d79a9322245815d42c45599609b31aa49aa2ea63c61c44d8d36c64aca6f807554c47cb28c39425894e6d8b70d58bd23eba84798a1423245baca619d666a9a0d52ca2da5b8bd9560b7a86b6986055cad30c438b7156a1afa2da52450d652a61aa5953f05bad637c29c2855730d4d6345b42f45485e9422554d15a18606d8b76446356b53431aa6afa7c8534c32ca6486d8c696ea994e2fa0852442ad8d36c5ecc337d813343e412a6184396e1f2b6a860f930c5ea8e3223e459c8130c1727c9b61a25b8c9534191534a1986191534f95b431456afa1b621c5a97a5482ac254a39865a8d5274061b02a68b52a46faa60bd3e4b28539aa0df2046a86f8c321c6487c85dd8729c6196e2e6635792f65aca717761c6f8c32ad4d0db040a3e6181dcb52ad430b898619f37dcd0c36c430d790b5ada35a3e57929c47c3e4853443e4b551c2f22f261a9aa999aba8534c30bb9a22f6619652dc594c586694d30d671872f20f962d8d16718d62cbcaca6d85b8c306398d61c30cd2af26d8c68db64436cc38c3986b3ada0c318d16a7c86197a2f6bbb0e19a36d795d46fd594e4f5))
(br 185
(k 9 18 0x1c245c59c7487099e1d29fad65dca98899b63bd5d18227e0bba72779130ae93936ceb534c51592ee1c2a983442dc2acd12545acd519e70833e5399e12a35455cc55dc2c4db3bc54c3144a9b675a9a2b222e5ac3bccf1d6a69535d45d49986d9a21de8b8c8b2a19e45d390db6943bcae8b53556d0a68b6a7e6d8cf16a29a8baca6682b414ea998f61c54c4caf208729d6b08f94eae88f98f5f4db0af1b65581f2c79775e429d6b177574cf0be87336cd1028caf2d65b82ec589de27e5b9b618f050b3e0d15dc2dc5198f2544295e7095699869c54d57043aca10eb5a7e3368f9b62d65b8ab29c2b22eeab8225575acef33ccd0f90b59562fa2ee54c68d6d204b599e70833d530bf3e4b72d41c2ac9132ce3a46d8508438cd08736c21d532ee7794e012a66859c95574e12bcab4cc2fc1e4489d22bc679320a99664386699e1f24985696e5a9aaa282dceb0c0a9274845c68aea38429ad398136c89952175153085564cf50c19eaba925345256f16f19513f2a6b78b799e6d8c3aca54cb11aa324bb8ab9530735251714d2ca55ca994933cef29c08729cef27eb58cc836d4d5d4629a2668384594db29acd8b7a2e2ae6356b1595dc5dc709751d219275aa61d206f6b4ba9b69faba0334eb66ca7018a645873ac7794ea998f0778cf15967ca75dc0ef36ca71c2b58558be9b616b2bc5f8db3842a42446511a5b9a21533ac7c8a984aaba67932a285bcb71170c6a9216ea299e27eb586454554ce114927e44d5d2ea5aa3a30214e2ce2dcf90b5167152559c2a285b5911450d12dd670ab56539066a9a3bc15e15e5c9f23554513f19a1a24fd4514908d514b52dd6b077aea1de9c8baa3e33419a5bade13929c324c796a3bc8754c23ea289cb1a2b2534ab827275ade47d5329c2640c53bca754d870a70a719a6353f5ac53431ab39532b29c85353f286564a98d3a922a69caea31e4fc54d1f514d136cf5)
(br 122
(k 9 19 0x1591cb15a36d570c9186a485bcb70a69f2558539b62b628e12a2f54d0ad5bc8f055cb5a9a56d772bc4ccdf1430ab952bb8aba8e8f986c08b585ac2f6bbaaea69862ae2aea69b6c699a02054d146629862dc8e8f913d16f30c8e99214730c6256b1f210e30d772f42deab861a860b73e423cb7986a485e8bb9924747ca8e5a82dcf9055a9a1564ccc95dca382f647a8e29a565771472ee4cc2d6bb8a3ace0c61a44cc4d902ab91ed78bb947286b782d54737c564ab94747cc30634c355cb38cda862aea385bd575acdb3357506fa8e1466886f8a92d419aa38344bb3020b551c4a8d10811a2133205755dccd1570ac83c8a355cba99a605770952eeb3a3e4781121d4ad28d5b29a266ba902345773344b8bb09d19ac083c9811590d1224cd51c0eeb384699a4f4a92bc2a46689e8cd51cdf30c37e47c2546fce19ab2bd4730cb705491a2ee4e863c8105a8359a2bb95e11a6f99a15e5ac2bcb52dc0ee578334a30a68a32b66695e16767d755dc6f98618a2d44e8a919a0772744686199a578469bea39f207951c31430c4c93a1be68ace0a33455706188f9beb3947165053a3e61aae6682b44cb3e4f46fad60df3e41468f9865aca936d45)
(br 142
(k 8 15 0xbd82a4acaea2b261c565776045dc22ebdb1e5d56550c61d5d0899a530a5ad490634955246758d286d49912ea574cd02accf2d6899912ea5aaca2f6695595bcad87097b03356536c2ca6680d28b99a4a99e22e1526daea3362de60986a1850ce12d5570bd8cb16a3a57506f95a3a4c08b2853ac24a95b1655ac5a8665650cf1b6ab96f2d656d753343ac594b59be60a7a1a21755642bd6116115931436c67aeaab99a095604c10df2d436c708b509d1c22d4274e92bc55c5a99e1a55256f0b537c2bcb7af6aea8e2ca67c3161de67c37ce95256b0e95758731e18733eb5af615e2ca2d4cf2d65757707498f1beac96b51c3025dcaf05a9c2c78cf1dead87798f14e45c14e668b533c33c334db3e43ac7487495e0e60e66db3e2f66798613a19e13a6197933445cbc9520ad334d10ad0ad2a4b50e9574e155d45)
(k 9 18 0x67ad61f2bb8778e123430247cab9c223e759860ab986708ef57419e344b11491524cc51ceb30c55cf91432ae56c47ceb5dd7508f97730c6d8f91490c3604c78cf2ae2ae56c68a3e708ab8db3bc19ebb847cc33ac5dcf95d5950c31de36c36c619d6186162152618679f2c08c0858aae6d99a06930c66c66875aeeae814e6d9d611f3acc30eb5dca90cd3e575272628a395918f56c67d6b1de13274851c565772bc594e90811d6ab82c454a8e2ee2eeac9d63a51f30c55810e619be8b85b5472ba59463c8face0cf6056b16516530d5736c5dc36d1303689d55cc30931623a4af1367c82d4f90af0579a214747cc79652d459ca39be709560af594ac9475ec15ec789b56cdf2ee55c37d5d0df5ac47c7794e6782725789c91a2ce2725796b21ce109b08910e7c8558dcace156a391a6f855866d9f5ac37c57a8e1431a44daae1c2146385575dccf45c1d21be708dfaca1c237ccf2840875ad670b151c534688ad2b6bb82ec67c872f256d773a4af0b5b3e56d490bc8bf51c142a699e16b2ee43851c872bc5dcd299e0cf205793a475aae0479462ca102ab96716715abc95b3a429a409c2bb8758bcada3a42da70b4aa382a58b08d59cad9be8f98604a84a9a25ac5a95e61ce12dc11e32e6f8cd99eb598f23e16d47d470e119b14e8f8b11de63c2c4cf55c30c1dcdf0d116e3166fa3eb39b666a8a1d64e45147596a3a40e9594a485dcb7b1e12a515654e46c5572d4e10c31d215732637c6c4c7a72a2981384ad0bb95615a4e4cf16e3a42ae6787489ca8a46831ebd9c2b2826d65165192bb9de8b85a8ef0ef5956b03b99e36ca705786796236d450b12d445c6d8515495ad6537c3a437c74a922b256c3a5570ab96f3ac1b4df5d429a7092a2ae5a9420a3654a28a29d21d25a8a28b537caf0678af1bedf8608409d23ad6f5943ac5a9752f4c33353d))))))
(br 175
(br 100
(k 9 19 0x14a3ac292c38619d2c296519e2b2768658852ca6fa3a1592927a8768eb0ed17631ccf0759dad58c3055cbb3bd632862ec598ab31c66c4f9b60549da638db54c2a454cdb30c2dc2dcc30bd1524d9d67a866cdf186528618679beb2a9a1a537c34a6f9d617ab28b292a8e8286b284fcdf6744fd791590bc90ad284284298eb289517935421461c429be5aa928e89f86aa927ab326680d131cf51531a275a9a2f43ad1d0cb23a6f8a98644eb6048e9da2ae3b44fccb11d2f4989651313d4b515708b9de508508d6833c855654327e7680df6044a942d68bc952a6829d4d0ef45c5a82e666d591835dc33d1327c1d6a6aa67697a1431426f8bd59435a3565ea9a1da17131c6116aa18534ed2ce13ea1876af22d4b90c35fc0c0936644c753553030a9a322a99527a99aba832c16a658a130ceb0b538459ca38a396a6f8758df4fc5d4274254604a930c5d84e8c089d32cdf3154d09f96ab28d516716f16f5f45d45e99d051d7530d1d2a430cba979322a68a689f1752d4853ac2fa2ea589671752fa6d9526385d48e952534bb3d5690619d619e70837db12f62f629c6192a2f2c382a67098e55aca2ce32e758328c390abcaea1533ac548df0e959455c18e618df594cd03045fb0a758ef18537c304e90a918e37d750bc8df5d4cd214304ba97309f8cca92b29d229a54cef0c1973186758608eb15331ce961418e4e8b99527092a8e85cc54a7e1d6a386589b1631775cca98bb9861b65d4a93ac2d26f8db2ed4d3142ae32d47075b069f8429be19a37d492d41d618e9f92a3060e95cd3f6143ac9f8c32e6ba8658b318324c5e94718b47cb50e90c5564baaae1d631c60c950a959c605751732ea2eabb99aa686a4b530a5d5533b418326cc109d31c524608bb19637d1d0c130c21c54c619d25a8b906daa62ee6185dcc75cc1be215313165dd6506db3a12ed094d28e8f860d312b223423563524cd3555d)
(br 90
(br 122
(k 8 17 0xa90b78568672a54717d0b15bd4330c2c43b460c75a8eba9963443aa5e46a5430f9644cc9533b49faeab69712fa524b2876b1a6685697d0ad5b41621861629faf228eb3ada4c43e45f4c306190e1760ee61962d98669da1626a571156a183b56d366a9aea52416223a33ebe8b3ada618b351ca98588b3ada1b3156cf858b062cebaafaa1ad26f81766f98618618724ce11433b4c718332c32c6f90e13e1be61cc317a3fc5b85587c96e5e46a49f1a911261858c8d09f50c618b76b450d8d0bc986cc8bcb227699a19a19a7f8b717a1be0ff37ccd1ad5e4c309f0df16e758bb09b0cd10e6f89530c30c6f98a2b61e46b49f3125dcc717932c32c3357754ced5d4334334b7167059ace7f8f907f9863e4cd37c2da638b38c7254e159539)
(k 9 18 0x24c5242ce63ad67082ace151c5b88994737c0a1ae216354c51d5727ecc9aa17ab099a0d598731a6651f0c32f4cd06199a3069f9969c8c6a2611f19661844cbd08998665a8e28e6147c98a59c22660d47356bc9965cc1863554719e0973062fe61a8e66a3eb6865844c23ccd1962f56d30c75aae2eea982aebb99a063a3e19eab99a1523368f8ab90e618478c70cd33cbd5b45cc6f81fcb32f46388f85e99a619fe186142a98bd3ad431730cd1aa2e665ada3ad3f5d46ac11f30cbd62c0872f4c30d518333459a3eb6913075ae62e6c5a7e2da5cc6191355c2ccb39834c45cd3902fee2b32332cb96d0cd5e455cb69712f2da9a91131d2c2a62a9aba7684fcb75945a42dc4a8bf57451ca1aea13f59450c98aea5244fca49475745e42f575584cd043a7e2d20b69f2c1a7e18d0ad5c45599a10a10a66aeaa1aca0c36cc21d8351c2fa2fcae9133042145699aa49be0cd0cd2958d147574d5016d33d435d5730b699eab8226b6aea3069f9962c2668668678cb0a11966198351cb9855cb306698332d734fd5d3b42aeb48abada27e0c390a668429beccaca06aa920b750d613358d0bd089ad2ab8b4a7e1aaa4b4a0312c5a26aba8e4fc4fd732ca31215a19e6a8d78956251304ab123545697e15a66a9259d5d3851d))
(k 9 14 0x988c73bc524468a49de4fccd030d593349f9c21631592348984e986a495337c37c70913182a38344ae9c20c5abab4869cdb2a429c68a721a54e4ba8615875744e986758d50ef2ec5944e80da9c8d59692a65955d0c32a4a1314df056d7b314c694214ab28cb30c11aa4965354354ab2ca6f86faa61572cc55d5d33c594575a51be3085f5392ba0ab255a53443025ecc504a94709547da555c2dcd50b7594c338421c4f8ff09f1be61c7f94a08d3445955d2f42a64596e1a52a4b28b71a2529391392545955d2342a48faea0c0af261cae9422ba8f98a2ea2dc5848154cc33ac22e3987589b0bd196688df60c605533bccd5343ac708b49be0d55a46f93a1a231c30ca38c73846a86a9761966f8508759a231c6a86a9d237c9d0c29d6344708df0e131ca957437c658559a233c6a8eb304604604ababa1beba86f854aeab086ad81302b29a53842ca509a5574ba8ae9aa2e655c419de0a5594df5341d6b98cb0eb20c598df4fc2f22943bd815340bd61ceb2dc37c68b1ea98b297d17d60426cb28c710ad28b28c75740f2cc9aa1d216e186748534a73bc29cdf29423445c6faca428748ef1c26a895635493351d)))
(br 100
(br 180
(k 9 16 0x1366095718e988af3bc19661c5e8594b715951c2c2c19935dc4c4c3574eb1651726d859ccb143594df057af650c13e4d94337c2740fa1be4eab2579de2e4d509d067aae31e15257557584b296a70a7a02ba344af564899ee1592bcdf1d63849d5341773fc0db1f55d17d34461c4b8bf30c2a636c7d186186c09527587591306195e19647c970c32fc5093a2a62f6a38a9ace3f861b0e6fa9a2d4c517b18a2f61665a854af2a385bd472ba5dca996e0a925432cb50b52dc1832a5470a95345a98a618a986289b0ab15a16751c9f98a5495e09d28e6289f1472c632ea993f2a4cb37c37c4a86f96a7b8a684287b92a2f4142618619be534c52a4db06faf6314d514d0aba7e2eaa690613f2549319518510a98aa627e628306c0a7e63cb995705f1425d44a85098a2d654cb75342aeba8d54f49d3bc22e1426182b49314214254aba4a812aaea9a0c736cb5a7e15327e4e9be04e9b62fcdf51c850c31be628a98ca8c8aca4fc8515e2f415ecaa8e17d5953d2d4e14742b451c50c5f54725c5b82dd472a6c99d60389d64a830cad2cc5eade2ea688ba9975ac254c35349f94719754c30d430a9a2e30c4cc0da6183784d8951ec7d31d4d1332b4e11470c35f4b50951ee14e6d9de33a0daa69a206587a9981e89530c6f4a3b0653451ca19b6be8fa19f5348d17a14d60d1d14d4f428e8e96a0a69a24cd4716e2fe618a1aa6ba9d6548a181755dcd1534ad9de354bb0c88cb13e13e689870998d13846d98e1de5da9a2b436c8ba3a13f474b51171472d53d214f5)
(k 9 13 0xac9490518bb99e768ce9de1de10a758ed655775ec9f1d636c5dd6b2ec29cdb3bc3bd533d4bb8ed32a1776556b2a64a8bb94a70a9a668669610a1982384334a9524a6a3a0ef0a494e2d5651da6681aa254cd1852a43acb55241d65aaca8eb321432f454d1d1aa2867682864fd1d3bc5345a8bd3ac4755314d2a629215766cb3a9a54cdb3d42a6a691d1d6769521da0eb53431ced2a49d06791d5343d5492a60eb3d4769532dc3a454cf51b616e09f17a6386390a7f863aa62c231ca999e76a862ca12e29c594bb53458463a861ea36d492a63acef3357507094655cbd8428b727e254bb9d63066287b8eb2d408d13ec196e1465d4604c18c1975654cd85dad6428d297a7f9da16b524bd8a49de6a8384870b51cf6146aaee1da65ceb0eb315530ed2f6095474474a13bc16e8e8a11850c73b4853842f65791d3541fe5dc6d9533acc5095095146c1967181183384ed11d1533ad750eb11d36cb398a548bd81f5952ca7085b8e119e7687f8bf23e75827cbb14233c214db3bccd5355d))
(k 9 16 0xbca621834c56d16b2b29f844cb69eea389f947384574b58f90e13fc618cf07f8a72ecdb13a245675b5472bc51ca1152618579622a62a63c891384df0c303fce15746d9220a136c7f9521472ae6193a10a5b9d606f8ef56444d6d14730c9d0b598e709aa08f9862bc588579aa6f86a9c256875854ceb1869c86193a18e6a8a92f54d0b314745c498cb02ccdf2ac618cea9a1be1bea3ada28eaeaf614757451da50b322631e5ac2cd472bc30d6537c8d03dd6b574574b515931e2d62ac6195e6f9c212e2ce3855d2dc22e99893008a2ac6d9426fb1ea99de15e36c23e284db0af23e619d61de6785d8af3545acae8ae8a9a725a8ae93930c1425a88528c2145a9d607b2d4a38870ff24c558c32d6579c20588b3a3e13ac0a8e618619aa09b09b3848711f30d531bf23e19b54d670c396754c6193f284db37cc55141865e816aa3b121472dd6d3546782dcb68a717530ceb36c0861421ccc30c1594eb16a354c50af0b116d354619362a428a619651b6629be0b74fc54c6f98a2a637cd5062cd51424e84e97a1be62a9a2e65ac37d53514ef056a8e4fc4a86f90a69459c1d6c1a7e30e4fd6b2a61be34654a8eae82dea98a99522d6aea620952da5e8d995e2b65842cc68cc55b46957955d472d42ba18e48916116429171861632bc659be16537cae96a14d6045a8ad19616ab985695e54a8a70a3a15a045cc74e4549c236cbd05d42a4cb1c2618564b6b4aae8852f4eb1821421423125482c4a14e4152ad8c4aba58456cc7a725e89c8346bfad6ae93f16b5bcc7aca2ba5945acbe9896942a58f55ce12d451c514c313a0b31868b870a8e5a8619622ac6d9be1130a39860af51c619666faf622e3dd6d18f18f28e24cb505e96a37c5acc70b52cd5d3842de7b96e15d60cef3553d)))))))
(br 123
(br 162
(br 120
(br 121
(k 9 17 0x15e19a5a8a50668ae982578409966e8524be9662b4529a20ad2bc07d2b48b06f2bccb14e2acd50ab2b25acaf3540de6a8579325f8b305999a588574d5304334a50d52b43543555d2d415d5e4d510265862d5d2921875ac5f55d29a749ba4d82c4cf02e8b327ccd0dd2942a617e18e153214b3334bc97d55c4993b294d109f97f15e63ccb14e15e13e668c137414a6e99e14a32c569a20d116a5acc395d334b32342ba5fc5785794922cd515d17e22ccf1664dada0992c4458b581d5a55742c48b0bf16226223c8f94e48887354156408b105895a29247cab0ab21c2c49b22c6899a69822d79021d6b22c374cf0b598722cd52bc5acc10cd2b411619e4a95e5a822ca5344266264b134c34c2bcd529c1870de5acd52bc668568d1294c705acb509714a14abb9a266966a185b42357d33c14a0fa4db1a13b66c2fc6394a14ac889b5b432c2944d97ea685b44694d61caf057b165fc132254af674234a689b61d5d354054cd14ec54ca30d114e4f94a5f8c109f19133c6596a32a5ac25412ab3aba27d9b09f18f59c5a8bf61caf37535)
(k 9 16 0xef1772d646ae611a5589b14d0235735ad6d28626cb30a1055ae6a484d8d32045cc5d8509562bc8d0a496626cb11426985096626c9d8b995e25434c855ac11a599531a6ae91619a2cc19abd91a15e33459ada5a8488574b32bd3519d08d102a687d1495b450c9a96d0a19532045991a6f8bc855a6a4c826ccb1162ac66cb9966b5847846ada1f54113d0835f423c50cb35b45ac20db10a3966322b68bd92a4c91a5a8558b991a26ca99662e65896b08d2ac26c559a6458b696a6683e85191a2d628608d50c7d24d7308106d26421c21d732c64696614d50c2865cc7d264af16a689ea167166be96d2a616d10215322d715e42da59ad66694a15624c28e579461462ec22c5295634414a518af15d5cd7b23454c28ea99469a8499411465749b0529a22ee5acbb0409465ccb550c26c102ab9621562c4cd34cdd0b991629c4d8a388727633c688a715e26d6d0911491f42c4a113307d142a989d887087284122498fab995a2bcef049a8e4ec68d914d409f276ac84a94ab9827d735ac15e459262f64d8c8973068ab297833d7330eb585cd7114a2f215a634d15645ccc3ad69da861874ec4ecbb96b24d352ec18f2ec55c5ad8f26c9f0df13e19b27655c9f26c32d5328eb6a262764cc574529472bc32cc7865ad24d84589b2a651c26c26d9b13361c62d735ad6d0ba96f0bf1bec3aa62a65fd331535753508b2ba2d229a29d5918d14d61d6b07d5b45acbbabab981cd870bbb0e1cc9110e2949daa67795613129c1dea98a3ad6588bb0a117322c18e7aaa6498bb96f3222d6b487a97723ec388fb361de47d7308b12ab386f8bb9de12a8faa6026cef7342b4cd5ac59c952a6c7863cf512a1deb9a8e5584a84a8cd2ac1364594215617322cbb2640ee4d8952c4cf34cd5))
(br 160
(br 106
(br 105
(k 8 13 0x1963d49709747c2acdf16a18d2d24e88fa3a0cb3e56d16523e36ade09d2dc2ce5a9262d66d97616a19613a50ae65942e51f5745b4bc96512a2d659c3e5750dd2ceb88b88b15b42855d724674c887caea33a898b959cb7843aa6c283d48f9ba4757108d0711326eaca2e632e16eb991f25447c2557361459cc29736755d6c41bea996516563437cdd23a2ce5cd5d6648505b8cf12a1726d9760b708f36cbb23eb68bb87aad62d65dd6528ed28bc85a51d614b285b9655b56f0951736145dd1f05baeece870977172b388fadaae8f21672d25959d1770cbaa61a123ea9adab789711f37cb38b3976c285d88514d08d5bccb05d96f5b56518d284f918d05b9762cad2a9a23e5bd1d25491)
(k 9 16 0x1f2e48e4aba58c57451caea2615d675332c626658d7923e3c8594f913158c3e4972442ee37d472de33aae9635a42ec6f8558b98932ec44ca99be368196989732442e45f8f2458489635bc5d84b8f2658b19674ec32c2456915ece8ceae67c8694795c432c5d8b50f22e55d009732c9daf22c624c5dace4897e2d4d12340f2bc93103444aac6bf897ade4b868cbbb3aa38bb8bb861d6b44c5ad635fd5d1472ba58c15ebfad663d330b495305f9227c9632ca7c8c2aa65aa6216316f54cf925c63c5a58551c2143924b8f2b884b8a385da265a810a3e92e489a232247c122689696757304d93a31a136d396a2e55d5b40b292a0735acf92ac688344731066dae669458d6f1af167142b985fcc3ad64ed131531674ec22c13318c952bc59cc75acab039aa64ecb19b6ae8b98659b32c6a980c64a8ae996b99634ec20c20c39ae62ba58d3b16f54cdb25d972dc0b9ad64885756b2e657857a8e5f8ae8b29730af2caaead651cb504ccaf2545082dcaf274594b51772d6594ae8ae93a39866d730f351c6c58f18f54cb5ade1e659ca382bcf3574674674c294d2deb386eaca5b47145b461d6716d67d6b5757316f2623225bce4ae651c4ed5d54c5e4b685ac2bcb76755d4cc8515315351cdf2ace10b592200af5ac7d2acb290adb96f1770af5ad5d5cc51d330a113b0b793b2ac972141eab798e31e2766f8634ab2dab79221425745dc4b8a15bccb54cef))
(k 9 17 0x264b288514d2ce4a9a616e16e0a31e4428a686d2456d2e41322dc5d90a1663689c8ba8da0da61d6b18754cb190a1b337c5dacea697d2e42dc5d57d1323449d34c2ea5f49d284db08d0b71565f4c713914d0cfa9a9c9565c8d10255392e429c558b7214234a109caa62cece8c2ada5ac6757d274d33842346d86d854c853bcab06142e90a5588d13a5bce10b69764b96211a384166c29c52ea10a708b75b4b51670b595e1466d8c79632e20faa699eb98a690216f54c6d92e09914259ccf57426c7c93a1652de132ae99e5a84285742dc9c9c9344852645286d8b71f24e8b10f905d91a2dcd10678f92bc214b70af1712dcf526415e9c96217633ca559c10a2944e9b68f84c96ab682725089d1632642dcb79d626cdb16a10a16f47c9d11f2d4b39e60871ea428429420be9ea5096a10a4d99e6985cd990cc98e21ca50e90c72da29a2dd852149d0b199e5bcb49420508b119931a42ae6b282dc9d5a447d6d09d5f40bf5cd536145f40c72846d13a12a214d16745dc63d732fa2759905599e2e633ca317e2ee69b0ab3a7214216e0b595e2857331c9d0cf0d89995ac6d98e2ce5f859c9d1425b90aae85f4e92da1735946456f185332645672da428654be9d22841d25adc15955d2d4e137433c2842ac508b3ade4295d384574c28610b716f2ba708f2244b904a98534c0b35cc8f9a62de639c24e85b94a10a574b50409852e25b812e5bb2e5a8e13751d))
(br 110
(br 185
(br 112
(k 9 16 0xb592a6a82ad772d663824cad1421425199e17d2765ac952fc564be8f30be956678b28d52dc2fd5305b9a613f0ab2bcb70c5b1e6999a16e0a1334ab33c14acf8af31c2141d2558af13e2dccd2fd6b22c5bc284b59772a64bc22c528f21562949d31c156639aa30a2043c862c62d951aca191f142428c5aba5b85288f8408a9a3e5682ac81294852fc34c4ecab0d31562a61a6b58b2c582dc698a52551f18b0a992a21d1f11f20c19947d8f214db0b70b58b620ca5116a182e8654ab214a118b116ae99a538638ceada2f6c39950d2b2ab28ca892c88568b715e32ad28bbb6e6ccc7b3a23ed2acad88ce96712f6942caceadacc8ca81a6b5b3accab242833a5bb3259c6d46559d09f15a29a51ace2bdb105bb32ac86393aae8254a30952bc57433d651775b46642959d5648509f15e4e836c9d15e58a720358cfa862d95a1d62146994e05b36c0b61fc5b1acf321427c7308120c62c8b09534cb718e09f083214f30d32dcbf15e669a21670bb90a498af2fc0a52bd7717d0e9316669672fc15e5fb1e558428bf8254af2ac21428c932fd7734e13a334508665592da42857acec796e0cd0af17f1992957731cab059d872da5597e31e0e62febb84e8852bcab2dd6b4cc51c69d8f074ad62d654c1c4d52ca5b8bbafaae8518409e62ac3cc5590e1d259cbeaba2ca4984985587733c5dcc710ec08c218f34ada82eeb3953705811815246645258f0796c4c09b51815ad8d0e90b58b762c58d676d45ac2dcd5167594a9b82ae8695651651a2c6b2218154cb18d8ace0d52dd5d6142ca47dc5055b166a84f8d150d6d2140b72044f887040a3e558a12b427c0fe21c45883254b71992941064a88b10e559d215d16563cb196e33c3ac9f0d30679a6458699e6438438d8b1e2cab5953292574ab1c55b485334b5)
(br 161
(k 8 12 0x13b2ec1625d9b62d636cb70564bb2141a6cfad66781aa0c26d94e5d8f33444e8a30b594e5d96e16b2ecb5093146638b79810b72de4e4d11765accf2944ecb589796e16e69847c6cd3f0875bc47c595a52d4b73cc4bc4bc7f2c64187f2dc27e5b8ad21c4f85885b86330e5294e13e05b4bca75acdb0bb1a616e34d6b33ccd0b5053afa698345a727e29ac382c5955bcdb1872de30e6d96e7585b8428bb2de688669873cc654344bb35419e27c10e6a84f96e689760d12ec930428cd3cc8b5acaf)
(br 105
(k 8 14 0x11f5f4bf234c58922046093211f29cdb16a1d229d6f12e36c17c932ee8f96203495331cc794e5085bd8708112aae85948536c27e5398f2845a96e0c096a16ad285aadeca8498ab1a52de5b8db31ec382dc2dd3f1cd6b4745bc5b8ab44c5bc2646896b36cf50ab8439ea5096704c8b396a284855ac2fab396b574cf0ab0c594e2d42fcf908b47cb70b710e0fe12e588ad05b0812eea683590e5b9a20871165b96a1022d4ab3cc102254b716247c1125b8c590e2c4a7087162509b62ce102508ab062cb725458821c5d2848b33ccd)
(br 91
(k 9 20 0x344d398719936e724c0ad615e7c8b589f8f930e4cd990b294d33c7256b113304d16748f8b1897963066a5e62ca70c2aced399d0855359512f12f594b894d34e33ac78c79e6c386a8c899d2d2db8214f515e5d8c7ade30431647cb394d3cccd3442bd335ec14d5ecf30d3af69d85fcd55aca997757463c6c53f0d133c63d6b2ba5bc0cf204b5266196b5867aba27c2ac498cf2ee6385395d36ca106a96a4ccb585aaba0d1266c78aea7e5bd670d12ba5dc22d6b6bc1b63983345314e5586d9d61aa498a362c5915d2de352f98bb8bb95edf8525950654871aa659a22eeae865ad6d78b398116b66459d5d0cb524a119a5bc9caca5a4c08b2b2a5f4ac866a9a36eb585acaf0d533c6daba16515edf8a114d3544ecbbaba37e63d6b59dc11991422045ac509f208570440b7e19e36cd10bb99eae8594bbaba3447c845ad643861c9996b6dc6a445aba5bcd567431e4587303b0af14cab1d624c19e6895d28d8b1f419a15e4a8c710222c6795619e498c38c7a66574831d628ce90ae99513a398ae95628d1f65c2d62d64e9aa2b25ac3093239258cac90a1b6608d3aba2ba9c812f59485199272ac9690d5304d11420f9594594d50932265096a2762b2bbaba176177565b71591c94fddb12f142c3828465a5e2d2285c970d6b6bc53430e334851ea44c579a20cf0852646a9a22547c8811f45653315909d0852341f4d505d95e32c4294a3c83325299a2bcd114d085564810c09652b24293222660ad632210a3056b1592645653328418744d6b2ca5dcacabace865458db163c3924cd8f5ac1a2aca8e31ebb85dd3b31ee781f4d54fc6c56f0730b2b0e1a2ca8a728c1f56b0b507d5ac689269785acf912e2dec38bbaba60499942c580a522ccd04e9563984a8678fa5d8c15ac59444cd50f958cb50d54cc2046785ad133555d3a42046d88e8d52d419a4086d9a23559508d1aa5dd5d47da5)
(k 7 10 0xdb09799f36d9904297e36cd10124d12146699e2262bca9aba0bf33e688ae96b33c334609b619e45b161b68f85d879b321166782fc67a8e688b58578fa7c872da95741f26884299e4ccae83e59919eb5b161e65751f0d51a33cc4bcbb1566a8689673cd9512f31e0fa59cf361c1accf2661e653419a678ab5655d5ec8d)))))
(br 180
(k 9 15 0x9d92f163276146a39620d544c9f0a39771773e5332ac17689844d6b2ba4d8a333c15e31e8f8d097d0af4cc68ace469e63cc6daba2ba6a879a663e4c384ec8d08d1f4d10b195e19e7a8ae9b62ba9db160f35746fcd10cb1e699879b0eb38574f347d6d68cca8bfb0e5346053317f5742fed79855ac27cb58c71a22d6ae98209d3cc3ccd12d61f2355336743e98b2d4196669a24cc31666ad616b62ca99675742040e2b5aba4e44bc9728454d1f65c1e425c4cc5fd13574d518b11a6883555d30411335499aba50851c9d16a13325ca13e428447ccd16a40b4a1a23325a8a9b0a16a7c8bb8d55748fada5b8a98c12ce2745a8f90588ab3345b8d532c2d41e44a9aa36cf501365fb0e2d6c796f62d650b71b616b156a38b596e36d3f13916a6782045a99e6f94215304088d0b72c4cd3443aca716a798378a736d1f34c0cd17e9d9a2272344af0cd2d46c425457a66c085b8af302ae854cb188b0d128d3b027c6a96e9d93a15d4ecb50cd12a1a222c5195a0ad24cb55942ac29cb716a7a858ca309993a25444956578d616a14e34d6f0ad1aaae86a8d31cc15a9982e94e2d4cd09daba15a575334e4a109d07934c54ccd0a707999a5f84596e31c5785389334c2bc2bcad274d10f30389a22acb196e34c4996a8f9c20811a216a6f85dad66786793e0b5254688f91025b8594a996e33c62c3457d30e9c85a8699f2c08538d315a2bc34cb7334e10569ea1ea177654c3a762ee2ee61d6b2bcbb35430412e16253a3e6989d81a6bb9a28f96e33c2ce6bd3314e5785f51f0b11aa578c09265a9e616f61c23e3d49d0bb33410e6695a12e2b4b70568d2609a20cd4bc9f8c3a3e5bca736d43)
(br 195
(br 121
(k 8 14 0x3796a13e608b78971671670cfa86b587e11a4b89989f2b4cd16b03c9aa5aaba15d2ca9a86fcc791ab38ae93e5b45ac27d6750cc12bc27420c3e89b15a2accd17f2de19ab696709f50cc136c0fe7085a9d626c12e8f99a17747d6f34c12659cf90790a70a3344850d133414a3589f09f28c604932d4e105a9d24d8be89329cb796b1ccb38428b5384204cd16f26cd303e5815ac4ed7116b594a9816ac08c5a725289c95eb387c97d5bd350b3902157204b399a25d7b070afa2fa524811351c223e4aa7633444c708cd3443849a828ce13443848159c0b573cbd9c20d64d96d0eb4d49f574bf0b28e90b5aca575af0d78cd4ed6727c74a9260462cc8aca292595772e25b435e9daba1493a4c5aa615d4ec2149db16b397e09f09b5256b2ce0c09b15ac850bf59d655fc4744f8b38ad334bb8b3ae22d6b687ca9a12e2b56513b2d6ae95e31e15e62c15e4697f5ac5255d6ec2bd675bcb7)
(k 9 14 0x17e5bd7731ed18c7a26b28c787587165d530b2aa6a685bc5247d3a40fa4a84c8b5205af12f2d6c5ac62f6b385595d1822ee578b52ad3528615e16b2bc8b0851cc9998e25c4585acaf574ab2dc4ec574ab0ab06b2ba5b90a25cb78df26c58ca181a2b196e97868c9317150c50c68ac69d8bd96d1992e22daa4a86b597616f2d6558b796e699aa0932ce5f8ae9634ec978578bf13e13e2fd5308518e979d63aca71464096a2a65ecd10b2aa64596b2ba0bf31eca9af24c58cb296f15a204ae96b26cb714d31e2d62d6b196709ead6b782856f54c5bcb3b1e5b9a62ee316a98b79535ac2fc284c716f34ca70c08b390a334335495aca9a6614a69454d6f1533346c43888515ac095d2d4ab3842ec0932d4bb2dc63cd309f16e17e37d3b0b524c226b585bac657824c6993b0df2ed670bf54d816d4149226b59562ae5c424d670bf58c50cb393e9d8a1a5ecf830a2ed6b2c6a485da7655c3a42dcb386faa6cc8668bf1a637c5db62b29020bf0bf54c93069aa65589f16f2fe2fcb70b19769792e7c8605350c596eb184d89f50c2c650cb79361565b87a8b793647cd316f2d659ca9852a8658c16e409d6639322a614aa196309b35447c5d9a62b44e4c796203590a2044e94214634d8b13b292a196e1a65bcb6852a8615a294c7ac61631aca196e6694e1952745d869859452b2a5b90a0b58812dc8502054316f34d952b4cd0cd304d10b2ade2a64f91f574db))
(k 9 16 0xb68579a2574336898bd8935ac2caaeac63c8898559be574cd0df176a182ce30889aba50c1fcdf26432c558c7926102518b3ac65696a0a104d932ae8f20a122c22c22c588ad2844aad666815a408a1594335770f5264b534c1425a834d6b16b5bcb38b5ac612e5acb782056b594b396a5ba3a1631a666867d432c634d6b1350cd09792e5d8ad50c12ea196e11f2c4b29a615a264c13441a94d5a306796f594d3574db0e19475ac23ab586091ab78d596b2de4cd770ccaee62da519f6056b16a2cad18bf8bbace99ada18119d3356b0bbaba386b585ac658af6956f2dc9b0cd29a1963a45accd26c2664b8cf14d3348d08d3442b47494d5743444f9821af5dc2bdbf16563c32c57ade32a5751f2dd7b16723e33c59cd10af3041962fc63cad1e4167254992d42ce5fd5d2d663cc11a2b28bf862d5d5ac594aeace4f85acae97e2b42725f9a20a51365f8cb2d42deb29673045acb295d13e57b369a866866a3e11f3ac59c59d1f334b105f8cf24c6585bcae9d68faee2d68e8c796b11f5bcb3aca698538bb96f05a99a8f96e0534b129c66a3e594d309333c3344b89998257a867982ec3e8a55ac5aca10af12a294a70cb15e5ac990bf1a62ec688da06594a14a5b825cb72bc2dc57ada34c4d9432642945ac9b15e51ce92d40d358ca10d11a62ed572921563cc5b8bb2bc9d0a68f35acb185ad4d2ca58c9b0b68bdacece9b127246859d632922662d4b595e5b8558b71b616a6785a9d251cd303a4d35acaba86669f218e34c1472bcbf4cc2c45bcc72745bcd105793aae866cb38d8aba5698116315d15d34cb189e18e309d25a858d770568ab0b704495a51caf3cc8b2c6b58ab879887286b58558d32b4b39632d42ce5b8af03ccad27c490b70d22bd4d344316559590a195aa49632ce285330e09493ccb39332c6ae99a2da59cb184e82a9622942fc8d344146688d32b44ed5d4e4e1))))
(br 105
(br 180
(k 9 15 0xaeaca284e11652ee16b5958f33c2deb58d294e19e15a6d9be5742b4b50df09d54c29c6f86f93a5586f99e1735aca3aba0a72d6b785aaba25cb700ba4d9822c4569be574db28461cbb82cec5877aee67d5d0b92ba4bae62ecc79261530ef5dd5d04d8f24b8bb08b13ab785d96f24463c59d5d2d42856b32cd5187079a7e5cd6b15319158c9f867ae6c78c79532d6b7837d6b2de5dc4590e2555309551c2c451c408b116b26cbb956708b161cb78aeb025d42c4b2b3a29c2c48113639a4383b9626f8c899d65437d7963cdb05895d22c31e26c8b5ac574b282ac45b462c45ac9b2c6c79be679422f22dc5bc3bd4702c9165dcb73545582d48131e2f659cb5a7e2f222c2eebc9a2b7845a62799960ad3445a825cd12c429c5cd6506916637c4d8c794ecd9b606f9b6c79560d13cd770564d116a63cf318b36d53068868b16a985ec2058b3442044a96a79862d5336c3445ed7716a58d8f2dd1f3341721825692632cbc81265fb0e0bbb02b5b3e37e2dc6da7e04fca136ccd0cd15a305810db2ed8f06a8c10334db63d9d2856f29c63c558cf0ad1792ba6a92612210e2dccd166658558a99aa08735455a8e33ca122c2ac2ec6055d24c6042045999a574cb0b29812e6b58cf284b50b11872c6568b516f33c6594737c2dc2d4b785a99a37eae9e633654c01d58f67ccd29d7336c12a798b75dd1f4741be54c2856b2e4538a385a856a8ebc86f0b78cd22c3545a9772ed6b09119a16a599be6784d88b0970b937c5d823c8b334d51532d4ab1a519e3025a92602556b244254a7354234b52dc5bc1be59a8e1532cd8f18f5dc1be4599e0e61666f96f5ac688538d10d15acb71b10952b4b53845ac30ea985d826dc134a66ad6c780ea5c8ccaca488508558ad1a426c751992444499a0da54c9d0508890ea15a36972274244bb354df06d069334d136cf5)
(br 190
(k 9 16 0x1be3cc6782de37cb1274e12260aeade2e42de2b47caca5749b3cc5585b8ab1492b4b59b1056acaae856b0237ce10204493026c4e133cb50b514e11e254d110e3e41c24787c9be16f524b75ac55c7ca8e18d5ac2849b1620812cc4584596210211a204a126c26ca49561121a459458902569be15a055b36c689b22cbbaba0ee15a5096a678a48b7aca37e21d5716f056962cd8c3aca8f823d5763cd39362043f9361cca109b142448b194925c09b2c5570cface136aba3ecd8ab8ab962172409f209b1022b5571875ac68cedade2de0972858f58d6537c0b7b4658cdf23eb2aba23e2ae7c85caca2c4d136c22c2dc678abb1e1161815dcb55bd4916f2ce102344bf32c2345b8ab9621021c125cb1139234d109508d204b547cf33340df51c9d1472d4081264bb86c4cc8a137c5d8b7aee604ad16b2ce0812b44c9be5bc8d2d434626c8118d08d26c8b04095a5a810656902bb99a6782342ecb7aca5a84a88b334b709d0d89be1be2856506929ccd36cf509514e1424c8679be0aa1822ba2a8e1254790264953048d04589970429c4c95d2e42344c8a73041726d9be14e28e6f8b78a49beb586c56f1beae9c24e86f82b4df55c0a133c55b2e5ac595a55bc33d6328e0ad3845e4f3574b51573625d41e6ab94722c2d5870f30b133c2b4b55e42c65b86cd8f2c65bcdb29c1e636d9f179292b78ef5ac1d4408409c25ac468ab96b2c4438b795651cdf3351d)
(br 142
(k 8 15 0x2742dcb91820f25680e63c92a2e4254354a12d66084a9f24c84981aa77ad65bcab04688573cb7b0e5f93f23e5b8d991f1592d6cf8acade798b7866ad654d8f05bd793842f2d29aaa38ae96f12a18b2cc5099a6791612a33424dcd2f20d55e4335a56742145f8b90871566684a8b5953244d50a992a609421b627e5bc2b4bf3841b6669421e6608d51ac05099a6da7e59821469c594a6b1e6682f9aa6d86d926336558b796e2dea98559a55dd1f29c17eae8bb10a2d61f2428244bf24c54c775e419a1a9962e4384679cd2842ba17e669c21c25b8a996b28e2ac5b91656858c8508719e50850ade574951b32ee0952dc16e669022ae499e62ad1f0872ccb5)
(k 9 17 0x3cc67b4a36c5d8d2a8e1474fc870539b6b784396a16a2dc6daba16e14e2ac5b96d16d2d4850508ad5ac5a85a8b715a6785084596a5faba2b22da6758f08b51d6f3842d45bd470cf5ad1308b1222d433cb791a2665acb1ada23e2d436663ca396b5b447c95235a506156b2663c817645b0a3e44a922a680ea59c5b8de39a34a4a9163c83c88d304508b5574b916f3662deac85099e27e33ca6b1e1562842dcbf23e5bc62d8f54c2a6cc8ad08d3e5470c796e16e6a85b9e60fe2b4599562ae67ccf1531aa2a667942b58316c7ad616f21d5317731e4fcb784aa3e2de5acf92dc69c5357918f14d1628f858942ca8564a6b2acd8d398f5945bc21cef23ea9877843a7eb59b6538798ab0852d6678694468cf22c4fd6b2dc284db57418134a708d54fc2fc63d3f2dc2fc22cd51f2a3a662da38429c328ad14ee08bb16621c2cd6d2142143fa3e1762cc60b4a6d8708204970972fcf3234214b69a505c95312ac89022342356b2dcd108110e2a61662858f33c63cab0f316d33c2da67956b58588d50cb3cc55a8e2a616b214a3a7e11a3f83e4a712a5f835949196c784299e15317cb18bc9635dd1f2dcb5334534c385097918f0695e4cd29c2e56b0b68a999a275913441026682d48b08505d11a5942cd772d4cd04694d2e4995e419aa98668b555c3359f5accf05991a2b4a685395361c9996b09d11a6885688d2de5a9c228e0b936c508b7aa65aca70952641a35e4b5a8e0cd5ac5099e54c8b354f5))))
(k 8 16 0x8e84eceb0ef3e4166534694b72da6885b96a798cf3343cc4684894e0d11a2a69024f8a7081199244ab0d12dd1f19d23e1a2599120f63cc4495e2b25cc2b25ccab17427c174ab0d454d3928459c28d8b1472bcb59650ba5a8578b999a4a879859ad619e2dc5dcab09d9772ad1f09513b204f33345195a09129c3663995a0af5bcb50c08a12b44aaba0ad54c284a708b166b585096a6688f8a316a2ccdf474e105bc6f2bc58c0de7995e4d8638b59e61166799606f266578689965cd471470f35ad3b19d1791f25746899617351caf0af11326632d471264d8ae9471369dada12215e5a8a98378e62e651c1bd332bc5cd6508b4ecab09105a8a11e55d24ce1049ae62e69d8b7aa62ba334a9a6628e5bc5dcb593b5745bd531be559de2fe2e6ae86695d4ec1cca108b2de4cc2755d03c916669561262849b0ef04d99a59c8b12e2eeb7854c8b2ee5ad5d0b5344cb2dcd5)))))
(br 156
(br 122
(br 112
(k 8 14 0x29a3456962429cb4aca0ac9a25baee2f267826cc7aae2dc2dd4d61c1a25bd6919e37d53024c55aa66385496e3626a4bbb1a625732d25940af62d7330eb69a229a54cb6a666e8a984f4c796954ca68b6aae698bd0cf2b22f22d2b3a9a0cf5e55322c5641a619e598af55c33ebb88d5656d15954c11f2cc6d10a11ac685b8af3754d345231530b494e14eab8d15943449eab21bec282f437ccf053ae663b7e1bad4a9a1be2c6564b4a7a4cca14dc1a62342d22346d19f214b9091b3e594b194a14658cb48852554d1ba27434c31c69ac61895a436cb4b3e58d4d2f40ab1b4214d11221a252a9a2741560ab23c6249b34cd2922274bd0919a633c14a4289d2dc48cb918331c48cb358d6d02ee558db0cf48d6767ca996561541)
(k 9 20 0x50c2442ca5da8630e2b25d89715e9a9a23bc2ae5648d1575dc5e4bb9652641fc23cb79a2a9855d8f2de54c8b0b1a9a0a311e688bb932a985dd6d2caabb0e01bd6f5d5632ca29a2ceb1ada2a659cb79635a54134c16611a5d84b9a66899a0b6aae54c458cd3c4558142b997a2ae204cd0c88f12f4322c6a9a4c8b98792b4d305f09910a146a19ba32255d9d316146b39730a350d6d0abada5dcb18b6ae6a6833648d575b4a68a6ae6c68a68b691ab4975173091adaab851aa61775b5435e4f10bb4dcd104d41662eada2c62ec8d3c43c5690bb4dcd11a62b4204cd65454c58ca195337416678b362ac19a2b56934c58d3737c18f5dcb297a5b434448c31e12ab39a6285752f4b28b69bab185a5530d117ab182c66ea4617a5dc63c5cac669ace123136cf84dac652a9aa099e13206899e518bc97719e18d1465a5532b22a668ade69a462da0bb8b6b1eb19650624cf31ebaaa6698cb2f42ca5e94d345410c682c6a099eb6965344b4987374b70a116d48c534b29a61a548c9b8c6937284bd04b97a6e8a6823c5097258d5309b2da15266aae1425e82e64085096961463cc396f3355308119ab29a60c2942a9850ac623ea69ba0a1654b189b0c7aca69a6e538b28ba86359154c6e86eaca04f92f724dd5b57302a58934c625750dd5b419a69acab48375650c6acaac8b396316355d6d0bd2dab48b69792fe61cb98c599f59c6cc2dd8758d4d48c23c11eb29a69b9a20cd2ac334a10b30c489d5a4b29722b45a42eab498d54ccd34cdf16d04bcc198f2f4970b3b1e6989197214a1933449d1791791364b9430d359c26ca18d3284bd5d434ca18688d318eb6aca0b7286b69bab185596d04aac66982ad6d16334d67069ada16716d214d30c4ac65b92212e369a233e58cdd1891a60b35cc67d6706d58d6d2f54d504db))
(br 110
(br 154
(k 7 12 0x5fd7f2eec896f3120f1322275575b4b28b083cc70870a762a89d93aabafa15e67c60833caf3c5590af0bbaae3520bf3cd570e159d3b5f418316f67caf2aeac85e96f17f55c2fd7738455c33d6718b2facfa7691aba0af55ca9a660cf5f4df0bd0a554ca68b08588ad13e2756d2ca146bb8b285fada36c5d8b69be9daae2ca898ab97717f44cb682bce113637c59c2fce167d3b57587)
(k 9 15 0x2262c62c6c08998d15f44ccc3aee0c78b75ccd15a4e1534b0819f30eb98428a75dce130207085ea3ecfa8237c99ada1c2b182e68fada58ceb2b2a6b0a19e0bd19ebb97d15717d3acb18aba76c4b5209f5cc5cd770cf17eab8c197a3065dca10db16e33d3b3845dc698bd0c16242342dc7518b23e5eada1a5214a984695334c4ec8fadaac84a85b8ad15218e33caf5cc33d3b18713b13b2b59d0b70a6a822b262d531ac74ae6428684ac84ec7119b2a6504611ad832ee66c918a6ae658d670ab0b750459214bd0cf0ab2bc5dcb198e0c71b4bd284e16155d06daae19e6f8214c717a33431a33ab6ae61850614a933d1367d6708558d410b9ab208f9c2b9aae0cf1c25658d59c55cd2ada10a635411632da6958734455cdf054cab3842f4b996e99a9a5286f8285a51a6ae89d80ea254b74ed5d3043123444f84c9b6609d604a96e29cc71627088993b08d1be68c4d987282b6837c67a7628275a8617e14328cd10ab0ab31ca10af1465e85195a708da18e37ca50b98ad384508a51320d344c578b68eb634ce9a53467086fceb564143254e12c6d8ae64dc5b44dce161cd11a51a619718eb98304798b73acd356461454c558db5fc12a12a5096e14209f1565098eac87593b2c662cdb5cc3aee0b0e70aba1132c65b8a51631a213275ada31a3ad430b198531c5f8294bf0a32dc2dcc734416e36cd998f5cc5cd632f4508285c513b36d5d3854121416234cdb26e26e708a696e26c0bba9a58cb765c2545cc851375642557d3846daba13e254588a50bf9535cc9b86395716ec3858ad2708bf8bfae661d6d04aad2a18304534b71627991a688df33565))
(k 8 15 0x13a509c22fc7482b26d850aa69b8254509c236d235742e42ca5c8eb08d3855d091aba459a63c42d234c34d23594bb8ae854ce12bab28c38c396959434ca136ca70be9c248c1a65092336c1b650aba2ba78b2a0a554c284594d336cdf068a461a2788e09632ee1c2191344d35cc344f12ba19e1c2918970ae9c255855d1f2fc47c1f26d8f319eab9a64a848ce12942c624636d5715e68adaca82f56d3e4b3b3659d6930e58ca98689335dcd30d34dc654aea461a22f4679e2ba805b4db345736e4d306d9c20db55c79889b1e19d63d532c65dcd30ef0b7384bf5a458c3456d2d291acaa699a0db060d5909155d3b15e68a4608b2845b4d10bba9a1a219e69aae31a1b4bf13b2aeaeafa7083795d3acb78cf0e15dca99a61e2468970d3284558bf0ae9b6c382bcd115915733c6da761654ed790a994d5e454cd138414270855ce15dc1a25796719d384d2ab22ae59c678db4ec3c56d575232f535)))
(br 153
(br 154
(k 6 10 0x13ea1879aae54c0b08c93ac0d367d61384b56040af1e6abb166e9d63025e82eea6b022c234d573855d14709f0a39576046055d324eb3057d0469a62cc61d5315330e6a89f14929a1aaac9672acf1)
(br 122
(k 8 13 0x3125b4a985a89f06f9a6a38a695615613e6e8a395334ca95a41c25985ac5ad6d5241a6369751e23354d2ac534b682a48734c5583c4d315ebba9a1a62ee3a97d534a95b56916a1a62d25599a14d2cc2a4cb08f34c34cab6042a432cef19a0a90b491e66aee69aeaa3821ccd1692a4ba851c56ad2b6821cb69a65d4659dea999215634c32c2f4ab0ab22c3bd530c727c2ce6589b0a734c558c70c727d6d3c464c6faea0d30d35d42da69869aeaa990e27c26c2ee116a3ad237c14d5a4c391e5d55334cab334d5)
(br 166
(k 9 16 0x2bce10759262bd9506045792a6e8758638b715e708658ac8ab2bc2bce1355a52ea4e8bd5a43242dcc58638bf15615e694b7254e10ac854cc7254e109f05fce167474b2a5b8c0b0a2d62b228e89a6e50434c2bc2fd772ac2544c4ab504b70e11960b7564ca8e12bd693543842dc9518b3ac16e559aa6493a1591411a6709aa5eaba11311332c34cab1692b23cc2f56b26cd50d5294f109b95e55cb98bd0699f251c51cc91371ba0c3ad65a4e12ac2acc927c32451dad1492342bc699693e4b716b2ae5a4374af3cc28e1c2558bf0469565b95e2f42fc604853242acd35dc3746485793e2dc2fc6585495e7987897a52b4a0dd2a42fc698468708c0b0e6e8604e11813e57d1af26e6c454992a48558d296eb992a3020309566e85b9c24a8604302bba862fa3e9ba7995e32c62ca18d784fa86c097731c5b85b9a6694468bf0b30b7574384ab3242dc699f2b984389f0b59c2559530d32ba79a6e08734c34cf33c4856541626989b95617e34d690f31560bd5a4b9b5a1873ac9f05ead2bb862d6954cc95d43bc136558b7196b484a80d61224d9565e87087b1e65788996d32d692fc2acc904d8f315d2ace116b1e6aca6e0f334c26c6995609b2f421cef32cf1354cd)
(k 9 15 0xc10d316e2d42a45bb4a33ab69d61a5254204b517d2dccd051d8b27c2bd770a09772d654cc70b713e1e65799a2ae5f8638af0c5952504bf04fd6b2ad730698a9504b72159504a8ab27c4fd831952e6a08a0aee2d250547062d6127c5f8af5f455d532d4e116d1592da16e1e62fd372827090a16e2e632aa482fd951732dc85384385812541dc5085cd95214cd32450444d470688c12bc6982bccd2fd472a6b48988af16b384070aee5595e5ba822b2226a3a6ece8192bb8e11772dc2dc698bb9c233ab6a8e58c4c45dc2dd312ad7f5041562ee4dc8d1a68999509b96a708ba99a1a53857f5ad490d31693cc5b4ac99551c09b44d3708734d6b09b0bf38469aee2da26267cd309b09534d8b2ee2bd9b55c38414104ea82c195edf8ef1770a09772bcab5fc9f96e0284af274b695617e0a0b7e578bf2acb70b719a65862cab34d6b5ccd50a089f96e282a38d2aee5a875b0a2e65a416e5fd130b3a82b69635ac2dd5917316d50462c5251317229266ad62d65cd592ac1675b42ace15042fcd35dc26c3854116d26e558a08e119a6982fcbb99a788698559c25656951cd504dccd1562e4d554cbd))))
(br 159
(br 120
(k 7 12 0xb684394134d4714d4bcf514a6483cc5aa7a1e60b13cd6b5341a2798ab5b4324a389f16d2f55d3340a7534459a650c779755ad590c7aea5a53114705a9e60a397ac8ad666ada14232c5a4b69262c45b49f1634bcf502ae5a4d3335592c604d9e651ccd5b55d3545044b9690bb3245a57305ac5a56d26c68c5ac9b3bcd55753b)
(br 155
(k 9 15 0x19a708574c093a18e21cc115d2d4d31520c92a4ef2f68e810eb497b34c3987f1362a4cd05e93a2d25eccd1812e6ae8c098b2d4e12ac3126e82a45aad20a132655aba70834d5d3266a8f524c2ac4b8b4b0612e668a3012aae9424e85099a2ba16b1cccd2ace10668c160c334b30a10a12ba1aa608dd62466ac64d87a8d12821752ca18b29c5357363d951be0b2ae6c7af2668c111d08e8569ea23ab993a136c7ad21562ae4787a89b16917ca717318d1a2b28d521ccd5ac2ae23ac0b1669c31a525a71a76056311d5cd5d34c3042bac290a15d2857506494e366142c4ad62baa092a294474a6850aba6e8b59411732eaae8ae94158cbd0b9ad6534ba9ea1422941428eaea19b5d4a69ea669526d8668b9a9a1a61a6c08bf3741ba2a58906d8d56255703126d98254aba29a17963d571a7574b78548ab99a2924c95d08709d26cb55acd34741620cd22c265b347422d655ac68ab22e63746a88e96a0b5574b5863cb52d69e84e9bac0810a1424a8b55751d2a434428454aba1425aad2165604bc88e8b49425a8ac965173604b58b5574cd384f3)
(br 160
(k 8 12 0x1473542fe17ac2b6216a6942ac4ab0ac482ad8318f34c6cd73354ce86a826cd536c6245ccb697f63cb72d6b1a3a5940bd3549d53406dac64b8b505ba8e28e5a9a67a8354b71922c6698df16a16b2dcb3863cdb58ca91a51a61ea6f8508699732f4a92cea3a3aba80db2aca912a3065cd752f45a8312a485bae64a8284851730c716b34d852549d0c196b5246253b16b5ccb53845fc2a5851971521c2ca8b59a64a86996a276152caad65fc67d733062da2559521460cb52ac5b5753240bf1565a9630b512ac29953845ccc28a93122d4eb064952614264b51c2b69ba19b36c7084d8ab055936b68b5855ae6698b74741b617eb5b1a31ab98b689b1c2b4a760d31368e93116d1562da2acb74ecb50db0b75ac2d42d58d4ed633555d)
(br 180
(br 110
(k 8 16 0x5347a85b93a4ec13a1523554d3846551d2ca0cea8e31aa69432a4f55ac152708a38a394d2a4f52ca6889d9be1e660c079b12ca92a594eb0c08a119b312c592a16e6a9653855d0c48ac8c0aca75aba5b43546f96516b16e53a3a608302b58a138405bb66c09c24ed651ea14224c55a8e2dc9d96568c16e5091f3225b5952d662cb396347412a3024ecb2956708709d6ae96a11f5342ae8e94d5ac1a4d11a557450823e6d96b34c2542b4ab3842768f96e2e63e87996b50c50aca18f16d0a95359536c2dc69ad67a8a18e11e627c559612d4cd)
(k 9 14 0xca8b9853956b58df33416e988b28b69aa66aba0cd16ab587999b3161c2b5aba2c66fa7a183614b2833458ca936c534ae965384a70cd1952ca70ad61663acb50ab0a32d4df0ab01cc9d9564e9de13a659aa8e86685497619a0a92daca9b60ef5cd6b16e538a697511a688b5875a8e5a9ea1721de5b45ba761de1965b99a156708708b69e60cb334d50d526c19a6a97228e3cceb0cd2f54d0ae96b2ca708d505aaba79a7a14714e1deb59aa4ecab1e6324354b71521aa60aba15d2d6354b73343545b96a06044f254b796a1661664599a2ba2d4a70b534a30a4a861456942ca952708a38751472d46a9be8e97e066aae316c7a3a31e2ea63ccd3d43047547c668a10cd59415a2a58f18f10e669ea6f8c78df5e455c23a37ae6ae85e8b29ea688ac866a9a09d56462ccd354254b299f16571c5659d0b12bab9a3a0a90cd354f50bd1ea18f62cb9aae8e87aa9a14e34460aca23a2b26a973574db0ae9c22b25751d0d997a66862c66a9a7a86a91d05a95a594f558cb75ac254b286aaf21593356b1812d45342842a4284cd2d55714d2cabca3a12a33467cb99aa23a5a8508c0b3eb5aba79812a5e4b5a9a668bc8ab9be6a8468b58df354f50c0a7a312b68eb1aa2da6696a1be2d6d997b2e610e0f567c8b68c2541ea6fb0a16e548cd65431ed196f189322b58608ab366b996a0f53ac6f8334b167c2acb55e51d19b2ce5ad5d51cd3))
(k 8 14 0x4c55d0b716b1630953ad5d5345a99a0cd60430455ca75d416d604b29c25a82ac5a83f8e104e9de354ab182d8a7610a1d60e12aca31bc2a4c136c55c3bcb6b3e2d56b5751d05d8db29c3345d56d0cd534a90cd2ca604b696a7a86d834a70b16b58b58c081a563c8529c34a6d9a2ca8c596d5ac5ac79aba66a9a15729a53aea6c4ab8b50669576cd8d1752ba55d8b18d16aae9492acd532a5d4d296d21d9f5ac62c32a669b6c785a96b29a19b3accf838250b3eb5aba7985accd049aea5aa8e8e829a6a96533429a6696e19aa38a396a7a9a605245b56b6051d2d46546047a86d98f25e302b5b2a152654d153416b324f55b468c6cd6b0d116d5ac9d9631996558d594cd07984eda519765433a9daca5b87996516e699d61ad654324cd5b46543166549530a2d58318127662d9b1c116a3824ecc5b0a316d2ad616a0b52acb73541569d963594e1574dd)))))
(br 174
(br 106
(br 90
(k 9 17 0x5baee58c4b89d99f19e5fce12daa08c95cc9a85fc9313b4d5370b5a6e47c4b9362a6356708498b74ec51c9b5a42844789d8e116e5793119a2e42849893b26c26d1f48c4ec4685cd6317e5a4b704c4c748c51cb71235a4336b4827cb496e91a761232764f85f9269b93617215e0d64d93527c639e66085e8b58668a39365e8cb2ca19eb991f14cd31650b90832a69d89333c2e4439491bc23c48ca39725783e86e95e10a2da20caf2342e6428af3844d93e47c5cc2397b0e11c422cbd91a26c698ee26a1ba32caf06f1532924f8930a72ee24d650832bce119a2de1372bc91a924d857a3e63826c26c5b8fa23d1308947429c4d8b291e7087489b093384af0e1334bd2ac12651c4dcb48c92e6bd88fada26e9a8b68bbae65a4b74ec2daa085b9a69886d4b6a821369ba3a16e4dc648b4a8e66ae22820bf3125b45d93e9d9530cd1721568985d9932261ba2daa09372767996326c27c2fc930428bbaca284a4a8255c26d3708f4ecf33856b067cf31491be559675acd31921a613e34cb913d2ae2ca4f84789f09f3354916d26258d1f0bd93e6253b26c292699c21e604998ebb86f13e4ec9b04d93e4695e9182e69198344c8e97717358c5ac8e9951ab32abb85e97f58d49050a4613ec18bb995246a4a62246246b18b1889a92b5a7a16509f5cce154c0c49265788992322c1764993ed7a765b8285652a62a67086a577332ab83cd572bc4f415ed485953d6647d0bf1be13e8fada31659ce104da46bca762ae59427c26cf14ed314d587)
(br 120
(k 9 20 0x156b985ad4928e5cd6d16d26e1235b55726c2d6b998319e3cc9bb2e29a1825cd495ec18e132ab89d3cc2d6ce9772fe2ce5fccd860af6ab8ceb16919834d4156918cb1e6324a395917b1872f6798624c6ace5dc33d8b48c5ed834d40b48fa0fabdaee559de0cb11f2ec2eccf149316c4833d235e45a45a4bb0ef13ebdb7a2f6624ce833d235e4de9692bc7d09ba46bd8b5aae15ec39790bdb4a4d57718958c7d0b59264d426eb595730e5dcb197948c996a419e2f65d8fa12317e4a932ca8b18b89791235ed575646f848d87067a46bd9164d8468b99875ac48cb5af630e326bb9630b1b0e2ee61d235ec48c48caf17e37cc3aae4d84d855c9b24c2bcad5a56d4ec0bb1e6bd88b2bc658bb9a62de1232bc24657a76bb9532ae778658cdace54c5ed3b0af0af18234d9b55d3519319e12a33667aae60c6742ec5ecc717b5344aaae91891848d7730e69cacaf63362ec918bc93237c37c5fb0eaba76063a9291891aee4ed6326d3106f15e37c0fa23c5b4af48c11e91a765d826ebd9770b5a6eab93e2d62d6a49560bd93e5d82b54909f2bc5098e2da5ea4609193e33e4997632c26e4f95e13222cac97e9d93604dade9184d96f2acd344c2d2558cb0558af2848b04faf653847c8906797a07b31c2f4cf1232541e49f5ec7d16f1234ec5b4a493b5ac8b26c4eca382bc5e8a148c9d9360af48c8b3bc159284cf2a648c48c23cab29c32c5ead217aa395734ccd)
(br 102
(k 8 14 0x2c25ccef0c72d25b82dc30e5ba7627654c79ab21de276284e12f654c9ead611322d475a4bf0c908f94ea6845a921e6196594a6ad6316a99775a41be558b71692c66db0e08b55c5ea8e69826d6b05a4ab916c5ab258d5316f36c1566f8bf19eb585ea8e69862d5316b34cef1471a63cc1e6b485e8c75acbd9472ace14dc26c51d6909b2fe4d8f20c126cab0af5a46486786393e5085d85e9560492f49b13e46af607926c26d6911ab68638b7384634508448c10f22849b04d8aeb485098e77815624af6172369570bf98217e34d570a4ad617f5349b2764dd7b18ed2857869aae648578bd5a45ec698ef284a71692ae63433a578d316914d26e5791a11a1871e44dd6926ca15ec1e42bd692dc62c5249b0791429d9de0ab16ce689d0af2762f56909d8f21564e9427082f49dad2b68ab93b05112a4482b2254892f5690951564684f8af0468b72bc951563c85cd4d0ef30e9d8bda8e4c4255572e5a522d23)
(br 78
(k 9 15 0x2bcef1132e6384dd16b28e6981deb9a761a644d471e69b844d351c207d2bcef11334c4da462da2622fc5e89193644cd31c2a089191f3ccaf1de918dd04d96e5b5414ec2ec4d4af1352fc17a919a68983c8578d316e5084a85fca10f25b96d0a116e69a828e89b8d28dd282060936b684dab246a762765042f4d31a54d51309b1a68e8da0af3742fe5bcb70a12f52306996e16e558df04d96e284af504e16340ab6553b026c79b0e9d8e113b44cdd079b0e6981069d956276a3a6e1162842f42dc374bf1a51308996e3e83e8c2ada176ca85ba260a12ad591e62764d95e19211a4d8c289b2853106e8a112a5b8bd385235ec48c2b2b99630b99560a11735ecab126aca463ccaf1410ab2dc69a3a29226e5789b048d872bcbf96e09311627cb75cd1302d657a822ce1412bd772a65bd231594dd9d0b5a824dc698b182494291a9224613e2bcab12316e1932bcab50415e5dc4f9566e8d35cce131c3bc27622657b0e384dd02b44aa3ab99131c26983cc9b22617a708af4dc33a9a89aa6217b564bb898ada4d867c4d9761365fa762da2bc32a1ccbf0de6981e56d06f5ec9b44c14e0de5098e2bce148d5709b9532842fd131c24c4226a39232bc1933bd230af0f362ce103cce12bccaaee1412bd6d0bf15e2fe5ba2617e2bd3167462cca85baee15a61c3849547434ca6913063a6e708af5642fc3bce1226a982dc70a3a23abb857b2a5b54119519d54d315cc3cc51d130af1a62b448cbd3842fc5e4608a3942698c947454d3155c1beb69890af0bb94e5f8df26c1161f5af07d2bcb70c192351c5f82f691a8e4d8558af4dc00f2d296e3e8bf26d23192bb9de0c19773bcb70af2f4e14ed69)
(k 9 17 0x558f32764749888e8a98874c45c9a611d5ac55d5916e0df34d3105f9be9e86993b51c4ec4eca9a6209534d1d325691572e617e1e60b71f4bb07d2acaf0b713e2fc6f9369d851d1307d1a556426c5fada9dad26e859427c63aee142cdaae0fa5ec2f6bb94730e2d9690c391f1dc2648d17b33c5dccfad2d28c496d55c61c27d5707d67c55ccf17733eb4af29d833cbda7631d6315717b19d0bb55d3556408d67d595243bd4717b58c5ec13e5d8cf1569a86896e1695dcef4ec1325e5a931667c5b07719ed28c39775e4b49571f4634bd9695b41f45ac9db1a1a55257b1932765e55706f1de5089dad217b4f42854931d590bda922ee9dac62f655c5085ec5b2344ed692c6989365784f84ed3508f34c5e44793114219e5e867a764d9320399425f94e0499422accf13b2ae4d8fa15715752464d4726c67466cc3a769a8bd8a498e5b95e8989d86983369dada4daae03eaca9d816e3ea7658c98b4a2c650af62ae4ec51cabb4a2ca5b4abaf2b49729181deb2877aae2bc64cb5a6a2ae12333ca395e58c9b56409199e3cd890d4aae6756b26c312919a633a9a95316951c16f284c715734d5944c5ac1f4468a155c67d632d20fa5641263cd575ac565794d4136b59572a65ccef01f4d49366785d93e15e55af61761732ac31255a467781265093e254369365ca760971423e8478a109b254d309b0d351d7b47537)))))
(br 154
(br 110
(k 9 15 0x3026d99f1230c495235ebd8a34dccf079982c3855c519e63a4bf1be09333c55c9d1925eccfb0e167316ab97b5f4f30b3b125dcbb13ed789b2dc304f319d0a959ccf5ec19ece84e8cf192b38cdadaaba4609f2da798bd2d408d2f45ecb399e9184a9e611a2465e8c91e64f94634a0da64864946c195e13e2ac578d30af1426382eebe9d217727659d7d6c45dcc582497a2ae57862da50af17e33d7d4ed61074b165f4c3aca316352b296d6642ceb08a11771e631661ca31872ac71604b51531b118759c54cb3b0226ece8459425685e9570c3b165dca9b3aa6824c9f15e1e666d5709f2ce9d8b3aee17ea9ac2549c219f0cf18e7881e660b5e5357b0c9afeab87993a578579c213a304146918f32bd9b0e11575c455d8b2de16f48caf1575fd375641c47082bc31c711162fcbd06bd812769196e5483d9530ab16e2fce10e11232dc9f2d42762bcbf16a2a62bc5ec4f8bf4ecc116732cf30a996a59c5ac5acb517f64c2d56f13b16abda6e1c2316c087d2cebe99e89862c5b5bf3cc62d5327633a30eab8af3165ed371376bc324798a987d36d6f14715e0a916ad787995e3e8e92debe85dd8747ceb)
(k 8 16 0x1312ae09914e2bcc902fd3b2a4c082a58107b4ec2bc54aae6484ecbb95255d7d3840a99572853136c698d119260a4630213e3bc6f8e91a29d8c915e15333c5f8ca99d276594bd854af217927581324276604a95f4e14dc1615dd571d64c404ec499a2899e63247d302051869ad6ab8b2aa6c59472aeb08852a62f256851dc52858109b12617e1eca31562a612a5f93e3165e4d10bcaa63165199e9d9c22d619e9d9132bc32455cb79e61c2a99d69b81f53b0af09e9f560459d3b2fc161254bf3022da5fd575dc2845dd5754ce148cb50a999e19e0ab33c7995e26d3b3c459436ceb0548b5385770e144c1466d82a6bc93a5bc2a4bf3ac27c6795e44c302508c90c91421465f89f2a417e54aa60e9594bc9812a613e166c093b584b5385370af0549425dc3245dc9d059cbb97e9d84aaae5a8ce9423d822ca919217e584b554ce148c5f4bb8aba463360cf28d3b0b693e13b5dc146ac93e5b4d148caf3c4bd))
(br 142
(br 155
(k 9 13 0xf310a2545e8758df2345941924c92a2f4d305082846f254db0ba83a9426d85057534cbd0be8d317e12a468a1654234b3276126c592a17e5e885189285853841a1524a692a39eb0828c6f604b98c5a762cc5092a08f724bd61419351cb59533bc66d975d4c92a42c26485e8284c73842a47942a47d6541a6ba95a64834ce117ad290a1722926387f156a396b077b0e2acdb1c25e8798db3041de3accb87094234c852f664b0a0c73842de709a62f40a13bcbdb2a32a548284a734cc90d30d3142708758e10eb3bcc961495274192ca85d4c92b42f2d28c91421e614e6db2a328695751d432467833cab08515a284db1e6698508c91b6778558be8c9156284ad385650cb8599b6538ef0cf5ec953342d6698c717a33c6486785989b27c2bcab37c2846793b1e630eb5812abe99e18b2554717f2fa798e48955ad890ab18b2f29d8af126d884a83cc7d17b51c18e3e8d35ac19e3eb02e2864af2428c48c99892cc28ee29892fabc9955840c497e9db160bf3ccb314727661c4ecab2a63cd790bf04fb025a47f284ad384b5)
(k 9 16 0xb516e16e668cf1be0950e2926624b69a52d53b29a0ad2da254b534a346c28cd51ce116d34a254594ca838b2e0eb2558516d51d5304abba01bcef2a4950559be32c7596a3880de7792a5fa761952554d06096e384778548549c23354d2924edcf024ca91c4655a965c2ec758ef19ebd92a0ef152a6aea177362a48d2b3e2ee54ceb2f60b5a92caaae0a35dccb870b0e182254eb2f62f6b38614ef67d3b0a99d61de6d86b4ad1672543e9c2a690a0ab52475833cab1d69d96ab999232a2deb9815acbad2b2832a5dd693245b96a09516a5cd5766c34eb9b0e0cf5dc3cc19ebb8b55bd7d17761c5f46559f19f2de5aad6a480ab6149d05b99217e2e4bd61c33c8f92ab98d28c90bc98b2b44aad266a9a0b32d42cd6d04a97ac2979149064aae5ecb0aea182c28b08598ad5242fc9314232cb55f54734c17365c8f93b36c2ce6d8648a11de23e59c509b6ba86148534cbd0d890a1991736c485167292a68cab124a9c21730b70a918e37d6d21436c95324254214a10953a4d30db047d6d36c624eb5d4214d30638db614952f405395632450b0a5b4850c705196e31c16eb9b2a648cf9a64a9c24e80cb16eb69d6172699922ce0ee30ec4a922da59cbf89dac24982fee2a924283893b2bc38a988e2ace2c259ae612a5e8c487d284e12d541))
(br 110
(br 178
(k 8 14 0x2dc34a91a924dc7986d811a798c92bd7b02d93e09f3cc234ab1465796e9d8d793b04dd593cc5b9a61b62b25bb4a2fa2dd890f30c913e9daf67582fd3b1a62f467827c899531d65047d2dc2bc6253b0ad33c74861c5095a2764296713b2a67492630e33c69ad6276276b986bd3b61ca98b59874f44ecb596350434cc397359cb703a5415ac9b9530cf4ec33c33d3b62c0e22dd412fa4f5672ace12d411a4f8ab1a615a2145ec952d21a2304750956944f427c459694ec22d4d07f3448d13b2d4b70830a116a254d30a109b1564097d2b2468a688116a22cb733c35247c50b2e182205a536c2ec23425475a9225c5593b13e29cb73242dcb385f8ab16e2bd9d1422d42bc61c2dc952d65a86383e96a559d26a4ca94e2bd8b0a7674564ab16b5ec2ad814dc27c538af15618b29d37534664cea92276534704b5a92c390a1690812d42bc8b1ac1164a9d2284ad384cd)
(br 90
(k 9 15 0x10e1f42da4c9362da57817e4c9369d86989b2f44ec2da898fa5584099a2763ac44c7b02849b15e1f53b149334a393e1874ed530eb07d17a8988fada2bd412dc1c517a2a8d297b03897ac48fa34c2a65e97314159d6d44c1a6508b990a6699e0af62c2843d97728267851d8b27c62cb393e55ca494116e4f8b397e14667a76e2848d675057307d55ca4b2a0a901f5a527c7958456afa0b48e21c8610713626241416c4c4b0ab38b25e827ca082b8a9625c52849509f0ad2ee1234f4a4b12214a1056afa079aaec4a6e1815ac605234f58b0a48b1ae6d7a822460712c6b9a82302a3ace1372e651d8b54c7f06549f1a6b585fa8e185173655412dc0b75cd4113e1e6ab9370bd12aa382dc954ed7d3a45f4505231e60bf15c9312354c54c6253b14916109d3a5732ce2e6b185f8e94ed412dc0b728c49a7616e5f4a49373cc2fc57ad62fea993ec38bb89b9772d654d810a9a6e5dc2ee74a82b98678af4ec13e33d4128e24651cb995e0cf13e3889d4ed672ace1)
(br 194
(k 8 12 0x2ee0b74ec509e613e2b2509d644c27626c2dce11ac385670eb1c2508284e12bc4ed1f2742bc5e9e20a13ac7886791308d3aca90bbaf66242f51304f9829db5209d936bd8608a911f16e649d6c089d829aa099e498af0af62c29c5244996e2bc524246a095e6393a1413a4a13849509d864aee54ceb0bd8a93ac5ccc3a765495eca86bccd89b5ec30ecb9d6c085dceb1872e6c59675b432c608cf0c39525e8b3ada898bd857a462f62bcc913b3049bab23245f8cf4eca3859d7318161d4d18729a276b98a693b29d770a715633c4fa6e33a2e69b8684bd18b6045dcbfae6a682fc9f15e33d3b66c5ccb798754ce11b11a60e92ce638c9142708b38a1070ace898eb0e09c29d95215247d6d50485)
(k 9 16 0x9b1a65f8af19234a5cc4ed872825b84c9990a39d664ada0b734cb69b61b628c578b70b5a922d6cd8c3aee15e2ce4fa9a2dea985b94915e48c748a1504c7384674798678679323e8a68678c7505670c70b98fa1475dccd8b9a82e4b3a62c61cb98e48af505673840f65f83e95e2dc5189b89baae2ce5199e12355cc94ec0a6b0e28ea08a0a6eceb927587588127a29270941284a90559e62d61e65acb7534678bfaa636c2bd3b04096e16e5ace12a633254cdb61c2764f9870b99c23cd776940b5ae6a69c233c534db66c2ac5b8f31495ccc907f0bf28e524579c21e632467af61493846397b2dc1f49b07f34c47c538648fad28524e11a650a460db18e33c578bf3843248d0ccaa669a6e668678b98aba8e7993d05b8db3343ccbbb5233a17ac5a8e758d4ac608d3345e8a393d2dc334cf44c2f43a48d05d93609926ccf1f423e3e96e11a5482dcf313e11a678469162fccd4ec62c15ecf8578856bc5e9570bb90a2f462caf0cf18962d576754d27a31655c5ea8e524584648bd045952678bf4ec152c494216e2f42bd4d13b524e938417e0d2126504a9ae628e34ad25ecd2a7667a260bda463cc31234a2658c4ed4133caf0f316e7583e8a13242dc55d6f0b9a2626c18e428a132e52541116678678a098e578ab8852fce10d30408693ac579132dc27ce92bcb3a9a54cb71b648d410e955c9e84f8af5242bca131ce117315328255cc0949384282708bf2a49d9924e819e2464d95e0d2558bd9762fd3b3c410a3e8a123e3a42ac9b9492d2292d28538ad17eab87495e1d2509c21563cc5249d96e0b73cc5595e2c66785ba3e2a623e33cb722d970f313e13e468708bf2ac29a578bba924ecb705cd4d2ae4eca48fa4dcb199e10a10ad48bf0cf3ccc902dd3b3cd1f5eccd65495))))
(br 158
(k 9 15 0x1b634a5d4a917518119b5d4a93242a419228585385230384d32ea2e4b6b4a2766c58505dd9d362709752a5411372262bc2ca649d634cc10675772767086046759b152708ceab21d66082a4e12dac4b0a19e2bc75acab486a46992a5d4f10799963a46f8799a62f42341822a47d3ac5b4698af1d6988b289bb025a45b48d2e4c90af1410cb324eb2dc5846957735a157695891a527630ac08bd5ac2d65baca055b12a39631895ac625672c630ab59532dc312b68d284a9a6bb8ab51cbd16b18d30a624bf4ec16eb58b59d2b2a8215661c705853923026b56909d9815a4caac26482d6b0b4a2d6c28b5b2a2f654c27d6b6042b474aca18115eca8bd19530eb585eb0a5958909db525a4c28598b29d2c08bdac264a6e2ee6545fd530af62451cb196b1af312bb8bb9892b54906bcc3b12c09423126b42548d167185254624b0b4a58cbf1929d828c4a89b1a52cc694a9584c297a919c25a832a5acb53846d8f3070a260b096a7096636c79b3612a1d25a91a02d557654e10b534c7797554c3241662ace915a708db0eb3bc33c16a67ad62ae6d9a605a95a709e6b285b4db2ca19e324634db3bc594b504ecbbb4a34a5e995584654ad3852319504099e2da34cc90679363bc6997a54d7506491a5a9e2069869b461a660ad61de918f35941c2b29612e25a8778649c234c609a52c217a5947996acd82c26996a34a1665a97e3cd775a4cd)
(k 8 14 0x2f6698e107783bd972f615a70ae63e9920559c234cc94dc524cb8a495723e468385572e65ec2bd9717747d691491490492147d23e6492a24632455c33c384af0e15245a4185132f48f91a1575ad1328e36d370d4ae629cc92464f9630bd0cf0c92dc55ae634d77255a50f30ef48c6983bd233242acf104a8853249182f49b3c49f0c95dca9aea34a1576947798148c2d62263cce16946da6e16e1a62d65f9c20f35ad775a4316604e12f634c918b197b1776c43bceb14eb982f4e114eb48df32565))))))
(br 120
(br 154
(k 8 13 0x1770b35ac146688bd86e8b31a2b599e655230d53cc15216a4f97e2f42fc2bc5c4b5374246b597a6785a9920fa15e6e99617a0fa2da798b896d2f58d2fa6885f45c5370a5324a337c0df694dd16b1bece87997b0df5c55915904eab226e3e8d15ac5a8df63448c344579910cb66d8d1712d426d871beb69aa9d85b4a71be2da04ecbb61d6d354b50a73cc2eeba96d18d48c6a99e98853811a47ad643816b675a5234a69a208f34c6586eb0e29c166699774ec9f09f21d232ec578cb19f2762464f95328cd12f45886752309f2ee2da5dcb316d6242ccb1264a98589be33a2ee5c4ceb4a534b68625a55f40cfa465e94631c48caf19624610e2448d26e5db1a6899e0ce95e2c4639361064dc5ac33a68ab21a2b6a462da16d27d6b09f5dc9db0e5d8cb354f5)
(k 9 16 0x11a898b686fd6b30ea49360919bf29d494c4d504d9aa528578dd33c22634c19d5b4c3a464d9aa30e5297a10e18726c9f0b6aea2e6778a703e88d524698b68a72f4779aab5854c469e60b311a7993e6899a19a17a37c6699e2862a465417e5488d4c4286ba99a6796a19a11a50cb696a29cf30658bb1131e6382b693634c77ad612634c4f8989e65384f9be13e30e5e9432d4d54f42865b45dc598b7aa629cd321c07b5dc8f1469d8b685257709933ab69a25d431e69a9a2da534cd04c9a66e8a685694d14e5dcd32ea64a461a2534598234a68ef2ec5b4b33246f93e29a58834543292177344b597a17a4d85ed6b3343bc4ed890af6fca31bf2ec2ccdf1892d4624919775e5430d9979625495f46cca18df0ef5ad3d0b107785e93654d7926419d48d7b1232cd6b19d17d14a779a2a6817a468d63784786748d3452319b3bc344c5ae6518688bc9432d4830b988306fd775cc7f3444c851cbb9231fc1fd712d46245dd9d16233ac691a5985dd430b148c6242e2c4a460d148c5f54367453573234bb066cbd0535792f5231624c936b681812da9e8bc9675345acbbafa5e8be85e8bb5dcc9264d333c2b230e1232653b1a2246a4ada19e2f64fa9a5d8ef12350c2ec13b33d232f42f54d0b58bb4f4246b5a9a3e830e5d93e5385d9be4d8136534bd14d2f26793213248cbb12329cd3354f5))
(br 180
(br 122
(k 9 15 0x35450d230d534c4dc1769e93b0bb4dc2ecdd29cdb12312334cbd08d13b28e6e85e8a39b66982c5894dcba9a218937454cc9048ca9ade1766490e698698c92342f49f0dd2c41761bc10e5d97a15a2465acbb234d31b31a6b699e2fa4f40bd26c5188b1664385993ec989e9c515a62581384b50d519e36c0fe5a9ba10e18f2ea5c9b6354d337c4dc0dec48a3a9a698379471961712d4d32f416a698cb166087674a697554c63c77a761764f9922fa1922fa46846a9a1752d43797a69a4617327a5d4c91733744f4c784f4d35ac0b163d874ec13e5ad7d53431e274bab3a62c6753b262ca94e29a34c29cc95e41a63241962c5893757d189534ba9a206d0ea0de569a66f9b6548698166458df2d646936254568b534ccf13e26e58808d26ccf34c354a39420ba5a97a02d48f2f4538234b533cd348c0a929d2305946910e6f8598569be1a243aa613631e3a94e1be07537c479366a9a613e34450cb12d663cdd36c3bc3bc3bcdb0ca9b65488f97708f21cd329c5d4b5324cd)
(k 9 15 0xfa1022b4e12d42847093b33416aca85a85699a6889d9bea182fd3b2ee17e3ccc78798bf51c61c799920e14ec6697a0a91b334ce133c176c39aa5a8255a5182197304d50e11de668ba8bd2a40ef354c10bb2f45482fce132e3bccd68c62458d9718b68cb506cdb517761ce10b55946a8b28384c917e568d51de19e6999ae0ad619e3842ca648624a9384b50cd3e44eca38f9354136b28284d3354db37d3d0b29a619227466864aea2ea69869b4a1c234c77acab586485f8cc8a397a26e51d6b34c8b3540c134c9519a18b06daead1ad63cd3d16f16b4f4d51a31bf5ac17e79b661a63846a81a4d31521a6669b6c78ca98119aa9a6e2ca1c26a86a9de9d94e1de26c2b44f59934cb88354b5a7a2ea9b93b19436c34cd51d40e09a65684f9de66aca0d519669a8e6f83256d02a4ad366ca9c23541a6798e0840b4a708d51a32d6648c496b2f53d1971261533849f06498f54c34c34d8f6cccf09b0d324c284bc9c20cf654ba95279a6e01264f9766a93637c32a6e8649be5486653d2da5e5a50579d60bd334d28c4b025f8cf08113e1ecdf3853b06e95209b2fc498a319e708605c15b432cdf05f9c2598694ca854ada5ac8708f24c6f9a63660cd1fcd31a336634d6d5e5472d51d08f9ba05c9a66d9232ec16b1c2ce9aa2d64a8254d5655a50b5815e3e967654dd2545e4bd2a413e51c354db2746e9be05f9c262dc131e69ad61f2c3838477ad65e863ca395337c316c7ad6ba869829cc917e3bc102569a6b2af21de36c918d30d35d4595a53443447c8ea85b4d33e468aeaca85f8549925945ac694d10db37cd31d4246708db1a532e14e62cb99c23bd950919a217a6db0e23e31665d8f1533bd6b25465470423c5e9a6b5851cbf192bc83e4d337cd53354d))
(br 102
(k 9 19 0x1755345d96d0db23a08736d4d29c654be96d2ea5a8234bf0f30df66c37d8f1475dc23c6fad65cc871470a912aa68b59ea23a5a8568ba8ad3d43d43d54d22c664b2af223a27ab284d9ea534df5f4cf0a723a17529c3f88719ea68ba96503aa7a6f837d653d43e54d0f53457d36cd30caa920c79b634a79a92c38a9836ce11a6b58b58f309f36cd106d8c0aa64f8458d130279b0ea686da7a07993b295870a68d130e6d9ea2d56d13b05392a9e8b58689e633d4d0798e122c698528a6943654a71bec08a4834ccf13e3cd3d2da5a834ccf0a71a66d9ea11d5241e65aa7accafa1814eccc84f94d27613e31aa69e6c3868a86b29ba179654ac8aca7a0c916221c67858c6999ebdb822d6ac8408ad08133a2b4c39ba708a99deb2834d590d30ad33c6daca7a84f835ebd93e9d81526f966678ef1b60598ee26cdf067ca736c8715317963c6f99e69833c5f9a627a594b53cd8d0db3360e127c698ef5ac34c384384b508734db51dea984a8dd04a8bd34c0fa6e9c2da8ef59431e5c4ac86fafa16ab5b6a1a63ccb993b2d57d0e15ac34cc908536d9508514a565a502d4cf1b66985e4ad3856504f9be77a3a19e1712b5650ef54cf50ef2a614e37c699b60df34cb999e11679a9ac0814e6d9a644c2a408b354cf34c77ad61b6cd8c7869b2e799535d5370b1b4a0d32f4688d292ab58354a9ac6c38b5b020e167434c6497313ea48a919709529c34cd10912342bca96359506793630250cd30539a6a68899970d150d995942a45acd35d450c5945ac549955d54d16ab685248d15206648d354bb0b19526d8534c91b631e439a653833c2ec8d35422629acfad6698678d51425e91617a2ec598af13e2c4d10ba8ba97a087594cf34cb53d523)
(k 9 18 0x28e4743ad5311d11d0c93d57d17a6984a8bd13d32436cf52845f82fa6d9ea1925ad1d050ad634cbc97a9b854c649ea36d230b6aa628e1922d654ccf3d4d307a99e9b8d50cf03d4cf2d6be8649e63545f4bd34cc3a7a26e9a816f2f4f534c31eb69aa91870834d6d2b41b12b4e10569c2678eb5f42ca13e5aca98c499e17d254549352b53717713ec39c29e83857d0e12ca0d61c256a6e9e9920152c4a7a9b9232e67097a1470b3384c90e118916b2cabe8b29755dc2b4b9aa6679a62da16d3242b4cf1532ca5e9a6919ea1d62e64f4a989e9e612a5cc316be99ea398734c32431e678931e66983256531e654b59791495f42922a4ad16b6253d179584e14dd1d0e105f543524cf07a9a64ec7087095a0cf1893d5231bea1aca30e093376b2a6e2ceb68654f32a61e6b5879a3ea48b69732c2a3a3a0679a6b58d989563c33c384a90a91c24a8a50a199e4fafa0d34dc33c953cc4ec5f4cf16b54ca397a1c21c29d8b593ec3a7a0295673ccbf1760d1ada9193733c33c5797a2da2fa595b138a0932b587187584e1065b124ecbb95328e75a6a6eb025a85a86f8acad69b8be8d286d9be13634cb51595ad3747426e5246f8b5a7a6a86a85e89f474b506fb0e5cc4ec5ab4ab69ba05ea7636cdd05bc9b3742d6b79a61ba6f8ef4dc1be2bd3b355650a11a22d61a25d8a715e6a8db4ec98a462766f81aa9da4626ed28df61c19e345232fc698b513b5f5350b299209dad6b28df37434c1621364f9e66e96a2ca0951872f4dd2d42d46f8cf1529b854d871a55ac18f4dd6b13d61d650b537cd34741b69d83ccaf3745a82bc5f8db4ec2a66d8cf9e61e627cb53ad8713737d356040799d69a96a27a5e844d3d3541be5acb99a61922d663cd30d319e37cb54dd1d5d4c1)))))))))
(br 153
(br 120
(br 154
(br 97
(br 195
(k 8 15 0x23c1ea2fec0a8a4f84e5570dd3d473afa30255c73ae2302a98df83d5672e6a29432922eead86ecd59cb3366fc13edf9cb336cfada5dd5716f2eea994616f1fe6e8b7ace292322779a616729a478ff39cb115303bd6d28d4d60c55c2f4274c8afa654d996b59c3224e97a5dd5715739d6d0abb2a18b28c2f5811ceb68b9afea685b54d1aaa48b98699421aaa48e75141cea28c0acea997e0ff374b88294ff5345cc694b99ba53473a8a1fe2925c5772f4e9)
(k 9 14 0xa30d32922d66256d1825c5472de5895d05ddab139664b11a6abb3e0c0a864e41a96ac60a72abada1ce05193e6eb561ce1327a9a60dd1be658e73054559c0d5a9a1beb59b160460a8e524aeb060b39ea31ace8bbaaeac8b795711633a634abaceb68738b50e72f44e8738dd15317753459c2756f564bd67454ca394529a7a85fd4d605bd17b1575c450c5998b0a36756d0dd1ea302514990a2afa9c8e959dab0dd2e22b69c94328e54c16f674dd0f514a33a4e8ed4e5591d2cc8284990b11420a1204df55c564a689954cbf0ac97e51828c872a6b78ac91e5e8ac8ef11e39c3746755955c8d05f88f15b5bc2f5571ceb698109c8992f55927433a59d6f1322ce6f8ac91e2de31656d7728cf534d911532de5745b4ad845a9a1baab85593a1363745bc675573d4d3644077304b52f62daa685e8ad96d39d3914d1ba1ba5bc8b09966437cd308316623d575b43754d275911bd30254d832c41165e94908b39c39dcf19155c55c73b320dd55c55c931aa0ab88f5b4c0b225e8a134cbf16f1fe29255d7716b2e2575453a42de2de69b16614c18a28a9b7a67c17a69b1a1a6c08768ab9baccb2216f34c2de638d34e5770d49a65bc73af60ed16d3045dc9d55c9f5659b16d2b65744e8294e93fc28ec598327c515670c18749fe27c519671e42daa68ab8abb3a5bd592ce03d99519628d9d5655d17756c9d73c322ab8a1292574354674375391d23b4274d528559374518d535e18a354ef1fe0f228c2849d2fc33eb6afed4867d572ba56d7d06ab3e56cbf88bade51c8b66451c7f85ecff564bf8cf8cf83b9af59c332d7aaeac8b39464f8508a31623a4ef30456428d1709317a28474862cac97a5185bd393146a97e13a2242f43d4a113ac89de0a32fd6734d73))
(k 9 13 0x5643746a8c70d534ca10df0c12fc6988b8d317ecf97d06e9d21a6cfb0ea48c89960bf31c608d10b998e6a8a497d37c1d2a49e6528b796d09f322768c182fd6d644bd0bf192c3818a5f8b33b4748a696213e2fcbd51c2ae628ae82d49d17d3142e6628c5a8e45b2a2da2dac8aa65f8598c797a1572f4c8ada19963d730bd2a6bb8cd9532ae5dcc5564e705f85fb36ab8c787399118b55cbf5b417e2b25b55332acd8cb5bc5bd870478c52fd7d3cceb15329a0d32a6514a6a1639c534c964454cab95b0e722c2e6a49536642ae738a999f355872a639d4d17a2da6f8a688b32c6eb220bb67c354c8ada4e9620c79a6116344674c539c6aa8a0c7068afa73a8ac3831ec89961aa6f83259134c19f3459139c34c654e761d6d59c35439d390e75cc5dc39d736941ce658dd0b998e2c45d8cb3546741aab9ada628c96645bca9833ac795633a3556f42c2cc5ccbd98a73825459cbb91e7396b2a65e8a699269ab27a85f8bd0bf39c18a61c1165e8c52fd6d53460c74ae217e05fb22c389d535732de033e6e89d5fcbf17ace85f9420bfb0e5f98a292156608bb055ae66386397a29a629d2ad819f5b55b0bf0c52757b63c3145884e97ab786296f6645b4b79820bf27463828cc717e39cc15dc2ba30a5748d0c728c37581304234638dd66573564ff))
(br 162
(br 106
(k 9 17 0x254d330a0c127d710df18f5c4bc96d5adc116b16f23411246b1e698b597b65434ccaaee6ac5bcc7aa60df26c5ad7b186bfa9215b44cbb9ce0d32de8985e4d32da6682cca99a6ac9ea09b19a698334d33bd4717e28e77967614c9ab22fe6156b0d35dc3cc438ef2e2c7821d7708751cc79661de688226335ab51ca996b2ee4f99603798a58c9f8ac9de2ce69996498618bf96f31e898952c62c6588c7ab218f22c7799a28e28e615591595ad3f04ab165dc3347349563c5bcbdb5a31e5658534cf5022cb1a26c7889a8e09fb5a629431a65b430a56b3a5756709fb3a15a5758556434d7739d690b1861ada898558c559c44c21c8b1671e44d8bf08b0379663c913162629961867782b4614ab043ada59ace2543cc59cab32c63ccf9266986982b4315b359d850244ad34d792e21a6bb84f8d365c59c89ada3bce7504334778a71132ac4f8bf16319f2da2fd7709f1863a4898698c367c3a5855ac35a69aa6a48628d317e16344cb3889ada488899da738c78b1063ad618ea9873b1e1864face1a62dab58c3334f561c2b2698c7043a8e0cd51ccb18e2ce73a7e15939c196b3860a265645acc73149f067d6d18a4f9860ed2b27394714a2ee618d2ad633630cb59a62d62445dc872b231e30c930952950b2fc0509d2618bf16229c22c9f5ac31c8594a1863a5470c30c351d593bd73)
(br 118
(k 9 16 0x2ccd144c30d6711311337c21cc3146608c7026d8f66d4944cc137c638899a22fc234cd0ff5cc27e558b597727ccb028c234cd3046bc898bf2b54909f5cc08d22c5193e37c5f996292549860c31a2ac8a90b396630e61a262fce75ec52473826cbf0e71a22d665a2659811a09f5acc12cc4db8266851cb58569461161165a97e658cd066b365ccbe9b93053106892639d8b0d13021911824e48d32d675b4344b3859c8730c2cc234cd8be9ce28cb99822ee638738df30d590b314626c3aca10a130ccd50c1825d8eb17d1466f8a69860bf15615663ae64283ac5f89f1771fe61ae64985fc9f09f5ccbb95309309316631c9f04599a61b560c75cd3f05099ac3b021475042ce5b4b593eb984faee2ce799530bf9811bcb998617319a4fc5193e1e4ab32c5cc63c6e57d59c59d77056ab22ce609871ac19630c5dace2a4790a6952186b3827db1272ca861aa65f8a395b0a6b72be97b1635cc27c6f98f59c5ccb69712fa608598ab61d1339cc5)
(br 110
(k 9 17 0x63c6f8f509b2fc26c604c529204b8a391646b5630428d8717d0f562c61d6719d0f559d7f136b68c38458e26293e14a29c51c971431d2a48284d32da3b8568a11595246f2e611a11637996b784f8b19ea0acb02698ee102658ac97d524df062867c8b34c9308b1a6b985ece9524bf30c2a40cb204cd34c19a3d46585dd5931c4dade1969f9561961964d9490c12acdf0931961965897e0b397d2e66084da7e658c717e4f8674569027aafa32c6bc932e656412611641aceb58459491965f85f9671bc59c659be04bace28c5f54933a5cc65902196acade6185f8b9ade5245253f1852926f86f8bf1672e64f98652a161131624f822c932925f8668c517e758524bf0bf314a318715917e1d21beaca926093f2ac3a45cd3f13f5244fca110b19b50c8b0b98e91a4c10668c15b4182899522f6284b9a1614224cac98a4f82f89310b14626ca12642b6b98c8ac6524a531c674498535910615cca117d2eea483d59d2f62f675428d85284334aca9246856cac9ea3a4204b89422b23a54926c5cc5bcf50c3ad65dd495b45dcb18bba922c6b7a862fa284c530cff03f98a56419a4bace2fc27cb105899614a26cbf2ce4986687497e16f42cc315915963d7d0bf1d2d2827c3a4bf6ed87524f3)
(br 122
(k 9 14 0x4fc26d870564872ee5f56f31e69a1631a58c63855ab20bb27c14913e162b5976c38a33bccd13f162314df3fc31429a628da18a3e9a66fa261e434d5931a899670d3564d1069ab24c91a11a37ca111304f9a2b3889a9a5486f96a035ade177322409462d68982fa4098e37d6734c6595a0ff30ea68c395a2a656c0ea56b0e3c8568539feb18778b4947040b3ebb91e6999a08f045b0e7799a37cb130c31e558b517d2cc508a917934254c34d4719f5dc34d8f09f10e2057d2b44fcd114d08b16d4fcb189f88d13f5b44fc7f0bb2a5670cf93f5e4ef32c30ca697d0ad29ab1807f2b57d2da30a61c9fb3a408a959cc52c4344950c38a90a697d2cd63344047916c7ace56c1672cd8f58c2b6d586c58f58c6e5875f451cc38c7ac6b498a0d393eb3843b1e658142c7ac65f4a38569472fa2556734d130cb1850cead29f98a29a2fa4682a6d688d214bb846b1a524ad0bb254d30598ab2342c646a9a5f4d10cb081314b1564e7)
(k 9 16 0xb18a50b114658cff0439626994d0ff0a50ff4fcdf30e0872c4498778be8a6af6508bd95a619a6c08618438630932d62f6a397730cd301a761c93186898a697e689feb985bcd316f16737cc30b127c21cab021d5934cb39e6658619790b6986b1854a9a32a29a654c318518130a5ccb68a398f5a54d0d998f5a4a9b3ad6858c2eeae861ac6d5b3e2c656d875f4bf0bb86f99f5f4a989fb2a4382fcad06fa82ce8d985485693922cbf08d37d7d30c17e37cc351c1636c437cc121cb6b1eb385ccb89632ce598b115633a6b42c5850b9939614810ff5c451d5d2b4e9022c3049f34cd899d0b1304df5f434ebeae20df6cd9559c59cb1b0e34e2faad9fe2ba2dab984facea3815a4585693e24c304c395634d5b09f5cc1a64788b30e1bc3049f59c4e43057d17d6c56316d2fa5cc2c5632d2a6b1e89863ccf9935f434cbeb3a33ad28c784e5a92f25c48d1776742e26b4ae9821feb1ae6eb817eb1ae629a4e4ceafa4fd952a62fa64c5cd4d17d6142fc34d8f1b359c9fb3ab4ab273828c42cb311a7f8b190b1665886995609f85d087204d317e3fcc7a160bf1760bb56d873bc9f15d1712ba7499d29a29a6285f4c117d5dc3bd6b0628f258cff0c10811de69a8eb99860748c130d7112a5287f8d58d6ae62a6535873bc2d651cef18f4fc51c7f34c18669ae25894205b48134c34c7f08708708128eb49e69f8c79de5885f8b127c2fc12e6093e2d651cef30c0fe60817c3f9021a2799a65599608134c5dc58d6b16308f15ab5b0e0ef2b42b4d35f426cbb877ad616b2349f3045bc69860aee58d590e904daf26084dac6529861862da3f85184f97630e304c30b99820bb5ad872c4ef0c39de304598c3986469fe0b5b0e30ebd8b7afa69869b4a2fa31c5dd5950c6b4be9875b4f3524cd)))))
(br 166
(br 106
(k 9 15 0x43b4a58c2f64d94226cb99a613e5ac55c9b61c26ccf9162162da448cb58c15761c9b1cc55c698b9ac64397e069b3a2ad5d2f610eb9858da561ce915d2c608b196ca8c3ae661cd693a34c61c8b4c42a64586889897ad096b15751c9105e93e5ec51dbd16932d6d2fc6f455d9515718e2f4d30d309d5cd690a3ae645963564c305fada142b1830c8d32aac94a17b2ee6984fc875a41161969fb3e58cc396931a5884fcb48b4b7a634b115958d833d431c2d66391632c28e156c79a631e1a6b491631c8f0c71730c35ec858c793645824c859162fe4d93a18f22c50ac60de63c30d5906951c1a56934cbf15d2da2cc69869aae0ea4e8b5869ad2508b4ac66f8558c5062ad25b439cc7af6de8ad8b498a1864db564fa260c71de7a9590639eab686c5ad1bd1c15a5791795b45658d0ab2e61622ccd32146d1592845ac76aba21611e69834cc33bd57159173574cb0698cd936ae8ef1872f6bc83b55d1975659d34a2ee2f6769631635658d0558b321465adaa4817e69aee11e3bc3bcc71692fe5f87793f32c61c638ef27c27cdeadab58458438ab34d472f4cd)
(br 122
(k 9 14 0x2c631a2fe5e8b198e2c65d9ba1866581de30d9161c1bebeac66883bd5321663cd30d3324604b189f9632145edd50b19cec382056317ade85f56363427ed39171ceb19be163116599962f42c6c69ba081152df97d325910dd0c510a738b19be2da56c6fbaa16330e6184994717d58ce76f40c33ad8727e58cc90dd19658d8d67cb117b0cb5b430ca397f5cc63c688e756c2ac61ad615730d6d1ce13e30cdd0bcada6582a4e72b6628c96ac7907f9ba3ac6587f9be1921fe63cc539c3fc73ab6b1839cbd1561560c923ce709b30d9f18f2b65acdf34d1304d8a39de37cc308d1a215a4c86046d31467c1858f2f4e716933e63cc916917b19f31e69b2218f634c2afab18ca8b11ce2f41b45edad085345691693060e766d7b7553f56442c459630814fc6984f8538a307909708f61c8b1734fc9f2ec599fe0892ee5d89b1462cc6999217a20430e77a2e13e3acc92c4524568a38409de0962057f0b4a6e56cff17d1fe2864783148f5ad8722c5b4b58204a495ac3847b563c8518c518723d630325770b6aee4094723c30e4795a69986045b0e6183fd8731c65817730c8f67cd32accd)
(br 98
(k 9 16 0x5497e09d1025fb5a1d6ae830d81197262aeab22c4073af65fb02302ac83b4bf306aeb0a30e1d275851cb99852ba75b3e30a5cd590b6b0e988ad8b4af622e17ec79475cc5a56b44c5642f4ae8ce8ad8acb3a3b55d0ff2b2c292229498b4a50c0217b2f56b2ee55cad97344c67ceb15b0c28f2ae97315d0d356d812d2d582fd771fe2ae98b0e1fe5a4aca7e27e5a4152c0b4a0429feb9b2a0b12145e8e7196c2ac62ba19d57559139614274c29b32fe0c361498b3632a67cbf93f5cc65451b0ec085759d5a410e28c5cd5d30a4c5591590bd3ac7f8a526232a7397e1862347389f1da2b2604bd14a89b4a508d994716b3a451cb5b3e1cf5cc57585147605591591e654ca39d630e3a4bf873b3e5653115b2d633eb994744c8b7ac694ab85eb0a1a66256d2ba2ae30e34cbd07905e8ab2e6899a642b020cb18ec08b98b595d44c13675b026993f0d69853fc758a361c750ceb0e2dab98c3b06b4830a588bd0bd39c5589b1732f6619a60b31627582fcc334d6913aac839c65b3e30e1ce5f82fcc35cc749d61862f662d690d35cd591731d2565310214bf1ce67c6388b8feb996b44c8b089ab617e2d689995262d2865513262ae8ae8aeb2aac83ad812ba2e6ac834cbf4c4c3b0a15d6741ceac8b13ac4fcca9feb4942df8619871fe07593aca8b999f604272369bd13617a7589d5b41e44e94a17a1ab5dce74c4bf09d2c661458cd11815741d65e85e98609d30cd12ba69ab233e30a3ac6d37a588c08c28a10598da2ba408c71e5ab0858b695d1a256cc36ac5fcb599633e738d5b1e458624ff1621febb8b98688d28585e8459da614ad89d39d630870fe23c1465f97a216588ab0df32417a51cbf15d67cab98669a26be8654bcb5a1da2d258c30c76aba5e5956043fc1427f95635a58827c5590a7685f85f8a369461cef13e61ae61562e64f8ef0f31569f9961da32a5885f85faba3bcc309faba4f84f8ed09f1a4d155ccd)
(k 8 12 0x5ec0bf30ccb58c42b0a2c65285e82f90a196c28458a526d6d0d150c3025f85f9571a25283aa261d61be8990a548bb8ff1631feac861a262d62ba898c0ac61861964eab28582fc748a130cd316d18b44c2262fcff6542fceb0d798e2fcc2ab242963634c082a88b2f4604a90ff3025641b56357d58d0b0c2a72b6943149058cc398674858cc32c58528433a898eb11337c31cab1762922f417ad5a26284ac861d633a4c310b2fa2fac58e92fda5294dd3cccd96b2ee27e5e8b6867d6d525872ae14930c85ac617a11ab1b1a0648ff08b30cef0c3861b02778aa1de46a925b595031cff08d3cc23431cef1365b422ca330d491a20fe0c8902ce8c88ca5b43093631cbd6942f2b69593220ef22d8d02ccd30649a64da920c91626990242c6b4705395b417e7f9deca85f84f9021023b4b302fcf366c2344d8ef27cbb859a165283bc9f2165e8798bb98e27e658d32ada5214cd))))
(br 174
(k 9 18 0xbf186182a48619962b25e837d591d65086690b09317e7f826d812f49505ea16216618eb074b025ccff0bd2ce30d6d081334b509319a15927c5f8eb0539d6c09e617d2da5c4c0a26564bd0408de0e21163493e1594e4a117f13e5e84086917a5f9861562fc2d4e91813045e9fe6285cd7f2d65bca395704f8b6982ab8cb0b791aa497356433ad682fd691695cd5915960c74aee0cb505670ab86996d5256b1571495ecb6a8e0d32844f8ce86195734cbd05eccab4e69a921a6b9ab22b251ccb33428465959069ad6668e71595cd6305faee2eeca8d5b062aeb58bf869ade1a69f8bb9ce19f5acbb8caab2a4834d6b1595a4b697f2eeabb3612a565a504a8b5b3a5f8a48e73a46ad675041826496b0698c92fd7709f565734c41a6b58498cc8d32e6b58e750418634c6f8bb9852345dd9516333234cc75ad491491be5bcabab218613a3044584e88b2fcc50bf2ae5bcd30d309f2de62996a3a266a844ce718633430c4a8b50ac9864c4669aaa489891319a658569892b20a49be32d13065b124c58319a5a86692a0caa260bf226cdaf633666959524ab9aa4d826c26d9b2fc37c2cccb44c196898bf5cc6ad6719a2920d24d8931ce13e4fd731670e716716665a26a09aa1312fc6684d8cd355a55b42da5a83025f96a3026549560c1be5aa262da44d672a45b44fda51892b2be84c4b6b561fe9f97a0eb27e5e8cdab233666b3a1a555c30c75b3a33a669422fe51c305570acb2e9f8cb9895f465c9fb5ec08ac8605132b2335471671772ce58cb69224c451a822accb16d2f668cbba8e56cab97b177304b1a2611330c7915721c44c9514727e5dcbeb061771a4988cdada0bdb36459632fa5dd952a65f88996d2622262ee61afab39ce30631c4fcff1a711366cc1b461863fc30d5937458c9c8c15dd73314ed)
(br 122
(br 190
(k 8 13 0x5b439c63cdf59c624d29bd16f59c366146bb98a3bd9916d0d1314739671dec38618e734c79431c5d96215a5e8d162452b7a1622f47044ab2a4e85686f8e71992c58912a5a8c48bd306d2ac6a0818639d6d6f42c4898cd08989539c17a559864ead22da226b48cd34d470c32262c458d6704ea26334b3991332b6aae1995ac2ae478b5966073b3eab9872c4c186f56b334ad18708b30e2d669a26c48c4ab6a48568294ce8b119d14a688c90dd09d3449950c37c18e325437b432c618c5274374618cb634ad66415ac787399d5dca390b34d59)
(k 9 16 0x52ac60a994a58d0b0bcaa661861d5763c30d5b644524ff191324366ab8d9aee1ce61c3155b0e72f58f0bd0c75e4ff0e71feb18c9af2314b1b1e5dcbf839c689fe63d870c52c62b663d872ee5fd6950434cb486a916a38c38b338a15a1be5ab1211e6a8c3af2a4a2619d604a09892d233ac886e8658c918a428c3b12143664d5199674c8b5233a15b5ad3f2861795ad490b7b322755364c31c1de5a4c899631d7919d18e4786ea860cb1decf9aa2f863d6318917933ac7ab650c67d6b2a62d2a382cccb6448b2c417a30d391695ec314cb139196c6834462a722f46a8cb69450cceae633a33a68b2204fae69c85bcbb868b1ec88738c35cd9d19362c5dc1bebdb1ea1b32169674674d50b4b3a73814a4289971417a468a56746ab4a9f8ce863430d99675910bba862866aaf608d13a2b4e70558c55bd0b0c35dc0873bce72f53934d5904f9fe2f4a18644bd13eab8558d30d330d5316b2b22b2a19471690ab21469aa6e2831eb4aa64fc286bdab227c5a5470b591e50cbca926a8558655492c418669992382524d52b4156c78ad9fe2ee3fc42cd3565393342ac274ab30c739be1be69873b1e31e9c8cc830d9967434c34c5e9ce9cab22a65ac6998f55c34d470d328e42d3f0e714363cb5b0e09cab233aa9947187625916e41a66655931e56c63d571b30b130685a7e069986b78618d50d52b2589bea982accb06a92e13a559861b3624e70c334d475a432c7384e9561966a86a95a2f463ca39621ab63c30d4727c2c44f9c515a64839d8f0b17146496a326614c78c79aa33eb5863c9f97a354688a567464cc3b8a1b91626f8bb8b13540da6a8bd34c5dcd118ec4b7a1b339d3950567))
(k 8 16 0x6745257b2ce2f6c084299a06693eab9412b2c68a485e95a30e564a0b3a625bd1573329c850cdd02cc85674d10d12b29c8bd89f2725e85f8b3335a50ab953714c4842a72ca859dc518215928265b36644639be568ac9822d626cbf4c422cb331616b32ca0ace429896140eb62c6197e1865984d84389b2fd311570a394121d3114ab386585e86096662d572c6196b395b0c6b127154144c4e4cd0a319aa196a0b318644d490c7334a0833489a92c38899ce0c359c899961962b231a6693e13e618c717eb99aa2a615322c30d5b2ae5f8ada260c15cc39cb9916ac8665471bd5657d18916360439d9930e505670791460f630cb186199556cbf0e717a30d594e458c27d57060ae665939334c5))))))
(br 117
(br 162
(br 115
(k 9 15 0x1766595215b32d353d423429ab690a2d467453535274d104e454ada7697e1763442da4c88d1352da4e97e2d254c1b95356d2d25f85fac6c5820d6350c204a13741c24d58b14229aa18f516a4a84d4d114228e29ac795b15b2d2bb8d88534cd90a70ae614d2e6428bb61c56cbb98716d5cc61c2157738456d7d674c516a1530ada6a2da469ea588ed645ad062d6305bac6b68b996917d2da1a2b4b1ea68bbab616910e2fd6d54c5a4102509932a45dcbb17e0bf204df05d2a6c093a6285f4c51691be0c558d8f65c366b4a8611664cc58bb0c9b1e65cbb90eb69ea10e32c2fcd105b54116a5f4a912e18754ca1314ed5d45cc2d45faba28eb495b2c617e2bc374262d29733142a457b2e1be1ba3154d040bee5cd395b5630cb1a23142bd6951c2dc6985f8d30b715e629025cd5b63d130b30ccaee63c694b184e85989d235992ea7f8674ae9c2578c78b313f22c8d0f2ce8ba8ad98b18f5ccdb902234d6aeece93a15d62c5744a98f5cd4d5a45cc0b163c6d0b918f234810992542721392046d12a57aee3c8254aeaee3cc9d5f4c5063cc9ad25f410ac7a72629a21435cc5b8bb94718f17e2bd7309d5a45cd5d314c10b10af1622ec5ca8612a234be8d113a6985a58f18b4fc2757d314f50c9aee0812746093f2dc2c44e9c219d2fc428a393f18f4d47093a3058b1932fa6145f46753f22c5dc7f8af1390e12558f5cc0f25f45dc5dd692749fb3a4098a10a10a2bc4fc9d2dc608b984a86f902c797727e629420c313e2d22d2d795ebb8be8c509f2ec5ccc163d4337559)
(k 9 16 0x5798614d079234af15d2845a9c21c207b18a5d4c30409fe27ea38c3384a11471533cc3857706756d204c332c2de61898aa65dcb7334172ac8b985f8be95ebb98a2de15e5f96a0408eebb99a1523140c3274f55f4468b496a15b17732c8d334f30668b79ea61aa608d14731ea68c08cb18130d7d17729ab998a0b79967999a5882fa65973334b71730b10ac95d21c5ccb7ad2a38b7aa62ee54cb70a130ccd384d30b4ae20d35bcc3afa16e61cb4b1e2daa38618c7ae629a5a59d2bc4d4f51ac34ca107f8f51ac29a709426682bcb10589fe30d6350c5f4a68af384d2ad21775a58b2862eeb182dcc31c25085bcc354c9564452428e429530a395ec5b22314bf19d0a118ac79630a10d362d4719d0c775c6089c99d2bc5f8a69392de674d35dc1a6bb8bb95ea182fd472de37e19d5dc5fb5e382b79860b73858f0b714d15e6284e89d142bb842b1eccb3a18a6082dd8f08d32a578c350cff5cca98538bf0b12bc286589fe2e64f8b794737e54c11a535735dcb7177332284ff0b717ea3ae62bac082fcc51992858f0c53322e6ae8d12bce10668c15cc3fc5749c8c12bc5faee0d334ace8c132eb7986b4ab213e89815e7fae614d5cc2b2b9ade51cc30618708c71867fae6cd81fc07b2dcc72bc132638cd06086616a3347b2dc574669867f84097eb98a6b22bb861aa6749ba1c20e115b675910e13a430c0f2214bf384c50ff2d4af0c32260de588dd32c35aa383156d3fc1525b8c315d31414d66d9118619b16d63dad314bf3857306b4cd90ab987096d32c898b985fcb698a65aea76834c314c31daba830c5aada3bcb13d541))
(br 154
(k 9 16 0x60c60d5322667d610ce99f5854929a17eab855cbf0608df316182bb8bbb0eb0862d8317e5dd5d2de17e6455760417eaba722de0bf6443157508f08f2fd9f30c5358f062aea18618a5faae79862d610af17e548c09821ab0bf55d8b2f2aea8e69afa2ea152a68152bb8c99ab05cb3ec5b02b0a8e17e2c23322fcd5b3a9c86a4ca895584d4b0231ec596a1525eaea31a1beba98119d18ab6982ab8d798b226316316cf97e1af5dcc982e59f18135689862aeac597951d5d17556c0c5afa5b58155ca695b0d2a860953025a8c78af3155729a56c6bd535d489833e314c11752d55729a18aad86045aaeaa997ec395914317a0448953b4254b917aba8c985f975166c58d78cd966ab82e57550d612b609f17eba8c09bea996a19f5b4ba8ac8bd1a228656cb51da2866eaee1722fcb085b4dd2c41a2578579a6bb85e8b55f5574e59139c1a619261aea1752b25e86054709f30cc930460c608d35745d45bd490d316ebb98f0b6ade31e4f8be96d0af2ea648ba8b927d8151c7f96a1753240c13257551c7f85a8132ae96a17d315395dc649865f8332ac99f5dcc18bb8d78c528631650d831feb0874aba5a8c09522ee15e17e35657aee618a6b1e9c851c7fb021feac85baba183604605590e9574c3304dd07d0c93b463c659a73142261feba8bf51ccf9870af0cdaea5f99f55cad96a0a39af34eba99f58462ccfaae177172c098f564c69822ea13e17e3058f15eac9610cfb1ead84f8af55d391bf0acaeed785794d034d8b66d5767d5d39d73)
(br 122
(k 9 18 0xcb13e28e898c59130c6b7e58b222e64dc1a6a382a4df30c4fc4fca90975fcf31431de4fad26686e8d30d30cd5a4f305c9521892a4d117a2c65a4c50c79a6ac9ce9c8698ac9e628617a1a6a499a29a58ca960451c44c44d471432221ceceab24e8738a3b1260cb5034cc351c23cf30c32f4534a193e66ad2be86185659115717a56c675592e6c78ac88f5dce70f30548c3374b117a09d564d30df14e688b31862ec9d0c5943274dd0d12e42742344eab2628658c2b2214763d132a42a4bd39c2fea3810ac8a9a58992b485496918a50c39c272366b49ce27d5713956d132d454c34c5a469a8e6481526989f5a4f30d330c5a8a18f31921be618618c91e6c59ba66ada05999aa385dcc317732414eaca8e0c3325534dc152618254a984f9861865499a152be9920cd324bd5a451c3cca3a6e1430cbafaa3992b489baa65a8344f306293a618c90a398a1922da62aa650cb550409d5a4a084eafa334f30cd1e6a98b785dccd152a397a14d13a2f4a90be9524a81025091e668b7a721572b6cf8a38cd15b21d6f2d4c334c12a5f543030d7d17aa1aae1a22ae62ada2daa995b08534c286b6864d6d6b4be8bd19318a2ec344df2756904a89f1a42a63490e10e40863c3eafa29a50992176324619da15e1429f89f1965e8a186fafa1572b6be8888c928eb48b48c7992a69931f43449d0ca93ab686297a58952062b3e285771be2e658ca994363d3939d75)
(br 118
(k 9 14 0xdd0bf2d41cea3855d8b18230a0c551cab96a739532fd811731570d297aa097e16a15260cac98a73a72334152628618b758c50832c32d63314b52a62b2314565970c58c55056d051cff09f2b2c198f5cd433240b758c62cb6aa6315412fc524cbae63ccc78aca8e5dca998a1fe56cab86faa6c48a49472ee17ad29892dd370344870a12fca90bf0a99924296e2542a45996a0b950410e5489510e4089f92a2a4b558463c5fa7256431e6258754cc50c30b52ee4fcc3ac218627d572b2a19ceba8a48df1412a664862a6e19250874d9719727c65d910d118ac48c8a865b4e706297539c6e8428a90792946242a56d5d4bf0629ba4aa720a928434a5f96e3141a52ea4aae66499aa68738bb8dd65c284e10bf060a8e2c2ab9ce0c165d8131418b2fcb098a2eeba895113615891130bb96e5f85b85ba7ec18468d699b3fc4c4c582553f3fc9f060b065d4c30b1a9abb99205f98a5b57706296d60d3f09f65ce75cc16a15264862942ba9130a496a18a5099a0c51ce5fb121753fc23ca499a292b793f3125b844cb309533a16a59b2a2e6628c499d284e103db562ea2fcac8bf89d5dd731732845d4acaae0b72fc0a12442e4b525427e5990e44c564bf314e769537058cbb98a2dc9116f0b318a6757f17f5dd6d05fc852a41522e6c59310cb26d6d0c497a708c18c19c25b96a2722a4c51890a90a96756d18aba97e2ee5b4284344b30b532c5fcc551c674c58baaee2e62fd832dd135055d)
(br 166
(br 110
(k 8 16 0x33ab9b5a3160e15659d030da562c3859d65451c4fd9550c950af07912a2e6d6ab21ce2551317e6282265b8bf16956474b4a1b12e6d2969302628ce8b486125460d131d27082dd73169302c184aab216e89b2eae8654bf0e130665c950b717e1831832dce105fb2ac892ab48a50e72ba19634aaeb066295204284e94a5f9fe18d294f31812c45ccc38c59161fe2fc32ab19feb98bf1ec3488d2a64a8c0812ad2b02bb953294b703f9e617332cb70b70a7284ff31432c6282e61dc952dc629fe18a6f9860955a431a52862cb7254508b696950dab19b18b1fe12ac1ae69f8d298110a2846558b0f3186a1b0e4f99a33a2a46acb18748a134cb6b0a17d15334d852542b2529ab0ac8e11525792a34c5dd8b07901dc792dc6992a2a4a10284c35cce96942fc10ac08798c35a4be92a0254c369463ce71e5850e72fa5485b9595743cccd31539)
(k 9 14 0x578509ce30ec18738c094234a5bb5a5f8ce97e17ec79736b59505f8e62ec54b761952fc950b6b1e65c66d8b1bf33663c176e7b3ab98428cb17e1cd775641a42fc9560c9d0bd1592dad68648649ce2a6d3821ce715332a648c29862a6325a72841ced39162ae56c5e97315b69d7d0c30a139cbe99654aea1ce2fa39ca08ad8b992a64aea44c1a49897e26e579571ce28439d750f49ce5657314734da50e10c5ab244ce709fa8e27eac8b717a5f8d35a42dc5fa824888995b11334c1427392a15b39cbf0ff17e2b65842fd77325730bf1924b8bf1a539c4696e08d6948b18934a3c2ac8c09925084a8cb8ba92ac095b5f53711317e5d5411730b9b3a2e6cbab260c898c1959255692755d0a10baa8215e9b9860bf5dcd314117e5b82858f0699425f8a08bbad2579e62ae2ae5cd590ac97d2fd771590932bc66c5d5732c615ebb8b1952beb3e17d55c3455930633ebb9730be9a56156319f2b2ad85cd855d58f39d3916d0b71c240830cef0bd0bc97ad99875b57517713e3cc618d28b33849505e4a12e670811e34aae618b7314654ae8468638f627e27eae96e0b76049f25415b27cb6b5a2c57517509f0ef1dc950950f6509860ee35a5744a90a2ba163654952846b4194a92e63224aaea2ea2daa997a1795b45ccc5b2ac3ad26485b8c5aba5cc2fca38618469692fcf319154c5ccb72546cc6495317727e5b8778bbb3e618c78c7afa4fcf35d42c42ae47986629a6153634bb83cce10f3294294469fe2ee234b70bb8bd2fe11e3b92a61b4a18617e798a384a9feb986197d08512a64a920c70952fcf314a05f92a708699924384a8a53fc34cc398650b2a0f63fcbb8f314917a5b8c5aa62eed283fca11a628e54cef16e61aea0a13fc2fc27e6388f07b2fca13cc5b8c09872ea11e21d5730cc54dccd))
(k 8 12 0xac98e2a45f8e90b1ae66687489d6755917e1732dccd2fa628ad8b9824d9556ce92d462c5f8b99d22de5dc5a866afa5cd950c31262f4c534c186578798c32fc898a09d2c285649509565426e5b99a35e2c66691314e8896e6684a95228e89b2a3e81c29f8b52dc5492a1ce89b2a508b48c10c31fe668ff19a4e5595cc19a4e4955f45cd83057a8e8998a18a11a16a619530c55dd3730a0b71c24a8c5274384524b72d5376541feb98c566ce965c2a4b49730ceb2a5cc2e25a860b0a5f85b8cea8e898ab9733358b1730af08139c3a851ce722c13a7396e2f4bf0e716951d131471fe2dcb999a62ada13a564654898b48738ff5cd5930642856ca3a265a842888b1610a5099a15b2e25a9d20b9a7213aceab244c1023993917a384bf0e92d45481732dc9d19d284811526698a32a1921426189f93e6689f99518ac18628cd2263a45ccceb062c25a5473845cca48b4a2210a4453913967559255a5))))))
(br 111
(br 155
(k 9 16 0x55c282c188993a30a34559152b4861856a921a6ac99a1aa34c274c32b61532a4ab054afa2745098a08139c528b105a4a9314c31aace851c31469881564a49860a930cff1491a6292549532ac524d533575066866ac606bc9b44c30d950b51aa39d635241fea4ac251d7b0b195744c44ca96241fe7391319a3d4ab866ab230a5098a02926698650ab277aea7686042b24e8cd0af27cc51632d4bd9861362f626cc31467f8b18cd169224d396b3bc639422bcc319754c558e70ef27c2ac5e59d385590cb8608a127c305490af22e1824f9756756b1ce899aa19a136898274608ac8a15d56b30c152b186197d56458d131475ece70cd0654b52a413eb5af6898549fe5642ac5acb196a70a9276aba18b2d66b4c1873a26629750e70e756444d573541860c3284e70e16045798a18a5685ec30d6b44c44ce10674c55ad59089b0a768898ff5d49d157057b16b58bf2ea0e766c55c578698af6756b44cd55745ec60c55d132b2628acaea2b276851862aea564f54e43fc39c509571755ac5d4b59da898b595b0b5a2618658850b225d5693d4a90a99363fc5fcc197b2d62faad856d7b1c24285ace10c95ecd5139152152c094a1fe2d26049c9866295e0d527c355171fe16b55ca498618d2a430d812941467f8b0969169444c095730cc50e11aa2a4ab2745ec558384ab0709563d8df93627d6b4fc5ac7a8619a72b63b4c32846487aaf60ad942619fe1ea1eabd956694a90ff1863b4c515315b30cef5d462c054986c69813d4628559aa186baad62ba5ac2ba55b16a382c55945cd33354d)
(br 160
(br 122
(k 9 15 0x7f8fe36637240ace2c4e714a3fc61ada0e71fcad0b1b327257d16717f5b4518b68d354c59d7d2ac50c62953030c639536b4c2ace5256d3b456cb3858ac615b44c2ac1767396215a2ace114730d675b43e42ac51cb11fe30d6d0f95f5750c296215b63d1315b2fe60ca3afa1835f4d69ce1566a97d1a6c78618ab366a399514767418ac78d30d351d8559c1a2b68174ab0a1286588b19f2d6859dbd3542c4a39675f454c51cb167575275690c51670c52d4cb1360e115e275672ac5d4c316718f2de62cb3aa6698ba8ed22e2c67f8a996730ca316d0c50e72dab1b1e0ff58c674c35fc2d427c6198ab5804e966c797d314e72d630d670408c7856b665f56739cb59a68985b4468623443bc5356d2045a456b320d130a675690389567082c9362049d0e106b5691645d4d11752056d2d453417673ada2ea5a84b91a1c2234ab244b15141b331ea9aea31ead81ceb6b1e28d6316d076aa6baade12e1861a6baaa6069a8a4e8a295a36660c5d8c782c62e8ed63cc196adcada374e759d39)
(k 9 19 0x4e88990a2262d6988122b58e109d1c2a3b3a5784c59d09f44ca10e139cd509b17e44cb38a116d374b50b69865ac7f8899961fe51c65d7d39cc516918327217d4e5630e716316339d39694c50850be9ce1c2ce98aae844c324b5aba4e9aa13a14239cc78c7afa62aeaa6856cb596727c59ce10b598618a7f830d672d215654a8e6e8bf84f8a50c336637ace17e5a4ba8b3962a39aa09b0b3354d31721365d8bf0d52d428c1fe51ac62ec3557510b34cc5037ac659cc52c44f8549562942846e9fe2fa8585f9c21f23fc8589f1c24e87090b2b42725d5171fe42c5b4ab2d42da5a8b38cf9565d56b1670b6ace55a8e6a95ec7828c898a142c13a508a92c4618548b584e90e618295631a6518e10a690a2d459ca985788742cd30d32a4b1314cb0c7ace1132ccd317d2b606d2c42c4186186568af674be902d9ace3fc62c73c5d5ad11312221c5795a0872a44eafab3834c4e4af2c635aba8bab26b3ada5342ec2ed692fa36669ab62da32cba8d310ea9b1e1863a4166ce8cb0b3196568569865f4b151cc5032d6744c2acaf1866e9cea2818a7faea54c2d68993e2ac18ac78515670b398662ada17e59ce10c793f5144ea62167087314599865acc7ac62da5ad1332c2c62a4a51935b4142618851133545b5755754909cace50c16a6185c5432e4899455d416d0b55d56730c2ba61a26186a29521861722ce6192e2ec5088993e17216359cba98654821497272226548912ccc539ced))
(br 180
(br 122
(k 9 13 0x898519562c4cc8a91f259cbe85acf91fe30c8d1131626aa8a0cd6741fe5494262d4d5ec2aecd8d52a663cac9621622b6559fe51ca98d50cd06d274c367419a618a396235454aceb6845cbb0cd1471472bd8315928eb395609d14213a3cab2334274b130d43175088ace146564e10873555302749b5646686887c9592ce6a87c8a93848751c10e565571132b25d56b2ce2ea142224cd0a159c21c66844aea54a8e619a617530cc786186186e952b6a8e15a598c313eb68ab54c2faab8d9a7e0dcafad99962ec514d32aec7ace2ce0d35d58f54c87063d6d54c5d54716d16d5d4a690ec889f8be94759d8318517c599932ce6156d0595f430a5c8c298a9c85d4be947274d11670e110e4e8850dd087214d15155918f0a9534366b38568569a6c7a8a56c0b35b58f3665f55744c32c688a3b0a18a27421ccb0cb245450a19672ea598b68a3a8a564d12ac3142ea18959cbaada559a25a8468aca865d82fa2ea388e13e49d16a618378ff15730ca387f82bcd151cab1110c351ccb0ff2eca92c4e7)
(br 162
(k 9 18 0x708156bd9666a83bc16b16a438ab26c9d15a2ccd51c26984d88593f3845c4d50ab28e11a3365ac21cab2c5170b11568583bc59354d33340699368b812e85902669623e44f84fccd0ab304ff1aa6e86e8384ab10b1566ea7e21606d2c46283b9ba6182ccb115a30cab1f21862a4e134d811172d642c51c858dc9865f89f042aea5882157507090b204bf2ac2cc166a38de28e0debd8899755acd316b18551d593542eaa38d5216147147204c31c242cbf31451c1bc564c30b166d1709b0b16fc18a4db36162618a33fc28eb39f22d66a9ba21631458851cc530c5ac2a4c514718a588ad34c51c19a559fe1a6618589f26e87f9471135acb56041021f2698dd0b68a12045a8cd8de58a2e0d306f5ec70a2e27cd50d30ab1b366c7c9c23142ce698ab354182534b1167354dd51c314519fe102081384c51560628852045599a698334b11f25a8ac9aa85b1e578b38a115606995651c34c58b5a8b96b04d8439c269aa62ce0ab63c21d672fc63c63c549c231e559a68599a0b110e27c31eba956668102c799a19aa3ace7c87c8870508dd204989625a816f2ce859424e82bc810af13a6e9630815d4cd15a2d4c3021cd32c46198a65861459d5d5645b425c70ace1c298b1e17e38469a8e0ea1c25083857b51cc59932c62262b6ac8c2a8e5d57d05f4812621a6a38c32c42051365c102508bf18f5d53f04eafa15e4e4af15233a5d56d15e898870f64e90225c5d53163c63cb697d15212e4e84099609d21cbb6cc5b44e8d354c34d47054b6613abe8cba8e61ace6282146982a442b1e89859d1332c2047f9762ce6198a07f966122408cb09130cc52c4ad044d930698c559d7563c7f8ba8b397563d7d0698c35d5472d42c4579910c559c5f831e4e96332c57a2617b20456440a86314c3374e7)
(k 8 15 0xac8648ff0c539caf0e744c28c6485a9812accd0ad89f2749c851c658e727450b0a226564c116d2d4c30bf30616b44473ab222266866aa619d2bc56422261aceb68ce967654444ac99aa38635590a9860b36ac96b62c8996755cd5057ab244c51c51c810ff1c23255d31e1532d6699f2055d172a6b68bca16698ac8bc8a9a222bd6d2ac2f2bf869aae6185b45ecc32a42f2c7b5a54cc95d4cd05493e2c428e70ab288afe55cc32fc17e4eafa09d204548b134c2745647f324564bd8c5b0609d564c1afa73839d7d06493aac8be9fec7854868afaba83689115915920457595274604ca95232a6b57528406930c9f0971865882fe3495730ca98bfa165f82ae3498608755d0b34ccd3145648985f8142559ce55c2d6c5b3aac8342aeaae5ad130ac89f1667387c9427093a1752b2348c78ac9a62b2a38ab2bc2acc914713e2b2ab98f284cd3554d)))
(br 190
(br 110
(k 8 15 0x44c13e5a86096719f55d355b4a68a960459c53461ac6034c73ace2fd3530d572b29c8356c0854ac6528d3334334334ff14d0c560473827cc555d130c52ceacaba02ed4359d6d0f91472c456cc308134c56452454b025599a7a846a92c8a6a28d35264a198617e738d116213527228d6714d334f90a5139234588589ce628336ada2659c149234cd30c5f8c78a1a92ac85786189f44c5f9ce26a589820e74e452426a50cb110b645b12b23229c93a16763c2344f9ce15630c216c791a11363ce7292ac85797e2921dcbf96260b7a06197f44c44c5fb1ead8c78c7828d8f33ea1af6ac9471135ac1f28b865986186a387cb1e31e36667c899968587a8589562f6314a19867385584696213e5acc30a93e4af59d99014285ace55828489a165884b8579490cd3e48910608959ca31492341dc8130cd30dc9860c10b163ccb42c44c588204b130ce758d45)
(k 9 17 0x619311634e457999182b38bf2ea2a430430d752c42fc12e32d8f2c5630c3162ac8674c30c32c55b0af1632d41672cc59c6d234c11752a5b951468cb195b167514b0aba0cf982a28a2b025d451d610a2aceb695d17556cab863d5b2ea5745754706c4c15142bd8d35633eae8a2b0228abaace302ab95a06099f0c16f54559c59d61060aceae8604cea8aba865cc356c0bf2ceb69865d557315350a1aea14358c4e44382a4c32625fada11a8996a17b30410ea1ace2ceb68a90619525fa8a1672ea438989960811765c8f22fc59859a2612e1e451459d396e42a56130cc53b452430c534a90b395b29a549621312a4c513aba82a567058952ba81b1715bd1b1664204c2b3ab38ceada2ceba82e58f2eaad93a0b167c2c58f152b1a8a7a8a499b1563e44c50b02b64e98639d5d0adaea548a39172166698a1520a9604c308132c15e234618b92c42c42058f18f56c870c10da2ea54b72738b384e48d08d674568ab0cb0f92bd4738459c2a47ca8e588ce8aeb02102c78ae86cccb59cab0578c7996b196b08759cb142c564ad967059d1728459d6b0af32aa3b02046ad6b79a7524c33354515b02ccab385810b38c36056d0898c317e2c4c1073ace63d391672b6baa8a30215d38461b2a1574e56d0182b3a26738739c229261a8a568c091305495e2c459d0b1a702c461b52b3af622621d8f0c356ce7514c54d459c3e5470a3b020cd59d451470f92f61f2a399a28e334a95d4c302756319931a2d4568a959d452b2152081274b55d4e73d4d3))
(k 8 14 0xd68ab856a6ab68b39ba3b45b45b4ed5843fc30c54ca196ab6850d631fe2ce16d51c2cd574d458c1e56d50cc33b42a42c5470588872a55329a7aaea17516d30ced056cb3ada61863d5b44c3447685089d375594d455cac8ce831eceaaeac9795b456463c658ab176c7ab633eac9835b4c68b6b0ab38625535d4f54e416d5ec5ed8133ae198f59c34c16d67cd363d5b15b2a6cc8b695b2a6ba95a2ce4685657b2da0ad59ca19531535b5750bf186b182eab3986549da0a92e430a658c359c59c1d44088734476876881284ad1531672ea58d8f2d49d04e9c211a6885b58f068b1e2058f11a698c359cbd95b44c63d751792ea2ea56432c69b1e2a633ec7a6ab390e176384186a997b2b69a830c8116313a598cc9a246833a4693a11aa6952589ea0b11fe152344af2ac58ccb0af04695eb395b2c65d89a88116d274c337545)))))
(br 105
(br 122
(br 102
(br 190
(k 8 15 0xba3362d4b591e5e847817a64840a8a524ac91e192b7aee292324a6846829247aea7cad65785bd7551cab14d0a69022ceba88767c634524ca8892f5695d4525116bc6a4baa9abb826d4d2d62ce26d7531a145302a69592ce55ca35d433ab396d6ac88aeecf91e10e2ea444af0655775d48891eb782ea0a3514815dc8f0784ba9c937a6c4815dc2ea4092a5795a2ea15e1752849b51c518ad31a779860408a35dc5e8ab0ad4dcc7828c811592acc7a8a040986bb98f55caf0c310e33aac9575bd0b04aaee0fe42c810534f90f90ba358750ae4785089b33e3f8408770811fc3a95e55859d7529a0ac96d28acf91e2eab787c95ebb8b7a16438b68b6a9a5640924a89709d0ea15a2848120c204a30ba9024781dc519020ee479121564395e28e5ec205870af55cef03195a15a4448f19d21c695755bcc30bb8c3a8a28acfa9a15b6ec5358f0b559d69234f3)
(k 9 15 0x21cac8c3156c6855ca9b1ac880c325468ab2c6aee2ee17a0af234f31912ad6b2f2c385dc61854cc90508c923cc3156b5a6ec08558c0a161772bcc30ab63573064aee25c578558bc9aa15610e57aeea382b4ab1dea982f53f42c12a5c8ad0b91521955acaf0a395ebb91a15e2a4c914718f18f28ec895923c3f956798579570af61c2e6579912f6a385ac955dcc35a415951cc31592ac354355495ac52418657a9a39a695595dc53462cceab28585e8c39862ad530872d610b2d6438439861595dcab2bc3369f9910870ab17735a618f92bd9751c3245e8a996b28e439de51cc95dc579532ac7c855a1621c3e4d502bd7751c85851cbb91e5597ac7ad21472ac51cc3043864b1eaca16b9aea2d602bcab5650b2d651c139565770ad5acc35cc63c62ca38d2b1e43885ad610ea98534b916a0972e4d514d2d6354af3cc1e65dc2558f0d523c68ab25ac3e4858d52bc23c6a8af51cab1770ad1aa578354af5ac5ec6fc5d5775645bcc3ad64782f2bd846b22a39872d677986b4a8a1e62042d4578b785349715ac79561de2f6444ac8891b4d518f1e62bc2ac8d1aaa3851d971472ee55857a165ead206fd590f35dd6f0af51c6e44d9deb49861aa30c1022f4af5dc2bc372b799f564c7a16b988598117714708f2a58f153286b7879a7e1e630cef10b2f5693256d))
(br 156
(k 9 13 0x30e06fd4d44d0b1ceab8a68ce8ab56d7714d17aba8b68ceae62e6d79693122daa08282dfb12141205773cd6710b0bd39c30c605775cc0a6ae670a162f42ea408bd39c79b5eac82b6bb85d57768419d35ab4aeeac8a9a6a618186c8aa659c2da13a61aeeac9562da1566b43859126e4eb3a635592ea17ab18baaa68582e5a11775b49a8b6937564f35bc17556cab9e615b19b55cbd9ceac8b98c3aea5bc62c2759b146ab9862f20a330c61d375d4ac96f54cef05a9e654c534f917a28a8583167caee15239cbd2e63663bc5085e8ad1dec587796f21d530bd1f2b1aea12614123cab0872c65dce705a91e7985a4f90b4956bb8c684793a102b68258632b42748717a7395eb3823c57a1621c534235692f2378bca6a2f55b0bdab65a5730bd29a559631b31562f5671691b35145b4a694558c2a4a68810b6b225eaae479ce8982b50b15e1856342056d16911a534c50ba9025684e9a27382045590b2bce106454d2da5a4b91a22d2628579ba798a98b697539cbd5658f)
(br 162
(k 9 15 0x2fa0be9a733a61adebb98f09aade63d5306756f5dc5dcc316f54cab061d4d5a4535770beaf2ad9e618f1764384095231ec0843afa29a5485cb027385a8b92ec858c089d1761965485d96a7c83e4a91812746045d96abe9261530975a58f0f92d228caf1ad5bc2d4c787cb3e5bd7d2ac29a6289d09d172b78be8812a45f4274be9025a9861725a4a08c78b92ec5056f3557517d19f10e7393f28eb48a92e66442a58d18f16a15aa08ceb22b68549ba18f25c15a548b52bd7d72417d24c5598f42c2d2bb9aa1a74fc579ce2fa15e558479aab580f22d24a9264d48f30cbb1772fa0ba7385782d48f174ab09d0be96a4985a9ba7c8798be8579ba7c8e72641f22acaf38433ab48675695b45dd7304c98a07caea4e96a13254afa43838975132169254ad2d628c2645c8be86444f264b523cc360442c0ce8ad2bcf36fc23c708f310ed3afa2c63cc37ebe9692bc43857956c782a4b1b4210ec7aa61e61736bcc308f69c63c8733e33ac5a8eb7ace02ad695bcd50579521566a87cadeb582bc5a4ab63c63cbeade16f5ccd542c2fab38605471525a4af08f5ac2cebe8524bdafab58322cdad25f5475bcc303225485c98f605672d2152b191e1522d258da5169604af39d1319d0ad5f42deb986e8c30dd5bd69061ade5686e96f16f2b57d13c172314c30c7ad22e6a39aa29a8582e85c95a15a6a88d39c970950ad39c2e4674c32344c85c9560ad5a44a9aa5d86a8ad9736741722e8ce9c22fa4cb02169354498ab057aee619761c2051aee618ab2eabe870ad21025ad0b1752d279873463dad5a4c69aab793a0dd172858614b792e6a8e11a217211ab48ad39c11a578534af1462b45c88d3846943756f3557321559)
(k 9 15 0xc48c4a8e54c63c2ccb69955ad491ad010ea4afa28e524931564e86495a0af5f4bd14731e3245eadac08d686195a1e6b68d68a9ada64855d492b6bb98651c858ab90b3247985590ebe8b589507f11e61c5048742c222a4956222a39532f56f09f9ce13f39c930a4843aae479862925597605f4e72045244a992568a493a2ae28c2d41124c4b55f430ca3524bd04396739c59d472ee3cc51cc3192b685b58f1dea98408f90409163e479322113194bd0870c320421473b22087224bd2845dc21cc33240893e4950c33241de5198a11210e778af2f57d534a95d40ceb1e3bd5329a31e684d998515728e31e2ed892d5670cea8e3125aa260d517a54c798c326d595b42ec63c9d03849d51d6f05aa8e63c2d45ed475bd671c50c3156a18bb98f675595f427e5d89f98f1b32b210ac79ce5ac5587798615ebb85acbd1473e4bb85eca11f25dcd50ce9f228e5eb1e1f2beb4a4eaea27e18f5bd530b793f21c312be8c298f674af51c37ea997713f534b3854c3254d14d2ad9163ca31950f95345a8cb073afa2a6a69921de618578a68af1b44e95609d644648b521c0a122487043a7e5a97aba8a682bd6d07c956192156579cea6b1e5bd132a569))))
(br 154
(k 9 15 0x898b396d059ca1b02b096a7085f8a987f28467d4918f0c0aceb59771675c4b78b5ada19f63cbb8b6ad6ad8b68c0b22a695ea282f40bd2b53916d2c25aa260b92b5450b530c8f0850b52f45645aa7251415b5b456d592ae9c8ac8bbab6272b3a8a12a565812b4af034aa2ab613963d6707491313959d452e4514c323c4e44e4e106fd3956d130628ad6042b5392b61623a54d514af61c63c30587061815a61a7256d752e25b587514ef39c60457415e16ab0b023562bd8b2ce5e59f575472b67382d4739862ae3cd395b42deb385742e42ba618ba972cface479ce2f62ce9c8ce98f59cad85dad66e9f209cace7396a08d172898b38f25695e0bf61c2da5758167c17eadb1e33a10e659495bc24c15231e7c9ba11a628ad2bc21c3145489c972579ce1791752722b45193a57986b39e6a2859d6f0a9534146548ad8674c359d6f2b460459c5fac25a82da366c798b55c13a1cec795a2f25aa8ab3a7233e55c5bd1302d56118b55c9c95e5bd67574e10798f90ad39c27262986a28514c3304ef5f41751594e4aeade898ae82b4bf4e4c302dc618b1565392bc2ba8587f1391ba3145a8b91aa5f82442247918a2d46e98614d374079204ad42cb70b9354af51456ca6830c5dc5dd670a91d2b5874a9a579baa29f20ad96704e4813a4ad16735431eb396a2ceaea8a19928a61d5b2c2302b38b3aba89863cc8a8a18f2b53917aac95e73856cae8af39cb58a295d19b4e4c302859f14563ce7050aba694b785eb0264466d3930c45c9c98f2bd593bc51c428b695716d2de3756105690aa2b021560dd2bd450dd1452d4bf2a4142618e90e939c316df8ccab2bb96f16b2ee5bd670ce8bbace5345656b0d50932d4e92bd9f0910ad2a45a8cfad614d5dcb71d11af2ccd28d2b3e8b97eae82c4564c35bc39c568dd0ce9af352bb9a159cc7830cad13a142274dd564af05088512a3745aaee32a588bbb361875dd8f2fd3938573)
(br 162
(br 110
(k 9 18 0x2fa45d633843cc9b050ab22faa49561962c659cc5895384b7074a9232c6f0b985b9e66684d8b72c46a81aa4d94232cab18f1672ba5b8b399633ea49733845f0b9a1628e7ca2616e0a30eebea922fa2dca3ae661ade10b0f92c65b99a29279831c534509623163e4b7604658b5a9216733eb5ae670a7e0b512a7082d42b259c5a58f0935dd0b1772dc8538416aae89727261ae6102384bb8d532c61c2d6b99d2a497e06f0852ce152588ac8772a4668ac90aa68a316719f5ad950a919abeaee55833442842952558588dea3863d670953a42544e8a92c45f4c88e9504b71770a690a2a474a821774e4b124c1423184b1262ac8d38456413ace94d2babb93919d0ae93abbace2deb58254b708d28ccd14d0790773356b3a413ace825c790d1334aea9aa39860429693840acb3ab49c23c92a1691e45ac5b969214c735422e0b75ac55b1e30d130ab08506b2dd6b03596e6199a16e0b733442ae630c498428c30a69563789316329a274b75dce90cf969535470132beb021c25f40996a57d4e58f04a93963d410215c5704daad218f5a430c4e98f5f59d45c30a6049cae65a46c57d17318f5f45cd812d2ceaee31e604674548cd5f4386c0ae6b58b98c796b5f43556951d673e42ee2eeae96b152ce860425c6a8ad33e6cd8f1815ad670cf9260d563d670e92dcb5ab6095334ad96d152a6b0e13a0f92758117733e5bc790b1143274970c55742b4cd1b32de50c30d772da186ac95d4e412a3345f91a0ee58952be8bb98f0cd3143345dd5950c1e4448b113919a2b58f1392d44e43e5811396749d06f16e24ca959d693ccaf)
(br 106
(k 8 15 0x2c6d29132ce2ba05f916b599a16b33aaeace0ccaeeae81e4af335590c35bc31c5bc6f564b58c31262dc5c97e0b72845a82558f16a2584a972579d22de12a668b51c212ad2a8e16e5bc31eba96b33a534af3e42dea398f3bc30a428534b69723c8bbaba0af2dc29ac797756489b4a15e5d9ceb985c454d8d63cb996d0b19675d4b896f2dae48498b6a2629a74b4a1de074aee32c59c5ad9f3859d2bc59c3a45f99f5dd731471a759cbb8a3b3e44ce757417273976a086b56f1de3344b819a7092a2b259cb31671592ce428b38ac9675bc4c4b3947214254973cc12a7099ace8675670ce9c2669f2079b1ebd9de578b388b2ee05f9676755d3845dcb331e147334f91751855645e4cd3bccb0254b7334b7866ab21595dc5dd67574778c78ef5ad730ad17b1b45dc2bc5a97759d5d18f1732baac8bd92ed28d998f17b2bcbb39d69)
(br 102
(k 9 14 0x18f2d629a2c415aa395e6185f8a396f10ec78859474fc1776748129a1865682ad5931e2ee33a859022ee2c54721414d3457718f2c4b72bce116f08716f2bcb38b7a8e1a2bb8a996f17951c191284815dcbf27e0b31cd085674a120456b1e7099628e0a363ca39c25ac254b71471663bc59c77af2659f2045254ab162ac8c89770b15ec644bcb1ea38e696d11e3144693623c448a36748109c8a65b8a68224950793159d30c2ea51d8f2d433a22840959146224c32b42dac78bb96b4c44fc73d7718f5ad790dd98f5e56f02bc8763cbbace659e616b16f1a75acbda9216f28cb595e2de11e32e5195ea398609b10e2346197e30231e9cade2ee42cc785596b216b799612a5888d1522044d851a9ace85b85659d205591562dc85b1e5742b2ce9869c83485dd8130cad2bc564142bb95a15ab5a927080f92558133a16a62aea1022f232898861a864a863c815b462a9a1792dabb8588f9186b395d4e442c1e41b48930cad0b695e0af67d471795bcb58bbab62f25dd8f18f0af21c21d7708d15ecf857adeb39960d9b76b5843aee1465d446ade2ea10ebbb1ea49e6be82b25795616e5aca38ad8bf5dcc30468b10871fd6b0675590b321c7f0a91021024288d2fd0b05353f21c5f97751c5ac1fd772dc28e50986177214344b118f2b210a345470bb9963a56b2ac12c5dc5a58f16a40a1609528ca380d65f95b5dcad30c51c1a255aee1525896e579c20871569f84088717d2d6558c318f2d634a2d4e92dc16a74a8e579f20a38872843b8a38a32bcc33bd73)
(k 8 15 0x15e77821c498af2742d2499735342c57d3e413a57863c5a95ea09560b12fa24c302b58bda8e579de0d3ade2a5470af2ba74ae66185f4a697226c5f4234a68ad16f5f45f4a90b3b3aaeaf62de2eac096a31e564102575672b2bea725785dd9f1775d4b787785895e0872bc4dadebe854c58ab2366b38b7aeeb49967981564288711a10e1774e57d29a25cb91870439e60a959caeaeebe88988763c59caea8e172acb3e4785693913a33e44db133a1e6ba8568f34e56714d27225cb15f42ea4e458afa498bd8c096a0f21623789353424c4e48127420444d692b58f15d16a2eabda8e2f615a9c8508b15344e45ec9c8d22c57d5641022d2b38b183cacebea722725d95d07915a5744e54d33aac80815f4aeace9c96a4695e1395cca38ae9a72f62e6cf8275592bcb9057ab22c4910a3af65cccf8a9b0e61815e5657317d56d8f21cef0910ac8bdace2d5692bc63cb69592ce574b94fce7))))
(br 166
(br 102
(k 9 16 0x17b0da2d65dd5d057ad61a53224e4af19563d7725430d810c32d62ae8595318117b5246458f5dd750ae97e1c32b616ed298632a2dd0b181272558d52bc524355a316b635755cc1f9471772b45f98654c16132a1f8bb94657a162e65aca9857a8e146bb98f2ac2bc17ecaaee5b8558bf0a397e156c7ad22d25b8618b71690ca2845890e0ab254790b30a72548d2bcd500feb598f2ac2f2b4a8e1aa5ba7e15a1aa3593108b12a5097e102177254ab01ac952ad6b10b10b5dc630b488aa382165092a29c6890e1a25b95e429c22ee4444445f83488d2bcc33141815cd3f0ab23cbe85cc58c6456b6345ac5bb0228e2dd7d2541d2b18b9ad66a95e3143149faea057b22c785cc856544fcd55a4f907c88116e9f83853f18b16363cb72545f8c50628d2083254b70b996e3845491a0bb8258d2ad6c78309953a4952dc0c25b8e910a558c50b751cf91620630358a25b879056b2a2b65b9691a44e45b8a3234950ea6195e6e86053f0c52fc12ac08cb8b5b0267c2fd8b0b163d590284851aa314bf14919218a254a123d774dc12ac0862cb592abb96d18a5788882a4c314211a52495046a2255cc52fc142315772eac782045dc6190b2a46514314334a14250d755dc9892a08132cba8255812babd939314af5f4354b686285d4a9187254a15dc5dc5dcb698b5d426c4398a354284952fc5d4628951fc33a322508c56cc162ac9362aeb6a7e2ea17b18f35aca84a9aa5d5770815b48f0392ca92a3559d0d792ac0a86102081186c892a5d46a9422f2584c5830c815642056d314af5a4f316b16b5d4169314b117a3242f6578be969254315570b11cf255730952b65ccb4aea6185a4c595731eb59791695d4bd8a3ae66aab22d215331e5ccb117aba8c31610c32c432c2c44695e7998a0bd5a4d55b4ef)
(k 8 13 0x95172ac8c088544c214f3057ab2778c789f8989131742267397d0e73e57b19626277aea548ac8ba95e2fa1595ecaf0af44c2e53f39c4c4bf0b495e2ae989de2e674aba0af58c3bcae90e5dc61830a3cafa579ce0ef30c5a4beb1e2fa579e6ac82355915930ce902757d1593a4af0438ab97723c33a578de1732bd5b39c56cab63d134e42f44a8c322638413f17e708578ceab215ebb9d29b870913282738748748b738412632a509c22dcbf27eb98578564bf12a709135a427e5b874ac65d4156578ab8f315e5cd9d05a4952bce15642e674a620e72bd132755d3540c08c5b4a4a9c2c880b7214e1255590c895e8982bc354b73842bc0d51864a8852bce156489aba09530c564ab96d0589d2b18c31593cc0e1254e90951a22f46fcc330aacaee57a7217e18f5a470943142314af2a4dd))
(k 9 16 0x2ee5acac8654bf1572bc9f8ca8b6a7e33ed2ad65b96b2b262ca396715928e59c66c21d5314730c5b97eb785656b28e9f85b8b3a8e57ad27082b2ce95e316ab9e619a5cc98851d692a6ac9de2ce15eb98aca7e738ac8d39752265c85c832aa4aee668186abade2dea38b744c5cc1424a99d24457ab274855ccd3cc3cc524ab97330c2f461b4e1ce5c8af3bc18b5ac9516b4fc5acbb8b5977334af0ce850b2ab78ce85bad633abb95eac8bb9591bf1692e65e4b58d2aeeacb3a19d33e5e8af51c1424a96e3164997e70a6e1e626233e738b59deba8798b997230d671ab16b5ccce8b59672b62ce4a97e7085b8b52e658c5cce1012a309c22d49d2bce90a38b72fc738b59472bd135043545dc3549d3cc16a5b8bb89f8c596e15657859d772356917711abe9e666855d591112fc2b24a95e15915e5ec334a4aee132c0a6e09cab29b9a50af58d733a4c30a39573026197316e505131611596742bcc5813aa095e55d676542bc2bd950504af6549d3a432a749392845dc5e8638b395e2e61569f8a395e668b38af2a45dc5bc57a825b85b8409521732a5672fd952140b7655410a3849a82222a98fe16b7149c8499a5584950af2ad8b111272508a99411565ac3785f926748a096f0a0b1642cbf5f4b504fcb704996e5a9d22e616f675695645f86542559d5042d56959cd5384dd)))))
(br 155
(br 166
(br 119
(k 8 13 0x4fcbf18e14231cc3051cc3284a305b946161314c32bc5cc5ccc0b52d4aba644b0851b024a86356b2d250b4a12a214574b4b3a2d2c7864b02302575491bd30e18130d6b1ad5a4a16545cc30c57ad2186285813142925cc284772d26182845eba25a4d697628c2fd0b5d4ff06f5811731cf2bc9f8ceb024ab2a302057ae6e78c1a7e6049569455cb98f30af26c5a4634af30cd517315757412e57b0210b0bf30caf5a45ccca8ca99d5740f35759533ac0979284c51490c099274857b162e61aad294928456d790b118662aeaac85acf303fd872d64f80ae9f9425e8c09922c4bb1690ff61ca30a30a922c6445ac35ac3ad2459422e65f437e645875a4325811e4c305e8c91625d8a314218e322508c530d751591693fc1ed7d09f0c8ad246ad611e102254b59422e65ac5acc1ad24685a48d192c39860c32343247b2ec6442359d56c42c284ff08d30ca32bcf5)
(k 9 18 0x2f412a578bd2ac5085dc8592a2ea2eabb97a1165296e15e628284c53b405595e28ce12942bc5192a21617abdaea1c21c21d25595e6284a84a823473274ab1166e8708bb96e314ed2fc12a4b84a97761c5d44b88b0bf1e455aeac892a1e45684a9121125295e18d254a142c1e44580955ec5bb1a3095e32a9c91a2ea0f2234235a52bcc5051b0e07311628caf1771fe3b84597e27cc5028cff61d0b13601ac955dc654295a50953157f2bc694bb9690585a525462b02c396e6e85a48d0af13e858a918a5d4f50c517761c2eebd9975d425c5f95212e30e8896e7682ac234bf18156caf03b946088aee352a394621c1f83596e57851ca32fc950bbad22dcd5384c307a8a123c4585d5570a995765c85b0e4f87f92e01ccc56051110a18a5082946947f384284c51e43849f888a16c38ab9811832ee858a12742ee85aea5f8d283f93a61c12a4ead234aba8971163069f8b58d293f604ac8baaeea496e7982ac5b885a267086195909d44c9f0ed1c26ac3847987089f2ac3b5750e132432a4e8a53757f5dc478768bbaf62a4858284f31561aa4f9c25f8385bf18142c564f318727c2d6d996e9f86284a9561af1d210aca95610a4f8bb94a1866545296e2b212ab49aa16e2acc5384af17521616913e85a7e2bc42c7f06aa164d88b8b593e15ebb95b5ec3b4c53d4c7))
(k 9 14 0x2b2bb8acb5a2b2618558a48214c9564b709f16e61b2e11117155da51426289f9471862d633e35e63aee0f2324509fea4af61761ad2ed592a630c2e2186d695367414aaca92509de32e1863cd571571473bd9d2c613ead863d5728e1953bcd55d43bd530bbab69c856818e2a56b5ec176b595318677aeaa485783b4c534a0bb3fc7990b06397a169675ad28462cee99277aeaac9ea0acaee55855a162b24d87087095e5b82ee579c215eac8a496e61832a55ad65f42ad59384284749926385590b13e10a34aa485198a7f97e16369462c654e116a0b76948d564952fcad88b3026295e13eab8709a516a314a130cdd04fd951aaa485f84fcbf385573cc2ae5acb98ab986ac8b718e2b232a6195e7783545fcbe97b6546d4778be97732abdaeaa49a50bd97e1772ccc705a97a618749deb98779a517d385571490ef1941c2a492a508778e13c22e21575d5592eed2b3a159694175564ff1865acbbae65f45085ad57674c53b55d))
(br 110
(br 162
(k 9 16 0x7f84f87f9566398f0bf0c516b50cf30f3106799433cd9b27d5932a63c2854d2ace10f30ab5dcb714d28e588628ac9c2534314709635ac534b730c1466185bace7c87996b09d29a5dcc30b39e6c791a57859ca19e62b23fc9f18e21626c5789c94d234c314d05495e469567a8a98b89533cc54d6b050aa6c78c88c797159c9fa1633a3142ecb8ace7c82bc5f99559d7732c3845285ac44b3a2487083fd9d1f2249461c2382629436c42d6df97716b2dacf8aeafea6833a7cace0f359d8f2b257539042cf527c30c519fe09f3d4f31472ee59c13e4bafe658b396e2fc63c12e8b89c94a2dc3cd8f59c33ab6856acea38b38b397ebb95ed5828e6eca48cb234f30a491a5dcb707995e32cb106593a61865a1660817e8599630c2fe618ad3d5635f40a69592bd7721655815657aee42cb70558c505095e4f8c7a162ee0fe85ace7089f86295e28e63c2bd6b216b39f2658a382b56b1ea37e51d4d0748ad51d9b0a69c2384952b65b856c9d314468a694abb95e14d15b5dc32c5fcb75acaf0d7a8e5fcbbb564f88597e0272cf95ebbab22dd63182618bb85793e0e92bc9f89f93e1d20f629a57b9ebb95642c13a5594a33a2842bc52a860c12850b0e90a1534c530c216ce8c318a14a0c35dcaf3a4b708d2163a4628c32fcff5cc102708a494a14a6180813d4ad1826193e2d62ee08b38474ad66195e0c114a204c313e5d813a534c331e1d2bb95e376a496e15e0c33a5492fc42c5dc8598e1d232218a5f8e956c644a10e9524ab0c50c516d5342548d2bc2b4f50c116ea49867f83a54d1ea15b2bd9f1692da5c591030c588f92bd7d59c19d352b396b2b66445f454ada5a46cd712bc5fb1e17f2d25b467c694e956c2dc2dc58b1e2da52ace5785dcb714ac8b0205fad62bc182be9865c46756d6ed493cd87)
(br 166
(k 9 16 0x1770973023d4c317f1fc5f8c685eca192aca85acbb9612b65fc9569430c52ac60a95b4605633d4152705810a91f25dd7b04b9f2b198a2c63155d2bc63cbb867d572b65b4a195e15720c16e50c832bc56c56da50af62cab92e618529962fe13ebb8419fe6385246b2fc1c22fc6583cda92855d0a92ba31ec18ae97767d81315ab062c558a95b4f517f2c230c13e5dcf30af30d432160a158d9710b2da2a4f560415233e30c7f9f26b4162d6adac098a1e62dc5587f872d6b15233e2a5d50ff524f335a4f852a161e67c85ac5796132255c951916b42dca18e1524294a130da51912c20e114a1e62c4f50f53e4af1a544462d5731eb58294c331e31e15e619fe3d563635870a70bfac64b8a30a361c1d250c51ce1254234a52bc2846054309c9ea50c1dce128c9f0a10951c25ec1a55d1594e4af08d27cc517b18b3840f26198a42c7497e15628c5dc2c61cd773fc2c662afe17e0d27f8c561c143654c592a1061ac955dca384ab0ed297f034aba6295e6196e09f2542bd7f1ea13e629761c22dc27d4318a2ec2950b0ff2ee07b2dc708c52bc15e4fa7e5587f90b15e081674b70af384c30558f62041ec3fc384af5dc15e5b9864a9d26384f93f15e1161fc3027c95d2bc2bd6316b2ba9f98a0fe27c654af284cb5cc3e431c79a860bb204a1070ae62843fc9fb16ae81e6bb9590bfb5661c2dcaf3859d0af0bf1772bcab9873cd8b0ac8daaee5785798e16b2bcc350c30c32a579e65092a28e10232c284c327c1f25b94716b0793e4c315657827d7f0d68ab5dcb69592bcf30af0af3cd8f0811961962acb71590af5b4f34fc1cc1a4e10f20f2204c31525f8798a30a130c2ac30c811424f84f9527f98a0f32842c6bf8ff27e85854b160c32ec508cab2218f6542bc9fb025dd9d0ff1e6c5af61a22bc4d8a90234c317668b16b68234648b12bc2a4639562ec22c22cff30d433d569)
(k 8 13 0x152b485d8578234af30e22c22c9f5a4c309f2b263a860f355d490a9b1635aa19490c92a46b46889f31c61943136ce8ac95362c54ad20a95acc797d0d130e16a558a95a5670bb857ab2618ac9fe2a5395b418654c5cd435b41febead22faa485257d5658d0c589fa16e2885afa58c52427ece98b384b6a221e630c5faae2164fca116715b65cbd8ceada57ad2ca85aca395e2a6302a38c0ab213abb99613f32c57b2a272be8798c30e15f5573142bc51c888bf96d1594fcbbb3a1863cd575a4a4b4a1420559c22dd953a49c8618b72d4564c516b1833fd3f5cd5d)))
(br 100
(k 8 13 0x10a779ea1de1daca81fe779761fe27c5598e7a8694a1aee3bce90ef0ff13e0fabb98e7084a8b709f384768ef0ef3d4c353427c2927f9592c6638285431525b4c303eb5a3b412a638ed30d4d0ed35413e6384f9862866a9ea16e13f0e95fdad3fc12aea9ad1da5b4a484489515a20c56c7b3d4c321677aea05dce931c0ee5b8e130c9509f9fe30cef03bcc32bc2dcc73545592a12a5b8d504a9462ad7713e2f65d8384952fc2fcc30c33bc2d46a975316b69daae830c9f31e4fc30cbf15d12a42815e2da369862da5345b46d31c2ea4f93f254f50c7574d50ff1361ad2ea2a4f32bc18e4a95b30e6186b5592ec7545e5ad2daca8619475f42aeba86b43d95e7a861cf5173306d697617e1b4d50a910a1527a8bd0f561c6a9363164a87a8abaea0f55d4950a918b5ccab87ab02c3986a684a8619733555d3bd69)
(k 9 15 0xbb9593141a55dd9118b314bc862ca918b2756d5d49f82345ba8a6595715715e15e1592bc9b5ec5ac6598f42cd517727e27eac8af0952f6a386199d1632cc186578bc90a1526b42548115d12a2bd9d2f250b2a1775745e9472b22dcd50a10a158c6053f0c322c1423d8a30d1214284c30429024683492a2b4af3154d04595b26c1ac2e6888850813441e64088515a5798a1366aa9ab685587f8c30811fec3815ac78a33fd632849f818cff13930c18a9c9e65342ba7f8be98f2b29c87f8328a10a1314815347b0618799665e4b18d69ab534c35dc30c798f64095a0c53fc314205313cc12a228692ac85159354af0c715231e5ad3f15318645898854a8e1025095e18642c63d532d6b1996a29c21475b4b598b18b564b9861aae2b23169f8408950815e41c2518204e113e42942ca85ccab9795b450aea2da0ac9e61cb1617a5b9aa1e6146c78c39860af385810519c230c5bae6186ab98aa687f96b15313e1fe5cd0b186354a107f8a691a5acc314708d3fc438c33843726183158f0c36b4f317331e85902354af16f2e609b30c98b5a45c8582bd476cc5d56b022cd5262d6b1e2de0d525d8f54ccb514ef))))))))
(br 156
(br 120
(br 122
(br 103
(k 9 15 0x16716755c534c6ab25a4af14d51418e132214af56429442891ace2462bcb3b3251ada1455bc5bc31d595b42b6b68ccb1a5142ce5192f5357b22c11223468ad208d59c628cd2bc2eeb39a6bd84f46cd6730c66aae17359cc58c5967644644d116725ec4ac6a6b623325d4ab859d6d2bcb196a16f4d431eb486eb0a2a630c579630c534d4d59c3362c659d8f28c2ce519432be52ada15e1b42342056d314b797b4d462869a9a508cc94a143664d114d58d5903699928463cb54f43445aaea6f82149aab25d4564baa9a2ea2daac84295925e5d4b1a9a25e5648d344146b696a2ae9e84685ecab902a69690bd902ba8ba96a1991572048d0af2b65aada12a5399aca8a6828caf0bd34c67d4d062c2943152317ac498f28d6d58c2c65a8d11a616353458d6d3154559c0a52c668a9a2d4169255631631635a4d31a131c2e663cb6845b1659d6328cbd5d54102a6c8a8a4085b4bb1a6c781fe61af610269a9a2b63fc34d8f0815cc3342054d14d3445e8a69630d156d6d644a3051af62ae15ebd98a34cd6916668b196a59857ccd17a478cc98a344675915b42aeb6b1a33ec28c284099a11a11a408c7985534c50c51466881748119a264204a134d4559c0b9ab657af65bcb1a5e0c315e21c2f6a69532c65197a2141028585eabe0bab696a0b197aa995b16357c5ed4d0f252821c244378a128cbd0791422e8bd99f142a685ccc7294c5034d5363c66454dad2042ec408d357ccd5d579)
(br 115
(k 9 15 0x23ea296d59c812b20699168984bd3f21c59cbc869aea1675d4df2ae1be1be69a8a4099610e5d8b48a69591b42b2578ad96717b564df06d2ed451990da59d5730c58c5d45b53f21c44c44d411570b3ada6353d61cd3023c9d34c5d88b15e6197a08720415f2757508104090ebc846966b6821d752f459d3d32cb5061587010256ace54d85674b4a8a1951be6159d56427c57c810792eebc861b0e2d41745ea822ce312b1848d8955cbb8bd55c6f88b28a59cadb1e89859dc130a2c65eb06332169234df1852fee68614ad655595b40dec497908b5b422c978b1ace2f46d0cf97b30ead9772da1164bd630bdafe17a234af59d8517f0af37d350c318537d5953461454c58c58c8b19f59c27eb39632454116329c4bccf9632f6619872f4205995d4c505e8ab08b30dbf0bd2d25783156d2f6ca8caaea0ac9a624c7f1562da9a8b38b38fe2ad4d0d307d2bd4504e8ba54c4fd670fa1d64fcac97a156a6aea438c48ab9d62ae6f8abab230ea286fa9a0b337d750a7046a8a59ac62b263cd318918a1f44c98d15b19555c4c8752742fea69592f4af44c32c618ab1752bc58d454bcd1)
(br 127
(k 9 17 0x5197a1955bca69870ad0c7284c397956c0bb29d8757cc30caade63cc38d62f6bc91f56c56d6914359c2feb78b7993655590af14d2cc32d6d4fc15e61ac62b615629a29aaf96d2f4cd0bd59c2d25eab22be2f4870ba97a4a8c696d19556499066a9a15f3356905e46b5b48fab627eac844d6d58c5dc156dcadab3861d4d634565351871875b4bd9635148d2ec5b45289f9870a558d4d12a16727c2043f9566698e688c3861c5b56f2f63f95657ca1850d4126c4d42bd452b257c2b64d56f2bec385a4b69452bcac95f011646ab657b0e19d56caf9592864baf62d22ceb694d28a6156330c2deb39591431366396328c56c2cead9595bc2f4c727e2f6b1863abe659ba14a2b428cab0810ad2ce4f8c195665814a3f98e27c634a291a598504a51565d83c86d14d09a8d6ac95f14d1d4a109928c2645191213d284284a323422c564a32741375ecac96f2be4d82b2a2902468b395f50cad0368f229a5194a61850c6348d59c18646ac657cb50c197611a898a705dace4f84c84cab25988994a30650cab344df)
(br 133
(k 8 13 0x28c5b491a9a57cab8ca999564c305d48b11333633651ada19f17358cc3916a698e0a356c28d4d159058ca322d4d31caf15916d19ac3a9a2ee64d532be2ea2955931c18eb6877aeab79561264d463863ab25d85e96329a102ba8a68638bd5d47d0bd27e5999612622c19aa695e0b194aa698e2ee246ad8ada9a29ab19462be11a18e534a555d8d0235570a55bd992c6ac8c394d2b29a856cac94607d294c75d4c3344234534c50689464e862abe2b21571464095e57ccd0628bb9a25785b4d163c334335591591024d4ba9a2b785dd6f54c3344a8d157cab1591861572de5d4af98617730ccd2b240895113264ad0af15b63cc49411575dcb182bd5b63d6d29a5185186190e2c6a08b1916ba863ca08a0ad2ba98d30a4a863c534813442bcc333430d3d2f4d3)
(br 82
(k 7 13 0x31a0ad9a25182bd5b2862c668ace2ce9a9463749d97755caf811a18a51b3268855c9d655595b428c638790d122c17b59cd12bcb1a9a22657c18a36a9a0815b5590b3adac28b686295f56535060d6d1b42b48115919b3153528cdf0df0cf9a21a262946286314eb5d4c3)
(k 9 18 0x9d5bcba837ac6028d5b2bcd119677828c89ada16f2345dd6d17b2daa69a211a2da44d4d2eabc8b18b1a9a2de58d75504d315717557c15718e6face3c8578ab95b37d1314d28a29a75a5e17a9e85dd4d1734bc3bd752da08734c17c9709b31d5f14d2c606b57d5723c2eead9832bccd0cc98528434cad0dd30a4e82ce5dcd3514cf95730e58d4d14d6541775e591514cd0d319a14634c3c81f59d2f266b5aba86693a15a274514cd2ea629022262ea5185d4a30c3aea2be3bd793345d5852046345dd690815d53d2f5a1031d8757ca184d96d286b183ac970eb28ccb12f30e18ab19a230e5dcaf96705197a9e9a64983355f05786455728cd10af08d345670abaee668344335672ed5f0d158c2f2314624bbacead8bb840adeab8b3abe69ada0a334457c688322ad95e66af61a2ab8ad95718b59c2bd7b04baf6af9a62fe1ad61d5f58d4d0bbade0bd57c2be40af65bcd316abaa461a62344c85791611acc8b7851b3e4e85e86e84099a26599062b3268897846b324586645eaae5bcb193a0979166885e84e8812f6778c5335750d68d117a102344634bd16f6755f23c57c568b79572f46f073d9d5bccc8b7b6e57c19aafaae779a6d1834c2b56316d274285756b42042845691acc8cc98a30659d8537c2dacc8c50ba9de314b685b56f34ccd30a11a5d4d16555915b2a62e6ab96f11e274374a10bba9a57c116688519a62da5dcaf6fc2646289d37c0d16358b0a330aa28468518579326e8bd18ab695f61d6716716761c15e2f6b3946a6b0606d0ab93e4cb322bc146cf9572742756f0d313a13ab698a15e08127428c8d34cd11570d62ee518af2f5594d4c3))))))
(br 154
(br 117
(k 9 14 0x1ba3055b16f2b256c2fd5f26432c5a9620d156ca5046ab22eaad95f16f17557d5d2f42be3e8cb05b56f2be5cc7d1571b4c50cb0579d215ec18b78b9aee57d59314344af94a4685789f17e57c5f53b0bdabe15f5655d5cc5cc65ade2b21bec897d0579d262ccc8ac9824faae6e82bd4d2a62de68cb9ab22e65dc34d4d2da5f557043adeba8748d5aea10e608d357c3045659d16f2bebab06564b99752fa57cc515915f5d4b31bd0fa2eed49d2ae97a618538af06e95e56ca985cc9517356d5d2d45d456d6d2b20b55cc27c9511aae97d3045f430c689ba654a50aeb362945ccb796d1835f48d16f1592ae57986629e61733445cd5d15f15f54c2f4c15d451454c578b32f46097e15f2b65a96229a2e656c5b55f5d4654ba97e0d12345b4a6b2a2e6ae95f564162abafa629ce191199116304b9ada5185a830d6d22c5b4c108b5ccbf02cd6f2f65cc8b0790bdb1e332b795f22cc50dab3263463d9d15362c675830a9b3ab78e6aee3362cc3c88508d264518215995cd6d305590cfb3663c39c61aee31eb9828d592b6b78c785eadea986a44ab565b55f5d4ed)
(br 157
(k 9 15 0x2fab997d314cf1a2b38bf06792a5e830ed09950b3674c53a55d05cccf314644d15641a134a749832b2ae8674d09890f3356d48bd1232e667abab39ba32a61c59cacabab68a28bf8b698d344664609da6555919f1c31a15cd672ee1820c359dab57d5d17d2be0c35b55b18917e2ce0d22bce91a261aba1671e45f9cec397617b17d644c68beb0eb395305896a16252abe1ba57c5ed675641871dac18cd98d1ab5f466d8304fb42624a133a60cdd18935262b0e30e5a986b3aba2ce1432c459850d6728c68cbf61c28cad9ab60c16630d9b2ba2bac3af6b69be0af167344dd30c5eb56d4b621d2618629ce274bf986b3b52073aced49bec38bb97d33e0af66c0f36acaf5f45f430c6f8e76858759d5d19f0e918a2957d6642ee5f55d6545f461c61d7d59d8d0c384883ccaf18639c6f8cf6a55d59d8917d17a13a15ea29bac883458d0bb182664ed15d09d3b460af6ac8d58c115d2bc37d871873365fc6f97d30c2bc30c30cdf19933ca3644374678b38b337cb119b18708f68d912fc66c2ec3366e95ee786e467b1a608618ed0c537d990dd645595b557)
(br 162
(k 9 15 0x16f6745ed850dcace33e55da95b42ce534df5d40e75b59f06f96d2bc6746e56d30d670d4adabab0e17b216578699862ce65864caf2ee738674e9055d9b3cd670bf1d273b0eae8ae85dcbb8cf575592bc68b3a33a33665467559574c319530ec2868ada29abaae60dc9820c33a4af1a661d570739871f419e186738fa8b8d10739be11a8b8f307d0da059b3a6a47916246986d8ace2de5cc1e630d672e6d4ababe8dc9cd19557459d8519115b2cec78738ba8a195e6fb360a31866fb0eb68d49872ba644b68ba8c11171e1574af0614af6adb11b90e71fe30da961d675f4b50c50c36ac372b68e69732dac698209b1865fb0e1862d59109b1461cec39730c32a60c35b462ace5a8314c33445b4b9982ba9da0d33cc27ccf0c70a332cff0b79a61be6796217619e698c72e6bb818563d6734cac8ae82ad4308b96269b225cc33e8b95d5dccf0cb1462cea19fe17d57457462d570ceabab7b3609f29a37ec7ace645873ccaf09b54c61cbb8c88b7afa5cc61459cb79d2644b9b362b659d7716f2e6ac95e0ceb3619b285912ee5f56f32c59cbb8ce9a966c2e6ceab21871872bcac96f45c61c69aa61a62bd9b0bd942bbb223220d36459b1916a4645775b41ab15e8b8699ab66d671d22c45f82fc791623a5875f55730cdd)
(br 127
(k 7 12 0x1875ecaf37431c15e15e51af630e63ace5e85fc68865ace2ce31cbd11f15d2bcc79babd9935641ba1ba6f87698eaca860cf0a318617a679da37c2ce47cbb18e2bcd115d1be14661851b221465785198e6eab2b78254bd126142678cb0a698961c6955d37448cd15ecc995e0cf48c5082d4cf09517e6895e0af2f4c305a95e65ade1862545286195d17f61cbd175123574b699347c2fc589966382d4c305a96260ccb37d5b)
(k 9 14 0xbd0c39be5ec5a98a0c52bc61c65962b3837d67066cc52bd9d0cfb3a59cc197a18ab994604598ac38c399b59cbf56c61c13a7387396a6f8d318eaf833eb395f37c17e628314e767c2fc28d9f2f5870ceb0e6381b928cbd196b3af6a68c386f93a5f4578654cf1ba2862fa629be5883b4a332a0dd0bd28d9d0ccb3616a294b150dbf0bd6a42745e8b5162be8ea98b3525f4bf64413ac88352ad99761cc88cfb8662c67c37459b0ed9b121ce1820f328d871a934c3cdab3222fdbf0528d493a6e8e497a2d5175f45bc3746a4b117e28d87065946608628b16ac2745e9a6cdaceab86295f0c55bc67c675732ec5ccd303b58d09d09d1a62fe65b361bd09d17cbd332c8b3a0dd34ccc8628d097aba8df93ab9ade5182f56f31c374ae8628588a1182274df39c3045cd7516f34cbd0a332d7b0658a71362ccc10c12742eccc98a19909d62c2759d6a46456719d2ba274a10bf942674b39826e8344bb0ceb4233ac696d304bd0dd0ae9a5374a115d1a533a6e8c12341026293a2da2dece8ceb222ee21cb789d634bd34d571572f664d171a2b6864d572ceae8aba9a1be23433ab38d0aaeae84696d65455d4d66c67439c6899519d5759b27410a4689d29a0c334c234cf19318273aba2da574d1157175674b695d655730bd8c699d322ab98603d30ca31a62f61b95ed670d999d64448d6d55c18667ade1a534c37e5d59d64cbd85b4cf5bd7345c684d485dc5dcd35cd9d30619e62cbdb4a19d2ae61b36336336c98cbae673aba5e83363446fd175cc274aeada2ba34a67aeeab8173574c31be518798cf55d6f0c18b999e30661aba186d298e18616d332f69910ccaaed2a2e3525b55d5ecdd2bd59)))))
(br 158
(k 8 14 0x159081514ba834d7710b564564f319e3fc675755741a60aa669ab3acb68d30a361c6530c6a4715671a6af967335a16ac6a5a51a16755d0d48ff5740d22ce284911d4c32b22ceb6b0a214bd08d067b2aab85f4ac95d33ca70ac90b2a633d5d15d334bd2541853fcdf0514a1614c3145159342ababa2ba5e833d5730e4a9ba0cc99ab68ae97d0bb95a5f466ada3054517a0b399630c1542ee54c7f0758b24d90a6697a15a3359915f19aaeaea0a19d6668c70cf69433d57254ed0a1058ced2cd5f14559c58cbb875875986af95314211a27eaface0b33ac2fa614553741227699a5e8619bed585d8cd0cd33c58caf8b6ace6586795b2865785582851327cdf63c3ac06b26c550fa514b30bd15f2cc2f4ae8fa2beb6859a8a1be30d6732c5ec11a50cc358ccf39c102316186bb99b3b439d8f5b417a2a8508bd30c6656d5f43b4be99a0cf63cbea8a31e2facc88592a5759555cb5)
(br 118
(br 162
(k 8 13 0x2c65644ecbb99b574be8ad8e0ac6c88186978a33442bada9822b21a2be9ba1575e45e563173574be99a2fa18628d5d0a3344ad234ba8b19ad2ea21c568c7204528c359c09b264592fc1822d4b397966c59d775742cc30ee0858cb33824690218f03db1eb1b5a4d8cdaba668b993b0c155c58c58c30ca3176b386599a469a2b68282408b38cd63da90b98f21d642866de534434458cc390a66859c7918f18268baabc9590ab8c36a4d8ace58c58dc919a37aac9a2be81e4bf98611f6844ecb9b2a5dc5dd7d0c166ccd1a13365f4d296d0c32dab397e32e5fcb9ab2ae83ac336d4a3e1d67382a6409d6429a2ba98a2e61a26b4c6b0e1ab754d68e75f42b4204a3051916146b19a2c88408519a254d7513b13b33c619671635cc5dc61aae0fe33d53334177644b99a20a33457d1731ce6b57556543)
(br 186
(k 8 13 0xac86d5a912a0cb2d56d1230b36ac7f57c32c5d828c4a97a2d4c70cb37c9b0cf0c72f473a862c616a12e18a5aac6069314a332c0ae9be628459764884096a7385185646e49197358ca331412228cc52ec6397a6185e8ad9fe5645ed633322c64fc47cc73446f94a02c6a197612a4d99e1366184d98e5e89795331416663863ab228cb197747c15b5b4b19362f64fc30d6357c244bb8790690915dc3caba33240861ac662996668a68ac94a2f21fc1822d56d02cc7f344a519ad58bf92a33aa9abe10219625e518cd2f43345aaba2be2f55312a4d85186197a5cca98e750c4bc564e7504a696d4bc618e7564d10d156c16668821cbd30d5f12f254196618ac9ce1415fd5f15f1ceadb3219939c5e98f0ccb2ab985eb16a98498bb92f564564e715930c0c328d592f42f55302956d6ad5f75415f2fe438a324c5dcaf85eb3a2beb99862bea982cc8716a11f2ee26c87204e70932555d314eb)
(k 9 14 0x224cd09d99a488345596941872c666af6ca86399508b17b13f15757cbdb6a668cb973186ca8bdb4aac847ccd2ce0a330d5958c6542458315325430ccd1972fe34ab997b08d1ce30d5f564eb06fb061793343db3e19a5f8bc8cd0916a5670caaf6352beab204d89157ccd2b22b224451b4acc8758cd0a333c954ecc5059c66ccd312abb322be56433461aae33650461a766884285f84fd59294d10d10d10c756c850d13321a252aae58cae99aca80cf2f559061957564d10bd07f2ae6897e52b4a09b0dd1c4bd10213f2c62f4870b18a0a7e439fe2ae28cc359c16675832cab93b5745e93617a528c32fc09b11a2cb2a2ba21c469122f42142248d17a4099a5a85f851828ccf17637ca559c2bac1828d8358c5e946332ea99f0bbababd8b559c59cc39630f2ab9861462cc1e445986186688bd5643445e8204e714a2f46197e37a2141866894a1161826891a182244b9aba1225eab2758ae856432d5d22c304b3234234d105d8cf23481079aae32cc38ab98e2be9f93e0f23444095d5dc32c0f252aae6199a62ada1a22b217a17e59c7f1573356d0264dd2da5e936528ab8658b6aae668694b6851957654c30d117abeac62ba19530cd2ac6ac839c10e5390a294d105299a4bc8105992228d5d0beac60a35648b2f4eb3154d)))
(br 162
(br 110
(k 8 13 0x2c634caf18f30a4a830a2b2ae9162ba4a9363561a2b194a2da24c5184a9af58c17b23434a62afaae8d15cc345432bc254668638ac8a0afa4a95e0951675dcaf19a19a11a66caf5655d34ccf15d0bf09f14e7598222c4691a8b9595eca184f89508d2babeaae578a18a1afa15eb6ade2ae30a126ae859d7b2865b57d2bd870af11611a2eebe8b3a8234aae92a11a689a60c5062a2ec295e1166894a798518df0c2b7e25459d172bc28237c8fab633eae8578659be31d675b42bc5746f91ac382855b0af276ae9360df59c59cd150c3ac518cb58cff08d1fe11a11a2a8234c532c04395e348ac91a628d328424c5f4d32b2b9b0a1592844c824cac9422b24c9a617b5f4535a13141e4498cd8459a95cd5919d3fc316352b398a0f6b52b3af6be91aae8644ac91a688628d127655c2b2688b9941314af294c3)
(br 102
(k 9 15 0x69ab2294b199e3fc3fc2b28f9563222cebe85f4d32345f4b490258ccf0ab2951716a4a80a1294cf0cd98258cff5e433ca703c8b99825296330c3fc52b0e18a14a3fca11dd0c533c850b495e2ac67af2698b4ac68b8858d32de55d9b17714ac8a2eb6855c5bcb1916bcb2a1563fc45cf361c19e2857932219eca96a0cd9874ec775732846ac216d5b222ae2ce5dd7b34c655635346ac61cb1a7634c579731b30eacead233a14a322a6aae4ec65ada61902e08b68644a72c6ca83fc6796ab498715308d59cb18b184a8c8ad269ab231eb6a2e1962de0af5a4bab3a408c3a7619d2bc58ccb564c307d0d32ce58c9518716ab6afad680955ec5ecc52bcb199e61c5ec30d870ab98633d7734c33c34c77af21575e45e56317968c5e5970d584099ed8ae6858bc9e62c637e79867867aae58d0b10b10232c10285aae61b52be869834cb4a162ee5a59762c5a57b19b5fc34d7d0f30cbb3a6780ea57b3a618be8f36a41e657b2ab98d4833da95f5635641825f51f0ef32c0c36ad6f1695eccd95e2f6b1877b0e7faba0c52fc6386293e146468d302bc9f5b4a18608bb2c6469fe08d34c7f93b15e5582c8102628895dc7508904591a3a88132c314a530cd1)
(k 9 17 0x2a659c6fb1e1b959d9b614ba8c793b5e47056920456439d793442c66a4e71861635648d07d11a5288109b0b191a579571d23ac6a48996734c2ce7988d344951e508d7557901866f8d36cc6cdab1875ed671ab5cc37c9b15e30c52a161869797722e15e1791e4ac91a2b22b49b1ab30c2b4b106189b45cc38b119f1c963cdf2f2369ce12f2b259c8d179294cf58d855f430c44c0d31361be89ab67386cd5b30cab9592059508130a52844cd10c29ce06d204699a20da344cf0d13cc1b31bcbb8b12b436986b39595f42044a84a9a21be28229461d8f17b685671535bc6c437c37d8f44c61ca08c359d5b6141a62f6c28c29be345675f45f45bc344d37a4c2ab246b3a0c7504504df0295410b3b3689b822ee295856cc58c588a508130a295132ea2821466f86998518739c39cdf2356763c02c4e71e630d672e65bda911772459db96157d0bb8f30af30ca50be98f44c8d3456d19f2ea0e71a6adb5617959d7b15b1ce1cec7b0e30e30ebaaa61a139c30cc78dc9951a56c4e75f56317914e3ac5ecd30c5986b1861b0e32a34c34dab17f3acb1873b0e45ae63661ab56c30d6361408b33c69ae632cab902179342b49852846accf97b2ae116b1867942c7837da131e2c637d851855b419e428a15e56770430c33aac91a19e408798e7214564558618ab204af17d057b3aac94a68a9a0b38c39023ca9a16739c4a8ea0c39ce3c8950f309533c1e4c359c8d05e4e744c3cd670e727c558cf17444cb38bf9731ab2fe4ecb984dac68982bda932eb39ce1731a95ed6733c34c20455d130d4af6b38b39a63c98627609a55c36b4a2160b195e678ab17342c618d2d4855cb18af204d2b6274afa0bfb2e62cdeafa6d4d099517f67458d850abb16d28ce8678c355c5dcbf9ce1772faab9a6cd847ce715e34abb833caf27c5dc608d32ac36e15edf99547c33d6f2ee85822dcf2de34cf31631bf2ee3ccaf30d735655d)))
(br 166
(br 110
(k 7 10 0xc35cc69869aba21459ca09875b42843564fc6958726cbd1852ceb687583fcaf0d2ada3e9671fc469a25286956d2b218e3acb194a1a4214bd0c31e458ada17b45c61ab2c28cd1130c30cf06930d9d156ac84fd9d057ab23e97a17d284156348af6d4cd574c5)
(k 9 17 0x11730e2bc2ae8586395e688b688596d2bd791630c355cb6828cc310b31cd10d10859a235661c3453f15eb68689a6798468af16332cff08b9026790aca8d6829485344654cb0b19a62dad1859d6d61cbd16d0b68619fe5eaf62be7585e9a61a63bcb68d163c3ad735e41febc82adb55cd5d5d422e6556d2c62ee2b2ababa32c11a519a20ab9795b4ae9022ee6886157b0caaf66895d1be30639c79a7e1a217d6d55d15d6945cd9555d590cd17d2ba1026699e2c4614ae9ceb195e2ba34413e3443457512f58d730af1a2ab98e32c10abd845cbf2ae11763c5648d2bcbd156698589be0b6967195564af048d5d2bc68ab6bd814e9792e0d22ce9795e15eadac616d5f4b198f18f56cac9be07f15e56cd10d32f4624ca8d32fa33aacabaab9ce8985b467559066cb6b0a5f5676acdf17d05197a6156d61c59ccf85fcb3a465646d4c28cfa465646d39c5fc33d9f25e51825ed28b3ada5ead212228c5fc57a4657ccb15919e28c614bb15e372519c11645897767c4bc66b620cd33c97ad2b9ac617a2ce6f8d312f2ba33662c234b4b66b395e0dfa4657ab61230d1675672fa5cd6d1852fabb859ce71b5167615735645b4678d3167185564e70cf92f39d7d187173372b397719a578614e72e65083795f10265ac6bd8b69a50b18da2da4e8b6b4a655c1058d7d5642bd130ac93ab39a22ee2da2dae28cdb2a48c5b4a5704cd0af35634c2fe34d591bf2b2cab3a17f6555b30e5dd5d55cc31751a61a66acbf0b197557c58cafa5e2bebb9961425647785e97eb983355f2b22b2bbaae37e2eebe92f2bc05791ac28a10912b2ae9161260ce94e46ab25f4d10b6b1e2dabe850865d9d5745f4d1564bd39c24cac8bd1855f41636142844597d2f2ba97a6196217d5042cc5098629c2e65753f12f54c8b09314a29cd108114227e4597d2bcf33acc5))
(k 8 13 0x5ea2628cff0c30bd3fd5f06948997ad496d26c668625a90bb9a61772f65645643acac97ac1ba2ce89d8bd19e2ee5ecb9ab217a564ff6a5a52545f457c4c96ada83ac24c5ec2f4d348d132fa3127fb521772bc6784a9d630c3fcbb8619bf5cd7b5642ce5eadac28898af19a30c25430c4f942ac8ac93b186246564618ea1133064985789f30c30cab0df33c19ecb8618cf5ed590579e633d6d714690a32ce17b59cbe8fa22c5196f44c15e89ada12a29ceb3cc2fa7999a36a61559057a46564334a108b246564690cd0e919a349595f4c32347041544ec7592ad482eed2b2e38ad4855b0aac8468c2ab20de4a82bc9548c38ad4afa3484d834cb1ab261858c6f13e899421a51c56d2f4c5)))))))
(br 117
(br 110
(br 160
(k 9 16 0xb68b69da2a876aba1135b458d2f11334c36c6acb1adac8a8a0afa9a4594514529ab18b194d2bca50a90a931450ca51733859918a57da90696343eb1ac6ae6674165ad384bd0b986d89b26458c892f56d1acb99630c9b3ab6858cdb57c2bcb69a61b6a19a2b28529ea0bd384508a52da54d850708b691a68899163165634a508b2a45087099f0af27eb6b0a30a62a9a16563c5b858d2f1d270831eb99692de535852ca6286896302a59147cc5b0ab6a8a31618b5b436cbd1d2284e109902c94e0b2518af1427098a1e62de58cb993f36cb697734c34c18b315a92da6d8e957d5d21411f5b4c48c196338a3b4be98aae83e8428a30a315e4685788b2c4e10578beac6c58c9b3ab6844c6d98e30ca106d9462c5430578a33846d8a131565063c26cdb2f56d036d6d2f436cc326428ca116d614f505b58f2fead9532de18b5b5630b1ada548628a11622a42c69797d2bce15146d1990d4b0662c62c5ba5e1c25fd5b6b46acb095b15e34c50cc5ac618b352c9acab68af8164e92262be9782c4bd1a2b6acac6856ce118b5b58516116558d7d17708996ead82a4316429c25f9da15b384e95745f469869b0a15d614e116325eb68be84bd635b591514b5)
(br 174
(br 175
(k 8 13 0x1865086d9a635215270850ab2b993b0e947c565110e10ed6a4851cd19d744708698ac982d497a07d6a46acabb321269f92a316698beac67088fada0b7254cd00c358cbf38424d6d62ced2d4022cb53a4950c49992d58b08b1a6ce9c22c633ad693d0bd3a41262dc7d2d5a9058cff1b6d498222212a5b85b9861632dc619fe36ccd59415926462cb5664698386ce846b32ac98230662d6d4d427e58cb6b0630658c39d991a616e608c356416e708bd3a40a1564c30c32dccd062da92dad5860ad254c2ae594a9982bf8c197d3125b56336cc5)
(k 9 15 0x1ab1933168999f31634da5312ab98315717761469af61ab0a947c3fc8faf66258558c5dd971635fc6156f0d48b7a8a62cf317f54c17a29a70b9258d7709fb16384b196d36c2da6d89f96e668738bea7634abb8cca6a5b44ecbb99a19b3849a96d36d9f0e716f3cc5dd9b0c12dea9a262de664694c1070b820e73156d3169f86bcb68d2b169f97f2de5b86693f2dacbb0616f32e458d29b50c56a4cc95e073b32578ccb4a428cb96d33432e695a72eeb1830c5b99a5dca99a610ee69b50af67464d994d46d4b70b7ba2698b7ada5ec67cbbb4a58cc1565730b70b79e6cd866d6f3fc6b4acaa62ae9d879850a7a44c2ee9d95b60c5bd592bc6ec5147f9591593145bb2e0fac48de9456942d45dd1f18ab69820ddade564f31b61af55c2ca798b69b6b7b362b2a99a62fe4ec62d4d08512a16e5a8608c512a4687099766c6943056d39d830b56b45fc9d8d299760d65062ada2d5894fd6902f4ff1590db5cda71ced28385a52f6cd95303e84a87d6a42d4a169589074ae633e182acb3a15b2bc5f8ff2d57704a97b1321b650b522ee34c695735642842a49514d2a633aac90a09562cb5385850ab9e666c17abb98615965cc4aa634a2aec49b61732c65fc28597564bb85ea262a46d9ce6285e8c51421f410a6d86b56316a5b85e9fe1fe579c227a36c16e9eb526087084a88b2f65b97d0c536ccd1772e62e65bcbb9a612a2dece9c217a1a61ce3ccc5674132629822c65bcb765d5959537))
(br 118
(k 8 14 0x214d113229a56ca916a50c10ad584593f2a4694694c4b16315632f4b19992944c8bd3d434a3c85e90a628428bf98a54ada17a1eacc8a909527ea6b1a09f1525f85f97a5a8548950a190a2862a5a529412630d6d0b0983694c898950cb54f4674d59811ab5b42f6d296d30254d994d55f17f2ee4f5370a911604fb3ec5a7e316b18c18a93144fc56d9114313f60c3228f98b2fcb50c304298a1525a85eb4a58cbf67c2a42a4791826dada10a18a0c5694795b460ab219d304d294d0a933230428ca196ab684c863cb797b302f6827c89132235a5305594d42ae58cb7831ca929a2eeb1a3e50d910da8628997359919917f332da84cb9a608ccb22aca8ab98c6858cc095208b2ae58c50d3d2a467599295a515f0bf47c47d630d585eac69e89550cb506d92f2a45e94d2b2628628bd94334429a58d9125e4f4a95157d)
(br 209
(br 111
(k 7 10 0x2d2a985a8af8da5947aabe51599165332628b48c526ec284f97d4d4c30a70a1165564be962628564c529c8b0bb1a250c6093e26a5a857d352fa4f4a939c58c7488315f152508c18afa7639d430cb28c56c9b82356557c57d3530cff)
(br 97
(k 9 15 0xb721c3154d0b73d49b82ca2be7a94523599286314670cc9912e6a28f505092aa68afada18a20c9b84a97e5cc5ed5f5943d4a191f3456317d0d111222c23e24c8b2c41622fc8b2643d4a29420c5286b29452bebeb3227626aaf85faa628657c62822d5f4d4be94519dab09516d3d41b65089508b15b19cb11731fe5f4a308d2656512f15925e5dd1f2de0c556573322a2ac63685f84ba3e698284f516211a2c4508da2946294515f2945887a91a9e97d18a1ea264508ce95b25e2dca511f17d5bcaf95b3156517f2ee17d47d73515990368638ea314a104998a17e4582b24598a8f9620da3149909b98a22c6394a23e2849f61422c038b3e459624b8a705891651822d5f08b47c991ab1fe47c25c5355f22c378bf0ee528be89917b0b294ad5abe4fa6a1d225e3fca12be1c957d1f15f50c5f4604be9855945f54d3142b2b98ce85b8e118a9b93d59431ab293d57c4dc9e96311f50c5cd455f5990933d4348ff12f28457d1f25c25c6f03b1064f83a450af6384628b71dc47cbf6ac2843783b87994e28d1f0692fcd32547917312a5f427cb2abe4d45f4770c4ad22cab98a2afa12a12656d652daaf91626e2ca9e935165514b685956d27a316594a526aaf8a1afacc83787717e24c8f9a60d692f2dc62aca2be2dc57c7f94250d3d0b7a86be85dc97afaa2ac65a85a85092a1435f447c74ae6a288f9435b416947cd316f2f658d5f1110a1564738771fe15f55c9f23416f5cc952be5baca17b2c25b55f15f27c67cad95f2ae8f83e91f0b757d6f1615f5351850d30952dd654dcc1)
(k 8 14 0x2ca2ca668a69352a4cb1821c2638bb05d9ea2d257c69aca4d4a297d62c0d325cc48698ac9c2b98ababeb28459631521b669834d5f09f1e6b999aa68ac97d4d438425d7d0f33221a6304db5cd4547c27c18f564c1aca4d46454525c4d42bec1acac486d857cc14d59f50c2860ff2f56909760415f39d435b41feb495f2dac48c48b0abe52a7a0952b63148b0978fa899c29e8afa5e2be5b94215f284d30e13144f5436256515f2ca2beb6a6a1ab58412a4baca182b687085e9651ce5bd4315f3a53d5f42ca1e6be92ea28be839d1f5b43a45bd5318356d650a98f31652dce90d3645455ccb5)))
(br 111
(k 7 14 0x4f55f54c2d450caf8da2fa0f557cb694523457d436645b5851532be62856cd58c157d3530c30459489aca62afa58cc2a8a15f30d352c457c0da58d593143151328458cd10a118aa98ad95327c65c2a658b1ea182fc5094364450d3d13514263d132a434450cb095b0d156427d5f6fc56c2e952c19ce09aab2c195b2de152735630b29355bc9b98616229422cc357c2ca5bc63d635f4b485396557c638c350cff)
(k 9 17 0x2d215e5a4e10890f5264669ea6948d0f52a43a85790a28a52ada15e4fcaf8429a62a54d1455f45f45646d8dcadab98d58d357c664698b995e70aca15e2e66095f4d42d254c54d73594be8b9ada26ab08664f516554d5f03f8d36ad4d0acae63d5450f54fc4fcb995ec587096d16557cb48b9a6a16d4fc57a9a3326bd7d1af51430d8b1f45f45cc5dd572b6a28af93f0c334d4d0bda8a1a6a6ad215e5ecc497d1a61c234d732beb2a3e0db5f416ab6abe3066442bd7d34ab09591590c357cb49ea2be28c698af16116d5ecc319d5a460d890c133a694305595cd651691b62da5a5911915cc5ecb9ab2a2a8617d514b28a297d2c217eb28c096527aaf91627a1915dcada8a584514a1937594af0d29735942869eafa3322fac29915156315f0adb0613517a3e9d20e90b24a857dad56c2dc4996270870a5eb28645351350fa4a84d4e9384356b08b0acaa1afa1d23022bec59c21c2a1a7a27a7a8c89991995f4c285dcb2afa9aa8a5a89a87509f05baca4a8ad89524c5f54526a7085b8d304a9a68f8b795f15b1775151f4d42554314316e4d47d2641ac25e35a8a1f48d0b0a6a26aa686daca14d2c650cdb514b10c088b2fa9a8b19351575f49509bacac282aa9a1b62c6be8b1a5ea298a3c87a8cc8954f40953845b95f1d250dab2c63142fa4a9a617b57c6757d2e6ccaca16e5a4be9991913162faccac6a299a0af2a411a5497b3d4668708a18538b11d4cd09f1462bc7d066b5e2be3359d0cd50c950e136a1c2af937070a26b990a0e12e68f9432d56503359d5957d0d30c791aee9c529a2fe5cd650a69a6c88798db18b3857d058cc7b222c66dafaa1a8a1612ee5bc38462cb555ca2afa57d35345b1))))))
(br 160
(br 122
(k 9 19 0x12f30c0db2045b9a623436ce70ad9632866d8f31b41ce6996a11a61816315e4083aac63c86d972e09ce2346d1e609d88b2043a8da618b7073ab609956cdb15b2dcbab0a62813b1e4b18da6d89796a5282ccdb17228c10e599ce1760a73140db29cc55fc1fcb939c56cf304c92e12e5c9863686d94a0af21c518408931744f8a52d430c8d3456d0699ce1ce045aea67ce7614c50d30b9b3e15e34d8f39cd114a18e1ce204c52dc2046286d08d12f294d130c2c62847785d49f9632847f2e41664c8af8509363bc352c781fc81284d30a12dcb9214284a5067d5b2e633eafb561429f9750294971b450ac627e5b98a6da9a16d244ba857d7511a2eaa6848ada1225b42c610ab68b194e6d9752045b47925c344a33140913442dd75163534972940c5ac64b84d89136d6d31206d25c2f2af96d1e54d0369a2312d6aea0da344a32e40c758c31d5f4bc32ca32d4ed0598a715e4080b68de4b8fe16d25c9b1432be694a115f04092eb6a9ab1858ca30a31fc73844825e1fd631bca125d7536c14e73863cb797f36ca695f1ad59422cc9aea4b9a20c4965285630498973142849b5d4c7097ac616e18a25e4d857c1ac5526c6f58c26c378ce043abe2dea9aea1362dc136378fe31d6317561409b63d63594a136c1025789785d4b696e8998a15344ccb15f2ca09b1bc3154d58c2cc4b89b1430bb5e5635b4db39c91066c16ead95f5a4d28b7b26b68c58d2ada31eb2ac631657cb18b2adeba9b644cd30d1051ada6596516d34c56d852d4bd)
(br 118
(k 9 14 0x58c58c1e4a35b417ab69b64b82e658c3390ab685b5a51e4bf03cadabe82767097e18e17a2045199608158c39ca918b5746acad9161165e85e53b13b47c738cb17a9f97eb696a36a18958c57c910f231254ac64bbaa0978faafeb192ed28428a92fc3125496a12e58c2f4214691525b4bf13f1a1312b189f9635fcdb5745841b45487958cccafa02a43cb06b6977694ae817a152738bf5b5a51a56241b454afab1a9a6285f42fd792e6708b196f2e6548204b90d12941ceb19ab2a4316b182fccb204644a917f574b55b44bc63c63d7d0e71a12fabf98f31631e2a56d4bd6317f664c55140628bd5856d5bc18f25eb686d8d5a5e6297a18a17a1e4b732d6316f18b3155316d16d122688a916d14a2c65b97a2e55f16d08f8ea5c88f94a0c51b4bd15f0a35b4852fc2c6356af9432a64281fccb16d28668922153344618bf28a548356b19532440f224454b565fd6d17f2daa298a0a91d40da952b195f754ae98a5c9ce16d1362dccb0e71966186598e2da6642455d314196b682dccb244bd2d575)
(k 9 17 0x5e52f1a55fc6cd8f58cb7836d5b2de2de5785fc4bd8f39c14ad48c7b2634abe9b6b185f58f2ee39cd32eab686acb1a5e25ebe91a0b73a434cbf9b6ae8738db17a27ec2830a694e72f4698a115439c356b68d5b12694d097a6157508996e1a62b6b185e9426d8e4aeaae82fc699e61c2458589421c21c2ae9752dc5e8ba8af27e58c2e4d48579632dcd097a2fe0af56cb995361454cb10e12da5e91612631e538af344e70738bd58c9f85cc688afaba2ca5eac61a62fd3f6a465432ab98655635fd5d3065e4c2975284db2141ce1d56d0db31e60d656a460c3ab4a6256316328430c508e72bc2fc2becf9863cc67c2bc9339c8b068ac62e6aeafa1ce172508508e722cbeaea3686a4db08d5b46ac67d6d0db1ce285a51b419d284b69b630d69063d451b57906d96d6acb98e78d5adacf8b6a7e2a6bab0a3c84988f86d30c5f4bd15f19528a1c15fd6368425eb48d5a8a2dab184996334acf8a2aeac78b9afa738698caa7e5d4b18bfafa0b9284bd36ca9534c5)))
(br 155
(br 122
(k 8 17 0x2be2ee6186755b0df54d8116919d56c62d5f62425425c810409862dc8d19511a5085b8a115f62c699722f5590cd0db19a6f8ac8895bca114e6984098a08925cb70cc94629c25cb7234cd14a11a5c98604095b0f3254d318e9e8314c31532b65b99a5a82b24699a2d26d9a20c53441426199a2d4bd5942b2618b56141b66f8bb0b498616e739161ce9f86f8669864fca10df1a257830c79b1604090a18654b2a5086198a2be2845399a1e639c619a217730cbd34d4d0669b62b2152ce98b0a9b3215939cbb8c32a63c98a76862d4d06996e1866d99a1866286286d99a688c89da2b65ab2a16a16e1b66684b8b53b48f1533163e85e8cd0cd57d9d0a913d17a6185d8a7334334df0ad9865a94215f3345b85b9ce0a93345098610e3445097a12e76830ccd2d4c568d75)
(k 9 16 0x5e4b997b1571531e636c619a6ca9751790d330cbd0c098637cae87d12a1b610a708ba9862c595175294a10705951be5741957847f8f09863299d5e429c6192a50834c6517b2eada8688c32545ed9d0a72ddb90ff1e61fe618698bb0d3674d59b611630c5396eb4aca0d30f25390a6d8af0db2fa4985f4db15e5289f8a99a6384bc85d55b37c2b6b28e1574a106fb0a344b10d30a727e3787d09f9a64589f8bf085234d13cc0ad8de6daba22c36ca717d344bd07915e2f257446a7e5b844ccfaf25dc22c55cad9692a59515b085654d10d10d16555903e891344509851792f575113057ae6ac8b98f367c67c5a5951735659d19f5dcadaba738c595715957c37d5725ecb897b16302ad9772fede8bb95e2fa1a54bcaf5ec39c284be95ecf85ccc0b9a6545a579142142ae8604bc942c2aea6198a0bd157334b50b518a2545dd596943145f9530bb98a10a2b262b4a644e703155b39ca9862b1e5a8668b531e62c5987d12a6746297aba8c586286297a18a73ab2be82e57319a0bd90a30d572ea5f85c9ce0a9b16ba97a2ee0f20f2be9160f29f83caea62a9a7683058501b4e1285651161deba8509a63125a4284c48bbad2142d4aca0d362c595632b215e31c608d35dda50c48694db6a4a11ce0a130cd35d55d15b0ca9425bab624cbe9c21c2a98af8f32faab85b8ad8af0b731c2fa2de5b89358cc338416e56c2bdb33842b62555f2de619a62ba60aca0619422fc53aca408508af1525b850afa7082fa619c2574b339c2fa5749f9c21ce54c619a65e96a0bd18e5a8df29412a708db14a1862d42fea9b2aab8af8b52ba5e8e08df1a92f40eeea8c598170458c57c60ade5e8d1af6618698df034cc368c6d9421865ab32050ac634cbd9860709424a94e0e12047f96aca82dd6f16957c356afafe16aba83fd630ff6ad772f6aeaca668d28c5aea1c212630cbeabe5bcbd85ab12ab85a8428b52cce73b53d))
(br 115
(br 118
(k 9 16 0x5740a9314564b36cc1b647b26ab86095950c55cb51615d4161694c52f66249e832a43aea36c9ea860c52a45a91f0c568ccaada18a1b74bcd797734ea2af2b185e8c50c5304b19992ea2b24f8a934434eba98f0c117d5d57f31463d3f21c29a62847cc55647909aab22c630c18f4fc875d40a758d591fcc567c1432d43c97d5d5830ac91a2dc27d351521865d41164094e0b20fe538b321c30c8d0b3264c52fc3145fc314534b692217a42a7ed28a91350ca60855cc15f431ebe97f27eba85d447d7d3145d54319917d2ea2b6c1952b68ab8a919f315351e4db5cc3569a8e68ba8cb1867a85d4b94d414e9a89a952608f21b63445b4a917a2b26ad350b91352dc4d479085344548bd5d5a513d0688b95653523430c172a99631862ccbf0408bd5e459a5e15d2c25d45c96650d3d2d41669e89e9726041e4548c130227a5aaeabe85a97f2fa17d2c6b68d4aea15254d812fc1814d479163172be8608428f25fc15260b4ab68605353322c6beaea6d89f85aaea34a2da5d4795342a57d4bc1e41e57f1725f414e458b19992cc8d564c557c28a4d4bf06f8f261836d6311a4d423c9a86da8a5d4790b68ada6a6d86daea549722da4281792ea5ca6a6d8ba9964882a4db1964c85144891608d22c850bf2a408d2cc851452a5632ea6883297a1661452a4bf07904597e2c84d97a4d4cb2d591)
(br 122
(k 9 15 0x2d432c9f15e1955b431450a9aba8ad94d60c30c1e4284b9534694d136c152186509b62ea5e5132f41e46548d0af0d32c6469a2284534b91a32f55913d1b611f27a6996a0da408ea4d88d15b4d4b937c1024686d0812d4c3026cdb1b49909e9b634ca100eab69b6368898b52346bc234b54f4a9036d1f68c34c2ea534cb44c5d4db5e4bd05499d29a3685a8ba16a5e8a28ad859aaeb68bc8b325ea68b685990aac91a68b221be30c18337ca94f41666f8c32342441863c891152b68baa9a628548c50488bab687d0c98c89528991a6885b45b45e55b2351327a5a8c793d0ab9866d9592f5690bc95b17916327ed995b5b41b58d2e40da5c98d0b95b5590b18548d167cc1a9a5946949f96914e3c9a52b25a4db0619b658d9f0d1a7e58cbcb06b698a1a234cb197a0b69662e4d10d1314344bd05fd6353458d6d30d2f0549be29c5ea7a1654f42dc618a1a7ab696a18a1725086f8c50872f5a30c536616e978df2d42a429cbd0bd2d57916d29a2f4d15d55f)
(k 9 16 0xfaaf95717b2ee17556d5f15f5cc2bead98255d6d03057550d7d058cb315f2fc58d7d09fb46699c22b62fa609be152caa7a069abe9e83e96d304adaba1774f4322b69a22ae58d7d2baa282fa5a86a4c096ab2861aea5085aa8604b986b29856c4186ba8c129c30a468ba9421825aaba2865ecac8578bf55c47c67cbaaf22d55b18f54c2ee5651f0aea3ecb95709f67c56ca9b1e2bc5fae61a65ec3222d4b1376d58608c367c67c2dad18d4af2d5aeaafa6a1522b657ca9859aea5e40c2af8afa3e698ad9732bd35534bd061b0a344608345595cc15e47c5dcbfad2ac8db5742c65cd8f5b434e32abf84bda75e5632f65dc44cbaae62fe1a2df9955645e424cd12b23326d83c8cc98f44c3455920454aae17355cbfababe8362c28d12ba368b1897ada5dcae9752a42142f48b2ba368db152509791a24295908557428ac78da4686d9591455e47905e986142bc8d12baba836857aba28a54afab98688d8b0a2feae86185097a284911c21b65c8a95742a4d113f2642bc2c6ac97e2ba34513306468235851e57369437c1b65646d0b1b3e60cac9bee086d8a95e436cbc97a06d97d30cbd5d45b4ac8ac91a5f4d10a12ee33a5fd595755f061ae61732445fca90bfab236d9d5745f56d18f2fa24cae85f96e36d790429421e5c11750db0db2a4ac9862b2ae97a2b22a456485345695340adb3e2fa2d5951595751f15eb98ba8acae62b6cf8be96abb8d99933562f46d85f99f5cd5700f22d56d2fad58b9302ba85f89306746d2c4cc8ad96a6184998216a5f45caeacf8cc9773025ecba95d5655f4d4c5)))
(br 105
(br 175
(k 8 11 0x12630d5d5d44c8589a22faae8329860c35d4b52f408730cbd23415b24c31662495594e10a109317d16e5096a618674c592a0a136c5baca0cb2dc6196aaea7a0ac91a6183166da9aae8508a917d36cbd3145d44f4e11650812d45945aaba5b82c45a565344db14d2ae11e8f8bc9772c64095d2fa50aca1652844a8b52f4c333410e5a8c889e96a5b8254b915227a5e82dc50a7a5a82f24784796a2a48114e12a12a5496e669860b4aca6686286299a618344cd17a30d7936cf5)
(k 9 15 0xc8aae7988f98609555c408ab8b2ade1a330d635dd3d15757450c5b4c8aae2ee9e97a1a247c5158f07495955cf31592bab78bd14d30c4d458d4d2ba2f5773145ecab94d1791deab9636ecb18b1a7ab79860aba3e61a9a2c45eaee2dec7879865d3d1973ccb6ade438ae8c32dc53429d8f23e14529c619652bab79b6668438db1531b6bc8bbaba1573bc5dcbf1535bcc315915953429a58aea23414ea68d10d15f45f450953574db15928a2baa69860a10a930d4d2f4c5017ea998f2dc54c2ba7491a7985d5532f42f4c34d4b50a717518a2547798611f2c456c4a88763cbb9531592ea619a22b210e152588589a26d821d6f17e0972c4469a27988f88f97e1465f4acade2dabb98614e17e5a8c32dd4503bd4d30c23e5bcc316a7985bca116aa98db574cd16f17717a334b784685199aac85eaea61814e66ade4fcc796e29a2da6683354d2eeab8b7aa62a616e66aea0c333463d4d564f3053a9a30c186a69a219b2a6ca9652f210e594d13343226895315730cbd36cf55cc16a050a7a5e88f8ab8952fcb78b7a8a6686693d2d43349e9591955d4f530d770beade55cbb8812ba3141a2baa9a08730ca698f1b328abc84a8b7858b1ea29a211e28a43840b1e5a99a30a25412a669861865482e9a208b1113446199a12a9e91a7a9e61523d43d49514d314314594f504fd5b18f55cb7aca669a216509f96f594cd18acdaba16f23e5e8c516f334c336c5342a463cd112a0f322c36ca75146195d33429c1b6c79a230cf50408bf334ae96a1ea63cbd063c286439e614e6d87a9865e4cd5156f54d69))
(br 175
(k 9 15 0xd117954c8b3465746f8b6a7eb286fac60ff16eb29860ff5e46345e5a323e6195d5d42ccae83c97d17316354ca136c2ba9f88b2dc1421168f81b454895284348f21222a4bd6ac68c2f4951a12fa34ac66198a0a15944a87f8b7186ae8df08b163594ba8b297516558d5d2f42f4a54f411a54cc5022c652fa5e85eaa6baa6a0f24fc47d6318b5cc618b302a46b14d47c7913d3049f8b697958c5cc979991834fc4fcb313d58c2c66898230da529412f6ad4d1630a95b411e8f8f2618be8c3574a9842861aba11f5757d11f2dad291a62827c611720cb60c66573234619534d423c5ec13eb98c36ac0f24a9a52e51f097b0630cb69635e43346083a8a55f4b3191302a982f57d315753b430c6642cc2dcc71862f4e914c5b43859956c2fc628d10e130c5e92a16d56cae8c0aa6ba85e4bd2ea0e95e55d0b95f45e5810b15b4c10e10b2ac65f4bd03fcbd1634442dc254ff17a17a61aca66855d690d9aaeb68d5afa0934fc2fd63050ac661aca70b4613f09317ab19c222212a5e99a3042dcc35745946ccad89f44430cc137c1fe2dc2ccbd704cb4f44f42a4cd0175594d696d334810814f5b31752dc4f4a530c23eba9791865e9ea2ba32227ec19631660e1575530671966197e1820cb60c59a7e9783855d1ab1beb68f51969e8b685f82f5ab4f4e15f40e20b74bc58d535e4cb09347ca186598aba810e30d990870f530c8108b2dc6649f08d1ea16e978a193e30ca91632f56d19b2e60bd27d831ab54cb18c357417960cbb8c1a864f85e5832c69785e4b72c6a982dcf518a32cc35d4cd3b4b5)
(k 7 12 0xc197716615b2ba3a8952ea61855d7d0e12dcb51be9e8468ae88d0d11222845b90aae8408f2a68b53841521526f8d12baa69b615d0f2a6986068b4a48848aba2f2ba85b90a5e98a2c62ca618df0a99162ca5383f8ceaca2ca979a22542f64a9862f65e4b6aea2ee1c2a9861a5e186798b73154d0c15745cc2e6708a98ff22c2047f8f33440d63caee5bc811fe1965b986d58234f33041c2c597f0e15dc3fce096d63d63514cd)))))))
(br 105
(br 122
(br 160
(br 109
(k 9 14 0x5942ced682cea29b1205652b428a5d4c58a28a2b0e31c8118716751585314187514810c72b4384952e54d035aba902040adad6a8a2eacc81bcbab5a4a95a0bab169f8c59451673145144089515f16ec595ac380de5c92a34462ac6a68c58a9967366ba8c798b18b5342eaa69676446a5651ad366595790bab1e61da558c58cb796715b2c64fc2cec799b5bc6b4b397557dc35bcb198b61cce99b1844fdb318f2dec985698959d690d2abe59c9f9632de63ada5e9221022ea5a4ad9675142e4b18c50ad09918ac7ace2c66885a4d157d6d0ba840adac78b38d99de62c5b5631b347d870d892231c62cb18ad5a55f0b6ae62eac583447cb16b48b68b9b2231ec5ac69fa9a428b4816ec5b0e322b1a9a5b4dd051ada1895b55f18e1796b431cbd063b5a06f2dc6397ab6ac60c758c34458cf95b595061ada1a25b5ad1632da5ead205ba3ead969113316b3b0a2c61ad6845b59b5bc61c30d6747c5b42e4708ad6b58f5149d)
(k 9 15 0x6f8bb97aa985a45a9b35b55f0d995f3169fa9a1a223e63c2dcc7af224662c33cc5b1eb1ada31e5149f87795b18f246b68c7aee58d875341bea986795a24663d6d0d10c53e456a9a2ee2dea9833c9196632e5b4c50c7a462dd8b58cbd5d4a31450b1854d8b33c619852b41231892dd63366312bb97ae6854cbd2bece82dea9830dad58dcd33a4e89f9532be16662d63535752542845982645148139c2bc39d4d2ac2bcf30b695a534cf0b6a8a6198a3821b361cb1a9a14d145234816b430c186a290231d6d2e409d63c0cf614ad2054514523419e2ac81186186498b1a464092315633c498c32ee644f95b4b50cf0ab15b5bcc9a461873cd4514505bdbf2dcf324654d8b0b68bd1bac78b685e8dd0dd5345b57563d2358c13a197336b68dd2ca918a2b42b79861e615e33d8f2c6bb94609d51427e17abab16a685bd452ca6e8ba98b3561c333662d235bc3cd935b42dc5958f5dc870468ad35a5954502b461a8ad697761462430c30cc2b165699d19d2f57503cc61b168f95f31e4fc16ec78cb99131267ac6a692ab3835664d8f18637c1456ad8f33d670b48408374ab2bcb6b26c7839c8595e2dc2ac918e716ec7b0ead85d4b6a462ced38df03795e0bd23d0b16529a102b684797a7382f447a16316b696e0c5b5aa289189b1912154d08d15ab684d8b52f4594dd33d8f58c29a2042ea535632dccf5dd13))
(br 195
(br 158
(k 9 15 0xdf095152204db0df2ac594b70599561522acdb08f09d2cc13ac49420ea0eac48810b3234a929ce10e11b62dcdd0f90ea152468b784784a9662855f2ac0ab3e55f2a66f99a2161bea985b9ce458408950f93743747c881274549321c1302625a51221362458d13a5e8408408ea2be11ad697213257cdd17531216f54c951572a65e854cb96543bc3bc8f2debb8ba82547cad231c9b57c2aec49752049d037946514b482855b2de578b7ace3bc54cdf05357728431d6d0b762c62d6757ca908f15f15f205570db5140d6468df8ae5185a523222bb8a985195e57cb7334c30b68bd0bd7755f0469522ea5eb1e31abb85e8b3b626d4ccaca22212a2a4e115305742c63cab0d4abe4997a33231e5e9ce3325d4ad9812d2bb8c5aca54cbd046abe5dca990b25457c859952a6234a92dc6b1650c797aab85eab639e286b6abe0e72bd676242f42eee08afa163846c4bd59416e2f55f5b42c668d992ea57cbb99132a0b195723dc108b2ccb3ada738655651575b5892042a6638a984a8bd177594102668b392ad9abe47842d572b6246b795e37c57c12aaf91a0a1316af967594594469955bcb730cb5)
(br 137
(k 7 12 0x16a15a6d8c30b5165312918919862f28595e1b66fc16d6fd3548c5e4c4b4eb79770ab19d1355e5b12f615eb4826ce737d8f030caf6fc5a823cc31ce42c68cc69beb29770bd2da2bc2b426dab6cca723c57ada06b23cbd31a7390b0cd2da31a26cdf36d8f55c2da738b78b7a1611a16e5a9ceb286f95e6ac26d5b15729ce70b193613a6d8dd26439cf915615e2ad0b1690d12bcb763c37cb793530d45)
(br 109
(k 9 14 0x6355f534a284095f55c2b46b55f54c6b4c886b54d57c4e8dd0b2a8ab7ac60f9534ab8afaa6594b199a16d57c535630a2b225ccce97954c5f0aba3e2ea1f21e54d3146e85c83c98a5686291f3349b0a28a12cea69a50428a1534b903ca8a5685b4c29632e49d1a51425e8a29653749916d2be54ca28b382ed672bea69530afadaab83bd5323ea2b6615f55c55c634b4abe27eb3a9a1ba5a5650932bea9b160abada5158f16f5946b4335651695355f58cd10d108139ca68a126a0f54d64428cad2d26942d2a68ad514752e415a5d42054d1e4c51452c65d42ae738f95b41c255ad24e857cf915f0eab282ca778ea58c56aa62be5b481334df1651320265451a5351351d42caa2902568614b90812b462a9a0ea0f20f2b3991142569520a15345d4c52f4379751be28ab78c754cb69630ef1be32a63ab6077aea5bd535a45b55716d16d55c63abe4e8534752a615b57cb28afaeab4862d5308928d8d15f2da2d237450acaab85a4644a91d435ab28d220545334c3)
(k 9 14 0x24637eabb1215b2bd8f023cc355d7712358d6d0799815dd4518f1794d5530b70ef30c2dc850b711f142798c32e456847cc31526e8689f218b2c66897713234e5dcc32f54d15b04093a152569862ee18640854c9d344ab054cc31264e9f213615b5dcb794308111ea99862a6688ad96a5e8688bb85eaa65956f27e5b82742de4eaa6352af98616a24cf9068aa62b42b55f2ac0b515aa9b5a2eeaf9652dc2d234450aa62eead861abe2a6322af96a5e862c8f9a2a692aba82b44e98b594af95324c17439cad2ac51431e558b2a46b691a5a8b68b191a3165595337c2da35ab18af39c2da5a8a13e46e86e9e64c866ce7048dbd316a68a6a8adf8468ad08d2d46eaca0b513a2b46eada63418e548815355f06e837b7e13a47ade1ba16ac5abea99860dd59462d4d0c4861b16a68c0aca918b18a29e629ad9b1e2c606f16e38a5a986b7aa607c9a230cb2b1a31ab48b29756055f25411f30dbf05ab7e578534c303e456cc35b430d8b6fcaf0b6ab658d6f48c30c1454d4918b72c661ade62d53056d6d2ae514f90b68f948d6363ca359c03f88f34423cb515e7991a12e1021465788b12e5e8a742c2ceb29450af56ca98a985a93637c3445a868a16514af63c62c62d650688f95341fcbd6cd5f07f08f14d2bc810af1532da56d232d43e4a75dcab16305bc8f54c5b55f0f917a2545e454c8f205652d463c0d6adaee0815dd4510b27e2eec7a9a0358beb788f54cf93666e58d534bb9792d22b659d651775d46b56357cd113f0f957c4794e5b8a68d0aee29a0af5dca91022eeb2a220df2ea88aa611f56cbb8baaa611e2b62d5655b41a728caba3e2a677a9a918a28408a2aee2ceb295e28a5d447aa65b8d585dc8155c6445bad211f5a56717937659cadaca191246ab9690b52dd6d0b51772045dd695d55f30ccd))))
(br 111
(k 9 18 0x29a2f2514b6975274366b39632b24684f57b13d58c56cac95318d59c8d0a98fe2ce63d4527428aa698d1795b45b49aaceab9720fe0db55cb391e568ab82c6b3ada5d456d3d63cb51791571ab62d6d0535ab36d811590cd0cd4f4db5bc59436d6d27a565630dd31aabb8216336d7906fd570cd5e56d644346ab97931a5958b09159c0fe0fec89b6186ac967604245751672ea2da9e96a14d334bc9751ce59c3e53d0a699a0cd2055930d7b6cc5b4352d5b0227a2cad898d5bc61836d810db5b460430d6f5649eaae31aba85958b5ed9d1893025e4535b109b2d439d7b0b530d5b1590c5ab2b68aca7a186ba965066967534b297518d2ea186ccab2bd85b4c5b1e5ecb52ad5f09d08d13d30c558e12a457c6e9f2186186b38ab95339c1ce43abe33c55a2230a185274e72be186615531a2ac816557d111f255859c6b1136242e435854b122d4871592ac2a4ad39c1647c86147c922c499ec78688b9059d8518f366c49723127c861837972614a91a24e86149d3142ac548b68a90ab3e59b1572de618778c318f5d5530489a2b299a2b65142be5147529a5495a6dad227a5d4ac8d39b60c362c19d62d6936c2b66db02186ac8ceaeaaf827ac597557cac956163316b282ad8b5a462d7554d37)
(br 188
(k 9 16 0x2f65341bf44d7b56c9f86f5b31b314d28a89b1e5dd5716714555d5316d58c23416f6755b2ae89816aa2acec68ce859d8d4d45eb22153674c6aea2ae067af6a2ace15e33d1313f5d54d5cc1135ecbaab65b45a8bd0b56b417ace85c8d15b59119b5d55b5bc56d6509a98956cbd96359c644644645812eeb7833cb50c317ab7aeaa9835eb3a265d42dab3b22a682f5132ce0b5734d28d19892eec88b2aceb68c8b1a0d98af63d1308fb66b3a9aaba4608d0b75dc5bd535146645d58f27e0c3515672eeb28798a705b90b156c89a21a26d822d911425e88f8ef30c0bd6455733d4d3343342a64e8b7977334c30a997731eb38c794d44c534db2ea14e0ea6d8b7986669521525a8c58518cd5b459ca997730cb28c5963186ba8bb9652d4bd0baaa65958505d22628a44d8f14d18654cbbace17a274db0b68ba31e4e84897aba82ac751652348888883a96e16e469e617342ca997a366122b296336c2dcc3334d15a45b42da5aa7e1562dc2ac2f45eccc9ad59458d7533c204b72d442c222b7956688ab82f6c8aaea696d0a92dc2057530ccd16d16f2da4d98b14d136ab8b2b66322624b28d98d15d5630ad18a619b659d5f)
(br 104
(br 202
(k 8 13 0x2d2a995b3223225d4ce98d5649d17b2ae1cd50d6f15b4dc56d7532202acb55d5655cc5d4bd9735642ca54cb71b631e5bcab11f2de61ad2668b78dcb3a16a335570c7674c788f55cc5b222aeb1833ac7ae69f8669632eaa18668b991a11ad286756f16f62d9156455c9f98b15b13a3359d2861973349f98f10a235595a56d17b0cd4dc5b4b1b225dc16647c362ab99ac88c8af62f6ac98d5cc64463d735d405d6ccce90a2c62da2a4b70a930ccd0a32ac674c892a186366215912265648d5a54d)
(k 9 16 0xad9732be6685edad3358b2265a8c71592f62bebbaae35ab4818ec893a594bd9894d42dc4e85a8bb8ef05191a6195f0c35a4b999ab2b1a16709d19d64430ccd56411a66b1ab9865cc8b5a0f31862dcc79773359d1ba16763c2ac5bab246ad2a285656902bcb391f5ccde85cccd30d91173634c4aae1b91232e630d67634704c6b121592eeb398d28a62d915ed4d1c90f929a62862ab262c2ae63d5950c13f2aece8d606b2bd67316c882d4c899d23c2ae6695950c5ed5b066d7b31a2f6c895eb381ba51ab2322ab8674af0af59d5b1652d56f48c65cb39890cd6b459d911b32ce55cc49b611a32e6689d5656916931a322ab8c6840aaeac8c685a98d5bcb48c8aae6696757d6d00812ac618b72cea18b3ab6bb86755b44d6518b16716563d731695dc235915141babd8b98af9771b92eeb9acec682a5676242ce58d890bb89fb1ac594514558d730afb1633407f57ccd226d98c7ac6bdb221913165e844d9d2ee1f236646b224294517b1b31b357cc7b1616ebb99ab4a9ad8975066aca5d4594baad25b49f95f0b48bd5d4ac82d5650b55d4b499a1592346e5c11596940ba2f5755a46e58b11315f5d4b55b4c503fab22ae57cc507398a9fb3a2b253436c5a463d535d4334634b491a2d24eab2c58ab831e6daaeb486dabe13f57d7508117b6e5595b454cb495715731658d6d1572f66345a4ab9632ee6684fd8b5d54d0bba9a5ecb6ab25159123c2ee2cab498d3345dcc786dabeb68afab20b192eaf99b5d54305dd7328c13a4a8b989d28d5905e8c329a4a85e8bba9a51aea29a2de5a5652ea5cc2165bac610216eb9aee0e609728c8130ccd47da3))
(br 97
(k 9 14 0x33a50cb3aeeb28ce93d26aaf8c58b4aee19a48c57b1631d670cd5dccf1773bc11e2dc9527a16e204cd57d4d065d6547c19a8f8bb9230c5a465dd1f59d4d1910cd5955f05ed8b57d3d58c51458c62cbdabe246b38c6836d1f644204cd2beb9866aeea682546fc779522e662ccd53427a6d8cd322af8c8aeeb4856c8993d60465cad99d5ec56d772ceb2aae2d215f1b6a19732ce32e9e99d5945cd455bc50c18aac85a8c5594bbad233ab98b68c889212a55ca996a302514595570bd19aac8c28a299aa9ad22d231cba9574dc8f1b30f92545656f16f14223cc71751b358cb696a169366378479b614e13a2b45e8c523d5916d2b2204cd55c0c712e4a94219a628594b4a7a27ac886753d5d412a9e866b22ac91ebdabe2e60c55cd5926e2b65bca2aee08d2ca2b25eadeb48604b29771991691464a8bd102acade668638cd2de19ab4abe17a2e6644b49b613a13a5c84e95a2f5590a728c5a4b99770db1995655f335573bc1b6b79770950b29b62b24aade2be5bcb28b7aee66ad21595bcc715f05eaea4a96a2ee5bcb99462be5dc5dc810991026d8b50dd13a36c5ab221775cca314d2ca322af9773355747da3169066b3656cbb9730b999ac885aad2ab8bb8bd8af1115dccd1910c8af65dc565732d266aae6783355b1591526445ccb499aab9de09528c5a866aee1915b42eeb4991334334b555d1f0baaee062ada0b94f4669422ca19aac91a518acaae9182a69e95716d23eada465a86042da66ab619aac94631c3355715a2d59105191a31a56828d592ca668b696ab986149d16a335695bd95)
(k 8 14 0x5dcd685584095f48c5bada2cac68b9a8a668204bb95f0a9965204b73345684dc812d2624afb5a2b610eafada14216323cc5aa62eead8af840a46a197aba8478e728a898bb89193f5942b655dcb0ab91edab1e17a254255431422da142ba9021575958b57c316af9576253d0db05bad25d412a6799abd8c78c79425a45dc9199a0f963c8fb222ea44c33ccd1b6b9ac62ea4dc5dc6458f58cb98b29912eab78ba862d63334b7ad2a989b8b491f0a363d6318f5ec1b6b48bd9ce9f8508274e1234254cd26e644b4adeac8428a916d2b24f49d0db1521352145d11a4f44e972322568ac8acada2742144ea266285484a99e19e7c99aab83155b1531e6254cf2f66790256d231372b65b9692e6b2848c738cdab662d6d44c55d9115b1691025698d040aca23e2055b04a8a92dc6448154ccd0bbab6b6aea070adea985bd5358c31eb28c79ceab8b78cf27e63c66c8156d3d2d595)))))))
(br 154
(br 112
(k 9 14 0x50cab8d29a25e4618b395718533aac859cacabe30e8f848ade23e57c9d30c62c8982a89d5648b284186ab85dc9d065344bc823c9d30d671670db57cb78955757d15f09d55c22c5189519d1b1204bc8a2b0a4eace1221225658d16d2145cd452fadc8af8e71622ac07f564a32f6159675570b389d5f54545c2b22fa5893a2f66055f37c2f22f49117931a22c4e8ca1d41cd5649109122c55152619425682dea98a98cda8ab29572b618754cab8bbab65f95a13a898b797a0b7b16b295b17915b66c5e54532a2f2568b78ababec59d22ee89aba15f56c23d135b45e4af85697961c25461d4506195a5dd79634604605a92ee15ac58dc9795157d09530a5f4bd185316a29575f41727396561c1cea295b1a955d9b1861795f4ad2beb68c697d3525dcc5abab396a09b36c4a89d058ab21624e8b985893a2b5570b10b39624ea8a8b8438550b7a8a5ecb10578aa518950a123e55c146c295e2aeaf93a61828d612b268816d55ca2ace8b8be9a244ca91872be13ab78591d21562a41864e8bb952578bd06919d274ad59c59c30c678b715e0ea638f215e57c9d2855d0c08c79a95f445c61ada6142fa614b693a0ab2bd8f61c352beabab38ab8a9a8a1a55cd61063c9510e1dd770ad2e661d8b59424c57cb990e6955d3a4285132d4dd)
(br 137
(k 8 11 0x5198a37466c35b7e738be8619ce678678c10fedf8c899e739be0e72bd235ec19e63d171ce2e6a2b262ca66c2342b43f9be7386ace716e2ad8f61c18f2bc65afa1b663d731b90c361c5b57d59415d2b5731be3745eab2b782f267b1e0d9b222d5795e4ce9a2c79ce31e6eaf60cf39d770e70e70912f45b96a5a8d142cc79d22f4274f92bc2bcdd17ec3815e918cf3745746eae636d6f0bd98f16d0af235652ea5b463d672b4514ae88d28423c4d96a1793149d61ce737d5b)
(br 162
(k 9 14 0x8d3225b413a5b5670a1136589ce2ae0409727985c88737c37c73986b3afa0cd9ceb3aba1ce7485f46f8b53a41e47487488d5cc5a83a4bb8af39d910df1b6162738c89d2be9722ea2ae1421624595d08b2d4e73a49b1572de5f461c674aea1619d61d770a130e59c55cc38f21bf61d77534216535572cebe9d230e5bcab9be0c89beb38ce8bbb2229ab9aae0d21e40f26096232a2ca5c8772a60f2a69d2c39ce6195a14256c0b52ba3c94d2bc30db359c15a274c31366d8ae83ca9a2d4e917b1755bc2bad499d0aeb16136b69b6ab86a55d0cf11f3ccc30cf39c6cc336b79870b56ccc337c61cbd8ae8c33a430cd99be0c3234ae9e657acebe96557485142a689d0e75dc3cc8d0b3aba34459cb52bc1725f55d0ba95e538991a423e7387c85a9ce5784c9b63984e88d0f31ce578db24455cb786895d2bc8704e95d32a2fa438ca9812fa37eb3a9aab8a98a9967535871671d2bb8b38ad17d0af6ac9d5bcc35ccc517d0f319ec8859c7708d2ba16559c1542655d2345199161cf315d33c575772bc0a957461c993cc67ae63222de12e575673260f3574b7ae65790e2fa6445cc5cd7b31616a37c37c9d6455715d03b8a16fc274af1ab2de8f8cf19b37d7d59c23e13a57ace0df93ab397e0ee6f859d9b3a437d5311f2a66859161c6acb797330e6457730cdd)
(k 8 17 0xc514615f56cb50b51be1ce31cd5a9a0e1a9a4885896aaf87395f0568b547c16adf9be2fc314ef19b28dc30ce97a374c756d870519ba15e5a8ad95a2fa18e4e97ab78b295b0bb0798df5345fb7e3226795d17737eadace5bd7b03a94d1be5683297a2be6e8be93a0b113a6f81266e9f25a8ad0cf09d3bcbd6445ecd58be8b566cc698b0e70b537c37cdd04e9e65fb0e1ba2d4625876456755c2842babd957234a68e6873b2237c644ae8853a4ad09b27455c634bd83faae7397a19e18a15a74abe322314df0df1e4b39810aace94219d2855d0a163463468b22568458c50cf39c534ef0afaf66f91a0ef2b4950629426449d09d0b993a7797aab842c284df0a1644b995a2be6449d09d2f56f30c15d30c8b95a1861735bcbd17755cef09d3cc6f82f417adfacebd86288518f2345e85e93aab9ce5786f89d16f0870f2534604bd9beab86f96f274c337559))))
(br 158
(br 110
(k 9 13 0x30e708df0a117a2bcc316717a2855d05098631e08b6bcc5aae708c7b0a33445c56c5f8cf1535bcc306794330da560495089b0a42855c55cafaee1265886057731ec282b433db5605530c585eaee88aba708b68ae8a9b0a15e4a85f891ade5e8255575f4af9c2618be99a5a84a8850ab9a55b43042ba2f4c15bd5916a6191308d0c3254234c1030db13e4890f92c4254b50950565a92355d284cd0a10a130c3288d030c9331c950be8a71867c84aaba66824cc324ca194324d7d1b12beb38a125456d850a1153614498c592ac38b39430932fa2dc6b15f1266183f9425e862cb1abe36a316b396e18762c5a57724d5d2d4e15945dc34abbaca16f3e456b1e1672de6185bd670f963c264af1f2798db1c21f26786796f30d5706c4f90f9695571a95ec3e56f1676656545c45c33c559f20af0eebd9972de619bebe815e37d1755c24cc08abafabb8c0aa622e2dc2ce8b8b73e4264db18154d8f0c31c236c59c4c8cd12a284264853e56561d45)
(br 102
(k 9 16 0x44430e7797a0a99debb95f45c45c888bd22c3bca717d075332889be1422f55d15d0b119433c3cc6b08d23c564234a7070946618be9e65792a2b65751119633a16d2045888d6e4c890a061aee0a758c0a330d815bc30d77159204e12541e6bb9635d45dd5d285950850ad077254574a138423ca19de169574778b49e64585b5672ee4dcc38bbabe1c2bd863d9d2261cf62cc9ab217ac0ad22be1e61de5e8409f2ab8798e10953e45eaf6664d8afa8b8be851abe5dcb798155cbd85dcc3b3ab484a8d8b32be8ee0ccafaab85dd375ec1d44a8b11590ef204be9125195e08f17e7082244091e11a518913bcbd0812f62de57c565692fa708b497d2546d8ac97d3cca130c2be36cb4aba2d27c8224f95f4df5945dc5dcb3857b1e302594594d5b1e66c565775bd1716516f36cc7b0e0bb95ece9655743cc204204e119eab854ade2ca6d86d8cf3bc204598abaca5bc3cd673e41426d8cf09515a7094e2de2ce33659d6f2bc509630a10b79c23a4af16d2fc1e64099e15e77aae61afa2b21170a142c8d032912216469f22a57d37d4508d0be9528885b8889522842bc509116544455d0af1422aeca8aea22408bd05dd7b2be61c8117a5a42542f459102be888abab29c20816644a8ad937654254284815f45a491aba798ae97d3a4b5)
(k 9 18 0x11744c5b459cb95745b4ab9862ae2caae84295e30d5939c2aea18578ab8305570c15bd6530c30d85564ef0b496569455c9d09d2dec28142d289d57c1d45497e30a2fa4eade618ac8c59a50bf142bb96561410b62d892cab48c285bc3a986274a111a4aaba708ae8e9057857d7d1dc499d26185982dc2e57d57c579860a163c5c85caae8985e89b15e2e56d18715ea29ce1666f85988b18f3125742bd6d27e5848107658f23ca90b2b1e5e8ca8d68549b331e1424ab2a2f5812ba1953663165dda9312408c5b1e0956042558f15762cbb92608156cc58bbaba2f4b7595371950ad8a905958454c956545eb0232a56cb19675b415e2b688b2aaea461b561c65c12ac78bdaee2ee63d6f50c63cbd59412a61d8f28ab18bb8c79be604c78c392a20461db16b46e4a9514b18bd59c33c5e8b336a34a7a48131219e5684a84aade2de5e98619e1be6c462d952ced986f8bf61c6e4d8a8a54aaebe8694cbaca634624574d28aeaae1a94456f30e2f56562c30ed282ca50af63aaab8ab9872a42aed297ac5afa2de61c2ce2a4b2b0e634ae9ce366ab85f9a52f56d18731609568cc38d19b162d7d05bb0eb68c3abab1abe2de5dcc4857cc48ad39c5095231208592ada8b3986beaae3161b12a4d6a8ac78c39a316e35ed98beb1615ac7aca1ce1cebe857b1e1876b4a10c7977704ad823c50b5a625a3316b285945991a31e50b4a408508ab95b6242b66cd892ee2fa6258b5945bc17ebe96711eaf9865e8bb8b731236ab2abab48bd8d2b1e62430e22eb79b312a91937336a9839cad312b497d187169169336e08e92cead97d5942f6be8c3aee2b62d236637ce759c30e73873ad2b1b1ea284fce722234a654cd8b7b129196957585384b5)))
(br 162
(br 110
(k 9 16 0xc9ace54c11764d6763c5757708fab215945c564cd8c36fc3428b8ceababbace63d7b06fb1e16d30ac79f230c63d6516754cbbac637e1a22bc22eb392ec782bd672b26846459b23462c66d1f302618714a154c565770ac99b62c376ce9b6376c7acab7870858d672262bcb11673858f45c2ce2cec78de79831eb39e616531eb39f22ee336b395316763ce124c54c5345791f2ca3797730c2845345356711a578c78c5857986186a99b359c89aca5b85f8b695b11f59c534b197eb28b18e12dea985f91323ec79b6c3856d93016e62d1f2ee70833ce163c2dc2ad8f2bd9359c36c2dcd09e6579b30db16e7088f986b38708af63cbb95361c5dc322b68748b55958f58c63c15ec79650af6856705b95e30d910e11865b4db5bd4101265799e2262cebb96e7c85b8cf54c6cc534b70b75dc59d8f0871a2087162174b72d4cd2b279864cc3b1e5bc669b6177177574615413a4614535c963c36a2d259446b3a68861d9d5042ca5b8cd9b65dd5d59c674578a98c9aee5bd5d346ac9c2095126ab86da3e2ae2fd771b32b266c2ddbf2bc58c5dcae95955ccf0cdab254c594db5bcc35cc1993357b2b20cd1c21f2578898af63c0976cd1f3cc0c28d16cd1f2bc5f8df30d870b295d37c575770f904b9f2578e145c0af5751f19e7986ac5d95e3026f81dc6f8c76fcae99e61af6b3838517013257ace7c8316579f25bb1e1be618db1670c79f26f8b3a8216747cc318e67ac617e47cb699103e59b30c57422cdf3345a866b1e2ce5499e15e2fc4985791f30c1865a8a90a9334cf16d2b270a2e23e08d1f28b8a916a5788f9a20951622645a89d47cc318b63c62cb399e574f3066a3e63cdb55c3845587096e3222cec29732ba678bb9e619b59ccb99130a322bb986054b1e678579e6a18dd879b22392396b39f230c47d850b53456d15723e284db5bd7d)
(br 102
(br 185
(k 8 13 0xcf1a20a123e4a9992ba3445bcc30b716f54c2145a95d33c2dcc30d136c6c45dd795f5670b7aa60ad47c2fc679422ee5798604ab1e55cb7b2a2ae5bd5d29c18f5a4c9b3a654735993455938455c55c62d772bc1dc17e40aee2dd1f04392a0ee409535bc1c22de5ba160a12fcc322c10ebe88f8bb95e5b96a14211f2debe8aeab24a830d1f0812148b33ce905797e0810815f55733c0bf28c548578a32555747c2ca5b97d17d2bd6f0b72245c8c52da4085b92a1023e57d05ba3e5496a1022dcbe8be96aae86585e4cf6cc47cb78beaf263d8b0cf17d314c322c5bc2fc5bcb71772b23f90a2ae16216e5f48d62c1fc5baee30d1f344f30538b7b4e316344c3b1e6d854c21d8f29ccf0cf5dc15b63c812b25f455cb79165dc57846aba7982856f0db55c10eb7ab25f455d7730cef)
(br 190
(k 9 15 0x16708fababc82bcf31b91ab6a5655b56f0384d99b337c6cd1f31a61a2e2dc2842f2d9a3e6d8c5834461a3e594c7b6679acec38b796d35661d771911e61be19623e2bccf1b33851716e5dc47c4b95d2de33cf359c15e1beb2ace61af631e2de22ecb86a58b63c6ad6718f2de3cc6197b5dd650b799e2f6bb833cb12eeb3863d671d25b8b396f3ccaf06f8e11e6bdab2a18b786ec5b5ad61cb39a71626f8b69f22ce216b69c2062a3e3841868f96e74aee23e1c2bb99e16d040952679be3e45b4e163c19163ca136d630811f22a45ec6ecd88bcb56bb9971776cc634152d999b47cb78d9854b2265cc596d0813150b37c0e4254c53a4c31422b45888d1522259918f0c8b1ebb9de2ceae8f908115a0f2628ae8c5254e933c0ef22cb11990204af45c5aace5748d08d34416747c47c4a8cf2bdb30af50c33cc8af6102b698679842c372b6a2e0b566579204204cf2ba33a10b674810590f3216409775e4ac986708b68618d114e5751f1b331611f204438b6936cd9be16230cef0549be2b4664812ba678538448811526f86f9f23458f36d57)
(k 8 17 0x5bc47c62cbd8c598132265c45d9d18ab7ab2618538a163c15235a40b1e5645b4688a90c798b47c6596514240a2e2b26196216523e1cf56ca98e0ac6c790267854cc79770bb9a259cad2dc47cc32ba21622e2fc30caf196bb8ad8d9b3a7151716e2ad670d6942a98c58af35a85b1e30e31ed69772deb29021631cd63d8b11711759cc7af61a231eceaee030de932a344811812559d033ae08c320430c6892ac5b9ab7859d9d5755938416732c5dcaf06f90e1be5590b63c8108b95e6785798608163cb73e431ea986783455931e8b96216f564c33bc2de5785956f2f65b8e09930c356c09545c5dccdaba3456f62c5bd7b5642bc1868faee15e45d5959c5ec8b84b9a20b522e8f8409a210e65862d172bd6f63c1776859d3025943bd8f61cf315319b35ab78a98ef2de56d652ce2f22de59c539872f21521c1205631ad5bcdf2845bcd163c186c38859ad18666c63d655bc30d6747cdb)))
(k 9 16 0x619652c61be53457846b1e31e5cace15a2da2dab296319d2daad96763caea2629a2ba3c8b53a415aa99650f953468aea29a1595bc0ba54b1e6784d8b154c20456b1e89b1e6cc37caf59c2ce6fab22ee63cd1177574e718f15d17739d593bc34463d6d167534f90d129a2ceb68bb8acaceae9e62da2c6a681026f936568b7aba2ba5356736c302348ac96739c8f82ce73a9a1be3a84095d594ad08f8ac9ceb38b2ade1cebb91a61ad2067ace5b59306795364d8f1671ab63d5b16d08fb360f353473b66b38898b6ace6cd651652da5358f17531ea9b0e03cd9d2ba57ace33a5d4b6b0ebb85d4df1d259cbb8b29b60e75b45b57563d630b29b62eab6adea0850461a9a18611f3cc1e6bc99ea6ace5b423e3bc67a9aba8a68ba94d2bc5356763c2bc33c0de534af39d8f44c16f30cef19d157534f30408cf1935dc7791f574e70618e75a4469a2ac8c78142bcaae69c59d8711363d4d1572de564b391357447ca6986055d4d3bcc32b43e4594c35b4db5cc1de39c5dd855642ee47ce759c102ae8ab0ae8f2679d21ce588b38aeaae2dab79e61632dec2837d672c6548c59732de59d5d36c3cc204e72ba18b56439d6336c5045a95d3a422e66cc7a86ba9361770de1022ba3cab22ceba9ce1523bcb115921645c234cf37c2822d5673e4162204e70b52ac1bccf059d41274f93a455cae95905bd1716a409732bab39e6578578509b615e678678b795736cdf0664df1b315d42caf55c0af6fd675ec59cbc96d58c55d7339d1305cd5d5bc47c2756f58c35665c2756d47c2b4cf0b69f23a56f09d16f2c68f83b8a92d4df59c1943e44093a1f25743d09d09d3e439c7795a32eae8f215a3e4b555c15e19e47ce71beb38b184eaae5bd590e70f308139d672d48d30d7d)))
(br 166
(br 110
(k 8 15 0x1a211aae9c22e63858108d56457c74836d5f2b2132679421693851f30c5f4334c48334cf1b6aea265dc22e89b022262ae334f917ab68508ae8cd057a26c096d1e45742fcaf9f24e9860ab855d5f2ceceb162e6bd9775745eab26284282dd772c66a4a08b99672f6688c5b0e14e5080b76a4952847938431624663cd9af661c5ec2dd5d1872d2689575dd9d068aee15d1a2c58c3aee42844db12558d35232e62cc3ac666837ccd0aba2e8986a49518a12a66986c08628344e121457cb99873356d59459c30e15365c7f366c3ace594574b99655ed8b1652e6c09c21d2187384384c35ed771171be187604c30b9aba5f447cc7b0e70ac627e186b387082bc9d30ca318eb685dc8baf637c5ccc31770c331d6356585)
(br 98
(k 9 15 0x8b8ef17d3cc142ae8aba2e738739a215d33cdf015eb998b575570b38955745f5175ec6142bd5d37c07933d172822ba33c36ca91626f8bd0ac97a17a5f4db15b2a45045f51759c284b39872b6ae9ceb197217a17a2a86f93a0af922c3859d875a41e4b387c93aab9b60bd244af857cbd2e6b4aea1be2cebaaf623e0f256d750c3abe59cdb15d30a2222be40aea2b66d9be08d244e958c19747c912be5a427428595302344be89518b1736542ce57d8b6745ccb397d65d5d15d5dd570255a52faab97717d59c6055f5ed5930c30cc391116963cba8ba8790f32ce468619e633ca91a20a933cdf0549622ce619b6b48655693e56d01626f8f959c222b39a2b686895d1c9655575f42a436cf92eac082bcd1068d690f35f42d261b2a40aae1be0b13ccd15ec4a82d2abb165d4b99771575ed5d56436caf8af98661c2a468ad232a254254c317b574e901fcd11866d9f2b199a0678c35ec45d6731e7486daae1676fcb18bb9670ae9751a4ad87f5eccf05e9852b6b1b1e2f21522f4ae8ad98f3446195eab9ce0e71a43f8be873aea33663d692c62d2588678b15ed671173669b8b48db0db63c216aeafaab95b37d13)
(k 8 17 0xb12da2ddb32ee08155c5b57745c4585ccdb3e422c13f5a5b315e689c22ee102588db3bc31e18f3849faf6b49530384ac8db62d69197604216c5afa5dd5715723eb18bdab617d574284c317b10b58d590c79d2898428a123e6dae61575dc3a57b0618db3e563644950b38aeab22bab1b6a2d2654bc8bdb22b68f316e1e68885890e688bb8b69522226f8e92ac1626f91f1426d8888d11112841be54a3e618bb8ef35a37c4448f9a240826c40adabc8beaba3e45e8ca1b50589a2b68b6aee798bb97a16d30e58cd122e6d8da9f24288b85e9a2322ca98717d23eae92aba85cc650f325457cc38618f32dc3a440ae648c58cdb6e40bd384bbaf21b317abc8ef65c4fcab068b1615d18b344e15e4ad1572be2ae898c5ac6da8778d122635a44cad6745cc63ce10f32ea226ceb164aad2169654ae8918db05a5775e4812b45a436c55d132eeaeb3a18648c384db2541b67097a508af9735b565)))
(br 178
(k 9 15 0x79a2e1e6428b19570ac8cb97b574b69462b263ade57c6f8bd87496d60456cab96918e3484a8628955bcbd8ae9beac8f22b60df59c49ada5a98618633c22ea1afa32e56d2314317b146748b52ba5b8619b615745c568569a215aad973079a8616ead9862b63455d5dc314224629f23165a87ca8631616aa19a22f60ab2d54307757dad5b456c6195d18705a9f26f83a9b910a2d4d15b56711f17d137634284bbad21e630d7b574382b782556f634b18b98aeafa5a57b0b12ba19e4aaae8b88b8b11566f85a48911a254d1564cd0c30abafa668574ad214575770c78de07722c47cbb92a116c596e15f254ad81dd6361c932d42b43448516a28424c2b42b58f1865a95d3a42ae2866899a19aae86192a664c295d3a45596abe8668ad0c32842f431ca118b04a8d25395a429b6dd84a8a9b0e47cad8254af0ee2b60eab183ab0e499d22ba254a107f14615d18654ce92d445c56cc30db574a11e417e45c689411ac5dd5d0bf2b445cae8a115d29c58cc58a3142568569a26d90a2d228c2a653b0e1692bea1a2e12a0c3164b72d450c50c9511f56cd1163316ae99ad686d857b162ae382c3a2e15f61d530b750455d5d62c2fa5a8abb0ec08e22be62cab88bb02438b6857aae62d8f0b9b1e5757759c15a332254cd45c2f64a89b850ad242aba33a2e64a82849511a5ed5d095075284c31e40fe28c8d17b2149b842ad268ab27082d4c7ace17d33cc796d58c32658c4c8d1215590bb99e2fc2d4344af63d5b0ac8cf58cb395b37c156344851be30c336674855756f0bd2d208b37c5f96f0bf5dcac9866cc5bcdb0db63c099624f917a16a618bf0bf3352355d13)
(k 7 10 0x2261772bc61ab219e19e57cc311a708898d68a150557624bbace3165dcb1afa2ae749c22a65dcbe99a5a86a45ed592bcbb8c30bb986b1859cc35b49d312565591d212ab391a2f6be8cdab259d772a62a4bd54c8995915e4fc564658bb9ab6ec30cc4ac6b38ea2ce444be96a70b0a2fa1e6ac8db05799e89815e4681a4cd28557095142264a308d2faac96d132235572745a9862f4c5)))))))
(br 155
(br 122
(k 9 14 0x64430cc18c3845a26a9860cc30c32ac6795333454cc19b6b48d9ab21833026d86da7eaf8ac9530ed58c334ac95305599aafb3a2b254d8b1832be2d454ce7314534322a999a2be19a77b5a2b20a530cd6abe1dea9b3a50aea15233433c6385599a17b2be66986478ba8224234a930c54caf956668a50604ac93a618c73859d026c990f91c24e9862de548bb0549862a64597215254c2ad5f3358b0baabe54cb505a9895d45ec6ccc1ab6b496f2ae1c2b1836ab23025d5530c306d9862deccb465d4a996357ca14f42a61864e8b515a2b62b2cd9830c3942a998abab0a2b22f657cdd0ef055b16af99a2d456430c2048d156668e10f92b4374a50f90f91026696a146688fa0da2b456972234c6b0a18e528d113d2d409f235970db3bccd1b315730c54d8717b2ad8b0578ab334334ad6748f0cf0ab31c19957c7930c1b4bd8619c22aecca26332ba854c7f98633ca30639c2ac86386146d2e4569b60af98636c9b0c30c357c8d05d4bd902619de669420a136c15aa986f4a15345aa2610254cc189f0ce999284db334ba818666b3a6955931565)
(k 8 14 0x18a3fc0c53068898616a30a2ae5298a5ed1315b136186af9feb28665572ba58d7d0a13326141b5a50e70ab9532c650986ae95f56438454830d5f2f63bd750d99a33fcba87fb06604234294cf1c255d1359454c36d830af15b28c55cb3564604c18ab969564ba9860459ceab8b29571522aeae94235635673af60cf5ecc195e0e75ed7544cc50ff11329444d810af8c5594cd061abeac9baa6870870b025ec5ecb1abe2aebe8a10c195f26c3e4e11de2fa0ff6646d2342feac8db5742bebd85f57b0b13823e8da574a15943bc2cab1abe2a5750888cf58c30ca51830a557ccd1112a4c09a535a2a4ca8b2b1288888b0a15f58d7d38438430d5f1527f96a1130ff57d6516a0ab986af94a1fe2c616330ca52b23fca126c284a93753d0459861861865a9fe0cc98a5f55955c17d314314b3031aea4d84d85a95217d664ae98a619ceb18ac94d0cd2b230d75444ed))
(br 160
(br 122
(k 9 13 0x811c23b450c0fe5a966678a99562da3845d4c50469025a99635a7691a408a55b4c285b4815945e54318aba96530a0816cc224ff5b46d06f5a4c30a19fe0e2618284c3156cf8709751835b56331c30c33c57cc350c5bd530738dd50ca98409451da0cdaea7696a618cf84098655ace43826cb698a61c70ace1feb798650c59c418b688330e25cff0c38971913756d4ed631870dd58cb285284095b3b4c30629daa6b062ce31eb48385675155307fac614318a6192e1daa987f8cf28450cab5d4a317f2ea58c1ce58c58ccf2760c359d5b2d456cc7830c8d13ab3963167294dd5b4284594ba85a5632b6b682049b2745d54d39c1e4a509d0ad96a408a530cc51ab2a6332ad8ad8cf0c73fd630c361c534b694a70a260369361220da4e8368feb682d2b6b0ea1972036ada4d8bb28656830a4d8ad1e42da369022645b45d42ec8fadab393a2ca58c60d3f11f29ab386f244c50a32be2eaa182be56aea5944e8baadab784e854c7f1de06d1e49b2e42b4c761cab0a284092228c4c98a1664e8c318e0593141e4a30a330c1463698e5281b49b18e5692e18a0c48aa3f8ef07f19e2c6638c39864fce10c39756149f8d4ac6628da19b30c1635d42c9365c8c52741b42a8535855d45d4a68f2274ad284db)
(k 9 15 0x39c2fcb395f1cecf8be9b35a42a44b8af98663c6a5650b48b397d1fcb918f1b6489ceb1854cb3b56574c38c18c367c284beac6708b486a4beafe0db5fce706963d63050aba67c1221fdab16d5a4e718f196b1863ce75d56706d8a10cf2bd9f18f2cab1ab6898e08d98be93b39c61c6d8cb9ce33d130cf28cba9872946dada30ebea3e1ce5d8be873b0ecb986b3830e6d8685872fe7385f98708b29a73b1e898d984b8bf1ce6d839cdb61cc356c30cb697d5bc2ba59c6753b61c6757531ea9825c5f94d05895ebe8d4942c782fcdb17d61c5d58f5941675e57d1a55fc63d6d4ec36c2ce67db35b45b4bab1e1b6ae8c38d2afe59cb6afa73ac6a28b28b198d18e0c194613a899322c454b0ab6855039d7d5746196d3142265494a0aface3a4ff0c3b0629458d13186b296a16363c30db31872de6ccb1afa29429428c5a4b398744d972a41873fc5fce719e30eada2619f0c56a4d39b32fab398b58c5bc7f87c94a61adaa29ba0db5b42b659c6283c96a0b560d755b4c30c351405194a3140f957d752d4c35b45e45984b98a2ce2cc6296ab18c787f8db58ca9a8a658ba82862cd6717e5a8a185aaea5c85a9753156d048830d6717eb696a0619522ccb50fe16a4d9720bf972ae96d0ea8b959c91091172754ccaea62ac616630ead85f4d998f31421c21d8f18f36d6d58c65d53514e70e11630bf2ba58cb50a318330e1665f96ad285ab1ab6830eb3ada3322dad2b0634abc8b195d5f4c50beac62ce0e134abfac62c6315875e463c2eda71671b62fd875b5454eced))
(br 115
(br 122
(br 200
(k 8 14 0xb399644ca982c65d8c3374634c29722d416359c618dc98d2ccb516734630ac69721725651f09d0cb1864c91f3756d05b4b344cd12341e42ea4088989d96610e61855c8f14d28456d1f36c6d2e42041751c15b4db30a369722ec6593a06b2ccb50679422ae2b2509862d4dd26c2842d416a6194223d3d0bb2a617659860d6d2a621c21c76a9a61ace03a98660cb1ada0a11d54d2e46d16316d2c6514752742da5c9da29a1675a56d28a569b62ce2ce6189d8b497554c635672c656cb9065ace2ccd144ca90cf9870a144c30d7b56caf8afaa62daab8d99570a10792e45698613a6343445ca8a18f5158744c14530d871875e55359c0f256857972344374a156535)
(br 175
(k 8 15 0xb31763fc26abc8b498d5b53b076b1a1fe3b4b52f66186e94d26acf85d85a96930c9f83b4c35d41f259ced26acf8d58c31a308967cc6aeac190e0c32a4374bb0792cc2ec0f2b4986508284c31664e8b38b39662d25098d2e467c598a91961da1da549865aa7a2f650c66468b061814fcbd9752cc4f5635640ca27a5b46d2e4694ba98a17931a5d41d54d0acaae08f1d59f06d634b3ada5c8b1b3e368ed33a1791b54d34a59459d75314790c31663145e46343b45c8f2b6b4a4f4ba93a16353461c9f96335a13ac68d6aea4f4b928455c2e4488b296d55c245751e41e41da1a4791565db1a56862809b5b5ad0ab0fea698d2e4634534c52a46d0c4a7a31458d6d1ad6349d19f2c6634d109b3466b4a69652ea634ad5a4db)
(k 9 16 0x29a306166c7ada0c359c59d5313f60c870d597559c22d532c62cead8d09b32daab8579ab2a658cad8624c515a312689162c667d6763d1309d0369861864e9ba18931e379520da1fe63ca90c359cb918f18f624b54f413a5c8558bb166163384c31723684e84e9c21721e4ad09d172468618ad2858516529a06d2345689d614c509d163234cf9a2ac8598286c493a1631fc27467cab8da4dada5c847c4fd4326cad0c315a0b1ada5c8c4a9a2b47506916d1d49d2a466cc19650ad4fc5b56319516d1749d0a15d459d4d314db16d1352865d85342056555c2aeb68dca9a2a6c28da0dd5b5691832ca5a9861861575b5a51424da9a56ca99671672853516350c2845b4ad9631e4635672a4b90b33445e41e56507953458c67c68c9aaae3cada628a18534b1972b68a18a92b4594c28caada534c55a4db0a698654c54cb68614a1314a19b6ba85589d1521895a4509722cc0548da889c22866e860ca9a8659cb930c2ca5082a58359c358bb2d53d0ad26a59c0f22642845a9025685149a96626a56c9b23458c11a4d88b56c31e68cdb55d6d31422c59ca99572cc579a21656cc594205572f22ca5d4b52d2a984788b2aeb3822d530a9916b397b5142d4514bda6a37474c9a84d4dd674284548b55e49b56cc344d87)))
(br 118
(k 9 15 0xa696d36c695750792ceac826cb32d42c6cc97f0ab8acaf659a6a2f2664b6aba2862b259b1a9d86585d4c12cc5d4bb3fc564a68c685c8915e44ed7b0db604332ab82ccc113abdab29a85fd5d58c1595fd570d5aae58cc51576356d0734b9056a6a4882b491152628dcb1a3caea2c62ea5c8b1b523564f459c9eaea2b660cbf5b42c6ba85d4872ceb6b025a98632a17e36da50b31362ae58d4318154d45056d3516abc8314db1662fcc1ada16a2da9a8b6a8a4d8a99835753b059945304ff0a9b029e96a5342da5aaba05fada5ab8a2c2574314c1ada535a515d27aca8b394d2be08d34a2d5794ec55d810488d9ace3c8b51572fd6d4d40f259c1e4913fc5b4b396aba83a5792ba58cb685a88d1bab38b38b197b56ca997e5d49ea8a61b0e17b2a417e618548b6a861d530cadac654d75054ada2c65c8549fe9e96a0b395a15ab68a91431b359c244ad55c57c366b3ada54cb530c61cab85b58756c186c3aa61535fcbdac29d867cb91992b5594d44ec11ad9ace1365b4244ad16ab185d8b32a40bf61d3554c1662ed630ab9672c65cb0ea181b44e84d963194469721021720ca48a6a568b39532d421c5b48d2a4c351591050c50c55d675b4c30c3ace5753b2d4ac85c97b0a93520c350d810b316710e6185997eb696a1432d4bdb2ab18ab95d0ea99955c332ab95d2f69d9861523064d837a5494d1e436986286ba82e4bfb4a62459d7b575630ab8c32f6aeab26281b6d9aae16d0a95ec2a5b359c59cb68c513d2a46cd9755cc317f2f20db5e44f4cf5b430c7496d27abdac60c8b1eb197b0ab9b6b697517b56458c58cc359d435157d)
(br 110
(k 9 14 0x2ed4315715754cc39834ec0e95f45f810e2a97667d8f5140bb27545565630c3a6a16a558bd8c39592ad45022d45565630315592ec5ab06578688c18af9422ba60d6732c5ec2b2bd9a2a19fe2ca16716d594ae8dabe81b44e98aac8b38ab9432be588ab97b565350bf04e8b1182bdab219b2c53551409b1b56503c9571572fc9d0b68da10eab962285350be98109d136b6a6a5a84e82749b0e94d4a105fd3527458cc393658899514f915d0a10275675b4b14d42feaeab2037959574c51672b65643a45084e9621b359d6d191565574d4491591594d4588ad85f97d59cb12b2162c8a6a26a1676ccb1afab682aebd8d64d93a17d5644c98aa2826d6517b0b6b0a588be95926d450ff57c59406f515671455642855d5f48898a0af93b2cac3ab62ce58ada64418ab686796d59d7d0b1605572a617f55cb295b2a611a30e362c296533658ace162c8a8a2aeaca6a36916618bf85a461ab6bd953050a8a142c8ac60bda8a5b5912caab8234658c35143666ac57af6186cfa6a1865a82a466d7b0a963d4516ab4ace13a31ea28588a15945655d314332332bd862872d6d665ab15d65c68aae1ab5945a8186458cf4d5450c126a514ccaf61820d61fc8b0359166198ab38c18cf58d7d13b0c50a9a8a3141b446aca45822cb2a8a2f6ad9534d4c317e0a29572a60d63a45094556c8b30c0deae8be95d1b456ca9a6a628264c52a49b61d13)
(br 98
(k 9 16 0xb32eaac99f17516d36cc31750792bad4ac60c315736d6d18f1856a46e56758d870ae95b2ce615632260c29b6c398634a575592841672fed597b44c67cbdb0a2f639230ed887f6156304ea262bcd107f0c1ac659cab98654afa1b627460c898b39b616744cd11b456467d6757459d6315716763c30c30d675b4186c3ac654ad23722845956d1531851cd34aaea265d5a10ad2a6594a695d1952ca534b6b722ba58ca6b4a6d85ecaba2659ca19530b3adab1b1e1b30ccaf63a665d8711f61d8518711acc8a92f6d99860fe65c304cf0b161d1359c2fe5b4cb9861b656474b66022ccf32ecc8a930c609620579626895d33289aae19b3325ed5717b63c59c6db0ea1819e368b391a344aeb5218622e4d8db0c32c4b38748b1372c38d48d9b62c7b0a3ca47c2ce565851b6d9afe33e21647c67cb399ecc868b52b68bf855d0b34e5fcb10ccaae396c397f26d7958d7d1872fe33a33e0b35f5976cc5ec2a5b368415e619750b30b12ea61af6186c3b3663d670cdafe63c684c7b0e342564d997b30e61ab630ea185d4a12cea98c78b3ada654a6867d790e49b142cca842d9f63c6c5a56157d58d6951411637a5d4c314d0c12eaa2af605b4c367d4d6ac6044ed7b50d6716763c5149dafe0c0b66664b0962116514e91432fe6d865cc30c30c333dbd1432ec30dab59c276748bf0af32eb38b393b6acb355c186b38ad81623c823c791366d8bf30d570c350d6d059ace2da14213adf8234b165c5dace09d59d431c356cc3061acea9a8a09b56c2daadaae50cb38ab9432cc724b3aa69d8b38b283f859b2eb3a8a0b28f22d49b11a13608d66c6daba508af09b1bf0912850b22c2846ad9b30d5b17f09d0f2ce8ae8ba845abaa2942a9a26c382cce114d03683caea2746ad7d67c2eaad96a0c399967c459622fd575b460465d752f6ac9862fa3565e59f16d2ba6ecb399f61c55d7f0b533a33ebeb025ed3b57d35)
(k 9 16 0x5146d0990be9825148d2be26cb305998244c9f1522fa306598b19521635f4cf15611a1852346ac59cc2b0e30eb195f1b57d0c3afa549867085e4c0ace2b6ba9430cface2ceba8345452b6bda9a55c3456d068af666559060975226a28a2ada5944ed5d0d999b0a2b66bf859db365cc305896730c30c5d8db4edab1990e16acb355c55c175514c30c36cd6716750c1825d54527689af6be8baaa619f304ab85f59f3840da5b4489867f8645570db16730cab9916340dabcb3e5ed3b1990b9186d5975182c0867cba9865ec59ab2af854c5798215723e9d96608336cb917e1360af59caf96d50cbb0abada1675b4749225ed5d16d57c32248ab654c3a5574ec5f44ec912e454cae95b2ae5b4e11752daca85d9432a65358108d17d366322ab9432b62b6a988d0fca6a8a61865c3face2ceae86d89b17e28a22cbd986ad818250aea0dab28c0acea9a26c387f83a5430ab96661d674ec2cea195b2aea28a2aba1c20ab61d3b54c2eaa18a18bb59d6d04eada2da568bd9791672f2c695d1823862c45fada0f95b57557c5fc55d5f0cb982b39750aeace2da2c474aaed58b395f30abdafa2b62ec1f4708bc94323e4d9621623588f95b2fc0eaa29d2c39862fa2cebd8b3b0e30eb686ad67574186c3aa656d132d535)))))
(br 110
(br 175
(k 8 14 0x1ccbd8aea7e6acff1ea54c9d8294334cb1cc5654306684eb3261d433d44d4c3a76276335532ac3d45756518ab18b68768b199ea184f827c664ab4f5430ed1ab33d670cf58cf52ec2ba628c89591ab2ae2ae67c9d17b18261c26dab1b53b4d42949aaca058ab2304604ad1e43a4c106d2f658a769a82b23c96355ca50e92ce1d2ab96a2ce16a7f8cd0cd0f2528294cd2ceb683fce914ab1aca3b8589670b131459cb532c06d3fc66aca2b2ae86a56304db027f96a0c71f2b294d294182ab8acaf667c099304645995658119119d5f4c0a7613b6a459d8161d3528414a16328659dad11ab493a2d44f409b2853d3fc2d4ed0a10c759ca519f2f6275351e41672d4ed26a4384d57b0a10b394a6386393acc9635643fccd3d4c3)
(br 195
(k 9 14 0x2ba2ca7c8519621322c42bc2c53b22c334a33fc5949d87fa6a3d45482a49aab6574334ff28c6fd432ac56c7f82da4d4ff13b33456cf52ac2ca5753b28d8316950c9f1452ae0af18c8997631e334ab45c13e5287a89b19a5588ba26a98164a311f332a287a8a29fe276be8da332ab95d0ab963276b28f51572762ed45306306adaf60668fa7a8ad94d28a5742f6ad86694ab294222eab8a28b69da5f456ca54ec9b0abaca14aa98b6a9a0a5614bea8a0be8d2378ed574c50529835b4a2819aa2b324ec514f95f5430a18d592e26d572c45fada11656d13066d672ca588c88594b159d5311f2fc2ceab9d2a28cb9ab0899ea116285111135955b0cda8ab79fe2ce5340c0aca45a262ae2de3b9915155328c5b47043a49f18e2da31c4f946ad9430f554d831672ae54c3a41763c8a30472fe28c6b59c9f0a98f23064f815c7928d650a31361671e4574e927c77068545176b38bdaba28a59426ca356c37ea1aae16556d5322d3b4d4c3)
(k 9 14 0x26c55b1e0c2a262ce58d45145564b145c14544ca90ab11a0cd152b1a8a22658cc563c58c1b4c51a22a6aeab21525a99e1596142c49b2da314284628b533d1107ca8a2762765954509f3d43d56d0f51455742858526c5b42354515759543564614ae84e8c2aca5748d44444461411a45aba30a29acd9531e461563564c530c2caad95d1a52b61862ad4d19d0a32bc44cc12c6a2862d5918b334b3ababd83448d15a2b65bd4518f18306d30cf559c30c23458acec283f96ab68ad96f2f62b62cea69ea58c5a9520a33d460cb7aca336604b2a8a28a0af65d6530d433fc2ac0cd95967cab514af0af16f1995ecab3354306657b356b38514b795ecda26678ae9590d5959057b36332bda8a898ab59c060b3e55ace1565ecaf0af5bc2de559ab595433fc356a69590b7956a1b0618932c28c1a420d4533c76b1e19a28a7fb6619a2f67fb4e0bf2ecc485faca8b87fb06b18ac857aca16d56465d5d5bc574b28cc8665655ed4522e8fb36a2851b56575350d5aca22e28acd95ea184585f89745cc559c1da458f91450dfaf62fc5159b6651717b14566d5d0d98c8a8a3a5174d5571650a1ab25bc74850d1f0cd514970c52fd1758c0a6adad5ace5bcb18b29855645ed5d60cc3019e9ab7a16550dab59c18b57567030da91daae8aeacad5af60bd93513566c5f986d58ae9da14630ccf55c28ac28c4aba34418a6197e2a5634ed7d)))
(br 175
(k 9 15 0x564b193b186186ba8559590cb166276a994a14ab18284ab94a618be9110ea30258c9e94ab299a1632b26182846d16630c55d5d3841522b2ae98654ced0c308d1865f55d4ecc51570ed1835b4e105694255d5919115b30c56c55850986c38b34ed350b38cd44461859ada09b54c6196706186196658ccd14318730d675b53b15d18a2dabc8bf15d59ccb02cd3b4443346453b5b58d0334d496d30c772222c665afa0c530ca99115d42faab86a4c314a0e15f4c7059982186c38eeb282ba63aca888638a932c0a930ebe9c22c6163334b34458b0574b344431c2c63b8a11b42ad5d59428433454966659fe0b2ac659861c58cc3b32b28ee15216632c59c59c30599594c31ddab0a90b328658c7763c334708cb06094a61861c60986598c49daabada9e8d48b2a8615a28581061cc31872c45fb022ace1056cc36ac50d570c332d6d033cb350c50cbb18d54c5f8b107d18a31a3cb562ecbd8cb19161d670b1182508bf30c2cc2cd7d0b3574e94ed350ab30e30e31c30d8d59c30d631873661fe30c3fc664cf1864099a58dad1870ab334b1b061990876acc330e4fc30c438678871865da8627e294b30cf04696627ced0a90ed22410c6390261863cc38d498f1e5432ac1026182cc6191a33ced58ccd5b450ca98204ab33426c9f14a0cd3e426c9f3b410218a2a4cd6cc5281b4a911211e334793b4c31b307c9da618d9859ced1bcc18618f968d5b1432aca990eba83b48918e27c6185983c98652867cab0ed1fe58cc704d9fe3b4c30d999e30e2acc30c3294769663687f830c63ace356598cc99ab6876aea2c86185b48d3fc08930d6d3b430ca52a53d3d4b5)
(k 8 13 0x306579c28b831e509c285855cdb187054ac659c692a661836cc79671b42bcd10a99422bd5d3842decd8579652b623eb182eab6ac6c7a161b6146708b386db0e5fcc305b4c32ca42d7d31eb1a760c3163384a154d45314594b68a9a8a2760af5145485495d102508688810af574c50a91025aa16085ac62cd452a68b8329567082ac85afa2ca15e4ed45204f917d2b21630eaac86595b5fcc3a764096f03290217d58cb7a165b51f5142f632aca16f2ba8596a15e47ca68ae9832a658d590a92babe98a2da3151130ccd)))))))))
(br 120
(br 159
(br 158
(br 118
(k 7 10 0x39c1762da649d63346591a0c0b067596d1471fe59963075b36a29520cd18ecd8e750c157354bb16d07360c48b0a574b6ac66586599a10e33439d632cc2ea234cb0c199616a649ce7f860c6c56304293e10a284549ce59b0a0c939cb6aea2e2574ba859ada24cb53ad5f)
(br 90
(k 8 13 0x1922accb0cb2f4192978758659aaa38525452ac58c55cb38c7ac6599ce15e3ac0feb593679af60af3245c45a4b1b1e1e618ec59852ccd530eb5a8a065b1e739ea1455ac15ab5aae574b18c933419b0af61d8357460c64ccb0c724d5b0cb2d239d633fd0b13113155c55cb30d5262b58b596362c60c68cdfb1eb4815763cb339c39cbab061493556b0ad2ea39cff61d6d0b49aa62c7f8c78739feba8f5024d693d439c49a62362126ba9d6c18988bab06b686f8d189b39c39cff13132c37cf50c93ac42ccd58c2f4738b38f50ababa759920eb324cd09b09b6cc66963354b357c58cab8b18b6b0e37d8f0c917a66cc78f55ac2d27a8354e75b41d6b89912da39db50cd182182b6b4a1be187166649ce3557557d43)
(k 9 18 0x1ba28624c5d82f64d97a2ec4985ea16698698c92ccf515f4c41262b6c79aaa285bc262cdaf6ac8668d50699cebdaae5b41fe6a466b22b18a698f25e2d21921664c4a29aaab9ce3fc32424cbd13649ad2614d5064aea69a621ea1ea73b161ead4873ada3fc50c598d333475abec394e2ea1fe63814e11e6384c97a7a8ad42c589a610b2f4cb05c48b1433fcb110b11a2c4f30468d33ccab0c71766485ecbb16632c4597a1432ec324d329ccd07999a04595e79a8a2da156638af96732cff0d3050cbd42c4998e7a9ba1a6216638674da9715a42d20ef5a58542ca18ca9855ecaf5642d2674bd32a2ae31cceaea2be10b5a4244b48c757d9d31ec2a621754c4524af9913356d0bd0930e6cf850ac64c50b2da30ea198e2e206f31c4a8bd42ca195e15e31cb30af19622c539de05713e638b3abe5d8988c715e24c4384a94e09529d4734cf514918713128e698c99dec287a98f2d2b884d8f308b14e4c4a39a60d30d32b48b05695e26cc71312cd0b286cda8a6aad60ff27c3248d0abaea858699e628a558ba89518e2ea254639d62ea2cccd060ceb13158c7532c32cd32f415615e758af9967f86996d3ccdd0c1a1632e3368599a15e60c42d8b5a46755f057d572d266ada18e56442cc18c1992b4832c49849b0ed185e8e762c31cb3306af8c39570cb2aeaf868c79b3ab4ad698863ac630a065b0a85b3609b39d8b0aba1639d87514d5574284a18ab0778e728e60cb595d5a4bd8ab97b15733a2cd696445244f8c395e15e15e2b58f42c322b194316673869a8ea28b4862d59145614e71430e758c1564d966c78a3aae1ceaea626a8264c70a10a132c9f1627f832c162468d99a61aa4d9662a4e7026cb33549f058857cb12a4cb15f2ecff3d4df)))
(br 162
(br 118
(k 8 15 0x978b58598bf3cc978558639e63ac59c3ad592cd9b065a5e1576d4cd066af2605672eab9af601fc872b4cb0cb344638659760f306a91a5999ac384f8d691ab98b98cd5d4152528eb19a5fada0ab59c7989d92f58c2c6bfaea2fe5f8668c71d62ec55b0e1fec29933164eccbace2feba8b3b0e564669661d61fe3accb3261d61b3654bf843b0aac84b99a1d64ecbf2cc126294bf0bf5ec2b4cb13e1573acc70872acf366c3cc1d6bf9955d42ea43b5a0bab66738f30ff31c5d843996b3846832c8d1816b48519b5d465c6393e1955e54d33418532d672c618e5da5eb998a3364bc4bcbb17317660473ace18e0d121cb35641d62e67f966336638bb33543)
(br 106
(k 9 15 0x5ec4a97637c334b69e62d62f23c8a3ada5645ac538b69472d64599a658d686696b59c59c951a12d661c669ad18719ac8ada097335592cc564cd85e4e719a3229dac60ad39cb596616a5ac459e61931912ccb10b11167986cc8b2fc6682ccdf34e30e37caeb5a9d8c39755ad6d26c28e2ec731932da26cd989798e4985ac26c93614b88b9aba6587389795931e5accb58c15e6589f1562ce2ea6cc9359da104994d22d8f0ad2baac8254234852bd4739c6b42b59d1675b4aea765996b28e5bc5ad7330e5b48b05694d2bcb684694d15a254915045b4459595741ccd13ccc505e4b5987187574af3cc39c65827663cdf22c65b22b18c98254af3cc5d8bf196498b585e59b15d15d5a4af3ccc88126cdab25ad9316b1952f2c8ac611624cd982ba49ae2c9b0e638336bc9870cd63c970b696729ac38c79675e4645592b431cc39315ac59c66d59574b342c33661c61d6b31c4bc73873ab263cb59560d098f39d870b8857b1e564e75e45a56b2cc2f261cc70872d6598bc8c398f2d411aa48955acaf3cc4bc739592d65d87384598f1ce2acb1056956b59bea18638bf2d617161d431873462fc8306394929424c52a76126564a396b07d2c4af16d0af535432ac24c9b045a8e2fe28eb98ae9734ec5cd6b24c5e4ae96b64ccb3bc1963d4574cd5ac12a4688732a0a7335912d2ac86386f0ca95a234aeab2578ac8c381bcaf0af21d9d0af10eb9837996b595615e12a2bc2d65399a858858af1bc43b1e10e10e2ba31caf42c2558f24c10eb58cd14126c2ba3795e1262d624caf2b24c9e604c8de599410b129c1be29abcab21bc499160e22349515915eae9ce05b4f521cb312a2d632a5e4a72ba6684a9410955acae81bc872ccaf51cd3)
(br 121
(k 8 14 0x9f2bc574588a691a7582eaa0849b0eb68b69b32f2b39592da458204af2d4ad167282a682fe5fa8e10eb3959574e703ac8b24c2cea695e10222cad0a695e2824d95629a136459620af59c8d34c126a682cc932b41269794a14a5585293e166469a2173143524b8885ad629ac391608527c5288d2d45b485aba18e13e598ab04f8b38ceb2259af62ac8d0a68a56fc32c4291ab68528ab12e33663a866885acb10cb21c6886891a6999a12f08d08d3345b4c122cb116d27d6b04aa865a859c8d16a62862aba2daa095e1522ce1fd7b0d294a8587493614a2d4c50c50a52a4af2fc4bc2c45fcc9a82b683e8cd42c4bc25eca9a22ceb58ca962bd99608d14d2c4a09361622ac6899a11a0b125499095504af34cdd)
(k 9 17 0x1a25d819b5649f0ad2da15a9d9626f8589d60b327cd106388d3445d95662821cd118a1660b3234c52c4cb0df15d3446596a06327c13eb99d632c27c27cc50c8ae62948d08d61c1d64fb36598508ef1952e661ca70bb5ac5a9621735ec5d86398a23465956668b18c52860c53a573046a8617b4bc2d297a862e64f8cb96d504c72ac2d2a193616b59c16d2c567142548b18979675ccc50b12e6bd9966e82a459a9a1672cd6d17314d5ec2c56d0c99635ec32258d795b464d412b4cb0ac8951dcb48a3856ab2469a60b49362bcd30d9ad261c704548b1674204c3840b3a2c57b654204b9ab6366b3963505633365a4bd94337c59d876b45042d24d90232a548ba1a61d4d112f2ce5643043c8ce8b194e169564df2046895a4685699d0815d461c16215ab3858da15d5ad504bc8ba2ce46ada34e66c565930e934cb996357457431e588e92b2df82345894e37ca117f059ad21a6acaf6126162a3ae658c8b17b02cc8b2ba468ab2bc24d7f59d4d3146b42ed430d688d0ba6296631e2cea08bc861dad314b105d2fd6d2ba5a9ce2b25045042c6a09622a4b599631c0c396908d2bd432c4df15619550459d872ba0ba654498ac8acaba46b2630e59d430c9aea5a4535952bab19ce1671956ccc795939c234af08129a5b4b134cc514d29459c5d4568d699559cae8e93146385894337cb50699790d35acb117114e5585388112a528b50ff574cd04d98a16359c204b132c24c9f0c9996558cd0a195658c59c9f31c24c4f97604397618a589be3025b4645632866394a037d91295632fc2acd33750b))))
(br 166
(br 122
(k 8 12 0x11e2d6c585896b61461493614871ce698c3822cb36458b59c75429c5acb10cb59c5acd367d790b125e615630d31674bcb58b396215a2c5d565431e738e75fccaab20852c4cab062f26541a6caab2ea8588c93342c463ce761c57cb99634bd810bd85ecb31a6b38b3b3ec88b38b3868af6c886456b1c31916cd671911ad3aabc8eb60d875b4322b686499ac08a08b119a0859a2c8a5eb1b7a2f610a688bd3148b2cc5d8628da1a65481b4c518a578469662a56734434434c59ace2a4c9064a8232c688b5ab25e90e0c789339ca90a932442ca38ac9ce2826596b2f4b10ff03e992368c38638b194eb58859165e84690b344cd5a450c39c698699aa50869b925ec3f98739c51d6b0cb4bc32cff058cd531c598e71a68591619630a17631cbd35432cd10439aa3246e4bd34c28e739beb385e83fd870a74bd790ff13e2d285ad609f42cd133575)
(k 9 19 0x27c66c2f2cd8772fe2f6caaea17a3459117b0bd11ab58a4b2a32a68b4a33aae842cd117a37eb595d5a4d50c29a52346fd9504597b66d7f16b17f09f62d5d15d37c63cd15a42d2ceace628524ab06a8f35e4a48bd22c32c1ccc705598e598d316b05798a65d9b30679aba0d550c31cb30ab21669857c5798e34cc90b32f4a706595742c2bca517a6886559d1737045248b0af9161aac89875e451c368a3a92196858a50af324a70d51751f431c658a529cbd0ab15709f214214cb3cc5d4bd3456d1431433cc2cc6398a2da2ba6299676818eb5a16344ae8ed58ccd18509b12f6fc2c43f98328e548a70a72c4751265641bca3959162346499630935cc8b39c37c5395d1265082e6caa8234437ec0aba1a2ac821cacaba509e6628314f32941ce0a739d75029cb139d83058d5d39c68ab262834cb998aa3862a5e294bd027c629662941472c452af661cb9916574f317a668af99525e2be1a29794a14a1fc22ca91425f82a4b328628575059abe14aa199a28e32a738f31731e614e738a12fc978bd87989325e39d7f19b6555912f14a6698a769d619619232d7514917a2da658d11521525b432c63ab2c2854b2a428778b315613e1de97aea2ea858688a7234cd0c70ab0852cc5cc27d4931c31caf0a72f415e3f90b11a6899a5285783ac8732c564c70bd8b690e10e344af12f31c234cd215950bd18e1a26694a6e87487382e6caad23b52f1be508234ca86fad250ab218f5a45a583079af61e6c3832d955cd2f15d3a5bf0a095e2f6799730caae62d231c6895e558499760ed5cc5cd6932c214e70639262da18e499962ec574615b10f35a4b36ad670a713e2ba29cab09f142768598af344cd314ff))
(br 174
(k 9 17 0x8f8cb2760498cb3146685ac9b15e5fa760af51ceb09509f1562fe13eb495e654c5564f304689f0af254c119a10b1952ac9531c2d46699615610e658398cf8cb2d22d4f309524c9f314ff03066392a2b262865ace1d6749fe5e8858b5ad214732c42d9310b13e79b36336c1826cf30d308b3cc2f4c75ac5ad5f16951cb595764ccb8bc91a0d35e55f04dabe2358309bb3a5b5951375fc60d6956415669b16669630b4b7a09b5a56d1670bf2ce5b569654176ab8c1ad22bd5905f9365a8b197315916926d83055ab22b25a4cb24c5b4ac8b597e7981cd8315f0ef2ac931e6a39221962b28595f0971162bcef3353b0b997e0af3cc63ace0a168d5f04a98a3bcafb062ae31da115f0af92255da10e1b4231cb1b0637857cc717533a684e91692fc60c2cd5f0d325457c4d8d32ac7990e0f31f42d55f14e669920cd26ca09730c72d26982fd6d31460c499de17532a61c9116a19a6396942c5a4615a33062d263abeb58bc8abb1633ec2865b061a617f65d5709b10b3ccc1b3ecd82cd8b065abe5acd316b5fc5fcf3306b4858d5f2d660cc75653135417311a4396a0cb16a9d9220bb18e1764a9fe548638ca97e32aba89d9755b4eb02cc953fc4884a8bf2d460c235593ac095245313541967faeaaf85b5750cb2be2d48d33410e2ec7995a15a598659aa176244558b18afab2658c70873cd310ab96619b1ec2ae598c1234cb055caf9964393e13e6399a1e610eba84396607b5d4a70f324c51c5f8f328451c58c2fcf328ec495f2542a4df823cbf4ec39c32caf90e2fca160c654bf8ce8a72355919b11a669d61960b357c770c71e6b38438950956acca84a91ac18ca88d1d631d5907b0cb2344f8c7334ff314ed)
(br 118
(k 7 10 0x152bf99528657ceb1493fc1ce3b99717f17f3ac32ccbb2a1d6d9866a861fe1ce67d435ed9b0cd1663ad5f5644ecb58f327c6a99a1e6b389d8eb16b27666aae18a67c28e63ceb5d56b56cc511a1966a8c513ead9476b4cd0eb0c532d835cc2c6658c71a52fcbaa8216a276d58d5ace1aae198b30aac8c59b359d9919d1aa1aa60c9f33427c674e75cc6586091a66866a76334b19966a8668eb60c2d4308d52fda51411aa6257557d6d)
(k 9 16 0x18e1fe6f86f9661aa10e4b8c1abe6582ecc51411be354b31b934464cb18b1b06659ce2be282739472d63725a48734c18a3245e8c719967da7060cb3694cb0df316674132648d50bd6757908d3441a6ce99311f68c67cbd8c75ad99085132cab22166354354c50d5274344c91bf2f456ad2ac85a42b4a70a3b7ac89695e4cb0cf95a17ab4a82264e70cb3743066585c4ad2cc5d8ff37c18a6f86295a638459690932d66384590a1323324893a2e261c26d412d2de9aa38a199264cb2d4b10c387f94e116b59621a6648bd0b597932c21cd308b13e639aa38a5a808527cff674d133456468839c85aae10b34459cb1a82488b50d331cbd0e70953541166584a9a65e95a2161166a89f33427c0b33455f0d161d0b0b52cea0ada1ce1ce33a4bcad5e4525a30d1abeb684bd6319f2c6b3a82738eb0eb50469845b9a163505a31412be5387396a5e87386f8649ce34c2c4bd57c97b0e15966c57c5e4c9869aceb1a8261c1676b4b68bd39cb509f159306739beeb88589798729c5a99a3b82d4b990e2e65043fcdf2c42ae4392f21610e5245985d92a6a86596a10b1ceb69a21961ce3556d2c49d0b10cb354102d698a3447d038ab212a698ac8d997b525930d32841316b4ce98a2a56719128261d6d2b427c5b4ff12f28e6a8b68d342ccd6542e665851cef2f62c65cd6d09366c5ec564c51595b5b339c5ecab8499b358d8f07398a3bcb6b06197564b1a5e2b22b6c99a33060688bd39d4158d0b5fc1b358d0b2b21cec786aad618e7f86a8d30d55cd4715928e17c28e4a98b2b25e863cc190eb685e859973306b696210e254648bd05eada5895aea87387397a0d32f4d50c52c4a10b30b33145d8599a231c51cdf0cdae658ccb0c928e372439a6b386985c431c4897ab58b59628586a93e14e05398e3ea162d44f99204f9a2859ad3fccd5a575))))))
(br 171
(br 158
(br 118
(k 9 17 0x6bd350c32f654b3a16ad7b2a352af9431a91bec58355a90e70bd57c9b15289818b2fcd7a6a75b0209f62cd48548b559c50cd49d6b68352d7a9263c6456d286a280e22b4a937c6a82d53504d92e6a9661865e85484f9ba35437ce72ec24c514bb8a1ada6198e13e2cccd0b30750df224be96632cb516716a4886386f952568bd30c31c0bd57cb332ceb06596a1666a8bd1528982cc9f09f26c4086584b9025e827ceb1e633c95335751542ba599430d4b222be66ada152a282ed5f44c32c16665abe2be17aa199a758a98a998e1422b41c4b5175334342ae96d1310b55b535354c30bb39d870dd2ea1a95d42d4991429a8ad1753345dc5d430cc715d2ea334bb57cd513b2a462c57c264bb15f31c4c45d8c7644d52ceb6b323385dcd08bb9a157c6a4d2adaae8a6b225f41363acc90a14d4668ad15f17f2eeae97b2da6ab3226a5b4a295217e37c738549862ba2263ad8118638ab699218ea28b69aa0d530ccd61c3541526f8cb0bb355130ad152a286385d8bf324658604c9254509d606398654c9b0eb22630d5f28666aea3c863cd52a65d4a48bd17d1952fa9d96b0e763c1ce5f8c302edaf26ccf5dd7b0eb04d9769d98f2a65dc2fa5b4b5191514c32a433c5ec6f9ce1ce37d8f066aeabba862b21b1694b50e70e73ac618a98c3335751992ea6aabeb18b68c38988eb30e30c3acc3b4a9ab022f65b45bc6957b1a55dc316cd9875b535302cc8d496d3021312845645659b1595dd9d0cdaf6d08d0ada3361d6d8b029a8c085dd873026957b1a5342b6a8a19b4c466c564bbb42bd8d0ada18612e598598992ec4c4c757cd55740389865eb5260439c1ce33da12a430cc706fce2af6a493ea29995f4166d48658cd1fc54c5a8bda923545b5990b696aae93610a2d5430c584f8ea75a6a18617d336c09d61b3186d09b1514a95d4c1)
(br 90
(br 96
(k 8 12 0x75a6a2e8af9aa2f43829ab0e6941d6cc9a55f4302898bd604c0ad661b4a226ae86a5135d4578b351cc796b0cc9869aada2ea28e4d56d3ac17a2c6d2b6266430d750af09f37c738cf6042f56d5f45519909517ad289a89a97ac085245d433d7d2f4c358c5f46f8d52be89839c649661666a85993530c5eada1752da60535087186324710f326c5f49a91a758fa2925d4525810cf05ac9f42c2cc8d524d8afa19e4a8468d528eaea8a2ba13e2e88d19e0c7132618c90c333d3515f1992da9a9aa0a1b366a43acd4abeba8cdb022beb496d2f531)
(br 87
(k 8 12 0x132b699e08117a6196d1aa2a84094308130c39ca19920dd19e1ed432f46a8e2063ad64f84f9e62f41873558f2fa2ba5b42fa5746b2ccc912a739361775a450c332679322b41fc4487d3a57d18757430e514d55b48d0ca9770bb9322ee6ab0e648514ca99e61c324e91bebe8f310658ccf18632c5d45695d3346f8669d2b58254b599e61c6a8df63d0b0dd1750c90c35f54709f0e930cf30b339ceb0bd1321f461cccaba6346c4c3b021913556d4ec3243259b0e71fc33c95064a7617730c930c327c33624cd539d874c535)
(k 9 17 0x16717a18616b61cc7861afaa4a8a1e609b09b6a47d3242a4388a130c0fa5ec9a98650d7d0c31925b55f3ac166738599961926f86f98618e6aa26057ceb5f4c9039d872d66497a192618cb1be36632a40947186679ea1aa0af92630cc91870a368d355dc26a658d18950fe61cc919ecd8bb8658b393532457c8117a7383788f17e37cc30c333c4d45e9aad98c38cb1aa346678df63c3242eccf1be2ba2f4d55ad3105acad16b3a427c9a8514a131c9930c30c7497a2d2061a6a638df31eb68b6b2a6a85989909b18f26a599aa7386185f49a96b30c30c9f37c14244d31166409ce30c5ad670eb3cccb03ace72be1fc6196b32cbd0bd13e668366bb9661662ecf50f33342049a8bd0a12ecc333c56c5ac2edb344c09b39d874c466945355751542fc57c932162be6a8b695f39c678c38cf0df42c61c9d84cabe1d285861dc115b5ec57d0b0f5665b130d7d1871021867597d5dc39c6797d0a912a85b2a2da346694354d2ada5d55f17565457c57c67ad22bec3aee21639c5fd950a937c67afa6485d8cf0cf28c39c42c5499eca85db0e1310c92c426c649ce262679526fb1e2be05f4e930c524d557cc70c72fc20c658932622cc42caf9866784d861861a162c44c4c92a4a48678d52ccdf5ad631b30d9ad215ab6abe0eb3a57731e5f45fcb39352daca80f557c859775f49a96b30c54c2daafafa42c30d6b31c73b0e2b60bd2ec126619662da2be26a98ad663b0e6a85b5532ee2fe2fd7d1692da0f519ac38e75f46aabe15f32abe99e1ce2fc5b4ca99e35426d8763c42c2f4d515f33d6b58c33431caf8bf1766a84b861d352fa57cc717d28e669861aa57ccb0b30afb669889a8bd354619ce1422ec2d630cbb4c430d4515f1767a8176af8fe42ccd1950c35f4a333d7519c19615a13e4c9866e8bd167166738618973542cc1aa2658713e619be07d11a32d1318626c3a4eb3249d)))
(br 97
(br 122
(k 9 16 0x136408ad8d99022f626c85a9258856c58b32508a91d51a10c75ada316b0691424786797717728c8128ebd86793e2ce6597a11215232acc8fa6486a58d322664c5b4a6641a65eb1a2757d06c5635f46919b0bd694cc8695b42c6d88368ef15269b0208f34c13eb585784d93ebe9ba1a66481b4c91ba13eb3adac386e88151466c3757d16b2855b2640da4f81d436b8a5081814d56727c9d0ad8be98161da50a713e368beaea648518ad95e27456cd89a634627c5ed6b142ba827c578d62ee51b0e06f28ccb2f4710bd0be97b34c5886995215e16b5f4d33249967415eb48196b49912c467cc584fad2644bd1540a12f5911b428434c61ca11b461c6e8c90da15e5ebaa30ebeb0211a0c71f5351ba0fa1a628c9906f2a45f466cd31c411e69b0e13e5797ac6835e389d50cb2a4bd19259c50aea0d30a15d4ad97a1876bd4906997aac85ea8e2926486557b1631a6be86c5495d4813354d06ac5d8a11a63165243364eada142bbb0e9ab1a5a42cd75061d772bc2bcb313e13e2855b6642744c8d4857c9d4d4bb14725c264af2f4a28ac826c9f12e5e8c6a6a22456cc931cd5)
(br 154
(k 8 13 0x989590bd9762f6644af14613eba99e2be284102478c09421425f4991315d5910bbab65f9a6131166758cd8bf28ccb0df8a1b5259c6453b0c89a6182bd8bb19b2bd5963431ac394919109f68d596640d2af833298abe2f6ac98209f2f6578579822b2638d366c2d633abb8bfb32988d4adac3aba2ce167225a90698bb96b31ca11120fa2f4911b1305315d4d505091e2ea5ec9b17e1962fceb16d39c4f8ba8478bf5ec658278bf0bbb0e66c2fd3b2eec385aca16449b8d2578508c8ab228e6ad3b37cb313b0c396b276c895e778658c39224f9aa4e8d48a11b11a530459d87604336ad9590d0ab25dcc104cb4259cc0b0eae834a66499564a6b2230213a30ec0a76be8ac828c9f27458863932ca85e89d97d15e4f8c0ace2ce609435b4dd)
(k 9 16 0x1c532a73434d5d284142d9a9240834c5790227d6b0af3242f6262699422ee061534a9947644cd0cd27c65869ad65e82ee5accd1965e8a927434c2f6408cb29227ccd2b4335670c918e51c4084093e0d9aee77a9219614d1bc29d5368434c9318708168432c935dc3346a5b1302be8668ae9a6a38bd8e90cd34d6b2f4750be9d20c3afa749021492842045f4815ec4f94222428c753a4cd0750dd66c33410b284dd1b57d3042f6204c889f1b4990c117d374b10305671424f85f49f1666691a2a40995f43a8142c3afa674ca86c57d644817041424099511a1de34cb699aa483a90b1de234608af0af2f669aba2a4ad5140ad1dcd31871a12b251d7b2bc2625384c57b2842ec56837942d08b69922f6ac857ca124c5acbd99b0c3af6bb95e638cb02ee4699a578b4a762762bc19a69aeeae810b285771bc5dc930c1564af98ecc831d871be304ac85784b8cb18e3055f0c117f42c730af0df18e44ada0a291a4dcaf1a12eec38c69be30e57cc70bb95e31cc15ed5d2cc26c7795f15b0975ec9b8bdb0e17b2ec6393613717b66caf0c726d97093182af85dcaf3bd5d27c2bcc88af99109f5d4b69262d22444f8c8ada13ebaad612e1a325d9151c3046759156442caf9962ee34c5dcaf12e2c6304574d49912da578508af5d40d65789b38a5d4d3176b5834d7551c2bc31a18ecdaba60ab2bd97a2b217b6646a4b35b430eb59590bdaba61d776742ee34d9b1a90d366d97177077ad65ed4561cb6aea1771a6cd97519b5ec5ed8765466c66cbd8c10d4982afab261d8d524d5)))
(br 111
(k 7 13 0x4f8f51452a4cf0a92ce2fa51cb303049b514dd06ccb19667a8a4aea2bc34d4533cb116b2162167782da4d8574b5982afa26182a993e5644d9ce33caf8b695918d2b2afa922b29d9470bd9876645b5910af0c14ec61cc8adac686cca15d535013aafa625149b0b593e898b695f1b15ed3b574b335431c2ec9f3241ce27c2264fa926a8870e72c43550b09f324ad)
(br 83
(k 9 14 0x5d458cf50b3334cf176102658799ba2ea08f3d4578cd42c49811a66a8a05999a4689908911a254ba9927a99e262799a61665791a324166678ef2c4a389f06792a85839c4a9ceba8cd3244f85785986992a6699e0cb39c31c204a333cb13d433c1522bccf1e627d8b374334ad6545149891319d66d7b0b332cb4859b225786395f58c44c4dcba95e5a4c109f2ec254c69752f62b2c883d58d2da5d53534c66c31a5159b2ea2ea5ed9d5242624ab32645953540773243257513e668758988ba99a3ac89af626a6597a05ecc162cf319e6e870d9d2f61a65ec16669abe898898d316d2b25dcb317b19ec599a19d1661a62cc63abe5a4890ccabe64ccd99618e4f8af8cd99ebda620f31965784b8af18b10e5989134d453555d02be6989f24c31cb31766a82ecbd04a9a50da5d4d30c92ecf5057857a621927a9a619227cbb17b44cd539c57c44d7b0af16d33abd85ed5f62cd317b3bc44c2057b39c32457c699aa19a7785986aa26739120b333e2eaca89ab025159d17f2bec5866a86c889f42d87)
(k 9 14 0xc102849f3ccaf04d97534c34c870a34ec24c698baaa67586995e2ea8997a1821a66493a28a39cad0d30b4ab21592f6cd9e605999d5ed9b30e6995e0f310e598c717b2bc3364d85eb165ec57977049936c39a6988b498710b31cafa266a8126ba86a89897b20c5ed37152b199e30e778ba93e33612632c2f6b19061632ea5e8ba9ea2f666966678ef028a4f9aa254204cd66cf32bc3241495d4f519a678f30cf19531a292baa1615e778a4ada126af8ba98d4d4d531c1822a6ba99e0b35d4609e619239c34654d7533c54c899960b339c5d4cf09f3ad352f43cc5e95a0cd13659815b27cf366d6f1ce5a428abd99e33633ccb2cc2cc89a6e22624d872bc16627d5f0b339c2d657cb319324ccf2ec3364c53505796685861d6b2162cc4dd5326c26c24d8744c16649abe639aaae8fa1ba0589ea18e5eac61665799e089b4a4a898a6a0beb4a17ac685e8d292abb95333c3241224788715e5ea167a87986e8a933d4534c0bd56431a7a931644d32da1b52da5eac6514d50191332b684dafa1522ee5d8bb966c0992739ea0579811767399217b0af42cb697d3d4d32f46e8698bb3224c43bc32acc9661266389f5b4a29aac3834c2bc19e989a69a97a15e2f434c34d4533cdd1132f60b5a2657863966c38ac9872ec15ea28a9a6230e899a618e2bc1665799615e166674638c13cd7b0890af51415e5dc59a8abd9a6cd831c284d30d332d3108744c2f644cb312634cbb57cd557499))))))
(br 162
(br 195
(br 115
(k 8 13 0x5ecc32b45882fc44cc13b45b4b1058858952619ea31a136768b12b4df0d098f2fa8989504f9d6769a263c6f9752cc538931a61be166698b526c27c4d9761365f84d8bd96631e6989344c126c68c6a6a26224cd095a09344c8d1771674d55d0508bf1629a8d1534af3542b44d4b50b3a6aae85096753444c5c5753b42ccc983045d1ab372ba8e905d1825d4b12d57d02e9675f418617e5a89f5f42fced135534352beae2d582f2b39621676c4bc9a133a89889ae24685f94d179674b3aa6e9815ed0aba29a63d792e23522ce749bb5f45c46fcb8afa3662fadfb422fa5e58f44c6a46a57d2fe5c5755ecc5)
(br 121
(k 8 13 0x528cd1ccc708599a3a4c30c328c7585988599ac793e1460dd18a5193e19a13e4b9660dd1bceb05a98a07f6fd7b0a31d29a98ebf86445dccd2cd1f062a3e0fe669a60d55b4336356bb84b9aab690a075b7e5dc4d90abd86189f3142c4d316d1aa0a7355350e92ce6e8cd0a309f29a6398a0c33143158f1aa698d21b35c4be8698eb9d6cd8588a31913adbf1750cd28c69aee8f84896d0cd946628d31364997e2f6ae8bd98a5b4ba8314950d9a3e59ace15a5f8b109b0a542ccd3545745a866cb5893574d509f1913554d0c52b45ac26c810b58a542cc3334e9028cc3314334b10cd23418e1dcad19a234d534c644264df9822648d3363226a92a2a467cb38bb9262eec8b1e1d263cb393e2fa2facf827dbf31e5b5670a944c710b6ace6454d374af)
(br 133
(k 8 12 0x23e17b314af34c6e82ec5199a77828c4d85789b13ebe857a9a628204c89360ee6983b97627cdd37c0c65d8a705999a28cc70c11761751d24d913146629be528bb8a50669422ee7486695a1021d228d7b314d30b10e91465f4810815c4b1374535672c4898e93142d5750a6b2a1ba2b571644df0812d60bb12e294cd0e992eb39ba0dd4d4df09a9d20ee6e9464f82babe8beaee13e2e2bb9021712ed6b334314518b137cef30c33424cc70b30cd25444d5d0899666186985992a30c4d89331caf0c70c75c44d4b10c75d4df0af13624c1624998e126334c33bcd5)
(br 97
(k 9 17 0x37c518cd1ab5c417e335c519115d19ab3b424f9950629d233ef79135f46eccfb360a92fc2a4af1beeb82bd6d30222650c2b84f9760df1d2e1a6ab886f8bf3b444cc8b2a0f51e45f8cd0bcaf6898c6b22d0b7e33e16d56cef0bb2f6df85895e3146face44c354e90d33343a46696a3bc694524b69676fd7b0791d21de6693ee0815e5a9be34c778d799f3864f97b6546fc2bc778534bb27ccd05d8cd27c2bcd30b31766face1a65ed132356b197056aea2ba352c699119aeb9de2266f8e99ab2fc1792ce6997e3226fb7e0a68c8b1a0a35347a8df675670ed356baa6a1d214e669de4faa63561ab14631c6b5c4ad859c25ccd5c4bb05f8b88dfa9a408d606f94a14a66ae25db66152191534ba90218a5ed5d05d94a0816ac6fcbb335716842ce5f8c524c12e2ec25cdd18a33a698a31beb383c8af1262da6455b2fc3746a4b699f322635711c52da634c099b53459d952c42ce3554d5d5350d30d32866cd6716d3662da668bf67c8989aaea2ea5a99b04f8bf37431c578519a666869a26dfafa8b82ec6955b6fc3a6ad86e8a6af61aa334d30d9b7eb697e176d7b2213e13e2b66999a054b6657b2226a3566286a8cd34cbf6ec2ec0cd62ca72b65b4d597eba87a97514d3226a86acad9aa314e90d11d2be8bc85295b6ec5347aaea17d6eca70af102c899a77823ce919a0a5334ef074b6626a478588af50c234479a61aa19aa69dee9824cef15274cbf1a31732865787a9de1d2524bf1c156c5359d0bf5b48907497618a518af2d419a5d8c51462b65cd352da4f83b5d50e94d43a43745897634c163295c12e2668ee3425b476874a6a519af19d6559167d77)
(k 7 16 0x5ac5f8578bf1be3228f9661664d431e57857a3e3796b34c2342fc668c6294bb05694d0b34d4c78334632bcb59a6644898d36cc26d9b2d618a31829440b1e4d4b597618a5195337c34c5d9de58a2e1ba18e0ef26cd33549305186a89b2cc759624f81366aa2619a638319760c53346f9461469d8a992614626c6f93e2ea24c24d3b3aced)))))
(br 185
(br 105
(k 8 14 0x354568898f504a8a9374af5ac19f534c51473542f66790b33415a534c517b11a1665899a29a51cd5067caf3cc644cf19a6eb2a15e0af3cd9f19e19e77ad6538534af1532d653867caf2ce334f31770af354628cd33c56444ca739d5d0bf19a39cd105399a1427494d31425ccd13235424cad03b98a3348d177374af08d1de2f824d772a651cbf0bf0a709916267b662bc6a85f95a3d43bc574b697d204a399a0d13357522419b2b263433474b2adf95e0e90a159cdd1aa3141d24199a28ccf04199e51cbf17908339cef5ec3543548d0779ea5bc5f95a2e23442bc2bcbf1c12845682b9473bc284cf204cd0ad093081067654a114667840ade17e688345772bcdd644c3)
(br 96
(k 8 13 0xba8ae91a1f443946628ae99a2ec28e5dcef0a5177564a391a13e6e81c4dd2ea2b2468a54d4c30375351de2ecc35ac30c27c314b533c314cb0b53445688985489f2bc4d4a19866e8b583f88d344cd3cc05d93e6199a1866584a84398a1766699e1866ea1617d13557427c5f55d2d43acd1314e706396d2942ba79879ad62b25d4b32bc2cccd0f318e898b88d488d1baac82ee39ab2cf89aaea44c2f65799a6182eeae9ce13e619766a8a989a96b21c66c61afa08d6a413e6394a19e6189ab721d619e61b4aac82a49aaea5f82ecbf1961e6518ac986cf8dc8be9a9754ba9c5067986da8b599b2a6c6ace28608527cc508f9662b267c9f19e4699a1315b427cc516b2a427ce744ced)
(k 9 17 0x35419abeaba28e2f62a40fa748a5191375350dd42c9f0469462a4628cd10b2eccf0668d514a748b8b22778778cf97b314bf30c32c67854c9f15289831cad1762a56718a18a6686686e8cf2a45ecc52fced054cef0a5634b697d1433b54906198a18a73828c5f83c94a21ccf3b4a90be99e31430d4d0619aa2a667b460bb33c6aad606a93e4b8bf18e29a51854cbf3aced4d417e32d472d618a1532fdb30c5654be8778bf5acc31b32d632aa982d5352865ec518cd09f3159b3cc2266396b09730c5d9aa0c3336518bdafa2eccf0ef36632a7582fceb0fecd85fceb5f4e7345750bf06599e32267d4317ebb8bb8be8bb146679860c733c53820cbb30d0b58c10e658654d514626a3db3e5642da51b22bb8bb17732c2d46a9261062edb30564c52cc18a51862ab2688519592f6ae86895d32d9b33c13e6583145dace5642ed7533c33cb15ac0cd50c5c4c50e91ba9a96a1bf0d4b7ebdafa0dd336355670b567d3517b564bbaba13511a6a8ad0cf196628549ba53833cdf8d570d6b3cc0cb564748629622942faba96a6782f2aea9a2d65a8b58b52f2529aa2f21795c5591020a716a67aba294b599a858688b688d29a6a85f95a14d6546898a1350695645398a3444d4655593555d13508d5f4ae96d2d4e714d2ba5f43989f196067902a69ea29a1355ecc534433a2baa698a09f314cf234528468e90e911ac696d2ba5a85ece71a25685288d1492b25c4ad2da2d6ae832aacaba2b264535534d508911a58c534568b111aac8bb94a08350c7785f4bc8ad20cbb95d42cb69025ac1d2b8a8e0ad5dc629a266851c27d772d69a8d118b5b434543069314dd30caf)))
(br 205
(br 105
(k 9 17 0x2ea679360b3ae26689b45cd186a82549b33c62ccd5740cf5ac8b9ba21c758f526430c0991424d99e09533caf19d14d45c45c9911737cb114d0813a44d4e0afa5dcb6971204b1132618619a26e8498af1363d47384a962568535352ea1170c3654dd5c41628bada254d50cf14d2fa5bc6557130c534b68408ba51c102618cf5f5170c3344cd6442343ccb110b26457421ca735437ce732c09533cbf1462bc5388d16221c2c4810813cd171a20af20432240a9a14e102519a26199a0a319a618519a226419a61a167a82bd670a317e15a669861862fc30ccd33c15e6785c5b315e619d2050b2a5382848130c28456a2e34417e28cc30c72bc204cf12a4cb2229a26425cc310b10e63c4d84c95e26a2a54d45c204548409862bcdf2c4dd0538c692ab582b5712da19abaa2e1666f8cf8cf92a22e669675742de9a87498e619aa448ba9670caaee09119aca9aa2eeae8a6859c693742ba3499a5799e062b2a32a32a6695e2ceae99e4687a83b8c7152234af0af1d2322ac967354990ba96735429c6a99a858264ca95d26c45c2b5950ad1ba4c95d2bc758518d1334f310b29a2dab58c78af191535171b315e0dd2bd1737cb10b3a2e08d2bcdf16757459d9539c1be2c4518c115a0bf1be369323441e4748b10b125c5f8a3204dd0ea16d59c534d13145bc29a6eb22564344c523428c1e451ab25d4f516b16b3a42bd5917e6a8a38508af14d28c568a691e408534a3344cd30d7b)
(br 96
(k 8 12 0x3ac858c3171374c698637cb5861b021bb30d7d0e719e13e334c3574e90a30c0a6a2baad8519315b43458b3cc33428ce930ca1b3e0a195e216cf8d5986c689a863cbd9a2d4827dbf0d15eda11c33266ad715b415e598cb0cf28c334638b595e799e96ac6f88593e1466accb16a1e16a57b30d7d06a8685353ccaf0b30f333ccd13521619abd85190b6a4c3575670769d62ba3b4c71a134a2e2da830d671af0cd6d433da35258d2fabd828ca996617b3457f10b31ccb0be8ed1a262862b4a1aa0d5574dd0eb3b5350b32ce28cbfaf62ce5fc3b46ea6a42cc327d590df0d506ab52b68d49a10c56c57d1f45244a861a2e186688b8a16668738d1186568798284d52cc294294cf28c3444b99a1e639c4f9473ac31e798b35ec4d4b6837c975ecc33b575)
(br 87
(k 9 16 0x1c30e750c4982d8e1b225ecf311728c2feb88a69d632245d7b0c88cd6fd6d1710bf344a330c0cf56433ccd2cc5bc374c8ae2618bb866ae267c5ec61ab279b2a062986e98b682cd470cb5657f70cbdaba2921b133e5257d2da17f67d7130c10b2f650d7d2da5c4c36443345f9430bf081334f30cd2cc51a2e17e334d110b1a918674aba0bf14d33c669a21e68b8738f3126ae8574628d133c8b9460cf9bf50d7d15d0dd352674738e95f53532e35e16f6855d14d2badf8b7b2abd832268b7e26aaeada618618be9b333ccb59dab0e719e19e3a439d6731431a5ed67322386ac9aa1364a89f564b3aba234c50e9294314b10e918a5a86295a2d62da4f8ae96a26ac88b6959322bd9aa798344aeb563ac9302546898a6787994a2c4a31591462c415965cbd8beaceae8d131435459cc5322b682945647d3543a4dd1621022b2bd8e904b8fa4f98a1325a84383cace102588a323535074897314564d542cc30448b396abe8c8ada22ebd8619a2a1bc20b69914d4d50cb3140a930c28cb114a6f89a8c52d46383157115218abd99e0c533c534b132c18a678629866885094d16b5b4d51f42e2628c71960a330cd11490b550c4a8d1354ad0bd9e630cb687997142ca18d133575)
(k 8 15 0x28c4ed6713567c2feb88b386ea6a0c7225431523157d0b6b3e17d2f64b8c759d5d30c31c314a316618e28c3345f936c8823cbf89f25c5f8a330d17031c65946c88c896d2fc13e6184d4bd93e658a698eb39da19a0a71da6a86a96a7385a84f99a2ce9a9711f421ced19a6a9860b790e619a204d47118a619aa5f8ca8599aa0b330ced0ed3346899633e1772cc6782f9e61522de27d3530c33c61a16ed8354669861868b8d10c31362fced6ac1860a930ccf136d78bf23e186bfaf66384d83549b0caaf65896613e122bd8489621623a4c710b2f64b8bd88596d21ca930c0e719e4d96621c858204b50b52c42d4d50b52a42d454854ada7685a8a92b4c310cdf02c49b3142c4689ea05a9523447d07d3d4c315a19e1a22a42fe4f98a29abd98676832cc505f99e30c629da3c9462fa1ced496d0c33d4344b68618b52f6be98a33419a4d82fc8126a344c50bf0be90e28cd12a4ed3ad75))))
(br 200
(br 105
(k 9 15 0x951712c451cbbaf66cc5e5532ee5b4be9710a99421c15dcaf2b48130c5b4e08e094d204065534429025c44a99e0ad2c4f305785195a284810ad5c4c345c1125786191a6899a29a17d2b4508a9087146a9851aee0ad14d5dc812fa11ea399a618102568a930d0b0618b32344a9530df1861862fa6f8a72044a95a739ea0bf3a45084b8a337c5782c46f17e37d5304097ebb86fd7b2ce58c2bcdfb1e24c3ba9a508ad0b78ee4c9be135234af0812fcc32ee1862dab7aa68b85f4ac9be63c6684b8a306d07725c5185195a6f986046ade61b2a1462c49942c62c5091f02a58f2c4579be0a12a65885895e2fc2544299a8b853428ccd2042842ee5f54d204b118e11a4c8285712ee22ebe8da6199e23e15e15a2bccd45c5dcd10d10a70ee40986799ba28e37c618c68ad0790a3a260da5f9322c46fc895b41368b8639866eae211a1666f82eaa694210e2fc9903b9365885791a8ba6a0cd5c49a8374ce94e26595254d5)
(k 9 14 0x528ad0f50ad234528d097d17f2de4b8bf0e95c4dd153684be89717e4084d9d25288d2fab89473344d42f24bae26a9861aa2b45d87998e2a42a4e70678e72a44d8b6ae25f9da19e2ec6e82fcf31766a8b68b7aa61aab897d17e6381ba508b327c4785497e618e745c45c734c7162344548a50d514a2d45486a9a2b686f8d52b439a6d4b696a2e250cad0a999e2a633cc30c319e7395214a1e628e619772a639ca926a146a19a276814aa18c31de6897121666aea0cd146678ed0ed15a7386f89899e6a85c4df30c33c45cb10cf3543866f986113344589ceb68b697d0b699e2ee5b4c31ce408bb8e719563c8f8618ed33c17967cd50e72b56d5c419a5f5172549b0c78c79766a8cf9af30c176678eb18ebb86f8cf39d430a999e0ad54ced054cdf1bc4ecbb9da2fcc30678c33b4b682fc619da5a8618f55f430cad39ca902d46e9021765f495152678cd0408a31526798632c102136548be9af30c2a4a5374df0c30e0971354971af37cc742d6309917131a6a89a89529419ed9867b1e0c337d350e734414237c688e196714209a5f9869a9aaa686589a932354b50e7030ada6a8d12b429a3cc4b97717e6181aa3a4c314ebcae219e1de4b86a97e8b88b88d25417e44943344cd0b109aa7624cd50cf5dca389a9e60f35b49a84997626c3cd4345c2846ac674a6b5e16221c970419421761ac4493e345c309f09f20ce90872fd350d150cc3374af))
(br 177
(k 7 10 0xd78bd96d2c419a589a66785f9da18b1a6c5b5eb58b596d67c62d171175fc67cd78e0afebb9861da2b41dab69962865a86a4345b12d42d5710205132d463d6770420454996628768e0b2abd9ce0df2ce1ce342e1856b5ebcae22f267ca92da31a1a639d8b18b3a433c74b5e19ac786f8a518f39d137050b)
(br 186
(k 7 12 0x6c4d498a524779972861a914a3ea6a3661a6669a6314315352f6618618d7a2ea18698bd98a798bd8bf3b5770b5a6a0ef2f6e9aee28ecb93e32a0315356c469986bb818a5c4cf0cf524c35ac314f32c4052906678df0df30cb50618a30a325cdf0c314d2bc5199e628629a62e23a430cd32b4352b899a858688ce9d50e694d6c4d4a6a2542b5710678fa186569a26284a8c515a286589ea04dae2344c50d150c6cca93b4e7)
(k 9 18 0x890c3234678b1334334950cf88d06fa165acbb9126186685396242cbb8c33cc31c59c8112a292254b133cdd06a4ce91a6185f84695e7982c50b32c2ce362cf8cb234e709b33e574bc99e628618254b133c2b26787483e92e618a69620c325c6791a2fcc509f29a344a504199e0cfa9a265672b2142314e917e6189a9626e83145ed4d1324683a4c5254314d139c0e7264e91352c44696a04686898ae18bf30c37d0b1ce56842c5286e8d1234bb9e626a254b10cb8675c332e6f96f06892ecf826dc35fcdd16a6183ccc533c2342ce1e68991a17437cb1314e701ced4af6ac8618c69ce899da6083624095a2542542bc469e60e60ad146bd90215a4485f84497b1b49917b2b2469860368748a320446986508a712a0df30cad42c12ab58d8986589ba11a2c42c50b0cb11a22e3457b08b91acf9ce29a5742f65749b174cf0812ba3443a4588bf08d67c7330cc534de10c719633c8b833cf506bd1326a42daf59c70d7f27c25d6f0c733cdd17b314c30f316f1de51c6784b84ba164f98618e33c61a2e668668c312e768bb8b10bd98a2a4c32fc12e8b8f50bb30c768a90c52b4e704199e0cd09933c8d1bf18a2babd93e798314dd32a6c479817b6bc9f37425ccd17e9d8cfa2e28e28e1d244cb3af64186297edf9861866bc5e4d98b12fc3a4f35dc16a6785a867aba2e2574c33350b07a9a20d15e429a2349f1bf5ec56b42628b539caf0b111721630c30c33d4316d21679b3e668798668dd30c738b510b18abc9d20598af6fcf30cd0975b4bd9862fc58815e27cf3162628d139d13076b7e1462c4cf15d42c3cc65cdfb5e45c18ed7a1661858824c5d8f3314af1da30ce759cc10254cf45c59c7991a33e19a67aee15a2ce7a83d4891462b4cd0c50568e0aee4094733467cc5a260893346297e1cb67cd9acee98b79af18d6fd7b30c22e3446198a3a431495167226569ce0ca9ba2f66297930cb134dab)))))))
(br 154
(br 172
(br 186
(k 8 16 0x5cc604cf9a15746a84f85e986768d09970cbb9a45c0bb62c69b9ab597a32e32ee683eb2a628805d334265ccab3a065ad6ce93a0bd62ccd9a110b336355975743147395f2a634206597a3442ecd5684910df32a4e986768b5832eb58e59a11a6d197a1aa52a462a67680b3244bd05d97a3e89d30d5f635a90af17a1d617a579922c4344a519d0a72de65cbd30c5ec758344eb27c30ccb3b47509f1ce182674b58d31be6a812eae89a2f67498e1762a8bd9821764884f8cb25c48cd31465e831cbd29429a6293a31a5345bccbaba17a698c6865cbf97b1f55d31c5ecdf354c306847d27c6286597a76833d9d29a0df1232fe5ed5d1f44e8c69a1534d52bca1)
(br 204
(k 9 14 0x2343eb3a1864e82cc9900f236b3a4c91a64828ccf0c319e4c8c76342bace8674df18b19d6055d1869d8182678609ce30d5d284c505ec60b36b68b6b220da96631d91674645cd05db3a2741764f9bed18c88f6ada31a4e8cf24664ce1973322b68698c8aa62ec9d0c31de2765d8cb0c334c1de2cd9137c8d6756b034c996d49d9711712bc136386579bf276e698214270c5fd2315e2ee18257850986b9b3aae9aa16d33af681d2dabda654ceb260c71462bc990cf64c67425593354234c1694264608d508113e6193a33a1022c4e912a1866743ac4c9623683e8ce94a33a31cc58bf0eb2bc9969417e4c8ce9863549d6a40c7176ce8369862bded13a06a9732bccf19116f2ee2759d1717342759518209d204a330da52845dc7987982557f48cd519b3ac352ce815e6bc6f932ce94209f284c130d5d3741661e64f89b09314611a4f9d630cc10ce84fada6093a1cd08d1ce27c61b3a608dd2842ee54d9d16d04fb7e5dd9d304990b31be3263229d97613a1764f98613630cc7354ed)
(br 105
(k 8 13 0xc3191316a684c8b5861a2e5eb3a063942618579be1a937e346bd98619e4c4a133a10ed48c897e59cc35ac6746a5232be8b97a09910e28c689862f65ac37c618f221c4a9aa7ab1a31a314274dd6546742bc534ce9863464c830cceb220bf2bc50af68b861ad65e87585ac8b91a5782bc99191674b88c130cdd0b89be31667461ad66ab4a18233a634bd19d17a578738f33ac1a948d9d17b304c30eb1953021323057b30c186bd99e6e862da10c330464cb6ae215e1232bd9318b30d9d3555d)
(k 9 14 0x4f97b30c778e70e70a10d123c2fe688be3bc48cb986e8f24f8b130cbb0bd986244bf0c332c1023b4c30991ea2e6635670ce9869d9a2518645730a99a3675810c8b025ed951912f626265b1a758a69a50df9a527c694cf374c6b16ceb36684b897b2f65cc6aae233632c91b3a62866cce981314c905fcd548c2e666c9f19d274c30c309f66cf33746749d9770d4986cd97aae848ccdb1a146b9866ca317f48c5c5731715ed5d09d2ba1a530cdd654d10bb9ba48c5b4bbb6630218ec6af68b8a68264cf186142748c91aa1913265ed172f5a52da0bd5342ee5e8df2645ace917b1911675ac6912a6ab1a18134a6e848d9332a12364d7f77d5d784af068cdf98645c54c54ced0c35fc30ccf7cd9d13119b19b27c2cc8d3ac27c37d5f142618b589f1363ad3709b2464dca31de688a98c33ac2cce70bb146388a326e61861af66bc10e61abe67866ca316b63ccb2f439a5d81423e98e19b5ecdf176618b585ad231f44695e6ab1a1aa33a302619da78462dcd05eb2e1a330dcf0eb0c593e5ec519864c4ed6342343b4a3375a52fe62c5c59718d2fecd8cdb26da80af17a6ab6ac6b8a1a363466d8b18d65dcd07859b2bec6ada0dd30c75b022462465cc5bd9b3cc5f86fdcf30237ee8b86ce8ce8bbb16d28234c995eda99d5cc2ee5ecaf62c2e65ecc599eb38679231d6b682466795e4d8c59812f62f633caf4ec604b38d7b162ce62cb68cf5ec5b49d30da1574c1))))
(br 122
(k 8 14 0x1bec699d2da31d172e267429c91891932b68df06f96b2ecdd16b5f4264c366430c0ee23cc32861ce918aa1064285d8c30c337d8d0df28d870ce97d1322e648d4d754534850c0986b682d69199e37d8d2bc3746a93a08d324132d296d374c68c684c98d61cd897a6046657d1810df992428bb8bd0a55f58d5346746e8675990df2756d16d1aa5f58d1870a16340c728c6590a57a9a58b2216b18718913261a462a663d915b462461ded0df1a64eafa33e356be9b330e2fac58c599f18b61d9105895e34d952e230e3aa32a69ae26059d6c41624c4af33e62cb68cd8cf98b534b5b2215331c738df1a62462d6396c49861a6c8adac38392c88d367d7d0c30cb16b33c7385298657867cbd19f354354c334d7163567)
(br 152
(k 9 17 0x16d069977634c386994d30ec097a2d45aca4834c6a8c55357316f0d50bd34c2ece719eb997f5743545a87993eb68578d313215e1861428b9a6a6829a27587324ed1873125a8c3869b4a5b4284b6895274d5644bf05cd5d1c51aac3b4217333661d5d654c898905f8b599b5745b4cb2f419e32c5fada5ab1a0c561c5a82f49964430cd08e75741bec38c13b58102ccaf18b33e2bc634c334cbd16d19637c6493a2942fc62d912ba6a865461ae65ecc5861d956c4c5535670618bb92a5d8b516612a5784a8b308d2bda1059b0e34c1664699b2bd9d3540fa578b5324608235871730c31aa33d7b07d11a4fb42664c5574c68c38608166b3b42c3aba644c497a0c3b3ac885d8af1673155d31a2ce246575872f42ecc694aa69d213e05f9ceb3ada5741a6cd89f1ab1951a96acd08d5aeeae8bf854875142438578751424fa9a7382e87d177574cf31414d59c352508518d0afea68d21460a361d5d1d4134b58815b4c5081167054a9a3a98a284608fa61861861d672da674d48fa0b56c42d43143eb0e675a9574c90738c90b98b5246739773155d254312698c90a69670751825a9be142699864e82845b4b533c13a534c337ca508716b2546a4678bf99757c1ab674cbb52cd8cd97f5dc12ab39976855d15d30e33661d675b46842ccd8859b42b38bf0bf2854d3542ee6195f0c366c204cd8cd98d254488e68fa8b86a873992136698c361c65c5cda10bfb56684cbb36ae869ad610e39c678cb18e18624645c8734c5194214612a356439230cd9a633ca345c28cb98c3a465a8c397333634212ad4a46ae82eccf19635269ad62fe33c25c7590e3a41f4a330c5f0739d630c15d3ac8732c518ea0bdb12166738599aa1463125799e8b8a68bf30c30cd0aba0d333c658c35ad672f575)
(br 157
(k 8 14 0xd53a4052b4a7498261cbd19d1b533ac09a5057b4ad58af1bebfb0ed4827caf654e93741d2528d598732a6e99d332c88604bf3b46458d0c10c08ed32ac398d19d304c308d0c69a261c21cc32f461cdd2bd67013e619bac38cf1be1da31e37d9b0c317e37d87634192c3830d870d99ab37c9d0b13bd8d09916a634af64437c598b10d53b42fcb56656d1b105a85e85eb56d285ab32d482bcbf96aca9d22fcb68ccb221a96c46343758161d675f46245b4c10c49866f9ab19b31a654186d099519ec0866caf35e3542bcd799ec4a461a92bd7d0d51823241bad4842da93024f9ba3c9862cc186579ce0f239cbb0790a33741e4c537d8715b30e19ec58cd85781a933a61946df8bb70d8759c19ecf9825f831430c5ecc52bc5ab2a3322bc186d5afa19f2bc356579992ed8b0be9af2bd6701462ec9f30cdd09f1662ecd50eb15e5e86bcbd95e2d4c50b3986324df61da93a55d)
(k 9 16 0x23cb10b562c61cca8c386f995674624a31ac28c8f099312a1b220d566cca8bd17330e1dac8b1623c2f5435d40bf332ceb2224633ac88c516a6642d4c8b1a58b7e0990996441ba91b3a5884e84d96a1a121c5197a1922c4c55d419f56d9d18a5fb5219948c304b504e86eb3ac0b22be84c8c11a60b12d58705fcdd304578d330e32d2306e8b5715910bd8518a53452316f1a2cd86ac578d13559119b32c3b4c39532fd8d017ed4b0eb58cb8c3a4662d8934233a30ee28c38c10cfa4669b1231a5eda166d5d08bb2205ab22d9b2a54c2f6678d098a0c56cd951b332d230bf19167d6b06ad6f25c6acaf0d128c314d30cb37c5f8f39a15fd9b5d567062cc496d16a7997e16a15e37c5ccbf314e70478c52fc1ba5f91218a1325f96a61823cbf15d2dac593e17a17e7681dac68dfb0eb69326c41992fdbf3b4d18c7b0e1e6c9ada302cab3a2e2c497d054c375c1166c0b7e1816fc274ed28c3624eafa30e374b1535910c319162c5a85198b3b41467683b4c5b3aeaba2294be8ce8ceaa60c317a065b365cca33b59d75433a7694d6441e6519915f5810c53aa1921f44a85a98a7685ccc30b53cc2d4e75f59519d19d5ccd98b98f362ca18c5aa6b683cc32cbd98632a73afa07d32428c5f98612a73aba5b42be3e86183e8f32be648ca9cebe8af91f5b42be54cc90bf1ab3464a9ce30d5d2d430c738d1abe1dc30e62daf0aea8e5f8538bbb56afaa628e03eaee688cb18a619465e867c1968f9e6cd8192b993e37d4719b12abb8bb99b28c37d530cd946146bb8a3aa65f8574d19772a6d5abe76b52ba82ba4c99517d294c30c30c95dc2ba5d46a4caafa61af66286541f55d3242babb99531a5d427cca8a55f4c32d42d4294d498609f30c5dcaf574bd3a4eb)))))
(br 166
(br 122
(br 186
(k 8 15 0x5f4348a53aa14ab398616230ce701fc8739c15b2b4c314eea9925482ec5989b33c21ccb0cb31c39c5d8c709195e678eb19630e5194e0bb0bb3342ec7f0c53125199e1232ec48c9b09b2cce71130c528cc745c12e58913069afa438b11ce5d8eb152226698970eb21ca10a119634ca3081179284b699a59cc32f465c392624d99876bd7d05393619e61861daf2a6778598c334ccd0b9b2a366cb8488a56243bcc399abca9230e2f459ccf0bd0c519b59ca5102618c79533242fad988556457c31442c6194abe95b15331e186d9ace898af98936617c28c61861b6642c69ace4385ac40a1617a314c3334d1)
(k 9 16 0x3221a251824654b16654c498f44cacbaa0d5192688a3162428565d52f4754c8b0e5785acbe9230c3644bd0ef63c1de468b11a25799a0a1312e68c79912cee08b3b6a392d08cf9a15f42a5950b161c16b2f42f51730eda9950af344cd58c3442842146eace4382cc579a21ce2be649528981b4c919e1865e9460891466886197a669a6123754644a30e09591592145cd13322df97d1230c31ce19539cc944c33c5197a32a2f559754755872bc45c5e830cbd61ccd191066b22e09a11c15f4caac62a6192564e706d33c1dc519592f454c6799a2922926484788714610e3897a07156499091baa5498669b0219224663dbf2fa31e6fc48c325d561c5cc918c7b0e1235e4b9baa57861c91baabe8beac60df90ae0b22588cb97b2ee5ccaf8adb1e15b16b2d6e0b025ed912e6698102ceae611ab595e19d34ccb98f18f33ad58d5b22bcb7e0d30d318f6acc5baa5eafa58d130a90c79a237c33cc334c6cc28c33cd321424666c7390abd9892bc654c797d58c30c588a361c6cc62d8732a1232bd891950d367d7d0d32466cd8f755670a31d61866492305997a408c89790cf5f4790bd3442f4d58524c361c0ef28cc3a2e30c8110b18a6895e18f216102cab2231e33c62867a16316afafab18a4823d7714926cc317a08f15e619a26999ad881867799a162c8867c54986b38738b10710a9294c7b561136ac5e57d19aa48f211e15919a61abe2be2ce8b8d537c2a4c39ce11e2b22c4668a330c5d8e71968585f5912b213642c638bd9466696733d63054a460d15f45f4a512319d5cdbf2d68985f45f4d12959109199b6fc58d7d56430ca1061a922f4cd16b0c30e72ec65952b395e0c79662bc8716726459c548a113205191a5495a1a266986226334ac9aa061a926699e32259c28c1c5593221bc59d2330c67cacb1e16628c1c4af344bd34d8d))
(br 106
(k 9 18 0x6589f70c79923674bd8598b59a6574bd1792d657434d9d1be695491752462ccd1069b4a1892f2babaa2ea31a6954919d32aae8bd867af23165e58d18b0ed5e5952da0cf2bcca8bb9a6cebaa0695910cf5ecbd34c2f2c685fdc317ece95edfab22da42c5d436aaeab2628ac95d34d6730c17a149634e90caaceac8b397e1a25257530d630b497557c14acf98e2ea5ccc59972f663caf16937c31c5e88f34c26c698ba991312638674af2b221626cba89d6546acdf0bd15d654ac9a6ea8ea08598e37d8d2ba294629595cc3457f2d631a5ccd2af62b2345910c8ab6b68ce95b574af0ac8acad60c5245792da5e8bb95957456d9534c3226f8b697b0d1644b995e1590d25e95b34c9d6fc2e630caf1be34c34c31d955d456da50af19d31c2bcbab2a0bb9a639e63b3aacaba2b20de1f4ac98e5e9422fe31427cbb1a613a58cba8d337c674918d10bb0bb564b697a18a498ae99156caf59d1305ccafbaa15e57d7944c3125eace65467437e59db52f59104d98e1de26cbd06197a6985ac66cc4a924d8c48618a12f45ec4499e654d30a1314690bd97e24630cbd61d750698b6a922bd9d0a517ec3b4a1d217e2bc44c749a6ce867ce961c2ec578af99734a69ab21a132ac3ace2be1d12f25fb0ebaaba988578ef17530e6385d84d98e5e831a578ef52416d1a4af14233a4e89b2f429461c5294230e778af0509de5e85ea166383245e9362b4bb09b17e31a1425e89b3bc2b46d34cc305d9470b6a8e26cd306793615e6996d48cbd0ceada12334c77aea18e3bc69b1aa4a2e0d234c166b182bd9d26c30d871873bc1423486c5792f6ce9870ce99e599a6a4824663b0e2ec2cc46846a462c4af2f4a716330e5b422450aea768bb89d1472465783cda12ee5a40ef325775e587046891a16579871deca8d89b53425e5751132ee31a1b1675771a43423b9951a15ac91b0e56cd30bb085b3a579750c334d59574cd)
(br 98
(k 9 16 0x284d8aea0a15d5a51595f42b2d29875b46d5790b3af25b4c0959069b022625a5b51b433c312508bd91359d170a329c624b39863ca6057d5d460427c5a513075931285952ce4286f8c5979625310cf60458c39c67a62ca94211733c7388989f2166f827cf30918de67986b38508c33ac3ad7d5d4a97f4668be89f1891956c45b56944c3128997d5d4694ba8af1695f5591b1085654ba8b48918cd9875d4c31752bd6d1b51b530d632b2b385286393e0c727cf315e09f5a42eeb495e0d25dd7530ccd3442e65a4bc842996759311a558c0c334cca9632d23a85e9810ead281b42a4c313e2f581181694529420bd2d2b68d2b026557d44c0898eb32a3eafad29d203e902b6861b621632465f458d6b30d690c3362ca81fd695e42ee578a51e668869b026685e49897d6c42f261ada2facaacee08a397b0ce979334335755dc2e6d883cc66af6759752ceca8cf8699873342ee32ceb5d5811811812fa3358b18b65432abe969312b38c4afe18168415e4f97b65417a69ad62fe2f6624af19534d236742fe2f648d732faca8cf9956955b0ca977312605753b5131970c38ed60462da12843b43a5876fc3cc34ac39da33ccd1a119761d674c42bccb8bb97f5d432edab2a316d28bb8e786786fd7317f66dcf70d0b0c31a6af8ca8e59bf73d9734ace85f466b6a284ed5655d)
(k 9 17 0xa49a615e1022cc579a667a2e04f93a599a229ccd1132a416333ca72c41a6a48dd152344ad02c664a26548eaada76826c549ba13636a3ac89952061a1668859d63292638624b3ac65e837d672a4dd63439e4f97b077af211a3bd49068a1626215e42cc8aeec38c38f22162348b8af9da15e68b5617a2bea48859a2b1b6ac699a1136ac2345495e58c3aca48b197a7480df3a4af986b18af2841de42caf0c8ada5ddab0cf58c29256d6315f2da274bd0bd19128457da332ad58bb8b1a921025e95e61857885ac65386186190b2bc2bcb32c66899a0eb3a4302292b68d12ee618619772f4918f321666817a61851a1666b22c382a4644eb2625f868a2613aac8284b197a669dad294a0e718637d131d62be32a438c90c337c638c097e1b53ac850619462cc59c6797e529520b19866f8284bc9965e83e959324428ac82ba6f8ea8995a18633ca526c30c3ac5298b18659dd55b40d31549199e136698bf1463280d2428758ca5e45529c26ced0bc84db6a32986131684bc862c989796c43a4bcb422a8fa14236a1f4e91e562da50d345d310d359c1a68bb1622ed188b90b61c42d7906918b2f25894e0d219626c588ca6185e4cb18b26ced5b4bd10b0d32f627c5e44286e4855b50b2f4196b69da0815b462cb69de34cc30bc9e630c2f2578b342ca534419e53863c67b6a7686798611728e5acbb98654cef1d13360bd745a51c9654c08cdb725e56d15314e22e588578ad0ee19b5ec1d4893bc694bd0cf5b4c30c3344d35241e642c9f08119556c6d46930c79461db52f46c4daaee24656ccf02bcc317a3e827cbd09b30c85b6a186324ad1d55d33575))))
(br 122
(br 182
(k 9 15 0x2645698635609930caf644478b30d529c569a62f24e86a8478be5a4af068b56bea261cf0d134c73d71695590d515a668bc85e4bd0b4af262cd175420430cd13357516324664c3546f8c70df34c2e2568d530d13091995354cd0d506695a39a654d52fa625132cc334136588cd1a55c4d515f34ae29891235d4beaf2a49670cf17d28e618cd98f34661d750c3986b3833c30e649768b8d1334332c4987066c40b8ad48295a92f575073afa6246cd9b2e2336c78618e761d670bd0cf186e28ad334b504c95e2d468857857966176ba8579360f25d4578d128ccf0e70ac932bc84cb0e6985d96f0689760ad2eccd2ce2c48f0baabe2be16247b3e4b86fd6f28c34cba84d99a18a5199e03bb7ecf8b999b0beb7ec38d61a2858b8a8e33c6756f2bcc348c5dc30ca3861a2e1775d4cf3345d4cd97d2c45cc665bf1a55f4cdab23366fd675ed431791be382186324a964470459c409860b130ca90cb19a354b597a1462fa635ab3449d09717612eaf8c89d6113186bf9ce17118d59c408b5b22619bec3864431eb3b12518e086face588cd58c0c93446f832cdf0cb264e715b09916b37d8730ded06593215915b5acc337c61cbe9a2ce85d8ce9622ce186ce946334cf073ace2ce618b599ec4814a3c9861863445c468ab213eb39761871be30c66ae259859d5b25cd56653b)
(k 9 17 0x149354588524d52b4354688cf294294354c4a92137564d10d5275a904e8ad4dc294d4a86ce8988cb861b36ac9710bb5ac14698b12366744d098963412350cc698919719663559764491436746a430c33cb52f6a188b8c32b25e4ea8c49b333661ceaa62e68a19a90c34c59d17cbd0cc8c335431c678b89aa3e81aa33c69a465ec33cb550c16b2e261b3a9b84b8d351cbd0b11ce2e26a8226639aa5e8409a65694209897ac6ace17b1232ecbcab22465ed171712d42f4d11951952d6ac8b58ce86198acaae20a7186b89aa0b5986ac97a18668a6e0bb861962e6ae23441fc2c4ef1a65dcbd51c33c5a99b09197a3362f48130c31c619aa0c32f4bba8e9885e86999227c28c4d9951de32a6999e3ba26c13a204bd3bc2b45dc4d902224d330c61c33ca18ef22414e449a66aa926682b4b518633acf8b186792367d6719f51c34d1319909d3341922c59944c30c5e59959c57c478eb0a31d64f8899ce37d87073ace37c624cf19ab1a7608b90b336c58cdb3e3aa3a66898b5dd435d40e71bf1bf264d11a91a92649d2ee39c6184cb7ece8ce95a8ba86655990df1865e4d30c32f215aa1ac60cf45d750d31cd19b6557551d5903454366466417af08d333289b1218616273b0e30e65461c528d58df2c58d030cdf1a68986e8e71be588caab2cc95a0d333c136619be1a23bc48ccf10b0bb2f634ccf5ac5acdf0ed99ec48c4b0ed785dcc30a33568b86f867d172d46899ea181963450b1de34daf655755257d))
(br 174
(br 118
(k 8 14 0x6a8b686fb0e6286c42d46685ab0e09b314c17146aa26af8988c305dccb0c138aaf96a32a3058944c18926caf8cc8c496b61cdf44cd519d05d91ada99556415926c57d7706591ab68b6b2a6a99a35e5f4bc98744c61b1217744c564bb9d6bd8c48ceb52b68be9233365b4cd5d5490e715f1a55b4cb060a2628c314b69775d4c3033665497354c3066cc530d755645d43048d1751860cf234c1314af99a2ea0e211a60865d9b3125ecd2aea6295f3ad47062aea564af83ccafab2668a98cd62c18aac83a6afab2ba9860bb48c352c48c4995315530c55acbd8c482ea6f9aa1be374b56a41aa314ba93eac826c6298666abe89a6e19e2b259d7b04eaf60df19932d1357c2ce61dc55b42ccb3982334b517b15912a0df44cb319aaf8678b32da4d9aa17b6ac3055f19e19a304bf0afa2667c5f55919b59c5fb3211357c3041e57b2fc59c598a337d873153b)
(br 106
(k 9 14 0x970cbb42ba827cc30619365d98219a698b58afab20d4b129189f2ea9189357cbb32a13630c1755bd0b1bc498a997f3562b26093e638618bd0a70ceb5267c8f48c2de91ab269a261a95acca8674c49a16a42559548c1935ccbf97948ccbab20d333ccd2bc33a5f8674baad6609de639866494e69860ae6324c31de8b96b14e69b0e186af85d49b0af94e698af48d773342bc48c798cc97530c57b3a13624619a674a734c9504d97b33cbfa461bc498b31be469a9634cc8ba9996bcce97930c1862f667b52142cc99a60ab21751bf5ec67d6d04f8d367d7748d952165bc22ec39be1365796d2bcc499530e4686f99f2de69ad611a24c5ecd32d6af8bd99319d1be2bc8d177664caab289a9219f25c0c35dc5b58b33457c2f4378c323c5fa26698d497f32a65c1de2f269aee6698b0ad8cd48d6d2bc17b5c4c308d18a608b686098a3bcaf0b337c2bc142619825c4d3565471231131995dccd96b0cdaeeba8ba97917b6a4ccab26085ec57ccd48ce285ed751d2cd8cd9772beac8cd97b2eab5b3a17b15917b3a59b675950ca93617631d5f15f2d62e6ca97734c95113063a26608e918b1776ecd3034d9d5b4cc8cdb2eac84e8ac9a644d9554c704d49a669ad644dd15ec44c7456b5b4bcb6a0bdb56bbaea6945d45ad131d2ca8698c918624cb5abe54cd0b0e9885f9231d215f15b27d2344c48cb5ace1a35b430579067abec5833cc15ed5930c899672b239c30c6597e19a5a8564f316617e6189366c324ac84fad65ed3715b2f25ec5ed6703c982226ce95b19e336b3ada9195e177192136312cf862ace918bb9265795f02ecc4a463cd6712315ecf93e15e5fb0e16d182332b8860af209b3057b56462c61879ae261cb384daf2cf92e04d8e19862ec9f0c15ed5909f10b176aca2618730d6737d3b)
(k 7 10 0x6984ed7b33cc490b1490bdab2678898eb51c30426ccf1762fd3b69417b2bd592264ecbd0a3ada59cbd3126543cc57a762bea384ed0b13661a260a389b6a4c332a7484099a5a87584f9861861824fab231213e3a432a74ab661846982a386686695926e5799e09d37c5f8cf18212607d3cc8d1865783cc3895e33e27409234843942579863049f4ec44c0469863895e9d85789ba2634d81057a76b685ec9199d2bd592f4c5)))
(k 9 16 0x1a20d12e24f9aa39c74d9b0c32f2a38b99960df27c658659d61975f4b99460c31764fa6e628b998b2f25dd7b0cf1d62e22be68986a185f5590e73122d654ccb9be898654e72a6758798c319e6681ce3a8a144c0e7186bd8ea2842e65ed955f42944a8df624eb2a431c678bb9871ce759630cdaf65cd5950d4904d98e6546285a97a2043ac354c30608c319b634d5060b3618267459b3252ab209f3046246646096a14ac68ce9bf1be42b6a332ca827d2330e57c6a42cd8737cd544c30ebb99b06597626c224c73541e648c618d526cc116a3326759533430e1e166c30d2326d9d1892a623ebb9730c323ecdbaa17623e658b58b78bf5dccd8cf2cc66c65c678bbb0e186cdb3a13e5dca9a3e4d9793357552417f146899823563acbf1962cc518c30a5564c10c3355a5028d131d630cc10bea26c486a497355990bf18a2146a99a1ce32c3445f8bc9962cc629d61d6314a30c5152618bb8a98a332c6781e4408c36646898a66aeaa387387594616a05a99e3457528cc30c12eaac8c385c4d516ac697559c3cc18e6a8b78d117aba98618626cb18a31766799aa182a5c515a1be344b38a990a0a937c67b3a0bf3742eccf1a24c86895a17a6094a0bf0bd275c50479672f4c119a5a8548bd02cccb2142cc408c13359916a08544c44d9d0a930430559694c508f19e2fc2fc44cbb15f21c668971a259823c5f8cf0c137cb35c4d54ed6d)))))))
(br 195
(br 106
(br 105
(k 8 14 0x12a8f88f94e2a65f84c81d57731caf0bf2ea4f4a19de0a10e92b4ef15e6182e6a9b4e39cc791613d0e75b439c3d57919d39cdf5a43d5411b4b88950a113623e66a2ec795d17424444c9e8b792a7a8b195b0f559d1f1535245d42b46eace4f45dd5d16753431c932bc2c48f8d4a920b396673a2622612a4f4b33d411cbd95ec78de126186778c298f0b3b1e30d712846fc29a638b3a2e2ee29a6391757445cb30d2aba4ab3a63caf095167093254bab0a1de5ccb3855b1eb89ea16f1de5591718617e63cb78de1775ec3795e27a498898cd15e24cb15256b0990c28c78deae257ace64459d6d3740c33747756c264588618e909b2c4775340a12fd4d2ea17e61aa61532fc5ad6757445c7a845caf2ba4a8c323535)
(br 111
(k 8 10 0x14d0b394a598a19162cd8f58c3bc528b354c59ca48a1b3e13e9dad616616629ad98af59c136baaa69a85dac68b8599ce18f22d0b1634ec2929a84da164ed5309a96b2bc22c4d55b4ecc32fc39c768738598a19564d850a162bd8f06189f0de578f50599432ac2bd0b63d6b0b315b26ca18b898f2d65d90b4ed3d1672b63665b55b63d1716711726d9b0e754c618c78bd95eb585f85093615e17e2bd8f1bc528c7ad6858b396b15e2d64d861ab614a5d90b4ed13)
(k 9 17 0x14a978bf4ec2fc528ed5ccc316f31e2ce8f8bf2cc2e2c896b1492d4bb85989314313b5acc309d9866285ac39c52ae663c8b0732550b58c59c4a89a94916763c8b3cc644ef13e0dd2165dc6b1ac9f2ee2e285ad62d65395b30c738b395b2d67986194d0aea165256b1bc5c421673a9a5dc44cdcad616b2b6379e629a5acb894ad08b190b14d56c528524f35ad8f0b595b3a4588558c32d6b384a8adace79856d7f17f534bf4d57b2bc1dc9783489792e9d84c96b3d433452459ca6a6a25e4d56b22c6895e18a2bc479261260a53149a95e03895eb58c8a6a9d8224cd3d49f16d057926858d998f2ee628b682556324c9b097936314ed1672e65745cc49ab69a88f89a95ea19ce5d8ae94d2165b42b4ae97b3145acbd97713d56dd316b16b42d130ebad656cb3b2629a5ad430ab15321608b2856b2fc798c306698613530cab3bc42cb38bcaa608b6154d0a15ac76a5e0749869a93e2ee4bc29a558f32945344bd6b42c42c56d774d41865dca6a6a4f95e16b34e22658d0b11354c285772fc5dcaf1531da3743b4c529a30a1f430a529ba858c69de978619972da4f926b98b19531260619791c52f2eea18b196d16650d6b0c31b324c12661ad6778b5859aa69aa9225e1634bcbba161b34bc284ef13ea982550b0ba95642d5318a2a65bc2bd6750cb185a4950ef18a689260a12ce6e8ad6143bc30d6709350c62862ac6b8b422e25b45242b4a6b0a27ab6b723826159d0bb12f26c5b4c521615664cef0af5ec64c9f71c2bc4f885986b3863485a5e27d735ac15642c534c32a6b3a6a7a88b963024d7158d2f47cc7)))
(br 118
(k 9 15 0x58c758b198a5f8285631d61822de3fca125e4b89f30c2ce4f8b1850a9a59d2f2ec3228f92f0c312f47d67191038986b38a327ac094931c23c2cc5dd6d13e3f8ad953294c1166186b184f8ba1664294d26c03ad1f6d49eaf6166b69822148d1790bb08531d671711672e240aea56c2cd5d059982b194d314cd0ff0ff2fc28d2f0f31d64f8638b198614a58cbf1d62262fcbb24c4bc6bd7b26a5b433451a865e54908d1264d461823ccd0c52fc979d617611e618bf58d3b0599d61634bcc70c52f65bc28d672c65fa3e68844ceb16d2fc2fe1025f9d603c94eb1a5e59c0ad362dc89b58cad82e89f59c372b3a9a5d84bc204bf54c4d5670c356d75314e703fc8d276598e7054ca739cc508d13b08d1cead96b2a662936276314644a92f6524c304ec8d3fc4ecc32ec22658c136bd932738a094a2ac2b67393b30c26ac098f2924ed532fc22ecd95305f9162ed3b15627c15b2b53b13b604c328c524618c7ad62aca089f06197e738a49430c313e6285f9ce63d535d426c9d88d03b95232e604a10bb0a93045ec5d96d2b4ada766185684d9862d450cbb061b9e609ce153524524284bd986b584db1e39c9f4f4df)
(br 115
(k 9 17 0xe9061afa9e84d55313530c4d4b32fc6896a25e61437d5b0d15e458c2b6ba86f9621695ed9d2c6ca8ad89798558c4f93b2ee63c10297ac6b49851975c57b6b412f5a57b1692d4bc8d11132ceb891a1fe2042f2458791532c6368a926c5d2b43a46986f8e930c34c5f869b4e1be5a97b2fe8986f90b5d41bb2bd7b08d17b30c698dca266f8d98d317b3664d4c32ed670c30bc9865d8589bea18ad8791ad3822e8254b504a96a468ad6c42ec2ee2e926608609621022f23b97f3a5635f4674674bf0579826745f4ce97eb3869d5b44c5f56315b5d56d0609635fc2d45f57f182898a985cc6fb5a54cbf33ece815e3cd9d684cd8684c14d4beace0ba0ee2c6bfafa15a174beb2a0690af2046f9536a5353a55d16307fb5a17ebe83e8b3986d08578356b3b426183caf23a8c286185995eb391abd8e917917d26ad396208b2bc5f8bb05f8792a426aa98b1a5e59ca130c1b42bc752ac59cb18b3a6a5882bd670369169791a3986f8b99764f854cb184d9666f8749a62ee574549352ec2c45f9d62ea9a6288988f8af59c22659d9d19d0babe83c8408ba2c4ad1534bc1a6b39535d463cbe8698af59c97a9a628358cb9752c656ca19530cbace08b2355b2a68998a1665a9be2b629a1f45689a91a588a90978a69623985f4ad1795357b31425e1ac810a92c44c96a15e2b68993d34cc305d15a2ce4a93d08b2c4bb0ab0c7ada5f410ac691a89895344f5)
(br 121
(k 8 14 0x578534b10c359c2342fc5195a2fa2c431eadacea695e1222bcbc8b9a9a63d750498de22c61824c45ae61022b4be8408b1534af31ce931415615a45822cab20447cb11866982cc8b16a11e588a50a52926189f3ac524c702049f1861a4c528608156c2055d42c224478ad2921862d6468b114d2251734caf33408d2765256d0b318ea18a4846a3e6999a12647c294852d42fc13eb98d324c234a693b13e428758d347cc5344294618644575132344f8a1859d1f2b6bd8b596d286d29351146749a97b2863158f15b05748d314c5ace388978c319a2c54d2bc0be92e8f99a2fc24c4c86691a09924cb5962578a4986698bbb4a5fcbdab62b6b99712a617e30c5789f0ad986574cd6ec33ac7953186c88b98c895ea68ad8bf44c54d2f3acdd)
(br 127
(k 9 17 0x17d1f40fa55881574c50b52e6535350ab18626cad0a308130c5a856c2c5635ec619d618a294468855b41672ecab0b995e28c9f1770a51025798685814e294630a713e41ae6177067534639715cc2eeae8bb8d6a9aad95e2ee5e4b5a9211e534b785aca695ead9ea618a33bccd024c5da262d2a69750bb186b385295d04995ea68852fc2ac4692a628b388d25e2cc534b19862fa5b42ec8d44cf517708f0c71d65298a17b2ec8d1de0af5cc18c609761765993e2f229a234f50bb1772bcc516b11a5b54930ccd3442162bc9a8852d429a6182d6409d233a588a32bcc505ec9a8a90bb314c30cdb2e4d4bd84c88d2bcb3146b382bd9b5bc1526186191a06748b234569865893d56c2c5633d41422cc5198a18a28cf563c56cb1a921a208126cb18528b12ccc51469d9be2262de59ca308f8a542c62842ca528d6302b645af614d2e629aceace2c474a6a0e26295e2920e925c62ae62bd6330c22626d0b16705aace2942857342c93062a821328594617e59c5197327c5cc5f5bf59d412ee42c97ae63988b1715ec09524c41ace4bc4d4e964c66c3d54121628245a262822ce85946558302e09852e229a29a569ea29a27ac097324d0b0e903cb665cd674d4c331c2bc4ed0b02c44098a5751326c5589e81cc59c8b604b19425240e94d48b2bcc30c715e314a337c58c6756d0934d4bd89798a2de18ab19460af2dece94930c29a58d9119130d733acdd)
(br 133
(k 9 15 0x5d8204a68b9aba5785f4af28cc315329409929a4092e0c54ecbf0498f559cb992f0a113e409761ea2ec51ade6e82b47514d2e6408608a69025bc56c1c456ace5cc9f2de5cc979422de2fa979ea24c59c66a3e5585082ad135cc8f9326e856d7d1715acb10a317d58c44c5352f5cc186b3b0210a534b598123e668af294c70528519020bbad6ae95e2ba5acb79ba1261025793b58cc33a419ab388b9775bc17d3351f1ea3f88f8de05f33489b1e22e31428431e8ba3e29ccd1225888b86294e0de558ad2bc3747a93206d264142b998a3342e6458b9926568b5ade17731420462afa29a9a86288d08d3356b2bc2ea4499134e5ac44c668c5152579ea619a62fa4d426c30ce914614a27d6706f44c2e22ce9a986589ba16b2fa458a698627c5298a0dd18a8985f8314ad2c49b08308144ca563c2fc24469ca996326cc51632ec5586293e16a1a156c50d6708158c69c4f49f5f4dd13534e629862fa226b386294654c644b38e958ca54ec1363aebeac632659c63d63294374991568f829a3798a13b56cb198d5f413e62ad62ac17d31e40963314a696205d55b30c3a4c993e62a6a16256c7491314658ca52bcdf)
(br 97
(br 122
(k 8 15 0x34425ea698a1521126995a74d5b27a2b68997514d50cb186f8dd59c378ad9974ec1bab3a5ebe85341bac8ace568569670a6af66eb0a1ad2b5710e2ae229a675793342b42f666b5a2a6a6aea334ef5dc8993d3bcd2ba65e55b14d58c9783752f59c37d3b5f40ef54c97b2e2a6358a994ed990211a3743756d0a33145d4ef0779466992613d19a4785484799a31caf0479125ec5389f07525e568a918a15e589de15e31c4f9ba09f3bc628a911a264d101d4ad10230a2b48d08b264a68a9aea588ba8b89329e9beb58478dd0df1ba35a689910af0a12ce6e932518322459ba08d0dd1326face6459d04595e16b6c4df1916054d2c535)
(k 9 17 0x16b2b43a49a9675ccbf0c89734d49f25e6e83752f3020b13bcb98d38d39775ccbf34cc506854d31424cad0bb98abe8574c50629626f82c4c518e56ad629a16653458afa6685c47799a52850c529be27c629ba13e2ce6e9910d6ace574b54d414a5ac54c5348114d5acef3342b46ccb589f534c50bd8c54bc4d49f375732840aa749912de08d5ad674d459d4337456cb38265355aca50a6ad6668bd8534469352bae8ad602ed6719a3989f1d2b5b7e66cc5050cc55352f0c8877ad6a6866a86bb8628b50c75ac34ca19ba4bc5743bd5b5dc3742d66eace2ba5aa6ac0828634c3a489b7e6e858aee34a2d25754d3356b062ac62ceb5b6618a5ac50c294a698a66a5e18a2b61623a56b375355ccaf05ac1f5433a4b511a2ea3a4a515317917758c5dca994ad98d381775e5d33bd5b5f434c34c5eccaaee2c4af18e15ed28638af58d6b33434ca1832e58cad9be58b3e2fc3053d1352a60a537c4d89309331c294af08114a26c9f5ace9057b4a979baa481765788d0bb26ccd26a0d62ec7482bce958cc50468c53349a9d625e25e2ce12f5cda52ec9f1352b65f82fc2ed2f25d630264695356fc5ec6f22c50c62ac62e60b5976b3a6a4f95e6e85ac62af611ab68b696b4d45c42c49ead65a54305887496a315350c52041d2b39130ad2c43a563294bb0d3ada386b58be96d4d55b37d3b))
(k 6 9 0x578b191314d099135534dd2bc26cad05d47cb18ef63c534af334d318e05998a7a8314f50f5604a4ad605098a4d8558a33d41bcaf63c56cb5834cdd1eab3a6a0a1314598629462d618cbb294df))))))))
(br 177
(br 185
(br 118
(k 8 13 0xeb196176738979860d3af64599e0d533c3356d2cc2ea678b39860ba966688c117e17e619ce0a3645770d118e33d2f2a423e4394d2ea678bb96619e658a697513b344c328c2cc498549865f8d693b18616f30c614cf4bc47ce722c39c10ed19fe33e978dd0ff1b31a2cfaee196b79760618459962786197b3452f0bb1421d64285d9ce1ce2845d56d30c6e9fe0ba9ce354b31462fd1f25c1ec5fc2ed2f0a50cb3fca324c2144988b33cc73140a94bca317614e21ceb087176738d68810409425d8314a334428ca916f1465dc459661465dcc733c06eb3e5da5e19e146cfaee0d11673fc932ee6396f30d43)
(k 9 16 0xe710b10b5342fabca861fe2ea50d7d2d45056d33c1527384bca930c39c538979864685eca30c7946a199e6882b4b79866983049794d5ec59c978979825b4c30be96f30c678458a71fe25e19ebb897ae261af2a1830456467d7d30c58aee6984088d15a0e915a408c728418e2045c4beaf208b64cd3aba5099e186234b50c329c15a40867916588618beaf2654a542ccd17717e5fcb7846854a822ba504d30d330ccf1950ca9a26185f4c350d2f0bb8b1167504a91865b42e25f4c350cff0a517633c47cc70cb1a619e29c4c98eca8678d316731d4106699e5655d18519e1025f85d9426792f11616a2b4bf18ebe8639671427f9590ff65418ed199530a52986859ba0bf34c578a51960e94ec1d26c46895ebb85784b8bf2f66884b9ba979862fa1164ecbbaba0c15ec6557529a32ca717516d5f54105d57d17422c5990218e4996a2da534be8af344654b88b68d11ba1525188b1a6be97715d2e229a68ab26186685994e14d2ee519a2504116519865299e16a0b55d42bc7d3ac528ba8dd29c5dcd1074866aea758578bf2ee689860770d61ec578ba94e5982545496a11aae94128c14c5185794e5b4cb0bb8e92ea57986679fe17769cca864d775643a425c578eb2c44bc5898215e33e6085d8af3a5770e947cbaafa10250447cbcafa5742ecc30b31a66885997b2bcad0c78a9504c28549c130aca82bd775745f4d153453464d755b4e731425ebd9a70a698e30d0b0bda5eb880bf24c6198e85aee12f31c33cbb057a5e618344c5097b2a18e8fa162ce47cd32da49b660a098a50c15ecaa16458b316d34469b1e25e31c314d11a625e12f31d0b1ce18a42c6398629a69cd317b3459509791abc8ca9a71a55dd5d564d5))
(br 180
(k 9 16 0xbf0dd15a31425ccd3fc1ea4b8314af18f32c63d1f42c31e60a766f86e8bf45c47c8b8534dd15a1ad45c5799ac78c790b5dc63d530cd22eb59a623e0689eaa68a68ca9b36acdc9bab3869b261596b4bb8b89593d45fd6b334362ca9933229d85a88d14e668cb0b112a11a668d13d42f2668c126c50c3454d3748309b04d96d28ccd069314bf0a70cd45cd98a0aee14d19aca9b10dd2ce216c5a2e5058f0bb9eab59a6cf8c78f51752da234c508131e66a626785d49789792e628ad085ace284629ba0bf982286569ba3153b05f9962765799a2ea33456859c4b99662830a409966eb722ee4f419ad686985191a688a90a932258a9a1526b4588cf98b5f57516d1a61b45495a7a9862da2d632a97b0a25eb88d11310af16615e0af2fc4b916859be2ec2a642cdf15e15eb59a615e4985c5952825ac68996c785782bcc79066788b9be15a3789716b2b2618858cf89533c142b3986699ea09b12a5d8d119618a2b4bf1be1a231e6f92e32a61a766a863cdf1972ee63c4bcd997f37cb132cbd8d106b4c7b62b3b7a1ad6cc35a97af6ca81366f9022a45d1b318250c59c62cc999f4bd796b48f9671820af59c4aaee1b959c8995a2f258b6219f186d886895abf859d430d5afe63cb3b665ed755f4226c797517d2eab3ada18b2dabe8cb9a132a63d67534c508d2a618a34c68b1e1a24a85a8ba3629e8be8c319f152a684a95a589ea16727a0b145ca08d68d159d6d14d67cc9b1e2da2f65b58f1a256845dad12a12668b4231e65559354e7)
(br 160
(k 8 14 0x16d16d33c45cd316a3146a81527f8c7a1621661ace35612e9785199e12e0de67ace2da2e2b3b1e167534c78a6afa34cb13142fa2ce5b54d2e216d6b5753146884097118f5b4ad3b463c698c5354cb167067afa65cb88be9975e4c5014a2b5c159d7d2f28586f97f1672fd6d4ec32c618ad08d1ba32cb11752ce3445a99e2ce6a825ca30ad17d534b104bada6a8a696d1466798a12f2ce162ba99e167374c342c1aa146beace2fabb84a99e0c533d8f34cf517d06d2c44d9d2342ba82eada3162a4ba842d7d59c5f4162beb4e1522c42a4cb63d6d5341675f4bfa9a13674aba62816274898aea2faae98a4a8b6b2a32c22d7d15e2ec12e658ea1791b4548ba10225cb13143a45f4b10930ba478af34cad05d4c597f2bad698a2ee2c485afa2eab696a0932ba628d30cf97519f6a4b38d15b58f35430c2fe568bf8cf2a56d1712f25b42b57d1711a2ba8438cba2609b5f52f0d15d4970692ecc53b4e7)
(br 190
(br 115
(k 8 15 0x31e65419ea1b622fe534ba8898af45c5fdab2ba0c16ad7918b1be2ed2f18b30d171cd2ec898af45d8f12f1b764cd7af21677bcd7856b1eca8bcb3edc8d084bcbcb42cf8c5b1e14d2eac79d60e91a57f2da4d82fcad1954bc1fe56ace0bd9368b859c8737c68aea15a2d4e947c31e67d671591c134ad88e96142fc2bdb35fc32ab38d8b3e3a5795dc63cca812e369d22b5791a95d4a68366c297f37cd48408ad16ae08cf943316618615b95e5b12c4c50ad0c31a618b0a94bc5898662b622fe4bc8f84695e2ec2d4cf45c3625d42da4095a534b10ba2b6899be15e2d489825d2f2344a9a27a88f8d118615a548bf9820df19e549750bb14e33cc10df2b57b0c129a5d5a15fcc5875b1e18564c6dd8b0989d66cd8f33e59db905992e2ea75a3e5b46e46e56718b30a9791f5ec2fc564ba9d6bb98a18f29c5d85099e10e6fa8615a0c3196438bf37c25e5485495a6c42a5753145b4b526ced)
(k 9 15 0x6b4176978df4ec1364ecdf18e2f618a694c74bd1f13b5dc26c6152f17f0a6843b0a10e2c92e9796b2ee629967686089718f27647c7a9321525dca516b2c42b42944987691f1eabf9a24ba5e176166d691a0c724c63ca55dc2fc5d45997b25cb13142de5dc25c57b1e758a312f2ee2c4c750c25c2b5ad0b12fd6d3fc50c5a85a8a19824696d17535e62841936e08550991825348d14d5b4548c52c41365197e1ea0dd08f9be2bcc563cb134c29a578a316b35e5746bd8526c98b5acf97634467ca315ea18a90639666284ec4d8529525197e08f936628cd0cd29c5e4f5132574d35dc27633e5185d84695e3466149b5ec830c52fd2f33c19e9782a4af5dc29a5d5b917735612e5bd2f1bcc51ab2deb684b8d134a031ccf4bc6bd770b15bc830688cd1bacf92ea184d8a72ee25e25d172d6bd8bf96b17f5356d05485196f2b4668d15dcd33d4644176d799f0dd25d4305db4e0cfb62d78af1be1a24ba86b38bd85d8af6bc5faee1d26296d0608bf5b57f4ecc30a517623e2941362b4c98c994a5d51f1930b15d4d8b1e629be2ea2c4c711f34c5e447c2a434c81314df0c12d4cb031d2f0ad5bc9d8bf3746c4df06291e6983a5772bc1be25e37ca315e409966186189b14e28c29c2c48b1964d8d32bc518458348da204a131406f32c8f98a54834cc52341ba8f93b25447c37d3b29445c1864595d4ec6c4baa3e66843840906106ba8c796d304b50af0af18f28c6f05d1423342bcb117517545cbc946418509a60b896a33575254f533d0b))
(k 9 17 0x3b41ba5d8419466784c8ff1ce1ce102979da1cea699629a6681325d99e39c39cb315a6882764599637c39c244578a54bc39c68a9a25e4b9760ad29a7397719e599aa2761768b8ff11732669ccf067a9a2766a9a215a3541766a86595a345a706aacea69ceb68b894d0cb2eebd859d4d11706ab72ac9775ec5b57117b344f5025cd515abd8bd8ad3453b30c354668ed0204a13b5772f20ad32ac797739c5db1e2fccf8c7aea31ebf8baa3e1aa73a2e16237412a5d8cb3543b4c717914a3747699e978d19794ec09731c5fa2e2a61aa3358f33c67c1166a8b563ce7276b68408e7025d2f2eebd9ea2fe9d9864d85dcff06f8cb3fcf50991622ce29a5d85f946679ba11a32a5a865a9a19532cad39c5345d4b515a6188f821c5f9ce688bb15331c5dc7399e17e33ca10ad2ea6185ecad2da9d9da54866833cdd5c414a668dd5dc2ecd50d11ba3341da354cf1a2334b31d61da37c15e67a2e35449976c78668bb0b51762f25799e2f22bcd50cf37d3b06f8af33c15a5d85992e2f245c688952bcd539c564bc8b3ae25dc5d4e70d7ae2d5986a18534d88952f2678468ff0df1955d58f2da5a8658df2b45282766f84c96a678a699532c04b94a6551f264c713b23e5f8a682ce7aa9ac297732a32ab89866e816d15a4d8bf37c578b3976c78c794a2b22947386c4af19ec7828463cad39c9d9be1a13d42e29dab26191616a5e430cbc9ea0a53751f31c45c953542545285e4cf22c3547f8c794a5a867a2e29a3d42953b30ccd42c63c1622bc66b1e3d4cf0bb9593344c8534af17529a66b1e8b82858f31647c1591625999e42cdf0cf5e42ea284568b395ec7a2e2f263c9335414656cbaaee362b3856ab261826cad3625e409b2c45d825c56b1e564b39666f97909b1422b51713d254d539cd3)))))
(br 105
(br 183
(br 106
(k 8 15 0x2ee3d46682546f26a4d89a9860af63ca98c78c7a3e8b8b8af228e61ace17963d5b08d1935c437d351a7255590aead6322ac86f9790df2bc6f56b0af0a159d1763c54c64d472f22e2b58953d406f21c8b147574cb5a40cf2bc27aa4ad619a3694e13633cdf04d91329c2b4a49860de4d44f56b2bcc70cd08754cac971734565353d4634bd844b1e5e549135292988a39964583351f1472f65794945c5ac5ec9a95e5642bc9a9421964d5ab057ab2a4aba0f51712eaa48af5ac45c57a8e29245c578de2d62f6ac96929c4c99513518d5255d2559b0e914706e90e2bd8f2bab3856aea196b5a822f2057b5ac29790c35a430d6d51c575350ce86748d6b5952f22163366795318669d5d56573)
(k 9 15 0x47c9b0acb3a2b4ba8c88acb1e8f99a2d6a48ca89919a1ba2648d18a57845c62a2618f374375592d62b4b10c52bc2b4a09ea2e263cae8509625ac1561564ba3e16257a2e6681a4b99ba3d49942c565712e60d2be8e0ad628e4088d33469ca39730ceb029a8813745ec69ca3ae66286e8baa8e28e568cead64d42245dcad1d43748d0ad0ceafabd8bdad6234c52bc26a564dd1a72d66683a4ac88d304d58e91465d4cd69c3756b0b116b5ec5acbb917224ad5f5490acb3a314668a90beb3a564a39a719d5ac8d0d12641bc28eb38a32a6408d3ab214646851c69cc759cac8bb946be8898cd5acad08918a2a62fa5195aba9ea6185f4ae94230c6746748d2bc5c4285791ad0816745dd7d03492a204af45cae85888d03492a579532ba2fa5757329c1825d4ce94220451cbe8af5ccc31590b6aee2c57d0bdab22f6b591aa499a1863a44288b8df16257456438986081116619d211610a8b8953345acbe9591b4c31621a44a932186439422ce51cac96b0e92c466c574952d64c86398616b2254106fb3a50cb58850a12648d2bcdd08518a2d62e8ce8c52344a861975046986d88234bead6538468815e4cd061ab259c993d4cf0bf13614e26cb10a095d26c2ac58996628558990cb2c4ad18604a92e15a3f95608f2ac568cb22c564a4840af2196b59622921965584095a688b59866682826e93d11a4c8b1011e569865acae902668678b111a54858859ce9102ae8cd0bd90256820567234c52bcf3))
(br 207
(br 163
(k 8 15 0x2b422c3b9420d24a9772826784c94d2c41624a8d15ac6195e0a93265acaf19643857a266e8468439e62c415a4894d39c10233cdf0e729c66c58a2e2f66895e15215a5345357b39c39c39c6057b534a10bf2f669c534e76ac204234732f62f6c095e6198a0c7858a3e679160ad47cd118f16d2c41828f91a8b8348af30ccd02d64c819a4599ea69752844798614d1a2618992bc30c30cc50c3334689561be5484795a1860c30ad505672b2628a69a2739ea1692bc162578cd47c5d4c888bad2504ae96b2541793358f06f96b2f25086689a91e558ad3d421ccb22cd5)
(br 179
(k 9 15 0xe712611e8983f9622ac678df2047989316229a678534ab45c2d68b91a57823ce715e3cc2bc2a46f8a3174cf1621ce468cb21c5f409a90e25cb137ce70d3b02498498d9b4e5ed73039a9a2342faa684091abd80e624c815dcad2bcc33140a137cb10cf0cf5aca08b59be34414225454899282678a68932c5172bc1622e65697e2ba11621c3881b5171351dcdf604a105f5352b2ce8c7099344af30cdd0cb2e608b2ba2fca130c574951352d61426191712a488b5a26135264618932d62d65049502c44ab229aa2e579aa15610b2ac22ce75e42d65589933c23c1aa679423145486395a11a2b4638bb9525798619e2d6618628a91592b4e737c2ec578d517d10b63c25422cc539cb59561aa314cf0810ad37462986a082348f0951527396b344f502bd771776542bc67ae64085dcf517105899e3cc619025f48b5e42f6578508cb22c4aad619e30c30d590c35ad5d0cf0be881322ce95e1912bc1693225f4a1204cf63c1b46745b58f204ac85d4cf5f51f45c1023d4c309719630cab344cd)
(k 9 15 0x1265f43cc5e4cf1693363551717730d6d0bc8d163c2bc644b145c61815ea498614618f3346e99e5a5170519862bcd15dd590b99aa1125242c57b2e6678668952ac5f4b9981196798c08ae97d6740bf3757d1ea10266a9238265417c7306695e3a4895ccc30f518a2a4aea8233a5cc6a8f526430c2bccd08719a559a219a18a22ca48629ea14922ccd15219d524950cd1525799e0f526a32cb894922c578498cf254d50cb0a72bcf363c5a442c42c5e57733c58b022d2c78cd8b15242d2579aa8bad615942c2b45a4cd94126ce71b31321ba314df14d66c375411b33366f98a3445a4811162649b2b4e70cf24c2f66f826cdf33c2b233c8b5e422c933541ce3d5410ad2bc5b4992f285b1e136334c78d13cc33c4d8af04d99e588579261aa558f35ac618b586a81bab99aa1ba469421de23c1d4af2b44f4568a33d466c408398bf5ccc530c1426e85095e0679425784d92a2e6619aa1425e4f5264204564b5ae6668578a30a324c47c6195639cd15dd5b)))
(br 201
(k 9 15 0x8723e5dc2b66f8a09ea3358f062ad65781472bc24d1f374628524acaa659cc79472d6669628b85797d09b57443837d8f2922ce2643892a4684c84aab23a4691171be51c2a56b2c41d225489504af0a0ace31ea397321cdd18b02cc8128cb3aee31e1028f9492e64584a9172eeae8a38baaf610a4495e15e54c5e457ab2574b594e668c79670cd5e43145accd29c234509be264a09ea67823cc50c533c59c374a70b595d254992bc26c5795a0b147c2f2a39162bc22d6b08b5746899a79821c8989515e0a09322bd671be1022fabc899564ad3d463cbb81d23ad8f0df44c57ab651d7d0a0aeab6863d410ca97922ece91a2bd670162a99be4d9670beab27a8c788f44c344af2b456c2bd470af59c26d13574c539c2d2bc96b1475044f4ac82556b2baa3853b1e45caf0ae8a3a2e132b595ed7819ab3ae645c5ccc71912f6578668870952bd4705ed6b28e57aba67817951d692e65395d16945cb59de04a92651d4102ec59b22b38cd45c24ca3aba8f83d56713d2ce2e25ad1363c59cc8a6a1ce19e7a8bdb1eac862cb30b12bd4737cd5)
(k 9 15 0x3142ea508a90c52bc5f986a3856cc563c2ea628dd0a33344caee05f942628af14d39cb10991771462c51f062a8e578314669a2c79e61592d615a8fa2e2f245cb5b4e02b59145d590a49af28433ccd066a925d57d5ac29a8b8cead6b48c09495757713d0cf5d4604bc866b22a68c58d10df2ac5dc57a2e5e46a4bcad6ac9690739a2b9b1e36642c26cf31b313236633a2ace72166f8739a2c79971860df95e73cc305799130c739a2bbab60ad37c355171a232a61866af216233c2e6668dd1ea61b4e336ae867ae62b4b99866e8cd0ef354a10a163c6581be62986738678cd1a317933c6f9867a8df97d0e93747a817edf8a330c7395a1596147495d3543746a9622ba6695ea684f5811eab5a8e1aa16b3d46cc8b99a679130ad2e63346a831c31d7319a354628f5284cf1ce618a396b0458772266e8a39ea17d15a61962c088999636615a618f539cdf0c50bea2e574bb8d13345e4f547c19e26419ea6b7e7982bad79ce6fc37e6545655d5341ba6f866ababe99ecd8ca8d9862c7a98635473b7ea6a8e39e0d1535bf19b57577062a9a18a4684d4be89a9aace9ba1ce354ad14719e15a618b11aa66a2e19d5dcdf8679bf66c675af5acaf59d7b))))
(br 87
(br 117
(k 8 16 0x8309f0c64c84c92632a37cb128631420c6097318a468ad94a03149364d5b2ba50cb50a91352d456c5a8fa2fe6fd7b32e2f65757f14756cbba9a33ab785d56909756c51ccd9775347d05bd7532d7331429a65832c97977674196aca9a628c10a31624bcb52345341d23eab65b44694a15b29a2fd772b250c2b2ce9435bc50c5354713e468a398a6e98615b2e6a6846aba1825045886298627c13eae94326418aae9526e8608c525430ca50ae98a1166e96a79851cf502a54d3d4d10ada9a2261865754d32abd830d69040ad22eaadaf628eae8fa2b65742056d2d42d42d5471471475ed2f1770a6b2abdab214716a5ed135748d314e7)
(br 183
(br 185
(k 7 15 0xb38a535a3366fcaea6a1915b4bd8575ad0d6aba59dbf0adb7e0a350d6730c33ad59b1326cd8a0aea7f8375352f62f2a196d3cc2b6748ae8cd33cdfa16be832a7f830c67b2ebeace978335915e4a08b50cd5d4cf1ba1ba68828cb399e6582ed5b2ce5d4ff16726a6a810266af279b1e1aa0ef6b4cd2fa374b6a8e2164d4bc8d106199a344beaf619e19edfaba0469aaca95d135344574dd32d59)
(br 205
(k 9 16 0x2ce378469066796b22e0d219a3d86791a2ce529fe1915645f8cb15d3550b0ac8e9152d2846868946574234344a317e6e8b3b569a8c89671752fe62dcf0dd18c5aafa674564cd0cd5740de6a8bf19a56a160ff33459cce8b3afa57474a6acb8c09751916756d1522ea1671bc4389732cc570c17d45d6717f1bd564675673fc4f56b1912b22d69e9670d12ac4b84d59d2fdd35ecc30348d511a6786793229443859ccf3fc85831c31cd52ac1aa5987dcd79676f57b33c8308319e19e5889a9aa42ccb0cf0690812345255d1622f2574ff5ec37458a6a1fe18a574a499e22e19e628ff2ad6d0a48810c5574cf1be85946c986f84d8588dd2a432cc50dd2ba29466866962bd86e91a7f86e8688b5196628a930c30c63d6d15d15d32cc53542d60cb6555914a6a80cb23481314df19a85a261022b2574cb04a8b30de6a84a9ba2fa2fab38a4844d6b6755d23459ca91672f233aae98abd8748574ac9662f64a8ae9166a86555915b204b595d3350b0c515d102668548e2aba6e8d55b416d5fcd511a07908b21c6449531eb384597d2ba749590c328cdd4d4f3)
(k 9 16 0x1aa6199d56430c63c468caab26a95a0d537d3d06f917186345590f30c359c565934d4a19ba2b230c564ce91a344cd11708d5e4a3ada07a99d30c858f3326ac85ec519861865faee0f36758f56c226226b58898c50c5334ab1660cd20c37cab234a19fe2b251cbb96b0ff0cab3a6896b3145acb519515a304cd17b116314b5943374c314316d19d30cdf42c2345ed952d6286619e610663cb691a5a82356731430c419622b25749e8b56bc33a469c5374214cd05198a14664c7110a50cab0ae99a2545a982678bb82cc6acc35ecb68ef51c62cc997b56413d674ac8b16f4dc98f5acd55a45ac33abd8689bb5acba8cb8cf9755ac6fcb5af6e19861fe25ebd862ad617b37cb5a16898bd96b17b135374bf0c52dae19753cc07f9be5892f59c6ecbd9af30c67d6b50c5ad930df1e61861826799622e37c68b1e18230c58863cc53a4dd03742cc8d63ca4982292ba8589d25a8524c30529ba7995a17515a618ba96733c2d4374ad234589eade818a334b31ec5dc3625d54722e18a9792e35ea1859d4325e418b397528e0f56c46459d2f6df9170b398a97b86618aea161bf59c6fdaf16735e25cc31352165ed5d3cc5ec314ef2da42cbf6ad7d0d51ba1a23748916716d30cb50b6ace658b686598a42c6ab262161673756d3cd41)))
(br 111
(k 9 15 0x62ab6bf96722e1feb58458a535427659c8139c08b56d8f42d1301de2a4ab26ab599b5fc9d8548b58a307d1623985f8dd14d2c48b31456d3551c16b1027a8beb3a2a56d09708d16d534b11b32fc25cdd3143725a8a68dd08d674b6b222d60ce9166e8b56cc5f8a35f53559cc30d50e630c33c1aa688a92ac22e618204b11aa55976b3a860b6b365f4e73361de558b6906ad89aaeac785896b65c56d3b0cd98a5a428d5b5fca18748ab16219e51a8e19e1b3314e71aa2b23fc739476443fc28cc50c52a5410cf5ac1662ac51a6a16619e5191f5b42ad4366d6764c31edf86e87f8cf0cea2ed99475343759559c4f4234ad06191a6e8d99471a2a689e8dd50d591671b345c29a8982fc73a9a61b7e09a9ba5d4c315a64d47073a26c7ab6186302ae82ccc98a3315591591bd5fd3b1952266a8ad30cba94d314e706b16628c899ea19e9d8234cf1aace91f59c3542fe74858ace292ac8a3aea61874b2621689ad619e2c46f4374cf59c19e6eab204199e55867986b5a86cd88b86ea8666c5fd3b1a1286378ac95b6cc29a588c31ce408a195b3fc4ec89b1e14614629a314b130d471ad29a197534c519b07539c618a39aa5693d5d428e40a9a62828ea698a3a8629620a31626291a2d628ea69ea15d234dd14737e2d61de618b12862f9aa22614d59ca3b862d6a1b2e11327c3548d147176276899ce0de6195adead22b2186a387394d56c146558469ce47d670dd17e18a518baa268b82d5751750e759cc565428c322a6b7e286315591b33360d1372a6b7eb38a696715b67595784604c9aba1bd0cf66cdface1bd2ea618b351d6b5f57b)
(br 189
(br 174
(k 8 12 0x898c0ace1fec98c99e60c53a4565932ce678d5a9a14d314e70d0b3a604799135fc1af4f59d5dccf8c990b1665fd495ac342a68618ff0a698a679796741e62cc535bf3145a9ce08d0de3aaac99e4d4d559c39c604bc861581534c30c099e39d9351d9b0609c50f3674cd9771e66283fd9d3754d59c59cd502cda16753b0b319f3cc15a518bf5345fccd0d5afe6a86686099e2ee798d509539d9351c0d0a7adeb3ab5ad22e259c59d3519d66cbe9590f3061b567fa9a5fd73)
(br 181
(k 8 11 0x9a89e96d5247158133ad496d16d3d4a684f58f30aac87a8cf9ba2b4374d1525bd1a93456d18f1a2bc95905e4cd6754906ea922fe9ab02f08524cf0cf1aaa68ad020d492da6799a292ca83a442cd5524c7a7aba86e81f4cf19aba94d07ab7a6a4182679bf6e4c0ace1ba37e264cf1355342cca69a217766c4bd9d33ea4bc2be867d491590c3374beb7a0678f3524cd149374674d578463cc0a9ad285888d19a5d45d4a699e33a6a8ce9a21525c45687ab0a1526e8d16f569)
(br 139
(k 8 13 0x1ce19a08d334234dd645591bf66c2fc798cd046b22aca8e19e3345a8669a218634547193159162a19ba0c351cd55a43544b9ba2fc6895628c6bc156a699d2ea7a9860c34d4e70a18a1b3a558830f528ccf07a8d15345687986559d534dd08d29a29aa199ac88a68678619a27a85d87f11a668d55a40f533cab0cf0971066e8979a21ba5f8a699a61861a2629a344a30dd3cd7d59c64cac99519365cce8df9c11bf59c3446aaf228ec991f17732aceb221aa19d3cc39d136458f0898d1314678619ba3341e6c7b3a1cec99755f55b)
(k 9 15 0xad08144c5dcc695632217f66c38a7aafa9a8a92da6340a9645ab5f54d59c50cbf8c55642cec8ab629a3d46e8ad5a4c30beace6ac6840cd205c10b36ad9153418aac94d19159d7f081176286558628f530d693fc2b256d912e23222fd691695b4d514d026543374a6ab20995f428cdd1735356714d0c8ab26ea5e678628b69aa0ef564b68cb33a33a25e6a99e3148d07f92f07539cd10e09022866899e28e59c51cd13541de1f4ceae65282fc5659b6fc1a2d08598a31a239c798d599d30d9b59c345733154d00f24091a294c519614a688b38c28d156430aa695931ab9868ad26a95a0b9a9a2ce5b59b16d2b6c794920431e66d49564a38558c30c3294d117319173d71335790ff0ff344614bc8d50c515aa688f8c5374644bc99aa3830c668c506b597314534d55cc5ccdd1733452f0deb3629ab9afe1a239e534baae6c78534c527a32c1026295a15a2e66a9860cf29c204c305f9867799a18b30c629ba29a334568dd3454756414d39ccd98a173314cf0dd1963cc5f46288d33c7396a29a1466e815a598ab314e70bb0cd2cc899fe688468569a26a8ba8322b9a9a674dd14d0d12b45d5731751a2cd85994d1856ec68afa6285989915a0458b1314e7041ae66ea9a0b26a91a29a2b4534cf11a4f4a930d67063cb53cc6ac5fd9d30c354e718f1ce898df9771bf0c539d4d21663d7d06fc73a9a18aba9862d5b91970c351dc317f29ad28cead232e29adf99f31e23e3446cd755fd7356d95))))
(k 7 14 0x67afecd9770598a31267f82cd9b33c79ace16711316d3149a90b66c5b5ac24c2c46a93527c798a18408b14d4cf20c4bc1ba5acbcab2bb8bbaba5fc374e9997197504574cb9aa0f55b45b4c526a1a2a199eb38678cd97937e1baa096b67c778be96b5748bab6558598cf344ae94166c5e4b10bf96766c9f1aa2f218d2ba67867926b3859cab355771e62f20d12ad434bc4bd0b0559754d45d4c51de25e8596d5ad73)))))
(br 96
(br 185
(k 8 16 0x2a615d2848b12a668b533c08733ccd3b447cf30ed0ef0ef234cd30c6e8bc91f34426a2f261a8e1863152f0c333c2a4599fe6586592f0cf42c3fc9790b2eac789a90b5641a22ce5d4ed085adeaeafa5c45fc30cba9a21856e49a9bf34676859c8fb4e5fd5d0d19da14933c618d1334baaf2acaf65d87486e8ed59c34476ab22c45dcba8baad60c53b5592941ba7f8a19da9783149f2161ba97a261e642c2952f0ad9673b4d186fd67574bc9febd8b383b5594bcc30ac885a26558ac8ff3cc4c8cf1aa1ba4d4c30c325e7685f4d12f23b42b46898652ade63828ccd06199a3749f050ab23fc4f99a19ab78dd30c8d07f93e4980feac9fe4c8334c329430c335792c431c3755905f98a898234ae96ad697508d13e669e61792ba10e5f98a7382f2ba97e1865d44f99a28e89824c7f13e2eab7aa61662fe17b32d85234234528518ff3261fc933143fc738c350d593b4eb)
(br 205
(k 9 15 0x3342f6668a51313b4cf1863442342ba7682ea162f23b4ae98a2d45499e374a115d0439fe768459862f609b22cc50c32d4cf0872cc3b467935344cb079ace18a19679ade1492acb3a8612647c3b4589962861dab3946c9824ccf1432a633d532ee106b792f64cab0ed0a13746a93212626aa993e4d862827ccb1812acdd1621366a89344c33c2f6a48ba9132ceb69aa2b42ac499da0d1524a329410b5bcdd02d5352f60b31a45293642d6f17b286cfa926198e16d51c30c4d48b10b32d6704da26b5830cbfb86ad8358e92b62ce216b5a26418c796750c3fc588b6aa608922c4d47708732cc30cb10e1da4c865962292528d518689ade1595ac5fc748569627f8d997f1672c42766e8a515a7498617530c8318f2fe5993b19611a13259ade7f8d522e09f162658a542c5fce716f30d131670c3136aca86bd859c4395314326c39c4d906558a99960359aaac8ff069136749660cb5bc13e65a164ec32c3b5495ac27c41ab689b266f8be95d2a6186b7857461adeac8614ed5d42b627aae9da548a39772de2a651c32d6f564294498499cead85fced0bf39c5fc93574c516f17f2eaa38ce8c3326186baab62ea51cbf843ade2de61aa6b6830a7697951c17f2355930c51c5fcc327639d5d5eceb)
(k 9 16 0x12f15d5dcac97f0ff56c186ad876ace2b630c56cd12baa48b39960ff19e27a61a9259d6b1493fc768a119630c67ad633a45d5b0cb1da33c574c359cc70b39da2ceb595d4ec30ce75ec156bb8f316205598a518b533c3cd2f0a319e8587687f99625e3264194333c4bc19a518b3286bb9560b5286678335172ad0b2842a425e458d11bc3449708bace56d8130c1da30cbb055af63bc3bc4b9865b4cd0c31a21426e84696d3b4cb0c30cd50c3345f9462d4cf07515a1866e8ed19e25e344a516263a92b78688a18a3af67686593b5745ec2355d0c52ba76ade14313b2355930c2fc234a1ab27387f85f9773cc5fcc305898a73851cbf1dec7ab6758bf9470e72922ceae839cc356c45d9d0e927a44ca4ad6bd81ba9a8d159cacb3e2765ec276b3ad62f6cb98f50c2cea1885a261ad60444c5ed3d5249a9862ce58ade0619d22fc89ade50c30d6b1432b6286a4885acec7842d1308730ccb0bfa92588ad8898c35fc30c162bcb3eb3a761d244c50d5917b26ab38ad9672c4e76f42d6a48ad0bd986286739da0e75fc6798aba9be16b1862ac254cf162668589ba39c564b59aa05a98f28ccf1863746a85da3e1860ab314cf0c319e68996b7844c27c2a45ad71174499fe6e84d99e2c41426e986354c702ea589667f84ecad98f2d62c4ff13b35459cad8c795b64cbd9ce8984f90b19e2766a89d9622de63d5326c1ba6582c57b16a9d8a39aa39cc337c3345a85a9620cd3cc9f08d0acaba2a65e4930df2c4c539c2342cca196a334c33ad69)))
(br 186
(br 117
(k 8 14 0xbeab60b13bcb699a07d2c40b52c573334a68a6926628cb152604c506ad79314a10c55cc9e82fa32cc52a45f4b98a686fafa314f52c4508fa1495f49a96d0ad95332ca4a7a5a85081627a8cb25c344408ff5ccc5081292b68b7a866681dea499a529861864f4534534589961965056d3145b4294d10a550c6286296a30ccd3cc1661523e9960a92fc2b65497b26a6596a17f2a66f9952d25cc5357906b57f5b4c9a8226a1f57d31418a2f23a9520b33144f8fa254204b5344e702e668a8e2e25098a05489f2fd4714726a65d9b1b35dc3365fcb9977314c356c5cd43066ae623ead9772feb683449aab25b56f17f2de63c525791812e66458b05fcbb98a7384bca3b36c09ab2e618a24d8f6cc17e1b366cc539c315732a42a45bcc798a9a94354ced)
(br 111
(k 9 15 0xad823e8bafa1b35f59559c30c354bcb22a396b0d99ce35a7a8a396b354c7ad20b13d4528a195a17c50c9b02c4e751c32ca3b7226ace94930d9b051cd51ce598be90b44c33a73839d47644a49860c351c67461ace186a1b362a8b385a8c50c551cb5afa2942a64d4c50ff043b369a96a63cb58a494ab6810e8f8589ce5256d3542046294105da2e5884396244ca1859aa6628a1976344e70739522a640a160a559cb59492b610e42d5328e6a95a21628e678d54f414632e89ace28eac88989b56ca99dac98a488585a8ed1aa2948359c3364f8e70b3a2e42c739aa8981ce9a84d4e7314162629ea18a42ccb59cc301674d4e7314c30c08589ea618832a433651b26a3842ca316b44c4d422c9ab363364d54730c6cccd96b5a55b061ab231eb588fad231e3d4cdacea1b3e2b663c26c89aa6226be85f49730c35435489aa626abe8658c542c21654cb599661b860ed30c2b50b2fc15aa98ed2fa5adaf0e19535b432ced5041aa30cce8cb4d447c6598a0ceafe6295a18a146196618c54d4ed0519fe3b4618d514933c32c438619361aa30d1354d6d02d4a332d0b66d6f)
(k 9 14 0x768628ff21665865859c629961a2bc9da618a485ccc365c54d432162fa294589de668be85d04295215350c9a942344ed12a2925282c4859fe294a487696d5cc2041f4a9076a6a5094930cb514916d5cccd07117350c688b119a2fa6296d3d4cf061aee34656d5915b0c329abbb221ce3b4ca8568f530cbcace097af26287a99e19e5c4cd0ff3446aad22ce5fc322b38cfab2bc9a734619f4bc39c7f867a5e75cd3aceca8a69951dac7ae619e3345dcf52d232d6b0c317d15a3350b0ed0cd42d7310b314778e19771935056d0cf2d6a1ade5d89a8b686ab424d55333cbb889b2e22628d0b0f34d59b09a9e6336a99433b426a4d85a8f52a48584089a942c898618659c42c30d3554daf0bbb2e3bc3d49a98619a85833cf52d6a1afa1ea32d410689fe14ac686790b5f435a628d1186669352da2da4d4a19dab9866da332a5e434456cd51773b4cb1b9085b361e65f485867966bba92b58bc866d490cb35461ad65084bcad98625e33c619a23362b6bea2e2b2bc838e16d9b19b20ccf1775a56b3d459c2ac9796950d1f17f0ff59c0cf5e47facecd8bca162ced386181a262a9a14a6a8cd5e45e4b4862a9a1aab3866986ca8628acaf230ced4bd735ec54c8b8858adafa59c334354f51362fa7f906eb8ef54c32cd126a5c456d7d2d6558858ef26a59cbe867ad6d783d4bc99e1266a87a8d53443d56b5a442c314769963d54115b2a6156b389b54c505672d647ca4ada177524b391f5ec54cb397950c1fe7691709b5ad3516f2b62f2b3867ad635a66a16cd89a8cdafa0cf25e68ab225e42c654ff5e4a0833d9b1673fc979da2ce13559ccf5ad7364cc7)))
(br 69
(br 213
(k 9 13 0xeed39ea618ef0b506f3d4cf0cf3142163d4dd42c7a8a91495b4cf0f53159b06f19e66cd100ccff1531bd9b1a725e66c71071314568de619960ed30c778be92f28e08776d5333c2cc214cf3cd7301c4c351ca9867a5e19e3350b0dd3fc3fc859320c35b44d8c53b4bf07f93b44c2ce67a8612f276b38b397f25e4b98621633c3d425d4930d6f1672265bcbf0978748ad59cc339c2de17d34eb7986858ca8d11da0973b4c32de97ae65d8cd8c3062a5eb984f8cf1433fc33cf31af33613e1ea979355ccc30eb9fe1351fca190b66c66db364d6707fb3645d5b0f311317d30d731af3fc6bd171712fc8b8cf1e6be941044d7d42d7369c15d64cff17330c64c9b66c30c5f57333697ade1a10d7a8661ade0cf336b78bf13e4bc9b54cc70c50c531c2344f99a19a099574a996a162629961694bcad8a98e93424bcbeade0992d44bcc514d37466a8e6183a4c329a528ad8a18c8996286638bf37404292ebd91a2b677943334ff0bf2da5cc374548d118a3355d13d56c56cb78a9ae642832d1325e2da5f93217e5ccbf92f534ed05fc979ea6585497e11a2ba56ca99965a8c78c79472fe5f8a994d4bcc539ceb)
(br 117
(k 7 8 0x2fcbc98b0b4a76bf85a8ed16230d5b44d532cc588a98d12d456cc70f315939cc564ced29a5a4ae839d8f56c32e9d8a6ab661832cb115d2d430cdd12f315475ec32cdd2c45247a9860cb3cc3a4c32d430c9798a6c4cb31e21ca98a4986768798c32956f)
(br 183
(k 8 13 0x6747499e15a5f8c51a52266a8c98d518a2fd9b0638cf2d415a6199b056afa6885a8a5186679da33e0ad6bcceab22162e29a84d43b9862d57d3a4dd52418e174dd1131463142b4409ba618b38b398a0e25f42e96a67826a7f90a33c5a4cdb3a2b4b107116725e67838986688618598c31bc2c48993d5ac9a85db1e6a9ea09b1fe638b30ff1565d8d10ff2fc79a3e0c526c7a851b3a6e828d9d314c30438379866796a06f28c204bf2b43d46e8be98a5ad130c50ad06f3149a98658815251913234336589ea0cd9ba589860cf28c6196a0bf28c374b12b4ff04d4b68e25a84390a34462844c61af65b4ad3b426c619aa3cccb)
(k 9 14 0x7f91f1ce3d4a1876859ced167355794ec3557114363c5e56d0cb0d13d4c7a9a0e730d5b0d10979ce618588e732c6e8548b11ba2d45299e18a374e95f433c33cdd17f25e3d4d519647c30ce731eb485252f14159cbf859d9f09a90b59cff1365fd9b2862d625c28d9b16723e85819eb397d3d43d57f2ad5b1af336a98b392f0f31fe4bd6b0b117919b0ab33d6b59c45d5b3d43cc2d476a5ea485654347d7b31c44ca194d0b3186a389d94d1a132ace88593b44c15adfa86b38534ce98644cc7ab608fab251db91ce47c7aace5686296714a50c569d21d244d6b0e71913d456d8f5357d0b122611a674c313d14d15258873a267a89d90b0c318f674a69ce33cc51672762b64ed8f09d986a39aab483d44d9660df966bfa760b159c7a8e72924ec3726593b14d39d4730c5641869dacea1b3603157f5657d0739d228c5894156ca996b0ed1ba2c45286e95235485ace056a76bf9531b3216262a9ace1962cc5889d9aaa3b220870cb3fc9d9460f515a32d6718a354b11b317b5fd5905f4c533ce966d93063d5b15951c64428c65b36b3874ad6c98b594768c1b339ca4afe1769d8ad84d45495666cf51626cc4d4bb314768ad39c42ce197b4ed670568c532c2c46283695a7385f5352f69da8e61847cc7ab22b2bc96d2d21794ec6cc9dafa276b5867b3619e2ed8f59d431490e763c63d7b2fe4ec35e7f90b0c5196738738a918a42cc359d1367cdf))))
(k 8 14 0x186a68bc830ce753445c12e8b9865757d15d0e736676ae6b38d987f8bb8975f4c32e6ad84c86e8a10b33d45cc7a98a678264cf0a95042b4ed32c216ae94122e3b42945ccff1ecbb01b4c51da67826cf511a42cdd0778f55f43b8a48f50ef282b99061024b97661ade0f31fe5e43fc799da5dc284c359c3ccbb917117644b9ab60a5374c31da45d7d15d15330daf0a99325f87aa821e644c30c186b6af2a9826513186aeb361da3961ea618f30f366c8592f5f43b5535cd6f17d17d3b43a5411770d55046cca09773b5670569da45ca08979b366d5304f8ad3fc628b399e2ce7686799a2266aabac998e0335912eea98a38c8adeb98b7866a9ab68468a518a13e3a4a699aad98617e14a534cd143284534528c731411f2fcdd18a2ec61952768a697d1de18ab68a914a0cb314ed504eb))))))))))
(br 159
(br 111
(br 180
(br 105
(br 115
(k 7 13 0xa39c22a415a2b2534b110ea2810ead98b2c6a29b617216257857a9ab398a1452c463cd98bda8e9e816266c9b514147514b13848b02bd472cd6704d9470912b5452626d9aa2cc6091a324305590c10f26a84e95921c614c597b31410e608ad1022a464aea062ac6c799b3166d82a53d2d43045a9f28e843850a7a15251ccdace152314152da9471d41d4ad36c1b351d5908d4f41723a9b621c9d08d2d4f5)
(k 9 14 0x145334f923a29a33a8e99232215ed98ac8f566c2842e4f50ba9716cc6cca155c8b0c7a8a3d4f935418c3359b2ce2baad8ad94519ab583d56d27a2d466b667088886aab229ac096d16527a98865a3a15a23a5a82c5310ad63c8884395e6a8a29ba386b29111ac5941aca129c2855b1590a15158f09b32c35488863c81594204cb21c5bc1ad8f1b32baad95e66ad62ea2d6a293d1ba36632c28d1f47433a50911355472ac07315d594589720ea0875045894229a0ea1025095ab2936a2863cabaea31e51d952c48fa9a2b6262d996359447cc7866d1f04094258d8f2c461cb798f0d9ad6ad963595453341714f4cd19b2d6ae8aea62136b68adac630e15d2159b0a38a68ea2b4a163d4535413a6a8c5179334708cd878d651856cd6b0d999b65c70b1631e30a5ad6558c8505bc65d5726d9b47d1d09113a0852e408551cb92742e48e95203493a5098a4386a8a90ad152628569472e4172a385c95a4e8ea0576d456826d8f594a387794714618a538a921ccd3d4db1e30acb36cb828465b5e30af19895ac5ecab86fd7b74cad8474a293174d6b13d08119a8eb1e578a295922208131e8e9952da13a335590dc99d5ac6aa8a57b8616d57cadb4631228aa68a712e669590cd1028eaae19a74c50b3a3425646fcdb47c2eaa6a222b218a5d54d27a2d46a95e12e0cd55d1d0815158f62c10e538ab16a3021815ad45181534a1165444081335590c596236d1d0a714270aae165334ac8674815145a91d15919a6295e27a16d55d1d0a115ea2819a8e92e5158b312c7b662ae5ac6e855cdbad662def15718114d32aab9656cc32a29ada965262b58b5a8ad790e16a3342c464a3e18a88957066b6632ea2850982b2bae322222c586291d1ba27a5a8ab9793359711168d5f04746c54525cb11920a125cdb0a135419aa28ba8cd474810d56258f58d0b))
(br 161
(k 8 11 0x564565450a28ad2c65c9b614536c9b09895e2e429a6a92e20d63302af9465ec40956b28ab8b8acaba99a6486d8508aca8a36c15ea6ace7398a085aae17118127cc95941d62ecc939d3d2d435636c8f8bb0db0ad2758316a739ea0302a29626695f56442cc905599a19aa28f55ac5941024e8d1182ac8c939c314a29915bc6356b3120cd91666af619ac1aca1af594758b2992336518594c10a1334548b52ad810c918217b3054518a1593149b39c2c4f53fcdd)
(br 177
(k 9 18 0xcb324504a104b9ea9b8b297e192384629891f210a6685f9421ea3154163c3345094d14112e5c4f557c6ea3e314514a71820c514d3855927af18a10a2a623d8f90c91825ec2ec5995a38414d2b567314685b5102c1863d1d0b335417e8e8c7a9a628b562428a56c314c15b41828eb126d86d8b384d98a167474b6966c18384b315226c988db0b31b6284c529c28a6e8b395a306b688eb120ba59c508c910236cc52edb306c4d196d0b36458f31653863caca3a3e4534a12ec284284c11793e5830539833d4db57ce70bb0708c5284c4b06b582b4e716a0c118a33565374059ca96ccbf39c5885681a4c562439c694c52a4db0bf33418a6d8739666a820459b665acb50e716d36cc10d532a182b29853251d0ac8c8b661413147082ecad39da105d97ec7afe17eb5a8a9d8568c911d2d4234f51ba3341ba5888e8cd28a5348d08d3257b2da1ce30a8e8c7aea5145d4cd025cdb39c589ea0bb5145996a5488e94108ea6e1965a8659ba3065196229a648ac850aea1962ed6705d90e25c539b67398a1ea1cea286499a2d4e10dd0b5475893fc2d41c25a8c79650972d4c90ff2ca6ea7a06692e1ce988af1312853d2da6a8bf96b0cd5d45d5710dd1833146d8c96c4274988b535409d59cc51712d5890c489739c2fcb119231c12e738bf36c5a9828e84e8dd0e73541025f99aa68314588db2fc594d506d97e15e6aaea31e6e85a8c51856c46c58b39c62cc8a9a1ba179594508cb2fd6b5150b)
(br 193
(k 9 19 0x5b4af16728e0c91b68f9797bd1d0ab2da42c2f26ac8f936f799a0d526c6d9ea0778bb354af1752da594cd1471af59459ce74740bb6bcdb3d5b30dd031ccd5e5751856acb28738db3d43246589b11d2acb511d1ea5d9fe14236c29a2f2ba99a27a5a9922be23ab684e8ea1527a9ce7585955916d4ec1ce6a81ce6a93a708739d61ce7fa9a0c117e3a825cdb03c95e3fd671621b615eb397e628304e735428e7385c460965162628d52fd3b0bf2d51d039cc12ca3a87096a0b50e1284b29361472b27395e6aa7a0a688551c568ac9472744f4b539cba85aa827a85a8ff14d15d14232c8fb865583fd7b3569b99a59861cbf1ce30ea68314db1fe5686d89b2225942ac314db4ec39cbb35436659d1d3162eab6855a8e1663665b55f4f41ea6e8708ff4f55b0b68dd4ec3251d13d3ac6249e9feae96a302142d582b25e4565854ecca96d1ab3855d35428e9d8bf4ecb3276b39aa0bf30e9d98a1b359c2fc648b3a8e9db5618a28e9d95e0bf28e9d9961922fd81061d6731455a3e3e51d1ab3022d4384ac9ab3553d05a8c53fc27ca69d61d6ac9ba0e70b36cd472b636c36cad1de7a93a0d51850e731439cb29aaacaba3aa62cc0a7a1aa1d69eada0d50dd3147106a8ae98a738ae99630a9db862da574b50db2b2b281d49d8ab2cc314db1f25f83a8f95d51d3043d45948fa3a2221ba8f8f52caac9810daa223d4b2b6630247d6d05fa3ec58bda7616d3165fdc31472fdab04f89b3243255f1472fceb334730bf28e1d66d8ff06918161c3849b9562fccd0c51654dc3849d855a8e5f81c24e8ba99a559928e81feb299a62d3d0648ff574475472d42b2c58509d60c2992ae864aca9d89d98a02ad5d42c54ace15227cc398a2ba5358b3fcdd0535373fc4dcdb3d4a3)
(k 9 16 0xb694721c9b88e8cd276314c90a2a7670861c6e8e14ec6293e11d4ec51ccd31e558c78dd18f316648870dd23a9da1619226e8e8f518a28e5a828ebdb3a142c38ac98a62cdd3fc5ac5085156b2d41aa4455f2ac0af9366a942136284af8d52fcdb05fb561aa3d4354cd1451423d40f65f99a4db8e06f354af1d6a38bd8bda8e22c6acb695957c7543566d95957d8b1312b208b2fd1d1475144c43d429a5f9593148b3ac17b51cbf2bc36cacb16cd83842ba708caaf6a39aa508c399b1452b25b57b1591b6c5b7e0ac8a2a8e57b3618a4745aabeb39ce0cdabe62c2c57b39c5085596a0a3ada6243d48e8dfa8abd9ce2ac2aca296a1472d55f59c2be9b99a7f8284284bf36c09b2d42bd7b51c2fc6db1e28eb586d8cd16aaf9aa38433436d4102c4b3a8e8e85d9b65fa7613d26e284e11b67f863cd50a13349d86a94e19a2765ec2fc9db1e6aa8e27a5a9560ad36c4e8688b394709dafe162b3ab22da2b4b397e36cc5514514b514505f8e12f6a282fd455b54735457c355470d54ecaba8e63cc58a3abe356b38bb2fc62cbf96736c59c234bd982aca3a11d1c21c2a29aa2a45c86a95a2be0854748d304354709ea1763fc63c6c57b51c51ce114759cb54f4e76ccb3)))))
(br 155
(k 9 13 0x4744f47fac60a54742be8e9aaac86d82cd1d3fcacaca1fe60d5f17f31418aacb0a3065a8644b517f565654742c4f50dd14a13e36660cab2d47fa7a535810e70eb142af84d9fe09f3b4c51a614d3d49e857d631fe768b195f2ae2d464a3a54836c759da474558af88eab24f85991d3fcc15d40a75ac385832cc2d49b0c096b10a3556b63457cb534c0d6b58afb16598a30e117b57c51b0655860cb2a925642caafa7a183594f50b2ac62ae57cd30d998e58d8360460cb18534f52a4778af96b34c3666995f0ef60cb1acac68699a72be2be34c284c52d6b1863b06ba9b61971835eca323a51851aea2bcb2ac622c4184b8a318d18ac19b610628cab02353d29a52846aca2a4234c50c55d4584b52ccff3343846482ac62ced1aa5987098d34cb1ad609b47462cd30429a6708eb03555f5943b46ab4eb18ab83555734cb183245095f31ab1aca669b615957cbf8d31571bf70d8b15968c62c16636c4589b7ec6a47598d2b62d4bb69c2edab58c5659339c2be5987396515238464cc50b3334314db58c594a33fd5d)
(br 160
(k 9 14 0x31c2e431cff1633aced18f33a47c7694a1633b4ad14d2da0a33b563314324325630ff16d57c2a439cc558ced11d13634cd52d41da628c1abe2ce699ea0eb61442cc29462ce549651630c73fc6e84886dac62cceb0b19b651c9d86e9fe5198a0ad0ad0a361cc91671c2146748b38e961d852141927582453b36c1924ec7fb0e518c731439d75474244ba8708489752b46490a2762c62c2599ce13b28cb1942628b68ff07097e5984ed9318b0b6b0a9db061feba9461465d5632a4ed02ac9db0658c6982764d89db16276b6b061726996336c910db2c6639aa1653fc6998b2761dab18b197e28e1465b4c902fcb35b4709aa3ac628874744885f9722767086953b2da519dac18474ed19239c4c4d50ed58c39cff5d43146e8e13a4b55740e15ac18a7f873b16b3832a1aacc9c216a30e7398a0b531439d9d5d5671671871b15fcc5595b3059db31c325cdb1b30b3b66738ab2c459cbf5b4b30ad9460ae9656c4c53a4315750589fe2ac1567f99b28c18a7f85599685ace12e14a214ab0a12a40da21c3992e6285589715d26c2aca9142599b61461fe39c518549b6b6906c98748589ce0b3adad996b21c39d8f16b08108131e5898a3750b05b4ba9f22ac87162179644675673542da589cea3823e594508b91cc2e4519360a326c87314264448a108521c56cb3965244142574912e4d509d18f28c5341aa5d56d167534912e4f536cd30768b6b6616d69cbb1b356ce7193197322ba85f8975fc644ba9ce0c53d46586295b39d6d63c1c269d790bb0b363d6d4ec18a6d96d1a65d56b1751755b4c8862b1e3227084b8e91461426d8cb65cff0c8aca2f29d85a85f9ba7383626eb225d58f0b6b262eacb8b6b1e5e463d8b3150b58d45)
(br 175
(br 174
(k 8 13 0x6a9b618a3858b30a46975062b16d28d539c1cec58ff1365587386aab262ca109b167444b58ed3858b0e74c459d1d1d6356444ff2d43545b4c08558b362c1aa3b58b3025a9c22ca39c6c4c09ab62d1d0e185fb564d99a1921ab604b509116a739653fc3b462d111652fcb6b165a9811d42e42fc8d314e71650ea1967699213e1ce5a9653742b2385853022d4604ac98a374a10b52ea669d6c18314dd1b61d6199234bf3b45246e85658d16636d3b35436c354ed2841aa314910508b33546298217669cd59833b418a759ba7385d4c098e2a41ce759da0833acc13243045c4ff13d18264811a598a939ced0d5334b558c74cd1833468d5721c346ac9810e74749b0989aa19a8e922e386688708719a604b39565a87084c4708acb1a8886d8e155cd510b1ce60415670a225ab1619a32e1aa738e12441aa3349136c39cb558cd3)
(k 9 14 0x1723b4534c51ea1d6649670628615633b54d27a50850c60cff0f958c699ba2b43067a8c187aa8634d675b460ced1713062da50c2fcb359c50c34cbf64450c50c772c634cb14743fc6cd670cb16d34cf90750773e41a67c97230eb3a3a44439cd5021cbb50c758b32c67686cd990e95c427ced04d96650c615631a63a8a1873b66b385987aace5481666aa6258ca14f5752d41ce6d85aace13b594594a19fe2c6c29ba077374c28c90c92946acb382c54960cb514318330a748bf2ceb2a3a17e2d44ec2c4ff1675b4dd0b54f44ecd506594960c524d50b54f412e459675642766a8b3b6ac2965058b064f458cbf2951d6341ce758739fe17e1a65942b46a9ce3c839d430e7196b396a3251d0f91aa171285310eb5b43b4528c947413e988b8a3a216b196a9eaea6085f8dd1a614a14929455971215a51575b45b4b51633061b66985aa862ae156a19ba5842ce6e9714456505f8dd294286b295609f374c51652f6698589eaa686a91d3547f8db4f4a6825d3d0659dab68bf2942d427a5a96650cab1ea0a558c5aaca0a708d32cff0a516a8589f05aa86559ba1656cc8586a8f536c2acb534d8d0f50d52d434c10ab68d3374c19635942ac52af633a355835642226aae23d42e2c696a14a216c38b3316645573547aada0d3166b69635953d0bf1816746e8e9564b88c1694196ac98a37e6cc3ad430c72f655860ac62cc2f6649a6b28ab8b31560ee699aa2922e22b434d87156b28a49aa5aa3acc827ceb1651650eea198e0e63ad570b68e62cc1aa599361667589e87710b55c5084f9eaa196a1962cc594db17113d2d50b58c32c5982cc9b2ac32d632fc0b921cdb0b10b142c42cc916519758c11ed9b226daae2c62c57b1652ac21c2043d4870d52ca9e9b60b5a1636d912c432cb29112ac910889563544f50b2d4d35d4cd))
(k 9 16 0x3ac5745744fada5943e54528c18250c59c9ea8a64c9f5ac276c685ab0219aae834cd99435ac4eced31ea295610232455ca5069b663064daca2ca5ac136b896b2ca59db30a33022d65959915252a8a29a0a5515650cd1654f4106d9aceaba3a0c9a8a181294c1aca51a768586044d866a7a5b45b44da921d62ad4d60c19ab29670cd584a30b78cdace51a8a18928c5b46056560c28c31cb2820d0b2d58359c13e5198aae9fe16d534ca8d115a13a58855d6d0baaae9e8ab8ab5942ad6113d5c427a69ab65a8bd815a688d523414d51d6709d564b285f9652d4e10cc9aa27a5aada0b3962468b52a4b306886d96710e5c9ea0e92cebd95a15951c2342346d2e2ab84eace1b6489aa13d15a2055709b51c15ea3ace5a8438af09b2d467459cad2da1429eb66ad9a602ecd336c5b4b13d42c4598284db72c989aa3622cacc97117642cdb0db63c598da1d23d4811a25684f58f1b6548b68a909d42cdd047d8f2cc2c48118f2a4b558c176568569a20b12cee58688b125c1b4ad35409d2ed8f1672a4dd0859b355c2cc40ac659c7f96aa1a8a1675b45b5612ca11d5942fc34d3d2ce27a598b2b065ab02026c6495234d572ca8e89e96a16a988698c18b12a4f50b50b550c16a5994315b284a93ad750e10b3b1a0d51dac68c95b43b46e8c51c275b060bf3ada307488e9b616662922c984d85b4b3a163ac4d8b6966c196a27a3168e9a6ae84d8bd9931935b45fcb693d0235b915e5d85fa3eb389e96d0bb2b470aaed99660d9aca15e27a5b5b355cadb1e18a2c4810f50b2b665c8b29366d9a61761d66d90b33613d5b43a4c8ae236db30dd59c5b54d50d4561ce7)))))
(br 162
(br 160
(k 8 14 0x534284bb1967a8b696a31c3225a9c208516a7a9a216d15d2e658ca69c25f8a906b5733842fc534a95b4db0b5152ba9da0d10db614ba93a30a74836d6f3d4d31632e616f594b1b22142ae8c786cd7f2e6ce85351f6443665b92f322c5ada19b2de6d8a68534b717329a509b6549a61c2574574b73a4dd0c29ba3662d29d840973166738d38b4b62385470b98b339c5bab6534b29e64ec790e71e64ec9d2fc4ec1ce5b8bfa7639810ab4ae65e418f5a573534a113b0852ba509c214d2ec6742dd4d0b71466e85fd9d28485594db15d1691323a422c748b76c5ad2d430e5fd9d0ad973674a12a436668cd8aca356674675b333663cc5ad2169176bf85dada1dabc8b6952b18b18bf16d5956f4bc3b42a54d1a71732c665ada5bc6b5655d4c5)
(br 115
(k 8 12 0xb697b3d45484296a6882fca19a26e85b4bd8bd9a234cf516d2d579175054aeabd8d394355c645b363d6d0d99b61dabaae21ba2d431e7998a302698bb5940f318a7993d69485176f0ab6c384742ec688548bb2d4dd6543d57958c62c36c67451d4d3143151d5e41ad6547104bcdd654851825d4b51b31a63022a4f3286c3811a5b4c50c55342bcdd2142da375472a42866e96a68ad20d6b5666cf30f361c69963574099374bf0534dd2a42145497e6883166e96d16e5f96a0d9b0e384ae97e3b5ad0c10a93441a2a698a152ca82d4c53b57507ab0e322688d69753b4674a69ad14d35a5b85bb22305a502ecb7152c7a86182132344f534c53458c5356974c61cba95d594c536d73)
(k 9 15 0x28e6689d94e1965a8628b1842a7651cae8a947451ccd05997351d4d3843145a9620b731e51c214c52d44ecd11472ea2b251cd108161c51d5d16e669e619b314688a736c5cc23ac888e8cd5a4e10c8af211f1426699a58cb294d215952ba2640a72159113a688b29ea16569429cae8c7aca5098a18a5cc1422a4314b10534e1474534c55cc3356563c214628f519a23a29a6695d5cd9b29c23e29a5d57328e11e21d8f334d15a4db15b28e28e2d4b7af257431e5a95d61c11acd86696219b5756534435a6286684e8991eac8af22ca334362b797563c2c5472d43342a42fccd644d106db7eaeae6799a60db66c66d7f31632a3fc58d3b15d2c66d94e0b108d2fcf31261e64f8bf98b38429a588c136cd1070b222fe798ff0b74bc4bd470e1574b514d0ca92f31e66d6912f3225356d784b8825e16ac89e61e6d9bc2b283cd570d30b73cd652dee5832279aae1a625ed182dd9119a5b4f35946ec4bd4d5a5b50b29a62ca2ca749e6aeb0e1fe5745749f0b2aba5b8ae87082ddbf0e1286ca99b27c2a4264d12c5c92ca6d856c215652dc63c9d97e1b619d3345359b2760e155d4765459450d953fca714313b3845b8aba8e3fcb508d05f9e66997b05899736c19aa69653851f0db14766d8b02c59536d43345915ccdd)))
(br 174
(br 110
(k 9 16 0x1465641c236ce70b727da50db146cb8cd94734c3065cd9d0db306c59995b41263e89bb4e192cb8d318b14270860da705a4c939ce10ac8c18fa3a4b718b1d27093ed292a1761ce5f85b8c90e72fcd32da57cd38e121457cc492a3586d87082dce7564850e12542558928469c69a3e1c231227c953a5850f3073ad25fc58c8d564564a30ff1734ec4ecb73a42beb18d315f1c2b982b9466d80d27085b8fac486d87d12a738ca96d5041cc5b94e1964c85391ac198a2761461467087089f17ecab0618332ab48a114128c16ecaafe6d850a7a0e111a3e857d81614336cb89d836d372dd896549501a4a1039dbf654732766d8af8692da5f82fd3b28cc52a42f462c57d835641cc7d15909f0db2b2508d197366c74abe0d357da716960c57d896143128f88fb4eb689d95f18117f5b58318913b2342fc57d5930673b4e2b26598a1b607d1af58cdb0e93127fb52189306306c396e57c2dcc49a6c082dce918160c1f42658136cc51632de5fc5fcc1ad269559594c104f9c207d27cb70e11922dc18b2dda503e96e2a5971735b49f65416e3fc8d3141c26284d9b61b6698b984dd7f18756cb99e64ec14d5cc7d60cb71832c66055f594cd1471e63fc61c625412dc4f8152314ed17a2dc182c18f339d6d04f9da102629c25f81a51f4b760c3021f583624314c5abe16e2842845bb16085594c509f16e5f9c24a8498e733627c2f4afb0632a2ca7089f2853d05bac23fc2e64f8b2abe8899a0ff0b9857254b71731815949f38434c990ff1633065b94716357cbd3a4b5)
(br 118
(k 9 14 0xba8ff0b691a29a6c4e10c716d18e2d49f1b1234b70b7315830d88b760d3b04291a11a4a97518a16658c32d8308716e27cbf2ea2ea13e8899a5a8708c51961ab604659630e116a334b32e611d1cda32fca10429662dc6591a1732549f6946289e8933065a85caea64abe30e33a16ac38628c95d5830a116ac485b4a918a68c5b81965b85f98ac184f9b632abaae6d28614b197305b88d695832144f57508d31458c5f97331a18ac19752d42546946486596ac2832ca15d43065a98ad1abe73850836ca116e18a2e2b197339c29a509c2d28598c911d2dc46b2e0b18d38e118a7998d36ca111ac482c6c49ce3127996a18a62c498ba9421265a8634e72e62e6c596634a1265a9852eab1abe9b85b4a91c2196c48648b52dc32c5b4c91421425186584898a5aaea0a393b3067085b88d32cb50da9c21922765cce1614a903cd6d2a4af84e8b52dd750459522842f45a8b728cc52fc2e49d87092218a1525f8709424297536d41)
(br 158
(k 8 12 0x3fc36d651832c6738d30a158c599ce1425f8d30698cb6146088523430413e60aea6145c4a9324324d48b1922b2abe073b36c5839c34d9b57c70cd1b12c28af9a359418273965192c1ad23064dc3cc69460d6d39cc90c4b363ccd305b9c21a6a3860961325690b30b4966708c28d1aea64824d3111166c6c48895762cd31a718d6b45d56558c0b7254e10e732c64b06af96a0b532458c5c4ba96a33ac18b1acaaf8798c3aca66cd315f3361a3594ff1812fe66cf34dccd)
(br 166
(k 8 15 0x5e417e61d850fa429923a4688b98d2afe2e661cafb0a1b6b297a09d1c257c614a9284688af973324b492a3063cc3fc234b74dc2e66d8f32841c25f8d4963302b2abe16e51caf8db0a116e3cd6534c30eba8b09a930234aca92a12a0b76559d30eb299266850460c9b97336c2555f2843cc624b4b06306a386dabe5f83065096925416ec1879a8e5f8af8afad2ac8b98c1b4e33a61cb9aca6d9ce28e39c1cc6a450aca6d9a626e2e61e6df9923527383ccc92e61363d94136c47458cc92fc24c579ce378738518d336ca72843842fce71e64588e88eabe0f6b986491a15f32541079947306378a728451cc195f2fc60cba8c1ab22e658cdb39cb727417e50466c5f8e75a41b63e9923a8a091618324ca38c18e728223eb996336c09560d1d32460c9b8c19ce504b99e6509521e61422d246a6e169594d3334c5)
(k 9 16 0x649470659461c92fc8560c2a460c8536cac8e908f9735041a632ca32a436c518b7325750a11a62ea649821b6564ba83249b0c70a136cb7304304d30c197e34c6490ab2832d411420e739c798b72fccb0c10c1564d30c136d850db384694d105e8cb86d9472f4af94219274862d6d3442f46496eba8ca14660c70839d6d1d22846082fd6d16e10e36c7d325750b70bf39c34e5e8f334c504609b6284748509833845643a4779062764789b1832da11aaf8b72fc1bcba94264b0a4293a2d20a14dc60c66d855a58913b324302595832e619b36cb99a634e18e2dcf31923fd3765c306d5860cc2992468305855a4baabe4a8af9b62dc64a821929b8a39a62823244c9ce1d260c306c39596648d13728257ca10c1ae64dcafb0213b36c36c4a959306738ac9a61e62dc738cb9b616e36d8928436ce10ac8db30642992b4828e5f9ce050b065f9920429ce50464b7e19b18160cd38de3125394234e1ce505894ecdb2a40db1e62e65b97ed887997e2dc3cc699b6b49416245045058902fda56c41b6255836256939c1020de4ed832fcac91a0e760c26e37837946504db073b0636d4718117e5b8738cb9b6429422b24c85f8d33a491050a6e1b62cac195939c34c2dcac98339c594698509ce6db4a05ccbf284594d336c32c36d6539c3165ccd19ce5bad26098a28e28e2dd5f1e611a3cd370b70b757c6d9a62b251c6d94226e57d75192668bf98b0ff57c6485a4c965c276648ff28c2a45b8e70a33fca38d48b7324afaea17f34ec18b492a16660856ce11a651c6596e5f8ba8ff28e12a5d55f334b5)))))
(br 102
(k 9 17 0x2fd650c51a616e16e408799a62f5690c54dc851372be16e0b734cbd5a5751ea2e62c45b85b96930e594f31732fc34d5f0699e69ba9a0db4740b31b65b8e157d651750b2b3a6d82a5753fc594468db16e34d4d4dc2dc32cb282dce13142dc9f14a2f51d2fc2dc2e2ab9472c629a5958f36c3845b88e84aa9a336b29b6b9809f36d8d534b08ccaca04fa9a0d363d6536c36d470a1aca20cff14714d286b996eb49ba2ca4745a45a547384bf08d0a5284142a6ae62ca384b18b31061574740856cd8f594d336d376541ea474b29a62fc1466eb060dd63cb49611730d3906284524d32c54d0b157c2dac79751ded99a61bab9851b06b29b62be2866d93e1ba57d3b14d10611d2cab9a6e57cff61ca705e4a3b4ab49950b7524102b48bc8b498a254c3abe306b987f8ca9872dc4f9ba0b75a450c698b70b75ccdd18d2d26055f444604b99d216e27c40ac2b289b82dcadae661c2dca3ad26483cd3717928eb4a3a12f4c42b64fad217abc8bca3a14327c8e8ff61d5f5d416e0bcabe6492f5d4f52c2b6861d650b09fe3cc5d4b096eb48bd8e90b7634b68c69712cac387fac216530e42ad213e61c7f8b75d55f28e1fe1e69b9612eacaa7a5a821cd309bab28e96d02d2589b6b69ba26e0ff29c13e7f8f315f36c31ca51fc14327cc70b9a86538a3384dd0c38b6ae6314f32fc23c5cc6e9b61b60dd36d7321c654c78589e6b495f34d6507f8db5ccc388d17e1872fc2a4dd57cba83f88f05894e6d853abe51c36c24454aea439a61661873cc32d2f17a5f8254f31b616330e6daca6986549f1524bc36cb107088d65458aca6ead2a69a217527c5b56123a336a684f8508952ec1ccb705b4a693e7a89eaea59838a42ada23a13e97aea5a88e8ac93d694c686292f5b44bcc0a9a0732dc598c55d4bf57c32aa48b8a7a2be0f6628b75d45d54d4dced)
(br 180
(br 90
(k 8 14 0x2342ec9d1830d10c71a22e9621761ce5885b992baada0bb0c939ca38504bb2ca5baea5e8af856cc38d2abe69b6616e798639fe0c116e98857d9b0b76cc5d58318159587324a3a7a143142708d28694979c2b18c89b534a7090a6259505ba225d96f11130e3062f589605650b73d4286738c12824bcb09895b4dd05e8739c26993b2ea49b66709911ce2c4bab1e2da39cc91b30bf17a39c64ab6c18d98c092a33e312adb1e2b62b6c795208569427ad2aae34ac484ec694a156dc52ea409e61793845b439d7931460cc94bc1522eabcab61e62c42ed83314ff0594cab62382c48b8a7a2c697ab62b6ba96e1ad38a60c35ad8b3e388c19d90b29d560c17ad2b2234a9e85e4816b5b12142dae28c1aca695891a33042f432cbb1a53242f464952baabe0b9b1218925e54ada645950755831a656c255736549eb62304192caaea1b160c6997516e4bd7951d1d)
(k 9 19 0x4584a9421ce504458d6b2a1596fcd105ba821ce68b4a2f25090a0a116e53b021026545085e8db29c6897602fca70cb50485312c282fd791855045daea10a1ce5f85f82847360c5e8db0db34ca70508d31ce398cb504c518517522cb10b11ce1470952dcd31ce538315830a136d41384314306d8b0a0a13154d0a11732dd753251d14115934420425436c8104a9025b94e0df90ad28bb3459537439d3d0a70a72f40b18932156d39cd10bd1a29b83cc73aea1752845b9b62da588285752f54106d9a22c4dd3d415e648648c192f39c0ba429a23a863ca39ce2f48b12f05d17a36ca709132aa094216225e1ce33a4c4a127639d9536ca714d0c7674674a6b2a0db4eda519660d4131429cbd0c517a2fc0bf1b65e86588b3159f0bd18a57d830bf18ac4a820bf57cc1860cbd51ca761416e0d33845f88936d9525405f8a732d790cb16e1126d95f504bd12abaa3a30214625e51c9518a0db29cb7095285950c53061421b66148508560d4134a06d98a538628538d990a6d92f67451c956551d3742f53d0e70d35d418a2c45e824c39962659ce1b6698738bd1b66e94e0c91ce5887382bce70deb7e64962a68db2ea689ea54839c57cb29ba3069e94e344c1))
(br 96
(k 8 13 0xb89a6c39ce57cb518116a3026d55b6b4c48c4b064f58161c60cac9a2b29ba1a33741925a8a188f9830c51b660d81594dd61d6d06993716f57cb55d412a1835948d14ac68b796a34a2e626eb28b9aea16f2dad28d2aca5d55f2d5a30b695715b27a5ab020b5302a18c093d34c3025ab06af98968c799731a66046d93d1a530257d8359409539cb515f3242d4d15d58747457c2bec685094a2d54918526eac8428cb1ba12f57cb50af973214e706d89f09f60cdd062ae62d4e704f94a314166c496a3129785fb562e55f6056d0dd3069e88e8af87909eabe509732fc5a86594318a0a91d4a10cb1424293a50c5b4751521262a4c51592840f24293e10a314b769416d21cc516e5a9ce11d57cb982b242942274499ce0a10a157c8527cc95d4ed)
(k 9 15 0xa33246997a25e5cc61cb9b8a187312739da0c92c460c738e2a5e768c5172afada30661c60d892be64427c9d8e72be60c2b63a5876256537456cab8c3abe2ae25e1dab68a49796ac162d5b0eafb8a30e6557105ccc90b73749b8375ab57d496c461c61c98b220e118a2dd5f4bd650e0abe0a4abe7686e95f61d831370c3b06afb3e2da61d2f6251d07f81d2ad9fec3947374658c909316e698b1828698987445650a1acab094706eb0e30e69b1273a7a0d34742daa098a34418a73862a8217e1ce598a3324ed09f0b11412f4d30f513d2f40f231ea0995126a698a077282629da7391606d9ce5e8a18a095f2fced02fcbd474d30bd8b98b98d65f88f15f1415ccb33b43d47d324b71432e613e1ea73873b0e474c90cdaf64746d8b1b129b84f91d1b6af82f4d322c30a2aebca9a6289b88e89f3b4658c50db34c2f261d4d23a1a6314f51432be314ed39ca705e8ed18ab18b18af98aa6a825086598705b5950933062cd870b32a4a19ce6482f4739a634a30e59459ade30e5b8a932465abe16d2cc244b72da2e4c09ce2c6a098a18aaf85998e2f22be5b8c51632bea09967683b41265bb46504b99961e66985b8b296eb79472be6045d97a0ed30e2a55f15f2dd3d15f282b699228617aaf8cb18a1954f4a91436dc31416ec894130edb85b95257d6d0b19da25eb68658d199532476a7a1525eb4a17a1da2f5a518a30eb69432bec09ce7a839d631960e750cc90e72dca38655571e6366a39a62860b75ccc3992b28654c391f34c5b469af2ad83465b8dcb0e6487384996e698cb57d1d2d575)))))))
(br 111
(br 160
(br 84
(k 9 15 0x1ce34c4e87511a15a17e30e58c6f13ab386985a51f276569b670847d4d2941945d4ad2d464c6753b09d19758ce70c32c65098704b986cf82049b06f1726d8af0db30c2c48734c25c25d9f16a0ba509462c614616a4ecb1986cf97e19f5e4a9839d5b5fc2da73b0e1ce5b4a68af17f32d630a10d332d6b18716d2b42b57f4ed131631632faae91d1cec28970755b4ca95d19930e58d7d2b423e2c57d15ad88898c3057a26332c99ce898af16628c6192e186c38bf0cf11f30c579a6ce8698b1ac62cc5d8d363ce70d347c6586595e13ec3a9ab381d5b90a527454cb396339c7f8db14a32d6d174366366ceace5bcb58b390b58d7d0349635f467430cceafa3a85d2b423e63d672a61ceb1a9aba98a23e29a645631632fc19e579a619158c216c8b0e34ca315330e10e14a518659fec98af0859ce19e32cff14a2bd630b10890de679a6b382fd9d1761fe578cb0cb2764c842d670b5b3a63c9db3e4f8ad8b39964eca5065ac6102698cb96716b34c31e5ac6f58caf33c2c6508b496d163276bf98a12e0ba204204c522c41ace73a266e8428a99130a359cad2c62c62c6b58b1acea68b182e5630ad54c2b4c318a6d8ad9670b906f13629a3d99eb1862b0e8985b5632ce54cbf39c5b458ca98628cf146cb8d99de2a658d6d63d751532d6332bf82f289ab654d8716d3621c25b4ad59c0e159cb68b6b2256ac69d8b386d85095a34e5bc8b30e15a22cbf30c28e619461b6c9810ecb861ada2cc28d9359d750ba9860a136d931752fd5347ced)
(br 72
(br 177
(k 7 12 0xb293b1ce284574ad35434cd105f9b615ac78588c3354e116516d63cb5036c9b39c2b45a99615a509da2da3b46a86999e28c284e10e70274a6b665c9a6136568509c26d825c73ada589ea0bca3a32eba9656642b47390269c2049d0c7b2e76aea2ea1c2c7a9a0d9997204ad5943b46d8ba965276408594ba8da29a40b1eb6b5a10a34c4ecdb18e2762bc698de1b6519a2276316b297f574c5)
(k 9 15 0x2d62fc2ca1f2baad66d8a30ae96d216b5a261ce18ad68d30c364474cbc828c4698a1423d4ad0db1ce6a8738db3459d44d5b16b22e39c29a7a830a6ab1e56b66166366698738b2b2e618a331430c34cdb0c7162598a33840db31e69b6611f6ccc30ceb1e5fd13061b72b5ada0c527661851a2685ace22642c314314859b66cc6cd8f1753b4e71670c51c26d8559465d459cba9a67a82fc6d9c20db384c51696cd3b54c0c52ccdb0c32c45f8574db2ca51cd3837ac5acec787aad6698d88af13a61c2ca6286d9ea6994619b31eb690b2caba85b51f1a61b62842da6d9ea4d86996d11f6e4c354d6f069c58b8623ed98e70589966cc811b63b51f0b68ed69ce759c5746a99d2da17e39cc504b88f97e39cc55d547057a3e5d56f07cb72b5870d5b2ce9d9860c31b339c678f50ce9aa2e81ce33cc5205a159c23e0872e4f50e7315672ba6d8858e710b63c2e8cd8d99ea0b96cc6ab1e314db56c1a2b38bf04d9ea6d8b15ac14669d7918f0cf69d6d2de5d4b585f96d0dc90e7a82359d19d274c50cc9b622c34e62902344ad59c23ec5abaa39a60e70d33366796b0698fe2da34cbb6cc5acd9b2e0a163c62ce742d671672169d8c78b6b3a1b63543d56b34c664bf85f99963c25c5a95e1b663cd30b517969d873155b44d9f059ace0b28aa4b8b29ce6d8b28bf98530ead95d0b532eb5a26142518614ad0d6962ce8ed0f523e1622d476aa6ba820c589361ce899aa12e12e36cb5aea34e54ce73156d0b6851ab6595910a30c70ad2c4ab0b115659ace09d15a559b670833a5e5992ca6b4b6854dad5d436d5d14662a1605896563c8105684398a408d50ce90258ace31621c204b154c21cb38b2962b584742b4d52c4474a351c3326a8b29c234459459cb291f3d56d1655743d48f93a0ad47c47cd54742bab282ca4d902568b29320ad594b1314db34d93))
(br 66
(br 204
(k 9 15 0xb5aba0cd98a25c6cce732e898e1372c597534e67466d8f0ad1ba675b318f5acd359d9f019b614c544c67431eceaf25a4b59a65fd9f56c2f26297554c2264ed6b0db59431e5acd30d69a6d98699c20bb18a89a16b3815e264c542c36cd30d3216384bf1132c451ab61da6e47a85a5ad2d6ce86d8d8b6618a85a7632259d8f54d8707f8a559cb58b516216509d59c4b8a136c56ace5a4c786796965cbf857b2e4086d8ed25c674ad132ada26142518a99672d61475a4b2b3a2b4b131428c14251863956156658e7106b384e85686593a5595d36ce106755328e2ce7698a5ad750bcb1e2a6574b28a98a995ac38bcb1e6d863cdb5ac674674c519d2b45ad5d11318f21cdd59c314c8870ace32eba8b39baa39a6c987698f2d60a12b4db08e9ad314adb661b66b470b4a0f528c658738898db2cc518bc9961b6b298f3159704ecdb204508c89c24d86d5ad5d46cc61cdb0db59c59cc899363c2b48eaea11d63d6b34c30e5ad5d167474ba8ad16731e294dd42d63)
(br 180
(k 8 15 0x19f0db17e2a658c518589a63695d2b41de34d850b11721b339c6f28e36d6d0d10d33843846994213644b3a6a88e8a393b5b4b51530518ce956b38a696336ce11131461722747087095a6d9a617229a6d97519e5c85c9c217256b5a15ac2836cb93545d46a96222636c6384b8e711a589a2b69ea1a61fe2bc15e6a84099e69850a16b385d8ce8ceb1eb68a11a6899ba2762a618f2ce8987f9461a66db26e781fe5b456ace63d932fe146a396b5d427618f2043fd5b2bcb5a2631e057902b39ce33c6d96b1b12d6a39a60ceb6636ca398f59cb5aeacf85f8699621a6594db5bc0baa98b114d0e71cc15aadaca6d850ad61b69d8204b12d617226cdb42c1721cc379b66a8284db27c44c284db3fc17ea98db3858705f97f6cc9d8b8ad60d0a76276d68a15fcdb0db1ad1b65699f2ea35a98b1e14215b63c5d8cb8c7ab62ecdb39c32e7398f54c54c6d99e04e91d6cce716d63d0b0c78b69ced99fe4ed6758cc5)
(k 9 16 0x11356cd32ba22610b62ca32feb386995d5ac0dd34d675c59f16d5d41b631ebaada34c3142c4628dd1aa3456d59c3855b0d32eab5834cdd0b50d52c56d5c593054dc35b4c99950ef6443746a9a61bab895d5bc14a47476ae25fc2e2c898b2feca865cc55d4ae82c58f2de1aacb9911d535aba98b0d6b2ebfadab1808934cb1354768638d317e354e10d337423ac384095d34cba96a1873b4614b1a3a30a30eb39636b420470b3a30ea68e786d9a658d5d06b5635fc6b58759433ac28c2a3a58829a4eb0a67476aea62831c5d84c97e2d4dd17235a5d5b361d671535bcb5b0a574b186e975594c51de07393a2d4c3aa613a5185fac6708ba9852d61aaae859ce715d30a6a93a1532dec28b798a5ad1d11d2d414d36d852e27a8b896f2ce156b5965374d3065b116f0ef5c45c4d30899aa04c9aa6996a0b58da699621da2c4ad5b45c45342ccd51dab68599310b6b1ecb98b5ac57439c6e8d517eb6afeb18658708b793ade8709672d65783750b17eb186e8768d5385871de2e2634204c78c7ade1ea6d8b3a8e54cb88749675ad850409bab29a6d88226b6851ace15eb58ad8a398f5b463c678cb5acd367c34c5e5532dab782fd531535e45983d5672ca698518bf5b43b434cb51623446aa26c389d89dada2da7a85b54d076adad6868b426558f16d1bab2ac6f0892172102568568a50ed5b45a8b91aac381fe294b59bac283926e9023556d2742266e8d517e42caf056a16ba8352b398b374081294dd0cf14a5d4b50813b46aada3e5630c3aa6778558569161465785f8a361c2fd6338461)))
(br 78
(br 105
(k 9 19 0x3d4be8cfada2f25f55b1791eab187aade196b5858cce8a39463266755306cce11aac9b82b395b1935ac216e0ac629a518b1aa6c798d5b410b63ca6ac633a0af374a30dd58d670859ba47cb1b262ceb5afa2fa2fa31ed3a3e32c644f55bcbab921871675f4ba96b2bc5bcb1857ad628e31418545caf3756763c316b18568c559c58d5317d56ce70c785786d94730d676140b10bf314518b930d6728e1b608169cc336664d5b5f418ab39535d51f17517d28e0991028f9b6172baace322ad96b3d5b1054d9d1931b6be96b56c6b43d57d05d1aa384355792face8579620c31eac28be96b674dd59c47c64d7d2d6ae863cce8ceacec9aea0ad18a738a10dd3d5636641aaa38588e132cc3826c439422ac26cdb1c232c2d41dc439aa58b1e0812b6898628d536c0b365d632b651cb10810e13556739c36cb599d0c9a8eba8558b798633e64d4773c59c6a9ba7a8738ab19b30c314db0c31b6ad8c299354c64c64d6719f5d54747d69)
(k 9 16 0x1962c4688bf0f50d15342266e832cb12359d15d3544919118433a11a3459f30a589750a99ce5c8468b3a9a2fa534c29622fa389ba1ea5681f27ab8a5d4b51aab48b186a9122045681756915a5c8c89ba1866745697510214739c389853545a8409ba5893616339c65d751632eaa68ca8cbafaae8b5975674674baada16720419d44cba8ba97e4098617e6d8d51871850c361d672ea2ceae8ba98754c2cebe97558ce76c4654bfa262fc51aface8c32fa61ccb84758533ac9ace0ce91d6156754c59d5d0d8afab18674dd1421426dad62c633aa99975d599037a260812fca69861862a6136ada2614d1a45685d59ce714611f2044f858c6f39d750379426a89d89d97e08f89b6741bd75204174b905f86f2046939c1ec674ba94d1bc51851996509b6b498a0cb18e5085fcc396936cc3062b3a196c78ad9874eca31631861661f2574cc98616658c2de47cdb30d692846f1910a31bc8d08f90e0d551cb11d21361a27a91f27632c6d96608b2c4c30bc8638c315ab3863aa67a946558518658a119d3d4db1d2418b1828e599aa58c61962739c20a98a32fcc28b93a41d258d7d0cb0bf47c57458d7d39db106cd9d614b58ceafacc8a69420bf0db28470b3a535690b48ceaa640854c812fd7531423e2fce918a6745095a1ce08130ca9a3e4ec5096a18744cc896d1b119f675690b10a33fc528294cb11363d931b31b347c5f452a761d347d8730d6705f96230c528cb0be9023a4b387f89b63ce758c63c61c81199295530c7996b5850854ca547d6f3750b))
(k 9 14 0x1fe30cb593b44c2c4d508face3723268faa6ba8408f09c91ba4c9690e735439c7aaeab18568898b1354af0dc98647c1f261830d872de54cb19665f8508b19ea13b2b4af28c1746a962276749c2058b0e3222b4c39422c627ce909d98627663d6310e2c652ace6e816561ca116363c63cb2ace47cdd6645797542c5f45f4b59711ad5943d43d5ad1ad594ae97158c3a45888d10257b6235a10230ad89da5f57516516517e59d630c29652c44cb6213256832e409da5f57566430c20513146061962cc8d696758c2c4af15ad88205670ea2b4b597d5d56931415a2ca6eace17eb185faa623aba86e9b12ea589912ea5b4645b1326b1842d6d5a4e713235433cad2162da5587a8af375670dd0ba1ba408ad56c5e4b48568d55b44757554d8f1650dd1ead89750588619ba3d56767c2ce618e761cc9859ce70409ce2c462c589750b159ccf63c3750b186b1863ccf11f2ca858748b139d5b5f46ccc596d15d6c4b48d896d56c374c88b39623a593059d932bc7a8cb5bc366b395319764d7551c1028990b10e2ac2dac782bcc3156c396f59437467c6e8c344cf50579622accb5acd3)))))
(br 115
(br 190
(br 90
(k 9 19 0xbd8e917b0bf2f6d9ace51c2ec2bd910991829e9751b33a55702ec812742edb3135305672bacf870d9f51c152d9aea0bb1355d4cb8604dcb6665dc359d871751755fc26d8756c3023046e57559d7b0ba9021365484e86287ca6aba90e1363141c44c97b28e5798719b13551d752fc264549754f410e579d20873e459982ab9860c3b4eba84787315e2eac584089930c65c9a866da778c2c42c58123e11e235b96cd9f08d1322ea43b86162204d38c35ed6728e1361322c454a7a18a0858bacf837986548d107113213aba902438e955cd3157059aae74821cd35d593010269b261d6bfab606191e25c858eb136adb0e15e34e6989f1a236230d8718719f4d57559c56c30cb39871a60c156d6d0b39a6b2b4e2cebaaf618614e14e658ad9864082c48134c6e4c689b2cc2ea628cc9a62cd9709d0589026989b42c3149f05898a34cd155d1305d4bb17534cc88cb99b30d571971b913b5ec6eace1752a4cc8c6982aba7a1bf59c59c698bb16710261b0e2ceb28388549861ea3149eaea26414e4f982ab96217b16630d670bb1862cd573a5430bf88fb66b399316718634da71671a6c7859cc32da2ce858d367c0a9375671a2c88859790274c319ed990b17634d671b328634c34e6298642d750ba1a630c991825885484d9620ba30c26c872b42cd750c316634c991829e8628bd96610212cd30568c133d6d08142c2cc9b44c1ec3983157f1b347cd39862ec2ecb32165f856cf93a563)
(br 84
(k 9 14 0xd3861aae0ad664d98d3aea13a33e629a6b3834c61aaea1862cbf98a16d3b430c5d91f0d3174c50bb375671c2b183b4a1b325d469876ac6c88234b301bc3b9664689b0fa618b19435d430c2cd671671b450cb18ba2ce30d4d07fac61b42e85fdcd195753143628f96733e2cea19ba588186568de51c2b4871ea17b30ca19870ad1363225ecc358c2ccc13b410e32d63374304182b19873745d0c39ea50c6983046f0bab19629e8568bf91d3042aeccace4790e56c26c5caae69987059db330c34e61ab6ba8b305d5bd55d433142b46085c8c799f6e46cd7f085b3e2fead93629a588b397f286ba98ab1859cb48348815d49d0c558c32c2865a4b15d47d09d27a4c8ba9875341a45095a7a865ccc98730c2ccc10c36cc64593056d9730d750c5142b1865d752ce61c30d6350ced36c366ab84d4af136a3847d1d14d0ba8ba936a39675eced0a3b3e55cc38a395b34eba81bd695ecc530c17f69c598d98ba5ecc50812f667cae9da0d3afe47cc511f3b4c30ad18a8588589b09b204dd58cbf)
(br 78
(k 9 16 0x1a2182c3ace1872fe60ab655c59c699c205216744c612e45b42fc6056d11a5c8524ad50c06f5ec8d06dac6564b38e950cc13b41325d58d07f1a66348588d2e417e4f48d0ae97555cb3963634c10b3b1a708748d116350c59ce147c1a62fce90e93849b4741c216637aab962658b9056972a186586d976b183e4b113d5247cace56db12c42c4811c44c8b903848155c2c57b1994d45ed872b447c6c4b158c0713e45ca862057530c0d2ce8712ea264569a610e1666d9590b32865886988d2642c5632ea689ea28e0b934c37ea39665d57b0d116611370c59aba20557040aae6184097b50c186bf840b1e2ba85ac61131592354d1c22042046d91310e2262d2408d256844c5f8db28436cb91022e83023490e2c6409d20a12057526c1a430d6719f0d3186b397f21c36d5b0b39025f8304d8b3e604216ce94d5ecbf95d0811b1234ca8b904593ebfab68982e8ab902baa6a0d3326a39430c356c2656308b0e60e661cdb59c59c67c18d8f1595fd633264389a8438ba1432fe14902ba82656310274a3e62840839af623eb6810274936858408608bf33abd8408bf0d8ab63623046058759cb14d430ead83e8ac8d62fd7b26c26d630992b219d59c26559204c530c2fc2fd6327a1b30bf4d4c359c749060e958c42cb164c17b2ac61840976b38204bd986304204559a2ac84c89f1f29e85d9d2a180c36fd7b59c196b3a1665c59d872fe0bf1fc0f610261b7ebd8608cc96285832d0b65d5710b0c52fd6308313530c2c4d109f3145785fcc39862c49b0812fd5b44cdd)
(k 8 15 0x69cab96327a2fc2347046d08d614a4b7258ab64389f11e10e22634906162598bda861166186989d97b16756d131652f661827d6750c650db14327c578b108b30d5701164fa26ad97b1435942cc3a4c355c50c5ed131a6b394208b30c59cc38b8af65751311321c5f91a9a81bc6906f1d41a425c5690e0dadc9130ad2fc8d0348da286379420b35c4166b891a11a3696211a1165fc22d5b19d2da56d7b44c2355705fcdb17f22d5b28e55d9308d10e1425c9a62ce61c2e55750d350d1264c51631662b633c5998a2ce0deab8b386d315b90bf13d30c234b35ec59cc384f8b31bd431590cf44c11aab96716727c2b57b50d8d3b415b32c5d82c48b42c4cac613e216469870d38af59d7b2fe07f216458d1039a1665c9f55cb184d442cad11a5ec9f08b2c43149917f25c57ab689851c5dace1ac51c5646b04f0d69e9135ec07d2c459ccf91a1d2bf9169a9860ac9560e6b38ac9d64f8469762b2688c350cdd))))
(br 180
(br 177
(k 8 15 0x898a697e32e2a68b90b3662f69dace13b2b461afe0c547417e9d8628b16ccad05495a21459db3374811b12ccd88d32165885aa6267c64459dc115336656c32eb396d5346f2b43167c86eace408b393d1132042fc898d99b159cad09eb6298afe23a3b634cf521634c8f16d4c426cb3142216b39aa0a9174c5102ba842d750b317621d670cf88142d1364d8f025d8f15a6089884ba1618f42d9f0c7a62136cfada136142244d32b4d50b91622b4c79431b30ad63cd30c8a9a549ea33e4ec654d8832db159c5b59363c32639b0e31ebf8408ad59459d4d314db0c50b38c50609671d5315b17058f65c5b4bb0d9afe3b6c7ab60db0bb59cc51ba859fe19f59c1a2c7b162cea18cb8c2b1eba86e98f23ac98354e1030d675ed175fd59)
(br 189
(k 8 16 0xff1b30ad1c25fa8e1629d8a393d34c19eb386749d51c2c54d1475d4c30d9b1e65c5356744ca182fd5b27a44ca185985d9feb38534cfb3a4db8a54a9a674c30d3304cc83146a9a6ba8116a6b7e4f4631b31ccb10dd18a5f99351ddb02fe5fa7616d29a2fc33258b7ec88df85797eb3a8e598ad8ad97e15a152a68c151cc306ab3a18aa69a650c63ca3a7a1b356c4eccdace89b820698ce8dd44d8f56c32ca6ace858664689ea15e1a2c99ba34c2ba23a5759318656834567534c5048ace20c575131666a8c98ca95a13d3d430cdd7142b659ccbb5a28eae82b478ce393b51cae966bf9aa32259d4d27459c614dd0589bac982c5931a66a844cc9aba344c53043741021022acaf0ad304698c359c2ce60962df8304dd45d431855d559)
(k 9 15 0x5883746295351d5b3161bf3a665cc31a6186ad84ed5b44c316698c536d0096735a6db3acb8e109b17e15d354db42d531d30dd6c42b4204274db6c5536cc31413627cad2ea04d95a2e98a2766a84db226d93d50d8703148d147274b68dd54c56c59d130e09c21b68591354c2eca985d8a9a16d8b66c3b1e062ab24edb3070a762e2e1b0e30e89afe16737416756d8f0ddb1ea9ada0c383148163d1356ca98a98698870ad19e898439c23fd8f59c5c461d530c51a6c79b6e0844d870629b6a98d98db2e23747face2ce36c2051363d0b0c51a6162c88ce8db59cbaa8e18f27432e62851cd32b48e8dd0ad2ce30a1a63143146ab0acea8e4eb9e23a374c11cf32e30aa397f5746d459c54d9d2bacb95b18523a374384cb98aa398f0589c2bfb3218abaab2c98629b308b18ac787f8f1a2618aac8315596cc42c45b1eb3816242d9d2b236c89b1e13d33a33a33ad9ada33ae08568c536c44c70a16c7866cdb53433a7a8c55656734c6e48f975063d0b5d433ac79a618a3855959d930ac9c244cc38ad8c35fcc9a761c32b60a959db32740a929ab3b865783d4e11671626291630465cb6aea06db4a60470b365c42fc6e85697518222cce962d9afe17517556dc30615674f463d750b115216722c68ab2ceb666982bab39a65d59351d9f)))
(br 195
(br 90
(k 8 12 0xdd2da2a68986e8b15945957508f9862ea59885aa65f84d96630ca1ae21862762b661ac65f8a1aa60bb2cc2acb18c35c4a99d21661fc5395b0c554d133b427a59858cb344c2ceb29867f82ced99572a6598ad9862ce0ee26c469a62caa98374710c1714c32c456c634b696216230d535d430c30ced1ba0ad30cb30b3a8654c9f3a411e6985493654c354b315b30c2a659a7611e1aa598ad986b3a269a81acd332642c5d8538af2fc9e89b2cc6ccbb216ab8d9857ace0b1204a72168984d823c4da26698bb15609b44d9356c0a942cc9a2605d29cd30772ec47cb358c26c2ac5d89b2c49e8b390b58d4316313656c5584f4a734c26d0b54d8f)
(br 110
(k 7 11 0x58c5b4c330ac298261861976186408468733fd67056c60a6a61b3e18617b30c39b3e1b326a61ace54cbf02e9762ce58cc10c154c3fc609869e87f8af18a26c50c3b4c7ac65d8b28b28c6619d20ad9165782c66297e4e8971912ca2b6bd98604098a5f95218a2b6588bf0a998a284a926d13)
(br 70
(k 8 14 0x274c3048ace56810cb31a630422cb3881244c505989d12216630c5d9527ab2213b55c6cd670a72b615a3150b54c18a75842cad63c13a1cc4d98a408ae8314b38c65d9da17617676966b187689a856c6f26a4898a6197e1ea0d33047ab1e18213a3045789b63cd51fe15210a6096d17150ced4f433acd99531edf8ceb2e42d67085aa6b88a99672feae814e635b30c542d8f32a18a42d531915c557076aa630a30a3042b4d542d8f58c0914d4d504895a6881e15e4811245e43f92262aca1821065f82e4d506d362244c526c594d30ff26a594c356d13)
(br 80
(k 8 16 0xd318674827cc10c134c5d9b62265f83e96218670820513058da76b42056513215210ab184b9822e9b60b193630dad040aca898898ba2c4ad1672ae56ca9aea15215334c3992250c752c60ba548c09326d8c0962a698a4f45ec59ce104093544cba80ee2e89b2ea4087336cc527404193a26c6f0af1629a89218f4f45e49a85f84d9351c2598de2ce5593acc81bd3d304116899220c526c0b18decc9364e85c8c22ba60827cb91362ac5f8c515a489b66a82a66193a29a2ce4e86198a2e213ebaa860ad314a6ac62ca2b458cb3975274d336c2b42cebc96310254cba93a898b8a7a13d36c8994d2a4f51131522b661829a5ecc32a460b2e1572cc3a4c319359c3546083a59130d5315309d15a6197e0bf186ad97b2e2574b3a269a85d8569821d2618b88c34f5431430db1cc0e66d89907315240a261225d4c3314ed)
(k 9 16 0x1a6408bf0d32c4264d514d3442fce105e53518642c69ab6102344c0aea1a64d4bf8611ad6cc63d9959c1aaa994d27a27a30d5b384354a6ac64e856836cd33d4614709aa3b41a654cd51531ea4e855d7510b1a629a654bb59c34d650d31aa2165faa6568b39751aa76a6a48869c9115b26c810b326463c9f314608304a693b2ae3989f36c5fcbc93a06a9322c65c9b61724eb22166304304d50d52e4314c30574c526cb293289830444c9135410ab189131442c3b57b18a4e97e13a9eb4a2882ac2fc244d33a4384c32b423e7a8204ad244b916d0ad534d107a8b15349e9520e14d46893a0bb1861c2b19652b468a3a0912e4a1856ada13a618b697e768264f51d209b2e42e455d430b958cdb3b42c67697e05d9222bc8113e2ca50c6b474ac66d94d06d8c358cbf3143d4304ed099315130ed13a9eb4a1520c32442fce14d420429ac283aa6a204910810ca9022caa992256854c708b12b46d11d2ea1b6a69522ea152a6ada6285d82a54d10a5c8c53d45d4162b285d13e15630d532b4c104098a24450cab96330456c3a460ac618227d672e4ed6e465)))))
(br 90
(k 8 12 0x1751751752a46557b30c13d51d7534e69869b26ad84d4c30c35d42bc6184e97544d7b17550c6b45ed8d0ba8bab1ecfada6988f86997559434d710d69a6a3b26b38c78c99672741da9a96d5d43a4d354c2da634b31a24d45b4810678b6a8e5c4b31a20bf2cd3516d204af09f50c9a9660a13b571143204634d10a99433b46195242c262216b3b1eb6aea26a0de1629a8da2a44f4b6a8e1626889a8ad204d355c1a95b49b17631e2166e9020a719e898e917e5985f844cb363c44c589a6688b38812a41524f45f8e95c430cb6aa62da2ce5494363ced1670d10b332d8f3fd63)
(br 78
(k 9 17 0x13556ca18a1aea0c356ca9ada0c351c6cce15fcdd0b936d3510265c2048d1b35b43b4a918b0df8f56743d56d6cc6a9a6069986df85ca1665d1359c384535352da5d4534ce9812da5d49e8588db354d3057a6a63c63d6d13534c4d57f44d5b67c336bc8bcaea2b6b68768d50b172c5fcba95aa98d68deaf21a6baa8e15a6045e45e58159d5964c37ea38cd94d061b428988999d6546fcd69a129ae18bfb5221651d750d33a41ba234549865face070afe37e4ecad32e136a396615a3d46e8e130c63cd306999951d930d51a237461a86ac833ad99a62b23666554717f6fcc31b344c53489883366c7ab6bd87a8f299512e51c634f55ec332694548408c33859d31abc84d4f518f67c40ada1a24d5750ba8a119926cd519d31a5b45d5954d454828902568cc8ba856af654943050aea9a85cada768749530bf16721665a2631ea185344cada0ad6657b30cdd55c5344eda1074a76ac8ca8d31593848596d54c0a15fdcd1c15e49d89d9576541c2bf8b6b265d5536cc34cb690b1752f2cbb4e08e9a215276a9a19f5ec166e6ada6a8bd9d21c21a61da54a9ac28549cd32aba811a698dd615b163d63)
(k 9 17 0x3441430a14d579234898bf59ccc95b5ecbab3a0a1362a6b0a1631752ae6994328434c664b1af646a7a0d16656d0678bb21c4d8a19c210214e5883a8811c2748b3a26698ce828b2aba8204e12bc5c8b38e11725d421caf344ad14d0ba1a25b49905d2c49e8b18e12f20da699422b41c234458b32226578345992b65e4d30b12f2b18bcb62469ea2ce2862b2bd9631a674834ce920458c9908d2e51d0a12862864096d1810a9902cca6a26a0e62c62c6cc9365984d9326a9da081055932cc8ccaf6468748a12a658c9b0b1b1e34543374196588b9036ca12e46d0a6a264f432c535631765891a10e0a1385352b41b65686d8ad17e2c54d1131622b4b191a688a389e99e2ec2ec851472fc19c10c54d631d4a69862ea10221c8b1432f626d632b42c6618b18619165f91a76889865ccb19320d671bd2daa98b3a8627a27a5d865a26167534b11672fd63374a90bd96323ac2859c2fd631bc564b19362f2186578508bc97b2ce589a62f25942cc194812bc51c59d930adace51d7b2ae699d22ce594a99a708b53469c815d535043a6a44cd115b17626a3688984d4b134c8b08b58c2ea59d3536c508d1354ad0d12ce5d56d021cd30af44c21c8995a2265f8565851a2b19aa30a5ed1d23426ac686995a18d5e557058b1abd8674c6af2a982359d56c6342b557594ba8589ad2ca1fe36d8d58c1a2ab8a99c20d165c6dac62ce44cab9534d42c57b53459c15e2b48d44c51c2356734c162abaa6152ba863cb11b6b1ada7a8285351750ad2eabdb320baa6a5691618f234a1ac608b2b56d0db0ad30ca93b491))))))
(br 110
(br 190
(br 96
(k 9 16 0x2e942668c3a7626c1f42d24f4692924596213b142458589524685494314359c5890e30e55c898c3b264fa162de56c2163363f93e5bccb04b93e45825c8b196588ac96750c0d6bd8bdb1e2cab7837eceacecf95608b19658ac67f88e856cb595744c9f0cd94232c9d88323421d631590872ed4308d15926c2b2a1a3a559da1064f4176898ee15e2b658c7721c26c3b94333444c5d85d9135ec1dc55c5ad655ec6b0224a151c2aebd8d62ec9b0690748da4488985d94213b61cab8d646a162263a53505daf60bb59d8707127aaba864f8ab820c6b083132899420d29e89a8ee6385884687d59c30eb286d3a4165264770b891a132699352ca5084693d0d30d35ac770775fc26a3bab61a65ec2850b55c55d435240de859471355fd3b16d0b14d4cb0d458c3b8cb59c6b0e21f5351360d28589d95750cb108d2862ae4ed0b56425c9aa2621623451c6d0c21a4cd0c39360d29a830a16748a496506f2243a45086b1dcd311450c1815c436a7ab38b893d44c1a44499a06955c9d8773a46522cc3)
(br 84
(k 8 11 0x5f9460af156362588a350d670c9a8e0eb28c28d3d56cb58a19b355c33c7f8176cf9567a8a30ff19e57acecc89e89e94667c4f458a8615e4ec5189d9b342d6761c3fc1365686446594a191295575350b1f21fe3e4679321573628585350b1bcb58ff19e58ac614721c5acab1472c41472bc1dc9b55c4d4af67cb116b2c653456cb1b222b4cd0b5a862853d03b9472c44685584695e668ab8a395e4396359ccf0348b110210232cab067a9ab18cf95721ccd42cd3)
(br 102
(k 9 15 0x16230d430a18924687498a059d4d1d2559f2102116204a10c796f204b89572c41dc559f2858595672de55c7c84588d1128b86c5570248eeb78b7ad256c45d7b20422442c8b0772ae40ad61f222440a8e618468b50174ab22ca117b2922494d284628a316a4081dcf903494255c8f9025881365edc10a4892b69025699e698418bf1168589b28661861ada294204b10409861675750b1c93e54d0d316217f2b4c35a40d26195d2e223e4ece48c520433cff0c3216528d49f27484e86195a1462d428c2cee09865690223459c2bce93e419e6985688142cb16c5630a195608b0d3136ad9972de0d322c575ac2f650cadad64f86995b18a4ec5bd6d69cc30ab0a10a55345681251f0491dca690261a2e33a14630c1256d29a4685098a7f8559710b89426184f9712c45283763145a56714ace8ad70455cad93b09f59cb2b6240858c61852aca3b9f2352604b4aba85b0e055ace31ebd98714364c12e58a261130f550cb109b2842c425ccfa86468408b13148b0c30a116b28e588fe102286588619424d84f84f9862c44e97b1ea6186199e408a19f246832cab1670bd9026194215630e508ab92e5882848d0d50b0b119e06593a408b130cc51240a15acc308d09718a40859cb12850b046986a386888106190b2044594255845851902083204a1112679a6ce827ca114a34442c33c859a640828442c9f17468830d430c30cf59cd30771420ee2ce658619425a88f8ca8590214252b820528f52059d1a2b68a181dcd330c1422288f9028588f834c771963d481112b6962568508cf0698ba558c334a15e7c869847d0b2ac7c8ab91f0ee6190214221669481294294c53a599)
(br 78
(k 9 17 0xc71b12344f9da1a219650c9f09f2866384c98a07a8af50c659a228cb19627f833aa3b3e33a26a7a8cb17b2869dace1353324c94355c2764cb0e09f1428984c95921c564bf0a49812653d45c332c89590d230a34c645350d32254d15a0d23885f859cacb4e6451f0a33d447d491874ec234629964c853434cabb3a508b68aba6a8f82aeb5a6a7a84c88f95aa48b68a526a9d85f93532cb122c28c1a49b26a1c447c9931c18a59cb19966fca3997564ce8ca8518626f4b1b921c934d910c2322d885f9590589eab58ce942142a3b32ab8d385f96359c2b62de5f9a658ca1ab215934ca30ccadac88664d32c51f1432b2a48b189ab6261d3b204c3026cb12d26185a4c328e698b4a86186b182854728c10ea38ab0d32ec518ab857b623d455d4305195e2847a9a60a31352bc99604c359c2925f8bb0664f51c4a49869e8699d27c810e899961420ee284659026984d97e2ac7f8f902fc55cb7b221466454d47c28ccb2045345f8d209a1023495a0692b232c8104094611a8993d55c7108119908121d6702044b10e3323788d55c6659144c2b4574c2a9a5a4c08e2b322ae5bd9d5649e942167284f907109b11f1bc43861d1f27621c65946276b48d38cb0e214656b324084d42b47314d644d3a3e13508730ec08ceb32ab8a69a732258ccca3e508cc88f95aa48d899d34e9d916589860ac9871a4c3089ace6593e14d72474874b022ae3a5992950b)
(k 8 12 0x9f0c30c359c0eed8a265893d02c56b085a7ac398661c618bf5ac30e50ab62d66c56744c33e61c9d8cc986b38285994f54319c28c30eb385193e2b5350b104fa7a19e58a863889b18a5782766189a8c52bc9f0c306196b3269a95e2cea19f2748b685291d2ca2c47ca861325945898a0970772c48113610e1026195a2950b0b28c730ce958c03b8b494256986408f90c30a13a48716722e15e13d1ac7723e302b58aba8e6187c87c95e1f227a3b8438a3204c333c99050a1626415e30c9933c21d470a11864096210e2c4b389e8579624c8e92acd3)))))
(br 195
(br 127
(k 7 9 0xb10b394622ca11328989a9d263852851a162b48b14658842ca32ac3265591a66826c2848d44c7488996260856d3b146594b184face628b285ad670c15943f06691a7a8b796b5242cab38a6af63141acb7889ab6292594e916728d352bcc3)
(br 133
(k 9 15 0xe930d6b09d2c42e94d0b39629a84d9851131852c5630d5644b3b1e05d16b27d8109b2ac2ac81334162b58c8a6a19f26d8f0c7aa6186b5a26ce8c08c0883186b39632942d6102898cd16b26a27c5ac6f26c33425cd317616d50ca993644c1dca363cb10b8a3a226116589366a85c48103793616a3b8c08cd0b11bc8b0eeb393d2842847496708b3349f5ac142c88ca8b5b025c43b96218274a6a618334418588cd30c9e8c7946c09912c62d663c3e581061ace31e42b32b68c095252aae16a654c88618b1152a685189ab022c65494a16218269cc35c4326b1b1e0d9ace58d8f0ae90263cab18666a3e2da59c59c61ae23224d828d710a35b4b496716754c3ba6548e8cd2c46aac60bb2c45f8a344d8f05f84099a5585f9911814f4608cd30da10c7ada2a463cb3b025282a440ac60c12c407e5899a458bf0a52ec3625c5532ac2a6558d55a5b34ec19a2a64d956264136c884da7a6a869ccd0748ee1bb56c9e94213eb3ad63223053530c2042fc568812141423a43a481664cd29565)
(k 9 17 0x1aa2ce2bd6b0c59ea0f554c3325259f50c4744d9a62ce67d815ac54c3344d9a6b28334f523e595b31530b6acec589b14367d9b0b11d21ac37889326162a195e0669a6b586995326d8f2ac27c34c570d356c2b6595674d459c69ade03048b14250c6b4f42ac578771122ae5b557304a11821bd8114327aa48379355948b1025886380de349160d31a4639426081364d48b304773a42b64584595e594a497e0771b45783a4c12da1eaa1a7a4f83b88b09b65c11ab694318a4f869ab6116142204d315c1a63bade66ad60459a62922ec334749a63b8c595b5b56b1813148fb4e6184e88991626c608b198a05d4f450ce919a2fcf90a32c46a82ce74a86286304549622fc66854d432b6c985d8ada6a3b4a32ac5c44096916347c204459762e25acb48bb27c274304ed14a19a4083057b2863356b2342d25acb68d650c5d93616958cc098a06c4c09626448b16b3424093a3a46447493e0b11bc4f9829a9869d86a85596909b15e6996258c2aca996315e2c65f87c8b583ba6a589a6b383182c4af34c34ca19532ad910c995616b2ed430ab9651426a8af06f2c4d34f429a59cc78116508ba1652848134ca9956294cd05296223e294cd0812fc2ce644cd27ad08182b8830571302b39652c4c8a6a618508304629362fc578bb2342ec810bf06b18a4d8459da4c8314509362fc4b8379162ecb106296526c5d8a92945c4b28c09654d4c344d17)))
(br 177
(k 7 14 0x379521a66cd652762feb58b38d30ad63d530a6ab26c4d319e3042a54d63c9d85659754c1a6c7867b2eb596231e35eb29fe1964ec0de19640b62c796b09dace18b6c48131e362cf99e1622a54d42c1b959c59cc5b1e5fdb13e46ccd089dab25fcb286e4b2902a685fad6618b296b0bb19e36264cd319f5aca9850a16c78564974ecd5)
(br 105
(k 9 15 0x2cea98678cb8cf1672c5175644f4c882c46a8f92bd6751c44d6b11312e0ac99ead95a0cf3342b51315eb382ad3d33a59d470ce99e2ad6b63c10e31e362cd99e42c47cc356ca1819a32d592acb10ab66d171aa0a96cc2bd9b0cd15e5599e08133419e66850956c788742c19b5651f1176046054730d67038ae099d56d812860f92bccbb16b5b3e19e5346a8c31916746fd5b2861aa15e30d470aeb3aa6ace33eb5857859ccb2ca15e61a2e3542a44099e33eb595a1930c895acea8e5ad8f0b599a13644c564c79473343356b0f92bc5a99e0cd16a508c787347c579622262c4d50af30d975ec226c78d510e5940de0cd25c4d8af2c58f0e0b3aaca2e0408af59d8f1c1326ac831663ca133443a16558c789b54c15a05095ac8b3a06f2b440ace152204d8b3ec7857485564cf18532233e142c88af16d21d9d51c32e2caaeab21ea2bd4730c2bc5ec5958b1ac694605c127a2ca159226ceb361f258b16614a10d516515e678c3314335435ad6f)
(k 9 18 0x16b50d6f18a18b3422cac0ade1a2c79821a231466c688ac98650cc11f2cf8534c328610a342336ceaba468b11a2286574689aa3e4594e28bfad63445ac3fcd1674342468d5574c15ec18b31e5ec81334564196cea16534a39622164f8588ab2867f8ee85646d2344f8e28e22f65fc2decdb3a469c517b654cb1590c56551f2041026549b2b428e8fa9a618d88668bf186ce94d3e4186ac889b1e13d30d4735444c1aa8993e22e3fc4f94709b25c37962153334cf850d93564ab0ae97b2e2ac85fd5d2e2a38a3959614c33043fc3fc5bd9b0bf99e9da262de3fc629861fe0ab59c61ab2a183fc2b46f44d8f08d0c119a314c351caf73c32e2f62a4b599e0e2588d544c618b78654acaf6b3a861620d13fc5887f90b6c48d05bdb1234c310b17b0b1614c79fe10261b2a1ea226c78aca76186a39aa1530c34ecc7ace7c93a19e2c45bcb6aa617e42c2c4549fe89854ccf3146545fcbda763d45651f15a618898ac89da8e63c9d09d314d50ac83553b59d7b50c8b1472d627630d7f1855bc5ac61b162866145aca1a7a2fc30cb113b44d7b059d132e2588899aac7982de82e2c9ace13d2cec9859d9344d8f15b5fc64c30d7f51c18b56432c7aace18aa38b3b1ec9aa60a944cc78c598f67d6b18b50c0d5564cfa865fc32c8face33e5fd6b0a3226c78508b5b3a47d475ed99)))))
(br 105
(br 190
(br 102
(br 109
(k 8 14 0x5b4136dfab6136326588568c558ca1b1e31eb38305a52dab78705b10ad16231a2c461aeac88569c215d635650ad06458f25cb11911c24e82b599162408c69123baae162182328328dc8b8b46348b12b41a489524274534b90c32b434e3a8812a42e4204ad5942cc146d89861022a4ad224f502c49b56cba866c8f14662c2b4a6ada50d9f051b4e6198f136ad99f36662ca1b0e22e32e186e096d152d399b19f63cd2ade0812e428cad10b2742e4569120e60fe4d9621365483b85691e61aae8f83325a4ad2ea4082b4491142d2665c11562e84090e29257461c15ac3aca305c11c22ca574c5043b22548d218215a3488142c0a347c3b902092398b48da2ba44811e1cc4195a249812ea2d228c439523046930c11f26c6d1461a71995959d2ea3f85d459010b674a68923bb0e3683b86d1a43148125c18a55cb292e398892c4a1)
(br 103
(k 8 12 0x3e5b359c42cb2ad62d6b78368248a69f21ea1dcc32042ca408ba1024484485d1825348d26c26c3e46967c8911a45867d492a56f08d15ac78c78f551c2c651cb79ea29a31ecd94215266549205a30ab8348ba5482e82b46d152349422ca1362e94d1ea46830cf90c11a43d48d2258d08903518a458204b7aca59c2a43f88b55c7703154d204af07f14703f98a3490231e5bc77040a9a459425881b59b332cdb322bdb32042c46199b2a4534d991a2da59ccda8e50c18f56c8164c5642b4ceace33659d7518f56c1b46b481152a382a5a75757b0664b10692848b0b1234174ba952124af3a4568a32f665c66d6719b67d9920557085b2615228c26d1762c0a3204468831912da45a166cd9f18b59c102748408c5b62568c8aea5358f58d1f)
(k 9 18 0x704594a4875c9b3e58716f63467c43ace16d32c33ad296d0690a91165888d2ace151c11f2b44da3a3365a424aca0a96748704d8cb2acf902a4249c2ce94d18246a2e33e0d22e56715e056ade409960a947cc78ceade1b359d872f65082bd8f10ead8b38c7ac60e653456942096142568c7b3eab8124a10d892e2bcc52ea534569020ee32c224812a42ce658cc8a912eab90e5882bc20498996589f20409122ae1ab3a081194aba9a2f2674a10b51567488f8ab1522c4ad3850b043ab61a759c366b39020a369d5b2c68f8b38ad9672858108d0e92040a3205a72b459cb7942b28568449461025085195210214228c7711220c284568890509623b916df84090eab8588a91dc569755241dd651ea112634af18b2ca5b45bd9d1a55242845761c30e508ce96f2bd0b07059b11361c7715ead8a498765c0ad22c22c772c467ccb98b6342a48716d08756c3b936ab822cb110e0d621d8d0bd8eed3aceb58304568b2aeab783b8af0ad635672c60d6112c68bdadeab85348918a2ea234a106d2b454a3e15a2bc61d4916f55c2dacf8508b48a30be1dcad08b315670ad50c2a453449146ab82b59b0ad1256f47c8145c2c467c332cbaae3c655d7b28432eab96f18b3865ed9f0891425895e152234f51570468519752a59f62d1f51cc3)))
(k 9 15 0x36c644c308f474b3847a7a70859c2e90e19f1024d8872c411e4082eacd8d24749b050a164748736c22c0a316245a3ed397b19f15a5341bd7b2eaab9866289e91a0ad3841b65c85198a09b08928cdb2b4c30c32347c9ea021cab8d206d21c4daca0ee264b1314db1561650a91dc3f94221c4585749b5946903f88b26c439626299e1421063498619e15a3a8ab15218a1d4b11328e859444cad33c1dcc3234c11810870d21cd0b0cd8d22055723e1812ea204a11950731355ec691b12355708b026da72fc8111a8f98604588147cc326442c588e10e12ac11e2c4519c206d1a455c1cd1f204c530cad06c44095a5a45c8a936c4685c81ccdb2ac36c51d7521cf907088936cb58a38e25d428c990a32d255c59cb1b4e5aca395a0d20832a4ad1325c9867a8ac9630af6045bc5bc2c5875ad490e116231a18a4d8599c22c4db186ab85bcb11c21622e426ce11571ccdb04c98a0db384ad17261a3e8e93a1654f4748224af2c43a43022847ab367c88f956a38ab8548812842051f0873d4204204af1ea1ea5d4a49520992fc58889975204284a955d6b13d226136588e91dcc30a115e2ce3b82fc8127a17e4f48d10e708ab1f28b8284548468ee0ee47cba9026189e85acbf27a568e938413a619f210e2245088115e58a1627a21c21d490c327a21ca10519021464688713257821c833220875b5670a94f5570409422bc204c52c444c66c8988d2042653d0f95d45b5673d42c51f33cb5))
(br 106
(k 8 14 0x14213a5896b0b11223785896f2b6858c996733eac83585699e19e21c5882c57b1bd470bb06f33d6b04d8de558a386699eac825cf942c1c10db614c893ad68665cd2f2322ba99a18533c25d0b1b31672ad4709736c225754f42b49ead616236c67d592dec88e12f6d68174e16645688ae087049b067d59274e1122c282c49b10e0db26d99224214859f2ce85f8db534a163c15ac88c5aba2ba19d575871873e417e17eaeb3ab7ad6056b162eaa9b0e186ad81862b462bae6cd8758c21415a5097eb79b613d19a4b8334970db15e1b6e095a1b6628da0bcb26a98c9ad65bcef2e2c7aca0ad33ec795909106b2ac61c2ad8f33433c6f0ef2de43ad630c2b2b796708763d5313d0b906f2bc5990a1863e41acb32745bcc8822cab64ccd13d19abda8e0ea0b21f237a2c93a5085e4a118f67ca390a18a28e5586f176488b78cc9651995ad8728e1720ad1b4a396610e5db1e5c48936cf5)
(br 122
(k 8 11 0x674a6a8e13d51cacade5ac2cea38a9ab23e44f41acf95acab0ce8d1ade534ba8ce9755ed471871121528985aa7a5d56b0e119a53456ab26184481b4a699a19a429420b1a9a3682bd4713d19a7c90a5c82854d0912341b565314106214a1112244ad0334f951c2358f2d4cf153535872d658c5ad6f15a98adecd8c99315bd9d54c51d6b0cd96b67c54cb5b0ea6b8618754c64d471875ad5b18712256d651670c32ca5ad8719751d751ad1b3714ba83859330ece8bab0a645ad62cf09b328ece85699f326b6b3615aa683665c8ba29a214e13e45bc0d2508892b415ab79b334a488378cd58d6563cdb)
(br 102
(br 143
(k 8 13 0x16733618b54c679c22ce162b18538538cf92e04b67c35abaac6409628582b46d19f2a462cb28c642d632b616758d53204cf63c336b38c58ba96d10b45c85b3ec5ace5ecadb1e54cab0b3b3e5d4c396f30c5bc59dbf2a633a3858f17516767c63d6f2f68b8b18cd9755eccf5642bc136bd9c22a62f657866454b36cf99e0e13625d55b067aeabd9561d356cd1986a382b25756f2cec585958b61c54c316b29535bc9b11730e618ac99b09b0b159d8f286336b78ad98f3265d54767cdb)
(k 9 16 0x61c2b4e12e22a6a68cf97b070b5ab7ab227a674cf8714ceb825c56f5ac21c674c319333a558b129aa3828e6b4cda2e5348d2a62d66b42b4204b5322a98665c10a6b82bc8d696acd99e0be1023495308d2a610acc9c255851c62c4d95a33a5359154cdb16317b5bca38692f628c811791b4234a6975644cf05e5c120458c8519d644db112046b9a369c22d4b10850c133a678429c21990da14640b3a58859d9f2acb1a16c7856cb110e29a5585698615b214a6ad610a535590ac96f45c224b797b117162372618ab61d6b16716b5bccf19316f66c618ab16f56430c8951d9d06b1595bcb1810a2c48159cbd95b07c902b199e19f2b2224cf5ac33e64c448cdade6785683447c8872159d29a70a8e29a56c2846894633eb58ceab2558ba88515608556cb190285b1e5782ea37e6db0e19ec7aa62f215642c61b0e65d5b0c786ecdcb3ae0b0e15a3aeda99d31ecc8c38c3b32cbad619731eb58c7ab6bd842d8f05698f65d59058b2e61d6b1862ea316c78bc95b61cdb58c67419e36c859a567436d3d32e1a27858b63c15630e5898f6756b10b1865fadeb28c799f2f60872b28598f59c102859535bcb594705e54721c17559c2bd8f2050b10b5ac56417442cb7902b38c9aa632e5bd6b0b690e1cc57a8e8b9622f214721d672c65ecb782acb3b3e19f21d470875bcb1b1e31e33664d4709b10eb7a2e09b284b1aa626222ebc8b790e2ad6b384cb))
(k 8 14 0x1c2858b106795d5ad651861862c5470579020ad95e46b3a2b25ad4d051c9d2042756b15228ebd85ed4d6045645bd5316751d1f16b2b2b29860812b45e4bda9a2ba5358104896230d1f11f2d431e348b115d0da18656af62d42c45a91a578c98acadeb299e11f05bd971756557459c1b42162e8c32a461d652854d09b03490b21ca11864e82a62c49b63c2c461a3e03490a4d8c30c398f64cb78a1245652b4db3142caba88f851c5a97e36c8527a2fc6d95a32c8f92206d90a56972056b1e5aca38b31b4b10af0bf1b68f9527082049e8b10b332c2de51cdb47ce127462c31eb18ba8c99b6a994747c5a8cb3045642c6564b142c565530af5ac2de152b595e6182bd9f19ea386fd8732e0852058f16f47cdb3151d)))))
(k 9 16 0x4ed63037966579c20af3850b0e12c4196c296716a1966d8ef11f13d2bc4289d96323e18754c2056321457858c5190a368458cb0c347c0de618b32bca90409865a95a70a3a1632a430e2e22858f44cbd94d1b12d65356322c16f22d65152204a38a3856856a8ebd856b0e58d3b0b594d28ece90237837851a8e29a0deb585697551d7b2ca488b596a14d5eca92bc4ecb18ceade2c6a98cfa8e8f98615942c5981eca316b0da146ae88142ca390a03795a534a106f2d651c28e37a9a578a395947cc3059a7654c6c5472d65a9c230e30e4e81ccc32a68f9750751622a68f982182b18598b5ac642844ca9b0e56c63d63056a76bf96f59430c3485d0c31cc535631b35d41d4c1284db3143bcb797b18a2b442d630c55d423e1125356342c23e59cbd97f45d5b2a61875ecb1ad615e61d6f12c11a658a695e2da8f826ccb23ebaa8e11f33e5bc28e65af64e9870b396f47caf2ea18a5b451c8fb3a2ea47cb39960af674a11635954d14714d47cad20428e19c9b0c32cc28e6194618f1865bd5914d1872de59cc797528c8118731ea9a1605690211f59d4d2ea619535b4ab0569561964ecc30a154c08154cb595630d87042d1f534c78ad0d110242ac62a613b54d8718731e51c54d1f534276117204a3a3e619532c621cad07b10e2b25ac40ac62ac8522c45c15a8f94730c5194d2c6085902b190a579c2668618acad62d62b2b78de1865ed47058c8b42c2ac628274ef1b68588b0ab38442d6354c13118c6f2d610b1bd1328e57813655af606f45caf2cd8f17b16313d2268595b2a6c78b58b187cad6858ad98610b284db61c54c61adeb283c259ab2166c3859ac62c661c898c35ac58cb397f1de5b4db17b17f33ed18385b32cd474ecd5)))))
(br 160
(br 98
(br 84
(k 7 12 0x5b4b18a515317f58cb79863b4bfac653431eb1ada31ea996f21c14276861d532b63565fd4715e29d5312651cad8af63ce744c5d47f8c328c16d61ce72fe51c58c63c31ea9b722d2a3ada08b54d4d5d4b118718f56c5a54713b5fc1cd733623622bace9322e616363d7d0a161d4d18f28e5bd7536c2fa5b46ace0865adaa68bfaea34ac58beaf2b18b1aee3565d54716d5bd2f)
(k 9 18 0xbe8aeac60bb0810815f49756cb186ad472eeaeb622b6132d895d0db17e17d1755b2baceb320996c4978699d2b78a6ada0a116369c6592e2ecb696f5d44bca69750970bfa8e63d1325e28ccb0284db2045b85d85d48125cae9ce2ead206d1ce3995d142708176b48d15b4204d6b325f46144bcc282c55b2c65a5ad0b1a262c697afa574ba8e2d88162be8970c40e270aba7482fd99264b51ad18f534102c78e158c2dab1ae22c62feb797757418f39eb98699de2bc6acc39ad5fd5b0adb5ab2854cd283849d705ad5bc3265bd535c430ea697158c0e91b6e0b5616f51cbb9a634e5bcbbac6aeb620b9aa6d699d03a9a2b686154d33ad8aea1875742e6ae8d8ae2d68b195319d5fcc7a261da675756640af64c811b12c6284bf12616d2057505d4e75b48e94d2c428eba96f0812765f9e60a3afe102c7a2611659422cb52fcb713b16e5fc64d4716228431e9d9931422e8bfaca1a6b797516558cdb06895d2fce10b1afe62c2dab1b262c6c397719351cb7a5eb490a1d251c1a6a3b2654c2e6c98d311f2765fab6064cc3b3a32661d6d6b5691632e6a69790e115ed5ad2a3a3a2747695329a5b5850b996305fad246b5a0ceb5ab48d2af28e8ed18534aa6817e36dad674a6ada4084096d1730db2054d5945b57121469c366ad8ad97330ea6858ce769d7d2f22fa64c73ad218f58d712da28e2d2a98bf8bf98736d5b14734e61d6d1535c4731470bcb5651d2f32c0a6b56979ce31e56c30e62dad1ad63db73262c62c6d5a5e6daca4b85fd2f0b31634bce71d22c61b363c39ab60da0a158d4d594db2ec3b4a696506d58f58d7314d33a12e64ced54c77858ce70bb32c176d696a196c9adaba8d89532e25a458d2f1b136c1868f8af3a4b68b68a99daba9655bc79))
(k 9 15 0xbf29458c534a90739522dd8f2fe61d4d0a997e428c7196b69da0790ad95d22cb72c630aba9965a829a54975049152429da2d4d10619b63a41865488505195316d5cc850a91532154d2ba10ab197e76810ac297d18554cb49652da58c3a55d2fcb53843bc6380f26dada3bc619720f22da598b132c2f2b68c72d45a425c9d11a2d4779a27a8614c8814731ec9ab65743856f614e92745bc5a9a22ea172738c30c99726d8344f30c35d42e4db5bcf534c1872fcf30bf16ea3854b1e1d22c56f0dfa3e1d22a442ade2dea385956f0852fd8f36c392191275b15bcc314d1b763ca392f1912cab7844d873562b6e49930bf0813922c49793ab48c78408b117e4e8d313b61c6e4af25e548c397f5759d06393214d644979852745a86149d2c434e31ece94d644979528fada0bf06d30a345910db28451c62d634bc85025eb4b3aa38c3a9a23e6657d30e2bc5f4a6a3ec886d942ad852854c6d92f674851735356d0a158ca9064d5b614e91853226c42a6c29d210a54ade05798e4e86390a2fe6d96d0e92855d384dd))
(br 115
(br 195
(k 9 14 0x5f8549a26c464d750bf3042d270a7a15d36c34ca197b3221a61325488d2742864a96a6882d258cc34bc2a45a85a90a5f9c28e85f8b6b5a26a44cb6b222265497516d2f697813e60972c2b0ab995d17d3049d10a1851825c9322866882ba56c4296e609422266445d5950a1963284dc8ba5f444cad8a69631742e4618bf54c792a4db3b414d2144d49d1525c847ca708526a12f2148991a11a5496626a50c5495e6885488d2d425c5d84a8db2f62bca930c1a26d86da3e226579a67a841957186316b19430d104094e2dc589b616e3025345d96261b22035aae27617347cf356c47d6318154c6044c986c897e1762fc3023058b30c0a9b5ebf98215ea19429e816eb4a861521fc2dc6d8a91025d8c5926b185a54332ea9a5e2b63442b65b8c5926578bf44cdd1632b61a65b4b196917469cb1aba2ae3985f9630aeac6bf8214992baadaca2d25b456c56d6d2c6d38508beb4eae8a98e62a658c3fc8f98f5cd651730b9ab60c6b18d5aa6428a688fac62c660aba0d3932b19732ecbf6b416a69d5b16d5cc2fc5d97f17f605572d22fa56d650b50f21793b5b30a163cbfaa6ba85e4a909d1522ed691a2326b285e4c5ba610a12e13ad283c8b52a4b309730d1f01e481152594991860ee5a976b185a8c11812745945a97114d5a4535810dd32e4e92e2f2614b296930216a595972e24284985ab2e54aa69785c58f2c6b28b2ada5a4851b331ec089795725cb98d589718f25e5fc6e99d6046059754c16a479bf17e12e54d7f56c2f2c78caac65fcb497305fc970792042fd733b46eaa617363d5b2a455c674bfb3654d5d44cc5)
(br 180
(k 9 18 0x17f5742546fca90db97f58d7d0bb23420458d7d0bf2345cd4d27464c29a4e84686748d2745356d6fc8509d3045a8be92e29a17b4bcbaafa2c45a952688df8a6afa33a0d24a85d9020e625d9d32e4094e1862e61759d2a4204d11b16149d14d1a26143445d5772f61c265d73674851751851435d57d2d5950d292f5f42a4234d13042343449d06f30a1a51bc81214608be95231eb9b3a5d41d425ea9b562c42a4d107997551cc7af6152b9a9abc85f57f0db05797ebf85f8bf95e8985ed7f565470a997ebbaba6285b8d32f62ba12a54986044d475fcc597715b65c3057b57444cacae617f2046152f1851e463c9795236d79058d4d1b6548a68f26198a226102d88ae9825a8408a7040af262858cbf27a5a8c08a914d254c32ba70a3a17351cbb851cb11753157f09d09d6fc37e4291a29a234df952688ba8469a25a82da6d90a322a6831468b3a5f4a6a2607d2a44eaeabc9ea1635fcbb810a4e90218a31eac9422c4204cc98530c36ca96542fc31610242b6e0bf205a50b164c9d0cb11f2fc5795210a15246982688e28a98c5062b4a385630c365c2fa9797750db10e1058a5e389a2304b51472f65dc5c4ac860b8a5945657d5fc6ad4d574dd)
(br 190
(k 9 17 0x3d42c57908992f0732ae2ae5fc5952f25c234bb30db1179264c50bfaae314b18a19326e8508bb0732ea29c2dc5392e14e40897976628ba85ed7525cb93b4374bf8bf98a17f3d42fe97975314c3143061a5e629912f676825ed8b165cc1326e8ed644654bfaea688264162d898a97af21a11913b54d1635e56d06d9753b419d2feba98662858cbf1b623c6297534436d7956c0dd234b112a3b45fc4f8bf36c65476a7a1ea28676aea1952feba98aab95d2a41525c82a4995e43ab62265571ccc595725cb1073204468611751322ae5654347436c979752a4d11c25f8693020d26d92f2b25fcb19815d4a685d481564a70a95e42ea5388f85faae6182ec54986adb623622c6549320e61591cc9912f2a4d13142fe47caca9a29a8982844ca9a5f9b10bd932234409a23855d0578a192e1ccb11732fc264b194e2ae1fe47cbf88f97b2da9792e356c0858d2f2ecc306293236c2645fa26ae9ba25e166688c30d12fc50c5b9b62c650c618bb37430a264db16d2fca90a917b345753b49d0979163444c8979521b655c55d590f35fc565775740e19632f6378f33149aaba344951593621595e434499314564314bf0cb98abf9355749d09911a2a46945d986286b18ac9932e658c58cacafe28e34abfa26ae9ba2e65dcbf8c08bb5ec2eea3b263022ed5b0c7af6a185dada1765ed630c32e651ca906ea8e17ebbaba36658c5745484388d314bf31e23c5cc63d4327d573b4c1089869aae1b711f25c204bb0bb6b44bc9512f2c56315b28e8982ed634f434d576c4711631431522fcdd15b1656c4ab844c9758ccc8d8952628d326423ead8dbac631eab9350d59a2a18ab8bf95731435262ac6ca8315972f650c3156315276aea17b26426434cd8a8e89aba2265fcb29772f65ccb682feaea262c49e97556cb182fc7330257557304b5)
(br 200
(k 8 12 0x1a20851a25a8ad8534ba9a22d5632751d02656d0d3534b904e9620b12a49791a658254369520a9534b111a1524e98611a1a65b5792d42a45e4ba93a37eb682cca91b1152428548d32f658d4d234234b5344f509908d16a4285789d0b9b5654a9a15216ab2b6211a534286d89326182bc991632c44a88fb0a2044c986097534429a24e8a68a128654870899362132c08b19525ab2a6e82042eca11b72fd5309a97eab96a11f2fc0f25f9b65490a12f32c5c8bf05b4852fc549ba4c85b86e86e932d886d9b12a563023d632dc27423e5f9526e86e85bb0a5081522dcdb0a958c790db0db4d45493a5ca9a1352742f23c9432a423e3c8b914265aea08d22c5384695216610a54ac6143214b694d1524e975344ed)
(k 9 18 0x34ea698d14d2c6ca8c79571866e8534a109d2c66eaba13a26aae96d18a6885f97f0811cf6149d16d63c55c4c98f66469d633b409d29a62986085314ed16d13a688bf98f1a26082c6ca9b1214535810b19da5d97e0c55fc6c4d58e0ac6bb8284c536d5d6b41867a861972197534534c7af208fb322a4a1654c505497232c32cc10a92845fc63c870a7163284bf314ed1a226a26a0c5176cab5a4e854a3a5b42dc30ca918f21ced2d57505c8d13d4574c11790bfac664dd933a6642554d6546893a17758c23450b32ae811f22ca1274bab02099142ae84c8ae916468d13046944e85d4c2b6e6054d23a3c98a1c93321762fcccaba428ae8d12bc32ecc8a488517b2c6a68c099371464d9965464cae8d16749d0730b726a37e65c8d574c13746541e49933216e2fe62862ac62fe2857b197302176c7a861ba3fd9317b0fe50c9f0c51af34a4f9bf2feab98209731442aea1ba14d69585274ed5641572bc26a315472fdaf0c115727c13e345472bdbf0ce9a214717e5a8af31432c688a999b3045a8a998aae83143f9961523749f04f9ba32c116e787f314b704c9ba5f8a9b1a76afe0adb322a6ba9cf2fcb185f95b2c65489f16516a5799363d13)))))
(br 110
(br 195
(br 151
(k 8 13 0x2a6b283056569431c5bac618e2dd930b1b96548638bf15e2dcb2ade16e3142745f84e96e6d8b19522ca284524b731c9727654cb79632dc2dcb11632a6498b295327c126b196f3fc294408b293e1651acb796e7096a18a12e3d42ed3b03197e24c51a3eb196d3b41b628c13e6d9762bd43169396548b29630815a4e11435b4d116511f2dab183044baca16d47d636942da0a53a5631828f99a1651dc2844e8af384cb96d28623e2c6b298ab7816eb1871143534972ecc3)
(br 137
(k 5 9 0xcb8378a992e588ded3ade19754cb7085085594bf36c36c9315363c2fc5fcc78b997ead95316d5bcf3)
(br 158
(k 6 9 0xdb16e2fd531434edc514316f54db11532d26c4c096f30c1865a93e6195d2dca10b79426d857a866082d46ccbeb027085fc9308b13e5b881143143604a530c274db3a40e157456cc33a4ff)
(br 221
(k 8 16 0x5bc56cf334c5d8b78a916f34c5d9622ee0775bc990bb302a69862c62ee618f306b2dc1528fa765f84fb4a2dd5b2ae50cb18bb0c796e2ca4cade17d66cb68b1aca3365342656516516e4282156531450cbb784810519635bc29c378c993eabb963264ec62d63286da85bcd32862dc6296329a18a6549d0773045d98613b34e8f8ad9635fc30cb2adeae9b605294e1064f9b60fe36a5f9e62c66d4ff13b05fab6798db2042ca4ec6b085204b714d0abafa5dca697e304c317d13b384534c309f0815bcdb574cd17f079b96b79570b28612045aab62762de6dac60a35945b89f27609f16edf8bfb365bcf30f3302bbaba34a32a3146a4c096aca85798abe97f56ca187faf6276ab8c89812ca2ecadaee18155c5d8cd5c45dd630708b727cbf8bf574594595bf0835dc3159b19b1dd6f30ce9)
(k 9 15 0x9713e26a264bf3cc5c4db03cc408977857d1b12f6b9ab611d2ee7f8db58c5fc334bf54c2c454c9f13218a6d84b85ab2613e668bb2dd650ab976352314bd8d8b2a2feb88adaeed2868d5b59447c5d8bd9feb18b18ff334c319504f8b76fda91fe0db55ca9b32352594a99995fc18627cc134ab8aba0a334428cb997e0852fd5310aa998b28624c9d8a115b2760b993e748bf10aa996a1a612a34a408f25099d2de142b194329c31eb98930ee4ec8b18f2862fcb5474b709d97e1522fcb73b422c5a8d088fb1e36260454a76534bf062cbf54cad8e90bf5bca196e13e1024ecbf0bf2d4d105a94d2042d4a50bf2dccd3cc15b2fc51a3e3a4694c78ce8af19d4ec7489356d730cd534474335772cab1816a4998e509fe2d26d4a984caca1323d4b184cb1e1422654d0bf5940b63d5530f531eb284cac62a65954d29c5d09d142143214a708534427c4d4b126416e428d13344d455d8b286284a965454c3a46756f2dc29cb69760b731c991dcdb1a132a3d49a8698a1ac61a650c9a96a1a650c9a88d2da4e9321b1594332b896558c595813a4302c28bb9534d447c1a48f9a2668b995730250cbd8a12754d30d91)))))
(br 185
(br 137
(k 6 8 0x56ca98bf85f89f574674ae8bf5bcdb02f8b736c2ae5fb162dc6dafe5bc214bf3146bcc786297e18ab7aa67685b83f98a27c2dd8f06299625d6f0a303d90a6297e16a2ba2a4c52bcf3)
(br 172
(k 8 13 0xc08b7b3a336a693a0ff0c511a4e8b773c3cca99a6664b190a2ee6291f2ae4b86989d604b197ebd99925cc0b2a30447c34ce917f2c6a687496313a3922554d65447cc133469cbb97619d1c126aca93a1d23824d59d34c5ecc09a533a608d3ac6b79862c632a29a332535951c450c990996749d19d0af2c6b48798db34c6759921468c6987faf6609a210a1a930d4d0b73024c832ea698632e5bcdb1a55dd6311f37e2d2b78af34c64c65d5738a2eeceb321653145f8314993cc314ff17b27c618b797f2dc3fc3fd7b16e46982ae84c85d88fb4a604b786297b55c55d8b3260a73157f0db0ee5ec629422e25f5433046145dd63534ed)
(k 9 15 0x63c27c21c69ccda9a618f20c71462c4e10e614d384654a6b4e264c31cf32e3568f82a59b55c63cb731650c9f27413a6882c4d12bacd8a39a730cd3099186b186284099a6dc6dd6311f0c72fe47c5f89f2d430c56cb71a666861976d180f355d9319959464d632d4362664e11a666b2a1a62b65fcb70af16e23e62b2e0b72d5351715ed5d04cafa294438bd9a758c1a6be9851631a6caab619aa682fad897f0a390eab98630a171695575dc61463da911617d3cca3aae5882ed350cd3845f457857b0a5b93e18619530cff58cb502c65b9c22c62dcff26abb8798579fe36c69b3616a3145f4e116334c2854d26a61abae49d213a1b634d570ab9532756f0b71fe36d6305b9a655cb19713345bc73d5717758ca90ca9c23fc3842a49947c69d8b0ca9a662db118f3622654305ba864d454cd30bf13e54c2549ab2a709d25a88e834d5b5f46c56509d6542b64ea6a33a579ea8f9a65ecb682751f4d4a18b78792349916516f21c655573a43fc7497758c1632346990218512a3851f04ca3ed88f20bf23e34c8111f28ec294327432a8f8bf1571d23ca6aa698631e0cd37ec7b3a6c42fc51dbf53463c2bdbf2de13a10a10aab97e32a5ed7f31e2d221463db10856556f0c31fe57b3a358b29950852f6186214d367434c4285f46daae54965264b18d587093a1e651ca915734cb49635351f16513214a36c8517b53455c4c94d0bb21457b2aa19a20b197ec79572de09d31c2ae4c9b10e113a58d4d2fd1f0c31b6508d586d8c358d433b591)))
(br 180
(k 8 14 0xc98c8b620cd9c22bc54ca39a64a8699522dec2b3a31eb1858d9153432c62c5ed1f2fc0852fc8d29c1827987fa864f8334a71932bc2de214af1024e8a38af126549c21c219aa684b8e228e3fc3894d2a4b114317e13a534b11b528e548c136cd10a310225c5fcbb8ce10e2de408234b1142228950b11c4e28f247c8125e1a6688be8d31142de408bd93e468978e21475fcb7b8a32e5dc9784a98525e5656f0e2ca93a0d7a865ec5791a286b784a96e34cc10ca97758c645471532c6cb85dd635fd4d30c17f51c2f6cab3a4ec5bd530acb3abb93a1b61c4a90ca9b61a6b285f8af32a594f30812dc33aa38ff2b22dc8d1c50db5945fd59384850db2f630c595970a3862afa7986193e2765b8ff234c10cdafea6aba0f327a32a0b71c2b18c596f30db14bc711950ae96e63ca39c21c24987093e3161a6798b19fe1521165b93e32a146668ca965644e1204850c3304b5)
(k 9 18 0x16f16f58cb71e62dee5858963199362b28d899913a9792e2764bc614549fe1321e63fc27d473a55b04b9feb8812eb19fe286978579e6b787248988127a12e2059115217e4f9e6abb2a1e65b429a4eab25942ee51c6d9a63056f2c6538978ccab21e61467082a55b36c2c56312434c34c4692e1470d32b658c6b644a926438455cd30cd19b6c4549772dad5897ac6a68564f30fa13e24c3e9b6608978db29a1622656504cb32ac879aae1b6594b1ade1fe12e9795e2b236c97982a19a209d6744c8aba9a1a6e4a3e55d99157604605711571a6b79d20c556cb78d326421c34cab8bf95b664e933423e69a9a1815642b24c99d5bc2641976adc916f34c34d816755b157157644c08bdab2a693aca84f8af3040cd2868f9ab176979572ee1d250d6f58c18232e675595bc34e8f87051f0871ea1a630434cbf6ecacb3ab7ab61bd5bcd5a865345dc3056f4bc564b7afe33203c98a24c6657f25d2f34e14d3357716d1a650c4bce95bc5bcc158da301a6c893d5bc376b7b56b28b7aee0d35bc0e93229aade6959b057adedf8d2b4e2eedb8d9afead81d2adaee23e23ebb9436445ddaf0c50d2b36698adaee2eea1ade17e334c8b161b33857f55c18b3152f1435bc3d49798b69c2044bcc51c2bf97758db130c644cc8710c56c4ac8bd827d7b55c3156f0d7ab230d431435b4c10c30b730444cc51572fc2651f56c56c186ad8f228e549770a955d4d04c9fe12e3624084b952978c8aee0629024b8d39525dd4d05657772cc10970d392ea68315b15bcc358ced0d31e623e5fcb1a9a0ab89930c9d1a62ae5bcc12c66d8124cc9812742843157f18162cc15642ae798cda8e8987986186910262834ab79862c6bb8b7aca5b86c4c13329a84085f8af30c6d9a618a2dc2dc618bf3341c41e6ab9476644e9632d4e13a55d))))
(br 105
(br 180
(k 8 12 0x6c56f3343343355d2ee0c12fc66b0ea9865d1d5bca716f0bf1ad5bcbaaa65a96e16f33419d2f2c8a3a2de2dccd385470cd2ea1ea644acade0a93145a8284bf33431466a9a3043d48faeabb8284ef0ef33428c972f62fc2e64b97b1752a4af0af0609422bd9d5bd4730c1916fc10247825c8f3458f56c0976acc3b1ea986acbf23ebb8578f50c564c5ec3f8468c32fccd04295e5aa8e13a10a4f4b504696a7a8d10469a56c4ce98a33a1022545645b94722c853344f422c5b8c3334ac982b79e630e47c4e8c3b1e042b1e274a7186b785bcc3304174f51a22e647cb28b18ae96561c5741751d13ab794e344274c33146ac34461b0e0f51826196514eb7829d9b28e8f87785892e2de438c384a8d8ae63165cd655bca396329d8f334db)
(br 190
(k 9 15 0x27429ccd0e92d41622ba334304995dd1d0b18af2b65743856f5dcb52dc2a41cd572f617b474950c515d47c18a5f92e18a5786b4ba98ab793a0c8850b36b7874a3eab96a2ea7a82b658c6d3a4ae8a68d8b625e46d5bcae8a6b026283b98214d314a90ac8732ea5745484cb026293a2b24f4a68b7aea604f55dc5b45b5732f62f647d570f55bc07728cef30e17e56cb187ab0e47855cb2b3a2b67a9b108112a749755bc2dab783a4ba94d2048f14d29d1f5dccd30c2a430cc109d3441525c86193a7a85756f2ae47c47cab861adea382656f18760456cf50c313a29a5495d47c5cd6369c15729c5d63c2645bc5bc8f9863caca62855d1d23e29247cab9622de63d650b1165162ba94d18268853aba0d3ab65cd1f0dfab65941dcc12eab782851f55c16277a8e6199a6d8658575770acabaab95e07f2bad58ae8c3326a383c6c598664c326ca875d93152bcb6614e2ba335736fc29c25cc88cd6c4ca98b66d5715d099162d39475ec654a3834461ab65d5ab04099a2a55714d2aeae8abb26bba3e04e86198a574548f50e92d430c5a99a8fab65d45dc12e57466a3eebaaec382eeaca8e0a9344334c996a2bc1328e92ead8adb0e09718a57aaec78bb83a4af30c23e5885646d13a618cb31418a5749e96a16a60aca16a2bc2a46089e96aa1840943314574caaf68e86293d3224682351f1965e43055d1753442da5189730ccd05d49d30c668b52ca2b24c86693d234f55bcf3)
(k 9 13 0xa72fccd1535bc284c10bf15e5a80a71b12d4b72fc4d447421c5a99a5b9595bd530b7b2205397e4399a2a65b45b96aa39c218f474930ef17e2de2e4f51912ea2fc5495d2d455c7aaee14d3a43a5351872deba8605772deac98a17e5dc182b797723eac83b96e6683d423abc94d284ef0ef0ef2a44b83a419cb12ee7799aab8c896d08e97e4e92e2a5570c114666a3e18a16ac08a92bc474ba8ac975334d696d5bd4730c2bc7485490255cac97e8e8ae8ae97e126644255594751f1531a54758f1911d2102344286a9b5a8e88eaea5656f16f1a263c5946888f96a63d750b9564f51750851525751f1355bc5d58f0234856b4604b788d152574750c316aba97e17947422c9d2ba34ac9ab26284a8548349462ea5b97e0c347c3f91616eae861821d470b117e40b220c151c8d34416e518c790e5a99a79858816e539c230c9d1523042a4d108f8e630e13a57461d4d47da705fb0eb282858728e2ba29da73bc474d696d11d284b2850abab782de535a714d594a71a2c798a1532844c85e5532ca5c88f84eade6181d49d29a689ea06290a2844196221c3f8c395747c67416e4a90a594372c79473362f2a9aeab78b2847c23e53897214b116f2cd9110e688ba8c116f175162a39de47cc3334db)))
(k 9 14 0xa6942539527082a54d30c10a66414721450b224a8a39523029e95d38414212a429c25b96a3442142a65cd870c38f25bd6502e98205d0d23793aae84e9a26d8ba8ba8db039a3ea693a618534db1865884e8509862ca5396e2d45742a653854d2f27616eb99160b53ccaf06db6253563214186ce94d16f0815e45a90a3c9c2628b787910a51c3c8a92de45af213b22d8708b5745ccb196f2765383c9472de102102ccaee16ec38204a109518a348778a916e6593a2ee32c28547534196a39775d451c534b698a8f9861523bc518b996e16e59853ac619656cb79630bb94d285730c51965b5750a69732c65d56d47cc33fc23e5ccb298a1961965ccd15b4b780c533a4093a1fe6091a30d7b02057b234b68c361c09d5ec8d18661d5d16d18a1e42da548c55d4214ba9872dcb53cc28e1e41e4a71a20b35745d674102bc84589507915314640b325a8ccaba12f2dcdd850b1ec3851c9f1466890a0a763ca3863c5bb0e51d735341fe204850d11025cd4d17730d63384cd))))))))))))))))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro c hl hr h0 e129 e130 e135 e126 e144 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e135, e126, e144]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
