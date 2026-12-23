import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central words (distance, word, colour) (4, 11, false).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
      exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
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
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 0 238 (0x2002c000000000000000000000000000, 0xd8050000000000000000000000000000) :=
(br 121
(br 134
(br 102
(k 8 15 0x8094a4741264044e4a541426d1d26a578990a51332651107701a487254978a324c10e51c9999e4783b83ba4a28424d1b0674849b32451c5184cca52bcc5054932608408a51394445049f8a50a52a577131272504294a0a023042728da220911c4628aea384084fd0113555c888ee25611c88a8e6788792e5983049091155c8592b55c9190b25e57c9f8af15c1fc4bb0e0a34b447897111192998968ae4e5470a392ebb82eea389b4fc578ce1494bc8889aa2a0ce8e92b13512e57ace152324192ab8a8a424bd230a799222a42ca8aae9594721cab)
(k 9 21 0x870a309698a4496913525aa489912d25e5e9e212f3c49104fd2309698a9792b3c559046c93091524c94e44bc958c925a2d45da0212b25a5189716e21c9c9a208722425e9193226a808910870a710e979052a45b89788284bca92f45aa462dd21048ca925e9097615f2dc4fd2f0bd14d484152ab92f5052330420a889411e24a43c52f04388b4aca193f25eb3825eb3895146788b72f42dcbb16708d926256418792dc19d2f3054f2c61522a255cbd90e0a94bc80889242a28ab84fcf11654bd452225e82f4712d42f44445492953cb70a912f3c4bb5642ae2ae4fd2305eaae0a9294872ce979e22220a34bc959e246c444978499522220a54acf121d6705e9e22a5570369425b8254b73054f314af0b184b2a4858ee28aa39112f44b8a7136152244ab8ab17a688cf04d8ee122a383f84e87726ca71472f41344cc9789d28e24c26648497a921dca712155c9b03b9363e9526482a52f242105242bb84da8e55cd11763545e96609b3442ec4981dca9126538a3135284244ab324870909a213a6491b2dc35421e4fca3176ac8549920b321e3249cab22ec790b29e2514bd03c4790a926a26d571dc1e4a70648bb1dc9d0bb23643a5e24a4e4a2a0a52851c1dca29362142ec46c9b3552f064922908b73042ae4d42ae3c9212a4a784f893146264b72f42425e97620a294aca7e1320a72a4bd26a978a883ca562ae26d2f13a2464bc949524142f448d570a14bd2133caf4c4051a965e4b4895ab25e85e9a27884ccd118a4882f4f11a25a89982b25288d95e5b9e21673c5450c52445148753c3c4998889a250d3909916625c538958b4a662669c81f44cc9b2dc2ba9e4a98211b093305011a22ca1352f4af1a22ec608a5959266a19e212618a57a72978688b39431672acc11432f5210c109a89a94a7883b92214e6097a25c43829d2f09b29e6092609326d4943d1d))
(br 136
(br 104
(k 8 15 0x1594b4b724225a588ab9662161622ccd90b1274a514714a304c495f4e55d2c55520a1365290b0a54d44285284d9624e8b7085852aa64d84d96e9684c9553053102950b2c49d8968852425b8bb21c52c8d8aa8b74e41469c83ea961e53510a03a96e2ae85ab21b29aa420f229a908ab30426c4e821c9d4d42624d94b135234d910a0f260826d3b4855d2e40b717a3c822537484951212c44c84d5372e412a21cb716604aa421e49b2c45941d5352e5390971322e45985b89c92125a2ec9526cc114a8e80ee859624d41724849a91a57c3f90b25a4e4ab0c1082956294b126c2e41fd5f11b11b4dc8789ba5a4849b15f0470691dca507f2845c8969022344e49692b2ad352cccd)
(br 94
(k 9 16 0x9a88aa1616e22a22a9594b2622ce8d92313516e9992d03988b15d5753caf04aa6a2dc364a34b44894a14a2dd3322a484a88c10a30c4949234524c526a3b84d54f19c1e25196e15f234a72bd3b1690c1079093304af56415e958b122408a96eac9511f49905395e39878a6a169305491374845e44c9491125284f8ab12b095524454a8aee3047724218a9b9228e84883c83c811a9b9571e4b148445415e1e9125e4a4922a88488892b212222aa491a5755f1820b492a0af22521142608a30c1264b726a7a8166488488f22bd510c508f93b2dc5392b454a3051a2a4284882dc27d4f2ae8a94715143ca32962c55d0c522a2662dca0a9e2668f9231510a353537051a5616e9ba3a1464544dd1d4d42b23c8af2a22a25894b4ecf109a93e2c44dca394b266518999512ac22caf0ce11a539b213e13e2157715725624a9987aa6ea884dc369ea2dd6d16f2a652c959332ce8e88ea6a1462ae4dd5115e4d53b02dd574ed0b484b9)
(br 144
(k 8 16 0x2b2055aa2ac96d1c42ad0b11a33e9a97211a12e408ab13b13b4dc9b04a91a578af2763a8690a713616e4496222c3d8aa97b2da5448109b24c2dc7f09b2662dcab3d452c1125b854c8925537474c109f1512c442c26c8b2da27c9b8b70ac90a27c1024943cab22e95554425d352e422c26e204b90912c5511661fc0f25ca6a1725b822cb1254f50588b726a9ba3a6783c8baa6e6489d8409360478b91c55121626cb11923040beab84585ca16438a8a464cc9b8ab93623cab12a0a12543b8b90954d4a889b2bc29211aab90f09b59c3fada1369b833c711562344ec9b97226e6caa2102285352cccd)
(k 9 18 0xce439752965ca9e4f88e8af09f16e5088794f26e5c99e11f2bc2e42e49d09f0ee55caf4ec2e48b23a62851814aab9424ec47d1b0991e4af05794a0972956715651c9b9b26689c93327664829e6085c89b9473345f0a521cab05703b96266946146262334ab32453c8e98a14e67824438a9e2c44c89111c9a8b919e0e223a628eeb389a92e29c14a628b10cf1c5570608b959c4b8a72ae4695e0732bc5c82bc146244af3145c90ea7853cc525a0d92e53b29633d3727c1463596e05502c45755c53c4890e6288d0cf2dc6c95e0913151d19223a08e88d2bc8327618cb730433c13b3046314a28cb73d42646784b95615e518c91826692a9583f89b93b0fe43c910b93c48a84d89904ed1d14746c9b1371fd3d0992543d4b130428e4ec9b93607f4e55114f049a7a8791a1364dc6355114f5ec4dd5f46ccd04e4a34ec43c9c84aa2a11b4e537474455590b10b14e40ca4888d1152044e4b124c2364894a6698a2b2060936315374e4ab892aa251c4ed1f0c527657ca7a2a13e51ca882953713e62a5a0990773151d0528ee25ccd052937335250794a414a66a5a87aa618a27652454c3687f474254f53042144e94a04d9823c97228cb70254f51222e43d47f15e6085b85b8a78fe3c8459626784548d12511a29e3f88508116267aa266828d3b0cd24428cb923a13e1fc1fd5716e096a3a4a8cea78ab95e62a5607893b23a3c89d29422a988af2842645798a1462bcd913118a2745088d2ec25c56ca32e44ec43d4f13914f4dc1ec472944e4a792a26e5581fca99651e42ac690ab2c64ec53c9314a9c9422342ac26c672e4cd4d4b3))))
(br 128
(br 144
(k 9 13 0x162162548bb1374d49799e2c425eab93f26e6484bcb13045899e2d4544b70792a22ae9f99212a4549f98216654c4f8b54dd3b12f2ae4dca693507318228d3b252a29360a2a526782a4cf4bc5882a4b113b25e94982046ace9da6a2765b95e0c1554304166608af2dc554b14a4408545592ea22c5758f5cc775649f97b1164d8a897511625e2e63b860a765ec45936be82049d93f1424da526482765ec9b142648b316a2bc55cb74d52707726e26e26e598b716aa485893b49c2925b8874b414e499371372ac1664d93b2dc08b50c9b0b74ed2705d96e1dc2ac8b2bcc1053a924dc4d4af1592c4cf47412aa28b30a49025ac4bc934745244dd1d33c29a42c5352f5549d82bc89474b10cf03a91658852527162558589512055909789dace5989784e52f2a4af0a89669b8578cf55c46c1364ed8f2d69f85495e58a0a1260471621fc469025189391608b15a829551265482a4a326e3049385247726e49cb126c0ce978aaa4e4dcab324cd)
(k 9 18 0x24e4c4a292d0bb0af3354114127e6489c92d51c4c45254509f99293a5227a52427a6a8588d54a45254116e1aa52a4e1294fc4fc5246c94a978912ba9889395e2da1b2a08b1046aca2c54904e56d5254d334b30cd12f282252528cd29a515490b33642dc6694d14d2952d3442dc2cccd15e27e4bd310af53c10e5b8669412cc57a4e958938b484da3612a489822ce1562d252a4e6684889389916e60a8a16a9685689504a9824b4b10a522c4b9120b149d5933433cb515f26e10a2bd271274ec9696624e4ec5452d2040ea99949254c12a21829688116a5ba562764ac50ca8a5aa98264cf4d41664b49a99e2dc5d93327c182a28b713724c1762dd45127544a98938c152c49d371dc304334c694558c49d514ec2dc514528b51762dd4946c27d331290b8a869b9270b096a2dca68c15252d3451d05789c8a29666694f0d934412f2a457a8a28a2bccd14514726c4e4a2ac65984894516e8ea928d9354142ce2dd3511d19a33c4f9351922dd2b053c365890a34ecc94d44882645ba6a49caf23a0b749c2d4234c14752b19a4a809fa6aac9364144d5671462453b13b4744eccd23611d2642763c8a307d4d4d506933429266a822dd272cd15145010e5899a51498a564bd2d13b04ba5252895a6214a96a7e13b53d1d0cd0a53244a414647851a9264952182192548b529c5b80a513251851936549922dc770cd0cd2a45a8b7204256648b71824a82a25149b0991026c9921b2558b74d4162a093d13d2d4558a4a3a16a9a82acb50a52c52d028c7721c9687d09b1e43f8c105b2d40ee4d90a0aa4b4a52dcd149d0b))
(br 130
(br 104
(k 8 13 0x66aa21495140bb2a455922988558b13351f1362921666685494f08d1265995215a51842ca8a625899a26214f4c4a9085952a494a8f89b4fc26652827e27c5b94a9d852a6221ca94a423e0eea4826cd9151137504a91634d4cd2cc5d8a496e8d852466a365d43c81dcbd2923355147417ab39371370a316e2cc9b4ec28c8e90e10b26e26e47ca92449f854aae2dc1cc324398b7116ab8b5a6e5ec2ee9b93e4da621670775dcb310e2762c4970b126c2c49f9460d22a4ad33521)
(br 108
(k 8 19 0x4f8a508d0fa55c990abb128f8ab9671c5510715842fa979590a948c9a83b8e2908a511f504bd054a7e24646c2a41c4af1dca39372f42ecb32444d84f84849993f27ca11212ac2464f85789193e2352114a5489f81f5292a455d212c4f50a095e4549195726ea7848c5e9226480fa5788f14e5e85793e13e125324a715e548b34ec2cc19c9d8a795724c43853c43a2a4f95e13f4ec4ed39294c510b0735449d8af0a111e26cab15124a16254449457959126a08a0a8a9f89fa7227e978a896746c20c57a4615e25e438a8aae28c324770ab25c2ad37484a90ab04395e15e26cab11e2462bc8d9425488d98a9a89281fc914dc27e3492f02bd2f29e4ec6722a1dd6714f15c9309109fa822924952f24c8fa8e26e2369a9252424548112525c4fc525372420ee9785453f2428f9232c44e49194727e4bc4fca7a3e454ab2cccd)
(k 9 20 0x1512bc9d8b14fc4fc9993b314a922a0a893709125ca39294942c4cf1662bc5d8bd1aa5490b47d3f22a4d53102da67aa22ec2bcc52a41575446695247c23e5a4668b48cd4949b9572a53f13f5153122aa4833492a7e0b10af3153f4a49a8bd504136a489d94f2469f84ed3126e2922bc43a4646ca926a9c8628b109f9524d53113f334990314a926a2cc8aa525084d43f9ea2624d88709a9512cc2cd5911266850c8b12a2344e45588910e668b393e5785987a97a29c5789b4ec2f44d8792762bcb71760ee24c04b224775dc112a2aae0934bc9d94e276ac8bb89a93b11c9b830a4626a4f8578a1a4615eac93b224f505784992227c7713b2662bca70914dd3105dcbd54455c539670672cc3b88f93524645834ab25799e15e4d85789185088d2926785795615a4945d54408321c3b95e15e499371849c82bccf11a4499a11a07755c9d8a2a82578872dca90a919e24c2a44dcab97a19e858af1264880f24694909f15e23c48ca72a4bd09b99e21c4b8a950cf507a9024d8b70f52465d81dcbd0bd4dd1d05788b21c9b8970972cc112498bda723b849897292276a186904daf648c449524099a58a421364dc2a29794e23e4dc8b1372dc26c8709b1620672ac458772842c4a31372ae5699a1462244d8ad51428c5ba7625213913621ca30ab93928c99a422dd3b0a78b147c4dc1dc539222a22848f93b1f52109121c4948f94a4d44fc998a28b148c21455c53937245210b6aa28f8428b115126da1097a4248ca791f21c5288faf2266b284da52a4a62055a3e48d3f23614247c23e3ba4a46c21ca3092a5e4da92151246bb8a890e2c49d8bd8508ba4e49b484cd2a411526d3b2542a41531254fc9792307726e90aa22ae8aa624ec912f4c9)))
(br 138
(br 144
(k 9 17 0x469722b211a4ecacaa242d3f0c12dc3341eabb9821ea4686c95e2b2304468b728a5c85b8b31029daae0b3972544468a133409f92255902136ac87715922c4a9829385c85c91a1724085a8b316e11a578bb0752e4a104a95627c408a291a08b276468812e455d2736535013e26c55855aee5c87759c13e085524cf2e422caf09f2cc9717615e60a7e09f9724082ac0b75649b11a40a92149276408af50cc149d290a499e2ce30e2864287720450c59cab3d42dcaf1675cc9d90f3051d0d91350a73643e8814ec4485788d0af50c858a28499ea5b9820e20d25b9421572bc2bcb726a98822450aa22ae505432442ae1ed590ba942ac8ad56459982488af06f364564810af2dd412160d92bc1ec911570bb922ac955505230b52822c2468794d52703c8a295556452463cb9ab2112122acace4ecc149d1d0a313517d216ab94e26a338ab96e19b4d52717715626a5189394e2a65b89f56429c16e29d432924cc9a8a4a7693a3a08b2ac5189f040a862eaab94e1025b83892514327e49cad127244af504b92f4286ab877033a8206759c8b2ae4a49a8a09364ec22c43929276a1843892828cbd5243b922ac81062b253a924ec519222824d44fd3b0c1112ac93629221ca120421c4d821d4362426c5188716e9d8acafa1160ce4889b09b09129cc11594fd4126a4aa4e13b21e4d91f09b4fc42d274c409149c439560a122c9b08b2b426cb70286939592f48b1422449d94e02aab29389b1412dc2050b28cb9019c459222725089c92a558938508b95649a93b28c11643845957081545272b4204c1334c9)
(br 94
(k 9 16 0x18a49c4ec938c25643883b857a4e4885652709116e12349c5b95ea098224e4d40ba6293511a2dc16e1dc93ab25047107116e4c8164d9524af1490575645049d9232bc4ad1d244f119204895e524f115117209aa1e8e83895e244f10a70711729a9b20912bc5c8a131427c508f12dc48cab9e2578b9102544292789222840692bcd916e6093149d590b9324790c4a824ec98885885a621322b21e49fa629a85390b16e4ed4104d4ab5d44c49a94102f956ac992939721322ae0de515270992dcb909a9721e42e4574794ec4752b055d314d4992bc1e43b8a4a4e489e210b2e42ce48848ab24b52707314e11a5049da4e28a49c772bcd928c055a4ebbab22825dc4f9b259c3c53b0564aea829398212a2a6988504a9a924eca2871127167504584c526aac8182c08915048d07124e989b22824ac9f95714149cb38a09494ec4ec93a6a16e55d533c4af0958912a6788488f252498a3a0ab2b29388594664854d312b25442dd493d53d)
(k 9 14 0x47ca4847cab2926693b0ad16a29c5d8af09dae2389b20cd364264af2842bc5d9e21570ee314438a7264334c94e415e3153514109aa76629b24e4988518874a443c61c25c6910e2dc790b728cb927c1722846683494559c5393e2b4668234951725784f9766c8508a099a64a6a45828c6a9723144b8c103c94e53ccf12705515921cb91314f4609561921924d44c52711a474ab19e6683c4cf03348e8e25c8d91824c862a52578628b902e4c559c6790e27e53cd916e4f8264ab13e15e46821d491224e4c90af30419e9a9e2474954ac2445184d4d525203aa729a8755644d49f16e235291e4b913b4f44a81492ac4ec12527504813644699a1592e4474408933345b93d4c41e42bc9508116e3155912249c8e8b91467884c4991394742a64fc50549264951aa11a12a4c8f24a42044ed291571494c49d93f1e5270793143149526426cab04d8f26a89881f4952049483fa3a5bab21262929388d167474cd304b3)))
(br 120
(k 9 16 0x58ab22b29a97258ca785188b4a426a62852a52304688bd05ea5e4d52149c204528948bb1272f4a68594a197a97a920f2146688cf07b2e421c9f0b94bc27c5e9769a82a49126a908c14c426a27a28c4a8b12cc4d44dcb316267a3e48449c1c493ab20a750d2115954c26e598a720411a9bad61329a8155351351c456527294bd01ccbd4d4934744ac9693927a26a59852a5a15294858936628a71492dc166a492d30426c969a21b25ea4e0bd26a9e84d53d4a4a085785797a2ec2f4a74bc15e29c5da5e5285490e9885792b18209594f255691621e45c97a0b324c294b70952f4d14744742bcbd16e90a36068a6a4b4b72562c449c2d44eca892d2ae5b9a227a9f8345274d49b12212b4b461c9f8aba5a26a5ba8a2765e85b92d1492f425a5198a9394a2e41160ea9a97209a8b71d42dc8d3452709f05491a67a8a28a22c2e4518a749cbd4840ee2952713616e23e13f2ad273444f84bd354ac54c958509164c9212e426a5749594b1352563e89128c146a393f0a349c294a713e9793d09114e2dd212f41a24d982988538264bd4ac5b85a8bd4d42f423e4593b13e9a97217a6084f42f4b3a829388f85690e1dd510a324e59d3b05e9462765ba9624c49d2d34450c555271264b5214750b)
(br 142
(k 9 17 0x1829492d1394d4b302e4c50b112660860a62334b312aa48544a183b8f549c96893149234c117227c1bc3d4a8ab209b2867a9624d44992d33d2104c446aa20a71cd430a68b1182408244c1172aca4e24e9aa425e8529350a193528ab392d09b09509b50d491494d53712d26a4386692d182b28d228a26a50d2d16c524528cd15f2a2588c11dc0b32644e4b1176a4a4e2525649a85652712753d390ad0d5146488c10972d55147c09f2d445ab20952ec4f92228c24e488a1a6e378598a32042d535091294bd3444c40791625988512251466a925c898a561494bc14e5c97a2dc16e5ea6e2a266a420979665c8bd26424e578a88d3ad658ca5a6e5444f52752453cbb85aa4e2c5292cc27a598cd5ec26c53852c9b9665bae204a49b09353c93a9259ace0aaa92a097a15126c4bc4bd512c41dc8d16e2da525371512f521304166485370a486f59c4b92649c57c16266895122295491dc234bb04d84f45a936a7926484b70b314f2dc26a9b8b70b149c9b05a9662dca54b41224c949172294bd3451b0cd0a4a861725e81f4b92765252748494822d2716e05ba4e53895156908908912f4c105ba5a16219a564ab0b917a488c107f11e5a85593617a2ad2d14a0794b4254c1089136112348a52d4b749c1164b4a32ce14a3b89b16727d0f3450b)
(k 8 15 0xf2a8a6a2944c854849c548a397a58859951304b119e27c528bd4bd4926a9885888d1723349782c52d09b10e9793e25a4a84b49885da6a5289f0a912d49cb1132599b20baa6e4b498aa24f4a48a59492a45254324e1712b2a885da86112468bb9272a4bd05c8f20a31cc28d272f45d8a919a1672a24f8b319a6ca6a9085482c5232561233045b94b2f42641829396617a2bc5895297a622e42924b4989620b10a5524b311a2545253f534d90a50508b94e45d9b219aa48b717a4c5350a909b4bc5782bd6715a4dd3516e24615e5482e4af4d4bd4851b13527e0a92c4bb0a54ac2a4262439762c4959aa1769085896a2dd29))))))))
(br 130
(br 132
(br 91
(k 9 17 0x9c9aa2a29293b2824c41aa41a3e0eb355230a8a4646c3551f2eca923a13b246548a118a4f85449d87a9025489daae504255110a0a5242c9b85da46508a894111b23a48c991311e44e44c93a1361dca50a920426e8d843a4650a9212916d2aea8941262548a514711526e4ecab941574a1043a4a1c45687d19229571043a8e4ca3e1472343ac3d5771369b88fa2223e8a8a7a820a51ed3909b94758c53d6b0a291a8da5228257d3b13b2528585284c94147c282409610f29da3ab398e13e28423e4388d53c8f957106638790234a913e6984f8f2578858c720431c31c8728431c9b2b48e8b591f28648cbb09b9761374441f45793e2224ec770af47c8911d142388792ae6283d89d9571429b83d93b53c53d1d04aa9e50d0b0a8a763149f0a913b2551f3252113b09f48c276919375145551113715e8d8a782951f4449b82bd1f6244f9614f413ea2857d554ec27c8892351c2a4578a114a8f89da6e9488e8aba4617612a8e89f4dc5144fa761422ec54a62a481b51b11f2962953113129a91854a921654a48da8a25248d43044a3e234c091d0c0a3a5789f08a92a888444955241ec8e89f295375c42c69b8b19454ec12a3e9492ae27a1ecab90e514224bda6e13b474af47c4dc2554914a5148e8a4a8614a57a3623e0a19523684e15a1e8a18fe10a2223f94a0da578a191b5152959c30634c3d91d0308fa1d4c94eca291b04191d1f421cc715e918142255490ea2b4af15515e8885fc5793e474569434ec5ac4753b13e4da6e1774dca793107d4ec57a3e03f9422544399223426c4395a20d57484d1)
(br 103
(k 9 17 0x691b44fc204892621369ba42049a3ea0a0606908d234349222953f0a995a47c919312b487484294a08872a69c9520a52a4770468a113624211248d492a53727c2a224a54a7e23aa79210a5152152568a147d0304504395a15aa995226e4f84889b95a4d84dc9b474d12bc0a911a8f95e42c918a704f89b0919225488b2bc08d2a44f88b14257a429b9472ac4dc26d2121647c9f8858d155c4dc4395704daa29095a13642c3b88b2942ac3fa062165389e94710e54440d2511f4dc46c53ca3a069c8ab88724a57d3114527e9184e46d28a1fd290928abaeaa8929484a93244fc4b89193e15323627e8f92227c13e9f94126e9089c903284af0c913727ca384dca492292890a822369e81fc48a3655c55d034e44f49f93715e1223d8a490e1222949747c24a4f9394a44fc4f891149485232a4c51232520e2489710f2122a489c81dc8f9923d94125248d3923c524a094a10e4689492e06946c9b9360f623c23c1ac871dc1ec9b08d2844f4692445241aca127ca901dd2507b4e44d9520e2488831424e851c919524fc274d99774dc27e54a162942448d1425382a44b843aa211a47a3e2be4f4a380b65490e1cc4185491a25d1f40c4dc8f8a89061524694206b1591cc4ba3e85822a485372848d9365698e0e226c10a5691a24611aa383f95a13e9c83884f8a251c4d85691aa894228e484126a38a8a728e8a3a4a4c434c54ca0849a7e628468935442947347c2148f86289623e4983894a03da421c427d493141cc9b4453713f08894931537137151514a794723523244282488569420412929b82b2a4a6e4893609d24418e8a95a468989a640824a096b1a3e4849c91b246488a709303892347c914dc48c4fd3919c4dc3149e9222055506d2062520da0d2a2a3e48c928ce31c4dc24a638928ce8f923245470811231fc4d84a48da9e48c9307f4dcad2a4b3)
(br 106
(k 7 13 0x28aa39524989b95607b14951c409a69d92309191a2544fcbb9229ba924f91f12351c28ea4956262439522cc292444ab00eebba464893e28e439a25d848829292892a7e4885da361769192909313ea09522461265484c8e25998a0a308f0ce5584ed2527ca908f8a324654891855a3e4ec9111f146568244a927c47cbb344077244a91162044a94e13727c13e13e9b9574948f952054a8ea291d276494ab40cc9)
(br 98
(k 8 17 0x12212281a4a1529193e04449f1429b8872ec9da4224a0f69090b09f1269f88728c13948c3d9222229d94104f90b26e4891b13b2161a5252a45084981dc1c493244a096614748c9b8a0a524f851a169f84dc7709f24624a4e42e292aba26e0ee9191f164910912a4b32ae25c438244b32224a82551f2164dc9c8aba464754954c27c1534dcab8974949d922284a385c49f27651c9ca22122272a3a3a23a8fa0613924411d24a5247b24447c714ec4ec50438a3e4a50b05c5252449f0611471647b1391fc3789c91627c438952444947148c07b216475495842929192523a4a5710e23c82929c92948ca08a0a3647ca101ed7148c1eca09294ec1dd0b10327ca931ca504e91f15214747c9491d1112ae9198e0932cc164c74fc1649da061472068e85089f966918b092311d2cc88a7627648d0b0c70932cc8ea3ea488e863a224a94a27c99)
(br 100
(k 9 16 0x1312c29f9452625093d13b55c2452512551d0b15304c8f62be4aa760ee859362ae1fc9fa4624215348c8f84da766389d9461311511c422c9b40c3448189d0ae428485371fc1fc9b92120610a1b53b2849f13b0e21fc4d84ec57d034dc26d4714e4f92613b27c0e69d88a93b4fc49490aae47cc70c724253a165682164589b1260fe4fb062e218427cd119424d5706395d42c4d94329ca509b9431c48589b14e4ec05f13f53c53a164ed5709f21c2844ed434dc2a69b93f2764da4228611d245471361223684d90e12642ca315128642c7f05705742c909310574dc28e85a46ab9a209b26e8a93b09b09150d250a8a864ed2128e13951d1d0872d68f83aca889b14e5bca789290ea991f1fd032ac2c63f83f83f91f54c9093f48c4dc2a29b8fe5594705091127e4f92111154c9b2ec545372964c4418488a318e21d5f0934fd0328e07f27c55a5228631c9f92526e13f49481a629d8a38a712531c98a1605f51c5187f14719c40ca987f11e3d87704b0f6638a397629e49840c34a8e4ec1ed5321d1f10b06911f18c24a9d91f1ec5098e24c24a339372ac1a4bb0a114f28649448a7e4f8594948e228aa893115a176429a29188192306924d1b09b85ac5dd3b5d492aa23d8948baaa22ac2ad7b24653d0b081a9e4dc9f12513f23e276ba8835449489d90327d53484a9)
(k 8 15 0x26e13b09954ca391d2b5030ad28e5989089095e0ea599b242c4e4a395202b91a28e4d9221223f8389521b22525086c8a148c88833a3e5d84692e1220fe4d8972b4234174a921cab84eca194723a2769189089b4fc26ca19472469895a2345499a15221c4487512a1c4ab8912bcd109b1662acae94915226213e2a4b33442cc1a2599494ec549a61521521a26992648c5589f2bc12924a9f891a862a49f15621cbb09f12327610e1ec911232ec5249f2a55d2222c66c94915240c2451d11d46c1b29ba4a24a9f827c5692526c252989529d8ab83f83f93e4eca7039887364509761323d87104ea9254a46af88f8aca7a4c4a489f88fac627e4f95d4a49288f94947447c9289f2a50b31ca5))))))
(br 144
(br 100
(br 117
(k 9 15 0x5d4638b115228d3b17510a0895d41b49f0952c53b2dc27d5300fe2a8548f24d49f2246c88529210ac38429362a255a8624d5341c1ed1b02148908918e3e85449f254b718a16e568499522c455a4608515a5e8a111e24c4d84f95283aa60ee9d92302f55127c4d98e9f819d1d026c850bd1123ba3a5b8a109b1a427e5596216e094ad65ba9222c518f626a1625b92616e16e3383d8b71e4639514ec2ee5587b162284548549261dc24c5ecbd0ee5b85098e9182841bd43152558b115a26c5daa69b82ed6712624a2ecad83649f59ca90548f627ca30136a497624c26c1fd5126a558bd59c628ce2a61dc2a462844aa224d6715126c28661c9dace4f8a996707728cad8bb65c28c2ec1ac5893e548a584fa862249b09b14662aee4383156f0a91dc499670ab1fc4d8a8aa62a65da6e2ea27c624515431455449884f84a49f61c585515b54919107727c448b6a9e2ce1dc4482a93e5eb1e07f53c27c26c791512556d4441123c8ba9292a2548ba9292153b2dd2f)
(br 102
(k 7 11 0x204404a883f8872b4a9077133284a48ad26c54a76a9854a462848f021ca94ec2b50b26c4598e05698e8584955115a9794614642c043aa2519024d85195219e4596209131c23a45845a6a26cb10978f642c4981f52f4942c5390870934fd3b2a4a70858da20e1423f85093b42c4d85093f1362a9022ee29c0ae858a78feab88726e4584fc5449f8ba494670a8942838a483d9255448706722c4fd392a4ab)
(k 9 18 0x1372ac21ca70a993b4dc4ec47aee25e53855aaea18429250ba12625ea989b93e2ee3d94f1545884bd7707d0ee4f83e9629f8538b122ca90a905e8eebb8458932c4284538a31526391f29e858928928f24e4a294d2ee50c3c96960c8a9290a33121ab53c8529ab6a9255cc5810e548ce28cc51250b70a931d4f085a9eb385b84d54f5dca4a660ce2dc4cca70d11dcab96b4bc2da5ad492ae54cae854d4f2ae2244fb062bad08b0b1a9baea16d07912268aee54ca18c3ad6286ab8214b712255c6390353c2daa483eaea9baa204f951266548a316d2a20ba4e4a929c55a9249419c55a9e9f816d63cc4aae0e640d7714b27d2f0c72aea785b94f4cc9b825e27ca12144dcab922216206978819623c82d697aa24cc2a29793b55c4ed3721654aea27655c2ae488a88f20a114f66c58aa2a4a5e0914ed1512f42d8713722c31c4ecba8ee0a91dc63937284498851060b142c214b6a76a49334fd3116b17529e59ca593305b97555ca78f60a107b55d8718753d8909f54422a545894fd3b1332a22ae52cb393318753c9fa7622d531492ae4dd7714926255c2dd4f20e85ab24d822cbd216314638bb16e1562dd3b08524c4ec8182497a1121445e90a3149f1620a8ac222cbd0932c426e318470672ac478bb97617a2aca885da928389b962a185d8fe28c1fca705e96750c9da16488558a318a13e0e69d8a350c50c8b0bd46c1fc5e8b118e28c55a0615a2dc29e5b96b2ee0feb3aa22a2cb8a88c39672965bada16e21428cbd2869485198a97846d2941c870428b3aa261d2f23609f21421c5b8c753d3b11641c2545d8c71022b4458ab16d17634a6e05bb0ea4827d874dcbd9331dc25ec38ba94f4ec4ed675cc0ce488ad04f96e428a5a7649854c872762c4538428912ad0326d1d)))
(br 94
(br 142
(k 7 14 0x12f0ad48c15a94926564870af0af1e42ec3c9120a78c2978792b23e96e0af13e97843894a5e498a4922565670564579121e543057a8694a0e07d0af224b707124446a6e1a629e59c3148f14624d4f12f2b43baf229c2ed071e4102a785ac8759c539074a45e42bc5ac5e4931e56115a5d53703d2ea0bbaf253ca593b26eb08da2ea5689122450c29d6d524b1)
(br 117
(k 8 14 0x1420f220444887162bf89f16e21cad0c709f2dd4f0a717f2a24f8ab4fc9795220e16e13e24c439521165895acd85b8ad19c1525690611a31427d430c710e4bcb5863a7e549220a74dc5b87b10e15a1265984996e28d2f091152122978488d24a46c9561223384bc9120c2a416e21ca916256a4612941d3f2824c5532962b248d4313f4cc3642256716211a48843952978126579525b93eb88a1894a6a2b216d27ca191a0b111a4fa6a6c8469223145b8498b70f621c5596b07d03d9125b82dc6b2b52f09313e1124bcab2b248831c2254f27c27d2f0c72452305388748c3d9412b25ac498ab20ca95541dc5556b06352cad8ee13e9f86707713510243ace978b395627e19d070634dc0a4a7e4f8ee31c06c9569f91a538a190e9182a5772460af08d1dc1f49f2a52f2dcbb)
(br 122
(k 8 16 0x5c4b4912524910731462444696204988b54d3726610e4dd2309314e1269ba7610e2bd2f04389f54c979232440aca464493b27c672a4246548112548da1232a4915c48302243690e2044fc3196e24c518a721d2f06b11620c3388727c20c4391a548730c70e61e4308891a42a4449220c222c48962568318439520a718d3703192226a494a92ac4dc2bc9285785d4dc43aa64f821c3e89f1065496e5d85886d11a1a948c911021e44484903c88d10e13e10e49aa615e24c5e48112297952568bc9295841a64893544555)
(k 9 18 0x3121e4a489b85485495ac6854aaaa88b89421522ea928ad2c434c2c5712b23481266c8c226a11a6c8f20ce4484496218a4883088511e2242464f8b71063e9520b11526784a53724c55841c43aa64896b0a193e9184f96ebf8389522c43982b8931623e85883e95236824c1c4b11f44a8f22dc444890d24f84985d24658431511245710850bb07d4bc4f9521a427c388912c5310b709f2aa184438692a44a40860670e220926b685b4411849895215234a9e152488892b425268848aaa3641e4338712821a4a90544a954d3113713703ea0e1375c4710d2a98730ae19c41c8702b58741c398c390e9189196ea793eac82144395213e4bc7908d244448c392905490e5696701f49f28655c574dc29e4a43c8891372a49f27e06b27d6719c53827ca92dd7f4ecaf0ad2aa5c4252a19510714d42c29a8b0a461bcbb09f91227ea88bfa520ca0e21412dd4f07150c27c1b442926235670715e448c8b4a420c6104f8ba08e20c87035ad65b88d1230a216c469264495a26a0ba2ad2f04f88dace9784492f10a9b96e16e0b74bc895ac08927c8515a10ea9842a5e919765485d84ec919124f847c8921c22ccf09f24c112a08612b491021c368770d6448ac92904f90a50416ea0a5e2e9760ac90a4faea0ba564a892225e2dc4f9061411ac4a4a08da56952aa848c6983ea6a4f84f96e12a092429352ec0e21a5292b4d12bd45))))
(br 103
(k 9 19 0x6884488d10e548688a91e42244a4ad1421264b8a617c439529194313540ca093f166338568439420d2588ea13e21c9102850710e4f90320d7f03686927c136234a115a4884888d1351224f82522e93e235590d25484f962b884a83c8672a4ac8910a92c42dc27ca910a50456848a222c48955454c3483389f2a45ac9109f2c46044dd59122c18508a94bd391372d63029a9591674bd0108911511f4a440491a922869c88088fa529a84d96b2245b9420931372524fc8927c4bc4f90e155544498ab0890ba4f941244214488d20931a50115508927c8091a10e10e818808d212921d1f08523433a4988d2240b6498348d64fd572b4a90a904295a9488913725e80826d4927c2ae8092268a8a2021223a8a110a042a924bc9b2cc6884289b12f12f4048f96627c244b12725489796e2161a45882b2ab94224c549365683c9390b12b4428d11cc1624891f058922568b721c0c29c8ad2a22e21a4a48a1a722dc19c4889f2a25494225eaa8548ad4042b4549a213e1d49c96257a6204d8950f20da244892bc469a2079272918b71372462dd492c416e3c89111256885050c7116e16ea49a2498ac868a5e81a3a050ab20ba54949244448af0598af284888599221592a4c50ea15e44a7229e14f22d392c426c22457926102a885790e1a418e2cd5903590e24ca9284224b10499529c95a26e48d1d0a49594dc4dd4f2ae15955d0b14915611a26cb30a49524984fd4928424caf4bd013344e40f25788912216650cab84fa6e29c50cab4e46381e43a86956494899863a6e4d88908718e4695a2a22bcb72842444b937097ac25d5550915c45d45ba3a27e244ad2c4f5)
(br 91
(k 8 15 0x9b0eb1392bc4e44f962474c509b21428427cc71e42c48e90209b9d63d4a10952bc408792ec2664d95a0aa87d53caf2b24748909b9428085044f9d61ea2345f0f50f553c7d13b21c2351f13b55c27ca8a625482ae3d97713b47c2aa4f89c8fa9788f85d2d615a9d84193e11224d2f2bc2029d8418bb4bc8715709f4bd312a40f23e80ee8095227caf08715e55c8fa62589a60f2224a482c45091d1e44493609353c1542b4978951123c93612a6987d09b27c0892149b4053b1010fa4741e444a5e254b128abc80894bc7953c9dad213eac82b89d93e428429554bca08b1276564890a792a404791150da1e51d52453c1b444a3a9482149886d0f25d94210a2b247479262514ad10113727c13eaa93b14f28a809314bc27c5d8ad504a92bcd1)
(k 9 18 0x1421a21511649c8ce1592053f050ab22448b2b4404419552a407f544cd0d22023448d0851224089506d19a56819c2b551334a10569a29a825e8099a5496605d08b26e25c4e487106548810ea214aa99a224468953640d20950871743687d09baae4fc6910aa295e10e7582ea62548458fe2461427584fc691d63454523a2448d2ec47426e4f85489b92f27c24c9508893e48c4487d1b43992613e0fa9189355405324c5710e48a9e5783c8a483c897ad2c6ac25341224989ba5e27c4dd234e51d13b1390872442bd1d4bc919d6628f509f1d611a91843a5e474bb13b29e4bc539574c42c2368ad04ec7921c29e43a060da097936368f25454947423a4dcaa9363e853c5ac49936554792922a5310a927e53c9183a83a8faaa84d81c4b69260aa9a94d4ec4ec3bad6808bb0ba95298824c9b0791c42c236a5248d1d2bcd1022d0b4042bd4326a09247428680a5e48c34c6952421c858930a306f12657a3a24492912364224408809264d4919520b215e26a5590b2466c82491249454aaa0a7224224d32b408b2ac578871a6a984995223a4c459a46131624699354bc14e21cd313f1dc57a769c99a588c7)))))
(br 108
(br 82
(k 9 19 0x40c9156451c1ed8114727cb085dd375042c2a489fa82979d628e27e4cc559764bcf50af89131c9a84fc819626484f8912f42a4ae88104e8f6489353141032c539282a1a7613727a27aa4929252494aa8ee0eea495728e31ca912950c5249498a1375fcb89554d53f07704fab22eab8abe149204564a11a227e94a6a2e2524c54cc1522ec6386253b3142a54324450855d614d426a9d9629ca4615653c2ee0bd27c1dd2f4ccaba6a759370ae9534cc62812eb18a72ea55c579014cd354ec276978c74e457c4cc4d53b26c2744d4554bc4bc630fe2344ecb194f3150315913b1d6afa46888514514c915625d2926a0c94a4c725e8584bc26a3aa7eaa885a8e1520ab2a53f0fe25e4ecc50ab42c910638ab4ecc913f15eab94b043a5e19255a0610e5d85083d92f1a221cb89521429a9291532aa51c5da8217a85a8a8f83145495e2ce1224e53714e5982c2b390e5d881a9e18e18ea08b116614e9784d4872925da8e1661524d4404c718aa38f61490916042f5610913449fa8a26a7a8244af9435c54f48d1b)
(br 100
(k 8 21 0x5549aa221622ac6448195213e2453f4942069298e0852ad15123041a3623c9d88d848a465395213b2a49b1254bc2a4a32162464988d84389348c859420929022a28fa062063685451f22c21c48d4726e27e8f9330a14bca92ac2069285495609c95248d3b29cb13344bc949230a495104a8774453527c548928a39224f8489122464a89954428e4fa6a2464585449f24c544a91c4bd11e2762a29798a24a4e84f94224628cb109f25e4d818d4303f8a290e919520912da4952f22a818a38bba4a2469b854a5e24694a7e24612a388832521522752509545447a6a5585592325e22220448cb14d451c9b92f050a8a4e52326a5485489790727d3f2eceb)
(k 9 19 0x23443889122046a46869d60473ac3ac872a42669a9ea5d93b038a461668f838a4a26451c0ea29248c672cc5393a142418994d42654311a20212248c24a33a8e1161fd1f2cc419526690b048859a4a42c8a99a4d89f8494a095212f51d1112523648d4924429d3511f1d421c0e623c951233d5352ec2ba11b1ec499232a43a99a0753349193b1ea9a8244cd0cd1dc4b936598444cd1554ecd111113f494a793b27cb118e3144bc9189789b95619c234a7554494b30419562cd6314e468790e222422c9510e11129c85087156418a89432444c8b105f0a721c282419265484452f28c2824bc9a8ce12637966a385454727624a9a899911099a22af94f13328a838a2a862769fa521552349292916d1114d4a1a8e97829d3310e15122d4515f14e9f89f84fc915447748c9f08712525e4f89b9562520aa9aa221568a82449f10e0872664694e1225494516291976091aa6aa8ab11f0874bc515230de5d855837a4627a43846c889d61bc43a5e049a369782ea4625e48c71514911110ab4cc8a9234ec48c9784bc7712341c57ca9a6e9980e22c21c4a4a6ea28a8a9e919072769f841ceb2b220eb1a4a18a15d1c48d14f1114ec46a6a26a26eafa6618a18a9b9350ce1dd234549f2bcbd)))
(br 104
(br 102
(k 7 13 0xa08b3093246a891d0d255898831a6656ab226a133404a3923295490f2224126404b32365483484895263811b24c6911212621441a5e48ca50ad2a42a4872bc134578489691d44488a8af1221234548b13528e4bc670ad55c0e28f81fd1f40c1c4af54454457a6611f13142cad4fcab1524c898828d312668e92315146ca4899aaa236808b49014fc2628f90b26a2668e9232b4b1)
(k 9 20 0x6341568e94f4f4a385ad1d504a184391f192979370ac89797a14359cc915e8e93b4cc8582aca3864a3e33d0311d4bc85a622668688ea4623e21698a7e189474a48c946c16e2b45250146c4a459cb70b727caf26214a868578b72a28f88712f21a3249b0bd14a324264bd32503544ac94112f12f46c83a928e93f08ea9255c818a8a5e9b880a1a12f28e69a3e0a897aac8ab0a54bc5451f29228626cc94cc47464864a929d85645d91a2bd230a3969246324a4a3e98922a2891848c3251b52448c57844a3e4885288d95e47d295155d12909788d92f2764cc52a5215a8fa9e23eac9352bc069244588b710e13d40c1a53f2951f11f42d3110d25e47c2b52312309325e2063d89f4c48691b24424487057a7e40c43a762364daa223e09494a21d4f16257aba027c3b99e2dd231234bc2dc2dd2f46caf0af16e15e348c947c0c95453111246c809291f49d8648b1a7a097a3e9ea6227c308891235641928d91f4a427d41173292435012942bc8702952f46c9b514a915f13f42c648b4850992a1809f08754c854c4c913328614961c4a93309f4d53b2365b824c54c9f2769885696e59857c9f2ec0648674c5372444b9564d8b59430cf126098a6e568551766493623e438998a4a6e53ca191b2ae5b92351434c2449993e26a4a44a8912921363482b529514cf0a88e29189b84d89b95a67a6215a34c27d352aa2453b050a522244d8992ac4ec5156529e025906a78a30895149f02b53327c4ca62112a096e5782922a85b93b1564d92a2922043697a2621432f5292b4324638639362f43993209b3241c44d92aa884c84c8934a47d021cd30a48ee5b84c8e236869099abe50c892a25782b42f4af1129482ac8913b2b4c90a4810ea4b122496e2b4951842a6a884c851a6ea485253750c9184dc9915a2a68fa620b32065d4a89469d9331e404d2f4991510fe2c62ad0b1661764d8af52413e5e9311671494dcab3249147515))
(br 128
(k 8 19 0x5baf61b49b4dca385ba5e989674e419aa39370a499a97a662668e9290a511d28a67846a8e34c3acb746c19e6693b5740ad14a67a3627c0a51494753746c9c96e2728888d84ea2254d3309f013eaf8b74e5114dd310a294f28e8d9334a48598e08128494826e5b92f19233c2dc33c64aca1922bd2f5144bc31c9782e89794a2c4cf4e44bd413351b12f4cc9d931524a99522da0b3514a78bb0638af33c4ca7219e166978bb294294c912f1d65b83aca796e3546486499a99a362668e84e466a662745494525e9884bd394a50d12913127454a6a0b58b595e15e30ea494a152294c916551d4512f3ac5dcc7a9e8d89f1564ec31c5249d8a52a4aea169f85581369b956264b313526e324b70509315244c55326a67854d3315333c5b89fa7615f26e648274c94ed3527c4dc222525331422924cd31149474b72a619a474cf09a99e9f84744dcaf8a15249c96e4fd1b31d15)
(br 136
(k 9 17 0x1660c553c5a49d88d292564bd2bc25e2a652497a665e9ea092956648b3019c7108d1dca4a5e21ca393b07748c8d97a246639d609518e25e819920c915f244eb14a58d4907909f266648978d340d3b05d83d9a65984f98e7a8890869031665781f44bc5893b40cc921a2cc2dcc73ac1e4a48c73d5512624e86281326989b4c4b3052a626385995e1327a84d82549b40c26227697966698bb1033141369898e488648910914bc244af2b23ad0d09d0bb1221426393615e628da0cf4bc588c94d42bc9889116e34c1233d49899e26407d4c4d32c45b8d52cc10d4c4d316e4d4bb1031031767585ba626484f89b19e2625b87a92a27426c759920aca4633c7f13126c9131c794e41425282928d94a264910d3524c5294525510c546c4688d9264884895600f669879525332364896206785898a4889d05929455a921312c425e2c94a2a291aa60fe57ca14e4b309996225e9c8994d44d43f9920a551c282679530a14bd3915625e25e9c91b1324885599286825ea889d931266b48438a793151cb11492ac4c55924426a3c8ab2b23a84890613151c55869a5e4c84ec4c54726e5385893624c29d2f014a3ba5e5888b28c4cc9b92f2acc940ccd0628b31492f413e1229d97a4c82761c49111a5e8b7224af0c71322dc5ea6213b18e4d84f903166579420c71765089912313b26a4cc5552357c2462845253327cb72f4eb0b19391392ce4d4cf2cc284c713266825454cbb1322365b9031811422665d98e758a789f1164c413a5385453b2dc2dceb31c4dc98a064d827653a6a18e22c9b135544cd0b72624d4bd32515)
(br 100
(br 152
(k 9 19 0xbb89d89157c4cd4313b52c14e244558934fcaba5e1654fd034942949da1627e31c2c49116e21c81a3e292054a4a47d4915b1531fcab98e9993515726e0ce22c910a91e44dc634c48bd2444756129a2a855c979361368e90a0c70a910e09a509560e2518b12451f12f2aa4dc8f93a8184d83168194927c9115f24c2062f55326a558538914bca385ea3e4a426d0b4fd5109795f26c97849a7e20aca544544545031c455c998ab8934fcb10a8a064385893f2942be27e97aa24ecb890d2442ae544a913f4d486818a062449d09148c8eaea1572a49f897897952488b712914e15263a1602a89a8bd2920e250aa2759520ab952a493527448a464354502745ba92918918a115f4ec0a555c53853a8e2a248a4612557d3b29e4dd490eb4bca909327651d3f13b26e2a29fa060528a8922a4a068e82dd3315757c9f85ba5e86a72014eafa7663aa62144bc93246023c538369429c850a6691848c932c448d2f13b13f4bc772a549055a668690b1492668e818e28ca90b124c85a7e8f89f89f9529a8439572664ec9f84ed754dc0932a456aca2c431c54aa603f8a92ad514bc5ec55d7716253d3547c2b4a18194872924da3a14333c4fd3b26e286152a89354bc8e94e0a94bc9994f0a94fca3a1a8199a10b29c245370b711f21c54ca192242cbd0ad4d42f49d89da6a13b2444d95342c54c87137048a169f93e1363acb731c24c2b49f1462865389d8cf13e9a850c50d4f05e8e24d51f21c28648a6e27e4d4a72ac2a69b84eaae29c9f855d532b49b40d15)
(k 9 20 0x1424344549184392325e2c458d252a42850d33427e514a790d3349305091b31c48c509521429f89189fa4a454933ac31455a3a0c7063b2254a4a05599a56c52952284b09514d49782dcc715718e548a89614fd2323a9d82c455c538c72949fa4a1562ae4dd253ac4d54521a4bc2751b00da55922a38c525e57c1e5510912c51d40c28c32254858a0618a26d3f49426c48a6615227e529334bc8f89f93348c24625e0a92369ea464889194242ca50979522749aa3e5448aa8a10351436881085544588d082a88528a2f551029cb140ca885198a14e63a724884d8a898e27642c819222a22362649126e5ea2a8e8184508bd51431c40c9d16e2f4528488bd1e442a4a14222d9b1514cc2ea50ae22a230a8a2445882854510a2a2bab021812155d020d5113d1dc4783d98a488488c5205252a4136314910b113b24611e4f95f244604a12a4a28c5a5e9c8a38a193e28e558c717a8e848c5d98e4cc27c5451d12350c9997a082545354542542dcc70a28b59425b95222c4789b46ceb0a114304bd1d26c928a390655a060aba4a265031629a821c7f097a064d88aa6a5382e9390cf26c2ac0871757529c23c2aca114e9ca4626428a29d1b4342651f09d16311ea889989b0a34ecb10589334eca7494a906909a93a3d8348a8834a363d95210e5183094a11b2a4a131ccd52417aa285ea2a2a41512f51527218e149514850b49254fca29512665493627213327ca92953b0c70c74549f8409511425e81dd512864e4294b293b151525251622725085b92f46ca93ad29))
(k 9 19 0x1331532f49a8524910bd47d3f0bd0a4899244d340c4fc2b448834d692a28e851c6d23e4d49940c28e928a894b4749aa9248ccd4c419a558cf14740c4fd510b74cc28ea489f0cd09f33c27d471512ed3f0b493e81a4a42c176a4a4615528e9293715104daa29284f8a8abe2a2a385e9564bceb0ad8ab544979493d41629aa7628e9180bd20d4f2bc2dc918545814942f4af25e7585589f26d5d4cc1d64ec15675aa2a38638af29e15e2d25e8c74c415ea89ea0a151cb8a4a5e8d52462a2578b13ac9f04fad215e6795a1251ea4bc10292a6248c9f083ad25597613e0ee24627cbd12324c6285e98e7584949f4ed5d4fc48c48ca708729e19e5695e2a21512f49f82f55131c8312f2b45a4bb3d51b0bb26605097651cbd1661aa2ed4919e1ea2945d98e8d841d3327c0bd4d457a365682822349899e56815e5388f14622cad2f4558a507592642c559061565d87a8af27d3f515292a48a81a69d81dc5d9522dd235244ecab9474fc34d03034d032762bc2cc2ccd3524914740a9a9e57813e48cb13145b8c72a29d8639ea54a520b71c47a8a504996624605b9a6a49232cc9fa620c54ed350d31528196229216627d25246488f20a94ec8908e9a631431469952334639321451451d631d812763d52928539))))))))
(br 106
(br 136
(br 132
(k 8 17 0x2dc18c7f13b52424c474b707d1d44753b2544eca30ab0a71462acb91822ec0f221e439722ec1aca996e1712ec5bab22ac2ce1ecb5b0e0f218a5c89d122b88ab28c9f04f94b11621446972598a889721c5d84b8d21065289d9465b852a1624416e28c48897224468488e25585048e96e2ac27cae8e216e8599223a28c27c5182494a44851cbb244c516616e0751f43989125c5388d06342cc12552b14b0ab25a28c9513a29452c4dc9d9360b1a6e4ad5f2762aca314923452c51ca496728d0b2e4608b68a32cc1572764dc9b52c25c7913e5641fca509d9474b44ad5707f25a8e89593727655d4925427c4182694a13e14a9d90b23e14a9591212927c95895906092528fa214224aa91a0fa26c9d92a5196e68825aa38a5a764f8af853c9f12525a2245c86d4eca30891224a98a30428c4a9660b31e4cf0a32ac13e1369d8ab09b28cb921d03)
(br 138
(k 8 14 0xbd16675848c5b9662be276a88b727c2dcbd2e454c9d90326c4e434434cb917a24481a7613b2f5592361421422f56747c26a52410aaba765c9310a13ac2b24690b0b9314914ac871330bb0792cc5b85097a7588085b9d61d6649574ec3051d05e95626c9581c4bd18a4f8a70bd2ec914f413a2e53511a09126a4f97226d3713759cab8a709c92959c958ab21d5f13724c474958649d62be03aaea5655f53c958bba6e5c91f2dc1929584ad4f2e42f53142c1ec2e42e53527c488488ee04f9725b902122122958489425e85b8bd0a126c079324b707b27c9683ca6a26cb913a688598bd0b918a2f45513a4b5034eca3)
(br 96
(k 8 17 0x10b1561625e82acb11332364dcd11291393452f0951034042aa59a723241dc319223453b11b15f18c55929266869360b30b34c486897a064da9e1a60911263195f26651c2c42c4934ec8589788521a25e448d12ac9b024c48a5e8694e06d0850921122c46d57c631561a29d96e26621a5b5390f22c497aeaa789cad24ec2f42acd14dc2ea5ba564944044e4b14c423640c852eaaa824d0d17a255511f51d02dc9b0b74bc4688b14e25c5596613607f2664da5e68819cab40c12e5b85b8b30ce1fc4590326c53a965c8252558b9126468951422c40ee4993b2a22acb314e05890d16655a8e2a62da29c37a8e57d330b312f51c932364d81e4a10ee29c1f41f53925a5248e89b2542548108e849a72a484a851d2f12f12a9c8ea2768e88ea66a983ba565988e84cd5f52c0fa4aa8e8696e7582f824d5f1a613a13aa48b114225c1f43a92a5b85249ca5e4ec5253326c16e4e8954acb312b22c236284b72f4f5)
(br 150
(k 9 15 0x14a4ac9d8f221a9989988527c435393acb718a2f413e2ec5bada09d3ad352166882cc5eab298826c79474136688bb17a17a2745d9d6448959350439124e51d0598d11a427d031124d8759354a41a24d84d99e1363441a24d9469d827c53caa9a22f49590b474474b721c2da4d4b309aada6885daa211d26a4f97a758f20d227226d3b0f20792dceb274b106886295128d2b0b392b2dca8aba14625643916116345530d12a64acb308719e14655a061364dc4b833d510811364fa064ac688bd0a384a54753c2f52f27c136ab99e14621e43ac61475e428cb14740eb27c9710e9da6a0b225628c811330fe28cd10b34d4276688948ada769a8750a34ac9f0850a11d4bd2dc51c4589b12e2f50b1e410e40c9b1661165384595618a07952c52d294d45b93e1654d46285cd4f2764d8859122ac53a5e21616eae8ae96627c28e53cb72d642c69a5640c29eb28c52524ed3528c17a439031a62ec28c9f0eb27c62825936a395324642c34c9a94e0e25591614634c5d91211d2161e86288e9394d49f25cb11b4b9)
(k 9 17 0x1a65d84a96e1766887a8f20922663c84d8b71427a85b9d65985b91209513e2c45589596e75899a621352ec988a70a72950f23613513b26cab40cc9050881840d351162847d324eb0679492c4f50eb2064481e4bd17229e3ac54c959ea15d2f49e85c8a39d69793e4750f0b90810a31765e8a71569585d43c97a4a895851c5197a5c8c9575330bd1d6a4824cbd46c18a28c4a84f8ab3251d17a064a5e558b13ac33c10226e5eab24ec4dd2f0311472f452d494745649284d93b4bd5d27c0a26285528c062ae94912f18c5e9565ca061764cc51ca48892f50d2440a32f422427cbd2928e85c9920632e53b2441564351d26c4acf521551025e55a0648827cbb172434599a615d2766894913e0ab0b94749112f23a588b340c8693614a14a1a4b32dc176698b71842440d12c4599363245cabe09111b2e49b192b68b71b41a219e598b68819a22cc4aa3a19252936166166166679031164d823a4cc91abe3f93e13e2a84d8b318c28c23a5993613740c9593ea89722be25e26e21c9f26c9197617212e1f53b15d25cb91362944e89e94259858a3a1d62cc9501f84d2ca1d4b904f9721729d96225e4d85d49b2ca4f4ae92a284d112b25e15f4748914a8696e25616e2ec9f09b1423d433c4b88b2e4b321a698f20592928e89d94a5544bd0d13a2842aa818872e4c505b9ea14a588c9010e09f53c9b51c4bcb72ce8e824d472ae2524d89707d2dceb2c41f4598589762dc8094a0b713a6492a16e0d30fe7a9665082525b8fe344ab8a10a593e2c49720612e598ab89f22c25e1fc9f10e40c25e589a222ca32e479025c4d92f09b28cb91472ec2e4b71e462857c5c88190e13e9488e99e13a27d3b1e4b111d2546d4d539)))))
(br 142
(br 132
(k 9 19 0xbb2948920226459852902176488d111f16e2cc4f95a2920b915a4b89113607f2dd590489565d9a21675250d02e4d14b49f15940c870438c111f2ac9da5627c4ecc90b8a5a21428e95a3e112344a08c69829d96e4342a264a060b709754cc12025982dc5b5474ac0c12152b52425660a5a14525a9593e1762dd0d0851322a62dcc12cc2cc324ab40d5905d8c551c314b30b31269d81ed1f1472be95834a9225a3b89310a12b25d3b03e9825990d2dc176a488525a4f827647c974aca4a16b392a0d640ca38a3a5a09b12aaf8a2a5a4a4a384a95347cb70b9136678568a511e26c688b71669d85ba1604ecb3254c115a29c5289124c13e344b308b0992cccf0cf2b46481c43f93e26c6884f9665c8af97642c27c1fc279a24ec958449d65b8f228e12e2442b4bb3444589693e4341695444d97213e6785c94a8190ea5842c870a52dcb88895c4872e4528ab4ec51d7b03457502d9a2b3a7628e2761a2a3aea5ad1f4ac1472ecd10951725b8995242ac8090a24c156156378c9344498448952dc6d06484a94a5b8ee16713b16e4b45b0a390b4b44aca4a762689d9262763b9a2408216969a2172a491626e2760774ecb74ac49862a5a4f85c82143a9725b89389f0de4c85b9a25985254743416728e5c9362cc18427c3b922628ab40ca3)
(br 104
(k 9 17 0x1362522ec5b89390b146a49120ab1764d8692542ac116588a326d390b109c962568bb16e438b590b28e48c4084b96e5c89d89f05189f204ad12a0b9204bd13b25e40c21651838a1e5c96216e2f24f8735c451c93881a9e4d85e90730625e6792b5643ac5d8b712e27c3f885946255490b70b910e26eb8a5a25a3b85c89b28e50d030bb12f26a49c5bb0a48d4923e28e9da723c828d03276049a72559922925d8bd0a327619225e188cf14628a56a060ce498770918ee5d821a51a4e33c524ab0998e24f97aa8922206a593321eac9271720f20ee25d032c69c840c9d9494e58d051d034e45d531292c089c8ce04a52f24c24cb12069c8bd46c5d42ac5249f0ac8fa5b8d62c651a8a292292588528b722453442d4926c14a9c897936b884d8892e448c49d4958424e85ab216e26d3112721628e4bc9b065112a4885aa694a5a07e0eb27c498f22722483c8931cc23e4ed3924425c558a3122448248979121d63c87352425e28c890ba1461d6498c20fa3984b8e29480ee18c795249684991224e9d9360b65caa25a822c5d89f3242b4368b70d240c4d85ba3e5c8991271724885589f16e244bd0794ec1e4a484f88712e0d240cab24447c4995a2922ec5b9922922d4bd0439224ca7a04d90e4dc4f8934ec5588f9371fc21c5e8b38969025c85c8fa5b82f48716e8582dca2a762ac9685e92d1514ecaf94f42d2728d151590409361264ca5e16a1d53d17625c12f12952d4906b0f22052d06b25e9d8afa7a4d83a92e5b84e459252093a92488d22642a219c9b2861fc9b8b716749d2f2ac0b62ec8593b2064d897254c1)
(k 9 18 0x10e146a48b309b4c49a903122093094aa23e8912f48196a4e415147c4f8f54d49d82cd510daa489109a84ec7925cb1033cb113627c7916aa38564a38f2525510ab06727c5188b2b20da4b92281896828c42a562b28a8912f44bcb32e222aa98368b52969a88a93e98854d2d0a313145410aa9a8a5e88a88aaa22d52b4a44d451836a5a514a890313506d147245034e5412e416225424c930de23c19c9b51c2cc9709728e55a062dd390b34ac2d25897a15146c8a8a384b8a39232643acb10588f2369669c85988189316e4d8731224aa92026c9351c558a396e9c822462a5e5441365b92752d4943421a918b307589b2cc9309109940c17a16436a064ac40d492c4ab10d08926cb7172a089693b13b4ac24c24c7d0eb2ac24e5894e2163997a16e4bc558a5a9286a526084f88da1a10b0ab454254854ac16e4293e12260893a1a1270893050d22a9ca9247c4d53b027c3b94618a0b151c9b2453922a041c9f2760c64989b24428d1510aa4aa207f2cea89630da122b4843a8a28e9c9561621161fcab09d90e51ca35042c4c140cc903045a85a89549c8aa920b54ac9f21428a454244955246926a13b2d428ca4a2a05582d96ea4936609662562ce8a82651516909f26cb50b730449c91524770b503c8c14bd0d22a514a993b26a4985882442c53b34c3054326a26a5284ec5596a25ca88b31824da8e13b30426cb557c26ca8859982978a38c91470992cc9b15a24467016697abe5444bd355dc7709709707d19c5295628c59ace0853248740d01)))
(br 122
(k 8 20 0x5992d01fc9f2463ca722440a3a56256292b383d87592f5454521c710a790e4f43ad2f284b727e94a364ec144308939470af8bd0712ec8759c0ad59c872aa4993d4a44a5494d49195250416e5496205eaa29a85b821d5f1620b74a44a4bd272979528d9234c44c427e4e424441a924ad1b24a9793b28260809596e1ed4716224ca916614528e5aca94bd29016e4bc874a4558a32a4488812822365997225e60a3e0c126a1224f89799e15630467a3e1728d93b4e50300712b24c4871465ba56548990296544a921c51a565c85b8792cc2542a4304b74ac3053f48d09)
(br 128
(k 8 15 0x26a46c2ac5a49b14a28c43a1a2ba305290a521e1662546884a8d15242d5034bc4bd355148a80bb10a439a25243050d0c10c1434b34bc3d83184a52f3449584d9291294e4a3a1a21ca08294794d413aafa2a5b814297885434ab49c2ae3c82747720651840d5907b28c6896a15a43a7610a52c3c8a30d10519a2648c10a32cd3b4242ba938458c11569390f09395126d2f256244529a29e94512714d2dc157514a39432765b95529a4aa121469889d89925221c52a6a0ab16a28c2d4b749c4bc2d53124449ca54350b)
(br 132
(k 9 16 0x15551d5d16b4b44ad3b3440c3a7642a56a889da820c3a5624c4f87729e9d89d92b1668fae21275950d12b0a2a56438b896915b15b2e2aa946146a2a762761a24392628e43c938a394643d4727e4dc9d851a8615a939a23052d02a52b27643864d410a32aa6896e2c61525daa64fc2dcb347c4b4a395123e4ec47c4b46128c7959c1829595324e2a69684acae95321a4289321c4ac1fd5315316e28cb312714d16b575a131668a3e1922dc2ba519252aa548c128a09f28cb34ed4b021d1f2ca4b4a912b27c50c9f947434264b30549461469680f6af9469d82a853d3b20e548b590747c2da5da5a439a22564ecc156454c1452949da82959490c906323e5d922256504a48a91760e65249594e244c108a8f215a2543ac348792a4d10b75141e47f0bb1a230e4f87f0569a2264b358449455d2d0fe514710428bb1523883c902a883f8bb152a0839982156010a318772246294d255492ec91565231590910b7304515510c14b4950b7172438544b71dc16e524951464084a823eb390e2ae2454b0c12554914910e10e5c8499922dc9494613124a4392954c14721e2449714e16e0a5585452a24a4584429291474b4b959c9890e2ac25ca284c45d102438164872dc214ab28c2aa5b85ba5a304954aca900fe2b94709d2d59c4592b21c28e9691f1bcb91262aa3b94630432441841851a5654828d2b29449824c7f2b44549692926cb70438b728cab09683492d4acb715a304953450b)
(k 9 16 0x49c3b89f1271650aea4ea4a5e48c49d350989220c243a722baa09520ee3c825a388bd18108756551061294a914926428e2ba648c0a725488516a50829449c8713f4bca94c52909125a21c9c9751391392a52f08da5e4b49b08710b2ac4a451d2d2725b85e89682a88d284a90ab2d5352462524e455cb50bd14a2524489b4b44e4914bd2734451c8585589c936236b2825a2ed290b74e49b0852ac2cc731654c5270b2a623ea5e2724a98217a4d4035a524fa8e5a9531292ac30224c604bd14b25649c9fab22be2dca3127525290a58635515642855d4a49ca8e5484b4d15042dc3585da4e29cc104f9a2919d60ab24e0fa2b44d9762dc9d9a22769c90b12b26a1494ec5c44da7619293a929a84c9351929893928224e919a29e824668a4e4c49c94130449c2dc5d9a29480a11553527664875a4608b0f264a52ac82dc3085e9420c268a522564d44d4d15440da22d352069c85ba4e12225a68a760c24ec4890350413b1e445a7220498827c4fa7e1169a834a56508438b72f47926227660a52505590428489a222c4a55921d0b0b313e919721922ac1729596e15f17a5c8990c92842e4509310b949c2e45e8c255827cc90c92849ca769a8988878b71025c81492ac439165c8b3a5295a1609924e5583c8a4a4e5143e96e2921f42dc4f9729d87593b13b26d3905c8aa26e9d89da4e4b42dc21d3b08b2764b4b959d290ad0c949c4889384ecc95244ed35256292969728585b8afa4e1922e53504c8b94d49ca764a5310b90811422245453b1544e891504d128d15))))))
(br 103
(br 136
(br 154
(br 102
(k 8 15 0x2cc2ac3d92f0b318ea793b4e42cc5914a0e2b484985d272a480924a9031e44588e862939474c76143a88312643ca503ca16538ab2640f2879470992945590207925a11e3ea0611ea493907d09d4e4479492cc4ac40d572421f48b2c414e4e897057a061fc538ab12e2cc6707d0672644d9024843022b69c89a18e319210f2458538b11421d4206538c721c5449b0a1136484810791164b8b5932c28ab92107d0ea28e459660aa10e3a89d31c2ac1d49b10629e509029697212a12a22cab07b1e42ac459420f24c852cae94e5284a8550991365c8a107f08f22cab0790fe52b0a12a23c4c8c713a28e4bca719c2061b4ab1f427440c909165883688b24cc9)
(k 9 17 0x2744382c427c21d2f4e44bd0327413a55c5e8f2a88a592f3c47d22a13e90843850a420b14ac136baa5e3c9156141834ad4b2662662ce4f9620fe979214b41629caae8f89ca2a4b41d49ca42166a5903049a424f8ab9034bc55ca089f25e9584b9772720fa5895f25e9995e0c196259d390af08189f1f41f41e52d294b104f95e15e9c8732541152556712d2c49b296b4841ca39772723247904e45527c9509d1294b4b14cc26c2952d31c27226e2a93e325211710f104fa662ad2d27225a8196213927c64a42206a584b433a42274a590331cb94ec06d3245ca2a14f3c4648b91151f53904929423c25e5c88f175294aa9e2162309321621629c9150e2325691150439924a8789322c551036972272588a512a5a52d1671622a2648969729082bc294638af4e49907d2f4a885e9922727883f92f14f5d45454b2e443c6384cc5c4b298e5c90152c27c598bd4bc4e4d10bd2552d09b1723062ce8793b14f4cd392d20a67889ca5e588588971262f4a89552960bd2bc954847947459c638b30b34bc4a8369321324a428497a721994bca59727889e85e54b27a4bc7913958c57a661674e40da78932c0814a3c86d52d6904e47527a5088104bd891d4b283a8b93c47957417a142a593d12a7884bca58f25caa205b84d9665088b18e27d3929220459cb91392649d02b627c978f2c297224c1d44bc9d91f4e455d0f27a0f2a889ba525089c92a908d285c82bd552ae544ad8f29082a8fa5744e9627a83c8688c910f2e48a8b127531))
(br 133
(k 8 14 0x13b13b19a4c45c95731ca788e8a4972172a78aca622ae9ea561a21f42924a9222e4bd05ca562e48699aab9013352b55c669594acb923ab395b12b48c55c1072e56731d4b0cd4bd2d0968a0a564bc4ad492e422a5c92203998e2e52d29417aa490d53c2be958b3a9e4351d3c41a25c9490a7262262524a59726385389513123a4f9622625ea1e13e12b53413e97a9e04ba9eaaa821415651512b13e9d8699511169289193b1574aca5a5a5c850496a964ec21c21c2544392e10e4596212e558b713609722cb953d1d04588a84d284b912a12a2e4ab08b24a5899a9081ec45a560a525a2c655c31d2b4ed6721c314284b756422c2dc5393b31ca7a7a2e24ac26cb75744f43145388f9574f44756731d4908712b25a5c8ab27a6885b92d52c2dc4aca593b10a2569292d2e427652cb91425382dc89075244c548509)
(br 105
(k 9 19 0xb909292222cb10a513b2c42944e48e962cd87617214a4e8851442146720215b14a3c92f18aac84bcb91622784749111b51c1dca38a743c314588a54e420467085404cd13d0792644382451f26e26e5c88a8a3a669d91d3c421e122a49153d42453b23aa885ca5a5e8978912f429487043a8e588af27c3f8588ee13e18c3587f4dcab82c54725c5b82c49f20453806727d5909f0852844e8ee2e29e8f21026683b89913a5889da5e13237897857c3358c7f2cc19f51caf89614eb18b3851c9f18c5390e55c2be59ca3b16cd9169589b829ccd15e2044dc9f2445b81494dd772968e89d95e24a0ea48881334b11370ea10212226c752cc4ed1505d3345b8b10af314a115d0e61ec5882c4912043f8871122564b84bc59ab24d85dd4b2564597209f2845c84f83d52f19c27c932b24883b89f15721c224932bc2c45ca3a5ea4224215e4ec9894220425e6292233429c990af27425c5794a03994a1253355728e14a429552446289d1150a51e49905d1674542447514a5096613211d544912f44e4314087295494e51d03ea7224492a624b49083b812f1248d8e64887729c5089913a22ccd13b25e4ac4895e5885549123a4e44c51b21e3989086d10219a4c8ce1552446329c55c7b0fe0e6418b38488830da24243a5e41caf058ca719c3589686321c41a8e14e4581b53b0872ae9592e5ca0609599a46c979424750d)
(br 98
(k 9 18 0x910875241c5390911a44848908328413e3884388b2852904f89122481aaa12d0755652129240c489621360f6908494998959554dd21292266a6890857a668192212d2aa25e48a422aa25e9092d4ac10a909632ae4cd493c4614aa848a429c895a2a12f29a4ccf109f2525041fd2b2e21122445512e2049f0af21446c9b5552113a25e5244884bc890555352113a9c82c52b16d05e8da4f8830438fe95a421628189d4b409f2045648717a909030872eeb3a2aa7972012a9c9e2434af12b4b54f13a528598928a6833a42ba878aaa2425d51515512948481aa25c8818494b931c95ac609f142214534972e52d12d25640ca508727427c14b4dc3993e09f535390912723ba421374549c8a4a424bc4bd574ac2ce3b896a0e1cc4b8979268181f82e9725995e9d85c8254b113925c5289918412a27c892921d434aaa22c2a8c09552bc8d81ac8918e8192127ca4aa2264bd09b8d61475452f11b21cb90851472f43a8691325982c859a42254579494e40af2552113e2cc224bd2922922f44a92f5444848d85653d54457a065884394a488254aa95e122648971362dc5985e83092a4c895885071484b94541365ca5a8e85242bd3d4ec2bc0aa2963593b12e2aa8795929251c9f21c26e55caf16e2ae43a7a95852818d49050b0a2e44548e8a507f4f42852d1643694959c8731c47449891044a9e4dc9f14213e13eaa84fa3a4b44d8a12e4284b74840755544f88da3a4896684831c318952564b846c4a9324344090325a4589c8992925884b93a24c4842441652b10652893284264998c71624d848846c5a46724469095846c754849121a9c84d84093a0d24989514aa49092cc21c5884aca1294af05ad492cc2bd0306b1320815349292d23a4b8a49162cc1163492525a24ab893a2924749b31c10622ca11662bc31c4588126d212e4cd)
(br 91
(k 9 16 0x2aaae95e07f07912a3384ca3a405491625985791508326625c7921212a3f8599092145c93b12a4bcb30b318c2947710e07b2ccb12742c44249d2045ea5611d14a0da1dcaf09523a2845c8a54ac2947f4b413925d1d0972e4474255391551d420c96a565784e43a95e25a5caba15e2e4851e425453c53c952bc25c4a9330fe8e82149b07926657a7a8a83f81e49e8ea27a3685510a508214a12244743f94a849a21392364cc9795e0f22722551d13a52851d2d12f4e5314340ea5c85dc6d0a592a4ac9b8874749711d4ec11d26cc908116629e9591d2e4850b10971843689793b19c2aaa890a7a8214284974ac8e8509928484481d4d12840f25089c89ba3a564a78a79066892a1a25c89583a92a12a3b96257a422961922849b15109d4ac4e8a547c59d5f42447d470c2a7219d3b0f122a4ac29509564276ab9474b43c41a53b256a584b54b46c20d2321c09d6244c5770b947475069214096ace84896ab22b2988ea1728e8968cab284acb311d26c8094a3c823a9c91525a2749b04da3a528f5254284848b908e8f246c9b01e51d2e4418810ea28497484c7)
(br 77
(k 9 19 0xf54e47709d43c8a91b1392baa3852d2526e2b29483c9094745656713d4cc8d88aa0223a4a49991b6144a4989330791fc8daba15913b5251d14946c9531c116638af0aa18e368aca122724cc9495d25e7891527c2629989891d13325eae88eace525390b8a728d847498a7a31c43a2a1662bc850af0872e509344053992999253344cc4aa3619a46d2f1e28681e44711d1dc8084c8b392a122274b314215d2363f9721ea1128e8a10512e54931c51c0ca5c98e4f89b84a8ab29c578b30978ba214559422b24b429648a4a25aaa8ac90a5ca4213e4750d0564928ba194a7856491255212c55111b16756423a27c934dc21e3baae40410a80a8e12d12d27c4b4429021551749b8f2244578ea2cc1d48b10aac97216621c4e4770b92968794213e22c7a857840a6e29e8daaa5880c627c692c45987925464a4225e0a12bd3328e24255cb34342748a92108e8ea588589154c4474950b3294274908972ac1dc4dd2d13a0ee8a81d4774840f23a8908d24b95e03a8f259a120da2743c91510f2142149cab25c9a21332760552ba4557513722ca8ab25c8ac92a19a274789292948d81ecb283aa820f24849f1415742951d07514ab89729688da02079266424750b923a51d2d034ab252d0f0750d22149110f4044b4952ccc75b42122126887a8cd09f2e458834451474424459922ee2bc9348427245484a3a638a5a629b818c474b914a3c8488b933427c1995e21a5586892a2925885650726e90a6619a564a584a89889f252475492cc4242951d22a6884e53123a262ae9622b22e44f4b34850f09c8bb966166908b91012c53710e063344970b10472cd4721a131404c746d7b)
(k 8 15 0xb30668aca929b94b58c3d46698e09519a1e47896619ab390753c4380b2af64552b25e4cd6712b14b4bd4920e4f883a0619a5984c84543d89d4ac8726646c21d4b09f1ac296438999295647931cb905ca4225eae90d04923a4844e8908b1192ba85989f474bd2ba2ac64922059132ca8c91566692a0855744a88ea1a10284aca0cd2c4848b315e3242423345d15e2cc9113a23a5ea4a0b3334204b91572bc2568e97a27243c8f8b92824dd6713d57412a6698e09509f284af04f91d4ecb919a90a2a14212127c1565092a2452b025c9ba422e89d1165c84b89f20404791d174794846696211e27c2424f91512a5785c82e9120891e4950b9112579225e84383c93e2144884549f1222b24a97a274c73d427c3e8508509225982142049513a10250966264cd02e8a1091204ab10e1024b88b18e05d22a2a84bc3126e928ba4544bc552441747912522a3e93e25e27c9d0c7264b91fd51)))))))
(br 133
(br 132
(k 8 14 0x2524f53f13f1573251f15949452c4fd3d27c172438a70a72b2172174a513b24a648ab0504a2ace55c87050aae9e96e548cb8594c52762e496ace4fa560ee4c42964d97215726cad11f2ac2ae5487913d0a555c852dcd1057d2b2a62761752a54547c8728225a9f84ac91abe47c9f9252eea4847d2d08748c21d2b55c4ec58cba8a547d3b2aeba94528a8fa8255c5288b4ac87068a9a4aca0840a76968969494fd671291672b2b188755cafa5647492852a5a125256ab95b2ee59d3b0911522646489d1420d121c5094a22c1a4b747d3d13f324a69152824c49fa762822052d13b4749189889594a5085284395a2842948b1528f99a638638aa84ba9a06931c19d410a098eac89f1525685b98a28a9491a14d55447d4124a4082a69e8a7a5615a9f94155c2baab88518a27c9294f4ec0da4785096e2b455a3e6482dd4f47521)
(br 142
(k 8 12 0x11f0d123ea88344b9162a4868a8217a345312020954ec53c6490a1dc25453d2308b4d45b89193521cbd19f13550c91a5a90813e45949091a429697226480a8a29e47c9e82d51f1692f4952f49894f063ace8f898aa616e9aa9604b9728f8b110a07d4d45b97aa885e89d96e908a285c98e969e20bd4843442dc4f97a0d1585490b92154f09590a1dc41d4909127a5e9921e21e2638a49921313245c97a077324919a2afa2a02624c9e29a864a425e8538a59212e4294bd16a17a58a921354852d02952d50c4d4bd3444a4116a1a4217a7892d043a8668aa60b922c31c9747d0f)
(k 9 17 0x1410a1324a484eca12925652102049198e1e4bd29a5642f4993c4928b109f98e5490f156948b71624bc4d49892903ca6264a2a25a4bd0d24a0ab95a9d94f0c92a4558c50c92dc58a424d895899045a42a68b102e92329e28a98a422dcbd2ca1594ac2f5215541e45e93b12f43c918ac96347c95a6a0a127c17a2dc40a520bd5149da6a1572766384a48b2ca524aba56ac90e13627c4594914211a514a190a27eaca9227e9d8ad4a453c50955292a089da6a10e22c53ca108715a4c49d93e5ea428a804f8aa8f2ac9e29a8ea1550874ac9d9e25e8459621e2988aca529689d890ab29297212b12b21cf129215525e12f1e50f16307943c43c87564f116298807325443a8a12a0872e458ab2958ac8b2a7e989e22626893b4b41e22d4a590f25a4ec7928a052cbd18e4f8b395925e878833c43c52d21c27cb14a49294a10a2464849a9424b409fa4264a764c49685c9410a72624845699250a2a2c4cd07890a15127e54a5e2449092d16a169242242c395126c9585ba5a2d53b0b703b86489931c9b10e2dd3116aa2843cf112b12a21d451492ae27a988b14fc1e429d3f4bc4a42b487262254978794b44fd4f1450f225a5a8912ae9d94a0c927616a58a421166389fa1a504485310a51921523256508714d484106b184ba9e9f9421569da5613b4ac868b10b15052d33501)))
(br 142
(br 104
(br 91
(k 8 12 0x1331a52d04b54f1a5210da348b1132295490ad0a54244aa3e0d22644488d24c254498484934bc1b4295095247f0fe484971262644a83f8fa2424d896a663c84a856a7613615a1e450c951a52d1492640d24ba3e12a5298e07712a54d451452644f4791b4369672643492a8a8a58368f2bd897a5a0a55eca2a121262542542b5151a425cb911209312a9d8b91d4224bd16290854c9b09b454454770a512a41a665781f44bc890e20ba3c8830ee578b10bd0d24e45892a294b5)
(k 9 19 0x2e659446d4927629227649a2a1621624a9154b45282a8958ac9554847512a3c45291a2d42664ac9e9732ca12a5e85e9e25148d0a582e8a512a9b936a491f0c09494dcaf5ec23c498ab29214a59877048a760ee8a8489262362b29b82445d4544995e4d82b50910922c276848aa1264ecf1056a123c91a15652446c932d55f26c488971261e4136569662242449513e1222cc991150ca5c84bc7f1162544b88d2ac5788396a122254bd0792c42245c84c8953c42424a9391e4325090c90af254514bd24413e5e8b10b141c1747712e5a84b8a7953256ba8a992b59c48d21454715442d4528b10a50631622949711616a2b48f40c4841fc8394740cab1470872c45583f89f2e451cb505896a52a5a07d2d42547f0b5294439264ec40c484910b95147889323423c4588d12602491527c568c64897a2bc2462f6594b39534dc43843a5e2ea2ea9c951121514b2863d21454a9a0e578919592a20952b229491252a28479e209f126b385ca428a85449f2d4bd14515917a3245c9222a69c8792ca17917d4e4af1723251515913d51cb540c1269c9450488af59c9e8b52a254d15093484145242244872bca38b512e81a763884389708a8975f4ac95e31ca38a386394a9689b9264da8615a0b117a9082bc952429c8c929230830a5a23e4ec498bd12112a242ba9332bc2c44d89095e13e0ba4d8972b44a85697a9685e84a95e2e5151e44ec0faa295e10e5285c9562546384f8a51325981e4b91592bcbd3c424238825427c479623e89709315e3a85894a9c8254af1e4a48b92d535))
(br 100
(k 9 19 0x5241495450f5142764bd0116314524a2c431549055a92aaaa24c49140c4ac28a5e82bea4a8a6390a14a244544a740d1b15f16e2be4892928236822c50ca50daa48558c725427cc54e42542c42c43f858a6a528451351542449518a18a86a722147915112211e1165384293e24427c9550c244c508b4d45b832831c9b13e428c50aa9364a88d8da0bd2542ac8518a48a9218a20e5c8404ad0ad544488b921c4584589129c1224f9621671fcab40c4bc558bd14e17a5692614f61ca89374ed2110308d40d430875449a87708d4eca710a0ab26a8191f10a4a8545032424989a88526418c5591b08d22ca50ab26c31c24d352422a21120a2404a890e2ac630851c43f825453a864d44d46d0fe49a0616531c9b2b418c538c70fe14e4848d14926c14e819165c81b4448a51220c6468770a722d032c4cd02823891f4d44ed01122214950ee10a2449f04395a2144d89129227647c4297212a2764d94e6384993511a0875048092a27c1324388b2e441cab0a091a21e9a94e8180712554126248822c4c8ad50427c4a922081a8654d594c4872f42b483881aee206b39232564cc9b8838c4a6e42809350c872b440c569722ea55a9e2a2122ba87910a2ea5697a1490ad53c791295453b4851509f13b31c1fca88c540c21c66a1a1555049d8b748509)
(br 120
(k 9 16 0x4d44ac9f1351dc2729a9472b2236b881fd3714e4d4952cc1e428a9795e25e4e5674344b422cf527607aa1e45a6a13226aba89aa724a8be9591592729aace25a24223e59a1ea980aa4595e2cd2b12121e5449593527cb105148692a5289ca420f21fcb32dc26a254791353d49688910e2449d98e0b70b72bc690a18d23e8388ea26a1fc9914a0af50c910b71394d4b12d43d44ec48caca6e9082944fa9e51c22caf1ea2ea8f93b4ac4ac2dd1f08723eac89ba425949d852a5a638b89351620f295858ace25a90887ab2599722a62ce908484af12121c52851ca7126242578a54a4485611e45889107112a214710490e2398a2897a1e4393e13e5a8b088516e5388f8792564bc9b95e0428f28794a1434549114d2c5590d30714a4528b704f471254538a511e34838a6a2456904291a4d411a3e91b15e2949508d4bc54c9b9a615e5b85b8959a61c42350f21c2d41c4af0832dc6b0d321e5893208b29c9a87110a1231c4af0390de48ca38b3162468468711671ac990630e25449f11b294264b72e4bd)
(br 128
(k 8 14 0x29212129c5593b08a96623652a926685992a1692123683488d484ad0b312a294a495e09305940c3c8ba1d4b510d13d31c1e52b2949da122444a82b50940ca884d4a51352bc31d5128a5a831c8716a2364ac2d5372769e8a7ab28a93214a0c7145485432b4468969360952b5511450908e22b2234cd50c4d856aa2578ab09524215a6396e15914a3187f16e12a4c96a44811e2244ca062928d96a16a1e56912209156446d491665a49699a26a4eca494f09aa06254a483b96aac8b7484b1)
(br 132
(k 8 16 0x15f1415449d95a26ca488189f242578ab13b0f25983889d94948421c515210b30ea3c95e0925298a12218a488af16ea48acae25442dcac89f1c4368f22063582dc3b98e18e5683fa06438505594342b4868c716131427663863a9243481a8218ea899a4c823456abe24415aaf98e4842bc4ecb895a2ad5114b2425b83b85289722c24c0e24994a8684898e19a4c85793615e1ac9f0908ee52cb731489016c9698eb382bd4b27c51cb31470a5071122a58a4a8e4387940c18e27d3b08d524818c78b74b52112d23e28e4583aa4215a28e4c8ab40c51cb3334b9)
(k 9 18 0xca2f5490968b21225e8f24d41163c848829d594d42448b40c0a750c910f2a499a9885e84d4970d3245030bd4a44a96a1250a72d4d30b52e25ec2d553292a1843c818f2292489661b44a9354e42862550715325c4a47a93914340c9d8aa8b55257d0d32ea17a255550bd17540c7509721e4dcf504a9a614e25d432d55914917a3d42d47a9591c415e838a4ab246a4611648c2444dab21232449f048ab24b84dd594e4c50b510317a12e7a89690316a3d5590468975e43889b103564af1e42bca7a724ed3503a95e5ba422920e20f23a84b49f2c53511f0cd1a43084487d5444898e0b14945a8a194b162a38a894104b8f20971e48b2c53514714e0ba48a5e1620a71e5350b118a1d4a3922aca0609714e818b32c231c5a9412944bc5542d4a5524a985a85398e2444582948b12214a4b9a612e3f95140c0f25445aa064f88d866a069a85882bc85244bd04d5591d427c5397a8aa6222a43c2a23c8bd564524b3a562925145aa9602951b524469664ad2f12d2c52912312311b22d071591592141bca691a15e2e8b72362c25552352422c695648511b1749b15e136568ab08b25c1563a9622cc1d4314b127d2d03784f92f296ac93543ca78b306b12e459ea2b22a654426253ab259d2f13117728660c9753c28609750c998a1a62a78a720eacb1e2961772b2a1a0e14b18e99a9e14e97a6a8184d54f2069d88382c41c4794d49f10a08d2bc1e41e53527cad12309b9163194e1372bc6f09110a1ac214ad03593e0d648885234234a756429cb72f5212e45144a4a889112950424531454272438b552c18a9c89896a17a94a5e26231c31d553340f29c840c8b3344c4b52c499))))))
(br 148
(br 122
(k 8 15 0x8704ec8759cbd12b046a7e2a29583ca92ac97216a2d6286a78870f228a34a9e2f4ad09da9e9c8b895914359c2a2a78af5ac9ca56508ac92b08117a0f24695a08d53c85056a6eb08a7a725c85148d08d17a2e4b089b9432b57f1371e2b884fa5616d285394fd2104094b4ac4f84098e08d0a12dc5c8a531c31c40ab252c8704092b2842dcb92a20ce56c48d6d0a79424dcaaab2468a284ac6396e0f2598af2842055509f07115a214812e56b0a11372b4aaac290a12139332509214f4978b1)
(br 132
(k 9 16 0x4282152b2f213ece94a10a4088d0528c54fc9ca1a2da9689d840a5a4e555056a728a853d2b17b51c5fca996b47c9d8428af96e28a578968aa6885153b0a115a8a9250549421524c98a2765298e0f64ec57ca0953276a284c98a0ee52a3e63857a0e18e2aa5154743c868ae91f0ae8c0a2a50a722145a4af28e1412a68fa8a2be9da56b390e23e2bc16e8f8af276438509450a990e8f8a995e958ae91f14f594790bd90f54c9696615e2e43147925a2a53f52c1525788f8429922bcd109693b2b426ca9192638508af96b2bc58d3b0c52352b05484f98ab68a70b71452bc4f85094a9584c8c281a4a9514a112d404c70a90af214d11740aa3145298e2145788b0c91b45745ac428a29422bd2b0b2a562bc8faa60d2968a08afa569d9522563128f8b0a762bc4acaf94a6890e15e1b42a64284c98a152529662764f81425994aae8284c531c1fc18a508851a42141a51f21c9d8a995e958f29e85b88515e0808d243c4f90a28a27c514af174a907b2e423e27c85276648a584088547c57aaa0850852a45b8b6847d4529a5b8aa1946911f27664840aaa5685dc1cc438af2b4b598929a8f9811592d69d91a09f1664682565791a508b58c92e4214a931521)
(k 9 16 0x4aca946c4ac9194b25e2c68f92d12d4042a51b21c18e8782cab586390e87887a5e528a48f116210f3c4a514913f29212f5149b2ba8d95228a5aa0221e8f85244bd3f2a4a89334344cd154c40b35644f93928421456a022a4588c503c93f454c94849b24a48c59c8a93d41c8fa7602d84f92b3456721c4ac14a538b70a2a7ebb8bb8b753d0122a8d9252460568bd3444687903884695a5654f26e2dd391a4a1454548459621352a444810a5491a3454f09d9521c44fcbb8d208d2b52f5142b408b21d45234a116a2b65645a94d2aa58a029089ca3e29e4e48a8b126aad96b2a65ec999712725552109f09a88d59d154ec29e484f120c0e26895a8388a89c8b38a921c4b499a5e142142468c516a34418a5497a908b392b27e80a9e8695e08d204388bd12b21427cad06985689f61cb19394ec3084fa0e43c31c53d2b21eac85e90f03fab2958f24389f850c8d03691a1e42348710a16e3495e13e19b5852b28419c5dd615254f05548791a4286048d14327e40827c8d5256115a15a2864acaaac214e4297aac80f24fafe12b5fc850c6a9e4ac53ca19515fc2f5372b53b0ac9531a539484b9)))
(br 151
(k 9 16 0x4d49c85c85891a15e2c4bd0af21cbd11a50411a5890224c910b5ae22d69587928411a27cb91429a8aba7290aa22e44989b13ec18790b95e5350794c42425893514aa488909096248816a5ead60874847914a508ba93224226452a728789089a97a26a2f53112626a17a5c94529409c93a9a93e4845e9ea78827cf10874b43c541272274274c905b9e22a49c80ee4d97510e549922d490a621391474b45b94a4854f17116f4ac9c8548548791125ea422429889692127218353d2b04ca565549c8a5514d12bc0ee29c5095227e90840c2a53f324598af5042a490a721362ac4c8a11662bd313350d05493916a04da1e3b93f0a54e4959e2988294c951424ccd25a16e29a4d53128a3352146c2942e64fcaf504648b694113d2a45b5393341654fc58503515770a91032bc3249b09b2042a42c49b5245b853a561364dca88a71492dcb34c40ad1522345890e1fd03136a78a684683aa629a8910588c929a989361925254513f05692a2a4c9102554534b1335210668af53458a7614d59c4f89099a4eca2a5a1395a429453cb711a29e9a95e2d2484969362724fd5904284b4b72a4a50a11324d44ac8d94a578909922d54502a4a52be5994315e152484c93350d09a96a0b294a599522b426cc909b2c42c48715529a4882b49694a29a5649a966a285684682347726cb30b32a42a42a49332450c968a92c4cd43d01)
(k 9 18 0xc717a18e13ea48ad94f26655cb8a6aac93d15326a27a21c5644aaae2ae5e95e9582f55924415d31d2b2e4f105b9a22e5410b94e45840755648b264cd45426e26a4cd4f13513518a5cafe4f93904f9e22842862929595556429e4fa6a5c8234af05c95aaa93950423456446856881504b9245150b933450c15aa18a11225e9ea9093109ea9e4c466a3613e20c0875649f1072aa13e2848d4844847894f16e9595e09955ca3a623350d04d487027c9121d591211ac23443a761594849d8f28a84c87f15a10e5088f08d29c27e4a92626e55850881054a9ea09214345049da4a66890a626485b831cb732431c9908b122324868993144ac27ca9a8a4ec1fc18c9f29440854d452724c95221a28a28a2bd570b75252b18e2929d91a13e4aca99491470c7514ad87f5ed4108d08d5341d45547a88923541022545504a91412aa0930ee28557324408a690aa8815e498a12344f8ab95262a4208d4ec2643a8c50629661664c8a954c2925289115a4e48a8d20d240854d5d22a648a88a927c122a495123490ab23c8528b28989526494d0c915aa0823e21ca931c598afa1ac49210a08c71664848d08d5341fc63992155324a95b4083284a51262cc4aca90a51524c92131431c4ac234c708754c909920811c4554c915a2654108d535513350909084d48da424ad4f1354ec7a9e24c4b1))))))
(br 100
(br 136
(br 132
(k 9 17 0x21657c24aafa9610e5390f018d4b10e75a8e30a52d37021c7f050a6e62b0a2dca38509d69e828cb901fc5528cb714e0a5abe28c9d9472e48727ab38318aaa38fe5455327c14e3182a90e919761a70aa4f93b2aa4f4bb13a28487314378294c528c0c660a162ae29c9e87126e21cab0a58eb2143ac9d14b14b57c7f0a393b544a595d282b48aa97555c3acaba7a23a4f49d9465b92a14e172315470a303f90e5c8a727c51cbb08713e91855ca38ae19a5383892a1571fc872ac8b0952162ac4f52b2522aa4742ac5dd2927c2aa55ad61562524fa469b85585d8b710e16e26cab25427cc550429c0bb5553748c29d0b14614f282859564585b89f13d314a695124a9da422562ce242a885c4a7182254908a323443a7612b2549293126e0a757d670a74f423ab392b51c59c51a764849f07f12a484538a8829d554849584f94d4dc9d91a023c7b334438fe2763ac8d57d2312b0b395d28d3b02be27d3b29d2b24647c9513b51c2ae92a4219a9880ae27c951425386728e9ea160590831b4870871422647509b0bb2853d0a793628c50a4213946c53d210bb0691e42ec874ac20c5d92148c06e4387947c5344f4794dc07e4d8990a21363a82a86d21c4eaaa4a96e6388588593610a4e8a389b2ec508a9851c8d2462556d04aa562524694b57c5548a9211365c90b27c10e3f88d2165284f47f09ea8e859212ac1364684f90a21c498ab0871365183f843aea59421d151465084753729a4e4a384da361469d83e88747c9184747d4ac952dcd1095abe0a32624fa8e24c23aa889b24a484988908a309557d372ac474172a891a12513eaf9711a21464a92126d3b1470c29214eca331503)
(br 102
(k 8 17 0x1032762e44848584849d8918c68583d9364a81ec9092aa9824c951dc48c4a93b242a4890a6a2a223422d350fe0550e69a89b2a21fc871351352da262a3a763180e6244a98ee51c4849526c469268182555f24a42d0d29c23a18c4549293126e4d8a8a5e1fd030c11b48582753328e0a113281850a2a4e46d2a20eb05553c3793a23d3b10b19ca8a2a06e2752f05547423c9b89d216b185445720e5192a9a84e447a6a4dc819160fe22a2a86c89c8fe4590b2a211651c630571390ba8da8a9332a228c45a6a18c8592a9583688591613622c9526a909560992164589b0de51c0b189a8ce819365447b2169d83989d91a51c5dc48c4955f2a213a19ca8a2a484255394ec262c58fe3d840c9b0732724a84e94a23c46a6a24209d454a8a764c41d54b15f43ca3a1610f242858ae538c287f13526c0e29d89d28e26c6721cc7)
(br 117
(k 9 17 0x9e8550ba897aba4a92212329ebb9572ce8a827cae8552549298e5e89189310e254978a31fc58aa210e1fc918638c383ca9e12a21d5f0874bd5120e2ba4954727cbb03e97a2e42ae9597627a276518b94542549e98e3040bd1e4494494b92444f49d8b94549f09f2745882a85e9225180d61e49f2e44a89d14263aa217a07d155254bd14a6c8b90b9146a88c10951a213e12aa897a25e48d212ec4845c8c114a63813e9097628c9da2ab691a20620617a8a812a5e915574910fe5255113325e59d212ac07f41c9f12f3444bd5712f57c4e54705894727c97a0609d28e1554849f1a29795714741cab09992110752c9f2366393606ca5e11e58858a765189d04ea5e5c8979360951626c8a39290552f41fca508728e58851c9504a97a529b23c859cbd29e4cc29e4a8b94ed1503e88f18c2a220d4b1465c858a5e4549d27c52ca98a7a0e077242bba5e12a0bd254d91061361f44a90e18e0c64f93aa3976097a064e93922a09d0aa8a8a389d364950831b22768a9464844847f11655a6a2662da95854c1a55f4d44ad3b23648c4f51d4541540ee4bc551231f49d5440ec2a8a58be1bc4bc773044544bc9e93b3044bc918ce0aaa883fa3629e3ca4222a48425e90ada22a0751f4c11460aa3ca560794d51d4e42525447909d1329781549527a8a815f574631ad4b22a2549d11528c57c4c93b095454791530b28f2af92f4e52b0a48aa2748508908d4a42142a83ca52a783c93b5452127c098aea5087710a6084a93227c2844f97612a8a81548a93e3c82a87912f0f24ed2128cbd035a5611d4eca389da462564ed3514d0d22ce4da661825b48ea724a854d2b0773040f29da72a585084a8ee27c30453d1b12a4da7a0c62a64d84a84d91210a5c8f612a3f84d91a2852131cb7)
(br 142
(k 9 16 0xc189912a4ec31ca509b12a09e8fe6394a4355f09510e18e9d90d2dc126af84f9722dc13424cb10b11f45e440cb1294870bb16e18c950a726427c4a8c72a29da6a0ce29214617aa492b31459c6292b2924a8a593b25e52555544055544950bd554528f20a3156254aa8928c512aa4aa224a3cad22a2256819162464bd1b0a898e2f44cd2b5d4910930bb1f41372ac29c224ab2445b83b843922588aaaa81547710e1514bc6727c9109f26c122a89462dcc5021c8b27a9a8911b42aa29d831352f453d3b1e422c8d88588911646c9118a0655d5510a896e2f47902ac9116e448544912c42c4c509121c5525421c4cc979361362553b14607d42c518458a310e628b72f42dcb915510b10e61c19cb753c839371165590a90842cab12a17a5b82564a90d1f4639321221652a23e92a0fa9289da165384c8e61562063b82dd3303d8b72249ea422141ccb109340c534bb2544584848506b2544ec5b842a423d98e4d9822560baa824a9312f4a48b394e17a9084ac81abe558155510bd29e858ab14f22ca309b95f2549a8254c72dc2664f97612a558558a7a769089d8b728c9b033a4216e2f4468a727626c7913211a0ab484650da2f43c9221462ac5b89b214b90959352ee41c8789c89daaa4a9235d45249d8aa9514ad3d15126229e5545554c54cb59770ab48c87a422a609b16e61c552d230e33848ac69d82f49f43c16eaa93d2a65452b14f46d6721d15)
(k 9 19 0x4cc9f2745e89a85e9228188508704ac872a63f88d0c64f92313313e5b84bd510bd554915743140fe13e9a8bb1369783196e4e868827d4709f4bc28c4d89d2dd3512f26a818a39163c8af851a8e26a4f98e9c826c2acb72142a23f89f0b72344bc9b5542ac5ba9a2e6858438550ce2c4a689b16e28cc5067116043aa24f88596b2a69489b1e53548447c958558504552dc8594646c2ce5b89f1e454c4d4a32824dc9193305190b6144d8f25bd7509198e2465d90b0852dc19c9b0b728c54c8595690a2a26a20626a27c558a718e9c93a12509518a9aa0610e4d5390a731cd9063a66146302ba869254604ba96e5444f4c131c0f299aa609d254630b718e3b829cc727d15010ab196e8a9a216e5445449e92526a3c8d101ecc129c4f89b860a925b98e24a1125453725e1371cc9f0fa10e09f4ccb7067182638a353d7548413a9784aa2a48451897975242538929621154d47912558c1554bc90ada2c4559820ab4bca59211462c55140c9b097aaa2aa49428d3525634424a8198e4e8274b714a2566284389d4d53914d033a9aba9510855745d53548431eb182f44385193e19d6312b26640c9d59ca8840c2dd2b0874d4a30ceba88182444ea0642ca331c2ea2eaaeada42c9a85dd6b54521454b94ec20caf8ba827d3557c6397214e858b7043ca58b129c4791b4d4859b212b292b7a2a1651e42aa4f84e8b734410e4f8d12945bcc721aaf8afa2a9c8c112b18e14b31d0b053a2a518b10559031fd2f24418e528b121a03caea6390d4e44888509daba3441d45d4c71169c93521a4e88698216e8d8538489622ac4ec8708728c4d468a5e8184d53d13d3451526d31)))))
(br 142
(br 129
(k 9 19 0x7b143049a6a9d8c60a3a766688b12246846a5e1fca70909092e44a8a680aa2554d132609260a3a6a6683d9820f6978912429d94e1bc9b05289913625426c8953ca792126c9a88d122112568a52e43b85689091a1724dace29c588528a70a194e02a88e58a6a26231c4586388b4d49b3340f25689b14a28645a121364c4850b909529c9151c50c1fd351369788792f1224990e0a50b11269a89912a3153908724426c1269a9312662a99a13624c628a8a568483b8c7014f21d43455412624844e44295f29e41c15a439a215aaaaa22a8499351395444e41a29ca8e59c26d872d252c871514541364d48748479056aa22541024392620250c3793629c2425691a315094ec1dc2f42454514e3349c8538184bd21d21154484378a888521c29c5949a90e51d391e52f28c1c4988650aa29456853c5192f21ca49622540aa315390a19623c850c53a7245841d2514e08749481058b2a5249517a0aaaa9455449101f4b102c47957c9da869c8da2025448504ed87044a7663a9e09b21415a42aee12253a5e28683a4213904597a4ec87aa64389c93b2561e43babe0ad0a8a825255f1543398e1465242b53907928690a0e10e53a2a15f1514ec57c9da9e5689d9212e4484a71752be2be63a560b928c62895a961469d95951d0927c242838b38e229c22a21433a4249499aee1394544e54f28a4853b09ca123354713901f52114a2157541c538fe2664852f038a5650c8382150754c99843a7612217a09a338d11c52f043897a624cc9d8e20e283aee1671fca70710cd21c48a8e19a107254344a30d112a438e21fc90a12a889783f93b28e41c99aa21473341c49c84e48b0712822aa2a438b3a8a08710a22c7119a24428c7f42441cc150d5f06d0a31311b4998a8a4266853a8a4e4102518a18fe22c53a2a9a8978408408aa92a42890a76438a71822762be3fa0e0955146090951c41c8494712f29c9126cab)
(br 94
(k 9 16 0x28cb90b90fa24c87544564710a30a48a4a165189554428a8598e097a1ea893e236a0851a6224e544ab24426a544baa5e244254584c5055214a1a1620e50c9d8ce858870552ea2c248c8b0872152726a544ab09d9462166388b2e4254b7022c4912f534c50951e443d510355d4368a888706716720e859222169890a4f89492f01548717228c398c22254526a254a70518c25540a71843288d22c2ac4f90a085544a351410a3290e07921c21c850875d4550892542549e8614d4ad48427c41c4292a15a6385690615a5b88b09f24c4c822c4845d455214952ac16e3c83b89f16e2a855916518a884f10715112b1c5752544843589081aca98e2a092a0e2ac8339215241c53127c42c27c55842a1653c4ac710712a24c490aea2a84f90b08f53c8b28c1ac9924427c2464594e2dc5589110a0ad1e442ab210b49c50cb288633a3c9465c8a88504988954d44c52b5d41554908fa6a4c42452b02ac91215495642b44d5312b2262a98a9a8216b46d494f4252518215496040aa5b85b8c2286a98154ab050c552aca3345510a89564ec911430b9abe9393b13b24eb188b505670ab045a46568a9a0e256b381e4ad43c2b291a4e15153d3b484874540892522dc978948aa53853a622547d0a28fa1acab042d211ac979222b4c1)
(br 143
(k 7 13 0x10abf8a30910872ec4544553910a244858b296b424ab10954c50420421d414ac6096e0cd4d45ba924a828c488b74e416e59ca317625655a121674254513b055ad654c2453b59c09521c48ad69ea2a68851a4e1fc8588d0a29461e4b72e447891176212528951821271234d44253b21c2122124a90e5b8424a519a858c12b4c7)
(br 157
(k 9 15 0xb18792a210228d091510c149c454608b7524a085589f1464dc2ad2718a28a544a705196e3ba124a85c8c29092dc9b214588b09152b41dc49d1528c49ca718a07749c29ca304dad60e49b212428c09465d49b0fa5449c8f229e4396e256115524a78a359ca89532ac29c8f254056a96428ce122398a314522aa882154f216ba84284a8c553d0927d210484a2949454848932ac244155150a289359c53d2b4242c4848ee518518ad12626c588e62564544a8b70a31dc4785b92622a1672dc9526c4f8f26881395d49511527c5d52128c2dc6693958d350a712111e29d870a3946a282892a11e29cc109b4d4670a3424368f6122312a283392a8583189b304a71dc12a2e4a31bc205151152b49aa9e49c52893a8a1dc4a90e27c0ee8486d04a9366094b1090ee5184ad091e429e4aa425b85d5150a70f21cc2723c91526c9509b06329c26d212342549109b13e454b908f10250423ccd26a4e498842467484424792b426c8494a11529c5b982348245450b72a215aba83397228d1505b93623cc1214c7)
(k 9 20 0x28c4f857cb11e4504cd048a9a25e48cab0ab0ab2548712f1dc5182554d12f2acb712322c2c4568b727d2109092f28a424ab0b726c518c50ab2944fa1a1391e44846d13d4244849794614a4bc910ab454d10cd0b71e429ca298226a4a8608c710b1270631064c96e10e2dcab14695895a6e2369792a809311290ad12a4252b2041824c4c724625421cab22c10e6385688b07f26c4990202652b26e8096e4a8bb1092ad53101084aa24542124a9150951d640a029593127c850608bb25428c4d98e29449852d0926e4f89b92b262a9841d3922a9a90d1dc424424793456513909529a0aa2dc254a730429c918c521645a4205399a2342549b30426cb743422a488a516e6884944d8f22dc9f05ca562ec484b7101107216908a888b2568a95605dd511162e44d9569089096e31808e4848b2ac5b8da17725e16ea988b2164d84bcb928c12a0bb254aaaa22f64d88f48421c8b2ac81045a4223c4d84dd2110e26cab14a2425b93e03fa1628a5197248c4a846d4511b4845349514511546c992dc2dc27a8aaa216e9093e0938c21ac3c94b2424d83592a608a531c8505d8c6085484b709094d1391728a8a7a8a3193e0c726a9c9210c15148a94e14518a488791212142ed151822888a89c98e244a284549b14a428214c725e4345898209131c4a8b916266abe14522a5d822a9392f26ca29392dc0f25149794b1225d848a721769089c9212e49f09e9830f2908cd1232be8a94e4386152127224234545058c91085254672728a84d84790a2248692b30448419a5149089518d272720c68a88a8aa21c4e449c49d21174438fe4595634814a3c92f162315390b71221e84d44a8c50792c45ba722a84bcbb14e265450871223685b92b2142ec948b118a24618a5452f21c4dc9796e24ea6a421372465d8af8c3ace4acb709babe54d394546684d8bb12609398e4d897a1a4acb70b148cc11dd49)))))
(br 133
(br 132
(k 9 21 0xa287714e4fa524ec989150a349c2ad1f0a914e1e4276538811271fc0fc7733410a2b81fc8b1424ed270a929c3b94629e0c51463bace15c1e4a727c1a44f96e958938568a90be0c11421a4398f65382a41f87328c7707714e18c8b12729e29c570692aa4ecb70a796e4f8a28a717549c1b21a45f55c5b956958959451262565589f48c950951272ac21427d3b6549485d4a317529c2dc5098212a5584d90a3a84ed7513b27c4eca0847aea306b592a9e8ae8a93141d42ae569262142b45588547c49cd9252aa8498b713b2a453c9b05ba7651823d5714e5585381754f2ac8b13ea289d84d96e0f2518ab17b5644fa4a9083d89d8b91423781f44f4a52844544a9211a4ab08aaae498938ce0ce51c9b0ee28e2523b93e0ea4a4554851295944a826c850692553d0939468a96e688af89e84f45bace4c95f2ba938a0a2a49491895a8a18b4ac90a7e2b2294548f61363e830921234a713f19c3586f04daae5b83d83d92a12a4d81ed672643793f28c1b44c91e1272a4908b383da56485570a958455cb70cd27a28c23d21494770991462e41ec1dc9929c4d8e622a0f60a51eca74ac988d213f1cc9f4ec504282958b5a8a4a82641dd3b4ac4ec93a2a1d53d0668e691866a620ea9481cc9515b2562b293a2a276a28a2a62518a2a4250828248c949252425148b045a424683992a1363f8358792624a49292127c14557c73136136459462b24844a91e569b21451ec28c750c62642dc770fe15a4585ba7611628d2506d0792648f47cc7)
(k 9 17 0x25e26a2453f28a2b22a44c83a9462f4494a28a48bd4845d43892a558509210a1304244770278952ac509b203487b57c25499524909290a336412a484d92ac509524da4e1312425482c6ac93149c4849b126284ab14e0a1504505351450ab3643ba62156498634ab4853f3345044e83c8a092a262514a32a42ca9f99a528348a10a117a12129c5ea4e638930c724e29ca309da42564a78a327c4fc5449084a86750414221521102ac8458d117a9e84595928d272ac2dc18e9493109f4d53b0951469f84fca1a622ce4f5574842ac16ca989f2dd4f13b29e55d450951825445152926219c5dc608b7282a4973276b395729e90845a7a1832522ac5d53b4843c90d1461755241e5572555949c9b09f13514153c9f82f53554428aa4a560995252712b15113e9d8c2a7e27e514a8a8694895848a924d53109f90a22d5928c146568568a292722c488a0a4a5e85e93b1a45085086388b26c5649d9461165590a9097215a0de4a85082f8908ce4a8338a12ae869562ae2848b0484672ac930939562549b086a621564ec304a1484a70ee12115127e9d848a625389d0991725084eca726c2641cca10d21d49d89514e1424087f07f26cad31ccd4540c155ca4a7614e31c4c52929e18ea29574fc4850f129090a6a2429f90d4c52f0b285d2a4484b70524772a45d53513c484428a934428aa48d910a344908c62aa4f4ba9350a9514908569469f89f81746094e2dd4914655c52c4d5571dc2a4a143428cab9162921823c95914528c4f4951592529098e9385153f0d949c4e84a8559461dc4f89398e548938b490a9494a031b062ba29d5f0d94fc364ab1572625550d27693828a5093b29c28c9e94514e638a28951422149d956958194304955c42c4750650ea518978aca4e29cab13f4ed2133501))
(br 148
(br 132
(k 9 16 0x3d96d04393e484c50b753454c5ba1a03f88527c314869164394a2864e4154b398e28c9f90d45427a21c41c850870872852b04ac9890a438ad8f2a989327c28c5489310a5581d44352718a508af945046a565489f2a642863a365b850d2727e91aca2b22aca32ca514564c74ac1522bec298e9e8518938574b890e4685389b1ecc759c18e3c86390ea994b0c515205521cc714652c9f02a56728c5748aab231d3f1670e62144545154311a2eea89462bea585a4a2a862dd3d08d2ba939a218a24e42a429d85582ec791461422b52b10e29c144a51561424f44398a4f85089314e15a214ab0a726ea984f8a131429e59c9f5145153b48408d18a4f97630455a1a27a4942a8a513b4842949e8f627651851cad0a19532b55f14743c9390e10e0bba9ea2a4229453a46639b22a62825b8519162462ac21c504ab28c28e518f62825b8a98508852dc5fd3b484a90bb12616e5185b9560a15952714a1462343d9526885283e96e146284284750a94945289921c49d3b31d1f)
(k 9 16 0x53ca5933060a7e978908ac853a4630421cab66c14e918ab16e26a314a9182bb891aca14918209e1dcd926d2f49c3ac1725e8ad0aa1cc9f10d26c46c558a1a4e27c2153b04d89f12b544eb085151204b915149c0812149909d9365689aa7250ab20c74ec959274c4870575514ec2ac7950d3b1515650726e49cab2f42aca12e4498a88154bd165214b90b91e4b709f9725ad3101dd512562a88790727c27c5b8f222ceb0214c72dc1ecd11164d9460f25244dd510ab4fc4cc4098216d1514ec8713b09b15a67543182bba4e09b214458a70812ac4f85384593e16e276569465e89f951116509392e427c9c8a89562a2a98a8a7627245816e4f8ab61c2ac8b214eb4851503ad215149a842816e2aa4221e49d45236759355241524285481425b9528d84bca9304eb594514939351829d88688694225e8d9210850aa097842a4e2aa42aa93510f5145151b1454c54913f18724e428c14ec9b4040c6a1a9895d2a48d88da8a364a5))
(br 132
(k 9 17 0xa0886a9a1b22ca364488a14349d9415149c8a19375441dc5095108726e5543ba822826c94d14d4355d0389b22a24e43654513b51ca7b1228e53d41147594aba561475949d91f0ab55c54cae8a7a7611a8f8bb0992dc4898e055aaea894729e57c5444e44d31c6295209a28aa88753441573146ca8a2be8a94f29a165574a2853aae28a454a150c555270c71575eca28935050d0afa722e2628abaa20850fe5ba2a2f6514b7a8232251d5504fa8e1b29b95708d29c93a7e1416446445d849a7ea896d2f2554629520a515a4388f8bb2dc1ec53a7629a21c8a9420f66c86c83986ca9a5d93b27cc70b284a1d4d10438ab2e6a29653022e659541191282ab86c94527ea6a1a4a89289286caa213e4955d4ac13e95ae226e4ac9caa613e9f8958b74544550d1553447956416ea288505391a2e65b8ea27c14e3189f1566c84dc9f152534574a296e9d85c8a9176628b99571b24ac938628a118a4f8a714f2b4559b21b2938930c755d4314f15d50ca69274ec0fa6c9552769bb060ab90e4ed4308718929c624ab49c276c695217662ab62ea0b995955c870d9282284ca9565c4a693b5145342dd5714329eb993b1711575349daeac28515735b42a45d98a28649ca793b26eae85c4d916124c429955555148412a90850cd913149c25455527484ab07f1431651fca09562352b0a70fe484931650a725429c21c45926ab89d92516c24c7f095484a909911a4ec5285685383091a14e459b22e40fe56a3e3182a89528421c8f8349065483645752729c528ae9252a47b31ccd)
(k 9 17 0x10e4c52f13f244908c38408c08d928549029c774bd310a197a116508629455245d55725e1522ec5394d17b2ad5b4842ea51559121234156a693f4bc9112f28a52a4e14f1ec2556503892a3488f049d3518428a939820c6ac8254d9484a08439420b2a925492124c57c9a8a94c4a714a17b49c13a3489508f4cd49040aca292aca7e50449c29d332842552108724cab3341ec2b2624ab87b484ab14518e2b44c8a150d591215049d890a6a12166caaaa24384eca71422f4312909562b2242242aa94f504868a893b4d418e5b8bb0a156422cab524875d417a48824549272638790bd12229e564a104698e2b24f95a2ac285390ac9222b49ca7618e2ec21cab215212e424436589292282baa7a26a272c48b709ca564d5750a9855b129ea922ea244a99350b71e427c8b2a22ae9584284f8b9244c75642ac2ec564c721c244d113ea08156ac88512a6252718e24c0a78aaba9425b8ba8ab0c753c5b95a0bd31c5b48527c2ec2443f95622d37484eb0630fe1264ec50c6325421c8d13549c868a492726a5c49c951053cd922d2b045a6aa084587f14950c93a425581cca11391c43648b11e47c2645097227453c272a48b91a44fc4595f36427256a3e31849ca895f29c7b31ccd454292534aa8c72ca2ac9aa4e1713353314a50507))))))
(br 133
(br 94
(br 142
(k 9 19 0x1112520854b44448b14326a544184444854b42154512d4c4a305696510a27d2d2a2a5828d5526a588262519614b44b5490b11465241d54b21e88842915544792e45a81a5490814a45a41d41c45198a27c9a90e3c8b509694e27c558a78aa8a790727c871235dc14b0f24fa6a2056707d49c27cc709a91143c9394e458b78bba86045a864391116ea783e9434ac15a43a7649ca32e5210888918a71029085d52128a1b4c702a653916908791568a82dd21214b916a4489882c49513b0eebc9492c47915a2ac3489d8b115a448358c71462acb9484205271212d429e888c712a24c48c41d112ac276b392b1494f45c93127d15056916a292202e495ace4f44a87d0a32451115111694a2a10aa28b51624c89883caaa1469a8a512a09522c518bcaea4d45549a8a32e5210968a54a4909492d4246909271512ac12aa89464881e48383ca7a1211e44893b59c9f16a16722c15a43a4213d48c912ac21cb702ad4321caf858c874ec53d2b0871cc10e40a4e0c227649c5ba521e44c8fa12649c9128d1534451c3385295631c5b8a71530a712628c484912ce12229d5361c1d4245155c44f49514a3c84884894615a22c4888512634c27a2b86727c5385152b13e22ca321c21cb10918fa24c31cb7254296b284194528c4a8b39275e4a52641f44c8ab14e07329c2423e98e28d6b0b18aaa5ab392b1531e4a51531630ceb39210b290e9696e2a64ec9315f052d4f18e59481126438a516ea1a5215a13522ca713229e51c9d93e10a5b8368850d65589104294e14a28e1e4630d62dc5398e29e4fa961432dc1ac1ad6724e9a828655a6aa383ea6228a29424e5142ba9e4b54703959c538a393e959461552463a94709f10f29c51ca34d4b114b14f13e438a194e2dc1563ea4e4b5212e4f10498f22542545396e16a4893d0a193b24e53840a52107112539262445b94915a9084a49392124a539492c45a449ca3890962489292acc1)
(br 92
(k 9 16 0x13e12227c9d8518a6a76958fa276b784386393e2844849794e2ac2141cc428ea27ca34b42c452d534c404d4d951c9f4c4908a714f28d0f14909f24e4d54f1114ac9d845a5a2445694949c9f84593f13f2b487a6a26aa18252a790e2dd2b0812524449a84fa569d9460c728c28cb713e16e21d631ac27626a5190e1465b85194e3c89589f0aa9434a45545ba8221e2dd3553c16ea093549d2109aad627e14f58d3528c4ac9096e98a2a10e21e2ce9592115a9a8aa88748c2140d34ac8328cb751422c26aa78732ea9a94525e4393b2aa4f89188b26a214ab08b28c24e9a94e0f25b851c8712b214aa84388b10a5685187510e27e568ba843ace95a4e14721c5187327c28c558b712729659c8713e2c5630b713e51c21d514ed2d12112d2dc2ce4ac4f90e2422dd4f4d450c9392b28c1329a8ad4ec91a2a29a25612127c55aaa2dd4f13b45427c27c22cab1630f222c6149f21c5ba9e9a8528874b5110871754d415645447d4509910f1f5350655257512b4b4a30ada6a3c89588729227c1e4a727e2dd2f0a6afa4549a845a1e555214c4f1)
(k 9 20 0xba8871692ba9e8a2851a565752f0a313e879e20c74f49790d4fc52421c879712aa548794849285ac49a7a485150d922a8888685705552f4349e9250aa8978ba48c2bafa909561212ad410811215f5150a10630fa478950632825487b0868f65198e07758c04c90a5b93507d1562dc4592b12251a2a6881523b9064544889513209aaaab39562b4d916226a21e5083395a2c428cd9152908ba96525e4f496828cb2a1a4848112125aa09290831292b44786c8ad2545882e8c7284122558812a46982e8429525189894910d28d4704590212ca75f429c559065d4458aa8a74aca912b4b42aa458ce1cc4c89880f5630814b48321e1d4459461463c84192b34c43c5498e9a8868ad48c2a41d9630a9242568671551d4435472dcf121d2701462ce399b22a52708714925a5742650f2965193f14b17543c9fa5e9882dc5a8a71464ac29aa49221d527434f10b09522969889796327e0c74b451ace25e2aa5744fd354c54b1491630750a320d5521e1e5670c390ea58a4a5e939e29492507525e0a11e41cc4acb389f28cd90f12152d15d2442966ca628881dc498ab10d26a152968959321846c8a192d0a6ace1cc41ac62566992f4a487014c9f2a40d31c49695222c8312d2b4195491b21841a622c832644c49128c4b44892a78925514a5)))
(br 88
(k 9 18 0xc51820839b2529a24841474d53b0d920e4acd112b26a29e1163a821d4f27d5509f4ed2106893e4e97208113b27cb924428c5643a895ac64586294f484cd0439162aa54cd14c43644d89a92112212136487131274a892d14e5c84398a3041466899a8782d245951122958b50c527c518b713e62896a8614650c558969166686990f54c50d2325614916e3349304498a88a9e0b734c4d4cd4ec93a4211112666893aa221e2b24a4a496a159154a48f216a9a8650a696a4a4a50b52552d02ad350f2438a79075541d4b712a16e5a8918ee29293a426889684b8879672964eca709b2dc29c9524e909828e93f09580754d48727625d2127e4ac9f0ac935484d32e44852716a12b28c4b425a4fa525285484fd3b21e9093613e12d4ac4d49693b485112e4c508f91624c3b89f12a8e82551d304f109523a13b24e4d98224248869860a3a26cb514a1354b4908b72b205a8ee9392115213b1544a8b54b49b1290b54b445810e51a4e5494a29251cba8439274851d3442d42944fd592424582764485290e5189b1566889585aa42504a933501)
(br 91
(br 99
(k 9 18 0x2768897251414ab4a7628cb8861d3b21ca89494442589942412d444b91e2043ace4f40972252d1d51124a48491a12515550889251e25053b26a4d84c88492d24aa089da6a294ad05294529a95a020a51728e817ca50794443c4a4854d114c4b902f8b913688895ace9d82e44a95921c4ad4d0a30752925343dac6b382e468a569d898a968ea5a0f11725051d51425422251a7614912a5284ac954452d0a6a5a1634b47b2824ad67092a5a13b55cb7a562928e92356429aa482fa564c4928b3a5a9ea12a382e4f10ad14a2a25c8408529e2254294d14b4254c1474172788c1262a292107b28213a09751c4e8f63a82aa514ba90eb39472de55c5d49eac612e2949d89e852ab2b18bfa523d8994ac2044b83d92a2651d0628438eab88b183a89917c95094af62254528c0aa957142c9a82438aba9a2aa948b1a7656a128f82543c8810753c4a50a52e4102255012a45fcb389e9491672929d8255634b51d03b8ea2b40f41b4ad0871d49081e8eece9455542b2a490d51c304524348751495649504a45d5249aa7a4850126c2aaa082122ce788a121d412b42b478a6a0872844d8a94a41d428529129505010ad04491a4385245053b25aa58a5a8e1491a4428b3982b19368e8d604c9a225a2149493b132514b94744a423a5c9e22544c89d09542451ca11d44742649b04c9521324e84c942438508ea8080b64389912d2150123a0ee252262aaa5a51c4b51d3c44b4404a49e24a42551d1e44049d0b383aa5652495424a528d27)
(k 9 18 0x908528aaa4e2764f9213c428e09725688885254485292243c8254a52850909710e13e90a3a09510e8493204f26c2768e8fa1e449c13c2646d26d0d095888a123e81365354f2d68ea424a9822224bc25d21029e60a3a1d428c8315a27d2120429e4fa6a5c8a38a08994ac215012a44b44343c4a90f1444a51734844748710102148d2a44a8991062aa48455d0d1462ae2e9412a4909294048e8ee1452a4908954ac8714a9382844ed211552644385094a0f2295492543687704a4aaa564b492ab250410e4194a252909520694841f52b14f2949f42414a8492926a2562561468890629e8e820ca9112568a1484b934c54480849c7f45424e8a8a115a3c828c3687923a93a7621411d49c2a45084e20d6707654c202548939463b9e212b28454a5a15512a4ac428a323a938a1042a4e4a49d8792b5210448ac9265a88d13e25449c991272422025488511d4b44753b21c7d02a4569533c44f51521c475214c42b41d42550109908120ca30692d47728e53c1463053b16a2795314b27c2429d94b22a09928d2716f09352cb1849aa24544b42254949cb512d0daa3a3a08a8ea51c4851d2d42d48a911242508ad1321154a4851469893623a0aa296698b51292ce34ca33c45244053b09f07749cf10a34c44044a53b2b24c4b503b89f28d1d4b43c44b43ba0221a988968f14eca92941fc4b4889462ea9384b535544428969822a418228c4d47f474a4885090aa698820ca54b44f9e208313227ca32ae485152e409e9522b46912910e4090a1464a827c4d8ab0d221c954744f49d9292ae8a82551d098a9e29e50a5613b2549f04d84f9464a84f93b215474444f4222ba8a7a3a0feaa89b4842844689b21c1fc950831262544d83f93e3c8ea2ce2a416c550c22024c459d1d10114c4a48315613120c7f13e5182e84f9462a449c7707f4ac2a40e295946aba7a29a4448e84f9464a84aca32761d44ac87214a5424d1))
(k 9 17 0x2043a93528c2053f088aae1464f9164bc55422c2349a95a438970b390295811643a9e252b393f27c93a4210e234a907504b47f49ca526222a28c4ed2147424c24eaca7a29491023a8fa4e4592d25211615a96a2a22a8890909a9e22449493f21214a6c84ad154443c48e8a38a3a568882c8832224fc448ba0ba4f85952711d1fc4f93b10e40a5a5184588d2520d28e822c7526a4ed11484444938aaa42979726880ce52469474950ad0245115445544b9254245353f2e428425cd924225625a4851112b4542149888aa224851d1154fcb9055c6ca9e5c9270ad2aa90a6a4583a935075095a22408994544d4445150ea4851d1152444049893f29a22c8e8a32950924223a8a83f8a8a2a485350505354549893256824d1d2d4d1034849869424d1142127264849512426c8848d90d93445053f4048892a15112a3453523a868404a51325499a12217c1fc24e8e9592024883aa12149474b534426c809521a24452f094a4e868a08535092b495829c9da5626d1112b4a414e849271228088388384091549c50ca788b21449a923569d92d1674451d48429e8a9271271b4ab8aba5a24ea289d92712d0889728a846a4ad6a4210922d3f1570ca22a88921084a224849d84c9263a9a228a2644b511434264a9334c1))))
(br 136
(br 94
(br 98
(k 9 16 0xc708192b13e6c94610e97890a4619d5512320c959164dc22c6d1061cc4846712f0e24393e08927cb116e24203793e4a92b11a0954aca98fa6c8850950339b24f8a52253b10d0930b693527a9093e9489193b09f25e4ec8d12d2760b24ec9f1f422ca51266c83a83aa76589e25782a881915049881843a2a13e5ad211ad3b2248d84553b14f54cd911503596745490a76276a889da6646d492bc9113206c89128c9790e2cc578598af48c28c22d212e6458a32964bcd912f19c1c49a839aaaa884847d0ca284418aa296296458b114728c10651a5e788a88b9a424885bc22d534845d4a34549f04f8da19c28caf12d214b71032aa25e2945089794696854c9793e2344bc851429082462ea97aaa9095708752c25e90a4a24299828e4fa4a21c91aa248829695a9a1535552112313e2a63e84ac3d21c42a5a048883485554bcf112b23e14699a2aac84f87512124a206aa827d21454911a61e214a6c843a2a03391a2249f48413e9087b10e4898e121244969662421463696e0f618e438b7166428358968455372446c9121212447d11a2142446f06b1224384294657a765c85b84a8872145c84f42553715eb196913d5453b16f48d15296276a38a3a5e2a20ee51c9f09f19c97a662a22921cd2f43c4bc4bc932468d92217209527c5d89195e28c4dc61c6344295e2ed2f23644840aa62d61cc0d618c9f10e24c8916628c69a7610e48c638a309b8d622c9f2e49148421c978554b9564448614b51d)
(br 105
(k 9 15 0x9104ad2f28e518910e622c1bc5b9664c4b905649ba2aaf8ac92d242224b705b89090eac89313e4b52f2bc1f45dc8316612228c97a8e0910913c4588b225e51c51d511214dc21d151e44cc4393709151c9927c12d51c872e426e3c8a996226e4f8a993220630496a8e4981f4991462364388a88525e5c83c93e0794cc26485294b74745249b85caaa52cab8878791229b93e4bc2848717212257aa62dc12b27c2bc5984391227d2f28e4883e84b16e0f24384849f09f4bc9109f1cca154415ea984a44ca6e4f95709f13728cb712b21c1461f48714210e498908872664f810e959462dc5f0e61062643e95e979e209f57c0a124d531469b82e44ca6e4f4b715f21d15043d5325e2dca1304f509f15d09493e9691528c1e2519032a29595e4f9e21e29592f17152c818c109f1622952d5a425696aae0ee998a585c85294696951182a38958af03c85527d372ae21c5ca4210e0a3454991155a4609210f13125a4908f227a485494744744bc4948e84f95b3d5372ae908c112140c1124ac4fa4240d5d0812ba51d511490ce1dd332453b)
(br 91
(k 9 19 0xa32e45793504f49d92a474a99352bc4482948914b27c9789589793e519723c82544bca526a3c87d10e10e5c8a32842e43a91d28c5387d1263ac448951e406b2249f11a24c20c4f8359120fa4985647512d22427d3b11d4f4951e4af0b903e976369429081f413525451a421f51d1e45284acf52842aa578eb1ea294891843ac0af4844b49aa9e5c8aaa764744a82669694225a449d63caa209f2764bc112aa81e5552b24aa42579310528a34bc29c41aa647428d2b0a312f13728d5504dd5325eaa8892ad212e415c25e51a422245548e94ea890a2641531e4a493b1691f422429e3c9532924aa3a4a4af13d4c410e1f463a3a2560f24f95e1062764f9464c85184a4550f21d63e9765089596709d90a29d2113e0d6578578f22aa4dc5453b08327c959465ca2a13726a3c95308313ea784bc5443cab20c720c18c952651d21c27c1324aa3a9d8ab93b132474a794b12351c4f422a5445529e3c8a127d3b14f15148d4711d2649514f46c2ec468790bb0961ec9f1320aa4283ca3a998ac8ac88551caa91d00d65d8a8a3a3c8aa2144c93e979d60968bb254418f22bc56c8512921c27c428af4bc4bc8f9372660beac9352924a4a3083264a50a32520ce4a45194210657819d2920431d491327a82ac5290a0832147915e0831e49f08514a4d43d821c3ca9e3a89692f20c29e4193e519727881d49d92a0892b23a926264121312539125241f44849e83ead23c94924c1f48a93204dd5929212521266175544379330eab495e15e2b2999324aa3a12a52445412657a424484494212a4c9ea04c8f23e8a10993d531054489013c55912aa8791d42254724c1767a88d2842241e49329c1ec338a48a897525a4493d47423a2c82f8ce1f54705552f1dc9597606b1265787d1d49504b14719c2245d551474993acc1)
(br 154
(k 9 16 0x8b25207d2e42e48d2bc408a10eb12909f28c21cb105891621c4f8ea5c8a14b4b481f452a5a284612921ea3ac5d88e8a79512964f95e075a1e4f84f97625eaa8979694755305895e2f23451d1d64985797123a55d3b12f06885893ea38a5147162979d60af20c51c27d4f2c65180552c5473ac8b09f14a1d4872e410e9789b9a22e42e5534740553ac4744f95e1f4b109b93e4a8a51422525ca76968f209f1462ad1d0fa284254af0a315e9488791d0af93e5193b02ac7111a3690e5ca2a1462bc0791ad6727c57d3d0af24c15e9eaa64c89e9150bb2c41e43ac4754725e4c8a56642da589156242a24bd493d40aa0aa2c92a23c32aa88b11e48d91512f264474712bc3d40611c4951462c497932b485188d93324252c5453b1267a854d0707d14652c9ea8e31c2b6468ab29ceb05508d1c42424ac1c42aa6e3e93e26424c4692b26e29cb12bd2904c95e162116a889da424cc8a93e2425584392131c45421c7528cb93c42ea4ec9993e46c968988e622c21e49812a3c93e9d8aa12a4b54f05292a13d51ca7906154790550aaa5e51c165671e49527c12a4f8932cc1064f91609f254419560aa2cc4f8950870e2418544551dc20c8d28c12b57c9f04682c94a4f840c5524c98a8e05527c33a762aca73ac0ab104438930979375b49f04a92b5b45888d2ae9d8e229425453c29e4aa5e13e9b91b5541169bafe29e2acaba5629e2a643ac606710e4a88f14e9d8aa1621c5312bc29628c3393e14b27ca710f2962ad3104f9620f21c440946a7853c8d4bc11a3390e07111a10e4dd2127d3b2e4d9)
(br 70
(br 175
(k 8 13 0x1331d631c4888d8772bc2443c843c15d332e48d9ea1944a813e5c9223d5255443045c8eb21450426457a761322bc3ac792442bd4f099099524ac9ea1232922cc910f22b227c3c86b1464ec990af2251d07d04fa7650499ab25ca2a04390a2b25793b5d4564429d60ae95eac83ca3a1d625643559061265752924a8a981d5754aca495d2e45042653d1674753d2764cc4acaf56494848a9215d524a09728a848857a561e43985647907921c52c55d59524bb095a5e26e4f94605c8621549f31cf53c42764dd752362ba4ad1526612f154488af14e2ac56485159454b914b1234549991b0874bc1464f812c7b29d2b3acd9)
(k 9 16 0x15d3ac2c278a3a2445c875848848c6d035af22c45510a5c8a4857af23c85c9790bca9e1065c95e3ac10e5cb1a978759374a5215544cc4a90f23621e15627c2ac2bd2f53d2123605ca82978a3a5275881a76aa9b20623044888517902bd1d4f49508eaf2564850b12f223a608ea3c83c95552412b26e4bca08792f22f2ac8ea2c44bca485e49f1569baaa9097214112f53d5d075a42282214a389f0ea5caaa4ec0e45889599112b2e49b85ca66504bc8aa1854d02545512275a7a6caea0f228c2c4948499591e4f11421e25c81d494a4221c388810931e4484a11292646d15313d48c9593b1620725c887932ba83c8a5831d6f07519d212e44c9227a84f89084a9b29b84f92f10ebb95716706748c19d371151035553b042aba0aa5b55512297a9e13e07927d2f2460f2a38a785392556485085276a6890895a7624623e9dab28a82424f8ab36415e2ad4f18e21c9122aaa9721b20f212b4347d0d91543653d5d45d4448d95741acb90b92c4551122641547909793e25440d3b15648cd912f2ee50491a42aa84f8ca0b30252e43c92215660a4a2ea276ac9212ce27625691a7a276a9a2a758bc8438b91821724890a1944aca98a492b48c53d3b454184aa84ca2a18e60818ebcaea554792541722b248aea3041e21f575255470ab0694b9094a49221222e4854951d1290870d61dc4f80d62693e2425581c90e5c92225e0fa488488a72e47905d8f24484f5530554a46355903c98e5c8c6a9225e51c5645c98e2564bd53079525753c44ac31c508b94ec448791372522845c88954c4ec55879245153d551))
(k 8 15 0x2ba1568e8868b21e46c89686ca5609121c4bd592ceae89593b27aba813ea3a564844ad230b39472566c8892ed5b4bc18d3316d4ac915741e413e959b2968364912c610e5d86ca5643d3d3ac4ac4c813ea38723c88716713e2ac892441e4f10a326575474950ab147474b9027c3d3642bc91013559244244498a314725e21c9f364eb0a321456421c5c90a2243ca3a9285652b156256a9895875abe1214f54f2ae918919722429b84f90324212127c55c795c418e13257b3a958439214753b4542564a51517215327c9d9470a14bc4549509d90e454419723c8ac851a5e31c0f22ec9f28e4a8518fa13e50ab212f1e4559729585d8498951e5530acada28c97a527882663c93b25e2ad2122427ca9850a8e09f2bc2424fad213e1ec4388b18e2ecae92a448978572ac2ac9b855a8e31c2ac670ab21cb9244f5))))))
(br 91
(br 104
(br 132
(k 8 15 0x52c7510e0fa5183f90a1212144084ed2127a3a9820ea1362764f4754843c88706093627c8512b10ab28a323413e51a2a08709f10eba85790a3a8958da26c3e8438aa2762729e89f1468a816353d3d13d454752423488f9212560da21565234a154caf9471062a6969391152728f89c9372429185588e88120c4744b8d223a57a560a24745787a2422ea225471235945353d13712351d7719c23a4e48aabe18e9194d27c13e4851d09f27a95a76057abe9c89e8bdaa655ca5a3e4841555c575034912b393d11d5645548e89f4853713948c48c8e84fa429d82bd3728e2a69c89da7a1754749eab2958ea4a857c7f15715f1fc5510607f20c1fc9f07f23a3a92a12a11d2549718420c474612bc1ec474958574491ec4683d8ab23a2a8b22562764ac5527ca3087214a5)
(k 9 17 0x60899a5a27c3a82147545425e9c8b113225e554c126a2ae4dd154c41d5210791124d88725627c225554841d454c564564951d4790da9c84e46d15f1e426c752c42544ad212144bc9907d1122f654c9306920cc10428c10f22252110e0a24e43a8892be4a816c95264264a345448425461461460ab23a82c5214d53912b2144d428c9093e13eaa82649f4e427d2b08913e06b27c9c94233e4c83ca7a3aa2a12b4d45089506b1624fa5a9d81d4c109c89caca3c9422664289e93b07954d1525a12b0ea4d4792c5312bc12a3a9352aa0d221c554b10fa3688d2b212a2aa3a94d2764485249aa765644389a8578ea0ea4d8579351752543a9320a98cab28951f53915909511f2eab2a72a584c9212aa2f6484af46c0831d4b3ab213257c9d9364842ea9c9351f5331e41123c8a9a722044f45ed4f1a406b2bc4487d4cc3f8a357c46c579215244f4a78a32be1ac1ac12495146b38634af0fe15e254a318d1464d828ca9a72272b38fa3c9328a81750da4c9364a8978951d48d84a8754842645547d45412a1ac99035a661332a6ba92a14d224aca423a95e6080cabc89d92a3c8a395904aa42439121469ca5a8e85888111a1363a9650589714d40b11f5354e44684d88910e3a84487d07f1d446aaa26a4ec2464f8ea908f225620c3a90a0870872ee8e84387513e9dace23a0f226c7516d4ed2145452c908484ab234554429362964e499304b90870a34eca5))
(br 99
(br 92
(k 8 14 0x256256ab84188e9394eca896353c5251b04751b2c696a8e13b13233a3e08519c0ea608575655955d5d4575851d539137554a89251e40ea27d5d10e13e40860ae20b2204a54b44ec0d69591d215155643389d27625c6b13b1024f8c18fe13a3c44289d8a7a5a438c126c25ac190628e3ac4388ea7610ebb87883f93a3054109d27c6323a99a3a4f8c6af9832ae47c9b898929236bb81d56d155272aba7613e4b49ca563c81369b89ba7655c8f82da563caa6a580f64f8754ec8e8266a7aba5242928e89f4dc4749c94116727c4548ea929d87a03a8f64753b28e958438a60f24ec4240ca9c8f2b181e436a12ab89c91f574a584e48e8f29995109f2744cc9d91d04fa769ba5ab89462a61361d425c2048553d1d0790872052b14f12b10e4b91a0d29c82343aa9e1e4a10670c60ce48d370890792041ac8d4ec0f6a792e0ea3f93e03c8ea9d88528d21)
(k 9 16 0x10e959121129d93725ab393d42411225a4393d3ad010f122a484968810870a32151d028e3392321c992421364a89d09693627406e3489d92d26c950555644ec4ba421364dca32250931448c1125d89b4241ec7505b2ec408553c43c4611750531fc3d9124a88093a13a4c88503a91d0288ee1ec8942442847c9da1226a4251d1350e24dc99a5a789464ec44896a3a7891b0891c416d5d0f12cc4c827c4b9e221c4c818c9d9321ec4488ea6e46c9b4e42b23d95725607b224a309b1c49e8b342427a2251d0449e25d8af91d4047704489ba5a8489927a25a4251d12d23a4ac8489f27a9d88481dc8957c3c53b13216426c3c47b07b16c7527a9c89ca024a8f25289d8850455315c44dc4553b1a42524fa422968d8a526c1471a49b21c5042288d0790fe25c4f94a06b21c1fcbb2761e49511f28c21c9b08712a9082ce2c94909720c8714a27a3c84f51b23e4ac53d2312b21c1ad3b2540ea9693d484694242a6ab8bf843aae60d2b09512b10ea3ace4840b63f89705d8fe9989b53c1a4b393d2428d88a8948a79762cd2b0de21c21d1b57c4a44b4790ee53c52a760fe12a4f87948ceb0bb0a69762c635a561531a494a3e12a8d82be848aa5182ed3723e4ad2109f2429d8235292a647c9d90e09592a0fe9e8974244294a7a94214248452c9e82554d0952642b299abe26e90a3a23a8d84a86724220d090792720672551d02248d19c6b11d4853b26c1023581d5212244e814581254484a13d42aa17c950f20fe5083b93212a06b2ce3395308557d330794049b3acc1))
(br 105
(k 7 13 0x538b117c23a29d772e45089790e23a9d84ac09650a123c820c79256998294958f2a38266529629b89a9334bc0f51f49d14a5184a44ec3c942425374849f0909422764b4265390fe1422644287f424a509c8564f12947913b28c524369620fa90a3a25e132528c109f484f50a52f6519464b8850c8a763c92f2428e84b09d8f223a908ce2a65ec238ea1461ec3f8348b125d392e4b309794a2bd0d)
(br 134
(k 7 14 0x4a95f15e18d3314759c968a3a7225657d4b3ac9089c8a4932978554a49394bcab897a8e12a0d60632649503192aafa3a48497a664d89487911b4bd31304ac84b42ad210951eca584cc9c92a2723c94b1f40c652c475214cc9b1692725252f3044bd310bb09f3c41b5290952664bc959290851a4c10790da4c95e1e243a9e0a33c4a5)
(br 96
(k 9 14 0x8d20c46c96854caf07d265334745a48ea7616953c9d8af89dad25789d87b55c318550af2ae2fa1228e2b2b49571622043d84f47525e25e4086e2649d85a54f18cf501bd552bc3f8565551590dc554551ec1d4408991e42c44282f9321dc630770ea1fcbb3ac1151128e88326c26e8e87924c3d4b10671062ecaa87929c4749707d13615e53418d2b0635c448d4d53c9ba3a23a84b2e1122c48e8754ec159474af1363ac15e3aa723c8a68164754241261f44551d08aa3a358ea2721d4512bc14453c753ad550750772ba3ba5e48c6b2a63a95e0591d47d0a7a12a68a79d618c27223aa78c65349b2ec954840fa264951621e42544bc2f926a38ae93955412a9ca7675848c8faaa8489c8792e4750851150592147911a25e3a93d0970da58826c9907d164554751d64aa3a2724cc8e93111d4dc5553b4043021594742649d9574247d254474b113b1e42349797212f1fc5383f92a2c4eb4ac4e44a82646347425475aaa09925446a7a4a41324286512a23419c3283392a4d8f212b3d4b10eb11547434a02a4853c7aaaa4ec12a9c849a76758b905885c85c8ea3d55953c53ceb4ac4d84cd5311a26c54d370794ec53d6709d93353c9eaee2eeaa8205514bd1d484b3)
(k 8 17 0x25c4e8146369721464ea9e146528358b12bc25c2c44b4a54ec4c92a474274274b90832944482495e2d25d89d1324a83d8a392a1429d94684812a448874244c8b921407f21c991722c46312d2122544385185888da124a95e36a5623a12a57806b2bc9542428cb795709f424b1a76958ee2764748102049f27626c29e4f92e0ea519722920ea9c88905c497a529d85082a92a12e4683386d2243e84197212658a9e4f95e0812c51d0bb25206d1d44dc8d2762a62aa91896a764f84ec428ea8e91214f1d49d97284a4208512e5c89d09b28c4a84b9622641fc6904e84ea56519211623e8968f12942641c4a30a494651c4852b2e5090848691724287f474b3))))))
(br 105
(k 8 16 0x29a8ea6e4a421e3b8999314dd5f04dc68a3a29a9889925247d5324c21e4f90e20627212b2448192d09a96678a3a4a49f1720912565c8ac9a22564e53121c24c9585382392d1262449b0a715c24c631160da3d84c8931bd0316666a8e15926c498668de29c4ac14a20503564334d121c55443ccd5dc4acac95e27c09f4dc7512614711c9909f29c29d5f0a5ab2544908908fa4e440c9325a43a3a2ba40c9a92b14e03e99a8183e8634e4871661325749f4c52f024477242ab823a8e4dc7b14e25cb312621c958a5836a5a2741dc910a313124495a720a71369aa6623a908244a726e9793e19a25e9689798707955ca38335670af55d354e426a9c92b23a90827443a7210e9589f294d10c50c5149256a3a3a1394741cd3d2944bc2952b5742e44dd6914a9686695725a57c27d374d455caf93723a27d25049a6e55d2140d3b)
(br 98
(k 8 15 0xc386689113911d2453b13d25a3688b40c116188872762422a81d4b927640c20e8e92122c5644a92b2423188747421c0fa8e8c6242a69720fa19499544910a309a92b28cb94b408b4849d84389d92e25245a5a2aa489723693e25a55c5552112324c1641d44ed2106d2425653921c4ec930872441bc1222aa424d51d2540fa12456422d4f1552112b28c12b4b4aa8a78fa908da2b20874853b1551d49104909d85c92e3692f4b44cc9da429a93e06d4ec4dc4893e13eaf92f03693e3aa0657823a909632a6116a39570914ec7b04ca4619a978de116244930458499228e82447b1266684091b48c7709128e4f82449f25cb3)
(br 154
(k 9 19 0x4a9470951d64f84a89789f3acab0b313b40c1763687522c1ec5393b023a5a9b87587593b1c49707908b51c4b9372049f04093e2ac53a5e04ec9f53d2d2064397225e52c0f62ec4b8a73ac43a1e46d3112604394e10e558af0a31472ac5c83194e1dd1d0a394e1464384e86d2ac578ea03987529c8708726c49a1e8193912b12115f0c651c3652d4acab12645811a2043692e5583b9362a212e4e87b18c4741d49c95643c6f09689d60caf8ab4bc1e425c6324cb33341563ad5323a2729788ea7613708753c6515f28c578532ae9d8931362e443a720d2b4851d39574021caf1545ca769693156c2da53ca39574e52f12f10e2724753b48479049883a5a13e2ac47c8725e57821c21c5592f164af1363ea723ac9887915b25e21cb91324e84e89d855c9ba5a3895e26c2ac25c9f055b0a4b54f25e21cb908b06f09f1ec4e499956a38969392ae2728f90f21c1020e24388eb389593304fa5aa383aa3e13e8792e75825cab9d69889791b15e4c4933641a407128c59a76ad89c8af12d1ec4e48791d25a51a5e07d4ac0fa4e8a30874ac4ac970aba3e41c8b4e425c21d394745d4959612665e48ea5a0af4e48393725a9095627229493334d1)
(k 9 15 0x4b94f12d3ac9d80b24852b4949c99a14622cf50484eb0952bcc10ab1b28189992b2360ea534a48a540c22d210a5404cd07503e9b24a8b30d94acbb0b3055a56554752022425d91d34448425690892a06668458af30424a15648c9d9594ac8e99a554b312a0ab254bb5442920c687a920c69593b334b312a1565c85588725eac8931652ac4c99a0ee21caf172818819b21b25d8264cd0f23642566694668abe4684dc0f6a39ea7a9ea5593b0da4952102b27aa5e1ea499663b88b01e9264a9822424f84083d9372cc4597213321e1dc9789707712e9c81e4a52762767a925156a49212cc4599a1820f29783c8991d49d89307b2541d48090e0871d4b90d911619a3c89d2724b4a509789dac648860a1e1d52512527d030770af13a5589f10e0f22aa90852a0213921cbb0550f22949f06c92113a5586c92127c27c872360f2334404aa93a4840de3b95e0de8da5e3aada1b24e41ec274ab13e21c21c27d371e4116948aea6246cd91d425e4e86c99a5286c8872555f3449b))))))
(br 120
(k 9 16 0x1352b216eb392305b8c756431d7554c1552dcb3a765044ad5905b90e4d421cc754d6b13b09a92b09493b2ad4321d6713513e6382a61725652150c8713e18e9aa460f211f2642653b21c3d85c93e23e204a193b28cb753c126aa94f0950951a690aa62a6a1828ceb04aa425793d0af1a44f4578791464c8235212e4b71612f22549ea469b80f2bda424f40d20a715ea1ab2909512ca9193b1634ac5942d41e57b0b2aee2d54329e5bace938a192b0ab24e13553c5452b286b3895a4643850d59099a865e5670318b759c13eaca5650c2aa758595d4992545c418eb89322864ad590915a4c9850c871791e4264acae6b084caea9e85b89dace1324ec5ca6a2ce998558b749c276c78b92d65652b28d5f0538b94bc28690821d432a29aa4605a93229d2f62459c29d2b097a6aa3921126b489782352f4ac90a520990952d257a6a26a5c84989548425e90a525ba3608d24e6393516226a5389a94603388b2641c453d755645c9894d426e26ea9aea13553ca89475ac5d53d2349f0990e20a72b228d4721c7b0519374d42b29aace2aa9392115150c27c9a94e16727c43aa62864d4b484aaa24a4bb4bc11a29c4394354c9a83893249a1e25e49c8793328e12aa880795856508708527d5152c2544398d12610e49d6559c51c4cd675e421c4f89396e518585651335e498851a6a2f2635274bc990a29275e4087126b394b26424e4caeaa88b214b08728d2704d2dc4a821cb728e16e24ca312aa8ad228e254439651321e469097a4e1340a310a938e253475025497a4e484851e429d4328e4bc9a8f21f42461d4792544d471122249450988f262421e49d750790e47129a12440aa210f08316625438a4e42849db51b551c2ea93aca2ca878ea2ea90842a8a3489389a895a8aa892f0a5134294a89750832a21ac8559450c95927254995650d)
(br 104
(k 9 19 0x292079292aa8b70554d4ba81e4910ad122ac9892922649554412a44846d3d112255492b20578de27c8909e92725eac8aa48c49aa2a284a95125a308515610948d324e9694116e1e4ad13228aba8751b44a4624915ac498b70b71f42dcad5141b47512a24e17622c0da24471091254af13ea283096e4484f8ab16e14622c4f8912c2a29720ce92a44ab204f8ea1c822c4f8ea5c8b727624c27c5acac95e5442b2a188d2544bd2716e44aea08728d350b126a6242c4224bc92a1142f29a8ca38810e37a5e2f2918b72b47948454413c20444a52564a484f8d21e561121055a4e27c6311b0a3564b712934c485495340ee5345ba9209f25e28c4aaa22ac544b762427d291241ec242578670d24a4ab05883924607d0e5475443490709091e9493e14627cb71c4b50a2835912116244a2927564a49560ea5689513209524cac8565232762652706b24e5595e05aa3649899041912264952dcc114113529226e3b88713b0ee4dd7517541c4ed2704a9325b9462d626a2449f0ab132132a492a0872523892624e4a49aa7612a132608b51491e4b70830f616e2be3893e24c4a4ab12b05516e43896a6eb582454124e0f25b9354eca359c254b0857d8913b246568b3a8624eb0860a923c828c57857a923c82bd310875246d0630e2489329e83e8a781bc9f26e26e49aa6a189ba762ce4eca9aa212628c53c950fa2764396e0b3a864ecb749c08f54c498a892a3ca6a2d62a216eb5a9e49c30e15a348f252422cb95852348515)
(br 96
(k 8 15 0x939232444985591e2b256859cb72244ec8a8448ac96e48caf12d5245243d9224a82bc6b0954549908d1a6286559271694ec24ea4a46588498a3ab217522aac8c714ea189912f0b124cd310d07952452c8d915264b74c40fa0772cc3e9321261ec3194e2b4791560429323e8d607d2d49296225e39824c24c792dc9d8498b74bc1acab1272c4af4a425e3c9272762ac1f44a96e055ad6a192712f24c46d372a2b094d2962d6a788da5e5b8a7a7614e49c2dd2f12608d95e5b8ab5449dad244826e55a865446992712720e4dd2307aa9e5b853d5111a50c938b74bd590f50b31762c49512608118ca70498f25784795614e2aa2bc792dc29c0d68a9562c45b8d220e2ec4986718e29c5b8b49512b21228a8b749c0da5b95e0955148d2254903e8af24c3d88d87d09329cb70b3ad62dc9588aa6e49c979561715453b4a521)
(k 9 18 0x52d3115326218aa88f20a1a06988c526a2dca3028d51156429315245242a255ace0810ab1849dace4381463cac2ac821cab12b2dc5384393e98a2a0854bca59752440e20b718515545450ad0ba967454a288d1b448a8213e29e488a32561469b85783188126a45822d432a20e29a84b5351b49f03890e41c5649f2442aca754c9385181023c94634c870a71221bcaf16626a558518379224fa5e10e10a234c7043956488538910a721c554ab22c10715549c8726e0911e46f22caf08d2cc514488568585434dd151733149f48c27c27cb38559224385698e2ea9b84394626e539274ec1d421c8513b15e3688d94e2d64ec9393728c29c890a327cb74845240ea988f226a54409f5a447a4a28e388f21a494849d25524b528215134c569752445e4712a22ea6989a93750ca68ad43c37862845a6a83883857ad654416b2e5074d4ab050c7121e3c8ab24c9384483993e2445785789130e2394f28c4d4ab16b26a5d89f0568f24d55921c4d4468c51dc4d4a717907b554a4a4e9785ecb792d0910af5541d443aea4d57941c0aa255591a441c939515242ac578a704fa0e544939225ca460fa1c42ac38a8620e91857a6a20ea69272d410eb48439724d53b484b10488184a8a52504488409451754c4a3454b909f2d499)))))))))))

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro c hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · refine use [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, true), (124, false)] closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2, (hp 3 (by decide)).1, (hp 3 (by decide)).2]

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1_H3.result
