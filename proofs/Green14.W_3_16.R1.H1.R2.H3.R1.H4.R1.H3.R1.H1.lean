import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central words (distance, word, colour) (3, 1, false).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H1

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000060004000000000000000000000000001, 0x90038000000000000000000000000000) :=
(br 130
(br 103
(br 132
(br 144
(k 7 15 0x18a25c444b19722942944688910224cad1631292a68f89314f2a6578cb25e282569521335642b427ebe93a989415c4234569a21162b4688ea0ba24d4913654ca90ea1122a659c9b204668a69412942a4ad11115a5c83a88d344bb044ac6102a98448af13a5249335c32c47810e57a6e334ad0cd4cc5c899902252548a889b923584a68a7a664e8b68af4bcc9)
(k 9 21 0x299722224b85c8972743dcad09d09d22cc51931935c454c99afe16d5952f2925785798603898ab691f09d4941674a4a293930a19292ae2b28b288da82c886490224a5049127a2c62665d89e9711712451f27211b5c4a0a5e3022b29e891495490bc91f52411657a52989520b7922578b91022a47382bc911592a51f14b0914e44095d19a88824571364544488389b22a4c9081081125236b8a5e50447d590671722bc668bb4444453952427e8d8c38398af4fc9790e29e5241dd1f59c13c9989995e15e9f9494dc2ec9793f11625e579ce12314c39c8f126252999310f6524979eea996624a4f426e4fcd9292408af494a6848d375141b292a7ab0891a720ad4f51f14710247c9f85c9ce2bd290a39922521928fa7e534a482bcc9494295395c41764e864a7a4e44fcad15d27e5c9494444a54108123e0b947d491494fd3112513d47c948b282b4714a57103893f47c89a8a4e428e94a82047ac68f8e715e988204a3a3e4e4a082ed4746d492a4c71370e70739761cc5c55706926d331494fd250e72922664b8999292ec69a5e097a9eb99261314dc4dcb914f26e94848a7e88851d3313117288a2612634c4943b95112e274910ea2e62e45cca92ec2a648b0a0772ecc914718a3242a45289113a5da7a26e1dc9f069a7a2a22a5452b42b2489128f9de0c92629993f28e19624457a464f4a484cc7719619257a4a2468882bd532be2ce999230af53ca3a266d8a48a6a6e2922666c93f27aa38224a90bb36457a5e1521769985d9262e42e4810b71591024fa8a126a385da7a0a94f4c90bb0814f4ad47c18ec794716e9889888d9761332624f4bb2964fc2ed1b0999764b89893d31d1f0a932c2e49e9b22be53c9b89ea5e57a261b21724b85695e2ed1105944495223e5d8cb1b2a285e4b91b22254d0d92443655148cd1))
(br 107
(k 8 15 0x136262569761e44e4af16112f3bc4e5030a653d1111a2244ea922225249f0ef22222c4f9221764088184f82ba069a88115e5253113f1de27e57a5210722c4f822ccd1492ec8108b10210222c9355c2ed110bb13a818458692bd212e4244a485bd175845248aaa246c1b638a5213736c44c4993e40d110850b78d24484994a40c22cb948445c32d2908b46c524af0cb23622c2244295e24c0af4a4a6ac6172a9893525210585214d4a893f40c9d08b08b2ca9c9491ee2ae242a4a3615a8184fd210488f69a93925e8899a6489293f13f4442bd151111811768d915254254b189f91652c10222cab46c4f8a71860af4e422d491025c824c8b12a2362bc4449c916528812ed1704489113a25430ca54d446cbb40cd9)
(br 137
(k 9 17 0x1330ad34c5d85698e8f85c8c70b14fcaf1960b951c51cc725e81854959245312a215112240c339764fc244d30b931c0ab5c42242ac911b45c99217245d350c931c4a95e206126488c7071162579412a42bc51d034c5390224910a1a2a1229e99219258aa22b45c827c4395e244a38850b724c8195213715a244af2062e53109889993110e2e46758c2a8989332bc324122648af4dc5cc8f9652255114715347c2bd3746cbb00e654a3e2e5312b22825796531cd105da6646c4b85745142b541204504a9594855049c9251374c4a18a698e27eb3898aa653c161454a895353d350b326a97827c56aca8b95e0730b12ec57a6a15e8b9962b2454162b8848ab29a89fa4a176176588af048a6a514950d34fc1de5893aa889a85bae613e6393f1352a2569534c51f3a458428e9992324a26e2be928af2669eab2091584216344bb14a1d427e559452a61769b92214a64ab22c53504d84893a24c439662064d44b93d2c40bb4d4b125417610e5992205d244af16268aa21621622cc5793323648863a6e13f0ce488af18eb184d53722e4942945cd3528e97840d474ccbb13728e79a8227e59c4d49f8a796740d2f02bd3f2ac5d8b90bb23c69a2e22e15681a8e1662c2574a89764fd3704aa8212a4d88d11e63881a669c9b226212a2441225d91e1762bc27a8b9629b8589aa1aa2c4d318e9c85d8b318aac827c479a62bc4a897179274638f225e4c4ac8c720415e3c9a22660fa15a2ca725d430a9caf225e4cd5d1392f247c99ab227eb089fa6216227c48a6a15b4d44d4a7aea584b293a5c81b63689c93f27c53ca6a2e27e68839a6a578b0a0646c2c2818979de3448b97629a36c9c9353344fc26d65272639922a21669e95d0b2a7a53c579612b25051713d1514cca0897a728185045897668852852937156274950cd2044f4b092213a244528812e44f42e5852c53536511)
(br 152
(k 9 17 0xad1a52116f48c2a69094725455c2a65292348459892a7e15e81a724d42ac55cbe96140c2444e9de1372b4db18e09d5249c858a7a9f9354444d52903487715a1293bc9f8792424d89119a5885dab2524811252661294dc539b65645ba664bcaf0772942524d8a7a922b50b1533344544550315e4884fcf309f2c42ae529761164884899a2b51f11f1962bc51d032ae918564bb2ae2b21764e4a565ca789f0bb13e57826a4e89316e10a2288d2bcad0ad1373cccd484a908b2464e90315231c4b892a8e2064593e26e4bc9997615e5ccf311122a2c5390a3a064fca926a8a8a38baa2aa4824d154a45250b24613a90a9e26a40c5652131a22a4885d8978e71cc2dcf31631e69185d9ee16e48c638f751c52c9984ea7e13a8187ba2a4fae615e15e548458c712e4f84988b12e1164fa8e17d454911152423bc81b1aa78ca0e74841163cd2155c4844e93f2a44fd111630614949091122a2444ea924d8a9826cc71352bca926626a4f8578a3afa2669288140c24a4093519a9f8be8b7162205212b4b911515e30c31c26e568c72bc31cc31e4468b11221762c85989b2161269085244a89f0f22dd712828a8b10fa13e23e5593725e072909231625795208b040b1a5d8af134204610af1ee51c4b9622224d51504089f45448afa0ce3ccb72e4d112527e51c9b8929730a955d2f0244a915e2dd330a94dc4d44f9621222925d848a8e4ea2a26e42c4dd572b432c63a460a92ec2a4910588579525d9471dc2bc25e5d8ee2e69f93e15e1724894753c2445da7a16e544ad47ce9)
(br 102
(k 9 16 0x469762242148104293624c579e616d204ad484144739492440d25e43ccb91392b458c79845a7244a42544b105592226e2ad590a4a2e5646389ba9e9c82cca703aaf2588a518e2b4790b3292156b48588f24087984b9762444845d92f26c4e4ad2e511063857858a3613645840912798349392b521051244a9163057ae2928b29150a72e2684910a7a2a5c885112a48245495642a691949584584244b2a4a5248f91b206a88565251850d256d852255730224a81811644b0a10aa894d1268f8b19152a2a482ae8d857a6e31c5c9496154f1370b1534ac95108111654442a92b683a8ab9122aea8903292b0a42048ada2947713918e4849a95a2da4d8b6a922c6b08488ad0b329415c5c92f26c4dc55c8b08b46c8f0a513663a9e88830829c4da928a84daa25e4568892c2a299226a091204649715242453916215ea088f88f9495dc46d4f09108f916bba7e1762bc9f88759cb09161163b88da9e27e4d82796f1cc525390a51365d8af4dc2444293929c4bca48a48c926a8d9ee5988889f92f28a30a9c8aca4a3b865191504204194195732442a4244b3172a7a9214e2c507141225170479622ac0ee58432922122b19660893244294e08d8ee19444922504a9047956294449768183a846c8d12e294bb111324324a931cd9)
(br 97
(k 8 13 0x4e4a08f31765442ed211211e411e2e4d315e4889191f44447c919252722865c85c89524a489491614d4d908f922151244bb172484d10a517631c4d4489720b92ecd113a0f3344b89230a89a25d82893a282528198919a2544910d34e4d951458846cb495944447d490b108f4853920e2b5212b224440d612920914d49c94318e88972122564245490c72e4d10c716d2ec5785d93e9488b8294af27c8d8ad0af2449188f8ef2ec639d229292a7e4549494b21650c8d85653d1590af2947709d31d1f0d141c2ec4a8584b30ee4889f93923c41c41d6127c2ec4f9233451736563)
(br 92
(k 9 18 0x41d150a489123e8a92302c640a66a491720692863883a52525371291b29ab0215b41d3908d13526e4549c892a52c08e209495e40c122469373653503cc5da929488a92315749458d351e66c902b0849820e4695e11a548970811ec9f10a0f708929439c930498b33dc3921414922c85112408428af1162248d2ec2a452c9f95722c6984f95e79815e4590a2042bcc714a64a420a64cc102c28910f315ea48ca13e2bc5d88548448c52c79a6e51c214529762449b1214e511045d3514d47cd90ab9334d5490890bb235213443648393515a08f90728e948ada4640840883a9299826d494dd8111519148d39107056a524d426ab9a92c09391841071164089b15a4dd8108d4e47114927218e2ecae90348c0bb45c8a947364454a3a069a89193522e40d1b58425e21c999264d447c3cc4cd1f6455913313526648d5960416313eaca3e11a9194715a46d7911f5a42462469aab246d610c7324d15144d44d43444092f27c2448d9e622aa38489331a2648a38b193745c8d93f5854904553514548d61091a8ac08b13a44d4c0891aba59431d491471a615a27cc714725c8104f9023cd91059a7e3bc9a9621ee54a5218e2bc15a245151629a9330914bc94a720d226a48c9796d1c4528578d29487b27c2ce9495a2dc5882dcad2040712bc9f56447c4e82749f12623c42a920f22741ec850851a4af325210459491cc26c4e8930874e413e4e96622caf09d0ad4851b090897aca2b49d09d13e51c45a6a4e5030689260e45249d2142fa4d49d2443cc9c89f1352728b87989f3442cc4fa066c89b93f12927e649350732b49c89ca066384f8911162b4974454f)
(k 8 17 0x15231c698814a571282244b088d97913d6445048dac22c6858245912f21394d56148c2442459147c105293645c42cc9aa361022ed1f044ab248848ac2176a09d21621262246703651b1d2b892212222a6c92125212274894952b184e426ca91162255322223e4448a93936422a6c897a72484274399529b89098e0498e290939292629412a48889193f26a588699124bd290a9a6a4a49b92f3a49f03c92a224978b192218e0ea48ae22c4d109485ba82208a09a24e43c8919211a40d2a09d22245288d9221a28895a11b21c9a94916e1352a4d92a24e4489110a92c4f309488ba7224648848a2a2b826cb115a22445c8b08924c484a51cc2c41c8931225484bcb32e216254844a4213d244d146c46c9c9512c2818455170888f68188891736c1ec9108507b40c8aa422925493a09f2b45283e93a22cc7324af))))))))
(br 87
(br 143
(br 121
(k 8 16 0x555211211214ad4d27e524a783653f2d256499888aa22b29089e861a7e6489885499a095444c31922565caaea9855c2e53125ea68a6a6612a9e89e9350ab97698898ac62ae99aa626227aa9a922622ee619274fcab04b8aaa4e294554b748454d2513f1214ed591594f44f424d2108f32450a922b258c9d9210954ac30d3f4456f088a7e4ac445350cd4845494946c1dea88a8a7ec2a7617f4ed350e55949792b27a30e594aca92292988a893f58c4fd4f13129e59430d3f49c27a524a89694444f55954d29)
(br 97
(k 9 19 0x918a4ace1174d4bb92f117565571a720e48d3f02ad6327ebb91708706b0d11764ac872ad5707b09d55c5714a2143a9232b23255725e4fc818ee09155c4ac9d25c4fc394bb8a4a2e9e8ab93f5cc32455d9f13158c819a24784a8479a213a4fa0e13e15a41d3f2aa4ac5d85dd511775647496722eb189fb3e0752542b4d11de0d122e6c8872ed571212623a44fa0639aa612f1dc4b90713e1211a24f81dd2f2ec45d3d1234ac2844f89909f244c92ac27a54509242192a485d8ad256888489114c49d09724e2b283a7e22e4fca48778b1a9217612aabaa62469f8aca2e9e83ba4212145d070a8a7a2a698898a922c69d93f34454c8b8a8a7e48448c529311ccad23d6f0564c11d42849d1d20f614e3a89d0fa13a4389190a6484c8c1394424ab95313d2d24249093110e9f9352b41a43249d1462dc8393e2e207d524a11593444ad11364c715515f2ee9594d1214bc2ee9faa214a1224ad1129216611e689922a649a7a2c6644658438e649d3546c484a489d9234fc25c5684e98e41d530ad0b73bc4f90754529)
(br 91
(k 8 16 0x11b11b34c3248d94623c304b903314655869a52262b887293a09d53521172b789092731c8d8a7a5215724ca6a562364c4748b92529aabe1ca4841ec4a9de2ac5547294626a89a6e0a94c44c53d2560c759c7792b4445349b9514244c535252918226aba224dc90a2e1514dc698908a88933247292b5bc4ac7784492a2a4648c72741ca609372e45a4aca521372de649292a255a761a248424c24d5123613e9991325c534898949694c4aa9762aa5449599a0bb4ac72aae2a52f)
(k 9 17 0x1961ec2b4958659ca0f68b9594ec13b32ce50874ac5704aa224a432d3148c1ed2f13118a1969b8d308b9a6a98548d931c9f15327a0e62748da9a5d80a628cc527c2624ec9f30421c34498a5e10e4bd110a9a2241c9f1331534d481aee2c644d174f49a9172622ae45d372662a629957344b9933206bb907564bb0238989091dc478979a25d85d9530c15649f48c48c564d12a62fe58c5320e10e27c55d234ac4acaba2e6384391711727c3452f06d1a2778a5043976425230bb4445c9221634ec9a93322211291996558528d108b9561232ad5702e88511e14cab1eea9833abe5d89f09f34c930ef1111110f68b93125212c5588892b48c528ea1964a432c98a461a2888a99a61a24986594a1465c93e1de304e50d32442ac21d230ab45c4449f04f9969a87492929411e669292624997658894845a4611e598b78ae40c4ecab0ab45c2245593b09da424449d093a7648d2927c2a6978ac8c11594a4930f710e2469e8499a21984dd232a62e44b09eab28b844833972544a99292924f8a695326a524ac897982222425231274a440c1dc47a6648d7713d242525172acbb12713a2462b8ab0932a62ee48c9395645c8f02baa61268baae17613e498ce2ae3dc2a53313b2664289da4640c938f677853c518f62222224386cab24a52307b15c24e28c9d1b24f84e80a69e92b0ee41c94aa62529189f2846895611355c5386711e27d1731cc9))))
(br 123
(br 100
(br 168
(k 6 10 0x115153484484db4dc16222a4fa42242a98398ab4d53b0a485dada90a5e15a41c7311252442a524bd33044856a76949211de7592f23c5849e9561764e509055a764bc730a991e2ac584ef335230b329e3451b)
(k 9 17 0x1214cca48b0a6a49c5848ba3648c64c266a48a7aa6478cb2ae9d8a79351212daa6a5e292292509092525649788498216f46c48d39266b88a995758446cd14f448c55ca796f16f54ca4a762c253d170bb9232a6479b629e97a860b1a2e54d3513915326663d2148c1a45ca4e24e608a49272729789ca2a12f29e90a36aa84488b89a92f2442cd1b5244d44d4c0a464bc4d4b11232b211e48ae22b2122c089a8e28a8b0a4e9c8604a12e2304a48b14a4272b893d4245248d9a213ea48a9b027596315556448d090b949c3453b0a4aa64bc8493b4ac604c49a536aa78aa92b17117d565391812b29a8aaa5e2b25253b6745c55548c8d94929e5349a9291294ac4d52712716f302a68c6aea9dac29089a04ad15525572464cc4ac1428bae2172488b10a99d61d6638b9276918a9ac29c8a195929e5252914f08b18e948d1048a929ea360e24e49ea1225e5849992b05dac24d5430a1961565391615b4274b694f2be4ec4ecbba522da53d2f039a6625eb7aea2ea8aa921234e454d2b0b9352978a7a6a30299aaa90b3e0da1494a4ac894a6a12b24454ca14e51509f272272a995945c0f660a660b92ae50cb1122565a107d122c0a72122b8836891584848a993d162948d148c292a987b1223451b14326608b1a23c8770e61b455962266276b189d88b50c8d89da463d848d4322e4d49d8a194d4ac1ec4ed4314d4ac8ba921129993e90b0a03dac20d2ac9494849383da2a22ab28949622ca2ca07b212298908d2a990e0e628c3d9622ca1fa462520bb2a5211663452f0598758ee0f677a4634457041d5316628c35d552865252122a49c28c8493b48c4852f27c073212a9a724d454c9a93948448c90ab22ca9794d099aa6a495627650c2c6c092724655c7b292133484a493922aa98285391a24556536d37))
(br 88
(k 6 12 0x8d9211762943153917236430465a520479524a4c11969885d9a205f2e44e91b0e54a428c4e8ea5b8988d11962ed350cd256236688689721124c4688b92769085c8cd11e2dc5da723642ec305514a523)
(k 9 17 0xa998a31c9184f9b209f36427ca909f4253b0cd4bc2e42e4c7090a4e1ecc109f34499982728d14bcab872a9e46c3313310c1f42253b27ca304f946368790a31d43d8a60e50d127c5c8be2ec4a4224d11822e49b0b18f62ec8f0d10792e4549169196e04da6628c4acd12dc979530f64c85483653948ca187345c14a1b2728ad2844f891129176364a90b72a60a52a5214245c8979a218e2dc4f8912648702ed2123c9192b2c22462e4d12362749486694a54c2765c93e4984a49aa6e25639a420e626a90a361764255954c5188d92124c939330a324230427c7308393e14672ab22423353512114652865a660e54ccb711524d3b12b0a92569082e5213942ec9f4bc4e46c860a428b82e46c88489f285391092ec2ecc105c93e988508891320ee548b91b27285d92219a0b755d3b0774252b48cab0508a509f2b2628b74844c89089ca76848638b71265c8910b72ec668529350a512626a3a89f12aa09710751c47285c922544d90558559caac88b82ed214bc99890a36498468729563a8488909ca3d8729321220d628632ab205356489048559225371294ac4993e0a94ac4f8e518e5b9827382b4cb09f0639ca5086387509d2a4ad1432a66b82b46928235c890ad2cc31cb74844889919a04dd27495411375444ed23129276564a8a2a24a11aac91512b2a44a48a8451d449a6208f4a45bd591270a1a762aa2c234a4eca8aa834875395590d71cc8912b15a8a8498892a41d45692e909821564ec919270ab890aa660844a5231d2b09f4e43042426093b5bc2ad272722dc4e8cb19a3a80a6a9893286958939826b8914244cc568a884acc12ae23d2108f0994ad1554c8b9270791121d42455908926537344db)))
(br 153
(br 115
(k 8 17 0x4449a9720932e4b3109394d913f25640c909511224c4b893ebe84f8448f309f2ed2108d5c4224ef5645642b2779764ac564b3126126818da02e8e6ac92125649c565372364a81acb914e23c2646c90925453cb18bb25659a220909125d903394126b7903094a628a85548949cdb02e82ea524483988f17227e4ad1b24c4c4ac94e262589526081945189712a6091b0c12ac4e8b90f624c4796e29e1d62e8a9895a5213a1d52115613e5c91b24c2953b14149c454454ab172182948a524e0891765549c9522e5215641261723d93e26e2e4ef2dc24427c4b859922a785ca062542a629a568898a0589de0ea6daaa282548848d915246d7107558c16224cef1b69c829cdb09097213155d5323649a561721722828d9521dea989595679824cef2eccd)
(k 9 21 0x129224454589a20c7b36aa866aa24a4315592ee2ee3054109d36d210bb2122ae595230bb274e50a79b69581dd572ca564b392b09516f1032429b860a524f88f0b731e40c9f4dc5c92911e5d8a30c92cd5f121262ac9092721ec4e93104d96e5da6e0c91ec8f17214f5652948c26eab93529a4f4344959232dcab1212f626a1962752127c5944d57d1dc4852b3cc5f4a09292aa9d89085493114d324594a0a124e929141090a9e504a18c94a44a4ab1291920d25089127468912121324988cd29cdb49ca98226ab8a9859d5744c425492acbb0f6090aae54cbb2942ec59c424bb27a688909ca5b8898cb95649c2ed290672e4554b729e4f854cbb12659858817233ace55cc909724c2aa909352dc5049e864a925dca9844ce555cab3ac49c9a95329e79a5e0bb1d64f8324e51532a43249f1a25645d9260c92a46589487327c688934ec17619453c9d0e654c5c93e9184f8ac9765244d53b1ca4aca98a49350ee10a7289f3acab0e50bbab25344bd550b9976a8a422b24a4275551569a8a0a565ba0e1533ac0c51dc839d62cc498cd4bc6d8f34fc142668c113a126172274b705b972798a4848cc92745bd270931922dcb9090adeaf8f614e49d2966c53c2624e9510b8a523054f15f1825c96e182314648a896e3442dcb959c48c565292769393e336084992af95927c176af84fb361ecb7068a2a4a4454c136d3714f1675444c42de3da7616e49893a463cc8f0909e64c49a898a4616f4e490a764a4b915529a3a4a89312742be9884c55f16e3d85ba525341829192927d372c4454948f312936c36c5d8c51622be4fa6ea082624a5232569b95703d8f32ae588930cd2ce6da2a1314dcab84e9b63cd2554cef))
(br 138
(br 83
(k 7 14 0x4489115c9d83b8a921c498f33241ec7993213a0f6548669322241ece907b19290834927244db1210d22248889914224c488b9235592722b4649212621f42529892b49c36d4313b2925844fc9393b4f43043251b4ac2554345c143584a11d2304ef03498e254488c141cc304a8771d44dc910a93247996209d4849a9291294ac4ec6d8a34dc24c4a8a946ce7)
(br 93
(k 7 14 0xa9854cab13a4a4c316e77861a0e2624f44f55f1534d4aa846c932aea49ce95855d5344c21c27c4acef30c79a8648c272af891aae50435d430959d64844855954c4d430d2b2aa54c46d410c350c91ac68b81523988739c21d5f1530732ad171112c42c639d3127c64875a4622655c48d632dd37090a824c4918ab8b19575053515715748d371171213cc3452350d27)
(br 73
(k 7 15 0xa9986ac93b23c6992b23611b5bc4793b3ac4fc27e5c92927c4fc6d12a6b835cc909593e79a9e28653c27c8bade4b8478a929e35c23cdb55c23c8d92b28643823d552ae35c27c649172361b4688a953cb70c925246c8b84aa564842546d12b34454a0e09f0ae19c438799571a2a7a562ae40c4ba862ae3451312b2dc53c54caf90e9182e51135c2ae95941246272a98a9ab250c2e54f45cef14f2a64d4949310b71295f455cab1311d6a9a5646ce7)
(br 53
(k 9 17 0x6d9571322c655c8399224e61849cc313e7389b8909674ecb709f24e36c739572a650c4d481a36af8a19031a68b8b18b1aa649c8b9433bc18663883a7635c7389d86b9ce30cab1932ae44c6188f36c16e9b89ba7650c50d0727e1515dce71492ee8b8b994322630c30d771431868baaed7826a564c712b2b2939861d625261863a6e6486492913b31cab92b159252939b62aa1826d8aaa224d446d572b27389d889a6e4acb75fc40c939131634ac30d433bc30ca11b22a4488d117212227c9e96235d35093ae6585591611a24ac9da221ae27c8b9920733046489498631c478d336c30c958d32dd5f6ac27c838ab97731c6b8d309ba7649c9f8e709d986abb5e25215227eab98e39c50d3736c30c2645712713b31c8716227e09d4fcc313b41c9f1271b64ec27d072562069baee0a34dcb713716540ce75fc40c4ed550b19594fd431a68b8ab86da264acef0aca2e55c4ac4ecc716345c8da7e0c931d370959de45cb70db22e6b8b988da064acab9ceafb2e18645c90819cab1ae182244364c31d42ac6391726e4f84acab2645d0850f61868384853b35c11e61a2e64849ca32ae1464ad3b1a65b830430d211744ecb739c4ec2565196e30c738b18d31868ba2225628630c9da7e17758c959834dc54d130c91a630d1709d49c4a4609211513447536d6f)
(k 9 20 0x1221224d85589b0d244848cb71b61862749715614c518ea09d09b31c7509d22430c911722ae558ce12e1b60cc671622a6618ab0be3e8468688c31d44c8b119248c2c461a2e24e798779172dc8f0e7073a6e35d0311754c136338ad19235cc713718e0ce4e9b609145cd10b11291d42e8891433cc2c5233bc7b08d1a22dc4c8b915616e16e779e61827386d9921d2264558e717230c0d2508994444c4b71ae2442441ec693249d095099304265290a15244a4284694844489109111e648619410f6224d11d43cc2244b8f630c488c93143bc4a8a91222dc2a4c909919268962b78870d71372fe59ce70b0a8255d270d71ce1ce9b89b93eaf8ab89f1552446b847a7211e6489b45c50c91898a6e35c35d271273ccef0c92ae3cc44c9198e2ae658649872cc5182c5171ae7584689f09f2c50353c286aa9512b2bb8db4fc739672be55ca78286b9a7e286a7a2e0a79ce818c91462cd371430f326a9f85ca9e4dc35d5f44c4dca08c91514d46b8f32528d859428d4f4441e6aba6a45c3cc46cc310321d5f14f28694a5618e13a9a93124223c31c93a522565585997218e68895a6e9db2e0508d2468850692546686092226426445c9111e648244c92821925089d92b26e8886d8914c43243c89f2629093a1221923d8970fa628325212925c84ac9ba2218e918919662462544fab2122648264c9524d909198636c5b84ca6e36423cc9172688368659110772dc9f1372463a8911925886b8d30c90939923b89136c778748c91211226d8da162244950a4992554d112302b14c2d8959a626e49ca327c895bc57)))))
(br 108
(br 93
(k 7 15 0x25624d530d70d12ae2a29a8e544c394524d1166848a90d127c2c4a895326a9ca5eb2a5eab92526a534a496d14126e4d4a1ab22c2122ac823d1355d3d1392564f56914908f5bd630c31ae1655056d27a8da2e1a211b30d1713e2a297a0e22e58c17288a564949495106b92a27a4a44a8c34ac54a3612f2cd0939c161284e50a94f4395670529caa088b93e1221ca9e89ba824a89e9661412c4489614d44d52b09eab22b2a09a24a527)
(k 9 18 0x31c0f6938c744c88863a4639c39d250c714339c49c479632924e4c345c45c848978738d722e88aae166a8835ca7a2e9c88ba6a18625e6ba261ce45d1b11720e9192609f2de9592712725e5989c92331c24ca91230e724ce54a40be6192f12b1663944a9ce13927c4a9ae2562569c8394a0aca939251272369a85589546c4ed6111b2cd270c334422e938e7276639810cb4dd3d1395442cc9c88d98e4ac72a521e64bc49c9f92b26a9d9371ce4bb2e13945c9b89ca5e14f5ec122b0a6a0f630d6703da7a8b8d149c4e55112727639c8b93725c33463a36c1827d1709e9392825651725607745c455c41dc15646899114c70528915c4b31250e72cc27c648618ee8b85098ea4827d270d70399969c93745c50430d394ac45c9398e2b2a492a12b45c939a2069a5e898529591269d893a6e13949d2310927a25c93a522469584dc3da2613d1ecc313924ca08d345ce55bc5709b89aa4e41d3b09c8c7192899632868b8b7aa64bc498a087111329422652a221564c89309f27e4d44f51718e649ae14a6984ad6f13924a639290771134e44ed171a2978b792f18e3988b99a1a2255070e50e513e5284a98e4ac4f53525227a4d4d149cc314918e1144acb792727c4a495861a4e7285c8a14d431c938a89864a9ce3584dcb0a722724889bab2246aa86488d922a48264a149430c498c9304284a49594a4395510d712249d3511712949c9a96227e12a2cc8b8c709555c2548d8e69e95115922e4ad3913b19a4e535444a7))
(br 148
(br 93
(k 7 11 0xb194905ba6e9098621c4dc9f126a19ce26ea99392a22a509137484ef061a862a495a0e20e8d84f92b064ae2a99310c95242cc5b44fa42368524eb212548849653952f0544b726a50ca9a6e9189c891826cf31862b273a42a1890a824d527)
(br 83
(k 7 15 0xd7091a7e778618ef49c324608c3394c94e5431ae4d448c27e61a126092713f1829d89787288b14aa19274842469586d86b916a1a221ca4d493a62af89f93113f4e42469fa2249c1423046d13f5c472ac29e82a52125e1924fc54a7612b30c648d72849891b5241271ec9099230c7384c9214e4262939e6ac8324ef0e71ae6d92f0c939551151151286778a926249cb1)
(k 9 17 0x9c8c90e534c4e89092e04c9b62ac528ac96e448ac9922cc638c349c242938908c74e44b98a1394849a8ef0a9992549620b73cc64823d233944795241c618ab25e39c5b85491a0ce17c59c7b49c36c5992e4e825c7b3144840c9394ef0c11ae3241ec4b9ca0f66da422786d8c91622dc3248f1b43cc6588498254912b789f93913b54450ca79370c94fd210909123a84482b236c8950ca78c3485271390a1112368970a1b0a9098a2721de30d3f1ca4849396224e8d8648e52141d2428429921271ecb907b28426e6d89f166398938ef1b6478978a51b64b86486485193e1e66586b8c909727cdb48414654cc10cb48ce50c11ce35c27c649b61565b8d31b48908f0893943685b92712e4f9620e912e4f87b0558731b48916631cc55bc2a212e72a760851ae9d89792e9087392f4e409f12e4e58548459a6e242242a18a18b324224262a9e0891e6234618a51723252156458a4e12153caf89e893a9e24ea1ade192a889090a18e9ca4646d8315c2e41ccc9090992242ac84256f36c52aa620e65828cc713b3241cca9274564304db10e2945c84f8db25e64a861b6698ac87389d50d2702727593f4ec5b99220e658d32c41cc3bcb124e18e8384fa5e61811635cc94ec3bcab1070d73248888754c24264a5e09f564459112a6738908ab2943bcb708730cc51ac3cc594e725e27aa995912b29e9c9510a489fabe54d2b16f50cac8758d327ea7a4216e272544d716f0971826ba422922a290a5e9d84b8224a992e9789796e0e515234c9096ea78c3a7e27273853c5bd534ac5bd431431394bd3f12e6ba1227e29e5ba4610939d1b0a784f9721d6648a99529096f41c93)))
(br 158
(k 9 18 0x1254242dc748639324c448a4e14a16e849522924251111110949cc9039a121ca448910b72a410e638cb3a42a4c91ac294214c912249c36c1a4a1122444504b71610e664897424069424a14c431c49ccb0a13245b9d22b861909111324748a924c39c6585495612e1cc444658c92ac2dc770ef0c93944e4950c92a44c4d123d6f0c30c344468839992a98ab937111192a9848d3925681855a7e26e938a7864a4e8d832c951113cc72893992077324324cb45c1923a9a2b78ae2364ac9c89c9921924e4324a526213945d110ab4ad6f1111864d43bcd11a6295531ac2245b88f0e53044a8d311b192689265884896f12b424448a9182122748b10a90e66488493f10946c9c82c46d13b2a4274954bc3249ca46498244b314922c524770b11222757102c49b4dc22c910c91ae40d1b0c92ac3244b90327422c819423685298e25609222284942244608349624a8ae11b24c54854982152ac891162212284a50a1272294488899628887792525e2728b88b95246cc91acc503a56145c848608a48a932525262262888618c916230498a46262324918a90594db49d0916f122325112742945888b9921926d89ca469b8508e91922b24fcaba2224612a618849326098e2aa49c3cd572a252430d092468d94e22e44c55d2b2c614a44459c6b22e44d572c64acab12b09d44c8b9262ae12a214c31dd6f03b9569184e8c12123289788b88ba56b788ba46398899630ef25e2468bade50c8f0d11274c4928558934ac919070c12224e5175842ae95888957262978325571514bd130ab35c494988989634ace716748c244444c91823451754c48c54c54c899564e4445234bc16f44d1145c444848a9162222609ce2265ba6e08924e688a90c33a4a4864a221a24aca9895a4e39d0946cbb)
(k 9 15 0x10903e9723a4388c12122294113911723649923071324305592a416227445444324212649172842129591709321254a8216e3052504dca11921c5390fa275111b40a2137124a10a11e630c6913a25e64a22494225415241354945ba6e41c159304e720e54d2108393758c6b90946c2624d43255f3bd131351090b73246084f9129ba462da11264864a26113324912623042268188192a394a4935236748224e519224459a12112424649a29789887287324c92855c8f2ec0d126247a4611e9784784793148c3252f4856f073a061253a4bb2742464d455d2512f4fd131ce0e94bd3120e55853d1119a29c978b1a721d691943196206759922ec1924499a9089ca6222248c3a53544c2dc98a4a9b82eca7a424fc888e90bb344344c914f26e81a365884dc9193b139444ef12340c4a9490ab0ab40c9b881aa611253d494bc4bc5994146c48c5089305d444ac8c10cd2c42245d83b93a1374eca1844a5e565033252131551))))))))
(br 119
(br 143
(br 132
(k 8 18 0x5d87318e4ec4ad571460e54ec7b2be11e153174c714e34d470bb0d1146558c285d9121469598a4f85d8a713234c242628ab27d2f0c715625e6289f21c4ac568bb0bb3144f84f96649854cbb1162ac6385389f21c3dc638f614e4999214544c978bb07b1769984993355c22c4b84988614c3d8bb15621cb18b33dc6384acb913a31cb185d9565196e05d8e628c5384f8a34ccc10399765c85196e0a32eca998e13a11a27cbb2cc2b49339c4ac1ac4e9762448f0f624c2ecb70b716d6f0bb58c4f5572964fc29c2e8bb49c29c478c734c34c4e93e18e564a30bb1ce2de538c714652cab93f1ccc3)
(k 9 17 0x13e61a8a9595130a4f4186a88648618b9524bb0a48c92ec698544559762dd352244dcb114916e29261a2a0b10c92b4558b754493a7a688564544c913228a508b130c4fca594915a0ce3cc5bb029585b465304204af95aa2856a4e182ac8728b71622a440935322524892e4089324a10c718a4089f8a293f2053b069aba589272952908509d8d127c6513b2ba534325492245252b15a0f72de4dd3b18e324a50a694958c9f825663b4e1cd3b13b4a4c3026a5d8c92e4f314a256224438a539c0f69d94b26a61a4e0f327618e618932a2b7879b1611221c498af94d25e958c915a5c85d8549ce1725885d9922b22dc519129b99a908558d316e31c34d4502754526a534b193b1455252b05389d1262454522a4d4ad2b25c849c499592ec4d4ab0c95445145c96e31d1309118227a5194b0a294e11e3b9a6182ab853a7e2529385098e12f0734d57315a126958294734f4245492ecc33a43443042cc1cc338972e4d30a50f621cc70d32453b04eca592b29c3b9a62564d49e9530e716eb7ac655c9f8538c931c0e69a828d2b5249e97661854d5118e2a2aa9471761622444c8c71761572ec639929e8a8a5e0735753544d110c30c33a4528619422a42a4cd0d31864883044fd290919623c9862a4528ac8c32442944e8913a53d1721d213a508949622a46a839ca914930c7498e2d26085899a0d5146498ab1ce19c2ec9f18631c28c498519861165596e1810855a5a531a0cab685b2aa2924ed2109f07330c9d29cb94ac5a4304618d507d2dd590cd2842ed49156122548668c32c40a296e30c5592627c634bb13430824cb71768a83d84f8fa16e3c86b2c4b934531))
(br 136
(br 148
(k 8 15 0xb91762ba0bb3157b4240ce544bb0bb17239ade2123c8850b79764b85d91616f4c49d8b495129e1929ea124e8458c94fc1cc5989b14630c4f4989592ec15a39a7e27e6b8ae94b27e5c9820959530f6a793a48c5382b4a71ae51c4ad5d2721864e54b4ec294958559ae16e5c98a1562dc61976638798db01cc9c94e5c89d4ec2425c84c8c54eca50a709d27e5c96730c4ac9f2ba35ca39392e4264ad16631430cbb13e9781ccf30638b34ec9920409d1ccc314327c30c4fa566089c9626989d84e4b751c4eca793e50c51d3f04b8d318e3053b35c4ec16e9d92650c9f9921560ab22cc90c931c51cc10a15c44f93948c5d84c84f8a792e2dc9f8bb16126a4e9721766081f4b713651c30c872c424c6186193a2c45d94214230c24c618b72e45a4990c3304a74aceb)
(k 9 17 0xa4a5e1ae0ca5c8c94849c85b9432ba26eab9491374e49a95316d0ee15a849731a2978a193544c172908d109d4bc35d3745cbb10348c1929789927225e4e4bb12f27435d3714e25e14229e97a1244cc50c91134bd350a312616e758bc93a18653a46a888185588194e7584f85c94e6982c4d316e4989c85ba5e4d49b92b28c1924f8850a740c9d18e084a624f8ae8545091724f9694bc57427d094ac292ab9691925445d14325e26e98a725d816e4e45c962758c748c0a4aae6ba5658cac895a1244ca793727245c4e463a4662a8e04e98224c55cbb1629882cd3153c9f9391511aa1ae4c855cbb32455d090c94fc2926aaba14e15a5d8ab4e52f0bb16217684a6e14630c5383993a0c722c498eb324324bb0c71823244989d09d30c2acbb16e848648c51532653913b1d658a5618640c498a70a731c40c9d0c313a9f8488648b72c43249d3ad234f434c508bb12a2744e4b112b30448c4c4c15644385c8c52442a64e91716e23d5714654ca596f58c11eb18a750c4ad3f14356431d2330c1632dc4b9721312dc9b0b931d4f0c50558a1172b19512ec1ce9baae1868189727e186638619a626e2625c9826b89e94311726aa595328e4c41265c85c94e2c4274bb0c331c28c6196e9584e49e96e30d233ad15))
(br 115
(k 8 15 0xcd18e9885d9591ae30c30c93a52244c10a315231d39057cbb30c4a49895918218ea3a4e748949824cd3b24e5645094927227618a275273a427227cb14c52513d1d21412b25152726e4d5152924e517172182314314284cd02345b982ac89d05d9026297299833551182314b106198218e4dccd09a8d224c40942186334b14543141e64acc118e2ecb913624e618204b918249c458939462ecd74a521035d3d4944954715312751ca185b92713e998a1a625d8930c127a51c5d94e093a8e54cad97624a9e9334bc14e608305331332de9b9769085689d1662a425e30d4b12e5b861976051a4e6b86b94e15322429d3327c22cad0891452342dd3308149c224971165d98228a2ecc74a509)
(br 129
(k 8 15 0x186156608a50c313a648a894e131544b11391350a724e988a8a7258829cc10c131c4c4b11a29e8ad93d0559d23b8c7315230a712327c57cbb1269989893925e182a89564cc4f95f0ab25e0a8a5e4cd4727cc912524e2ae9793d30cbb0a3a8225e9c92509f4c44e53d0bb4cc21c5f48f10227c4b89d544b109f1d2544c544c4ec35d510bb2a26186294a1864c4ab1510bb4dcb10c91234dd3348450423cb105d9564988d0f62640d14c44c4c72ac4393354c2cd5f0ab0989512b2a39824f826e759563352309ca466a860d5709d5dc9192b074a5618e918d11574855f30d15)
(br 157
(k 9 19 0x324b74843389f28e25c6984ba2610916e608b91261d62dc499921266b8126354972e4d30c92cc618c74a434c9194524a24e27a9294728a8484cd255244cc91a6229232521133226a88a288b14b25c35c48ca598e90823cc712e9f8c70d6648c30c34ac1ac9f14335c48c55a8e2cc30c25cd724ceb0b712e998a398d18527c9e9351215a4a2a4e04794a909a69493a28e24a27e91a7228e27a5149ca464c44f5253a448d5b2a21823246aa6619130c2dc349470c32ad2525e56c275332a284827e9198e186256919d625c30c56c9894925e9f93328a4e8ada4e3946985085984e98617269ac20d2142648c310260a120c3284568c95452912f0b90b73046386b8c130c22cc906d13f5845856d26618e34c99abe52c425512b45249fa5694a425386686a8ee272182a88a706096e5452916f27c30d1713d2ac4cc3349315625261a427584f4c349c2dc9992914e4b8a885b27a29c4984b9394ccb30b908730c598b786927c4a49709722e51c930d51dcd32c448c22c4b9661662dc9f1ae0e62c4544d529c24e4e8759226182c5292426982ccb731c1129c9490730c95852106d0ea0f64489715294863a9e0c318e4fd2929a5242a5394aca10509d61cc36c5b8a125c69a6613e13ea08ab0ab27263824e4f916246758949a62526185598eb086d8698f329c6b8c315631d811a430c638971a61d69791724e2722dd2315316e998ee13a33445890aae03d3ac670e62524ac8491725c2e4909a64998a0b915932427c5cac22c4a88494559d6608d74a4a09491234c417218eb0931122335231291722acb14e41b694a4e1532ac2a655a5224c36c970ab29c24c9996e1291ccc70a534d090b19612dc558d31895043055929229268a2e06490a284b196e1924987292e0c12dc398931a23145393e24614a3d862ac66384f834992152628b714a6d8588a534c25c24c24cb927c558c518e34cd7484f7)
(br 164
(k 7 14 0x12f0c5a5e759310978692ad090c930c156848c31633244ad2928436c27cb199299a4a2521426b8499723152f2c64fc4a52b2ac29e1562cceb4bc53d331b66485d827d332e4949e60bb252979869082ec6b8c751c5985daa64cc6d8c30bb0bb284264d115233428c3cca39aa2ac0a124d5f30cb94ad150d10a3a7213a9a8810d31ee68972156142618f748417622d3d0ad976b7875a8e19a27c1cc499d62ccf732517)
(br 171
(k 9 15 0x2664bc9c9471212660d7484f7324488991212a429a5c8c325e54ca3a625041925d8c31ee688618a51612a2648db3a456ca7a5e9094727a4fc4f490a565444bd092622de2e5330a39d61534acbb0d13dc9f8758bb4cd150b71411aa9986d92e30c8b85b8670d125c13a5b86708925cbb0b913a61a5e172324d744c930ab24a30c45cc112f2567482dd331529889296234430c8ba4e182244c33a4a8941099a62ac858a7219a548bc9692a268a2a0c530c51d531b64cc5b89342456c49d730f31092ad630a71e69986688b2dc4bcd70c10e6544c30c331d210c116224c448588558f30ab30cc10893442dca90e94e42c29c94524a649760ab304548b722a2ec588c91473a454c2ed2f5449d0b74cd131dc2a21827b9ae2ec6399249c544c317225ebca42162242624a90a94945c9154c451c2a29786aa665851318e4c430d250a945430c988931ca2a46688b18e90a721135448a854cbb0bb31c6da7274851c7b2ee534a985f5334bc1ccab12125e498c3424a1)
(k 9 16 0x9289992513724a4da522662a24cc5689ba7251caea52848948db1e62524d533097535211510b713130ceb0949333246193a262454668c358c5148a8c314e6385c8649d62c2988d119a7ba4626648c92864aa23448482754716210268a628982c5372422729a9251d28b84e5152c22a64c4f70f7484a38b09d228e8488494b2664c49a9391475c43146ba9e09f51d6d186186af861a8a176a9a52958a3889aa21435451513549428a918eb24e53c2ec998c544c30c66a4a18e2e42e463a6a8aa721332c29193f28a1d61d65b8b094e5b52b091ab69385c8999d649d4f0ab1866ba5212b52c22e9aab62969c89385398605da52b08f735d4307b96e31cb7a9e266a68918c3545211472a62a6156a3a4a266a29211335342665b95315d16e5152f12b30c4ccdb4a5090484b92dc598979470c916e33a665bd132ec538242959435bcd716f226c39170b90cd28a2428494e242424979ae6982a227a8e48489891a6611e44c9589194eaf827a2e28e4ac16e959474a4a79530ab1291474ac9e9212dd2322624616e95a2eb7851c5ba664a451d2b0c90b730c4a54f48c4551719ceb0eb28e1dc4ac9092f35d3f12f0488cd4e45c92148c848909094aca089e89ea462a62ba6b9454aca7a5217248c668d1282485150909d6272ac94145cf724d73))))))))
(br 79
(br 143
(br 132
(k 8 16 0xb316e658364733041ec5b98e16e628d30cb0a796632cc1121314698408c131c314b918632829c274b3304628204e516654c4bd212ec5b8d30d353c770a10bb06930428c4386914a65893484699531211a67293f2244fc698aa8b7a8a2de9898e224498989532a4134448a2a52544509ca0c31cca58538b724c30d2712e2a5212b4a49472ec33848cbb12e5185dac61765993f26649c54ca395626649cb705da8a52c9d9532927b84a4a51022dc4c43149107130cd507b94b4bca3aa6698528b18a62220ce528e608b2dd2313b16e6184c4b75544eca314f27e908a3911186a498e9585d89309334c2ecf714533a2445453104991a126568a10872ed791345a4b897931a12a2ecc68911425e54d1215741225d8d3544750f705ba8a2686983ea56194bb0a95643a9552a2b28234ab1a60bb48c3e947514d9028a8a2048909790b15954cbb16351c6985c95931c2a49315930c2e511524d1)
(k 9 19 0x799621022be648a69e69089ba064387992913734460860851491344948c7365591293a41a234c538d55640b2608a89a25d8739d22a41ce749629885bccb2a64a42a441cd931c31cc91a61222e27487293f0a114e34c658b3364284c90812a5295144844853529a36428ce905da42ac94549c2c45b8c712b2ec65a6252814e9f85bc734acd30d313c14c5685714e638698948d30ee1b834cb714eb784f0d31cc838a592e12e2ac568a732623c399074fd510a8890a62524544d157c5bd2f0b79a2a98b7a565d8518bb49c122275110710e5242bc83b83c95a9884ead2244242b9907564c10b187d31c5195927e242939922c614c938a4a0e2464ad4513f5643047736424c245590910c7564d90a1092a48499926889a0ee0a14d52125652415631cc129298a061561220ee2dd515cc2e6628ca24e838a28914ac568a886c8f250824cad4c422a4a8a2a0e4ac4ad3125214e5686c91a2621ca94926609d261849cd11314ac0ca608359a25b816c974fc56827843843a9651835a4e1cc25681a7e13a4fc838910ca3149730c4c4909ee0d930c518f72ac3dc608f7126274b313b126338998f72ac24cb74ac195270398972cd4f07341c5185395a738518618a31a241cd910711e28c4593a14662841c7329c08d30c81a56194518d10c321c6b0a90e61ac519031ecc70ab16e1ce909121332242a65348926a24ea3ab22a69881d2329335cd45292242444979350b14c493859d631829983987b8fa19c5248945445458d49244d1058ca34c4485270ce0ce4cd451454bd2b0a4ab20a52b239923126a28a2a8e839765c858cb726e2ac0650ee6189f9226086195a16e13a638bb2e457c0f2ba95f5641ac5d8b12e42c4a926668a6214a30c55849c9a93757cbb1371725b8c509d28a2dcd30205312746298e7485d84e8818a8a6a5d88a94624aa585dade2d29393f3a463992186186518d305c93a638ae89aaa2344bb44513))
(br 123
(br 115
(k 7 17 0xc72125c884a620b931c5982b4c74242e4849769484d84e9721dc2ed2b16e225211172c44ac4ed2522e424938b1364272276909720a62cc6c86ca829398a1562dc4a5311150a19254a48b8a3204224970e623c498791372764cca191a909312e43bab2172a2856490b0a13b48489099069225290932b509053099956488b9048ab24a48496612251a4e094a564c4a8959494495331331122862dd2b4844ac5994328a50494a4e165565173acc1)
(k 9 17 0x244528194bb2664fc2a45f2a6484bb0e6919722464c4eb14325e6b8649311722a675894a8a958959530609ae6d86babe1d691a2a0eb2dd1713917228a9489c8b935c2de958a0a5e2569485ca7e3450959434452891262484166594489d635ca8992428a191522e123272759270c15152b0eb4946884e5532ba0d73246da8690850ceb24aa8860836a524e4688b916228e8a8539529882c49497228a3ac5c98224e4a45c992172b086baa234427e4d92b12b4a42ed4509b50c06295ac2345095944e42a291937256988a39ae26648c4c52b26e848849311094ac8ba9626226e17f4ac531154c4c712b2625d8eb0d741d5312b2624e44e4c9515812840d65489292131410a2a420414c908d2848a331c4895634c314b3040a12354bb0ab262484314812e431c848b93441f44e84ac4e8912ac4bc5c9466b9590c0a2a1129784e83ea525448aa0e0c5a5e565211dc225173acc952430456895a122e44252305487541c41c9d18a5283d85c9312564982a45085b256918838608b928e3252b0d54c4933ac284a52dc2de5c9090608d53ac41c24c5f2e45296e23c3b94625245c2426096e274488c515a2625888494a344d3023c3ba42a492518e2529881a4c742458834972314ab0c70314a54848a8539274a4a4951324688c126213a28c3144995234c5384a8959422243b8a33044acc70a33445ba126d84a4db14914a5c8990b94845584e8ab0b90b9484a32a214624cc1324304304c90c926a5195a34c22a648631a663828d210a32e46098a12632424cc1284d74ec0a74ac731362e41562852924e4941c4519726b8204c706b2e4314a112218e538c92941365598224a698b11092ccd9))
(br 131
(k 9 17 0x1b632c12b48c8b9b24a45ba8a1466486c8858918a74a545192639212941594ccab02c64094a4ccd91592422b2999ce5d8739420d9514a798e0a131d3b0c50a339cb70bb29e4fc932e41b2a29530a2af62a2564428a150cbb0524bb0bb284216529b29589ca46b184bcbb2a64b81ad650c75244a49288592e6c8a71269f8368630d622a4a45b0bfa7e4b826ac65444fc61c9c91516cb18ce06b2c6858c513a24c538e69d8bd8ae895a4a4549092358c97946618508b92924e43053f0c10a4a425c92e27e6c89fac611760c1cc9593b13b30d0b0531acc712112b36431d1528cd725649aa6514a793b0a750c4853909314e9f85193f51d2912919658829d2559450cbb09f98248465a6613f32432c50d290974cc5da42a883a467135256485870a1a42554205491225842a5411d24e8908c31e419c4baa28a9d61922424d41469d8852862b8224c117650861943196276518d61821b6a192329d291430a12525046889aa426183453b1822eca313b18665a2a18e196519650b91d234490833942618514cb48d0b139252485330638c615931c688b913a61816272a72918b394f0c34fc5da5212b2ecac9291a29982952b18e18e4ac4e92930ca336527)
(br 115
(k 9 16 0x58d271d44e8939122c4a32a64ac1828aa06222628628a79210eb18a9f8d91031d68a9474ac4551724c4c4498849274a49092526e45d830938758609ae8aa8e4449292126e45d6f0cb12b0d74a4759822e45bc758b92c42e4559b212e0d73050311662851d031462566c860a2a6389590311531c938d912709d31c35d1511540ca30c119631c304b13ad5f0db1ae28e24cb907331d3f1ac4ac286af9473ac8b888a6e0374dc8ba0622eb78a38a19823153f29c2e41e66b8c505c9465989b96e2623386b8a31cd4b0488d73044d8ad1621465b9164ac1e650c4898217262a7e1592cc6b85b8b3162798a307b1465c8b18c10a63cc598b132c1225998a93852521087172568730730398d6a987526c29429a5663a1612132c32cb10792e4121224b715a2cc2a4b90cb28d0904e97262891014c519112ccb912b146244ab3644a44a5210c511a90912172b98775642b25c84ea425454f0b91a45647312b1292e5451211554953b0931221725395122a1d458a6224206548444ade06e958b3a4a2869f894a4e7581943b9b629e12e3ba4214e9f89f8972244fc25c8949425d2715a849829984852705f4cc4a454860a12262488939d22e610260972328759451332de26ab195f2e69384d5274c449d170e526a40d4715f54c771332861332a650d2122eac87d10e244554909291032429b840972242a1a4e09d49c5c94a1412a24dd211434a4929532928491222a40c908b1a1626e1375049894758ca1a4e11619d1726c24e488939360c149c3397229450c51c4cd29304eb09b10e2e452ac61495fd454acbb)
(br 107
(k 9 16 0x28c9d089045325150508c14547509d94928c818d33142ac2aca30892e4638c13649f93b2726291326a2ca51d1726248453c3152f26a4c55109f91652c52cc109094617275a721826983887d1421944d86995a398524b915a08936cc125d290d305b172a38eb10328c34c4d4a31d6af879895a8e4b8a4879851a8e3245ba5648489ade2de3ac355031a62564b93f53c40c2dceb45d1524c4ac49851c9f9265c89589d27e6489909329232c8913f24e16e4fc8b16f24e51c4452f28c6398a14631c4b8891372e218e40c4b84ba4e29829a7e6081a4ad11209d9e64b90318e1cc5310e5ca2a1374945bc3cd3f4ac12e9fa2a12e9782990949c4ad173646b0659d61123acc1093065912a594634c5249d8932741469d884996938a598e05522449d0917219224e8493a2069f85c9112a24881cc2853f22e4586d94640cc103995628c608b931c294d33143245c8c15bc3052728c9f8758a340c3986498e18e508d345440c2228191722ac388189e1263cc819151869f892ade25642481a4e2de398d305305328e9598e6c8ae14749c1cc498c34fc305030893ac314d30812424449493127e4dcc709da4242450d112621824c431cb9454ad09b85dd3f1d6a1a2249428694a42126848ca26244442488aca1a6b78a18d34a434cb71031a68a82e92f12f304429b21a649cf34aca703953b07989352cc110a1825084ea9222e6c91610a32c508b1b0a1421cc32ca48d914d6113628e44c98856ade4848b87354c49c9d9864acc70c70a536436cc1093a764a4b28d9126524b925c29e51c8b8a79092624998232ca48d934d0b)
(br 139
(k 8 17 0xce5da725c89d28213a748b11523041761cca518e25e4ecd32ca2562245997211e52428a4e56f17f58c5bd274ac52488935344c33642e4938628304c556491aca2c583022ca512e938931272c212e9b94540c364939929c9631634444d88994a2721234dcd9514a49761112944d96e088936304c513a1d23452714a29c6c98e584688a12924446097611e4989190329c3d8ab16e5c85291334c32c2e51114e3a464853a72065a729192b26a589d6a38286658c721c4886c85d8d22cc608325451664eca7a0624c558b72e45149d890a4e4e49a8344bb24e26c56a862762feb194b24e959861634449a861a42698938ba854a8290935147192a493912134c1863257f0c91725b9450d34e52b3ad150e912218e508a91492e458865982159224938c329e5245252b36434c5253534449c24cc10c132c30c49ccb3a430d490771274ac2ec3b8559a2618499126ca8227634c3444d98653c30d274850b)
(br 99
(k 9 17 0xa30a694851ade26c8984a5532be48cb297617216f1ad13454142a993b12952c54d312de44c44d15131256a2a1615a20695891936538338948a60c34ac919b22561a630ca9afe22629ade11e04ea563388f242618d308f48ca71250a14a4538b993b14214233a2a14e2a68a86195959489a222566c830d2922a44c8f1ac13152469039a56256298a4a2a29ca10ce1d484a56628e614c4ed530a12621924a54930c6989aa26bf84ed152ca09b5252923c3445390a1612569492309b23cd942d3f0958ae48c4246c8529135049098a0a1364a70c12e65944853b12b3644849894e2ed15056561364504d10d90d9585650a09611a26ca12146315211424c4161505091b23443448714a65a16196136296569634dd2949c14c4a49f98a454294d953c07144ce90cb3ac49d2914a304304b90a94240ab1a498a2a29484a221a2274848849823a85052716729e585392922469d9371234a426d2509190e26c8188497220693a56628344870fa1564d86294a2e4d907485c8a6b981b5131631ca5752716354c4c50358444cb19272064d85c89b48c2de918a32a69585486ca1226c42549172689762623044c4d115d25648c9394d13b4c4a4a125044288999609b2568485094a10e689b28582e51508f1969187589b34c13140d7f21248d2b29d47)
(k 8 16 0x1aa75a661160c132ceb48c798648a90f3314db0608eb1dc6c833a565989d8911b225650865a62484c314708115232450854a62304cb1b22be9584e52b594bb1212464ec3656513151d03093095a52698a593b42c548859511314a44c5112ec3445d85d8948bb30d090d128c444a51312e56f12510944489895a764b859d134cc42c294a31130748fa0a14d53119cb7894945344cb0cb48495868a22848508cb294bb0a507d2668992e0974a4629332e5371372762ca25e8893b1a68483446da6658d130919632ec424959134bc729362e547042d37226a586d8a34cc69a9e2524ac53c53d334444456f13b5444acbb28e145112194bc89b29e94933594eb0a91922522521024a5472ec484eb12925ca1060ac20a75852b1612744ad6f141354a28408b11823455526e4a53b089072a120b3246529d2408529094c44245294214a5885d8a51169089a8c9161484949d6176424d109d30ccb49cb7))))))))
(br 71
(br 107
(k 9 16 0x618a51562dc4c88da9216e4585d8c34e44e4b90770a722c524d93241dc46cbb116888a988729229c1ec21ca551c2a6648524a99929493114a8588a90b14e2ec3247345c4f4a2864a7224aa48509074a44e4a503150498829d29444c331c11a30c4c9b218230c4ca2206d30c931273541272e2574d913224cc314e4c45c94a81849455a925049c9151ee24a608458f718e115304a310b14731c4b94226e88a52129216454c11225253113d14e4c49c8a9a524fd0936c2ec2223c982131444c70c31b6848292538bb444b493913a8b8c288ba825444e4770c109330c294c74f4a7852a0e6c92a0a532c638bb12912936c5b8619b2608910c71822dc99060a52a894914215339ca48d92c25c86c8a125e4a5392620ba12c2ac8116e30c2a644c5ba5e28c9f9262526da127285b82ece505d8f70f24984491513f41cab2046189496e20e2742764591240ca50ad22a889720bb146176668cb2ac7382ec931091263492930c29c3a861976888538f736c2144e96e11642c9485392e52942109252498890cb1ce3484a4849263a87b1291125b85b902252142858930731267b87b87ba524dca316e6d98229e0c14a45195722422c638772743586590b19aa882b86b11242d151261165386388595a126538ab1464bcf732521)
(br 115
(k 8 14 0x31c818c11720b332c2e4548ce2066185c8893342e4669b22c619cd924245c5c9ee1ee3591531c58a720b11b69c8cb0d92cc36cb70294992cc5b98e18ea38484cd26228eb189d24212e3b88905528c53aaa2166da12608ea117206668889663541dd0312a27622e939666c83294e2225891f30c6d8558810750ca1dcb328e166132a7a221154c4db3049104896636c3dc6d8a333445c6d98610b222216928b2a2aa994f11145c9c8a98b322e7b98e12730c455312721863ad110a91334449899a13a638a39728195a05588d96e668b948461895166166a99e61561092b4c71272cc9884f51710946c9892917227258898a3e618284c72dc2b22c4448812e521099875a5e53d412b22c656475a521ee224a78a8929186a5a4229e16e8fa622b236494875a6293830d412a24c4911311865c98209d1f424c409d612630cc110e2945088932ce5)
(br 123
(k 9 18 0x2ae32c488ad1662e46c86599a1522b48710718c3647b31c364cd0d91a62e4b31561662425589ca2e152a399652813ceb19a12132ca50cb2cc699260a995a2cc5c94a282608d113f34c990751ca5882ad2f28e0a32ad230b142c2ad1706d19a42441c66962499492ec45c21c5c8910850ee4d8a1162176519a222e758d30a70872ec9c98e6a89d8524909728589199a21c4ec668f6272081112ac844a8a344b9149244bb16549c1ec21d1f1764fc2ed210c729c4986393b25e5188f9662ad0912304288b394184a92ac292182908a92ac524224a7a429d8c61522c29092629224c90a2e26e4bc1dd2324e50cbb13b28c0ee4bd492cceb0e50874843ac3ba2e1593ac2c4a52246889d8d1424cb32424c9194523e49c5c9310e521268831c31cc94a4162919254e449c504cd34431c3452316684aba25e26618c69b1e32c53c6595b2c659898a3e0c60c664a7623e458a093b31d2102a493504b189c8c613b1b4b1a4224291a2e5b81452852329227648d312826691724a4a4066a72919172766494a15a325210285571265253113153c2445699a4d89d89d93f13d324a3865a869494913b252988284609711d42cd3f13f19d2509f94332521424db)
(br 131
(k 8 17 0x28a24e544c30cd0b11363b8ac891ac66188b14a9084baa612e9f86c9632726189793628a58cb90ab564bb05d9864b84a94e15645a2e1212ec8b88b2dc30c4bc909a2698345272a40bb484558b72725c84388b49ce509793b24c19290849a7245c304e52ac5185b91729c484d309530c4bc4bc7722e5d9d61920d914e64885a7614a918c61b232458d3b23e3d89d86323e34cb709b3541823a89c8a53643644e5211a25d89c92127e568509171154ec2e45291b5741a4c11a2272908529611b20ce5089d1a23053f324c331c192528698d10a1324338528e62424e8911153044b8a194661852521334db)
(br 99
(k 9 16 0x1a46699228c154b70c32621a4c10d10849a2568949320ad30cc10abac20af95a9d91f4841a53d292648508c115a1426d847cc911a21c899520ad324b90d311730cb796e1423242a45d2942a4cb1ad0b1523d8871aa1922c8649b639421cad0949ca5b8648948f62344c83d94a1ca4a4b7111157284c30ad0b93245ba2a2183a826cdb1092dc4a4b912530d651962946b09094a0f6648b88afa425b891829992524728649232124444a5652b4329868f85b92114a0ce294a906195a608729491365c89294518221250891a42142a49928593a0a50c1195470651aa9c8e50a532407932448cc12e29e874aaa394c30444324a130c324a54f5610c10f21d42763a99224640c8b8f651c40898a162341844093d0c94a4a50aa98645c4450326430c988cd36cad29c0be26c898cd10c2984d86624e2dc468849aa2e50b0909092a4688b90693243254921c484222a48d128a4c51f2362be1ca2753127291890890992206748b928228a504d149cc32ec12515d49c8a92929264a16152284152a394a264858bb21c11a1ec8594a8b88889e9493244453f13f24a8d9412760e54f5291591590ba9f8c90475752713b4e444464832a723451730cd9)
(k 9 17 0xa996217636421844ca9976819561cc4c86c966294294cb07509b2ec26ce51590e5364394a54f42ec888e5344c30c3216484db0669032ec6d8eb0c30c3394608c91112ec44a7a0c34ec444eb1765686c86ca722a4758bb18248465065192196194ab0653cc194195032ec2ec2ed03139176394649963cc89074a2e162194e5091ac28192130c40c61855976214ad49c1b2818609ca2a4848848b1222598364549761766189914a3cc728ca242394458459a61628185ca7e1768b91214a2ec39424d0330cad47ca71592124c445419a9b97618634c5995147d5d15949c25c2b489152649393ac4e49d9a60a14dcbb0b79765dc4ea6625e5d9d657c698ee2c64589c8c953c22c3baae0b31e64b8b78ee8f8458cb099992192659293ac22c8483ba4630cbb49d210eb18615229c4849393a42ccb093996a3861a5e1a22a4851311d6424909261d60c691884a362429794203c92e619091a624e458b947ce50c91ca30c938970d122218648488854a723686691313930d5f2ec324484bb1d22764bd112ca4e42b2728ad1764e4888a29929e9d68b88b822d3752c6993336cb7))))))
(br 47
(br 143
(br 99
(k 9 16 0x10b2942dd1313b0d6558274b714a354a305ba465c852a0614e554424a11473649083982e98660825d4710e30c599a23a8a494713728e528d50a51861ce48cab084956a3ae61d2484870558e954c858528b339c6a8509869e82a48110b2846196e2462925092141c2125b8438a92ac618b9109186509a25d82cc870a516648d0b08d28c991cca712e1ac4384b93a6188d9ce0a3274698b30ee3dcb70b714516e9184250b29421684a62246294870872e4738ce13a116528459a6354738b707d09729cc30ab1ac25c2747711659848cab21c4b0a99472ac424c31312dc3448710949c264cd109132528ea15f2944250b0b91a243852a463542a4748a12dc2e45b82dc7d284534a513a619769584a85c8a10c34849894a14e2947b11a264344424a1132102948c11d211a9896e0b9099424294872cc294c339ce50508772ac598424811070ce4c94e28c1f42648114a3d8618528a31ec5b90a14e2ac1dc28d2b1a2858284532263483d90b15c2cd1722c4ac53c848274a14ac35461a52c085d89d1232e5110a49422942ed114f42943e8a1186b88958c34843dcd121cc9)
(k 9 18 0x12628c338ab9560bb254519864fc9385885ca2e0e50c545c5d9a6528cb0bb2ac0b21d28b8688ea2cd2b1592ec729863cc970cd02ec97254c310345c798d31dc2125d8648a994a25c2ecb10a5162439261ec1dc4c4bb2465184384bca990e649170f65984b9967b821ca50e5594398b797626a4eca35249089d17281a562062749491b4f4c31171526a84d42ecc32549f845a4245c30c2ed1b1822643d85c8ce819562467b8ab8528952ec324619ca4acf3021c91a165d85d92713d4dc9d9e611752c9d8939e69596619a1766193b24e8388185888186c9669e94a1aa2ad0904494a32893a0e15666872986658498c311230410a529721264885c8489ca484f30b92c4172599aa6994e1a22125d89a95234c2a43b06485d8a290e3343dc5da1234c798b93443b5ec34c3d8528b39292e4a88518d342461876728518d30c30728f669937156b38f34844dc8d8255571523a4849211ca19a39446cc314ab7976146274848a519c698ee19218619ce50c91a2394324b93dc46c339e614a2e4d32cc394514d31ee8b84b8aa89da1228cf703dc9715628cb94c41e65ca4e1a23542527b972438af94724e5d8a50f71462125d99a0a308125c514e51665c85c8891665288d945334d3093051a960ee9e84ea8ab78b79762128d9570e925cc34acb7052852a42938a78a7a560b74aca908929e9a859a220bb30495a42394b902ccc12925c8a5059942081294598872ec609b25454504d4d9564a48a7a2249c910a7860a565c88b0c116648a62122089354bb0911764844c8a11472ac2eca914e60858cbb32c112659ca1ca5ba1229214a2ac45822c892c45ca4229c8b8498912a4484549961025b99a0b997625c1cc524e94ac9509fa565984f4971632ece530ce7))
(br 159
(br 107
(k 8 13 0x4f41ee949720b91863dc4449091525260926508948f71b25286184b8a50e52e4930c91153344888b9b220e63956b7831c4549d19a1412228998a1b25c95618a3249305048b2222e448956528c10b288944c609031723cc9751c8d10e294af89d95645c324db10351c6a86386c98609930c8493144431cc90c319224cc14f43dcaf8db25e44430c8884599231d3d1655dcc312639c9d95f4542ac4bc931a630c6d8c74a44bd474ac4442e5290b9424444d90815c42e4b892218660860aa2484274848cd18e3053119424249860992126558d3224a7)
(k 9 17 0x9b1473ac6d8c304884898a2a460a2e22e5c895836d2b5bc8b98651c42c499072ac7992e27a122b796627627239444460ab261860a8a28e1629e8e53ac564a28a29b651c9d89d8b118675a0e0d34ec839452124c52f09098a206558c11669394e064952538a48a49424bc528d9192598498d51b61b2529a67b855829c484f32c4cd0a73542ac7991b1225390919a2e49309109094e244255114ac798e61560a751ceb1e63b8424a719a1471ca559724b83aca7147244799166089c8949d64ec2448b156206338971591564d8f331414e628cd36c444172949b2454a889ca7a13a6a84a52b0b919c3a90909993a3146c8f7216454913043045c9e6598334c5095a368a8539b20eb29d2903994e14e4ea7a2562560ea3953d252538f325cc339c19c1dc558ea256314970572464e85586a8c92ca8b93b2b29c888a7a1d472819d3d324c3064a2a6d86197f0ce12319d3d5bc4e4c50ab12b20e256af8c913b4e4c311b48d2929c07d09d19c6094e26cc308b1928b85395621c739b214e30c7386293a08d1072744389b30d290c336429c4452b19225c6d8e710e8a8d62462466493b04ad2927a5988b39c136549b61b6539ee1a20528e75f4b31a6292594c3129242918a4aae0a9594db4ac26c484a48429868384d8ce10219cb30811325388b14955cc90b093b4a483890a924f4ab84b855936274524a114eb29ca8588d8858548ab46c46ca71b6236458559552725c55748c31613aa9a365ccb18c60ce2ae22c8d95630432446cab2a4364294c54e51351cc7))
(br 175
(br 99
(k 9 15 0x1924e8751ec30c508d34546283d8ce1ec2547542c1d44308d8ee7b8294649ee256858e627262814a858f64ac9d2cc34c6b05096e16e204a50c3254399760c126413a5c84e9320ce18cbb07b2ccc90b33546d82183d9070ce8587b8c212b27a8598315c0ce35d832166286b1072ae1423186c9ce5d818d6351ca522c59a163245b8b928e1762e49e8c92944c8628c328428e2528594a2a442c9919230cd906185c9925d8548b71232ed472742a4818c3142358a793d2a62c22949ea46292252528c92cc2dcd309196e689ee4382e49d03dc7b48ca383b8d91968594a1524684452312b42c991aa28e18a2ec48cf7216528849aa43821d29222454484c51763dc3dc852dc22a42c7508728e3dc858d7314db042d494ac48c8d9b24ecc328c28c5982cca542c42426e9c88da8e5292b1329184acd316648d17048c7b0d218c8b084a46408409662462cc9909928cc90a91322842586b0519423a48b0a310c1464689918c699b61172849d88b8365174ad610ee10a0ce4685da8a2644aa0e20e45d3d26205d254c130ca7)
(br 107
(k 8 14 0x2ec2e4930b930c64851c7b28a30c9497640c5c8f724c439422644a4888cb0728932ecd909d30c6484584597640c24cc3087204b9294368855bc3944a97622e3387b1131dcb1872aae226a583da4e13a6996e27a3648a8848c11169084993b1868186189b92a9a85c85ba527285bcd51261aaa38f70e66d9461113cc49d0b1ce1924ac798e70eb17634c8108b1942dc2e4a50859161ccc9225210408b9485350d32de49d170b718a26e6086c986514424d52541212e5290bb1868589ca2e49ce50d536ca7)
(br 115
(k 8 17 0x2e4892061624a82493a086528b32ec18c598f6206358838b322c39822cbb1aa0b340c8b98a1322ec4598209d10b294bb0b33148716e3386a8a294a14a2ecc51313045b9090a51422dccd1dc314668c136c46c4583b9212ec514b309d21ccb060a622560ce4c4b32e46d8cb1450a29768d8b91526688d96e1ca1ca65850cbb1ca908db4241332cc5ba224242dc59a42266658a28b945c8d9d64988d8910ea3cc2a55709d8e61ec44490a862562566089124c244b30b9394eb0528ee1022947310e5d823651c935cc5d89893b3cc2ecb322c1665d85d8ee0b948539065262728728b71822ec891094f4f729c3acc1846c952ec27494873236538498bb19c4ac5153d40cc3)
(k 9 17 0x18628ca58db1963ac19cd30b29769385d8950c3514758498c332d5709108492632c51992264598658a32c4266658659664ec32ca32940a4926649651aa2c4bb0bb166658524bb1964eca321c176588a534c2cc424a310e166528599526d9ee13927a7589e9a61963942cc919921ca4d4bb1213cc28c6a9b69386a91719236c45cc12243ac619271b62ed2b12b1b624e514608b945c75a8e0bb2ca36d270b33ad3702ecf349c26279a7a2726992b4bc10b2eca51823ac2a4c916222e484c30bb0a534ce50d536d070d310919a6d88499214942cbb0bb0b1276658db294f729c09d394958db1a20a5274a949c6089329c4e852a6e14a30c95091a4e439110951a2428294771865084a877142838932ec2e4255371374ec3cc5d97349c499462361272ae24288872acabd89c868acab3894a565d93b4bc49d1710909d2a258888a2a25e395290934cc4bc49976698958939352cc4ad07053a569b85090922225e4992a0cb49c9d89312b4bc9ba4222a17324c4a92351c4f4b30c92a5171370c14cc24d291420f6186538932664e8948b92c432c4bc932ece53ac1461ad7307d0609023ac4e5170729463e85d99ab99260b928ab98a32144247b14f21c24c284db13945c504d15942728baae1920f634464ace1466da7610e2cc698278b322e3d88b90924ccb3dcb7))))
(br 167
(k 9 16 0x658d302e4a51968b89d9623ac1b25896618222e629332526d92e25221c1b65185283a9622449734c45c6d936081294588a932c0a125c659b64bc588c92cc32c5486d9820a336c6596634c32c34ca32c4773dc32c284c11622e44245284baa64dc30484a8a10e25d290c12126a849860a5242c204f71625c85c8959ee2129983394a182939b224e444909292c617249c998934e47998a599ce1924f413a598c90e760ca98a308711528d3b12936cf706a87b9ce598a51d422ec19230f73240f64a58339cd9059a2e1463dc7b1b6b78424571ee21c2cc9c8a11d4c504399209d2a4529ee13622c468948f63dc739721d4504738c936419c519231b610e14a518ea62a8e638a38f30a328e948699ca4d48ba7a1ca948f327427458c918ea4e4258f345448c7998a13a13a468c50234c74445092a2241aa4a4750d33949704d9091d42c8759ca19c8160c5bc48426ce53ac28c6296f14713644c9d31c5bc9709b0a398e4bca30c73ac3ad5704d8e731c284a349c4dc36d470cb3941f51325d8315c0ea4ac64a2a4bc14545ceb0eb41d3d0c931434c83a523cc5cc9191b25ea38759471214bce724c1961ec498c113633824ce50609ca4e5210e74aceb1271b6354a312f12669839d2b0a951c688629b64ba661ca49c36c658e50cb1dc3da6644c59d230b322e394932c61827986d86d94224ca312f1174ecd342c1ec218528a115227464873936318c08639ce59839c9b19c2cc6592e13a25cd309d9a62cc87090a7610a958485093022569d87b284a313325e07297285a5225284897a421325d469a7646c5642e53945c933dcb7)
(k 9 16 0x12ea2843a4e4ec2eceb0a48eb25c6195612e6983045890b0a51652c4d30913141a6958b3156394d925d170c31210858a29b231517176618eb1e64b8ee09728a8b903091a8a21624240cab10e938d52ec484f314b28a1ca618f3162354d329c24c1531dcc90689212926490e0a921c6884ad231dca99aa12124c5094a5d8958951a2354599a67b8908aea1252c2ed4d262139242aa884aba44c930932122564242d8772a4514689421263ac1a250a1249c429ca09350517594a2a7a4249093122619242884840a42256424989ca45ca10852e644c12675a56548a293124e1864b9330a299a7b87b8a1424d10930bb30c7585da261d6998eeab8649392421094f49b9311173dce50699262cc554a3186126759574ad3b02cd292aa2129ea5645c2ecd11574c5112dc771b29d8b92ac58887067222314930b935451c7287ba560b33ac488ee6089599a1822942249597233497051d0315724cab1ee4d8304b91aa3141228199a17246c60a8a1ca8494e1520eb4acc10a9334b7060a225449c84950316650c94a4e0c1445310609531ee75a42085093305033345047492726254460929166a28294b31334849ea125d84e4444ab2365153d14127246c8893d2126c82068da7a41c72aa2176176758974a4c339c24c858498d30e72ec484224d32dc13a908eb2ac2ac528c51824b90222e27a6c949121224838888619b29a88888d860a226c8a09492624e4236424bb16e88a7a18234caba161aa7ba564a84c49e94a05da425c85c9466185294214130c990d91121422e4bb0c32744885c8d928cab0993042e428cc113d284b7394d7)))))
(br 39
(br 143
(k 9 15 0xcb0bb2ac5885586982398625e12a619561ad171961a622e5d9aa3cc9707b98b12e49a5e1aa439761566191b1e628c598ee0959864b86194610e2c6618cd28a5d821cc319a65a0e10b2ec21cc913b49c2ac9104595621c468991262c4cd0912627983cc438d52ec958ad1265c8398b11323346a84aa126982069e92a1265690724228a8b846c79a7a5989091110e2cc2449892140d2b0650aca8a24c73073236558399113543542226aa5626a8d86a9e612656545644b285d90348c7706513546c5c9ca6194e152424488444991352ac499661ca6586c84998a2ec355090bb0ad394c30ab15a4445d99a0a1394484cd32c87048449a125d8ab162908ad12f45c5499a1466a815279956132498913144c44bd092cc2128d9265d8b311b2aca593f24e1ca519863b8424439760930ec24cb32e449cc5044a4245c5499a2122accb0bb0ab1969e907256594c325c3cc4cc848b31e6258909112620ea8486a9763cc731331663cc65a76212564a293b1e62cc87028c429262ec799520ca598e515a5c872851a964fc2551b30ca739c4ec1a2a38849271d4871112463989899a23645ca38962122465395a142222246848e61421464699a12a4397612e55a6a519762643589594e26a728918a72b436454cbb0a72b5111212623a8688c1172ac9862262562ac1d54714729d090d109194e959861525d9aa10e1561ee439422ec3582e50b28c30c5c8f60fa539920cd176518439661465c83d8424bb28c730a12561d44c8ad0bb444c339cc7)
(br 151
(br 107
(k 7 10 0x1b211b284bb1211461ce5d82e54922e2426289099255825251a425b90211b2425d8545113148d8a330c30cab1412a234cbb3645b842cbb2422565b8959868488b911111364a89312426092a1760692e4409562644d4c30b9121284b70a30a32642ecb7304e5)
(k 9 18 0x1624444c8699263ac3ac4d9132ac4f44a8e512612a958239a261812e4a986186588589d61d6186a29768382b4589860eb25c1424b85d9aa2acc345c518ee2cc45c4f44ba7284a363549492149c5c4728ca22e4d88b95a236958909112725d83549541cc30e53cc28a618b91022c46a9a65384382aca91322c414ca109e88e4986a92e7585d8d11624d8498438a988b99248ceb0ad26cab1623b82ac7310e50ca7075a922acb30b9252354599a67b88494529618611275a7a09b42430d3d5cc335552b61a25cd131292269885952912146c8b845d6523607669b1ea782263e976212256548849a245d650bb30ca1075aca126126b988d9861265948ba265d8ee0e52e442cd12a21ca9892121418a758f70485092627b897055a2e4ac8d9d64984997610a24d3308d9864249385d9d61d6998ee0c91d24e49897689aae2de0c1484589d61861ca94a4e4cc5bc2fa9091724c429a61a60b953c9e9312aa499ee9d82552b0622724ed2122e1766888991759434490a461622cd4f444b70b90ab24c628558e61ec40ca309308e28c2ed0330c4445d82ad1124c9a9660b33646a89599a04724cc303b0ad3ac2250920e5d90e0ab0e530d970f729e29e8896622415a558bb166225670939563585d92141c970b10ad334334c5056ccd28a21c989092ac930c51824b8a315b1090a31cca2926618398608a9a127588490e26645c3ad0333454c2aceb30c2a290a620a946c2a68d986a29763b84889597248440c9093126e21ccd0499861b28b8609724c494a8a1112cc908439ca84884843972354598cd1869d94e121304548c31211f4394b907b972a7890a76282a2927212081484cd2dce7))
(k 9 15 0x589a624c314db07717218225cdb0972cc3242b4db16265832cb315a2e42ccb10a9324873dc172c98848b928c6684b8eb3142a4608ad0ad21c484b132ce704996221c334cb1920cd25c438ad36c32ce741c22428c57216459422444a86a92e1464c839ca312b1466a8c92e43dc4b95a04a4a130415c890a13344a4a336c6c8858d93249b35c364518d50e71d41ce438a307b48cc50a91663dcc905498a6d98e24234c8d86b88b08b2e43ac2a50724c2246b8ea0a3224548fa1264382848926d2911239ca308930428c276519126683d88b2a42a466a661964b8a593324c45cd342c46c33527262146394b911734c1a69888b9aa0a91f51b11b126668458e52e4eb11126e2843b936588508958959664585c9821466d860a2e1262364c8a33341ec21cb31466381d4c714736c8b83a893484973143ac2e4b30b922c2425c890aca42d2b1ca9491b14145c930970a12cc2cc4b8589a61a2729263e83e8b11422cc648ad1ec49c49c9722e46ccd059942212498849a61a69d90e085594304728c728424cad2ae4d9ee5b80ce6190b28ebf8918db50c30c8492946c2ca618ad15627a3aca38d912134c5250b29c34c122538d92b642cc321c2ac5949e94e6da2e0932c453821cb113922e4846494e15a6898614e2b424ca936d0706a9721232aceb06726c1726990e1724b83546294e192568971826d821cdb2ccf7090862a667588da060e6a18c58731aa545212122b51b0ad21c46c424668a91cd431292722425ca0e4986c8c10873144b88d8ee11b3046294e12e2b42a4508ad1dc22c8194e6695618a6d849cf30871e65c96612b36456d670b117283894895a362ca174e5122242838ad1294e4a730ce7032479936608799720398f322cc50b91e66c8a99ee5586c87295661822ce704a9b24a44d4e530c4ecd50c32ac334db0c91b62ac6a95751ca735d3f)))
(br 143
(br 99
(k 9 19 0x5d8176ac9566c8399d215a5694721c21cbb0ad39c1cc568e712b48c8d08735415a55932246648958aba7a5ba121d215a17655855887284284b70a1325095142b40ce5585194715a3544c90e1ec2b4e74241ee8496e3253b0bb02b4a1102256458bb2ac3da122262b48709e976738899923485492313b0bb42c3d8751cc1cce716e9884d432d211a24393113144d270b70ad42c3d85184ca567381acb7234b9021654c77284428990812b4ab0ad16532487090a164c4a296e0ab2ec538590ea468c29730888e6958ad39ccd06c9ca24664947053a561525d8194672566c86c9ca2b48391a0f60f68892126215caf94722e3486c8b313d29a51cbb0b3314e70ab18a08e5d840d5f21c1cc3287b2cc2369586c9761ec838eea994a10a1a24244c4b72b2132648a51d42141dc7512b1ac264e50f60b66483b9652b4a70258429921d4a112330468864a221a2ac9b20951a2146508ee146438235091cc1d22e96525c254729310a146c852ecc3)
(k 9 19 0x1231cd570b130c4991b2eca593f24e294d30c311c548ad1212c4204bb14935414a5c8c30a79a658830c872ec55a0e15930c5325c49c45c6192e6582d8731aa5982c40766994a1ca4a8891422cc518ab1e632c9715c2945582ec6594a22e6a8f31664b8ce20e28a3544ac2acb7976838b2a962569f92720610e8d9863cc518d31dc45c29497855c8724657c93043aa648cab08719c07354c919561534bc3555f246498ee45cbb08490e15c3b83b9921ec559660932c48b84a94a1dcd33dc0e612b1cc4ac772a424e628ad1824595632c54c1273cd6321c9982a4559ee5bc458e65d85d8848a510921c5c9ee14a4248b2cc2362ac6a8ee186335490cb22c30ce51725185c8c1099a565d8a30c10b92ec488c514a598599963383986a9e60398ee0ee5d92a394c30c51861ca4acbb14c3cccb0849221ee53cb912b30cb30b911b4d4908e528c9739c4cc5d828a5d90e10e93a060cd28c2588739c28a294b78d52ed2308b24c2425285d890a4e4592b1967988493b2620ca5c87b8b914b5149593f276438cd2cc42c6a82c53b1aa49890877122799a612610e9584acb90ca1264ad1b3942e4948ab4842e45591b40c2ac4f5035646a8a2a2e2065998653848cbb10915228c588d3294256848c91a614a748c10e554545055a123cca285194a938958b10ee988699171a28984b84986b10e21493a8a1aa5d8649462e24ac9a94546c15a72872ace949861371372cc2ae9b8ee9093522e29a9589b8a919454457d210c94d51b0b30d14c5453344ac458459021460b64982c88922c19c870ec1ee1123446122c328670c345c470458c11a22ad2b1292a422535081484b3869a2e358438650673dcb32e4b7))
(br 91
(k 0 0 0x0)
(br 151
(k 9 17 0xd31b21114f4c30b398685844949167594bb0eb1860ce5d85da4e1492ec508b29a6364254c32764ba0e20e1aa41c8d9531565d8a28a2854c73176292a292e8b8ab107354c31dc4842ed09252b3881aba2629a8a90a92069086093124240d3f49c40c4ac9e864a8a0ce5c85d9aa61a2e18651861860a8a5989d9451aa6984d4c33cca706327e08729c3189312b25c8b9532ec15629d4929e5ccb30b30812c4256409171a25c842495354d30ad8a94cc6685152b039926335732ec1d655898962a98759661664b8758b995651821d2329c773dc3644acf71360eb3146c8d518659875890ade514848a99ee2064852707314a5983a51b24e4d9760f73141acc319a23649c7585ca8a394848b31ee5d90e0872ec24e5d98a12b2ae5d85d98a4d86085d8eb314424529b2598818819765185d8e5166618ce0c10ab2226c972334364c31110a51422e921077212448299ee0ba5997610e30c3d8731272ac598909d64eca798a4b86094512915646cc309f98216661a122062a490909262668618811032944ccf712125251a76539ce0a53644446c8b91924085d8a75249c82945585d9422b46988599a0f71765c98a30428cc920521055902146648da23617618a8d88d986186559b24c431488a12156424284971a6908848d911b4449f921304950a10a10932ac294559866c85095a2422423dc6c9024a44249113b1429897214624cc1394d7)
(k 9 17 0x4b965272619230d918236c6711616536d431d61ca2441b2598771ca6186d95a136a389c942444a49210ca166394b91aa6188b021d1b30c5c89e962354d31451aa6d94e8b83348b1821cc498c30aa8d130c548ad1722c4970872ac2aceb05c9b214a6186c94e1b6a48588539863ac528758ee499a68382e43b92622e5287295619c3344e490972324870699723546494e1922acb30354a929c1566499a34c4b8a4966304db3dc3140b925c7598a0e60e65c8339d6608f32cc3641cc7b86b1163ac489821b243821cf72163643dc973342e42e44d9b23383046710351c4b833a566295605ca061cc40cab1ac2e4598ab56c20ead92e618364c30c33ac236618ab10a2b4cd1aa2062a47297212130c8198228e45895966539ce172126294c30c308128456936172252568f714a14a2e4c50a530c9709309525c7587b9ca0b9394d92ac49c36d431262867b8499d646c26c4986c986304304c91b68182548718246c4092134ca735c26c30c304e52ac36cad0c32e41026d95213630c89992115147216424949361b64b95a246132564898cd45430c214c94a4b314a3a8338db1471b6ab83c88a91a21642826c5b0ce42c64a7a1325946490b1dc21419c8d13625d2930c2ac9e82848511a2224b98642cb306d1291e43b890a36192918bf966318528c11aa36cd329c36c2224ca7214a6b85488135442c1ccdb19c4e4339ce1421ce4d86994e182598ea05990e3388b0674ac409472acc50a50872e422c398459b65685fcdb2a44a45cc5281dc6715a848d712154c730c616518aaba465585c9a615748c5594e0e62143383145c9ce2957f149324b33dc22c54c116528b348c6990e12349c18ca51233346b831a761ae3243392344c59872aa655851c8b1922725989745c1924d88719a2e50b1392560eea99ce046956254770918ce4e49b08516626c4a89909b2e4870790a12144694e0e51744452b25cc3364c7)))))))))))
(br 106
(br 132
(br 109
(br 135
(k 8 17 0x8f0b312e28c771ee0b3226b6907202499511010a31dd2b0499823dd3104b93a2e2514594a2ade4e4c50c51554b498a8e0974ad510528574ac9c9470b316e989334042c2958970892dc13a968c5196549330a94c44c4c112d2d44ad2f3dd3b0609ae182518a507d3246184496a2cc4b8b316eb78a313e21c7b83489d0692a5610519822a45cc43a5623c8392616a0e2549851662ca60854abaa7849a629d854860a9e2652d0a505c47111209f1c49353c989452a45a996948628b6a6254494a220b328e49d5529e0b75952b06ba5a9992f16129e12e2a4cb4a428e96a6215325a9594b28e4bca694f24eab82d4c10972cc53cb74450b)
(br 79
(k 8 14 0x812a45a8911a60c74a4a596f0a925c71262504969490ee9393a28ea882a46587112e34d2905482b8e29498e1ce609120b5182948a31a64981943a9263d412e4e8b535c39c8909d49c1a64496e24e53a660e24bc31c60a765448885b8889ae99896896a4e2a24b523126a381c4a393314e5483899225a4c82d98207141c932229498a097146738a398e4bd0109106887d12a2245249698a5187aa669381c4a916a2dc1cc4d9824c52927258c3996f0a349c2945b0c14a53b094982498b2a5e5244a4649ea9584485b8c116c29c9b0e713ac0873aca1ce1f92d0e713439c7309d982182648b51dc2a4f548cf7)
(br 71
(k 7 11 0x4ec999312162263dd2f0648911ae8583a96e2ac53a220a51521521ce80a8e63842cc728c28d3309c93129c4d8a31821825589d96e7ba4618e0c218e4e91225c31ca79320731b424c89156264c10cb3dd4f20e21641cc708930420d310a7192a3850ca79ee274448a72629d829c8311235cb72a529)
(k 9 15 0x25c25d272a411649ca941c7389485392742c4996a06492929c498c52a4152439560b54a4971827b8948a52160cb2ad0104494a6288092a12a264224811865388589b12e10253952638559ae26c9390716e3387714e5a96a858c514e14e618b30892dc2dd0125c28e938a49271274ccd712739c4a49d8a3a4e4b9461226985385b0e616a2ac5185b35c0e6b9895a4654c7708913624e26c672dc1ea5185b0c11cc3b8349a64b9ee10139c1562d4498ee18a4ac973dc24e5184495230c28c3b8449365a9ae2cc2d412630c91132518a90b52044494e1ee6987e97849c62894a0e2526b952147252738949ae41cb506595610e29c4b831a4e48cb50a931435cc13dcab186122538c51661125b84b8a749c16e4b95218a39c9380e93329c9d8b728c0c535d331cc0c61121dcab1265a85498a09b2acc116e7b85b9a6978448b704490b28c4d8a9304304930a88934a40ea4ac9392e2dc49a161122a449818d290ee20c4992725cf72d4264438771262dcc50e72cd4f13c35c4349704b9123152710d28649ca309596a16a518a914e32425c4c8a9136608958972a65b9ee0b53dc4acb734c4a432cab0a939c5a8548c91ae1224c52729c065926548549122952916a24e53a0e19620c4a49396a3144b84b9827b8548448975bc2ac888a53142ad0117f12b4a5470a9256858b0830a464c48091129cc74fc13f41c738939ae4581566b8e63045ba661ae24c85899a5e518979a60832dc498659392823d4949462764a4a71294c42dc3d4a34bc1dc2aa5b9ea919ee21a41c93894a164c432c80a464442524490128e9598eaf89390712739c112264548b54a4c709c98e12331ca91461125b98a09739d3309396e22c69a161ce4986089896e24e9789396a276968448a314a1824c86389b112548c94a4f753c5f))))
(br 151
(br 134
(k 8 17 0x34c16e2d9ee1a667834c690c12ac4fa92156ab860860902136204a907510f2247b8b31ae1322825499e176244c308929c5b8b61822e2538d29686185c45ba5a2ac27d4d2ec524a70d74042ec5a99e0cf4b44b5533dc16a598679561527baae2023dd3b1dc2d43045aa567b94f2dc5481dcc311e518ab05712e05f12eb789f3dc4a44a5650754b487a0e12b5949894f2dca497610125a4c49c94930ca72a45d8a92ac5f12b29c5bcb70a716e8783c972172504a792d28c25c5192d29e4f8548c155ca49ae25630c5289f14e186518a91569d88796621e2825d8f70f21524b8b50b55c4265010a9344cf07b90f304489390811124f9a649812913cbb0bb16e7ba8229c51c7b854a5229d311411722d45999e1ee2ec64ae21762244b8951320ee5a891404e7)
(k 9 19 0x2247a90710716a6187b9363ac524ab02f9265950f2fa18c539ae1ae4a4d72724990f10f25c7313127c4c46b9361565f4eb0b518212612642cc135c35cc5276a480ca1dcc51122e53f07311227c4c4772ac5249b33c13c318670811a4398318ee27cbb0d70839272ec204859ae5054914933d670524c5192b882526b9266086b8cf252988a29652fa5daa62dca90bb0d71a60d7524c12622de5d88096eb88305315a4262b8aba1764c42ed495449c87ba8218a3042a26b8972ec5b860aea888698488c10bb4044a56d24c4a53112963c126949316741452daa88a8aba2659515d0c31a62dd455c41765b8eb1861865954b09934d291511315c4b2a728f87b89ca3e15d3053105cada949ea14e252b287513a21e5d8a98a315630c698a894e8f8b88953151105d8619d612e51cd347c6b8f75249f0a091216e0812dd31272524f70a3a6216524c5cd314a49c8b9a82126a49ae2922e64a4632ce5d952958a48a30b70d347c34ccf27c524a88389522922a48103b9ce25c539825d89ca7e0c117628c3cae626d010eb27e1cc518a703b9ce5d99205499e9f97343c4045bcaea5209d3ad1f10143c25d0b0c129c47c3a84ca52314d308f93e524bb4acb30ae89b0753044b8a792d28cb7054c898afa4629299a3e4f8a685190e13e338438c626c27c54c871dc1dcab4b41dc23e3b8a493e7b895a0e20e438b891b25c9308f15d21e4f8c9a9288847c958b7a624983ea22112968872dcbb09314910e5d90121e59812e1d51f09727447caf97649c9f09f16f47c2ec9d41c17649851a3e1823a9012dcc30b304392e5a8f70b543c0fa4e88108893a4384392626c2748911a292444b90712a45c456549244bb33cd1))
(br 136
(k 8 15 0x12e1823149509529e1ae4f85189547d670b8986a586194b13e87829c678c918a2964e8971132e49f09f22660a7e11f29e1824a94b4ac738bb19ea48648b50b928c24c7913a1514ec8112a24642c4b8ea2ec518a7ab22922ec51aaa8f92926e29687913304679662822ce9484eca7113292858538c51025192913a608cf0bb21c3c98e18631c2544ea162b22dc226a395931c2b296a1e5d89d9471572dc4b88724c1391e421d492d446c63a261761e4b933cd1)
(br 115
(k 8 14 0x99a5223ea59232ae3dc4ea822cc859011370910b33053b47c1829393727233c99a8e4c428eac94d0f75052d236a487b8c298212e5a87ba9612e564b305a9664a487098a3e42ca39272461922b2438c1262948648c1174324598f2548498919662ac954fc47c27c448b38919128088f9764a880a5205590151c48d0b2546789e1822cea0929174254254bb0c142c24e449234042252913b25267ab20a3a928f92914942c5250109f12925a4e440a3e2c68dace51812a4ca02292408a49123c815d5554127e9193704ca469c8609530aea468fa6252410291a5a0832ba548ae9120a920c27c549126089fa62949ee638a382d50110127c4789314e5185185f0a32464f9760a0912948930b54054b02a4894a4404931e44ec2244d85ba9e94894a7e2529885d94308f28d273dc404276949ee2029191b33d0d)
(br 133
(k 8 15 0x948cf25a29c55865a622a4a589508f8eea988f92d21c51a1e49c4b8a710f2dcb31271271ee33c6b9524c433d2d52414659d1f21e1a628ab38a32dc59cd7047cb72fa51d6721c2a46b8d315316e116a28a28d34eca889d8a94a42a53143c29c53c4b5652925d8d30949525b8be4fcf74ac28eb38a190f3dc4fc5648f49c2c29daaa18349d370c15348988087aab22241cc9598228ea48ac9468f8658c9176918658575612024485ba5610122443a3e2c27aa5215209b5c4224f520435c878b39466085484498295821e0dab2902548c15852d04a8a95d44a4919ee0a5585131131ee13a549029898e2b22b20ea9385651f4dc9d98e4cc31d2b04994618e8988f01d4bb09b2dcf51261529d8cb3dd3107ba6247ccf0bb054a8e16747cbb31c2044ed4743c2568f8a9a1e5b82748133c13a638b70bb16e7b84e95933d714b4d1)
(br 145
(k 9 14 0x16a0cf204a9063a3e152679a22442945a86396e8084cd0d18e3145052b13128280841c8f9a249c4050d27e1825383454714e08934460a3e14e47d0131d5905da3e5344b50728249c2728f84ea9a28ea098e18e9f81cd0724e31c80831d391768f93eb392a27613959c4e4baa568f88f0f514e938b29010cb4a456d2d02ed4f4b44fa8e2023043455d0814c434439af627295a3e6394619e19ea3867a6e1a228d1f11f4fc272968549122543a9a23049889d47c51cc50618ab1460ab4e4732ba8f844996808a388f956106678cb2ecc744c12a26c5a8a90a928c4596e0f54a48f88112a5bc1ccab2ec2d447c146af896a8641c9f19e5d841cbb23c58c28c255671529c84da5a514a992b2dcd10cf0ab2a453a7e09b1ec4fc4fc1ed6f16c5bd2b04c55f17c770b78c61855bc7b10627c8f4ec4e451c26539202ab8a29311a4cf0b38bb33c51c9f27e2ce4fcd109f4ad2d0c116a0a31ec479521851eca709f09f204831072ec4ecab04f85b1f4518ab11e256224832dd1f31cf7)
(k 9 14 0x32c61a1e23c35c4e9512022249f19e25613aa896e13234c4b8b296a21e2dc6383899eb8831cc50712d433cb31862dd610b5545590a98b52ccac89595214f2c22247131c27c67a1e29cac9522ac658a39861525984c8a931d3f0cf27e1767a89f8a927c2ec61854a8e4ed2b19611f2a4152628e22642ecc9089404c759c87049aba036912ae847d5d3244c98e1ea2a28f84385d93e1366184b4c12dcc759c10f35d2b12b4ec3044f94159ca908f98e5985b84f861a1e13e43d4716c21ea392613e35d5f196869461612a45a8559921ae608a70ab32c2a42accb33c25cae85bae62e6bb8a28648b9156a99ea0931a62ac9f47c3d54709f1071062ba548ae916514b71569da5613e2245142246093127d1f1560e2968cf12d51c2a4cb1610b0aba5484ac7115d5857106748957454844a8a60854b222ba515850a94c53b31c0d227c5496e29c26428cc131c5583499e1ae2dc6485b9822ec2d45d99e0b925d650711824f8a9895aba51c9893b2a49305bac296825d3b19e2d4cb434f7)))))))
(br 136
(br 100
(k 9 18 0x29c5b94f19636c3d46289d27c8698636c42c9491f1727386190d2dc43c869ae5193f0598b939c29c6d8b935c2e4b713a99835c539463bc59a3609f0d743c2e487a9e4dca30d71dc35c8725e45c2e4e71de8188789594714746cd70f513e7389d0ef44c8b0818a8a1e618524a112221a22c4f94e6b835d6d13a1ae48a9e0b31d4589ea27a2dd1330425e8b89590d13e13e8b84e8479163453d10d1a29796e22e4bca70a314f2c44f92f39c186166538a54f497a1e5d829c6b85393613e8991a22650847d1309aa2613e43b02282a7889a764e84e4d71821826183aa261e426c3c83490e27ca79132756d03089aa261ae53c574045d8a72940a728c5d88f08f26c4f91a13529ca107714e529ea6386380e69e95610a5b847a2a28c9d04e9562cd1f01dcab274274b718416e4ea661662562ccb711e22a4f427d3335c1566ba7e27a44cef1291de16673a3e49827c48a2e12b22c6096612239d1f0a8a3e5584f447956778608918b922cb72c44bc544b314727c8993d09f0ce8b88f12f2dc44cc72eceb)
(br 92
(k 9 20 0x2723055d2da9489147c5b89113e25c27ca75e435d65059a5213e7a94f5440da94a8e1ce35c69a661a68584089712226ccf0911026284b88b93e2ac4984b89f53c478958c524425c4f8ab14c1f4d10cf26cbb1591a625c0d33bc6782cd5f2dc6ba52498698af9262184b83bc6b94b24c878499a6948ae0b31ae3bc978cf24c4d02dce719e498d309f35d33068867966498b71221862dc6793e8f85a8af92910f4ec678d724d150931ae16669a163c81cc329262344884982d4932cc6989109325643c971ae3c84694e3141b4bb1042d426c4d07792627d290ac9268a8a78d147c2d50b08b1024ac8d88a83288b0593bc85102106564b534c3694e2b24888a853d471ae6790b25c13e3449c95925a2b24089a4544bd292ec1de458389661b44ac8113e166a798a4389989791f2ec858558a50731764f84f92226c26cd333c34c27cbb31513033a2a25c1352dd5f2568784b8b721e978ba92935c738093454b0abe4a44389b3bc86843d291233bca392f4aca70d70978c64f818c9f2dc558539ce99877859a5616e6889f47c4bc5bca792f14e6b881a1e2067386884094e8f8ae0911aea487784f8a713b35d4916409e288850ef2446d09d9ae818488ef434c511f25e1a2878e742c40c5445451f27c21c738a88e725d2f14e29e29e81894a566b84f88d90e4a50f2eca30e707920c434819220f221c2f8830c65b84f81f448aae51c5709b126244e709120c2ac4d88345c1f410c6d25a46c13e36892244870530730e22a89123c32255498887ab236891040a662a92e5d825c8309d9462ac9f11722c154911512eceb022cb712e2768b8871393bd2b04189133c9b34cb1)
(br 148
(k 9 16 0x87887963584a890d65459d6d1514bd2b0274c75b53d14b0b718e9e84fd2b4bca50a30b736c6386396a2953109353c0ea2753126c36c2729a9a626a61820ca714f274c73d423e16631d4b21c4e84e8869263c8778b71ce5185393e29213a2ca5e7585992b26245c2d29da6a3bc1169a89593a7a8a7a1a1b419e27d310b736c8b8ef09f892869360bb5740bb1a63887d5749f0a71662ec27c834d445d0d0b32722ec1e49f1b439c2dd2b0e727c8b0ae92b2dc4b81f4b71364f9de7596207930c4f44db2a1de36c4d8fa11a26d590c309b4f44f4a30b70b726cdb162988778c753c2dc598a70a71d44e84f96213d2e29884f8c75b52b04d93e5d9d66082d53d1b61e436c7789f08722a6393d0989b60ab1d45398e30436d2f0f227a51aba0921743c81d4db4c43ea920a70ea638c50ef2dc758b2509ae12f2ec598ab13a29406bada2c89aa9627a18ea59ea43824c4e9ea53c3d47d2da6d84aca75741ea2ca5e10a275492842343e89d0db292509820f50f51643a87d284529460a52843e89a8d21d45e42944d942ae86d2c4f1)
(br 156
(k 9 18 0x1a628c4bc518d329c0952945398a08f4ec539174044985389521c26ccf30c45c25645d3d2942952f22619e4d82c86192a5185452f2264f9760f21940e85da1a0ea24c9b09f4d44f434cdb29cb5014c9f27a36c4596a0f52ec9510332c2eccf2ac910226458731648689d916528559ae26c61ada21421ca30a3244c52620979ae5189f15605928c3c96e3141869887531c12a3b8c50f25288696a808f502c8792dc2dcc31562d45992618636c30d2f10e1467583ad6d12a16636d310db22e61a7a0772549786990e5285289116d16d34c4ec91095294c30db27a9884393d16628ceb4ac30c2544f54731c5b9ea539422ba0925d93b08716a16e2d4778d211733c7344c0d2529a628c17634c86a6213e45c0ee5d8d333d132444c42d45d8d20d2698a326c34c678778cf13e1a64888f946898f212a09f34cef13b2dc3bc5b8d34bc142a8843a5a4fc559ce1422ec6984a8d28b8bc89f16d284793acb109508b13621c26cb105f092087254750fa5b87a91e0924f9761e44285d91a1de508779d60cf1312dc950612ec4698e1131f47595910a28413e898c719e3ac792d4d1)
(br 164
(k 9 14 0x9509d12a13a40a6222a14e809420a70a74bc4394212a6884f4812756d02cc95204f507520223eac8539591ae1ae4da5e13a18caf83ac951d455ada14712a758d74f413c1d45992a2ec5589d3d430c6b9b66086b8758932cc31c1d4d70933d4ac98213e09f30c7a8509d6598912741268f823cd713630c912d427430cb533c7909e8c52844883bd2b12f35c2844889789115d4ec98a5614b0e648a7a538f530c1460874bc952b24f4459225d84c49d06394229c4f8bb0f1254eb0cf3d4b30bb14e0c66ba3e4ac9989792b35c7504189335c39a7612a2747d06ba5e47cc308f8eaac827c18c930932ecd712f0bb4acc30c32748b9220ea0a335c48a021754aca70a325e5d83a93a0c64ec3a8519ae8aa6211e35c42cc713e7a9822c85a8c515605398e6b865a621d634c29cc727a1e4c309d22a5a9422ec36c8184346994e274c306b91719e9e853a5e5d8454eb1864c422a3a87910e4f42906d8ea29ca1053274b50bb0bb35cc52442766b8ef073ab235d2f0d71866d835c35c7536c5d89d4c44bcf5035c932847930469)
(k 9 16 0xb18498c313ab68678b19864886b94a2c433c15433c2c45551c6b8694f44f4a50b127a4889eaaa1de142528b318e2dc244b14d5130550c1166b68a50c32443bc738b72c4eb04b96221e27cd118e12f33cc30638ea5542cc93304f50971a49512b4344ac3c92f4d422c3c8cb44c4387926a63a8e454628988348f22eceb53c26a899311dc17675a562622625d93613a1e44d4bb3d4b109303b94a588cf13a1622748a8bb18a226aa8d2408598b711529c628b20c712a226528850c725c5da621624e87940451c5d9151154ac979e21ea21e518c70b15542cc154b14b45b9a22a2404348f52ba20213a368971025745d90d4c44c555044c9d14e9889509d1f4ae898aaa3d45928260ad218a2ec5a8898eb1ea58881038a5a7882452d3048081c4408389625a83bc713c42444098240439cbb05592a2048098e9e85388685a8c112e34c832c43bd0f12a1b68081de5a90f36c8688681d2c425ccf12a488bb0c131d310d10e70b347c689262944884899e1a228e28e8f92d20c1a226ceb1ea4f9550f543c489621134f431c61a4647d0111f0b13ad151e42542065285391f0a721c6798619e5d92212a28c2ec9114a408791a21ea12a2265185d9d612a538ea30c24c790ef1f414e778e724425439c9316e27c30ca718cc116559))))))
(br 128
(br 107
(k 9 20 0x9889e608c314e4cc53c30cc314a94a7a2ba2529e96e2529b894a7213a2dc51a6a1822dd330c112930d3143cdb0658c343ca494731c23c4d4950c743c9fa4e27c0a34cc5c53b0c9504db05b93e28427cc94d42ac6189f31d15050a6a3045d92740c0a327c28cb716a9a82745ba1e16e609b62ec26a4f9310c136c8b13517649d0304e4a11929a93728208927d2731d13094a7e4bd1b024cc310a4c85198a2dc5d828cc50852244a4c710f19e4bcbb2942dc790259121e428c9796e08526498929294b50c518609c94aa689312f2acbb0d21864c8528792d49105514a1d4978c711a1464c9920bb4bc4cd3b26e5248d897a4e5441a53106913b24c24d65262525293050d0a710f30c22cab08187730c39885116788244a4a6a10e0e4890f20e610c3388b0f29c86054917421c3c93d2941744f8a54a4b506706727443c8b2dc4ec4ed691734a429ce7050a36a489ea066085289b1032742242b93e29e14a9e88929a2546054912949c27c44a8a4542d5390894d4a10a52144fc8d9560951924d49ea9223623c36c89284a70a50a54f42ac8914e6598e29e44c9793d14930413629c5d11307e4bca50cb2dc892ed17)
(br 137
(k 9 20 0x5599630c45c571532ec49814a9c9352b28193b1172853706706736c9ba6648c4d53127c13a30427cbb10e28c23cab98687a5e0b304e5172ec9992f28e818089275411224e5171566593e93827e9c8d30cb1621cc488b504e96a698939862ed351394c49f47c21e3389d94646c45897864845a728b84991f2542149f0a08fa13e1dd2f10645c2143b93625e439a209558d350c110a22c692ec1a44481864fa6a6493a22e09b94227a9e23c4cc9f1310892669a88743c45cac8ac9128f9a65b858d1f34c4e895132294458a351c3185d93e23e26444953147274ab10f28e1a21dd1f30c4fc8a82653d15627cab91f5642ac4f93f4e4272aea6230613a54cab13e9aa460cb2ae47d2328e24612a9f95621c47c43d47052a3e9196e11f4d4a3986a68558cb04f93f214274cb48d410a10528ab4fc2945b89f956a3a466d816e2ad8114a5148908f0996254114f10327c479573245142954d0a5192a0ad23326251f15709f16e30c27cb5156a38528c316628e5b88627e5bc4f8ae112294bb095132284398a51860ce55a3e9ca2e15751c4fc5952712732d3d28a1969893515d2b2554a6844a8a23d1f42cc70bb0951352ca14a8f859d4d2a627c9e850a7e5595731c2ecd148c47c43859c9aa3e55c9893d48cb705b84c4aea3e4f8ab0b7595351a632d5f0b293f48cab8cb5041dc48cc70428cb3446396e18e32cab0b534d470d309a93e10e6896e9d82dd3528217610e6589a9272dcc91352824c820ca10bb29447cb10a12ac294cb11f2442dcd34e5173dc4bc09e5653527626a9782444304f1e53940c51c9f93d2763384fd3927a3984d47713e7b9312360d158c7b88b8f7244154b78f70871ee449622063491b2ec2ca0ab48c992148d9310a19329a84f88f06896646c19cab264224a52628f98e0872642ec1ec9110621cb11592cc5b89b34ccf)
(br 97
(k 9 15 0x9d92b25219e2d53d31d0323c40c9f16329c5b8a348c33d1b0b728a52c8da5e27246c8a92b0b712b42d2f55c4344d44ec4ed7343468a5e14e4790305247715d2921e4a113d40c8f2824d42852931d270cf0c725c5646796612a12a6394b25e4f8ae84aa6a5b8638c11351e440c9119440c4bd390d32ce1e459ca325e0d30f228d73565352923b81cc951762725186994b20626a9393e13e4382649f0f21669489525c4a4648aba6a48cc70638972846496e9589c89f0c713a13a4fa6a12a5b9a28f860818234a9613d52c9925c27c4d4cf34c33d5708f92b59c14e4389552c274524bb206978959b62923245b8db3444ad611392524d8cc86da924e4b29290c757c67a7aa2823d4b09a94b254cf2ce18e18e478d336d63040c8f2544f45b84f92a3c86385d9472964f8b721c2945b84b89129c25cb508727429c9f0772065da5e93a2e13b25c19c1e4974a419c274971669a9171432622a613a9aa3e6384c89133c1824bd310f20a34d51f2dc4d48b94e0c11669d94512945c2769490349c1e53958426a25c609664e408f254254974bd031922a626a9da5214224e8193b1928b8508a509528c28c8716e6d846c9c9311314d420ca7284c74f44bc22e4bc85942b49350349b64d5891170a34bc29d3b4e429c638a293e648a284b89f09f24c538a310e50828c439b69d8a5a3e94a561921929d89dab24e42cc991452725651f3450f)
(br 147
(k 9 15 0x9f12f3dc324a715615d1a2b29572dc13e4a82546494f4f4a5a2e4a44a491881ab23c81f83c89923d0b10b16e5198e16a2cc27cb70b70ab13a9e89531c23c5b94608917c53cb107e1ee4f9767382e8b0a725a42496a3145d8791a2b699504b8ba1125d84c8bb2cd45065a6a146638589661a25dab20991a2ac8ac8509ceb18ac9e62b2818538b315913a514bb0bb16663a6a2b250c79a8e25813a6394645c4a8519a225232cb32dc2c450cbb1562dc2ecc7031c8914e9a92b28c2ecf30c717627c659661ce28c45cc740cc921c274518f714e10e6282ac8191211e3c9392d445c274458f74d43dd411354bc27d230f713547c4bd0f564bb08699627c6289c96230432ca312326a4bc4d54905f12f40d592ece72444e4c48595174a4ac89f09e96648c4fd3914663879a8a08b8c721c4e85d9ee28c596645a439c5951725e9c85da828184f463ad218e5a54503ca7aac88193b1ce46d412624a8518284b71ec2dce70e712f22e818afa3e5d847ce70a331cab02f90f22c518770c72be8185193e658b09592524e4b34d41ce146ac9351594bd392ca26ab089ca6226245d690b718e32c59a5213b40c9f434a5)
(k 9 15 0x36c4fa5210f2dc598c94d425e9ead2192a093a16216e348628b71e4b489925c9c83dcb71ce4ac2dc25e869351634ac4a9b68784aa3e21e8194626a23e4bd592e2246c48919174f422c9589e9669496a1b621a588650bb0cb1767389706927208f434bb0db176a4a9e10d2ec5a8ca4883c426a5d89a96a4886d982ac8638910d32c53907ba2a13e8fa923b831c58a1e48c8d8878952453d0bb0bb2d231c690bb18e47d2904bcbb245394ac284a481b50d18218e434a109f9428da5222a1b65b8d31ce2ec28442cc131c434cf1a49b4c44bc958305314548f90f22e19e26a2cc4e52b47c4a44d41dcb347cc72060891228f87904493947c8198e2564b92a4acdb3241dd594d48584ea5e18ea38b492e4c40a71ccc709d2cc4b89e97694a1e192504112658a123e9485d99904b942949614d44a8b887912e4bc31c819b60f24aad216940c5b8f351c28e638f71769ca2e5285b8930951ee08523e2cd2931c12a4496e12a4b89499e528a49228d832c5b8c707ba1e18e4ad1f07b976489470fc22e6388b9762528584512947c31c4a46497624450a6a2a83c89925c22e458b320633c252318b32066389546ca521d45)))))
(br 120
(br 148
(k 9 18 0xc313f5644ac9316e1ea8b8ef04989893d16e5493535c2469e8b70b324c41d59296758599ea2f25c4a51742a42ec9316e12616e4d84b8d70d710b26c8798e3bd3d14a2e88214726a4c8930b5224112558a7166564c504c8658964f88b1264e8b71171321c4a50b6a8e2ce2d44e4c70f522c9ea6a14e22c638b227a5994227646c87a1e5da36349aec08126349aeb6822d1721e26d4508fa7a75879a4e1767a85a8bb24e176a28b74bc104628978932244bc712942943d4bb14e35c26ccf0d72dc35d4759c41c33cf317651c87ab25490e16e0b32844492b29413e9a88fa562cc7784482db228b8ae8839162cca13ac27cb88ae9422945489326c1142e26791619e2ed351527a9621ae0c351c4992b3bc47893859a3e1526b85bcd725e77a361121526b93e25e2dd0b08f0d72768a98e1ae126778ae8a7a6a5286ba5618e4c4959868794614e0458a922460873284d70a79492252713a14e61832cd713b22435c44a920cb6152710a12b1e635d3f11e27c9b45413e93826c8922a63a461470a515c890894cc30c16e5084f53b30c5713b51c42815cd732c4c5332750f13b2c44ec28d0f14a04ba7a35c4f5471734ac60a1e6192613f0974bcc30892944d861a5685829c5498e2c445ca396e22e9189f3d4db)
(br 156
(k 8 16 0x11f1352951f16225e6199e4dc3d48708f92f1ea30d4727c314224bb26a638d70c70c5162b28a492d2ec3442c585103584a5835ca736c3154951c34c2cac294a1d6b68a5ac61d6a78758c74ed1f45c9882763ad1718e8f96f0934f499a5618a0db51d172662be8fa4e1de2dc2068b92f2ecad89308b8d12ec588cb0bb2cc22e5d96e13e2dcd3029517224c747c998a29712825642943bca11a428c7796227e45c7792262a2616629c29c45c4bca70f347cb518a12258a7e14e1128f8c531c51c629461ae264618b15442c4bb135093a8e8b92b22d0f)
(br 154
(k 9 20 0xb1122322285891912946454510b166624589ea1452aa618b116aa887a8588ad97631c2ed5516e4f541224332618d21b62ec67955146b0931053851a3e56c6790b5c4146b8a2a19ea089519d0db09128d611ea448938f52c445c47c9788793f2369e8b13d4584911150f5644b09d6122a0836d6129427a7aa4ecc829caa8b091557c288489569e836c9162436cc493a13a67a62548978eb2763e8c314a514b084c8db1172c4959eaa3845c9956c2dc4caa202650f46cf54f41622ac3d49945c13a9593d30c97a164c4274284c70c7224224b149c2651509907a93a5b8398b7284224a50b732c2364e95610b22a5398e09543c2752f14a5d85d8449ea588d210f2364bd3d13d11760431d0f24e51498a8e21e49d0b0d710e8a88a99e112528b12a5690598b747c20e9e89ea164b48797609f106b28721520f52a4469762684f498a3e25e47d0f29c3d4b28a5122678408691520672d491071265150cf5442a493962ac805da5e4f8aba8e4ec559d68f88585a8a71661224ea3e93851d632be60433cc31514c41465a8c3166938979ea8d8638bb09533c2750b05d9eab284aa3e8b8548b18b193b09d2ce2d4eb60434d451452a42ed5921c13e488939122a4639b61ae23e49c9f18e12230cef28c21ccf45549)
(br 138
(k 7 13 0x292292a585b52b28a4dc2e6ca8a4a62292b28275495c418e9591712615d2b2a287895a4ec484c50f24e2c5594ecdb1310c349c8385496e0c349d1713b2262924ad270a34c44ed7117624e8798e18667a161492765e53723622e52527262a085985899e29c6b92b08711f5249588faa64f858a2e025d334fcd711e2924f85aa5618243d3114e2828b9b67983489f877ac613f4f547176ac889b121de45c638cf504264678bb54523)
(k 9 18 0x10b31c978ea4ac6d8488b51422c84a8db27451c99899af20f325ebca3e18e43c4ea160c63cc4e94e072274cf2a446c97833d0b27549040a36a882c233ca90a91d6a38a3a625442ec488f52a244840cca9522365442a56350458c89932bc8638b1a062c6778cf14e47c2ba5d8c341d590f54ad232d25246b8ef19e19e4987a96e8d86b9694ac6d9590eb47c918618758c341c8d86191b33c93a061b62dc4388f0b892218627eac8ab96ea38ab93b35cb49de8985d8b88bb2f22e24c8a2ad26b9591311ea40ccf0992b229cc343d2f10f0b330c6b88fa26798b28b2b4225647c4ac3d51f2a57117954431c5da622f24486194515731c9396525e44c98ad21e64acb88cf23ea481a29796e23c9182be5396336c4fcc749c12293a0e33c2ce1a2979868781767aaae31c93a3eaca169e8282598a719ecc85398e2c433ac096531211766445cf523e18e8594527615327cc489e9ae312638ef44d712a462424cdb1464f46244ea26b0835d131474f4c493b4c41aeccaa2117604c49651451eaa8842d8918929468ac24487787782c4cf18e81881976919070ef0d10893bd2f46c5c491a3e3cc2650b02ed132629188986ba821b62dd451ea978818979de8d952bc86381de41d630f50a95e461a8e91862a4e81847c4f50751c2a4bb11f27caa883a4e978f312f16749c14e939074fc3d4598d126249c48a3e1a21525d99e8588f81d44c98e858f30b74bc55c53cc53bd135642566389394e4bc19e85a3e10b564c494141c63c4bc67a8e8d843853d670873d461a8e52c97a2e24e14e8b95126624cdb5252d)))))
(br 104
(br 156
(k 9 19 0x13127630d2f0c333c4ec3dd3549c63814203927c9105d9473dca913216e2a657cbb132449ea2e41625c99e9a89391f0b533c49cb13cc36c5d8b916627621cb10bb33d2f09892d2ec3a98687816a679274bc21c6d8cf43c63a061ecf7244cf07b19e438991330912ecab0c712d33c2c6a3a3ec188f9830bb33cb10bb30c32258aa60ab3bc6185589f2ec2d49989697667a5e1473dc25a97a3e25e7785d8f733c27e51d7931d4d0b123e306638548b13dc99a761ee33c9794712f4cd411b60bb09b51c2cc4d93f4dccf14626e4f9e68989885d8c310f19e1467b87ba7e0f7604c744c3dc6391f3ac2ec7ba8a9aa2a27609f5447b9d627a6185b53f08907531d1f0ef24c47cb11763dc4bc7787ba3e25e07b3dd1f53447d3b2dc1562dcc71591065d89116a67a260b198e33c5655747c9f93707711e1d66388f85d99e61a8e19e30d2f24e81a4620649c40cb50b13ac13e448b11868f844c61a06678588b73dc33c10626ccf28a89830d3d45426c759ee63827d2d19e1863382ca8fac627c96a2625a2dcb112d4bc4b53d09508f89f2551324e2e49788f965514f72ed17)
(br 152
(k 8 13 0x859265d47b9461229a84790a51a2a52c54ca393b0915e5130a490b2052f049847c8f2ec7d0da3324b9625c84f423c9128c4f83cc4f8f72ec42c932e42a29791312a4f4cf04f96a3a896962ac84095912d0fa5885c8cf1643a8951425244ead212e1ee13a859155241b6a49415e433d691622484e90f18e2dc27c918931b62dcf715f11e21e4f84f98e2dcbb02ec6d9eec483d98e2dc6109b05d216488b933c36c18cbb0f52dc1dc4293e16e4f8b71de51d5f24c2ec7784989f47cab05112f5c49d10f13e7980b2469720ba126309221224d99ebc824442b120a2858498658bb19e488eb136b889da828a823c731d61743689b2c4a9)
(br 168
(k 8 13 0x4bc4bc7b9222cc588a31de14f083ab28fa6a25ea284f8408ac9ee678ac90e2b258a5a5d827691a2a5149693512f304b72e41468f88789f10f21c43c970ab41c9d0c11d441c4ea1608741c9784788743c5b97616610e2549e9766798610e26a0914d44d47b9922e4a39768f92f5652f1229a8b912f17664897a6618626a5da560f72b29a92f5150f011664a6a2e4b71e61353cc4d54d25e4ba365044d41768fa162b23cc9aa1e504b885ba365252d3d44f427c7b92b11f4ed150ab09598617630d152aa9aa0e1ee8d87b8ab4343dc454ef48ceb)
(k 9 19 0x858db18d1675e42ce51d794bd591e645cb88244991021471528b87aa16b88859b64e88d8c324e4ec106604c715630d471922449d0c907551cbb0ab3bc324a39ee1866784b8f736d1702ecc70c923d272662e29692f09f98e95861a3e23e67a169e8978a38f741c778558b30872e46393b0f349c28c5d9868f899861a366784f8cf0832c62c6549ee0b32751f0bb17249d650f511b60467a7a8b82ae5da2e30c25e43a4e47c63a169a8b188718608f3dc6189598e33d0b2e231e192276a388f90eb88959273dc5c4db0224c952c3253d075a7a30d4713d174324939473dc49c619b6c4a2e29e18628d1f0bb14b32c618a31b64f849cbb1527b859d451ee6385a8b91867785c99e9aa2a11e20e1672ed170b746d471074cc2a4bc9593dc2dc1123dd13103265230bb41c265172921de26c8391716e51ca923667825ceb0969ea3ac2ecab8eb5a4a591b45c46d2b0274b115212e5da2e156638911de22e7ba4e56419e0ea63a8e24c6d9591de818a791b1de33c2747786199e81a4616e2ec1525ba2e11246c2eca913a19ccf1171de63833d233dd134f43ac598bb16219e618b70978b12b64e85893d2ec62427d490972c4549ee09e9eac085dad22445499e8b80cf3dc999ea564bb15217675899a4e83851858a5a1924e8910831633244b579091564bb09d25ab48588f71460c727c9d1220b12245599e6587b8658b333c638b710e5484385499e27c2a4b724d134d409f44c979764cc2ec564eb3dc1ee899220a92eccf0678c744c589331ee4d867a7619233cc343427c3ac6194912224e9e83dcc94ed172665142742c4990f71de2dc67ac65e45e4bb08f1ee2dcc91131221debc9529181664c8c9604274c31521132ec6192249c264312ce979274225915153545541))))
(br 100
(br 148
(k 9 19 0x5d98e5289f0f2264458298412560826b85d89591b24ca504990e9e84f8bb3d4a90bb0bb24c9b01f50f35c9d2da2cc186b692613a13a498fa1261de4e8a92953b06d8a921a49aca0fa1864989a0d72a42dcb332c4ecb90db18e0f729c5da2e1864fd0b3d4172ae8452140a5136549261763dc4399622c2ecf50959764288b9d613b2947a98e38ac20558c26b949166146618f50b313e5c84f8a30f722ceb09d1124bc3d48b12b184bb07b8f527c22443a6a176458e2a882a54505913b41ca50a914ab08c085d94a4482e8fa0872a441cbb18e21a31c15620ca52a4f708a9526d83dca52369e8e252413d2e2389767a8448a90ab3dc53ca30369ee36c5992608917cbb07b9524e88d854a2e4352f11b3bc41504116438559b630c27a52c97a2e7590d16627c14e46821c3991a2142e8db5142142eada0825152709d26c29cf52a43024d44111b3d42a83d4a72cc30d0d17210623c3d916518a286b9ee2943e8f503dc7d4d4b686da1a524548f55842a445ca48895843dd1521c082d08f528c29c236518c214e6d81893a28a2367a87aa72294f709d14e54ae20c21f443c890ce07d10642c610ae278a28575b43dd150c32741f46b8b193b20c6194ec098e50824c478369460da598598f25c88b91b1667a85c8bb14b1767a9160790da9d9522744343689e95227a5d89d2da93820c5989b2a42dc8b07322e22c3dd1513a4f82a51b3bc5cc4193f1663bc8f3acb10598f236c5b44794609f1ee24d4509f28c0ba50ada0aa1043dd4529c1ee5382e9423e8a28932a4d70a10a130c5247d28a938448368fa5849e94911b0f747ca589ea5ea284fa0e126b69d60499666186191e27a538890fa18693ab208952449849ada5644357326cc1)
(br 156
(k 9 16 0x2560d72e5350d71ee8988b16624e25e9586d93e2cc7985b8b114e22c59a6a87828e9a90f35c9792724647c48ce740c43c978528a715623cf712b24e53c30d0f0f74bcd70c51624f87b96e1ee4bce74342841eaa388b887a4e9e8a3a1a47ca704889589b29d7145418441823cf508f2443bac21ae21a45d6129c1849e84d605131ea1a48b889b0221444c4d0d7174a13dc04120cb09eea081a491020cd758422e5390e2446113614535c4185388b1263486b936244429426282ad4716e589521de08927d1f02c5353dc5094110326a1ae48873966a8a2a27e28e7b8a313f23e2dc3dc5b9de9184fcb14bd130778224f74d513256458b88b103b93d2ac23c3b9521564f8548b711e659ee09f32c7b84596e30d4722a1562cc588c347d173ac21e39c43c4f51758444d4109ea4e2e4b122c8f8868872c25041ce5c88f16e5893d0b711f45d1358c9781ea8792f2469a891a5625e43c2e4e740d5114114744c39d0d10d4bc918438448b110f584a48ee28a53a2e22e48c4d50f11e45839c5248fa6a45c14c7711f4bc910e707d47cb127cf72ec0827b90d0f75e444c29d350b293544d2308914e8bac24f48a91f03394e58c4589a89ea2e35c2dc559d623e7a8a7135294226454868c29d83e8ea7b84d48f8a722a30893a1a0c489284c7)
(k 9 19 0x3bc49ce70a54bc5744895715d1762a4a51370d746d810911ee31c23cbb3d51712318e4ac46caba2e8383bcb70ef23c3144e9ae22e7b8939b614b45cc711b54d1304fa461764cd0325618e2a4778b312f40c65a36058976275470ab13e1627a8b71967b8388a53023d53d45c1dc3bc9311709f31cbb0cb0ee1567a87a93e7b85b93d05d93e7b8459de58a269a835c4ed2715415644a7e5141042c45d8aa244710bb28a14566489122a78ac848a9e6053d0a291218e36d3d23c27c31c9fa4629e13e4fc910bb13f2a44e8912cea29594d43dc8989e9ae9baf28a862877a262262dcf7062952156294f712f1ee4548d9466b8519860f71dc7398e22e4bc838c71ce3dcbb43428c1eea28c311f3ac7aa3614652c5daa20c31035451f41c4bc8fa160b2a0eb0a4e1860a730435cafac285941081163276838a11466386096605d845a4e28c63abe17697a165152b1de176244a88870a93ad1f0f326a1e64887aa5e25ea2a369e85d90e2ec63889186284608488bb2ac598a098a12768425e8d93f5c4a70a5a6ac0a7a24e53cc094b2e22ec9f93525e85830c5da7a8f815623ceb0f531c29d734f45c9ee8b82cce71223dc2acc71862e411724450b020c347c9589b29eb8847cc31ae6089faa2106a087e0c30793ac4889f87935d3d0ab18e10a598b914e26a30c938f32ec8709a98e51863848a4e6d842cbb1b631c4d4859ae2e4f717c142514a92b22e4488938bb1d630c488b92042e493a2e2b25c4609512825985193b18631cdb23c5c45c4e70758c35c449d594eca88b39510738d7244a89461226d8598f23027b8a29595c43dca14d451c28a6ba7630cc105d9220ab49d591273054127d15029c9135c284314a949c4bcc318e24e5d828d812e4174c143549)))
(br 96
(br 148
(k 9 14 0x5da6211e6d8d22dc4f85d8a4a5a2dd4504493e4c436c9d2842a46d89f24c4344489f15228e3886d0bb1cc10f2cc9313e2dc34c891e451c47d2312614721e7789693e5b8e728c08939c42c932a46984687d2ec20c3e8da156779ee5c81f4a394e27d0f1de1d4a490d13e5185186d166498598c74f428441c931e4284a4825d2f11e43c4f93a27a4ac21a50a0e499b613e5d98623612b3dd0d05c9310f74ad0d09f45c5bd1b2dc4ac4ad0d20c47cbb0bb1ee9183c8ef0a9224a713e4c4b107931c2a431d491ce16e9d9271172ecf704f8c3434498c723ea5816e77a1a47c4f9464bd4713f18eac9d60f212e2a64ecf706d28ca9087946458a5851a1a2560aa2350d3dc9f0c31360932a424d0d1e41b44ec3ea1a21a9884988d2a4a30a91469e96e21a24ca4827c932341363c88911a54824c398892a442d492845d0a94ec3dd4b13b0792a4a34542786d11625e4ad1b0a4a2a6383dc23ca324cb387b8c691229c52c2a4f70da22c9316159d3b0a34b424d2f43428a9ea2ea38434a308b1461cc4b93a2644f89d88903a8fa2254925a5a84e825c935143884e86d216988990931a45b95218e1cc25c31c524f72664784ad6f4bd0b0f7292838a910715226685a4e09e09724ca943ca136cd7)
(k 9 14 0x8142c2c4db23613a24c639471768995629c39c930ea1ee778bb0ab12e45443c5b8799366d962ac8162899155645c46b90f10b1b4db18ebc90d0a1061a3e7b966498bb44c14661a2a14e3e88a8bb1b64885990f13e7aab22164e8b20f709d42c42c592041ee8dae210286851c6d89d9890625735b54728c5945412493ab22f21361564ec4e9b68a8d20f725e5c52b0d28fa9224636cac90f10f0f548d5f0b124627c8a9ce2be24616231d5f42c3f0d71761767384ea921ea3ac43c5e46335d5f4bc20c1b4b111f11e5d89d2ac24c624d70934545884ea2609f44c731d69d828cbc9ae2ec4e86ba262c42c453936799521265644088590d3dc1ae498f744c02694d4ac6254914d43481142a8959040a561c946081216518549ee8a97213a13a7b85243aab28a946598f71ae41c930a331436c9d16e2c8738b31e60e72628d898a1a0e7565155248b9762c449c435791ae39c8aaf24896904ed0d6247d12d51441c102c4a2e7a87792d15d41c44c9da2aac88a88b9ea22e5da924482c8a498a25e314a30a34cc35c930952c444c6b8f53dc5e4a4971454454588a49228693222e3bc988f71b624c6387b8a398e2dd1304fa7649c26d3117c45c958a29762464ec73a622624f9d611b4c44c4bb1335140a34ed311768a83b8db3dc514c5093224d72a541))
(br 148
(br 84
(br 152
(k 8 14 0x518498830854ac3984ac932e42e4b73dc24c9b09b33c559ee1ee49849962126294a30934bc214528959721167a8bb06d35cb746c1364188f36c53c678ef1e69185b897a5618e33ca50f714a1ea5b92f2ec2c4f30a32e41c43dc7309336c4192f35d0b0a3256142b1853a964fc27ca78b99761960cb1c49335c0b924d5d16e9586bac27b83dc9326c574b143416e5980753d2c212e2089e87b1c4cb13323e4bcb90cf12f2e45886585c96e31c679ee0ca5381ed712753b0b728410652828cb924c20cb735d0f)
(k 9 18 0x33c27419cc512633c5da1e27e4ad1729443c8d85d8c509f32c18a87926a784993618a1169d8e74acd70791ee45c64d1b116758638b388d9ee5d91f3d41762e56514f29416e9385c9de29e5281f89f9263bcd74b4454eb05ca16216529230b304494a638529ae2dc28c6794b2e50f03498e86a7613b1125286904594a2ba51c8327e1b6b69ae07b2252732c13a1067b8bb45c4988ba4616e25c5da167a82b25c84996631c791361969389e94b3ac24c43ca535c7a8428838d724c5d877a5a21ea38f521c878a515627cd71662d424c870a531c4d83148714a938f536c22410f24c5589f35cb90428932e4cf1732ec51cf50d71ea638528930f511e558a392e659ee38ac20f73ac35d1b2760db35c2cc50d0749c45d230eb1ae868458cb1268dada12b2dc8d89305ba3697849a0e14f35c939b6a28518276559ee2ec850b746c21a7b99609d13f314db1761b69692f0cb3dc4b48745c0e26b92612736c4ec32cd73dc1cd2f0bb21d0729541079850c8751431421e6d90eb6a4e1cc17404e9b63088921c4f98e24c41c8781b6a286943c931560ba24c2ac438e2a388b93e62820c5394731c8d06909321c8d8a31065b836c3489e94e4389f1125a9ae24621c95825ccb18e2ad47097a364548b9ae28a4f88d8ad9951e4b73ac1664987906b92610e538a31347b8850a70a73dc8d2e40539062cc6123423420cb72244986386911a24c2dcab1664e9ea5083bd590d227610419e9d8b31764ac7107b0cf4ec8929423c27ccb16e7a8348f50f548c6d89314a4d84487398a13e65844a562565b83dcae90e23cbb3acb1))
(br 99
(k 0 0 0x0)
(br 88
(k 9 15 0x9f893a2a43cb303c9722a24fa563228b8691311173ac1767592b262598265171667a81e5150f545c9f5c439c8f88b8b75c49883ea4e13a9d9de0735c42dcf536c4dc7591f14f0890b760c8b53ceb45c3ad3d2620931ce9888b91b3ac3ad1f05ba1e27d3b4ac2941881f45d8aa294389720ea248188f25985288792622c22c5b84b9a649ca102dc931f43a8a128c7382e4d31669d8698f27784ec69a1e4ac8589b10b0712943ea626daba09b1312ece70e72e41a65ca7609f12e34cb947c17c2dc9f1473bc5d85b9172cceb16d1062cc4f89b2622ec931b414e418b719e29e5d88f8bb04ba3e4fc830d333c45d392cc1ea419b611614a419de0a32e42e4778bb14e33c659161728b85b84b906224db0a797259a1e2562568b92717224e7a85c8a60b914c28cab2240fa5b88943c12ec38530bb1cc3ac5c8972ac2ad2741c9f4d413e3c89589f25c93849d07256276449160f2518bb0e71424d8284690490cf14e2ec612943685a8bb1d5310b706da7627c9396a2ec7d0bb12d07d112738da1a42ec6106d34c43c6988b13e23c7909307a4b9720a34ac39c5f0b71664b8a39de12e5d83a8bb23c5c45c4698bb26c16eb88a34ac26c39d2b17613696b0e06361d071562249f3ad0d)
(k 8 17 0x3bc4ec9695d0a31ea1c5350cf1ae3cace0bb4d55911721643c518518daa59490d313e25c2d459c778c21125d90e11f3bc114933bc4ed3523e3d461045ace9589196623e2ec9f28c24c59c4990e3881e8795655116510721eae9494bc43c27d3b22e1b445c45d5d0ab1de1b48b88a3094904fa3e39c4288b0850e2126b0877b3a0fa11630b0a2288f89f1852644284f8ef4e46d292061132458459562345b8468991b41462ec5127c0f559435513dc1262ec7d0ef2563086d06121a2564ec7788693e3e82949f1163886d3dc1761cc310da468458959de05d90f5cc95a1a23e77895947524f70a72cc8507786228cb4ab214e26c9589314621a7784993e5252f4c41f4868598698599463bd6721a5389f0b31de126256779461e44fa961de14f3bc5a9262ba5982d4931a686a5e0793bc1de2c90e4bc28d0d13e6286b89f0879de1266b855a2e2dc4f83bd811655d093116a484f8498ab22d0d3dca1))))
(br 152
(k 9 16 0x6644883689a8924a82488a90f25c2d49136c2441964896a13643c79892868678699161165a8a315307992a868868ea1f4bb036d2d2549106996e33c25e8685b8a736cae96a2ec694e416e3ac16e879a616e16e958959ce5d8cf09d3bc695a420c39c959352beaf9262ac771360c62ad2b3dcbb0e706d2ec9f09b36c26c7594e06d1dcb309f92711553c7707713553c7a9ee0773d50f0879ea1ce9e8858ee4348f07727ccb09508f90f29485861226418418f6063294810da1767596e00a230863254770ba488388458459e627c254bb10d4e47708f2cca509111b12e9a93f052a6a87a7a08b55c39c96a1a25a9f93326ccf2a418487886a8e2f28582051b21ea8846c9711527c434a789f2442cc5d89f4ac4ec9190b22c1064acb719e3bc4d9a65888d91f0d32c434d150b142d4b04b4a933c858499760c23285b9361362dcb144c22c2dc51c9790295885ac20c64d88f8f61221351944cd2b1844344bd2b13ea884f8ef21e23e43c53cd74d485a2a4987390f14f13625e73a1a06547c7393e2a29597605316e8685390f4ac1547393e29e77818ce726cb128c43c5ccbcb2a5242ac9792b236738cf10d1dea6843d2f56423697aa629e1ce95a762aa1894ed2b12b13b53c5b8b199e29e6ba1a8585e45891b3bd233dcb9)
(k 8 15 0xd312f2ec5b9231032465183188a8bb27c28d0d116448919ee21a23e23e4387d4d43c8f71034bc26523089a6a17626a678a21527b86788991720628aca11348c29c3dca945c2ec43a6a34ac23095908a97628c39c67827d151327b8678c21ee53a4615927cc510f22a1463dd2354428a8b8144894bc3dd5907a90351cac869912438564bb18633d1509f1e44b11326a0a348c5450f13544c314a9564184a8a1a0f228c564871ee8a8c288990f2243089a94923e4ad156242926286122a4349924c9104d0871ee2d4458d20870f725ed093b4ac7a8a329c12322c691a15345b89f3143dd8908685928c164d30e72d49a9325084f8f310d39c27c3e93e448930e620c1b44f90e23c1f4b32ec39c790f322e3bc48ccf22c0a60da9793e20cb709f09f0da5d8790ab244244a70a713e458b73ac3cc43852a2e14e5989699e14622e4596e09133d0334cb1))))))))))
(br 100
(br 136
(br 122
(k 9 18 0xaf0bb07326e4f4af236738d70d715e2c53f05d96e3ac2ec2b94b16e73a3e43c44c2bd2f0af4ac4289592214645851a1e16247ceb0af0578e6b39134fc4bc589822ec9f0cf08f2ec2bc5da6e15e15d4f4b19492ecab0a721e17629c2c4af27ead85789b99a6789a89a9628f85d8878af46c46c3992329c624b113733d3d22c0eb574b119e2ec8f93e2462acae857aa627a9b89ba9227c2bc5da828a84f4b12ce4bca5a528b82ba588589d6bc875a2a584a491e42c22e8789f1ce5daa614929c1b4bb21619a134cf11f25e33d5105b99a28d1503c91a589721ce2ec4f8b719e45c9f8af25e14e61a521165585b89f94f0732bc2bc9fa2a14e4555b16725e948579768b85785d90e29d1f065a6a29e8f92f26687a36598878eb0b12dc28c8511b1131362ac5182c48f1569e96e21c4cc9f2ec2368f87501cc9ba7ab784189310e155152c422e2e89b91744c4383e88b8ea4dc22c552c4bb2bc08b2ac479622141ac9933cd10d70858b153c4cd2f12f4dc559464fc28c8b1350d70a792697a6629c4d41f44292630c4fcad13729253a5214e2c53d0732c616f48c8f0751322c5292ae27e1ae9ba660e6a988b9568a95e0ab26e126568e626e9f85586b0ab95639937043a6e5695e679b60871392bca10a32dc55853cb6a52504ad0a33042ac4f84593f4a45248f93723c2145085691e3a89a87513d2be2924789f4a428d1f2350b13b26a1868f95f0ea36c36c61a522ac1714f4a49291751713e53823e5188f17126c4f91a2724ac2ba22cb1a3e19c8b93717115645caea369e84e53d4a429e9e8a34d4a10ab0ba21c5191313e5297612913e21c4d95a22c22c3c88729413e2951f28252414d291564f48533cc7)
(br 138
(br 117
(k 7 12 0x51c4c89d57c2865d48727cc711e09f35c57a9e16e13a23ca798e2745509d19c3c8851222ec9f0d711e8d848d551394ac1745bd2327255d3d2b60baa7823d3b0772dd212bd1712b22e54c27c8f16615e13a4fa5215e1542bd2b13d25223c90843a464e8cd31c2bd1b39c0af45c55ade14627cb916646c48c1753d242186358cd31d1f)
(k 9 18 0x21e21e50c8714729c4fc819ce11f27c23cd12dc06b344af21e5242bd2b23e11f484bb45c1dc52448c29d3336c36d3723c36cab0ab26e8189b8b722e2acb30cf1230e659a3617633cb90c2a725c4545212a60da9e8b9036972a4ada2924f4c733448436c4fa6e13326e50c8f09b27c9595e13e5c9292360be43c4786d95e2424f84d94214e5c98e0db1569992b0db0db4cc15a5793e9b856a5219a5c8508a18831d44298eb689584fa6609b15a6d89f4dc8d89e9350c34acad94343ca312107733415e9093e0e64a455823cad2bcdb0ad15e9e827d3721e51ca358cd704fa0624459827c671492741b44294613a9098e162484bb0ad1a246c0ba4896631cad13a46c31d6705740c4f89304e98e3488d89d20627c911724382ec678e613e9488f0a18ea6383b93a15a5c89348413619e3cc771722a82a9a20ee6c89ea365885989f2460ea274c716e2e4498f328caf12108727c638314b924211a9488f23613e639460c745d3d35c11e598ce8b34dc1e4578b72e433c8b9371ae176a9a0615e33c504b316e8d82a86c84d9325785795a15a5051b172284c73354f06b14618e5249d0f213931c2754933c1b211e5391f04fa564f49d31c31cb709f40c1cca988f2522925ca1e61823c8f91730c91029cc7182468850908d2478910a32665584f9726b86d80f259a1e398a30cf40c2ae9f8a791e6399a0a7a6a4e9550d74ac35c53c3ba2e22e6d8679a2b78a78a48ab5bc5bcd169c5bc9f848491ade8b8b31a24788b88b8e653c8faa619e40c598d12e4156678b312122e6582b4cf3448183584695a54cdb4dc17226a568d727c30cb34a42744289e92360c9f8a183aa9255d6f29e2a68f81ec9913a678b88569324d4d915727a5544f54929cc72bd3b))
(br 98
(k 9 15 0x3bc3389d83090921c9e91613e97839c9f08712b30cef1cc05319645a9619e32c730b715627c85186908559b60e63bd13030d2b47ca490d14e43c6d8a39330db4bc4cc3996f0ab2149f08b46c4ad0f35ca309f077a9e898db1361dc0b935c9f25e1dc539461464ec899168188f89f29e13e21d2f0914f41224f8979de0ef5bd214241de214b711645c818b31361de45c4d93e8997622628c4f8990a084ea7a40ca516427c7396607d2124c86b83493e4e4a509d2457108997621c27c990fa2444289d3bc53426539434d902e4933bc20c9593e09b9de2b83d9724349113627a4ac4f41b5133bc3bc36897a564f84f8ef5241f422c14c7d17c22c6b0da1d52107392f2e4b321421a30d6f0854dc1ac9d1dc4844fc4391319e0aa39c5590a1f4d70d6908c327c214b309d99e19ea793718625e738d74340d64282753d2924383a85c851214214a148448d133bc7310909993e4352f12f21217442a4230c1de23e61a42b18908a7a2e29a8688f9de899760930b14a44a4a113f1de30a95a6e36854c735c403aa52b694290848473524614208c296229a9097209793e95845a420ee8b89593d3bcab03a9364ec4ec770ef1222c46ca9e86a721de4bc1dcb111b554a48c296208339d211542c4ad9de4fd4f0cf1ac4acc312f28c30c8d94f58c2e4242a7a6e46c959ae25e45d1340caf)
(br 154
(br 82
(k 8 14 0xa718457a1a0f6948b0857a1a598579574dc20c9d14126e0e2489572ec1c4ab98e18e2ae4e972116162948ef057a525986593a19e6386797220a9e2c6284518358a119e35c32ca714f31c8b07309495ea78e705f0e2638a72cc53c1ccb33bd3d0870ab19a2ec2c49f1c44048f8992664f4418b32bc4eca708b35c2bc638d728d2b05395627c5788782bcd93bc2bccf0af19a27ca71cc5c83884f88d1ac6784594e6395a12f1cc3d8cb0bb19c5184c90114e33c3387b08722628d1f13a6382ecaf09595e55c538a31cc22e3999a2266384e8c74ed3711722622e6693309c93f44d2f4344fc8f92f1de1166783e95e2765389d2ac77)
(br 42
(k 9 17 0x508cd0cd2e4638a3021d210a1334518e632c4a49f2b43649129c8b8ef09d4fc8f84e87343c47ca311f15e488948a1a16404c70af3645d828cad0bc95a5848b0589165c88d0399625090d33433cbc8568c74a4859010cd36443caf9466bac618621e6b830cc0a522e4c716207312b40cc327435cd908f946488ba9032ce1331cd210ad11f4ac68a725786147318e19eb090d3353b07d13e2ac51891040c9d1b42748b1de27d6104883993a578c314613a5b8ab1dc26e2ac772c435cb084885d8ce28c5b8ee508176a393714cb90b117613a5c857942234519a230246c5c8404af19e19e6c8a340c28c67a961729c84999a5686c850a0242c8f98e898948809ae0ee978b71471628b82bc8b47c688588af176274ef09d31c47c2e4b115631c808a890112f4cc8f93a2261131dd512ec28d2927ceb05d8b105b962758fa04f1f4a10eb2b46b8a886ba6633c2526d92f07d44c2523e962c983e8a8a5e5d9392bc5186b86b9262064e87d17613a2ec8d0468ee58856840c7b27415e8b91f26646a26c089993907125e5d8579462c4910589422b44990d33424433c458a324c2c233d214a424d1f2160c72a2898cd1465d889867a061465d9212742dc7789f0a339c27cbb09133cb12e54f)
(k 9 17 0x18616e7593a3642343898e162274af0818af1764e87108195e29c6ba6e1162cd1b09d1cc184ab27c5984f95653c9d8a710319e1965d95e35c2745d9d61062f26585717914cb11b49110317624413e5d85d88d2965b8156b08bb274cf44c33c5ba7605d93a68835ac2176404c3256162a795e2026b84e8b10912cc274b715e0ce2c257976758fa0732742064e8da56849830c8193e2064985694e2dc9d0cf1d640c8b0cf15a2665e503067a064e9390d12065895e21633c5398e0338a64ac6d0d10978ce2993a484bb2e42cc588a70a72365085784895629c35c6387b15e29c4f4b12846d0bb11b2cc6b8b718e29c8d08b1261265095a0e629c1ed491754347d33410422c1b420c610d2c093a05d96e1d6588a72741d6589162640d7604978e607b2743451b44c1ac39a4219e4050309f0e22dcb112921a9c95e3e81dcd492629c9b91b06909d30c3bc8f89f3ac274126348e657b021161a41849931cad0578f208b13a16e31ceb0538da5788218e0c2519aec091a0af18e3584c88b0fa6789307314b25e2bc6b07344c4cc104cf40c9d09495e07b274cf0af22c6389594e3c85b83895e274b107908f9062c44c8da24ca306d0898ce4e8a32ecb910d13d1ec14e2bcb90b72c42c50d24c2c42c48317251829c8b1532364995a2a2524216459720d72b46daf22f2638568638e26c86b93723631d3d21a4c99a228a79391394fc2b49fa06156518bb0cf0732cc33c8b877880a2e81853c914e4af03e95e244244cf2ec0fa1164e9760faa596e15a284c7146898558ef0ef1622647d0b32441569f9292725785698e28ceb08d95e244518759562b4234c735c1265b8ab0e2132418578fa0fa4882ac9115e598868911465e4b10a194e638518310a314e264c727253c31c538871ccad33475)))
(br 82
(br 144
(k 8 16 0xae86b828d2b14eaea522c2c685786384295e9484597625267835c8b18e85857a66b6861d6d0e722e312638ef57459d8105d98e18e55c539deb089490b14e6b8ab909024ac2ae99e9e84e86789d5845750b23e29a5744da5213a1dc35c73a660d750c9ba5242c5351f5b4172b696211e4a49b833c8514e3ac46c44c8b2ec214a30851e45d10b0af26e5d8504cd33c2c24293a29c3ca460a719eb88349424dcb08ab1cd3d6544fc31d6f1412c2858b0a6614622c28c478e609d185610732843ac84aba9eaea29a6842ac0d245942284730ab48c8f8849760e667867a9e6388f853a2e1767384299e8d86a55f4dd3d10d26e588154a119e17630a721465c885ac213e2c46b8c721633c1e43993929c3ac184ad93753cbb4a585)
(k 9 17 0x4cc95863aea2661cd794f44cd6d2d225623663aca0d644c518c710111b4f4851171deb7a822ce13f6953d08725eb28a34a454c44d170a325e9597624628c46d132564bd03057a7a28c538d71766645394d61c6b98e0a31ae4fc35d6731d290bb27c1ec4dd5313d4ac9495b13d4fcb308d93f2ae9ea2e0775e5032d20ccaca2ca5c9294e410a1a442cd706b14e3d98e1dc2721a48b0c735c3ba5618e54cbc9660d60922e8b10c21e4209de9e894ad2256b088ac2852cb38b2a5e94851ac26141ce958959660f61845d98e0f21ecef031c6135c1a4cd14b4eca707308b5949d4f440499866a4627e89895a3e2029d86391b0d92263989d1632265d8a305394b46c4e8c71e46a4bc99a9e847c678a731c1cc63aa618e478678e29c89e8a58538711cc791469486227e2a69988d99917629663a561764ac2ec772965d49d12f0732dab38a7a9694897853a964cc45c53a364fc296638a59de3347b0cd17628c46caf0a32366389d4ad3d16571099848a7ebc92b0b117631c59ca3063aca6689d96d4bd3912b27255858a362ce1de19eb3a9e07b53d4b14f56c31ca58b14ac2cc51a5e948b685d96d1c42ca8208759c0a74ad29266a58cd0d9504baac21761ce21e6b8cf22c1642c631a72272a189c85928c164730eb08f2365c4cd0f29183d8cf53cc70678e7236398669162ec518ba867b0e6145598e3acb312325647c43c4ecc73648d8911d62365d9de9eaba11b14f55d41066a829f833d130cf1dc26ccd14d53d3714157433c55ca595d45d3b0a08cd33c44cbb15e9989f8a0ace52d2b0774bc45c978c2a669c8ad89da9628c978d74a50d))
(br 58
(br 178
(k 8 14 0x870cf2ec40c689d643c538ab96321e29e998bb20618e55ceb2bc6549f88f90d2722ec434cf0cf40c4e4db44c33c6d8c721a5b4664869031b689a9e10a29c50831d3d2b4d71a436c6b8c108b2260d66d95e13a092579a211640ceb1f42646b8af16e9586215e11e15ea49b622829c56a562c8574db1dc0a74bd4906346d030591322b4c704589915a31d2b09236cb08da1ae23609926d2b31c1564c8ad40c6dae223615e18e8d9630af4fd41434cd0638e60e66d829d6f18e18ea08da1b69c8bb08d25218e958a6929272554db05798e36c4a5a92657101468fa7a53c42d2b31c29c559b6ae82ac9d12f2ec2dc8d34509)
(k 9 17 0x13914f1a29789c94f28c53cdb14f1a25892127a29e29e40d712924886893d21a4846c8bb58caf1011b64f42446394e2ba6085196e16d574ad0a7484d709b13d2bc588275212d2242b08fa16148446d3d26e48d9509ca424dc504c75b428e5d85d98e2dc6b86c95e8685791f0d745c2ec869de48a261222025b87315e2ec1de1368bade54c2ec9123c52c52421d212ec518cb1a21760ef2ed211a21a24295e4e88093d09b2ecc73ac2bc4f4918aea3e264c7063a3e28c898db23c9b89e93a0c757491a3613a4ac638db24650c9dae22a24f428d0b06395a8f8af9710bb48c578778e64ea4284821c8b8a71ce8d85088b14e6b8a318e15b0595447d0af304488c74fc08d35caf0b329c738d14cc31ceb06b922304284c713318e9d8eb075ada58aba0489ae5189d12324214224634a7663849a9e3e82aada21a488a32c629e32c8692135c34499a125785788d12226c6c85098227451a261822025089d09d12b2644049e94226c2663d9a25786b8c728c276778c729c1b657962398578a318e13d31d0113a75ade2663ac8b91b08098e95a960a7a024ccaf29e4cc5895e364458ab13a58c7d1511ae162678c74ec1f5131a9266758a09512421d658b2a19e09d13624d33133404af1ae31c59831ca13044eca70af2a23acb15b5030578a72345b8a492b2ac46c0e267a2e2dc5796614e6382c8ab18e5344bc8b9335245b86d8c727a5386d26453cb10cf14e2450d33575))
(k 9 17 0x46c2ecb90c129c6c847c739225182ec911b25783c87d1a208b1f45d9721724884848b1a28d96231c31c8f847ca32c46c8792b40af46cb11030ae5390b10b1cc28d011710b26c824caf18214e6ca1a0af47c859721d613945c77a262e4bb0d91766391a09f45c7788b8ef2ec1cd2b2962e2978d10bb52427c7392f0e725e578899de45c4eca740c4bd1f07348429c29c44cbb31c568b105111a5b877a5e3093a13a2ec5b8ab13633caf13a3ac9c90318e56875aba15e30d490579d630c6c8a48c31a24e840d132ec4acb71f44cc3e91b35c28c40c274cf59c2ec858cf31c3452f06d0af27231cd144cb91371494bc46c47d4931c5245b8d714129263a561494cc809b618e5249585088b4f44bca79b6ae99a13b31c3447392f0af17218668a3e11f30d492740af226b791b47c1a28f9464984e8af4f41a2578c71462cd0105c9514bc275491510b92bc56c47c6b25e4ea4213a9e85c9465d83e9b2aa82ed4927a4884f49498e2ac31223ea8857a9a524cd0ad1a50104f916244518db05b99a4a4b30688ae1cc4ed2908d23c4881e434a4221c669132e4af03354d54cb2956498a48cd10b2ac26cb32420a68199a59c2bd131a25c84591e27c1a46683991e19a5c8ab2b444c584b299a2e41a49f06697244c9931c2cc1dcaf244cf0164cd022a7a27c692b4559b215e4f42a62868195e46c23d630739424581dcaf2cc2845598e6688b8b913d2444f51b0b948499a2615e15e9e9213acbb61485)))))))
(br 148
(br 122
(br 160
(k 8 12 0xdb15e1b6b393f0518db2bc234f731c4fc6394f5c431d4915327e14650c639b617650cf72924f839ca30a32cc13e959764fcb19b614a9f8599ee4f45194331c22c2dcf70f72ec518204b727c28ce708d0fa639ca8591e33c3dca30e509328cb715613e0e51c4992bc0e25795a1ee59ca293d1672b4c709b16627c729760c71b621c610c7394a542416f59c938db16758ca486da7e6384fcc715e958204c70c71ee9593f06d2bc5d8b12924fa0e24e13e176459ee52c9f83dcbb214116a294b27e758369710ad52ca48235712049e98e13d2945b84f9322c4559ca2de2da0dab4a4e1eeb18399270931c48aa7e2da454b12bd17)
(br 88
(k 8 16 0x24e45c8d94b1351162bc2bd1712739446cbb13509a8e2ac89faca5489e0a956cb2854a965385a5350e559428c8116511a54a56738b725e4ac28cdb27e102b6895a362bc46c5b8cf4d44dc6793f15e4bd250599768f82bc9f17683aa21ce41c8f8a89ee26a5d89a95e2964588f847c8b1353dd2b46c4d4a5a2e13e23c9e91723e11a22438a362bce5038a3652c47d792a58103c9022a51515109eade0e2549154fc3dc6792f52c16e29c7394611633c51a961529f8bb42c1eea593f15e28c5da3e23e53c4793f0f745c28c32ca9176738598479161ca5d92f1525b854845a7a5441753f08b4d4af46d71)
(br 80
(k 9 18 0x10e1764f89f8da2164582a67b9660da39c9f12628c2ecb71532ccf70f721c39d4b4ad850d911f28c810af4d429e2bd0920e6d82da63aa62da9f8be9692da8b81844990b22ed69b60f722e36842cdb29659c2051713d8507b9b29a8408870e21b63e84fada214469520af36c3dc6150b14b204c711b24e9a842d531b61ee42d3513546ca909f2d23dd1760c36c57c45d4b17c36c8f13e29611e1022ea7a3dc2bc549b69f94eb0831c730c721431cd903d12f4aca30f71092362da256a29792c227a47cb33dd5318528a8b92f14621213e63863a166d8da1951b45f4611531534f48d17d1c44287d2a5a105151b31c54873883840a3629c46c46cbb14e3690b31c0ce8f9662d25151706b2a41128fa6a9e81128d8a7216638eb06b14f46ca952c1ce4f4a6873a9e2bea598e23e4087390b13d4aca916651821caf16527c57ca988d9455940fab283ea8a4098e15621c428b2a564f44ac9e91a5484555301748154d452cc102af85dace28ab68a92c6156b0a2e0a895e8d8a2a3e0e64cc9f09f42c176a296145d353dc13e7b8a598e12629c41ca34242a51707ba12579b6c089f84f857a9e11e9f9ee25631d4b13b28c53c35c578b74ac7387385d0af3dca798e1ee0b73dc8d13f39ca946c27e27cf748c6d82ec53c5d98e9e8a913f2bc53c57ace2de15f31c5ba9627a2ec4591e2bcb38d627c584a18478931662dd4f11b2bc286a293e7b824ca936d170a914529e8d8a34bc45c52c52cf70c35bcc713e2bc9c819c28cc72345587110214e3e89f2a454c2a463a7a28c4f9768f82867b8a593f4f4c71b64bc36c6388fa965183dd452ec36c5192f0d908d1ac568813dca942d71)
(br 168
(k 7 12 0x2e41d6978b89ee3885185da1615a2ecf74d43dcaf1ce8d94b13e0bb27d0b22c28ca58a70a34d46c90210a2ec8a8b3916a481cd2f0b95647b84e49f296458a708b2053f03dcbb25e25e524a31841153dca32041443c8812b4b30af06115e15e25e4088b1e4ad36c1ce4683dca596e12b3dcbb42c29c5da3e2bce5)
(k 9 16 0x1453dc23e278a590a27c214f73943984f427a85a927b8a59161ee7582ac9ea928d95203e95238835ca9524d914b09f1568b8a594e14e9b84f5174ac10e598a5aa630d1f20e424534b694910923e9eac623e224538a5abe10e3dc8f46c36c3688d90e8a98e29e27a8f84794f46c23d3313e13e2dd1528c14b29c18e8a94646830cc746c296538ab22c2ac6b44682f8c21a83d0539153dc35c6b146228b285191a2685391b2163e9521ca11b0a4a31b210630c598b714663b5213e264184b71643dc4383d11b22a29e47d4b28c5495a29e1568f92f0a29392b422e569522956d16d27252c8d9461391174fd6d2bc27c5796d2365d8234a31392363dc46c8d2bc31c8106d2ac31c7b8459b25682bc6b10b1f42363e97610e56952278458eb13d1b613e234f731c42c7b9461365d85d8b29533dc871392a64fcaf12f14625e6b8e710e27a5d8568a31762bcf746d2b04f95a234234af06d2ec0af2b52b2b6494a9454715c41262f8b693324e4f8498548db41c6b8c706b9521f4d90478932a46583e96e7b85195a27831c4f33c11752cc704f98e938a58f73941b64587918e21c16e3e88589993e369ee5489f8c71cc49ca59465385b8f717624c598499721ee5682b50b05195a294549ee1532a53d5b418e35ca314a0b318e848a5a2e16e85a9e0f22a67b87b94b42c42c8b0a31ee8d82dca93948f60c14a6399e1261464681f44695216636c4198e18e61a7e2162ca3949f85752c61854a920d628c4393d2348f08590952ccf29c61049cc74240a915a8493d4fd6d02da7b952849b63949a836c812e215627c23cf71722ec5189e8587ba361275b45b4558a54f4b38db0ad52d1713715e4ec59d2707e638549b68491b0811520a93dd350a936d0712708727d1707b94a14a4288d92622c3948d10209f1f4a91362f88388395f29e6386c9ae1761765495e13e2a4f713c36c52d171173943dd1b23d831c561)))))
(br 132
(br 114
(k 8 14 0x56c36d4d2bad48618e22a4558b907115e31c778e72ec5489e09e5786c98e3885488d5e54f30a0c7146388389b22bc9b5c431c6c8bb10f32c3bc930c30b724c2acd90879272dccb0c32565386c9362e48113d10f32c30c2dc61996a58659b627a36c9314b3646158452c97828cc514e26c28c5389b24c6c83895e4c853d2f2ec27c4d8af0c1a9e388a70714ac43d6123419621c53c6152c978a588128c6d93aa889b8c712f39cb08b092f59c39cb0a9624e31cdb08f16f2be7394f09d4bc5286c8931767784e98e16f49caf4f5410931723024696114d61429ac088f8af2ec6154b0c6a9a9393a13ace84ac8d19d27424c93ac2be86349d2d25841ce32c9d09d585814f521)
(br 146
(k 8 16 0x256ce9850a72564093e30a4acb307913a2ec579de14e274579b61720a327c59a5e36c9ca1a6142a23a9452ba409420ea5753d2b2d084e9ad30a1c5b115209b256388438ad2042b44fcaf09b2ec17657a56978738c71362b49594609d2bc9d84d9ce6dae217618eb2846a5652c9faca1ec4fc9f2a427441ca963c4fd852ba14652d0d0a10b32d22565098e4cc52ceb1469d8878879b614e9f9962ba13a40840a7a28c2850d2b26c82ca9cab20e2a993f0a936ca8838a7a1522895eb084082ba3888127c574b30b310286a5e1760e21423e8d6548778998b34bd5907790d08129c2852b1ad4b09d98e2563990d2962ec549461ce0ea2049d36cc1)
(k 9 20 0x47c7b8618274b096e2ac8111605f204bb095a0222caf1612850d050a1aae85d86b8b722c22caf54c2ac434af1829f83dc9904791a304a308d26c5588094e1f4146609020e72ec9393a0d621c4d8a308121ab084fd613dca131c11eb088088695e2da53d712644085396112f2ac404af0af2c2a8942142204ae9826d84d8608bb53c24d2b13a0b34bda930a2b447c73b422e24086b8f714f39c9da8232c24c4f4b313629e4f8ab0e713e4e92b15a2565d82751f15a63a0227a6c8204930c139c2ed1f1722825c44093a0f7304ad19636455193045615510a88da17640999285451651961f4908658db13d03f2b443ca11b26389b09098e2850712727227a548a12bc2bc2bcad27a26cef0639361421c497a0e0e25693ec18184cb08f24c4f51f15e1ee5c441c931c423c6d84853d2bc4f8c715a26d011b20c20b26c9423d83093d0af18e41c4bcbb28436c9f855a42808ad1365385489b15e17456838a0e2ba0e2598ae98e15677a7a4854109f05193e4984f8b347c2eca71b209f0e25d94211f21c3c84c9073dc285210ab1b2518509b6638b293d0f21422e87108328caf4aca504f89396e4e8a714f28c28c28ca505f13e38a8221c4ecef03988b1c43c87b33c1cc6b8870f2838a701e4d72763388714e8095215221e21c5ba024e8518b74849304e99e146618eb47c2944e87d2ec1066b88b07b1e427ca50871d422c7d04f90f36c9e90d2424e9960f20ef1b49d0a32cc45877871079484b916516721c5941c5714bc1ec605414f40f697a0203e916b694127a909525780e26b932274d905181ecaf1464586b82e94e2dc831b44c8578ef08b1de9590d10736c15e26814c9f0f62e952388368ef1b22ec75284c5)))
(br 117
(br 131
(k 8 14 0x16221c8f92f27e1272dc5f2744bc9f90e29e8aa421e413a5d90a24a608279460854848f057afa3d98a4385d8fa2f843a7628421c564af4545648f07d2dc4542847d2145652513b0832bca52a42bca8828d5d14949c9f8578c34858706d0931861865db0e8a82bcf70a915e2842e515484d705489d1212151f0832bc454a12ac24252a5e25e28e51a4a0aa6093e2a62ac27c7493d09f45ca10a12dc2dc3dc9f4ec2424e98607b54c9d94313d30caf08313e1ec30d2147cc7)
(br 141
(k 8 14 0x17327e22a22eb795e1de0f72148f1852420d61c4a92bc2cc5098e0cb4f48fa4e1162bc2ace518e448499365286b8c707b2bd4f0b08a8aca7b8544f72841eeb29513a435cbb94f26a908b2a5e15e39c56cb72c4b90adae64ac928a3a3e958c71ae57c8b93f58457c4847b91227e2dc6bac226c3dd2b62c3bc578c73a42ba95a5e14a39453452a423a49787b92f5954f05994f3dcb494d26a2ba74859a5e938fa4acf7136224588e913d24229ac295d5851f2756115e4989e962225351042564f53559430c524ab1461ce5b87398e728c2854d4928650444a42156b28b29d242816e959832146281eea490a90890a6a15e5883dd5d3a4b90a30429ee63a2a0893dc284ef0f70d619c2a5172bc6b91f28e52b0228e3bc8f851ca119649c49863a3e748559ae27e738558b30a135d2f0a125e5b831ca113a2be1535cd4f2dc6045097216631ca512f27a47cab3dd45)
(k 9 18 0x27c44861a562bc2ba91895906638b994b25e5982a82dd4f16631c9f91f03d9525789f4d41556d135286574a695311f15e2ab2a0ab23c5791f07b31c6b8638d727c31d5312730c9794a13a08539caf0af35c5b95d3152104498e5cc4acb30738b731d4f0a2a9e548166a88409ee9089d014cf7564a289d2a439c5489093a2844d98e478b6823ce72cc2a67b921137302a495b12353c3dd592826395e28e13a48c9992539c7b8738a28551722ccf71ae1ae51a56136938368a30aa176428af1252ac154d72249f4542c40b4a908f1165281c4a52144e85b481514294a104e8a132c3948f0339812bc23d1f0c31ae6594a302196c9a8a0ce4e8850ea394a28a51ae2bc8f04789f1e423cb10b33dc6b82149f2bccb53c27a739494bc28453c274e91720fa5096124c48ca989f1865796e17818624d611ae658a08af0b939c508579863382ac9314f2bcb70a1065942458498e20ce2dcb30cb1ce2bc834f44f459a5e2083383389f39c15c8f08f0ce4985cc5d91e19cc189f296a48215732dc52459a5e0b9a465b8a993f0d64792f2bc9b0c315d28a1ee272579425b84f8b316e1ce6182149f52457a5e2ba16ea2a7a0b730cb9a969585586149eade51414a658b75745155f0af182b08a09569182bc738ce13e6590614923c7384795ea985289f1722c45b85b89f22c6b8ab1211412dcaf1450fa60926093664c6849ad25f52f22517)))
(br 107
(br 82
(k 7 12 0x12727c9d047946458478a32a436c8398e1b613e184869460fa28c879161461067b88b2a49307912b2a50d2a47120e46c9ea820e29383c8891410f693a4215227c3cc54a9e8095e09f27428d0f2360892748786122c2acf71210a327caf1411062163c8498e21162ac7d11e27ca932c0672bd270871b64844f88b0f410e338c250822cf71de4bc31c871350638f21ee28d3508d2a4615840b49525f5c12ba6744103e882b0a8227cd9)
(br 162
(k 8 14 0x27c9589384594152d1712f1de1de738778a122d1b0cb14e0523092743c2843dc9f4544bc22e80a4e24e3cce708f284b18a599628293a2e45811a9e9964bc144e746c59c508db454202538a113d2dc13a4994926c42c1748d32d0f2a445c95846cef1029788590f36c32c1ac4d83c94e2295206b2a46d89f4541122b49593e7b93d30442c4190f0f706da1646c438aa4943dd150a74f4a131c31c1ccc08a793d28243a362a23c927171045952c08778cf1868d94152c0c31568b8b89528da5e1524bd0b09593e31c608a73dc1cc31c87454d9)
(k 9 16 0x22a18eae8af0731162424e8a339c59cd90d915a0824849d12128c63a963dc234738518a145460c9084fa2a2a66d95e15a18e438a31ee6cac61b2186b9890a822b6534a19ce9385854b24e5a4434c2a2a4d4454a5ae230a4d41ee8aa42a885088a94610660aba9d82a46393a1b427450a2a32a5685d0538a91012341b4ad04988d2b4714d44c88a2020f74cd6122a1522828aa1a21e53cdb5940932a4710a9174368d91420da4e85591213a224af31428c508d908127428427c2dc61a1e5181c4ad142204d90f70931461de508c227c9d0448e62726d88d2bc0c25084995a10b2b44e91290a6a09d31c8d8558c73dc878d909313a07b36c14c9f2244695e0db18e5784493e1125688d0c328436d0f09f204a345455604a48a118e1423a8c10a12052102bd211d4ad15209d15e3a89f1523c8438811522e8508288710f25184d8a71462742a4af02050f2a4518af4f42d314454204a113a03da424e85098a3043c8aa2b5852cab684585598e3045b86d95e11613e29c274a896ea58c715e04f2bc13c8b0808d65485598e2c253a4215e15e22ca90af31c2bd4f0b0942939b61422a46586595624c58ca893924e0f69091b2bcf74d42a4304548cb142a58859074ec5789da5e14b58cae8509526da4a08b24e08b45d4b21e2968d9524bc3c82090127415245a4202e95224c44a421e4af3147d049a6a10e508308931424584589f121434a31ee21ab289da4a21a0f64d44d43d85688a398b493549d2109f4bc4356512f4947b95e1211512744ac909464f8a109f205151611154845945389f2163dca11152bc2bd2531cb9)))
(br 147
(br 82
(k 7 18 0xbb18e4340ce508e56746c9650e54ec508af26a5396d0639428684395226a0c717c43ca711e21e778c24347b58415eb09d227610a6385595b25e1129d95e2b61eccb23e9086587b1372bc508bb1d23884d857af24f41f56d0af29cb10b398e2da9f93d1170a92cc4485498e2c84396518e28431d0f23e27d3509b0af4f46956132a5649a97d4842bca788913686a022ba21615e8b847a0e55877a5e22e46ce51651b2a282bcab48541)
(br 92
(k 7 13 0x4343bc5188b1765894906d0f27293503084e840aca2ace50e242853a6a0b3a2e9a942146284c509b8e51c41e5352bd6109d2f6ce9692bc8a8f710b22c4ed1515a5843b0e7564a194611628cc51690af45428cc52ec634be96d2c2534850be85d90aac94d26a216b09ca90945)
(k 9 19 0x13e5586396629245c3a4c72ec2244e9b63bc574b705251531cb28a29b619c478ef1452dca110b17614530442ca3156639b227a27aa28db115284518b10e54842ec6d8b71465952f39c1175849098a22e4286da0e18a13a2aa021caae949282ce88518a634b48b0a9a11b246b084fa0e2c446d015940bb53c8798a0c52149b0bb41d6d1f44fc6d8b686daca27a7398a2769a8e516d47c47c404ad20e18eb08839b22ab2a24218353ca393f2862acadada2ce50d4145431c48429eaea025846ca6a21410a8b9072422c42aca91b26288b9613945742ed6d1623651556432c6c8e50cb11b2ec39cc740459481080966274a124622e2844088d952a1a8a43822c388750f20f25489b13a628459322b4164a490a1524346d8524b28b290ab98d91491556d0db6343143bd215347d07d1b615b12158477ada628585431542c29096527a428908778d94354d6541f48084f9a907d655614d458443cc11612b626a3e8aa5045893d39429e56d6d055304a0a2a1990c71d50118a2ca42822c27c7b4d442a4214e7284d88f0f68a829c3d88d26a908b098a7782a5151ca22e7798218a0fa234c13644f445c869211b63a8bc8aa21a4049e9794d4629151b258ab25785190114d41c3949f94d13b27c77a8610127d1f08091a2144390756c41c23c83a4226c14e18e4189b1d41d50d594199594751025685790a10d1665782094e27c27d0707526cc55b42424e83da1e29c4342bd352425089f16523c1ec4844850d14d730e50db1492142849f5949b1352825344f95d03a9b63a490ac21b66284f90a838b08838db594315730d926c5049090ab68fa2c213e18e2091a22a4c8c516220220c4388f0da23440a7a2c2428234bb0c52146093618a27e11a57ac22c429c8a8db30507564292d084f821cad31c5249b4049e941514c3)))
(br 97
(k 9 17 0x2ec2429791f22a1612dc738ef2ec532964fc28e2998e12629431cb082ed2522aa38af14d0f10f1650e621e8fade21418263aba14a43cbb0578e29ca7a0d909e1b233885146878979761768b8ef0879b21612153f31c31c3bcbb39c9b13914743c60827c5895e9f8519b210222a608b2a3e60447c53a42638b08af162484495511825da0e16e13e2dcbb09e89b2ece706b3bc25e4f4b99762b51f02053d09f4bc9d1b62565245d9823950f0b28cb29287819d0f27443c4f8ef1ce398851b2a5827c6dae2504728d91829f83c83594910121c2155926c294db1d20508d68084293a24a6d8a39d20b65395a14323ea58a596e2fe29cdb16746c2ece94ac0e2c09491b2214528a12029e98ea284f8728a310e27c8ba3e51c1769084858727c14647a1a36d071070812ec8b840a3e7394b07391e2568f90746c9f811a2b4a4a7e8b93d05ba2e9591b13d22e8f847c9f41caf05c56542ca12425cc428d94fc8d84e92b15a26c52cc19211d25085854b365171210753645948516527a508ad89b295070bb13d57c9f94739c1d25696712b52cac92108f5cc295071594f441d3947cc70b2a3e050a1629cc71963941cc63862ac26c83e87314a4549d0a722a57ae216727a9594917322a2154715e2568fb0e2022024e863942215450a30cb23c23d1f14527c14647a2a23e5b8af0958958faa58aca7a514a73050f58c0c527d0710d092ade3bd3923e4fc4350710a21a21a83a2a57814e8691513f1351264fa0e578ef1cc39c8fa961215848a93f23e25685852c7521648453835a3e5682c6518608f2ae9692721b69f88a9d283883a7a638a58398db0a8a5e51a5651c5645452f0a136c588409822da524c741c2044ad352b439418e24c5b8821e54b052a8e31cdb0a51caac86d8ac9ca60ac22ca31c728c090169c608a595d302b08728db32d3d43d3b)
(br 92
(br 167
(k 9 17 0x518519ca2741b4bb14a0b324c9da2a1ee31c9f852d0b0c743d3b0a32cc4eccf16f2ec1ca4984e8a30ef18e678ad97642a921463dcaf58418e309652d250860c8391b28c1ed67087946a5824ce53a446c224a316711b28cbb0a352c39439cb316528a39433d1531c2ec729467490217d39420410a409ca2ba46d6561c52851a2a132395453dc2ec4e8f709d22a0c7454529ee26aa58c561c16651ab618e0bb1ceae9493dd45085085594529d2508579350285152ec4549d15ec38c394a0af6143bd0d2ba204c509d1392bc5d9ca1de0da7289d0af1ce51ab658b0221e13a39c3a450d2b2ec978a327c33d3f0a311b3148a88591b137454629764bca296610b3dc7388f9762bce50be98a4d4a288793a2ec919dea88314a31ca2146398a3bc4591b19e3dc3149d0cf13e5d84398e17613a678c745431c579814d4534e514c5288d81166793a7b87288398a1668a95e07b4d45296d1072148a850ac26387b8bd9ce51b0e0873bc2bccf11e22e5985791b2dc728a308d16e11a5093b0e554cc756c39428d6d4bd21)
(k 9 17 0x10f10f524a892f02a8538e7544bb0f21ce5187398e2bc4291215e02aaa29a90d2ec428b198e83839d5115124ca48af26c3942ec729ce2e621a4586288a8da0a62a23e9374d49f93e26a778369ca578578a347cb112f0478a30f672857a2a16e28cc514a04f14a8b915214890c50852bc45d1508539452936146176428b98c526a578428a531d0713547d210bb0c5107484af0c5102a480d64098e33c594bb1121c408a908e52bc855844ac5d8858ac90e1162928d85d8b2a36509d20a18a640842a561851425b52b286524c73dd810c0a924d49d0ef0ef2925d8a49ee13a9aaa210f19d1d240b0272a8a15e11613a7b89091526a594388b72c47b93f0e54848aae64acaf43411e2bd0d073a1a7b91f28c2dc4487b8a327e24244a2a63833c9f18e5696105b94616e7b85699e1461464484855b5845698e8581463944096e33d511512cc4acc70a318e50828c6390a57456ca515b3949aac20e556cb143c2c426a678f713a4f85b9022c6106508b193f584c741d3b))
(br 87
(br 157
(k 9 15 0x528f725e39c730a52a4302294a94d5210b68f74849f9652143dc9f8b0ac659499a460a12b230a3e90a1664ac7798a2022c4a50454e4169272528e62722723e839b02b2ae233a274538a98b8a9e9ca6a3942840fa80a6a2c427e8092f2562c4a50713942c4c50c510e1627294e54a1e15230a63892a921561cc548998a92c4584c74d5070b994f2c2ac872aca6141f5251322c57112522422561046b0a3143ea42284605412da9c8469412da0c1224389390a14949a89e2a84f92f0aa529351422c4b99ee5044e41d4f758c9783da6a294f725e5dc53836a0e998839674fc58c4e4f727e1d5210c516117d565252da2c2c289facab78e61412c4b689794a272ac89c9ee0ef295212a50d0b12e60d64c8a908906b2a4224db08d1265983598131c18156c6b274410b12ce142c09b22922242a46b2421128687b8e736c5984498e0e6a78738a90891ce6d8b30f733c878a70c131c152588c141d730c120e2c4d9564282242b688d104ad089089274498a99412b4538c084484493a1ed211821c4234a1434112608628ad19e3982993a19e5593e17d504225592da5c4608448e2282568b69422822856908d29cc70398ea0ea638cf14e24cb315515)
(k 9 17 0x24286829234448508da164288be8e22c51510d394162484c511aa68b089d15a234508b14d41c467490a2a13a9e94d0484c745436b0a1260ba1cc8906d2a44e98a18a39565090ae20f712622ac24cc8aa6a2084547316719c3897d0713948505d0509155cc6c8ea0a924c4e836942628509de0ea568114ad042842a42398710f262824c43b0a1ec8a93a0c51c4b105096624c6d88b21a1246389d1d45505885221a116368ef08b28424ca913a62836b0a1e42d5b41ee3a56525e29a0bab285ba4224c3aae6364484ef040565214778b2b4a2285c4454d40e63029c8c0aa22c2b8a6a174c68909355341b64eada2723a8aa2420d959571282544365610a92a29a9ca0b127c08522c598c393e90a9a1cab28c2981073594891212a421c615211d24049d3147d12f22e43c6145cd212024288b85720e16d48473173434c506da1e5cc638549ca47c86aca2a648c4e57318750c2427395316e99a2a2a25245c47118a584d903a8e60e6468399622663a49cae62645cca908d3648aa6a05498a4fd0d21e4d4ef5642c40a358479a1e43587242404a088684382ea3648433cc72a4274478b78e68b89991b6041ecb787a13e1968b88b8f736c908284d931c1c4cf11747c2e6388a14353903a87145c338872ed710bba1e4848d89198e4dc60c4394145c0e68b87b10e588a991741d5b17115234a3957b171202485332d22424ad1b4bca5))
(k 8 16 0x9f90d23c8389f12120e25e22c5493e21c28c404a904f946274b110e879b610736cab09d1ca5389b86c94e27cb30598a743cef107041c93196549ee29621c196549ee29c8b08b09e95239a1e162504d933c43c27a50a1615d285a115d27e838215411c456c6144f55b142878839560f686ac20b61c4a091f142b888691f10b2852131c3a47b9a1045c9f604ef08babaa090f2569e92b46c36ca706713e9ab02286858b2a826381649a98e236779a11764bca09b22745e4e50cf22e54833c4f97622e6387788b9760ce45c3989f0fa13e5d98e508658c711610e1963988b2ec4ea1e19e3bc548c724a45c6ca82b881122c93523e0e6b298e0b24284386591f27c13a47c9f4d44f49596623e26a5098e5d84788799e46c4ad1f13d25626c43a2e2ca36cc72a501514a5)))))))))
(br 121
(br 160
(k 9 16 0x2ec5185ec95a4e27486893976a7848472a4e4cc8d91e1ea17604f0ce5dac652c9fa261621668d88d95213326c22ca90a946c7311b2b446cb710d0b35249a9212eccd33c274558409161025d82ecf523c24d1b45c22646c3b9568b8559b6434608b719c5682a52104d9528a8428d910621c364a49568d8c318225e46cad1cc46cd92ac4d90b0a93144fc9d18213a1522796e08546ccf04f27e5691608f43424247a2a53c2a44acd946ca335c22e28a8d93f21c21a978ee0c3166978a319c28c1fa9e2dc2dc8b89797628c9089fa1a1468d89e16224e9782cc2044e97693a9e09d22d3f2362be5b8be0e549c908909274541522b458a4e8b84bd4b43430c49ca316e8d872a664784fc8d9160810894349b122274549762b45999e7386c8cf08b1b2938730cd1174dc45d2f24212f55c3656344c11e8993d49cbb2661ce19ea28a896e136514bb15744c3354f05bcab364364a916e314d70bb1b235c2ecc549d1b3bc16222441823c338438db2744da4e2ae909534f42ec49cab1555bc49caa92f23d010b1a425844f56f14f55d5b45c15a4fc8f0ee1494fc4ec9d16f49cdb093a2e48c9982a55b4fcab0739522b253d1754c39c1d5172cd1511708bac254d3f12f2a6ab8c183689d1162ccbb242938b19530ef115485571611262c2ad9534fcab44c44ca784da4e12f2cc66a2e15215244d3f5c422692aa629e49d4909fa2649d3514f4ac44d210bb11753c484d72262929391604d976668c51622ae4fd1313d26a315270c553cef46c3149f862aae2363156515912533c49565256b7845c9789aa9ead9652ec4bc554668b7a469f92b0caaaa33454aae0cd4fc4ad1b5942ed35404276a98b31b61dc24c4e8b1132678a793f2ae19ab181c4cd5641dc4d9628ba2a25e3bc1548d9ae4ad33434af)
(br 128
(k 9 19 0x25644c1751b2465986685c48b294938529275643a8428cd55425eb88a5515170af042a7e4bc9ba264ac998a336c33cd102f93a24e274bb089ac2578518d715e4cc2bd3f2ac1762ae57a2e39a6a06923426e4fc49d2f554c48275552364dd951545f5750214d727630c9d0429168d8b686923c55a9a0a715eaaab210a0e65c49d1521ae3349d97d6142c55911415e46ca684593aba97d15528c2d25799a13a47c2aa9395e246518cd10a4ed951551272aa57ab23a82acaf176156458b08e619ea991b26e14e08a578cf2364dd3d08b156ac816caf0af22c22c9d1462a48f29426e518bb0bb54c39c2bd1726e4fc9789395347c9d4d52114727a48c5253b26615e9f88ba6a146958598ab48422e4fc484d71361466691e24e3351f19e15545caf089a8a9a95211e15e4fcd72a65146793336d1502a95514f5cd2f55c9593b0aba2e9a92112f46c1dd33097a2e9f89d94e578b70cd2769b89a8a325e22a9991b16f27626a9f91514929a99851a9e0a4a5e9fa2e2668d95e6b8514bb12314f4d49d92b2bc30c45a9624222c2bca94fce70af05da269a93725e15e44ca913f22a9085799a1594d4909161262bd1b33d0d)
(br 144
(k 9 18 0xa135c549130d71de39c5282ad632362364d9521ce5ca6623605699e99ac66689791b3040ee524438ab1ae6693b196274618e74fc7324e16e2ac5884ea3624c26a9394e2362a68992747c2c69e99e0b314b35d5f16e33c49c8f0e74fd0b0898cf0cf35d1b10b4fd5122c276979150d749c46c49d1521673859a3e23e24eb788fa6e5b9462b223e3b88b8e72e446cb719e23e5648715926c564a50e726e4bc4d51f16345c55d1515715739ca4a3622a6099a25e21c32c8f08b47c77a4e16e4dc4552709a96e4dd1f11f21c47ccf44cbb0ef25e15624e5d85bd2727449c479562744d8830db1cd6f02ec751a4b68a55851704e8c097689aa62261126ba369e849d3d29c1549289fa361ae9e8b6a26678a98978b8a7a1762a49793a5651726a1522a64586d2562ee3b95611210aac92b2e458c22d4d46d1f047d35292b182a68faae1de5b8d744d5113b2363bc4357111b4bc1dd4d1ce1de9a91f2b249d330db1524d42b45645592736d6f08b92736c554a92744fc5cca911236d531662464fc6ba1a1664d4b9454af)
(br 156
(k 9 16 0x47c99a920b32bd352562a69f8519b6162584588ab172728669165d85d91f0d923e47ac61562c24f4bb55c51c5ca9622a398459614fc36c30ca116f2c42aab791f0b8ade9e97d23c2b29eac20e629eb7aa62e4af09e92f2ec549a28b8156779161566b8a308f96e5d851a6e176398938b70ef0ef1b4bb27e1166b8a323c3bc2841b4b13944553522e22e55c7308b972b081715bd3d45c8f8979ae2dc5bd2713f0bb49d6123c3bc55d2725e1626d86ca2e47cab2bc2dc2bd632de1cc9b94b27e67a2612f22ea987783999e2a4518a74dc19c22cd91272c451830c71171244b08d11e430c495614fc44c618f55443bc44c8b1a24bcbb04948754c9389e94f45caf23c2bc25e578a718a2c4b30af2ec2cc8b14614647cd111545cb943c4bc44cc51350a30a35c43bc8797611e35c5b8a75849fa4a4bd4705dae22bcc09611a2678b18d70d72bd3325621e2c412b5ccb126a5785885895e23435c7390f11e48ae20b12bc8988bac65093f4550d)
(k 9 18 0x46c7789e8b744c16e3d53d12b28d1f09791e2365b89aa8a87813a89a6a3d4cf0a98ef13b22c21e3a9ca61440a4a5345140e22e82e92220452a7ab883bc4dd171ca9e923266c0824e4dce528a9e98214a5c53513708f49c8589f85152549c9aa2e19e102538af0910752048f43d61047a1e4d49184bd13246778a7827e89a6a77a362361de2ed355141ae3bca7a36958878af25648c4d51339439c979370af26e29c739ca35c48c6255325e7782451328a9f92b0f511b33451c6ba2619aac89d4d4b2a4aa89b207a8e619a448b0aca3451b11b15e1de668bb54429e66a3e23e858858ef15e47d2b05951b5848591f49c11ab896145c3d42acd908f156578c51761450b31a27aa5e2e2a78af19e35c49d632246054f5345a472a8e15e35c2cccd24e9a872aca8d830d1b0d149c2cccd47c2840e54bd2711e1768b85da3e5388b9ae33d0b0a705d96629d2f13749c579610e51662ed45127057a5e4793726a8b8578e61633342cc619ea2a6a296546d0f4f43345f41ea1769e8cd43c29c67a3631571061ae28f92217219ab88a915e565170a70c52a45d8a109eae26695920429c8d846cd91172ec9d9330d717628d0b23c45d3f13f2665789f99e22e778a39590489ea9e86ca4e22ea28db29687ac21ea14725e5957743c8d897a8a33446cd75452514b066a8e19aa99351534ec335455c40cf205450bb54c55ab214e4fc29d1f11f55c23ce715949cb305c95e35d2b12b05d159334c114211b1029e857a56b882a55919a9aa2e0912aca889991e19ea98c136d150cd12f4ec17622a2bc8921633c28d4f4d48bb0217619e669332761466b8284bb53c5cc46d4f2bd710979ca5148a98228e3bc8791719e594494a2a364d56143549)))))
(br 139
(br 160
(br 85
(k 9 17 0x364d70ee15b2e67b8898931ee5b839861a366b9034bc16e4546b9d61ae3ad2720622c28e6b9152169f8be1b208935c8591622a214eb0f520e1ca46c898cd24cbb0cd09388745472a7a1b6528b795b2e622aa49d615d0b349d3d25e7a8ba8f544cf723c2029f84f45f05f224569b228e818f510a6383b87b91e36421ca490a1ee9d8339ea1492ec75a5e25e8188193f28e83851d0332c9f0cb25e13a2a43dc899b22ec8194a2ae44c819491f41ee1ee19ca910731ca52069d85d89c9153dc8d8818a5514910b19760914d4f70a531cf507a98e44c9b08d952274d708b12f1ea11e9e9ee27a5d90314510358d1b334cf056cc515751c31446d3d24ceb0d736418aa38d949c292618ab96344c4997615744c4f4478529122e6584a490a25e3b9d616155d4508f1b2939ee7784843aab65d44284e889122928979ea196224d908d8e232c479620ab8f515758c7d11246d5b1251b24797615b24c5bd232266281cd5710a6188f5ec2de6199622449d132a648c3949309d125224494a918a214668a5484246c08d724e8da7a035aae898448e625e48c4851324e3b8899961d2478448f524cf705bd754fc1eeb1a362de2945da4e11e2285d845a4e628a690a13f32c978b74d5010359361223886590e10a2647705710e54c1cc770be1ac1cd630bb40c8906d08530c8f0a495236c244d124d1507516f19e14a60434a7a1281d4c12561ac3b9ee1821827293510aad860a2a0d919c19e33a7630cc989d8c341c6591b1cc1869e891a2a49cf520caf)
(br 99
(k 9 17 0x56c39d0109b42c6c95a2a43d4808d92cc3a87d0a521c264850529b24048b0f72344049b2cc4489d06b0872743e88316610a1ac3e9b25484c89d1365b8be0a90e516e4da9e2781129d8f53dc2dc4d8ad1768a84d88997630d0b0d71ce28681a0211252c7b9b24f88a810c3593a56d3b13d0b62cc2b4528b32150b03ad154ec528b33dc1d410cad93a1ac2cd0b0cd3dce711313a19a4d97611519a5484ea4a30c6085d8f72cd490891150a51ad0b0a54f45d8f73d42cc184419521525d8ad112304d90e70e706952474a4e15955d230ad3650123c56c6c88b0ab96660441a8a39c4f455c66a8a4d8418bb44ca484fa062262cc27a4799a27c458b74ec49423c3395a27c494a50ad11327d353d4cf04e8d70e2304274890ae9e835d3d60c10e6cab606b1a46b92729e3022e84d9ea0e266826c69044a763585684488526c48c9d1d52115711e1acdb09b0db090a064d8832255945455415c93b0629e8a8348db1aeb789bab62364546b14316e0d6aba6a8083e83e8219b6a1867ca7a862a48308710a20cb308b2dc20d1b12123cf70349360ce5995b0890e22145b93922c81881846ab61a48333caf)
(br 71
(k 9 17 0x2cc7aa960869626689d8cd2a4cf13d1ea44ccb08593d202549ae21633cb706ca2609e19cf502a52544ca789128a22641c9b0b13d5570e52c627a7a9455bc2c64d8a49826697629e4fc0bb58d5321a1769ba2a4f413f48d1540453c35891434588a4aa6485151594f456d611532c26c88a92f405571210d224424436c91912059484930cb1d42ea2a2b2334a7890a7a3d4bb0913643643a4394714f4689152c42b28a8c31554bd015bcaf09e8bb3d43d42ed454bc3353b09796619e5494a28a4ed391452ae3d51315514a908908529d2394484729754bc3a4729614e47a87aa2a579ee1074941ca97824ab795355c919762de4bc9d1534dc13c2ecaf06924a13a7285494a3356f4840e94956f52d3d08703593a2bd3d09d4841d4448ba13a588cd4542923a4528814847a857a2a2aa9c84f56f48cb088aa8a7b9d612529ea2852945145554a4a0228a2927ba2a4f428a32d1314530d0b058d550338af4ed3d13613aa498629e3069e9630b12b4830c313d2bc7bae61622ec4f4979ee18242d3b07ba2ab19452cc5d4a39151ee0f529a9e95d304b6854a020d26a41a4b71ee3d4304cd554a2a46b7817680ab205da02548f51028982dc5d8d23d4728a51ae9e8898bb42c5541a59d1ea16ea28c13dc304e95852714b2424bc2bc5d8b711517624c579364f45699a2c6334c30d925e2b6a58f751432c7b866aea2946b9451ca0cd48d1553c4545248a92f5bc4855b0f72c4928658f715329e498a99ce55c24d2f12312630caf4f4eb0668af0893dc688b145432c618978692bc6ba023122de394aa9225dc1a455d55654655750af16630ccd1612ba3dca50a55a53d49d1b)
(br 134
(k 7 13 0x4bc2ae4bc773bc1dc6596e5d81c453d1b334cf1ae0b753c314ef0b74bd4b0659164542956f27c0cf3348b1862266b89f4fc2644bc77019e7394a5da8a16665865a7627c5b84ea267b8629810cd0d65d86289d94f55d6f12f12f18aab8aba6a80897897a9e7b8678b7aae202adad22ae0eead8f72de41c33ac619a35c9784bd5553d1b2864ec4995f2e658cb789da5e25ec19ee1eec6a720b11122b6418934ec6b94f0773344d4f7454af)
(br 141
(k 8 14 0x2a4569ae15a618458d709130c5490e0cb53c3ac17c4da9e4987ba5e5b8204b118a364ef05ba9e3bcbb0659d621c10e77849a5e7b85b8bb09e9ee778ce5987b82648b14526c5b99a1366b8514cd24ccf0b312312326c2ed0349c2ec678e607326c2c258ccf22cd71271ee56cc088720c4983456330c1552567bb020ef24c598835bc1ac438f74540be7b952758ea26c4284da2a2aa458454571741745d8b321c418932c203aaea9e8f717122a2a5552444f4678f72025286043316620cc553caf)
(br 57
(k 8 19 0x26c2f8c31762aa2b63dd3524a4f4af13527c06720e91858a4a0ea4ed2125e2e66b9632bc27ceb0852ed6f04d53d58442858d6117613aab93f4942b4f522a40836c448771a4549964bc4ec97836caf35c4891333c2bca50a924c2bc9b0579066183393e19e27c9797630435c8084d4af33c8595a4eafa09b2ec7b8ef055d3d22a56caf1de1de4f8c317133cbd90350c2bc292678eb1de21d57186158d70909eebf830d6f1362066789e9ae4fc75a0ea982ed5b27a40433d15065a2a196ada062b6758ad9012169f8b1883a463ad6f4dc2b45988095b24a678ab880a7e1324acf75fc40c7588997655c40467a962ae6d86c891976304f719c24c6788997642c7ba5e19e36c898f732d45)
(k 9 18 0xad9d6598679130cb2bca18339665d844d7b22c4bc19c8a93e22a56caf40c0ce598679b29f83dccb11626c1272ec21cc339c7ba5e0a924c51c773ac898c317c0ee65a4e2ec4596e0439522f9ae11621c5889b1869f8524bb0bb40c1d293887176296a2849c9fa022ec85a2615a619961865b8359ae28a1622ed6f3ac49c898b73dc9f03b81a49b48c6d85d996218a18d60ae2ec6585d89b4544546b08756d030818ee10e3589f040c5521c40cab8d65d8359b61431ac9b0cc13e3587511a17c404ad8fa6183584693626a3e9262b610c0d65da2610e618618ada468a85692612621ca916c30c6b95b2063a456816487186234498ce4195e04495ec096d0ad1a43e8910458932a4a5053d152bc9b0b090653cf70f744c2c427d1340c44cbb1131362ec7ba8a6793a20e1ee13e55c27c5b1162ecb727e1762b6429070a94fc3dd5704d96e2b5151ae15a8195e162206898e928a3dccf2755309f0ad30c364b309d27e1ae628598b136419a678d742c9385854b1de9e9161ce09e9367789d30c49c30d6328a4f81dcef44c3bccd0a78ef55c5489d13e5b858ccd33cbb0bb09b1867387a85999a6789a94f27e49d470a919e6b88a88a8ce4fa061362cc394bb15b27451cb1022c53c9d1a47a8cd2dc2dc7790e39c6b8b7a5e9e85ba2a7584387d0eb0b75849d14b24e274910690fab7855cb7122a98cd12313d584589ea1663346086689d2dd453dc81)))))))
(br 128
(br 154
(k 8 14 0x36419cbb09f8ad514578578a29ae45852820ca533c618d715e6c8898f71864dcbb1cc4fc1f4528ce3641b44c8658fa2429783b8a92945b95e21627c8b2ac0d65d8a59ae2645b85298117689822d2730693a4e6583caae24e5b8aa0aac08899521b61b62a89945407355d3b2c644c6b2bc20c49c672ea52cb198611a15e4f83b97628435c509161864c8a93650d0e716e14f5f4af14530c5f4a494f1862929394505599630c5b9ae8a82ecaf0af30c6d8579eeb08578b715a49d2b06914a2c661819d3b40c97861a8a1961863390349c1125793d25e10e8789f35ca727449c6b91318608b0e6528bb8e72bc1ccc355c226458c327c0af106389420c320cad0712942c25691215e15a859161062064f932a186895913e2b428656ca51a214ab0a8a15ea781f42bc8936c418c327a6b8c490b186898ce11347cab92711515b49caf2dcc7)
(k 9 20 0xee6083048929c234af0a727446c9b89d2c44dcb70890891361866091e15e50846c6190324e57aaa0af23c304a727423c4dca113a14eaa98e14f23c4d99a112554508ba25e2aa9b96e2da568ea26e564224cd61427e55d4d02bc4f5644e8a955457cac8aca764bc4bd4d5b4851750a92de56466a7e19650cab88f236a697d0c752c27eaca4e0a923c196c293a5653b1594bc116be8af11e46c56a6e528a68b09162145d84e81dc9d534af0ab54c2155926e46cc50a919930a4689d0afae25b4b48a91690e72a5a971427454b4219a569950af05d8ba23d212b226e4bc93b322a45bccaa422a4cca7e5a48794b1215d48d9452560e75149da5eb894a2e2aa84c855822c558bb484a4a9a32a5349d0452b432aab95230aac8d20228ab625852926684d84f2aea2846d2128a2b246d851525290a14d1890732bc4589093ab68aeb42ba8cd0d72aab882ae908909824ec428cd624cc8aaae2ca85c4aba42226cc94a33214eaaab23aa7a0cd49c077126b988929ebaa5e13653d3712f01ccaf5d47505da5e629431134dc30d2b055c9d2946c8c14ed4d0b71812b24685391204d95ea48eaaa84bc6c8cd5649d8619812c2958a68a694ad089b8aba4e1ee95b2a09b50c97825e5d94a31c66aae32c176979b225e8d866a920ee4ac66a76b8a8a8688d85786d9ae30266a6e49c6055d0335375552109daaa13b09d5b46923654c234cd13b6053d0cd4fc2c6604690c0ade54d3b09d98635c2a46188710693855932b6846889335496242d233545055d2724656c5753b2a646d3d2564fca3969625950c113b55446c669211ae0d75bd3b4f44ed4928a0c719a2ae878f75145791b16e5742bd3d4ad7113b13b15718e50caf4841932bc7ba7a21a31c55a7e13e4353b48c434a78869322ec434a710d28a4d85d93e0da5585788531d2756515))
(br 116
(k 9 17 0x52829cc715e3344891205558589081122ac9710a508f9ca5549dae21d69a88527e488e52de102638399812bc102b899a0ab2048524eac8c109d0693149a8a510a1d614e939350692944292215e214628a56045cc9d98127e55d595853d062981142334b0a7a214609752aaa489e850a924d4304a3860a7a182448cf18aac85893d07310f4f55921627462ae29284ed71127286ac93709dab22b23ac4e8cd25651d712aa92818240b421235658109289295eac91b13ab8a7a19a5644885c9629a830cb6902132668b9181182ac8368538eb13e2e2578ba2349b84693a3125c84e85d3049109d28420535525150a71ee22a5f4d08c515524aa494d2ba488ac8f711530a11a7294d2bc489620c528ebeac222a9a8478588244a523c23d152c2578588910af3dcab0ab3943dc5589e91e4585591508f24aa999a11514e5098e16262ae29c84493508513f24a668ada6a15e5299e11f58c938448af23e9d94e2b62948f8e524a5549d0528b922c7293519a858154890c22aa524978a4a4e4e813a584614ec9f9430cb09d2dd270894e4e504494a342b689db2a2faae8224af172aa90a18e14a56a6a7b82953b08914a1ca4e9d60e6ca8b68a549caa83ad7149431c57a6a0894942bca51161b44099a11b334854f418e4685789d604b684086d334334aa99a4688910a3044e95d5f41d6b88af19a49dad060ae22b5a104eaaa5c82ea3348f54caeb2a0c71820771a4af04e8d293a7a27aa485799a2929fb121561120e65698e2e5354541f45288104f8ab0c22dc9d0eb2042dc57972a688531521)
(br 144
(br 138
(k 8 19 0x53da94fc2bd3b2da52ca784eb02335a9075823da91d42e8d2334a14f431c55a7227e0af23ca4861a7e2056f05518211a304730a791a204a90a915e2ac8531d5904295e3345b82bc8531cb91731591432bd392962e29d89da924fc272508cd4f55303486d0ba2043aab229254d3b15a27452d3d68454ca5858d25564b48a98acade9d85d53d5759505593f2ae19aafa7a2b6ac823d594e4a582b62153d2c60eeac95e08f2bc734ec2146685791a0ba33442952a483dd6f20423c2a88513b3dc3dd3d0732766084ed572b2112ad95e638352a497156cb189eabe27aab94b16d5a49d0eb19a4943ad492da564292478d108f4f4aba7627a9faa6c493712727e057aaa4684953b2242a657a8627e548215432765cab2276ae8c0875b324ecd49694dc0ee508d10af2243acf70aa91eb1a72be8be8b70c09969b82bc831866395919a08315e27c5589d1694dda92b431c5d99d2e535)
(br 83
(k 8 13 0x27652c9f95d27215f6a53d01a53d16f4ec75292ba8cd125292584550c324e7289293f0a52867b87ba5e14a494524f71ca9d8668a192f49cbb04f86399e5253b2aa1ee9784ed612929fa16be89f9390c74f435ca5046d3d35caf0f72fa18aae857a7a14a2b657ade9d88593d13d284cd5c447c3dc8f8aba7a9d89d96e27a6b85b8af1ee938528af18635ccb4d4186558858b09ee5bd2719a2bc2aa494728a55bc6356123c56c8fa6e0668ba1cc891826385b8b12e559)
(br 171
(k 8 16 0x50cef29e3022946244699a2765c99e15e2ed2f14330c5c4c511b2c433c31c2e256ccf24a57a762a69cade09317246d4f0a99612bca78b09852953b09ca9eb785bd5929a53c9f95544cf716f15915e498c32b2b784594d2ac23d8908931cb8a722b2a48d3a7e3169a95347c4fc4fd5929e52ca487b824c679eeb08ba84eac263a7611e5d9270c34bc49c5b8c31729aa160752ac6395310213a3958918a2140a1624d09ca06193aa68af8ea4ec92b52348ba85d472a26a6b0230224e6a5896542aaa699a15e19a93a6a15a15630c224c72a646d4d2953d)
(k 9 18 0x1864e88f18e0ea5d8938c795e24a739732065285891f08f3dc7d0bb07ba4eb9b2a24e654b70554f723e12f6a54d1274f4693045842e647c81b2a448ca8fa5245090a2aa524b0935042a9a4797225e18a93867a6a24e3dc2b6be95e13b564b70890892b45da6a5c93d0ad91f2bd371631ae8d89e91f09b08b294cf0cf10a5d82948913e5242253b26a7b98e2aa09d1a56126a1129e852c9e94f1255244f5551a49ab520862bc858f71352ec23cc71f41641a5611422144494a1372bc6385da3611e4999a15e214b90e5830284751074f4a51372c4548c50870a520c459561522843a90206147c4bc8398a27e8585c9ee1071d42acc50e424c5350727441c2ed0b1eea1833ca54f4851852ea5545d8e50a51d43dc4d857b0a2ec9b87799e4e852852942344aa8752c40e51a49d0ba1e43687510a9e91e0872bc818628ab584398398578610e62ec5cc855bc42d610771cac493a2163dc67afa09d394284a523c2c53732c2e2528751625d41d55513a56ada13624c8191b0ab22c214a905793620cc704dc751ca11b2bc81a6aad9760b756c56cab2e2116a698a0da1ca1b4284c7976478ea26c2ec9311a2b4494cf195214690b712523c2b53510a6683a8bb1962156d0534cb5b4c54f420c0ae578c723c31cc30af1864fc2bd2f54c2ed3704491e2d25697212523cab0c315e2ec459031024dccb47c16e458ab09b13e638bb25e1969a867a7e8582ecb90aca4624c5c84994f2dc398cb23657857c2dd732364984995618c4fc9d95b20c5848da461ca53c5685b92f55462aa675853c1ca34a7a55453d4d23c5549e96e16e9a93f0c74ec214858ab32d133dc4f))))
(br 156
(br 104
(k 7 13 0x2c5470478b73953d0224e514252448a7a4d4e51725b49e881ab224440c8515927aa2a8e0a10ea7284bd3d2149a95e5d89a89e98e2aab78555594dc2c4ab046a7aa2a3e13e63415aa2a7a08d514550ea27a0ea49a5e1124f4e50bb10d2bc5c9621122c4979454d4f7057a763ac2a64784895643463ae22763ac61ada2ce3aca58f75f410abe8b12e42a4bea8a4d515)
(k 9 16 0xa28551ad3128a81b6868f74557d0a9294564c50aaa923154d0a490d454434d94d422a4346293226a5581cc7528a21a3383a8672ac62a9209b1cc5250d17453ca299624a47866432cf75148a9251455bc3944549ea8a13d2ed2523c4acb684bca54f44f5250bb30c4ac9f1361165695628a29e72895a2a11f23c729434f44f44eca2a2a9298e22a25e22ab98b9a4a2e6b688aa9e3b85788a9ee14ab7a561152bca3936868e2b8824ab98e52929e89e9b20d96b4295530c71b2394c351c28a494bb18a2da6786c8a9a7a4886747115360d475641852449f1535c46044fb5a7b8938b184684493e898911131d6a58a5986186ac8db1eea3afa0e20cf44c6d8f751c3dcd90d930d355842fa2faa298551c4aca49853dc44d4d07294d1566c8c547c2a6729894f44ad7d26ea291f0e54949e8629ee24ea3afa19a9293d0eaa48978434a524e2e4f719a4f55d062a9223e7290d535a114506d605150890af4548f8a29ee9a82863653527c2964384d4d9342898db1353dc3dc9a8899b2d6a8e5bc9eac226a4943a853d4525e9e83dd45454394394d90a51d430c3ad5345419a8aa4a4783351509d95e2cc5d86285d5146691316e7b85da8e8685791313d6244f5530a921c6d84799a1891a4f708f2264f87b96f0e54f42ecc54bcab1250529ca9e8528bb1d41ca9e94e27e0cd234418419d67b8870ea8a8335350ea454729b263ae25082ec66aba3945747114d2ba5b4a10558a79134dc86a9ac08528529ca1b407116e72a9ac083e872a9a295a115a5c81d4ae8a505daba92886a2a388478f761426e52886a4a314890b90ba728628a9b4a0af47d250b9394435156c42e4c28549151c486b02ac838822cb72e41c50d15a9a8458cb092ade3948f08b07d2bc4548f4341741cc4794a1474948a99a2dc56aa619d25624a669561ee24a5589291ea98928a79ee4ac5651543445447a7a21a21a8a8e55b4715c4b1))
(br 164
(br 138
(k 8 15 0x8d93a2444ad450f7145174f50b33344f51f0a2a7a9d98228a244510c227a4ec11e244a2a7a608609b627a438174f51e42342e99a4083dd3b0558ba9587b89f49c077244af17631c753442049e80c34f56f49c49c811a1514c1075495591421564dca28b911b06586759c2455921c274689b615e7b86199ac0a6a0671a755c2accb14f4353511e0598933ac61a3e186a990d4ec9f8af9a909fa7aa296308136cb984d8c3a7aac82ec5d3340cd24454902102468c113e7aa4a19a19a7a8ad9534f46894f46c53c264264579ee10f514c129eab8a786695e8d89f4ad71)
(k 9 19 0x4f8af18621c2a83dc6d94b274911591ee408274f728449c40d1f0d16ac58459cd1296ad85d8939b6a3849c9d3dc670d1015927274910c315634449cd911f2bc3dcbb19c750c089d1a22e4671564485c4a293a1841dc6c9222841b64eb022249901664ac8d306a287523653462ac20ab55cba9692361eac48a99a5514614a2b42c089b8515275845849156428a878f71d69792b0d746c668750468cd4bcf50c5176335852043d41262de599ea9798509d314910245751d4b498119a106a298528571157157244a5860d272ea186ab830cc1ac25d84894252c6711b13a06a488af0ab2ae156244578c3274676043028d8c7265350578993dc3dcb89522ac678bb03a8579222a44e85d62575031cf73d45d92734aa695915b61462423430c9d114b8a8a161624a58a5ae2614b4855b029a9a20915c46242cc8119918eae9272965cc4bc4cadec48ea102b083a839a5eb882ea9a2a41d4cd1ad34a664d08da7a9853053d0cdafa1b24f54b1b63344f426c2453d33c55d0b0a29ae1b6b19591a13d42a6a29594f5a708131a25e4e93e16f14546d3d0f536c4f55932d710c31893d42a67a85985d49c9d92211b5d57108db1231246a8a2b64f4a989f08f42d4b16f28a27a55ca9b0e5d4315631752c6a5ab210f56457865a8e19630ca99590bb5c423c77b069e90e0b31869e88593a2bca39b6b08468398ea1b215e08f564448c729c751e4be89d08593a2bcdb19a60a4a26e5c42444e98218953c4d8668b093a2295905d224d0a8a276584aa8ea2fa604b88b8a9e0db2b293ac232c5c49931433426c839421b6b0815eb0922ac8c14943dc15ea7ae214719d614d50d))
(k 7 14 0xa286a47720e869371560ea478468ab0869162e89e91e02bc8b4dccb104b11020fa1ca4c982226304668a515e0af4f48692526a48844c57a4a535a122455caea7a214ba94513d45413e46a6a6758114f27a132234f514545453cce8639ea4f5355c4514c10489822bd251c451418a40a4e3944dc9e8618810cb15e548bb60c5149d93d2cd2513b113186a294d43424455832ca713e2bc8d06195652a6a24a29c4f88130561)))))))
(br 115
(br 160
(br 141
(k 8 14 0x4fc339362dc5185686793618e22c8f0a92dc51819c9b10d28c5b9aeb183dcc71ec4dac61ae4583d95224caf0c70814f440cd72562b4c30f724617660c23d5f2a426d0318620631ca30ef50c4f4a489e9ca4fc51ade93839465a7a5d4b284da1a2424f415a778a94cc4fcd95550904d88b17c27a728729ee478478b72be18a4395225697854935256152429152bc4ac335151154f4c73ac33c24cad0cd24a4d94b14b25e958f709d15a74a8a439430c14f49587d0cd11e28c3dcaf58c49c91077a4e4d84f495a4e5289390d2424fc729860e530c4d8a315215a6385495e7582748f15e6b8518bb0af1de9e8d94244ac778ad51483)
(br 138
(k 9 14 0x1122ccc71062423dc4e8669460c128c17428c752cc4ea9213a2467b8c131cb795f10e4dca309d31c3d4f736c0cd58ca31ee8691e0670cd31c7b90d15919a9091ea78488489121764cc31d270fc0a94eca30e66b85883f1227582c4eb0b1274398911ae318909361272ec4d8f50a61ac8708706b26c489324f89384e98e24e7b86b8990c73d43dc93a7621c9f059ae627a9d866a6e1d6838639eaaf8598499ea0ee549074fc1d46387548ceb10e2cc7a82cd8349c0c620d2719aaf85986698e4c93b53c5f1532ae53c439233ac2a243a9e112668f54dc21d3f06390e9385489f12299827c8916621449cc715a1122e89d21a4c82b49ba060f54dc6683352353cc71664fc26d2716216623d331d409f5bc9d1522cc12136cad94f5bcbe86dae247841d4911e11e54aa613a27a26e909032244f4ad15253cc704789153c4e43d8db224419074353b2bc3dc638bb0f50c753c9f9372bc2663d8578b120c599454ec53c66a062064843353335ccf)
(k 9 21 0x31c9d94523c31c9f19a296b78a594613e5da4a18e67895a6a4fc334958928cf2bc4acc712b2ec2bd2f14b2765182bd4f28a25e529ee8693313b1d630c57a0224a4044052f40c2764dc4f4eb0eb54c40d5913b4342bc9fade9290b266839091491ca29247831c8f4f460d4f2564d49f85746c98e13a6d8ef09d25e364e54244d54514909b4ac28cc728a4d501206938928a50b10495032aa5889d10a44aa2084aaa3a8851ca4d4529760aa91e524770a5224958152319d635c2bc478ea33d074cc5445d90d09f4ccc508316623c6285303aa1221a529491dc4492b3dc23c998a31762bc6794f0b314a3950918e9e85483a9361ca848cf27612722cd713b18e1d4a542d210db2564d432a60c67a6e3350b07a9ee4fc618eb15e53d530c319e4cc3350b4844f44fccd31c49466a8a28e19a678a29b22ec176a28cf15e4e86c8578c1a5e534bb0af4cca3a6e14656ca389d0cf2ecc740c26e13a26caf0e68196f0af13e33c9f98e23d010ad16d09d3944114a3d4104204751263642bc9d554274274e51322b42aa4e89915a3a872aca514594f514a2c8498bb18e0b31dc7a8a93dc678e22ba25e9f9531b680a1221231c548bb2b2176a794508f334202202588ea27e484c50a3264af0432b69d8588588a915e2244799a484cf43523)))
(br 154
(k 9 18 0x24442ca504895e2cc548e251d370cd47c2053d11541c4553311f42c8692b0ef0a147c578cf46c51c8f93321a42c958618bc95e8a92225628a8f86592b0a14f47aa3629e46d0d5c5491620674540e6c092554ca2833d232e408ab2e3653b19ec08aaab651d0d1030588a14341eea7a8a5643dc869228a91f5c5390c70a13345286694546c4dc8d8b92c4146588b956454cb891b03354529eb8a2a489d22a619e17295a164bc4dc40c9d9721464089d21691856ca292f2e51f0bb15e0e6668a30af19a9b84f8db2751505d8af0930f6538a316e668c31030b73bcd71d63d51b54441c2748397262c40c758ac97627440c41c872761031eccf24c3d8cf1763945b9125caa2172858f727a0b741c4ed0b54c3dc7588b1524dd1f0c5a3e33c7b98e13b24e15ea798e33413aa8857ac653c938579d61526ba6e27a2dd530af565151630a70ef58c29ccf1869e8518d74cc4cc4993d3ac2bcf716347d1b4842cc224a314229c6b81ad212bc2be5489b84ec5526e8a92727c9f890a5e0694546d8448ad2468195e25649d4508714529461a3e4e8274eb54c13e35c13a9d95e30d150458f632c2994f052a6e5193d4841c5530a542c730bc8a314a5252711512324e4f91f10316e0f654a42758758a55641d68f8a55142bc8f87d14a28c28c5690e6198e1862ae4fc8914a4bc27c3b8ac91293857a9e27630c529274ac15e6d8939464bcd743501)
(br 133
(k 9 15 0x125185424809512424aca38a48749090a2a92609434948a8959432924fc4fd2721290abe21252452480a4e604a88a4a5645414a2e49291215f5752b2da286a8a429d89924a4fd090591caa88a9b06246808c1a922a6494cf14b2922a69fa421534f42a692a8a4348a93f0c727e27aa594929e35d2105daa695abe1534f4848b394f0a55b4ba8a9a7a5252122a0c722c31ca3494434908868a32dc28c9098e162598aaa0293a76c48a28a4a4a4f407d3d54914527a494a119ed08e910960445492aa22924f4958a521280aca2a236460842a024349388f49424eb7a8a50c49d3329e47c53c3051f4f58314f4845148a8729492a2928a4a3e43427ec393318290abe1ca28a8493327e5248693d05197254c63a42454484a493f49d3b0a49b228a434bb1521721766689d88f22d21044915484c733d5907a8d72768a8998bb19a19a28d0949486854d3325629e3353b1534f431c478a326c304459ae90850c9b27e2b41366399a27e5149e99e19e24284a9e27e7aa4624a4f43d54547d71)
(br 145
(k 9 19 0xa9063942514e54e48d89f8978f751457472a7260460a1224a869151394f47489d854a7a808b78438cd54cb19512ae20233ca8a9e4ac9793f1534e5210589451ea5453914512f28a849ca40460440c5192f404488bc9628688da7a13f404448cf1eeb78b7a024788493a202a98b91014342de8698a0c71a4839090cf435c91872128d8b381d5095b4a78eb24e978808a7a668184048f13a31c9e95508946cc14854d1150e51b6276a894515231d3921a27224aa887a95129ea28b6925434388728a8a9ac0a12109544810819272769c8a89d246c2769ca2a4f48696230412f27e84981434a893d40565029ebaa02614b695d1332deaa8b78a54f429e9e8cf2764fcc74849289da72272a284ad5713d1535449d059aa62b8998b316f36c54d3923c13a4e473514142908e91ea514811390af53ca393f13933453d3b0f7514c745404ed6f17658d4d2baa7a0230c6694543416327e90a7a4348a92528a103514e91ea8d829e868a94bc9f8f707ba8aae87baa20af434db0274f7176a28a3554668a393f23e4cc334cf0519764ea4a29a30a5d44fd554045555d2a29085b4a29532b6494710711b64786d9229ca12b8841cc28ae97254cb10839724dd5118e5c43bc33c83857a023988390220226e5291e0a52245d98e29a40c6797290848a8a47c1629c872a0e3643bc67aa23048fa4a067a4a26951151514166a28a51ca6c8c6a4214a80a1220e9e827a9fa8a29e90836d570f7166478b754c4ec9e9390712a46088908d102c089ea0227e9098e8a808d36571534534b10aaa9a29457a020af4545394d126202588bb0a931521115264404404b7a42314cf24a0cd5c54543559)
(br 163
(k 8 17 0x8f97254d074e4395331254bc5252b28a24a9e927127050a921cac08a48cb5c53d2a25151b2022ca0a54f4284e52e2544a693f0729161265d93f18ea2a3e4cc31c9f8ef2364e472a4e0c75c44f8ac97118e608b8a7e1333bd5104f9421165385dae2728db4950909d875524aa8a4a9a5a43dd0949ca29370a11970cd5cd2712253411692ab29c824a5347528a50a5e5c5a1145404514534c34ac33c49d4946d0d0b895240c868dd8a8a7619a608af88d93d256608b7a76c486095318e2455908f2364fc31d1f13e435715240812a5492a26782b26697131c6182fa0627c4fc6da4e74827c61a4e25627ceb27e1d69d91f26e4cc2929393f27a4dcd740428c23d371711466390d4e515)
(br 151
(k 8 14 0x15911b3a41763bc1469e9ca8f8728ef46c538ef1713957b1511745743bd710a32042753f1ccb28db495090a914249c1469398219a8f9510e520692a924040e547ca897142423d072569c81b24e475165494a2a122123157105a5a92da3a94513b5c5492b21ee1ca6c9252c45a49d8af1450bb595272b213651555404494cf434574928928e55248083ad255444cc8f202af8478891029d8b6aa62be5c828a1a14a494428cd17667ab22be4cc26e43a02aa813a998849275bc751334ec1469d9093dc2942bd2533c3947b87b97633c870aa8ea2949da02be853c7315323c3dc294a318a4050d08190d29eaa93a46d710399551ee15e479b621a2aa434551dc14652966142578869466d89d1360bb2064e90d1dc54c5550d2cc2cca51d45545bd012364285d8b921a1725791b3143528d9330892362945c9ee544e553521)
(k 9 17 0x9e8e557d3d20e2c5a12922ca8189f8564d9424c10cd5c5252a240449c19a18a22527524494b10f74244e559684112a4a02604b8a1a029d7113a848e92921629ca4a2b254d0320299827e515014352b13d12533c3dc7509ea9a30ab493a08f4f45c97d2b25384482ea3a83aa9a29a629592bc548b90b694d1a4b895d08928ca53dd0d0a11ca2755115f26614e4f94f19e818a984ea1a23c9b97d0ea2e211e13aa9a9a5f49b95909d1520f657a1a52a029081ec31c604a88a74f56f08b13d31ca88f751429d3f07b98e478a29721ee166638b914690851a6e18e13c6189154d090a514d1864e9452a680a3e1322742cc27c8354c5448084fa4215b40427d2127a4eb2a15109d4859528a4789c99509d484c71214343ac7b89f8db5bc4785198e15223c63a7215e28d0d16f15e3352111f24a15a4ac7ab260a63ad7f12b55c20cb754c8d1392560b3524524c70cd48486ade2924349090221a31c9d08107aade24a484af2024795716ea98ea0619020813345b50d2844ad450813d54930208f2c4638a130218e3dd454e40ee478734044ac9baa2b28638912021cca8824e54a9236cb891e09f23c598478c308f1cc7716f2be09f59d490c1574c74845bc1b62cc8f0b3152638a752430c669d2544810274678a72a5491035449ca8a0b748447857b061754856f12133c5c55b05b9ee8faa60cd08f2bd2108d4e50d62443463895aaa2a649cd91d2574a2895ad21395c460a4a30a33433da92da5a521057a565d4ad8a35457d13f0eb2cc5490314f0911024854912727c6d91e28a4fc939215f45c4225210893045498e16214f2bc4490318e15e51a4226411257a4e1326189143415723d3313e0e62a48695e31c112a7a4247d5356515)))))))
(br 133
(br 103
(k 9 17 0x3a42a54114f4842a55710715244d3b1ea09d204aea92092952408ad4240862751524a48815a4da4220c484ab55c14c979663b86d8a89372cc850b33d4cd0a9966524869b224a1252a48f16e4d55306ba42a18b326eab890833433485484484a955c55d371ea3641dd354fc26a5992309da7e53d5347c8b04cc538689564e83c966135364911cc52c292425330d7454425251094bc732a46704f9960732a49b099936524db1a21a25b836c9aa9647ca191612f36419654a12212204cd17259a1e16627ca484bca296622a3d88b13e8790d021a9d8d108132c7aa66365410d95643355144c3d46c844c7aa6a1b2a0ab2544365090f54f523055a761562a4d72121965285289d09d35d5705994a2768990a0a1a765289da1245949172909ee09127c2945487a93e3988993a1ea558b90772ae30e2cd371233dd530458428812e55708f21265a42089a6aa888f9ea1228492122a1621568992f504d112114532c26cd94342047a8f7524bb1090cd3648f8564d92029a93b14527e4ec9aa2623e9e9491711414d4a4a2a19a296a4866a8226e849132e29282cd3b13b4fca09430cd27e0b34fc918ee47c50d3b55c2e549484c7)
(br 107
(k 8 15 0xb754c5314720c8984cd331526daae1b69b8e64793508b22aa792b13526e055a6e2bea7a663996f27c58c8994f121045a7a48422d0d2a48f08913a4fa4e11536c9daae51c52d532862ae95895a6e2568aabe0ab5249a857d2b27a4d4a10c34ed210a19b65049e85052512155ca3a9614150d1514924252d3b26e4782242e87923c5582f9160c64fa4e20224e27d411574851331c5242a41569a8db1cc28239a1a15627d214cd2f09e89f13d36c5f50d49c49d092a224e524525154d405354c9986327ca184ec9f24d2b0a0a569782a44291e26a5388b0a498a17d5249a93a4f84ec9f14e6084f84fa76286af98e909ee022ab893613d18c9794ea48b712b22a49849a6a548a49270c34ac29d352026384248f13617113654863abe30d4936d0f)
(br 99
(k 9 16 0x24227692923424908aba4e132618ee21249c9084ed092ca92915109514a10b924e514851412561425644ad414948a9b21864ac9d94524ea4850450a4a21419c5191a7a9b24d4365371092847a9492761469da924043dd0926a1eea2a562468983d54108aa8e52d491414dc898b28d94252516714a44caf8a114941d2105b2c61722827a9461b29185087a91289a4e4f8584528ac8ba93d15d36c4ca8e84a4a0ea2142967a8aba265152514b3649da8215930c5c94513b3d5490929590c35245ca8e1ea9b8f74543dc66d3b13b504a587ba7a57ca4a422b22121595752528c28c4d85c8f560c3e85cab22965d41e55930d49057d49564294a94f420286a260b31869d885142172a4880a7a90a4e4792315627d0155cdb4ac4f93d4242146c8f55044f5490aba824ad152761413648a9014d49385583a90a304a489f2769081eaa0a5650c27a4698644c44c504ac90155c9e86ca869182ad4149c2cc2cd3d5241563983ba2a2a427a5590a186a493b4843f10915949c30c3c92357c57d150a915f214a4a4220255c44cd913d524990c322a54c599134ec5149e9492763d444d155c48f4fc3dc49d3512752415250d2b1893d459c95a0256428a618f5524525711274d53d0265092926096107a98216129ca12b2af851ca49eab8a4a13d2b22767a860a4e13a4da928aa1e276564485492022a65a4b195903ea2630d010a352466a6a15224a514aba929e89d8338b29529e84f4f514aac87919a28c2ca9eaba1814f55515d27a2b260a4a15928e28d252562269fae22764f5214251f)
(br 91
(k 7 14 0x4250f1464ed0f10f51c5156f2ae23c28c47a5e26a0b928d2f21aa585187749c1321ca4353b49c6730c4588f88493a0e54244257117150447d211d411e11668893a423ab0612f44ca28cd24e8688f847a4e4bc1f48fa2626a23cf519a5597608150497851a6a2ac544b90a315653d211211f42763d54f0f527c514b944c2cc43455a826685052b12f4844f84ea8a256548d1424f7)
(k 9 15 0x2265485496628c6d8899212ec5145289324224e274a992326e5d82f9b60e651abe10929295a1e10d57c2cd712769782792f2ac28c57d211b2938ee24a484394868ea5d848486a4e3185d95654c9f88a854a924fc28ce50770d9176939372cc49424ea49523443451527e65a1e12632c9089e9662ac484599868f8424aba1e4fc545232424dc4cc518c9aae3d52f1166d89f9211455c44853b072a7a34486852a422cd2718f1ea21a3449145448c8a8a48ab49c1cc3e8b9484bb1211233d4db3dc8f12f06dabe1eab889949419693a2a1965989a85696114949d250a4a4e8a92b30c4ac57ca325e4d41dd712ec28c2ac77135055a6aa3847a8a4bcbb0ab19c4d5370b89765983389b9462be5d89395665a3e1270e924e484632ec9d8338a4a4e4d44841dc5c8c65d9461724c83382ed4949c3993f26655824ca327e3d4db04ed270f52ac484a513b4cca31272eccb41c1527a90914aac94526e434a092325e2920532acf52e29a831541424425212ec49c284bb2121761764ac9f93325ea49ea44c6c9664ecf727c4947b82cc2cc4784796318d5f2442127b9569389393528c3988489d29424a1461f4204a949d493d448451c2848112751449d370b323d5f0a492b18d0f03aaae5252f0632421d2659491ea4f85987547c3a4669211ee4bc20d1f2acbb09393e1ca1769094723c21a518285273046689d1272ec3994b4bc0e54f5614fc2e4a2a3e10222a9f93525613d23c28c8113a72a1e618424f700c654902b0897a1a9386189ea124783dc8f2744848b36ca7)))))
(br 109
(br 157
(br 134
(k 9 16 0x126578d74cc638c2961256538958959622c2938ab3dc4bccf04f8d728c488c331428c7b8624589ee578c74541224e8838a3a4e538b08c13dc29c58491314584cf03dc915cc21eb99820cd3050745433c7b8b99714cc4ccc14bd491491ae4dc454cf12f0c115e6b84494e15e778538af49d33057a2a2de5185194e6382244f14649c9c8ea5785185194a614ab0af146728468a31568a872962304294c53dd210c714714641c9594e28e18e49c57a4ab282bc558a31263b94724e14653a6613a59427ca33142869792b07548428cc512f514f742418e2741375bc8935d1512f22a498999622ae40c48d6f0670a52bd330af31c4599e146628558778cf11e5293309f10928d2f1212bc50d153dd410478b343c21e6093e21e2de978b195745425e35a6e578a7039a6a21e9788b24258c2bd0333c26e2429794735ca305bcaf4ac5588b163266518398c5484608a299a0e624c418ab11e27c538a313535d153dd01)
(br 99
(k 7 12 0x95850a4a161494a4902a490924248c4e913060aca5c50f12153d3d04e90f4f48904e88951c182a491e4694627c4ea422429c84f5a95056f09095a2424e8ab1520af225411ac48430c9d15e53a2a17128e92892a7a292153495714548190f10913f504b0a260e958535047a9e4552133c2bc9a84194f06323c455431469085652121227228ab0aca4f5231230ab28628c54a2a28695a822124d49ca0e0a49464252b43cf7)
(k 9 20 0x454af14cab843c3dd1512f2c4af1dc43cab8c313e3bc870549ee83827c4bca33dc5982b51521e5785790f1ee358ef4dc33444caf16726e3dc26e979572bc83aa66784dc438cd0a92cccf1ee3054505389e8af454a2a464dc29c295610d715e0a9294a99ee8089f855caf2da564be9ee8a81eea0a2a9ba422ea978679334941ae4cc2666ba7e4dcaf1333bc6788b44c4dc584f741c51c4f4a989ea92978579474549ba1e47812f18649d4943c929234f44f51324213e35c2a4f70a92b423ccf0cf2cc5389b8f715943ca34540d29390f09113e29c4599e28c7ba1240843d1525e18622a57a6a1ee2bc9993711549c2bc938c34d49788aa061821865188a92726a57a1ea4895927246b089592f20641c9191324e7481f4a2a929284f499a2640c344b88a92921275256f2a65151550435c524958a543c4553722610f2828a8a74cc43d2f246808a09492fa53c1ad3729a54c1a5612bcf71de4bc29cc304f98a11227c50ca49ee1469ba2a26e28ca513722cd709f9ae1aeab937116898b09372ae4bd0316f03ba2a57a4e908678a70c319c4784790f14e5184f88f304073484a52aa3949295e1ca18328eb0a4a2822c2b2857aa69e892aaa11625687a8a54a124e84bc778578a749c15e27d2b2a64bcf742449429d2705953926a9193f2a64bcf741c3dc49ca0a7a4944cd0326e9084d41a4a50d74fd212562c21ee90a1218a97a0227e16727a97897a6655c9b95e3bc35c8b14740d131270af4dc2bc2bd2735c40d0701d49395e4d54927e1532bc4e4a49464fd2b19e1732bd3d0298730ce4f8af2a69b85792123cf7454ab)))
(br 145
(k 9 17 0x28280a7e202a78cd33c5594551cc711549c979331463dc13a93a0e10110d202a38568c315229d1531c9793324e18e83821c425631dc669eeab8b78cd0c74242723150927a4d4f704e9eea2933099a128691313d13f1ee9093525e8084356549ca109093a4dc67853ca6a66504b29594345042caa089aaae938439273dc484cf45429c978f754455c9f8a18a188f2829fade29c998998ab99e29c55a5e2b221d132b22185726653c538cf4dc7ba0211326e6789b9572c4539331632b27b9274e40ee67823ca5274539512aa0732425952f0cf4e4938555393dc7513f49461a1257822a4e90d13349c33d372bc518938af29c27d0732c25e4fcaf2ae51c938152398aa91e272558a08ae9569b854d41564a29ee26e5152745409c91e559593dc588cf41c41c504f75840ab4aca1847aaa15ea68813dca38578ab33ca2a127a8a3861a2a18a51d0726616724e999152bc4bc9b86393e5149f94e14a31c3354f12227429eb38c72bc2bcf533d03)
(br 151
(k 9 16 0x4053d0af182ac8938d0857a0286a92494275351353445bc68a721494844cd090a315e92890a061533dc5b53320626693a1a13d2a255ca995e49c77a265582bd131ae28a8489a94540427c479570a952454caf43c4f4485012125247a9ee16611e27c778d724ca490343444c5bc9d21213d23c23d7d43c09e478578e640c2ccf754c1ee3b8a312b29c778d710314929e998cd2de4e4af434750494811011ee4787b95e8781528795e4e90308f13a21e2bd0118a898598a114e0f71dca30728c51ee8792614a2744e475073404af0a7a663150343499059cb15448081dc9d1132e6494af0d724a4fa6629c27a578a719c518958cd2b24f4a48f5121424f716740cab5c443ca886bade1372bc11e879075bc93a7a20e23c43cd715e11e28c57a7a4985795129c26e2264246b0c329c4995e2de43c9f0b995e10c4fc8792652c539ae40d01055890aae6b89e92524257833a4e28c1562024f8e629c1d448489956274cc886ade57ae614e7a8bb886ace81893854caf2e63b88f17335d0f4cc1ae398a2a1e12135ca293a4242752705794f524538c69666ac28c3986b9262cca285999ab986baae86849d0d2acf757c1ee2bcab94724e18aa4a1a4044cd092060a31732bd3320e49c1364d8ee80ada6b90924e41d6f12716d35c8485794a214409ee266819514842ae1412749ba7a27e0ea594aaade2150109c9575cd3309d2024cc932bc49cef44c24c2846093a11e5984e98a2261ca47962212334518d73dc4d45a41aeb9a662b27ba1a4f44255326e57a1ea6835c5b49eade8993717155c4e50d0499ae274548a8a4a057cd744d732ae579494cc2ae4ccaf48416744c579562264f8898af4342a49314e29e90a061522bc849ee15a081a028695110d4e4a493d10d4949b95e0b996544c9295e588408851732bc335492cc4e44f501292204a943ccf)
(k 8 15 0x2023bb2e52427c4eaa213e588399264f42753309d49c4e430d0113949c4ad4719e86899a0613e27458893a1a43d070a30cf2662850d067939434b11491628782a56124e30ca0883aa24ea4a0a940421cb399e0ab4cc9fa8e53c2668688093a54d0f09d3bc9b84e858a8e9386798e8988989386baa622655a6619e9b832cc0957584a98c08a72ae9ba7a2ae7b850cf731c53c9b86393744c2ac20657a6e26e519ae80a4219a20e1566b8f717c4e88194931c05531c4ea06206618a31ee49c9f0569ae2264f8569861126387b966878818568a29526b840cab14e6686698e6782664492b11a6b8449634dca98a0963244618a193356458c878afa7e21ea989b98e8982ad490c72b5272bd15))))
(br 145
(br 160
(br 103
(k 8 14 0xa95142ed0d12140ca5161276488484a52062ed4f0ad27a1548d8e20e240d070a92dcb11574bc2784fc9aa9e4844d50714f40c870d13dcaf0f71751653dc15eb08872945754531c26e594f74fc868868a94bc90a121962dc978b1a6e14f15eb182ad634dc365470b31569f98e28e31c9b97b25e5d8b8831d4359ca993712123c15647a7e7ba261562a641cd127e15a9b8d905792259897a0627e40c8b0898ab22a6888f1162ce599032ecf507d1362ce29eab86ca6e2369a84596e5983495d27eb293d2bc2251b20215e8a8449b22024298e23623c458851267789ea421261264c83e8891324584c9061652bc9b07318e47a1a11b21c56c15d4f55c46cc740ccd)
(k 9 17 0x558484ab5bc15cc796f4dc5bcc30c323c8d875890ade1d69b893a362665649b9574352f08197646c978931d6a786196712149d3f1371372ec9e8d14dc9a92b1ca16224e5d952434af075ade56c4849b976a784089d26e2649f16f16f49ca7a8e0bb4344c91b099a1a46d650e513721c8d8aca1a18624c99166ab824c3b8578fa21247976558f54bcb70939612ec8d8ab024cc340c728439521764e85d8619628695e12626c15e8494f594618f52765b85d83d43b9ca07530c7a9a2c795310916330c9da1a2dc8f04856308140c868b395649cbb0992dc9f033a6e13a49d4f18f46c868ab09d0ab4848d899a1a16210e5da0657855ade65a0e2361864ed0709395e15c28c49caf0af3356f16f15e9f84ecaf56d15089844d57214818cd45547043aae10a5c54f05490a9f89f14740c12755c4329e19a49d6f0ae4fcaf40428c2a42b82f53c55d5b16713eb789b95730615ca79272bc44c59c89855aaea396f4fcd9085021d1b20e818a69832e2ab8ab91ea78abade2ac13a8190127c53c419b25d98e31e2dc68826a5b9522722a45b91b4845bc2751508b46c5b9373445bce52bc2bc9092b4bc0f528a3189d9020fa4c96e2265593727c1eab7884a5e59824c4547296523d8f06d07291e5858f28a7a88d9070934256f1370aa1524dd0716e0e61549d08723c2ce5587e46caf095a1246d2f2ec2aeb0a7e0eb55c4e8871062a44048a96603d8eb1dc5baae16e9d91e10a4ed6f1573642944eceb2124f8214484890155812244d5571813441dd734549c85c5391072ea5cd572f611e1dc41ade0fa558eacf8899093645dc9ba365798e7b86c87b9d649c26c2a4871566387594f1270549712cccd3651b11b075ade26a9c88da4e7b88d8731566285bc57093a36558aa8e524a4796216e3dc930f74ccaf15b26686859cf721a9d8498ad98e16630c578935444354709313e4bd3340cef))
(br 172
(br 128
(k 8 14 0x4cc3ac55aba186137224ab40c2ae639730c753c31cd949c4dca98c71cc1d4468a715630c52ac27b94f2861969f89d9272ac9785799e1eea985b95d2769b82aa2a8aa8ea4482948914f28d3518150c4293f31d211730a555c6593b18a848638d12a64fc52a7a27e4d424e47cab91e2acb320627e29e4fcaa8664af50c665472242653d0b29124298e8a826e639124fcaa8578bb18e4fc67a2a27e4c83a83a96e0ea30cc75342bcc508a99e44c5b846a4e28c14e28caf0fa6389397625e61a6a1272bc6784dc7324e4d4c70af2ec614cd2950d)
(br 132
(k 6 12 0x97976a28f719e29c5c42cc7121a13f515613642ec584d91d45844898a0a959433c5d8910c1aca33ca93441c4c54e41caa28d15440c72055303a98eb88a8aba2e254c9f1652a45850d1ca928728752a231521)
(br 108
(k 8 15 0x155a903ab525590d2441a44d8ea558730fa0e62ac412a60af1dc234cf13e29d0d2c44083944f9762a257815e778bb544819560aa63840a1a4485894521ab8822444cef4949e98227a27a3985453d10a558c70c151426e58a6a26a49d0d1714541564dd3520e24e1cc395451134dd3d0af24e8a89f8ef24e86922bc84089fa2a2e20af132b8a2a22a6095d31c204ef15514522a9e8f524a604a908d17145535030cc747c938669de1ea67a0624a31d070cf1270b133da118e18e29e578978ee25e4dae229a83a1a3882bc9a8ab22411444d3523443444d2526a548a78ef0a933d0310d15e15e0e6899de206678779ee488488a1a1a838598778cf1ee1d53524a27a8389f8ef14e8690230561)
(k 9 18 0xa98839374d427a5d8b9394b289ea8a40c24e2e655a6a28e585712a61734d4a90b7a3e9a8b10ea4946295e162549de13d2443bd612a22ec589661122c4e51832e22ca6798e15b0ab4bcaf26e1ea4dca28b947c20c5ccaf33c2ce4fc72972514f70af28a394ef0cf1de3984485d8cf5945947531cd107b8a98e25982bcb34fc19a4698e2a64fc639528a82e472aa20679729a9372c45956109f574a987b98e0a3176558c2a6e54c11a27cbb19e2c4b90519726388f95130cd141c3ac5c814e5591521c39821c6d2e42bc30d1f28c9118e20e28e4fc9f14526e2a283a3e15e678628cf1562a4ef0cf31c710b6aa297824caf0a90872bcbb08931c778578b2972679a215b18559cb92a630a9b85c877a6e41c53ada0ef54c9ba4a58a069c90d09d8b7844b0216eb99372bcf70af33c4ed510c30b08b926e27cbb18631c6795e8385bccf0c72a64dcb08b93dc54d3355c2a28393732c29424ead98a25e5da1a0cd14f2bc27eab9366788913f10d2e69d95549c1dc5ccab93b614126b9aaa7ba2a20e5444cd2f1372662a4579de29e3345c99e13732c294498a7186838999de28d5b0cf31c2bd1540d2109c827c772ec93a6a1ee26a3dcb34543043049f4fc4ecef0bb1de72858c9393e8383ac27cc31728f8588b318a29c4bcab3bc1614e4bb0c129d070ab455030819820813051504ed8111a8a853982b896131ce9))))
(br 154
(k 9 17 0x10708999a49cab9ee11259465a3624e9e9031031035148d8b73bc2ad1f33433515043a06a786687497628c5b9722069d87488d9de2dc7b9d617211f454eb27640c6695e1760a32ecf70d4a5e32ccf11f1372a68a868a5e3dcaf0978e67785d96315e2747b96e15e66a260bb2e46185d9a283aa20cf0c59135451f089aa2978778cf604b91133dc44d6105d9724ed070bb49c4bc7ba8a2261252946694530a226bcae22ae57cad93f1852f2c0a2a41c36459cf713b41d610a29ee18344d1f22a6898e25e454334aba0e2ae758b0a762ce56d2715b2c24bd451792e659c544b188fb0e33d5b1673bcb085baa64bc938978cb4fd132ad390cf17609d2ec3355141c0af286c189ba7654cad95144cab9ee1275cc2dccb27629e33d8120e9e85089307bb025445d8cd2bc67a360cb4cc4dcef18e29c544bb0bb56c3349d99e8182ed370693dc6a4ab98e1a931d811632ea678c4867b52ae857cab98e33d71455210c70c73dc1ee57863a3e758638b753c1ee8999e30c23e758818aba4e578469760a731d6319e26e4353b04eaa22ec9f92744c2743989b95e0c744ccf16126e9db0215e47cc09862a85b8758a10af2748998e2f28f849cc72262dc9f09d2ec2bc152559d62ec2dc55ac2075284538a909f14e5698e435a90c724e584c314f0bb11531d1311f13e15a7b9d62a661b02348ab9131132ec18e5788997618e0adb1257ac2938aa0aa9d8a785b85da4e89889857a4e6393b5ccae847cab0b127c13e8f97632c53c978c72dc2062a95e7588f8ab98e2c2939863e8ab9331612ae5787b85798e9096316133c6183a53f1768985593721a9d856c3d8a713eb082bcbb53c0af4856155d2729501)
(br 178
(k 9 18 0x1630c70a740c729453a4688664c71712a415e668d913eb081713dcc7284588368a917628667ac215ea8ace1760c74fcf725e2dc67aa623e3dc678bb13b10a4fcc70ab9721125587aaa65782bcab07d31c7534425e9b9470af49c31458a7e1625448f13e15e1766393747c4dc6385c49f10e5d8b98588ee13e7a9512acf73941ee5d8a3344ae9613d41673dcd1162585270d154c3d47ba5624e638cd2768388f8344a8ace1725895e29c49c9f05c9ea679450eb24e5142ad712a2978b18af14e33cc713b28a31ce940d3909f1715146788f9451672266785c9ee26e519a233418131c6d27e14727ecc9450f74ad710b92c42c463a0612b1b481aa2041a26638518af0eb214b193b2e42ec2e4f726e33c2bc508ea7a85d8284bb3dc3ca8a68a728a90d0a919e17115610a8d96319949d3d31c95903115344868b18294c746c86b020cd2155d1632ba4fc66889af26044fd61534a8a02146136938e527e1465281a25d9071d45c4a54bc1a22952f27e55ccf05b88fa567b93f0bc8b996e5d91b27e16e7585d9ee0bb344cf0bb5452f0689ee47c9594f0a71529f98ea28c191355428e5483dcc71760c733c5d8c52a47107118e9583dd2b604a882a25d91e28c558c53941b4a897218e574548898639464bce50a918a9f9420a2a5e44cbb0bb28c2dc548af18e7b87a99e142142638ea68a722724345745850d51c8f92f1474ac19e66865ace9f8a18cd25e6082a48d88d95e6792b0af14e638bb11318e8fae212b27d5149509)
(br 166
(k 9 19 0x1131723ac66903171295850b892b54c5993e54c978a31ee6886891e2ba9b8689727a829439ae22e4c509b962162a8973302899070934243dd27062a26162689075b5790509564dcf50d12a22ba589720bb41c425371de1de4dd1308931c5b47a8a53dd853944dc5c88198e614d08468589a2c0aaa0ef0d13951312f1a284831c4891f28448976bc8c5179274176849b2335710b318e6082f2899ca345810899caa8a8a1ee1ca488eb19a0559a23bd710479ee7293720e2da2e2528cd31d392369e84fd0958440c9e823452a7240ce528a204b09d20a55c468a0225e1461454bcbb15733d09057a1228c790b69572c6808b197649d130af16e588808b88e50af4052f1626c84cc9ba1233c89b0230619e89863a0231561434162779010b72ae25e579ee1a944ca78eb24e4ec4ec50a7a20215e508cf18eb6833d032de3129393a2028482ec8093620626cb30b718e5189989d17320e9e901097ae67b95e08b2bc3bc692c5551d44cc7bb0a09d44c618224f765450ccf1814042742dc9b0af27c4fcab17641c2264489d0891eec0aaa3482bc3dd132248083bd551864e8fa2261ee809072aa30d6d08397631c26ccf33444c44cf720e5c90a25e27e2b697857a7667832d0719e15e2cd574cc19e9789f98e8085792709327677857a0e9e82868995e2deab8579d649cc08778cf0af31d3b2367b94a1d63bc41cc0a7a2664484ccef24e41cb12a20c72ac2868989da7249caf16e2cc8d9ee2121d64252f24e24e9e8ab9ee5d9ca13e0af2842bca98838af2ac85097953214f719eb684f827cef2365789d9861ee3bc9fae655c41d03654112578579572142bca12765c83b89f10e22c7b8509de33ca531521)
(br 184
(k 9 22 0x22a2e6a992f053ae632d3f2762a616632d3f5548189fa562a64ac54c9f20646d5105d8ab244a990147c544b70eb276aa8a899e27a63a2a3947a9a21861154f46281ee4f8b7455513ac528f519aae86785b9eea2846c4ad0114f2266391f0af3bd3d36492816229c67a4a09d514ef2aa24a628e5236a889590316e3dc598c7454e921a0ba94a80ac22a213f31caea3e2764fccf044d3f33c62ac22663146c82ed2f2ae3646399e0a931c44c638a70d121cbb11360d1f0c75d44fc5985b9614ac184234d918aae84e9a27ba8a8480cb2eacba7eb0853c5799e4fd3b25e14f2ba59ccf1673bd3322a0af31c978578b74cca1aaa0cf4fc33d4f0aaa3677aa20a728429c638c099e578459961de9da7a15517350c2de8da7a4fc9d9d613d2bd1516f3025cca893f2ae2a22953b44c276568c527e54450d5514a849ee9084f93f0f72ae678a713d4bc514ef1031153644248a9ee0cf4ec44cd91152bd6f08a99eab8335151b240d5f1453bc59c3dd1528a13e284c29451a2898509d228e518afa7a8f83648aaae50d3f31c2a68a8ef0ada2a7b92f13d1ea50c92ade09e9a28aa3e22a2f29794327aa2866ac216f1ea7b8b72ae1ca3bd450f703a9ee5088f99e2ecc713d176b0a264784fc638a98a998e27cf745477858cc318b3ac7a94547c31c5b4d10d16144fd532c22de47ca38754f44f4e50cd49454cf51471ee528b19532ae47d4544c514ad95d151206b6a5e27e1ee6791f0af28a97863946335092ad39)
(k 9 18 0x9faf21a2978a28a2a760d951466a7eb08958cf4ed8327e2f29794f2ce27e66aba1ee2ba4bd255d41756d1455550922a4f43dc5d8e525e17629c334af16e0d92cccf20e1b22bcef2569283dd130ef46d3d1770bba8a9fa0619e12246d3d0ea27a729a2103256a2875a7a1a29d867a7e1a21d69593b27e7ba2aa889d854d1b0b79a28a8659554fd3d13b5748484fc9e92f2cc818d1212a890d4041ee33d3f0a7a760d256ca532a54c2768ab0232a2949dabe24e2bc678ef0c753c2bc65a7e13f2bcb9aa641d6d2a29e86389d0a7a020afadec2a7e2b633cc093b4f4a558432c5bc3dcada2a434b0a7654c4ed51067a76a789da56ae92f48414a5894516d0b127a0753d42ed09574b68c70c7514a11727282e55d5442e42aa5c96d2ba589450827044504f42ea8a0fa7a9152aad08912a408d284e52a2c084f48f1535744bd552da1551142ec8d2e43d4b688fa2a1223d53d2ac28c4ed151090eb454f716d44c9e98e07923444c8922a4f5453442daad8afa7a1ee8a95348539)))))))
(br 93
(k 7 19 0x4e4226226a090f049a1a808d15cc21a8d9531a2aba8a2bc44c5151b40c1a22cd095c4c49a12b2225452025449ea3e5243a86894121415e8f89c89c9a28991b1134f413a46d4129a28a46d011415250d0b39a227c27d412a62a5095944252115908d03e96e4989d10e3342ac9b9228982a47d1122454503b9651c4a510720659468868a92484b94d428248448ab220615689aa22925c8898ce282a289d12142525)
(k 9 18 0x2ae595531a24d42c50d10d13f212435454044354913b4948793d26a47d712923444ed411094853304f54526aab842aca47ca4a3606910a3149aa42242849ee0b32940b3514a514e39829467276484689072ac44d1b40c10a1131dc4f8a74cc7310d1de15746c8988da1a3992613e2a44d88512687849852935484f70a485ca42504932268183385889da260822c5031cc4843b9ee5593a06b8e68d8b30ef4248f816639a6a0b38e6999de8988d93552c0e68d8a94342cd3f10d0929524d8a71251024d48d90d2cc1667a93e878498ab13e2124d49b91b21a53cb33dc5140e621cb30672ad1308f9567a87a94e819b209e94546c2cd01165236848a28d716646d130b316240446d414344ed211cc5142dc8121a46c4e4b11650a9166a2a0287821cad2422943b88694e2425c88d88d8e62e48696611b126398912ad03055ca4a8a3d4b311b4d44d4a905494124d0d1567b99a1411623b89d09a89e688850e64840fa4950d18a2444289090927441c3885395a3995226624254886a6a4e441c9a8e62149f165112314399510a0a1a4e89097224244d3511327692843a3681846ca9139282868524a94844844e9371411251cd0d1dc16e8693744c226428f53449b07b12110a3d48daa608514ca98ee10949422490a1a27e8d8e61ea6882ce99a1a06b8e63b89b27a13e36826c7312254a7e26a1227a9a289844d7313b41c1f4d1068a26448214a8a727a8839228195613e44c18a2829a8da8688189f2744d47a9722ac4d51b1012824841c4a510a548429751394d47a9a249826e909351cc54d1323e26a31489a363d455c9ba4a151494689352e44e45cc4d9494044954107153c24d210753450d2ccaf))))))))))
(br 136
(br 115
(br 122
(k 9 18 0x15a6681ccdb22e2044589f13a5a848c9d272598af0950ab45c5999e0c312b2d44592629c0ab24d492662ac930af29c859b625645829d4945ccd13f13f2bccf0b51292722bccf2a628c4b9660949b64f4a483c9666186d96e22c4f93a4c86697631c2cc4b84b99e12e4f84b8cf2745784f97628c2523484f91706947ca399e1668584a52113a5d8a331c2dc678c72162ec5399a5c84d429ceb1390814a4b515e12a08317c81274c3055c8b23e15e4aa4228c5997627c2d45789d36c24c30ca70932b420caf0692125d824d09204cd0b513a2ec518cd2e44c427cbb27213929694a5614f2ed4714b146242534a98a32ed1f14712b09e15719ca194f2362f9769e84fc8d8671d45da2a2860a32344388153c5a93a639420ab22c2ac970731165a890937137163485592ec2ed1b1220bb1c44b8a12744d46d8559334842551b5e436c23c9f1594dc28d350af186a98989022d28d8f227e45c334678af13a2ed2108d2ccb90af061946568409e651c32c4093e1b62cd2b1352ec3cc2053729e196156b193e1e69e87509e93722cbb16d2d295a429485c86192a4c9621622fa2665c96613e4584f92a1625644c45d85da7a31a58d3315748c4cc57a5e59897a92a984e8a494b16245845859962b4852479169066a7aa4819d494549913a4a84dcb127c204b94ac2543a87d12b23e4fc930a88ea4e88f895a96524a704794924c4e92b151126274f309d2924acab08d926274348a48ea2acbb4cc23e3c96213f1332ad491531e49ba2a0935244e88492a2c45244e88492a2a6508b11d428429d491a42c4af8f29ea4214e2b29e823d692c41a4bb14d2e40a72ac4988f0811d53d13e275490af28215e9e93f26e2928d89b9768aa2e12e21647c6b0ab13e3a8249590831a51531cc1)
(br 167
(br 92
(k 8 16 0x3052118240c59a6621c2dc9d13531c35c94a8e0b530443a3e42c204cd090959206544870874bc2ca4699a10e54416aa899a26a9490212f17b28c8116610e2789a9de4982a93527c0be43921294bb11715e5884088184398e2ec578974d41ec348c71ec5d8b321c2cc9314926421c25d29204b508126a908639510655949a99a12e594a88af03c8871a58509715e4c89d21427420d2110e528ab85d8974d457962678b284bc519672955d12d2a24090d0b392d21c2145189194aac851962335850a55d428c5888755419e28c63a962c40871ec6908735d670b310e2048ba5e1462bccd4d4d90931322b21026384092e2925d857a5e438958a490e26c63a9613f26433ca88bb18e4099a25a5288b85ba521026785290e5352106d0af1cc48827c3695e4b8b32c4c5)
(br 132
(k 7 13 0x5289109b89d3bca4923264b50c726e5299e09996667a161661223bc9099e2dc33cc719a3a86792613a166498b718e5085a84f89513cb696514a244bb05bd7128e99852d550db5949d06daca9484784f8ba9b625436d651d44a4a313a8588f985155484b297660829a5d454d55304b316f2864f4a09291674b433c8fa7e4dcc717505da6e33c63a5a26e989293bcd9)
(br 117
(k 7 11 0x15311e998399624044e8a49592ecc121a17628c2d44848b16660a5211e1264089498224427d175bc4a8b326a4fcb112908f2c44a88b8f24e9960d754c5d85da1a6681e50109d13e4e427d0123e294a104e8f2334990a12ecc7)
(br 107
(k 8 14 0x5c4859170c112633d210b72dc858c507324cc10c12ed530db04cd493045d8af54c911172564bc990a305da924fc60aa625e4c90219a3144088f364206989330bb2169586d8bb4bd7d40c6689f0a53145b85b94618a2446795e15e08d2bc5b9425d8284bb1461e4810af1462dc40cc52644cc4ccaf0c540c5190b149454524bb3041cc568979761de5185da6a0e24084a93e6ca6e27e132818b70972064886694a19e578a30979225d84a8c513228cd943433c498c50b515e458569b22c65189703a893073314db0af18a2d5214cc1829092f2ed29)
(k 9 17 0x5544dc2eccf196051abe6c98e5d4a50678793642ec8694a25c5196214a5a86d86394a508c112f0598f22c4498a99b22b25d9820db4dc9f9960bb4dc0f29b96a6790d2441011ec6d8ea18228c264733642ec1764a8a3364b1039875116588ad09e91504f9e6998e612a49982a982b8b136d6f11724c36d3315540c2551523c1d50d0b10b50b55bc5bcd28ea1268a88a976609354a425c5d88f1265b89d10114a2641b6808991822184c4a11822b82b4992741d4136b78ae21c4542bb066c98e12108b21c5287b284ac82e87b1c428421c418aa3bcac8d21290e64589512620c4a4ef129434b11490ca12a8689d24429221ca112b2025889125c0ba2c84f8930ae21c21d3718e4a84392210e4e9b262894822c4ba1a26c27c25d0d2063986d099254b104aa629b85893a12915a8b81cc9508b5949aa1a0732549d36410e6c84c92a10115a4c9031e4c712f13a13a4a96f0ca4899e57858caf2664fc4cc9f92a40c2bcdb12e16f45c818499b647845d530c536c8192b5f416f58c4b93f16ea985d9b240826665822c438ee5d89e26c13c4596e1761e6ab8b717c2c48f11733c33d3f121256262364439032ec33cad1b657a6e24613648c48d472562624ac830af28cd906c88b2b45ba3e13216e3a88315e628b19431465d84394263812e2949916e6290b10315e25c3cd59146264b10b12ec2bc6289a9626c817cbb09e23c91434cd)))))
(br 132
(k 9 19 0x1474c4ef25e8f93313348458d5b0732429b8aa89f59c31cb31b60d909f14e36465304508b92aa19e0679331ac6527c9c8910a4a724989c8d7122538bb2d40c29c85da9a484a561427ca526e554d90d91841ae66aa22d451d651470d93345b8b51d41cc9193a24c27c31d2d1474c40ea27cc74fc90a1613e25e77877a8e5d8989492ca678c29374a49b14b12e14a54c54c95153554b312d25228c59d1f141334c715113e13e9689796a25e9c9293bcad0bb13947c47ccf0a9a3e5986694b4fc4bc9c9293bc17d2d52f5242ac949b626629a8f8a1a52266a49554857302d4979ae4a8af15a51c9c8658ea2944e4b30d71862cc990568b31ae5a99e017d21254b28a547c5792f2ec05d87513d1f2842b4b799e5542aa4c93a638af94d11f27e2bc568531321de538ea0a71d41ae4c8e617624c8d0751446585d8811749509d28e3285684ba8e35cb509992f13a6d9550ca2ed6530413731c35c732549f8998bb15a5983bc830672ec5694a176182294ef27e2e9653653d)
(br 117
(k 9 17 0x2b45d852ccb292564b511f14a274a388fa2a6188a83495615646c8694e0b25d99a15a22a2368f92912f12f4ac9d30c434b70a499a6b852c9d19a639320b3a561562644aa5e0ab2551f30c274cb057061254c70a508f30c5686396a2dc6b8cb1e5011492ea29a1869489498e545951232564884054d266528639292929e8434a723e6694e2ac528ad0a72bc30cb313a14e2b4cd09d31c252272b998e26c958ad1ae3a84089515e0b24e4578ea27c52976b68348a509ea5e51c8f9662ec578a713a9585390123e9f865a66a4857c9327e0c74ac5da3e4bd690cd0cd5244054d26416635cb522a27a65a52c583a84a92f1a45993d0638ea174791032922d54d0952ac31c86a722562ba9e92f4a5312844849789995f13e45c5594e12b2cc5389f18e9489585194e8f854459a5e4b4578a523e27cbb09f84198e9589b25e28c568979764e97212b5a490880895a6647d4912b1e41e53d0a593a29c52c751460ea9e826475334404a3ab2b289584c90310253b0a19a5d895859a5e20651895a421725693d55454c4784792651c2bc80a7a11b24d1f08ba36538bb081274950a48ea2564c852cb30ad45c8185ca5629a3992629628c4a93a22e4ac81898a7a13eac89529cb530425c4e48f0b32722728181a4bb2044aa7a0f227e8b89927222e5c95a1165786593e2522742649718227c30c9c95e18257cb712921a4e4bb1393344d44f9729584088f26cb1)
(br 152
(br 149
(k 7 13 0xa9a725085a93905345d524a13342ec8094931c2848110104a9561d45298e22a66ad227210d4e4cd2c4404a9854cdb19a8a9690c69335251b0af31cc114b162334b90b118225e2c4ab13f15e6184f4bb02ac951ccb105f20661a3615a1169e86b19c4f8852965298e176868979352ea5c8b888b0a525424cae956116a9858a1a2e46399a6c85745753f4f431c4d84b986a58ae9152be6d82cd3f4bd29)
(k 9 19 0x4bd0317619a638970be9822ac5a8cf18e28424431cbb1e64e4cd1cc26a8f89ca4625e8d98616f46c9994735c434294808810d926e0d286962ac89f8a504a9b236c695c42ea528a10abaea589155a42c5550b7a1a9c84bc695242c529115040947334b114722a5d85893f42c52c5885d93e4bc9fa020af2ba588cd33c2ec42ccd19e488588cf2525c81e45791a2445184f8cf0b13bc5792a4fc4bc9faba1472c44a88d172869b2dd846c949372461235c5633bc2eaab8abac6252a583bd6f46d0d08daaeae82ec751012ac55d1507519aa3a06cb93616a5548a831d4b25e3353f09f94b31c45aba07931c5193e22a0c1455290955a49c95536c32a528b513718e8a89caaa15e31ccf0cf2045c84f8b527255a060c71e4408b112219a2bd6909f2e46ca6a568558cb1b22ec5c8478589721622fa8e1332455f19e17233d2f15f27e2c6ba86c95b4d4cd13f0970ce0ce5a8339462ed2f30c26624cdb0db4bcd7058d3530c31cb30914fc31ccd47c1534555933c5d8b314631c284c313f1714bc4bd5f3042846099aa4850a721220c71650129445430c488d246cb106ba361624790d0cd33c294c71e45745995313e1754bd030a507333535135434d91dc33c3a8c3175304529290a52e430501095175294d906792218e5c8529b29a85a89495327c678c711f30c59a2a3284884fd952725a85aafa1b227e8f94755454c8186ca7e5286b88f9863351509496a2366791f13e32d352b448c28eba9574bc24c679552a62c4808c74fc8d812e2ed0d4bc8d8c75bc46d2911b28e8a936b982acb10ab304a98c719a2062cc46cc10b32365881d4c15bc54d59075202638f21364d4408b118216a57a5206394ad28588c7454aaa7212a2c6176818c16a415e608b7976778d496603c94a2f98e13f26a2e91f13523e52caf8e64e42952322c57425535039aae51d031394fccd3653d))
(br 107
(br 187
(k 8 15 0x3642f29a9552b42e597264628399b22ec0a746d672b45ca5a4844fc518a1a429493329212146c365352924fc998ee1371de8d9170a8a6e9f8bcaaa5e4b512230428cb93123652d0b904097266a6a0a8972a1a4214617290a522a623ca39432664d45c929525851211432b633d1b0b913e998518bb23694ae622e2a6998365630db4cc9fa6e14e0c345c2b535364408a11910ef664bc93215e3658946c1768b89f91618a77a529e81cc4593e13e19a6c86c94e45446d3d13d11651d290db4cc334934fc1b28d9291727780be2e55757cbb04995336426449a662a6a48b922a17624d292bd2b)
(k 9 19 0xef2e60ef1565daf65bc304db1532e686a5e1572ec36d434dc27a77a8e19315e979372868b82ec19c2f92628e5388755c15e5da5e15e13d2bc930af1723388757c4fa56054c24cf32bd2b26eab9162de0b92bc5cc619534bca1aae25ea3897a524b89094310d1de5d9464ad296155f09f4dcab92f27a5ec3b84aae212ab3894aba25627d5315f242242949020cf2564a89f5240ea2524984992a454c11562b44e4a499a1965385589492e629b699854d430b94cc3145d8a39362b45c84f94e365371672ae9586ca1a8185c8968b79652a25053725e6c84bc22e6695e2b4608c336450a7a10d4bd470569b22642ecaf18232c9e8ea27a55cad8304ef50c25e9ea6e256a394e12a365331174a43bd150d90ab4bc22e9794226c3bc4589719a4c84f4bb25e528528b91222544d95e0a99de6c8bb21cc509926e29a4dd172ba22ea48b91de40c9099e8d829c66a360538e68dae62663b8b9a7e0b527c618cd40c4dc29c66a364585a93f26c4a48a90109933c46cc52bc1de57ca709b1de9b90128c19a2bc43ace4a422a9b9b60ea5195a13331422ccd0a73045790b4ac59c5586295e0e6678c30b921c255831372564cc2bd35334434779466c867855c7794226c60a420ab1722952b0951166695e32243890b0628cbb12b1de33c3150314e40425254c8d96f2d44794218a57846881272264cd0a115e4a4b78ef2ec2342d453a9216f29c9918a242575291766084dd2b25226e4ad1b2a640c0cf46c4094a335350af4fcd94f563))
(br 102
(k 9 17 0x8184cc7346c4cc1dd1b2ec6585d91b29c6ca7a236a0848a922aeb2846d3d16230c7927213212a40d9514959454cdb54454414e81a8ebaa5e242434a389094e4e436cad5bc2728a8609394f45c86d8a7206998529152425889993721a6c91e11e61c4ad750bb08f3651b31c4bc9193908da2e2e4a89764cc22d210b91622450313931c48c9c95a6788b88ba7218ea49512ba54c54c254a48a746c638639722a6b49394ac182348409724e52147c15722c6390d4e4568b49820ba3054909e95a45c869490db22a31d3913d2665252b2644bc1c42c85ed4d0ea504954ac5450d364256639725784fd2310d51c908a3a5e47c40d370c74f45784d9475fc4848f86c98e2e49988694613657a7227a0ab3049b8ee0ee8b90d18e22c5449b0b92bcbb0bb0b50ab30458a422bc4849b91624222e9b92a12326c21458a42869e6ac82caa4a6e4d4525732862064853d0bb15736429d1526631c3650b0bb2dd2b0aba2a4f4a39331b231c8f0d92161594dd3d0ad31c29d7922a51cad8628a74cd3f036c9b9171cc8f17631d6f0b916256c0da58a7a4cc53875041a7a454588959768d84c8752b425631ca110e2544589b31445c4f49592a132868b798e6c95e0bb0951469089e4fc2c429d3515304f46d2b22c13c9fa2e27a45c5193f1172556f0d9050ada5d85d8d94ac4e4ad0f212b524810c52722b49916f1d4314b931d1f08b11b2448189ca1a1394347918e176244811375a44dc8f93523612a40856a2e27a50d03095434d90a70b523d490ad21a46c9988da2e18e5789fa064c84348109b31c26d212064d4b933d63)
(k 9 16 0x25220655d230670f297833c818b309087933c5393e5a8a51b20cf27c29d0359433c6c98e07330a358214af12e4398a3286c8408c725e1066c90a5d4364a52922d425e6caaa13e3642153f25e2d44a4971212ec5798a4d88d8a08639de59d2313947c18e678a3a0628c5d8a39493bc45494a7e4d8b389a92923ecb87794636c65167246202a393f11b13525a4e50317628d5b1171174a49fa86569233bc47859d3931c9095722e23ea586788f296485032860ce9f8a39432ed73246264a49de6789d23e18e94ace0b731d530ad52cab847cef2525249aa8e50c9f8a9a0614723c29d6715733c1451f1295bd1b4f42ec5b82dd1f2fe6387794e4fc338538672bd2b0ab139434918c7155155296979571552024a51712f52431c4ba7e1b228c63ace13f48c97a864d91f16304798ea395713950ca98b193923e4fca388f906314aaace1b615ea98c72dc09523d6f11f455514f42c619e4f50317655d2315728e5543054b0792aa9c833d495d52f0bb25ea185da422964bc2653947d73564c3))))))))
(br 103
(br 88
(br 122
(k 7 15 0x1f41f4788ab4d42bc9508b12e1f4d100f34854129a4c4975a4878d21314dcbc89a89e9215e49d1e425c5a89f09919a27e7989926227cb522c27c974dc4ccab0792bc484f1564154344970f222c5789a93a5c8b48b90a0a8647c9b9510458d2ac93327a908b326a344bb0db012e4f96a2753f20420caf16613e2c65789b89715e47cf315a9084e89715e8b82c6909165d8568a74d529)
(br 167
(k 8 14 0x7314725c458348819b222c4eaae3c8ab96a15a51c9729418955ca526a5bcbb1311572d45d84549b3647d0398bb4dc4c49d1e20f28d8992444dc870870e614740c1e51b2741364e899a8e4b839886a0646cd906cb6e2364dd871335bc2748312e5da2607d0f28a816d1511626228e9a92e4e84387109717d5744d5512b28a9762ae2b4166ab8e2528c52e44dc8d8bb1390c52e48b08f12e12e5d89c92f26d0d08b11e25cdb08089122c5989b1372364b83b86ca365d92f45c20c2eca512e0d256a4221a46c172479221725689940ccd09512e04ba664f943206bf82989dafe4181dd3528228634448d3f137434d91374c44c4b702555736440c7b45c4351b58c27c4193712912a6c847c8bac650cf103e8aa8186c9a2434314265352e416a86a629c839889a720b74e50d04ba1a36c1dd0330a12e4a8d22645a45bc9946c4d44ba528086d84a8aca620ee8da1a30a254873ccaf)
(br 137
(k 8 14 0x11e20c23c4e97615a3d85d8772441064c83b92221cd30bb09d254559222744fa6a3142ecb511711b21d030dc40c244435030bb274a584188734d8711e2d89b89991b2ac4d91f11e4bc57c9a8ee21c730771371a225a8b8afa422447797652c15c5d89f1de20ca383d8ee6981dd3746d6f14113724430c21cb31171cd031031222d88b88b8ae21c2028d8ee69a7e09f8bb2553716f45c0d636aca0714841765592a2c65a81d50d206b28a08914d45949a95b0b5435391dc1224a89a93f23e0e62ed371223b8b96142de8b9031b69e82ad390951d412a8093212a4f83c96a27227c2e4bb4d4d12bc6149a8d116917d4fc48498ade348a8a1a0950954dc478d213286ab21351cc86886866a6ab284e94a6c89a88694a14a9b8f2132132818ef1651e51b1351352b4488c52e497)
(k 9 17 0x908a631451cab851d5b4fca191f14746c2546890343c51cbb13926a0f655d9312947ca185f2ce43d1708f8ee2529e84a9660f14f50324217634d0d0c526c68ab26184888f14e05da5e5c97312a0921e45aa1a6155915911e9e8ad29425e4f49084349522eb180fa5592a2b24c89d344c313657851c91aa22ba9c82bd3945c8189c89b48440c45c45d3710d4bc770f34844bc4bd0d10d2ac90936ac8c2840ab20e29088d8f23644ca7a102484204a52b49a84782e49110323ca711611e5b85311726c2ac4fc9c91b1354dd1713336c818ac9394341a5211dc236818aca4243ac66689e93e294770a529c568779362362d4751575d42d4b70b525c2d42d42bc7513a16a3c8ee1b22ae528baac627eae8ba8af176ac936868434a50a52d226c690868ef295291721d4810790b19471d45c89f5d4d10ab1064343bcbb1222741761dc87aae2de43497097206a385594e27e9b9b22d4116868910e64dc55a724a8ab89ca6e40c5745757d2ea2b22bc9c92a9f88d9371394fca193d3bc4e45c8af3451504e9b2434345370af4a43447d15d0fa5c83c89115a80a6a98827c2bd6d137404245852622de12a22c98a1a9c8be96f5a44dc8682722dd672da8096f614b48f22ce15ead886b0a47c9b93209d4c4868669a61a66183c94ab98ee09f25c5b9722622629b89a9725f42e5290d925436469929294ad08f1b23bc0e66c9234dc5bc991353c4275890ef26a94a7a0b4a1e2e49d0b91e44586c8ab1372649c84f93543426425cd92744d4b92bc564b53453b))))
(br 76
(br 151
(k 9 17 0x2b4db1223b89f93e15a2545dc9f14b272598ce166538569350db13e5a8b935c44c2e4b519a3650d0ef0b54348b9350b893a9f8a58a596a2146c8599221ae788ce21a45c9f99a12212215a668b33644f46c27c29cb316c0734247a88727422e3983985ca72598db26a5a82cc6d9352d44f04e9ea4d45b05994a5949a9b227a172a48db0f54d4cd43c0558f1565672926189d1721472e54f1671671512e5470ab15a6c85a935245130ad13d1cc27abc8872445445b21e66a060ee3d96a2746889f1ea2945387796e11b21a21e4e92627cc508da9e3443449d08124cb91490774349a8568da0ee8184e9de13a3d48493e344ab05a9ae424668f509f2ac2d4ad16e6d8808811130f14f5031410d75cd0d03cae64f84f9ea156689864b84a54f0a4a9e5a8ad1360db2e25a8598a496a8b88da069e825459a7a2062749493d1292ccad07736c4d8ab89b25286b2a07727c544a0949206808a49714f453ca493d26e6b83a936ba88d853d015d4d10b7a26172202a7a061e22d44a4ad13a6d856881a9e4f8a79371726884f95929e29e26cd7435651330ad53c53ca5078a9e488a79720ad5045e5511724dc6886ba7a2b69c89ea8612e4cd4f44d3509d0d127e2e53912e27e5689c93d43c2ac6d89ca46ab86d8b34a415a9486d92e999ea5784d88b90309b27d6515a1665285696a3322da4084d87795a36d71206ca827d735d451d350aca722b4878baa2e13f1cc429752cca39030ad4d53d0db2965242924f9354fc5f4b33d4d3)
(br 79
(k 8 17 0xa61a47a95e2d42bc1866393312e22c13a3497234c0d64389b1ae57a8621c8796648c998ab28634c618438d61e46713b1494244a8b926635c7b59c03ca9e6c8972bc2bc26ca48f2619091393d434c8193712e1e2578c721c424c50b31563d4d103698e2d4579032e5590770c31664d8d113353c424ad1492129d8524692e42b461a0618e26c9552c25c4fc579373d41a257ab215e29e3490e1292bc7d12215e4d85784cc57a525a9ae29e2925aa126d845cb528e0d71cd330af96a3385453313a2968f92e1391a40d22989b2ac13ab295a06920c4d97225a2b484a824d4c71350692d4818b334c14f31c50c969354dca889c972568ac95130c4dc8b95f2c63584e8d11364288ba0626e47c972bd13)
(br 133
(k 7 11 0xb50ad5c4809165989b88b36c11e9b8b51012e2599a611668844c810cd22d0d0db25247c971591652b44ed710a195a4a563080a7e8f98e0b54b4949ae13f13b4d49992d2cc688db059a6e2969e8b1a6a1674b54331c276564b30c726c424db4a50f)
(br 97
(k 8 16 0x14b50ca486399a8b89da7a43427eb190327e33951066a0645c9f91e9e84e53f2bcab84ec9ea0623d5b1572de2cea382bd594fd4348c13d204d315e05288a6387aa9218e9a86d05aa922b4810c73bc7913b16618e59d0f1de43a5209fa8e5bcc72a228653451d391395a44e457ab252d1744c157033acea389da2e4fcc713b34d3d13d1e28184f53b50c14b59cb798e40c5bc5695b1228b8b91ae8986394315745c818d126a2b24aa1e18e1a281a1a9688b8a3868a1e45d6313f4244f49519a28e28ead96f44d1b09ea5210e878b911319a28e9e96713f0cd58d592924ec0791cc8f0f6a58b393f29222e9e93555cc713b09e98e9f877a5259ca493507b45cd312925c4f46893546d1f)
(br 178
(k 9 15 0x1a24d95e34d670579a22785c94b1233348b06692d4357104599a17226cac8899562b4d14fc33468a920d113f2bc69a263d53503350d09ca6e53d132bc26c798cd18a34c5aa7e15e4348b053a1a2d5491dc16e15caca1a2b43d90216a15e3c8ac90121e4e53d0af1562b45b8b513725d1314b272564b910f2362bcd7039a3612e22d472461366986b8478b21a69ea722361cd0f13910212e2c86d2b4cd45c3442c6a390f33450c9f95f0b921aa3a2619a12d21c22ccd2e424caf0af404334c553c53c89857a5a4ccd740c2b427e8f94f2928484d81d49b15a16a41866136136a184d96e9189b841a8e2729f95689869844c4ea8e2144b9062ce44cad0874e4b90458b21024189cae2206246164a1a7a16c48c3b9161ec4548da9e2464da8e1235044d88d8f65683988f90640d0f334c70ab13a10a0b7335730d634c4b86294e21e4e8d21a22744b95e0d729e3348a8699ea3495a1490d61896a16a31c3e89b047a2e4cc9199a19a44c408973144e86887d2bc2bd0309199a5388b84789744c4e8c709753c948399ea19a8195a0af4dc96862a526b88a0832d435c4789d252568a198e04ba869b88baae4cc25c5bcad53caf1ecdb)
(k 9 18 0x9999a09c8d11ae578b30a7aa25c90a19a5684a8cac2821a9b92d1d40ea9691f4ec99aea0e631c4cccd0cd4e42e54f31429e564af09ca6e6689c9728a831c6da120692b4af12a13d1a48191735c2126d913244204b90869494dc22e9ba366696a19a45445cf511b4d422c3149713531ca508b15a0732545698e4d89d0c708311526a5699a16331c9b12206698e9193356420c4289f8e615a31ccd1222744ba261b68488b90d26a6b8f52ac22620c22ccd21263886a362364b93315b1564e8d31ae5b84fc40d1726e29663a2614aac80ce9aa06a788993513c4ec871ea09e8aca0263a263d4950db18e525092cc4048688093553c46c5ed3711b53cad09aa9e79896a720f353c4351b0d14dc56a460a54049a8ad2723d5170770cd43422eba85694f0e69a92a36c7a9ae57a821372829983992a3bc6890318e2e42026b857af2504504b4a765646450909d2e52d06b8cd15aa093b0d74f42b4699411669ba2e1ae36445c2bd414f4a58a09352825450d29a53c9e8c7206bc99a1aeb48b92128d87793d47c4f443c6b8f322c35cef21a9485a8564b52e416a8b85aa366685a8af12e1492d50335c2d46da122123346b8b309a99a5c88a8d71b626a6695a16631c5688111736cb505399a4a8e611b15e668b94341f44d4ad0911472b4cd0673cc2bc9b21215a2365a9ae26a3ccb314719a3ccb953c7b04d8a710f1ec730d74cc53c4b50f40c26c4592215e43c4ed0334c50c6b8a716e2944a53b4044247a9012cc3bc9e94b0af5648689f99a344f315d77))))))
(br 108
(br 82
(k 9 19 0x4f81e2578d35d452cba93e1a6b2ae213e4089893d12e34d5d0339664a84f8af09f34d8504a966282668598cd6145796527a2e48b01a53d614ba88f04aa7a12a669130955d45914713e40828619d3143c5bc94a760d22552322611e34c4a8c313e2b51f57455ca189515a0f22b440a5a0d248c2725992a3383c8874a5670810898ce2b4952365584a8968ba0ca4789b0950ce23c770951e41a44a95a2be644b0902b898e0694f4898c09992d213935c6384f51b3323baca30ca092f1641e4c29660c352c7730c7918e2cd3d0c31ac31d1319a166978638cd23c334ad5c427a94939123334a092f5742b43b8568d64f83289e95625e46c6711b2b44bc4f94116d2b537097116478184751161e4c707729e7892a0ca53c1862cc5913d2ec570572e47884a8618f24183295907952c8988f584236618cd1dc8145c53c4f52f13f4c429e51d3131c3c533098a9e262568812e429e979132861575b42cc6baea98853d315351b40c2ee27c5da5a2965655d09f5d452d4d0830bb5dc599754f42ea5c8ab92d2ec2ed3d15a978254bb15a46c31d2308f5d5413bc1d41e4538830d625c48a7a12e22c4dc8d8f21442c8ee12f2cc858c318e3283c82551b10e398ab18e0f2538979412bc2bc970b927c4195a07910f30c22c409ae9e9670c727aa7898898b1653d2f041ac29d89d95b12a2769e8b91ae29e9790e15630c1844098e2064e8619720e68da263382c92914b16630c818ca08b1951b28228246c4e9222165582ed612962548132d35)
(k 9 16 0x1151c4731764ec408712eccd12235c2444182e976619561764f92a08b815c9b18953c951d411b254751f42e81643992a1c4b0902669660f61662e94e02a86908a4a8511c425e388d10a799a9a8ea1a2454791171a23e95e06914e3445992a42812a59a62122b18f310a599472ca8988798e4242ac4a9860ba986204952125388190e14f2543444b84aace4bc898ea0a225d350a792a7895e4e8638cd09ba7a4b446c40d312ba0ab13a39a7a15696b2a4a8878cd0f218e3348559413e1e4310b225515068823d134e5651655743355125a4c444c578398af4c43083c89d1a4544cd2542544986399a13a2bc970cd21d351d424c22e4e95e22a4f83a91e11e6b88a93626a275310c726a66810e8d89d1569a92213e334228d1063a26b290a2895a2ca0ca3e81ae32845136b2902274204550a88f648c858be9291a45749c856a0643468886aa2b28668ab2ca2ca43a9a08121c2054b454851854d41e4195350498910f29a95a0f2ba838935102b284f8af1223e88183d8931e418e4d46521c9d144b9))
(br 120
(k 8 17 0x578274578a2a48cd09508b10630c4d47d12f08b3d4d70d728e25d3f09f12e9984198e7aa525a8591220b24e84b825c4a96a0b25989b524cd043ab2529020524cd2acc513d1295644a89ea4216310f4fcf519a46c2527a9160f529c1f49713e254d7524b50a716416a7a8c327427a2c8a716a18629e29a9e96a13e29c6198a1764bcf5524176a499a4885a4ac852584a51a40af1d4c529e4d41a44a9352d427cf514a9c81d4cd1650953d4a50a511627cc506b84f4973d45d8b313640821d6d0813d49a94a9481d4af0d713d2725798a0ac92a9e9610f52045650d159484b503a92125eb4862a720aca1a66aca5282b2594f52ba5a8a54a46904aa9e2947a8c327435c488970972542bc4b99a2ec2549d1647109b0d22141221a4638b34fc27cef11f5245244514f2a25250326a1de28e81a5e4381c48718a274a50438ac98a4bc691222784f8a50871c442a42085166498a711e25c4d891334b9)
(br 104
(k 9 17 0xc723c458f22ac1e4930791c40872ec4e4b5184950b315e4285582483595e9c88d846cb309b4c49d11616e4b85998e3c84187a9661c45d90a12e21c478b211307b2b6578f2568594af18e2ca484bb1491f4baa1215e15e25c1e4670795bc1cc934241c47d04789f1e4208290af1241e44fa261f5312d4751720fa1ea18e1549b95e2623d4b705527c2725784e4af0bb3d4ab0c346c3d43d54931c4905b98e3c92a09b18e3c88a97218e4a831d392144c45c9765689793114726a4549887b12627caf13144c438c30c73d44d4b91e57907910a455990790baa624ecaf16530c2cc5d9ea2e5490309ea165194731212ec1cc4f4bb2963aa124e8272578a49ea2495919504f95e4e53109f5644384e88a93e7a8f206511623c9d06724c09e43c7b1f44e48a89d1c4b909c88f1d421d0f0a48fa5d83888f0f227419c638f64fa125a8a204d8c31e4899092cc26a3c95a22c5d8b28b3a2a5c85c92e0c7176a495925415c9785249d0db4f44f52f42412648c97a124383984f9ea3c824c4bc9713e84ab20c714725c5da12898b92d481)
(br 92
(br 82
(k 7 12 0x18e13e8984fa5e08190622c4156c8789f0d20ce43d2f087a6a818349363c93a26a104568d612f2069a89c84ea6a1292121c1e41041a4c729c31c8d8bb1ac12f2ed6d15931c870ac96a1e4908ca082204214978651ac5847a88513612e568f20ef1e45d8d269a5216627c4584598e204c5)
(br 52
(k 8 15 0x27413a4f9391ec338710be95d5e49c95a20416a2fa9092d29a1c8c28ad136ca90a1022ce4385793917690827c871e63287b083214a789d17d30a56a4209f534792d42bacaa5e9481764f9391029089098e2428b82046384e8ad27d210f218ea6890a72949ea0c726c18e4d9022ac2d45784599a4984086b27c21c9d31421cae827d390a79854ec52577485ad0585434859505a8f2262ca9391490f24e56d52c484a4aea0792044859513eac8ac84089f90a2bd2116d4e41149f1751e46b1392c2524cd02726389f4a4871592ba5852126233440afa8a88a8578e622c4e89715d1634fc48c8f9134e453c89a5a0794a54931c4b42c6ac9671ae3c856a962926685b4ad4e43d52f45c14c28e99a9e46c918a7a5e10627c6527222a56a061592523c89d0a7a5a898cd43565)
(k 9 15 0x4791526a16e698af0ef13e31c27c4990e2d47103291623c55843893116578fa14740c5d8730ad176968b0a6225e26a454ef13505953c1b4ad40c872742cc22cab136668be83e8834d42925a89787b15a9a87798a3d48705a98a1ec4f03393e23c568d60f61365999a4889a83da06073274af1ea16a19c5787793a498b693512240c3d93e1032744888f2b431c9b0569de1ae4f8af0a626d151e42b45949313e073206539162064888198e26c1b4970c30c324c34c398ad29c161194484f52d4a796525c19c458970b60ce818bb27c25c43c8526c871290599a67a85da6a09f1e56518a9789a85d8c72b4226484978a603dac290a520a6b296a1172a215a575212d42c69498e7a8ac89325e44cc513e43cc513e45890a6a3cc56a423bd51097594525032d4268c71940c531c458971762992f26c4f04d91526a5d88a9650794d4ad16519422cf508f13663826a5698e2443293e13e20c55852c6709f45421c85194484558a62a256835c572164bc22c31c6527c4ec4d5512b4484f557cb505388b1225a83993e31c31c9b3146b12f0f509715c8190d54425e3149712f26c53d3515a3d8ac8428b526aa8a1618a18aa49351345244d4a78229355247b0ac93685a2a12f26c558559ae2b56533481)))
(k 9 17 0x2664f8ef19a2065984d5031664e8ad05994a15a4e87796a25d3701d5032744b95e15d26a53d2f06914a4a8598da09aa5e598ee26a4586184bc6b8ae5a8af18953c294ad40c4c44c4458572d422cd73bd1b0b51de15e2eca516100ca348c34f48aac25a9020735bcb085999a26c6186694a2ec8f0b51852544096a2ec2c65aa2a9e901057a2e3bc8094a26cab0b515e6281665283295e2ec77a6e2cab209d3140a24a90322a3141d47a9371e42e9661032743a84a881a363485d2bc3d4ab0952ec2ac1ed1b11b09f4cc9793511b1dcd71571030794bc4a8db53c2eabe8751dd3109da7a26ab098606da623483ba5e2c225e9b839174f52d425c5588f1360ba314a7095102618349760f21020f22ea365999aa485d8779a630a13e565172822da9785a9b63bc2bd494dc1ea5a89a95a294ab08f03496a9b8c28692b41a4c526abea7213d2cc16632c81274a48599ea15e6d81564dcb3236a4819c5988f27c1953d2044ec8f9372360ce9789e83110225c8f0e27784e5490e613a25aa5897204db2d41027785994a568338b30973bc50477a3636cc542491)))))))
(br 109
(br 135
(br 133
(k 7 14 0x26e5244acc309498618647ab214b4c4b713f31c438968bb89726e14263a62264a993618e13f4a49a85ba6220cb710e27c51a5655cc3115186ac847922b1826e9eab22b29899a16a3044c4cd10ea78b18c70cd09325c629153042529983c92d54c4a56312912e252a9a9e5a9ae2dc6b8d3196344668c71d431c950b76144cc9e93f25e18ea492d3142dd550c50994a44a96606ba924f52b13d4bc25d310b29852052904ba7e4b4c72d509)
(br 73
(k 7 20 0x5e7897f2bc9884f0af53c4c41869487e0c54a52f65c4ec3c4cd26253c4384b95e1384c49792925c370579e22f8252618949964b8ae1867789893e23c13130c9700bcc365d3b19c2743044b99a2624d8871dc166998c513b16f4ac27494a662529795325c314874241864eca78cd18a43b0e27625ca79312120c354c4acf12bc15e8a99a12e62aae0ef4ec5649713d2525794f19a8b86588a8f115a6085699a1323049495e314d7)
(k 9 14 0x1321ae608911312d42629482dd314544894f0b74ec4a425cb54249d09113222a1d4ad1422624e84eaaa8081dd3113125c4ac9896e53c2dd3b0b512e4544548f30cb109794630c30c830a31d42d48107d083136408772dc2dcb13142129e85189109ea7657a2a2a2a785094f25a4dcc51311314dc5a49d0a115e215294044ec4a54f13d4c44e4d12c45ba1255453cb52622529d830c9d8d72d42766896e8a8508669822444e89d9868086186190210625c618509025b98a19a262ac94f1362626189893b4a4b15bc0ea3c9591512c4a693613a6194f14f1869d8d74a435c57859066ab22b2618d24553d0a12b213a5884c5372c2256638f20ea3044e8b14a5011290c34ecc512b18a4b42752925e84b2e2b85242754f04b92953cb12bc564ca85242c5595dc5b9374553118a11e2724d4b11372bc4b82045dca48a4aa6479374542649c9623a83998a66808d525151d44c8398a312e629ae13e0c51a2304972744784b95e161274b71ae84a661822642bcd10344c125c4c96a1823449f0811e2304ad0c304a47130d630a127a9883c81e4d1182a486193227694a2a1494c5330732de16a998614249d09913a2045084eca116e12e4c8812d42dd2f08496a2dc9f06707321c5b9866284d8d70d312b304c304d96e6689893b1314e44d5291325682dd371374cc2b4618cd584304c70619429486b93257a020b715e6186189495e25d590c34ac6682bd3b4dc2744549aa522aa9b84e93755d312c46b)))
(br 119
(k 7 12 0x1e4698579861a69c85191331426462862a264e8a493927e6b84bc9d15684825c6909715e30cc525c5793ab7b3254c6b95924c990c516a2bd4909313715e34d6f4e427412e62aa60c52756f4253d0a895e2a26993121235c274869091ae6294e12b2964ca1220434ca5942628b10a326a6186995e2152905252b3044882bc55ca1a2e48c4e44e52328d632526186289c92928d370b104a4af1d455c9d3041e49c8973453111756515)
(br 107
(k 9 17 0x182348790c14a4292609020af13e5a92208f1d4264ad04bc972d44f84f95a23d3316e22c132284aba6e63a1608f1332544bca31334a48a9820974cc9488f0998d26095a0cd4ccab03044d93212e388668f22343049892a27256a663c42b5291225792616a42c6180f5205492724bcb53c4122a490933425a4acc71462bc2bd511864a42bd3316e4c831c4d4cb2124bc595394f48589593d0aa9484fc871031ec4f8979024acb5084a7a4e4a89292667a9425385183b8531464789b04dca98ea9992927c4a49322a09f4ccb714e2ac304c3055c7509f53c2a93510a508a731c11e13c9991e1cc63942214304950c1244750650972de1ac752640d25088d0f22445714e24caf08d16e1564884a94266a0206b2665a8b294e2de4cc5dca708189760c5188bade42c998b753c4f1330a11223044b8c314e9f85084ca7e27e5398e28c5f01cd492122ac9492e2924082d50d14e2dc1f5291020e22045093d2ad334bc40c2723596f14e40cb508108107725ca12722724c84f10a0732125a9392442d84ca0699899909137244a308113f24250939132424c727cc5)
(br 139
(k 8 13 0xc71634fc9789c8b195a4acc3032c9d126578c153c0975649919a0cd31d3909d30c9498a1a6159264a492925c24c13a4c9395bcb08aca6e0c153d292bc264959290992b49c84e94263826eac99a18633455caf18e7a85c5592929d94e9e84b93f2de4bc9744c13a4ba9e12e438b784ba2624c8f1491494bc9c94e1351a4608569326388193f13f25c69a760c12ae2752f1a62466398609ba9212694a7e2c64a497ab20931629f9295a427aac94926aab8b684c8ab344508911651651ac8503a9a2614b10c72541868693718eaaa7257a020a19a6334a712e31c244478c713928666ab227e31cb7a7609b92e2b44887923cab9630c72529f9ea2aa1329e943256484264618cd5249a8b1a6e15631c9b861ac62453909588f5249e94114950cab8588c74e4aca760c158d292bd15)
(k 9 15 0x2522523598634412b27456986334a70d10d329c750910d316a4ea660d12522b4971221770ad55d712fe4e5330cd29c931650d127c9e8a88a8ad24e52b03f13214e3a8d1554b109cade0ea3a9491574c4948ae13744c6b3042de359860ae2725899a21a4a4930ab25233468a6619a264a70d14d501058ccd28c4c452c9720258c182518404974cc4f13a29645a9e097099272459ea11634c8099a1a6b784048b55c404a793913644d3323c14e28c458973d4a59330d344c9f0a11321822562b4990c14a49ca2a2aa34cab9332c61395bc7889722a4f92b2c40ea4c8a106b13325cc10248ea1691d4692765644c9292c44ea0257826c370c520226c4f06193e4ac3350125c2963a94e13e0ea4044f89b28d6f0c3099314424c119c4e428d2b13e1354cc6693940423c9d2bc4f4186b7a02202358958c327444c4ca16132628a70af4cc4053955c5942c55127a4cc52c4252b0f52b444c9f13d4a50b0a89ea5646690929c29d3934d2f2dc4e41824d8454359365688099a1325391e22620244c6b14b42c9d8a727c2844f90b0ad4544e9ea14229c2b49925222a22a4c8a111340452450a622529e8ea22a4e95e15a2bc4249f03a91a9e89f284558509022c64a4849325380e660a1212e4c8a7276334c506189599a9d8f52628a81430ce1fa56538898a10a73d48489d1132649f01d52928434866932568848c311613e4d88f0792b4c142c1a41d40ea4f942988b7932142438a72b210e66a029f8c182b8c140413e3a85b84f8a30bcc514315c315295bc1322bc2f13e15c9d53cc7)))))
(br 121
(br 119
(k 9 17 0x264d909514a628a30c12524e4b10949625b85889c935254bb08aa5212a86ab210e2dc3144f9351262cca30315392c49a95e2ec0f229ea38a7a9662a6e94818aa7a529c85d8a715ea18698af4fc4a49ba420b13451f057a7e15e16251ac691ab25c824c538b134c4b8949591b21a6a58699621a6629723042e4910908b12e42e4c52cc4a46c95716e2422c4d306c94a27c5b8b12726295e9d845446d3d0c128cbb025caf15926cbb14a5884542bd3d304529660af1626c8bb2e428c4ad4b17622a5889f058a2a609a609b1028a8af0ea254b7025c9b2c45b9a2988a384ea3e1325653d0b92ec2dc21ca315327a5045895e16e5d8a593e6288f89f0bb2dc2ed4727a2c4d10af0af2e44b8a30b92ac6888b8873144b42723b94115154d5726a25cbb08f51cd944c08bade5895e2de4e8a728e2de146c595316f4eca191727eb184e877106ab8538a318a33894a960c1142314af2ae52c9f8b193b274730a722a09d264688c14f4274950a383994eb1946182ac84a9152865549896204cac69e98a8788b85890e19c4547707710e10e51d292566289e96f09da72a389e843a528b89da3e2dead89da56539a62424d49493d1632b25cc4a498ab68f89c8b509eab28ba8e13d09b146295475645395743c2844f50f50c47c2044eaae2e4a193544cbb30c5049a9312be51ca785185789b94612a56d1b314315510a3454498a75d426426426469102294c50c513b30c911374e42a64ca5245431493093132304314a714a2b4d94f429c0b957d2b2ae1269fa2a9085584f98a51c458a394618a4989744cd7)
(br 107
(k 8 13 0x4fcad0ab32c54c8d95e29e5b8c30618ab4fc2644fc5f22c28c45a9e0a8a7e4f49309915724c314b71572ac952bd2b0ab0558b94fc4584595e4990b0af29c9ba42182808b917c9490b29e19a2945c90b23c4849594e29e29e6685f11b44cc50990711222e4c525224244c3149524c5395e868498a39560b727e116528be13cd317746c19a5ba9e0d956ca499a3b88b12d1534e51314e4845349e95b2021568a8a705746c952bc126578a70b93644848d99a47a2e15122c5790b04c9822661566c8932bc4b92a14f4acb19130651374ad6f12b57ca306089314a1165ca7e29c859374849f)
(br 135
(k 8 19 0x16e30c52c618d34fc186ac8a71764389b96228c1325b84f4c346c9b89b93e4a84dcd30af13e19a5ba6aa981a6ac93e0a74d4ac986a489e834d3f27c8b0930b92b278a3e46c9492e19c24c8d92921c0acaf68f93125c4f88742c42d5b0c30b525c85aae2b29b8618bb11f07518a4395e23e4f88fa6e26e4ec9754c2ec25c4395724c62a922162b21829e93747cb704b99a176438b70b730c4fa6a0a5982a4861a7a1ea26e9d92a2922929e9595c432c61aba5396616225a5d82e53727c2a64793530c2ec4c4d91312c49712d12d4f49d88fa722929b93521c2de2e48f26e4c48d861a5a0ea9a96e6882ecb7a6e16e27a252ad95e1594f44e4949625d85d8599b232ca553c4a41b23144aa9e5794b5b42964dcb958c11e2a62a694894a7e254aba7aac93529250c286b1a966189e859a725249a99a26a2c45653d3d517)
(br 139
(k 9 17 0x17209aaba1a5132a657cb7a724b45ec94a424f830d211591ea23e6191327d630f555cbb27e1868d847ca7094ab24848f93f30cd30a385891e458788ab159182284591392263d48f0cb13e53c20460ab21429c8d218627d292ec0c113c8b13ea588f8cd11f30cd32dc25247d3f12112b1535649a93747c2928f89ba7a4853f3344f826c328d113f4844fd1f5644f9352e405d36413e59a3e1865886c91f32d3f1212ec1b29e96f55d1304789fa520732c51f14e2ecc30ad97623cab05d23e23cb308f96a5b8949962524ac9b91f27cf525c0b8a724b4d926a5d8a096e12d5ecba95727e5bd3d059a522deac94904f92a6c98a09191e15c4fade4e4b084e48b13e9499609ca524fd592924d4b92420770b754c24561286ac8ad2566182b55b0f12de2828d90d3124d44c8b953c4e5690bb29e315490a99494f44f52323629e5252b28627250d211215056d09ca46524265410ab2de9e858a42ac99a23e12a245490b156416261932196948589727a84d8628d94b455c96896ab6a0943091ade1569c8b7aa69e896858ab62de2b8934fc1629ea421724f453cbb4d40ab55cb7a7a2e4b49632420f153cb18a795555c5ca724d51f44caf)
(k 9 18 0x19a242688a99a62cc8f1331a611e09b28c4f16609e45a9e0c6b7a1a2ae9a88d851a961466688b4ac2423b81dcb28bec786696629e9588b0d31162cc8f0d354c26a5daaeaf818a5c89714aa58a71761ea6985ca664f84ed2b11b30cac85d84593b2e4276b795930c65a4212e3343045c8d318617266a5617b2e4276ac8810c34a4b50ee32c1dd3948415323c9b8f22649c82ed392ac29e3c8c32d28d89a9552ca4e4428972e4d12dc55c5b8344b70b729253c33a6225c9a93716a8d8bb27e5984c8439b21e26588d95330c4e408b4e4bb2521d45394227a588459822e5210c30c3484a7a92025d5330c954fc46c9c83649c98616eb49492540b746c9513a3c4774ac1327889491a27e618618a50d913243aa62e424c4c8619491b21864c8ba0f630cb50872aea7a365995e17214a988c295e3d57b2a65249b96f2c622c4dc9f9a21626983ca6617b2c64ec8716e2c4a995eac85b8c31762bc950971592dc9b9460162a79964c4af0b925c9b8a99869f857ac6196998589a61e22e44cd6f26e51aea16f0b34dc6188b4fc5d9392c60ca5ba261761426983c9821823d43d5592bc34c608bb1a43d45d8e62b23e8871371a22c65ba261a65284e8d114e2ecb916f13554c2753f30d2127d1f)))))
(br 97
(br 119
(br 98
(k 8 18 0x56c8f9550d32ae5a9322dc528bb15e0a72649d1562c4204969493c53d13d484292508529212e428d2358454c5189ea0627a5da5e14643c13a4c8b110a9e89e95e2c25da5216e2442542e93e2ac1264f86709f12a1b4b728c35c9793b0ce39828cd31ec27a194851221f4408518f6538a5897a06132488d30912ec9f8a9a3e45c9d8eeb9897894a1212a4bd6d12f4ec4556312f0875dc4a53b16e908aa962171424a392922ea58408698a30a727499252292276529222525b8b14f52b)
(br 88
(k 7 14 0x8329412a2ead21e428cb92ea11e274788b912aaa89908b97211e6889521a9c9511769c8911462643c83c90214e21cb913a0ee86a6a10228c9a90d2729484f45d26a4ac45c56c9f9569c8564ab13245d2315905795945c5d1322a62e5390a321c40d2358c4acb69732b62b5291394c51508b89b1069c90f1221e44c81dd390f211e48ae60f15649c84e9329e84c5394acb5)
(k 9 17 0x10a528af03b8873ac878479a61a6a986895e15e94a3e0af1464a49905793256894953294488f14f4244568569a216a7884c9422b2484b90af21e16a4f55945c484aca528a83c839a1213e12a3993d11a2643449e90a13ea3aaa0c22ae3994d1091e22453d2d42924f4b512aba85c4489094f44092129422e39858c990835253d21a27d350428ce10e4183993543c194172a59214ac9f15a9481469aaea14732a958b1a2ea594327e48c4ad2909a95a4ad210b72f20cea48b1aee9e851d5124248c948b1a7ab685184a4c70a32dd4b1564f5314549d030860a7a0d24e95b2540ba9e8409329e8f225451d2f0735642129eab6484a509113d3042448510d0814f49510d2e44345cab6aa8788b0a1a31c9e88693d5e5351312921dc9c895a6a03997290830a725682766393218e408c11569ea3e095132ca83987893d26486a6a26a2eaa215d1e44093d15e11a1e42e4810b92953512b14a27a438c701cca552c7912b2145193214a508c14a44fc9894726a4e49494309913f4a4a384c9635c455a5609d2c6304b6a962545784caea4f43055945c1e495929272182ac8b7a862869fa46077256508a397731c5d454a715528660d474c5712ae2e2a9a1e1469a92115544c2a65cc630630cead8aa95354418c53b0655d2f12f28e4f52b16f2a68f8ab84f51f51c47d0f0c721ea18a99474ad4d14712f2264f53510a26a4ac2126ba5e47cb51091724f4a511f454ab052a424bc284529464552912924250c4a44e91f27a9788a89514a2445c8d156423e56d2131a26a4eac61351845a4a393a4f51345cbb)))
(br 135
(br 104
(k 8 13 0x254c70ce18e2545249f22a518af08d2dc25e27c8da8e5d98328e4d45549aa5a26a8d98e1622ec9708f2dc632c22eaa6969650b95242aa2e52f4e4594a98a9a7a958a9a2a2c63645ca6a1594f4565492724d51f21c23e5249d1092b29e90109d27a9a8524510ba4e515083364274254d92bc23c54caf12e58a7628e13a2c4790c74e45c89e92d26a15ca39b21ea4e4bb04aa7a3655945c1553642e4b113a2fa9aa7623e2c42064ea8e18e858388d60672bcd958c5bc2bc4f93a25e589393d412a6c8b156499)
(br 129
(k 6 13 0x51d5927e4e49da9214e23cb693b2ce978b395e35d5318e9e854d59159162b189ea7659c5ca5a1594f561087296276bf8cbaae28c25d2f17625e58ca74ac36416aac8a11b2b084ea9a0ce30451d0113b28e6c98e2e531)
(br 99
(k 8 15 0x3487907b294b69310ba4b41a50113523423ca5284254a690b11a60896861204234b904788542c2053514a948d60698672843c4ad1722544a4c115e35899454132a587a90e1061424088f11a21d1514b2540f64396f0f24b8959462ca42821d2b23e25c9488559c9d1392b233412d2528491b28478a7a1434f52b2ec27452c275611e447d6709b2541ac4a84a90b2649da561724384e49b1662bccd06b0952944b89b04cab2598599822ca4e84d9769e9b22963349e82953127246c20451c8d13a2b53518c4fc2152d2362969c93b0ad4d415d2b2640a55647908f2549f05289dab252c5713510a5189ea8e2964fa5213d2aa9d89519a27a7a8a38a4a020f294ac60794a55945ca7)
(k 9 14 0xf52764ac09752d2b19a8a92f1b25644ad2d0ac89b524b1a522a619a274508539822da5da9208f4b44c89694eac8ac8c1162948528b095929c0f2529531326b9b29e89a88f90e2566b8b7a2e12b47c9703988497624d2b2042d4b712d05f0a29593505f18c1cc87274b718ca71ae25c4f47a90e10e2646cad210925c20cb714e1322ee8490e9581327aa6a53498a7e2de1aea98a728ea48968d927a8ba362de2044f4b515a3d48f2544c48a89525a2b28f88f8a1a5a4393514604a5474fd311612cea491f52c3d44c4274524f1276858d918a9f9292a697843850d0b035a16518a759ca993b08596f59c5d89316e09d2641e4488c621c7894e97a561595245249692f26c4553b053ac6958979672b47aa2e4f83391b25e04090e5a82651b1749492e17b2bc25e9f93b19c8f13e0be46c3383711e16c55caf45c0b64e87918225cb716112f5244fd3d13d12a52c8d92f4d41322ba94887276979634ac4ac4d51527a27a94a2e5384f8ac8d3a7a3996754c4c8870439265785355323d1b15327423c4f9721621595dc872ce948439531775c4d398355c19a2d96e29d1f0990cb09d4bc9703f55c25c4f10e0732f69794b27c1749787892921c538ce2dc5ec4b84fd7752c4b5572ba4ec8f42cb3))))
(br 139
(br 87
(k 8 16 0x555590d912256561048ae21dc8095512f2869ca7a22a5849a95555c1294856158c2b2274732929a9392aa236585151f44e44c8da09531c8d8f20ba274508b1154264853442c45d89912f2524f9ea0e61e43584547713a254692525689f8ac8d121c4b49fa262ae4b48d8bb2729e889889a7e4ec958f529229a3d46893b0a144c44c9d4f4345635bc2023b8ad8d9101564429a2314948b7a7a10a4e4b31293d52f19cbea56404a99551391d64a4aaa7a4fc4e5430772ac63a7a5049f8abace50caaa26226b08668aba5650d4911527a13ea484ca522c45d9ea115554b38aba02256a496127a27216f4ac274a755cd94ec47c6c92927a27a364594d113d315390772c45bcaba022464a4272a99494bc4f468a865dab2cf84c89109105f264b307710147c6392913e3587884f9324e8254254771a4c5083159254489625a84f4a9a2a1224f55b1492745885952f2c65d89793b40503)
(br 79
(k 8 15 0x5388aa522dd4727218e2ed430d90f54a462a7e4ec1e52d56427e3583c9960f232c95ade0949d6454628d65b89491e09732c870b19a62c663a86a58a188194e24629695a2a20631d0118a2865d92a1734b49a90144c24ca484ba861269488a93f29c5d89498a9089f96722627e18e909492524e48f0d918a4b8a596e2265d85b8c7252698759968f840c759262563156f12929c50cbb0ae9a61495bc94a964e45da3e27623e50d5936425cb78bb4052f)
(k 9 16 0xb11291232aea39390ce11b4f49129c2e4539b21a6206b18973140eeb284b91b0a72e51515b3649e9290fc4ec27a2f6ac98b0ab44c67236a39630674e45f1292421568985dd3d2428d9ae1ae11351c6710609e8ce44d472740ce35ca706b94e3589e95a1f98e0eb4a46989e95b2ec564c50bb40431417c2cd3d24c1664991b2de8095b0d9126489291624f46ca562968095b1012cc2f09b2fe5d92e0930c10e646caba0210d4055516d18a4f46ca564b86092d2365d8ee305592862744b49a9221224f53b09155440d3913d2ec4ec8da562b425c949553d4a716d292b78aaaee56ca197616f2ecc10bb2d44b456d1b3644b4a9af61b22ec2de4094e6982925557727656ca74fcd74bc25427454c94a9627a65827aae0569f92e12e4a497196a58658419d6b784b953156ab96301592e9f8be04e93f54c2052925cb190e08129c4e9762de3b85a89c9765b82ecb90a712b17c810ee6985fc5915a20c2b23da020ab364598a514225c5686b16329d57080aae2d49d12b2024e4b70b72ecc747c3d40915bd3d25e1491a29793d40490880a522028d92e0a74f45885893d20c204ad272758524ac9394f427a9fa2a24c25cb112f36414e97a02818be91311328446ccd2c62527a97615a1591a44f5392525d8830bb25c55d012dc56c9694728640c33894ac62924f4a392922a16f4bd011613651b1772069f9ae11f25a5d84c9594f42844e8a54a42644a9292b24849c8610ba33435a2a2aa2921422653d63c8684aaea0ca2b4a512127a47c949ea5389c9132b247c94a020952cc29c99067294d931c8f)))
(br 143
(k 9 16 0x21c21d1b11b2649d8418bb0ab10e4a52b15a9083ac9f86ca361464c92a9a82ec2acad1224a8ee13227a2b44a4bb2729084045daa66880d323cd15bc8d8ee0872e4408689761dc272518bb2552b2dc10640421c559292767585b29c1563985d25ca99662e25dc21d6713a2369f82445126a2649faa610e55843853a72256ad93f1774aca490e8d81749354c2ee54c8755c46ca98ae13229254c5d25cb31351564eca985113252454d3f0bb94e1326c9663b85d8b50bb2c456821c8315a2eca148409946ca989d1560e64b84ad5321d9f344af0d115924259c5b95e28c4d4bb14b2424bc4c9a63ac34c5fc9728e2ad3f1470874fc4bd4b276296a99631765c85c84bace12e274990579b227659c9727e558a987727e0ee4c54d5dc11e4c92117625e5594e17215e2ec5112b2644853929a5bade0b92969f8a990e14752d2b29228e524a595d4bc14ab68b9a9a9081727596314752d2b28c2dc51a6a9493e13f48c48d571632e61754549e9630c24e571252a3827a4188f55c51d6360c27453a7625608d94e48d2b3ac29cad0833643acbb05d91e0a72b45db1e4a463c9905125228c5713d2dd6f0689761326cab22923643645709929c5d8288b72749f2044242724c9290a22c8289761764ac4e9d62562a65dade27a4a4b295526a14729d392b42ed59057a724a4aca02cf82e5490b913a234f515a14d2e4a493b5541744688713a09f4ecb915a8a86890a2ba5d44694d2ca508758a1172405351345245249d1062522e4ac9762528082950115a564992d4c7)
(br 107
(k 8 13 0xaba624a44a51b0baaae1328da0618e4a5490a323644d0d0c7226544c515621c24d3b2262568a92928c9f0a49432ec49a422862de69896ac6b384c84ecd30c122a53a4228eb3846c2557705f11e4e4c729ca9a7a44c46c9488722616a4ec4288d9a69098a14e40c46c9510e44c44d3b3653f053a5224c8585c98a2360c546d6f11b11b10ea997618a102858b7a5290a561b24853f09527e46c4ca6a18a18a42c1324a4a75bc499a60d34acd90d928c9f09b25a4ac2d2a094946c15696af64ec4a425cc50973653f0d91654ac4d8529494a4d34352f)
(k 9 18 0x2de53427a8595320696886a76246a19132921764ec6c9134e40a142c4046c8a2b882550d206a6886886a163653b4c448c5753b45440496a3627a9488089d0953649489593b0a327428cd914eba8478969461b2a190e2624e49d80be6cade29d2322a24694ab21614ec252358874ac42c2745113b3645389aa5298a962624049c93544c9f0a10c14ac11a8a8810f24acb909f2942527889d91527cad021c9f0fc408852ac2143c4ad11a27a508a519c4a42b42ee958ad4a44fa9611e28e5bc614f42ca948690ad42c4a8ab13e4289584a93e4b8144a1a9621c908954549d0c11590cd594990994ec2de5653b13b48515026452a96564608f20ad50c3388f18235a522e214a2b4668a11a44a84c895304304634f419c428c112a204418ad28e27cab29c1ac1ac17c995dca6a7a3349d89512320d2b10e23c3045c88f1323344a83388991e5289d85f29d470672bc204478850ce1e44393e10a13d28e44c992763384294a9c9b29f82650d06713a0ee13e19c9910a13e4e8818853442ac9506e35ace2de3c42ac4e9531ad5704aaae5d84ac949011ac1e29598a26a6c8959620d6ad85655315a344ad8a983ba565649093555cbb21c1221a23c45d8fa256ab90e4982752b07d1664987707710e5d8f50d91574045d9a24b89584ea7625640c990992cc4ad0d10d4a4a70958992724a840a6a08f2ec204b1236404d10eb2cc2ecb895911b2650d095139344598a5a1a9d84c869a1618c25d010632ec9f0b2a5609b5650d057a1a988629664f5292dd2f))))))
(br 91
(br 76
(k 9 18 0x33827ab29391392e51f3442bc9f11f25659844d1f09f3d46688d89f2bd3508493e2269a88f0b919a23c4389f3454706691b1726888105ca72598ac93e87847ccd13b2b25c8358932bc8989f45c44c848cd11327a1728584ba124e821d0b09d28d290cd0af4ec5ca2a28e28e17241a3e23e0b2458834e45556515620d4727210a1642547554c2544090d504858be0871468f93b2169584a8a319a8782549b27cc50c089691f21413ea3852a3e15d391391371d55944d0131c45429e668d302c45f1d4358d351c1ac9d12628e27ca714b29e94894ab68b826d4f404eb0959013042564247a93e2049e95303a9621ea499a2698ac866a7a8b90d4bc12b2150d12a14610d46c9509322cc513e10f315170cd4d40a52150d2520d21f425e8694a9c89f0614d50110d10d4ac4e50f0d345c0f26993e53869a166b8565512564f4952c48491f25225c8a8c710918e252454eb15e2949d08a9352745397211506d28cb134455c8d91524c29cd704189f2722951317112a0d221c590691d4274608fa8482c87d0a629e4086b0ca4acb904f94643cd7314ef)
(br 92
(k 8 17 0x4a43351711f1a24d49311f22c528b294e2cc29d170ad2743112f26e8682bd1f043c8b22e4348d11f1a4a74e4d30ad0a8a5e51c9b895a3e1069c89c8d143c22c9795a6989f2c4628275150930b128c1a48b14a1471ec8a93a2264288108125cc515a08794622cb1344ef15512b13e43c97056a5242894a8e089a9a21c948d613a9589489d2b287a1609092e4087b09f1a45546d27212e4e8484650d2528918a31064298a2962aa4e84386b484554c52b215e668a3454c705190224245533116089916578529466281e48a95e0f2204a327c3bc868a312121a4089f29c4344590f42cd7)
(br 132
(k 8 15 0x24212b114a682484b8ae2564e8ea4a86911f2ea274b291a04a8ea9089091a1d64e93e27a48451c8f9ea176aa89eaca0ea4c49493e4083d48111a254b304a860d55256a397628e236a589731428ea594e29a29aa7846c951d446a7a4a4ef0950ea314c7054d834f54f262988c52364a496a8e2729b8aea3e18a42d5707513a4b49c8c559cc72522049f2162745d84a9ae4f40ea699663142bab39391394f4c74ac2964cd2b27a2ec2525d8c513aa78c70971292664f44f55f2ec21cc54dc2ba638ad12b2ed1f48413ea68c52722722d551252779420cd47c15e8f91e2ac2bcef0aaa3e3bd1b28e0a7a7a144f507d2d429a3084390229a1c84091a4a87790f26e4bc4f55513d4ac4bd6513927a4ac9785595e8f89c8b2a7a535331d4bb03396f17652c5bc8f47c29a4ecc726652c9f13d276ab94f08f13131c2555325617696a1e06b1766396f2ac5bd2f0cd1764ad3742cd1)
(br 148
(k 8 16 0x2942c862a9ed48529ae1aec89021a622e32ceb09594a4d48aa621961f4af10d0af4ecc5136588b895d16a06d2c44695e4ec1d43c84f5a92424089e91a6b85a8b2a2e16626d2f3acc1057a2e14a2d4638b12044e9ea13e2425a88a8f228c4ec13e9d8b334c5d8c72941466b8908a63e84085a9ae2cc6390e13e4d83bc5849f18e9d93d2bc21c4d98e4bc4f8b1176246778a30fa578484bb13e102519aea78a58ef14f45c45d2114b2944ac2bd4f2c41a452a7a0bb2952f3ac45431c75a9618e52842d4b4d427c52a5e075aba63859a6a9e8959351de434b14c41534842754b13921c47ca314b42cc725e12e5984bcd327c28cd73d4a1)
(br 156
(k 8 19 0xd72262949592a3bc4f8898fa4c4bb08f0a53c4b513128c8683e91712f26e868b310d4c4529a612b095294868d26285384f9767a9422024bc7786588697621a4c4d34dc0823a89514a11615e294a11a6334693c426e65921066a2e3bcbb0bb4348f2c41760bb44ca52760952d53108d0ce7a8348d3454a10418d26298e0fa2623345783e9ea5d845c8f86698e4bc3d48f1594dcbb2541f44a885156498668c712a3c8334bb0871363089310d1e48d09995e2b258cd30cd26634d370cd2ac16a80a1a0b53348a91f2623d4c713d10d1565791311f21e4dcf50515642bc55859334bb1d44bc44c1d4af19a1363ca6e19a262142248792bc8f2c4d1)
(k 9 16 0x1de10a29521042897202ca8d1126274654b144c1233bd9518e75847c979633448699a1ae26e1a28d99a4346389d53c31c2c4285374d435cef07792a14e54d712ba2166398220251d0d0cd0b525a5884da1624cd14c40cb46c2bd371132044b89d08b08327c409a627632d312c41764e84e8418eaa785893e1624ad6521a20409f2051313a6298223e2824bc455210209629ab52584f110d1314541a64f8c15741624f8c71ea35d3510d4b444d6512d0bb4dc958d72762567aa9a26211351ca5a6a534cb1310c757417695937534535130b3ade96a9e5080ea509a622698832caf2c44d85892f2027585788689f0972c4d320252827d0b1464044a8ad35c1134042a680a625084eca142cc711726a204cd07515553cb287d19a102869823c88a83aa164044c48989a99a589a2b486287a8af4f4909767a8c52541769084aa2e668a88a79023e982214468638654043d41024b8af334d114a23e182408668609368584da2a19a5382cc6891e2621829b98e4350114a3c81d62791e29423ccd069a5e45d0d06999a9b8136578ea294970ef454b10c511e11e136aa8c123c4dd535e48a9614842c5171172425588598e13e484242d496231cb090218222e254bb13e43cb127a176638468a53bc2cb52584f10699623150d09521a31d011a559))))))
(br 88
(br 119
(k 8 14 0x16a11513e9c8a313a688970972e44a426e4f9173049f1d47b22a12a628d95544a46293143c53c2861ed4f45c9184854f4ed39090a7214d3149e8a526a948d94ac0f66290f1215544d9350c54acb913b14345c26e9c91548c1b24ed5509a9569c90612613b2ac7507547d2b21e13a16f4e48a9560aa5c93e6895e1173043049f09313e4b84b98a0e21466290e182539662b222e0924dcab4e41dc2a6a695f27c55d1313712244cab053c932bc44d632b222648a2e6c89a8a54a445c4dc4f8af4542bd3511725c529725d851c24d2f1370c61369493e98887095a5e2b49c88f93e10ea382e54729ceb08a83da3e4a44e53d3ac2e4a515e50cb1a2e11f45c1ec4fa5e8988b84f8fa2445388715e4a44d45697229424c4a49f27a1dcc515926e4e4b54ecd3)
(br 135
(k 7 16 0x5c8d10af15519a1a243aa660c23d0309524caf0c68b82e5170b924d470b942d4f0b927c4bc4f95f09f51c27caf4c41a4f51031a219a3d5170d12528581a4f527c2068b88b93e5799612b2cc2629b8a727c2aa9da2e2364ec770cd0b94ec87068a6e2b22b22ba2e27645c5649d9a24389312b2623449f2bcd3)
(k 9 18 0x12c21c4b8ea6884a85c9a24a4594819210d10ee9a898a56559760a98ea2ac4397613910e5d9331266893e0d113b2624fa6e0be4986890e29cd30f514725e28c598cb15c15690814a909964d46995a27658cb31ea1163ac34c9f09328d2b29c1f4488a71dc2de3b8d91724a4bb07a9762527586589f2cc870f519634427ceb23c1763449f03acf12524f9530959662052f09f24c3d8d134c9709e9961061165da420bb21c55a560534fca98558874ac7a85452f1dc9f09711654c4e4ab12607125c9f13b1dc0ea9c90121c3ad2b09c9560e2438972ecd12bd1f09f2064a4b781ea9b92922d3f091a024a45a40ea8989113eb793b4e45bc808e620c27d4313729e8195e12940453a361b219a4d4335692de24c668aa9c88d86d4a43441cc4383308311e4989f53cd908f08731246d4f0d92725592958caf03b95e2f654cb7a72554af25aa786693619a52ab208b3645549a9572b225a1dcd915734416f4dccb0d917422c931352ac5548f4e4af1390af3449f44c12a27c692b27a84584588f0da5784595a1a24f9725d8538948b923c8f85f0969764f9662562445693913d1a21669c95628e6086891527a0f24e4830d14ac489291725780926895e5d89c91509d2e4454bb28e4a49f02448f08f2bd6f13a28e8d810648c57a9e4fa52659d623e27647c930752562ec498ad4bc30495848a5e1724d8ad29c19646d3f15515d14e4e53d4bc6315523e20c7b09b07325c870cb0f64ec898ee2720ee2d4628d24bc528d107b26c9488a897a564a4689d64f815c3d9361364f88183d8d246c770772369e81cd5312f0874e46ca6e4348d8b9344af34d17)))
(k 8 17 0x21d6328c4b8958bf92b2c69d84a53b2ce9e9490f50a61ecbdaa626213d61c8497b47c8a92d51c0f52768faba4f4a39492a65bc9da3e8492109d88494d28c4f4cd066aba988f547d6357cc70b19532264844ad492462c69aa3eab85d891855d1f58c58c9f31c9994e0530991968089e95a10e4246706c9312b4282349314049d8264ad33451c56a121f8918116898ce54d470848ce44d6313114a1b266a022f814c26d59073264988cb44c9d829814c75099314538e65750927cc711e9f85d42b298afe57c3d57b13f246b789fad227e4ad0912b55c2269f827c5695717689ade9698e9b92f097a5613c4bd2121a12a27a9780cd4d4954bc4bd0d1cd3312123c23c8b097a1a4844592e12f25c9f07328e13e9b91331cd7))))))))
(br 148
(br 115
(br 88
(k 9 19 0x21ca0821cab3144bcdb1822b227ccb0cb0872ec6908708932c5d8fa18a5b82367790d33c6d8b54c432c9ea760973644e8869352ec4d4a309d10e29c409ca1321c4c52e41f42e9251ca0ba262918ea564a691524a4491b22e22e46caca7a0fa9589fa0e24211e404e520e11e8aa9e1154aca792527a3953130424a13e5aa1a48417515039a2aa784fc8aa1a9888a89a853a1a13e8aa7636813e3e89710e8a8a71125499e1ca09c8e267a6a5c88390d08b0868ba45479ab20e691886895a2a41a7622a5b85b9262de0e627d0124612622d071232a413e9f8574540d21245c9061cc2dc9b0ef12e45a1aa791b08b89b5648d92108348c2ac4da1a1365b8358f312148c8b49cc52bc11e27c58cb88ad28c5a84583493e5d827d4f4d427d3f32c3cc484bb28e2b40b51cc454972429f8408c397148d1704489d484bb27c29c5da6a13a4d440966678e503e84f8be29c4848b8f323c4fc8d32c32cb52a4f508b8af14e729070478af3945b84493e2a495a0214e1caac87d5942dc578a725627c83891a2e3a848446d3d1362568394e21c39425d0d1165b84995943424cb74e45492322e46c45c24d2b16e4b95e628958959173148696608322e1d44091f3943e9764d420c598811012a48385da2e22e1767a90727c27d0d32c13e9c94715e4ac5da2a15e1ca5b97275825c830733cc21c4b9762b424e9781b4974fc2ec4d99e20e47a1a0758b72369584f4b52ec564f3205210c1135274939660e620e202979466d85d9de21a1b61768393d26a3692108311e8b823d3d3bc2424fd0d2c64545d8ef4ac7a95e08f2bc2ec50d6f48423cb1a1a2729f94b08f49c8f8b98a710e3d45cc8f1174f4eb097a1a47ca30a717628c4d88f2468d84ac2049588f4bc93a1a11e8b834a3647c97394c3)
(br 64
(br 132
(k 8 16 0x1945c4a91861522ac5b85b47530cdb0c31ae8684f98e21a5d82344e8f226c3045d2b21423053d15a1523bc608979760f2598ca142126609b6a281ae6d8a8a7ec29211855c427d2d2b20c113333c9f01ccc127d070ea2661b69f927152484d70cf4844f88753c328a1a0e31cbb0c72b56d05d98e28e9f850a42112605652b29e8a88a8a8e35c5cd31147564b8a1a5a8678638b52baa38bb26228e1e46397217641c4f85d8cb22430c5d9361669e94217651c51d3d30426c36d0713f4f4d70b393d31c224ef2b45cc21cad136275714944f4484cf0b70892d4569961ae61850841b0259c5652115a15aa097131c18e27a90ac62c69f97113e5989383e89d0a189e5098e0ce27cb51661122d4cb09d30cdb3d432c15a1f4b70712625d9520a8ab24f4909712626596a26429e909721726c85685c96a3642b49d0b92ecc305a9122b4306ae9724849894131ce5)
(br 92
(k 9 17 0x14b1914ac6452f12b34253cf71ea1ee17618552450d253dca7ab20a727c5688d1263c98213e2b4959d218e0bb0b298e95a8a7b8338f752c748a5ac62c64dca794926a96b0229611a4d54f14f4fca1860831d3717d50ce52da11279963176ac8608b517616abea929082ec530508a63c862825cc517629a422422425a9121122ec6b0d91121caa794624e3ac484bb12f28c9b06b8f209e9786b1212ed2b0cf0ab394958bb16a7ba1a28626649c63ab22a25d85986b92e0f639a9629649c6b0a1a662c69f87298e4ac4cd4f0c518e9385bd4329e5da421212ece904ece5166609210e50f527cc726a26a2ed4f28c4ac1ca4ad51494a4872a5a25611aa1a8a28a1eaa88a4a9e1cab392b09f28a28d630532860e914c9f14f23c5189996e1ea494835657d08f0a2a5653c5698231c304a89760ca3a4cf594f742c25c7484ace92a25d85b9d61ae2ec6086ba7e176b18a79d29083ad2b13620c4f853a7e1d66b96315a3c833833a5a21435c9721c3d435d210b510a8693528d0703c86b6441e4b496d2c698967063a625186c9313a459431d313dc574728c53ac939632462dd650eb4949882d52f14659d6d0795141e5693041ee9590e16563c3dcb1b5a35a52c6b0f721c3dd6709a9461aeb3843a8a145594b39632927bb2228a51cb19d2c08c7aa217735c35c544b55b450c9591f58d210e508931c909513d51b)
(br 116
(k 6 10 0x26cc509b4549a959090976285350cf45462ac62c6a384da566183645d986275450c708749d3b05d8c145531)
(br 108
(k 7 12 0x5cc9fa1a4f52720e4acc30a4a820f749c51ac64d86285b54121d4f04c8868ca2144689e98a14683986ac84d8958ab1ca18248cbb0792ccc35144ac2acc719e2cc5486198a22a60a761560ba21ca90a12ec1425d8508bb20e548c34f414e22c4d8a109e27cc519ea5826cbb21a274549460a727aa48a3304d7)
(k 9 19 0x29986014c755b44496a1860863a845a6a3dd5d0c70c72dc61a2a3e83a86d0926284d8629d61152dc25d3519516e629ae12b1ae4b84792f23e518eb30c26c758c331c550d704b9ae4ac618bb2d4758638bb14930d151a428c0e2398a194625cc316617d30cb518e7a81c44554958c4ac838fa13a455270791b6a28538a4976ac84492509093d22492890a2aca82e844a423e84947d0d238838853847a165a8388a73148aada27a36d4506d92e2da4c83593a2424f8bb08aada22a7794627a36c4fa8aa49ae0ad45446c930a5a2a29c2b49335c8f8a5a161f53109eaba1ca908908e649c2562ca448ba1569e8558224e529c5d8a793e13e9589e2925647945c4bc29d2116f1e451a0e146989d6608394db2b228c598f717615a2ec0a6388338e52245098a43867a6225e33c2ec8708736d450db1462cd3b06516a1175c4c518a6d85d10e2ec236c89074bc2dd3d0608bb22ab8a92a288a917242b689b15a274678db1462ec7165421c38b0216a0ba628e526a4f4691120b505d314690c5514a110d1420bb4d5210cf18ab68508c514e2e8328c50e517489021cbb16a6045d115242594c50bb5149aa920890db53cc5146112658978872ec224b712125e36d2b08714636c9b6447d0a58cf21a3c8bb0bb1ca9793d13d42c454db4c4d707b88927c22a41a8e02fa2a7b976176514c10598a74ac5d98a27a46c32c5b8bb64430531131434e512f10e0e2284a4a8a6044bc6053d1a451862a4205d22a9085d8a728c314871f44353135ceb07d15a2d42ac1ee4f94715a21c8a85693d4ac9098e1965a9121474c427c20c5f224b708da3e32c32c5f274224224b735c12c4845f0e635c509260be28c3dcb710e20c1ae5b9161cca70832562b4b33d4a9)))))
(br 52
(br 128
(k 8 14 0xc70c72b25784e9d615e678cb1829f860a561524ac6505588a6d8c71b624ca91760ca608b742c47c850c345d450eb0ad2bc31c5b88511a0c73a4ad0c30f727c6d982a28aa1760a92dc2a4bb09f284d705531c2bcad06d94261a6a14230c2844acc313a638ea2562a4639231232b224c24cd71868b89991736c3ac638979528698a15e26461812661932126578cb2b4274bb18a18624c4d8d718a3c84f8ab12f3143148712e23c5689b15e10936cb72a409f11a565212bc22c2ec9395e25cab1321d65487d0af16e2a4d708f12e618ad304e5)
(br 96
(k 8 15 0x8315a20e4249f1761561724fa5613e13e5ca2e1474245b84e986778274eb22c0ca2e89307594e3c95213a2a4274c308a6d822d5d022ca727c22d2b48426422c9311451cac89352422c4e8a49122b4c70a112e2744992b13e2b4db2d445c45cbb2462ba9587789f51c4244589f2dc3dc9f8a3a662ba4ccd715e6da4a0c73ac2ed2b0893bc2bca903c95231cb90b927c6d822cb712636c36c9f35cc52646b8bb1122b44b8449722344989e92f2ac1e4c30499ee28a9e92f0f714d4f46187956427ac28ba11e35c619b68b85d8930ac95e2ac8927a9086b85c96e2ac1123dcb90b953c5693e1724785595d1f50b39424c2dd210930e66d8a493f15a1ae6d92b0bfab2908538db3bc2b2a793102e91236c174835244993e5782ec6330c29e4f92b31d15)
(k 9 18 0x18e0f72ec0f64e98e22a6795213a2a44f49a8932b44f4bb1866c8364871b66284d8c519e2124c96a18a2644e861936748a78a295215e31c2a5670eb3dd150c73d43d51f0638b52a4618cb46c1767a93b0a926d0b21a1721868489da6a638db1271ae54897a1a21a8496a5143dc0b731d3d2a44d4db25e7a89290d1de31c5d8a696a3a84f87b8f531d1507907910721c41cdb1954f4a9315a10f715d52424c84a7a18686861a4a3a42da5750936c13a618c751430d150b908730c6ba6a27a21c6d98ac09420b218e364990af0af364364ad16e2ec9d0ab314448578ae90a2244c88595a494e9021c9e91b5b4710314714bc6da8a27a5b43145d8af0d74f449d6d16e2090d1270834f4868b2ca8a293d0c542c36d0721abc88da922f24341169e97618aa48b739459c4dcdb1ee53ca4843a8a8a952a085686c98e22c3e86c8e52142b4638bb2340c71642bc638da434a109e9425148d1ca848638a113e1962ec679165a8a48ca8a70498d629d4b09b0e553cf70791ee95a1a0f28f86387b9ca8d84b8bb10a126a28b54bc31ce92e432c23c6b8af0b929c7913d33c19e3c91556415e8d97628a3d45a88d99e978499b618e18e4554725624c20c6589b1265689f17215627c49976116214cf0ae996729ee54a620972dc49ce926a1b6116176678849b64480e55650922430c7d0e926cc70bb27cb508516a3c88d0af0c709727c2ec8b0f62563cc871265a831cb507d2dc2dcd71d41765a85a9b66185b89c95e29e5d85d9ae2da61861a928a829e639762ac498638b527c18e5b9b61b6619ea50825c5d9ca1caac86789321427cf50d712e5b80f64e89316a13e539ae2ed350bb0850f72dc4e9ca1ca2bc5089f14d275230bb2b227cb51ea17627485a6a6397209d31c4d4bb0d730a6585d8b70bb27c4996a0bb15e428f31ae6785d8579ae27e6586b99e8a85b8b918e07e2ac4684f10e5d85b95925c2b25b8b924cf52a521)))
(br 76
(k 9 18 0x48c8695930c2bc599b21866b87b8439ee4e50914f28c4954548ca5891a7a115364928c55647498e0fa10e296a385aab2848e909b15e35ca933c2bc5188b15222a5985498a3a4930618b5424629b60b342436c728a313a6183986795e0ca5189d2e430cd90eb3142dc24ccf12b236618c552c42851a2a0c33645a8394519861865687285999e5aa1231424c4e8af1462d49197216a6d8e20c30b72b46d8cf16684825c8690b0eb30ce51665c8b5185510b913b0572d43e8848b521a4485c90a1ee3a85ca1610d48ca39b21ee8a98e1661669188a98e3bc424db30c25e5c98a50809e98a63952938599d6112454af12713b12349ca398e6c89793b28a67807310424c4386da0e38952628a315a6b85496e1b21b2918db15a618f507509318e2dd4503aaca6184784e96e2cc6389b15a14f27ac89b272818628ce511627c5993a166679ea84a8216d0d7314a91de1aea28b918e12e28c28cd70a29ee4bceb12b30ce50db05a95e15e29ce51061ee4fab20411127292b3ac3dc49850986a286d9ae1593dc499728b8a59270728a718eac89716e24cb90b90f756449cdb17c1ac35c971523ea1613e0e66d8228db25c35c62952838224651ae1ae928a2a8e5c40db35c4111429ca916a848958db04ecf32cc6389f2bc4ad450af49c54a2a6086389f8cf18657849a8a28a2bcd705d1ae0af564c7186938314525593ac1ca4998614630d4747c49cb708f9862b61f5272763ac3ac578c30da2d4b88e5565230d70db25c518c715915912e2dcc518235d2742c16a6395903c89b09b13e25d270e6ac98a35c564c30fa868514450c28592d454822acaa983044515928e63a7e0a930465044845304598b718e6d82d44543430cc094d33a13a29a448ad31c30c63aca72831d6d29a1b631c86aca1866b827c6d3047542501)
(br 58
(k 9 15 0x4841f4c715d32c84a02212388db038afa654b2aa25a9411ea20256859859a1a12624a869b615e2dc8684b966368ef02c976322448b69653dcb398e1962ec494c306db4263aba0b716d314ef0c50e62ec5593e2cc18a6b9b62464545a824cb50b745455059a2a3e883a6a3d42ed0930c29e0fa8a88aa765789b1952da4552717d32a75852d7d13d2dc9c827a6a7a8b1a1263a421860af30c6d89f4d44d48689f32c5749e89393113130d3506dabaca8ae9354ac48c4fada6389c849cc71f418e3e986b28638b382d457a4690ada36cc50b30c336c4f8cb09c93d594c742501284394a58454a5861ace3dca11091655c5910a12742b54114b1ee9898e10e10e14646ace4bcbb14b0a14bcc53642bc808aea4e4f42bc730ef093484368929b60a6729ae0d70db30d0158c2ba4493d044a42808a13ac394a482bd210db524594e507289e31ceb2240c336c538af5242bce515d22a908923e81d6b28b29ae5086d9860c312635ca14543ac6b8db2742847d0b30c331c458db0399d64987d2d56d0b507296a8d83951b48c6d90b24a16627c2dcc71ee36d154c43dc3988b2244e96d14f24aae9b608d1420e65048915a3698e2cc28c369de2ba28e5688a15a595710712d420eb6836cd74f521424c1)
(k 9 18 0xe50ad4049084785d88b29c4185645b9ea1ea988ad13a0e60fa988909065d98e0419eab88ab15d1f43d4458f34ec93827a309ea2ec3d4a715a989961e645422a57a6235ccf13508314e5d8ad1662145142087d32c1ee3e8af242424b7404a90872a2136638454712bc4f46b8cf2a4618a2951274d90598c72bc619d207121a2663dcd910d25c7589d1764f8678bb2cc16eae8a912b11b3a4574a59591e53512f1d23285490a13e9289287926c31cad4c42bc33cb310425c25d351522ec3d8c30831e63d4498b72144ac7a98e9097217256cb18adaca4ac53d7148c48c2565c9093dd45051a463a5251ea6385c823d0906b1ee8d8a322a3a4c751c2ec930a28518ad3d41f4af172638a709091531c538af2ec274b34d41de9788a94621cd70a325e07d1d23389f0bb20c1846d08323c28c6b31cb70bb05da8e4845ba1a1de9a84e8eb2cc4ac4d4d909d51c4f4bb31c3bc9330c3ac1f4a91ae30ccb2842b28b92b16e2b25485486d2465c90908b13e0d627c27cbb0f7274498da06d1ac3acf70f2b88618931ae5f5491470ad173564f708b24c2cc49a5e1740bc598f222849952a284ac4f0c709f3dc4589d51c48c7314725c28cd715a0893bc8b9769284c4ac95e1ae778aca421cc2b2908d708a4f87d05dab23dc6b9312a43bcc34541ac2cc5589f11b28c979d653cb1875a7609f3aca494b49c2b44f85b946126859ae12646c2ed23186988af14d4842bc53c1ec3287d2bd2118642d59394c1))))))
(br 121
(br 88
(k 9 18 0x2dd152367792b1b63944cd0d01f5656a44fd590478ea5d84496513e1b421ce534c36ccb12305724cc50e5272092628f11762a4b705d05b2a45b8549de1b51507306dae2658c50cb2a45d94a8b88a8e512616e5084554f59453d1f08b95e0da11716e7795ea78b3057a9e698a78af47cc50972ec4348f99e0a7b227285644559153c72b0a29ea88c0959574d92e41a643ce52ca45443c4b84088b34ccf05196e34c5398a1de1a6678b70d329c9e85389f14f2dc394890a72b44b85c8cb1ed0f0ef4aca509789f92f2249584494e8691529e12e29e8a8a743c4fc779211ca8f95e9d887829cb912e13667a2a47c26cb709592e25e4fd251152dcaf0ea15e2e4172879a647c5d9ca12e3bc25c9f0d3196364cf15e1a65b92b0ef21a1a67294e52a622b221a23e7792b51c2b24ed0f25c578bd8ef2424345984c4e54f49594e10f13658c8145c46c3943bca9a7a13a5990d43c27aaca2e5b836416c4b9067284b91715a3bc4786996e12e5390227e958b315e529862020ef2bc5951715a405432ba26e4fc9095d15e26e65af211750c57ada14d39531013e9095e3bc8ba8652caeae6112242a68ad47c1de2866d8cb2bc5d83bcaf16e6281ca6d95e2cc508a396e364304bb26c28e8b95d1664fc9089d9de6185784b94e52a7a1ca0af394c106ca2e5d860996196548305175744b48f96613e9f85785ba5a27cdb0bb0b92bc628ae94277a9e9389382bc4f9375bccb4b42ed2129658c2de57a7e1769389745c97872a3e1665c84fc5d8af1028b98612e2ec2cd151b6484cf0a514e2dc578a946cf5)
(br 82
(k 9 19 0x2bc2245799622e47c578b71ea698bb0d31766191722cb71e43593e21e4cc8f09d2bccb10e4bc5185796609f06513e5b89895e6592136c45c27d210af117484cb0b742c4986596a15e204c535c4bc519212ec2962626d83c8db5846510e1b6b682bd3113697844832ac247c4da426795214b126208f523e2423d48f90f56424ca30f509710d33c8784993b3bc50882d08ac834d3b1273d56107923e9886b9421ae47c3d51724e9086b946418678508d719e209314bc19e9d92125e1a6508f54cc24c1e4a1314b90a10812b2438a325e0cf2046b8b72a49908b0c517622e6590227c13e4588128420450862ae235c678af0cb08130c538b30b333c42c20d1727d4b1e449c1ca2cc7943c4f859a169888b8ef135216598989ca27c548ba1611425c8cb16643c58450a7a4382e4408539863c853a2e09f204778cf1ac5848709f1525c51f027d6119e4384fa6285ab213d43c15e8d8b313e394aea6247c4ad0b09f1de508cc8af2ba1a60a11e4c30812ec57ae28ba5e0a90d73bc438af46c8f9466c84d8628bb53c19e438d309f1525b8959861b259a961450a2902b895d1252a51705752527c194629524ad3f4bc16e8590f1525188b92b24e4eca193723e90833cb714e24c698b336cf10c527e23e434cb0892ec224cf12f061a5e5088708956425d4b04495e3c8a327c1e4264cf176284b306ba1a45c27e57996146629b60af33c28c67a964844ecb50af2dc6d8b312f2ec52c4ed2114545c8f9270db53ccb2a501)
(br 76
(k 9 17 0xef49c304af1a6a78c311f3d46b8448a329e14610f34c678855443bcc12e433c9b0579829385194310f23eb99860cf5c4f556449c22a599822dca89011a6578538d9202618364c316e24c679010cf2bc9b5646b8f51e42dc9f16e33c778808ad1e49598619e30ca4a7621e30ca309d96e28449a9e053a92618ef16e9389a8548c33645c84353b2dc43493165284172779466b8204b916628c549ea069aa2284b90d72d42e4cf0b90ef4ecb70cf2cc3152709fa5649c8798617233c549ea43a960609de2ccaf28a31449c394b726c4eccf0d90c516e4d4858cf22c2dcef35c21645c9a8cf23e5982bce52dca385995913545c811de61830d1b3d53d0af1ae17233c2d47295e18a6b85c8d75149324e0c535c618a493b0c50d9514d7142168a894928a5c828d4f49c1266b94524e3e90217227c2e5171527a88b8f50ba0f527eb882bcc1524b305991730c5c88b9ea40830cc12a2728679523bc86ab21ae14e49ce50d72a477a8e9783045093621e49cb18c390e45c22e609015641632251712611c43a9e08953c6796e29c454d32bc3045a89f92745c5088b83a982579ae3d4db)
(br 52
(k 9 17 0x2ec698e5152408619e2152152938939362e44482bc9d952b098a10219e27e628f52a43c47290a6c90104d88b95e6085aac24c433c659521861b29884d84094e698af0ef13e1de27cc315e608988ef33cb92023c831421a60a1e3bc6985488133cb90b713f33c2dcef33e9b8ef27e2049385b8b94d44d47327cd70478a72044acef13e618538c52ca16e698568ef33c34ca10a9116548c12dc4b8930b51261825b93e6b827cd749c7a84f8e509f10225cc10a7364809863c8ef34c6c87788b35c658b50810b9364538a127c35cf109f23643ccf0e512b2045096e40453c14e4589717224cd716e5490ea58394ad10a16e4687793a18216e5a89d22c18a4d8314c129c3045b93a18a558b515a4086b8e50af26c891423c4285014f43d49385c92e4392b0b535c5386ba1a1427798621a3bccf16d1ea1764cc87aa60d313c4388b8f23955d27c3140c3514729824086096a0ef22e394c12e42ec5c8c10af33c558f52a55910f15634c24e5d8b915e2ad5963c21a9d93104ba62304b90d345c7a8304548af3147a9ae498394c315634c678869ae3bd474bc22a6791f1de2dc0d3564e50d314d33cb50ef0b745d150934d4b90b91594542dcac96a1729a88b94225e47c77a76618558bb1721ca5b8a90c316e22a5d9821964585a8e526a246525152bd270409a625c2dc4fc971525a84f91627e26e4fa6a09f0ba0ba8a91229c6795e1de2dc15e5b96a3a8bb8bba7e4ec979266b86b850a2e2e45b85c8d347c679ea9082d4cb04588a95e6b82bd1713e13e5389319e6586796a14f22cc50af1968795226a4489684493e24c4b87288b94f59445d0d08945445c8793b24caf0b722a27649c9f075126578578a796a869ae60827cb514733c35d1708bae64aca789b2a4508b284da2a27445c93304112678c10b515e4da1e7882bc1d4d759435d3528a22e628cf404db)
(br 64
(k 9 15 0x21e6d8bb1364c465847c65a4e1864d95902dcc322a50a769084d4399860ce5b8c50b713b19e4bca916c216a293114228c4b8d324c0fa548d321a659ae1964c4315450e61363e865a7615a10e32c9d16a09f4bc9e893a42508a330c36c24245cc316e508931966b9e21612dc538538b724c5144349091527a28d3b036d4f2424f8a59214fc42c62a5e499ae47c1e42dc43c9f1ac32c9717625a21e6594e0b6454a330cc10cb13e47c6d92f16622e25e6b8a91211a627cb7284679ea17632c2ec9b0c50c11ac4389d13d284564791466180e64549f142a593d12f2ac27cc314613e609ae1662ac45ccb19e2a4f536442c3bcc30931b24f88d9ae1460cf5245190a0a64aca10a719e7a86b83299e23443cc336410e8789f9ae33c930c30959ae6c8699268b9ca9d8a910a34cb7087952678a10b719e7a8d629e214166299260a66c8931149a94d13e3286294213e1ae498b74ac214ad0cf3d47952c2a4498d9054a1e678f51a611e0ca6c8678ef22e42c930cf14e4285354f47c33cf51e42cca98879860fa4f86789310a8582dd531661b24f8c34ec33cf507a90a0ca6ca2e47c87059a1e1824f8ef16e3d43bd1f28d5916d11f4c41ca98a7617d31456cb6a62a48a29315644c45a942292284acb223d4166878e51de47d514bc52426a4992f5cc24e8a8934ec33cb5093394292448ad1ca8f8524cf0cf4ec9390a0974fc4f92f24e45cf5484b9)
(k 8 15 0x1ae0af16e5b47a9a616e61a422ec9f0978af30c518bb2cc7786b869a426d9421de0f2246454895652727c53cb712607d49c8a89336cb69b624c458b72ba524126448fa6b8454b710f1274549f14e24216d27d1535c49a7622a988a39590fa619820e54bc4bc568a127c1824fa9630cac9b224218a14b45c2dd21654d70db53c2dc60860a924852712b0c121e6da620fa61827c6d96a365593c4364284b31de1421de6c88ba7a14678b061ea5481ca578a398635ca3097514c11721170a1126608d92e4598cb0b70b72a4284ef06596e2848b91634c4b8a324c2845d27cd70b911b172548ef0a92cccf0cf0cf2dcf50b709f284788878a13043bc86a8e3d46c986a58152a3a8a172928a39ca3d4152a2835d45304598549ca1527a9269782bcca90a3946184b89da3e3bc8b9374d44d42accb17222a60a4e1864542dc5d8a145cf54848d))))))
(br 109
(br 88
(k 8 17 0x3c88f22a29c934c428cb684f8ac9431a4b68a33052d0930b713d23c67a1e25ccb43ca908b2742dcd310f28c19e8690f18a4b887a5e11628d07069a1e49a7613b34c34c8b11e25ca1027cb732d272941ee4ec6288792d13b0ad25c448d241ccf08919e2b48391732ca51cc23c4f86593a10732cb514626c2a46084f996938fa10d22a4d90f10f21a9d88f13b1f41f52b10f2ca12e564e511e1f54f11721e4542243d86b2dcd309393e3948087511e146878d34c445c9c8a7a1e0ea26e9e91e20243c8905329e4f9960a926c44826d3127c2950107d1172254f33caf087a0e09d28465d3b0a8a768392e11e8b8a3a4e13b34c4792712e53807934d0f2844d82d93a2be4eca313b25c4f52713b13b43c4f52713b4c52f09723cb71732767784b89e872a2e4792b14e49caf30c41c45422cb714e1464f8af32c32c728ad45c0a09ee4549d27c51c42c9f22c4b88a897266568af33cf5)
(br 82
(br 128
(k 9 20 0x3e96313d23caf25a51ca584e88313e27a4789b43c264579ae04ac9943c9d10f28c5792614644825cc3284428998a315e548509562b443c24c348438e64e89093f020cd71945187343c8b952284c508795e284428a315259835c1e4c30ab424a11652c650c61850887a56b9a8a24613e1422fa861cc6182256523c6914322e0a34252b1314dc28ca0854a465941a47353c43cc32bc10b50d3f29e1464fd0f29621e2154706b18a0f64d95229e9ba5a6385b824245c8798a498878d22dca90b3214638a186288f1232dc599523c52d097a9e4ec1f44bc672c63992308950c50ca713b29e568979665799e0752bc56830a7a0b727419c399432466381cd4f286156919412bc890ab28c2b44994326627c858c30934f49704ba9e21c5396710f4fca384fcaf45ce90a594f06b31c126a792e8784580e2399264b8b733c58c4fd3b296126a794326627c53d0b35c0d29d838a8213f57ca5a1e7b84fa8e29e13f4e565296143594a090b515172a4cb)
(k 9 19 0x41c31d530f61ee4f8c494e4bc31cd71261a631c579860c334cc512f16327e6392742c25c32caf0b535c33cc70cb126628af3dc35ccf063286a0873106196628629263484789395e0ce638f618a9784484fac216e31cd70cf1c432c35d4f14f51496a82858638659ae33c49a621274e485832d4114f42c478b71466ba4224e09f28cc50f52561ea6b87b8894ecc709724c1a41a4504930f642c5f0a32464f9960c618e5147312667a0e112314674c383483188332c968a31266bac22c22c221cd71c424caf04199651431c18a4588f1a44ac9f4ec29e6292612657ae213a31230613a3dac20f627a4ea9e27ccb0cb33c33c4e95e24d3143ca908b06110f13929c8b0e66384383d9ee116538a198e1164783c96e6985b8c310b28e6381e8978f26292e0a74e4af04e43096516424ce564443430c4acc50ca33c4d8619eab88579ca3882c8388b6408618638c316a2c82cb0a14e31cc5075204a12642dc16e3d4509a64586293a272578979462ac07a2c23492f34c9096a142045a76ae87a1ca308508e61070a143d81139584a0aca10d1c4164a12425784ed9d156285270a12427a98e0811ca48469141514559964488583e8e60fa4e87a9120d221623cf518423c3dcc712e1312743886388396e308a29128788795e26642c9f32c41c9304b8cb10724c7109f484c5019626c4fa1e2bcf70af25c839471943224f857a62a093933ca94242f658c53d6f0b2a9e9f95e42c1026190b56441ca0a8a09f29c57a4e4c413a15e678a39269888114531450a1e01cc9d20450a1e28e498a70b720e2bccf24621e939211869d9d21062962dcd714f34c5985389713a15e9598615e28e9d89304da62678a10cf2250f029ca159429c8525a0891ecb28c32bc1cc51a1e4846798e1a6286b284f8ad16331c9592f3d450c9598622e4992d42cf1))
(br 52
(br 96
(br 107
(k 9 15 0x5689d0f713a13215a4e88a224b509d1944ec26c24c9f1145098a2ba654b49492624f4e506b13b1962841268790d5244ed953147284f96d0732a44b8549268a8508a90c5264448934f43952d174524658ca9ee28457a4a11613a22492a921944ccaf0af3948a85cd1524c4ccb6973149284c50af13e152498ad0ca3942c249a2a13a5a85a98665872941186494628aea2a9dafa11e2244b89294222a5b8ca95e1327282e69093b5847283e8890c345492a92242394a48834f40fa4baba5a8629210b53952d1d4126358939861424b98b097126a7835ac61524088b8e6b991543c8bac613e5bcc1a6e4bc4fcaea561265cc5b8624b758d4b05787353c52d0f22a99843cc31ee2bc4b85087120c2bc931154cd3b0a49362845685092e2bc0da4193e0ea6189987b1164ea4ed48152508af58c9d893886a76a58b192521a42d530931074ed4165416a4e84ea2a0b51ac4e91542c2848798a24c5c43148a90b524750a1152808cc9492c68390d5b44b4204969522de57854a0221a5748907524c584a142565)
(k 9 15 0x14331c5b906a19162049986b1ee2249f03148327c31d0f0ce25c25d3352443c49887a2a16d2d4be887a4aa48499ca9889183147b9522243dc8b88909931cb552449ab2063ac6a48b19474b45693112616e25c989caa78229651261ee49c8a90722ea4a8a11e266454395272b224e8791224c3943a96309092649c399128b88684fa422568a89095a4cc4cd0f3dc48c2a44b9ca2caac87288a1542fa908731d498a025784f8c70639061ec5b8ea0508ea41d0b15a478b193610b2d45092e15a5784c8878ea28451d4540415a4545aa1e1072d49715e4982049710f18e47847927097276878812dc7784988f27c9d30c25c4ecf705a501284b895d12e3a85489d126228398970ca12e2049d1011154513d10f2843dc8312612e04092e87906658a390f4b44b49f05850f13e40845594b508921e16a4984493e12e1d454a0257851c34c9f4ec8785c460d614ecf705088f3dc4ed0721eb284b89f32c2a4af4940b1a7e45a0e20c698a1a4e08349cb705ba4e41c6704f89e1325487b11628643cb194749c41c7331c19c43cb71567789331509))
(br 84
(k 9 21 0x5848393e504558a749c419331425b84e8ce035a1e4591523c7b8930e60c522c9f03398a5389709398a4ccab35c06710e55841c585412029682e9424f8a73143bc21e458a707319c9f4ed0915a051d070409426b9161368798a3dc16e6b94e25cb51532bc22cf504b83d8972744595e0732bc8f0af26e51c23d3f22e41cab09d08325c5ba4e2125385392610949c838a712620e2bd0f27c17c2049729e43c4fc2168798a4984b91e0fa578538859065b84189327cd70a715a2dc4e82f92623c594ab0298ce24c4593e7a99628a0a67a88590a10927e1ea4eaa610ab186310b50c418d61ea0f21cc438d620c4d09d1842a62bc4792327515017d0b1ac4309d11e1492d49b27613a9a9090532bc2b44e84196e2ac4f9ea1ea428bd87a8d754c4185788613e3985b89f09f20c478870af2143dac613ea08d67b88493540403d23c509ea27e5a87b10a48c2b4af1012642123d48327ca708308743ca7850c7d0a3942439410f632d0914110210e508848a120d2704fa12086438a74ecc531c242133524ac95343c0ad5c53b21e4e41c498ac65651511753caf28a08a0cb43c50422d014ecc502298e1952d15e18a2c28782bc650c7314315234056509c95e4c427ccb1029284f8b08b28fa409210cb1c49c96a8488789da4a2860731943caca24a3e95e16e24c1f4af4541e43e8a70f1040aca6587314e4596a27e07124c13c9b43ca18389414ccc535ccf)
(k 9 17 0x58c4e8c32762dc4ed2715e24e24e6588b85399625a858b715e4bcd712d292274499861869d96a1a61a65b8a989f13a29cc73d4164164c50e206193a0873d43153b25a5a8e2b88610b50d72c2b290d0cb49418e43d8113a9e96a4085a89d8ea27a7aa4228a16e7aa822645044ccb716a6291211607d3d43a89931c31c9713a09f27e5141f54731c9788f2ac29c4e89732c5bc4e8224f510b4b41b4c513a638638fa25cb713f24a578b682e82d58427a2caa7b022da6b4b2ac21e89fa7a4ac97ada0e66547525a5f52109d12610f29eb29610f40f52161410f0b5611611d50d1630e29c858c95a7a16525c30ab2a9618e35c7360429c594891269c8cca622c96a50a1212d31c32c628c718627c9d0d309698a6394e1864ecad10a2ca13a7284ea6a1e4af0c30ab15a2dc698b28d330c750c35141092ac5b98e6282dd0f274212b28999655245941d4cb30aa795e50a0229213a13e4544d98e9382149d049a622b493a2a26453c53c3993a24c4fc939321265a95945c49ca109893a126275011428795e1366282a829c4f98e242429271012bc7285792642cad1321262bcb50b5314c33a430c5784b8d3027c3d4d4af1d443c4da8a49431c58c9696e7a827cc325640433d0f04495e6b8619a615e5085790f32c4dc9e94f2c635c8b90113313130d0f2dc33c49ccb2ac9d14f0af43c18e448639ea18e53a2a04359457953614a183da923029e912242539ae13343c9d07a98e18e98a1624c2dc5247508715e27c4d93a10f25c5792661852c9984b89943ca79ae1029887d10e16352c25c85a7e4e41cd333d4cf2d4f1)))
(br 76
(k 9 18 0x3149d86282a4c719e3e8969662825b88081049d0ea0fa6289f4ec449821013144ecb721d090c72144d87483a84f96f20c3e92f0bc7793a10e808938d62a2538854ec27a20cb713e1468388394e2145a8a295a9698635c1e2305270c70fa3049288516a314c309a8fa4941e43a98a2d4d70164732d43e8618b724a2d4868ea16e21a3a8c218216a618d618e12e618d329c3054501647b0ea5a87910d1744398a849420b51a68484fc51c9710743c53a1262852c16a95895a1a87897a0e16a9f92e182478699de10a28ca730c202a789b16a67852c50420442c83a824b95214653d0114225e12e9f9562165398a2b4112518a13042a48799e6b92615229e80835c69867a1e30430ca88ea14242aca21e5aada0d64050d0a70410f12a460a7615a93a2a049c8943c43d1530412660986434305510b51c443d0156424c5b86089343c929230b740449429d7331c1526b99e1ae12e49cac9ca4d435d250ea31c5088519e8686092728227c5cccf4544548084992743cc31f42743884e8650712d4728755c439454a8204b9123292530413f19e329395943aa0203996a4490102d8971663690d1d4539428495e28216e7887887895e678408408710f112e418ad33c25c7897135cb509d1e22125188a9092bcc3061a120b716a848af34c8b9422a4f5)
(br 58
(k 9 16 0x484a892712e578812ca5a82d471102658f504f8cb20430c3d45a9020b2578ab16e22a262879964e845cf521424a534ae8931f489038b2a0b742c639ea1023d4bc9712ba5951502bc9f0c742cf51964495a789010639362bc4b88b96a15ea78410b549c31c4e89715e594d702d5630b521649cb69ae21a18680a76ca84ed9519518e80927314928aa18e35c578b30c30a70f66b96a20e146938af0f613a2ac5a8af35c391211ae161484939865b82e89396e4482988932c7d0930d74044d50b24a9889687d22e16f42c13e908fa4b442d1731c5985192110734c4b8af30cf510f087986638968a7ade404b70c323c49c7b95e11e518ef13e25a5b85194e2ca9398610f30c5b8b50e66986195e978b28571252cc2046190d2d430c15d012dc14e6191e27430c8682bc4f1eab78612ba14e23c8092e63821ca318e2d44998ac381466656530c25acc96a1466285a96e0971b4af0b525a2dc1cc6398a909ae18e27c27ccb25e314ab424a1012e5b8a31f45b0970e64981cc812ba6585747d2844bc8792708929e24d170b511284884a4a04493eac8b312623c3ea2a22a5695e0a11f4424b522a9884b44e8b720c2421e4832845182b45b10f32c598ef12d2dc8104f8831661f4811420f2a492e10f32c14ca120e2b48a91e15a1f49395e12e10725c84a1e0e6478af22e4998616a1421065a8f2121093154a10920aa3cb2a0ad24c659492044545686596a28492a622762d4890891262044b89d165284b68fa2ca32c284b504faca4085088124c224af1214b50935cc1)
(k 9 18 0x62ab214216c7d2a4a288599625e41c3e81543996a274315810fa858508a082e9421163e98a2dc24e859410b510b14c5846505d41c7d16122e484839415b442c5aa626595214128a43c395950b4c5262548a315a499ae08528a2cd270550fa514a12624d8698519434545387b91528e2288a92154c8b98e0d723c938a9a7e2d4a794331ca495916a5149693e858b30b28f71145c4394b18fa2c26b8b18e6859964bca93d413a9389398a7480553144996a43ca11ca28c638850932b418e5094e1ea35c9d30c0893d4c70b533c698499860cf35c9d0c30ad1664989d9522d44284b8b714619e698c30ad31c35ca93d51504388f3d4978938cf20c0b533c639ea0c75fd3716349c49cc30d309733d4f27c18e7a92f13e29d2b42c49c21425cb50a4a764c49d28a618274cb13624a4cca11522b4174890a924cd743cf10b725a13a6583892e23c4d84c4e5051cc343c2a4f727c4b92618631c7b8971cc2744b89393624c7d08929211513f21e49ada224314315455242d08915412e30c498b74ec7d09322a42c4ea6212e3142a4a287d24c25cb513d27422c5193e28a569966b98209d1a613a34ccf09d31c2d4ab3d425c9306b93a16a5394509f2accb0a30ab1663e9430c709e30c1e89792e13e4bc4f48905714e7b89d35c4bc6b8e65a831c4e8aaa2834c830d327c1f4a19472566384e8448a72d45b9ae7a94205944f9412dc678fa1cccb0b50cb5942d87a8892dc5089335c28a6796627e1140d65096a4ec9682249f13a594858a713d4acf5089514a098e5487b86390f12e2ca2d45484b93a6b86b93e658a2a5a16a5949330509))))))
(br 103
(br 88
(k 9 16 0x1250a924aa385989b0d92b441c4848b1024347784495227a59a761162ec43c9f8bb1669e8ad32ca515911f0a913e25c25c7789d20c27c9c9a62cc56a762626c94aa78418d31964385489193627a12e22487841a0e8688788791254a7645c1122989aa0e24614c48c9aa0e2e86994a4c44349b27c152658c50fa26c2944b90d20c4d4418da08905d1f43894a1528a97624624622e41c5d31417f25c918ba8a8389711129a8b88418891a44cd072941a6628a52fa9793ea795e28e4d45689a95e12545c5541c9f21a4c4af0af34c43c9713517615e15e2a8c512e2949f5cc4d4435073655906d087a0e4f8ef2422cd1f15d15b4d4a389a8bb14a2b4d90bb0aa9684b88322a5782464f8972bcc553c14a28ea7857a0e418ad04ba2a0da868812421569a8c514a4f8ef1669d97225a32c4b843d0717623c4b89b27e86826cb182d95a40a2e22e25a868cb18c34cef16661835857ac6106598ad28e2c6286578f712e2e21121c52126a454bb15a8b88b8a1ae21230a1a468b84ba2ab892f4fc5f42d46905a8e25d89193a25e3c84b9129082ed7151c29c45caf1761e53527c22e5a81c49d1152665a93e25c27e52d1751c3dcad204f5)
(br 82
(br 116
(k 7 13 0x81030c813656313a2bc40456a9e0674d434c691c5712bc5ca2e15945d2f13f1eea285d8af4044c465a1e1874d50727c2c68080e64495ea785789d9962b45d93e2044e49d89f2e42764f98690842846c791852424295e0652bcf1098a1e4e87892615e32cbb13522e1e47888b90246c4c50f364b311b28e2ecef)
(br 144
(k 8 14 0x4f8ca16e13e42ccb15e6b88fa7211e13335c579611945988927a9d89d93d20e2daa7a8208b2c625c6597127c0e24484586b2dc598831020d2659760c256a1213b58c23c499ae2ec9c91f0bb26a56831cad27227c5d9ea1ea0973d4638bb0f51a56d16d4ec2ec568f534c710a78f515a4ed6d0a720c9c90a5c8458b510a31c25eb686591624c468ca23c448b34ec585090970972bd4f08b2120c66ba365486394e808b682bcd758cac82cc21c710d257a9e0d631c5984493e204f50831ea2251f1014ecf1)
(br 123
(k 8 15 0x1394ec2bc9c9ae2040694b4d32763d481574690ef4ec4e5850692a45b4ab0ef35d612e41ae8d89da1eb8832cd729e4954105ca7642c8d8cb10f2bc09fa1eb99812a41953b196868328b92047aa621de1ae1269d9524c8505710b30930fa9d92d15e27e659520692a4610a91e41e44c4d32e4152434a2a82184890f510d1713d4d32821a44fccb205090aea6221e208ad09f16643c8b840ae241cd310f5b42a659898a6a3bc8b8ca2e215a328c20b31949c8ad13e0d2166b89a6b085c4830ab32c57a826c8869410bb27c132968af31c24c4fc8b9962144fcb6a762c6236b2a8212627a53c448e648caf2a42822bca92cd01)
(k 9 17 0xca1f4478b31360ca12638a7a5488909e84b8e254a1225e0c2b89b21523bcf10710852e4811636345b5391095c43bc538d917134d4b0349a60cb205711ae17253aceb085c4a906c95229c84a1e1366bac22b42c9029e80ca389523652f0338591724089917142454b221b21022cc778a95843652f18446c27d590d92968790d0b8a96848208458ca2cc4d95218e25c549094f53105791625c5944489da5e26ca90a72cc27a5398e15225c638b352d011e4584988989521c48088ba025488b9e22025386c8a920432c43cb51b225c9f062952a082b48134c1b2988710d9204a08a91e2404c70a095230d0952c1a684a1a0d352c8d9de0bb30c5790113f2be51d3f5ccb194121650ca911757421e40424cd72a5530f51529a81366c9024c43885d9521128098e1b2236849de9e841ca911712e5490922e498bb5cc4fc5da86176618631a61712a44ed011a64c55311723634c810890af1761128095220469a1a1761768d9de978d61022122e53f1353c42250125e1231235053f2c650ca90f107890124c3889b2a4a088113522d530d321e2829f86c8a91028485d8ad46c204a0a5e1528096605152d10b4ec855b42e4789a61e2584d913d47c2cc6995e13f42cf51090b7216b3a826382b5093bc87))))
(br 52
(br 84
(k 8 16 0x92a9231c53c53d011e229e22e3e8ad4ecf70329269795959456426c56a428a8a9a621334bc524f74945649e98a5794504ba0208a4fc808c7514434f71450942dc5d8ac95e928388a0a7a12652d0131425c4347b0f22644fc989162622b4932d427c5da428484950928a2822bc53d011026285a84295e5689093f21243c24d014ec514bb0c718a4d90e1162ec5789d96e22ea187ba661615f45b82bd2f16e27e7b94b1956524209f9ee6585dace2bc5b85ba968a80e24b90229c4c8870408fa32c54cb722cb503c8a990ea594709912621c2ea7a1331cc8d8af4bcc535c09b52c7b8421e45645a93b32a21a1492ec5689da72c7a2a16e6ba4214414f24cb524a15a8a8c22762d453cac81ec8752c21d3b16d1a54542b5953dc90ac23881954f056a429d9450a790e4854b0918812d445d253dc1ac438f710f195596045245b48a8bea9e22a3289295a7b9450ad1e5310a9a4a654a29654bcb9)
(k 9 19 0x31c4521a11221c9087110210e6c810e7aa4278829cd91e42bce927427c484579d2047cc310aa29153a43a4af0452647a8264451ea8498e0c33a5171093bc2bc08a3d5712ba638931de6c95a11206d045cf156456493214af3a44e8810811d24d89e9ae2822bd0914118e4c845caf1328098a0c0a1a21c810970972ec56a421ea27e1749f0d622430c8727a1021025da4222e13f484f509f4ec9884495e45829e4393e2244fc9714e639e21e41e22b49f083112639325a840859c794542ca369491153a438874a465642d4314e909b1ac184ad15908752c2b24285510f2cea294909f314e960441c878f24083683d5612048a945161574f731c20c358b18ac90674836a1e35c5d848c7916ea38ce3c90f1ae13e28e7b90f1ae278bb14b1ac56902056a2a314b290274ac24bc0a194f584813dc43ce925e38a2e12e2ec8d8a3a8a0a4ac240a2a7786989713653d0d027c4d9ee13ea7a1a5141ee86916069ae6869021ee4bc63af62ba4344bc9f54c22c5a4ae88127c2764098e9f827c5314711514cc70ca21a31c9b524454ef4c429e4f8bb07b4e44ecad0a496325a12e5a9762b45649d8bb12647d392145fc56449a924e42b24f8b72bd150bb1262045b84095a4e42da5f47115a58c5d93e7a8568a48b7454d7484b9))
(br 64
(k 9 18 0x27cb33d455824a42a92548b515a0cb10e8a93d25e5588a85da8a4989d95a26622a4996e14524c1f4cb314a910b2d47a9ae0f51e4c308386529c5984995228a4d8599ea4c86ba4216a35c0932a4d713d4c44c8b50c530c6b13b18690813d524b69526b89916a11b2a53117425e0d713d210c72963596a274f513b0bb35c4c86196a13e2cc6b9ea2923641c53b1125490e788a48a2863a6218e1f49912e3145d98674815a8f8cb4942cc4849308732cb50bb0b30b632d250cb1315c4a0a8a13f32c2b4931121f42b4872d4a909936413e9f8972422b428e4498e7aa1221e4d8a912e29829a8e56ca282b68794719419cf5136a584b94527c56cad0d935c4c44f8878ad2d454a5e15a1064d89325e25c2b58d13e35d211430ce21e21e6394756456863a9615a77859c452a416c8f8639ea3649f0a59b26b84f88d9de97822c9f1152b44bcbb1ae9090e06721aa384d8a92ce8789f15a35c42c224c71de1ea3649f21c2eca88f50f52d469a5e15231c34c8303893e1a65696a2ec6ba422786383c8a943c43c63ace10e6991b06390618e56cad13e2c68788d89895218e878d951445c779a6126364d752c5d85a8bb23634d2f1631264ec8f8568c73d424cd74846b13b0a4a36a289796a16a4c8c293b0a2926a4843c5a9455245153b2140bb52485494292b0aca2ca5142acb54b4650878229762b4604b0aca4284f84f96a15a468bb2ca49a2a16525a4d8a49322b4b1856a7622e4bca29261de45d4734c09717327c5313635c4f0ab1662c2548ca6c85686393e2cc51d1709f48420c4848b95a18e4f945156b19ea7b85394f06cab253c419360f25693b0bb15aad89f1560b313e5d84d98e1e5311311b243c97063aa625c3dc9ba92123276638b3a1e51c2ec51cc721ea9b0e28e18e87ab610a5682768a98e4f8a39de0ca58c4f89b29e8b85d95621e2ec4f8ad0ad574b39491dea2b0210a15a4991f0d34ed213a4b9)
(k 9 17 0x21a13e7887aa4244853871364364790af24a0f609f2bc6510a0fa8aa9e053a7a45421e599ee4bcaf4c41f54513f1414e48494713516614e429454042bc9793e9d83dc9c89aa022024c52f0f22029095e0a64294517c2365794521c0fa5788f0f726a0e69e87932c4cc194932dc2627ba2a6b95215e7484f4495091ae212439522624d4790a94843882a498a6a594a289f4041e4989d215e0c2164c70af18e9a8ef0af2a4d92b430e27213e3cab224d350d757428a4f8428b712622a4f9ee1761c4b31350a23dc5990ea883896152c22a6b851c5315610f24c545474544d89f95a7b8918b728e2a54504545fd0f5ccf70b31e427d4f56413ea58ad2c253d354c443c4d5510da1b222a26a6ca62154368a2104e9051d7315a515310e25947aa5e13523eb18544ad45458cf504ed5d2b45905793b15a9a857a2a3d5390f51a60a68a9760ab4d40e42bd2329224d1525e4fa425c824a27a8786ba36548b50a9454af0d707d2bcd90c50c55b48682da4a594594ac95e15e5aa120af424f502d48b1b27b85a85c8b6564e9065424af21a4b4428d927c435490438e928a30c6b93e365350878af10e7490923626a0e2849b22ce618748d92b428a6c8af26cb31150c54246c9dea884544d95222e6b9470549de2bc7a8b318e2ce9190d4242bc8496e2762bce950424c868499861f431c30c638e61f45b0c30c52a49a8b521c18624c5ba5a4d852cc535c1264bca92924341268496a2dc3e83e93927e9a9592bc0fa5489b215010af0d905a9152ccaf10aac8a78c30af4d47d13616a6b863a8a12f27c3693512f45cf53c499)))))
(br 133
(br 88
(k 7 13 0x59a1e41c3dcb714e528f50a51ea4f99625c9b9168393e24e4b893a2e43c4547a8e523c1ea4f8b1a4e6588b89f1ea5b9761b2608c513109ea7632ca712e0a14ecb70cb16e4387288f96e23e1762b47292ea78958e521c41d2d11f29c23e4bcb70b343c224a74ecb934c2c62562cc9fa3e13b4852f2042ed2709a92e8785644f50f2563d48145c12e8389596e23d0d09d8f525c4bc8785993d47c93895a765b893886a763d4a7394c3)
(br 97
(br 64
(k 9 15 0x12e4ac584870934bc12b4bc872b431c2847890e3053d09726c29c4389d96e3581e55932c394a489726a4aca30bd9274bc21c9392e0d66385d8639ca2b42ed2f0a749ca3053946af82d4e50b71ac2ce4398e0c15845252d28d0f10706b136638a71d29f85e18e14e9592f053a3e8b89092f09931d070839a69f85391f12f4ac3953f1764b84ac971766b88393d2561ca7a93b2dc26c7293f0a71368b85ba5613245c2d4c74f50f13c2ce5b8a72be22e2c68396f34c41cc70e50b72ec6388747c0ab31c43a5610e72a7e2962962563944f4bc3a53f10e27e47c728f24b85981cca74bc0e632c7925c3583c98e0e243a1e2f86b92120e0a73953f17624247c49ce50b54fc47d2331c13d43cc7176a486393f5ec13c29d3f43425c2b4c72cc13d3050f11f31c1963c92e2865d84b9d28b91e25a41c4acd30bb25c25d3f13f04f4aca48ad43c13d270989431272845698eb08650c126c6b1a625d4b05d9362c68394923e2865683144f4ad2117b29250c9f92d06c9ea26416c9b20eac8568b90c726c6ca9620e2929589b4847917b48c978bea0e0ce9a84b996b389792717634c91abe20e32d630bb50c49c8f9490c750c84a4215a47c4da9613209741cc516aac90e18e2b447d2704d57f276938bf91f58d071074bc2e42e51f2dc5845c83056125a56a1e5184acb722e49c4d8ac92758459cb19271634fd073a49f)
(k 9 19 0x23d2745c5b824c23c9912f25c790752dc1e48d04c96a43a1e0b720e0d2608349722646d4342c6ac829d592cc6b8c610e3649089790726a484519261e4485230b55644eca58c11461423c96e0972e42849088713a5d86c9462b41945644b92624224d0711f48c22e3690d2425b9824685a8852ec5b84996a2146c83a9829785b9721723045aab252c0ea508b51262e44e8d91e42ec3c46c8721769190e1822d43989d1ac41c69869a3e49c34d3f049a564b9d23488b851a0e12ea184b9591468f8a596e20e26d490a34342dc51a5624e919324f83382b29a8f21311e55d0974843645c94626a52c4d52727e1764bc8f8b1a2e49c9faba1a6909d24f84fa1a528ac85c8d921423caca421652dc871595f421c90842a7a918508788d9172438ad4d412115a43c6b2462c65d94227448509056a96484b908f892a765b91530441c4d9b20a741c2e50f176ac91a0f225c5182d4b74847a84b52342424650a021424857d2920b725a3d4a4942304f114916aac8919b2043a1e52c5184393e4843c93f28443c9d15a9a8ea20e27e2b49588fa7a9184b08f93a21428c7521a5b89593d0d921d3526452c26c3c93512d28d0f078a1e9f92112116e28d1f07909d0f2908789462149f1211724046c8f11324794a6382754111a0c74f42ac4f88f96e26c8d15a6084b9d20613643894a1060e24287d121184b9095a425048084bd2b09393624c4b8f2608ad0ad3a425c74a7a34819cb50f216f11e6994b18452d3f0790b734c4f24e2960ce9398229227a21d1f08716c6c98e13d43ca30b72144f42f69ea1e23c504f50c147c9f897aa210e20c3896a27c97264e5))
(br 91
(k 9 15 0x1090349822945151f10e4c418a9088b1ca2a5092ec102728650da5c84f9210e52561ca495612ce5ca763d43dc43c9984193e13a5994a09f4cc59c4fac60a9294b349c2ec166749ca4384087b91f4850932c19627a9d859942748b19e20b527c514812421421169094a2cc72a121ee0a14aca50f14d486a6210626e9d8b34ecac8e522e878958e559426e87a5a14f4ac484ad4bc1ca40872a561029083691629e59a3e5c828412e4093e4f52b0b794f25e5c9ca14f2e5353d42e4848a113b2cc4ac8788b0833947a87a8b92cd4f0479ca48459a5e439a614b1a62ed371012cc3dd2307a92b28cb79374eca59a626c26c51ac613658d2327c1634ed7f2568387aa2e16652c2763d4a32c64f891921146b7a4e12117215aa5a761721e5450ad2569889d8aeac627aa294d4245345c859a8a4eca590e2c628a69856a962b652ca33d42965194d27a93a3e0f224e2e8f72b21122cc508448fa2e452c9b15d4aca309b14d26e51850a962985284b4b2a7a47d090874ec47d5954c4242955927a172439a68798e14f0f529e16352c9f49c8308b0a9841a7a9d8cb39452d17256878a990f2ec02a45691687aa69e89f242499331331332ed2f052d3723c8b84fade24222c52c9f53c30450a1e102172728b793e45d2f34cd7)
(k 8 15 0x12708709f41ca313f12628c9992e05185327d1f09f41c54c9722e5d8438a913e7b849d21091a4e43865a1214a7a90114ce5246659071234ac2b284895a461fa7e15a7b87a9630a549ca31271232568489e246112ac92113b10e4f44eca32942b495a6215a938958a990e7aa3e2461024d45fc8490754c2c684a467b8535090f11527a9461464240f514c449524383dd632a64dab208fa4e4388fa129093e6384f8a74bc2ec49ca720e041996548991662b45a9ee2e441c8b9271233dcc123c14a102938cb25610220c52a764d432d33126908478508d917631c6590220e9a83194a1722d55f1267b8b1858d2723c63a7a14922e5d8498a54cc24cb94bcd7))))
(br 97
(br 139
(br 88
(k 7 15 0x6085092e14e58c87843a5614e3a83888315943c9704b8e25d84395a1d625c4184d97625a87887a4e5b85d9071ea1e4b18ad13d15a878eb23c8107910e2744d49709793a1b43c91f1825b96620e578b712e12e53ab22946c91f15960429c6ca4e1d629d2b1390939591a4c08a54f4af10f26c4b44995a08f2bc5d84792e11e2044ba8212e539ea728284eb0a711e5651f0b72b223ca195e49cef)
(br 116
(k 8 12 0x25abeaca15a9a98e294a709f94e2dc29d1f0c127cd305294e578538b704ca3e63a0215629c31d0708fa564f8598e52bcd906c86c98e408c51610813041b4c72e4204204d315e2927890a126404b50d9093304454af13229c8091a1e225c25c811ca15e8094aac840831c57a72304a70a70a54f4e50a713213d3948114a62818249a0e4f816e21d6524c5087783393e29a57b02126a484994b47d2b3ac284584264d91945850113617356c5854325a136a494e0a759c2bd01101284a38808c52dd3d0a72b527)
(br 67
(k 8 16 0xc735c9c92711f58c20427c753d41c431ca125e56431c48c9f484564e52925d8ad12e29c5243990a47c2d4a10971ca2d4930399267a9025c8508509351ea3945da42468c08508e524c9913516a13527a6389f28447d4712748c28a7292616aaca020ea234408a589f902284f525e0b92044cab208526443ca10812746389c96614248c8d4f420427cbb15e839b21021ea274991671252ce408a293f2867a81ccf552c90883a925085094926c20459d070814acc51490d22ca256a48a389f3d48109d264b51650e228a4092d2b4f1)
(br 60
(k 8 14 0x12b58ca48f50a124d610812c2c8829c56ce52055916159c2052f2b45c8e513527c5094a5385391a26a3a85c8971ca4083d4a12928a8508d724d210a10b909d29c4b9022bcc513208113c584e512e13e13e4988145420419565040b2a102ac8ea28a13227c204755645246589352c452420cb204498209327294e608958a28a54f42e29e80e9071ea4087528443c204d713f25c29c3d88331c5985091e2bc4fac212614b29c50a8e27c919820ce2e2498e50d705994a23d7124e3d48114524e27cc14bc21e16125ca513e23c810712642e45984693e394c1564d905293529232c8fa8a2bc594578cb2929389389313d48c5cd475b447d63029c499322d447a7a19424c9b56501)
(k 9 16 0xb705d8b51ea789020205490b653ab260814240a9a067204710f6264c50bb10713eac8535454ac204f5364136aca021b228aa68c1202292514b90b95b42046c8b9182ac8408d91727a9260a712e12e7a83e97626a469721265a85b8f50ad4d44994209f41cc50a126aa49069a8bb0833d45691a3946283d48d3c409cae68a94226a568509ea394628ea18e17625cb915e284a5104285010569ca22ab09491022d4c14843d49a8e52022421650ea40982081284b518a2024c8409b227a7a14a6389f1026c8539322dc204ad202143204b50810e508f2047794a51c36493a6a2dd3d03648152ca491e202a1851d014f452d3531c4949e91f2dc578ef0b51b24f94216139435cd303690229429ca116e6384796a04698e1b4a1274b9035c8136409d43ca723e2dc2dcef10f27d4b1762bd6702e4c71ca314811322d45d827a5390223c4f9b213e388af04c96a80ab205b1ea4087118a0731e2b893a1ea5a8ad0579e21a6409322e42565d88f08149c538af0d315e5b8f52842742b25789d3948f8bb145285014bc3ac29cd30810a129cc714314223c5349e96e13d284812ec1d420d352bc0f51d4a111a1ea5249d0a11265a8a194926c569e20e220e1a6a1942142ad88f9432e424c7a8cb3022bc2852d5849e94a0c7285014846b)))))
(k 8 14 0x2b26393d05bace4f4439ca54c21c6393d15d28d2b0a1ab228c9f11e3a45651f27a638afa1aa38a188f2b20d959c871613a49e91f2369f8598ac92108f3a414ca331cb3823cc721c4fc8694e1671caa18a1a421468693e09dac290847ae62425184789f101585591622429e95e938958368578bb2c457d2143415e958e912b58c15e5d89314e908afa4e4f86c8b188fa7251853ab213529d2109a94211e27ca327a47cbb0a288f2ec428b53a4c741c2b22c50d12b02c5734555f11551c9e9d64fc5cc57a4e47cef))
(br 105
(k 8 16 0x1ad1f11f2562c617d590a143c97897896ab2439722bc264e91122425c94b0b95647b82249f11611286962348498b92960d22e4b11653dc1ca34a422ca0ea58ab2ce82e422c579622ec6909d5c4a50e5172978968b115e106508cb14a2cc871653044bc528c11e2a2a9e0ad18220c2bcb914aa784f92f25aa288789f25e4f4a29426b87b8930a79422744b85c9ca29c24c25d4f14e958be126a382c4a112b24c538959124f82045c8895952f1390b13944f8932bceb)
(k 9 18 0x2847884e982a38bb13e53c528f10a55152d12d2e44b4284bb1166b827c3c4509d6638b90d70c73ac7ba5a14235cbb60420e1425c8224b94b42c22ed2d49cc712135d630ad8b187b2e4c70a135d731412a657ca7890844a7a6b8b193e4bc589ea32c27a45421d2b2827a89b0428a11213d4a798e2c4b910f35c2e4ac8ac98a2ec6b89e9ea578504af12114f1393dcaf08952c3d5270af56421c594f72e449ce931c514938af3144842ec3595e5947a87aa966bac61960908f753c8f98e5c8508659766b83dd390b15042c6a7ab62f69e8a08d754c5c95e12d23e3dcb919629e4e4af56429e4b83c8c7a7a3dc5881429e98e43aca09f584788b11633052d49c11e22cd705c8d223e7883495227a2c6548b9234c715e27ca08579627ab064182c45643e8b93042ec870bb26d4f1965140ca5843049b0c14f4e50b2ade958594e50a7a5a2e29e96116f4acc554c1814f4e506d52c3a4172242749ca0be5898aa784f55f4ad730a998a09d54d2d51c504a394525a4ac9f0c10fa112478b107d284bb074902242548a793e2b6589967580d290a9e08953c4e96256cf502bd2153ca285487a8b78af53d2128e4ac4847910e758a984ad455bc53cf52e69782741b8394372a4eb29e19c97a9618252c1ec4f48d51497a1e6b9260b9314172a983a91a504c702752d31d2710f13e514cb09f1961d4959d60ad2564694125e2c44f9ea598579590499ca5c4394b895e51c959d61624f85797647c23c9e8102b0a4e2a4484b914f3c52d2be14753c5d8852424f8c4890aa659449ce90791d24f8af9ee5083dcb947c034936b78834844f44190110c8f8f72bcc70594af0af4b4690b114749c7d14f12d2bd5928a2ba484508af14f4b4a29d62ca1d2969722ba8f9823d409f0f52a458959484af0b10a92bd1b14f0a1162578f514e2ec574b7a8e28eada4e1272745289f12128427ca396215f5c4a93ac4f54532d23))))))))
(br 154
(br 121
(br 82
(k 9 20 0x8f8e710b24c39cbb14e11f22c49897185311024cc25e44d392844bc4099e262ac829c2265d91b1a56911f0bb46c8907792f2ecbc91f56c9984f8449561aea9a162b69c84f83299e0cf2244dccb47c33cbb1274cca905d856a3e309332161161ea204d3176448ad8b0a1647c7a93a5ca4222611f45c5592225e1ae899421728785d88991718743caf9335845845846711f28cb904dd1322e102878730ef2ad6124422e43c9110f585710ab1041562e5811455904fd1b2bc9b8a944c618b333c27a3994f3bc9588d88d9529286687339c35c8d8a90bb3bc53a4e0ee39c46ccf14e9183988d8a2b4225d7515f5e4ae8698c3196b482a51b5c51f061a8e4f4b892f43c4f85c90f26eac82f86999e166878ba88327c2cc4fab22ed0b4c4d90950bb19e6c85d8cf2a40ee6c9861520a935caf16a2cc2a4bb13215e6c89389f30c9d0b715f1b25da6e09f2665d8af09f12a6185d89715e6785da6e3989f8b31162d45486d8a92bc2bcb701166ca3e4a9171525d95619613935caf14b30c4bcbb07916a15e5488b12e67a1a808364a914e1b64e88596522c364b30d91868085a85799a13e5c86c9661422164196e146334bb53c21e21e9d854a5a1a56115b2bc35c678c34041465c8b33644051f0d923e27c434cf1170cf435470cf17630d0108b1b6b2ae616a2ec4a84096e2cc47c6c972a78ca21649c27cd723e2bd2b10115e2cc5b89d10135c2cc5b84c9866781a4cd2ec35c598b713a548174ac97629c334b314619a6b8358cd14642cc33647705d95229e1ae12d2dccf585890cd3645c8908d319a2ec334d910f33c8fa720bb5145c8d724e17647caf10b4ed69224f1)
(br 58
(k 9 20 0x1a42d4d713909d2a646c6930c5a4810668d31272d50b1de25c1565b84b84b9a6a986989346d1f14904f956435390a112225c57ca893e2b2998938f5524892ec1224f8a09324e82d42d4971222751315930c4dc4e89916e7a99e6884ea2aa08e61c4489511425789394b32c21e45c7330c518939661ce5d851855d5954c811130bb146409752b2335610cb1a628c6791305093e5d8d70cf335370519763347385198635c49c7789322e142334952bd1b0d70d124e18698a5e186518618504af13f25d170af35d1309122e26457ab21ae126578e70d715e2888bab2669566c82dc698ad4dc49cb31862bc2dc1a25a99609f49cc311316330cd90c328cab09f14216a4c8a31a60972d4d143424430c5983e96e4c84c9a20d130c32c972962ccd92750104894f112254699311b227e4eca784fa3e6595e16e14e27c5b86d88f8a7454af32d270d904a94257976093a2e2724f9422441a54910212f27cd90a3276244992b209f284658cf12119e5796a12e2dcd130c14e28c4c8d930c264b5115095284cb0508d215e4c96e6b85d84c847d172244996e43c6b82dc9933c5942551f10d54429287a7a14f224bb117364af334f1)
(br 70
(br 108
(k 8 15 0x950d112a27cab08f956898cd32c12709f47ccb2aca987395146c78815c49d3315b45c4999a28c97854c5744cd713113a02895298a3627a334f10cd22c4bc9f33c33cd32bc07343c4993e27a5e0e64f9ae34c4bccf1ac4bc8714b2627782acef0a12a26ba2622e126898cf22c33c899a22965448990210212e6b8d111722c7784b8af33ccd2e421c4c43988d9512e52f09522e5449e8870b953caf0a13d424c2b89711b2bc45c93956898539461de0e722c3b95e33c4b8a33342bc938a7972172438f512a4f97613a27c9e821e9793ea18679433443944fb362a628a54c8db364a82bc9513a3450104b95628446cd712b27c58c7a89d29c1dc7a91b1e2578688a1584524b945cc3)
(k 9 20 0x1565d91f1150e62045d87a9a61ce669120cf26642c585153344e93b07319a989270aaa3e7a809749c9d2bc2bccf23e4dccb0af2eca9113089aa22444599e09133cbb08b34c244509513342bc5cc498bb040a261e4cf14c312a799a11527c454cd58433429d4b4ac2e62f2a592f1ac6503589799e549132b5310a89121a6545a10d211730c6793a23e8a84489d22a49d991154e439c7a8631431a63346916613e4988b152bca425c82750f23e09d4bc54c44d4512113a9ba3e1768b887a664f857ca91510cd11b4845c8669022651f0a321a2e53909f5048908da261728b9261769e933055af253c5c90f42cb70448b747c224a10cd11b44c93131274ef0bb24227258c9f8a944c44d0d09d09d47c4c4bb2921ea97a1e12230c24cb92928d99e688a489c8a344c4e816e5d9a21964ea4e14647c6988f97927467986099274619ae1612241e44aa1a1a630c9909d2ac5695e1272dc44cbb0871132bccf0910ab2bc6d94b32c2bc5b91319e4bcd72a5010af142242352988d712715e5b8d10879b60d729e6d92124ed494b12265898976548cd066b5252c9884ea425c88f836ccb1322ec678952bc4881124e96e32cd70d716e46c8794b0fac093128a244cf0af1ae9382bccb2cc688989765485098613a296a89612e426447c5d91266b1229e296459271ae172578a30cf24423e8b99a9c85389e95e19619e40449cdb2bca91a62625d84f89799e5c851850a5e4f4c31270a8a5e5c8c33442ec46c9311b33ccd524f1))
(br 76
(k 9 17 0x598ef1ae4987795e12632aa21225384982dd5142c3bc6d8ab2822cc9d08f9269c825d131863d4cf3441b4498890a7544a10b32a435c2bd1f22a2cc6190b0911a26784894e1a2508a952450443c7a94146c5995e274cf11b2845188d8b32a4538ab0579511566689f16656833c33d0f2cc518ab0a327cd11a615129c29c5789f0a71ae27d4527e55844c9395650c8a90f5f43024a8d10a395712f56caf9411815a5bd174395652a28d847caf21ea98538b313e4e9866c8156578a312e5b8b304ea4e244679a22d435cd309713a23e398a315e2ac23e27d4515e93851a1a61a0224e2e46b93b05190f30c2cc4f97229e6793d1b68a82bc9793d33c4bc6989d15e28cc309d2dc34c3684992f15e4e8689465c88a1b61b22e45b8610771a22bd6527a2299a06691634cb706b8e634cd913e284334a314e16e548669562b25992a19e29e548d11660912bca29ae25e1a25193d0a3274c314b25e564b91941a4ac81ec3284a9124f4a799e57867a3e19a564932d4f1)
(k 9 14 0x21a23e29c858b999ea8833d13216b0885a5619e2eccd0970d727c24c5da9e29e518518a158429d2b45421e454a72a219e4f95a0552dc5a8bb0552ec698cd1121964e8d2b4828cc31e40cb27cd70cd45421c6b99e19a448f52a4584678f556447c67a7669a3e23e678859ce2b27a8b09594cc8911f276ab8cf26eac8a108939c34c679eaa8827d73169194b0a2a0b722442c930cf27c24c8fa2a569729082dd1f03c9512dca4a1609f21eac93d10f2e45b9760f519a2ec624b55442d45cab21de27d492240b927cb515a4f44499e19e2cc2ec89274d109d15611721e599a213a678a90cf08b2ac5199a1a22ac4f8558878cd2266892a29c244a90cd284bb0a30d109d254ab09d2cc2ac8b8b333443ca70a48be25e4f9426182a8cf12f16115629c870d607b2a2538f21ce35ca304baa2b484b8b3146688ca5c9b20cb49c27c878a494e3644f49109f2d4c30cb0a713a6196e0b52445499e21e176678254892a25a4b71b2284cd04496e3344f4679861965a84e9152a430cd935cf1)))))
(br 115
(br 88
(k 9 17 0x8f9460ad33cbb1ca27c2acaf0831de45c4899a0cb2a68a90b10b5e442c2ad155641e48aa6e19e1a45d92b4341ca57cc316e0ba57d6916932c67a360a74bc8f823e65a36af93b0cb27686841877196394ab07927c244cf11b03e95e679765488d8418bb15e5444889f43451ccf23e42cb94c43d428ccb3d4be8cd0f527aa993713323e32d1b0f519a2743c8ea19a618204cd19e5cac6047c8946c29d373344dc9f1862e55508a9331cc8f8b94e44cc8584dd3d55c55ccb066902102206aba6e19a8d8ab2242869e88d91226eacb321124c4a7898ab24dd150cf1ea2bca91534e410e25c5789f1c4b92ec2ec3d4b9395210c31760af33c619392ac2d4248578d253c33c79067996548578bb2250d13a19e0af33ca94dd0104883982553b2ac8b91b2bccf0a532c27c5da4e1760870c633cbb46c46c54c872d44b4679020952bcac96311f2ec2bd1b2ac5198619e27c578972e4e90bca8213e13e39a6227a49d5910d53c28c2ecad0ab27c598958a329cb90254548754c412a9888b4ad1b29e0958e25d94f4342e5172bc1062e89111a10616346c8b1223b88708d8ee2b44394f24c15a5392e1062b4a30a902ad2b46c830ea5784ac4ac7115a4588708317277851893a3658c77159172409766684dc5d0a793d2545395e29e4389e94f2723883899a24453cb904f972274ad33c22a5784ad2f1dc55c4352f2862728b8935cc544538958ee24d1b08312625620c7310215e45c8d9562364ea7a23e1dca330cd9)
(br 82
(k 9 17 0x498c22042eca10538af5a429c7baf218e8583ca661714cd39063a1633c1a46793a5c8328a10b91ed1f0930f726618e85ac633c55c5784c4cf58cbb098976b884384ea6624c32c3899e116859ae2669c9529089109b851a3e4f56302e9225d8e517925615a2bcd750cad92b0ab08b33d3d46c1764f8cf42c49d251631652b4b994f044b3a9582bd2b4f5175042f22f29ea3645c8fae228453d4f2b23347b92f2ae91853d0b49c48cad0c74f42ae5d863b4e172ad8b894d48c7b82546715a67a3620642d250a307346c7b93d2b28fa620a1aca8b881a4a47d393640f72eca98b515e435390870690675e47931c27247ccb03f15947c5798613e2a6618f227226e3c99e4882bc8f92731c5b863a1a32c40c5d99e18e12731caca421ae49c9d93a5f449c4f5212ac5650d624624758d7063ab22b25ba4ecc833d0b0af45c15eaca1aa08518b194f3026395328218eb284bc6d8a34357d4e4890c708f98e484ab12121a6b8858d723e4384b9731ae8b841a7624228a47d3b0890fc19d1732c2ae4848fa6218ea7855996166a2832a7657c4dc8695e679520e619c9787b51451a3e35c9d9270a6a9e13e638398bb47d0b15e24e61831d1f216678598558730ce25e9b9760af58cac94315749cc717d11f5146398611f31c30caf0b35147b45cd940446c858f70cd12142c484f70e428427d6529c1a428454881054a36b8aca244195212ec282b299e1531cc334811532844dc5da421413351b156449311632621762c633d3146c2625daa626253c54c2ed030cf46d6348413f4c51b5c44dca991b2853d04f9761863985151f18642c8b95619e9ba0225615e56881083041a8a27c93a022bc51498a3629e8597612e4fc5790311b45cc3053d0b2ec8b9662022725c51728a15a2451b33c0f22344b8a94c4b9364e9)
(br 70
(k 9 16 0x3d4c71961766693913903697618657873116275791a42362accb0cb27c1ea224f713a23e5d90b31c27ccf0af14e24c6799a548335511761aca8a5e4843c82ed51335310bc8cf4bc85921033976ac89a2562a2a790b19aa48678cd09a29c509214e4176a8aca24224231c5d8cd1c4a49120d24e9721672963dcb88c30713026692219a15614661866972c09020c328a244524cd5c45c88128410e2445c9420b952c97a92122b886152b0ee2244099ad082bd710cd24421cb956433c46ccd097a364acb91632bc2965ca1a0af66c4995930c33c51a1609546d1f54415a0e65485694e2bc4f8a7ab25c8a30d715e564544b915a11b2bd3d2ec2545c8f71466385083ba1a254ac9860512e2298f70bb48c2ec770510af5c52b0bb56418eb8a9e66a626c82745189e95e5081522751535cac96e2cc5685486b8a92ac9b8978978a151435d530d724e27caca6e6c861857a5e56855819caf12227ca14344bc6193a5d849c4855f29e4e84f95615a28a5489d4fc28a488c347c27c50a1a6585485d9ae0f62b4484ab2bc6199e8088584890122e46c56833ca92a24048b9b21b25095e2dc6586ca4e15e36463986152098a36d094f3125e49c959103544409b231c2a5212e41162bc364ab12695841c2251b2bc5b83486793b5c4ab1632045c49098e18e938a9ab22e29886c9512e4830a886a2ac91334e9)
(k 9 17 0x5f54926e0b532c9b91209c96a48aa619e1390d2509868681a493852d271f4a10794c4c70c30c71e49506589e986a493a0c71a4988ab0c7224ad0930c708a98e46caf1312ec236a1893334ad171176508668ab13e33c9112727425e5086386692a0e6194910952ad73059a5e2552b038a564e9866c86b83c85d91213d0394058922a6385a47d15624c9b86b8f616a388d2508cd48422a4ccd70979ae5a4ac9761ee47cf504e9061d65d98e33c24c4499a0cf0cf4355128e47c5450b13306393e2365d8999ae23e729122fe30a156758a79266b8448a719eb184485aabeaa85193e3955148451ca892b524b297208903e96e9e94f2a25d8b535c224cd0f23d414e6b8539ea454a90bb30c2d4b9484a494212228a146668915240ce4e8519762cd51032a925c4a915113b2a22a94528421c0552ac95152668c356414b544978aca4a328518cd13e284550555a41940ce3288a19a2aa925c9b21420b19422ac439761764a8970a128c6c9861b2548658ad2442842288f96e08a3dc4595a2562a88d84514f154bb0bb15a4885182ec2f8b899e8a85d891364ab1120f25b8ad254cd046c6109899eb1b42364b93a481))))
(br 109
(br 88
(k 9 15 0x7507a996548cf03a9a24c80e6879a213f45433c914c49090133c9890716e5281ccd144c1a24e9ea25e40ccd0970791324e986a987a89f9572565782a4cf4c451d270f50a3a7e89959262688908a38921069899a0af45449ca3867a5e3bd1320ebe844d2f28e3bc668f720ea99561595e451c39ad219a5543dc8a87327c72a4219e43c558658d2988398968af33ce90399a215230a25c9895e1564899e295010988f21eaa8a624f448ab25041e5011592f2688b48aa89f4844855911340489091226202679d22b865840d311e4544990d113e22a9095216e4c5012753703dcce865af254467a624e479069ab232c6906688a1d441c878f71f49907d05aa721d4cd2242725646689d34444a8213a2769d9590d29ca2e4bc9b8d625caf0cf53c2bd3108b9964c44b92209d32ca50af16e2568798680a1a12743c25c45c449473d48784fcaba0226e4f8aca7226e45d6307343c7a95e678528cb1ea5b8b993d2560af60c9e93328e42d4f0cf244d313d0b743c4b841a4e1de15e25c4895745c5652f1dc0ee58caf12e132539272729585652f1067a98628e42c8795111713f42c2bd0f10f20d6909d99e2dc538af2ca43d39191069244419390af43d59334f1)
(br 82
(k 9 16 0x9f86928434c35c8b98e7b8cf01a49f31d0b06b93a14255a6609d21e6186194613a548ad04e91730c5495e15e9b89995604e479434558398ab2a4af11324425cad33c33cb309d018c9d22e5b88b95e33ca90cf2464843dc81a2e5588b88ba7215e3c8cf434cb09585788953c9884b90344d890f26796321e4fc45cd722653c50c53d1313e226878b0a4248d830cf27e27c87a8e9c8968a1242bc81445cc8945c27240c8944c0e640d134855907d12e07b45c90898a1e819570cf09f2752d06b10e1cc4487b2ae53c9895e5498e808548678e628e32c32d0b15719667a6e15e27e15eb293333cab3a434c51c4e8584a18be40c4f8af594908a38b709718e4c95915e8694e25a11a8b82250d06145c264448e23a454aca4cc5849b9252628799e1122c651d6516333c95844a1e1864ea1612208b8d7244879869c81223b897a5661857a9e4c8584a73a42bc890892a40890fc2ca9d8d6152988552bc4b85b916244cf09d19e5982728b9ae4ac2bd4f081a2ea2835a62564c7404f1)
(br 70
(k 8 17 0x5793904198e18e4f86395e5481cd130af4c4cf1860c71565499a1421964f93a27c9d14621c4b88696e16e548930599ea67827c911521525b8a332c0cb1cd132b426e7b8933342749995613a619a21562cc4ec2b5371a92624e86796e5642dd4f2bc2bc508b334c6882bca927e40c2dc4e9a63444bcb305596333c5b8af0a9274cb44c2dca488a88985595e42c8799645c20c518af2dca9015caf44ca135c45c274435170e6578519ae06727c274b712e2bd0f30d010578ad0a995e3984c4a92accf0cf02bccf2a44f5312accb056a2a0ad44ccf31c2426398674810ca308091729caf15614e24cb301d4af404b711615e2dcd310b31c2bc2bd4919e2dc598489861891a445c859ea4c93a21e0950d725cb293d26229c4495e678579663d421e6b82423999e29caf0af3d4cb06ba2a21e6790b31ca908b96630c2b28596e1ea679a214e2b243c9912614e2bc691122ca43ca89334e44cd49334f1)
(k 9 20 0x63885af2216b488a87321a1e433c9d08689d1e4510979662bc2bc59aa61669b85795631244a9219a1e56905921a5a57115116a151434930b52242bc95156ac9a20af10d4cca38869ee12a2264ec91454d118e9c86186192229e13a488f221a31c890913441a405353c792841863c92a345790892b416e2f2578d21566886395a9c86589712a2dc61ab28085249508799615e9c8c71392dca12b20c71a43e8509ea0af32c912241864888b96e27a5799a07d14924466842c7d544891261649888a82444fa2aa493d0a4912859331a425c2bccf087454518a712622a48ab20af29c2bccf4e4b5032cb513d22a578d22dc9d3c421c5795f10313ea38f70a942c5385088b94e2ac0fc5b95e6b95902bd1310e5b9a6244274274a315a21e35c9f09d9172746395e146146879132b22bd2f30c21a578ab26e514898b72cc2ca54c31c54a5a24c2443e95e8995904f95e4353b07d35ccf0f507b95e3dcaf14225c5199a2450d12622a4dc730cd0af404499560d6548398751560e6498912b44e809145489aa61692b537099a264dc919172ac454aca1a5794509d1392acf533c2dc7b8a087549c5cc3dc504f55f4275530f74dcaf0ac9372bc3e857922073274f533cb30a3a0227615e49d0d45421a5792613aa2841d1554c85986688a785398e0c74042b4cf44c22667aa60a129cc30730a08a144cc70cf2a448a8a07d33cab0c749ce9024c4496a126858a73344886696e14e274498cf08b3341226796a6b828285a4e7a86996603e8cd43435d1715925e8784ba7a67831c692762463e95910d306a7a021530d29d8c09220eaac8a7454af05aa5629c4549290d51c21e8a95524c2745390f4f445c938c721e85815eb190f1f4488d725e51424d59404c33c499))))
(br 133
(br 103
(br 128
(k 7 13 0x23e48c2ac6596212e0ab31c3998e2b4d30d31f4990972442dc8d0d91525d8398972c51308d15a25c5a88f90f2963c44b8d32643c4b130c25c558bb0991562eca935c0b32a4558459e22ae4b8ee22655c55d1f31c2cc458458b30b3186ab98e2b4d9089a7e43ccb11725a43c3a51f0aca8a0ae45aae28a58ccb2eca5)
(br 135
(k 7 14 0x186a48345311ea334528f22245249909b962548344978b647c7a972102544a89723d49d8cd61d532f2244a88c319a4a84a8c3524172aca5e292565710a51525c5610a935c26eac9610ad2e44e84695213a4dcb14c4d907a93a13b2751f09d4c42744aaa2186978448d92a22c42c49d07b2e4550952924f49886c98616a978ce16311f2cca99433d45c93122cf1)
(k 9 19 0x13a399ea2a4989ee16c4bc298989622d4d31962763dc294d31522d4618ce1a614c559161563c4528559b22a413229972638a185ed1f25a9788b10655c13a47c588ab9a24ccf515d2425649996944c53c7ba624a8a189b95712f62ca9ab21a220d13262226a7b0e2ae4bc4b53711f20c99899a265597625a23e908a89894eca082a51f3a42a4cb1ea2822ec2ad310cd2626388712d0cea89b25682ce968968ad31ca1827cc73647a8cb4fc624bb0f52dcbb86c8f561c2465d9210ab0a722d3f18eab81ea2a655859c7727a524f110e2cea2aae5d8514bb04a8a52ecf119c2ec3c55761c4b455d694fc27c17278ab25e4a485da422fe988ad31d1f06989e19c34d870d929e2924a9212ec56ca1a7e0338b38ee4a8cd2425d87a96e29d570389762b444c6716e5584ed7f2865245d8a70f52425698e8b82ac4f8bb0bb32ce90e9162988899a2524264f509f0ee13e5685499621c639b27bac623e23e9f899aa252cd914345c59c4b84b9b29f92f2ca073344564d94b431c31d3f47d1308f9d22746388fa623c47d16109713a435131e2a783648113f31c8f90e1b223e1662a45d8ad3643653144d450e90e95f427e48a621b2a2868a1a1b2638f14ec4f4b085d9d227a4c8ad04a89d1226c94b27e1e44c9a2618748a290d2c24853b04c8ee78854aca2622b42b5790b14342ed850ad584d93340ab2c4990990f71564f86697613a5685589d1320e65691a1222744f9023163c4b1364264558c7176a49eab8858ca882ed2f4cc434524a955c4f84ba96040a4a4b4ab3dc2ec8b3642e42745c92d295210a9264d7)))
(br 88
(k 8 13 0xac90222e6c8f513a4cc45cf127c2a27a95912e8384bc4f887344f709b8449e26690d13a5b97610749c998bb27e0e621c4345589e21a2f9ee13a3c50f13710f3c48696e0f10a92ec9d10f4dc3c44e9462c686849d072ac9f32c1a214c9f11747c25c5449f41cb903989f44c27d0108154c1cc808d94343649d1e220eb492f2b2789410b4953225210f14dc5050d33428cd919613e9d8973dc9784fa3e29c144b74c40ad25d1711f2b28389d92f09747cb707296e41c870b743cb934c122728a317625c0974fd1716e43cf1021c932e57d08707145c27e749e222e1724c474b165b90216e0f525c3988717c9d11712d4bd0d12b09727e838a72acc3)
(br 97
(k 9 16 0x14ab09551e250c5c86c9ea2622ae29d551ca2e4264ad31c1d44b8e617f0fcd30971b20ce1f85398e938a38e915a8382dcf10b72e451c9fa0e35c2ec3a48105d8b545c5b9e20e525cb9146c584b46912d2e435cd92922650d0838f525ca58a31764e85d8aa8bb2968b86b9a64fc2b2698bb242838e60d759c3946b8a755c3644b8bb49c9f8a32ad2f0284d931c404991791d2524988b90a5365450e91a22b26c9021721766393a15720ea286c98e2b658ca32ac40455c55d015143649095631c971460d931c8106c98e5586397614725cd315729d870a495924215a2d50114e6385186c98e2dcbb58c3446393a12e15a63a7e1d24c4908639a25cb168f8789210f11b231831a021b2a68788633a40e9364f10c72b28089093a8b81a4f11a25e425c5d8a50c728cd90d10ab365590731432b22dcc71765c849cf13a48d14913a294489212023441a5590ab11f2ec638a586b274518a53643441a5611b23c8ea079525611a2294d90d950415668ab21a2508a4a620bda0ea48d93c42852108393f5349d91511521c6c9721b2454e917b06725e6987329612b3c46c98e0ce25d270772ed172044fc4fcf12c612e2764b4f11b21e251a4e14e364d309d1e2364c72649f0991674ac9e83cac215a5c84f83c8ac93eb085c54931c4c9a22fa14a166438cd58413eac9726c85b82a8438a319cc713f34422a9f96613f4bc5193e0971a24c8469722d5510519630a359ca593e2cc9d3c50f)
(k 9 18 0x1326881dc4accd4ecd30a328424cf516619a22e7a9760932d4548899426584a8408d3176508224e91e25290113a22e4eca908d146204d11322f89b849a2e5c82e52135c2ec19a5d8d724c35ca11723d4284a28f52423c4d30d11e2089404d74b52f0a89e226e2c62ecf132c5189b8669e2688b90a90751026889901849958c988518b349d010ad2e40ea264a30a548c598b93c4c70484c728a27513050a425285089913a176529e21e21553c4973342624b92119a3c4b934d1f10110128420431ca90a914a80a2613219645c8094a748918225170ea4ecd33c42043a89934448c519721e20a3344891322e4549ea127484809ae4f82a53104c90e3344e9e240440440559262528d70b4a62564a8887132112689728781dc4388a9d215a989213dc44d1720e0d921c6698e11319a2443f34413c639662e42dc4cc176525331726c81b2b3a6656d1335c55c939a22cd2f035d6727a41c2dcd12565d8b31130e50ce226394d90898ce1122a4988a132d0131c31c5994e2e483a7e0cb574671ca89880ac6638cd101196599071729f8bb1ae2665bafe2f8344808489762d4548991b2938b316345c7b8bf8d90409b214678895aa67a9310a944c49c899011a44c98e10131c6c9ae1ae364b927c5eca98c394641c538b712e0838b73344b976ab851d130c5ac65d8339669384ba7e16658c0ea564d93d498858c891b2405130671122b26c8519273c458d4923444c4c4d90733c449d010d948c690751593645699a2022d2669322c64ac1526ca6224e4c5010771122ed59044a022b521294c747cab))))
(br 103
(br 139
(br 88
(k 8 14 0x65a7e1392bc44d3f1eaac89085d87b1224fcc3226b189c99a1672ae8fb2259436455d034953914f3a420c614ad484b90f51412b44b8af1222c65d8a0a8e15e24452d3b14a8084f55943d3713930ca78618af3455928215e3e82dd732ae32cb898116eb9a72578a94ec1dc4b9868085494a3341a2ac9728686c9372422c65c93a2020ee55c9b96703f5fc25c918b31a65b857a869d85784c99a15e2ac1ec5b9393348915730c2dcb958c2b29c94741c404748398bb03f1b24187d2bc0ba5792212e2cccd0b195e166818971ec0f681972a78c88265412242bc4f84f92e0ba5d89d5a4ac8d489914e20cd90990c65c9ea788a08c32423a51b)
(br 82
(k 8 15 0xbe863ab24483b89327627c0fcaf2ea548578c716a2724585a8c7176448a2aae665a116e31c41504ba89f9572bc31d3907d264a959411613248ab22542453916511a27c8909e88a234a9605010569720ae47c54939224584f70d74f431d014842a4578ab0ad0815849b9715942ca549374048d8b93a42964bc909392b280841854aca74839101184106b29720e20711ac1dccd0f5254809323a8b485702ead24f8b91216642caa293b4e42bce9081066a72a091a4489d3c40e92ad590558c33a4810c211a5941ccc313e0911cc5c49756455cbb2721ee30ac20671722648113d5858109513915a3352509115ab08b09d215a10665a7a2c218e08255a2625453ce91571669e82093a338748f50c72249e932a089f8398c3176a28a09371863285d9375842cc9789da7e28a6595612e0ce4584b93263a020b89ea4052f0daa820ce4f88d0af4bc950af1120e6a786194f2cc20cb93a4494cd3c4d9)
(br 64
(k 8 13 0x489661667a8bb2420934544488a8b19128f9472ca5c831c4e85b9ea2445d9a23346ba8222612266844a824fcab13a2e42ec831592ccd10910c35646b8b95842e4a907a887986ac93213a2ec2ec4e92229c5485599a27a3347b8a913a254b309f27a13a5584f93212e274a719a7a866867079194b9524d911310627c56827d6328e5c4910ad28266841cb90d32b42accd30ce90910b51ea564950d74bc1b29789d30c908d087a94f364b28893344bca90cd3a4f1)
(br 58
(k 8 14 0x4e48189122630c6b8488e22b23c8564ab21a166639325a82d49713a31c5d8b09130aa0991cc5d84bd392d5591132724883c9210c74e448a9e57827499292132ac89c9226181cc55879254ac89d09126458ca5a927a9a21863d44c92e4544bc48a72578bb0564399a212e7a932558404244d12bc5d9121ea1764891a0e62446b93912e455592bc12e579ea1224f8579762025992a28229244cb30b330c25caf2740d7494b0a82404584af2b4d9071099504448ad334254254ab0578ab2544881ea5792a5d83d52f242619a218625e6b8aca425a8448b1a721861c4b2834c9917644ad21322455905d92a1dcd9089524cd095274f1)
(k 9 18 0x1650d9524524f12c21b21c4788e92722a42ec1c53911258c3c44f8d11766c90f087ac28a9721b23a4b084e51f3c468857ab64f491564176ac861ac6908365591868088782cc795242e4a90a29521eccd0f54bcb91652244e9e207b8cd524d927ac08a486c9e21a2a38524d1152b298122a9c8ac9135840b951c67106748748b09a23084543dcd15644e93d07927a06a134c3176184d10ba194d922aa488a9473a436478a724889783e95624435cf10c33444a8ad4044e42a501485890404af14527aac88988a9e23e95228a568364a2a264881566c9a2404908e90d9254c30a592f0ab44c5693d091364a92726b8689212740bb364ac9a27a8166488f62dc389213357107b99616e6b85496615235cd914512235cad09c9521632a5011e2152488569b2578489860ab344a49ea0a29b22a4f70ab1528993a16e3645d99aa08a28890579127a8598599862bd490ad145195692721411944a88956414513aa48599ea2b4915c44344f5811c43d41f47a93e2b42cc910b31592bd41057a821b25956328e898ac8b2a269c8a08594af5249c91511b4f452ca4873274c3344186ac81f49f28e2b4c70ad3349b848a367485a83c8950fa4bc4fd3709531c5584ab0225e6b8329225781392bc599b22d5590a91f459431c9bac6c094b44c1b2898c751424458c3e98e514568b503e98e578579634345ccd330d010c30d74bc4bd5912f06507d25559065244af08b12f2ac5b8b33d42446187d3a40e622c538b735c2bd0f122669e21694bc1127899a25e689130f51a2225590cd524594e92e499)))))
(br 145
(k 9 19 0x14a28a789311314843d4619a225e2a55904f4a94c47a854ab221aa7962098a3652846c952c444c45952748a286c86c986a88a92c211359caba821565885748ab0e59c455573c455d311d22b628aab93f46c9102bc995046193114118e5843358925e226a89b215658854a421133dc264c73a44c51b2b406596281b0e4cc61d2f14f27eb38c71133dc4349fa864f83a4bb1b24184fa6e56426eab9762ae9f84dd571cd1511612d2dcc706c8b395e899ee13b45415e364c0a9e455412ca55c4f8c319c0c73a42ed312dc788c2aae8f86c95918609d2bc5585793e8988b32c2269b86714f1b22e4acaae0a91169f99606753c659768682c45495119a788669725e44fd6111f2ae1e29fab20c753d4114f095162aba6219655d2140c1b20eeaba622ae668b91410a08b13a557141595371868dac622a0639672dd630b756d1f2662f25855f019d13286638cb065a26226639430cb1e25cc5ca3e578a74fc50d570af16344cad82dd132c215e4ec2acd9141334c759ca29573dc59c2e4bb4bc1a75651f2ae4fc97a060af2e415e619621724889918e2a43c45894a1723a47ba8a0c747cb299a2b209f132ac8a52e5810a89722a2be8639d218759c40d832e6788789032c53b03a8993442bcb91672447b8cd3d5074e440c48447ca7a0621a9f8f70a931ca510e2c62b4448549b25642a4a088906390353c671962b42243c96e4e4a50788789b245431d030f2a78ea1574c4b10b9ab205722439b121525593707514a6c8bea729d83650d26e2cc5593257858c4fc39a1ab38b19761632ed3704495621c15a2acd920c47c58d411414fc9513f2864f98e26e25a364c71561654fc6716e7ba261034bc564b18f155c55cc730d01)
(k 9 18 0x25a40c9b89689c95340cb8a9e35c14aa7a020b940d31078a0259cad859a6e3d55705254529e5641569c95e998a99a651c14a5d82ec7330c55caf4043d421caba9e1227aa7251cb92624045fd5305da023349885657309d2a4af9b2a28b98ac8992e49e8564b29712bc5ca9e10ea2825cab1222bc2bc933d424ccd3c50347c24283840c9f93327cf52629283645e55914a312594ac88094aa7852a8a1625ca5a2e698a1a0bb344544e9282292b88b98f10a94f4909492a66b8b980f2364b315a2c4749221660e619c4b8b75cc819522e62e6af97635d7105495a2e6498499a22e66bafe9882a28fa8aa3a361693c4a89490f15649c85d8ad053ab227c599866c86c8819e25c84344a9e25e4b8949272668788ad1662a45ca8a1e22a25c89ba5a0f130c9995e172a29a227a1592d2598c355c13a564f124c24cb905c9e22c45a4a91594f456a0617234480a92206296574b495728eb98618b33441ecb127a2ae5745895a6ca621622e45c4c585cab24c49b9b2149126294b94e41324a8c309f2e4528b7162789ea8784b84b85c9a22a53f09d2a24ccbb0405395cca889d43c2823a487ae68d8bf8b3a722e42e49ea623a41564e4aca1a43d010b117127c5445c9a21592ac9ba021562f25ca72b295e28a1a2a887489b9714c51b28e15a5c4a39a61a69c89c89cace9990147c1531568092e272a389c9472e5030bb10315e809692e2162ac82b480ace35d410af11b264d10ada1a9c8a8852a725ca5a1511665c9ea15a1412625695925c0d121cafb0e504bb08792e2ac2bc9508692e5d8b311b15656ae212e27ea2a024e45e45644fd455c45c5691792a621ec5aa213a5e5410af21e80ace17b2ce21ea9976176698ab4dc30c4cc2e4a925c2ac4c4b924c24cbb51c2542662721c53f2a6544af2ac2bc21d1b2a21c4bb1722622a4ad0b9204d736513)))
(br 97
(br 145
(k 9 18 0x93878a5e41c9f8a99de15724c1464ca1a31c398589e24e4ab92f2bd5b4042363bc57cbba0655c83881a7e25e2b68395e58aa220e1de588a8840d2f22e80880af24c85b9724e82ae4988d95749caf03398e9f8aba5e28624c5192f27cd914307598724cb19de55c13916e2f9264fc18ea193e2eaad9631de8b8ad95f2c693a2a1572aa50c9e88da4e2beac95e28649c9f11731c2b2ad93d41c156364af236514ab86890727c27257a4e0b121c21c788a10813a4770ea5b83b8b993d2dc838be9797615b1592c63c49ca2e5783649c9591e28baae27a8384f8eb0b0a2e578a31274348d8204d90a11e2404af13e6389ca0eaf845d712aa27a27cd92424549c89c9275e4a8a7e28a40c4050d0afa628d8ab4bc2c69e89390315e8a9de538978589464c4838b70a30a8abe58d030b93ad8b0af4fc27e5c8e9262408a69392763a429c5d8664a33645c86c9a2ac8b195527656c51a624fcc70990d931c5c93a55c55c564565632f26390707710e55c83a062b25793f54c3643346caa2107544d109117658d391791d2365315151f)
(br 128
(k 8 17 0x244154d90f22562ac1dc4ad393c46393d2842c22444a9b21e419c6c8af1a45b93a139244b506890d0d12ac9118e18e4aab22b42542bca104a92240c206ac9e219c4e8d22ca21aac89d16431c790cb05d25c2449e89707744c25c7919c1dcb0855a7a31c7b07920c17495364a501dcaf13e789d2057a724889589785da9255caf1a63b83995a9c89d27a508d102c9221a2788488d2ac84e8f214a19412f434a1149514b08a59e23b84393a1569e85d9a26c8958ab12e1cc1e43c4399612bca53a48d13d0578b54342bcb74e440ce909c95e4ac4ace93c43c89d2c44bc568b3858cb394e958d116e12256a8a226b988782754949c2bd6343424e869ae1b219f2bc2bc6716a8693d56413e25d2b12b2bc2ae58caf15b12eb385aaaa2ae958ee15921c5b9a2256699e22062bc14e4f52714956ca2a5e55857d272ae55449d3d09f44c2bd6304f4d91940ce2b9a2ac817ab60f258c2be32ab244d1f31c99)
(k 9 18 0x55c778af0ad29a14d62d6947c2c6408b49422c5150af1ae1762743c9629e841cbb0ea455590308aca2a28e5897203aae62e5210bb0b995e5596218ea2a3e9c84c93f23e2bc22a4093a1392d2272a09492c28a9591d413aa48b90c74e54704ea9256446c994f412aa481d51f4e45c9761720aca3e57a722828d90d2c4d10778d25245c88784ca7e1627789f51c172a3899274334488970a10ce5d813ea5a8e4e8368972c4a7159256584a48a48aba562c44fa9617290a2a7887888a8779a65c93d15e46c5842ac638ad12746d3d0b08ee41c27e6393e2b42853d454132578aa9614f4294e528ead8bb8b0a763c4ac9635942443b8aca0e4f51f29c2bc20d1b11b24414e488af3c4564b90912b4b13a41a61e48d8f143c34c5c4794bc4f49788796319c910b0ab220c1dc9e9223c53f08108110f4bd492745151f0408ba43cbb0b91dc7a93d174a190d09132c56d2f0672ec2ac688b10a74bcb08b2972274e51454ac5645249d0b91e472a1e0e632d1f25c25e4f4bb10f1421c49d17227a274a512f13a4c89e90f2442ac789394fcd70a704b8b951c8a93d07327e1ec3c94e06729c4eb062f89c8a71061785c89e2722caa495918b2369e89eac2878a49391a213d55c6887b1cd1f31c5fc344cb15927e7a8a3a5610e5647a8951d2a1895a3e1422e4528f51412748f8a194160d2f27c5049f95707a98e345430a11eaa48688789220b1344bb0bb3d449ce556c12a688aca922923ba2a0933a52b0b892b21e4fd8b13a14149d1b4f429444c9e8ab0d22749113d2841c45087723561010eb189ca5e27c55c7b19655b162751f2bcd9)))
(k 9 18 0xa10c71270994e51508f9a646c9327a0af264548a285798e18e66a720eab09ee1561ea27246912106548812ec2a44b91f04191a5d8811722c61328f9124f55934428e0831a42bd2f2e5391024dc49d1b13a588448579524bcac8a78579529e84f94e112274c731c811552749e94f0f546c2044fac254863ab27b86389b9528f84dd5b11a26e8f84493d3dcd113d14f4dc46d5b23e5885ecb19a60d26397211a2b2548cd141344408b10c726e4f84689f2e42bcd7455210cb14707d145344f72c61625d88689d34c27c2651f31d1309d13721d3b11314218e18e29e548be24e31c9f14f43ccb29412648c32d134342749d9a611332cab26e14256453c60cada4e448a91326395e21e49c4c8498992bc2744cb1214a2ec2ac868932a5390a9284d74043d4418932464bc2ec418d31261a61322e4933344e827cd32c54700ce9ca9e19a9d8b928a69857aae0b920c5d8d331d1f0690a935c3ac2a4d71692bc8914f2c434c6893216721ca58b12e458d594542bc9384ec831761065089335c53c254d70b15642bc8728a69a027889e8484a0889a3e638a511f1566588f99a4f4890a09125646689a2c61d61e2578cd2251517204b9a64091315e3c4669260c71f42b4cd0812e46105c9a63ac6694e19611263a020f11721e212a8093d2bcd32c4e9)))))))
(br 88
(br 160
(br 115
(k 9 21 0x31449c8b91b1794956922a22e22e55855a1612a0eb1223a9ca1f48f0f52749b8244759ca1b49289546c8a932102394394970b49ea4f8af2f23882bc8d98a49c4a834a2a22a3e88a99a5482a43acab1b4244668ea4940ea669021224a8ac89b92a7a89b83a8f54f475aba44842c42d5922a608818e52b2434c310d32c5648685da0667846caf0cb2443dc5d8cf18227e08a174ab08f4dcaf041a7e8da2a2fa33c9588d99686885865a36434434cf2947295298939033c9b14a21c2bc8f1162487d05bc30ce56a45291b4f45e50b22a2aa3045e4bb0f522a798e556425c578bb04e976334cb0af15927c4b85791e5e4c10ab236618564bb15e2747999e3886682a8c3115334711169c8d210632c5d885824caf12e21c4d87d14a4181c53b08149c9f3145641c47d0a78e26693d4542bc938f3254a90b709b3145285d27230479ab22b24a8751552725644f8aa1f45295e15e22a314ab16e295270eb32c2bca797614f2bc798bb33c2c66585d93d159454c10af2fe4189b9e64ac2ec65aaa7a8578cf16e19e868f51533cc1cd392564dc4345297612316e4d88694622a5548114a3a89c91523c6242957946ccd225210658cf1590a940c690cf4fc1a5694c44e84e88191e4dd2325e4b49588aa4e16f30c3dc458af19e4795308f2769ba2e19e2ec93a1608f3ac578cf1522946242a4772569d84ca9e4c445422c57a46ac89689d8c34aca795522a9c89d8eb2250d40449420c9509199e32c5790b171494a523624646d3113b1962ec8d90e2624d8518c51822ed2702ad172bc2065da3612e254c10ef28cc33a445449c669151ca5788a9661661229b88f0ef46c558cd4c44540e68d95511b26e2bd1524a23672a622044dc8b83b88746c1d47d102495270812ba6697619a4b48a88aa6222e5782953146c9299e08f236728959172545988ba0608145d251030e546d23047a2e09123c9fa068a84a90311b4ad0730cd9)
(br 121
(k 9 16 0xbb44c8a91b0db21a3949592112746d2f29e15923649d2f1b624e9f886a42455771211ca19a3048a9b6ab89d8f50b2a6e3d49684f9e246d270cd1273d56f2ae21a4ad4f078a425789b92b236435472dc0f527e3b84348d99a2dc9312f364970f5236a7828e618d90d92cc5b92e22c25cd317c4fc3d4689b20f55bcb723647826e7a8d92ec9f8d327c27a13e4e85d91eb784b9e225a8da4e1214f4a992a2a69086dade4348914f24e30450c2253d2aa90a2a1364f4991212a44553910d1394546297115229e26c9540448c2a5591ca3d55b0e512a0ab32d2311e24cd92bd1711522646c55d230f53446d856d7d17756491824657a9e46c5653155d3f0af1592264b88990e48c2bc53d23242ab891a369785d557226314b289099a2269d8899ea9b825a8693630c364cd0d944c7aa8e678898cd13154c4592726e16e8d8ab1862ae4ac4fc9192b26649d2113d45ca9849c5b82ba4660a361152a53108a898a1a49ccd12730c8f2bc5544fd131a253c55d3124c1a28b855a2a0ee45c55d7d10e48c93a361a24542cd1320446c98a6e6c82a5331255bc9b9274ecef)
(br 133
(k 9 18 0x27611eab8f50973d49b93b2c64844952d0e652c4591e05f2dcd312525a34c6c85b85b94a9d8cb27d1709d9a625d3f12b16f45c868a309b4fc1ca3d51736c2264c4b714d0cd45c52926364bb0b727c2dc16e78844a1a16e4f93710e9d8d934d2f0b798632c5d87884e8f11dc2ecf527622e6596e93825cbb08f3646283d4bb344564ab95607723c968f50973642ec9390e6185d96e34c3d44f855a4e65849cc31469da0e16627c0b734d3b1b23d4810f52ec204ab8d919621d370d10d932c4f86589b14a548699324e889827d134b40be5b84893e9d83b99619a4ba1a1965589d86d9ea4b4558d90489b20ea5184893a2a4cb1071ea5d91e7b853ccd2021a622e488398899522744887ba6225c9f13725e8088096e1d256a7611334c27ca908330c3dd314b4244cb098a5a4bc1a49529e2268a84b4c355cbb09514a1028b9150a9494d91630b89b2131275633dc6684b517089344bb12d24a4589893327e204973d4cf)
(br 109
(k 8 16 0x1567b8c190349c2ad070ab3bc3dd7110724e10349caf27e3bc7ba9a29e4fc998f70993d4274488cd15e8199e0a7a069185493906253154c4c4ab1732ceb79ee0ad0cf27d694dd15153047aae9ba2622a26e7ba4e2667789395341c33c5641125649f1ca578cd12d244f720e18a244929de29e41c7ba7286a762de0d66787716e49c9f10151c3c53909f4dc26e3d49716e5684dd5524513040c7333c578f70cf40489a4619e9084a852c9f28e4b55904f95e44844a5615e3dc968c54049c89885793272a1a978679271231ca244af0cf1ea49c4f56f0e52bc838ef1ee226cc95622624220257872a9e12e39ade22c33d030e52027b91e1a613f25d030951ca58c8a95e20648a6e0993044889b9391ca274ae897aae19aa589c9a622c244974050d05289540425c8f07a92e8a8ef1372462449c92b2bc2243b88099a115404a795e3d4cf3c517)
(br 139
(k 9 21 0x12732c6994a2025d9691528d8c0a1a4e4478a50bb3c45a5370d33a45bc63d0d2424dd5909184e926868869a621aa983a91e22a9b8454d33c53b1231e23a5272bc3c493857893ab26089d26c51c254928a52ca5d89d196182274f70a79ee51cd30d34dd130c113e27a568bb04c9361ac569ca13e8a8448811266283a8bb32ceb0688921ee34c4348f404272869760cb15224a3628e1265d85da027881d4892041127891b2725699a1820af4841d441847976609121e24c8479a27a8408aca422b22084b9591c40e551c7115e6089785295921a48caf4042742548f1e212e2bd0d0c1204b714722a484608713bc155345150af5942bc564ab11e80a7207710651c4792e21c7784ad3d0e540458d592bc1ea5789d18225cb72642bc24624caf13a1dcd10ab3944084088f08f3946892e20e20424caf0af3448736425e1b29292e4044184a86d0ab394af04a95e398ad3a4c308b18615630c45ac615a6688da9e26c8986686552d30c58d250be25ca791303e86d314ba85522a15e7a8404468924aab21c84948a9761d47a88993e24446c929b2112568618d951c3645d9a2226749021120ea2243d49f11e17654a4217665878a7211e104d909293e7482a52f11e4ec9ba020e91b23988109746cad2944b40923a88313a5785799a22634c2bc8312e27480a760d211625c893d4b70cd13b22c7a8ab84ca3620c488a193e152454cb0cb286106494714e40928096e57820234aca4947a8574f52ca448a91b25d88987a9252dab791b3dc09e838cd19655c1dc4596d46c55d3b0832bd0348ccf)
(k 8 14 0x206908a782bd592eca39012728687a90d09721a408435672941ea5590d51c34cb710d4dd130a506cada668968a3a06575130a91731a42a5031b2988a798a8d88691b11e099434908e525624e8195e21aa3897a7e11e58c8d92708f5bc0d1545391b2256244992bd0703b8b72bc9383d8a324e28e478af40c56d3b3bc2065793b19a2069883447ba2646c2acc314a2bcf10cd46d031032a4224334991032942957909f17654a1ab289c87893e26427c5791b2a44898a1de186334ac93140c15298a1a9284dd39036a020fa689322444e44c99a26e564bb0af276202669521a26ca2a1e21632ed210ad039a0e5743c5032ec4891212a13e51cd12644fc688a395740c40d07364f533d23))))))
(br 172
(br 121
(br 120
(k 7 13 0x6789396e47c22616e698bb47d17166435392a215222ec8a5a2668aa9e9797924e45c9f886a9e0ea31452a9a54423e8b8da2544fd5d1668095311336c25e80a1a9c82bc2a83494a80833d012545497948449c8f893a76202909334547708ba5a4dc99886a5e08b15e8ba7222e87842d171b693915033c692bc4992d1522e52126c08149c32d1324615e33d1536d3d)
(br 134
(k 8 19 0x25e55c2e54726e4548ba7248c2d52d0e725e51c97865a1e2bc67873a16545250ea25424a54b2a3b8698b99867285d9750d33942ec878d315e9289fa164d8879a20bb4b54f0d30e72bc6550f4553115122655c918968771969b89b0970678eeab9374fc4c49c95329612e2bd3f13f0cf2253b0cd19e4fd3739c56c2ec6995725a2ae3b99e978679a2908488890f20af4bd391754c44e48ba2a25e55c9f93713b1754bc2bc9d89b19639c9ba7e678b748501)
(k 9 17 0x3d50f22e1251764a9ea17654896a9e8b88b8972cc0f21cc5da2eae851c9b0a677887861a2e7289689727212e8b9a26c822a668db19e448455552264d8899173d447cd148428c6683c92e19e9f8bb1212bd0108b8c3117364af29612a2a49099e0e72bd330c322e8788b84ba1e688578b710b33c8b08a95e1ea4b4224af45c5dd3313351c4b4254af2a28797624211f4fc0d29eaae4b898a6623e2a4909172ec8784d93d112698968793444b422c4b8e227a21e38a4a29e4f5330d324a8a896897344d920455c27aab855ccf1868fa7e4bc25a68a1e04a8c12ec9095e23c27a484af30c27a6192e8b8908365172bc2a49092512d27a4a92f33c619ce39aa625e2267789c947072a5e22c9092d272aba2e23e99855d3d2b612525e8b93d1de8f923266578ba91526651c2254d05784b9ca15e2ec952a222a669b222a39d014f43d42ece527e48468a5a080a2e484af09095e8f88b93e1ca7395b14e9c89083d4d945d255bc2e64c5132421274c5151330ef4855b1474957d045cc32264c49713d1313bc44d392ec23eab92f27e0711ea6ca2e57839d154cd532ac3bc4955d0b305b95e30a6685b9a68b848d852ba77a7214f3bc810595174e4879ca22e29e1369894a45427214c8aa9e4947d3641b22a8f534411f55425c57a2a2a839c458859155f4891250ef4549b1b434c298fa3940b7224d312e528d111f27e4cc979ea9097227e43c49c16e8fa269c89ca5a49422687887a5e49c91877a4a2a644d2d3642a244c99aba1de8f93f2a69882a4409ea49c2ea32d3f29e21e7a9534c47286ca4a21e9ea160d11a69c85d9ea1ea9288f8d11ea5c87aa5a8b8a982ed1f1a68b87aaa233c99a4224216e49c66a3e4f41a690a7639c5d47393b23e53d3140537)))
(br 133
(k 9 19 0x9892e21c47c8b90727c4c4599ce0ee286439761a22262994f27a14f39d3113b23e3d89da8625a4945fd311a27a84aaae41ccf0971b621e5d8839a61b2484878d11a643843887a7645cb70b71b23446d8bb1a64f83d84d841916b185a88b1b234c9f11f1b24b889896a625d8928e943ccf20425e8089ea2e09527cd10599b29286d93f29e3d427c7b9a2988614d10f54c44c4db1314fc36d2513d45c1d29e9ca27e9686993324a6c9029b843cdb24a1827291713f4b41b222e7a97639c1166c8f724224a5fcb195225c1ee898f52ec2ed0133c6daa60554d9102969ea23e43ca9a6249cd11861ea689532ea5549f9b2176729151333a418626c51cd920e8b8174d93952520227e2a65482a4b33d426c33cf529e6d88782e95249c3c8c33453114f097146529071a21466189693326d215bc8f04d8939ce3d421ccb27c618459a20cd1cc3dca911628c8313127a20ea989f9b2488908e727a80845cc33941173d4d927a1074b49388f3448091512d48419e68a625d95622e22e3a52525a0b353d3112d1761b4e51313442945185193e1ce1165d92e1766689d92d34c1a44993b12d1b4739ca9097227619e26c33ce71762ea6885da9e988cb12355c2ae5d92d1ce19e19e8389f94e5544789f8cf39c5b89712d2ec8307392d12e7b8a31432ec44cd30d332c9f0d317639c528c30d272a4224e13f484979271869d89099639c98a020ee3441274b49f98627c698cb41c11e6589f3dc254454cd39c45432a5d92a1369284a93e679b28686793d0cb2a43d491896a4e6d88786da5eae84f51f54c16e33c5ca5a176918838b749d0d0d90b917634d2d24e8b8938f527648d150809a63345a9551721964f85c9761764b4a9484f1)
(br 115
(br 139
(k 7 15 0x3dc47a3e4e4b297256c929150f708a87b91ec18aab1a9091f2b6a985545d8548bb4e42245c87327c304e54842bc27c449822447291eb78908b79762453721a4f443412a30d0d41c4554f0834f424a389020ba254ab072a7a53c1488a8e227c8f0af19a9b8729726c89283988f2bc2bcc324e2e430c93a2a12554c5c9064f4e909d8c306191e578bb5bc2bc5d85d98611632c4ba4e8689daa64dd01)
(k 9 17 0xbb125079394d9202868678e505d8b941c3c971544868f70528c129e348eb08f2bc2549b095124314618f2225014842aa1867289c98a132808a697686a4e04aaa680a3e11f1ca1736556f1014dd210c52e43953905bd1f4052725a4f49283652541c13e598619062bc4c4db12206593e2bd7330a59c27c4886695e6d84896655898a7e40c4c44c49111f5fc59d632aa182808578eb27c40c7595727e2c64fc6d8b34cc3144c48324257853d313dc23d1f1cc1666084b99a30c75891205534542426291508333c30c5c84554f24a9889c8e548449ca78cf404530c327214a9883dd312444c4cd1dc25c668b922a13e2442e98a40489095272455074353b17d0489b654c5d8eb4cc9f9071314044fd2726e2e42628a95326e8186c92d0c308b3344e4b9122929152e20cd365510c194349c978939794949119e27c186939cab98a58558459ca938cf65c26d2d29e1ee1b23ca2a98832d2712f30d0143417f4fd531468fa8e1822bc6d8e527a09f19e4e5214547790714f10e4540a68a99e50c8f897a0613e83861861a0215e438598c61824c8cf1213348f54c4ec3a440ccf2620bb40c5b8c641d532044c421c9da4204fa7660827cc15344c4cd17618c4848740c2ba8099e9b84c46ca060e540d2506d0a33945993f1de575390e50a533d212e428e3184a9b210351d710e51b22bc9fa9a04192a6c93f33c13e9da2a1b2125364cf2e24fc3953b1122e5510c2aa23944ed154840cb1e4510c633c44a021ca1868084f99e2e49943523))
(br 139
(br 91
(k 8 16 0xa39d253c43d3d0e921e9d8f5097a422429d93d224688448579a20f7272688bb2d41ea689521766083c8a793d2c627a6195e24630cbb4042a4404af3a42bc4f49da022769092e1863045d8d113d12e8089ca2a0c33a5250bb0f734492841a0290aa64784f92509f4841e4579ca10643c22ce51a20d222cd319a9c87290f22a51c972e422c908b79761729c89706343c8084795e1724f49c9a69b8404b99574e4a395b02aa2da721e5011ee56cb2a5e48c4e537127454928a3a5a86827ce92ca1044a8d226420c8d0493223a86d04aa3e5da725344e44697209b5744dd0d24e12a21a34a9e808f519d04b84d92a80869a3e348a909f2e521121454f1)
(br 109
(k 7 14 0x1ee4fc7a8ab95e11e0aaaa84790f3a455c39455a72455010a7a02454af1ca2a43948092e47a42b785a85592d24e748394ab22a80844d3f25e2aca78688ab1a62d53928690b320912ac8109ea0227281887a763d492857a5a11319a4ed014853709d843caf4bd0124e4549292d43459490829e555211d4484a504d8ea2953912a8083b8a719e25d4722a3d4f1)
(k 9 21 0x1720bb4844fc8f9564b8c59de28e2e49c9212024f4a715b2c62ae418bb2bc24212e2f91f1723bc87b16408172204d90973458b10727a748ad8b94843450123c106759270ee2ec1b47285d8832544c89112e578759573bc3d4838d12e41a29c84aa022ec488b90b929c730911762425c8d91a21dc878ef2044a93d2ca4549284d1ca02e92e9e9021dc255072726c847c9715e74820d1f14d2ed2113d0af1dd010813448f5bc23c39825a50c73272454928e52bc1228191e6c84790209123cb90af13922a839d21328089c9074842429f93b16f0e5364688811d29e8729211729292ea988384da7215e688a712525c49c9782bc771369ca02868868968ee0ee554b2a7225a4d829c4ba022e52109daaa8a85d9213d4f102bd251252a5632e24549e84b4d351c2e48aa1e12a0879669e89e8919767aaa60f54bc0e62ac954b44b48f5bc5c8c289e9ea9b89e8559ea2e452a9a32a868ca8434414b4688ea13d1525756f0af2c65fca3aa61025c8878a94dc41d0d4942bc9e923454d91672b64dcb68bb28e53ca68a39d2454c29a91ea7884bc52a7a47c1164fd3d48c2bd1540420c4fc9bb0a26e4b56d13b2964dd251370578e2b689da4a1e20d25a8969767a85d9724f80f67892f1a44489d95627630c978a523c54d430af4dd014842ec22c8f19a0788992d54d0913148a9251132345344699a13d454c30e41b4b91071850af41d531072e4264f126e11619a9f8f723c2a63893750c2bc9b996918314a908948423cd11851d2404254ab1254844912525a868b29e22e8404f111e25a9b8aeb0a2ba3c5650bb2e432d0d0b915d206a993716f242d6890b0a2a4b890d494a54e4cf)))
(br 109
(k 9 20 0x4f43444fd0113e4e46b13913e245510809a24c49c8d315c25c9316f4ccaf1de1393a49890133d131134940af1a4d113628c6186194a2257509b3145cd554044992d1ea1032bc7a9272e64b49f09f41c30ce54841654f4255553c429454c951ca44c5c55523c23d2d0b7a264e53724a2ae2969ba6287820229a90ade33caf28e20215e7b94724a1ee878e5226ab8ba9010a78c319a908e52bd032ca24296a1a25a12d49ca32ae33c398ab8ef05290d55cb299e4fc3bc594535734bc4fc9b93933d6f10129c9e89ba661e29385b95724e8a95e25a202579ee22641cf50a393923c5393f0a713d49caf0af07751c58d570af29c8399e81a4622a1ee3d5311154042ae97a2649c83815e23ca393f45491a6253c23c678478e634c27cef44c9389688aa6287ade2ce2de33c90a5e3bc7b9250f745461c7b95722a8790754c306878345134c49192d019a448d15f50148492874a0e9b81c4122348cd4c5972aa59c14c334f712e28e0712423b9ee34ae628e262a8a9e0929154c57330a1c53903c8af2d4aa9a241c4c857813e3a95e4552118a083484cd1ca294489120cf25e3dd2112a59430ce52aa4e48a8ae8e522a988a393748d014342dc43c8a92d1dc48c34d2f0aea5e8791510f49d3d10d0b744c87a9e202908f53c53b)
(k 9 16 0x2bc2d4d127e5942428f8af48455a022625d94740c47c81a9a23e404b2a721ea133484618d32a68fa0e17128e81861a722cd3d08f8b940d2d0b913d2ec8394749449498853d2d2ec25a5da4213127c6cae225aa3862844a76206baa024e50d0b51310e64888192e1a2434af13734c25c4e4d10af4c49f092aa24b45794f1a22ccbb1391654350144c2d42d5392ca40c0e6599650951e2818d126e9e93112d14a5949889696a8686c8a92065c426d0d262928618f11667aa1e19a0559522cc7aa26364839ee2423dd0105a9a22723c453c83a422c6869311314dc9f0f124436458d0d0d94e48310d12f4849884bd672ac26d37404af0ab90758c57857a7251c7ba6628e1b24850d0ab4041229e92113e4b45e5470cd15e808ada727889790d2ae988438cd15e59cab89ca0ea988393928e244b940c2c625a7b96f44c2947aa0e0ea2550d04d9b292890a2a2a215754d1f1ea4b44587a9ee4bcb30b1a0e0f51dc83a8e0eeab85c90e0ee21caf40cbb0b712121a3ad2f2064fc29cb795347c10e7289ea4e40ca990d0ab21a6889ea7e1032aca9a3e5785d896a8e0bb3650d1a24e45449ca4283854c1d4518911dc1dca70f121d030eb07711f4bc9ea06b9890939262578b384e531302a396f2c628e93936206689de21a2ca68841d21107434bb10d4fc4855706888f4e48085783ca021e2488ee2ae122479762023c48740ccf30d23))))))
(br 184
(br 133
(k 8 16 0x24622e9e9330cd18f44c61a7e1763dd4704ad514544ac1b6348b719e39d694c42752107b89711e7a8b72744fce74c4809212a443c8a9b2be89f85d89fa622629999e17c45ca38f7136136488989ea4f8908a3a625349704bc9b1dc738b712e27c13e8b89291533c19e988e93dd1306785d9529889f92d22a4f9253d49d12127609da2e908f744c7a8d91d215a36c36c9b29e1b67a83e89b18619e6c9a239d3123d6f11305e4cd25a548a792b5a5211a2113345511b2202256b48d11b29d8679ea226748968488cf1693345d9ce17612b2a4c48e63126687a922256349ee09f3045d8a799e2dc4d9d208a956738cf364122738b727e34d1f4c55319913324249432d311314b579073a620f74c4cf3650d029cf543c9192d0b74bc16e7aa3e1b20c34b474aaa50cae867a9a4bd1711712d4bd0d09f93b13d2aa61ad228466979484f1)
(br 121
(k 9 16 0xa14549d8b19132764350119a3d4624789994b41f5510450915e52515134412d24251c2dd3d44c668d129e5441a63350d24a34443ce5049a9a4b4a992324a8da62bc8f22420e6968a9861a365294f1a214a54ca3a621254c4cd45cab91f44d5311346c274a991b3d44553b12d236988a99310b72628d98229a19a9f9561154ec9789fa262564851f12145c2ecab12114f45d1b4044949e89da2a27e4851329e788d208fa4a22e8a9e24cad212b4544b445d011368989da9e22626d251ea34423e23e9dae627e4d92b1332764accd08ba2a47cf548424a8f86da2a39c44c8a89d2dc4bca9923067a768aafa2ae11f53cb70cf48c54ce707325c33487a5e29d1b1472ad312a444c345171131133449d94f54c28e47a620e7334b18d118613f455312ac28e32e99a6257c51c4da1e28ea792b0cf0a351c5cc6694f1a687a762ae4c52f09da6251c979ce19e6891743433c4949da1e47c51c8994f15e2268fa2e78a7208791e11e8b844ce52ad3915546c344728bb22614a9c87aa3696823e899568a89f9570528778cf55c7746c538aaa8e27e3bd1514739c28ea98ab2768f88d8a72ae918bea1e9888990f0c345c45c4a92b4e44f5153c4d9)
(br 115
(k 8 15 0x8b89ca464b4d923e25a4e50d24a2468d855851c4e56f36d3b2563121b69d895ad23655313b14f22a14748c9b07291e50d3d1152b55340c28e8aa4a22a9c89cae69d84e53b54ca68394519b29186ca5e1473345d8b74ad0d14747c2a46c8579de27a3944f4d918b2ea2bd4d10d5e42d53f4bc2ed6946d311154f43c8f54f54b09f4eca194f45c4ec9588f8d2a98aaa9a14f2de34a5e14a3344f44f45092523d5313d22a988988334db1a4ab09d99e15e8aa1a9c87289f12f4e5790a18bb46c9c93f29e0e28a898898ade272a9a7629e4e52f13d1550bb4f45b5391c5172a5210c308f27a4951709593351c918a98c32fa9d89d0bea7657a2a051a8e98852a2e8f89f8bea5658c8b94746ce911726225a8f836ca7ad22a430c9b077295210528c323e45430c8f4c4a782a48f4ec23c919d6a984d93d15e0994f4c3040cc31a4484791d2a684acc34b49d13b12622a3ad472ac4b49893b43501)
(br 139
(k 8 16 0x22a4bd6f09dade92852aa62dea689d87499e2269189e8914f4eb0b99d2898cd13d344b68b7a9e4788994f0e91a233c8f1b62b85bcaf09298644c6699e24c344db2ad390db08f16e0509863492e27644c5095e27a53cbb5bc14a3356f4e43343d56954c53449419e898bb12627a33c57986b4ade2d23c89c84e4691ea67aa63882265d89f1c4a948415b1ea53d3d0af33c548e922a51c688d95a51b02953b5a48a8ab0a922aae88d88d952332152c4a2633429eb785ba36b4847969030c695a45493a2ad3b0c33a53d404115345390d14b4aa92543433c126294a39864e4136618f523c608d227653433d2d14749433d392642944a8ad1ea1ea9691536453ca909c92b30ca78928c359430d150815545b54d3a44942aa8094713b4556929a4b420c8a9d20cd51d3914f1ea549b629e09f484548991d25553b097a42a684ca5a11647c284478d2335392dcf1)
(k 9 19 0x132b795e40c770eb15e40c9311b20644c870b7077364bb03b8b71ca2cc2bd2b5bca99030af21d1f11f236a3847c874fc40c5bc2bc4895609140cf14e44f49c90d03b95e40cf12643ac0fa48877146819d277840c3bc993c4244ab0a347c8691b29c2d22ea6c903122988d12a24e4484749130afa763a4d0a6240886a9e1131e28f92513a3885d85d46c46c8f25a13b405211dc46c1a5212264e4968a9a4a56846ca9a623a53d1532024e446c9088f40c89a9e12d11e1c539434a5057a364048792d10110d43d3b09711f2ec344af44cb710f0d9262899251252628f92d51c3642650f3d41862bc788b519a2449906043e95e4ca0215e90857a6213110d2624949e9212bc4889d176bc8f11a42029685d49113e2540ee489474953111b24251c405314f42d49289895e2a68997622a688579e254868847a2624a988899311cc54d0313b3c53911b0f754c3d53d25a44c0ea98a1a12aa8889a722ae8a9b20aba628d839a2674a466785b84f5632724ccef13155c2ea3d466a062dd471032ae9f88a9ee3a45446453f2ae9894f5bc15eb7a464b4789250ad16f53d2111322aa989ca1a11554c9c94f2564c42628a827d6f4ac40498a5a131454aaafa4e84549c93229e98a1a12b454f143c44c9e874a664ac918b4a422664e50f3bc4b42de5f4809252a4a8a2a2a64052121a12b4345592324a156256a990d4542bd214e4f74ec4b44343d4f1264989211031471de2dd1321e9c84ad0f3a54d10316f3dc13a87a020b2ade54d0f4f49c887a5a21e92854d2d0ab9475bc2dd534c4a885bc67a62544e90734e42bc989392ae1cc55d3309292e679472ac2540d29e9015a49684f9d22a49c9e289815eb7ad229e548f5272908535011e22724ed210bc9251e5310f1226276535012650d4bcdb)))))
(br 178
(k 9 17 0x12b25a6d814a274e50a553d3d2aa2e5170c309f4ec6d8ae85295297a4a0db22e92a2a04ecb730a63cad2ba6143d537276528a945d2529a2266d89293b057a7622e939b68a9e234436c22648ce93941729d92d4344b4f10678c348c899031131e678878a5e28e7a8ae9d29282da3a92d48c4b4f33444fc16e6da7619919e4c8344cf2e5230db3a45b4e7455510db1ce3cd79036d0f25624e2269b89d8cd2ad171e21e63951b033457a6e8b86790348c33c72a36c0a7a19e22697875a6ebc814aa791333c15e89852a466d89783ab2a27652ad212f0eb51c61a1a5a43e9ce1b64343a8b508d952152868f11765283ab127983a44dd692269d82bca391b33c39cc348c4ec2dd1323e79b0296848d8124e0d11e2b4a764fd1540408f1072ac75172688a704bd012a44ec898b940c16d4dc48c39956898b905b57d2aca98b94ecd133c40c8f9ca19e5b848c8a99a05796e9784787333c19e9795689855a4e2467888984788994a0e666aa62265589390f3c53b36c1ca5787930c32ca50d118666875a6e478688e613e2bc2dcbb047c9d96eae96d15e699e20729a613e394af2dc5d9720da1cc539560698f758c28655c8b48ccd0c329440c5745494a286918918b91b448cd144c3c45bd2312554d3b09dac644cb733c2260d2479275bc344cd0a92941ee2bd6f1cc2ad9908f19f2bd370c319e15d22ccd15e1b4f136d1702ad3b5bc668eb0ab0fa0e65285499a3ad530c099a9b88ba4e0f218c3683c875a0e4f91f2e4e704dd014fca985786d89f5bc2ad530d94dd170db09f15e8983346d05ba26ae88945cf10b6a2e47d2b08b2565c889895972728668668c3a4e9b8c32a613e3988f9562e4d13cd39)
(br 144
(k 9 16 0x18647c8584099e2dc950a7a022029583bade0af13a3b94f47ca508d9e69e8255950cf06da026689e97634ca522418647c858b7a7a102608d27286698a0859171c48108ba025b885a5e126404e70cd08da2e49c9696e0cb23e66a164bc2dce72243348992736d5500ba72a36348b7b2a12f46ca51010a539c858cf0cf2163a88396f19e6d81cce71b633cc55b412f6543e96e36c85aaa3c8ba833c7394a80867b2a11730c609ca0ea394791a20b71b6a78b514f255a90b56041a4e50fa578578868af1465b89d9962eca50349561b6ca8a549c3942d419e4a9e6394690fa19e528c2a5a8987882d51b0a53cd3d11f404cd2258926218145c36d552623cc4c4e7127196578bb0aa5a873335171ce20226c518b530c2bc1a4bb39467841ca336c3945a8a5057aaa66aa647879830d232d4344e518a24c44cb69b60d2668938e74c4ab0f70c5176978c313112f294cf0ef0b733c739e686845c629422661e6ad94a11729ec28c54042da8baaa78a7216d48c498618e74ac27c408790c25b84088b0d33cc838858b31e630d2b0712ec1766793e52815e34cf31de3dc4acc31541545ba2e19a314e755413b3cc25d0b34c9184b88596e618618184b70f68b98a0f2224e7394b9)
(br 152
(k 8 15 0x23640c48d0d5d46888688799e5a8879ea21a48c3ccb710f36c47cd33942dc3948688f9a279826cc3294679720619ca0c33951b1532ba8f8b91e40cb5cc7929e0f24d92b434e70c30e743407d434b533c2d4db0ea18615e434cf1b64a86d9a20b521a4b4cf10d3cc4ace76d44dc6895355415e738b721a1a6798619b672a720db0b523c5c8811e432c9da1a4ad0b0a392321a2468d99e12b46c4982ed2b51cbb24e46c7792b2ba1de4bc46ccf2ae8195548c8f9ce2a639449d2b3cc1ca46cf318640c9590d43c34429e9584ba3ea98255754350b36420433c15329e3ba764ac919b61567382ad2b2a6858918e72164d92a10b54c818db29443c30d23394e9)
(k 9 19 0x66aaa4bc3a812e8b89d216728b904f4551724098a1f44dca507d22e4a9d2574688345230b73cc73872a0e42c2764a8f536424c74a1e25e34491a360579e62dc6185b99e39c6d9ea3a44ec2dd0b236688a5a567a9031b63a47582dcd144d9506d874a464a8c50e939446cf5604394b94b4102969e21722766881862bd3b246959b21b29b93323618675872a2686aa21ca1ca55444c6daf2ca8b494a0e53a4448a506d9d219e9188925451c728db5e436d696046886258110b1b625648c979862d2739ca09d29472b0a19a68a7a1ca0b695e244528eb1e579435010af12223e20643513294688b5068a0e0af33c33cd10d13bd131ca1ca2c6a98f126e81a4625a1a23bc3c50f26e33c4bcb716725e96a261de33c668f72769186153b4ac8382da34d2f16e2951318626695a1a0cd344558579e2939b612a23c3c4b50d1554156578a528e7288688698a26e3148692a3444eca992319ac281765c8f161486a8e28e5a99e0eb23c9d9531e2434899260e512a11e689530f74349b95e3ac2542e4e534c554314b933414a809472aa7884049510d294729761e2344b52dc344678478cd11634c728b719e19e86937404788878d311612a5ba8e11e7b9b68b88f98518a2d445c41c2e5176148f8752aa2d42e5991142ac478b939413b4052b1720db4ed2f14749d0d39c1b64bc4bc3c56d33451d2745c53c5748ba3eb182bd1724e9193b13b43453cc0893aba2ba9d89d92a27686a1e13e45c14662aba18a6d8ab9de26e868d109f19e2bcb510d5540e68089125430c578bb395133cd39)))))))
(br 82
(br 166
(br 115
(br 128
(k 8 13 0x31463830cb8ace63863aa61669f85d93939456c4dcbb615091571534bca394f27e2623153714f27e30c9b40d230c51861762dc618ee0ab4ac6192a27c9f89f84ea56394b31451d630c9897312353c2dd2b11263a3e2722de274a9a764dc30d3d0af27a33c658bb53c4dc9e9ae1374e5590638729769c96912a5c4aca8a8b84484285b86b976448cf0c319e47ade1564ad7d0690bb22484aa61e42bc4e85598a30c30cbb3a44f49f9391096242124492b5a4ac98e9082dc891570cf4249f85cc8948523062a769c9370bb1ae314598c34bc25eac89c93219eb4835a6e8b89c8d09221e418e9c93228a2ec628eb06930d694ad0d)
(k 9 21 0x21a3dc61216989692b20e51a447c63a7a2bcbb0cf0d25c8750a13153902e4610c74f5391c431c25e33c3944f9ae4e98d061314b92e2d48868308d08d25c8f26240d28584d97247c67ad218e15e46c47a7a4cc628c4a3e18e35c729724484f85d98a395594844c89128202c9126253d0e50e54f431250a72282186728950e54b4616445144f51b21620646d2723ebc822d3d0665410c29ea2e42c8fad20a14e5a10a791b21645d4123ec089e89192b4e45151b23eb888f87b88f45c575371563325c4729854b48d92218e25ecc82ec950bb40c1864aa5625663a36176ae85c827d2b31ca9a1618e176818b3256b8823633a5625659a3e1ee31c46d2323e72a6232214f18e136b88b91de3952323e98ab26c817650a72564c8847c2853d13a245175c4a289ca8215618a2ad6309d9569585597627c4f44191e2e413e40ca5a7649c40cbb275210d902ad2b36490a16989d227642c4f486a5e46c3a430c2cccf17648891a1ab884e4a1236c083bc39477a4e9e9a912248c3dd0d1d2a082cd530a33946d8ef06c8bb3941566c9de236a98ee0911dd0d0db21a3a465053cef2a66c8a39ca4349b0e50c754cf50c78e93bd3d4c42ec31c67846d8527a5d8c293e19e869124c44f4448e51c4394790bb085a7a349422864c4b948509))
(br 121
(k 8 15 0x750d711b47c890cf55c9d91f42c4ed5b2e435d3316923e9e89e85ba3e4cc67a721a647d594840c211f28d4f1332164d885a565ca6224445c9b85982e4a10a14dd1724622e13e508e547d3910212743d612361712a64ac9110b21eb08979429685c8ef05dae23951b0e557491846cef13e8f877aa64ac4ad0b4c4d9095159434c485d8d718512b314af11f33d39045cbb27c194cd1ae23c4346699e1965584e4d7045a426584599a10a6789590d22e8d8952bc8903151b2bc9b8224af2ac26eb49392ec2725da1a5088f89b89cb0a8b859a566ca0210104da0233d69484a292d051a5a204d9080a2618a1b29b94f2028b8db2562664acad985485390a192b22656c93a424488593909c8d22725798a2ec314698bb22422453c690691129099e272bc834881122ac82249f1ae33cb9434f1)
(br 109
(k 9 15 0x42cc4844a7a22619633d330cf4849e8909ee15e9387b9212624f44f44888933c50a5e12219e99867a5e4c44bd272424e850cf707b8ee0ee638f51961225799e2852310f1411ea4c84f50f1ea2d44991221e49c9794285a1216e22e2468689ca421314350f33c0cf4349942cf110b1664cc2dc42d0f10b15e8b885a8e21e99996196498b298627228c409410ef2744b84f8ef1a625d2131445c4242bd391e29784589f4842752309da1e44c9e9232169899e748a2887a624cc43c54d394b415e8999e0c343c98a1219e4ac84a1a16e4fc624d71869085784c9ae33c6685098a16e8697b59cab9864cc6695e15e9f821a5792d33cab8c51cc33d0344d39434cf21218a899590af4c42bc5b886a726b86796612a224cd067136126958a127a61a1e978334af04793f10a4c8c489928451c8931c5795e7890353c3c53f26251c6689133c31d371313dd2309f8cb2ae2244798e2564b50f19e25a33c9796608555c31ca119643c4243ca5a5ba160f221a4e4592d207b2164bda110d50418eb9ab22b2a391227250897833caf18e2caa38729869c93215e24265878986314e945d01)
(br 133
(k 9 18 0x4ccd71ee4b49890124227e7898e1ae19d270671465d8458a324e2ec871570c719c65a2e18e35d070339ae97872895a7e4b8be1761424c490898a561124ad0131c3a50747c28c3a4598d93dc8f0e915342496895a623c425e74835cb911f3a52105d88b47c4bce516653d0908b08931c598559ca53c86a021d254c728c70c742439432a02878f10bc34c242958d72e44c9411211ca74890a1212e28d0118e0a14244c89e9213a4484b90c71729885d84492b31d0147c31c599e22f86989510122c4c4b7821a2634c8798e08098e89a2e10a274b323c0a331c31c65a0234c21a4286b0ee3d4f12243c4989721121e431c6b2842424c4d31421ca276909967493e5b85b8e509709690145c868e516617a5e1210bcd70959362025198e09743d3f06385b90216ea285e25d1f0519571a69788792e12125c4d8958ee19c3990f45c27ea39212022be8b896a1e2624851f31c504908909d28383386c9026b8be12e18e1acb50d92744887288b8d744c31c6b19c27a358c743c1ac7313d06b204729a61b24a8a390721e518839d2478274f109d4241e4b90ac840a823c52d0954c4d90bb0ce8088f86ca62484839d24f98616321e25d0906c96680828aab966a988092a24624624684ace2264f53f06ca5a4f51f31c31c8faba1411e29684dd014f51706c8f523ea9a62112276788b94343a427c1ee419d21d227cd318eb18b18b18d25c823c9f25a7884f8ea23e4b44b4f111f3a41a4cb2ec2ec2764fc968d27888940455cd7484cf)
(br 139
(k 9 19 0x488c8a720594e58109cb0212219a9eae2748408e95842369e87bb320bb4f5690e92ca9c90d50422c4f8af0af4e5210911713a435d41272434990349812b291847a6e46cb094505148911e9c86388f0ab5a4691a1169504d90d92642bce91395649505052f364504e95c42bc2ac5d9129084bd691734e50d40408a5749ba722043a49ca421321123a49ca426150113b2ae5950d3c43a41a449869a722ec2744490a35d210f14340d29094528e595612e40ca254b290d4e4a084a9135a5011a6069254610855848913902bd014e46910131423634976584b894209c95e14744cc713a25d011a64c8810f715347cad93d12f14280880ab29089c834a0209ca261a697a1a13b40521224408809322b651cb9101564f10395410af40450a722d219a809390eb584a09271429e820cc527a2743dd0123e15e1a64189733d213a4b705655b07747d21122264a088689090d33c51c9d16959418aac921172ad9e208f4e53d16505598a9e8a393933c58c315391ca909d230227e3a571171142142c893d4e413b4f45916f3a4ada8212b5052d1393c41023c8e929627a35ac26c89e84a8728821dc959b21b2a282de9da7a4c887ab20af44c8f92b4e40ce508911328683493d272565211210771563c44a95e394e9404c3)
(k 9 17 0x8d81dce92ec9389f10d51c434908a393e1766ca0e16e51c8395747c9f87888391b36440cc523e05d8ce9795716e8095e16e41c4e91e10917c8f8818aca3e26d0127e2029e8ab828c5f57c9f8af0baa564f8838af1ec4fc9b364c705c98a3a49e9de2264245c8f10a997112d5145c937262878b8854d7155c96a3647cb305c8e91b2504b31e2ae880854d0147cbb957364ac8af27251d3120e15e898a2a1e26246cf140c4cc4c5132ae40c968b91b21312ec35cb946c789de0ab90a808b88610b30c2809322e45c4810814c44c4ac94529e4ecf14343a49c9591722368f88fa1209f3c484a76057a767489d91247d010f140c4245ca5a90816a488e6184224bb19a424a084097663819d0927a599311de1022442b25595718e98a066c820509103244a393216603b92a5593f28241cd90d931c2066c9329c82ec9c90d4243dc2756328e4e5312e458c15e44a125c49c93d4844845d8908d9176598ef3a43342b6c495915b4e52112143441c9090e3a4f102ec78ae22548d9660f15c46150908503d5c45918125430c7914117155cd909e9162264a912638b38ab92a51c6687890e27a4c4a798e81819a4ed8915e13b6248b14f15b4ecb3aae448448ab91630d5908b4243c87b9d29082bc899121125d845a12264564794350148ccf))))))
(br 172
(br 115
(k 9 21 0x14326e4cc868a3a4644886a5a3943cc7a83b8832ec6395240c998cb14f0f750c2ad332ec32c5d90621a7991213b27c5d98a3952112d5c41765c459a4a11230d2d24458c5d8a7923089434225910894f4594448e28485d92225a27cc55040ab4347aa421c4b28c51224f5390668a098631d471233949c8912e24c84dd0913928a4f481a461654e51723e02c91228e3b985245250919632829e9170bb28e928a39224085150312527a8bae274819e7b93f2c613e2ecc52723941464f85190331c408831ca448679e69097224227a8590d4c442461422e9cae22de25a23d45156c88598bb1868492210323ec09270f31128ba7a093b3a8492f25a4f481881a0e0209522244a88167459c9c94f64422c72a7a8ba820c89228b848a063bc638a08b30b951cd48a08b90ef22e5048928e6a4bb1223cc245912052513f14f47c7282ae6793740ca997148d313644c426e81881aa64fc614bea129184dd392a68f89f9275144243645f5992ca0c7264e548d4113f13b2065149fa4e4c448d2f2169e84883c891514a08a2a5e176988638cf2250d03b92218650c5d8c712755c45a7a24e18e7292f28a1452450d1034dd4105793753c9d847d855144dc55d734342ec6390d30d3945c24eba98d32a13731c33d0d6144357348501)
(br 121
(k 8 15 0x19e0ca3d432c678bb14b1274ec9fa16286999121d5210859522053127a264488225170894f424a8b92726627a8789fa46b08b09335c421629d611133bc678548bb43d2d0731531124784b5172ac54d370618a9b4a968969cab0819a22d3d45d4502912a2a4aea7219e85832c598ef2a41768b88baa613e3bc2ed532cd610a96143bd5d494910879ca1765488796647c176899de26e2bd530b342d3136412f45c5152315e868868ea27e6c85988b8af2ec1768b98624e2bc8f8db29c264b704c8a9434cf4b427c51c16ec28d315e15e45aca30a5951f45c29cdb062a8e86a720ca0d23aa42788678ab1e29c9370c32544f49f9372cc4fd4505b8bb28ab291630a2549f45c16e9eaa627e9883351736c4bc45d4543403ba6e4bd7d2ea448448bb1a433c7948501)
(br 109
(k 9 18 0x12d1520a94b487aca0c714e42c991d411e54899896a16152b893e1d472a421e259462a724f424e48850d2750418f49d614f42cd4514f054ac2a993f2ce5c43150d4b4224b88c516316151cb8902928998549ee908548b311e3155328a2ac53d0d24444ca290d504122c89121ea5c48109f4852f0bc98e24415e5048931a67851c7ba76152969213140c720489161315650cf1ee9984886390253a4624e43c53c67a4628a9789f93d071122879474b4204a295328e928658a94850b4240d2678419524f5310489272463c49894e28a50445cc324a24c98a1624615e8b844a264c445c4c52f43c21e548af1e2b299e27640c19c4b840a06548409162444dca3314e90f121a4e44345bd3d30c395450579865981cc51912244cd18a19e3342725789dac619a598334af40d174dc44d330b2a7e0c3264112394c7186314690e518e5589e99e1ca9789e92a9c86394f40c40c55c4492a12a628e550442481a1a918388349e2394868254cf18648a6208b31c25e6687320612340c5b91725e2a823cf10f15d4712bc224a312e2144bc7948501)
(br 133
(k 9 17 0x51c55d231311e24851f05d90106728d4758c364e50e52029f98e1964b85d8c741c20225d3f20e0f131c8092116641d1f14e3dc45d2f0bc2ec728748f126217690890a022cd1f0a09ca51c1522f9769796e1ca4845b90d1011ca2451704da266387b8d92cc5c8a38e534c8f08b88bac29e9251e24b498a1e2125042a45ca420a948517165276789310a0a123a863a024f89d9611e241caf8969091094fc988b91313c48089892a63843d3f2cc067136989b2122848e957423c638488ccac2928e917212a808f145c1614f5271275144fc9ea464b4e50969e220425aa390126426cb926286880a426189b861b0e1d261cd31433dc484a9a9618e4a886a5e25a23e32d212629f83c50d59cf147c4fd31266494a190d1453dc31d0714124a8b93e13e3c461ca948445c8495312d3c49158c25a22ea282546750420e9698e6c8b91d218e84863a624342e45486591290884a7a5d8a289e8929d22e4a28639b2c089f8a913336474ac215d3645ca621b278a1e26213f4bc9193123e4a84fd4128a8684491f13f4ed21404cf)
(br 103
(k 9 17 0x4fc5149f4247890321a212928aba624843653d1311022625a8839e211640ccd15e242116848e91073647b93e2ba2246c892a064c4748f120e48ac604aa1a15290af2172242849125946c93d0788a09b28391f2126389e89ea0e2e4988aba428197621a4fc424a08d91e26388497612a2e45483393d20e514d940d470b90d926212a7898e15215238a1227a212a99661123152102551f3c41b24aa0e4c42453d0f22e456d2140d391570594be98e2ca721433dc9ba422069f85f49550422455d4127e8689c93f4f5010548b344c2a4ab1723c48092310f1ea24a4f48991f0710d93a45ca1e27a809664c478aa612a2cc9119154d3d24a27a27a4a8a2a828086c9534c443c8f8a391f4c4f10449b2494989021564fc78952262494b940c27e0c51c44094f4249eae224aa0869a623c42e447cf140cef1470892ec4b44f9e243c315392620b2a7e55d4127219aa28b34045ca1a1522e416a214bb2249c8c50ca9125d5014852f04089c90f244245372c29e859539504166478549564dc2ad414942ec58c5488257428e43d3d08f156c8854844a825142a537494911455c452c0d22bc9116654ac2322584a3a762c29ea4a1769b8b8a5e163585450bb2242445d93d13e634a3a820f22e2a58359521125d8954b4810c294564435a92a825c42a4a29855842a4414e4d90358e949420d2d2725c89c86293e0472e4c29761d52116109525e4e4a28b91d2584a0857b0a6c8d492d5942ca3aa1a0d2434489411022a410233a5a629213c45cca78122348d9504d29952544e54513f12a2ca9c9571375153d063a722724ab0a0994bd7113928a868ba99f0c33c52140517)
(k 8 15 0x9d90320e6c96527a13e2cc3a4ef2426289091f4044949c93f28a28a8f880a7a23e23e5d86c98e3bd7105193e2bcc51071de4f46c91f18e9d8a210d07291e848731e24887918e484408254c727e394788813647512718e4fc31d1f10723c1dc6389523e244af1de5584a815e4a98e47d0113d20647c80ae20a7364810c52028682bd0139477932096a1aa395b10d2ec27211e5a88692e12a639320b23945150d10d4e49140418e9e8af1e42ec812c224caf12e2c24044094e14ea391f09127262880a82102929d20ee584a74bc3f31c728be1768f89f91e2025782bd2f0e55850f4f41d2ae9012e2122b08809ca9c85857116111e27c8112a9687481ad631611e474902929b21d24b49c8f12e40498d2388c53c48f8791729087b84dd3908695e10a639323325144dc66a1a19a4a9128088f89920278874893a7a408a08f127a548ad8f71754052101a4c53c47b889089484b92dd17))))))
(br 160
(br 115
(br 116
(k 8 14 0x24642498847a4e5149589f9ee4fcb1a462169590713d45c54ca2a124083bc23c778cf2048bb828d86546551b127494b290245c205090628c35d501272d6866884a4e20617677a362ca15a9ea2eae85596f11754ca289c9454944c41de2bccd4f44e85d99e32d1b0bb2b64049994326284ae226242c5b8cd06693146d2b1962a66790708197632c6291b48c15e4ec9c91b3141568099e335172a433c5b8cb18616e4f9390af8cf15e9e889186424a789d2ec2ac9583356346c9c89f31521)
(k 9 17 0x1ae4cc46cf75b4b883daba216b48d4a5a2369e835c0ee6ba7a5d8f713d33c4ac5d8999ae33c9d059179604c56541960e2174c516e6b97117927c2dd2b10b19e315695d43dd3913f2060a79763bc9f8b325e25e618a292f33d0319a9189292b2a61de1526b854cab4ad3d13d28ab8833c618cd4f50327e18e19eb1881a6e9884f4bb26227a619ca8d82566393e2629f88f13f33d0b081020c449522559d1ca2085c45d85d90e9c8c30ba254590c731c5986398a2ec66a9e272b397314541ca1885a56c8830d3b18e33c5d8c6a9e276938c09913353d15b0872042e8411993dc6688935a92a2e6c815d4f1d64c49d828a8598e31461a5610a19e308a389da565496905e4e54b5390ab4c42fa958bb24418a6d95719e1324a93f25e9182ed6512f5a48943413131cb193b48cd9085899156bd89e8aba0663885a7e4ad2709f92728acc83dcc71162ed3919924407e7b8b998e18a4b84a87ba5e678939960ca5d95213e186598ab0c52bc514cf13f4dc514a792731c4f43952f2ecd945d0104484dc999125da4210d33d2f15b0ef4f49989e92133c4cd9d0593651b0891222a5010568bb46c31cd94c440428cd90911121863dc5d8a3364668ea1b24047ba761522ec598af0bb32c6690e09ba7e2b4404af0d928ea798e29e5b831d0115e4fcc3264514b887baa64fc2ed0d25e484cf48c28636c5daba2cc5945d4aea7a4c4e50e553c4c46194f4fc2ec9e9de0892ed2149d09))
(br 109
(k 9 16 0x65881ac6314b88858a996f2169e885af227a998f735c4cd391074ac18a489130af4ac9e8314f7112908968514ef44d330c32fa7b98a33c4cd4512b5bc22495aca12e30c89a8e4f52f062a5e13d32c4e9561ee4086298e9382741a4c50b31dc7a8af19a7b8388629ee2bca3aca16514f51cc712226259cf715e67851ccf4cd2315f11e0a931c9f25e2dc27ccf42d090d70b793945cbc92126640ccf0594af33c9591324c14f1ea8b99e2754704ad6945c5489588931c58ccf42cf108495e1462a44e89f31431445ccb42c32c62a660448e69c8af13a22c16e6990625c25c42a8e1125699e7484bc5b8c518e23ca78cf2642662ca5793135c9b8578ab9ae28a67857a069789698e898334f716e31d2b13b0438ab18a5483089d2644e4ab93f224332ba97153cc7057a7e12d15e4c84a91215e5488531c4ec32d4f40ccf03b90333d2f0a919e3349d8af3dd23063a060cb40c7b96f2a453c25e54b325853f2962fa11e9193d55c15e2dc65952448a59570cd4fc9e82dce527e9d8a5a56b48818669ee1eea28b293722c2dce513b2264dcb194f2bd3909715e30ce945d01)
(br 133
(k 9 16 0x1763dcaf8ce2be808d714613f1466386749c1ae338a32ec18e3384fcc755c658a315f49c870cb27e8b86b92141c31c970908d935c9f8cd22e2cd2f17c19c28e548971227b8a323c4244c85da0218e2642a52104ca9e808be14f1522f9e20909962f9d21323c432c4ca022026b8449a61527491e0a30811d47889da1a196809212243dc9d9521ee12e2745d9967493e5b82acd90813c44043644089545c78883a1a4848f031ce524247a121ca2dc23d073a41ca434434d722e47abe13131c23c972129f827e7884948f3644c88b925242af98e12b45ca388b91e2ed2f0e90c7365070d904a9b26386c976484d717c08f2544086b0c728cd91e24843168b9d20d931d0927cc30d904e8599b2698cd12d2124847898e0e92b485116bf86c89f27e4889795211312a6c95d09543498863a124847497621218e48cab92d4fc56c4ecf108b15255a421251ee254d90d92a474874a428b85485497686ac611624219644ca992e2ec45952264d7054a1a4fc4b88988495748c9898e1754bd17404cf)
(br 139
(k 9 19 0x5950d071254404484cb10a19d2f40d2115e2029d833a26358628af3dc1015d4690be8338d280b524a88986b664156628358f7594a2a72023c4b0c6114711654e4468388d28099a5486b90211b0cb2ac479525d49116527225424c9d89c95e2cca926452c7a817cc511226eb492d0671451c5391752647a92a071104448389ea9083889c9015a42ec214af11623c890af264cd3c425c418658ee28e56c46c2085d9029e89691227a226baa021694b56326e2029c92a15e58c23d1312f0bb44c9ea6e27a1025c52d3d46b0b890112558c9c8952cc081584b35143d4c727625ea78558b32a432c9c95e7b812a5693d272225c12da6442a525334d90ad15634c4585488b4ec4dccb080a765989d93d2ae46c2daa793d4842a44a99a0ee2429d84fa4a272a7ac6578ad8f72d2484ae89092e13abd84ba9658c584d344ce9041ad208355c9697631422c51cb29129c84282bc658bb664668952243084c82c98e43472a722764344c9e213b0851ee8988359433c63aae15f1ee20c57cb349ccb1230be12c2d844d572c621833906579528081964b4bb2a444c2a47aad24f4cf2723143524493d29e7ba4219e27a5787584195e33493897314808458af06310625c693dc274d30f718a2742749f09d394809967496e22612212f33cf10bb0bb1227898a9c93d10204ad712bcc504a8f1272578971ca809d203898a748bb4842ba1251c4b099e434809e24f4202b293d3a42ec4e902b489e8e511327a2088106113d2444092a0f516452d630592746b06b2c62cc4ac9513d1027a85588118e8982ed2d56d9102457144c3946b102b08c899a06b1644f4e512a2e6b1872ac20ce95a0207713e2cc4a95e19e27c8518f25ce9364c3)
(k 9 16 0xab0af2124ed0d09fa1a4f89f96626e698999de0bb19c4fc57a0225d0303ea0224c2cc732a42a48f10a204274809128681dd4529e78889a7e968598afa062be6c8a3901054a02365036b428e55d0368c35cef10d15f2d2818af15b4b421aadaae0ee40c6c8e9152b2ae210d4242ece95741528090d09b1122b5474fd1b0a3a7e1762a50d49455ca78448a94ec7a9032123a52109f04ca02364c708110d2652f0772ae49caf0b79470ee6c8934fc57440d2f21a4f43645d92a4842ece941c7785d889abab39527b9ee51c59c874fc51d0d25e112908418931522bccd42431c424629522444c84ca0e40d390a91ee9888682144256f2649c98e15e818bb10d3344fc911090b1a263350d23632a15e314334ab5953f066a7eba84252d1132644283898aa98a78cd40ca94043d40e25787a9761124892a15e4c84c46292a514a913b1033d4a290e21a4049c903132594cd3c42a4898658a9a364bcb32ba07a90eb394f14f4f455d2f087335030ad22677840c990ad46c4f485054a261ee8d88719c9c9430952728398e6c84e8404b32a428a549161664a89f085152908a99763bce933d23)))))
(br 156
(k 9 15 0x7b9230314db17634a122267987b8bb06da466286d99e22e36c6786797615227aa9945314e95c418e22e22e799b21e60b933d1716e548db05b9e672ac20cf5c4548e508919d08918ab08cf3029d9b64bc73a123089185c5232564ecc310939427d2f09913d1864acb0ae22e211e189d218e728264e72e42d4698bb0f731c2c96e8b82ec9e8cd45c8f8728b944cf310913b164188639ca6d9421031034bccf1e60bb1a42ec67a4a26444c798b73348b2ce27c4392f0364c31cc33c8b3a55d0e90349b2458458ca19e308990e213e33c19e6c91631819ce90e9584288851321c47711517048cd91172857106c986ae861a762ba51c9d94b33cc70cf092ae2276ae8639128b92f24e44c8793336cf104c8af0e68b88ba5640c45c15e3499a6d86795b28e54c35c89a2e63822e9e91e4ac4f537095b126386185aa2e1ce45c6198e2a69588481e9ae4bc10aa195e6d932cc831461932a284dc27a6d98e4ac2dc8b90a18a4589796a4c87903348999e27d2309f4ec9582dcc71b29b8b71e24fc2ed631a431c7909915e79a2e11712322e63903264264d939c15744c9936d85114212918a38a398e54d1311747c48d3b044889a7a2a644d610ab2a6b9a2e4acb704d99e27e40c959569789d89b94744c95896a1e26e26c4dd3d05f5cc95a2e15e979b627615618e27a6ca8a35d1709951c9187b92f49c49c8fa1223ec49ce13749c16e898ab25e26e66a2e22e2bcdb2a615e959e654844c2acc316e9193b0db2261b66582dc579b66b85097611e1e42ecab30d1708f09930c45c47cc314624e8498e27a2b69392b2ace739501)
(br 146
(k 8 18 0x23e1026c89d19e8b8b18bb21e85839c8122e3886d93b13d13a8bae218e4ac4bcb893e2c218a51d3f2862bc9988f13ea392715e4fc998ae9613144fcb0840a5613e869ee147584a9ae29d90f0f7156274284c54bcdb0a9071099152b885c4b0a76409b628e07151c74ae20ab952a38bb5852333c31c55813ea390f4ad612a6034952b09b616e4bc6d82043d2b62acc72850b0205812e26393f04e9860ea639b621a2e26393e27a434bb39d0911b21e47c44c9da1a14b5a44342ed5d152798b48f36047482ba6cad23a4c345c0a1ac66692f1d28b9471e61d29d99e11733c999b611351d2303a8770cf274638a387aa5e4cca70f347c990a12042748f8bb05d314a906793a04d8d28b98a2ece95c4f1)
(br 150
(k 9 17 0x35210218e6189199e2a64acdb58418e8586dac23882ecc706909e98e40830a1a6d86da5e21636c1850d30ca10bb15212b3dc5850f36c1c4e728e0e297ae206936421c5b8c718a19e5d95219e0a1264f31992c244d17063867ab68b9b221a44cdb5c430c21a9799e10d51cdb0db24e85af27884ac811b225621227c67a1645d612e449c176978a195e31cab92f2bc24d0f09b31c4582ae84a4643c86aa69f8b48b39232a50333c27c9788190d33d4703c5230a9434cf4ec25e33c3953d48cb70978cf18e898678bca1a4c863aa625e28d09061885264638f151c1e22a4cf0a922c51850ccf10951cc705498e7ba4611633c4bcc515a32c618b095e28c1869da8e31d0f36c51c50ca38ab424a28a7aa64dc95884a5e24e9d84486b0c751c15eb88a91231464bd7926461a1a14b51c97a3e738978db27649c36d2309ba7633c36d2f0bb54d1323e23e959e613d0ad09face6c947614c70638a359c9ea560c7164db09f11e4ac658678b736c2ac1ac428d22a64381a45588f4fd890ab51c4c98e54816e5488b1ac978a30a351c5d8c343432c5189398e3642acbb08f30ce542d01)
(k 9 17 0x26412725ebc8c32650112f08516e3346d85a51731d013125e4891021e2b086b8c718a0b618e32c5d92742c27c979e62ae6786793234273a0254845c2ac61a0228e58c4dc93a02858e75a4225892c25089791719e5c8b886396109f21a2266399e18e50a4611224650848d4720443c91a661869784b89da56809b613b4fc9988fa5e1523a431cf71b6919ce12b6842c901087a564bc64480a3e7288107292320487ac20c75849191f2a50b4242364089398e050a4e43c14287a569d9b6031d850d319ca147c2c22ae18e5b94287850a3e16130d3f4ac2852742c3952f0a11b63420f272845d8119e4dc9791b20436c8b8e2b4848cdb23633c36ce50628b718625c8145d613a410b0b74ac6142449c95a1247d0b25e48c8b84249392322eb09b62c217643ce933c46c8bad2644812a439c6d84bd6f2c22d28da2e22e91ae211733c45ce70e5424799b219e22a5646ce91b6176115691a426e678c72644ed091232d2d889591b68448d910c72a646c91b121172642369b92b18124663895ad22c848c5940c16f264428b20c4db66445ca293f23606333c46c3650311b5a433d3f45c33d0f0991d26da5e2c616346d0310319a3a53f48d7108190b23691855a4e4ec2dd2b067a7e978478bb0652a648c8996e15e39832cb731c4fca293b24e558658cf27e8585b8cb18e33d6945c2dc44c9198e15e9592f36c4ac939232127395221e22e9b85d8559869786d8c744c31c3656149c5c5231691864fc30d2f46ce54053d)))))))
(br 160
(br 70
(br 121
(k 9 18 0x93236668668af292678bb099b521656a50b0a327644c1f4af19a8a82dc6595225e498868868919de49c54a2a25e4995ebc82460d29391224e9da2a07d2bc4549089521a44976c484ec9d2164c82bc4f8d722445c9309713e2bcbb0d742d4930422654827ca915e2dc2ecef45419654a1698819a4488a9ae0cb4dc225272dc484cf5e419e578d225e24e8a8cf62415e989131dc43aae25ca393724e24e8b8578cf2dc16e3524c49d1268a88699e6b95215e35c42c2bccf1765486799aa49e205499a4ec938f5485390a28f52a25944bc254ef224a487795227cbb13a1992dcbc94942c1652ec9fa2646c2a53118613a7a99e688555892f219e2dc57a720bb2249515a1320b745d3919e68833c891a2a485b8bb08b27e668af06da2e15e8999619a24e46cb735c15e899450cd292332a2a3667836d3f16e0db2bc5b9ae146a39170cd49d152a50111725e4c42bd1b1ea12a2625491724e8a89f9131133bc8b90b0c14ac0ee5d8af19e8d9261de3346586697613745c9708d95a67a8e13628c454ab15240827cbb13f33c334ef48cd9)
(br 109
(k 9 15 0x3bc19a899ae6095a578d71a61a61464c8a92dc51c548d731c66939060a7e2bc8b92604f9125486095a09f224b89e290a2a12e2b43044486395a30c8f0cb28c5983d451a5e23c428cb2dc1aca68871323d49f0c30b345c152999ae49a1622e1150a91e28b95e668b30ad30c146448459a215e4cca90479523096e808548cb10931c28c25c5584b91e35a762246906b1121564f8ee1ae28c4899614922e3488a92b2248495e22e48415e98a2a499820a92bc5b899054a2a65a0224245ca28a91012cc869a27b8225010c70e92bc9095a24448c928e926451c484454af2b44549f1154c4a282ca8b9132bc44c4dd31454a2a0222a44c2b4af2444045799a24a2028b9ae54818eb28ca3d5090f522625cd133c3045186895630c404998f72cc4045488b88b9962dcd70d728c18e5b98620230c729664783a435cf12dc548225011d2658c70d7424404c32bc3042cc5b8a942c2a4515094ec35c5b857996345330f72ac42c8712305ba8a89a022920774ecc11121529086093226280a2a4f87490919631c3a43c499242424af1091664194709f2a41e245caf35c35cb733c9d)
(br 103
(k 9 15 0x2024e43d4558a918619a4e49e97619a19a74a4aa3854a421523a44e8ad1373644dcd12042427a87495a3346b89da020af2022ed130fa35ca92dc242334a91213a4808d9272498ae880a060af2a50d2922ea909250748d12cc2cccd1521b2668a959442898913514929761092ec6c8849525688b87892a48445cf521a57afa13945c8490d059a2e80849913059a028d9252a4908d10d13d4b70a2a0222e5d9210f54e4152b294543492ab21032365d881886a366188996e495474bc212898951ea34297869880a2e4cd591594c42052102b5131ae9d89b88ba5eb284b9963d4b71131e20ab18eac9b28a856a4a8584e48095e30c4245d8898af0af31c439b2131254e92b4364910871d21ea2cc57a122e26c8484892ec9d11b06c90320cc71861e2364af057912364bb0e92cc4888a95d27e40c42881aca8099a043aca4c4c30c351416eb18f713a2c65947b89d2ed1305d9b24885984489e93a5d84496e7a9a20e624c44c7b8cb2443dd3b1751210fa244485591ee8a881a620ad44d6524a5788193b1164382ec578ca848cd2a523)
(k 9 16 0x1762de13ea385d9b26389095e15e06091e578d12ec0ea5b926274254d90bb13a3649f4bc1b263a7e1b227c58c54460ab212a848d929a5da0e069304ef16f28e182365150d614725d011de20215b48c56c431266c95e28e15e6c93a2022bc3049327c4041049d1d259812657a025684889d2422042ca9c9a21a26c89e92f24244c6689192f1154841c53d564c12ec3d424aab9824e4635210cd15a6595e6b8c119a54857a722651513919656c7a9a20498d26081a4bb1ae334689522653d0890f12a46093a2567485648695e1b4c113a4484181f48930421cd119a548454688cd2a53913b2642725783e92634c2bccb19a748f53dc2b4214578692646249d05792a344cd0cb0359ee6689b841a4e46cd72a42bc6989d0cb2a4e90cd13222559404b745c25e256849ae41c4f8c102a48f2ecf70d733441cd109712735c8b8488c11b27b9961ee27cb303aa8e35c728658671472465686ca5621272a7e19618c41d5308728c3d46c8e6242212898a320432d2327c2c649d7f28e48c3d4a32ae2798e0bb55c6b85d86690911355c6b92615234c6b90a978668d71a609d34d4f17c31c2a48510924c34cd723c24c6b93e09f424424d324e344256978f733427cc71ae9d822e668be23c6b99609d0c7225092f225e78868ab27a96e0a351c2ad1720e16e2123046c98e21a4945652141c0d2ac8d10c1264748d945c8f0bb06b8c645c8f1661ae3b8870d917628c5989d25c2b26890913b3047496e9780fc5998e2568388495a9f8348ad0c124c789010c13a4304990939326884acc720e45cd901a4c15247a8d92ec10234549212132438d92749f30d0b))))
(br 64
(br 115
(br 132
(k 8 17 0x33c6540973d46789516e4e9122ba654c68aaafa0755546b84a9769985185d96627455a7a42cc11ca908909522b49886188705b8ea514554950bb3bc72a6615a4cd5113309997697a8e1ca176224ef4f431c729b218e27e52486aca67a366698e3a8b31762b4548d0a8a28a2a49d05d9666c83a8aa93a264568a96d406093e3a86091e4fd5515a4a83987b94630c3dcb715a2a43dccd04e92a2664f9761666cb2a26633428cf73d4274548cd33c4fc3dcdb21a2ed650d917672a4618e2926089515a15a3a83a8aa92a1969f93a24242c5b8cd15531ca3817c9d4f4f51370b293e4e8a389f2ac548cd3dc13e638608ca93a2ac54a422aa779761561de608bb03ab2a599b215a10e548d939527)
(k 9 16 0x3e9ae8a88a9363ac66827a4acab49c0be5d9d613d5b4d70d72c613d6a495a3627e46c679166698a0d24287a9451d630c3e83dcf5454264112aa95b4542aa668b7847aa62ba639ea2ba34885ada9eb124c433435c711d627a4553113d1a9314892a42421ae28e55a366281a52122e46cbb262097314a28d724a4c50b5a42425d85d8a91128b95227cb1866a8e262798bb0bb30c53cc89228a88a8eb2426282a4c517f2248a85b9ea8384c4b30f52ac2c67a9462a45d9270b73350b5642ca5542ecd72a42a5150911ae4f9251ea09e9868a89e9330954542644f9ee7a88584f8ea4f45da4a1d6629661071ea495211ee11e2244e86b93e8a87aa16216274c70c346ca313d09596345cf70f527a8582646684f9ea3a89d45423c4fd152ca4983e9252ec479ea58cb49171d63a9595749698d2fa1153d56509f256929121213349598a55a926085649d8b31762259128a53c1862565588915216662b2227a28cc70439125da4e1954f41de8d8bb063d3d314ab644549ae0d70a330c30cb33041865998a2c821455855a2ac88c88ef28c5499a22e13a4f52512542c4a95520e11b3349e9595942de9393f26e30217349ccd46c35c9e9828aa926c826c8b843a1613742c5b98a1768da4e1821822ec4a9562a448431ca913d1568d8bb146418b712323642cad33446c3350320ea2824ccd28a495310950c11466c8cf1322ca4f4ad0cd0ef2ecc530ce9))
(br 121
(k 8 16 0x12512535c2ed1514922a44c7a822e5d8c50bea787a85da5a4ed271271ea4549993727cb709e87a9274545da2e4b854a1686a2a3153b0c55a4224b4aae2426589e932216454f508a93ea49ae18a2924cc6281563a8cd52443521454770b718a2a24d8c34b49d9de6084499e14f05f45c478a92dc9f854a5e062a4e30d1727c05d2a45b98a2929e8548c513b2dd1535c2dc2dc9d18a2925d8988d72a4cf3c42dc28c5587a93e4484dc9396e2164f9322267785d99e1eaa49a224a33c3bca3a36236938549ae27c9186ba1617635c9f8cf12709f3048d9572cd150498499de1ea4f96613e5d8d306693d2ccc31ae1251255649ea4e12e7a89e9ae13f25d13097334ab45cd9)
(br 109
(k 9 16 0xef19e1f41124f90e24e4d893a562b44945b91518a27640c658fa6b84f4859ae454958aa95a6688916e27d591265253b05b9122b86b4544f44549f27420e514a935c9309324e9684c93a2ca4948909524a35d4942c0e663869132968932924d87792216e66845c4cc20c974ec4bc90926549ae628348cd14924422a418939229d83e88a834a16334a935cf730412a4489108916e608c31552cc2255915a05993e4e85198613a5686b0cd2dc3041b4f5224274cf264d104e9823dc27467a160f70935253b1a22764e8cf4553112f0c10c12dc488a915a8a8224499522cc5c42654d22e5ba1627a12135c9f2742dc548cd0911a6598c733cf104e84e96e514668aa0939ee42cc106185621c5593a4a8a91615941ee0c742c6b8cf126548995946509908992333c33cb718e30c9d3d413e31c9d39509083843a162752719e09d12d27d650c118e31469a8e2b42b53344c42c27ccf12a0a389f16667a8a5549d1ca848628a330ce9)
(br 103
(k 9 18 0x11b3a4848364f72121a22a484ace3145692218d2b4ab09b2dc334788d11b22a44b49b94f44c61856a125d853cbb1132e2424f71376342547495a4f8628424c72ac488cb07a9ee13a4a9091d22a46696630c3a4988f5122334909092b418e18e2749b2b47b96e09e2dc4dcb798e0cd53d572ce1863a490a0e3dcbb58c264668bb033491584d90c71e25b8ad15221a2ca63a1228a4fc779d2a388482447b8cd2cd710f135ca384f8a38a389d40c2749f2ac364d730c4346b84c9a25b8594e9242344ad09d0d91d24a87495a28a68868aca13a1131956508a226929525da5e13a2cc18e7a8b187a92a5993d13a4894730c264d704e9563dc9f36422a4a89d2ec31c4a96e314568979132a435c89a420ab11524aa48891526c8b715a66835c951860c7254f512552c2547a8a9484156618f52422786b8bb122669e209f0974947d16526c618b295a334e945c18a998971633dc6384a8cd2cc424a90849521ea4c8598e912a4e85fc48d6331c4589727e4ccab1962266286390730c9f12121222c619ae0e934c908c71a2568568a91ae5b80ca8495214526254a4a364488d108728a568cd0d92543c46c86c9a2335152ed0b)
(br 133
(k 9 18 0x165424d709091e29227cab9827b84bcd71ee6c93f0d73346886b86b86b9ee4f8898d74bc9f98a13f08f394869213dc83889a2e24e25c5f0d712728c9f32c3dcb30d712b0cd45d63166564a38939231213943352b15a9f8a989e0b28a6348225130d221ccb1b214532cb28d942413a3dc533d421c3e854996364a308508492a6c8bb13b3147327cc713121a3943dc595092622f91515748c4dd170cb2124ed211671962de9091725621245cf549c6b831c9908b0f720c3dce517612d2ec9b1ae6083d4c13c456890a121827485d8d70e5424439524783142eccd24c2125d9ae2143053b1272129687b8b319a3c4519ea1322ecd109d07a8be608d11322cc478ad34d2f13b0d11d23e81a4749092ec48cc726c0c72ba4ac890959122743aa126088b9e22b4564d109b264f51271a66b93e5b81261365188b89925cb7049c992dc770b721c34c594bb0c513a51c9727e21d0704f0ab364d74bc045d8b2ce5b83d5575bca592e9793f16608496e9785b92e35cbb17c0992ac0ce558c14fc5f0d92745698e22e0972ac638ad16e4c84c8639b268806545cd925c838b315a22e5d8d70bb2dcc123c3a425c9949c919431d248449c74a562c657cbb12e83872a9651c1d49393b20e52d2f16f18249cb187312725ca5a2e0d115a274b72be25ea39a622e2ad3f0d935c4ac22a4a9a2274989091e24842127a86904a9466c9822b4c727cc3)
(k 8 15 0x5d98e3148a8a3a4e22ab785d8b790341c3a4c51273652f05698e242838c121224e8a91e1b211b2ad474fc2068a9de09d2ec24a9e86388f1de8a89d30427a4c9a20972ccd90608d12ec2ec4a9b24842425da2a4f81152ca349766089d0993445f27e1dc438bb25e12a6b86091e28e4fc5d92e6c87586c92e13e5d95924262956068a2a4c95a09913e628950b3304569d211222a12e2147a88a99a4c8bb3444e8c512d12d2c23493b1ea09a1dc3491211512a4489e8b22645492612a4e82cc4d8691131f4224cd564c515908924c20c369ea08313e564f51d626c669322a4f7304344548968ad1525d8ad9150b22a493115274629e20be1d631c31d631ca12631cc108313e4582a92e628594b08fa18a18a7289f3ac4d9ee334e92dd17))))))
(br 109
(k 9 19 0x9f25e27a24e8a8f72bc9d057a1a2acb708584dc654542bd0d2dc4e8ab22442c998f722a4985489d0a1a4615654d1313945c9b82149f434af33c4544bd0d02ea2a0694544550d1151f4a28ca0ca368ac92a44824e8a8cd21a35ca291244d3312d1ce858478544e52ca86886a8a4549303484b87d494a29ae30c488939134549d0458d20ab174cd13a0d23287d27619a3982dc96a164348b8869466b88b91521a4888b8d716e25a63a26629820cf2bc2ca67862a8e4cd132160c531c274b715a2bd271867485b818abe93a62c858599ca3d49d11213a62ade9388f2a613a13f4aca9a169687b8c52ac0e516f315270c33d49d09ea6655a5e16ea28a286b82284e9ea1526292e34c2acaf4bc1ea4ea4e54c63a262561821944a8e54bc25eb2897a2625e9598a27615e9699e8686293312b3dc448b287b98a2726787baa221a99ae60cf2747b8a31122ac668c10b88ab21a9698aa386298691a1222e27c15e34d150af304890cd18445c49c8b90d5bc2bc5b8d625e6b88a89f51c2dd0b27442d3311522e21a6b9261a61654344352506baca8b93d2bc8584e8ab4542bc4f5152a42bcc70af22e34cb333cf1089893089126579a24246b82064a90d65426e4b48688b913194918ad2bd651175141529195928a8a99e02bcad28e55d132b20c284a4622618517256224c703c44995e28d2f2461a63091530c06b2bc850c31174bc40d2339425e6184798ea28619452268a93a0a948c67863a2628c0ce4d897a125589696e0973dc5cd134ec45c998970c70734cd1335c2dcc331501)
(br 115
(k 9 17 0x2ac6b85499a30c35c2449e8a330c2566395e09145c49d152cc2bc629520912a4cd1742a4a48910c71276455928e0ba394a398629246ccd0e42366688d98642c8a92613622e454af1790af394c30a92f26282557933c2bc2cc5198615e678639521225685998ac88644a915e5c4cd09595e31c8948c48c35c959230d749c4949142c6686c85d21624c6692345c8186c8c51ee2bd1b024caf08b15e5b8ab1a442c939173d43d559159126254c30778ea40c5482492a66a7a12a29e1ea4a9595e4618732cc4f86912212a578b21ea448bc99a2a417451cc315e3d449a928a98216618e2dc9b0a398e28cc30932bc0ca5795a24a669d24342b2628930c7454578cf1860d749c578558c715e618618af0b331c2cc5d126aca2e2565b83145b9ae31c2dd2b12b30d0d07b853caf152438438951ee28cac9366384399e4ec758578cf0979ca4790d30d234041de4994718e3942021b2ac8a4a8e638b305592a7786c8c7166274e549c28ea4a5a1272167292d2e254c7796e19a3dd0d0b30af30c55c9f99e33428c64c514aaade4e466ae20f7194a90a7a0227e7b9472164a98e18e2de49cd93942750d48d09)
(br 121
(k 8 15 0x939372dd0d274a913e30c558b314622c4e8a3a16a78968f527cb708ba7a2dc9709f454c10cd22a0b74f46910a22a998a91267788b9271265788d99e28a2ac3351b19e45446c24a3d5171274544951b1757d0b7a4e2267784b84b9372cc458af1a68bab206288d956458d31826b88f1860ab45c5492e33d470ef23645d233642666b85ba2e22e6c8224d92bc16e9388b9868a846c24a6695e2550d1861252bca910d2cc6899e7882a54718621a4980752cc973446288b0c335c69a2e1865782bca911b2cccf04e8a915e898549a215e25a8da1a21a5193d0d11a6ac92b2dd01)
(br 103
(k 9 18 0x558c318a40440c6389713a618d71ab44c7a9564dc4943a4cd2b54711312a4f48096626e494af0cd0d1202898d71065b88d896ae251c6b939202498f52bc568a29522cc838ef21244c8d8a1a0652440c40d1b27e212a485950118a515170cd18a868f55f43dc9c859cf521a27caf1391a2598899392445d42bd650d944d0156446c9290d09731425c5699a12e18a8d9032a547053caf13a3d4a5a2e3dc8d84b9de1de9984b8ab23626d1309d2cc6996e978618978b744c9b8ac897a024f43446ca5a8b91510d4cc364598b74950b0338ab9566c8b715e0ca5490d044cb3364668b71132ca334a915e9c86c93e18e08b5e4d913a2bc424a90bc9b2314911431524fae2086952848cd1ea1b261a8e0af3d46188913a2dc25451d0d334549e217115e6c8c88952124f4c70c70c2212498579665495a18e0a92b54524a13a628850a927c4a9d211b10a6184bd6510a2449c95e51431c9c8b192d1eea289ca7e2ca2144bd3912257a2612a5142dca1a262f27ba2a08393e4f42ac4bcf14e49b95e1ee44c979392cca389b96e7a9a20c721416555ca942431c7b863a269688988a9662a4a788995a6c93b206036a8e6398621222a40c870874f41cc9c89fa2a8988b9ee0d15948509d854a26ca8beab253c9513f22e212549035d4af40523)
(k 9 17 0x8d92708aa8e13a4f8d931c25e4348aade11355c819265788a89f0af5bc2ad471263153f02b654cd12bc8189f364868c541c3446290312677812a4bd590ba3a858caf15a34c6b0c103aa7a3352345435c6387a87708f1742c62e8fa0ba4a95e068afa2e93e1015649c8b1a4a4ac9e9662b62de57a466c84b8b331456c9d08f03890125c4e8d705f31cab1de1b22b4839431824fa8e13a4349f84e95a072a7255d011ea2542547a8e51666c9152bc11b4047295e2748f1ae3bc930ac8449820ea086578930d6688689ea8a90a47982688af4342bd1b0892ac3045798e34c26c9599a18424c9d0d12a4f706993a334e90cd093564395813324e4c511324e30c49c7889ba72b2848c618932bc595132b234834cc315e9d8d70e50c32bc6982d8c531c6649d06b2a47d13b15227434c9315955d45404b745c13e0d927c3652d24a2e8e5080a261754dd0919a9198e07e1462a66b91331c44cc115748c1f4d102f98e668f551c3dc93048d134fcb30869ee13a4eca98be34c31c3449b1a61a61a6729ea1a6434d723c5bc9389386890a898349134ec3dc3dd09146344789ea11322cd727c1ca7b8d32563c46887ba1a9796e1a612e2b5470959468384945687210928d2b08f14727d2731c49c11e55a2e51c4aca3019d272ac4ac3a98e4f85189f41c5d0a324c0ce55c4788393e6386890728c97a460852ac609ae13a2ce788788a29ca4ad2f11e43411e2147531cb730d0b)))))))
(br 76
(br 166
(br 115
(k 8 15 0x508913a423e42ce95443a54921a0914e4508c117156433430ce55445f44e4932b22b260a922b21669ca8a13b48c45d5908b9ca5792719a35c5c5474f4272d0891aa256415e5452325e4ad7108512f39462922869b21662848689caa227254463a5a3944e5491825c849947040cc7276868639d6151434c32729188689598615e9c9450a126c304d745c9690b0c718227261a3e80844825d0b2aa18e2de77a8e608729b22444e4514808b2272b886c92a1b272a461823bc91a6613948c778939b63952f04eae24043045bd013024a8d0a929686083dd231015645b9492cc9c87548caa8919821425b8918b74045c547051a8e30d4931c2d4a49850b55544f4953bc30c244b516e2e4e547c0d930c364c75bc564cf24e3dd0d0a3a7a0ba33c49a9219e51d0d46d09)
(br 109
(k 9 17 0x9d272678e91823c433d0906892e40c3c4304ab26e5785599e808748f12022026893a1d262a264ac44cacade5cc3954914916a9eadeb2a123a4292809094b44b5370c54e4404679653c42ccb981dd712dc95a8a87884a0e0a4a66608c31a2b290913a524818579660af274c309516e508851a28082ca848b328a8790133c30c608912b262a1a27a1470fa564c716718e6186196e80937344ab93f0d140c4e8c719a15e434f11d267851cc318216a6786791219e4e9274242aa84a663dd230af078a723a44dc9c8cf28a8084052f1e29ea264ac9388096912f52474874a4e202564565554b45cd450b69e29ca1e1a2838b28998f7149404202b7a7a202a2a5e31c55433d014b4594678c348c5bc63a4e848544564d133c78849d493040c12bc5ba5e48c7b8899ae2466792b4042568798627262a1a9d82753d1822726789c86386390d2bc2ac31d395256d0fa2564dd810c75144dc97ab2808ac84886699e2d4a3a724b4f1024549314808cf3a517033cb518e2e225aac96e514f10f12ae8682d4f1142608968cf52444c244ac949434a784b57951410a5b89735d011d21434b45152f09d554a793327a524285274250b)
(br 133
(k 8 15 0x2de9690134c2cd09054d3d424c71d218e45cf1069a123c48b88498ea28789014343346c9511d25248086390129286840447d1309b49c4dd2331c47cb3424ab04296e156848b918218e6c9ae2122122461a242442ab2434d92cc628849721490812cd0922e1229690d2d44246b9012dccf0c724e47c47cc12922e25e410a4e9a2598ab1462742b23e98e1ea789b22e434472aa2968559d215925648cc70753c50112712b3c480a8a12726ca489f9ea2467288fa7a84895880a5e2b293949434c3)
(k 9 17 0x818a389693a68aa21729ca3e1ca12d544e93147884e8c742427c2de4fa3e0a34349e93931c24e24d0d0a14249c91f2bcd90b723640c2264e4d12564f48695e27247c2552d27a63a0210944c1d228a848a9aa24e50f20259878a060d940d1f0b8a12778818578b744ca385645b95e809a22024b4a2859a122dc524d710351d1b0d91593c42d46c89b1e2408b906c9662dd011393450d057a1a2c65988189eaa25c4a28aca1a688969723a456441d6313d5c4a28b8a362b2869e21634345c431c57a1ab78cd3028484884bcb2a1a13b4349510d21434481a7a5784286192a5985796e315010b31011223c58510131c36463ae21e2332618af40c404951de18610a31d130d95145146192a061a0e47c59d1326e578f711620e6c9ea68a729199e13d29227a5594540416f27a808ac9ea578ac8af2ccd90852e4122969d22b2404f10338d12b2244788688851e2b295e15e668a297228a364b318a12f19a7888927a5aa7211b604a2880ab24b43356909d8d30af08931d1324e68844c594af344cf0c218e628808d32842accd4e44e4689721ae608678b294519a9c9e25b851c204f5364344930559b20d934487adeac8564d930433c6292714b604e915729646d0116523e1667293d12a564af364308910579b2508c50c52e478844caf2c6554a28579ca314394959b228a4885b9a680a720ab15e1a2a48564af3d4d9072a725c80e67a94b364b28a4a8e608628912b27485c4d93c52d1012b23145c451493a5e5a4a59b225ea487286cade3145a8cf4e50d30d17))))
(br 121
(k 8 19 0x16e8f91216e858cf344929150619564dc47d531275244fc305172a68a827c4589530459a8a15e6d8608c334501025c9394923e0973d50f30ca714614b30c6893f0aba3e454928409011494548993d194c149c6888b19ea28488971a216c4da1e598809172bc22e454a887289523caf0cf11322c47c8992e2a257966a9824e608899a226cb319a9b844c4b9821cc7a84495e22e47c4f44b89f49c3984a95e28cc30af33430cd12acd90b51a22029ca1a11510d24a3955118a1a2b2a72204609492e413e2a64fc4ba7a8588799e29c19e9691736444d010a719e5450d0d1057a2e6c8930b743c5388f99e25a86a720b91532cd1f24e28a8b933454f1)
(br 115
(k 9 15 0x1250e522449c91891aaa27a9e8651ea41877912a382250b14e1127b93e608928e2244b8a1219a2447282d5092060cf25aa3a1a3953922a305510b911530c40d5104d98a10213d5c515171494cd1721723355120c18aa885c9024f8314cd16a2bc4ec5793f0cd4cc93a2a42496922748628639470ab3147110227a1de9291722a18e2ac53d0913d30c40c8a90b26d710c35448305799e3149f022b222a2314938c7144e510d2729291540c9f89b05d2ac186328a933c33d090c549c4547295e18a6692224e0c33944fa4a20e494af10322e9e849c9114625457a2a09520c2549f07d49448a12609b227254c9b90b28a13e31d1f057a4e0af31cb518a24e60857a7627a27aa98ab30c5bc49d575241ca254c318a3054545c31c2926089e9862dd270cf4e4304a58c72722dd450cf48d0909b1860f21b26185d0391862acc50c52dd2724686830d3b27e18230c30d0d13f31c4352316e9386190d4e43ad3345501)
(br 109
(k 9 19 0x878e5062922495711125949e88142424a8490f54421e679e22ca14e788629229c824a24a879ee22652493424c10434f10f151ccf0a19e23dd150ea224244c50f154420462891145545090cf1e225a628a94e43dc4b4c520660a4604bd3944c8390f33c4bd0d1266889c88790d2262a45999e3145c4ab2a65143dca3a1a6288107558d0f3dd6512f1633dd3d0c50c549d470c52a6999820911d41a4489493149e99e24a4695330430a6093e21e978cf15e4485a887a7a51462aa284827d4720e5949e862aa22a2449d220643cf110f10f16a678c51474cc19e978c544c93123091424a71071e243ca493924a49c60a2a9d819e89a4630ca290921a43c15e8989e8b293943ca4986182a290910348c5150d18a97891a2a8084b5650cf04bcaf33d650f72244bc933445551508a99e748b28c33146089e8a298248c3154922a4dc2bcb28851a631463a7280a2e1a20979e2514a890a19e8a8e91824056524a21e49d09137246c08789372124cc918a4a4e43424649cf14541c46088490292aae18a18e3c53d2a21e2609070548d668a5a09743c7b866a2e498668a916a145205093d50b)
(br 133
(k 8 15 0x1a221e5c85c8cd3dc3950901a4c1224788d131c20478840a2e74831d3d40409f26c44d0112511f136a493d14951c72a12334c72ac45421e8a9360e526d251251368b880848c9b3650d0c71011b228c60a4e43d4910f0c71466ca5a28a1567283a90131c4fc879e21828ba7a0d943c25d171e27a8a886397230427c27cc73650713d21e45c9191f02547a93e18e4790f36443d5110a4f42146c93d2aa21a72aca1a649a5a689862120c32122a49f424929150d95245494543c810b88a92cc30d4906531453cb52444249faa22e44fc4fd1513b494244424a95242864dc4897149443d3d45ce91711522449e897a1e13f4cd1521a7889791f27a48d01054a2630c5c8f5344cf)
(br 103
(k 9 17 0x2a204f98a9284fa8ab8947424789391a202e4af3442e45a9750af4b4a29e20c32ccd947d030ef10927a4e53f28e1514e5030b395e4dc5b89b93e51c5489734513057a26226a29094041b2b8878a8e4949c9014342bc4fcb507aaa608126e5aa1251480966272494b905aa0220478a1a2ca4246c8f12a45947a8c328a2dc5c8b33450f07ba2a27c818244d92a4494a2a12344454869e227a29c831666c8b90d915231ce906ca06434c30b314531c54a120914f4869a20913647893d1a23a8c9831d094948a93eb188a83c50322a3449121243429e9693ec683024098e54430cd911627e78830c9e9b23d45ca061ea2069e845a1a68a8e09f8ef2e481aa23640712acd90d92a463ae215e4f40952bc364c744d8508540c5c481a8a1564f47507309f2ac458b92067a9a230a25440d4506c9a27a8206579ea334750952d4f14e42cc1862c98e18e1b5850c340cb8818681a7a13d4fc81a2a4a830d030578b298e898951869c9a24350148c1650ea9c82cc850ea9e98e25c488214869374e4af1373d428a61844cb30f50e20f51753d30d710f5122578388b31120c320457a9224a5493913d255810a916612a5787509f15e25cf5344d90594d14e4b90a29b2244a390f0851b29c87a8ea454f105bca18a19229293710f4f4314b2a5ac0824a9da2a22a9eae23c4e905a8af2ca5142dc4298512a514d118a28a48a724544354913f2de2dca289795e4dd3d0af10a3149b09e9454bc47c9ea7227a2728196348cc340517)
(k 9 16 0x2067490910d41c394628af1552ca68a021de2bc47d0724c2bc938c71823c459449a029e83bce90af3c46390118a49d150b918222a41cf10b9434425390c7404a70538a31663949fa4e10d29d0304e4f527a6890d0a1a1a938ab2a65785790709f29c9f8a347c4044188f8429669f8af24e27ca189c9461064e50701d51f1a2518832de1a24f89b27ea388193f21a5398e6c8244b9182344788594c70d65bd651d4aa95e15e5aa7224ea4857a1a24e4f491a2a5145146998a808428628752446089687522a78860839a5e2bc9191f21a4e50129c1729c8969d228e7884bc9710d29c57a02498598728639669e84b8b33447a85591f1dc5149e89721c879070570573d421c2f10d3448386b27c4e4a19a223c4bd0d286728952ea202a48789ea2728a87288d12a9e84790d1829295e101434404b7945095644515711451ca5bc479220ba60a7a0c74f41e43e98227a4089109118247ae621a78827c4b9024e48682e88124478a0e2e20794941753d304f529cd912d2721e24543aa3e2249e88f8a7112748b88b93dc13d13d24c3a9ee0853dc579129c9a231423ea29370b7a5e18610acc94549d3d01e83c96a61827d6523e1565798e26e30cd34e5012dd17)))))))
(br 121
(k 8 15 0x2aa20440972ba9a93041a4e522449d99484bc85086099a2ca24266955404554b9524484bc83353d5245c9a2069214525653c43bc45c20480923254ab1463043bcaf364a2816ea9a8a3324e842cc11a22e54911b5c4c10b2274344911423c45c8695e45250110b02544d9ce33c932468d90f13e0ef46cd10a3394d94c422435c5788091260880931524404a105cc9317321426d134c416eaaa42224b90a886790a5c9a2868898899a245c87887a661720a32dc4f9a28f8226484932e46989133c28457a0216e3c42242bcf11428b8779a233c2bd0f0af1222ac50a3e1a23c450a422e4cd08ba8e25e49849ca2a2e33d2336539)
(br 115
(k 8 16 0xc736424e48d0d4240c31ca84922a4880909224908aa9d21962726189ca4207299630d014c4069395212241d472813cbb13d35c4047a89530d89242638730c730c7287293a176458af12234a12085146254c3084ace10d514424951ca9784aa7a27cbb07298e2545d95e6c8579d250af2364285392121e4438e908228a289590591c42cc86aa210a3d49104bc8527444951484b901c53d5c4254e9292139364a11221712468d90b14528531089095285211312e41b25545d8ef1b6988b92a22aa908639428499a2b22aa29231d0b1715144a8b894912a8d895903395311173a42aa2b272a624ac5c517292256a2a0218622430ce915118e2ad590558c72bca989d4ec2243a8fa15e938eb1491d26684f9729085e49188a25454c77823ca9ae231d23171255311125245253d1491494f5270ef46c27c524aa8ea25521424c1)
(br 109
(k 9 17 0x4243049308493a6b8d10af335330a293d27466aca13aa88344619511e24c47493aa3824260a664485250f24216e508b30cd16f2bcc31452744c4a28aba1a29221e84ae215eac861955484c11a28082cca493a2ac57843d310e548493849927424c1060a1e21e8499a7b8668b295e166898d1242678638848d11d24e4cf1423346084e857982166689ee0262b798230caf4bc594cf2061092bcb29ee80a460b344c558af2420508b70af33468a264852f15e25c488a133459850996142618a4847a122aa98878a5660a1e2622924e52f35d0105792121a0aa89a578b29565150930415e3d5092725b8519a27b8919132123449099e21a302908a48e54c4449450c7182202618609222bc72a124ea7613d274748b2a72127484f70ac8aaa923a4c11592dc14923c2bd395bc5653728a2725599a3125249d1212e25145b886a723a4a1405171091570cd0ee7b8879961966786890a284424f52cc43c938f7097304a30509826382243c87aa126689d182284284e92dd0b)
(br 133
(k 8 14 0x2268f88fa424bc9f20e23e41ccb0479964245c9ee0be1768f88493f19c47d2b091a12484e5065344508894248392b0d13d441c339364f98e1965984088b97218e849ae0892026689d165112564c114209e8b2ac9e2262564b92145c869112604508cb15947ccca42226256668b92627493d254d147c47c205554845085cb022a6485572ca1a254c5c9ea13731cb3a8a18e72a125b868a8e5f440a9245c4252f0a393d2b2a48b92028f878a5615d2565b94904ba562dd0f1ae12752495827d751e243cb711f48cc74c413f31c31d5d424958e5514172aa83a98e22e142838b718e4a85c90a18256431cd1395210952922a2525070bb35c09e8397229248cc70852dc27683ab28698615645c5b85da421862ecd10bb27c3a44a9661d22cc5d8b72744c4869172421b29185d94521eac8f52e4cf)
(k 9 16 0xb79450774c42753d09d1842749c8ea8f8285391470ca10e2787713e68a0e145284c724e245091451ea788638872425c976047c7759cab95e51c47c7889d21a5ba021a21072ec9f0ee4fc20e9589789543447ce52bc2742ad1f1722364d8bb0a391f17ca31672b23a49f0772bcc736427a1093dd450ea4e8851312422269c89b88498e3dc9c86cab2a297212240c2bd093d40614e4bb16e1e49505d9392624d8911d2206364ab1662e42cd010f542410ac2a42668848d11563d44a8559862125144892112a364bb1652bc3647886ca0620680921334434226c889ca1a16634440a62a289c84b9a27a9212e52f33c2cc5786692f3c4334e907492a90815e9e99a6c8488f513a26cd109190d514909721123a44096118206928433420d13136688e90cd19e788509729c8b089ca025650d0e90e92029d834ca11e2394aaa7227212a7499a19a30497ab22e5212dc2aa80868a72292564ba9611ca3d4d91493c41429c9d22e423eb3880a56a28898ad9392e2172ac8ac99e978a49392550d09320227a3a41e4d1172aa8564c1394254cf13d2752130d17)))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1.H1 := by
  intro c c0 c1 hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · refine use [(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H1.result
