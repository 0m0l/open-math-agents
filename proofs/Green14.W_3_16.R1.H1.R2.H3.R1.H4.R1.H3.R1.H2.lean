import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central words (distance, word, colour) (3, 3, false).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x20000000000000000000000000002000c000000000000000000000000001, 0xd0030000000000000000000000000000) :=
(br 115
(br 136
(br 133
(k 9 16 0x2962c54f079564b914a95858a6244c4742accd1134d4b78d52540669565652b25453c98972a988e855a562be988b916744cc709f262a480fa8e9135d4b48a50a51352e4d90ac8990f2b185c83a9566089d0a6aea6c969334d10b505d5592d49e95526c608b38751751755652b2524d89a9566c8c10a792b27d512e43444d4aa9b25289e812aaca9a53ca0a56172868ba93d2ca5a53113117553d35135544cd4fc1e4588c10c70a5344d917f2a6958518aa84fa8e10d41cbb1332a695ab25c8688294d13649582044f8c71a22c5591312ce51972b18ab899ace256a394b2e218e9aa3a1531722dcd10990ab344952de1473144acb716a3642564d8a32e42d4f343422c5584acab1323a8b912b474c733434426aa994d2b61a2ab8949530ee26c63a96b384d8a51721672dd5343429ab395314b31d6f44d2d0b7827cab2a69584f9534d4910a331c6889e84f84faa62a6638ba93f3453126c3548711d1b24ac09d4d46892abe89fade13d2ac5b8a331c2ac608b50e62b24c4c71471066885594ea999a8a89fa7e96ace57ca9a5634454d7f12b554344304813cc4f42b2b38b495955caf89695954d2b093324cd04fcb9296ac93613d3345244d93d3cc4ccbb5dc1534acaa9352e4498669462aa2ed8315112b2e5330aaa7e4f4c1936a7826660ab25247489a83a9822dea8859d2b4b4b91414344f49593331d1d04354f09354c54d5f50453ca8a5229e3454b14129a544564a6a9e5c53307714b3452d0a7a821574b54b2524d864a7a89a4214153453ca9a464a4a584849b1210bb5554f4fc3045d85d9569e84853f52421c398909631554f53f09e8c65ed4714728c26caba2648cc714716323a5589f19213d2acc10608ea12a454ab2842ac9d0c92525185593127e52851ca6a5a474948aaa62524b934509)
(br 98
(br 102
(k 8 11 0xcb5a4691372367488d9b27989b29c5b906468a50a722c7316d29e4e8b94ac4ac4acb720448c8e8508539b2458b90b70b7474814849912e1265285285a9326582d84926c245531064c8979262b29194e0831e64aca12bc204b912d0f356490845a725ba1a2360734749585c8ea1324ac59c7720ca716323a578488752561328e93681821c3d96a10e2340fe17cb52649b116136106a9a7a4ac22c5b1364c96e1492e44893a17210e9c88b1225083988723a1d495822c7710e488398a38991d49b294c7)
(k 9 17 0x4e53310d40c9b84d88313325c43aa616648c8b06526e4f88a84fa524dc6050d03e9b24e89192226624c974fc1cc4389707313a12a8692612914c7b12d0a1162908d922c4a49092f2564d85089510e4f48315424613e998a9a563984189993f1064f890a920e622c41a561825983e9b29484a8a120a86ab20b98e65989092e09f8e64f97609f13c2cce91ec4844852d26c14c4d90e12d4848306d24258854c9fb3219e2650309b15540c21caaa9e2068390226e40c99b0a182a484e4818b34bc9195127e868468609761ec21c3055525a4082354f20d212bc4c89708d48425c544e92cc1cd2f1622464386b07310640c9b15154c2c4f34ad592e44e427c3f87310210e4e8598b94dc8d8c73642cc9129446c2552b18e2cc4bc8a8851724cd51095059a5e2549140c21410e204264e92152b2e210a818409724d52d0870b313e8a886a5e9c827c46ce918e4345c8812b2428458e910230a421221512446b06b26431c8727a09b0e6434991592449509b484b512b0992924a8978d52cc638a484f9729088da7a60a3a0b92dc4cc9f18e26a266b38a8abe21a31d570489162bc4f85c89914a3da6e10222c59c9f09740c63ae608195e26e4fb0a25a5985989f24c90aa632820cab95f22c3643989909d294b306c92a2cd350399662be57a060e61425298e9e84f82646ca1a9681b29690626a6598e26a54c5c92d296598948b916630663a6625225ab78cf2661663046388113e2c474aaa0a13042848d14a2c5390e947461c6085bc9f14cb90a10fa2e44a99290833c8312e1cc4584b50d0c93544bd5924c0b914c9f0d92cc4bc9715913a434af1ec6384995b54d0353c2c4508b919225a19c4885a8914e4b311d1664084852d1212d49c89127c1022364a84e2725983f91612d2d49f0a1172325214342442b245a4255c1020be19d4f04354d834b454d4b16746cc706b0810d61f8488b3102498a993e1fd0326d13))
(br 91
(k 9 17 0x4f9d61ea9c90915547c8a93317213eb49d64e44cd4f129564b188da3a12a5784f9729581f52953c565511394f4eb1154741f44f83c92a578454692a24f49c9ea14f47c5552942427cb94844ac3ac3e9092468d89a89d27c5c84e52b1b42747712b13546c8b09b13946c29e849134dc5c85c91527d2132424c5889d2024e4166588c91420f25c8ab4d4202599162124b4950c11921824a9391564a422c57c9b1311f4528f52c45ca566a83545a9011329c92113a4b50d11b13d2741d24e89ca362ad2b17225a2d29590212629c9c88d9920c922cb11729084ca1a6683d4a123630484899192998a116658c55c99a2626e28ea9a122947a83253712944c959364e845414c9192a7596305f20c898fe27258c6694f22612a4c81eabd93d54ca7921424264a547c0a3454909420c94549092d1ea4a85089d42425a4d9d2294bb09ca5651cab850a2a26c9684da3a2a63ac99a2616a4b4a54044b42428f8fe106275332e4c707b11631658cf308b44c1dc8994625226444c25289a7226a9693311f2669888f93925a848b28754747d08e92d26446d392126681d4b51292644a95e16a4d9261061fc0ee4c99a2543347b07d2cc4cc578d61ea5182bd330669024cd531aa2464c5291350b559d1b24c4dc4c49baa653c3592b26d1501f49aa2629422caf4e49489e92909b46d210989361327aa2a1465c8578b94b41d42e52b334b11330b51331e460a262262952d12d4742bd15404d1)
(br 154
(br 49
(k 8 13 0xd50d10bb274cb0468832ac3349131c2424f84394e274898cd32427444c911b259821d390a4a72236a889f9392a2a79228e93910e1a42cc2cd39244948809d21666ca2612a126538a313912b3a46c9566689990107934445480a721a294827c951666c89e9767596a1160fa5184895f32c344b307d33c236ba9691b29884589687d1d414e81922324cd0b394f25e8992b0cb2445d90e13a13a5d891091334f50a5a5251c27d2b0c92529981669994734466aa626654cbb0bb272254599aa2668d9d6588b50f24f8ab19a156122678f22443593e19a51aa219e4b49d09596a538a89212ec2ac2c49f1462a6538bb51c4f9062cc2ccb1176162468489460cf334970f519a5386792d2a23349793a998c084f951242234538971e425cb5151275290598a344c958689132562eceb2ee13a334aa9375b427e4b88312b24531364b9)
(br 42
(k 9 17 0x758f504a9b21a4254e927266820ca499a484949392843a46c9225586394a4e57513960424d330e957c364eb1393acd10f2284748fa19644c910d9294365310539b26689ea3a5a8949310399d632c518ab3444044a49f44c1cc8999e1227a826640cab4accd2c410e11627ceb19e29c519312c428c5399a64814f454c08b54c4a89224b49c8604d92725288a8c91333649f92d09f4e4eb1513d4bb05894e24c9c85099e24429c679d2116948a991b2664a44e86788daa24048b32433cb50a122a1d45a90113a2445893e21a20a4f8952ec4f4958b112253c4dc1cc46d312ec4e89588d9e66689596a4a82349543419e4a93e6c820d330831422589488728c44c8b0419b228c4a49ca66524ab0970c9274528f62b60ea41aa66895e0cd0a3364969020912725892d1333643652112d4dc146a78eb52c1b333d5113a8993e2be102558a899e15f1d4678b695699851ab614f36444ccf27d0304f9b22c45289d09f20c274af12925c1566c9291e6519a2106226ba8cd24213e28cd931cb9)
(br 56
(k 9 19 0x518c919e16a0f26a93e16213e3a8cf25221cb90cb1726386788f896a0233ca504e8fa4f96626628c28c8727e27453c9f11620c4bcb313d172b19760bb22c3a9222745283b89f3ac4584fa3a5987f04e9662422c494858a0a4f8598bb23427c59922998870b314a27c830730cf20c33cb32bc27c4186786797256cb304199257a062582cc458c71332bd5f0528af10eaf8a79722be758909ea5d85c84cc9f2ec2ecaf08b25c27c5d90611356c8f9332cd290b318e82aa61660d12d49f04a89d44ccf0b31225085994a3346484f98e10e4a46394613a3644f84e99e5c81f4cf0c94a4688598cd2741d4344d92e433d1b2bc7b13912a294908b508e96a688910af3642bccd03e99e364b90b9324254909767985d83452921a46ccb0bb324244528d91a2325130b14c43548da3a3d46686c88d99213a2c4649a21e64746490d334af24c1ea508b485d8b52c4692020fa3d4d10669422c8668bb2443343d4a10a5344244b503495e58a7219a122484cf0cd2c4b90b512d126669d21622d40b15b434a9e2ecaf0af21c4889c8f327a25a9589108d20ccd0a310e25c4888d2e412a5889116a2e531364ab)
(k 9 16 0x23a9c8b90c2192185810d116205f4e4a50b114e5c88eaa23c85e4c909f2e42c4d13642c4244a70689623c82e4d119231c57863a266caea0c91b2344eb0419b25c8648639b2898658bb3d49d0c91623d448853972242474bb1aa31c24c53aea2746d0b119213a2c45087d1225d8284c92bd1504987b10608354c732bc4e8810a34dc6584e93729c7992a47495891206204688b10d93a49c956102344b90144d92ac2ac7531ccd08b13315314c2e50358c438999d613e4985d89f3cc54c7984e9210a54e4799ea0d922a8da622668e86c89d11d2d42ac5c99a2364389c9eab182c53314e2ec818275332aceb0d109f1266784f972162658c744c3b0eb24244c4853309d2264748185c8bb3aca9aa29288a8730d50912d4688c94742ac5d881a623cd630a88e61d252d6313a5c82ec9f19631c558a71210b11b44e94b2e4eb05d8b94e42e49d079484369ea12f5f431c8b13a434cd049a1a35459c9f0cf2e4a98c744d7308f90e09b8f25a8cd1728988a93903d9724a54b3ac26647c4fa724544eac623a13a668f50652e5510ab192459463f92d))))
(br 77
(br 182
(k 9 18 0x2e4668ab4b464a1a4a42ec5ec5994b14754c54d2d34433c1d4d12041a28492d2542bc968a79b225a5c89c99a868809510b936451ccd10d325030cf1390af554d925290a5e0cf27a544b307f11d2cd7b10964c26286857a2a22a59d290cf272598c70bb0bb166a4a1221a13eb8a5ab18638c90fe156a385893e25e4b49486ca42414485152ec3643350d29d5310d2427989795112d4849e884a2a28e52ca9a6281a6e21a13e20227cb125268868825aa799e52caba1a2423453709354cb313925a6a8a98b1206484cd04288b2bc8199214b1226798e89847412657aa633ca38558c6688770cf22c33ca38cd2541aa58a0608d364578cf43426e9097625a4f45d85ca8e4dc9c97331d1b4549e92925e4dcbd94b14b57c4e869cb1067b4e19eafb662e20c64a94e0663fac62be296d9b4615158c25e6787f14e25b260488d92c44b49510eb192113d334358a72ac5441e46c8ac9752922ad150633344552157c55d2f5cca38598b90c70d93345c9560b12e4630b90b92aca740c354648485152b22e29692f2ec3248d9211d63347f11525246d4754c15e668b314e22a48496858a366784e4a8ab25c8c93cd2b)
(br 175
(k 9 18 0x24a1729093109c97633c4e4668da1aa16a868ee2044fc9521232615e2cd7b0b3262a590914615ea99a22aa53c9c8c921a2a28ea422725546493d0af1928091d40d2f103252a382ec98a7e5442ed0912920a27a4746ca7227e8a86c8cf2922b24150d2a62aa5953f21298ac60fa9084bc8ea724844850960c20a3184844f8c6a98949530cc19d830330bb18ca3166bd8849511094943649d27a29e8a94720281a6e1014e48a93d1cc2985444e8e6558988ab4fd7309626229c2e467cbb10e75829ceb1fca5aa61661151391b25385588614e3353f1cc2986621d630bb10e8a93919a2ad63043ac65c845466951272b196a1aa1b24f84549f13a4e4cf0ce598eb05cae6908988eb0ba93d4e56354c630a70aca724f4a891558c830a893d4e48a867af635633d3f3cc53c8e8cd07f151474b194f2ac1924f8c681a5609f0579926ca422742c46ca0620680864a5216f0f564d3733c254484b90b93450944c29c5787716a5446c8668b519212b474989764a86a89099e23a5d90204c4b125e5588e96a3f8670ee15554c12c3d8730ce4992b0d633caf34429c424bb22c454454af1b28184dc95ac60d52ed5309ca124750331d1b)
(k 9 15 0xb521a758a790d0b18ea4f84f8ab40c27cb32e411a242409722744aa12079244254b11662727a8968a71832ec94972172849aa166272172a795923a9585891312a4742964f972908214b90b93645089d434cf0b908b48422d2b08b4341625182e4b12ac811031dc5a83a883254cd04f8b1172255210eb17253c8ea561623545ca066481390cf4f54f48513089a724f481a3a22605aa724251322aa7a5228e2124552911d2cc365210b10951ea5d8848fea986784c8af4a4a9a2613a5c4a38af0b11093065d8ee1fca312540d370bb0455372ed2916333c58d470b3494798934fc5646691d09317211d4249f99e5981ea59a7e4249507529e474254c948428e668d5192818162d78af4e4b49210934fc4055710932424267a3a202a09a2978a683f8feaba3a8194f2c651cab19e2ec4544a4d92cc29e09d17ccf0ee5987f13f07f69d6328e198578b18b92ac8305c89f976b192f0b91761766c96651c8186b18c0b91ea9f99e51cf34ad7b)))
(br 70
(br 175
(k 8 13 0x304979372262121667a8598ee9f89f9162664fc95133075a6653d1512924aa991b31c42446c9498e1724fcb35244bc948d927e46d0d11e27c474b31621262c48d95e608589b215e27cc908ea664dcc70d92e50303c9293042e4554c125e25e6693a40425e6696217231cd93441546c88a9ea1764889c94a27214e1566c831976ac8a38d9266a79720bb30431c55a2a8e852cb91762c44584e96631c20caf14e7581fc1acb113a0fe1acd90c74ccab0952bc1564594e66a56958c92723ccac89e9372365d88d937226b785d91b0f54bc930bb192538f22c4af1765c8e90bb2da648588f54e453c9316f2a615e558bb18e3a53d0c929d3304cc9e9d6c2875959554534aa94f2e424d13155424344f54a431c5d84995923a608254af2721566099a19a9fa2a19a0e62e58b10e2aa4f577039a6e4f5090bb25623c2e4a73ac12a9e8aca565784793d26e4ac3ba9e27a5551336521)
(k 9 17 0x55c3654b22a03e99a15eaca2aa48a68a7a2a90842549242404485551553652f04acd94842e28a8c745481b06172908959031a20fa908ea0d1425051e6aa881aca2362126c95753429c274539091ea2c42ccaf4544249097619a8fa929b8b88256669563cc48a922427a83cd2141419a6c8ba98e1622566c9a219a36489a061a22cc8192b6041925884ac5da9e6c8e94854d1154753311b292182998958999668a88994f0c15244dc3d533256ac842a9a90a520c115933468a5612b3348aace1a21a266aa60d1335490c12cc334648bb4244548491d0999425d88494619a6c86694a2cc2a684982638638d91aa2bc4242acd93042bc4acab2e258ccd40c1d60bb4756f53c1e6b7a9252c4dc4756f55c256758f354c18c46cbb0ea4747992690a7a0b94ac524d50570ca1cc334ab2363548b0b31dc2ccb391327c454304a108b324334649b214a588a69721763b8b9966908648899aa192ba8a543432c2acb10b128c4f858966256809a211b454808a514e22a588d91332e42c49b9922026aa062260a111f20cab13e2e47f1212ec51846cab2122cc60a2a63a721223d48e8eb06c972156658c103ca7e414899024f853c7a93e4746688152416222a5d8669569592a0a71624586497632c2042eca130423aac9721564742c4c91764a86081d4d91e65c8930ab32c4dc8a8852ec9f48406b27cb91aa8684e82bc9f304244b113d2e2414a70a4881304ab1aa1562c4b940c3ac4e82ed591392b2758913046a8489ea474848b92cd51))
(br 63
(k 9 19 0x20c2647a94e608ab09e9ea5d8398bb32446d1d15914b3acb908b33423a3d53324644c10a284734dc4ac8a85cab217232cf509f44c1d4678cb4243cccd23a4083ac3a962334509160c92c47a8bb0f55645a858a264248e8cd255210eb04e93e33cb90b944c2e4cd43429c204d90911721d4b107527c2e42651d0b9334cf0b12126a85185c94e64a060f5484545031213cc3cd1b10342425e9c93115113119a9c9034ac40ca9a7a2f654d3712b1511855645512b46c5d5310669a22441254849f1a2256a98c73d45c9821ea4ea661591394cc7986089d18e9586092b4c4cd1392625c91b0cd2624848d94a2560f330537236202a4860a7a26643551474284999410f34dd212a65249f2362424a85c8c11292748d9a22a6639eacf855c9b9822561567987aaa62a254d374842c5030f52741769b9032e68483cd2b46d8b1cc1a29791d2960cd1511cc5c91b5cca9a5614e8490e04f5494dca598e26ea990726629223a9b8a4a6255ca9854d3718f2e665d314cc4dc98a1252c32c638ab46cd111d40c2b25c85895629c438558e6106162318e9063254a9863a7a5d85291d22c1b24189c91666a56b18434cd04f96a688479720f624c4f88312913e6884fa1a13727cb933c2c46899613e12927d2130513046cb111327cd10b133413e589922422425588f116254c11490aa96290996266538bb13331c2e42e45da6622c2ed53027c4a8d619854c95102364254cd1cc4588329c2ecc70b940d2b3ad5f)
(k 8 14 0x16a1aa5990927ab884f8eb212408598eb2544ccf519a9f8832bc3acbb0af3244088717112a4885aa3a176254f509516a2745899a0d9204b94ac33c19e5592a2046c88991d2cc6a8b899219e364aa89d2e5030af174ab10221ca10a144c8e90933c3a4cd0cd3640f27a87a9961766c8cd2c40f34945f4f51765548123a09f5bc27d2d1d4b948416a678eb1592ec33d1d023ca31d42289099e19e408909762646a9720d912a3a89593219e5a8364b9126838bb2bc2d44b85a9b224c364af3350d))))))))
(br 134
(br 128
(br 149
(k 8 15 0x1291592344c84f8f30a14c4c916e4545b9922ac3a8b515906b324af0a13544c93611a1aa2ed311324882ac90a6216aac8e51314b44bc4bc9a95e505391312a62ac85ac65284e479ab2282b29710a51e66484e4914d4122528d11923654d1390f7214995145d42acafa6a264262a1a8e9382ad0312f12a324b1a8a1227b85b8a51a228a5486498a90862aa228a16e1324d8ab14aac9471524a4b547409929c9498a2bc29c5791a0962cc9498e14e2cc9f14d2525d8298b32dceb)
(br 147
(k 8 16 0x648ab05490531c63a0a5643f8b51ee55ac627211a4189f2ec4a4af0a39561565dae62725289495b2dc174196122638ba5582ad7d0c722c3a94a14a2bc6a8d123427c5249698e2d4990bb18e2d45789b4a4b99053061aa97929216a79570d54c49b8638d156cb712914a6494614f4a446853d292ae564b71aa262514c90752944d4ab95f42c4dc9c93204ca72514428a92dc4e41fca527c518cb04598a57a0a15b1ec4d8a34bd131370ab1731a2afa6a2644d44587b091183294c491d0bb1b2ac8ee2723dc5d9360ae68a0a27227ec4a520c504898aad9831dc4d8b71aa3124d44c8adab22ac5b9a214a5da5e5986488e8c618351c474c90b75649909b4bc16aac863a8e152648a79832dc16ea39a294828cd115e136628cb41543)
(k 9 17 0x52ab21465795341521282534a39351921aa0d67585195e1d6828a5884a7258c96a8e21298a5211a28e64899147354a0a2a05186b5eca3a12147425632d21ee5a82cd7b4840634842bc9f29628e84936345434744e432462cd1062a0a0c52bd4d2b22ea64a9e2e69884c4a51594fc579369082ac931960ee192354932dc2dd430bb28c2522f96614a324af143192398649290c92944a8991aa4da1213209b2a468854992192628389550555344294a909450af1762e6294a90b99465b8b9966152a58648b728aa1a128e831257a9e16e505094b52f05142cd094bc5a9514744753127226a9f9370688448aa9a28e8c50d15342bc54992979374844d4a08d118a96a0625a10509b325214c49a92914d0c94c51d42c18a29431425a4994a6795228c26c4f853cc50c52a4930d92644e48a8a11521166ca6a0ea1b26293126a454c91050931924c9a22624849682d99e4d4a52bc14ab985299265833c16c458730cca514228c324314a527cc7098abe4bc314ac8931b235458c26452a6e6793625e9a89692915914a234498a2abe978b194b25e9a84a535152ad9a259897852a3a272555291391e642c8e929097a3a4a4995641d46a89c83a926354cf2be25a94a6a5a84bc9693211d2524b4992d44d49785a9094a4a10a116a4248a9aa0fe5484c8295592525a91521214a414a93444bc4bc9d02552f425570f226e908a9135454c92dd13)))
(br 104
(br 108
(k 7 15 0x14505990657c2cc578b51723a9312b29a85caca1325789d15226a51d8910a15e4c9135fc1d4408a89592d5431474bc0fa49855a6a565394a409926c51a524d44a4b91352bc2d4ab0751754d09b1521232e49f0a94d4518ab23451c4f849c9f2cd0502447728c95851a8e26a1564692e1464c84d45194b24226a359d60914d43a848a8a5c88aa124f8488244711169a927246534454992bcbd)
(br 123
(k 8 14 0x1325287d09a89326d2927c3a85194a5a82725494a678cd12913223427c8313e2649b51c1324f902081264a309911e2423944e94527cc907511e0e616c9f12e0a2264a3294b908f16a274508a30678992a44194a6584f8a31272442524f8a142427cb912116a5148494a5e88284e9055342e28990915129a4e4b94a42e44bc9c936172a8a820914e4a2854a62295352cc4e45a8991270eaa193625654d4f16629e49ca30d50ea205312e4504468b3136a286492128a2e4b889b04c9729ca262a2554a288a92f4e449c8aa8e535091050b915c49c891321323a844a7228e8494a08aa821d4990831161eca50754d48299a5b852838864a6a5e89093517a26a648ea25646c990b753449c20c5184fa265b9351261432245089d152534c906b12b25c994a415128d272368282245487124c3d89b0911ca5992b4bcaf)
(k 9 18 0x11d02ea420ba898aa2042042e4550b72d42e4204b715c6494625c16a4b4204119411631ecb912726ca31d6a382125c8aa25e49ce514344c2f48505b8ea49cac8bd2d46b0e54141352346488128c28d2f0c91028993a09b07d2dd2f1212724248e95e152988eb0e51aa212a583586d4e42052d24289844d3927e4b4b524c0b949d092de214549210b92d249ce5084ad24e85c8a320ab182e50913a2265aaa216e10a5c89a93a2d54b06aa121722ace511d0ea5a85a9529c8fe0930498ea9a84f9025985089f2dc2bc4889d3244e4b50c913e5e84ea521fd372824c44a52712615e2753509948ca313724649c4a4285390b75049a8bd44c3f8ba26a4a4a38d626a26aa88751322f49c85ea8e3c89c8bd129324225414841d44b49c88926a2dd41335150b9252102143204ab840a822ae5ea26294a3826541141204cd4b48e8729690b90b91464f8cd196172334b717a1462b266956a8a4e18d2d29385c8ac96aa8852a5a9884b4a8a26156669314541132f49f1422a42525e96a23a5588299a11a5645e8c92e42244acab0fe52a428589685aa721528e9090295392a42a53f13a1361fc354a914a8484da5a29e2bcb528a97897897a3a42425e5c9363585a85ca8a4c4515090bd19257842c5d295210a90f30a54744745495e90a0a2424c49c92d13546c20c1c4af12125c324504b926c27c2a4c924c4e56f166a98948909294e422aa2a6a14a2052d53c242a6a460a915e15e5aa7240c23ab2a8a2b68d89ca5a97865863152132234409661fc1742a4c91315648288126c2041fc5d0a93242bd351ed3744ccf)))
(br 108
(br 100
(k 7 16 0x3a9760f61dc9511e5e89301dcbd29e4893e0f65092b05e9225d86795f26d310cd12253822c4f94226a4895e098a12454939132852904894d136989231355642625499a26a899090914e453c8a8c54a58103aa9a11629d7513231448ca585184895e989451311152625194544c8497a09a91657a721294249c83aa625dae221229c5489b19a18a578f722a0bd5346289ca2a9484d8bb42d21)
(k 9 19 0x25e5d85d92a1766787598a0a292327d5925e0f2a39722aa28c4a92f2bc31c628578c716a33462ab21230c54b48594d1234dc97ab225e9cae216624662aa24c8a48668ac98e4c8578bb172a8881262b285c827cb909c942d085c939244c49691d429a2bc9117617267b020ea2ec668b93121721764688999e3345114d565511510b9226679492042364085c83a99a2355112f19a9c85c85ca4e334a10b519a145312ac2725643495e0bb2bd3110211a2eceb0544711d49c99ab8a6a22a4249288513e22cbb08b2bca113a2642bca90849424c48989d132678408c50932ec314992cc2263a85d9025a88487d13128e4849b31c27c90827d4f242468a3936159484690851214ac518428c51516254f2041e4204a341cb94a428426e5095124e7584d4a12bc24c5d8c193e62827caf122a7893a8a18a0ea2426288149cb304c9228984e44dc9f2bccf113093ab2524a392263809b2acc72443a99a828ac92b0a1ab29187589a92205d922aca4613f4ac5da521232451360450c48a122e6246a794508a92d3ac4c897a265355912b29e948454914257108315926a5788292349c2bc5528a0e68482b25ab12112928928a2b12a384a88d1232257529a1064c9d60a20e2ac84292b2049a97214348c22484a6e4fc89891a36147495271272464c8aca562ea44d352455108f1470a8a4642d752964bd4f17319410aa797610627c770ba85d2e2b985da4642ca389191553c27eba9155649109f12a1d4a384aaa226a5648b12952c2452f4ad310bb152224112579291292ec5bd2f564544750eb20409622440ab244c5c875554252a79060cea52ac94d216958a184f84308b42c53aaa1162bd2b0af1d615ea68852ed23484bd))
(br 132
(k 9 17 0xa88544892dc669310bd2e41525e8911aa838c914749ce55449524a51496a8e49c9694747496ac624e41d4305eaa24b52328c5c4a891b59c262938288408ea4d94f4bc28224e9194624e146a7a5e29aac89395925e1aa5497a2b220cab56c909760a92ec2ecab1660a789b51c51976484c92a225e658cd24c14a24e648938a6a5e59d472ec4c9512742ea6484e8bd05ba2664a820c951c989130bd49ca3089192192af95314e132578ab33416ea89712724b459d4127eac84c89b94f28c51c2f5375d4514a0a2629e29c264af335234544844842bccd54426e9091a11a57d130af0650ea3556d4bc4bc32466a3625eac86494d1e41c4a8a3a1763248ea421662e51326c504474cd16544c4bc4c51335427289a8a145295212a4cf18912122616e5b52d50412150d4132424a4c5471474dc90afa24ebb84c52724ab28286a0a5a49490ae224e4c4a09370c94855f05ba5a31290aa615528e4dc9c915286a092515149d5906489d44c93a9a0cd19e2f54704497a354a0844ae25d89083aa62514a0992192355394bc53c102bda6e25ea485ba8a1635c53917152c53cc8a4e544102b1a8214654547474f70a90a30c71462e53709f18e2dd130c749c494cf0b728225c28d47354504504d54bc8912502746aae20b9176b38fe9b94626e7b86492752c555210a10a198e5c88a89d324324cf44c2dc5086a97224a64a5e4d8a589b96528c3945ea261467b84c85d94227264a2a1925c5550e50752e52f0990bb2e44b8a914b4c4d5242a782f45d8a087514264946146a892141d29)
(br 100
(k 9 16 0x15f4e43dd1b1234549125627222a898a78678f744c8d83aa4e1474e54522ad0822a9c99e2924c99a50891850c9b92523615b44d2f2bc4d8a794a9c89591351415e4545ba7266ae205513ac088aa4e22a4fc8111511506d2843595eb8a5215f5143dd4b05c92a594a90f2679470930a91dca68633dd73057ae68a846c9f99e45449d0b29a0cf2a449ce510b454bb26c26c26c2bcf74e44d426d474543948a8ee13922a4d89114a1dccd1d4272334cf15949c858a69ee19a2445d89a95e8aa9e0f224e454e54a451c33c25497952152a28e55941d4548913dc9c84f8a717a1365b8af454395294ad310528254a54fc3dc5d852895314915143145509113e2dc518af1b41ee46c3dd136343147ba8a2564741227b8cf44c6d2529c844c7ba8a28a528af2743dc3dcaf28a15e2dc4a89d0c52444da268a8474a91312ec29e7b92f0914c4af0c513625e3a83a93229e4e9720ea2567b89b216529ca1120b926c26ca933c2a50b1460753dca291b2dc16e4c8a794615e4da2a66a8202346d2bc54a721121120ea5ca72534e51020a68ea19a92ade2a44a94533c4e426c5499e11d2524bc9b29d8d02051d4a49889514a49ca29760e54a45494509b44c1b41541aca14a43c88d1525784e5290f25c82a94a628668919412bc226a093629e2a615e89a724fc93a528a892854b1249c958628629ca53caba8a13614644d2529e112c4a862865247912b0c707528d43152ba850d5f29e455310810496253f42c0a32dd3914e2724f8a0893a520e52252f1534acaf04f91a3144aa9a0632e416e2352926218aa095e2a43ba260ea1722bce50e5284a28951523e8448534c50ea624552622a4a53dd21)
(br 92
(k 9 14 0x1420f2a8941135051544a08ea29e12c1429a941146a8819d5112225aa0a8e6a866862a824c8a08f70a922428c66aa229cb702a55728a44d410bb28c564792942caaf8678850cf294334755044e54d04f8633dc1d4799466a87b87b99a544334cf2168e86a8f725e42c23a7b99a2f44b47b8cd33d4f1510b70ab2045294d3dc5e851cf714f4bc8982054526c13652a72334cf5cc51c5445154733c2ac678baa3a5042454d3dc2ca5d4f742c10a3dd5908133c9c99a95a620f323a246d088133c684a898a23a10a1a425c8d102112528918f35e4cf1512ed590b704f9455bccf0a92f433cbb14aa084aca699e09f1764e42ec8533c5ba821411d44f97a0cf5645e9410a318a5b8548bd1a42dc7504297a40a3a7b8a684184283894a40844a9a6784ac44902534f30529023482accd226534988ea2b2468a68a091214d4ad4f2f4296a08afa56524525431754c42045eaa22b21a43a8a5246a6a3a85a4205b8f24f8e50971552dc554bd4845647292148c16e27454a26a08a094b2ce5647b92f51c49413c4c98a4085b53908d16e28d5115151c395310cf0b723431c754842424289d25e51c51cd527ea0850cc5132394518909652aa979252049b04d53944c214968e52047b8ac85aa262b644ceb1ee28d511394bca3a5e274a5851d2d2a49f854a72395410e54c42dc25e204854742241d4f75545d8a09ca2b29c9234854f0a5a7e4e41fd510bd11a53429ab68a1ace4b9231b1205210909592ce3949c840a7e51d431ac2b2909310b5204a39ee2d24fc7285ba724c52f4ac2b29c8810a34b42d45649198a4e52141d29)
(k 8 19 0x409d649c9c815e8ea7227275a8218a72840a5a1122f49c86907597aac88118d14d11333cb891227e7b9450f325eb487ba72528a88f3176314294579453dc49ca2a168289c83c98d0b71b41e515055214eb0c51e61e65aa260c74e47d0b722a2152b1050ea10553ccf2bd290bd0eb29c13e475054a49195e44c1eccd0f3294cf0ac95e2dc638cd0f3295790cf1fc0f627294ab22944098a11d33c13e14c4152912953ccf2bc5a8b71961e666926055a5249d3f049a0a5792d2365d8ac8a792b2aa514a491610533493a7e136ba8408a54b50b12f17a102a08939394142bc89a5213953c4e52f1134dc505550628ba4e549474f72a52104d8b784da3a53ca92566785d91d0549764d857ca94ad0b04dab22dc668bd5448a841472a7e3dc93a5298891)))))))
(br 132
(br 144
(br 100
(k 8 15 0x31aca91d07a13446a7a16e12a53c9e976a287514128a27abe94a04aa3a808548c742c2e41cc953dc4c4cf145364142be9711d575094943554b68a9142282474950950bb2842ec9f0772f440ca197329c684ac952a289193b25e18e46d1d1454c431c8d9532169e9415d444c770a553c4d83faa24c5451450c72948d885aa628a8e9414f41424c5452da4045513d394284756245d06c92a25e0d925424ca153c2a45bae6a290705e8e69e84a9551d4c104f84d97628c9517216e304578b95d42542e44aa9e12f2ec5c936a284a84a9b22ea3a93d13b4049494223647ca88b908d4a4e509e91a0ee5d89893623e3dcb90c749ca55342fa19e42d452aa5455f13d09b42d5306ca16ac9710d95342e43b9734bd25)
(br 142
(k 8 16 0xa68950cb17a29a404c70e25286399a2f469124a50f22248d84490223428a5e92a31c2949e99a19aaa9d2143156234a29371375650117a24627655a164a4d10f70a533c2950b1431ee5b9290e9204b914328a4046789316e28a5d8a494527a24cab26e46c0ca498a34a451444955252408a289d92f2aca19551054dc4a467a3616e2ec811723883289527a2042055506526e2e48d885902554a53a4a90b710216613e5e88093d2ac5c8598ab2045383e952a284f91214313b2ccb708927c5552315524c2e25b92720475044a9e50c50c931292ec53d0b4144049b89b9ee31c8d90b254c1)
(k 9 19 0x2945b86c982a085ba5214a4386091a1b22e494a9a05b98242c24cd9414918b902dccd2945c849982a0810224cb7305291d45041d46c90529442d4d14e5442045c9ee1053042e48105ca86468a920e9483a8d9126224538cb16e5442345b97a33c414246a797a858304894a42241952919e54ae22160c136442ca553442c216224a516e3dd4d2b25e87b8bd54c893dcb787baa208f2244d94eac87b94a1522cc659512041669b99e0e631c53ca342c5ba0a08929a52454d550b950c29aa98b92aaa7a161594dc3d55327e17aa19ee20a2e551504304be8aca8a0c11756d0ea4b42f4389ea286514b687525a41c1c4f52044dc7a96e226a68638469822045c8578609722a4b7555295fc9f1251ea292236a193711f4fc205514145648d09fa9a52850d052da9493d060a5214aacaaa20a0811c54f2aa0ee8294127a2e95220a2847d0b71024a8414d9152468948558ca2344a94d06c8ee8293d0fa608328bf91a534b907d0872542544388d29c2349f1292a40964583e8c21cca12f45644bc839235bc5e4f70a7a7e8591f27a52a8a2820872f4950749b2aaa8249c9b93125e52828652a829e9291233d44bd250a194a204a68a894224a9b8a902355f2163985f0752bcc14144bc918a192f2a659cafa5217ab889187aa52ac84684948d2854d07490226c388b95043d4b995f10e11a4d843952828ac8b99235bc134f72161068f93d295456341450c14a54f0b7152aa8a0ab24082a5892942945ca9a2160ea2dd4324a294204a92f52d2ec1290b30b74a4c12345f4a95140aa94aaa0b7286534c112a3a82dd4d098a9a5585dabe0e60b7534ab26e9797d0b75c45345ba7652a0208089b31c4688090b3445ca9a2041124f4a7a1629c2dd1f2b25e82ac51a1650c5982dd1f24c538544a117a5da0a102a08a68b94a4e5)))
(br 114
(br 99
(k 8 16 0x468b29552046885b8518721eca093a24e59c7f20a564192252a0864a4e4949d1424c53d17a5b9463a85193a1fc57cad083146558a79660b34dca393f226bd8a389baa644c9f95926c1d43fada2b25eca4841aae2528984e9664fd274542cc41848c7f13a14c3584e94613a598688f65b84eada2251f08712a23e5190511f4f44152705e881284649234c40954f4ac9922b5412ec25244cac92726405d264ad504146a094a8081922dd2950c4f55715b0a32b24f450a4a50c28c4956744d3b14351c4f53f08b08b44c252b193d28d1f02acd14f49291f4742f428e568ab18d270aba8a50c9f856a8252422c950f65645d8a348d0b)
(k 9 16 0x4489147c9490b1295f43484e89124c992b41224989f23a5488089d29414a194a9089274294a12ec2a4106ac8a342c4145191b25e20c7f10b24cab09795a2ec9892523a28247455aa21462745544c95a949021270af4a4549122a62052922450d1d0b720c4a49294610289855a4e14691a160972dc42ca31662a51f07d1163e84c9462a4a8a760fa258408b29465c8a50a921c5794e03e916a288110e2242245b13728cbb2f42b457849c9b95e2ac2644088d2851501c428d374548d93229cb70a520a0fe2a64989d2dc474a747c2645397203fa4e5596f23e14691891aa64950b33423eb88858578a28285d055ae229a474b323428c4e4391015c4a511b22a20242ca524614742c5c94523e8e82ad0513d4742951b17428a5989d16e46b120ad156829450ab22a8e90224eac82ac7f071102568859722242b48d0b3275293443442bc9d09d26c2742745096e9e89e8fe4c9464e8a110e23c488a517a2e417cb196d097926bd95117249c438fe09d2525495132d1f0b713a13a5184e84891e5787f45427c5192913a1465c828cb926c28c5c97a1020fe5c94513a28a92850a7a5ba1613647c8a88f8b942c4f52f15346c5451d13133a2649ca525389e89e843a8a27a4a8920a8a8a41ace1261dd2f16928a4bc5c8b60a18ae9e8439024a45c8fe13a1369484d9672e4a32ecc9))
(br 129
(k 9 17 0x8e88d9921b233cb913e24a6389b92f0ad27a324ad8f74942952d28e0a719280a3a23a2bc931471262bd1b50c918408236a099a474ad15e3542cc2cd1d1aa6883dcd50679aa40840a825c85184999a29c1466a83f93a46c870a70813dc4e8d12e4454af32451c7b97aa889e82bd05055a766787ba5e4f52512f22a8d8a286798e2e48da3a22aa38c9244bd1aa594a6a462369c84052f44c33c648bd45446d3d0d50ad2f42f4c9081415250ad17225e4ec9e97a1566885c99a8eaa211b47427a8d8a2a261925ca5e25e9b8a3a2a1662bc538319261ee3a8354f72744dc9fa2a25e4e4cf48d6d0a71261ee92849a36a191a11327a9790516551c9c88d9054c441451d31064a362cd412b28a88aa5a0d941464a4a1aa51429cab1472e4688c74749b1411654bc91829d1b10533d471474b4244ab8a33dc8088084ea5e16646c5152d1454c4cf0a3131504f744c0d1594a086aa926788d9411829e855a0225e29e6a8a49724f4f7474a9)
(br 159
(k 9 18 0x13220424c4a4a897148c246749821d24091a25e4d8a50918ab14a5657b0c15a45c81dcc1364414529761766aa4e14d1d2292192aaa161ea2b4a785d9d2a1a46414364a18a795b21c3d48a9455645954b08598250c4dcbb4152912914342d3114327651ca881067ba869189b4941ee415630b328e204528c91aa4885d89148c2cc408830b32e4649233642eca390b16320d6905da46a1a4e4f9aa2ac578919761ee6483552750448d3722a1929889189ba4e3544d9664bc42c4dd274b449d1f2364a894820d1f2e61068dada2761368d96357c26cb305355f2925d852a3e56c2e5470a6a8e41a4e19a29eaca4624656452a861432b29485347347c5fd272468598e2b22946494713d05cada15e64a5229496894a2a51c9393648c13624d2950c1262bcc91020cf2bc60a0a2e4414b31511054a49e956252ac8a88ad0f72e44bcb335449ca51c45241ee91a722ac3dd372764149785988b1062ad2712725e9e8324534b35451f04e9723ac4bc8296629a20a609b22da63a52468a992d1054a45f4a3953534499570c950c2b52342cd10f71922464f8971295642ec22c8105996527a5d8f72a2318a52863243a4830bb2c69184f92351d2714d0910915342452512529a7589496531da51a54f44a44952f0c946c5451f0598bb3dc4395948c24aa893d51d4515915951491841a8e4f4648da15124aa989d96649c91a2a4689e8a6aa62c6a28bfa624b48a841443afe20c9ea5250c28a50ce948d0b2f441420a9494749c505491294f406d4146a9654a4a08cd4e44f545063a4e9d82cc9ea5228a325434bc18e3547aa5255c669454c42ca978c71450bb24d291293aca38a39228d841882a52244aba161594a4a38a54b4176a288714128e418a29b321649856941126106a3af60ab20cc710514a564b309e96675a3e0419d2b28cd0a19eaac95511b2ae4bc44a822aa9c824d5714516c29eac98e9692948ca9)
(br 104
(br 179
(k 8 16 0x9ca3628a1aab88b895a16e6491b2922029c93d28e97889a761aa5650b10508d1025b89793b354204bd0b729441d5914d16e565390a351c116a289327a64a3e52ca192f23e80880aca51c3588092f2723a95111b4f41aa2dd1f10246c9313915f4dc9d91b4540fe9b859a3e4bc9d99e16e28e12a58c39a7650cc712d2e50b4740a92bc44cb324c1131f55f07d26c2344d9261552d29da1612654afa14626ca98bd09b50c4189351c35427c5098225a1aaa29392a457ab21450a32e44e8aa0da2e4d51421361f4a90ea10e8a8bd09d22a579920f71161b4519361fc2a45f0c71820821ac971462a47d07b0d52247a8750aa9063f9452e41d48288322a24caf2dd29)
(k 9 19 0x9f0b951c172a391a28e8e8a697a24c24e1121fc668934743048d2547a85ea8a063a8e858cf0a947c31d011666aab211f5650512317251c2e48eafa594ac8ac9562f4474c10ab14627c59a0a4088d8919432be51c4f50b2948a8b197a043a72918919aa2028f85b8bd4b5591594142768a89d9ee51c2a2989452b291853467a46455391134bc4bca3a361512ac548c70469261dc5148b2dc2ac7317515259a3ec4891898a6e22650d052762b2594aa8b747c8d855a5e2165652d204246a188a9134e44c53727a2628593b12346c33c4d8af4bc24d1f3242844d8b71522b44f9592960932dc5495e0b72845e8a91722b45645b8812cc2dc9b08a9922dcaf0a194d272a79068984ecc924641c2bd592964bc8f90e1722b45e88b03f9060fa4596e272578b312f28a22c41af61262cc579b27b8499472b282a52a988d846c568c90b340444cd9514a488da7297867a8e2be85854d472360812dd3b14714741464a6e8a8295430bd42d2d145105624458b2a8a28d2f2b25549b92d14f4e42c652d65272224bd8a9926a396e1475d53b024d7517a599471922ea568b75445344c451a8e4ed0b10b10b3545e9515251f0b717a42ca88569021d45448d1395645442f54316e17a8585b94a1d54d14505ba8a4e5652aa2a22dd15325230a51591122dd1f0cf594358678ea16e3f84e4a5a3e4b4932860ad4dc4dd4b28a2b2a192d1434ed010334baa6eaa95125a5149ca2a17d4eca192342d1d02266393a2bc711121926a82354513a194828a38931922dc329aa5488d89d90e13726d1508747418436a0a0ea5783a9b25141366aa5a568568811125e8358a906b1f41f496a261cc7b83a95e26e2bc2bd43414c14a571))
(br 164
(k 9 16 0xaca462a28f8b6a3a12533c9b08e9822464e8bb172176404d549c2361954110223425451467880aca328cd1723051d1ea09d2ec599310bb272658a0a3a23a66a0a0a38f71025c89d5042444492725a594b889392d5044e9761220cab28b94c447c1b42f9ee13a34895304d52a442c9387b892976236a185da4e2c650d0b0a892758c354d09252a25185396650d1d17d28224a8e96720c810a92863644752f16d47c969151370bb3548aa4eac8a784184fa4e5446a4a7a16b183a4832a408353449d1b58da31750a912c4b49ea1653c75aa62ea54d7308f12f53c4f93720e4f4a30a31eaa1a8e09da8ea185497658c5149d8a7a5e2a22ed432342e2a29631755456d07b9122fa46cbb0b93652709f176354a28b90cb176a784f94685a465e880850a4a46c3d48e90509eada46d834051d0e92f446a4e41880952a793d11a26ca305d92513651ae616d47c8daa62e63d54351c49c2249ea8e27ab194342c49c136a995b2be5ecc19732c609b0a62aca349c54c9ea36a3b1e28250c4553b11d4dc9683044c8b32544688ea4a2f453cad93b28e8a8ad93b28e2ccd513b5cd2756422a93850527262859370c2a168f88a91f09f49d3b16925a58c2d25192549c2255728646d4714310b68417285af25bcb28bb1a951ca78b1a3e8e9022ca22a2f658cd928e5cc2ed4f49c2ec8f95230a5d50b1652e656d4348cc7)
(br 169
(k 9 17 0x8713727cbb15a14e14e5d8912264188f12e28a045a8a4f56d286184a109710627c2ac8f0bb1dcc11152da488156baa4a4ec5d52f0f54a40ee458830bb1cd450c94f5512341929484390647c7b841891929514a7091a8a4bc2449893d46c96976176176948f72aca903c86d0ad3dc4a8448fa1124f4a894e4587712312f1dc4f9760a64b874846d3d226368bb0b64196e12e24a4c49488927c27d2d04f92953c4a49192d28e4487715a4583a8369125b851c56a4a4c4a712d1224c4929472ac2b451c5288720c648648e69e88f9292461d2928308929452048711f2869e8912ed0b1230774bc2052908f84e834926a28eb3058910512224647c405135149699e06aaaa1aa41a3e454305292022529e85397a5b817697af64945b93726c254468d51720965e8568bd1323548124620a4549293d1732047116ea888f92d0a792644c5ea5e08f99e304934a49b86c846a3e4541e529204504544d529a4a45ea46b696613e16f44ca38aba46418a392e1fc48c5d8e616728e948a1a4627a8f95213d26e27aa0a3e50c5ed010419295ec9188b236a3850c9527a106749765b89e8b797b19e898bda8e14759ca0a364d8898a7a8616e5b87f50480b0a51d1f14a51c9187f106b889ea3e1769693b2dc3f85b8ac9769192a3322548d0bb14714729e4ed1f2dc44d2920414f2dcbb2f444c2cd1f2464a448c830ab1fc1fc438aca461068d9762268095210246ca38969524db1211a53451d2d11f4c48a89b9450ad47ca6a52252a182052946c1d25d91f2524544a54348d6d1310874a49e89ea4a1569dabe18f16eb394328e5646145694d1362b2968898c9514335474944ed3d09b4c457c44c9b4a42c615a15ab796344c8b1474f44f4bb0ab17639a3e0ad29a4587312555d2342cc7)
(k 8 14 0x60c830a3a52474afa760964ec59ab653c4948e9010870519129da52a181ec474948c6b18730d907a9469490150c176bd9669b8a794315931e15250cc916e1fc9b95b14f0b74e54f3122182195950c358418fe56d834a450d3b44c0892dc458a395229e1985b89505490ead94629a29e5b966c18bd85989e906b18962c651cad820ca9166b68f616e2cd3b47c58c2dc2245d8ad4949e864a521714b4a294d0814a45bc4aa824f49b50c2b444c5ba5a4949e91d28612925aad89e92a51a760a34eca387347d0b))))))))
(br 128
(br 137
(br 154
(k 8 15 0x344599b20d116616612e5a89333c7309f3245baa632c688d9294294cf13a324194a90cb13a5682b2529a25981dcc9142344b751408b2bc27cad1526485488f86b324b716a15e6c83dd4f3141a2ac8e913d364569661662443d8af33d370b10b119614d25c7289d3154f0b1145274414a93442a4a10d14f44b4678af996568908ad32529045a9e5cc9984388b52ca18286b395a122a78b70752d434e999523182ce51a961164b55b26650d0b09996353cc39732fe47c4b4b1acecd9370ad05533c8f88b07d2dc0fca50e60d147cb30b34dd5331c4cc4a54504f8b31e4688ad0c71464882a8910772d4a14e42e62b5452f24e8508519622dc2dcd118e1391f4b315962428cc9454d5)
(k 9 17 0x4f82a4771364a4cf15a19e4982a4ad08d4f4c10c52dc4e4d511d1372665b816e3b86652818cb74a44a460d3326e272a1ab22b22dc0ee2245694a96a1626e2529c84c8b394a0a52dd0b4b44151554c1454756722a49cc931c4747ba825b4415750c1474565511454a5330f7534514ac8a194a9c83fa2a10b1652a4a50a94a52d1290969694a45153926e266ac8fa07d4a4638be2724b4a50a2a72294d52dc4e425e9c8c95147b82828594a544a692909915a49a5a25a9b82952d47c8aaa61291945149d0e63545143649d0ad2869694a28a28a608d95f40f2968a29825b8a299225a4f49d9411928a86c945565713445149d8791371822aaac9620c116e24d5308f0f25289ca8a2d263a9a10b29a54c8f0a95141622bc62a7654c7315931cc90678b316a2dc62a6e08d2bc518b7324328a29520c15f41d4b70a55342a4c905ba6655c2dd37564c74742cc1165785793e27a598a79426082a9622a43045b49311d564a28b72d4182468a12b216e588459262a4c51551822bc3044f4af21422ca298a2a4c94a5210b2868a8231ca50a094a6a852a9a28a354931452625349099226231c4cd4d242ac89d93154c0d12cca52b227a498c90a551424ccf07354c19e498a33552f04ccc515250cc709924c1745293b19216a498e60932d4518b311526cd54750305688916a34460a522444bc3445a8c14a412e9491aac82b4688b31745785985d3050505d25258827a4e9960ae9b89390b31ca50608b318a9480fa948ca5645299625e32c52d2918a4e88285789b4a48f24ce5))
(br 142
(k 9 17 0xb519654814a74952628818a919e32c990a516e2d4d10b55243dc5384897633c6585d9210bb27cc909f2564c84ac9f132608d109114a2646884c89f304b302ea56132819211a24d45296a3982e2548992dc6784f9762564844f98a13615927c3148d14a95874a6a26a648608c513628ca18b34844d45d4b5192304d11cc0cc318d10d10d128c770a322c5249e8d12cc324598f328e958ae9b82d4688851162922c6959521591ccb35144cd690b383293268a5a09f0b71f45643988b2bcc10c52cc1945b8932a415e5b9a20a322c549921825aa42948a28b52a248452859a924dc5353d29e16e54893484a382593e292116174548fa1cc22c4fab20d6579474acc10e91529a8a8a060524b524458ca91362e8958a2a0652881a8e1524849312d2423a43a5454d4cf075159122304590af16e4545a89095922a6092925a44860a9202ea525b894a8e1472d54926a2481d4911053048a8b714a4c84858920a5043048d0932645141fc99067504c4921294a9344ab09b09104892aa284a98222c264b309f10e8aa561222d4598954d416a28d1504996a4394514a0890f25aa661121e4910ab13e609a2155224598912d226a8a95111531464859982819aa20655c5d452a6649c0c91549510510e5485288287d2a44389b58cc38b1916a28338266b1a8a199670ea22c91052ac61320ce5484c92a0ea59c50cb71e5752d4344344a502549b2dcc9085175174a907910a5aa4204d95a26448aea8a8264b31521031594cceb0eb51c4187327c24e48956266254598992dc2a4112909562543a8d51323e84a84f96e2643988b324c118309f1521565182a4954d41a487132b38348991363148b0bb0873144488b2942b4294991823a83e84c9d21d6908a30e91574849b0991661521e4a3294b74b4c7)
(br 133
(k 8 13 0x18e648a916a2c52b26a27c4992107332494a7e4cd3125a21c27e3cd452ae0e60e69f88f12b2ac9f9b20d2ba89a93f2a474863992a2a4224215f484c71520a394f2ac950ab3a44fa8a99818aa98ab22ca28e51534fc99a7625624213e484d951418a95a769684c53f051a76908ba9211caa794b0958314d92b290a9a242ba8a994d31c414a91caa2a3e5282ac9aaea27c5d81569a95135463ab23257f2657d2ac608cb1aa325750ab4cd630992b24f9214a42ec9d1aa23c16a6a8c109f2ecab09d2dcf309b2ae418264c705d0a92522ae63a6a438a8922518558f3141274514d51460a3086066afaea56c2ec5194525a56c95aae60c2ea198a358cc729527)
(br 138
(k 8 16 0x56a6a26a6a89a8d52c47520a3545d5412b226c31d4727e12a99abe26e648305051923555116e2822b658ca28ab4d44184f9e612128c5056305dab22dcb314128e7993615620aac9450c7354564959055f427c588a493a31c2ecd51752ad35245271351aa16628c9b8ab1aa938c916e9d893813e558c92b2a781a29c9562cc64a761569589a8ab49d7d05b956b788f0b18b3146325351355049889aa4e14682827ca32dd372bc1366892716e31448495903095ae2ba98917531c13abaabe18eab9652a66484ac99192ac881864945344264c75041532c4d11b213a1624dc4aaea6485892231246831c325371222ad751b2568688a99629ca6a13331415a2753331c04e95a63a66a389993549c2cd3b414eb)
(br 144
(k 9 16 0x2ec5ba0a2c431c31c4ecab414588c9046a8a414b484d84dab2b6859abe94a4e10a26628c398998b7131304ab4142665b96220a4981669d9032869ba6a1263448f13708b4d4c9068ab20aa96d4e425c5ba9a9993514618a18a498bb1592dc608d150d4f0315051a2ac93549c1825345527664a52578a292f0c70608b35145b9530c12ac8d0c93154d0aa9534bc23c55a9a588234731621a232458a6e2a4558534c931d3505ba9e2bc4e48b0b10c521460a9a0aa55416d3254d2d20c9535590d242b0a4f40da588c91529a86085898a9686483054312635897152a2a5216227e5d84998a152638234658c52844485092aac89b8c71525b83b8b98770ab2245d12f24c09f23427c935654f0ab13331c949452dcc1414eb0818b508d2cd4514d13629a5b927152558a68ca25a4c4565451569b83253d29a11a3147314d19227a59a8a2b29b85b54d24e55a7626e27627639aa61a23254514d2acf303285da8a26c448d11cc49c548af23c28667861539314564d14dc29e678cb072ab2689562662b24dc9c93f49c2a459a62514398a313354ca698e8285a9754fc749391420653145d9b256464a8a2a66893d03c8e927239b320771a2a293d5f42eaa79850d94f4364d14dc4e46885b86c976a793d0689523886c9d232cab05cd535b43d84aa6640c54d3704aa6628d270a350cc74d4a5)
(k 8 16 0x18eb1894a923cc4d4831921aa2b282833d37156354355392a69a8a8a9a48841426a8288d1321e6a3a4e24c915141462cd2714551c648b74ec1aa9d8988629754d53f13152c4c44ed394cc54c2ca549a20832dce517112a3a53f1391b2324ac91a1520c74153f2563956d0c712f2cc2cc2dd3b4acc50d11ca18e1229d8999a2ac89d8c73644ec4195213a6486c8a91167488311a22c439b2164bc8638d11669c8e919228a6aa28a0853410eb88834d4d90a95e465d69514344b74b42725153514520c1aa5049d8ee5984dd3925a5a4a28599652d24cd413444dc639ca2c65a4b29471e64ed2b49ca50a49522542a53f12f25224cb314524e282a892925a534d1059a8a31c99a5628a162ba8751375349d8514d12ac514c70ab2769c9294d4eb))))))
(br 130
(br 116
(k 8 16 0xa98898a389354c6d09b059a2aa991b2042724ccb32828aa76638899534cca8889a36b3b0a26626663899a364a8315390ad22699898859a26a98988c727c2051b5c42260fa9998e2268d95214554cbd13b062a728e931059a3a2bd15524938be893ab218e2e9470b326231c9b0a1a4e438928aca2a5789987313d2cca54fc12231c9986396610e5187d14a9388f9275144553109d89f454455311394a44552723657893854a8a544454b891b0b331c9106392253c6cac655433c628c7050a2a4f8b114518e48a7209333cad44d350af24a30424d3128a31c31c294d91621354dc2ccc731431cad44c5e8244c517a31c5694746d03)
(br 108
(k 9 24 0x2824ec5048a9252523a9270673ac1665288711a49d13132224468a10fe2a422c8731449863936242284a708b28c49cab054a26678548548992ccaf16208d31c5286391618e4d475334564b8921305390c509a95e15e4d4cd0810af294c51d4314578ce3045e8598ba9210754e4a531c19d475542cc2a2839370c111e99a421394853b21624253d2922a1d64d84d5531074a44cc4ec39849a66948ab4844849993b4dc1293153b26a9289d2bc14c4cd210579a25193f12126659a4e4f8514485592725291313611511e48449cab2365e89095229e4f8931212ccaf0b312f11553caf28a6789093b24e26c2cd133441269f921304292344908929025893505484da369095e669e61854d49389912726a24ea389aa2692889927236688998aaa0624a9a85d492a6652d1f0cd4fc0ee41c68a66a288193f1754d5151350bd18e3054549d590cd13546c236629d6152a286289ba6a57cc4a7642c3ac66a4a24a97854a3ea489b92520614a638a925e052a8a638af1d68d854cb309b31c31463a6a89863a4e9c8598c5136454315332161566692f0c71668f8558c715e8d863873126334608b32164544da8a0c734440d370af18e58d6710346c494ac91f54c4e468a6a898579350a2a6a598d116327e63818d3f5ed275049109990747c9c890a3614a1e64f94312a2aa4dc998aca8655c29455ae690857c57c854fca90d4a42224bd12131c194504a89391dc438af27a9aa4e1425044e4285352a293ac62a64fc49c8528a26e089565510a56349f8a18a19534fcb9a8a24e4fc54d372142aa42a6690842893b0e2bd153acbb)
(br 104
(k 9 19 0x8f8a284991f4cc6253f2a447c7bab212244d0b0baa3e51485a4e2a64dd151031ca4551d0515134cc1cc8fa6229a4c49e94547433cbd24e0914d48a88f91354c6a85ba3a0fe2448ea363c88e8c11244745c4b708eb123127aa7a2c4454810af23a2455922442c44d3309147c4eca3a2a27e455271151aa06524d4513346c2ad034749954405d2cc9117a2940eaa88912d216e122474af13e60855a4e19a2448e9274548912706aa660893351b1334f49308919a0da2245285f24c334871228f8939ee0722248e99e1ca194368cd2c4a909ea3a4fc9d86691d0b74543350b1672ae4dd134cc46d2f17b0e50be46cb70cd16e44d510b354c9f90b47c3945299913f63ca28a293f15631ca18d55ec42d5949c995040a51655916207f18e254791333048a84927c19a2945915e7295507947424c504b714a0f34dc47c8e95623d5911d2b2a681829ba8254c54d692b2aa8578c10a52c4e50c11592ac9b93e4481fcf30f30cf4742764fc9b91f2ac79ab2448c48c211211e2ac9f2c4a94843345784c49b4542cc679e615e2424d93527c26a8a8a91152249109b42c3cc48a3e2a24f41fd1511518e2a50b4754911d28e3e88715e49c9f8588578ba23ac6a420fa4686515a5487992115a368ac8aa0890fe4f8ad2144744295954419e3d44389b2a45e84989b2b5451350b707f13649c26cb727c2651d0b72b41624fa6a0af54c9309b51d7f15523a13656a368a85b8224a913631c59a3a16689824cb70994bcaf07f2b431c871312c4e511516d15a1d49895e5149382a24cca1873224af1662b51d15922649c5f30529)
(br 96
(k 9 16 0x89abe50c50cb48aca169f8545690fe0fe42d59286a983c94340c2c43351f23a5488a88992524e598938a9236a386aa26ac8899224c427d250a94742a4ab11d46d030ab0ab49c2342accd45458d1b0af44ce505089f122628a931c3944c8892dd3915309f93e0bb54cb309f31ceb23a39445450c4cc24d1d2349883d8bdab2939ca1ca548564a1871394bd1692663ac988934fc5b95e94827c2a4ab176c78858a918a514c708e9d63d4b314340c19ac79ca08f394668af11e5489f2525688912a2362ad030a9113314b324c30a22a939662a42cc579ca22a1125d87b8bb54cbd10b31c3dc8aa06ac8ac88d9d62068e8548be1229385599a2a67aa8e1ca5ba8207295628446893564474890ea3cc2ac53a7208924c1255648905f2a4ab0ca12647817629c62ab22ea6e2aa54ca189308e89f5654f11d41d290ab1332864483da6e46cb72bc564564ab1334e4548b11e60891664f846929286728f308b2625d813ea7907565152bc09311a579128e8559023485385b49892627653c9f1e6578bb04a8389121664695e8e8811cc1e42c450a5214323a949122524bc5d92625250ca70ac976474c50930a72721024985b9624f8aa823d314e4408ea0634dc5594d2a65d8448b711a27c559731268ea66758938930a11fc4e4a90f7156448224a929c204b101cc9f1fc46c9b95249cbb0bb14e1125583983887f1564dc478895649f0952c423aac902a887987b9261265d96e0891520fe5dab249c3ccb70b71d51f3d521)
(k 9 18 0x53c9f84f5135647a8628cf0c531c9f8e2226a091d0bd09993959cc713910746c4cd271d69a8b1a620a146d4904097621c4d8c719e9f82cd3f505450bd63446c08159d1b31c1d640857ae29f89fa622e24c47a9074d569057ae226c2f5410bd4c4e508b16619e638449292bc6d0f22cc4a4b70a532c22cbd07931c0a66790a4f84685f08d1cc4dc8d94326c4a48a9451f49384daa63c92728a4dca18a286d4fc429d631a2146346353910a3c9452944a43995e5d82ec9b0bb3d44488715e3345b8a89492f4f30cd1154c4a294d312136c686389b0af335790cb5442ec6691219aa49ca0a73dc658c712933c31c598b7112334678b21260c76146698d4e44097531432c4a4c50892f463aaa15e09f156578a09671264e4a1a3699821c890891f44d8b318a19e13927d332bd2921629e4dc2249497a04b4cc4999612633cb316e26e629ee8e81b4a288b174124af1313127b8a48a19451751b05548928a8d87aa5224e3d4aaa7e4c44747912922c0a64495e4284a46511d46c988c7156515392ec15e6782948947c8584496e15651447d1b2ec224578cf334949e654a422443342f45e4bb1e4799550a099a27c3cc7507919ab482a666ad23d555176448478811352ac2aa669e62825d9522aa19ab4879394294628eb024d4f4cc8a99a1563353b0afa6e93a7219e2ec4f8e55242f440c6583c99a0f25e91e0e53353901a419ec68f21b52122a4e55319a398176bca423946691512124e9c8b74dc1ca348cb19a1369c95617a272a49aa1ca28e55865a6e2424dc3943d53747d750cd12419433c8f4e427c811aa54a6226a0c54d51516e13349426ca48eb454b313f0d52ec4f9352a415e8a8bb15a5e89a815e4f8eb4d45b8f513624c711763cd2109f16611315e49c9f11615259a6a3023ac93a429c8e54a4b1)))))
(br 122
(br 131
(k 8 14 0x1226782a45589f47416257ce515f4ac5ea826085195927a05d97a548a32844fc45445a561965485a97a58a521624a52323439450a6a0f2658a504497a5488e8a12d451424c54a5211655850d352468d8949425d85899a1592a6589351294e45bd23282474cf1392462f42f54123a2a22149ca525c88a822c4cca189327c8915f254b10b91d42ac49a3a48c2a4bd3052111d2422ce8d855a5603aa42948a389347543071256558558ea4a45ca3a13b4742ac5aa524084f9aa28e5041d48a89f12694838a5a5644a4ac893484b15442469084289d4a48d11f1622469088fa3a5482ac20ccf2e45489312909725a959210e527c484a92c4484bd04e55326e6786793a13a9482c47124caf4d4d1)
(br 137
(k 9 19 0xc704ca726084b42f515305530b307f27d350c12a42ccb10b904b4b75040fe40ae21521525b942638bd05c4638e254831ca92845e867aa29a813e96a6a2f4b108108108f10e25c358af12722c99962224204a92f4639ca9481729693a2144b4cd1822445643a8488bd204205410b894d4b4b154454c505354f43042e5514741272642dd715045e89ba3a16e91a2a14a28a4997105799e9a95105b94622c9a8c719e26a59a3e0b74753d1352361726a9ee2a21ee9aaa612616e46c994553903f8832dc4985ba362a258c8111b2b2798548b71430a92dd2d11b25ab482a4b74e45f55114f27654c8d85ba728aae20754545a8a908516a2745493e2a24088a84096a2a51d59c5a42c4a94d41272cc9911a172408598be8ca5885c8b1102ac84e8a89629a89ca2a72a5268811d24ccb2a45b8204c716a2dc890509121d42a51f22a5e85499a16a2bc5e99e0753dc8e8ce93910a9483cd590f32049c99e13933d352e41422948e88d6244d4528529ee47d590a5504624225592f41724689c9521663a83a97a949a223e1722f4810bd3dc2f47505b9ee27d1d0a9a824998215f1c456449aa22f4b39692b29493519a2e4e505c85e9ca38aaa2b2928bfa821691234a4e52aa3a84f85a4713957115f1231d49d8e53042beb88a9a8216e24d691522e45552318b2be2e4928c1564153344574a40e6a995f2bcf32c521)
(br 141
(k 9 14 0x51c5b93224ce530495854a6a28e6388e8b10d523aaf826d494bc2c47991d2a430424d495342f42a4e548c33475a6a12648c589429882a52f0a50f72a2978798f757d710a9054aaab8a4627a5549c8638bb196bc9510bb2e4172729629a82a53327a152a494b2a213354459c59cb74f4524f73051d48418e7282f42dc6397650a4226410241845843956242538f72f421c9b057935246908791ee5d8932a42ec5b83f9724c46395135416a454548559ca10e5d97a2565b962242204468909561024c81fca92c45142a4b5097484bd0791624848b18e65a522467b85796245877022d232bc2a458a8e478588fe1822a45892615e22a5e9061292bc4693515218c970931624d82352914a6385253514d26a5893922a2a24cca4a3a23a4bc9aa621629085bcafa5e17a2d45d2ce1ca2a29594707f2a4499622fa545210959629aa52558225511354e49083cca589e89350c978d625a4545a8ba16a2722a28e93d2243fa4294851454c7f256418afa421ac18c4ac8326c1ca4c93926248459cd526a499ee0932d424c7f129484b12dcd1)
(k 8 15 0x48c9387919d1512f5291592341a42054924628ea9a924ec5a4691695053109b12113154c7909b16e34ab227e19e598938518eb234bd0a10bb13e389491e6908e54a4b11590f30b51291e4bd12932cb118e448349220bd079a8248c8e8932aa909120ab4ac20490890a8a31c23e9093b224b712115328a9d81e4bd4ac47d1d5455907993757c4ec9185ea8e18e8ea4ea4982089126608498c74a448a720b7166a98bd17949c94894a7e19e958798c152427c72a724c85b85249b902a084189b09b4dc28c56cb749d290a2851ac656d2928254d7d04a4b72cd3b08351c264a89260f24ec1754107924e2dcbd02445d2ac9ba3a28226c5b97d1264caea0fe2a2a38a3a4e26c5445451d1324857d083099474b712748d570910932d4948448a3a525047509b91d2dc9185ba5226c994e4d1))))
(br 116
(br 138
(k 9 17 0xaf19a9589112324e4f862a0624e4b4c7031ccf2b459828ccd2dc5d86698a0639228986291b156578508b8906256a8921272244cd15a46a6a12b42ca882765989f54c56a260e60ab32c44ccf0ab4ec914d443819e95a164d829e5da6a08712224d3527c8195e0658b32544fa6a939621352ce9a93713953c56a2626aa49310af0c521d2715310e9f89891326c9f05a8af4c49da562a253c2b4a884698a4d4af2622a64ac9b0bb13693966081242a79450ad28e554aca4e30446c89a6263a5228e18e9591b12b0b14d4818c72449489189898e26c95843a6a1364a52149c49c538b74ec31c4d8b713540c90a26256484538545352b42b50314716e5649d93514228cc73344dc4e89f92126e1429a93e579922ce18a9d8ac89f0ad18ab88648ad23698812262ae24c4559669a8418af0832dc2044f91b2525d833c952ac122628948ab304b34ac12a6282cc733043049b90214e2dc4da8a2ac2ac5799a9088d82a9590b319c9105699246d310814b42ac1f4893043052131d1d)
(br 142
(k 9 15 0xc513e1025489997223e16e0c14b4890c54cc26c7f59c50c4d93533cc71451ee4b433cc72cc1529a8c12f412e629450cf0c531d330cf1fc4982053322428a67af20f21721266290a182a684989b18a32642aaa182a2a5224614a57d452664ec22422d4f4dc214a2a527ba4214914f244b3a8a3044d4a91414cc12e1765c8b3854a9e57cab4cc4cca496955c5152913349d2b13b2660b755caf89359cb895f3149e9430730c51f4c151426c5149f14522c3bade1161e414e4598a28a60a522924d4a684d8bd1524acf70bd192ba83c93e0c527cc12e52142c176504314c12ce96896a6a28a1351e44088b42c4ac6294529a57c2054f12694894a7a2ac50c555294dd2141c2f4305450a2952304950952444f4244bb2922862445a5412624d98e2ca4f4638a55c44cc31cb48aaa66a09312e2262b282a5754f535031855a7a594afac61564194328e2c69483355f2ce51d334ac2ce4f44dc2953331459d2955444d4b16750c14ea185789594a9984189b11689828699ace4a4c788b24d5f4851b)
(k 9 18 0x514649130a2ae6aa94712727c1768d88997a2269a88d13d324a398e28a95863a4613959c2f493a3617a4e53547c13e9581b252a8a44c544b51824c4bd42c31c19e9caa659857d1b062a26a9863a9a5dc3654525e26a544a692f4c42253b05298a0abae6ac97213e4d53b0b9aa298a468181634d49f90e14910e4d4c746d2713f2363253112b04fa463253f0b54d413f3054520410a2c663859cc72b44da8a18e93a360f2214518c747c599720a2a7e083214bd1494b4545352e50705ea3649caf04e5512cc2cd4b0bd5148d82049f167166418ad4b447c514284a0936304448408b715a96ace15a59c99856a72a786c860a72b898e16a2b42b45a8c74e453d450b14b53544d290cd057ca50a524d451922bd410a517a5b4a88b948c4e42865da8a2bc9e8c94d43242bc9e8c94d44da621369484f5532562565582ec27d5525626a64a9e5c8102a79721726493605053f1ee5d8ab8a6ace9594a3242048125653d2926a534528a197a26a54972a289589594a1726499a14f48c48d4d14f4a4af85ca6613e51a4e858614c90c953c9e84f88b4acb8a7617a1eea095126628648c8326a26a9c89b93b0f757c3154f27c1264687f0af3145389b325030c913312929a24c4a433d534d54f2bc27c27c53cc91765dd350204bb53d2d2e41029493517a21617a46d4127e4d4a55150704690b26c9193529a294504529122f455c22c54a8214a9d81dca529e54d3508313694a7229a0c111a6289699e2aa44a5225217a2a48b14f11260a162a628a4d55f0895545049b95329a4d4c53dc2f4315450894a42d4b92e2a893e2523148586289f1452aa7b8cf2164a4530b914a14a6289b0c551423c4d99e28a28aa0850a6a498b98c55354f04d0c22dc770578cd554ba885a4a29a4a8a50af14a27cc5224c944d21)))
(br 138
(br 108
(k 9 17 0xf2a9864a6e51c9f83cd474ac171272a3959121204b113132428e68889902564648c74a42b29592912913b255211212042c49d8ad1828189d98e46ada1d617a3ad5315344c2f423d1315e9d85899a0a733447a8e12518e25698a8e18e494ac857a42192345315042a6958b310231d2926c136948b18cd4dc33498a8e2628d868a263fabe1762b4518c113f13f1824955927c564638ac8c75049514513f5645252915531cb303b959112a485696244c9e97a1550cd51d4127648c28ebfa52688a08ac97a5542bcc92462b2948c1a9e55d211652b295a4e1762828996624c2cc9b12318eb88a109529c4f93224e264870a70af5642bc5389d92e598598912641cc9f2f40af2f5592724689084da822f4579920f2484938c713e13e5789093609f2bd670af18e89a526283253128226224cb1058a62ac898892ab228a4a8c726c4c44d94624e90852468a4e31c1e693a7e4385145197a34428cc744c15a4a8a09a21926399a858624624af2420f3675135fc1a2c485599a2485658909f15f3cd211214c4711210c4a924c5531214dc6754512d31d57057a262926693d46c2f4524af28214e0a11ccaf54c588b30eb03895ea98cd0bd344ab048962328a9b320b32446698e2e619a5cc9e95646c638989a2262a0afa09f0bd4ac6492a17a29e988b1163504910eb235375d429c5782c5311940ea668504eb5d4ab066a82244c711315e226689314a4ad0508ea16d1d4ad03190e1dc3ac7f2c41d4579221d62425791a18e234cd4e535)
(br 104
(br 156
(k 8 12 0x226669264ec19a4c824caf2c52311b47424547066a824c426228c2c4cd51d5f05189b99a21d5f4741d6a8a523f84cada9495f2a64c444c9313712646d1d11b0b14c4668a7a8247494a8e4d83f88d9130fe4983c87515e3341d4932b46a9562265a91b18e2b41d4af24444c27ca307924cb10898ea0fe334b12853504d93115a518588a14d44889489b262136b689109b23c1d5352bc2622b44c89b946758959362447f32414f1f51d28a26a4a41f4991468984fa761122c446c7d09f2264f51d2625784d85183f9564c846c9924c9a8b1334b7)
(br 148
(k 7 12 0x26254c54d1318e4ac9f8a2ace4744ec588438b393624e51ac654c26e5195367c51a761469389b1273ac524a790e515830a893f4c49381fd2721ca29ee588c12a62bc478a994229253ca30b725c49a4214556c56cb79514ec60caf93b4dc192a88a296d4d4514af9362c65b84da6ea984ed6d26a16615a2045e90613a4ca8a102182b88934754f44d7f1350a4b06759451674740e25791d48507)
(k 9 19 0x2368e81aa49d1d17d2065bca9a764fd89224112b283c9aa2f56901fccd1222f5470af1365b82453b5f44f48d92705596e9d866a8e8e88d8bd1aa15e8e8b748c9911b11d19ac48bcaa62f29ba6a14611e2bc9113549c44c28caf0af1cc15e4d49bb2a758910a32164d8aa15a2764fa8a2368e88e8af2dcc90cd0489568e8559823125785b9aa28e2dcbd09f19a5883051d18917458b5232a12a8e8bd6642147289b57c4397b0c742ca88579828e927167226a288d8898b727a2aa85a460398e24992316e8f9276242cc1ca8e96e0e52dc568af33446c47551312be88d9331d644ca292610b2445b927236475235e49910b0624715448593249c9a8b21aa08fade4ecc499a07f4cc9123619aa293249c9aad21d64745e84e95e13e3026385e946146604b109393a5788eaaa2a844cad51427e5785193e4881fd1d0aa5b992a08568a9aca2a608146d694d44dd1d17a13d08544c54cb10b128c9b07913d1fc4eca33ac5e83988f2bc28c6a8f7244c94c409e8bd6251d04f5892aa8e8ea44935162027d531fcb116e13554caf0950fe28242a6e51463992908266bba4e5c4b295f2a61d615646d2707f544474519220991629399aa383183f95610e588588cb1e4474b30b12bc0552c449059a4e7b97a9a8608a991b4d44c9262ae2ae93a460871543ac9383acd51fcb113224e5e99218e1226a96f2a60ab49d6312753c5bc64a760792453142c32411e2acb15d44c8818b105d13264a821314ac939aa0cd2823245aa8ea98a3a1616a2cc6aa3a23642c9326d49)))
(br 100
(br 144
(k 7 13 0xa7a464ec4ed0b0730bb26c9d86083994e66824c730a127c4d95e0792ec478af3ad5309b14e2f44c4b70cd3054516e29c4d8af47423d7108ea6615e898eb504234a0a0654c0735d4550cd2052326a9b89f82848108929e1424294e26c428429424092b6757f0a89d68382f44fb3a578b68a115f225390af13e60a5213e12a7280eaa09124d89891d2ec1365da7e304c7)
(k 9 19 0x14527c5784f55113642d5313b31c29c2e24a97623631cb717a2bc354a99450913dc9f4ac11e51d531535649d91d39420c26e5192a12224ca10eb2dc4f4a71892ea5888d95e18e24c75853a362bcad0c715a6aa6a1421069a89b9462545887f13529c2046395a2e24da0617a31c26e1364e88f2c4b2858a6a31c28c988eb2f5750a314ec48508bd13211e274e515313226c9f2bc4c44751b0b7ab21686691d17a9b8ce90231c2ed4509b0812ec26c53a3613ea28a315e2f42ecc76245d0ac95e146938b10af3341fc42c9b4c5250438f727c6393114228c1d649c9f136589aa085a3a2bc4ac7f24408f32c9107f2ec2448318e938cd3054904e9262c42dca317628a27e5fd3713506d262ba9aa2bcbaa6a26a989335c49d853c9ba6ab389d8baa264c55313523a838b3a4a4f89d84aa6a13a57a9213226249c54d1315e3ac9f16e28cbd033841a7e568254ad2264f84389b46c2be1069a9d644c9393a27e2b4bd05693a5184e8449d626c5d55309b46cb71826385184795e1374749b0af4ec46c63a4e0b12449e8489462bd3105894624c6385889326c264af182669ca1361fc6789309b28c638c108eabe12628d5126a2360fe6399a5682b53523657a06a082c45088d15a9a93f11e15a3045d8a331c0da518354eb2764c4b114e304162398c154c1b4505372bca2815e498da29d1b0c131d030cd05389b3348f10e16e2ecc70518ae579ca9c81e4eb1592bc988ac898a5644cbd12b15147489ace0a11825e89590e26d490234af1cc2bca792b24e4385e9d69a8a984fa6a09f3ac7ba562a64d90215e9f8b382a64d93a898b3a364fc6098e0b12562564d90e0b153d132622a61ac4e91d26223caf39529))
(k 9 17 0x27c63a720eb2144a59d24a40866857a524689c9291d41e4565270eb4a49884955944cbd15116e08d4ec9b90b23c28c4795948c4dc4dd412049a849c8595f1a41a53b2720af4ec891692729a9561260b726c49a262ec102142559ca668598a895e19a4e4ab4ec3145d8cd3ad53054565282b48678578912f428e478f21961223ca36ba85e8cb0cf12224e42cbd1ca2e826a5e8398e23355314946c7962428e49d7314727e40c9b49424c47866902568599693544d42eceb0d52b24d87987933449081a8e28eaf8b72769ca6216e24c8987d03152126a0aa3ea264c49f04b1364385989b2562ec9892720415a44c872f44e48392118a26a4ac3a8bb2365e85d89d15f4acb33ac4ac5d84489b27c1124f98a5781fc9b0a79261ac5189b2bc9884397672a52588a48b1a560b729c598811571594cc9d92e26649a422520fea49320d5292ac84ba423c83c92a1211ca65849839a52598a7853d294ec9b93e2520f34a54f2dc4a430a9493ea8808d5649f1cc9181cc8d2cc13e399262425ba721592cc4c8930931e658a82898ac95316631c8188e90b29229e9487f05249347495abe3ea621ca2928ea4e1671275e440d1350440a822f4958a091d164354a08bd44c166a092a17a254890bd1125887905d17a4cab228e28e8e8589535645e8d50d5262254b395912753c49d3b0ab4754152416408d2cd7144ca48b14e49113912616249c55427c934852928211e2564ed5f23a49c4ec9489fa4e40cab13b54d5903888d0715049104a4bd1c4b508d11e126164ab26e13e23425cb317a62483a5290aa224217a2ae54c8d5448d8a8a5213e93a4626e039a424f8e54a4254b1314097224bd13224c1ec4193e254b72bc0799565248123a1dd2111d11d11a5581e5392b20f2a49620ab4cc9d8af23a26e2d83ba824c9ca24250503334c1))))
(br 142
(br 104
(k 9 15 0x2cc534355672be55d130af8b71dc4e45bace8d8a88529aaa785495e28a46c731792b24e44e54f2424c4ab08912112124c5d14b0aaa42448a58932d424d3d1ac24c578b7266978652e4608a916e1d42045e96a2e26a8578b30d52dc4689b0652a459c5489b2425a9268985a91315216a498518519362e4439ca11a1d464a423f828649a4216a51a0e948b883f832926b3814ab88934e459d2d2dc5645b8b90915c55109494625655a0e1562dc4cc7f4d493a3e2824d4910aa59c2e49a8f226a57a72272a8827c4987f152545392d42a45e5352a2968a884d8b92a2b395f0afa629b92915125aa2a421724849688b121252578ab41c524988354a908731c4f4ab0a52342a5454e414a4689e9529092d0ab0951aa48aa212e24c57a868189b92f163139525470b52c6a88b1ae6286b88a8943242b78578c712f2425584a92122c254b50af18f5448188b24d5f46ccf0c70950f34f46695631641826d3d4a455d2314928c264609991222a44f4e5062ccd2ac664c58519aa5caa229a17272a5209527cb8a629985a98d06b4c4135410a31aa62c13e5c8cf5bd511711023084ccab24c03ea9a89ace0993945a8a915a0d64f94621d29063d632de51d491495640b5544b915135463ace2a2b88558a51822e5410c70b728c4d8874a4894b40d63e853455a525a8c119a1560ea5a8c917a3982a4ab26c0ea5a88b1461924a89491a266558c49520fa6098e156528359591925c8548b907531d314850b)
(br 100
(k 9 16 0x12241d351822666694514533d3513518a225390915446083149ea6a5ea821829483e8b3889544c089484d87f2e49e8955044a537141266638a09514e4e5027d3328aa08c110b5452b093aa23dca2863848972728cd272a482aaa1a521524f8c51462dc4d83999e2053704989b2bc1cc9f08920454a528987289b0a51ca4f84d9025c87d1521caa1a5209f1529490a294514732ea10a204b931214529c4f9828584f50b0c208596e4d88593e2946091213e22c7f15f2ae5d98e9082e52126a2566a92918e394a4a621311692a42f22c69e95231d414d41aa54863a72122a295109e95231c57982a48548b995f5046689498211218294ad228628ab1a920a7595314ac51414e9c9820b73056909b4c458c939315244cc9104c96e21c5d89b18ea09ca29620e136638c0857a6695abe25e3dd7313714368cc7ade0872869e89e95e14e5292b0af12a18a529120810c644831d834f49b59d2146c19ea88908cf2bc0a7315515144ac5dcaf96746c46c931212044ac9f1467b840a8e4cc53c4c49094e11a578488a71ee1127293e26c4844898a5c87b8a0952302628c11366a84f92131d03)
(br 96
(k 9 18 0xc64188b08111a0b74a48912a05c85510a949121fc9f4848f82dc89025d4f2dc2bc5c93e172b984ba7a9098a0af2644b89f09131c48c3a97226217222529204e5121057a9e1025b8b31524f456a523549304493d22c5cd412dc22c94afa286a3a5615229c5052b1dc2bc2dc3f89717695b1e12b4f47b895a524e58502dd2b1ee5e8af916b885482bcb74ac950c531c31c9489496e2f458ca1a565456709329650c7d2243b8b1a561ee9885ca264f41632dd393342ad41055a82489ca0af1161dc5a81a4af2a49309348c5e82ec9314e4084993d2a2256409562be27a9b844c99943225670a593d286b3ae610695829ceb1dcb74851b14725647c15672a7a27224d691391564ac5eab228a15695aa227a47c564bb5242569ea5208309f2ed431434f446c9303aaa291a428382e4f72522b24a44aa8a4b4504a592b15a4f4c704199a25453ca18a59592e52920e1520d65c899a529593d3944a44490727a12227c448669024a4458954ac5eaa21560934a4f70b94b4a293d52429e548bd18e28e9693d2969885b82f49716a948548ac88116e24c7d2ac50ca58ab19a10241d4529c22c5598e11a16e4b8c714e5c8394628b50b71d4106a18f314341c812e49f4850b0468a915f2e46a83a9667b844c398499669c89715e1268d98a0bd46c27a8da86204a712131c4e454846aa20d6408a70d50ba2045394722429e0e2a8a6646c932ad03)
(k 9 16 0x4486054552418e9694550459c9794b2663dd2b0b89022f24d88da82728858638ab33c4f4af14b2be8d84a9ee4a43f8cb2ac33462b3a4dc1f462a5225a5d4c7145296112999752d22f231d5f46d0b18e18e5d8f21941fcab33c2d48123619646cf70870ca94b122e84b4c703c98e1f8c48ca156b9937137052abea094328a52d1b0b3863afa2aa5ba3653caca520873145d83149b42c26cf72048528a678bb18a1022ac99a5a1e4578c59ee0fa18a4393d1362bc3dc9708141d290811ee9b8a082ecbd18a4a5552ce51432d4b1752969ea3638a422662ae53cf70cf4dc19e4298e2be53d0b2529889104f4b394946c2ac8da8a23663857d1b4a5211aa9c859d4118e256548b50a94b413653cb728e3223dc5ed512045052b3942a4729452b2a48504c716625e2a25044b15151c52a061030d527d51176314244558a310ea0a6a11216e18aa8932294e54e40bd15267a06102a484d9ca103204cd12b12b4b463a160669226790b4d53107d2b22b22343143094aa68308491d42f4564c52462d23a8858f713533cacaea108534751522f54104484494aa68534211d4bc8d21ca2d52905154d2f4136a68d22359d1022aa2dc8111a25ca085ba526285eab22b22257504b50b204ac99a236236235751361ac988971514d4cf0c50a91465e8438c55cc4686692e16e2349b6747110b0e4c7294a8ab2314a8ab22b21c97a1ee3a852897236a087288913311219ebc90b2942f4f71a4266578f72a2be85cc8717a234224a514691850ce51ee1e6cfa5209b2621124ba161fc26c5998a2365385189b2367b96e07b08726cc507f0a31ac53896936858978a313646cab9ee18a5d9024281d49193533c16eb798a14a2761d4c52b27b846cb74a539484b9))))
(k 9 16 0x4e44e4f711f2e4534c527a2e60874e42c4b95b45b53d334172a2aee26a62c2a6534a5246bb89a972988989360a8ae217a7b8c548c5891e31c2ae91a725a42e691972a687b8a19275342bd531713144d99255c5c9ee4dc3dd6f29e3cc99ab257c11a91846ab232428c8114a27a534b14ec22c328c490217a8d86298e14634420d4f2e53544c38a6a5e8933048d0f6608932d42b25893d314af0712042bc534893242aac294f1f42c49b0c90652c4d114309b19d182a7aaa182a28aaa722729a856497534b911315629c4d8b146d2908709b2c43e8cd07d136648668969450c93343f1721a22e53567c528a69491624a433aac9293126886388514a6483e98210a28a949591824d4a69722a82d45e8b111e898ab0c71566685e8c7162438588b717a10a649352e46b0cd0c116216e5e9721624d85c94a1622f4479424b8a291f0aba56b694f0b917155c55c94b3aaa84ec5ca5a53c53d415fc44c4a545624226a289b15528a136be97231252a86094a9e56464b3a0c953d894d48142c3142c4a6972099881564b926e9a847d4f14d42ca50c926c27a528c11362f5450b114d14d2c50b14d32456464899a72535353350711b2261121135c4be83350b226ac9625042ac669071621f457a6a0a8ab28997a90846cbd2442265ea520c0ab218a898484c52a29a8cd20409093662851a0eac962162a484f84f93646c949070d21d541094a2626aa8969282252505451511ee4a4a0ab249ca497a0a341c8d8752264a53911b16240c3a8b99232f5312e42449c86684f85d956156488b120427d270911d54117a2728989c91a089226ac84088d51415a89a7647c9891b4a42c4949072bcc109e97119a8d893a824a4a889d858972544a0ab22a29091f12114e24451893936172a285c8a34ec28c5399a858998acaa281826d1b4c42a25784ccaf4a48f84d8b942c2e42424493d42ca313a08b2bc3b89f2c51332525))))))))))
(br 121
(br 136
(br 104
(br 91
(k 8 17 0x898f212a4d8a525230430557172252304528b90f2a58ac879159132608c9172ba8439292662947a8b912d5d4850ac89b14a9692943c30442a36226262608f514ab4813699896a1a3c8408ab21a4b4a58b126454d0f03c90f5e51b04ad331ac4ccb12365c99a0cd4dc86866a362269496a2ca22626c868f222660824d1d2d49d83f8559827a88d8ab16226a2649ba3e2e24990d3343d46690e08d47c678b129416227c608ea5ca7210a2543a89494a2664dc9ea3a0b92c494a7619e2aa58895a164a49e9361765644ed2919e2c45c9ea2b255c55d532962ea9b95f44d21)
(k 9 17 0x54c56d3b2464ac85816a4fa162ec4ecd34fc53cef12924229e96a1e2421de919562164e49aa3e0b546c276c3a42252156468b4849a42698908e226c2acef4fc276778bd8ef4fc99ade2968792e57c13b4851f10e216266604b492112121c5a9a69f84f5212524c50f0d31de8d89f8ce19a1ea4741365899aa990d099a1a6084c9212d28d88d93a04d9534cc3bd1b4c4909b23b87794f0a54ec4385999a96aee0870ee518b11822b65c867936026c508e6a988e8a34347705887d14621d131ea2b89d1725d82e5351de26c9709709f9351dc9d07754c868b915f13b4d4572cc0573652b14f42c4d51f09b2161fd3305705a8b942c874fcab55c1331fccd0cd16a2f8bb0a799a3e93b0cd34c24c589460b12ac5197226a2ca6993b16a4b82d4f514b2e4670b4833a7e9590f2720c119c9ca6246c969360ef47c2e5352464ac54d2d21d4707f13e12d33cb319209f284bb05d93e324950cd2e42c4969561b26082cc51962236364bb0d92144745c982153256558b33348d0899b21366686ca5a4e84f89085884849f2ecf50b507d2c460a3a294294b30b33347f01bb564ec8f1391133645da7a5bca392127e156998671532ec2426c93e0fe6786e4d845833c8d8fe2ed2113d1554c4d913a16266813a998d927cc11dd5f1211211e42e489852a426c827d7527436489ad20bd44c4c91d4b428c15c3f95666a6a09d2945e83f84d8ee27c5549711d2d4124a50972e4b10a11362624f976698588ba94b14b2e5310bb1621b20d912eaa9625c86c94aac896a7613947d1d3bd37))
(br 144
(br 122
(k 8 14 0x9f2525389314a2524096a2bc1a65a8948af27c204b733c558cd0cf16e598a99372ec34c34c9f0e25e823a4585a90250426c9f09f4d4cf11a14e23a504cf34c5644d4a88b733c564a72f427cbb2e42e438aa22343496927a524cd09519a24826d491845a82d53713e2a29fa522be26e61cadaa24f4292a89592f46b8f258807f1cd372ec8a827a9c92a27cb70792f45e4a49620692dc931590d3524810348792c48d84fa6e24c9b0a713e5c82dcbb2acc1)
(br 137
(k 7 13 0x648cf05558719e8f8b324c4d8a896242c4f88589b26a67a7e4b95f29a57c9a93d56cbf80ee5dabe26c57da754c64d3b30e52cb70ef27e0ef4ec2c4a09534fc24d353649482c4af8b54ed0b35c2c24ec9fa160b95449c8a8a5a27ead9760f1254528b510e5545c9b229a8f89c8789b23253d55c19eb695f09b25aa88af95709f11aa885555f2dd851854d44d433c46aa211a6cac216f234325410afade2bea88b72c44b5534f537)
(br 142
(k 7 13 0x2565397216a0a55bc4ad512e4cf0a484fa6652c2953b2e50b10f14957c525570795845255545452429c9ba6624c2b25c8b719a858bb2049e8368d757caba564b454c5ca765e42aa9595323648c9da9222a9c8388b6972998ab84aa920e65bc794f454c1029994a2d45bd3d0692544f5492aa9b9622562928a9331494f44344359727a2ed5f095a2a4f55515f16e26c2dd3d1622665d9554dcc1)
(k 9 17 0x13304399e27d3f2ae19e9b85b892a6e4d84cd252c426c26d372945057310d24a27e8a97525c5b8a72f62bea59736cc4dcab15355c29c26cb713e6084d8b72cc43a562562bc53853ac25e88f88f93325c20aa888291a26c9aa6e0a526e3b83b91e2bcc3abe09cab68f90e15e1562cca51532c45c951182ab88592b0cf09599e408752e42cc7710b26c42c4998213613692821c4b8b7204545374ac4fc9b8a52cc4949b9151dcb109b07f12e958b08ee2a29b9b2ac99a1e22be3c56f12b4a425c24d575844a4b70d312e4784b96f0c293e3285bac22c2ab8c3859aae23e51a565c83989297214924a5c8951823287716f24a2bcaba562523bc69a7a53827c92b0a0cf4d5614dc33c3247790b16a1b25e8459a62c24d4b929c1cc5a89f19e2f4970a716233cb70c916e2f4772945843282bd351de6485796a30e55c388a533c33cb70c3a7e1de29cb934c870af95316f2a6aba561262dd7326e26e9e8af83baa234c8f05999e2dc20493216b099a9d824d3f15b0ee0af972a8ac226ca48a8aae4f5331611b2a984fcb114e8d86c9850d91924d829c9b4a45e44d9621de3653d4dc24aaf93d42c2b6b084cd6113354ca4abe2c2b992b03bd5b19436485ac212522d2b5bc5847892b55c55d3d06994e1dead895b0e2a2ab877ade9ba760b114d42d2b26a266a989c8a996109b1a695a660d34cca4a162aa6093d57c27aafa4646c14aab9292a25cc55d5b2fe2aec3a76069abe9995325246c8582e55f2529daee0669362e4608608fe1163050b57c192779394ec8dade2aa182648b909f1364f4b10d32f5375b4d7))))
(br 119
(k 9 17 0x126304628488b513a588a38a9a3eab90b5d453c898609ae2264e8b913b2261622acd72d435d575444ec988a5151244544d70c144d6913515149444ca79314f444ca89312aa494b116f52c5355914b27a44cac89e85ea4a4acb56042c44949aa26b4847c8f13129e5585bcd74dc22c559720624daea6c85a8558d31725889584897227a2451d3144c4bb0b926e2ad1f25215321a4dc949922842aa589721492e4d30b923e5a8f216229c13e264c506d2c5290b14c44c4bb15527a2551f30412aa989e9554a4559371554c42c4b9365390952262266b8ac97a0c51cc5596a2bc499ae07d314bd08e90a5389d06296a699322962ae2a65ba261329e8bc96a1291765789b26e2ad59304314132a7a2655c958aba1651c4753728c44c27c6b91308713a10e9494a2264c9371026284a91310227c9b8ab30411e35d531022ac5bc29d3b29e52c9188f27e5784795744c13e6ba6e5e9b2968588605774f412aba85dd4f27e9ea6213725a9894a02b882b795b14e16a14e4887f2ad2d2545288f1362ee58cb892b29c294b53653d02bcbd3643144a9822445dca796a589ae0a7aee57a9609110252cd92e421c282a794b14f56cb702b9b22c4d72be8984884f44996a588b91131394f4c54751b04d4d925a1b29e9394c44c54f10e1164c45d8b513a2625a54f0aca769694a0b153ca584a5555644e5311394d4b90b50a9a7aa892d4750f11b11b2524d4b725655c5842c54f0d62c21b2a791f21c21c53cb14ac9a8ad855a9e5197212b29e1b4564812925c93617a46c4e8ab1362cc5b8d309b0ab058936a9ab24142ad3d304256a985b8589b28d95e16e2b24ac3597a29e5897298828cbd0790ab28cb90a7a6248c9c96218a1325ea7a27a5642363b8ab1722ae4b97a48a3a2be2ea2465c929306a39570a497529e51cb912a958828934fc2ac6ca7a0ab58c9f84a8ab10e26c5a4b753d1b35d15)
(br 134
(k 9 18 0x948c12e655c19a8085bd0153c2546699e2b294a560c544c4ac6b0c1414176ad95319e988505013348ea6e252a3853c23d3705b98a216668cf44c226ab9ae0c615c2f4d751c9915308996ea789ba6226e51867977216668668c524644c85aae256a394229e26e8984c90b3343144a84984089913a5b99a28e85aae2262bd4b1512d4c14b418a29e95aa242c35c8ea6e25435d2d14715ea5829e9189ca5a6284ca16899e20b531423a3345da9ea9a7227295889a6a16953d412622565bd4b2dc4b8a593129c4b57702cc6d4045947f2b60fea88629222a2414a714f2ec4148999e2262568e96a9b83344e50535c2d54f1055a54746c32460860a3a2ee6984d92b064982988aba3a52c2644b4a5ad22eaa48c91530c14753953c9506b8a78774749560c10b23a0c94c45a8c526c52416e3ca561dcd75d4951723585949597226c5286b95e0b91e49ca3a1aeb18baa62518698bd0b4a0224c2dd391a616e6493629413e9c8a7957304af414126c086314216e4d8af05b9362847906325c24c8f03c8630d65b8931560be528324b726c478972542565c85c88f544c092d04c96e3156914f5248115f0f230430457caf1615dd690b715e9c8274c1324a48648a50bb9325b86b8af3054f0b71829b8ee66a6609b1592aea7896a623c8d70bd0cf2625784f8ab1266b85aab252c95026d315a435d510d74e5050c51661022665c8629322d4cf0cf3242a280956069a669885453335cac92628e2624ba166685946b98a1264d84dcc50c535d5113518a25d5b03baae27cbb16933c55d0b44d3f)
(br 149
(k 9 17 0xa306796231453ccd5a42c4629b21372045954f15351c55ab212e3d45c93621ca799e1572e4af1ae216564ab4fc4b42e94f52c1fc96839951244334988af1626c8a586799aa78b714b5a51b1471b253c29ccf18a17260851a7614e578d73c413b2c4948d60fe8081fd5f27e53cc50d713d2dc3f9290b90b92dcb11713656f16f05190e16255b0e34c4ecab96e8f8989571ea262a58b12761723149bab25382e5371371725b85c8a555ccf4e44dc4542e4d935c2e457ab218a1726c8830ee4dd4f0b7099a6e4a4c115e29e5c86b9463c86b90e26e21d3f1152d23c4a493908a96ea786ba7e4b454c33c62a9e29ea4aea2da57ca8a6e14f65c9f8a702951d2ca9993925a4ed37292ac96229e21d4b27c33c468a51371821365c8304b92dc4688d8c14f47918a122182274f513b294628628b72e42741fc7726c26c972c45cc6c9460ae0fe5b8b885b8d21fccf12e47ccd2cc2be9b8469b227447418d3d1ea5b49906307d57c458c62aa969360c64693f2c435c53a162d21822c4d727a26e4f5392dc2bd4b0a99362be26d370b742d5904d8b746c578b51152044ec13258a3a7889d931274cf0d91572769f89daaa13955426d3f35c2aaaca3a2724b46c86ca6e2041166b91d46ca53142bc46c9911b2946086796627e10e5290b2ac46c46cc111b4e4b733428c558518ab27e668a70d729435c2ad5315f46c13a4d8d71565ba622729d9924a83c85b8d345455c4b5372c4538d909127e2945c98a1b21627891b0b14b42d2524ac96228d156442dc14a788ab95e2e42dc3595651846c7910b5246287a91a236c495913136414e7886d0971e49982bc5315135c910532166c9725882dccf0b729c468a6935364364b10af1ae6285591d1e28592aba814699a9e266578af93f544a3a961b21322be4dc9f8e66b84ecd91e455c544f50a735c5793f5245b4989921a64dc474c516e2ad594f4bd)
(br 154
(k 9 15 0x8993a27e55a026c93f2ad1554c3246c93a9e9370870b1a3e1b29b83356351c2d53f4f51b13d1ae788578c515e528c954c5b85b9871132aaaf8d727e8d82dcd73c419e5d8c90f12dd371dc264488d91944ec4e8a317635c30e5daa61769b854c9d25a4e49b86b9e25b8454c926e55a9e11b1769c9ea27e53cc51720b753d4b14f35c53a7625a25a4a8cba969b88a93f4141ae4154f4cc29658d3727218aa7a2614652c0b935d7516e99899a0a4fc8993757c2e50f27c27a2bc5c89ba26474c509514e44c474b726e6783b896a6e4e45b89733455c334aba9e44c4baf615726e204d919a26e5589917626e678ba11d4dc2bca70cd25cb505c98a44c9f89d9131729b85c8a515e6c93e598325a52922e44dd75236122474648649ae2364c853d5b2e5150790488f28a8a89920af4549b932b48a7851aea52c9e9493c415e26e519329682bd491ae44cb504fc9e91b244a5a6226242ca5053aa62a6528f10a54dd3b08a9465c83b8ba92e4b51310514746c4f53325a44cd7364bd)
(k 9 17 0x9b95111b1fc2525c8f515b2345d88989c915236488f51fc2dc2dd1547c2345c8f513d2dd5110f082a6e5d91b16e4d9820b721ead87f0a796e8f896a6e26e2d55133456c9493705299a968a795747c33496896a3a0ee9d85c94e878a89390b74b51311f13d29d1b31426eb1847551262608cd07aaa2a788e83c8933345d91a2a226e468c621e46c9b09c9724ec8e90513746c24ccd315490ac8f22a257ab23b8b71e45649515144cbb15929c52d0b0f13141a6988712c42dc4f4b4955147564b121631442ca888998a9693222a1ea53cb10f144cb910b1761312bd1507329cc913b22a46c929372b20f253cb91ae44c42c2bcc510b1ae8994f4b4989b221627a105244928f54cd5111b182b4860a1e2aa2ec48c5bd3b57c4f49291d2628589d9250bda7a91aa20971cc6b9a68a85c85ca9e7888e8af10b35cb5524bd08d0589370af24cc50aba263d48d15c24426e6693b31427662aae18a19e3354f2762ae898f5544771570a8a9e4e45aa6e4d86c95109b4dc6705caa22d4970bb2260cf0b956489aa21b25d8e21726b8828788d70d757c4c5372a2998afa2621c9b13109992e1ea9bab22ea6b94b0bb4145a89495b21cd30f12eaa4a6654cd72522e44ec872c435c9d933414a5853d23276ac8254d74dc1944b53744cc527c27aa78f51592e40eeaba26125364d7113115126364d718104f8fa6c84084c8e62ac9113b0b153c89972a885c8913d48d089966294254ab9491922c46b8b92bc5d8789371ae2665c93e628bb8564a113e2d4f514a1769b83ca620792c44c9ae1625c9a65e84f898b2e22a2f54f0872262265eac21569e89b42d3f)))))))
(br 128
(br 144
(br 100
(k 8 14 0x4fc26c3baa61b24ac4c4a2aae5255f1574d49d84aca708d4dc43857a2615e9d8559ae45855ca5344cd1ae57c9f89f88f44c28d2708f4ecab83b95e1572b4858d10a74ac5d42b53f1822bc7712b153256ab93722c733445088d24e1165152b0a72b45b8478731dc57c6b9270a34ecac92a15a414a49292aa548bad384589d85da8a10e9f84d845976a98e621649d290af92a8d893857d2727e1b4d72ac2b657ca88e63b8938a53441b25284589b0c633436a0a2143b91523c89097aa60e60e65394a0e66691315e2a623c978a935c35c5724e15e9488996e08b49c6889f92a2a6544a72ad7b0a71812dcb98b99ae0af1dc2a4d752426c2bc548ee9f850ca12be9b8a69892162da294534baa62152a2a5e14a3045b860976a984c4b719a2bd5955d0d)
(k 9 19 0x4dc4796221c2a44e4b10c15242c42554953433c60a0a3b8828829566c88294d2845152911d0b13342aa5895e12b49c3f89b1a2558668d10d12ac870aba2a2d55311f55423eaaa6e534789621823a8ab0b51429482cca14143905099e0cd5544549b0cd534b10b12ac24e89a521490d2588b514933c334ab474474871755908e9272ec5684a8a91765786888999e474b5068a4e55a6a1a63344587703b93b474589290874fd770549773351f0cf18227e4ec5154d0c15645899a2524d458a2632e8e92e23a56458abe0b09822d40733052f2664d8874744bc6095e47ca71492b22668683aafa0bb43457a0a21ab089f90d234474f126a2c557082a1a4a44a4af26a2a4558b135c9306251326a4681e2ab84b579514a91126642ae4493b6242ae9993b5a51d08ea7611d55d4549c0348a74ec1f4a9a5a5488912d1854ed6947450a6e0cd16a07755c579828e8a1564266ab92711d13e9b91b0654ed0513b13b4144ec0ba34a3a7894d0aaa6e4b55315527a54d1b2c44b49389d90a2b6508af28a9489b87890e2762c49b95933421d2915b15b4ecaf0871623355347cb712d2525b8a909496e3f845926688691420fe28c35c8b10a448969562b422c4f95e0ca3c829a5b8ca23c398f12c425a948688af2dc155592d4166c494d0b3564d904592723c9b84493f1943984fd4d2ac474474a91b2968598ab1334fc5bab20ca58423ca90a94343995e2722a49b91d07757c47cb746ccd05f2b22be53898aae20a4d53708744c939762262a69795b12d0508ee2bc5b4cd4fd7718157c57c5794e3024b8959132dc0eea693f17714529d530b72a6aca3e21a1e2ac9350cd1cc2cc4585baea4b5450f12561cc5150d4755706ca0a2b22b282aae47c96929096a868e839a6a9b81cd3f25a252578579164d4548b70b72cd3b33ca5))
(br 134
(k 9 19 0x8e852845877256334335312dd1b2524544fc4c4b722a0a94753313151c226ac8c916e4cc1d45b88d132959350a289d4acb1825a7e5285a5330b7514529594747755c2e64fd3113907712e35d3f23a52d2f0b7182545331134549485b897a7e4e44ba3603ba5e52ca3a3626255d3f2a20bba9e8d94b2ae544a1a3a1e29a889a2a4a56524c4e40772da9ca26979331394d4959290cd0cf0772ec6483b96e8992b0b71e25286a8851392a2829150f1294949369894215225e648b50c91262b28aa6211b324cd09347494a9213525299898a5631e16e95a3a1574c49493544c25450c2654b474ac8a099a11d2ae9993f41426c5293523a46c5ba26af8952953146c6493911b414a095922a20a9a86ba5250c4cd3f11d55c12a264ac96e3352b13525289a9e23619e32424cc128614a6293f0c93356913f1524d48daea0c5294499350a352cf10628cd35c9a8a74e52f2bc2dc2c2a99290cd62419ac4a5e26eb894a1460b71ad292642dc5a86b94a16a35c2653744c1549795e9a83152919a0b535d3551c5dc6b8899572dca38cd5052d)
(br 104
(k 9 15 0xa38d916e24e52825c930b151c51c9394a2e25b99a11616e4a89aa0a14a28aa0843a0a20a10eba84c8a55653549c24ea2882a825349108712726a52a7628e20a5588292628e5148d14a1594aca096e66a3e2761329681dc42a7a27eaa92d0d508714a78a6a93816a938b73c416a52a5a94a160788a9a6e4a4b70cd1223c4a5021ca94b53516cac896a922b212b2dd3305ba66528528b1132968a894949c2dc3c4a30874bc2d5594d51f04b579294968ca3c44b49baa646cb70a992f29653d2d664c484bc990cd2a6999275643c493af62b2a48528599220ca54a6a3b8a893329e1e28f8608b3266ab89a8bcaae96896a365249347461c4a455cafa8a4e48d96e2a229537139236be8a2ab214d14a4b84bcb355c47d5926e176938ab85894a96a7e0b313e9f91f25217693af615724ea28a316e6489e94114147c24c8f93b2a246d1d137276948ab8a194a23e2d2ab96e96ae225a25a25a59a6e25c4a4b705a90e9c89693728a365274d513)
(br 149
(k 8 14 0x4c44c54d0af4b49d843859a5e565451451391454b56528228a4e96f2a6668b68a529c5b95f4c42954f10e16e5b8b3294588a3a9228a548a2992668a795e8d88f8b70cd12d46c9ea8e5f44fd592be4ec2ac6aa6a938b28a3a6209554d5926a1229d89a95e0ab3244699a8a849caba7a24e9f9351274b42ae9ea8a1715142952d3345342952705a8c6a29352ae14a968b71271e426c558c94fc951410b14b425a55aca14a9a9292a50b13f13f4bca789a90b49c9b88a96e4f84c893a7626e12a1e259aae2aea4845a3e32e55c4a95eac8548ab1662d5350c514e27c46c2c4f133c4ecb31563542a4b5294095514651451374f51b12d28c2365496216912e9b91b33430454956156ac9292dd1d)
(k 9 15 0x4cd0b11f4b48288f9921925049494749c28e948cd045a5a588aa99219a5150546c2363b85a51b276514ab9268e81aa89a6216e4ed1d25225a9789892f46c2dc5445d13122abd8b547c16e56452a264753717325a1aa24e9da2a47c24c1dd270932d51b524b31272b215f49d1520a25a49d0b0b326e42c89aa62dc9f09ca2663ccd27623e529575dc2349725218a9b8979370c547c94ab21762765051f49c29449c98a5a4e4a289129449d8f0d725a49a262762b293a5228214f4c49dab217693a2a4f9471920f1504a291b066a3ea388d86688b27696a2625a8f91b5942ec55a72528ab96d13124e1275151b05da8a8fa8264846d454a44a428a66a8e4dc51c898af46c46c9b945252528a292949c5144a4939361369885795a55c3b992829529f8c92722ad27364514f125a5d85d86a9b278a3e3b94a44cc503489311a264f1156578264f108f9e22ad27226274b70bb15e2dc4e86b99217655a2a15e244354f14741264c8af0af364b50528b70a12d45da4e1763145b84a5392a24b4a144c24e4884c9e28e85653b22616e6b86a83c96e2ed2745425a629b24f86ba665149f93924e2852f14512f3c50b26652a3e42c474a32dc628528ab96e938c95d4474314f152c5145152741442c42c8720a94849c5b8cf1922ed4512725a9483149f19e2dd3744ca905aa6e18a44d2725e4a426449cf11228e849d13252474af139099354244578a62b51f2cd35)))))
(br 130
(br 108
(k 9 17 0x59aa251c94a362668a9390ab15e2cc4f49d92945453d33272a484cc94a2a4f8ac91b1ea494a7a72236a29292762bd4917a0cd1292bc8da929995249c1261925149b2825485488d92613e4595e19e27c5049c89f26cb10932466086092a11e136648939825584884f90a14aa284f9ea10a898a1945454bb12f15947c9b89ba460949764f8488bb162408629322ac5651f49c5849c94a24c24c4f92e59889857a82494a293b023c9154413eb09412cc504af49c22c49cab35c49ca52f53f09f8558b346ca08599372a29489985da7e8f9ea1669d8565413342048d9292828988f8bb13e13255a4e688508c904f94a0953d427d27284bb19a0af13a4f8a714a6285286795e3144e46299a149514bb0bb19aa095226e26e29462a4e26e678cd1275044b96626e2bc58427d5149c44c7314a2820eea888a94e1c4d72f42ec9184dcb344c13e5da4e2be528cd2ea13b127544912ea294bd3453504992e2761cca713b1f45dc53ab215e439370d12c20fe26e8d88da3e4ecaba8a0d14ed590c917a2ee4dca1885aaea2853abe458bb93b1369f8af2942a43b84d855a9a4e4b111b27e12ea889baee5985486512e2244d839aae1dc5995e6683184f95108b29c9a97a13e5083b96228c25e4993626a5585e89b26a5784d8bd09b2042bd351451dc2c47f07742cc909b1162243b8af334d7022ccd126588a51561492c4a905399e2a4b309726e294549a20a724c4d8284388e626c9f09b2acc1042a6646c4d51f1574fc57ca88bba862ee5484f9364d5372ecf51431594a40bb13ea28f511240aaa28a478ac8608bd204544948fa50d611252ae558b08a884d982af8a19572beb68b30c11511e4b0aee4fd3749d21)
(br 104
(k 9 18 0x8f2a44ca3e093265510b3176a493b112126a3855a7a10e44c2cca513694828a9495148c988cd5447a8e50915ec9d8a495733415666ad21ea2a2224cd514438a547c8685882248fa8a9b887054a6215a26d5155d134fc4a48ea961650c90c4ae69fabe62c8eaa22625142a428c99504564a895628a2cc5d9aa8f85853f0a94c49aa1613d4dcb10ac82dd653951f1ea5445942653f214508c14a5270a4854a624a52313642c156988d30ab5649a83b96e2827a84c4910b13345baa21625294947c26e5142dd7b2a6ac8bb88fa624dd990a919a19a2dd5128a56579066a6e2a6ab8a909b2765ba821ca94a3a25228c394bb26a3545594549d330bd09147c475490b13345253314919eb08a291d16e1022dc8e899304324488b744c22458a4e14916e9999aa88264a504ca8a7a951182284a4a528d82ad5706696e28a23422cb73d43d8733048917a1ea2b25b9261125285b90e24e64a3e2662ae2dcf50c916e4d82249f1362ac5b91d1929b88e90e1565849b91f49cbb0850a521c2f8528e61762cc5b9ea07355c7a936678a08cd11d2dc2ee23c774c49d8b0a4e85825d1b16e55c9d9270a919255864aa61921ea549494dcb10528934ec9389b08747c2ac528389620da474b70a1584f54a521)
(br 100
(k 9 16 0x54a261132367282ed131ae9f8ef11b4349302a51324d6524e08d99a72889a6a3bc3bcd715727a595270ada26869421de584a98559ca46c29d0d2bc1de478539aa9d88a855aae15e2464988d96247c8a99a19a4e48a9ae29e4946b93615614257ab215635d450a908f2bd3b5242ac4549d27e2464cc53cb28339562bd3f06b2742b5352a414e22a5daa60a12ec4984795e0d655a7e0a953d492f4176b090b23e4cc4fc609512729e8938a4a4a4d94f3bc29e2dd3714e29e5149d14f2ac2ad3d13614ea985588f4544e4b2ac27289f8998af13333c4999a26660853d3327e26ce502ed1356c99a7286a6208f0af2b44d8a12925484e93315ea890d11f0d74fc8698213f21a29e7795e594a28a7a769c91503e8a61042bcb094e10e32a564af11f294a493b2242ca938932924d9ca9482c4578811dcb084a4a726ea28b08b094a2a2514771f42b4578e6252438b98a293755c5cd1f13f252584af49c49c4dd8128a22ab989b8989372669795924eab8859152664a54926c1cc9b139284568a88ee5bc2dd5b2c44484bca315e2ad1f08108126c458a916e678518ab1272dd0b0ab28a54d1533428a539290a32041ccaf0a30a90d22527795e478b09372dd3b0538c22ac4d8a2a2a13b286858ea5bc42d511810af4eca4a5225211e9d885a4e2864fd1522424c558518c12041cc9b12a1dcb135d21)
(br 96
(k 9 16 0x9721a1693324090d68424c334ab12735c7aa8e15627e26ca908a9374fc9f0c5127454b309f19a44c4d89991524e579de11d2ace55642a42bc89a1a5647796e0af4fc9d8a993e14f2bc53c329365149b9ca24651448d3b22a77818a5bae651c0ee9992f55d0d0b33d5390d727e1ca435650e524c4cca103da4e4fc2244d8a727ebd89f96654c454565233bc54453939434af13f1ca8fa5226e2b25e89e90b1135645644a8549668f939024ca12f4564b34542a5294fc26c26d272bd2927e584565530a9334a284da6e11526c81040ab224e559227285893b1562522ad8f1132f41229ea3e2522c45595e28e63c9b3bc2ca48d3309b15e9494527286a620a15445444cc890932c45649ca2aab85b899aae1269889894e56454d152522c293894a3e578398934ec26c47c578b313649855d3f24e4dcab08b15724c2249b13b18cb733442c2a64dc98962bc84ed0b5a49c840a2a12308b2045b8ad9269da526b83984dc892b2a888112f24c0e62aa54ca727c5e8448a92d25889f9269988d8499592049b9531592ac2dcb10892a51f3d521)
(k 9 17 0x9c8890f52f45788a9ae1ae5b84d8f503f9666687a97a2dc4c48d95e6783f8f507a8ee4d87a96e2bc9397615e1452ec8596e32e678538b70af1ea49cbb0ac97a1a652a3e0a52f50b05b88f24c8599a23a5248f852a8a6791206996e8f847caf13329cbd098a662367a9452b621c8e97614a3344d99e15a26d0b184a9136294438529ea5d8a499e276628a394550419e4b93314e5049395e14a728579411ea9c85787d2dc33c9b85ba4e4ed210cf0b31761ae5ba421ae8a84398a50a5218a4c89115314f524a38e509f915524524d512418f28eb4aa639413699915524790335530cd5253317d1aa4949397526e9f823e66a6e7295215248c51d3f1de2924fd3714754c2ace54e41814e44cd3b24e0da57a9e54cad9472aa50d1515247cef04f8814554913913a0a915eb48da152999154fc49c9d9ca948678678ad0cf26c498b74c433c9895e4ec4a49b9ae11f4a4ab8ab49c2d2678810cf48c5b8a93d424c7a8d72465e82057b18948c49c525374e45451b1430d222c7303d49b2045bc8f1512924e53711f1374751b224cd484b1)))))
(br 134
(br 104
(k 8 14 0x548ba5299e274266649761794bc9104daca4b50b12f4a5310cf11b11b5449304989096eaba660ee4850b0990cf5644897a4a51d0cf0a29334bc5194b5941e4358a355c5645649490a909720814b44b824c7715b2dc4f84daca4dcbb16527424c5b8ac97a4d453c2dd5747413296a522524eaa227c4d8a5284b28bd0bd25c204528971514b48512612d2ca9b8a91dc4845450f29e14a96896a6e4a44b5652dccf12d12d5048e89fa5e4a49a93142d130498754cc2dc499021514b423a5ba664c85b94a274cd)
(br 100
(k 9 17 0x1151ae44cac85b8a71132ec54a4219e2dc5385ba2a22a44c5b89b2665da621475044a4d711b2662364cc8aabe1ae9f89fa8e28e22a5b8d753d31099a462824c5151392628983b89990b2248a93f4855711b28216e8988a9571132dd3111535c90ae649842cab09b93911e19cbb16e89855c9b8a716e9c9720e51d42ec9d07716e8a82b8518bb5cd471571155f4a6a6616e8585c889915394548c10ab26e33ccd0c116e3baca06b244a74c413a5c89b0c144d29284484a9913296226a0abe28c4ad5908aa264ac59466a661333351b53c4a489931484b709318a2828a8a7a526b8242998c535caca7e1ae4cd2f15f1462be9088d9314bca7131256454455131415642628a80ee97ab689a7206d0ee8a89594127e4bcad93133c3bc98a6690aae5784953114a1590af28d3117235c28c5ba268a8a098222a26289a8a2262946b8c11152bc2bc5c8a323454a425e83b828d4f25e4e49097212215625e5da8e4dc2445d8ee29e5c8a74c44c49788a88aab2ba8a308aa629089795e4d8978952b2484454915142a433caf1462ac1dc57926668548a3077254485730a3252a78a7885aaa18a9f9294bc4a485a9607f454cd35d49)
(br 120
(k 8 13 0x23a18a4ccd70a5a6210b52d1d14b14f48ca091d2bc1d448cc50530ee4acaf03a99e8eab21353149991d22a6b92a0314b953c5297a25629e6295e10b2f499a3a0c52944c89896e474474b935ca30910bd27262a9e5e95725aa285494652842d2b11226c529720ad9571dd4f12e09533c2a49c94a9895e19e2ec2bd5718221e2caa28b0a665ea3a1723045dc2949f0a5514c535d2f0a50b915e5e85e85eab2504294bc889514cf15709595e2f56f4744745ca6608d2e5151ae90824cbd0c142c25c4985b92f42c25a8a85ba4660aae09b2dc5e8a525e5d85ea6e2865042dd570a54b42dd3925e17a5944da6e6284089c89fa2a2e454a824745289935d13)
(k 9 15 0x28a44c2948e84748912a5789b9366786794e04995e8e82bd1d33c2bca51312ec35cbd4cc5046689f92d29422c5e8d308b57d1d42c2664fd311215244dc16ab094135d2d1132424fc25d2f2bd290b888aab28982429ba264c52918d0cf44ca5077334a112215e14f2b25791d2dc4542dc2dccf2bc6b89794e9a8a7a9215128547079294204cf26c858294cf11553c7909d13326c9794613aa588593305197a3551513a25e454a299e9589b8b744c19e2848133435c1165b88992f21e4b99e22a4bc4aca351c4e84d976b9a6210a2dc216408bb29226657a3a102a682bc33c539732dd1d1d4085474cf29a468564a12942dc4b8b79452b267855ccf544ad82252b4cc1e495a2a2b2224a71572861ad732f52112113f26622aa489f851a92a89212140a353d8108a93926c4dd2105b8a36054f56425ca7a2622aa494216e16e0ea5191353cac92114b4fc29d2f2bd292e45944bc5d8ada266a84bc5daca5e91513a2ae2921263ba3a4bd57132998499aa25e4b54722a9c824d1d2622e45782354d17a898cd544314408315230d7262be90b4bc35c9792615e4541522ed2355c4b85da6e8985584b9aea38a2915246ab93909b53c9ba2613944d1d06b2e4b70a923a23a9993922aab8549134b4b296e2a25785789b12d2aa5b93226645424c9913a5599aa0824cd713306ba724fd2f2bc35d130899ae5b4a794705b89344c9b12f2bc2263ea9696824d2f12335c5baca948a2835d3315742c55c2351544c2e4bb5042044dd134a4126ab82dd572ec52449a160935249ba528e8b484acd742c2ec6ba9226212a8ea661ae8a88e8652a4bd484c1))))
(br 138
(br 144
(br 100
(k 7 11 0x2e45585c95e1ae39853aa60cd54c4d9451533041369f9564a84388f2a64a4214b918c23c4ac49d3f262558334ab11ea98958a307526cb939454c5389b11a24c26c8f1dc2ac3b8730668d74c4ad0a726c1cc215292841363997254ca14d4a9a6213654c7717224ea48525410ab54d7313f25257d2b5ec4ac56856a4e15a9f87748c1fc304a716e1b4494609760aa394a322481)
(k 9 15 0x2761aea08f50398ea5786b8730d74a4931610a292e54c89204948af504b71571764fc9495613e13e126ac84f961524a98b08f52765b9021664ac2eca72ac94a3a0e62045b8d09235243c8398a70810fa5b9270ab2bd592f417a2262f55958434c408b72fa19a9aaa62b2558b891a1ea3bc938c105b9ae43c4fd3b040a924ed270d313f2bcf527c59a52508334ab054d3533c8d05a85a99a9a9020b510a1e481564126a28409566085d8b513b0b0a7e554d7304878a185849f304aaa4e948ab829d4535c938398ac88f27ea19272bc5642bd272acbd3642bc284d313533c284bb0b327e5a8898af05049a8ea24e9d95e6c9692925e9e2060a822dc9f0a72cc1de558a988e9275649f0a110a5b84d49f2342469395716e39459959504750ab16639449c3642708d1821c86096e4fa5211d27c4a4ab03c88d2b24f89f84fa4e94a460c127c7783c9292ccb70871ca2cc27e6c89f92e2ec2ecaf27d351a44ec9386b8874fc2b22847a93e5249da8619a146928851a613e608ad0e52a2304ab5042867a93b0f50f25b84b90a8e8524a1a5267827c54ca15842dcad23e9a9022aa48c9884f89750ca480d64496e09f2dc518972b54109709750c8104b8d628d7d097040a8625d612e628c3ea6a0f212e5092514615e1e44b93e23c1025b8e22140c65389292e34c89564bd2e444c578d72825642764b99a14e30e4784388ea861f4524d92045a4b70f512b136abaa234c4d93f2045b9a70a723c22426cf55dd5954c57c9f9572a62ae1ae9fa661124fd2b15947c4fd272ac1b2564af11226c1426c95944c34cd7089474f11552a211355c2dc478af57c5bd1f27e0b355d2324ea089882bcb7554a189d9025251d06d24a448792462ae9c9ca1c41ecb30891f42dc9f05527e1b4698792041c49397aac97209daa2b793912b5b41eaaca861232b226cc1524b4850c5bade5dc7a8bba4eaa9530b6a7e5647a8b72ee43d5b4a4b1))
(br 100
(k 8 16 0x1464e96e2725d8ab02c48126c26c6b8e62745b8a31569584d4ab1362ed3f0ab09d2dc4e4bb5042843b855aea11e5782dcd715613f2ad2711b08f1311cd5315657a7a15e51828d592825c8479270a32dc3b857aa68997a1722ae558ab95e2dc5388305ba9e1ec55a8e2dc938a39734f49482ac914c428c4197244d7b14724e448760812dc538cd10e25489936093956bd89b2662bc2bc43aae9f85b8891362f45c85c9760fe2b25d88f49c538c6139131594cd27a1752ad4906054914e51c939561532ad310a3205591654a52b0cd1dce5)
(br 108
(k 9 15 0x4c4730af236668a315619a5a8538af31420449c8d2ec28c54c78ab220455a562a633cb10af0a70b949c1329393b0b943c875649493953c53c9d9021363046293218a29e5ca6a42d7d49cb10f22342b4b0858a9e94b220b92c5750ac9e25d4478ab2553f0a79725189482c5275645d53506b97251a564f85788f1533345584685198a30430499023caf264cd5045647515a234ba9720872e4ab0a3314204cd0af2653515918218228cb92269483191b18219aa988d976176204ab04d89f3052912313e204b92c4ef07789b2c424c55a6a09f4d4a0840a764b833c9aaae314992520ef2c49494e13e1025645249ea46588558a49592c5410ac93e9a8565890c15044a4b126a4ca4e59825cb31532c446c47a4e24e54c9f1271625582ad4724e0ee58a9e0aa58ca30a9a7aa28598a34ec4d4a983bc988ee2a6538584f1156938661412624a8989412c4b08479463a8a992749428c4b83994e49d3b2bc2c4524ac9de54c2c52b0b34fc2c4810a31ac12eac8a30a351c408f22b60f2aca6a5c84d51b09aa829e89ea921e414f5249f8775049584ed495c45f5312c4d7091a7e27ea0823cef564b885789f92e9a867aa60ae2a65149f8ee25d570afa6a4fcd744cbd)
(br 120
(k 8 15 0xa118a9aab209b3042bccf2645d46098926aa488e91229e2b6ba85ca9229e9d84ec9395e29e43843972ac8be9292c493049a26918a08a4962438899232549a853c870d314f31435a4e1624bab2122564244b126abaa7e14f27eac8b12265dc5baa614924629e949624d425a4ecb9885a7e938af94eaca564f84c86a8991740d24aa3a4a45c849c9b06d2e4b1026553172ab8c524e2dd1308d1324f53504d9aa2e4a32cc3042ae28cb7136a782c45b9362bc48a4e4c42ec9e89496227a1325896e8e82c5591464d4b908d2520892525796224e5049b1252e4c5047458aae608589721625d92944ce50950d62c40e25784a927244358244af28c0e2ab92744c0ba488938c516e898898af189244ba92a34849d13125591131131f456439851a4e12c3482d8a72bc7715a2d24f4ac961244990938858c51764a92215e518564af2c5490a3027d5b28c410a62265689f8d64ac53ca38aca562b4b12e4bd)
(br 96
(k 8 16 0x15328e8d8ab0ef1562e5590b32361ca53d530499ca31859a922363b89f47454c8e8b728e514ac92a1ae2cc779473542bc33449cb12cca389509712e1dc4aab2205570bd12a204b728ea984c8a98b72f49cae213354c8993e0af166ac85788fa4e35c7a96213e3582464893e2f44b8968a8a46aba260ee49ccd4fc5244f455a4e1ae2b2a491f2c42649c893ab22dd131131592f54508d9622cc5b99a0a4a36998918ab244af11f19a5c9de0b25244c8264ab3342648117219a358ac9492c4244953954117519a0813944f93f17a0d25881a41f4812c42445897a3341649509f44d531135842c44d824d5744c4f84da926aab212612a5384a8b155c5b9474e44748d947029c8123aac84ccabab25e8aca8e1025baa63c88e8d50e51e466972988a4827d2739459849d3f12d1562bc4087d172728172265491423c8af3bc2f62c450a4e4ac9d8af2cd5913b44d29)
(k 9 14 0x2dccd16551ca48248cd24aacaa614f5a4525412a68d97d0ef2926a82ad5714e51c5ba721ea1ae18a62b1e6ba9e49caf28e1ae409de1ae48ca384d94f1eaac8815240d32dc2e24f94935d4f28e2cd2b0bb12727c5644b96a2cd3f09393b31449caf0872dc21cbb1ea72a520795645585d4912d26a87a947126565492f443c918918538a32269a9661664acb70b326aa494709a9ae9f88f82c4af29c156acaae26aa488fa8e1360872bca32dc135354588820ab5652b15926ca13bc544508585351423a9411470bb0a1136a390e27c28c4d96e23c564a72c4e50ac839a5629c5697a2b26a85651d02f0a62b4bd1e453c4749da561027293f19552451c53cbd16627c72aea05797a2454f0810532452b08126c2f4e5564b104196e16e408ab0b29421592cc5b15e5899a1021354fcb99ae49c35cad13624e26d592ae1de4d4b744d310939de1de5b9471023944f8509310b32043584fc3690e27e1e48127c56c598ad93e4ac409460519ea409caac89f8e50b31de1594949d9ca204b28d213e4ac599420b71caa79271594fcaf1ea5883bcb71ae2c69385baa6395134a4b9))))))
(br 120
(br 133
(k 9 15 0x5653b04fca547c2e52f0b90b951d2b12f17225e4ac9e97a4886a936988ac93b4b4a6a562924b45b9a22ae594e514912d4ad451451454b458a7e10e0912f53116ea08914bc5284892a0ee438528b73144b4284b916e518b50d517a55a6a0b116aac8bd16e4d53d49c47ca9896a8625a9d855d2d4bc4c5450bd5049e92704d8ab90e5d8974fd130d11362d429a5d93b24e2b25b849cd94d4a51620b114a534bb44c27e06926a988ee44c939b2524bd038a8a1a43a89386cab21d45b8528d2a6814a459555347296216ea08538b72f41b2348650ac9b268a6a5ca42021cb734425ce544c5394507289ea7e4849b02a4c55643541d4d10ab204b521c2d45b4d14d45ec5949b2dd2704d9829885149d8c3aa64d4871ca34427c548e511334447c8b2dc3447285198a2dc5552149c2c52b045a3e49ca72952913d1531514ac394a92424d427a26cb715a68aae0b7152484958e555c58b0207755c9094324c304498cf1530b91ac5296e13e518970d31a233c470d119e3ba7612714a5b8bb2a62ae588abaee5bd2d05aa6a2244d4a9102256304549162ae54c0a6438a50fe24c3596e4ac2e25b852aa63b9a20872dc5949314a72a3e16212244c529691624c8589652a428c15651a6a26a90852a262c4b92f51d)
(k 9 17 0x8f8a50772f42cd2d0772a55710e35c1b23f91f0bd1025da6e2ae116314bd0fe2a4b724e96862966544a294d13150436421cbb0aba5aad83148747ca90af1669e862a7218a4f827cc50a52ec59a4a9f84e85985296e1662dd7b47c5c4d90b28951528e8bd1373542dc6a9374a49f97612d47c4b48f8a111a1424f8bd2ec4e8969b2a99a2040a825651f08d17a17a8f9762aa1764b55911a12d2c54108d0af50c9397a6c88f89b97649d294840a534493a3e1264dc5e9762c42ecb904d9622b24f8ab97613e4085d92902baae5789b24cc112309f4a44a48108724c5e925314e51b25943654725a1255d4a5a9216552d351494bc2c46a8bd4f4294598b29ca4d52949c908689290bb3945953f25e09696ec495f2a2a9a26147226294b2935494b913d2420b1494a08494b125ea49351334b4908b72a44845b9650d94d49535c2a62d2365354f42ca365351354f4919532542ec5789317229447c3553d24427a4897a1763f84a85d8ba97a9a84a94a6ca5e176364a98b744c27a2a624d5b4d4408adb122eea6a429885d82c533137484a8a5a26657d811211764b4a8ae615e18272aca27a0b94dc528b729e67848976266548b12f45549e8afa6649a3a8d84bd3114723e5444bcb92964f418a9391f0a5365254d4b8858897a62a493904ecd10689ca315135c447d27072a26bd8a5853d4b2941a252ab24f5350429ca3649b029c6093e2cd2752529052cac94aa289b94d28a0a54a44d96e4f4ab93944c5c894a6aa986885b8a8aa61a2304a947c0d1294cf4ec4f48513d153564538b12f44982f4a7a6610eb284a8a32a28f8264912d29ea6a27a2f49985288929c2c4b92520b347cd13951d08d94d26a26a9e9b256c46c9da3e1724d446c9d94a1168e99e0d144c9d9274a42945e8891622e4e54850f))
(br 122
(br 135
(k 8 13 0x5ba72544b313930414e2f49e88d9262ecc115126224e9688d1326ca921590812cc564b919a6c9491764f8990b933c668668d92cc5ba722f414529cb9262274a94d42f45648d8811266096128a274e50b892f4c405bb3a354b14b55112f28e54d3912d52415325a6791f4e433d490b72b22055147425e6c84f9761aa27c4b9661aa264a30e52942eca90cf2f42369c93d2a25b8678b91764ea6a6889b8afa76112204494a508b2dd531521372c55325a6c85888b1a66789b853a4aa889da3eac85491a1514dc19ea8a762b25146253b2aa8f8448a9ae29e867867ab29797a08d2a2508679721022545c88d14a6c849a7a2f2364a94d41c446c9e937304688a91720b10792e56f0b1544cf47521)
(k 9 16 0x1669c8e517a2525484953f13719e334598b94d4d9072a724fc6c98225a19e24c4d4d91769c88f9351b226a9389aa72a08a98418bb2be9a8bd18b2c5511412a21aa9ca7a054a3e4f44f4b74e4a589aaa28e8969531352869396f15147ca590e26c5995316ec38a285d8fe2f610e9ab0e5c45b8514b754d4f0874bc54c2ec5bae21329aa6e25d293443643642b2a895b27a58aae1b24ec4d5412ae4b85c8bb27a5b92913508d4a4a0953040a8a1a2948ad9725cc9d96e05c9532dd4155d1f13b0409592462baae4a56f05d8419725b93d1b20ee2dcb157c2d2448b923e15a5d88fade2d29e857cb13641762dcd14a416f27d4309f57ca884d9021769a8b733d37058a8226a8f89eabe3644f52316d2c294a4e9086a84c9334d425e9a89d1765c8998bb17aa48b49332c42249c9493042921514ac68927152969622949c8344b305988b0ce558af2e4254bb4d4d9072a7a27a524d105d9a22c55147447c9195329a20429c5da3a29454c5454916e27e1fc4895214f2dc49ad2588594594a90d1544b13643342ccd117a2dc508a94d5310b09ca2846c85c89a92b2dc24c50a5e24e5d9132a435429c589722dcb31271760a3a925a5272c4a5855a5e1622cc970b344c474a991311a112a58a992b2d25896e68a520b12245484f49791224c54c5dc6b93716ea89622aa162a88bb57d710a915f5c5230c497a5285e5331792a45145095347c2f5511a214e5c93d0ab0932342ac8112d294d94d41e4a48b912b2aa9993716f4f51d06992e27e1a68faee1a6538d71532dd294851b))
(br 142
(br 104
(k 9 16 0x55c58c3b95314f276c385b85ba524982dd451aa176a985caa2ab8aba6e9c8a8849a5247c2dc2d55115347c870b70b1545574b433c58855c7317a9e896a529084f4b102a4cf1dc2ac2dc9b2ed2d14926649849a5229e52c9e8cf149177544770774b5730b716f0975445a99e1212e5332f51b05291233c54ca49621292c42c5330b733c26c398872ec14a5885299e2cc9985456f08b33c9996e9d8b61624e4a483c8e5182245510bb5940f2b29491525149095133c2a296a663b8678aca420795644c8b9112a88409625e96e5b91624439a522ec488731fc2dc870ef16e5185d85c96ec7851898aa2524810a30a92ed350b72a2564cf08b096a524e4a319e528a28d526e4a42dd5325c33c2347f0772445183b8f619c1fc972cd1f43c0ef22c2e4bd1572a22f50f15147c4d85592924cb70ce1212925450f21c2b258487055aae47ca996e10e6a88fa520ab2525b8a529219d6f4b458c2dd2d12d0b747d5113125aa585e4a4a5aab81acb74cc1369489313b21c55a4225a47c675dc256292b0a5a0a54a51f09f2f41ac5853b13e2f4b905d90e28c4d9aa9384d89693e13512a968e519a408a905889b544d50bca5a394b71dd0b)
(br 96
(k 8 14 0x1629692927251447c4b4a7a529786299a0b7126948949620b125ea497612952455c49a729e88794947cb311b11b2cc9508582e50f4a4a89235249f08daa64cc204a48b7504bd133282262a883345c96e1453348142c91885a922aeac88d92f4a52b11f2662ae559451692b29b8988a0a7a8d95110b23e4c44c9720f2a48ac90f1a549226214524b90b74ec8f814ea596e156979131f429c9793d12e498af4a43344989ba2626c5ca72728399511562a28d84f55711b2dc939372ec2048d8ab24c4f427a4da1e538408850a70a75652d1372dc2a244a76276524930851369384995e948b795f4cc5649d855826c9f2048517a17a49cb71434b4256584811722664acab55c4a4ab853a8a2ac9342d21)
(k 9 16 0x9716e17a2d4204448d65b89b514224ab19e8585591b1fc05e92d35d0b1a6a291b24c16e1025aa162bc8d94e14a34c678af2365d8ab84da362ac9d8af4cc2dc579491260fa35c5194f2924ad4b176439021ca1762c25a4a298a40a5e0bb11f21ce51de236958a31c429ea5a820a798a778439ca2dd130690b534c5d89699e524428a58aaa5e498af4842e216ea9a5a1129092b12b47c2054915eaca520a7a3643d2910f42c8fa620da2a431453c9315e7283950f0ef4e51f0a79caa888f88fa72598136458d315e2ece50e52a52d043a7a25a4d88915e5a8be9512b22b296a924ac4e44e48d8a991b334a89de4b454c948af92d46ce50a925a394bd11b21615146c9b52419a8d95114f4b453ce52ae95a6216e21e35d2917616a4a457cab94a678678a716e4a56f022ccf1a69d9494dc136859510e512654457ade6682a2b992625e2a29895527a524af15126652d2d15f4dd1b1692b22924997a15e35c669569096223e21e26cef2a61ca8d8585854ec8f8af3945948f9522661ca9d9de276a2a5211b19a3948f9574c52b0e54d4544515295244cc7291b5042a4598998a99669d844d3b3bc4d44494f47c4d5490aba26294e54e414a9481125b8ab55c2be1124291613550c9594a4595155cd71a6858bb08b06906922c48c5290a2cd3b33c15a6792b2c214e998958a515514a4482a4815849a94342cbd0972ae4ec53ae6102214215595245543951312f33c5d8c7a664a4af484b9)))
(k 8 16 0x26a2c50f08f99a1625ea36062936a4858a3e2bd2908f92946d410b12529c810b2ac46cbb49c66931524b989793d47c5245193143c2253b12744c49caf3244f4324a6a3e1762c4b90b316e2da5899a2a630e49cab8a8a6e5888f8fe1922f49aa7a1922c44682ba6e27c324872ec23e4b840aae49a2614d4c5331132e51f13b2944d889a5a52457889b025dc2e5452b249d290c10448a51269da522522766692714a15153492972588898204b11926689494a26a534b947d0f052a8a14a2ac304649364a5270812269d89489396228449cb721c15664855ab21024499a0a6aae324a10d316e24e4f8c914e9d85b8948fa8f81acc95242765389713e2dca69352f4b942d21)))))))))
(br 130
(br 103
(br 132
(br 144
(k 8 14 0x13f0529b211249457952315710a89662f4628919529b8c68c694250953246948949265c43485b88713624c812821361a494834a8a2bc439520a7a36a092314f20615e334934bc4a51f27e2469b8a9224ad03c93e2a426c498a92b4564a293f294544a0897a9a4c447d456340ee5487f1362dc2bd230b724ca12ec5d4a2840d4f5042a2818a92da978246aba6e24d610aba6e688225615251d08123e2c28d8a79812ae4c4978c089b2a29b91f05793656aa62a25148f93140c0ee528b718a21653c4dcc516e508ba95210e1262dd4f15e1ccad48cc9)
(br 129
(k 8 16 0x3249312514e2945589e9661a22951d048926569390559225791a1222846489d12e11e5e85e8b327c538408648891cc4385e9225680e255922274af54413e91aea9884c5652269795904faeaa494159ca0897ada4fc2bc2b5754c4325652b228ea4a3e23e9e8638ab4e42be9c9652822f25956d2924f51b17128227a689494742be9c94b27e2be9e931494a909792223a4f4448a22a26482952f51c5c4649471169f89e93f1ac1534fd2523a27e918c727c46c6a8c74e4c518d0913543548911e17a2b444a8a14f4f412e48a5e122539390bd51c514a946c2f4244b3204d3)
(br 104
(k 8 16 0x47c89ae6544b69612b60c9122a289f53c5151d0a796944cc9a5217947c89a9a978898598912269794724624685a622261b2c08a89663029185b95147c26d11091ac6aba6e22246c2b2599474dc24d1f09f1529186a88154485a920b88c94bcac947514889150d51594dd1d1374f44bc4bd4526e12f15aa2a2651d2959c2b4598710ab0872ec5991a25e4dc9b1232be46c979572a425e91854a622ca5852927c4f417a3e8a94c50b089a5e2629190b5bc2f4354ba95228824464a8a2261268f92315e9888fa7ac4aa61562a644c8d040aa259859857a2625e8d93622626c26cbb0e21366494724c252524a7965234544a49475b5230abaca4f4a4859545122c495215623ea9898a2a4bc2ec5248b48c26d1342d3f)
(k 9 16 0x4dc2529bac6166a789c93744c859470e61b43d54527c116bd854a8a6485495a15228a2d8a12ec23e8592f5a427cd908907b1aa3b8235512b423e5d88e0ae5085491e4885783688f9224b8a790e2363b88d91f23cd31670f74bc4bd230545251dd77091af647c488d94dc4dc2451f29cb30a90a51923990b55c2269c850862a8e9194d14723e23e91a8a23615294a82147604b09414f409c8b64f9423025d4bd1b255c8fa6e2be28a55caf95226c47c91a8e9898ea985448d13627a354afa7291891a5e2728e82ed4546c27a48a4a122ab9521426683dc9b0bb2a4a393a0792444e4489526282355f13114f4dc9293d0b347ca913724a4d85089c9666290b31c51c2453709128e97848ca891b4dc21cb8a5ed2849431d2327c508b890b0f20f2a392226e47aea07d1122cc9147442c91862a6e8a898a8a12342c508931a62cc58ca29522bcbb2f5490898af234528899360ee648ad0910ad1452355117b28423450ada13e244d92cc2ec48d4915a8585649192224c54c89857a462464984e8af1265993e55cc50c50c554ca38a39760ee23c5384898a9184f8c60772442446a91a324a392613127c55c5291e25c538ad42c067314a89222846c9665e851c47c2452328e4a48d192b682529b9360e691abe14948c5251f252858528a71232844d8489666298e505651924c48f9491452924946453d244628a48a127457848aae334226979231b146c314bda7249448d571b42fe9494723e48cc49250d54e4ab8b617a54c52523226292204b306b2acc72a53f))))
(br 102
(k 9 17 0xc5166508b29c8909621562bc2a423c529662c84596216229c54a8e6c84948193926aa483f8a89022265c4b1a6a0ca54840936598524a70ab4d49c9410ab2942b29a89b2cc48c5251b0771369c8a0a4a5498e0a73141a4266a78f62ee9b9410a74bc1a6c2a7259858cb32c5110929522928890318e2229ca624884d4d311246c9f8a1044ad2588908c74e4ad0a91811622148194948454c7909b962524890ab2451d04995e2dc5145153f14923c5145152109328ea4a362a6559520ee4c44546ca6e4e447d4913927e9783b95312f3dc5b8888b74dd1b0a512f364a48932b22dd212cc1cc9b91d1494c446c57d5322a4fd390b313f2a5210a916e8998e0c49530d29c942474285210b34bc2ac5290a14a4486c9210c6a729791d055c5d62531069514a095286a0208b2ac1fc8f14e2bc5b82188b0e624c3193611624c7706c81dc8f2849288d8ab2c44e8815245249ca622368084586915e2052106c89323c494771162044c49d1569f95208b2842747711e29c4c4b714a2021368e93504bd891754913f5641dd2512505d1a436a420e2485392a424c4d91286822c22c712bc29c9307110246c4e95a15a29ca89568183d824a6c9364e51b0d24848992323e4783d90e5484e9161365082a49b29440c4284594229c5850b1252364e490899a7e0aa399365584d96e136214439012421ccad31cc9)
(br 122
(k 8 16 0x2d2489492523123c8475291163688508b164a12920da3482b4499423c8214ad20427c5584d942448508285770ab951565534dc54c69a3e1a22b5330a148cbb4844e84a82cc5d923484a1079245110d526a26a15e16622d2911e2ad2109fa4244cc7135244a14e41e454c5449a8f2525211120bb4848e89f121176474484ad1e52912258831cab12524614a4d539136598488d124257891a8e09a9664896213a1254fc9992f1254d45252309d4a4b10998e648c948909230734ccab13a578484ab31c0914cd250af9ee918909394bcb327c15950c9fa6e51c26a929475448991f13548c10a90aae27e534a893509b49533047d33252484a15146344fc55163515392ecd9)
(br 142
(k 9 18 0x98a1a2c4638a99493a432420659a06558bd564c491b0b3524d1544b483154912a9c815681a725888d834a8a8088f862a927492219216617a648a49d240c86a8a4284984583c94a0389169c86d0a52063c9491cc52415ea794320652a3611a55859a520ee5b96221429426c498f215126c850732240ee29c4d94a1b44a88522c54ca190307f2364a52f15148c870c508926c568a50da1364295e6484586493609326c818bd1e41929b82555750c1c551159133224949232dcaf03f9122bc6494a68a4224615a2c50125209b254484bd09517aa4854d1b31c52498848aa214ea1a06648093244b316e628ad16274810e3695a1d4a4825cad1e425c588fa0e2192c494925424650d89244d145447c4041623251b4e46a92910aa48bd0b35d45241a4a0a7263880898a7286880941292688435311a2818998495332ae51c9791320e47c4e54554c14f4a531272868a09711624051b14114725e808b126215f46c98885325490438a52c5035a424c5149ca922fa564458c921432c0f74cd4f40c4d87b88b1560ee4daae528388791122063f85990a0f23dca48d308946c9b12c2828d9390710935252921c4e4a485b8da2922ea1b53909f1c45e8368d20ba5289511a8681b4711415d4650246bca72368368e2224a48921371940caa4a520928690121422449845a4640c1ed332acaf484a9)
(br 137
(k 9 18 0x11b10151453d394d412f46d352a42b25486ca72324364bd0d944423654a029f84d55311f25ea28d51434a4d107b02a52f3249340c236c190310315a4044fa5e14547c4f9033448688192f54c47c24c6ca5e2164d880aa69f92e133166274d90b32442d29493f2a44fd4b0499761269f88f966a28688d9093325031410d14a48f93f4542f48a8949522c47484092215e6c91113f40497141064965202978d511f42d3f0a9aa29289a84faa626aa29412868a8a7a524388184393e2cc2a43648943421d291363553913f16f2b654426ab9a7e2fa15264aca13a8885456940d2f14547c2c22753528a26aa08a9a728a81a2a2a8228a7484ea22564435394cc7759c152a29331311e4266a2ace1434a49996117323ea291b4d4202a2a1a09492f2a50d4e4b70a99362f6252c489f4e413ec1a664d49184cd0b42ca9915284514bd22226642cd9133216cd8548c617618ccd8d617a39888a4622213a26cd90a923c399669f8c085486c96642d3f5bc53c9485653327e4dace11a2ec11a5992214a5b8a291b22a438970b31cc35a3e6385c533222274166324911335653f101085324324911353a5451012865488896721a4d418c59a7e26a9785da46136a99b20c1a9e5450d0c097b27c6caa6222246c09654fd3917d08d16227c584e94d4949391291b24e4b2aa61363069a84daa6648689352dc1667494313f4e52345537)
(br 77
(k 8 14 0x284b9a36344ab88d8d90d109f0932cd150771374fca9a3657a9e4944e42d2214a913a9f9490b354431c688a2952858488a10e920432549056a5227e154c91432445d47934454c5f4a3a7e6384e5372cd1517507917352463a2a4bc4cc1dd7b11531cb488a9229f89d445310d91294c44051b2a22622625488894a9c94543424a4fc859334c416d54cb0a6e5344cd0b0b0a3642c40537515810c3aa6c78a98a9a6653454d0112610b2ec6495315aa2aae29a30254d811a498a6664849ada1266c95e2625b55714a3021666ca8a262a4a9e2662cd114842bc455310a19534dc50d0b4844852504dc9f272908a4921149324488951a212aa88a9272989454cd59)
(br 87
(k 8 15 0x22a1922664dca1a2a434711a60d11924053515a34d211232665b84f8b112213e6493a12350c698b74e4242494ab1431669b9390aca428689ba464a4a90910ab13327481a4647c122a4864a068d90d25211b4449891f13a43494854d1f25e2362369f9074a44c50d2a5691291522b4329521524491113725258ae221d331eca10be1a2a88b316ebf8ac8791d45490322c4f89490e112398ab0b72144999223634d014844445e8950791d24f827d112c42844895a29227cd12020f613a8187307124cc90c90c93443a4952ad150711330b34dca198d4844852f0bd48c1cc55a2a0711f421c3e94224c449922421421c4aca6a142468ea25e50c46c934044cc1c51115347c2ad1508d1528d9226c8a993f25e22a4bcab13f4dc1526346ca524c50d09f09f1923988089f08b32427ca943454c27cb34dc54c819560e656a42166126206648a53dca18c794341c2a4d308b2dd1b4e54f)
(k 9 17 0x9f1766c9532ae24c20285a8634c15a3252127e53d2126a27a9f89093955cd90bd2c22729a9d224268a4612648cb9a5e19225e6c890a722729e94140c0bb48468a464d5070ada722c69e94f1d29989b93f28219680933081a42978a1a722750d09aa7226a2e24fc9c935504d905e8d94fc365353a454c2150d4041b29ca06046a02202348d115a2025489a992c0a428d834d210874fc46c7493920e14256a9e59c2f53d4a448428e2ed411a23a446d212a42ecb70b72b417674849a8e4842356315a9a83487132426a598b70691121dd211351cd0113f42c3a4d347c4fc4fc8f95240c4a45fca1a8a99892894a8a3083a464a8aba881a722ea222435391e40ee16e9c90115a5083484e5371e4b10ad0791dcc90c93444e453d0117627ca94841252a4c91453a45893a11623e1928182c5234d426a919a2a884f5232a223e748a4a0224650cd151440ca4a7217547c99a16173103272648589523b96115a9285989a8b315126aa9a6e1a299850a1640c2f449a868a85ed3520634d1124531))))))))
(br 91
(br 134
(k 9 20 0x28a3349892913a2523445044cd3104da668e8c60c6668224d734c919820c13ac6884c8eb23680952312504548992b22461ee728bb34444c9084ca668082a45da621122a52110b19a26cd11230eb29c334c530412760d2f060a3a3ac29498a4e99a022a20c150498a664e5131dd570c912f12f10a979471994cc648979474e4c14749b2462861369781ec64a361553dd2f53c13699a8e2669199a10b33425e4d94717353ca1a3a29e13614e3bccd14159c53c3e8ee8ea6629e91aae0c918242d2128e4a4919ae2be15f2ae609451520ea324cd4cc9486685cc9b30454a72898909011012a468929604182a28a78d104da3a94a662669191b0cd44c6baca0a399a5481364f94f0ee44d7313946cab982242919d6498649292a2127324485290b9a4e9c8909311caac840539192225450c1272899360851ca808d1252528a895911b4e44043049f484485293aca10d10bb48424249c484d340446c930a329650cf7246af8ab95108915213e2e23d992202a08990468a61ac338808ee13e499822e2126609a2afa660a09512868e93130424ca90afa66729210934e424664b029481274dd652aea186292948c50d1b0a90a8a424048902a51d225410d12644849899209e0531ec4d93e2a292a529982ce3d86b156325333dd7709f0b0a424e49a84f8a3126aaa022744849c9761694cd410c9141304c514f4c417ca79ee14f24ca08aa9ee146b792909ca5289849a96112698a688ea9653c4e4a7ace5053363c03ea3a72a524c5650bda421920c7aaab4a425e5332822429886283d94a47498a72093076a79eeaba5e5784a44a4855a4a883c8509764740f72668e8a28eb2ec892a41e4c91ae908998d70999d6908998d74c43dc27d3312a1dc9895e2522bc5506b912a29825e814709b1e464a629995130435c8084d498a66649593340a7264cd14220225e669829c8498d72b2142758cd48511)
(br 119
(k 9 19 0x4a448cc090b2f448d7310b226ab89190b4ec1266692347c0b32869793b3ac56d1321647d4b13717324ca1929053a3a11d28aa1a529d89789da528986391314730497a221aa156538304b1444444c50a71594452904a56f6153b48d39092a76136898af19a22611f225452b242c918668a9474d10c71511d63e8429362bc6699213a4744d85484d93a1d660a8a18a1425d98e748284b114e2744988ea16142a393b15f2f663d1317148c4f468a3e98824a5785797ab48b4b020eb274578d15442e22a4af2a25149da7210a294474af3942bcac93117a514c10af26d294cc48c5049899a4949c8559454742bc475510af4e452852a8a26d293dc4c45895909ba229c86046a89353ca1851850a4688a522244c86692926244ca28d713326cc108923a6242ac47491ac24c899ad218f2bd292221362be57a62688ab8c71113ac4dcaf13615e609d28a88884f97151c58c6315e1465e8bd966112a195707b902102b3858459b1e304a189ca8a949312221562cd2517f306b49813262cca5a5258c1162cc49a52252629635bca88ab9eec2a760a7aa252ca19452e65e87712528459d3b09d55c274538bb28e4f5114bc58c9794b05d8a32f44ea860ab614948c72c659d3b42c2ce9783b8729a22244bcbb28c25e49ae628a9d87b9668f842d2f1430cca5e9e93a45445485a6211555c5e93b5143251f18325e47c2ce8591123ea594318319f59cbf95f4ed290aba1653cc744d091572222249d88a8888b33144ed431814cc5717647c1a24991f5145cc24d5713b4dc126a2a3e44435c6494215a19244911109192314a1077305612041acc082bcd115115e5885290a1266b88e95215e584c90eb2725146b98218259a760ca26c688c91828889b9232664bc514aca7226e28c59ac21aea19421468fa520d14ec24d0b12f32442c53d3b25e56d231294dc24cbb0931668f829d23304ab1331332ec8a91f31d21)
(br 114
(br 144
(k 7 14 0x26c7930414a26c584d71e4a113b31c50893156ac852ad226c579a22625882ecd709b3044989b95e1829d8a78a7a6e26c9d8490f258a7212f23e304af11f60433a58829cb1614b0852a022b4408c14ec5ea5212642c15668aa2075294cea528480824f8a72f4588950872842be498af9424d83e99a07d4a4558a12bcc9)
(br 143
(k 7 12 0x27a27a3452926e8489187d0b34a434448d290d10bb48c874249aa8a53cbd13a2844cc4e992142689354c45144a4639454249aa761669381fd292124cc4c494a462f45d84e8978d14a453d1b34c274404c72525194a131404514408a293a2828d95254434c28a6892628c9907d32451c9d9312824bc8da1266851884a4613134c284c92740fa1da5222caf)
(k 9 18 0x34c50cbd10a948a312627a0eea085e94f26e49c9d86895e1fc4ea5215e4dc938a12ec50c24c2b53b53c4bc9395714231d3d42d0913b0d119a53c5949493693a6603e9269795f28e5c49da621822ae344648bd4c42ac9cab2614294e913d17b4e45ec9ca6e515511431ae1ae9ca5228a1a29490b42415e35cc11a227264898ab2272a88e9151216848b28af27294ae21324c4648b9a7210e7489ca529aa4624e35c3248092628e8488513d2825e84385da1235c4d8934a51b0c721631e9991b26e2364dc772462b24c48512324c63ca109ba125649894f2b651c48ca12161428db0221229e8d93710926e4e5230428c631c918d349c49ca09391393353309b95f5eca194f28e0c70854a49b15e99a62b285ed3709b9391dcac89884da4e53cc74cc498b3a860ee4246395948d5713109998eb396f0a34dc2b42bcd11ae9489ba7a2462829b96918e0fa999390c11a22b459a52c2a768a8608b115f2b255d431575844f4bd055a7a5784cd571dc1823a86107742c3f84d89490224655899a364984d962a789982f56109f2bd2914155c9ca6e2521c4c13a4931523444a4b118e55d4f14314324d6112f4c446cb08a7aae3b8498b14f426c29cbd4dc24c30826d292c424ca915657ae20a1a52608949920ee48d570775cc4bc57d4f286252a38aba1648c931370d14a44ccb11ee578408a70c91434a460ac250414c748e21dc9e84cca715e35d311665eaf629e2e68d840824cd119424d1b50cb184d82ac9b29e2bc9313d1ac252608c92145e93b4cc0cc14a9e8f6102498ee0d124c588a7a764f4b359d1d)))
(br 144
(br 99
(k 6 15 0x3acab91117a305330514bb57d292761828a86098a47c2aaab85d5574cc8f93b42c2b646cbb1774048fae61332ec630809162163c89da3e4248a83c9762126294623e404b3)
(br 85
(k 7 14 0x15e4a4ab9124dc404405514ec18d151ee2a25d845a3e30668cb38a7ae60b0b1ea78a7ace9d89796756c56c8aaae11a4bd1f24c11f22ca32ce8588e8930c914f3447585499a2785e85eaa224c888c69988e88ea122844a5011012a44ed392cc2ae14e35d5b5ec56537053976458b311553d23)
(br 141
(k 8 14 0x9b9330a69514cd4f05e8f718c508af2e6a1847d4f34c2ec2cd11136284a188e8a14cc1a63b95e27250c871368e9113020f6578ad859a9e758b98bb514252a0a124985d86989b4a43184d91d50c4a4b31432c4f557c53c53d6705e8668f626d4f4cc5149c8d760c53c202b3926b9849844a125d824d111335cc6311d1ea1ea23ab9a721ea56856a3e404b31511554a454459a3e1aead9a697853d5112f0f52cc17c931110af4cc7713722d5508b50c2ec3d8b356d23)
(k 9 19 0x20424c18424cce9124093b42c2ae194bb54409b3049d8a5224648d11427b8408c947c112564814542a5010b98f523e608bd14a4049c8c91a2176508ae1a215f2ec2f4ab8c549c30428a5d9924252f27614a28427c8e99210a3d4c13dc0c155d27454810324324bd4744ecc10c93141766294240a16b084f88089f23e4486887711d1ae27c890c6bc84483189f565330458f20f26882bcbb27c44a460cd1832bc689462ec28c7b0bd18c2f5430af222919920f2284b30aa9123248fa1214f4449183b88b55c28c459123d5391510a52a2444bb0888cd544b10c10a1325150a347c544334c1246999021460892f627ca32224ec4ec6304fa76a1af213e598ad8a9266222a8a462ae3045d5111ea9c8ca9b8126a79420fa2c435ca114c1f42c4d710a2944cc1b52f0528499824fa76214af161031a3a608a5143324bd0a32848f9121625985884497a7a8428aaa1214a8e84984293e1124595e1162c28e89f3d4d1057d3924613e1ae369514ecb11523122b45a59d344428a297a11d344589ea1668f81e4b144410a5e85e9124443cac213b27ca28d73046504fa464490b1f46ba762144ecc0a4626e4ecf523e4448b0bd27c428f510e42c8b09f25c508d61769980d6578eb14a4f84f83f9ae5552323e3d8428689ea44415a14a5d8d7224bd1114cc6313706d50c459360b13145084f9122121f4584a104287f27ca53442f4f507a9a24d8459ae5184493b0a52b42344495e47c888448d13d4d31111ea4ec1fcad272404b312451499853cc91ae2942ec6b8a522450c6b8a52b4bd0438a52f4850609ae1ae448a10b21823a83e8609ae2149f089182214c904249321cad4ec2f458856952214b09ea25e2b51f0979ae1ae60884aaa2ed1120529))))
(br 154
(k 8 15 0x1331f49f11611127c919611dcc91232647a875966252176404c71295653903251323e80863942504948f5514688939134046988fa4e48d450612045142bcc9274127274274a51d6a28808c92ac58aea2269b88f82f5275a492a520b128e9497546c4a4404c74e4a913914f07d57d3b07d47c21cbd16723e55c21cbd49c2d24cc9f0a31dc8d86493a5645595e17a344748c94c427c27c4e99209d3249535c26e3b8c72221924dca29290f29d84c95e2225e9d68a88a8750ad544ac858a622a4888d727204ea4e3dc8aa62584a8911324cd)
(k 9 17 0x25217a5d8508284e92027587d14a22a888cd4cc4cd3b23e28e11d26c26c234a10ee7588099a998861092746291f04c8c13143151f0ad2753b11f19a80966252858628176a089b0d6939332768586344c0c747c24ccd2460d315e54999474888638a91e4949514cc18e5a4a927a4a4302548a11eaa29510f28d88e8af0a8a3648cf519a2523349884da3a13e57a666084c43c888a524d83e9121128e88992321c11294827d371dcaf13126e66a2a17709b57d1529625ea69470bb1651eabc9610bb4dc47cf722aa282c63f89309353c3aa3e28a7b858c599574dd1516544c2ec7ba462ca47d0b4c45148ea861522be2caa792606d24c595452a29794707d29e21c28c6b11a2b4528369125e93711b07d16697a3e09326c3ea222f61f45195e94a1212946c224a510123e1265d84da664ed1316910e28a2aca515e44c7a90a17623644a8a24ec68b31654cd2917f564514438af504a90f215e15e8987b91f3d447457a361514748888e95e2caa2a666085e4aca662b22668f899a164bc51463a2628a20489504544ac8514a9099544b4a82938a2a36444cd0870ab4742ac991510cd23a4c9111f455c88844aa24d89b93b08e9aa9e8f210e286939133242864d8afa260fa24d1d1434ec88a521561262ad292bd1509714a26c22cad0bb2845147d0fe2cc57c8e8498b6216ab8938fe23a1d4648ad1b4810b3145136949470931362cd2f24e1769b83d49b50cd50675434a417a94a8a2ee8f92711f1474a4a8a5e8d8454b331c286318d31660d3166bb94325e8d8934f50959cd1))))))
(br 85
(br 133
(br 145
(k 7 11 0x1610e548494a1a52a422429a93d13f1222c26caa22c294a4e1ee304524688bd54490890a4e9883e9210f74c4484a513d21c4c4325455251d093a62192ac8a89b20a732454a4266898898aa6514978a2a7e28e4bc21d3f2c655ca7a9229e5142f5312924fd214245244852912122a292292a8a8a28a94992192484a4a6215731ca489d0892ec2f49112124d0906728e55ca7893364d7)
(br 153
(k 8 12 0x27e13e325270c93641b2325273453f22a484285272ae2ce6c98e16749d45129042992ab89098e3451d10d0c917a908c715139451cab84f93b2aea78933440a921419ca131c498a48a294255c499924d8fa14729e1d2aba3a284455491b229247468a762b217a6886ca0218e59d41262939220ce4fc2b27b880a7e908868ba9524fd450bd24418e6593a2ae53c53ccb2764f4e512124e6c94a121564548ac992192928909b223a80941063992142548d14c4cd)
(k 9 19 0x4f4ab93b4749a83a5314fc4749f8c720e35d2914749455c53cd709b4fc5da4212e21c10eb198e41ca3a3e08111f3bcab9154ec949350aca3e29431d3104c98e9489899a9f842525149474949ee23e47494a9e2de27aac9211212049a97f4a45e93524255c2b284a3e2624d8a291f17f4845d94a1654048a99a9f827c56853992849011a217a8e817cc92944749089f884afe538d922a6389099a9daa64bc730970f722c4f88f0971aea789b60c4bc2929d95b4a4485671450d74ecb0907292ab8a285da420ce2ed0919a26d3f0cd27635c839674545bd1d053c53cd74853b015cd72ae9d9ee42428e8e8bb45451caba3e2022fe989091b220232456907484948439769faa64992703dc4f5474749f851c2f54f454122baa7e9883dd7f131276b0a5217f4ed2513f072af659c3353f2142b24294731c424a3833a825446397a0fe13a264cd1692944f90932c53458551282494d949d6304253b161454a29414744ec8aa7a4fc9a8d91091b25bc839692a24546b8c4a8a948a3a4a064a9e30468a7608b35c4253f2f44fcd920e90aa64bc6312f04ba4231c8383189f3dd3b08ea2aa384844599a2768eaae05f4d422d9308717f1229a93e116274c70a38d94d4abaf629a53ca38cd435270ad8a7a4255d2f15949c55c192ad94f48431d4914f27d3b05f276a3a1227a4eca789e8778c721a98898a3e1129293551c2449a8cd04ca6a6888486899a638265352945d48749c28e4f843a4e3bcf758ca3)))
(br 145
(br 119
(k 8 17 0x1620631624884c4b13acc10579829485e9293544fc9c9154443949c8ad4841d28a9112420fe94851d151ca4e83a860a721825691d29cc708918e6b8a89450952a247857a72484f725247c1b49d1261c42c4909291393dc7d14c3dc1ee3f8932845149d0952c4484a78fa2523888213b4f493852a422746095129c544428c113a56809158463524122a491d1d6a88c11ca4a42443ad4923a254474e50f72bd3915b15b52458929484893242c44a52128a1828f8b091d454d1)
(br 147
(k 8 18 0x58c2c651d614fc2545849f17a26a26a364bb3455115b0d91514fd614a453d090614d91522c5354e42ae534d909aac29c9091a2bd86388b2525653911e0871a26493e192c689495a0fe2ae2383f94e23cbb1aead93f0b699256418c479ae4754f16d07d152ad95713f4e4475591615dd374842a41962e65d93e55d21094aa2c78908459765e89996631c0fa909a29885ec608b14c4c2832531182a88989153444dc8aa122724ed291092724dd3f0f715907f2ecc293356c5651525225258a4272834490817c89544bb0c929c5643454d15113ea286ba426c8b08d94a50d)
(br 154
(k 8 17 0x8f8a727a4c427eac875aa26c868a2a2a44dc57a421b25445895b27e6684856d2b6242a78a74bc5443dd2122a2642a2ad9210c717a13e50ac26c8a2a6209fa42b086caa256d2915122aab9ae31e1ee9d89d8f75dc2ed530f71fc23ebb8b121c23eab91527e15a7b8a8a9e12a12a4fcd935d890948c93dca28bb26653c9f93eb189b96329d7558ca484a5375844dd592422925455b15122a3dc6892155c3dd3315747d7712906caea4ccab91f5dd4f04949f5dc5dd214fc18c668a7992262528a29a22ec9f83acd927c2a464a429785787b92f23ea488aab62a251468921252a789e91f4fd895c41f4324908d12845d4a90d1264948529d22b4e51851ea5cc2c4ab95941ca992509db5ab08a8a7e4bd39)
(k 9 18 0x1155645d8839824752119a2444c858a9215345435d490bb485111291762cc15a5098e3342064794d0f714cc11290c13dd214243948a89fa1274851d291622ecd107591d27c5386342424c538d919cbd0be2122248f10935414c3943954f2bc8e9822cc4744748734427ccb027d091b2126578852f4424e50d932cd709ca224246c9213344c40ca818ad33418d090cd089324334c13944342f681a6e27ceb06488f1b2668bb1d6908608978b19ee669663f8ab8b88b88d72f4668b89a22c2a39394fc5c4b30474af344344c10af26e3dc364d72f42bc6c99a19a344b354c2e2ac8b12521126b9091b29088e8a28d90ae10c1221d88f24c3f90e2e215a989a32e610a8f96151c15e4f88117a34427d214dc354668bd3dd0309fab21b24986c9321b244827caf4a50d1c5510670f71631fc33a6e0ce8f83186731c3d418c891a20c14dc978f71fc4fcc70d119c4dcaf11c83841d3925e48447c49a7e4389b8ba96551c5656f16f54c908a9a0e176b18be0909ee438438be044896438648be8f8448fe07d0d2438728fe28cbb05f24d571372cc514142485792ca345490f74c452424ce94f4304748aba621aa2f9761823a49093d2c451d295b431c2ae6489c93f31cd90a295740c2c4338c74fd1f13941c39529068a5e4fc338ada0e5d84e549262364908b30af3041fc47907334f7624a9))))
(br 151
(br 154
(k 7 12 0x2ed450c940d1f0c90bb47c68aa22a2928668669d619a8f8f524a9984c52519a9f8648cd4e435c9894f0cd4e50d051d611a2a28eb0cd1d6bb8af1472727a85d95335d1b13916629e8089ca6693835c669b219a365392022622944a93f3242849c8c92ec10e649a20c93dc5d93f2a521)
(br 119
(k 7 13 0x394126588a109334424c730589aea99761625484755151c872b451d1d1ae1124f84997629d0913124e152949ca5e82450910a5985e8a93541fc318a792249c3989b09b354444819d66085d827ea3ae64ecab8a79ee13a6b8a724c4c41ccaba1223e4989c9293dc1cc4987f1d6a888e92951427a8889da529faa60d72123dc9309092635c5f0fec185387b89b03729d971254fc1fca523e0fe47cd140cc9)
(br 147
(k 6 10 0xbd9730369924fab651ca78ad93e8687b95210e5e84041fcc9484d11511673442946494d2b62a2bea4229e56c485570a7a423454d28a2d259529435330868811cabe8d109d0fe29ca52cc5cd3f)
(k 9 16 0x5251b109474948608809b2345210cd2024844848495a2044f8bb1213946bb1e11b364688c10c117a84860a1a28a7288499aa385bd1b19a5d4ab84fa42888264cd1d24a4848908b336418c68901103474344b313e2024750d0f748451d3f153169445293044cc2052112a34447490a066489f929222204c11b28689993e2544e46c899a221ee908a540c484998931211028190d121254c9099a523642bc932126889b88892e13f304f72cd7b26c2cc2cd011462ec475030870874fc21cbb06e0ce2448e92e2ae54c9f8bb3dc9308192e2f41125e90e2ec3394a2a6126438a30a51a28193f15326c28a818ce6489f91f0d127e849331654e419c40497035a3ea384247292643a8a2524e50d0930874244b8c10bb4fc55ca49ee908b29390972a6b488092159c12ea288716953cb3a7a133206b493951c40c7b87ba42425490871312927b9091822bc2c49755d1d5ec2d228e99a3a25284824d092ea1014756946c24432d0110151c84880a1a2365da8a2360672f4598cd294a48bb47c126325291b227c29464a0229e504f70f72ed215b4a90911330b323e49b1e27c6845da422121828e9ca19a35d3f19711f242c7a060cb40c524bd27e27ea9a8e0b33ac5d85e94f4249d85ed5313e6b8818b33347aa2210e3d4488a7a3a28e669a2102242204c1121042a424cc8132448495099a8e324499a218232419a8e9024fc23a6486327ea488e92a15a325210d93450326c10e474bd04098232c2689511d192364bd40c4246ca420c11b25e8658c9204484b34a417a929111313042f52116620666a7e1ea47451cd925210351d1f147424244c9101484d11c420425259a92166212519a22122ae8e9ca14f344a48a79ca3ad3312923a102192475291769089890919a21cd1087395530c11b21a25d8cb1211a24ccc91091ea8893e19a65c4982c51d14f51cd10cd4446a88e9d61ca262cb8909a2424134eb325031fd51))))
(br 157
(br 119
(k 7 14 0xc7252398a3a0653863a3e2b223c4248128e7b89495e495531391cc81912242204b109d04f4a74a4c123e1d6589662b2444a391d354498d712908e9ee14e494891531ee51d29126848b111d4c4425110f71624a52702250958ca3884a3a8f97a252474928a709fa52153424909ee3989e9271313dd6323e0a747451d3127a2424e52912923a848a7a2247c9314724231a9891124a545033241cc5889324216724c39a5249cd1)
(k 9 17 0x3a46093f28a3444552911518e8f88f9b225240d110b0b0a27e27c5283a95ebf8ac881394294ad1294752113f1494043252526227e1469087aaa67b93d0819ee8e87b828cf75f529097080a424386720e10e8e9261462cc22c519268f8818ab8c913e9084f89e9ee51d3317f3645fd0112127e94858d3f0f754c9093347c83ada5488a91f0baa3e27e88841cd14755313f2cc0564d91622b93327d7f19a1961265e9ae29e8e90148428e8e91114f4849ba0610947c1ae51cbd1823353f1ca2524fc2c4e545447c598e527e99868a3a40c53425c3953710ebf8564af19a809570732b4b089990247488a4246aa24e4318b094a5149f88f961091565812a26c8999a214a6049e8d1068aa627d333245150108fa7e9883653f0b11b29c95128a39529064a3e2d229e9f975364335570a3a66a88a8a064e5110254d92f42bca10bd0a335c4893f2c45986b98e3344a48095a08753c4f84e49494231c53863063255070634f418c9495a15a2bd3f32419a4987d13e21c4dc948992bc809a28a82c49f14212a12928ca11b215e29e589266b86695a272454568b11027287b9520e51b2bf8ad3444e4b08b34044a44983189f10e2044a8a610e6884995a14e99853d392a4c94853515b13a47c304668d113a8084f9b22c44fcc79770c127ca707b8b39a24fc9aac616151d7314e31856d210ad92127c5289515218ccb19a16226a6c97a13e0af27d2134440494864a42458c728c4842b65652115931c8086ca7abe89c9ca2b2b389c9aa1823954517f16741d294cd27))
(br 169
(br 119
(k 7 10 0x4a42bc544d14c44c515115474ad564c115147424cc917734415a5bc7331c2bc63976849573dd392528e8aba4a26a26aaba2a18217684884aa24e51111d10a8fa6e30e31cbd849a3e3ac2153f51c26e344a3a2a162928244a518228a6488515e31298a3e47503)
(br 154
(k 8 18 0x6689b9d68a833533444928759471a28d89493314f0eb4dc6893f0f72bc344cd45419a3d53327e9286b8f50f514735c7d15e0fa7b8a39d624d1b0dc36466a3e1ee2e627eb093d1a23d51b046d514fc94afe19a69c15a66aee4c47a84895e8f87a8b497547c6b8eb22ab38324b1a3eab8c094511f40d4f6244944e511098a6e8a88893122a9f93e6b961202222ad8a71262ec29e9b9ee5cc4dcad1313443dc5d93929e7a88aaae26e8186485495e5d4808bb47c35c674ab9114dc4051f15e9f82bd4f0af1ee7a8eb4cd2108a97a5147a8d10bd2bc284589ae0b14848f8d115a29ccd1510913ac18c9d09112622a3895e1fc242579521021c48f87f15218ccd0f723e29d5932507)
(br 168
(k 8 14 0x2c9a2474909123a46c97a26e598ac8930bd13127caf10726e7588e8eb51c41c8111d09347c909393d4c10929b26b8568d1162204849390ad264cd08f8f70eb4dc2bd332f426e579a210e23a448d140c8399226e09f32424a81a7e3348d94e13f46c6b9261a24fc8d88ea06a386c88896221a27c72839a7e818f522229c9b8c626e6884f90d1ca8398226e5986c89894e4dc579073253326c1ee4fc3350763c31e498c7a0e8d84258f47c9b82ecd11b2749091b24cc364bb1091b2488852f43acc11031a266a8e0c12bc3353f13d1ea598d51b2126364d107a93e14e8e838a8e394bd13711e5dab21393349089f1aa109166488f52f46b9070cd2b260a22468668688bb08493e6482b99a0ae75a6e21cb78869372224954714708934459a360f54cc23a999a226626e51cd140d570759822528e8c91a23d50707b92163c3448716340c41d4747c7f)
(k 9 17 0x13e7b89c89c92541d471662428189312924a9f84f8929031fc5785f0af24d330af31e5dc4746490e51c4750747c2cc18c1fd3751c21218c60a6e2428194e0d929d3f08eafe28e2524289f53c5fc9e94f4fc495370974845786683995e83a6627e499361313dca094513142425c43a7e40424cbb47c9c90715b43447d2113918e14a8f9670975dc4f507057a9e3d49e9ee8d88f85290746d292a5890d92d213e41c3dd3707aa6e5d9014848493d1214c42543dd37090a523e8a7a060f7485071668e8638529471263287a9ee5cc3d4870c923aa786c9091669e86491d41d1f13d28a40484899a820b150480a7e2829085e94727e94a3613d063a528da8e2121924451527a1634a4d90d92eaa3a6e25246c90a7e1074fc4a490a36498364c128a5d4668648949013044989494e46c8385499ac681d4c92bc4a43342bcc92c4324751d21d66c8668c91825383250724c5513720e51c485571ca23a5249baeaac8538932ae3645784f4fd3326c27e4f50712112129463c7b8d70c72952910928a2128e93f51c51d1146c15a849472023d48e86c94a14e5d8a39013351f0d91292eaac9111214745651f0bb454a3a6e28e56411e564c1176578a50d910715a909153ac344f5115147182949495141ca8a880a3e10156521335332356d))))
(k 9 15 0x1de8e88ea120bda2a988d95d43bc24535444514888f518e3653906ca72928689223056118f0cd5a4cb07f0be13e5eaf631c27eba8405754344c4a0b3a5349caca18e2c24949f10a6c8f549d6d11e1fd692ecc710a3e86c93617a1f486aa21b2b79010c713633823c9a97a494a90c70c75944349ab1e93a3602f8c626d1b1165ec7788f9355cc2124389b1ae3ac98a7e49894a9e4e46b86bac62c6948eb0b1a6a1a277a628a8365394941969c868a2a3bd1d14917b252508bd1b28482f82f9221de438a519a4d51f09f0cb0d911d32d0d23e2f5630c709f32426a4f9b2425730868d627cd111f09f424429733bc1928a9391b217a849295ed2728c334c74c51119a92a1a364262345734544c4932524d8608a49527a832c989ca2f42a4b2a1a0cb2a4d147428a8084fd1b504ac8b4941524988608759b22cea2a521315a46c8cd4441113444a89f98e29eba84c5751b24f93655d155b430455c9112924a2f53109b17c5cd4502151d26c4891153c5249f88e8d943488925334344f5027cc14345e8cd3ad510f50b13d44fa9219a92ac624a33486aee1ea1ea929221ea5294f0f551417a8390d1492e65449293e2eaa79d69a89c93526205093653c68a6213e6c8b196d40413e204d90c12655117f4a50d49d331352a213729e9999a42458c758ad136ba8b18c91b4a4a2a5cc222222bd95126d331529890d026cc915255d3105498215264a728e8ab89a9370c71ac594cd8d50d1674baa8ab18a28b1aca1de4497b5dc4f49f8b98d65d4870d910e27e19298ac64294f47c15a9a89c9ea2c63d55129e272192a8a8a27e4dc9ca122d25451d46d03))))))
(br 106
(br 133
(k 8 13 0x4fd3108749c26294a8a5482ec324a715a2f54524421a2b4910a32f4324b154429c808a90a94a4a893a0e616924468a621228e89490d2ae474508ab9264d87792735cc10949512924f4bd05397a6082ed510bd176a49313444a4c70b114617629c3984d8f613a5198e64a2a1764c4a728651ca293129e2c24a49895a08b1265385d95a9f8a32f409511e488891ae2625497a2ed4903da461cc4ecad17a122274a49760f6548a3136638638a497a26c21c2aa8f9225244a8a912f26cbb34509)
(br 79
(br 145
(k 8 13 0x2c40e69c9ea152949111451821f5310bd09334424c9d862a92398648d14441b43f94914614e399ea0f71cc62a0684826e8a85da4e3e87344c1ec2c46488e1525382a47787329ca79821454a48a93949c234329271522b4c70a71dceb12914909d544a29390f2214c90bd42422a4a4a29260fe29c2f49354c4e484a06434c10c528cd70779122645486149fa764987714e2ec4fcc5152a486048aa922a5030a9284c90bb2626881fc3c9622ec538a498a88851c4ed5122a9f84551131c6889f9ea11a1fc2ecc50c529c54a9217a2a50342491)
(br 151
(k 8 14 0x404688514d11925242f44ed451423d5292a44c44c4c9064962404914e42a49d0a4858a622f4808d1244948850c92755109c8c50a8962649222143d49d44443493a66899792024941629ca62080a62595394442063c899272a888991124a2448e8988914e4c916d23a948474819362a2474759274c429e8888913640c5e8d124426c868bd35d690405135ccb2a8a60824c4754913f091545112ec40c584488889369f89fa92628a492527e54c939ee12604997ac78499ea4ed532221264ecc94a509)
(k 9 18 0x5a4a8a528390928a4549c883a3a4c42caa891d0848639eaaca521365f51509b2cc8184c50910918227453a52455114dc2827a8d12023242727aa5227288915026d152a22747aa6e25c4dca71ee988a88a8a7e3bceb4cc4042ed290bb454ad8b392689813905b5ec7788a93926d3714d531090f520e4d8d350c9f89c911088962304a1152142929361364a4f54c407f54cf50bd34d1d12503a94229c588bd4c47b09b1922ec53d1115a75a6622a26e8890907b2f4a307b0532844c4acaca4fc7aa4e09b1d68a89483250d2ce34573474545111113d45448a91d41c930589151829c93722281a8e1a61ea9994914628a3d48489ba924086997a29224a524815642042053322622a5994218227e23a689ea13145484844a4a2a4bd054a624e4a11152ca8083446097a5947aa5226e424929295245d04e51d2126082050949503044cbb27e5245490a4944cc29c3d8e649c2a5132844945451d2128199227e4a426e9faa23aca590314144c5a4a89294cc555391334541473044e8a74cc345152124fc4e41924da2a0fe84a6e98a2228628a9f8304eb14714726c4049c94e2027ba3a1ea29d114cc26c3052923a8983243ac3049b51c54a663dc6b9094c49357c3bc54844491314588548732f46383e8589d63d4b31530e6648628448f60912a4a314e49c1226287a9826985351c3042f4d31461624044fd112cc4244898a31c688608609d649cef084a3a818ae2120c549460931244245150c147454d2911523aa282c281a3a49c8a9921921a25e9467b8424689491d63bc62a5227e6b8910d741c548a18d318a2a42a42050940c524c9071152688a8945152344ef4741a2468d318a8889493f44c931111111de988608a928a9482b53118e344a7860a0618218254ace8e846a2a1522cc63a26192345274cd3b)))
(br 73
(k 9 16 0x43a7e10927e8da522129c840d3920e47d1d1391820ce29e4b84d94e8e8a7a8a9988d91d1334a44cc94976758819ae29219226d0d05f23e4fcd111619277a6216223a548a38a914517a8e94e0c92525389ca227788893f1453bcd710911d2f4a315113f3144a48e93357c77966166244d101ee51a124e43dcc918228e69a3a35c4cd1322281a7617a21a9484c4c123618223664886a3a5486491511d47cef04ba1210e549111825e94e2ae57c8f91b11f0a946c47d3f272438549093dc6b9332ec3145e83e8872c43049b13121253825c48a125684751b23e3dcbb34c4046444cc47c7753d6727257c1643a91d29cb354c2cc9894e35c59ad22f468903179292344474991012243bcc90bd4a55104d8f712e35c53982428a890327459ca08c10b4a7e3dd312925484fd291662f44fcc120216626cd15140bb4c434c305574750d10d0a9325490c51a6818122539927783acc11ea4c4b34e44a45d94904692e3145484894615a5d8d32f459c5d9292a223a4b9660a4a3ed193b40c28cd14252f084992109324314ef29c6888e85494e5e89e8bd21a6083bca32b414e6290d2061825e9ae1622a406d4e4839452a46ba920be6890d2ec3d4a291d2cd23)
(k 8 13 0x3bc6383ac6b9de11d4cc8498e1113bc7329c688a30d718e23a3dca30c74cd031131394240ea84927564b304b9ae212698548bd28c6884e8a731c2a4c911d2cd4909484e98e0913045e85398e9e8f722c2f4548c90b14e48494613d29c29d1513a0aa8ea889491fc1fd510f54ccb304593f2f4888424a9162a48588c12cc1dc459a2434bb04e9520eb2a43243acc13bc21227a7589c9aea9888a92638a8a1a538444ef1a24349c9090d740c212489525188f91d10913a3e9132cc7b48c899023197640c424bd0e625c88877831881192a486491f40ca30549761925194e1762225e9a6152424a72525e90116234410328ca932428c9707b97a6988a88f98a63a76062a366394320623e18a9792717a18a252549274eca30ef0c928ca7068aa65d8848424a92f4474b1222404d351c87))))
(br 100
(br 133
(br 79
(k 9 16 0x1632264549392524226618e49d131132624985087f126428a3a922122a2999b24d8394a490d18e4da3a0a78c712d090a722c4c484883a8628e26d330a2a8ea788ea760a12a49a8b6976938a6484c7152424364448a726c22c570a923c2a4b104127463042a42424931510729964ed6921216549d4518e898fa1151469892322649c8688e84d91ea4854cb118a276a88d920424eb088aa124c4c71091b24d498949274910949ca26224693a4217a32d091295142f4c713121a4e8484a2a4e28a9492509b424d905148b09d2123d8c60f623c9a87728c28c4e91d24249a765283189d21a4d427423c63102246638f622c1220ae23cbd13a45832c8f18d4314326c2742845685eb0223c8b0ee0f64ec630690c64d92354c4548488b44c30415a116608854848105b18247822d214344549d12108f2f50924cd713b15a4249f89b09b4bc2868484e8b2936898a4a3a17a1dc19c9b1ac5145251d29c2b4538488ee48468a76b3815a9f94329c59ca193653c2b8918ee0ee9db0e27e15329c410a63444d84949b15a9998e047a422c23b84989097a56a120850f2909a210948c91053a764cc3ba3a7b891943056a527b85689b4bc48d4f05ea86286a485689794291a4209b50d1535c2926b93b41c73)
(k 9 18 0x5e845850c8b20e4fc7329c3f85391e17a1022947718e0c7244a7075334a303b8a728a4743f88b12717c910918fa28ca189142452454c29d432468483e891474730428e61fc4f4a320e5284fd2709f916116a888093aab84f55723d132ec14a274588ee2861dc28a3349391213a3b891a7a0e6204ad22c1f53329c23c459ae1091294fd5309e92729c688909092b5230a117a2998e15222a4fc525331231169392205f12129d230431dc55d431451cca515327a5141dd3f0a750c5149e94a84976258b381dca71292621b28694529263a661ae0fe0feb2a6650c838a70eea993615a21a294214ad17a6384487313b28e4fd3b2123dca393f54cbd24e17a54c50d1d24eb2884a46122225491365386385297a0fc2f44d0c711e2747705317ac089090a5942f4d90d92428688a89b524a308e89fa924d89f9221225e8458a7294594484a5136938908a394527e939b208b2f42f495136849760b10d12a48f0a71cc29c7f0732ec2942950928ccb18c07732c1dd0915744c489521cc6b81331dc484d910a5487331c9b0c72f45246b9532c4584638a8a7a2ee4ec17a448e651c5149ea4647d5314b0cd48d071231dc52c9b0a520e3349894927a1525249b4cca704494927a51cab82253b0891cc4f52323ea984e8ee539632264585087717a5244348108b4a429c9d0a90a91dc334a731c399463d844c772520ee398488cd2044744fd31056a124086088393d0d4868398cd21a4c84fc778e656aa60912424747321a1f42b4cd06695a52a8a018cad424978e641c2f87d4a4a708108910954c908e628a8683995a6b89d853a1244c3487d1ae4788693a1431cc3e83983dc53a8651c632665289a86309e8982f454a2611e274a51dc48450c5e93518c3b90d35ccb0e90e92944747492211e6089f8344f75843ba1214a44c852ec22439860a1a1763b890890a1a4a4a726c93))
(br 79
(br 145
(br 168
(k 8 17 0x2c41d62448914e24c5d91e10a1f47f0912263ac3f85515eb789983f8923ac4981fc7b4dc5daa60448911165e91e126568d917629c3fa8a11522c4987d4a43b95e0488ee9b89331425432c7d2c40d1245370772548397624e2241e47729c15e425372263ad6f045a6e24d530b11764782e63e976a28ae0fe176628931460551f4b109108535cc108710a4248a95a40851893848a6a5d88b1261ec1f4608a71763180911f4632c4628c114c8388495a4e8af96f27e0c54253715f2de3dd731755141764884997a29d6104b0f74d42b8ef0fe2986b8771374cc49a9e0d7484488af41c2ec589a210a22a498499ee2741fca72b473)
(k 9 18 0x424c50fe20e0731fc7d0a61dc389b22228a80e64dc950ee4a4568fe23cb10bb0933dc1b23e8bb5843649098a1624a8498bb23c4cc2d92a1f44a8663f8f60fe398d111e24d4f0b09ee1fc518628950fe1b23e8920c54741f4af4cc498a60cb49d0707f0e622a6581fccb2c44fca7926568890424411cc9394ec989a84dd0318e4d5392de1762ca84a7e2722bc75a669282a4608ad2744cc89133454628266a493f51cb10ad09a0b141cb08f61071ec1ed6127424241d373143bc4e881224f708189d1ec41c5b0ef1cca707316f1de4789893a2869490707b94557c1dea1ade41ca393f584934ec21a0aa434670ec344c709110a24e3f89312c244638b610a2123fa521ae2986b8bb2043bc8f0848fe2141fc811261154d4429214a41fd0d11e6585d87f25231ceb0a722a2c46283f8a90811b4429454a42a48f1ec1fc58943091107304931433641fc498aa2be5d845539242365350b08911048a94f0f714c45477314732842ec2389d04731413a364628fa6586c89398a2c54f06c8c51f49d85249a8ce4e8870e6538628b20fe2c47b8e218a0ae5889d1262c27b8a61ee478155210af1b4428910909762c4579ca15e608579b21223143e8af1211ca52a72448224849ee091142128939125d85716268840c7f1262524e85790913a1fcf72b48b))
(br 157
(k 9 18 0x116244818b13648f4a45185328a40c9b88151c0411eca731c1460c63da8e1dc1125387740c89849c8194e44c8b08095118c51d2722a44c51b0614c9d0848ef0d11de5249fa8e318c50a644d6f08720644c44c9292124e458628a71de484938f614d5b05520e3bc3b8ad1cc4a44d44d0b149c63841c568954d49393a24e448a388924e778274838531f44a8911462244098a0e5294a74cc1b2948398894749393304d56154c68a421215850306d0ad134448c50c5274a30c514e14e90853a5211e4489d22cf709f8c648410e23d431d62bd2908f4cc8184dd291ae898898b08ad424818899294cc58483a2210715a9a8c54549d0c11032a429cef1133144a4275252264848a8c514c811430711d69a8ef0413147305493a6387584495e31c6b85889a98a31c910c72a4a31ac4243988f08f08f4a4a91072a60fa3448f544073454839111c490a6a1071029a8a887b8d70ee9aaa617aa28aa1524e88e841c8f50c29ca29074d429c50c8f4a41228a93a11e41ca918c2749a888a5e4749083989d4a4c509494e1dc274d704ea8a484f71210f72a48f3bc93)
(br 175
(br 73
(k 7 12 0x13527e21a4449b21a0e68eace1d62b87594228a3b83994e23a7ba660448ad47551212a8aa240873122274869ae145212a88a929c2043b83b8e623a5383990d35c4a43b93ab38368b38bb1822a5210399ae8890d2852f0a19ae474424a2a5e29659ca88eb28a948b29732229986b93309d1462ce489335447744c3ac4fd2912947507)
(k 9 20 0x2662924d81ad371211b24588a93651c99a0626e56c52c35a2a56c7ba0613a14c9491618a65881a92a18838f7212a8a423dd3722a31d031763ad830eb4fc56c3dd370fe2ec8392f1cc938578729270395651f4c0a3a2444344895e1cc5305698e758274c726e81a660734dc5d93f24e07290d5942ed81196444398a699826c57a6e2068489b8732068e8c720e358399eeb18961361034dc6b24e8989386b0910ee628a928c04ea12455131134dc6390710751c52c531ac9384884715e2e62e6939812228982149b17a60489868a229b88884888114c4788993a3b85784e8ee518c74cc294285331fc21ab281dd3320ec09493dc424585111494543144e8d9434304869611624094509d31d0314e1632e63f8a702c53726c298a718e3dd3306744c2c4d120e398f624a2c615e29c7312540c40c448818ae14240c7f14e45a6e41c14e39a7e1ee1ee2994b206978b290309d2bc4453114a0b1344734cc1cc9988b3ac0a66ba2626e4cc57831c7f40c53813d33098a225383f8a63991326c21c2984553123a4cc5141cd1d594898d912f52426e44c4ea1213726d314447713163c25e39ae65daa61ee4444853323a44c4fc9987f20e9482ed53084a6e4754311528a17a8ea661622244ea26b38365331632e659c8986ca6624a4e2664342751304298e23c4e88aa124344c484a2226614a4e8a344c1d0c7484272998658609312f46c901075270a50772743443b932176428608b11761cc21c9d2542c4ad04d26c495f44fcbd884a4213928aa18f7474888a30a754c5cc539011ee9389390144c81916088a6640cc11474e432c88a52252849211612223048492136525093a6e13621c6b8921ae8182c45744c1d624aa62264a545048a261762b4eb0914249d0d916228c4e8a724e4785d8d115a26c53829d1d28a3ad3320e44c7354463))
(br 151
(k 9 18 0x3143f88928c4249c8e61461cc1fd4f1368185da260c531a594809031ae4249894e4d86c86b98a17624c849363b880a262723647b86ba424757309aa6656d4f0489ee26c530389261ee3f8a72b47354c10144c44cbb10109b2ed211cd450531360f618a1fc29c9b1ee39aa624e9984da2628c0e6508909364986283996218a1c45097a2a414ce553c2141ca514712941ac3387b1261fc7d13607d1aca934428c10a3887f2423bc732b41de314932252908190927e4cd250a32669394513325254465872aca40d1305308498a3b82bd512269aa224e828ccb12640c31431442976176a684d98218a1f460ac20ba304a70c12244a4ad4844842b45d9d60ae8493316549d250cb0cb4cc18a4cc9b28a818538b1176242a48e61525184d89121231428e29d03292a88eb1ae49a3a17619694894a6631484a264085d90309b44c14c899960d615e49ca7a6624e44ccb07f50c8186616728a49ca7a6613614cbb0c540c4b1130a70ee1fc9b0a6a984d8182539363dd532de56c59d3303dd532ec6bae653c731270910fe1994622624e514d90af2244e84e8910a54e4c50fe2061cca70aa8ee2941dc29a9e44c44c9b101344519523d88989b28e0731dca506b2bc3142bd391826b83f8ef1527b83049b29c44ca124d0d)
(k 9 19 0xd74dc938939364cc4cd031091b20914c48ea0622a7589b03886b26c26c5b05332c19c2b94a9981ac9b1a2136609392225d8888ad09114c369461989889b04d8c545414d2513544432c29903475331461465449a8eb41c28c4d45349c7b09b1ae252196868d949c5ea5249431d1d0cb49c428869b252488ac63ac1b2b0a7e13f4a44a51d41c4d498898a4a2028eae624e20e758d70d74dca305382ba2a988c721a475030ad09b4548883650d49c4454f1275142ce5e9512068e8838950c726c2748915a514eb4cc6314521a0409368e9151d644533075a2a8388392935c930449ee0f711245a7e0a8a4a9f93623aa381a4a70b113a0e65391615c26c8493118d135212ad9514848aa0607f206b68779033dc8a81fcd74d4524848949aea88f60a71cc5251d1dc2067b89b07b1ccaf09b11d15126a3148e8e62bc4d85791d14c772ed3707ba2a48451d1d24c2861269f9ae0fe24ca3894a6a758a8935454484545390494dd1d13f1473ad2541c24c608770ef4dc5343052924a4e451d032025451d0af24440c5c48195e5288e95151408ea396709b31ca889a8930b1182398a916d24a4a55141c494ef3ac16d26e5d8948732ee5889326c5381823f93624c4e8a71dc7b826d4d2226889294f3bc09345490afe4e4a89252b5314cc5149f86292926e2b894ace26e2a29f94510e5d8c744d53)))))
(br 73
(br 145
(k 8 13 0x35c17c730d7274438688a955c8d862a1a2de0e230e7790e286ab8779ae4793921c56852a8e35c2a43b90212a4e8908d74342a48f28c276474a32a683843846c951a22f87d0c5224274485612a64347708728e479072ec2864089d08b46c11eb08458a951486aae19c46d470a390e10e5896f0ee3188ea0e1212545e90d35ccb12115315a3bd5f20e31877a523991b1092a4334a28bd0579de368950cd2a48f0ad09918c811610af54c2b54515246d350ef1522042642650954c40c84a3662844907434a7)
(k 9 18 0x908e64d41228e9de2a457c336b38f6272544524c515214e77a3a9489085186094e409621de0ef2c4b2a5214e4a458952478454a70b2ace3dc6ba520891ee778d115f1dc3bd3f23c252afa3ab78a488e90223c6291108e9de5249fa524d4252318579de23c62a42b08818e510915e548c49de0a318c779624e85149aa2a09b27447a664342c5291091335951b0b12ca8f826cd12361670a929c53c43af6408573944ecef09894e5150304094e53c6ba1a8ea8e2524741521d88f0e2728a89a2252484a928683817a3992921c2face0a623d57038aae23c570872667782144e9524d8948369de22c4a45735c1c4424399de4841c51b13326a364908779335452913525246c90a860e226646c8f0be549ee57947083854abe51c2b9511ec0ae2bd1b11d1cc948812641025485708d93241cc118c46c0871cc408c6a195a19a2a48391e0af3145691b1524353503b8f60f6838891544e49993125223e47844a1a444ef11d040a3a444909291292424c50d4cc8384090d0734251b26ca714d2361dc2664fc44d5f1dc8faae13650d6710a0fe1de8991b15ca388d90e5daa61531c49f8a398a35c7786294e07154c29cef0af15a9a8778bd13618a3ba4214e364998579ee818e629e59c1672f4af15a2545485d8e643847489ace6585691d29c4da360fe15a5387789b26a1de9083887f13629c952063985087d10a32c608a715d4513f0a92229a85685495e818e50bb1ee7793a0ef0fe2844e8ee2241dca91a20874849a8a719a35c7795a2420734842451d29c9b03f15226c448848eb22626c530893042846710a5d8474710fe0fe4852914e15a549464085d8164a918a3047713628a0ee8e8ce2da1ac4d9571674749895e14a4c48ea8e07111257854a3a514669ee0c126c5285499a2bc4494e18a28a9f853a6a3bcd74352f))
(br 67
(k 9 19 0x12728c49c7b026c7b2868d93f23e81850d2724a44458d1d28a16341d2915f24e4d45894314e8d88a92523a515731290ad49ca304d4cb1368da063184e5351de26c0ad40c3da361024d94e2ed53018a898a90ee5d8a76cc4d82ed13136cd85d8b38bb29c4da8623681817c6888913629c3b8850c51ccbb08140c298d70770e657aa6054a068d94525211f2bd5303b1cc658398891362745487729c7b05ed214a43d90317b17b2869487720625239b362064e94697894840caf07b8a640c1c4730ef12a39454844a0653aa65142a43bc3995e44c8f1ec364c70f704894e14e9086b1cc2b54513a35c408c722c14e23c7b91f152908909a23941a22b5294d447503092a064e84e98e518408408a1a5244c8b08e8e54a4979462424784a93a65a7611b0ee3d855c7b1ec8b4742a50313549d1b0a91222742ba8a16c15f46c7b15a3194e2041dc2c24f4c52862427794e15aa28848cd56c3f8e61533dc15c514908a92a63d94e11644c529272c5290ef2a6152484ab94e4789e9ae04d4254a9294d922a3d89d31c7587b8c71122c24e82c4a10b1344394894a411d584549025385891e518938838a75841492448892a3153d1a215e3445e8e513a4485491e0a3204a287293a54c628a90631462a4c71dcbb018ca292a9a86c831a36454a2929484176a29ca0634a4d10d11ca2364a5211492748b07f26a5150332d23)
(br 61
(k 9 16 0xb0a062066382949d11220533077ac22249a9071cca716218a2a49486293a31c2246b94e5188989994e1dccb050aa6214112778a49293149384955322640c939521ee32c449ca4e84d455cef3dc2753320e1162f4a71ccaf057d5315f2724a492a6644ca904a4af22247d5309c91253899a4244cef24e47835c4e8cd3bc9391213a9e84086c9524cc9b04da1a294408668a509d26c9da063b8448818ef26c7329c8988688990321a49c771360cd2c46b8a7136408869521cc9486293a51803726c9d8a940c6b83bc9b1cc4ec4d9121529e94ea98628314531368689e89b1292744dc532a42ce999ca2a6688298b3a3a26c93a6686854c21a1a248868ae4dc77099a1a266728b39523444347744c434a306297a39846ca90e22c45a51f0d113aa887591211221243477149274c50a70ee4da0657a5e21a0c223c908b898a548c117a1312a4c705711e5082b85f12723cb102f86932c478a51fc36422d1d08124e8488493a0364c71044d49d29413a6290324e84ac226a274cd0484c73348e95341c4e53d0cd0cd49c2429394a4494e16213217a1de939121128183e98e30a9e94e6b88189d21a1030fe17d37252588bd14e14e638868c72a4a309d21a0fa3144dc7724e458458e20ee524a902b9161524785493a2ee8d90d68c24411e2753308f077274f709d364a914e1162a84585713a6283888920e29c3b92108f3441dcc55455311f2a226a4e81dc9d0e61ee1dc5723e1165398a0d1151584a795315c8d8998e638a062520571ee9baa20a6a427bade2be5bd3924e242544a723e05727415caf91e19c1829b8ee34e539274ccef2bd23)
(k 7 15 0x8e93b0ae1822c48912717c4445153b4f45694e16229440c9a90d081484a70539ae2948f32c15a5888911e75853a522746c9162c4838770a723c998f71ae1fc7305892a24417c17c7f2942249d05e88aa928e89392113a4c48e94a1271dd0929cbb13504a9d6294449092ec568bd1520a919a3948f12212212244a6e274b116129240c6390d474a3))))))
(br 94
(br 133
(br 82
(k 8 15 0x8ea52b4a825549e8e9262548749322520538894fc853a4308995142c2949690e9504909ca2440ad185290e93949e931122508d10d112935c35c7d09f07d2c207d5846535d210472244a49284fa42478b08499ae5a459c6b9450d722d411dcd917d1694c4909252ea1224c4909572d2a284084088f13432ca10ad29c0ce4587312608e5d84594e4481cc3c9123e8628ad11215a47890996242538ca28a31a9885da42474928eeb08458b18ee0ee568c292a1964488f9291ca4848f50509)
(k 9 18 0x266454638a90bb0910a888f2449f12931d6306893e2c44a4a934c18e4a47d21a51817648aa22c2908cea524c52349c0e2948729d224c484b109f34408128694952292918e91a243872874a825a4455492a23044553151c524224d115248a3a13e28a7289122a2a45047498228a544544a094631cd926210e0d928ab388f4541f53318e15228a3e88f1ca93a528984f89091e29c4b8448a121c2eca78e617653c23c890bb2924c4d11f47284f48f12f514639222624f44c5450690e69495a11632c286478872ec4b8728ad08b0c6a194e1766981f56124a4bc948439ca2be5d8ad2865190213124e2ec8f0bb204494a712506b58cc70bb11ea181f4a1ac251a8e0a39165388e8ad32c5144bd4924a07329c4796f50cbb09114731c9494624e089514344871944883b83b89a18aa78e60f722c938bb0e629c8f14927e494c727d2308709910e2ec4f8ad4a4246a395723c48825c538594ec39434c3d0ce2ec8713b2442ed130cb176242538964088e8670610d31b49095a36450c54cad27e4bc91932284584a30a32442ce3b95328621c479763992684872824d6129e0e6a2871284408a1ade1423e83892616d284a49551e5291295a41429188122521122264514908a0ad22d2a88638a181b4a8ada49a42112b48b28beb3aa2849a4694850545264242a894524e989821152520fa26a4589487311e49a424f854ca1a424a4970c749c24cbb04fa464c9b212924c2447303992f24ca10931572849092723c1ec398bb126918a493d31c24c950508e629612697afa4b848c9291e25c48cc751c2844993229254c9893d12350c264224c124ca7121089182494a70ee2648114b24a28a9792712551c98849a422429189496f1575144795350cad424d7))
(br 79
(br 145
(k 9 17 0x22c24e22c1eca2a522384a48b0ec478cb0cb454890c7196628688c528c454b100ee39a9258888a520a48c72443989a0e6589b21514349088f1254a4894cc23c949291529089122a112a896211260844845a8a6884787b152848252388f61825889a09a6c89a83887aa865888d1de3988484c8e609a6c98a7b849c8f0874a419c0cc8f16620e50862850a0e23c8898e1a23985088f1dc2a4908c116232884a4a1283e8488e621a458870b0911544425251dc1cca1083942638468ca0914248f13441c116548ca4342347712931441c628ad833a6e10ea189090d22d2713f494471450490c122c92951194514544854345447718c479125d84788b1090b1484a91091ea0ee7598208b3acd90f50f558456852a0e9483049387911a315091322c42423e8eb2a4650328a11b23056108b2b42950731c1dc7782646306b9827784c98ab08ad1ea3994e1453dc4d47794f0849ee3b8e6121252398948979b2a88234c1514d7129222a381cc6b91a21251c6ba863bc5491e0a91223a46ca8a8389489093f1d62bcd90ee0c13ac6b94e2b64cd0743493)
(br 157
(k 9 19 0xa71093dc34515121364424182358aca127b87496214a44888a2a2426c8a88c551c48444490b1a454448909625143442988b16f2ccd915c514908d90888ae1cd031512cca74dc0e91628e926564514a526a2c652ca8a6e26e515130d9266928a882b9b20e68a8aca660ba2941947b1a67b86c9151ee4cd350848e63647b8d724d210a894e1620ae8a8d956c58d6f1634cd1154c2125a5250a9364365332a20a71a698937454a291316128a4fc6ca4e126126358a70299b26b824cd714a7b8499622fe99a4247869912154358a71742591112644c28a8483ca427a8538d91822c4908d2145304458d935c4d4539662588513532c44c2591609669832d330d134d47146266224698a307d344424f520e2e81e4d703051d35c890c13ac848d10713d4364748b11a23e86293541c930579b21b23c8850eb30435c7aa424251115c23c748839b20ae6883c94252829889142448449821ee68868a8e2e8548ac9090d718c8912c08518c698a9224a50d14d41824489a0d3225152220b315c35851a0e10a1ac5336436438921112284c507b11651c242b6a222248e96224868835a6a1ca2a5470a929c628549620e20e2104a2952344749262122c5110a2857a12448b114e444c1055294650530d91ac0ae8896207925c9f92618a18c7794e1822c4538d94cc4548495523a7b8e6948949330e61130ca8498a14e8a88193324e24e838a3364c7)
(br 169
(k 9 16 0x364989252421291b22a51d2123d5214dc484a7a662668a8485331373146ca4a0c522d071430319164545da6e0a8a3a3d4534cc1ed031a6a386c84cc9b962908c521a1a28a8a38bb4c43642bc6ba42394a291508b41d294d44b151121514a48365494dc9886ca4a4cc4c5151153141ea9b8a1a120c6839311314543ac7a929262998838f52129289493144d591151a21a22b81c457364484548d929c44c6b98a9a84553125e4344252551c5d0d30ae0a94a4a283b91251cbb094976998908a2a122a411254a3a7b85094e1222a4c51210794d4315251526c94a176424a8831509182a3825e5daa21769083b9824a44d18d0bb484a39330c52441dcc110912f2426293307d3ac7a85da52a88ae1312ec31509454264154369152846094e18a53c998a38a735c4bcbb14f20e1dceb36445434c8a8f21de6089114f1ae6c962888948365294fc094916285070e6a1a4227e9881d8909111dc284b394e22a4348ea8e1ea1ea909ee41d330d11624c4077364315091cd2105383ca121aeb3853c65474304848d91cd8f11d51d290909b2212949330d71eaa894744435c244a914f364485454352f1670d72969487744c93)
(br 175
(k 9 18 0xf23646b12221a4dc770491f4488891ac44d290a631c3388f1741ac518d311ea38485031ae50c34d2722c28c3b94a16f44c3154324e14a4d48ab06162998c19333644d4344d90530ee31c9498a4546b1670531a21cc1ccf54dc1ac3983991621d2907310e4789998e5d824aac890a6a9b8365352b2868848399b2528688f51422b459a527b87a8730609ea9987729c3312709a4a42866c9a23a4548908a9125424998d91764488494e22a3a41dcd94d435c758890e5182424908448d69482250d0894a4399ee4544a47b84848b3643989a03ea520faa28a51944bc7307d31cbb0731664cca717425e6c9331371764ccb112551c4843acd90bb425290d71d68a83d53329d1118c2ca36458a4e18a4842129ba0644c31d150b111228d2910d24e6c8d618a165225290d6252588588ee24e28aa7889364364c74cc51499890a4e2422b2818628e65253708396229444a527b84cca521235c758328e6538f61ee092a6e5146312741cbb28e1b223a28a939760f549cf712729cb309491552418d2111528a4853709b9767aa8621a6984dc15d8314356c3589ba6a52d2123a1ee5446c94b4942c48aa7e8184dc68ab222454854a1a2424456911551449c759b23025943ad110eb49c8e8888890d6579252863d5294cc4b08e87ba5e4cc4246ca2aa28152b4a6623a3ac578a89ae90a1a15135ca287b92f4cc1ee9791152c1aebe9090f54cd4312f1ea538579330e63ac53a7e182445470d741d2912f26622a5152944c93)
(k 9 17 0x1331b244c28a212a8a422a21ee3652124c939255f4c7890913151514ad9334d456c1ccd9266528bd8bb2b629ca596f44460c448225211a2304388c61cc4294f484848f714e0af1823655135c509670895f40f28491d1cc5151324c24ca78d11ec484849451ca0ca548a12944fc3194929614e3d8a5aaa2aa49a22948a7850533304176448f70af17d49d291ae14a62a4224e2e66b9b21b2a2a1a26628c28d4f20626669886a4e3ac4249981aca32067b849c4789a6c88191218a514479a612935c7588f2c4444a71ec4c48e8c502a4f514c14d1d4cc2669b881a1a11694a860ca69850d2949c4b0759152124c42c6b393347458c9994349c1823450d1334a49b88f5442c69b929086a862c52714e458960e9152364848969289289298e1a2868849314541323584ccc11a2448d914e948ba0e5212948689093dc6c842a4a29ca506ba2a304848849b21ea424a74446302a51d4345447b9452964fc758888a1a3a99a524544548f24d47)))))
(br 73
(br 157
(k 8 16 0xfa8e85690e14e72891169121364989ae1225982a2505092428e81dd692426983b9223983bc48488aa66b890afa5540ef1b5092422a4ad23c4c4424424c51a2304524f74748984890944448c8f0f71ae2b44d4d9485610ad143264474e9142454424a91a22123d47598223e908d9053887204e50732440a7484d92826ba8a15e424a28c106094e12d871091644bcf714541c52477a8e28e5244553527e338428369a6234971cc2a44f11e15e33830473152539070ef0d121423ca921ca388e94a568888c108b1621623c82b56d305210a15141f4242b094e246389b26b8194474f72bc4c4ad0468a92bca70e91f4224a50a71692c4d739529)
(br 145
(k 8 14 0x14f1de10e3bc8f0ab95e6b86b9031de3386b8810e65383990d0e69789798a2ae388ef0a70ee21d530cc252568bb12935c489312c4394650771ca18a6b8ef0d751c7b5f41dc1dcbb0548632b4a715f14e3383991d129236579ee0963ad4705daa61ca5889ea3a439160ad55c38a624bc8489790e51884a8e28e338b304791b21caf046a127b85691d0eb1cc3e8870652bca704fcaf364908538d93044a41dcd92c44850935d510409ca23c3ac670e624444c759761212ec8489135ca1)
(k 9 17 0x7b87ba362ae1b91f11d29c3dc8f11d41c898899ae0eb12e16648902077204d716720e3dc5da361ae1d635c812365388d88da0e35caf0af15a15a3b88e9212522bcd709f9ae3dcbb1cc3f07326623a4a5331b24844a5433dc29d572bc4789a9331dc898898a2a526b81d64594e35d0757c2942ae5388514a14e45a3a2444a48f8aba3a2ae48872890933474f72bc41cd31312663dcbb0a8a524848e90735c570c50578bb47d3f2862128a91315122615a8a8d74d42b47289a8772eca0a361528e88f8bb11d1943a46ca3635c9aa7a0e22a42a4454b495e8e88eaa21642a4e51a608116223d5f27e47cbb14220e364d74a4870f50fa0d92129494a12223a3e8658a72944b10923a438949331ea3642ec910698a95148e94a1a684a361492124448a898929474a717632ceb0d918246c54860a3a146488a54343d428c7aaa24786c91122a4d4d751c35c39455c9f9ae5786b94519c5985694e0bb48498945143304549470e9152304ad1133943649e83ba663147b877a5224253866be846c485092261d88692147414e15243876a286706735c10a3043887a2b4728bb0ce35d290848851528e88e8ce0ce2ed4704290e5684248713f2bce510927e514d71942ec3383b8cb1a64384294e1292c4474a294e424d720414e84844a4207495a468711a6608910a715e6c8e6b38225211b242451484a2628a36436521145242848ca09916239a3a1ae888a28d11b244c515092224086b8908908d73648106c90289889a8a212292408d14756104c9090f4338224c121214e6c9ae14ea28850871121f41948495e728b38d70a3584bb051473424428c12b52909129e1122b567088ace33859d8f4742bc908d93dc47444d672ec538568a751d1b544182568409ca2443ac849132ec11a84844a42212408b78c1242949ae08121ca92852f)))
(br 67
(k 9 16 0x2b42b51b2ec5388494614a34c2ec3945694a519114a428c34c5a4a59469491b0f70a74a4a88a8a365d8c612e15218ca19761529aa8a23a394538899ae1ae9a869a8a0d335d111ec23a5388485288126a444a70ee14a8e82a53f44cbb07d0d9212a189735c0d9514a89092ec948af3ac3dc6b9a6a98394cb1d6142458548ad11e5d8a718e1962a4474a718e3d8698a70a720634c8b11e31c10946cd32ed5315a949525cc4a468a8615a365610a951407697aa65d8698ad25c2a46c94e23c364c718c18e3656114e1ec4548483da4e9488f28d470810c51122a4d31030c60a122c42a8a1cca711e1221a61cc72aa6578284849ee454628b114529c4799608f244568e51b25181468f98a1ac40d4731c31c286538b1132226509ae153424688b128e45454869a4231d1d08b1521525395a22a51c688a50b126a569460a329c449131a672a529d85885190918ea3858a3e15e448a38d71462c4579b215e15a94851a123646b9ee152424425210409522c42a4e947428c5908535ca7053ac2344514e909095a25e5188e94a1b2538c61513648486ca42252688b149c1466c8910d949474911314484589110a33642b4d10772448d109112484205291222c4a92ed23)
(k 9 19 0x17609a9462a4bb0849462a4f70394992cc28c912c47711222c36436456916176398c719c1ca588d708651c8f0671210ce3e8304f52ec28c8a8bb0bb50c4ec5da8e49d090a18892ec730a9147424a895a00fc692ec979b24749892129412a224bb1321761ccc135ca7061112a292122a14e849511ca1cc29cc70f40892a51d10924e484a713229459a3a458961122c45241169ba424c51d2bc18a8e8890e929c5902a2848a89b24c86c9121de544c129c14e579312c4364a51426b8af89e94e2527291f2662127b91e08d24e1ae7789298e2a44594e14e518e511ea38448f71ae31c3bc3bd1d28e49c9a8a929c598ce15e23c262588938af365330578a3364f708f224a39220af1dc2c86292e212545032a659d1b21a48c18a4b8f734c0253647724e2c4b30c51ee21a6c94614a3451d2443146c91d112091314434d92bc670c12a2484a70a50a72bc20653912102589ca14f1ca528a792212e84851a4e3ad4707798223442846c7714e4b84447910a4a8889220a798a888a71534d43b9232bc15e6c89729412e399426ba5e13140c444c71822a4848528c132c25cd304b8b134c1de2a46991e5781dcb11b25984ba8e1b26392218a18e518b311214529c9489e98e2cc671642a451cc508498a4846894a12e358578a928e448b10e908115251d091623042052129c2cc518485492063bca715f2bc4c49098e91a3a08f1372528895e254364a38c50d93dc970579b244499123252484888949820c64455329c2de90890a521b2b49452944a4539426b8578508a91d235c5784094a538549ee1d258814a4495e2a454c2a48929c518b3162948848e931ce54ec7b)))))
(br 82
(br 133
(k 8 15 0x3943988099a13e2847490209b204d111e0a3152908d913b0a911f3946ca52688548e554c204cd0d9274b104048f08091e3d89190e27c47c7f2a44cc848848f6538539091cc0fe8490107f2840e68094e3648b01012a4688d94cd571dc2662a55713e429131424d8548d928cc70909591214a4a109095928494889404404a91d24242864d52913a242a28a293a13a93a025049085148924225274902284e50a92028681dca909f284c732c2ce99831d131454a431c9489f49d3f0a19ae4fc50d091232aea2a421531dd3536431c72843a4e10e9f8930e541c41d2147cbb05889d8932a4564a148418e4844e9522242a4b1132a0849c9d161485291210714a42a4c70a9244484a10c72550910913a74824245ac2073485530aaa429485da7e20e1dc66490a4e175485612124fc4843989f26cc7364c5)
(br 79
(k 9 22 0x7326e49ca0b320908ae42a7e27e408938f54d4d921a1351021cc949b24054513a3944cc24654c90893a7e6c899a22274bb16216209b364364f52ec4e8e54a4809661ee1411254dd2128e3bc9f8e528a5d89d4243d4484d92a456824e6c89d033912949764047b95e1ee4241361fd2112748cd908524c29a4a4889b25a4b11292b42c42cd292bc15e9491208f1c494952688d709b9274d42de6c82ccd929c49d331269085389313a7282425d9423a48489096212149c4e5351ca15ea1a5213a24e2e29ba525489b93b26a242a793312149c4d4d113540cd948c3944ea02109089484bb0bb274284a70448bb484394e9044976274a90893452904d49ca523c89d2c44e449c47a421528689993a1662ed4540426e3b84e859a523182bc999094852706312726651455344204578771a24689a9520ae819b2af89990d13a2c413a868794044d4408af1522224e9b215e1a655479272514242a1a120ae2ec409ca1124e89b9521a286a5297849d351333441425d9ca4354732c0a391648826c839111074a4630e61ea9992710726a919b208d0fe49c8b284a70539450a749cd92124044049504e4a28fe2093512341ca10ca2260e60f231abe51c9b2ec2740fa4e87f11e94889a025498e18d1132a42a8a11122a65889b9d24a53903282c95344474922ba82763283b8e64889b09228440c891520ca63850a528481c5290a94247493a11616c3f84a4891521cd090a90fe1ec3989290826d291094944fc9d90948c4fc59a4e045a6e2b8638fa0b23d8730b3204272d2a52908909092b21129d93940c13a3b82747753d35364c5)
(br 73
(k 9 18 0x11e1ca11e669621a24a4af0b1121212688a926a394cb09d0a94a457c6694e5982722c26ba422cd29314434728949de21a4a82f952344434548e51a26585052914146c8e89d21a5d88d86899a2068e88d9ca2364e88f11b47cb151c0b38ee8d8f72ae2264853f0574cc8f9760ee15a698d72c411f2cc8d87795e7b87290e25cab90711d51cd1059a6629c7b82bce52024751f28e09b46c899b20e60f729e2251b1ec1cc8d8e20693948f2c4424424d10894848095a668334651361643b8d71e429c22c733652109723a12a8d87740c6952908fa124a4ef11b1091763b96623621c194772a43bc598a92743342a52111b4050d3155307909d1a22a4849a27b9662b44b86594626c538404658a72cc908951526c80ca549665788d8cb34c6b840d1b1a22369a88d9ca15e9088d8d11942444e8808ca5485691b51415a318e60f72bc53a1a6687284e8949ca58848477136548989221ca508a29353a435d1105f0ae1dd0910928a0ca5483b9666c9762e214e4d4b311b1669083b939434424ef11b20248419d0d09d4a4a911b1352426c8a921a4a98a97813125483a6a14341c9f95748421ce51ae22286976196568af0af056962519a21292424c4849ee4e4659661093dc58884a3e21c244d90b1152a38d73341769084753946c22c778b34a42a45999a2744e42ed212528490d31523)
(br 67
(k 8 17 0x4e5210c5364938a9962ad829d2140429d3d0a1a423941123bcc556c638a90cb344a2a520d11a62b5530814749394524a1a2949ee0729461ca89a520f62bd5328a8f82a4b10b13444042a4a331c2726398a0a34d49f8e52865d846c53cc718d530d122213d47cc723a81865872976272889a6a38365210ee0c615a1a65d9020632ece532c778514cb05da36242a990336432cd32541b24086ca36274a91110d94848088195e2a4cd03b95210234c20473146908518a73bcc50d30b128c579a29789481ecd913f0f66ca42142849112524f4c509f98a8f98e3445686896219a18a4848b0c619a5894e0a912a628cd2bc3644852928e47c728c709518e204c532c1626c84bc458a1aee49c9f95736454cb14844d49095215313d1dc1dc3291a6c98e1522c4e52ed23)
(k 9 16 0x1d42b86c99635c2cccd0b31965383348f1b235c17c3b88b11e6586c94e5884e894a121352445c426aa9aaa4e4b3364364a931c424588e90d716650c2344a85c533245351621374248d88d90a272538af9164cd2108b14510a3ba7e6c83f88b14e5b5112ec4445982b851962424d11331031de688b32bc24424e5999a2bc539b21626b840c484999525785791e2664dcb30b11352cca70af1452425990d28e9399611628c1666c9221225782cd2120654c484af4e42429c89ca6a4f4a709ca428e84450321aa38818ef1391dcd731424455c6696307f5143154f13549cd90b098a8483f8909b2548a39a26382a4af0a31a21c4468d91dc8195e0891b25785792e5489093629ccd08f8f7344d30434a9099ace729211a60ee6895e18c2749b94540ccb10123e2023b82757732c2b88fa6e2424e4a28a2939364849ee1622745788f8fe69832c32d676752707311a53820293a66272b98b98ae1b27b84cca940c364a70a7444cd2cc2a42cc15e9c9528089d1535d4434cd25214f4e51108112a282272489012ccd91031523bd090771b21b24a893966204549091091528ea4262a5e13a1964591359c9a9531b2484a9054a52689031de34c1963946ba4214e818ef1a60893944a447952364d12c419a5884cd012ce3349d0cd2c219a8089aa7a5383293519a6c8d31a25988488894e097067194488954d419c8d20e6c89c952344c70a912913a9a8810f724e458950cd3bc2bc244b34242a44948f92324e6c877859ace8498e04598e35c94a724dc408b0a3a2c280a4226a484194448e65f45489098e1124089d40cc54ec7b)))))
(br 73
(br 148
(k 7 16 0x1211ae474d72723ca420f28a8838d72742b44f94713a45890915524cb06b93b484d3075996548448f715a7786b913394598116908aa0c0a726b8e91b45981c415428d3922474a2a4f89c952628308e506d2642425789b10e5484549f36426cad34435c7584484498a06d35c811362b52111d15e1651b4d73944fc1a453d1d15a909161d611e579522ccc1)
(k 9 16 0x265151b2524305231153a42ec4d5011228888a9491150ef4ec44d0b4c44ec335474e43349f8ef1a291898a5e1de8885689d08f3948592f47c48c758cd07f1de6b8a1a169091d5bc1c48087712c0d7224c125456a420ec4387714e8e818d2124644cd7038889304988e92b50304fcad1a44a88993f242628909b21e49f0d310e20e4f83c8d31dc2f901136688568d909f3044e4569ae5d87a84d9a2095304af1d62ae8985787294e2b4cd139072a4244ccd03c99a988909766b91e12a1b24f84a9030c527c4c8ee2422f86c87113e6884c8c529c48c1c43f8770551ae469823440d2578d73348f05799a2ec3647f1945706d29a0f54843341dcc14c47905d8f222a3049f079245110909ae12135c999760b6234c1364334454534cd2423c8d95243d48e9312a4242a095125e48c8991512147489066ad20c127ca90909a6728a08668c15a4d70c13647112119a11d304899150d719a908d15a4ad0d308ead2608e53a48103dd01122668ad13e35c3348f9a6282152988599034443a5153049d54c40c7a815e9c969304689210f74cd1d03d56727e4e47715e3dcbb18d14f4cc53d211671eeb6899a3a2726c99a0ad4849a8a493515a668b33ac21c4d56744c282364cd1d64741128e8cb4f49a83951d2069c8998669a6a7a8e07a2444842a4912720b32454f15a6682a4d1122578a39d619a1a6a79ca1227a824549066aaa3dd2120654425cd10873951d04d88759c2723b95144ca38f715e5da5e0a88a7484818d14743a4ad16623a578e518110e5b4bb48d1b))
(br 145
(k 9 21 0x668bb12135c948728a48f53653511e39450c479a22a44e92915a5d81525d8ad272395291ae5185198a33428ca721c20622c4846c92a1632b68d9214d422d291a2439962cc2bc15e9ca3a29c5249881b2a79664899a1666588182cc2cc77112a9903244909823441d62ccc10eb16d3144e51d4849a82bc599828189c929166658909b20b99de9c8b9966364cd0af11e2ccd11d422498857931242608872520ef2bc2bca910e688689290ee2cca339440c2a64088192a2527794e0a73bc3b8e52bc3bc669466b8f60c113b2447a8899b25984ed3907b966a48489b2668609ae139292668d91ae4a4a30f50f50625493d4951226c9112621ea8e8eb08d8d90fe4dc951ca244d72ec292688669150d70f52ecd94d43d45251d2a457c9b9152160ad545290cd5bd2108b1ae21c1aeaf83fa9e51c8f15129d0332c6301d29893a13a889213041034c49d1314d49c92132c6282bc50cf5304898a39d6039a723d9ae1ae3d4d954c30452488922182578bb07d364444f50c135c4d45441f45d55136457d4948449c89a7218a5449896d26a2bc1fcf5152819969b811272a6e15e1ccd90652a426ea1a2a0f5484728a922aa99a22a249c4949a97d2e25946909c92132c6b88a98a3447d06529e2b4898d76042a4368c10cb182345151631a254460a22b68c6888a42274f54a49f)
(br 133
(k 7 10 0x4f8d91312ec35c4cd131cc6683286c97621cd90f22a4cb06b9964e8898e694a86304a915a988d10a9952748908a936454c9087105daa6748fa226749251f43051d065a866b8e50872a5292044eca98a994247c4d4cb1b2a386688f03ea3a12e8987292135c28ccd2056f)
(br 79
(k 9 20 0x1968e8d71ea9b86588f4c44e52f13326e928c08e51a2152a48cb1b23d5290cb2741ea94840cc135c758659031ea8e84ccf523c4947a93a13834d3f2523bd271133d4a091323a5347293122a544a48e94dc1ea32ca5afe24a9b93f0f544c8386c8f550d291210f74dc40cc1121182a88949b23952f1131510d1365371ca2928a862850d213044855118f454688609b2395294ec262545131b25249486c8819962ed2513b4549d03d521152608d11d20aa6c8908f51d62428389087a90330472a3ac78a8a262525a4509031b25251554c364688f50e513b1b250d150d9494530d128c4ecd30d91d28189fa4ea39021525246c86c92f0a9484629130d718a8a87a8e92ed3709d92115214351d4f09d2b449cf50a341ccb03e8691b4c509d9ca364d14a41ea5d8a793b2626888a8d73143151354d350c52a22661a298a2a3041eaa49332729086b93b3644e46093540434c5186286b0e25790126244c4fc9b1ea26a2ec484c116644ceb0628da1963c8fa9488984da6e3bc9d91e1351491eaa89964fc778c107d34c9d1211de27689862a7e0a33bc57d2126644d3709d4bd6f09486989b1b43ac8a89b2041a41a5a91ea9084c92a6089993b0c11226b84da266287a8772ec35cd903e8f2364d154d11)
(k 8 13 0xe511e22c779032fa6b88192251c4746bade344484689ca1a612259aa64086b86ba8e39490a524dd011533346c86693735c484d31012744dc6b92132c4844dce53443bc548e50e534459a529a84ccb3292202688ef2062066b8518cb4842be4790728e4a5394444c46c8e91a63344b1822451d0971466b8539ca34435c29ccd10334c26cd11961a240ca351c47c6b8a9a2649c9c84a8971029089b9a218a152484cd1a28da6a0951964e5210eb1391f5030c13bc0fa489661823350112120268a229789a8484730812265d8409b2136668d154c1764ea220950bb365350408e634d211ca1a681a360ad4844851113a102778929524e472a5213a314688a319613a34490a2223c12ea99021011ca9a9111ae34c3bc5498a94a7604a8a93651b08f40424a6c93a139364549762a6335111151b232c54a520e54a4454cb1272ecd151c87))))))))))))
(br 106
(br 136
(br 137
(k 9 19 0xaf93b18a2628092927c9783b8d712926c9310110d26249468a664ecb713f42d690cf1413042e53526668a3a3c86926255450899982050a6a2e4b524579098a7e2e299ab223a0d298ad209f2aabc93a26664aea0a12dc5e8c51762d44e8599032c41263155921626cc1099a6a136678ef17927a4ccb713562435c5d84e8a9976688b142c15926ccf1332dc284608419a285ad23c89b8154c493ea785e9352c4284ef09d2c62ecd14a40f2588bb0b127c4ec214a3266146a785eaae628428bb09f2d4cf2e52d0162a796e9e85b98a4040da304778a516a5b9374a426a5bc77a524f86089aa660ee21c4d4b71de31d1f0d11662d2778c74a44d4b68c54053b04394610d26cb713b2cc21cbb13b2664f8508a51221766485096610e62824d1f176314c15c4234a98aa9de1a23bc9f14f136868284ef21d294bc27c564a10d32944d89506d2e407f2cca109b2c4312ac96e16e5c84d8f616e9d8598b134c79049ace26c8184d98e4899e19e25277a469c81664f44faa625a1653f56427c6392316e18aa9a7210e29e6386393e11b54cb34a453c2753d1591395551f0d712d27c285394a44b50b3bcf113b18a55c9b9290c54fc2a64f8a98aaa3e5b93b19e42cc715327e5e892a0619e2ecd106796e27e2f50b1a6172304c54b509)
(br 88
(br 92
(k 8 14 0x20446d1d3bc1943a8554ac13e1e445aea0650fa4f858c6353c554d44bc26d250c68ca1f51d40c26a2a97a29215127c5987d09114c7906d26c27c27c8703e9165b82b8778be29c1464f8558c6329229a96517509f1462446d5553900aa2b8f22dc539162162dc194538da3448709f1660da6890326c54c9f91e968a489f91b1f4194811ae43ca30ae4f84a49f1fc35c87136136488ca3c83288a03505b1141e902344750228d31e43897a07d18c2ac8f1360c648c948750752acef0311f54909b1cc4ec65079065245350e21d41ec4d8bb1464093e11e0531ec911465e83f85314926c1e497175292479a22a817c6b8b70fe5182b8870fe55853c8726c1fc518524598ca26c388f24b45d85da7e4f84089127e5388e87911b0f248848a7e16e4c4d10794a4971b515)
(br 100
(k 7 12 0x7712a0ba0634745512a1ae21c9d8f2a485243c9d62f26b818d492dd1f1dc57c9b1e44aa3a4c40faa48d131a4c436aaa1313bc68a7a9c810e3189b0eea493a09aa763b83b9350f21c44e93e0e22624d838a3a688388a71a236a2a1222625249e9de09f116a48538da9583193d0da2ea4ed1d0d71d4950a487712a4ec9f40cc1)
(k 9 20 0x5649295507f12a9c92d04e939254408ac8d11d438829d3916e989d60af93621c8116a06d0b5344754e438a3a1823c4f515522a2545d8398774fc3c46d2724b4d703296a254a50b69390bb1f44d49116e7580e6558368950ee2855f07b4ec5b47d4e45e84ab2a6b83e8baa922444e8c125a9880fa4d8989229cab2048c49a2a5444a8c629226c3699e35a25468a760a7524914e426c814747a8720244a307718c7f1164f8ae8aad25444cd59272498fa126388518910e227c7312e09312b2ec4f8fa13e2683e8ca1a23892d21c4e48a96604f90357c498ee1d48388592e13327245460abe5b85a92f2724b48712b33c9b4742044b428459a729a94a06d3bc142779021de07b126778c6a482924d87f57c51c872762725b93e2161c45d97a6b84f8369491473bc9b102099abe4d9822ec15cb312b2662569691d06d5549e96e13d45421c77a724b49d9a20bb16e3e83ea762cd351471ae0e243897071284bd3ac5241364f9821c49a89d3d47905597613b14a1f8c1880a761a68e8c62ec254368ea2ac1ec318bb1569a85da7e5985d8d31361368089c92aa48166988da4d422c22c26c53922788b522aa488a859a762d2678872045d46452d13a0754b5592542544ec8b4e52b11d08726c6789a95612e75824c9b35d0309e9e209b3c4bc96a11d4e55907913a245811820755644fc6326a4f4438438918c6a4818d492ad1506321626a4753b13921c55ad2778d21155a4c0827c5982f9169a85a9a29d89c9151f43bc0fa1ea6a438988a99312f42f53f11517a7789f88a9de2f5490a10fa2f477a6a6b82dc4d46d2cc26a4f8974ac5453f15109f45549098a6a4589a86d22a4f4a49de0ef2841d4a71151f4bd09d16d4b49c9a27583e89d0752cc5e8793d529)))
(br 81
(k 9 17 0x2745a8a52049493907a97a2749c84ea12314528b20592046101dc3f31469a724544e86294e2f4274bb16417aa484a97614a2165d85d8c6958294c513681a122160fa4542c86527a4990112a31c3a89d1e4910590af9ae4c42727585b9ae2c84e9eacb93b29218e4785b87f12647c4d8911ae3d4790c71ea1d67785b9664342a28a92d16a5e8b4a629494213a149454968950bb123454eb08aa3a4d85ba763d4791791642743ad2d4a42743f89b16e25a5dad21632d421c7584a9363d42d53b1e426ca111a295390b70fe1664e81f4bd0f22349789d2ed0934426ca889f07f1de2dd1f2124b403c93e2055f2521a226a4f96e10a55843d4721c7f2768a81fcbb03691f0871641b4b717a17a9b9de256408779660fe0fe4f8871364ed034547505ba563bc3f896a1e0870ea77a2a424344439768581d42f4958c6858458369022148696e25a5244d90d2760ca9a8f61de4e44590e5382f421c5e8b74b4850d325a368554491d41ec22c9f2442443d8750da9c88186d0872f419436a561d440c3a8bd24509314b902aa5640c1d447427cb90952dc790d121a2a86292322c59ca388687960d6327a4c5390544c5216489035d40c48502e5030a731c27d511a22a80fe4383f93e1d4b91221dc5b8f28a8ba85d8b73ac9d8a527403aa164884898a2944e8aa91a959832960d1172274b713e21663ace0510ea4ecc52a22ad03424c9)
(br 67
(k 9 18 0xaa93947429c20cc520233d2b0c52125444ed532928f884a5a22a5444553b27222a7794905e92e3bd3f0c717221e14e9d9de40c5085d8b71de68a5a22a276509031472e52514f2164e492a3a115276a986290b4fc1cc419de0e66885553f27249a3e109595391722d5510ab16a2e50b1634a48f8a12d45b8851722442e4d329c14ab48912ec20c6985e8b91d42d4a71768a825c911024e49d8a117262813681a2a47c858c5176a785aa0295ab21223140f2ba96a1de13a092a498e1425ea2a0958b71e481942a8853a5a1422549ca0223a4e44e4b52520bb3ad2d3444d42c84b45ea5210a4a9420b2488124a14e431c628bb17aa49e20a75d42449d0a12762dc53a2a64a7a23e0ef4ec29d1f13b18c8d8f61de314a7192172678c71cc27cbd16e458538cf26c1722442e4b51925395618e3bc9596a2f43994e404314858a71841725390b12e42442c791d44246383a95616a53a3e16a0954745c92e0f660c58cb951ccf109274830a113a26c5285099e0b2558244ef2d43149509b34446c5a93921623a46d1f2dc848274ef324930b52123d4276779722dc20cbd34c18e22a6495628e34cb50b51fc6788a851c9da2a3a97281ace11616a5b81fcb929c2dc2d4bd0c929c930c72562e44f85a8b918c9b0b510114e0a7474cf18c14cb91070c64249b58c29c314c713a0b9202ac8eb2d44985a85b98e2166888da923bd8320c16a6784188f2e44d90140c2126289496a16a5c8b734d4b05593a1fc628a723e0a12f4244ab1352dc3ac8e96a1de6486488496e68926095102318b913e0c66897626a3bc192498bd05a94e14e5c8d72ac3149f09514e3ac848b90bd53c6b976a98e606ba922cab49e213e3bc498d14e435c8e8b917696849a1213a16a4990926d7305a9de3d42445ca3a2f41364fa12698424cf1562e44750140d2f)
(br 60
(k 9 16 0x13642c6786093e274528498cf202598525512f43ac8e8a111d404858609012cc2dccf14a19e42cbd5d42dc5d89d4242440f64896a136608678eb2cc524bd04a9a25b8344931662f435cb72842d49694a0b726c8a8c114a64a7a16e4a448c2f41d4839722d41fcc127c1fc1d63a8ef1364eca12dd151392764fc688c14742dc59a7223a245154cc4cc4da5a0b3284488b514a23a5ba3e0ef16e1de25cbd1363d4a14a49308e96a2e44cc8493b2dd0b09114a12618c3a9368084ad532dd5f27e3185c8ea21a4985ca524d85e9662164a45b94a12d2952315f0ea25a4989992b18c3449596e0c62f42f4b754c2f4388630fe1d5230b94a49f2ec4f48e82f4a11152cc5a92d12d29426e3f93e25a4cc9c9365c8688b33d48485e8b9244cf564474948a513b47c25c508a542c6388e9091332520c6609264d85a93a23a4a42dd1f13a59853c930a51361362dc598bd1293042dc7509d1fceb1729993e05449f474b511d2cd0109116e16a3e84e53525a2525289111e25cb90bd1228481fcb33d42dc8483f9724d99ea584f83047325c4748584899e2749b09d07a94226c4a99e23a8096604fa462ccab8b73ac52854cb712d1824f8b517a0ee2549109f16e52a3a16626cb909596e6b9761a214726c3b8eb2d44a8bd14217a6b85094a23a25a3444b9d63d4849661592841592724da3a4ecd12dc544c907d07735c9e84689e96e7583e9a21a67a818d0d26cc124d2f)
(k 9 21 0x9108a8b24b4c10f52f4688124a101a4853c44758d304454910d71eaba9515242ec538751422cc628a48ab0ea5a8509a21a252a720f12849c8d10d726214e24ceb305290525751a24e4ab10a055936638a488d29c344a14545299203248526cab0429565c899826d0d1de2f4930ee1fcb70429365a85c83e82dc9307f3148f90a1364688f9012acc12cc2a624c598ef0f52f4c111a324234b929c27e18c859de1822725a9262ec818bd2444243447f10a0e27889488111a1942044989b29cc10f10b32e4428fa07f2e4428931025a81365383197619438aa21ae3a84985e9766285a8c14049127c1262a2324ab17a488a88fe34c1fc2ac9113610d4c47a92616627c5a50d214c10c11292f4f10b91ae9685c8499363ac6b96a508558f10a10f51d629459122ac862827c5911d20450860922a4ad22d43d5510a54b42cc968cf1763c45e4b51a42842852d0d710d4c4759823452909b04f936608688bb0a10a11dc3a98216a5292609f3047f09b0b527c1de9895633c1f4bb24539029cc117a4f85e92234452a1206d244122a893e1824284f903424c91752f0a887f3045447a89f274428244488c529c67857cc12ec558b71b43d427e558c1245750488eb5d4a10c51842dcd14e44289d0e43bc628bb1010ea1592dc85a3a3141229ca7a16e7a9822744e457c5b9ea4d44f49ca3a2743d4314915244e44e45ba7a6b9e22c88e813e9886ba66ba8eb27612b29d1d3040b71d44f49b5444f53127405130462aea2ec5d4608ea9c86b89c8c52446d0c11762ac853241820a24da721826b8a54b44e420c3a88b12e474acaea2eca489d13d2143688119209b2023bc858c92ac29cc509ca3a4f4bb13a488b693d0eb1ae50a5a3482dcb314a2ac26c5b94e54447c9d053c4996627c5b89b55464891048aaa528bd31418a53a5a0d14742dd2d13b2620d748c39a5a6389697a8589693f2925440ea18cc109254448ab2274bb42495))))))
(br 142
(br 132
(br 151
(k 8 13 0xb09264c8f24b86990e2865b4932f455c9b0b32544ec584b4a5a51c5b51f53c5444ecbd1471029693e7b95260a4e9397a4497918a4989f1561ee3185d9524883c8bb544304b309940549043a3e146ab8548ab4ec28c3154927c2542647912e204b30cf0b73dc8f821d1f0a75448105baa29183e8870b7225290b490ea397a9585e8438bd2769484b4bb1434ec931295bc2eca493b5442a2498498fe087514a89572dd1f1231562cc53c9309b25abc85eada28e5454933c2dc324a31221566088f9762cd0134414d5bc5bd3913e34c9307709924c628cf524948c687b8ab2246283e8894a41ae49a8e5ea1a1562a434c4f98a1a251c438598d1544cf0a31520a91dc9f0bd24c4d84f9821725584894a7b81fca30a3314598c140503)
(br 123
(k 8 18 0x4483f98a2ac67843972244254bb0438a34ec678ab054a762928592628a2ac5d89308728cb3a8e045a92538ab09128d231612dcbd13b01dd3725a4eca914749c51c244a948d4927c20428c8b314558c11922dc324608a72053b07725422c42c7755c254255491a41dc51851a765485b8a30b72a44ec5181b58d146a09472e4584bb4b42a65b8545754ed1f0634a295722ca8aa613215a2dc970ee24e12c9d88727cd30ab91691829d0b1cc2a629eac8c61ccab14714742c51cb72465197a95827ca38a716e28e5197a55c33ca98ee24d0d02a414120d231fcb91822f4554494a53144ed2b27c0f69d89f34c4ec51c7f0a513e4b4c517a518548c508328e5c85c94a67828c224bd2a46092605c952528a88c655812d2b26d03)
(k 9 16 0x19e0891c44ed612a2344b705e99e4f8598cf4045250b0552de404859470a51668f94310d4a49313913b16e8f8a8a8e42c80aea19e42c62a5a08927c5983895210b28e549364042a4810b32642f49110b1261528f848a064b44094aac8122628ab51c2dc2dc4885b936a391231a4b47511f1032ac49a020d147c8184897aa88515572868589d8a4a1616e42d470c11668085b9012166295152c42c14e9db1a31a18cb708fa721b4a092628e18c9d90b5142f48094727c29c638939762165b8c50730b72951f09327d2d59c35c26c9188f94a24c890895e42161e4b71d412e858915445447f09123e5546095129c26c8f8a50f1182604a710d24c47c819a2a382565ba3e40c499274057525447c47d532a209131c68a1611f4ad010d1068aa620d1f11f24c122929272f4504a185e8c5495490bd2e6292af95715f58c2f543096a8e41c2255754d2b564454678aca02818af88587f20224c24ccf34451cd30a897a17a4b52b0959068f8d3126a98678b923e81885901172a4a9621651c42ca8a8a8f98110b55d530bd5244f82441229d9125e93924c20c20ccf1761fcd10a99762a69485b8d124c29d3b14f33c808aca16318a38c51530c65d89599e42c2dd1f27663842cc718a2e442ca71262b25e8e607f51c4985693681ace438534a3929344ab84a8c74ec498a788593b3451f0d112d24cbd11f0a516e0c7216449a29d89d8438d142d2d0bb24c2dc252499a25eae21274549b85e855a4e18a9da8e4048f84095928e2c217668a5a8584f81ec5e9224a8810c72ac3f8d70bd1a2aca46a485b8ab0c50bd2ed231472024a49343418c5d45d4b717551d3b06323e9189d93e23e55855855a465d8a19590bd57c8f8a4a9e23e2f5470b09554eca899328eb3a16958a882763d98a2ad471151fc2a462a3e18a454314bd24c3150140ca3)))
(br 120
(br 149
(k 8 13 0x438bd2ae15612e20d3304b50c69a8e05e8c64b49f63c31c588c49562a44f8a3a529d8ac8549592ac294a3a5210125458ad24ec2ac6307ba2a2ec404b127d530d10a397a8d89f4bc1c4488990d226c2b2349620b51c45889b4a4264ac929294236529472245499e1462643dd611129184c8bd344b388926a51d6721c2e2448bd3dc294254895a589044a765882ad6916213d5a4bb16929448c991a4112b49312a412d544871365a4584a566455c638ab9761829688f95225a58ab24a50b)
(br 119
(k 8 15 0x12a09b42c4ec8711f2acad10b25252826c96a1654842c9529c2ac54c858ab47c34853ab21dc2ad3b2d448cb31eeaba2a43c9993b0f75d434440aa22868d834a725a9291a64988f8448c8ab24e49492616a9d9622ae2ae22655c9b08b35c5288722446cab9522ae1262c53d21645424cf71a4948b19290b15442ac4395142c2b4449ee9d89c8539521462547b92f26e1ee152b090b44c894b40aaaa64193915324c97864d531ec870872a258c9c8b34ec4ecab47cb70b103e94e0fa7b84b1624c829c990e22045890e25234889851a2a29c7b897962ac84c8f724427c539152162c5690ad08d90e4c4a72a4bd)
(k 9 16 0x2be10e2a4cf28e4cc9d89d9462024a9130bb0871cc318ab0a728c4f49992926d0b01cc930fe4ca0247c968bb2161324cc9302693d2ec678932a424c4c8eaac812aa0af212a265511524489394723ec487a8cf25a24c8fa720bd1064387d13610e5289305ba362a4f50b347c22d3b4a44b44b49f11f2ac4cc544b3a5e46c8f9260932545295911f21c2f52f33c12654a760c212a2943d45509326c89087164112529525b824cbca765649489ea3e2f455d2d42d713441a64c8b72a205a8854f59916231a5a4832a5132864545896d132106549511a6ac84f8ad10625e1265494e15234d4704985694e4396e948564b10a54a44a89e8b21362a24a93223614a5895213659c9b89f07f17b24cb744cb3026d0b1824a92925a23e4b4a7885a8e50c22d0f2764385b91f2da2024f85ba8613622d0b44cc704b4b12cc9d95113d50c69a7211f27625454894af2b3847c8752c2544a4a91329e827a878aaa1643ab22f2132a89294bc2ec4389316e9c8ac8c12364b4a883d4872364b426c4392d4bd291911574f53917442c22c870fe10e6385485a9362765296e1761fc8093e899a2a989e8bd0bd09f3dc5185ea7a2944a827c910d280951564455890ac9662f4b10b10c71514b45aaaa16617a518b115631c5a89e859ac29d8f518c2cca50cf0fe689323420ee58a722c634cb48b10aba7a7b84d28a4b42c51b2a535)))
(br 128
(k 9 17 0x689762b418e2ed490ab12a5d99229c8505d8c7244a50953325b82a26499921432463a9218e819122cc2ecd115a25631c34cb30a7166628ad265450c51e416e23e264934cc8d92710d099ab2688b3159264c4aae0792be979430be8688791d5592f2998605894f458c28ec0afa9aa0609328e4c8c083baf224d351a20e21b4122818b218e4485d48912658cd156429c18c9911b24c49c890893454914912694a8a07729247cd115927c1dc8693213659aa25a84ec2242949140c26c5589305d8ba48a92a28b10f2b480952dd3347c93849c8f88fae6ac89496e324a384cd7324d4503d84d96e24d59312525570b34ec50c22c9b40c51c49c81840c85254b8ab210326424d0d6242244989789551d491493255104bc852ac4985b93328e49d7304ad4d4cc24c7555c1f495a7604fa9a5249e92f1a64ecb112f16255a06b498216626447c49ae21534ac64947276a485589310e2c83c8c709b18ea48da09918e678932763b82657507d2cd3504cca39269a82cd492a69d8c71692925652b27c28ec483caf223e6489da923123243e8912924989b1352ae1494d4932762dc4ecc91dcd108718e1754cc9593e18e27d5316613657c9e9330c94d4ab0b10972d4558b30b524ccf079192282545892d25253b40d15)
(br 104
(br 156
(k 9 16 0x930872a611297a5a1527a89b2dc6724c819571ea998252b389996e4988754413e12926c7a96e4ec43926a382d4931d42be99a7a05cc6759c949574cc3b9492063f82947b0438c9224498b72765188193b2466384996615255a3e2461664989b05291224c4583c8fa1264d96e09b13b2b43b9461468f86494715a4990e20621c969562764b4a394927cb11510871534f4772922be55c2364d96e52446d4709b4b4439261522be4f8a990e2ac255472467a85ba3e5d85289307920624d4303c8fea882e4914d41fc528c20b150c6d11f0f22a8b70912ae3d49b06d21e0f263a5a1264d4438890935445249d93e50c5b96a11624c2ec4583da3e51c8711b0ee22c911571264d9526788f841a0616e3b89b09b0b72b43a824c9b16e2d4890792653d0930ad31c5d83f9662dc2a6be8b726d130438892ec26c7f09b2641dc4f8b710e4996207d2c44982a8fe17110c156649232762dc552244c85d92218309357c4ca8e2a29193b1375c47928d15)
(k 9 17 0x1335d4b18bca361722c428e4d8b71debc85cab20bb51c2245e4b747c674bc8872c4a94b424c4388daf24893d09305d1761672acc916e448bd15a2ea1fcb109111f1762dc5e912c485185e9222c4990968da5ca2a1763125645da2647c2dc8aa7a6080b159c67a8e1de8f84384496a1365885597285a5a147224c111b4f44ecb7851851851851a4e3c89b1822443312326a4ec4d892c182c4791662244d8994f40fa2e5350b151c1e44999207758c969460cf2161fc4710649c4d90eb3a2aa489d93d02c4b91268a94b236ba9592922a65c4bc94922a968ba95912a524969829884393b13b44c5246097a09326410e2dc6d2c42ec5a8e2184608498778ad28e43952162528ac851d5932a0c2bc961077ac22c2aa952b38c896154c56454a922163bd71171226609129685491309914a1262dc4d8b52c41123094620e20ea39611133bca94b426c9e982c685889da262ce2dc58a5a1614b4a3455290cf0872ec2b2878b327c5b8bd09b09b2ecad09f2e4206588bb09b42ca30cf2642b41fc4990b2ac21e4f89b33c266c691b087154156c6a7a0aa97976489290550a492e5888191f1fc322a488f8fe5c5350fe5249692728eb3858aea3c82b4588991e53d09e97a3245c92216232448848859c553245b849224948b90b90c9224488c226460c3f83fa7a40c4d57111f2f640c5eaea3c9468a8558870872ec13e2dc554549e86492a19212a439291854508107708707724c4d96226a2dc4bc935c40ee4ed4962424d590ad1228f824c7d15921c4897a3c8438439621dc21c5592e1d612f2ec8728c4d9120491f44d85184990e26c890e2948519725a85d8254b7156448b913216e2e452d4927a2642ec85ab23c84f89b1269792930551))
(br 100
(k 9 18 0x2dc2dc38929665410ab2544084aaa22522ec5ca922162361127b89f605031121dc26ca312a081b027b91f2ac10327c5524c6283e9721565daa21122e42954509523e0369127b893514ab11f2ed410ab09f12a7b8932362a21ee4f581514a709f27613e5583ba569892226611b4cd411572ec6289a8ef2569e84bd1b27652c2c5035245250b1790c5184ac93d2c2a283bc95a76525292a427613ea8a8226c4ec2e5031412c4245511032b53504faa295821d1b081aea4eca4a826384fa520a34ec428c74c51513b25612342c7b8b4a36a4894a1a292c6975029d3d31d1503dc8a93e588ab40c2dc458ab206097936a493ea89821220d245857c1e53b2a42a49124c4ec7709f28e1ee9d95113b455350a68ab27677aae27a0da29d3b31c5444ecc708315677a3e15229c6393d2a213e8a85593d22a236a395123e1dc9793b24460a9209f52455855a8e1ee2a64cc6328e12a4ccab132499294341ee3088903693513622a51c9a93e3c81e4a313e548ab2c40612a4f75841352da4eda52ea454b112aa881ec29a8e0a67b8950a783f9127b91508321c53cb112a558439461ee079314a31dc6388a8ab1264d9220892c4c140d39)
(br 96
(k 9 16 0xd21d42b25884fa268a88aaea27ac484acb1292b483a9721762e4868952b2a8827a42cb1226b495227a27a538b70b0a76999372a21573149e889a2a47cc705893d2a424c9518e4544fa921121ee3b85352f29225e7b8a6a8e55c3dcab24d0d051cb11ee4f89d9660999522543a93e2d451cd3166498a38b396634d2f09f1669187b8a396255a069c8ac8bb1592664d90728e2666b92611b2ed3d2542551f0a4a7a6282c949454a589e9151231c44d95f15948d0316ecb8499321129c8448bd2ec18c22515524aa96224615226cab081b2e5549c93e15625c5497a2dc55418cb92722dd530bd2ec4e45450317a55d0d2927b827cf723e59c868b703f9ee1ee498b727a1528faa622a47d2344d410a9085952ac94709d8b71e48998e1265985994909724c524a923e28e2dd2d13b25a4f84484984b8b72245394735c2dc690e621615158425c892dc42d070e23e97aa985155917a1ae5b88aa7647d2b16905e90f52c2f4f725e49825c7baa25b93943529)
(k 9 14 0x21c9d877a8a47c7a8568ef1369682f51b4ac4b4778971330870e296838a1e4984fab20c20c21de879274ec1de294614b47a96e0b73bd3906b8872f47a94951d61051a6649c8d9390a9a269683bcafa26a2a821262f5310b505ead217a1562f559036936184b34546908a92d54c1f5491229c84ac3ba5a1a622c3d51b09b27c96ad25244ec5987ba929c9522761472369685ba725489c9532a245824c89236a4898a8e2ce51d414540e28a8518faac9511512d451c2b49315928ea4a5a5e85b8972a247c7a853a5a12e5e9492cc27c598455472f45656911627654a569496226a2d48685985593b3bca884585848b51c918a540c868c21ea3bc8688a84f99e3dc5252340c2a51f2440c2224a523e54a062ac4f9ee28c23e5ba2677840c8a8da47c52a6a244122369ea19e86a8223e2ec26ccf0d31164b4a3048a2aac896845a5654c868ea0a31d54b14723e9782148a95510d2eca35444d8a315610a5b9de27c9c8204b72a64ed1512d2a45450d3dd3103692e0bd4ac7794924422ca99494b423e51d0307920606340c6d11f1564ecef15122d3513628c55943246368a39354ed850991365985982e69ab425f50318548c5da929c8ba969115036a6a96a72a096222a1660a996e969de4c44b5471b459c584f70d35141eea88544f7454b703896e3c8b68c6ac210a28ca09de968a994522aac97a09f4b43bc8f87785591277a5ab096e0b497aa992d51cac8a0a562769895243451c062ac951455494a4b9)))))))
(br 133
(br 120
(k 9 14 0x2564d5594b4bc96951418c7785698e2a418e1265490e3dd454a4a513b2442ac5d863915136a4868a520ab16e778c717a11f2445e848a924a8d22f49d91f4f49696513a2aa515292a42524ac488c75245e8fa1a20834a4958bb3dc2a495054a525194a9885289581ec9111eb195622c31c8718eb392b14a2b2204404a54d49884e88b2444c4565152523e9461155252312b1522f4489a62662922dca312d3449f8564a314d4cd2b26d270a30449062b4ac96e31c296779691365c4ef1a25b83a98e948911590d15c49489697a0a52b2ab98e5d863863a5a3445e8a18c71de94a2a09eaca68a021594fca98bb16e98a2615225a5389491f1454ac28c95a5a5d8514b892a12e28e25c3da8a54851c47c972a5493145b83b8988a38815249514644c1d41d4950872ec5194928e14611243a569685192b0ab15a439134ecc713b2ca2aa4ed310bb52424456a2a18231c5d84a9461464e8638408875c43995a18e52a5a6884c8a91022525684c96728ca4834851c872a44c4810811cc14e4c95aa2856ca311a2c24c84389890256a2a189514988ab2924a47d1a118a2c28a9690a352491068a5228e9192d2625254d2f509)
(br 128
(k 7 12 0x2b464a8a5d43c8609090c12124a8438c2a76524c12b4bb19255a6251c5b84894a4aa8a1160955145aa4e9aa562261133052726223e2929592714d4a54511f091226a28a14d44a447c94a9a28aaba126382922455149ca6913056a9a848a8a6a688a48949133045a5330b55450d)
(br 132
(k 9 15 0x25a1314b549097a7e48c48c9f92a1672ed13514594b89310b09ee608b09229285c83c8a5156ac86485c8994b4524910a71922dc5b0c91dcf7064ae22e23b9460c918a16e224770bb525451824c41122dd711829692a15628a5b8baaaa8f8a2860851902a4834ca294e2ea5b85b9462ad3b0ac92f1715d54547c102ac85b8628b643d71043ae2518c126296952958409230d753c1064089158d2325a47ca79272622865bd2f2ec24a53c8b51c5f4244548ab14e4988992f48ca3a7e2e22e2a48812fa51d670a2a2624a1eea4a4630a8f892a764fc1ae498c10c12dd290abac29682dd134c5530630e6264538a297d25e1a6a390e2ac102245250814b4a492926251859452557286928519251121562b451922a88a72049194716e1225d80fab0972b2a8a14630491a521612ca40a5a7b840844aa2244515312552b2f44fc4acba8e650c939231554c412210296ab2524790968f2b3859c4d9271714ac811490574ac910c94c4a30b38b8ab2388a3051967224810532b228c449224389d9610a350ca29310bb4fc54c2653f2ae5682ec56a5a4da26638ba89d8b623e48c930ee31a48c948ad0810ee23ea38ad2745c449d4918e98898aeaa68ab8b28a30ab2e24489d4ac204498b7081564bb13b43c0892dc5d89a2f44d89351c5349d8b39716344384993a654ad0368a318e56a529683b89493124c2ec5c4a30894a45597a14649d5709192b2042ad475245c45252316e15a498b297151d2d454d1)
(k 8 15 0x16949c18453d490978f73046498111325e256648d10a925e60ad2b285a8ea9882567b842851d2b1a298a5a2b23c97225614668a4e262608d75443dc325692920a526244d6924e548b50b91ae136608a10bb3452d4a41ae638b113d4ec5c8b28558b74ec9a92d1360872ac59c6485d8bd15648821c3f8c61dd5128c4cc9b49cd122613b32426d490a321a14f2f4b49622849104acf7524c1149226244d103194614677840829d5f214968a12767b88997a1472f42f4811a258972988988524969134c50d16230425a608b93bd5904297287946568b113b4ac9384b9ae514609312f42da7b85b89911e5c85c8fa0b94d4870c926c2a689a6268821cd104ba6a24c9897a9f85882565197a5c9131362562e5493bc28cc74a515))))
(br 148
(br 122
(k 9 17 0x5b86d4e4429a22f40a12dcd116225a5155309f2f4550d11624e535027c2dd393445d8b11532f454cc73c49a85e8f2c48a905babe4bc918b905995226a9c8c754c4d4b1096aa607f54cb33c448c5497a5685882a44183f9e2544bb1721764590e13a688b30f71a65689b12e29c59952166508514f7344589262ce63822d2b0bb1ee548b325e1425c851d2f3442a41fc9d2c4639560b13c428eb49390b14ac1a424c71262a289a9452d24e47f2a414ac695128a28a59c850b115f44d69049a8a369a20698a121c759522e428478ad2344a897a1672a418c8731cb746c0fa2ec2ec55a8a4b4a89ee2d23c824ca117612e2ec27e5d95227cf121c224264bd33c4d4284a92a2152a297217a1232745589f2ce5d9a2025d330fe7892d27c4ac5d89f3441232ed330fe548459692f4b107931d070bb28628ab1851cf728a9189d85b9461e48998e0f25987b8b90870832244c844a820732b421c830fa7885d8f24c4bd04ea265984d85b860cbd96e44a26152ac87931d5304e9523dc5185e9321e40625b87898e1e231ca917a44821c514bd2244d8a3166112568a51472654101854515a4485693e28c3c89d166a885b851848cf7615410e22a4b90a94c52b1270871060831fc4b8a32940da54945234b70898ab2245198e1664e8126a29ee28c8997609b12e28a4f9ee29428e548558da4392302cd671365ba2614a519720872ac5149f07d28cbd34509)
(br 128
(k 7 14 0x1312cc2cc15aa2a6a8983ca1a26a16a344b54d463a2646c1a218a121a236852cc10da86aca04398e44ca1049aca868d20b36142262a625d453456521a4288989e966113113214a510e4d4d127e28a95822c599435149f860945345094ec49c6ba921470bd96e564a5aa649cc71454fc369490a50a998e89a6a1394d52b05a93f2944ed272120aa9e252844ca5514515090f121cb73451f)
(br 120
(k 9 15 0xa491511b056a8658c28c9da6a20e6988d96e4392349ca310a1625092f13a3028d92313b24c2cc4c51b11b34463a3e4b44d4958d1068a8a7b82a4b54ec4acb118e8394a0b743c8f82cc931568d820d4727e10f4f48daa60a746d4321c5454b10709351c43c4993e13e5584990f4ec4d4b711548cb110f4bc2768784ed8351c5b92f24647ca33ac454176454458b518ea48d227e4d49590f18e22c4d47b93e5088a8879de49846cef29222c9a8a918e9686089a96a09b1a427ca11234b49d95209321c8b13b4ac1ecc741cd709d92618a24d5915b27697859ca690e0a933a4ac4990e10e2b53b514bd059cc7554688b317a0c521c5b85489325e5e8a998e2cc2ce5b9a2a28aaa968f8234164992f411a68aca1a28f88f82ec5b2f44589d5ec5488f83e8ad2f46d0fe7b8344890368539325e8b194331c106548ad13a6890e16e2a65e93f3dd2d059d3b31c59cbd0bb0b72244e87f3444bc9328d0902beb896e0aface5b92625a0a52b2aface4f8549430872dd3b344918568969062ec1065b9260852dc9b17624cac91f21c21d6726e0a921c509ee5e8688529ee2ce4393e0a51064dc4d93915a5b83face1264f96635c21417656d4f2ce4dcb727656491843a3e63aa625e0a54ec9f0b31ae13e5e9262aa25aa98a28a9a5aa789d8854bc4ed5f0932f4126438a31068f8a995f26cb713924e35d233bd13)
(br 132
(k 9 16 0x274bb12f304d112325e43c8d95216f25ca893f2968685b87954cbf8d327d670a32a43dd6f0a2952348979669584f8459522cd3f0b313f2a4930a305ba86a28498a3554d10938b621c28d6711528a8998e9d831c9fa2a24c3150d60450ca28439523ac62433c5495a5982263882dd135855318228c54ca38b7182282438a719eb398e0aa1ee16e4494a2ec498a39822a624c24d472a44e86785b926274ad34414a5b8c50f224cc48528b92822ce3457151c2e4991473050d4b43aca28a393b24644cc70b305349796e59a9e2b229e2b443a266390754c5ec3dca68872dc9383daa228c96843aaa688548b32aa14720caa90e28d2b47c13228c898468a592f1ee4b8a71465b89785b8a7156438f70791322b4a351c29c468b096e1e4518d324c18d5852d2e2614106d2a4a15a2e56d0935941122e48751498952308b38b718e28c4c851a4613222463a8e14734a92851a5a5489f21c398990972ac518b306d0e65680832dca3a8a4395216e1452ca5b8da1cc3a8a32465ca821122ec518b908904b9124387b97621e3c869932132518c2a89311042a44f8b08538fa25d2f15928e25c890890da11211295a8a7b897a626083049f0492245144392e10e558468872b40971847d1261b4a3344bd)
(k 9 15 0xf2564518979131313043c82e4c12b242aca1564c4524b9246a882e4f72b25a854843ca928464b0205a8a3154b91522ad39052a262826b81e4978ab2a648cef2e46883c8f70a50853dcd10cf0b93dc899422865185ca5e2a852c9789b24629cb92da24cc105ba8224e4bcd10f706789f1e427cb554497828c9790a2a5412e424ca5982a3a5a13e4ec688bd12d1423bc6886490a56459c698852f4b90a11d635c28427cbd0ad8c10fe4f85097aac825c9f0cf26cb32e4790c109b1aeb38ba18e27607d2742156d0851fd2734426a48c86a82345474b459d3b0d10a7184bd0ef14f2565e9425c93105983c97a31ca1564a312317a13e304509262a69689aa7609f2f428c4f850ab233c53d2343453c33cbd1614b53509f4ecb90a296313ab284d5530b948c5ba5a26a24c5ba7668a2602154926c9f08506d2929693b2e435c14525c398c215a519721464c8712f416a10d2e47f1491722dc9a93b5149f0d717228cbd2841ae142569310ad44c5c93e6489389194709b2dcb907d2842145ba8a2ca498ce8b92f410e939231265154907d0b726c5ca622262e53b344f703c9421f42844ecb90fa4c52b0438b69f84d45b4b41c43c93f24c2e4a482857f2922764b91b53c2e52b15a16e49c499365985184d8b6a2649851d6d4b41fc3e94214298856d3b2e4d109a93e2b421c6b85093ea48b73bc564958bb12d2a24f85d8fa2b212643a260f62b2698ab0974d451ca32465c8c28559232e52713b13351c1549317248cd70934c4bd2c515)))))
(br 145
(br 120
(k 8 14 0x1de2a44b4eb16d14aa7855a4e26a122688951354bc9ea6215f2ec6889c8b14d44d4b71332cc4d4bd27e7a8a29390bb1392b26289f9ee9689c8c728a55c2724fa7e92a261262dd1f13514912b4d427c9a9ae7b85489a92b494a89622924f4950b15642b21767aa5649c6b84a8d70d72c5494b5070b10ef28c1461465d9d617a7b84896216a2ac4989f18a2ec639aea48759320ef27e28c9ea8e156b192b56428c4c844b122c63bd5944d1508f0c194d1445d462a825184a8c5176ac85d8c50a728e5ea5e09f2a25e8d10548c60e635c8d2ec629ee0bb27c628a712625a25ea292a13e2ac548c10912865e85e9472c6a2862aae7b8234549763148fa269f8c72c61dcab88aa6e8984aab24e46b8ac89917aa38558a88bd2ec60853a8617a6288f96e25a5487f3dc27c558498bb2a41dcd10d12dd2f54c544628ba92f51c51897a3e45454417aa89761522f56d28617a29c5d8a3314f74ad09)
(br 122
(k 8 16 0x41c9a87ba364f41e45649a9a2135344a91352443dc68a369c8488939350856045e49127268a82282564b109f9494b48d896a06608588a49a24d5310bb0a39820d12ec408c114eac89d25414e49a5e0ab2068f94608d1e4cf0b719e27c688939768981a2518a50a32a46305c9525385c9765ca564fd430bb57c4fd270bb2a44943a8fe4f8488bb152558ad093054a7e13ea492b50c3f8ab24e6082046891a6785046889123422c4f8ab49c28c489525e82252b18214a688a91461fcb73dd09)
(br 132
(k 9 16 0x4f8758c52a44c84094a1032f45292216e0b751c6094e23e449510a38bd147634a2854a5a5d8344b71524ec3fa3e176435515644e85555917614a14aaca825441ec913149514118a22a2a227cbb2f455c931474b4c722a2cc5e84898a18aa08d106315624cbb5243451f14709cabe8a84898a11213e6289313aa8a061061cc44840d4723e5445251524417a5d853a8e28e9591f2a2408a485da5a68ab223e224a889312d165504a898a0bd544488314915242f5414557528c2dc9589f09f17b2ec9c8d156c31413e6297a55c2925d92640d510558fe24c2ec968bd27d4705196e1cc49a3e1221fc1dc3f97614e2dc930e667a5e2a631417620c4999e9f8498a098a33d5b09695327c2ed3f1392cc4b4a309f9ae498498a996eab93b4542cc33cc70b755c535370b34fc54cd147d130ab0bd1565d8c792d0a397ab293e1165b817aa297629c5584ec628bd25aa293e28e2f4535632aabd855aae9f87f055d2525a9f95228c28c1a29385d91a4f8ab0399270bb2458d0811266b9470ab13e3445391a5e87f0b093e6283f8b195514631851a5a54a920a29472dc51a7608b2a29d9490ee318518e62ec4ec518910ee16522c9f1632ec27c732f455c830831464c8458b19766781125e8c123418ca913b2dcab4ac2765483f9721630e22a24684593b2a4b91512c25693e1511475849f3142a4c10488c127c5497a12b2e4498af906314cf15111a32420cc113b2a4ab40cf7)
(k 8 15 0x1765189798222664899851ab244c6792f34427c2ac18c778a110327c7f1767b96d2b24ed0316e2da58ca09593bc55d351425183c96626a4fc77a261724e48682f45ca824ac2e429cd75242dc813dc2728989c9ae2e86b9131e4c1026a4f8a106d0fe14631a065c8771132cd392c42b43b82a942504122ba85193926a9e91331c17527cd717244d3f1350eb172a4a5603d93b28224a31962172ac93e151302588eb09c8fe2ea55d352e42e54128c4d4a88b11ee55a0622617235d49434c909e9761262c255ca30a34e43c9d61767b84b43bc8191229249cf728cb913b2722ae759272c424ea08b72be2729a828d39106a18b295b2be5858913955d1334515))))
(br 154
(br 120
(k 8 15 0xab19e27231c2ac9504a98e4c94a24e4384aceb09e952152489494c43ad3912721c1672ac9e9764f4b29763dc9ca8e17651cb11392cc9783f86d1d65b9ea14e4cc2dc3d4ab25e4b4bb0ab2c44b4c51312d4d746c244518f712721c564438588873ac691ae10e15921c7b8d2cc84e8ac9623dd890912760bb2445e9ee4f42444e8b521c2742e85e9ee348938b313e35cb10ab10e244989421d668a9216a1a69389d9462c4994542c45482ac9d19e2c421c6ba2a27a92ad20a924e45487127265612a211f2769592756417a7a85a87a976438a11622769382a4bb18e6b84e95127a25a5891f2554941c4545884e87ab325148d9520b5274458b1404a89310c51761ea998cf0b2a3628c97a8e54421d155a41269d8438b158c49c8b1275455912f10122c22d4723e1eaa891b4e50f)
(k 9 19 0x142172264489a21d619e5caa20d12e4a912d096a725ca820a89725aa621392ea548628628ab4e4913242641549f10313210327c912c42ce4f8f244c1de3c81b4b140c3bc6109f2064890e04f9423f96e13b44c25c2b4b913e5885e84889f2c55912625604e8d2b49592c4a104ac690bb2e42e4912c5494c4046a06146488b723e9c85697a5ca820bb524284a4863a26565712c49c84e90e1025193d22627644c27cab2442b4eb0eb564146818818a11624f972c0828a5693e13e5888195610e5b82c5032e5410ab0791621623893e14e2ec40cab2441622ed492055102b55f24c244ab11314e9d83b8a12c5313242ac5445d8ab21c5b8b309d27a1fc21c9307f1262929d94612652427c5d8ad192c09627589d94117926419e2c44ca722dcafae2132b08b083caa6c485694132454ca0ad2898162398ab3247587d4c40ad25c25c792c44189912223e5d87f2e4d145419e9c95149428c24479028cb92a248833c33d132e43451f1263c85d8d10d147ca90bb1ee21c538a89268da722742a268ab20d10bd24d1b52449c1e5511525888984e9a2a085491b28a989ea0525272262ce6792b0cf1262ad1f09f98a2b455a769c92223e3dc27c638ab1592ec911ae21e9385b85b93e2844884e9762cc2ec3249d2b513514067a3e5290d07b25e24c5b897b06126a985b85bb4a9da269c89d1e41e416693893a5e9c8132a29392944e53b47c98852a1a21a40cd717312f0978eebc84fb024c8206afae6ac9890930cf27c5b8c18cf21c5ccb2aa69c89ca768996a29229248828412281932624284c92724f89c850a7e4dcb194317957c6649c98954ccf0872dd1304393e1662064f8b99421425ba262ad5919910e2442a61664c99e9c8898b71ee2acc929213eaca8a1a22662dc27cb51a2272568a344c59a7619213e48a6216a28e588ab04f962648b70c90c927228c9f4ecd745501))
(br 132
(k 9 19 0xa332433c8096627c5b48196923655c5451f24e6884e9434fc5d4c69312b251cbd0b3ae617ab29572761660b32dd6747c33c33cb8a3e23eab88997abd85e85e9761662dc4da2627c2b25e9472a449aca2f4ab95128e1568f85e9762a27b9a2a9827cbb15647c2f47308f92a598a98b31dcab834ca54ed2b055a0251c7b843849a266784b8699260c9544ab47c4fa060ad1768996f2ca5449894328e28e95a7ea28678932025f4a89272b217aa38b29514ac544958d147d491490959a6a389d1661512ac698870d10b31465152b0d1534b70b32a22ad6d47c40c44cbd09f28e688a28d143c2453f29208734d2b33cf50b719e2da34ca495347c3149f24e16728a9f91f2921469397616e6b8689030d124d470b30a997668a1e9689586087b869a8e7a9650f74ec9693e0c527c4aca52a251c64a7e13651c678ab03197633c2ecd31721222ecc5524598678519ee27ea3a565483045591202e912ac947244988224b72044c4224c1102b28b098a2b213ed2aa25e8b28698a30a52acf70b32a2678a895a1568f8c940d2505e9260ea56c5954d0511dca48ab07d077244234732f4bb04b9321263a84997a1261265ea8e12c5046096e62851cac8812f42ad030ab102968968a32dc28c9312b55cf70504a6aae5b8990c62ac25c28a065bc40c9f09f5250104ba062363f881ad214724d651692f44c4a6a1e0fe25d570812021e5490a0947224688549022652d33d0d)
(k 8 16 0x4e4262a495106898229c2dca91669ca361454c49ca1e067a7268a260f74c444ca48a0972192344a90ab19e182a3a62b48ac96a09b0b930452a829683b8609ae998b7262499471491825649694e09f304528a1093324284609562dcf7075182093304993145cc6287ba065245052d2e42a43c881a82226126b69a21729899e9ca1a1924c5251552564b427c5485ba5a2d298896976898528928968993bc3d43bd2d2a51305da2668892a62bc83bd3309b31417696a7aac8988f524ea484b4d12569c8988438989532dd132924ac92a3e262879e226214212b26c950b312a344a546c34498a762063451f1ae2369382d5652760eeab89e93954c2fa535392ea5a43c5410b713b2b29c84f93213a64a8a68816a499392cc4d8a313921c4fa06898b48d70b4a9a898a496949c24e565492d428e1826bae62dc4c45b94211324d570abab2938499275253943501))))))))
(br 103
(br 133
(br 137
(k 9 20 0x4fc4d44444d45ea2a4b480a7e1153649292d54cbb13f2a6908275352c6434129454202a9a424354f61c53c485975bc3a42a5092220e623c8890d4044048890d58d3f0485452029f95347c9702a4cb15a21a5a8529764f84f93a1cc2546890623a21226a4053f2ec2945489b23a405210553444d8830832b49aa521065c884865252359530e62741cc8127c870a29a61922c49b0c915a4e8358c9136868cb07304f8e6204ad16a4181cc9f13a438649352a62a69284fc810814d4a9ac216122a408c091f515211331014bd0d109274bb1dc25e8681cca548426686a2222a4742c44e8ad152b888ea4214a80a6a2424d51f0acae222a9a8b1a220e6808999214353f25d67050894a12a985e90a4ec8892f0bb13c0aa2224088a9335845954553c54c4cca9a424bd6710d274770408971631ec43aa61ac28a908ee8f96e10958c4b42e511111159159444b3a665d8478445311113249b2fe8686298b1112650914d1754f49082a49b2e2534294994b49aa029f98e15308119250450cbd5149d865a9a2a5210d10948c93456514127a5e8748c90bd4a53502ec56942c08c94844849a9962e25d464a768a820c4fa422be8aa4a16a13268a5a28a1529189f9292f4276a292518a28a2b454c9f276528c94845345851512d5d4d14244a42a64f8a94845fd3515313b485451532765ca3a15217253d592a20bd2e5410a79422b25484fa5a9485a8bb1362dcd10cd15248423ccb3242e4d9434f7)
(br 132
(br 105
(k 7 13 0x23e53c7b8495454f42dc4444b9720be2844f9762b42dc489453dca992e25e4389693b12f50567043a8a9e97a25e514a70f11452e4408a52a52b1591022e4204b70be97a929111593142dc5c82ed452044b88f03998a4f84797a2a4a54841728888897a31549)
(k 9 20 0x2ae45845a9e28a4b492852a7aa58538ab1722ed4916559caf8bfa7e524ab90622c219722046298715230e4f8d106314559caba562525fc31d314fc9b0a29652051f0bb1a218d8b04b49f97a344830bd47d7708323e2ce55c18d454ac5f095b025346c94511d594165514bd18c256baa3ea793b0c511f0b94ec5482746911a24a54a5611a6884b8a92f4b705496e1524f843cbd2842a42f97623a5585595a16e2b45d91a2524d8ba08f08b4ecbd10e1ee515291215046695920416e9d8959ee1453dd4f0aba7a53d1f09f29e4d9922982425ea7e1929491d24a4b429c2e88103b99229c4097a1b25586495a9d892a3e27e484688c556411f3344398e27e5645844da5a53c2e455a769087b9a20c714e198908539d225d6715b14f614871213dcbd2947354c28a949490b8a7e51428a9293129e5254b2f447c54c9e89709eaa64389f1ee5e85e8f7524530bb07b9362ec630872f421c5c85e94e2ae334ac99712e2991695831843a963dcd10b915a2ce4b49892b1ee4e8568f21fca482e4408408ab1725b89e8ce0ab5644094e9584fa924589592d08752c544a0895aa6494e9131256a48a289694d17d515672969f84c48b12e11e48a7a5e8b291d1291ee8a88aa5a2622527b94a689060ac92b14cc1866aeaa99670a68c69e98e1454fc59c9690e2764fca713f14e25d3d1ee19a27eb386689dab28f859d3b4f4c70bd13d13a2ac5da224fcaca9212d4fc749750c75644fcf729e4f85285690e27a8a843aea5644a4f73447358c1564ad4f2c62ae4bc28a458958eea78ac9a228a5342fa425b858cbb01fc830c6b193e22c559ee1760fe6682fa426384fc98840a92b18cd2424bca705f0ee2dca78a70bd20c2a453a3a18e4f85c8bd18c18e5c9b232c4842f490906568a492f0b0a5631cc3a7e2b28f8a2a9e5d90e1162423649f2ae52421c204a71ee5e88a8a52426889083b90e334c71cd23))
(br 142
(br 153
(k 8 14 0x3dc9114e2b207944491242a89411ee14a9084a99a514c905a8d27884d8649ee9485385393e2dcb114f0852f42f52b3a45514f0bd22229e748aa0aa295570b3ac65443a4a889555c4312b19c48458827d112762f4b91d22a2948f20b72f4d309f1722a453cbd039ace9d8a7b1e2cabb9ee4b8548669922e4156588d10ab1ee648a912d31d211451521765e9d217a29496a525684450d0f11dc435530f727c12aa99712425e82a44444a96ea795f14e9584d8b73440cd4455f17a2429d92d31d31)
(k 9 18 0x26a2f453c9a9492e4688a79e22ac8689a94f47c2b44ac850872f413695a5a52410722c551522b53b10f08310eab93b25c26c9da621294ecb289da2a5254f0908790baa4243c8b15720ea884d4bd3dc484b78f730e52a764b47315121e4b4438968f1116418ba8589590873444aa5a39a3ea984c5652922f4968ab2f4f11152e4a29490b929255cf70b91e296a5628a1e25e92d52c8690621e0a2a5678887a6a418a28a99e24a4548ab18e3452d47c4c45589709722d3b1152ae15a4c44baa60b94b54506155759d452a28f90d2be276a99e23dc2943c53518e3450f0d153c73151292444a784ad11088a56a48a4aa62f49aa2a2525145c8429e21e288a9620e968c6b1820e4d8a68e65dd212a61529a8a996e2a23c49690f59425a54c868d126c2183c48690a41828a2588748454831c894b4a7916085254868968f1192638d126a39aae0b11453252122a4b4a8a9224226a2dd2d06929c294854ec2dc5c8b512d09f08353c4387348453c53d353c48b1220ad4d45497622a10a90992116157484879062622ed2d10f1574843452d1cca52f44547892114e4b4ab829c9508714e5e8d11cc1cc9732d43066a9e22c488659872f64b42944a8a7196ab98b23e5bc28a7b8f11495044ac8fa6a1e2968d158c10e90a9ec480b7484ab28a156aba9e22ab18870cb08708720d571512a68f85d88896e156ab89f53cf10b11a2968aa1061fc24420cb951421cc714f25a484ab2b41535151f2de03b95a294a49211625d8ab12d29d5714515aaf8aba860871dc4592113ea78e60a4abe908f71634b53148c25c538770bd22c4a89f08f90754ca7878a9629e2f4b94d417a41d4b14f57c21c1dc9713e25422ca54ed210b727629431e5e93b292a78a720e47c41d5f4ac17a90945434d3))
(br 102
(k 8 17 0x55a7e6488114a5c450d4d26a43c544ad484324988d915928227e64a420972541564ac8128416e408ee9a8a089883ba7e6489d31d150c74b4116558810a50972de4092d1369097229c4a89993f1164b44cc9f90216eb195612a116418d310248c9d4ac0ab32495afa2c245a6a0c94cc275152424b426d0f13f48c4b42986b0a75b44cd31276266558364408ab4cc45ac69598e8889592121e548468294458e63252115225a192535210a547c47d1131c2a631d3f0649452b2a9a4255a0209f8970814d49890128241ac61451574850129412e8893214a29e12d56425d4113353cb905ca7e3c8a7ad288889111404548559110b922c4d9b213f444445512824ca5615922a494d90d914e1dd312820774fc4cd4f44436488826d3f285213250d)
(br 92
(k 9 19 0x17a494a889490f15a07b90a276b385e881594928949b2458914ac2944e92527d451412a4102428d924a2a53126a28a0a553c929230811234a4204a55156f14f17a4ec2045d8a50ad2f545282a1850453d2922c514a190a64845856a82548648a92862b5354844cc276a8a9a0acac6256345335345350f36404391691a9a2d52b1a629a27c919061022ae999252ec87ab229a9da420d14cd6509796a2444cc9f9b229e90a6a2ce4fc878b3ac62c6165584692de2b255a561334fd314b51104fa9e29e4ac4ad8544429e2ed211591112ae53c9da429592f04ba42a48a1a822229aa9a2560853645ea4252424452a6a31e3dc2dd3b23e3aa6226ab28a693b17a43c484594bd23e525310bb23447c95a822429a89951426c5641ad6320c4ac5912b1d42b2b182c5634fc9793e162294bb09f0e69d82952b2462dd314b4f104ec9f28643c59d632ae9a84d49d8d91ee4b49f54c43c6389b29ea48638b11d23dc811072ce08341c4b94f10eac8b79673dc9d8c70e91673dd454ac09b3dc1cca484b8531eeb184c90e4d55918708325d4f074942365452764fa7e1764fc50d0728a3245684b8a728a2ac4da561423644d56114126aa283ca224f864a6211a324204d917f4d4a084f92b27e2dc4ba221924ac4fa9227e4ad5753c56421c35a7e638638ab0f727d3b4840e6a193b09a92ea782b53f242438909a610e61c4f8691e44fc3d96212e2b4f72f41e45689b1072c41fc969ee21c9d8ab34515013e18e29d2b0c72ed3f12b1354b55108145464ab23c864a8a2c63244bc4da565146b111169282534968418ab13654c53cd32ae13696ab2958b688d0aca0e408a528a5d85ea6222264a4214529428a9f9024bc4f9331212b24fc968a1aa22da998acaae2665945bd432aea282643f8bea9a5610214945450a522526c8bd1312956308a942484c93dd0d)
(k 9 18 0x26625a2a643c4b93315a908e6222256949a61211cd010959a621e404733c43245684aa024acab0f10a58813c5352461b288813e9f94e53c4fc3994f25c29d3304a97a204588a750c0e64a98e8a88a850992256588a90c94f4919ee0ab3c45e899a22a688aa4a192063a864084fd153256504a94b31c4b8f73640811624acf714ea18c95249691104fd295949291125a0974fd150b2a5652d0f0832dc52d4f0d93dd630444950d25d8a71110954f4ac92131c444539622ee4b8a78d121a31c9096e3dd3326c29a4b450d35296808a994d25a868afa4634cb188886c8832869690d12d48448480aa634d3f0831a64d490a1e16212b4b4868a92553313321e13d4849a93f5dc404a716e7487492d2ea364f70429b212e2dc5d0d92ca4b45d9ee0e225a2a5752544d45b92b08126a5e9d27894a988638b70a71332a44844a98e2dcc925a09a90e254548979b280925030992157065aea6ca8680850957157364830c927e9185d55347c69a421164c49f89f2560bb204102c089fa825e8c0840a8690a52242549351211528084944597a2665d827e459762ae95a42242809b20814a49d3a44c48f85e9570e93144c51f4ac1a68f8f704d49f59464d2b58d29095895a625e85ea424358d0a94a56525e27e8f88fa6a11f17a94a5643426250820cd347c6ca421b21547baae5d8a19571634aca093125e1d29496508b47d0112b2ae879e212b3643653106926a204c49412b290856a521164ac4ccb198e136548730399b2808224909b2254988989025d9e29694a078a1e32427d011cc9992b1211e269a7608329412a418a947c9785285497a1e26c8e919298850cc926a2f4919594542952524545))))))
(br 142
(br 104
(br 154
(k 9 17 0x11b1a523e25e1e45151f17551d7917517531d651629c846c46d392b2ba832a8a3244bc2b5452e4254ab02a6bd9335d5390aa132868f2a884a9790af0af254154f50c721c7903ca665c94548427c2223c92a26452a5a0bd3246390e4a94915624c4b89b8932363c84a8a99371e4af04f8492543c83c92625c5e8fa2364c83e87512a0f22e8559921762cc578ab0b98e62ad674e4175491492f4910790fe0fe489728a81e43895e0fe3e81e47328a438910950832bc1cc870e21d421c790832ac0e493189245390790e2ac81e49315625c54c8d90d4e45909c8b2528888488ea5c96a2ea2ca9c83a891151234b90872941221fc35a5e1224393d2643124c959254f1099843a5a3b84e5750994b4458ab47c4b4a299625a272ba95e032aea578b910e55c96a421654e4588a596a2ca404bca5a2662c480aea0a0abebca4216a9e87628a4b4514ab27214a5c91b5cc4cc5944d1624f44f495564276594a2b12242b0862501264ac93d3c4a9)
(br 91
(k 8 16 0xa29521e4a883c8a94e424d090ea126255150498ba2243a8549625a84482684c97a9487705b1452262a68f8ee4ec2652d2866385a8a91327885a84aa2a1323294524c870ab84c98e3b8558c911526458a220eea289326c1321942652d5143c82648b1563a820c971561e45889b4542647f1525c8588b9156264788968ab0ab4840935d52146c4e4f12542a43683aa720ea7890959414325236aa612a3b8a98a9a861dd2112112a9584989515699a2a10d1e246c930932545596a57889a522e4908b1454a88a891512a3095729622a8784485592a2653908d17a15e1fc993c41564a8932d42c415e36932969ea1211232a44849e9664586305d12a5587893610e8487884a9162bc830892d4a5)
(br 84
(k 7 12 0x10e56a5a15e40c8713663896a369c8b292d3c45945943ea5a424908ca139244819562fa15e90a3615646d2d12d19446cf12557513d12d12d25484aca2289180f663a722644d92a24c2ac4f89b10321c489921222646551425c4d83e8ce22c19c87093038a06598fe1312cc8d82e8b11263288d8651e2458ee0ee19c4989091621d2d2940672445d11225c1f4b113e0ba2948706514a4ec3c88724cb5)
(br 161
(k 8 14 0x588ad2ec2ec8d0870a51224599617a294a49062c42d55918c6592e08714a3185a92e2ec4c8192318e65692612a0ce2ec9316a19624c970b122c7107307119c1c4498f228a1623891606b2448d0930f29684e4419ea17ab992d12125a4593b1962a93e4a49318e3241cc9f13214a569490ad0ad2445a99617622cb11721620b3a8e5649f2ec2545896a294294933d47f060ca992a0e6588990458791d4b9061294f51264d89189189610748c8b05d20c40cc91360f51363c89104b2d4264f156432c10e8196a52821c86890a5222a8d8909e22447124caf)
(k 9 20 0x43c9b81cc952bc770398eea49470baa4218e2e5152122951115712f2ae51c558a54e451c90a1e0f28a88a9220ba789ea24c1d44a8564771593d45d0b14b44b43c8969322ee236a7a2a0f25c9094444a42653907921288a8e0f22028a9920610e29094a0ee498528f5172049b1a9c84a8da154790610f2242ac9415d41b44a8553c42944e4f52024889e9654248d16ab68849150485112547702c4951dd570444ac8f11569092a0791ec3ba2a5784594a1621723c81e57531c1e23b95e7a83b9261331263c883ace2543a8931e42225a8f51541d48b4e48782d44aa728d826d391322364a8a56042d41d4b905510e4a85a9032940b1254552627aa4210f08b40c5d51b4e49109e91358c648588ab172ba81369ba22172a38f224c29224c952268da2a1375d432d1b1167889e8ad13627c5d8891032e421c8194a848fe07f51c1668193b196529230b31762d4930558cb15a3f89309b1dcc917aa282458d09112a3691b28a0794e4550488f54e57511b08b5d418e4a8f20d6154f514a1262942b887185210ad1762e4b28bd14a8485d89513231c3d4ab14a2e4484b33c48d57c5942c47f1ea0712524f90d172224558972d41ea4f8b112e2acb291a5142243c92a1321324bc0aa598bb0ee2c4568a496aab8ba08d1222645d1621225690e2ea4b8a49592564ec4ca0ebe84589108d1061622bc770af21d5708d1454850705e90e5aa460ee1e4488434788ee2e89726c2b4244b30bb0af19c5149159c234244ad25c5a83983c92e3f82d47d1222bd570910f22d5070948e24382b4772364d9262121362a89507f0872544d8994540ae4a89f17a2bc5c9226485a89522a1e22d43f903126438790874243c4949ea15a0ba1acab1892d45e92209140c4bcbd1ea2c427c7916a5c89b51d51)))))
(br 129
(br 92
(k 9 18 0x25a9a93e25c5396710713553c8b09696522d430a715953cd314708d4e4989212a421ca884f91611627243a8e13e59810a9092e17a488488974d45644d4b127c4b041a2a14e4688b2a23144299212115e458a91060835645993e918698a892e13b4d4af81d48318c9f4447904b89622a888588e20fe9182cc369621d53507110a6286295207d27cc907a87322c2b44590e24a0795453522a2d4548f727c122a893514e26a45889152558988a792b5649292f2ce4449a92e318584c5053d394d427cc551c6984ba3e07925c314914544283348b50c5489ad6848a5e12c918f72229c84899a2725889784f9111a6438cd1233dc5886e17a2cd5111519a135245392a220c4599228209645a1219a1163f8459a60d2548f74c40f64b84493e2b410a1b91a2a5211392420fe2a41b49113525c2f50912c4d48a88532420c4883895e29c4d49744427c31c598fe0964b834952988f215126a2a4469561122224e49090e10e978732ce5384891116215151c888f212b51d4b03caa2908438a74bc4bcf727c296a38545112c4908a1ace3dc12c4951126a50d2f25c6365c4c425d1118e27c444831661312224b8b31332ca6395f13147d350af13e64a260972d42cca928a1ee29e98a7221c59d091651352d41e52d18a425111392c40ac8fe27c3f08325cf70a79ee988ad484a5)
(br 100
(k 8 21 0x10e669450711dc468389451fc4295a49824cad2644888b04045524a5693e0cd2b422480906514a504894a27cc509f15e2a6569312f427cb108a8cd2022a8a98c653841c448f624414aa78b092b51c8b0fe1524845243d9431b45dc8b0732a24bca72bc03b15e2f45490ea7857c54a9e7b8a394e2a25850724d1b0630830e212324a4888b18d3515a12a4289288512a5485488314e528890978d615a2144d4a520c388a28fa242448929070d6294a90319221cd511fcab0930c514e45831479141424af09514531412a4589f1265295214f14e548893342a43e85492a2644495686846822a568914d44693e04894558c8329c528ab0ab1fc29c14e3d9315941ed012a4c7)
(k 9 18 0x2ac1fd1b15e53d0d29e52a3658444d6727655c1dc5289f15aa99ee156097434af18e9984a83b895294690568a54f4cd08da7a4385e42a4ab0ab225750d61791874f57546ca69490a713d14f57d1b1569c8bc871112524971690734e4438892b43dc27c1cca754c46c5a4ad25c2a44a9512ad312c454c8d856a722a49113207918c244c514a0f22647f063abe5dc2645a8b151c1fc2d45298a24258a9e8d81623f922264ab0cd0fe19aa88c54351118522a31445447ca5079315710da15ea489288d18a31c3c8a52f418446c2a6698f22ac63a2a1fc3a84345e8f2629450711a6166122628b2434a526451c498cd1322a25e8c50c70c748419ab88c72426294a4486285292218e28a8d8ab1450f232ac21ee47c9ea820528ba58462a7a2b52113b28a60421d6118e92952848668528ad50c2b55108721244c3c88525a4c82cc7914a6281cca193b58c8d92d08734c21c791351a65785994a09314aa1912524b511b28a14e276399662bc2541cd352b41e48d84ca8a5a857c7f18a4d4c714911a1b44a95126a5592212d5245246d14f2beb4852a4214e135524b484fab22947354c4f49a88d2acb113b1534bc4b46728e12e4ec1dc4ba5e15633497a8e29c27684aae2a6a191310ea2855855926b0803b5dc93093312bea9e57c166528514a78762246692614ea9a5e0760b521c4914a14e66a8e10e0ee5295f14e45a360a7a8e1325292b514a48594a54c4a08a2a6a8684c84a8892ac4f8870d613d51c47c5d1ecc72a501)))
(br 134
(k 9 19 0xa533433412652aae254a4a425442dc2dcbd09312e27cc513618a1e551093335090a52a25a84bc2dca5214334a8853c66a265a53306299a9ca221510a526a1c4a8a721fd11059a222224196a3c8388a48f219aa083ca02545090c510a5445aa524c82bd390c50a3a5e4a4a7892a720d6a287ba82b0a122b211b26c9319a48d39174952820f6c79490ca2924295e1412c2564a495e4683499631e15e8d94a10a28a5297a1431ac4b8a5266aba4209515e9083b89b10a254a519a988a493528250ca39370b326e42454d2f126ab852869a4250c66a8a0af50d13034242a8ab29410692bc5045152f24c51d491452345149946d012a42941363a8a54c428246c27d311c42dc2148d18f16e3aa420754c48494113348d732bc11666929212b2856521132a48314852ea514485090852a42a4710baa42988aba825e8a48b52a21351363c8c514a29e41cb54e41512d44ba2613266a6613325ca8a42889720931962bca90af55c22426ca92ae5285ca220af224b503d9722ca5497a16a2a44d8ab94a2ae5ca4224225e2bc174a52a41c4bd1210d3594b95644c85157316558c262bd8b32c6ab95129e26e28ab9aa609b63c578c095754d2b0a7a5e55cb193751c2e4529510fe2d4449390b52651b0b917a2c210aa093524a549390bd265333dc0ba54824c4d952348bd16509317aa29112942f499254f108911a14a6345841392bd21202c698a4d444480817a5254d484c52ca4d5a513109b485751e44e46d04494aa2859424d012541a44d98a0fa1fc51477136529522c22ae929211652aea2824d2f0794844dc958833dca5145505090b71561212545592610124c255492a424ca5024c9526c254ab172295110a9089294af334c9)
(br 144
(br 84
(k 8 20 0x25462abe14ea9843d3d2f442a363c443cc70c505d254a29591924d8cb09b0f2ab8ac94310f2661368d9264d454d234b431c4d856a5a0d248c21cc90bd2dd1b53c25a8d8c71361364988d89b1a465a260694b4a48499492ae3283298a848948629452f49a842aae26a46834a925c85b93504a9e231c5c90e4253b05c9a62243025bd1b524ab9090870ad2544d88b1129699a11646c26cab0692e4788498c94041265582e89994f2a650ca4af20f22a65da7a2c51b11b15680824d013c495046a26404558b91531774f51b2669a8838498d261c55a520ca2e43351b0c92144a98a5781f89b0319121124d93e13e4983c92e0af0968d9130499451740f465a360793a43f16e58424c4b8e2328850b314f26cc71dc1dc1dc711364381dd4f07925c988851fca5)
(br 120
(k 7 16 0x4e45e469404948e2598970b30b31c4af18e202458611792c4a50749591a4950f518909196e31c5512d46ca508d94a4a91212a12a449291625a85b82bce90934a4711621291c5592f44d43584288d25c4451b0754c446c8894a14a2dc6988926a9682948b50cb9)
(br 116
(k 9 16 0x12315e0b324d5727618e5b8438af31e4ed1506d06d22a514950af2245d0c74d42dc4d87f0b30ab2dc5513505996e34d3b08b0e616e26cb355c888f20498aa598951c450c2ac9b214a504aa8a56ade454b093d2dc690692149a82dc9515e44822c3f8852cc1063492a224a533446c4ecb70850f2224af0308850f2598892b44d4c71750694545292a11614a61444a7645429446d8522a5793533465810a924682e2578638f246827caf2241dc3981fc552363c8970771c4a50b30932bc2bcb70710f25292a6281a452a7611aa489a95e0f227c4d8a5444969720c71125388d16e1125584589b2e426ea195e07f24c5d49b15e568428448690771fc7912a0f23194a1494549d8891ee137234af0469352e4578da4f99211a2544488528a29429429457b362a6514930794b4c513327a5b85dc9d9574f45ca860e214e25c2149f1266285c96e0e218d1e43898a52ade01cc93214c506290e5845796e34a214a54a4bd)
(br 100
(k 8 15 0x2ec5687908526c538a50c090a558a899a09526c2241cc9511a538a72522253b2464ac988a192307711239a6e52853cb11112945789b46c262a9898a4615ea197212a294ab22c1cc4dcbb0628e6224af0a995e5681e4a522a25e4287f4a41cc2153b514314a493b079444b908912a5593e14e25411a225612920e69893e26a2141ccc529424c1cc850f25682949a94522c429725e84683988b1764a84f8ab1492ae4d90a101154a5085101286a491146c2950906b1572224d826c852924ed430952dc3f9351e4c7)
(k 9 19 0x24c4dc46d892b22b4b711b11b50c9b93b12a27c2a69698e5285296a15a26c5283a89694a48cb70ad54424c514a51532dc4ac8324662a1215e0ea2355907515948cf50f54d42d44b94a4ec96899a220632147a8790851ea468398972762868d93129429453829d1b1a52326a11a43c25a3c94aac848c98aae2827a93b05b8d29683592315e4c5591d41a63aa224583a808950c694b44b4f527625a5696e08b27d231334d422c21d2d0892b24d957276528899230754cd1131c1ee5284549b14a9882143aa5a5251b1572b24ec3c91a5984491b08b1065285390e14a9888d15e0f214a4d48b2224f8898d61612ae4ec7a96e34c2151111a2b29a8398832949703c8a511a418a713e21c358732464d4ad2f4b914f03092ab484d58f2229c9432565241cc5789197a0ee41c9f14904aab22947a8e64d8988ad0af2928d89b09527cbb54c5644444da720e65b957196445392b24a86992e272a485649b1e44e48d09b0e65d4890af2f53712b15a1ec3888911a0fe0d64c4bb0791ec9f2e416a1a63c89c94d5649f05d1b45ba520c60da2d48893e2464684b88d4d4ab0f514a3345c83f8349592223b8b726c1fcab14e0f21549f069254b307712a1aca48890d3246224a489190150c732621a64b82725e4808e62a843c7325c98aa615315363caf1534e46592d2225251b0f5222246444c526a294b90f50b94d4ab05b98a2952922cb1)))))
(br 154
(br 120
(k 8 16 0x1ec558b318e2464f88d0b12443a4bd09193e2ccb90e924c4b43d88715624ca90710b205d624469611f44ca022441264aaca2025795222a56412a4ca7a544bd0992c58105c96608d2bc438b90fa548c70b928a2a47497a2682223f89691625c488713a45d4b504f425a366594f25a1228096512d21c5e9522862547a94f4e425a8a9650b112221ca585ea5e888f52e4630b298911a4f4a92d22f4504549510a95a43a4a79432a23e854a4a5883e891152584388b556431c25e8893e2a4b90b114f27c4aa725d83881843a92a12a31d011664c81c56528a244e90318930772cd012a4282749112b24e4b10871625d45a9452e4a5)
(k 9 19 0x790544790b331c559220c72363c96a1371e463a2a4b41791e4c714946d3944425a288f20fe5883ca2a2d44bc1b51516a0c696a221111fc4e4a4a5e514910ab28aa085aa624f8455312c21eaa8852a822725885889f14e2ac2ac8b14a889660a62223347f28a6381e52d131454bd2e45248992b28e19a45496a6e19a4e4a513316644cc70952ac1228985a8a522a3351116256444551292504b926414b5d51b2ae43c9c846d315a4969452825484acbe9612a6ba88d8aa22652545131091266ba9452a45142f551184292548da2a25d47903c8af2e43dcab0c55142445583ca364a8a489795e20e5595212212a8883bac263a720e621c24c0fe49a36176a28488a74dc15432c632ac950912f44445e97228210e88848a6246cc71330b10f24f8912bd150418ad31c254489562bc1eca91531560712b47324c25446d1122ccd3240b3514f713915e5cd1b08b47c4eca2a662c218458aea4445148dad24f43dc5149ca2614732c4ccaf071262d289997a0cb2f46d05d8daa48a4a8a8d9522724c45e4911e42a646cb112616e4c84a94110e54830ac21328885691118a254794b4594504f71412928d931095236236a5a22236d283c83c932968b092d1331cd690912c211aa09654e4cd13126e19a2d29b8610e20fa46d7114924451c9ba221374c488afa04e4772ecb101b4b11cc48b4224d53254255450af0cb18c4f9560b154cb09452364dcb31111222ac27c7f2e42762ea888ce46c9698e8a9d213709f31c790a551415e29431c39a264c8528e22444b4790ab564b51371562642fe5d5532ae1225ec5f4a48990f6ab8c94dc95087113264264e9122a283245da8a0fabd82bc992d454ca292226e5593e15a264c74540ee13e132638fa28a458af0bb21d2d2a501))
(br 149
(br 89
(k 8 12 0x525310bd0ba294294b13c43c426d312365c8579520b3abeac8b70774ec8d8a53a455c4ec234f11360ce5494a2c62bc9b8a495626d5909b2765b84b55331d011612b2525230a918e53c8d2a226e57a460a948c4b12326429c548948792643f96e12d2dc9b14f15748d3b24438883194788b93dc1dca919a1224a4ac8f21225586698e1fca542454427c4c89545431d091512be2dc5cd332ac2a2b0a5a0e21fc4d9e214f2dc63a3617246d2f0b54dd11)
(br 69
(k 8 14 0x48c2c663a2254c54852a020d351d370b72ac1068892309ea2248d633c42925caa20a918a5644eca54045c92919248d45069a5a54454d452ae20c919ee2be66c51c57c8385b8c91b43fac61eeb98c65140fe31c5ba9e12d5d57f2de5a54716e4d8a70e941c3b82e95ea9a360b9122a594127a5246395757c55945276b1831464ada0c517464aa2192af8af85eaa25b8a515f2a231aa619a1d29d94916551416e748a295228266a3e2ca154870b099aa395112d2a22bc9d96f0ee4dcf748c51c948a91253c41fcb911f25a525450912d25153b34d09)
(k 9 14 0x15e1fc445331331e224419478853192a992a085254668444951941924a95a12e788b918c2a6172438c914c528299e24cc2944b4b1169324998c65487a896aa6438a98d21d4334ac9722dc530774cc50c5b85fca18a6245470ad0fe9983c90925a4cca9078a66528666385b8848af16a9485a9e20ca11a7897a0d2514428348f22441ea7b92d0888d24b4a88f22bc9f2e421c4cc7912d22a3c41223ca12a98b187912c28e5250928a4b5230850871368a848d472928492d1e2202a289a08727a84a52639061922bc8312e6685b96a1924887894a151222b192d266133106a895e4f84a8b71b40af2547b9061e24b4648cd0f72443249f18c9b05b87f54c425232665483f834826a46418b6aa646c32457ce914a3c45492d2529998e5587b85b84aa8e59d3329e3f8a6544af16e3f9510ee2549b10e12a13657cc720d5308491b54ca9041acea182bc832ac40474909172212528a499228e888809490692142a2a49920b746c9ba222227892a11a10e53d430a52dcbd13d25e3c47b85ea12286969332a4630639061fc12a3f84a906a784a85698e4383dd450f758c9693e14917323e525454249695226e2a2218832bd232ec3a42528a962424528a3a2220214aa2874880a922bd1b25413e588af3c43dc4385892e2223ba7614529210e9685295e8d84285389f51c26ca50a28ee5b8ca15e78884a765484a48d16e136529721322c451d290f12940d63e83e90e10e3b85295a12241a122525b80d67b9591092dc53d2f2764b820c43ab2578a52e425e4f8f11062e5112f4d3)))
(br 164
(k 8 16 0x13915f48cf71260e619a454e92720733150910123698aa61622363f899091162469560d248c4c8bb212a2844457d2346c4ca6e1762342c5111151e426d1b2e446d2914514740451492a1229e9884950910955c425450b54b4ab0bb1561362ac63246248748a38a292648a8e968ba4bc9b89940451d410b292653c5aa6228e4e45a92d2c43348494516a4c5230a2989254b09652863143352510a64a362625c846d4516a495292a45841223147324a2a449491a36515091292825c83090f28a2ca315093a425a94915246588969154c446c245450949322bd151452a4c911521254434cb9444bd0a29153243023093922a74845547282848152314e948c425590bb212a38b911b1452148a992488a0a522122c654c59a3616a96854a3e8088a92d16a334549592469884257b1392122722d4bb57c244c5444c7)
(k 9 18 0x1290da0da9c89d9522f451c9da1225a25a47d131924cc22664a2a16314a3494542541053d6342474ae21d24ec8f8bd0b32a4324b908f9064ec59a124882a50913716e30689a5a55d0110f0630f543d631062c68f82551f2cc50d3b1631d2999e214716e4dd632761cc1e4ac857c5baeaa383c92e4b53305bb1226cb309d9332dd1309516a264598398b32944ed1307f0d25c98a88889822ab0931184a289695214a5144995122a38a521472a29491512225541151091113236a2a8212a244b491b4c4c9125246588949450913dc5853d12527aa88515290c629424c699221225da5e27a18a4889b92f184791452a25b49ea828488792d0a92864c51b141424505453a42b2698930a7126468578e21265482ec46c8b234498710bb2a52306308b2a43b8419a65285385c8ca1c43d84390610e3b8348e9085264952dcf11232fe47c588e92122a4a510f266ac83292611b4f5451010735145d4969e22f6295091015441cd3155c7708e14a212628a9126212162788ca2ae315590731e2a8ace2124a4588748f12129e8b0a020953c494a3e4c469d1b29c1094f48f89ca524047894a4c425e84a4611f34c62ab214a96a6e23620218a8d9310fe2a4a514f15e4984e4a51264b51313125eac8c7a660a555c96a6e16f3c4295311574dc3a51348cf71151160c21e5090791b422c809091726687f09892d2e4850f51362943f9e20930dc47d4f2264eca92dcb310910713723e3b8ab87921440498aca0f20e68497a0e621c4d9161e27aaf613355c424244bd20256859a762c2b28f5262af863d5f161262b2a364b417a2a44a9572ea7891b16a45414a808f14b43a44b48727a2e25ea12b688d97508b21e53c918c388b17620d474b443ca291514f3c4bd096936ab8789ea4ed4331d53))))))))
(br 136
(br 105
(k 9 22 0x2e46685ca122529caca18a2ed410929724c4b11671676453b0f11420bb9168797205d4ac9d9620961d4b5034a56418508b508b294bb0b92763d5394842562429d8484b93d4989164bd350f508714c571d2578f10f52044885a93213b2625793a1392d4a50811225382450914a204748c291314a9f98a0e94dc439132ec3d422a5089113a264af14e16a5d8c552444c44c488992d444c9592f2bc9881f52f3d53504087929426e23c8996a0ee5d82b89d9e2579429085289f93544c5cd310af0a74c52b0989492429b9365893e0b548458478a6a46c4048f93d4fc0a44b4669092764084c8b90690811eca10811e24f84094a33ace16a46c4b49d0dc46c9d90115c44c306589021021dc84aee27c4fc9a9774c44f495a5e12d204c292b4ed3705853b2422422c52b0489623d5491a4485771311222427a93e2ee13727c879394ed5b09f2560ce9d85c53b13d5ccad8e626a3d5394bca709d25e484264589211429c96e59827e27c4392f284284810a48f2489ea2524c4ac95e16a09f4a42d4a512921c4894209127c529e22c53b13522a0ae22a4f878a5e7a92d2641e426e4f8834a42d49944c0ba9594912b1223c41e52911e2564c93e12239a120911cc4bd2b28e5c97a12f12f09f4dd1308327e4bc95901334a11e220e4bc9c857ccd1394bc90a565ca1a139131404a38a39328d84c84ad1b1e433484902b088d8cd2722d415ea893a4883e898a3644cb116127651c4c51b166478ad8afa0286821d6713f13f4eca71654bc2ca9792e41c2564e51508f2d41b487a5a4ed472e503)
(br 98
(k 9 19 0x10e648e916210d4cc8d886a062365986e10d12f27d3324612d1548b2362cd291811634a44989125c21c49848a469f89589f13625659848d6f09f4b5210e952c9784589f12e244244b312d26cb112321c4ac8309b933292b188693351c31c86a722c2242a796694903166244252458fe21c978970d695829895a52246a7906122242368418b34aca4890a1a4dab228e13e2c490a9e9f9720731062cc4845989b10621cb91267889d12252822c9d10a20428440a421029781429691658822d031ac08b2044a9e2274a5027cb93a42e4b125e2547d04fc638e6459211232948712615b4fc978254f11165289fa4614f5f5031264882e53312148c13e999234a422d3f07109f2441acc924c818b32bd3b026d254fc4bd0325a2069e827c830e927a45835a064bd2b07318320c264e91834f43d90331c0935cc4c89f94a74897a36598948a527a325214241a4408909724044549a92242412d20cc712a4ac8689a83d86e29c4a88d9225983d94740c29d2311b21a2049089ea0649b2e08708a1ec349725a49c9012120832426382556529e4ed2b3a44cb0213a2d4508af09929c2444096626c4042449924d3f13509b4fc12259845a46958538489668196221a1220b24c8a116245845a0620425e504910e943c849012720d25896616226431c731264d84e50d0919323a4349024194a668808910bd96e25c5308693f59c59d031662dd4f09716e9e81ec9e9669b820d4f31c5049f81b5391928689ca424d825c2f13725a29e4dc90ace4346514f5cc2989b091a9e26cc727d13)
(br 91
(k 9 19 0x14f44c58c5c91347c9d8a79392ca4b53304c5650b559c7aa7208729509099ace2e29e8b145458c918b3a26969a208b4e413d2524dc89a724cc4e44aa82b390f2026396610613353c6383d96ab88a7a825e84e426ca793b13a5894114116253d5f2cc588cd2124e4c485896a318c49062121a49e95622a2d453c5a85ca724b4255592c453c9c92d5058f1374ed630b929e33533053c832ae3442e221e31a6246c345730848c63a48157d6302055f3345c457c951a2989512b29982ea989594cd475944c458d2d0e92724f58912916f4b4b10f517228e668b145417296a822b2594a085948b16618e4199a84a461234f492a5e958898c912d27a45424cc916608d992a695125a4f53353c0c94cd4f14f44c8313b25a8787a8899765a85ec9b27625a46c99a9e2d52b0a6a9e3d444c58a7a29a9da72162504204505890812c52b13b0f557d390b1282534c912d4bd234841364852b1734e44a4264950852e425e594b912b0af4b49cab23c81d52d1924849c8811326684e47919a4cc2cd2f2954f056d3913a5991b05caae918272baabe99a621331594e52f29a5442d4b48969656244bd7b18f46c56d212665454f0cd2025455f44d0d09c9661061ec4584593b24caf09321c2ac25c59883256a79721721ec2e4b11394eca0ac61634553109c824c95324458649064ad4f07b09520c45ac64ec1729c9666688f89492627259866ac6274f509c8808bb4b449a9e0f619aa09394cc1ec3255f59c31c53d5b0bb27299899acec1831c8312631e3da3e0772ed370930934e42d5011392cd2f0b11264053b44d35)
(br 154
(br 56
(k 8 16 0x11f60d4f13e18c16a31a62099a9ec1a2626644c59cb34bc51c528b90953d4ab0398b327c89a7622a2725784a93a0f23c8f29c88a8aa5c89d0b93c54f079040a9e5c96a1723a49d9222ea52816a43a722444e88da6e8987484eaea25cb4a620da274f503d92e2ae41c4b9562725999a3e89c9290af04faee51d2953c1e257a761d2988578b3a722ed1319a21a2bc8d99215e236334772cc0ccab24c26e1328693b2525784a4b51b240ca5951162898869750b544c9d90f29501)
(k 9 16 0xb11752942cc9d11b1225a83988b2c47483aaa24843a4438ce2742ac458831663ea9e0b11f5632e42064848b2a20fa4e85592618e2e4588f26684f89325e19a4843392f2e422c4e96313e558a884e9e2334b13d42ce3d98712631c31d8f16757c46d3744c20246c4045dd1b2942f85285f24c399b213f364b91770e958d1508aaea06d3c44884f87d0ab2451525a14a25cb5087274205212e54f06485aac20ee868afa5213e5cace12227d370b331c4049792e89814e5982898e488244a709d14e24cb312a6c84880fa998f6504ab126648538870b32744b97217246c51c839565899a1722723685c86d24427e529e21e22e43c9692740ba4899a2521e43e9627a8c64ec19aa39631572a22a2b09290af3c53b09d99a2bd4f04bace898988a719a0cd2d45e8f62ec22c1923e89113a3d95e09d40c40d4714b43cb18bb0a65c85c9eabb821cd91922044884a841a2615e3b841a62334a504a95e12a5593a12e2bc25c4593a22648972a085584ccaf25619281a9e0819b2ba8af4c4274559312e42e4f516703ba1a1924e9262e24b93744d2f0d908326212d4cd212e42e56313114b58c9110e1930bba424bd33256a793708193753c99ac6578a58af0f126e4a881a42103484b94ec5445c84e45ea662e5213d42ce948c92722ce5c890a6e10120cc744c9f1371032bc25681853c7b4ccb90f12764a5631213d41728199a0299722529da661721cc99ac6272818579332622069d89d0b93c466ada0b925258d8519a3d474aa23e88184e8954cc53d6310e0e65289c99a9682ec870fe1ec10e9493e25d131131154dd012c455))
(br 77
(k 9 19 0x13e1dc4a95e27a5d88689993e5c84a9624bc2b22553325e24c53d0d4fc3d44cc5ca9e60d210cd07f2ee4bc771ea5989783484fc63b1e2992f01a4b931c3b86653d0d17534425c9503c9724f89d18e0ea5444e93f25e5d8c61061714dc332bd33034aee21a978409ea0dc262bb94131c8a96614f0f551d3326e266978b32ac4cc9f94921a29e1d2528f54a40cd5dd314dc6445950f27e53caba562662ae6894745563159133484242bba9e52ca38a7a5ec184c42ed2f1dca3926bd88684b84c53f31c97897a6ebda260f51dc8a8999152364a428e43c9b94b4b453c99a522545051359c4cca49135c4c70f51b212a9689d0f54244f44a4b14544b48791312d26697ace6884e4272aca9e25d3302bc1e539565331268391b18344c29e96a6e4bd2109ca5e4b40834b4a493928266896a5e998638a399a8d8ba92f2369889886499a282909591664bd3709c933306638971674bc9ba2686853c4b50758ccd8b78a894f59c968344b155c4a4334a71eaa3a664bc4bc21a97aae59a56b682c44a8630631ed3313f64c25486892ab24f5630b3204262b19210530f6494294b307918d5925e4f8344bb2422c4668ac9723984fa262ae4089f0e621e4ac9d0813c44e50d236598b18588e64053719226e4fc9092b2ec3444bc5984899a09518cb14fc3350d0bb19a90aee1331243289d1ea13e2c47310644caf1dc1065c9131624384dcd127e4ac2c53351c1928683688b2e4254b10b108b2e48493e1622665ca425380348c69597225563126485070c089e96513a3d59909d0511e44ad590792945644e87929d75027d596cc3357112a2ad3f11546d332021312b24f53725251c2629f90d19a27a92a6652c4f50f2360ee0962aca08259b2624834ad6303da9a4948a8ac9152729884ad4120246c9f99a0795641a53f3d4b331d5f)
(k 9 15 0x9598e10d242a79630a7a9225640cb12428a9252e44848a90e16712a4854d095a62b19251312428694a12330e5c85c8e62564dc1ed3110726e4f94108397258ac614d16a5c8a6aea2ea5051553c2ec4590eac8274498b31cc438458b2a66274a598722aa785989594126e4c491886a6663ac666826466956274454484bb0bb58c439421062eca51410cd524a592f2ce29a9088aa065ca12041a56126b38a5a922cd4f0b32666382ec4acab31c4c418d2b26668863966b182c44b1660ea5c8a52ea14a84a42272424598a4ac62747312112632c873d417613e90a6e40c40c8744c44c5e8978b5081594ba89c92a7a891a2a21244ca796619a44c848f54f418c27c6ccbb58c13eb89064ec24a45866906918b88952cc0ee59a5e08b12a9193316655a5622a579423344549189f2e445425d2b2c419a8a92a1ea16695aea1ea5a85a90922692895a7a9084ac9e96562c2ca25e4f9729284bc58a7abe89e84f92349561236818be8cd22631a9282e415c9553c28ebb99a13e89aea14725666880a262ed654344345a92112b0a78ea495212920898eaa7a1a21a4842ac4589914c898791064f8ea13242ab25c8a790d1392062c5131f42262ad030b92cc4a94924415c40c40c9d18c2d47712b20651c8112522c4ac950b2a668685588f484cd05096632422a819720b925e2cd250b3454b2a56172284bb04fa4a90a1213314f4acb99632264f88b12b2544ac5da922562c415d572ccf51fd51))))))
(br 148
(br 122
(k 9 17 0x2e49f1231491725e854cb909f59d2b21c234b318e256688a995924a50c1425d97a20409f264c4ace688b307f17a569620a890248cad0814dc4ecb0ae20b748c8313707f0714ec5f5375fc9193e063abea1856aa6958a193b62428431c5991a2d46885648d2e5394842349584089d95324652450d212e426c991253c49f0ad1432844c8932f427c27d431512865e96210a2864c89db12246b087f27268854d2b27e27e9c9412be599ee02049c9b22dd532cc1432e553153204b884b5534d49d98e1352ccb11152f418e17a1424689f634ad2145c8a50b718e568970ad1e44b4890ad04b92650902bf85c8bd12d31cbb09b8b927c63a7215a0f2639b22e213e5d84d8969762cd7f2c5210f729e2ce17f2427babe12ea793727c22a4fae209f57c6725e1362dc294af13e2d53904f9621b2468a99362742f4932ecd144c4cca283c85ec3c56d27cb79ee2a650c998d359c3653d0a884587f14c9f10258a5607f3dc58840aa210e2c48d09d4d450ca993359cd10458af2c6788792d2063106a1a2a1e26997a0f14f4c702b4a88a7a6a9991f5fca185284991a286a9a7211a0d25154308d286a8859cf757c50d7b2b62869a8499a65d8ac8ad8ad2dea18c68bb13eaf852a6a918a996f2862da918438d357d2b485070c7226484958b31260d151c8984c9264ac1755904fcb35643649309d1722f4599a228e54cc704c9535652b0ad4848d5b44ac27e6cae21722952107f13a294579a22423446d041972408a297a2c663abe0bd2e24e49315317aa38468ba2a64841e44e9662f4815442bc598871064e4a380da4b97a29459897902958598a50a9af65a4a297a2563f93e097a562bc5d9420ad204b9484d3089ace2ce5982ed672f40bd344bb0ad22620cc708b15a20444c832cd530bb4844e44389d94713954ca097b3dc59492a9616654d2f12f4852b2dd09)
(br 132
(br 98
(k 7 11 0xa7a5e504a3a4658c8089da1e51d2d0990f244d1509595231c598a117aa284c8578cb4344bd612421216c5451c42421c4c90990c7166b0a1e0c758547069ac220c59a561662f52f4f44ac4ac8b050aa64ec26d132466388992f4341e4b34e42566989b1662c6358594d3246256a98c717a4384da261812769585498e14a5e8b34f525)
(k 9 19 0x9f2f45489d0992bc9583dd8f13a5d82a50d1a22f57d12d2e49193b1024ac4ac49284688b90c91c434d3905e9a6a685b8d306997a9688d2b42b4d919616d534918c90ba20256939083272544ac94d163624b70c9102388284bd16617a568b934d1f0bb1662f41c48d12b2cabe84f58917217a6993b51c25a6989f92b5f4499321764846889d063b12b690730a2e9522cc5c9021ee26489a461ee31cc9095a3e4ec192b29a29c8408870991024d95f0fe23ea88909a60d91cc8d09d8932345497a5688a0d348447d530a915347c47cd351c51d3b13b13b34d7d1661322a41ccbd1664ec9311348c6551453c514651454ac838438654b41e43fa7a2462422cc8b08718c8985e8a9a424346888f93d28e959065b897854913256c48a11b24d8598832460d9226b28b31264d8908b71215344850d60420c1e4b347c32ca293d12617aa3952bd8c793d0c2aa648c4f5136946046584397aa683449d2561523445ea7a48c2751314d635650bd1a227a9f9212cea2abe2ce5949e8c091f27a2a88793b13e2a45989da560e622c408b347d4513717a4e4578a0aca4bd0d10f0adb0a5c5211211536254528e969a652858c6316644c918548af13b2cc63854d452f41fd6712b65c51d0d2dc3025958926c12f28446a56226868b312b3242dcbd5442f49f86ca5625e3649e839a76a984f443a564187ba4621a28a54a26af827c3693b15e95857a1a1425e843c6d2a428e95a8a69a4a1a610d53c9d8a78af83f9a25b8c754cb7857d5359c09f54d611534e49693b4dd13145276958b1a7e1a6a38a08b2a1a21a28e5e8a8acabd93f0bd514136434a11963f8bd89b0fe688bd82f57b15ea99452ccf70409b221a31c408bd32424a9596127228e8689ca7e2724fcb313b31ca156515))
(br 137
(k 9 17 0x12d0b704d8b74b46298e276a893912d3644b49f096951214514d92f5531510ad2c696863a7227c13e968da3125944fa8a9a84b4c52da0bb21c3dcad16e31c2dc9712d26d450c791f534a509317628a2e4ad09b8da4b49f12e1532cc4f94a9aa421365845792d0b920c6c856a76598968f714f31c499760b731d0f09d32416626ca11265949d92d27c2825c8468a2a861725b95a49458ca889f584bd54c16a4f820d6113e5c8a796213229e588d91425984c95316313eb097a0e631c2747493e13e5784b8872c44ec27cbd2e4ad4d43a42147486c976a7850d352825444ec4ed7f514ad0d916d2c58905ba9e31d390ad15e31c5e83f93e6ac54d8f58461caf8af26d2109cae250c53c1ee4fa86a282ca4b58709d515351394ed5309313748caf8a9a5a1531c53b5440fa5088708325c214992dc2743255326c24c508cb18f3647f345150b31354b4428a984c93e5a84d5391452a62945ba5a548b48850a990a24c6591b23e13296a8a28a9c84e4a51354b4b534452c318b185b856854b1252a5a16630e4da36a998e29a4b42da47d5331e1894b53d12d4eca514d3142c427c3f94a25c12e1cca524c1543691a2c2aca6a0b716d46c9d98714d3dd5311b57d45485011691335442465c89b97629e648c74542fe9ba1e6ac9093904f9ee2cea9854d432a25349cab217643c235012dc2a4284d91729a85c95f152408a985ba7230eb099229e91b022a613954caf9ee057a726244ccf71543dc811393654f13926648cc763c5952f04f84fa6ea98a7a822a62a6c4a8621e1328089f4bc1eea98c71710d2b390f25eb0897852aa6365394b50d)
(br 92
(k 9 17 0x7b85342d420c851e4634710a54e496a4214a30a2a2a392d12b5945b89094a428c0a727ba9e0528f29c8a992f2c648d2d12d3dc21e4fcb526a4949c92d36434c5282352b17654c850c090a628710c54e52156443c515470a7a5631d4327e0f69d83c9910d890216a4c93924a2ca26c6b6044fc6387909f4ac234b30792f5610795442c25ea62ac85793b0a488153c9d83fa6a48c9f0a7ace5984c9251664d42bc3f8b31b29cab20f615a43cd32f4b10b7a662a25b5531532662a642a0e06490a30ea7b020ad4fd452924ed430589421423493b04f95e1ac8d13b2b415e469b29c8ac8a48d92045657708513f364564a11231665791a18d53cbd585211470691565d840a5632410232485246b28a289927c192908a9a562928696505a88d58c4d93e5085b854d2b5649195e0d32d52d04f90234d3b0484a2a56698af15a1cc4f97a7ba2a04694248c64b0aa98234c7192a484d8b30bb54c569021592cc2cd4f2762ad2b17b1b20b31365093131c55a7e14f2849689b8795244b5232760fa102469b24fa2a0c729e08d3643c93e13e98a2a9a8bd09d8c712327c5bc812868a94d25a295210c714f48c2944094717a24218ea79928d85e95a15a9d8285151153645e831d1559446d214ad450a2a5a25a2faa2a9214a6c93b1852f4276a289f13b3649ca5612b51496a4287859d2b18e25a9094f47c4545145149a9161169da5626a0d3514a693520418a408a194a4d48b0814b52112d1434841e4428c615e58c832f450c53d5314f48c48d6309aa5aac8459354ecc741ce9)
(k 9 18 0x9590f4c4909b20bb0bd1a642b02116181214bd1668d93b23e2364e85992143d450ad85988758d450e90959ee54cb38d314325647c6ca4208913e90a5aa284b4b185d90624c69a8a438b141c8d887a627888785693f08731c2a52b12d3449a8548348712842a52f196908908d115231c59a3ea284990f1430a918a498468c516e45a4223e15a29d212cd3b4044bc87a1a27e2cca98a1850c56a6a8384bd430a9a86838b3266a682a5531669ea422c69184b4918a9101535211212f4294d125614a2d4b346c48416a14263c6494a3152125a2a84cca186052b54d2125c2d431ec2a424b44bab214a314b2a5e1353dc1c4b53650d0c9087034942908f107910e6493e1b248448478ace5e8909ee1b259825d3723650c21d2b2667483a49f24210e9c86d2c41c42656d16e68a2a16e24c45a864fca58c3ab69a8599a613727c9c8bf8b30b364d4f18715aa182c49f1925e87b93728668a2a0d326e8a8ab1ee22d2b0b3a869e854cd10a1a6a4f92b41c1668aa4625641c59a4a2a64fc5994b2428fa7627e4cc8a88a92f3248f91b0bd2c422c5e9d20b746cf109ead22d5014c4af0b290a27a968f111b3a46c9250e92562922c4688f72b28a8a493f152928a4a022921e24286394236418e74a2a2567ba3698907083a864fc9792b11b25a6ca42152344af0929522950d0b31a231c22a6392b5948094d024cf746c649371152dc485011152ca8395e2ca5644549084c90a57a1a19221a5b886a0e6287b874a2aa2846d4525a12d48449a02434a553c9b)))))
(br 151
(br 132
(br 100
(k 8 13 0x26c5347f57c26d0d055a7a5944e952868bb534a090221a9f92b1a21b45e84d94a3a85584346d0d1484958434571dc2344997a3a89b152ba89f83f93f2565d541157226869525c44f92b206595392a2484c509107726c5b85e98a14e14a4e8cb0a54341dc9b10214a5595210d242628e608a40c1524994a3f8868d10812e60aa688a92849081cd652f46585e92136424d1f2ed4504fd0d48c9584d8b98a92ca5d8a50a74fd530732464f85d8b3a1a2ce9fa2618a5442aca940d25)
(k 9 17 0x1512ae13e9f8928d943433456a4240c3c4908915d42eabd9571b2274909a217254c3353f1a27a85c92117128e404d10688ce5b8408b32b4364868204a159459868a3e484bb5143d42353f03a8f28685b85b96640d1305ba1a2cc202868811e42cc4898a5143153f0b32267a8a95649909310d314569750a948c5b8314a38ca2ccba93221a2462a4b308d2e4ac8868a951c2564c98a113234b709324247cbb5141328685c89940c958b3242132628ea08d44c2ac5c94740c48d2b292484f50b312228a0f53dcb34ac09b34c91a56b28868f551c5445449092b3d4ad14504525a5489d15a5d902a087888108140c0c21a62da8a40c3f90f2a44ac5d8ba1267ba8a246ab8628b743c0ba6247ba8aa9895a7e28a4b54724a8684d89334415e908f112116e4b481090a8a1d240862a5a4949e9661664b490a7e27255c578cb24a634092a2aca1e222440a5a8682250d1022ac314b340c1665b9a207124a8689115f13240840a421a2968629e24f4a95642cc818a909f206b288f93b10e59447c9d952136baa5628a2ec95a4220617690a5a2569e84b4f70f72ec66866a5651c5153943541090abe4346884391312d18cb72060fe2745d44c9365984089f1531ee484b3093206869a6a694a0af48c2bc4f8872ec1dc398bb5643d82ec650bb514488b8aea10243cf524ca389090f10f14a96832a7a10e44c24ca50872ed4517128e4ad750bb2ca4f5252a421e8987890e0fa498498ad2bc4b8a38d62a644c7b1665b85988783d952b881ac498f15c4a093d24421c35a8e1229598a24a1411025684b94a12e1ac932b22264f887634126528bb2b2494a492213e26444858559102224529222fa1223995a0fa3145288724c21cb75c41269d88743c2ec4f8b308753c4ec9715e9589588d85da8a5ed4f13e4954734cbd))
(br 128
(k 9 19 0x1e22ad215349e8498f143c48448414a90a0621a21a819262429591f09094a324b98b72568d95ea7840d21236434286484952a64d88d84a93658895890aa626a8190f0a93c44d51f05d1573c4428790c9484484b514d4e50d29447c2a51b245310908a93249a89909312d2cc958a908d18a2a5030b7344b89667b9ee1fd593643887ba723a421440cf71a40fe7b9922a41cd3f06ca6a96a420a9484968968891524287b96a8684984ca5a87857c8d08526c818499522426285cd5f2a65985996e8d94aa284e51b0a49662554d08d28a90824c5b93f46d4121a256093535210564c524d0d0950e6558568af18a2ac21ca940c2a42bd211712828d90d2cca504aa861cc51455a0628a0e28685b8a5484434a924cc933425c9a82dc2542ed451269aa5a328b309740c1329a85d8cd1364eca54fc0972b45a84a8c94d45d86490327d451372cc2729a859a5a1268189aa7ea98e605ba5ab882a4974fc1264ba068d85483a96a13212e2bd350d918a0ce5a84c8ee498bb59c59c1dcaf2345a49c9591b29b824ca915e15e669921674e48d8529414b4b743513)
(k 9 19 0x14a2f42e2548b31332f45cd0f173524959214945153d1734d48f8a088fa6a8d82dd132369689c8a292d1534e535028521262528d104e853aa6126569b20ee688ac96e9a86897a1b24c8989531a21b29a89a8d14b44b5212c50f15347c292598598d34842ce4fa262f4136879a247cb9123145664a99612a251c2cd0f2266c859a722725ca6a1514d4365310d9524a0a4a4b468817255a821022e45ea6a0794d4a10933441ee5c85c9a62565594a15658a42819ea0cb24a4ed0f0b9a6a46cbd89caa64fc54d2b24a9885ca5a29e524b893f26a91853496a369091f3c42dc98815296a8a34c286448448775dcac9760ee224730bb25aa79e2089262a28732721e4c905daee2ae9887310328aa78ac99621e96a4209f9e24b44c521131364bb1312de594156989b2958315212924c4494d93240ea3145a82a4c9294a08b9ab2a78ada6a9c95e0f10429421425d890952a294a14a688d91322a650c499212666483251b2424b4275312bc9b0f12824d43c44d4d90d11e2878629751b24d5390bb1354e487a5aac8a082cd6f1021ac40c5d9391927b8970bd364bcab29084f8bd1022d2484a5272325311311b2484534b295910350440d0f2344e45954d1a451c959321572ca4e440cab9734acf72941cca797a24264a8a5c816640931364a0853c5b8af1ec3984c4b70ee4e4931972364d83a89892a3c849a7e648a08b913f36499057992908648649525299a12d5045cd3109d1392a42bc9c8ce4dc26d311332ca5b9920c92b228254a8a26a2a53913514a5a8b89394b4d11390bb19c564c91394dc19d6112e4c4d944d0d)))
(br 132
(br 70
(k 8 15 0x5851516d18aa48a921a1667a855c63a4a34444d4521a28a224515791b25941750d09119a9289098aac94a2ea4849f31591087584c4a8a09f4fd1529254428a4e8ad18a2bd6d09da26484a911343541161159132438438f52a25688a8f249449459899030a8a569ee2422b6928b1a8218e2dc9bac2898e92f43349f91316f1255647b91351423c4949f15e39847c832420ee9289291e5d844cc71592ec5ea2a28a4849309fa42584b294124a1e50d3241e45bd5321a48454ca28b08bca9244d3f13940c44d0d242af89f817a7ba7e5654512540c689212ea5944850d5445049c8498b99ee23e89a8a0eab28cd0d1226564669ea1493dc9d5b54d)
(k 9 17 0xcd2944acad1762425b8514969215e44e95221a4c8628b71520c719caf822c31a56434b712b314a507ba5610e1d4b70f724c3997a14a1134346896e2265e829d473148305494214729e5b95f294a88958fe5d83f82752528a2a27ba562f419a98a1a1161c4d10cd4fc2ae1fc43a4a514a909fa2662992b2863862ab21164343c96e2a4484868458ab96631c689212dc4b451d3926eac8ac8b2a561229c9521065649098a528b28a78e914f564898872be2a4a520420ca38832cc51cb714e2bc244873142b4930872425d8908c515e245511371cc2ec458c616124a5d9525e8b293928a2ca5148a88f957494b7045959494484a52a4b684948b126628ab8d92425343faa210e484a71250d14e4908688c54fc1fc90a6239992a984c4569895145945ea4a2044c844cac92157c7f0b2a8a1135149095245421d2532429a4e47f02f4e92a42a487226a29155ec0ca54ada29e1922a8584bd51c1214ed451034944852d2941ee3a54722632565147264c507f18a09fa8a7b83f8c524a958b8a263449099227e5eaa24f822630a8a274ba90d1211572c609a1d24e881625451211d44848fa9a2de8696e32e7a915087594132205452ca1028a90d0af2f55116f25655c5e90d1574845842b429591514a91374542ae2dd8521a2f4265915457b0594a917a2754503faca3a8f55b42f44acbd92d093434a519619a5c4a28cb9ee28a749214fc5cccba2629e4fd5104c9394fd6d31541))
(br 138
(k 9 16 0x6c8ee50c3c46484f9b243832c598ee2ac5d4908e69b84c84f5813245896e0ee1571767890e2dc434c95641f44854f15a2854513a2722dcd117a29e23d2113e438688a89614fca09390af17a909ee161242282b8a9e0c91b23a4830d92cd3f1432a69c98e17a2c44089c95a2be6c94314158415e6caca9ba261ee1cc598b70b34dc6384e890966166788932bc26e4f9569d89f9031033dc689212563a42b234427d1315a10e95a6a22647ca78f750429e909652c65e80f213e90ab2958b2a261415d4aba9e24a40890890a9e569924185143a43cac69a84ad352c4a092108308d1ee2c455c7f4ac4ac9f5644d42652b282256588589a29c9660c93dc418638870912f4a08f70f2ac846962a384889d1651a2484c90c927c50c691390b34d48d09ba264854109f12153c568d12c4bb2e42f42f5430f11b225628e5ea8605d91a90962ac8292af925286588fe242a085e8d12822b2908a0a725b9ea1b23a458c3a52b0c74e53508f151151484ad13511a5389096e2bcc90d905b9262e4c91032bd411591d226a1fca883fa926482dc9a9922e54112b0732445c91a18e1fd39057992909560499d2204908d9093172a0a6a5989089592107f364b32c4cd)
(k 9 15 0x4c4a48bd2e28d82be98a369a83649ca26282528a0ac64ec2cccd4fc958c494115a27632418e3156f5344dd41145545130c94f44e431e8993b2aeb8a6a29a33417aa29412e49a8668a55b50748417a5c8a985ea42898990b946c9aa5a13e28a564d10d14b4a1a82204294d10579a29a89a9421725ea422565249e9332824b49a96226a272285211212c4485370d12425ca260b1ab24e5130fe272468ac89ba824d52112112144d5f364988ac8a494508d3649e93957ca09310ab85384f9eeb18ad1574ac54d39364565310af9571429ca429aa067a84d45bca7aa69893928e2e414a7b9250f5524494a2a560c4ab2548ac98a1624aca789f4d52d41c5349a85ba9e01027ba8a5d939294176a182ed435644f8b6a7257c9a9ea12b564a785da8a1629a972838a6ae2909e202f56f4ac5d95e18a6485e8c905790336415e5e8c94842e52d564790bd51428e8185ea42988564a8949262ba85ea42264950b885bd452c2648a2a825e46344085c8f2ac8ab98d2f298a421e228a5e4a6a424a94a13f4845d49894d2829b86caa22c69689b96e898418959b251c4ac9913f24a2a62ca5d5334c40d422895524c90818a29262bcc950414512a64aa6505213350d))))))))
(br 100
(br 133
(br 85
(br 145
(k 9 16 0x1722669883e8912920ce428339268e82151555d574cc3dc7d0b94551d14a4fc4f43e95123e1293dcb914aa28a89334c5631510a73dd090c702f0dc27eb189512622ca720e6688a87291527c8499a4258120cbb514484849721728a829a665b88f08b1352dc95aae0b927d071452124546727ea787492122a1b4454a314f12139455cb694f454b18458834fccd13f14f2ae4ac6c93d484a514f4c459453d4512b5d4bc8ba93f282c293116534413d6124a848be0538f7454b912526248855c9107b8a73a4b951427e12a8898e41c7b855d21131444a73342f4495492221eeb785252141ca78638a494e53d570a711649a3a097a56a29572b6494a7a123988e90913f2944546690959448485084921144bd086ab26c8565210d9435570cd23a424a90519222ea565152422c28ea9228a08b4754914923a5849aa424a4595091f52713322a22a9e8b1242162a88a48aba2a7b89a849a1a484a899a23a5489493a0734ac9092f424d7)
(br 153
(k 9 18 0x484a786892a1964ec6893e09555c5ea5624a214395212243444f5572be4ad4115134498a3a23a4d50d1314940e695a2222a474475111ca23a9da9e3025254509aa1a4f4ac91d09ea2aa08d91491464f5251594c527244214474948e939418e2aa4210a9889d08311e548959b25281a51514243422a5197a3dc15a368a34843dd4507b97a428146a09212f41fca38810d64ec8513b284e52e42844c48114f276504e50e514a9093f039a1a5384853d29e0a74452b1b24a8419521b227a1549f8e61b2938838ad4ec4443994e6399a23a0954548392623a7492f2524941155048502548929e42a42ab827d070c75944a52716e262339420ce5444349f13d4fc2dd2109f89527a9891d2426384e9a28885d51524a18e4f8a289f434478868ce6c88685096745449d2514739459d450e52e54926c24424225418c9f0da1cc555d421a12a8a92233842aa212a544b199a12f19ca90d9131334a89213dc22a4a492ace54c9590127421444880ac60d64e8a38a52541f52131cd7)
(br 177
(k 9 17 0x8e88e9473dc9294f32e4dace3347493d2b2a394f1ee8a84ec88a7a1de9294f42428a4f8a74ac27a948f718e25209b27a53a22988ac8f72ce95a7e0fe2446388094924a428568891a24f4cb1750893dc989250674f46397a0cd494d90bd2764f4a48929b2b0a4e1de3dc8a8d10a70a092a2ae9ea122aea29670a293e14eab94909f504f74aca784053d25228a8689ea224d45ec29d570ce8aa7e3984c42452728a4757511d42412a4884a93610a6ba7a28e35832d27147364454d72ae58823c5b9ca748c08638c6668478948c61ca4349a92b1b2938673dc12a8484552b3dc338e629893a924048694526a47495aea1ae888ba9452dc2ae8a8bd1448fa122ae35c6b0c086b55d1117551449c3595769c3945e8a94944fd614f44f58311d27a23ea284a8d74544546b59c1fc1fc8889e51c3645f15335c134b73344549491f0e54ace9093a2a14926a93a6214149cab8b3a928e85b85093e95827c7f28a9489392b364f720c1594553123a47c27a5048fa566389289aab21495650d10d2a42a24890914a3351d0a50a531d0149c22a9392b23a1723f9093dc0b90be95a2a172849272dca3)
(k 9 17 0x2125144d521053a620be8485399a26d3f0254a720e3dd3f12127e4587b9de9d877a3a23a4bc8495b2be19a25e3dc7355cbb81129098e544479070af93e8a8b7055cb92dc2f8c720e95a760fe2943d83893e21a47a4e15151c15951c98a2a4bc5f15142451c19a23d0745431d2108f3dd3b68ca30ac9094ac8314f092ace0895646caf61b28089f145145485291611a240447d2112155c66a6a2422d2b397b13e41d410e515a9ea4e29e0c733427cb9115544528479ee9d8729211214f5091512b20a55649ea42424424a913543480a4e51827d094bd8306694f0b7a22989091368a8c388a880a8a9e969109182a08a8a628e8ac9091575152527aa3a2a61c6caea5bcb4847466aea35c45466982ab8a3890aaea285085ba9e0864d9ca07347408526d1d262908b299a35d510cd121284444b29574f455c9e97a3645943189d17636455ca7255090c78e630e8a9451491ae14a3f88355c63d4f3dd2b14f13d4251f11d2ae0c2aea4f51d24aa284a88913e2144783345694e12b5149e9ee1a25b8d70551022b41a4610692241cc854748b06094e2dc478f724d21053a3a12b55d3d18551448429ccd49429c9342417a4a46385c84aa122f89f1cc47a2a9d829e4f535454809091294c415a4c4b094e4f4a789b13d31c335071b227aaba4213b4843349ea6253d1117729e4f51f4fd53))))
(br 148
(br 107
(k 7 16 0x11349c6c86ca660bd584888c54749e91105eac244555050a229a8aa95a45a4224a3656308e84589f554554ad4849a9ee1354842b51d5440d94353321e5449d02753323a929822be404a78658bd1747b890a5e36492a8a27a13e9295515231c2c69e89f25e9581d4d92223149ea421772ca26c594d950c50ccb24aa2a1216e15a3192b0568f74d49583683c9829085893a44c9f1132424acbd09b31d15)
(br 92
(k 8 17 0x1612f41469d90a10aa4a3a28a53a865194514a23c4d4a287d27cbd081214e90538b7514185352848f81f49fa6a54453d55445211451074449d02951d485690a4a420fe0d118ca30d12dc8505527c10a4089d14e1464fa760479ee518a713e5e82cea78a7a424f8d14444fc8998e8a83bd850a331c264a28c2aca494a10a14846882b48b2c24943c88e91528cbd12f24a8f8a892f2964fc5391544509093aca0b7594478bb3dc524c70aca2ac084ac518ad96124a2644e89f1ecc709f3dc13e5187b0fa214b712b11253a7616e29e5192f47c27c5382a89914e14e3585390245820cb70573dc5389592f1aca32f4e5)
(k 9 18 0x13e0d127c28a9084ac909163bd3d0934bca714684884aa22f49992155415a84a8a2424293521a17a34451827c90a8654d1345430ea2a5e7b814e568a3424454a29ee2151d0a315a43c4f54510a4cc8a889a420a72f51d1154fcc720e0d60f23dc90aaa5b41692caa78cb276a1a8a15352c95a4a1ca6881ca4489325641ca710a13e5b8909ca31c848a62425389305530442892a8a5e8468811211ee458852a42f4498cb10a514990a92c51d0428cb14208b1acbd27c584930a10ce49c14c514f727cbb05489d1ec10a2f89d24c1265087b09327424c4e9162989796713e22c6b1271354849994520cb704593e63a263e88683948113328a4290d2dc514c727e10a4fd3113f4bc2a4a712b41c59d270879521761525194549c498a71274c549098a2a0c74542dd3159431c594b72428484fa4e1464c54916541ca109e93f4244249d10a10a9891544444c27c2ed0d1529381e50910928c2a53112744cc710d1154fd073649b047ce50e532c509111214ec2f48526211d4858112b18e26c90a8a2a89d08e936136939521ee2423dd2b12b2f44d84d93131c9e8989a28485e8a718e212514a10c725e8f8908c7444ef10107f0cb5541e53507f51521073146071514c70f28495a0b251488844cc74945148896d48454935364a5)))
(br 94
(k 9 20 0x22a19cbb0bb116528d715a2b52127a11615d2b2664bc9a8849824c492860859d434851d05da128a94e18a2264ac91a124d498884a4a35c314908a48c15443dc914742447b9134549f0f70f73146c824c4949f1dcbb09596127a848b0a42121182849512b44f5310ad454a70a191609529c628d927c13e8891d24cd754c518242112458951f4314a94748a854d1d16149429d151251cc2ec8a85512aa2a1204494e18a54a3a1828a9ae11d1dc910910aa122849464085d53111526289822a399ee49d210a4a424c456856a8a29cd70449311b22a52129436492892a424f42451544418c12cad0ad0ae418af89391315cbb0f61ae498548b08b0a429e854a9e344cb13124e49435d212262427b93e14a51a12478224c115217628c22425452545474889151154c49f05194b4c48f24423a488e611527c2ce3b922242478a0848946ab898a4e2425ba2607716e5488f0790793648a8f7131154a286587b24424473044a424593e112539ae1520aa18454a4252a1a0fa42429c8f13211e528b713309da6629c6ba9648c3993e14a0ea29d232122123992a2120a742479084a8635872a96434425110750a53644493d029c5715a398449ae2dc4fa869089e83a88950c1d5231b24a8505570a518c5b89f24e899162125144f4951454c493852839a12908988a115227d132ec24e4889289da7a244b2a121b2528899ca13124450d09454a331c20c01f8d6489210e63d93e24a21213e474f70c2225450629ee488a09352127282dc1ac3c9ee2249f0a11126b85449f2b452a42212112908528ea638544448e527c1ac570ea4791614511d4841b450d092b418ce51212469588922ca706b11e292428e51434844449a9271ee434484e50574544547b8e506b3149f56c14f50c5453b26a9090d222c384955b2ca84816e3590222611306e4196e13c7511e11e3dc6306d0f71cc3888327c5304f25627d2f28cb9)
(br 157
(k 9 17 0x26613a2e42945486b9720f21acc718c9f0c11072c4730779120c7242448878448d244458c775846308d0ef1cc54c5491e2022a49d4f418e8e82547312131ccd0892e533063a3a22a88a0e538554408a613e5c8c72dc59c5b8d70730ef2dc6893a23c5ca260d2212b18a38495650e623a448d2444631611095146b8a2a3a0c649c39ac60e6484728632e42a2172449ee314224d7162898444e91623dc35d132749f023d2113a6b89889888220418c8906317220419a562b4a70eea9854d5510944c4246b87d20444c908908a603593e29c5b42427d112e4b706153d12a849251ca1b219a4f44aa1227c9886306327a3652154c484424b713e8983183482daa61dca709f1ac27d134740c60c64ad0957ca39571132dc27a8ea1ea198e4581dcad2a641c2b46691512224260857c9f8c65696118a27e60a423bd5329c1dcd1048a2635c454b71550ad5148aa120995845481b86907327cad0224cd13235cb754c2b44485691653a3a408454d714a0ad29d0923c22a898b70d14bc8f85ba0213e13e9aa2222a6b93a4989f868ade084952478ad5140ce8982c51d24c2a50911e4084bd0923e4442b5150a923c26a6b83194a4249f2740c64fc90ac21523944f93a50c4984e8e627a4794e6584884496e27c0e52dccd0be27d6114a0950ad3449d2423984f8335152742f8b75bc1a28e9250958d1615150e523a45450d2b59c4948aa9219a454494e54d422a7b84483c8852c23443a8d65b87b07b17c318b094e9097215208e5b8a091208511c2d8448750f6359720892dc0f6239722a83d8be112488a516515a242225871115c43b8c6112212538e602d8d65c83d94a1cc9f31c31c31d1514a4244943dd1513d2952123ca3)
(br 76
(k 8 14 0xc716e99a26514a485ba6a1b2958a484da8a938910a10a334444cc713e5c8639650c75246095108991624e518a747c2a4524a716e115524c71dc204518b724c204728d132d1d13f19a1b2335330cd45431c31d1508b2e51d44414a44c49cd931c4e87d06c94a398938c735c5151d404395455651f0f75844d9512229f831c31cad0b93952350426c53c3b9ca3bd2f0ef0a331c31cb09ca9e89e89ea7e39431d1549c28663865a4e3bd1d06313e2e427cc70c70d91ee2849f14a3989389b0d618c3994e0b920c5096e28e5c431d412860feb092f13a51a568488e82a426d2f16e4547713355d131134bc2dd1d22a49a822d23344994927e49c314a48a55156111516e32c524935645150105ca925082dd47182888254a93650d)
(br 58
(k 9 18 0x48463ab224aa0aae172282282564851424c4c70b92ae284d145418eac855d3d1212ca929428482c295895a4eab9312424d5011091314549092609d0b75bc49455d3d31c5bcb94244d50147c0b919a49d5914158419a90a02ab9314340c75055526224a90863a6a31a86828cc715a2c5153640cd4d49193a58426c779722126889893f1614f44854b0734d459c8994b554c709a99a28290a1a888aa89091e081485531a24d44944790939445444d110ef424808939a24e828c919270aaa4299a2a4bc9a91f24a23e8487788b444b909e9214049a855d4124e13628c50a428a89e8b392149c91a1226648491a22638286908aca82ab890890aea5a5111963650d60c4249e88aa625042850111524c86872868a2a2b2a08728851432824f5152aa908568a14044950d1250d14542b5090c750429d0121a3b8485152024349355c30a929150a098e5695132a56442aaa2129296148455418e4aa2a9890121a6c85d8a70bb13d24a4ac9993129d531461763bc9d0ef1a25c85c8cd27e4c50d0a508b13f1cca71092ec4ac9b07b0b926d3310928cc7444424294e5222434cb57c09d4d4809553347292508109d2a616eb7a62126b69590d9051a2266a9e8a85384a92b1a28a8e52442ae444b70d90d922a4d9214c44c4914342dc54c4fcc74549e84ea6a4942ae909ca242242505570b74550d06396e07d2ed2118288a2621a22227a60888a42544a70a745422a5b93a10231ca11152c4274ad35c1225385392131c1dc4d92a14331ca3051d252ec9d18a12b29cc10c72222aa4949d2dc18e1c4d92621268a92519647cad42571)
(br 49
(k 9 18 0x13f25698849a821ca4ace9036a7e84893a0226286895a4a22a24e21a4a93624e26d25127286a2860853a8a28a304549021252a50d06090a63a3a0b1152908539ee11e9e9ae13a14642842a8a584394a29d25ca9229234429ce513d1614942a54523c514731272464949d13f28a152908a3434cb084a4a256a09310638a34544548f125084a8256aaa585211215144ac2eaa2a428089989524228d0d364254668690da1e4a70ee26c428539226386093a0ee2126389d2ec1dc27c254a720e35d532c42c4242589ae2664c4a723c484484c14344c4a494b10950429d210c74fc494909514ccb944448c35c57d432ce53c9b246a09450d74f5490a490a52c538a48ee92891891a9e29e50cb3a7a65852cf722a29e9090f4d42922266390a10d22aa48869366b82a54924a3b84292563c59c428429aec0a66246454879352be54c26c5d8a314e54533099a0e31d4b44418931c4789d1451522742c2a294e408b109d0c7214a31251452144e87d2e54949c45444c35ca0a4618ea5a4210d24aa294949c43c5852715a9a831ca910d26c608ad10d2ec51a666cb060baa621ae52489856a6a48c934548085d5312a2515252422824fd090928f744c48c909254244845488135c22a48913434cb056a12514554514ad48417663a2a4d4869b210d18e0953048aa6219a4848a9ae12a8494e136424bb44571)
(k 9 15 0x4885689118e8a848b020929228a93a0bb2454515248426c48c548a3286638571021154c4b0951098902aa88fa8a488408e62c24449293a848588ad13611e518434cb0735949f1571462b84f98e22a0c726c4549355c3486389d4448f96e898454930c74042a4d908f32ca4890a4a2ae29224ca743416e31c95444d708104549314640aae2742dd1106092616e88a1a0f626c275111021a4c709b1526c99a17623c518a4883146106888cb29c29c4783b9462142ecd91965281a48b07332c29c8f111196528548b907314a5389d2ec19a52c909166384848508f286152998d21dc418a526c4b07713a1ccb109b1521111cc418638ee5388883b98e518850a9364658f60271ae22c7f02424daa63f86e1112745d8810a9434458ce146278364a91621524084097628c7709191524244498a1a28a474869020f6a985729c2424c49b0771ae8988894a14a8491e498a28479d230492899a92435310d74844c51d24c5448490226c6ba9214624c8f0911cc770771ca2624984986945492b1e10922a989332564858110d081484989510814244c49d32c2ed31454b095928a1154c493a9222a909010524bb15a4084498e32d1d214424988a4a4a5142b501127262869b229e4c44ac9f92f4244cc545212628e9134449f0544850a319a729651655251d2622aa848668e5292928b28bb14e22c2ed230530e613624a39a12222136a4a3a266938399ae4f8539331ec246538471121cc4f9466388a8988c74048e84fc7714e12148c3d98eab87284c5154fd6512518e4544c4939360e66ba92a285383d98e1cc1cc1cd4507331c31c8488ea8a454912ec571150729213a4a10e94742caa2a121760d2a4a4a1a23945d93f1de22c48ca198e4285d84194e28c4d842490a460f25191327c214d1444b90fd5f))))))))
(br 145
(br 132
(br 91
(k 8 16 0x15e578771a228a5d89505e92629c7b9162743faa60459725e88113a4f84a525165254a90ab1612e4514438b915e688a95ec2b22262263b97615921c53ccd2268a88993aa998e28a24aa88a39454a455d1f1252aa8a89498a2aa2b28a8ac94e6683f851c574dc22a5197229c18cab5d4514494a32ea2ad2f043aae10e5e8418be066d6f5148b4ec10eaa94622a579ee958a28aa91d095514bb14e2c20954455523a628568a71262845d87f12a1d48e85caaa314f748413a2bc2bd2914f2565c94626e1d44085da8e1fc49857a52315590791a228c4ac3b895a9e5da5e1260fe28c418a99268f99a1764a5213945148d85d85d97a1a249a8e274539290a7aca514514770a1a9ea08d14550d)
(br 79
(k 9 18 0x5198a0a12ed2f04d18a4ec81ab20c5444570bb2223fa8e16120e5c8458734dc2650d06890e2729786292a24a51893a26484bb56c16c3988e895a4a12ab282aaaa17254ce51655141ccc52ec3e99621c398399421765c89114626e578ab15d5115128e3148392624a5444951318a25ea393a18a25e2b4838951754ad470871752542565da5ea8832c889769094e13717b49d1311324c3f8529450a11fc92ab22b244cc509318a15aa2849902908a28a50888aa2b52129d29053c5093b50c92ab218a10d314a314e24d750518a113a564551023b85d54f126898312a189344cd111315314eba95a8a85c45e97643424d3f14a2c624aa88f221a4bc4bcbd5d4206206a8aea1435145d5154ac5d50d27e2064349fa5e4a85e9591022064a85698e29e9f90e0ab1754ac94aa20feb188aa1a518989412a2454aa95949c2941747d01356120c3e89d94e0ee4a8538772ea5091a07729422ca8aaa2061569ba8a3f8aa8555295ed2707d05d514b098a909b20a518c5e48d1031fc17257d0325224c0e2254ad14a6c89395eaa8a88275032556d10315127eaa8519a2b28818d93142ca95921121584485554744fc0774fd610bd2b44fd3b674b28594559b218a50cbd0c54ed2b13b3441c4318568fe31452a06a284fc5452b2862a9471020e26881cc711031fcad454f7)
(br 85
(k 7 12 0x534518cd1394544855910e4bc7b92905e8af24a28a594a12ec50492895094ab2a2a3e25e4e8b29ee5487285d91512123c21ce51154a47f097a8a2068a8e20724aada2424549f8a3890a5229c8a8d94352711528a4a8d14ac3447b89354c4a47f4543f8d91ee25453a060fe1fc668a74546ca063dc6311d4845e8839ca49d51)
(k 9 17 0x1ee08e9491b0a92422522041fcb94ac0924695a1dca713a11a49c8f98e4585086693a0a131cd912729c388539521527b8538773148305952b4a42569d97a2526887288111e9082848b1293940da62a420e2689720d91eeb0a060ea49c6c98e518152638ee0ee5e84a8468c51dd2103ba3e544908af3940ee468a93444a5070a88f74fca39532be4bc4bd4f14729eac87f4acbb1270e21fc314294bb252908d10a740ccb0484ad1fc394285432ec434458e52bc5387b8a328a5d85da9a4a4a10672f4528ad0569ee2da8395e17a6b8478ad29c8d14523628a229291072948e894a1a10e1dc839ca548394389212ec4a4818e528c252728d12bc23cbd0bd29d511070af21c21c2b9962426b89096125251883883a36434a70bb15229c5189d1dcc524c152438d709dab25142f4334ad14641c2f48309daea5ed2b1070a32b49351c5b4aaa42538538cd27427453853996286234206568fe0ee5e8a194e49ca30a724d150cd17a0a2a565391617a52822ca72b4234930ad32c29c50cad28c11a1c4ad12128d5136440c5e881846a565388190617a478931527b8439211222422423c94a1b20a73652125450ca8927242234a31292ca5485e88394e2a4f70932224e97631828a28a5e94e14e1466295f2a28190d58428c4a92121a5398a13a5488f12114649cbd0a324d07062a0621a548bd53c3144089d21a23c7706314e6b84a4a70c540c4789d1ca23e5485387f1528699616d13713a46d0308da06a886c8a54843650d2340a6242a791643429c29cb92f43647731410d234770c541ce508b0a78fac7a4e11e3dca92bc57c57838aa268854853a521528f846a2a49c49cd931c7b))))
(br 134
(k 9 14 0x584d912a939150d924e0be49c8892a4740ea29c46c4cc8d9ae6c92a98aea0be2dc4c44c5712448e8b8ab250545094853caf364988a94ccac8aca4e28649c55cc48a0a4aac849d495d45d4d7454a3027d2727e29d4705b4c10d75145ca921aea0a6609d5047298a26629e6b8ba9034c458527098a4e2626b959514d94bc4fc564d9024d410c12dd574544c52709f06ca868a8934a51309d22a1162a44e95e17255824ca315e15222aa7893ac241cab52428e3190722a53829e584930ea1564ea664ad3104989d2dc9fa220a71ec498605350a95844cd311151fc9395626222caf2226c99a15e1263a83a94a2dc0931d42349397a578a91566c8334d929c49c468d91522625b8514b0ab6534c52ec3bcb08b791129a5ecc514f22635c93aaa3049f86094d12672a5218a474939ca49d2924eaa8a918a2aa8e872a625789503fabe3bc182499292dc5482049f16e1d4c535c46c1fc629271de4c479152394a5093089304cd4cc16e6b84f8d73049386099a2e43042dc46aea624af45521)
(br 138
(br 91
(k 8 15 0x5785e93d1453444f9570e953c3b84e5710bd5043b8d114263a6a0c733428cb913e28ebd8d10ee0ee579ca03ca9e5c8d11549f1575ec0a11fc5518263855b1210e2bc7713b09353c1dc5caae4089b86098e9e84987f0f22bcad4840c744c8f90e12115c4e91328aa78214578a7a2255c8f90e44d1d09093e39453cc708509f2bc3c97a2223183f9561566897211f25429e4a9ca4446399a0ee53c1ec3ba6651c224a793d2ec2f4933ad531210f23342f8669564ec4744190e35c484af0af28a5d8ab8af2be142b29d62f62f6af89baae23a28ea78cd0cd4ec2acaf5bc564a796f2aeb18ac84e95e2426bae219a089474ab1112746389a9472e57528d2b)
(br 85
(k 8 19 0x18e2b2909291495154f5258112b2ec3351d12b4a447863a4e3f8ba9214fc688a48c293d2924955f27e11d5652b6942b228a81abe4a49c9712824fd9713d0c749c5653f12134495b122ea56449c9294523a35c4f49599a4ed5f18c55c568abae60ad12b4955f0a124a448fe34439493a7abd84ac818d157c7112b0eb2b29389e9d244494895a722724a4ad12b1c468ada15b26e53c53c4faeaa08099604915d4a08811624ad491a22927492917531210274a421591ee2c52b0ad56c8f93f121345394d412b1fd470b94dc5683f94e14f0714f53506b8e29592a0fe2ae4dc9594940c929021420cd4ac8e88e9123f9ca0e20c61547b09e8e28e97a1214fd2705307f224338244eb1723188e8af1ae0e2a3a560e21d63f8f70318ba448aa08535c5c95a49c9f09b9462369e92134551)
(br 49
(k 9 15 0x569461463a8bd1261752f4568b927c4747597613e24c4a9620b92b24746685d9d6a389bade1d635cbaa562aa9c9450eb4dc3953d54435d250ad10635c5399aaf84dd5117225257c5c8c74448da9e3f89c93f28e29254ca3959242c485c5394dc51c4dd2b44451c6b89f89129c5d8a31392de2a6ba91b3dc122658a31d62ed375442224f823d5113a5185c8ad31c5d91b53c19a6692129c4f8eb0c713e6b90612131c4e8f61b231c5e86b94e5185382f53b14e2525693e4988e8b924a5dabe4682b54f2e64f48d92b0c714e46d490a709d1d6518bb4dc4fd8913f4e5352824a57b28e958d15245389f9261371a231d4960c256518a75bc24aa4abe0cd24c18e5c90a35d7306394e2544f9b226e53c9f99614e2b29284f851a3a29c29d7554429c8e8d7524bd0930a33dca394f0a34dc29c72ade2de6392b4ed430a89291625053f1432b29093505d8b91124f5891512e668a9214e1724f89093b18263aea0bb21c5685690623c31ca746d27)
(k 9 20 0x9d06d13a29cad03a98e364bd05c89d29e818e51a21dc9395e0bd29cc520c588092398d923623c9392a2e49484795e1ca0aa6893a1020bd49c9529c49cc72ec46c818344bb5143b9960e22342ed3f20608311e578771ae26a53abe2522844e8a719a35d7b0b786ba8a1ae94a7e0cd23ca385f08d29d5350c32c5788e94e35cc50e51fc931291291352566888e88d2f44a417c94a5672815a2a9475d4cc82248d394c721c1ca6389d26e3b80feaf82047f5444689d21c9ba0651888a9e5bc999490bd4fca2839a6e29e9389aae257c948568af14f3066c89493f32c5cd211261ee29cbd056a52364a083acd94843dc628a72f44912b525430a78b9a9262890abe88b264e423c3c88310e3891d28a2442f4b951c4a424c7126e2745509d2522065c8fe2f60b6759210b91c41c44e94624cad0448714a43ac8f1744084e88126e5147714522647429c9115e2e46714f2a627e9489cabe14eb7850d451722869487f0d157cf705c8bb14e35c35c7f154489454dc735443ac9488f08711e6588893a07344c75ade2e4638a895b2224e411e7bade1dc639460530733dc5c9460e6478674dd3b06711e10a2bc8302a8ad1c433a520bb3ad1105790621d3905798a29c5885e9432ec35c154eb1fc9b8e608715c20c8f32c23c1543049ca8a23cd724ca11591462bc3a54512b35c4aceb2269293e0ee0aa09d2bc773945185c94e146408489531464a81fce52420ee9a89084dd355d54f07315e0aa5c8e51022a24e8f73141424dd752529393e0b912228c713440a754c54cc52242f4a988113aa789082f54f28c6589502886728ea793e13e408a74dc3b82749f14ea28a7a36345030b90fe24e4e84d4b928c60849c8927a334a731c7b))))
(br 136
(k 9 19 0x1dc2aa6c97a2522e44f4bd162958998b140c23a4585d92a4cc22d4919a0a7484c71b2075a7a9591d0a548422d554e41d69091d46c4e4908589b2818474588852aa2e503085045aaa3aa4227a4ac54d1d19a4aaa23f8a785da261b230a335212729e86386ca9a2660a54f4d9484b29395d4524484484c74f42929ea728e8475211b255c4fceb2724ec818b191d46d5505e8ee4ac5ca7e1728185c8a7485550b91133641d6aaa420b95548d92224242b0a59466866a7a13e2ec5384aaaa8eaa218e27c27a63a663442ec6153d13d5d45455515512a5892948423c2e62b8478ee41d2113a4982753316281ada20617a9f8998bd13340d514948d03a89592a9c97510a27454ccd12b19a2755123615611d21446d552ec254a704aa6e58824c854a412aa69752aa2e475484b709793d2269f91b09f4e4554a88e91394bc2757540c4741132aaa98aa584545731cc2bc52a362369e827caf27694844ca7aaa368369729085547d1220e614e8d92935c4e8398b893a9d84dd2144cd93144f424a13a5893d3ac2c46289313e4884a94e14e3f829d1b4755106b8af14e4dc58d3125e8d84f4538b146c2ac9510358d7504995e29c5d4ab4fc332b195113f2f5250758a54f44f8af16260d4d36427612aa6aea0b1535130364ab16e4aa7a2da2e4c51852ea8ea7229a10a24d290ab4f43f84189312927c4a8214952acd90aa8b9544126aa88f14a9493d156588b093b2da2e4a70c513d29d1d484ef)
(br 142
(k 9 16 0x14713b47c9ea720e54e4ac9531394f55109c9caba8a98589ca6089c91f1392c4cd18f3022c210e21456aa62bc394b95442bccd4844e44084d48112b26a4f85d9caa889e8958e526aa8927272558578a93340f6ab89097a2bc2ad494dc2a255cab4ecf705bcb90b72eca28af89d97258aa228a4dd3d0ef09c9ca5c95347c57c5e9392ae1312e4e51311450b0aa2b7a762de2dd530ad2c260d5748431413e90abe2a53716110215a9ba6a7b816e8f97663a264cc29c554989733dc544c50a7151315450bb93e2a6538a34cc314608ad02ae45a4253a8a2a4588a28c1152152628439624f87b946408294f718a26219a458bb9512669089129c3dc5385390e4183dc871331ecaf1350c5962214554f75445383d98a5197208921c544930a928c1fd2f093334a49412724ed0716515730265d514ac0c6a892a272294ad0a487d5445153b224f71471313dd3307b87baa24bc66922122988a8a42304a71391534d44a9211822a43bc4a8b9394b12ac224262a396523e5398e81872822c29ccd52450d5351c9082f44dd2129c4285392626a2e69099614a29caf18e0932c4b71612c6594c7858ca95249a8a7aa65d8b0921161514c54f426e12666a9228aa08a9182145524e50728a95249a9034e41fcc6a622a65bcaf8af0a4abe5bc2bd3722c57cb7484f705cc7b12629cef0b71de5e8cb2ca63c2f4c70af17a605534cc0f72f5530c197a5dc5bca7898abeb98b99969085e8ab0fe2143bd4512a4854904a8cb5cca48af95e1225ea6a107244a78cb15e1ee908c50a4a8e53a062422bcd15451b)
(k 8 15 0xa28cd0af1131625c88391f3353911328a20e564a2913335511035045151b1732269885885889f2e45d53708f4f46391b04fa262e45289b95e08d44d6f27a5d89323c418bb17327c17a4f97213e4089b8b928c8d8439567b81569395e29e26aac97227a66a0e0cd46c9389a95e2925648d9724ed3348448405eade5c5434844dd3924e24a43a26948ab8a296e31c14e6684e9d64c51b08716e8f8a885da8a3b82a27591226e29c63a661126289886294a3ba0618a95841d510b744c27c27cb916e294c511b0a53148905298a4986289aa0e53829d0309318aa6853a36998a288127c5d86296e11a47a262ac44cb914540c28a52a367b814ac4a8a4c49393b08d94e66a7a908528b298e1765e839487242658a70851de4d4659560bb2e47592724a4d4a1022545394758a724c29a908568b28ef57c2dd4f5142b69098f49c224514ad14a9c824d2129e5153507d1622e44e4a53951313b1212e5074a4e9))))))
(br 136
(br 91
(br 134
(k 6 11 0xc128e31429e538f29a9613341e45944e84aaf260a62ba84d49d6042623c8cd2543687d304a781569899a4d49d04a8cd236afa26b4a662aa4a43a8c50264934cccd4e418a498bb1134a521)
(k 9 15 0x6386386393a3b8848833bc5e83ba421314cc7786393322628c90a6e4bc9b15f26615651ca31294bd2b0850b12e42c5153442366683b93a10928e55820d5f46c9b857ca306358c8b25e14e23626c18c9d1164a8ab11b20d534ac2564549b8b18eb4cd5f098a66424b1a8e13326c3ad3d13757cc491b1095cd5309d22a9a98e1422544c515345650aa3149a94250a123ac9508b4c497894a7695827a8e9132545c895a76908958ee06d2ec2849589b276136998a3454c710925484858a622e4949215544f5750b14745cc4ed2b4d40da848af172629de14d424aa82a9360f29884a85590e8e88483c84aa124da2a2362ac9495e23e1465897268a722ca15c136909352e444d1b1212ac4e82c5210851724d89d54c0ec2628a89999a4e8a889ea4220c5447715c22c44d3514626d370cd0934844549a976274ab046d3313a3191b262af935312a993b085133274519569592a22a2ec10a2551b26a4543b0d71292bc4844cc8346c571750a14d412a428a1454ab0629465c97a0ae23626d2110a4549483695612a26c3e88d4240be3f8832e4d10475212142364984a86d2c45449e93a51d55090a7aba8908bb2ae43c9ca6a0531ec4584246d10a27493106629de13a04a93aba93523e668aaa124e4908484424a319a3a85056726a1361ed532751507b15619a418fe0b7a7a4850910945426d311d613a8997663a9e1ae44c304315090b1455291090aaa1249460a522144a51554c256758958a89333ac7d03ea6a5788482aa6a8993a22628c21453d550af1d69a8a9a264252902aa528a83ea769084846d07f42421244cc514e4584c94624a1629a81fd2b27626c688bd4541fc1f4b14847906d22a2262a229a6a4e97222a1d626d3310927644d2911512a4e90131c9f))
(br 85
(br 119
(k 7 12 0x27a2c575097a364c412a98ac62a653ca39573ac4bc75a062069d9b29a97b26a48a9e3043ac4d54f2744f48524a4744948e93ea8848853c914d43049a8a693d12b4d4d95d53905ea4a5342f22e84889d25423aca8da0da0e629c9792aba8244bd4953d42423ec186c91b25e47d730499b22c53b10640d21)
(br 154
(k 9 17 0x1223a87d0a53641d46d0419d64e84a84a972255151762c65388ea7a4884a8a889b91b454910a891b2449c9d6a3848814c910fa58aa622a1629f8a3116122a8a7609e922988a3aa24e82566b92a1464f4a51533acd904594a1164aa423181064583094e5286d04351b05718e9988da2a2c6434a894e4e54713129e27aa3a7e0510fa9594f13331c4348da8e2629fabe27e29e4ea0e3189c94f0fa9d99a13e9784a8d71d62bc21cb917a1d413e24d150da1f452849a721fc4e4752441d44549309347c40cb114a6684f47589fa9e4ac9509a0950955d4912f4254b13647113720e47c9f886a8e17551c3642992b22a60d6335c1722a69b89b99a8a86ca4228e95890a3e0e248494a7e18e51ca88d73065cc2c57d4cd4f1531755b45451f14f4cceb17922a22a26eba93f51d3115316211b59c458bc8b154c911612a6a884a99a2a290a3a12b58c4cc1f52b12b58cd71511032a658d372564e44846b8b14cd4f03a466a2a4854f3ac46c335151d298812a2484aace8a848a8e1152545daa212a668a8a428eabe1263646689d1034e428c528bb25412a6c89d1764f92127e3452f14f049942255150a714f21ccd13332c2749f0454b112640d8114a4fc9109312b29c14e489624a53913314e6c8438a792629c36561115345214ec55)
(k 9 14 0x46c1d48190d109345751214741a23a91b25640ca490d59413e31c8521a2a88685d8d914e9085398e528959212661b2819314941624dcd10d146c4dd0727a1420d66888314e958474a710720c6898e18290a2a06c8be21c9526627a1ae9594f2f41645e88e92a4f82564aa3a4950314f12f1214749f08392b4544748525e20e92a063faa20d10c43442149f52486892a5e10327e48824d4721421c5393a4a84f820d2b12b2664bc8ea06a3aa209892a2826692b5b458d3d31c1334548e829c954354712923a6392110913a4bc909a2c18244a713a19c4acb18428954cc9f04892a2746ca1a1014349e8e6988ea0ce5389d1064a9490a114a9098e02a8ea8a84a93a424d10d124c2749527eb3886a8e12a9b92520e12b4048a93324a474c706723a3184a92f2424fa06af86393d07318e18e454635241d44751514a90851d0727e4bc45492a6e21c2784cc7314e63a0613e868364a71621228a8930a715417c4393a214950638e6274d154c9b)))
(br 79
(br 151
(k 7 12 0x21c56c17a5caa24889ba422066c83992114f4e45e95154c54410e2655153c899312744dd291ae56d2106c8e64a5391214fc484b909b9035b440c9105e903244b95443042e41dd3f5449d5542f43148085daa2398524c50b15d4369722a24dd3b4744dc4ea6a4249d829d092f41f475aa65e89d365610a310954d2b0d95cc18a2ed711724d86b82f5371728493b0b94cd214942666c92915f18a5c4948a14e414521062a7e26a999212f50d)
(br 175
(k 9 18 0x1629992926e2524349308695124a9992926e2529d8c62664180f69989353c27245573266a393721222a4cd3b28c4cc758a32124ed2b05390e2664a845858a663ac6309520c41d5b13b11d1a24a486a6649aa60eb274868c6959092c62063151d16f4c428e81a762624ec95a521d62c4b79462524989591d262a984e88e92554459caf18e12a60a66a584ad5313a0d94d458d3110a17a26286a4a3154b12b4540b94ecc51154cc3147f08a9723149d0c524ca31350a718e4dd2b11e43429ca8a3a27426a9da624a81728a85ca723653506301f8e69b92a23c2544393a22a13a3c9a258aea27604eca74a44a462ab62a85389bab6212a8831ade26a9d9b223a4fc9d9261724ec26ceb1b28aaa62de4ac4983c95131a56cb7aa62a235c75a7eb985452b18a24c83095ae626a1ac46a765185e8a89620b91d63fa2a0e64980a2295371cc1f4b93150307d10a1dc4693710d0af2725a4a68923c8949420a118e2a8d95d41366ba7e14e31c9fa7610a2768a98226aa8823d3b49533484326948489252523ac4a4795442063383397226e51c4d9312764ac7927e26e57a2a22a0834552b24a4c49d3a426c59c4dd335444dd0913318a1623ba422524389a83b9622a26290135d13)
(k 9 17 0x832564a8b1083a6a0d69b92b09d4cca30b190e17251835c3fa523044e9623185c96309b1de9884cc5c9d61514cc9b103424b18c61322e429ca88b118d1d0eb0c54e426d312521a2848f6a584cd2924c45417a8aa664c4182455672129584dd3518a2e69591609d2c28193323aa8884933495750929d62522567593123a8a9d22f64944949590e242b68989253bc51c8a8d94d42744948754413a608b926a2c4266909765446305c8a751c6c9320af2426c8262998c6588608d712141c932022664dc899761135444e9211b262a9a29e20d1512629c53cc54848486b89fa122c4d90aaa12a586b887296a3853d0f256778bd8ef4c41728a9d226e89a520bb544455351de13359c4254b07d484d906b90a24407d29d2122c484bb2266284553514f27e43d210c5252a58e92264997aa986c85548a9b21a24e91a0d611a1f45c91312a4ea6a0b903ba6e3583587d4a454d334d4b106b916266146358e651c4cc898a51462549d09f9132724549992210e4e8c2a12484b93142c28185848b2343981dd3515141c958c60951ec256399166294e18a206a388189d25244c6b06b28e6c86c9472a24a49594e77841c538e61ae9485389a93a3184e9de1de5448f24d3b)))
(k 9 17 0x2521b26389c83989d09541d35107252468ef083a722e93d29c3440e2b09071a23985e91a0a71cc3b89d314af10315f1074cc8f95e1dc12935caf22c2e4c705298e47a9e13a1161dd211292f46899614e0a340c7713d1464a80a29092a4349b09d34428cbd09d14e0ee468c50911b229cbd0774840ee4848d0d92f4244c54349e82650d26c4e4d12bc4f42e49b3bd2f07594614617268827241a6a46cc760c9f8ef2561721728e91b0a74ad0305ca722725388189d53c4d84d98e32c7b04751b2ec4e88196223c63845503058a9e9597231826cb907b1364a4b117a1726384ac630a72368e9092ed53080a063445382bd032124fc908731a26589b11307354cbb0bb17a26cb90d117a518518899a294a5e06891e15e5c83452928d3913a0ee3bc2e46b09493d13d1ed852025385391e28c7304aca347d4f058a523443449d32c51c9c86b095364c74ec871330a31032bc9d0d70a31dc53ade08d3442ce235772f435cef4a44347781cc9891e9e90d44c3153335c688434bd41c2549b0b11dc23629e388730ef23c14c3898a5790e23617a0c54d4990c626c731035943350d103095434c110723ca713127e1574cc4e91f0952be89889a1a226d39871dc2f42c47711e26c6890e5daa626a3449f89a93a2668d9031293bc0872ed290d117a8d89b1aea984cd3116747466a1a17a2767790d19a47a8e2a659c5385397a26c14e14ea997a26c1825e8ee3985389b09b46d03062a7a9484d49527413a949a20a989129c7325226c4e9de13f2ec1b4af06295e2944897a12a26cc113a3350d4bc93))))
(br 148
(br 91
(br 157
(k 8 14 0x11318a4d44f5211ca749250890bd31418218a4593e10a4c8a91211ee51a2614653a3a15e07b18c2993e0f6438a994e23a53c53c6313e2424484e98e11d21c224b9344a3454494ab0e504490e0b14542142aa3a8985f11535c4548e9d64088e9564982146283ca6a908909a228a1462ac852a44ac9d40421c9f4f4e524a1d4898af1453dc27c2998a2748b0630af274508628f744c538f60a72f4578a12ac314b38408a89ee28453a565c4315210f7344a30aa8c553c53c97838aa62a56508150c688b08ad18a4f93924d09)
(br 143
(k 7 14 0x4389ca260e9514b48428c1474728bda42a982825dca321c4ad2f12b2344e855906284594f721c3154f54c1322745090e28d130ef0fa1ca68897aa62b4934243943dc97a1244d310a390e9385ed0911324297852caaa1224ab49210c546d5312f28caf0c18b294654c9aa9e10a688ad097a9e345131534acb9)
(br 178
(k 8 16 0x13726aa18b194349d150394f74cc93a1a27a84826d3314229e52c9343c53c52c639512aab393546c3949a9431ae8793321244d8f040a1ebf815a87a6a544a592b61c43d6f11329e8d9670b7a5646c8989aa9e7b9311134dd5310104398e8a8a29312261f4d108aa26474930c1434435090d107613c21d5308a90d23421d5331c2753507b2a44d48688527c3ac988ab4aca114b09890d2364994526c9388a97242443c4290e728418988958da4e4849a222c45535098a12868a913121a7291b2bc2a42568e9820f746c438af3942e4545131eec08eb1ae47460b0a5142153124a8a86083ca2a8681f4810d62c28d9150a1314a293124a8497aaf8498368bd4344f94510a2a6548368853442bc1ac21c9342421249a6210e8791b39426ca18a34ad2f)
(k 9 17 0x4542149f15222a8488a9094844550d0a298e18e8a8a91de4349aaee22a4d4868f62425886388a90a27446d211524243dd0d54c2ee54c2621ad43121099abe9c8a9a562a8ad13a4fa2a27a4744f50913725654d1506d0aa2a68aa1a6284851d214548298a3121146959ca0a5ace46c849de1153dd770369de5a55544c8d8a991b31421a485532c652ca8a6a11b54d151153954f16749c4cc7ba56b0a6aa5890aa62d260963212494485151214ac44ca3139098a1aa683ad392b28a886aa621a928608608d61ed1d4cc1ed2714d18a4948a93546d5f06d0998d672955109494555134bd8f2bc15f484c50a7a362369e90f39486844d1d5149a86154f2ee4ac569314544247282148910e8a85148b1567b81b48b13e2245097611b3948490d26a35c8a94e30a5349e95111b314a289ea122a4728899452149354c236728b08c54248aa8e24e2c249ca2890a2a15e868a7a363dd431451214747592628c13553c9326e52d0f050ca29354854f050a428a850d212968d85bc9aa9e4ad0f1130a8a3a8d91559c2bc898898fa1165c9ee2424553754c14b2e47ba361728782a2a9a3a3e93108725684886a4e212454a19d62966ba8e0934248990d11d554928498a79ca215454bd9d12121e424615151135844cc95a4a2122828aa3624261c728c298230a8a9551854946ba3a21226a9094b21a26a8a86091524a998af94f2a21aec096f13d2424488e9ee8d89593d43d5312726645424d1b11b2b652c4cd5353d7711510f21c3ac84a360c11d63ea6626a435271090c620c5188da2a1569997224e6ba8e1ca1cab08394c55348693d24a0d64281550d5552f63cbd))))
(br 85
(k 9 17 0x11b1493dc6c88488ea7a0d921d671631b27b9060bd26a419d210d4e48a895aa225649d0928c36432d151ca5883bcbda3e1d68d9260e51ee868434cb4746c8c0a2a998a29611214748389c88390e49c53cadb264951521209a9461a2839214555111d3bd3b12526e4844551d1214344dd0903f8869153dd7b2769391d28a22c7793f08d962ad97b64ca384750922a2c49c9074ec9308131e15a205650bd292518af10d36422a8388aa926046ca8e24c594514b29493ac5c9091494743dd2746c49c57a6ec189d8871ae958928494a34345893d1d20f7434a2a9a21236539095a4a565150f72562c51b58c0ea0ea518a50cb2ca72a1a5644d4528e54845892511d27e4acb38b39ee8d8b682bd3928c4ac9296264c8da2a0c726a394594729362bd1b0b924a2bc9ca2a26a5e9d299abe1de4fc1fd330e64ac1de212bd93327e4992b0934ec3bc735141528d90921a2129f89f256b28869090a757ca887f24e728afa4a24e544549211ca51a5e13e204215651212365154917b364344931152bc24ce50d925e5b4929212ca23642892a1a212242bda8a394a914931e48459c4db0210626c4c48a90963ca109eb1e6c8bd0998fe41c6b9261334dcaf0d118e31e868bd0e91eec08e20e528a40484aca1ee9888d92128a4c581145242a48d92a441d3b57c1a2848508d913a4f88520e16227c428af45422c68a3a1d25e88d915484424e55443dc27a84a3605e9d25246ca36a288d85251b5141fca29513951d10913d3648e93b15e9285eca2a128f8b48d9434ef02a95e3a46c9251154845491f09894a2bce511f4043650d4d553)
(br 79
(br 157
(k 8 16 0x3047283046ba7231c394f74751324e0f751428a4685295249d01113214404c5093182514e548444c729392a249d550e50ad2263028095a53d431674e41ac498a71011b5610e9205211b2275350225673949ca4a0e525e126908a7a728e8ada8a4d50f11d11d26a9ca0e28639450cad5146b14e15f50c5507b89d5151309d294514c502b4f714ea290724c518a784e95a1ee59d2b10218a5486c8a731c0a6b09ca12641cd1554146358aa9ee0e64ac6094e14514a3147324d1d0cb1b20e262851a5618a539074950915f20e18aa784cd4f4d46884d4224c52e43188d11e0af41c7b8e61ee438a88d915e6b9460d72345793532c4cc41cac8d128d2714709d0f721c1c48f0389ee39841c7310ead82f4b915e3594629d4304e9463a42bc4e96213a39835a4254c999d60732b44480ad3dc7359d1307b8d11cc83a121622bceb14e182274d724d15)
(br 175
(k 9 16 0x9784554f13641c7b099a1a43c8a8a1a0e4984353308360c43484890a0e4983d89310e7299615509b454869b260c1ca4ad0921eb188a9714cc630a321c6b8af20eb18419424ac1271ecaf10a455332a60f71ae57a2628e2667b8d720e498938c111339492872a3a2da4950910918215490a1a24a2b2aa8bf95961498a2a10624c5195341cbd13f1632a69592110943c455270498fa1cc6b8af43449c8aa666cb1e0a518535c89ac26344241e484b4a2754d1212265347481554d2956d0c695230e315090da8e88e90f20e44c8504da6e474879ca0ad4842b4a90794e46c8e54d41512b459cbd1b21ee50b0a0aa24c6ca721424e5790a13a498859c588f70af133285214e44289f9d2b6a2a1134547483dd134049f89ca1ea2b02135454609092e2152688548498c1114424cb18a408548578a11453051543d2b4244551323a1a2a288a109455251450da628d62d212634440a123a48a8af27444c10e5e8b90832665787e102499ca1ca0e64090a22a26c1529a8429368988a9ae23a5780f22bc398670feb39514544e97210a5295a25e42487933226226938a28d115e22a434a12667ba622122126352528a21428c58a2a6caca074a6e59c58d2b181545152c25342149592722a8e9451454bc9284d92f29e302a68729815848a925434146938aa86094290860ac610aa893524a838318a30a341cb099325e23a498778d91263ad5343d49)
(k 9 18 0x3da3a2e452cd70a69ae434a29962929293f0cb41c1fca291520e428c615a28a2ce8a8c66c89393524a2728a81fd074743650920d6312b24e4248688a8d90bd1ee848eb1392a28382f5156044749390a22a658c6a182d2a1a0e4988a83e8a51ae658f71151d635cd9092a963dc5197a07926c5c8869ae22ab3a929984551d1d609b26620d1521e4048490d2845184cd4924c35c15436a121e4428509525141c4e507b9ae6097a0aa41c454d71ca4343ac6ba3a23a4347294a1d6439960f2434939450ef1ee21c868a3424528eb3658312123a22a3dcd9083115365070b69511d62945c97a1cd0f0d924c45420c498af41c2bc52d692422152b13f1094ac4252113f4544553336447456c871723ac4da1ec788a88a90a2a48790929a4d44850d0f710d22a9b89091d4cc4d499a0e57854855039a0e579260ad454484a91212149a8879ca1eea29312f44349a8579592da4c484a2a514d96043dc72841ceb2628a94b1373a48085e90715e24d1d0a29ee1b283a12126424568eb1b287aca1ca15510a2bc72a6e9092504d8af4dd1528a54410e8a8f711551c92a562c64cc485511b28384482ec534744988e9361cca28b943d4954c2ecc783459d3dc2f4508455673dc2bd370c535d8116f1212f651459d813dca790f24c31c2b4f726e4c43dcd75951304e42a5332942bcc5143262266938b929e728729822842722a9b286854a8a54415e72886ada5344288694a1960aa0d65e949434729515545254548423a99a4a1334742b45194a2e47589b04ea662987305ea3a3ad530a723a49a1e0e52ec3d8a9854cd917a928e632c3143587115a51839a8a12b07354cc509d4941cca5053395651390a31c4528d106bacaa28e514e26c1b4ad24d0904397663c5189b035c6b60ccb18f2663d8930bd54c0ce6893908139460c43d692a29b95310935c1ed2709b24d6544d2f)))
(br 73
(k 9 17 0x1544685e858a421ee688a4a0e29227a908bb89d4d58f18c438712f48488d121102628898814d421ca91092742bcd159c14e15e31450ca71cd21145424514a1a9210e474d122c28c528a715e7288a8b0b2641d3f09ca12266474f707329c6b9de1620c54243648d95141c0ea8483647941c74b4e46c9a9332a2839151d226686aee0e5234434a1af622a9a820c8d15a908369521514ccef02aa1a4d4d93dc44c266544ef0d91c4f7089314688ae5782122ce8993b27e779211070a62a95e13646c4095214a2149a945071454ad21c26c8386cac208241cf7099224394e9057a36365391151b2398778a92b411d46d61112112569161ca1d42a89b3042629993f1ee41d0d29c152295131212725782f8af46c076344710fa2364184fc8126c1ca5491e4388d84112128a284284a8a264fcf7087344572ed53109026d214748113a1027282c262a42145484a9044ace3dc539ca1d819c4d84d94eb38449ee8685288708759cd104d94e14e398570578a7484314a91a22ce7289b21c26c53a1a2f67b89e0469ee5787b95261cb385494e0af584a793d3143f8538a926c1c4394af14e26c29c6c8ad2a4204d121d5310d34a514424a924210262886a0227a8d8579ca9f85489b1ca2123dc8697677a5e1454048390d23a19617a2b9d61d21d214a8ea9e3ac479150be5d85294e0a315a528eb14e848a28518d11ca8e8eb0688bd28ca9a122722a4a708b23a3949f9964384356911d4e46095128a17a8a90935c5244ccef27e454728d126d47)
(k 9 17 0xf74ccad95e11221a474225132bc688d70af0a944c9b09b1cd6702846d4342e4579ca1ca5485797a344a308d0f72a46289b0bd35c3f82f4890d926ca754c17a3648f94e7781d23e881212274a70a723c514b90a735c31c29c52a3a14a848d70c72e56310711e3bc458a60c526a27a5e90729c1de538779ee41caf0a731c7304e9122bca78d10e941c3a4ef11520e63a660af0728a92bc6759c23c2aa778a914b4d4a884eabe579ee1de1de4589d35d131270728820829aac227a90890a9e18a4488a88931c4244553541c4d4579a251a760ad2f62f66892b28c3589b17b2ec25823a51ace3447282a50913d830d91ec42447c5354c10a514d111b1021ac519ca3bd130c50bb0d929c364a32f4778e613d1b28490122c4e8cb03655329d8318c1ec7b95e2a63bc22c77ab626a4847794e1ee658e60860c63598e17a3ac29c2bc2be53aa6505091962c44251d22c3648a98ea18458508ad1211ac0f6909de2ce2b5690ef364af1ae31d1308922a41c1544092f56c162ad92f2b42f44849a95a2a47290729c63c4d4ad10924240884ace31c53cb1a568f8689211394d48a8e51514acf7109364a34ec18e5e8a71153644d8638638bd0a52ed8329208a91a6394222a306639b24188d9510bb14e5e85d90618e5082a4831768f82f5093655303951d17ab199618124a8485ea2a4e42f549063a2a428778c736421263a7632d4313515217b4249c88aa6a6389a8839432764e515149474d11151254ec6590923e7284ec7b8851caa89154aca351c87)))))
(br 91
(br 157
(k 7 12 0x22c7908b07921c449461deaa84848b08b27c484a344c1128a9a226629c424988f229e1e5152a2989091124847b8958a3455810f712b455550ab9ee5143dd2122a126998b0946898589a240824249a021534049e8935152154c368851127b8c6202518319632a62a618c93454152c0a6620215e21d15344ab1130c628cc7)
(br 175
(k 9 18 0x89176395531014ac515611315441363b8869062262642648310ea98638f625655aae2c250c2650d07e1ee438989391a210226ce5135262868b091b13659c6887e10243aca20210d55cc0a6614e4cd1b2ac3bc539012f24e4a38aba66168c507d2650d10e07f06e1ee5448090e8d87623625e23690a022423941f50d4cc21468a7a558a08988999410f6a7a3651ca1886a5e424811612624d44c5211214349ea1e0954849a8c10a0a423050d095544434a888d0aea285051b2ae2624d5511413dc8144d7324c2428d88d9321329b84ad1b0fc46c870992023150d0f70852249e8bb2021a22a636a2a5595e0af224988a78892aa18211257a4228d1507291521249aca0ab236146b0926a888a94b1d228d470ab1265ccb2a7a1334c49e860a124848a94e0fa236a893d22626e57857a2a1651a45447d424102a893d22a46c4490e5d85c8448c209918541099146485510e51c44850d102628548aaa364bc5552712123654ca894b28a4542b53544c5cc46c63573484485332caa793d3dcbd)
(k 9 16 0x59c9a9564dcbd94b256316b984d8871333ac850eb18c18e2c655a3e3d89983453321a3bcab2860d719a99a9a0815349aa1e46c9306311b12718c2ad3310c758629330c121a538869123447b0ab2125848690f2364985051b26e31c5c90d50cbd09916f26610642aae18e418870ee4c8bb0f64951f0992bc264630812ca1023dc9921a49860957151236498999150834ac9b95e10a212ab92547c24c24c8b176539562621ee5948989c93343c930932025444044993221c26485156ab88689090a314214e51a25786690925634472a3ea684589511220c20c3dcaf45427c5798a0899161dc9f11320c448952ec11224260916558998848c11154c43dd2118c4c4909065384849aa3628e9888da66236878909094343dc8694f2ac21c55a3e4997aa98136c091f2644cc8f906081264a30c61330439ee4349996546c930b0a6652ca1843a4eab820d1b26e4ccaf0872a64cc344b926e8fb2a0868855848d95324c4ccaf1652a69b8b2a4e55c3bc68a3e5581dc87aae26248429e9ea1e55c9310d15328690927266132728d12bc2d2515531464cc24ce547d4d13d2624842a65ec4f926435331212248f89096510925426290aa23a43ac224af4f4518878a7a3643976282242848a310a628a981f52124c8f886a6628cf70b4a422ae2eab389eaa62a6c2a8227aac8909535542369eaa217298a2a5eaee102434404990d10d10c5394ab9022ae26460a1a498424811728f83b92518a3944c95e20226485021ca71ec484f71122ec0a65daa650c4c51315314e3bc9896708d90e10e345651ee224811311452423ea1a4997a12121a4995715e2668f8a31a226612619c43976344bd2ad2f)))
(br 85
(br 151
(k 7 16 0x24c99899889058a62a8a06519229a8b10b127c4d4930cd2b42564894e26c1fc890819cab2899a4a081aea3bc28ce53dc9990a2682a48504aa062a48693565d0106713112227a388ad12a256909ee15224c3f85487f40d010a947c4048909129ca503faa20e61c4b90e52244d49507329c14c53a4e2a41fc539de5d840c7f15e1ac42440d0117614a5190e1094043f89119c2c4e506d1de26c3f86724cd1)
(br 175
(k 9 18 0x9e88516209133442a2a20e9c96151c1fd2b40c2a44548190a4d5011752720fe6695124a9988a8a7a0646dab18d2a220e19d0314eb988687ba0641c40c99853ae68d92611614ea89252f42a28d8b9a4e658608aba2a17a2ea4f8959ca3bc404a4a06122205355442929c95118211b5245e899a068a85057312b40ce559c14e7288a90140c22a48a922024299a16228e8d9332069289a13e59c8d8998808f74348d8ef5cc58d651354dc2f457a562560dc86aae1472c451c9991550412a3354710e46d010b0a024d49c9ee81b2e2fe58451c8aa0e1614054513b5042a65253b072a0eb090d4e415a8aa622c24843dc59d154e45fc29d734c4808a496751d1b16f15165c1fc9aa2a1150874050351c4545e94e958518b1854ccd1cc51a2a21254d01056844aae1fd532c67ba6e0912549a9210952a45449590a15e4ac9c84289b4c5154cd810af0610a990e8389d9612caa79312422b4f70611224c4a70931214253d0728930a0906819ee29c7f133093a42242ac94113b4e4f71534f48913508740c40cc712a10e26c24c8312a54849c8b152254cd404a50589092424c4a48bd15e4ed1513307f454454915444549985447296222d830935643942723fa2ab3a8e133394276bc945242544256a893b525152242a62f48913b24c58a7a0528fa9084992a54425452a1228a36836a2a809a225608b1cd3726649c0b3a4e8d91529e4192515e4acb188d8af24aa98a35242ce998418ef46c9316524e4dc9989b9331061c54f25624e838a891224e1c53d11b454bd13322a4944052712741c3dc988951d28d8b9880a364cc93a4224e4ac8d9211de54c99aa24283f92b18e2b2a8863a0e2c64cd2755cbb)
(k 9 18 0x21c7d16224c2048d9061264a8f72c45d88d95e13e2bd151574cc3dc2ed152f42425e94e4043dd03043a2a33454a3e1ee14e9988710747c934d41ee8d8818bd1a227c710488e229d2b0f723e99aa20fa13340c58d1f4d44984390a10a27c6893313340c3451f5447f1372025ec498ab97b4cc4cc95aa24d8a8892a3e0b79ee8da6229e29c1eec0aee5bc8fa7a2de55c3dd1f4ac1ee84a6e778254f70f70d62a49f18e29c2ae5e9ee1c43dc6b08724c5391f2664f480a6a03392a49855ca49ee24c6b16254859d1515117720e9a9ee26a4553718d8116721209128a7bb022aea891f3bc2421269e9de4043887b8932a44494a13313e31831946938438890939128a81f4af13e5883bc8724cd14ec2e649c13e9d9962128f9461ae21c14e9c8c0a6a2123bd1f60c9b85248090655d270bd23eb9af62762de4ed671350fe4589aaf63bc9316706ba6a49d491968d82d29388511b19a29cc75243dc255272f445480a762a249c8a982494a893922aa488aaae24e4290617a5180fe8d8c624e338872f627c5253b32c212bd9011451ee2768a8cd4d45249b1de9b8455491de22a9aa3eb1854417a4ed7324e8a90928d2b0a496d1394d4778d25443dc54515214212778a70914d43dca92f41fc4392612612629224c4894e9aa36a98a88a8aca18b59c49c9f13535ccb16719a27253d352a24985387f18eab880a76998254f70cd47c26c9caf60b126c4e54913950480ada1574ad311570c11015b49b1d6998588954ec26c255570669363f895a123441c45147289519a22c488854ac87276a8822d3906d28c568ba90e2ea5283692a17f5841f52b1ad53c21c95101294569ee14e1d63f84ca9215a4399a9a84a89596210e9d84a872962424a707f3dcef40d47)))
(br 79
(br 157
(k 7 15 0x77052a4224c5e98a2b43ba8a7b83dc3b9264dd1516f0ee24c5685e28a1ee3ba661268089a8839264cc6296f2c43145685188998a9b8d11ac244245351de304a709090a1263dcc11120cb4dc3948b2c44545398a1625182c4e5121314a92044844545bce524e1ae999512c428c112779ca7b8244a8a26484848a531454ca19330a39168194e5c822d470a3454c7)
(br 175
(k 9 15 0x1331462925c87b93744c17262a06102418d622c518d108a97a32d350a324a22d490b920c818ae091314264f71211ee5e8a743414e5e88aa9240cc7062a8e4e4a91822bc484bd4cc4249c92125e7b828a0229a554550712149a90909b3956122a4082b453aa2434730a1a2610297887a920e63dd031512029986283897a86a8a49841841a2a2ec1cc1ccaf115202a4883196a185e8530bd20c2f5650b130265a662a218ac18808c71ae998808fe17231d151628180af4353320cf710d10f296a2840880a1aa187b8404908a2868734cc9312c3dc3dd331312921125e8cb4dc1762ca9b97a24844cf726617a8a9721ee22a5447b8bba665ca061262244cc4ccbd29222c9b9273dc4256510751c25452a0286828d1513159421e8aa922668084cd0140cc718c3143f8a729210351ca89330899ca4249098a29cb90999624544c89b98a5bc810c50488e5314b9202b08122629721cc315331263dc1cca7202a285e85e85e89a7b87b9121064849989329c3dca49092426049c98a13280a1a2c622499881a2a638f629240ca5909040aca628b2af2202b784845550140cc08bd2ca998818a193943c5fd33262266958a49654dcba9134544bc95824c7320229ca48b959c4cd77089a064bc959ae0e683aa226e3029088aa624e42bc5ea66116a48aa9452925049ca0629a2a298ae609264c39898aa2979073dd53)
(k 9 16 0x28c990915dc75826c99176428a327243c28d3340c5d8314a326640cbd14f2661985d88b146428525272724cc8310d0810c1434d710721ccb60c15229c991720a32e47b8a72f42645e98e0b940c871ec35c9988a8729510f28181b5152448484248b1465e972172a283c8950c12924c4f70912ec29ccb0c14050d115127594455490851768785ea6626643d0331c630a8a6216741c9994d0a6a72878bd21286886a8a498538a3a922063f8851472ec44cf7042887a06a39131654ada70f72bc29c4d48a9331333dc808c52268188526418c1154dc631a4429132661694d42647ba660b1272a393644c29d0f14722d0308910e2ecaf60c0e5544af09b9ca6294920215e99850cb12022667ba06a68544449ee1cc1222e47b0f71cc44c8b31414c244909511515147d182344304a6951254388a88ef224bb0f718251c999312a25397a1762665e8a1a9a43c404c10bd1333bca790710750c878e60f74cc8124d530c1145212808aaaa2202898d10b98a33dc205331031454849ba022023dc52a1a15e5c8b9832cb2aa2b39471ee2869b8a49de21a9397624215e728a492262a9a2c22244c47b8d15942449098a18a9985182ec930e229c484c51ee39aa25e8544b90a331451ca71132ec2ec628e63dc54d0121d2f)))
(br 73
(k 9 18 0x11314a09e916545431222a2484ef18a30411a569351a265a7626c254bb0438d120e35c7785e8ef4cc4d95e1fc2c47708188b0819163195a1092b4ef0ad2f44242b50312a2f4991220818c6a198253826d211de2f4bb54c1a22ed2f14e25e0890ee9797608951c4bd514cc1ca9798a0894bc539eeb08b0872a5e524989215bc21c538891a215a1ee484a70a914e998c558411253ade9d8a689b031982538539521fc2c44d90e1092a24d9ae14e56aa6408438b389a9d66582729a90e53d431674cc8189b0f71771335449097a7b89aa0e5343bc992bca38449391221674e4af0af3dc5049ea9e4388109090e0ad4d4334ef18a538d10a741c7303888321c77976039abe5394710e4d8a68fea982c41622a56707154cbb06297a5789b21c4d4a99ee19c4845e83c95253829ca895e14e4394d1312f50316715f29c5e9de97a362121392f23444c96957d3329a16718aa685398212a548cd4042a4a68529327b8548c52f40aaa68a712a294548bd04d9522bc484bd4cc4cd650773143043049b29a808bb95705e8a61dcf72ed53019cc10952a49b14a0a935ca329a1465e8bb51d0d)
(k 9 16 0x59c8f8288ee21a2e50328c6585489b9ca3443b854aa65788687316728ca71612022025849994e152206848e528c1dc778951caa88d1264424578819ee1ee9e857a6615e8f8cb099102514a88c12424c4a71a218a4497a18e2c42f45c860a7a0e6838810ee1212e4468819de448818b2a12292908255214f41ca449024c41e4c120e6394e07329ccb04c8893dc3384494e08944cb0833a9e41c6897257a762260a751473057a060e6538bb10144d1b1450732ed4308188526c44c29c588e65d91f0f72bd5302ed5160ca311f1761cc2ec8f87b18a518a89365c8568458aa544488ef0a72bc14e7b85398a4548f97211614e5787b972b087b8c528c5840a3584a73dca98c523e408cb08b0809165694e116628b91a2196528e62a48f818c818a929c815153b05d8ad112518c522a2c42a4748b095122a4ed09112538544a7514244a2996212504a89531390e9102224bd2025385e9530bd106538b4a06a484bc50d3940c9b09b2141069a8e514950c4e50332d1b09a95140c524a0a2a295030a88f29a82069aac250418d51394a31064e484891256539412a22146291614a5244288126c23e7297614a47c4d8bd344b951c47c176b284497a1672ed4905190a80880a3e13947c8088a9124ad031154ed47029844a02455471392ed5331c87)))))))))
(br 133
(br 94
(br 107
(br 132
(k 9 18 0xba9574ac49c9490626269869a42050a7a9593112126292aa610e27d2f0c293d224614ad44c1b4a195725ea294d0d0a8a928928f2328538aa24a3a89594125e1e4a19ca24e50c89a2a242514959152548109ea9616152d2914b4c454d2d11514547423c2b54514511e9e96148452c54cf71454852950c2424b55314325a48498ade29a5149893d25aa584baae898226a2ada242395291569792613d2ce45831a3a4943c89e91e13d4947b08b11e5d83192527ab18458b908727a6389f13d23d4308f09107ba5659cb925c25d5312f20423cbb34c1569e88aa624b49390625a4bc98926a38368778811434ad2908148411644d2912453c484b290225a8784954c4c46085d84488b4a4204c167496957152a28698a98988f2252a192b10e44c8b0f65c841890aa65596e29e25a9e81ad3d29e1562ed5312959c69a5614927a2552b4844f496a5e2825349ea26888514225491b255cf706d1b28985da5e11e1441cc9f0ab2e4910929ee4c44c5131614bd7b0baaa66382ed2f1132443c9ca17617697a5613e28a5384488115a284731562ae2acc70a7a9a142b69612ec4c4a948523)
(br 136
(k 8 15 0x15112f17525ea8ad223c428b124a608428f24c54904c951524c096a2e49489894d13125659cb10934d4898a7a5e6c855826450ace2ce31c0e2329566c92a2a65886ca260e62c44284fa265c8b08b94bc31d3d09e89f2b6899331614bd294b42842a6a48529423c813d5d54924a654793044b45547916d2844b4a51829485248b1a64d4968b794925a3c84aca714a4297212e2461515b53327c2ec4d4932c425c4f84592d2ec4994a14d26aa7896a56559b2908a8821d2959c4f533131135194998a98ee4b44b53d2c44d454d3b0794f52104855322c69a564bd0f06c9561725849489da9e48c9590e2d236453c27d2b2e447855a921dcb113313353c48d4126a2529da424f515)
(br 134
(k 8 14 0x4b8c222ca683e92d214a08a29312fa112a49412a4204548891e52118d0a914a9085ca5a5445a9154a44885493225a25a5b96526225a262b29524542255112d1524c5490a28b514e4489189314ea48a2952908a4899a4a5a49684cd2f59450498a2a24d2930418c3d88b07b2542a4bb1214849392b0ce4092d26a48c19c951294bcab0970892ac54c8f0ee498a48b526451c52c1e45d20c51c418a607b4849788348c07d53d2125e398a391625a4c44cca8a422969484aa464bc931511224c53527cd9)
(k 9 19 0x87b02302a28a29820f7204b913348c1a44f4b483e9a114aa28b122429a2c4a89696749e9552c29482944bafa4a44a4528fa0fa5b89485389f5f420cb750c215232e5210485295f425290a4651d4909491315629c8b06b25c7d045a52a19492e42e4a112226454a6a08b12e2b4b9047a926084858118229415a25d212465ca5226428a94952a084a422ca08568f2282429721422258912312660a429682acbaa42252b38ab13d4a5812ca5a5450ab15a4957112131c2d218a2d442b3a9087920426a31494a421ca485330389262ac9aa5a0652dc9a923156a28b4a8225263ac22c24a442a9224224255a6216f484152909510a6a4251d6954c24ac7a5258821e54926544a28b50a963c504b71024c82a5610b7102728b10b14c42dd450c78b74a5512920569161ec4194a2a42945b87129a2b44290227c5343145394a4b8528b708b664a487350c1022b4a19161cc4b8a94d421454a46909720e64c412a1e521152408918a29022a69894752424c3948118e246a2863a8e2dd4113d0a908129c4f89096e4f4e509716e5a899a4a0d62049e8b78b72ce49a8a949828e8d902d49f1262864b85687d2045383491e9482d5292ac2524b84bace26a12e94a2612e7b9721612860e625cb94d4a48890b948c2e4b712924c4a45c8f22c2514a896906292e29cb9292224810ab19d2869494917258a420815842422dc8951428aa48ad94904fa3ab0a4228a7792b4a44f455c3da4263894a6260858d4112b26a5883b86390eba9610c15242c47919d28a5249517512626a4aa621264d51308310a31c5a8bb12e204524791564d52136515))))
(br 92
(br 85
(k 9 16 0x1ee5489112e25c74a7616e7b91128e23a4d44d52b28e4448722c4fc4acf709694a438439022124fc968ab94e8889689695a4744b87b8fa908e60911cca389712d20425c48a2258815a3948b09d9ee2a4b714c474569471ca4b88f10c20e9084b94e51c29453d2b28e7b83dc8b13b29c4b8a93a46308f04091e294f70f715c394b70495470e53a48f214162a88f70d628e4753b25c25c26a4b8d63989387329d330538a9111215211221524844f26610e3585487311674906031902294f72ce0633dc3992e12d18c1ccf729c244204f713c11e212a39ee444b38d60e623e51c471ee20c4948f0ad29ce90215331acb70970fa0fa4284d4734b45486c9062448758c11c3648714710c4787490614e0f620c4711e4282422c52d21c21c8514c3dc49ca708b23c6305308e1312c48f24422c4b44b51d21c2144b563262538e60891ee298478c6242419529184884889710221c26a49447222368438e25882447311510a388653641c44547d0da1026c91e10e4184885b8851222984b84b88716448935474568831841233954f20e0c62423dc530ae4f8b70f61cc23a4a4969112422529a8a64389489496e0ae4584f1352224f9063a888893a6a12d2143a87b0fa5b8488850fa4b84290224e4ec8f1aca3)
(br 105
(k 8 14 0x2a45320d2b424979310d625e8f87b8b128292a8e29417753c9794720e298c791f1ac58a6a2562c5110872ce10e1ac484834ac44c9381e90e15ca789094f1842b47504f2248b2dc28e53c8b12f4ac888a64387b0d608353c4f07b90e2b835853c751ee4590d12f5ecb3821d4f27625cb18830d69596e5184582768a9310b39ca54d0927e368628890d6a2844a424b859c25e7890e15d4712d204184b728c28c9103a8872dc84820cc525c4494a23841c8128e25c3583aa222248f)
(br 81
(br 173
(k 8 14 0x50c3a93b5845293520e44ca79ca1ca489550b0a1225a454a39352b43ea125048a9211524b4e51432443948490643886a6a204919073943bc592aa08e4894f1a220c7b0b1906129584b29ca135484869151dea78d12aa5b8688a4a9e8783287d07d14c3987109da8e8389294f2622da4620e8887306522c438791f4388734d4b107d05522a4b4710731e4d903996247832862872418478329061e4571270a626aa38908ca13528e418b1a22485611352b448441a0e13521cef14f1212b48391e3a87889389aa8e23cad08aa6a24ea39215845851103c96e3dcd11ac9f)
(k 9 18 0x364345511151155446c832a4aa388ea4228651ce50458630ca20c3993e29c50c8748c23a7b8a193329672872a46948788e52940728ca8e915584928418ef53c4a50d041a9e1ac32a42344b70418915444ccf115136490a2211e18e4f89d89893327c92884a46435471232864849493b21c394458c713e10e8384386325d350a1a8e2b86384ba8e41c2121d49115c43a221ca3dc3dca794720e3189d92e14731c3f07d1524248720413e4b853ce521e4588709f20c5048a91108ea4229ea89154a4788ea5b8bd8ef26215c86827d4721e41c3a8879631474ec874d415c8385110f28e3a8a790e8884385d54753d230458ae0ae8383f1de40840830a423bc4ec6b0a78b7a42458870873bc750ef51c1163aa1a5bb66298a884c51d10d29a94a5a364364e90439b254511096aa22768883a88995521452a3a14e27d313c45444ed2d24a25a949ca0652942a27292520423a295431434b45453b4a4474a6a4644521029d431cca389586327c7b8b714e25c25cad1ac68896a0e9d8688ad44c2c6958b393e51d2705921c27d4f07102b8e224e3593e29e5445914f43c0faa79ca41c0d614e31916214408a7853871162a190e5688e1389a88990251c4ac2569d8c64b852d3513548ca38a7a761233bc90a8610916148d4328e24696887a6a4452b21c51c4b839a464444449192214f4d44ac91a8e4448727c0e25081d48722214415c6b0e525c7909585129e4f8439ca1843a8fa13e21cb191320c1253dc6512d1d42a892a1227653c849ca4096e29b0e24224278890a221022dd0910924ea38438849220aa1e48493e212484e553c10e25d2114325a849352b421d0f0ad13e43c5886b3444c455cb3a760c65385390e0a64254f4ad2f))
(br 61
(k 8 19 0x1ac888a60c544c2f16f2c48392e0974ccb192351c4180f21b906938a5a3a3a43592f0f21d4594e513eb083189f41c2a48929c27648439831912539270748a64849724644c8b09e0b1a8e48c8b1232444191301f4912429183191620d2705314a20c970979215842c48929c470a2aa62b83644b4790da44c3983c87d25e484971224f813820c9f12c529520a291628a3682d9b21cc4847927c48a46438358610e50ca5152929e0fa44c3bc4fa6620c971a214a194890ef1ca2265289710613c8503294a43c4b84f8e528e43c5488914c539165b8238790532445383643593ea285395225c8f13320e1024483944854518c58c5352c0f28e88f1ca91852c5321cc7)
(k 9 19 0x9907895a0920d6369214751307512110909aac253488aa6a790f484988fa4b92d2461ca43c89952298242628a621a358a789186b09714cf7394a382044388e5681123dc56a9e299674ac294b49091d425d0f50c24288a7e43c874d41d209e3aa9e5b858a8e24210e28a9daa658d071070aaa425b8872269185bd2316e7b8a628a22422428e2388706d25cb11d23dc898a63184852312328e0d941ca38b10d2438b71233dc5324e13511c5291116e8984624651c50cf712316293831a264784848792e4fc888484f70f73652311e59c730a3813a4e1cd35043ac68889396e3593e1574741cc2b4871d2a292726251c26a7485690e28a1ca28e788da4244391118c1d236a4625687ac614a0a256843a5615a9a8a28969454844b46d08121c41d3518c8888e92b28e58d2354c3944ed2123a15a9a82b5351cc15c3187890e3a4a516e51c4ac55d1d28e91a8653814a2644f88e8989f85689721c508a609f21c15a5b85b93e2844884fa2239440a2613e2265688718c44c888e635889891a1252c888898a63c8a18731111114ec7907348c1cc6b17f0d6439271610ad5542b47513e8983c8a70348f23985309f21c359134752131c0d25146308b0409165685690a41c2ca319527481d24088ea460e69a89644493a421073a4a58a3911214571270c63c8448f124248c87093ab606b58c839271274848b0e621c0da628a38d62249709a94e09751c938d62421ac6c8890e24384486b1e4a90328c52a46c8514a720e458b192349c314314971b425c730690d63c9d24f8629670f249c548a511248c88a2625a3948484581e4449110ae3149f0792945084486925d4f0892a41e52748452c49c8b1ac09649c8b06527c22c90ac209758c93a560c2549d22462421843592e438a98a2855d4313e908f106b4b48b12113e3c822c6b2a5132dc83)))))
(br 82
(br 132
(k 9 19 0x2522ae9192725e25277827e94874a82c28aa14b4a45ed2f69434a286c693b5852104ed2158410244a527282524b9ca54c688a0a5651d6518d18d48531074a42444112c28e5242a0961256ba872856a421ca146c28a908324c4ac418ce55843c732562544acab2ca44c4ad110c292a2ad1f262a982658d09094258c551120c2728a94a44ac444bab0a11e5491312950c50c339ca1129098e9e8a1961143276a68448d14f447c25d211610895052b28e08324454a7a558b08a19d24a47b8baa421e89e8408f24843c4908973a46903a8895d4b4921048848912345754f4b292a8e8888a989db42144245115844f5211474c52505bcb1913141312b3a9a222b48b4a56c286c889089484365111e222268aea1415d4b4a622d231444a4a15318eba9292d29e84084953d112c089ea621b22a5411313c4534d159458c44cad17f3dc3dc31d132ec2b42b69f93e438b28694ac56ca30c3a868e8a9856a7608755d2b24e4fcab0bb27e97ac2968be88f11d2b420c9297d0bea529588912b095ade58d293dc24a9492b4f58568453d4d129256b28488611dc51c95ad25080ee3089112f3645d14d254144e94c43a4810918891a620c748398a72052b24a2ce3dc3a4244f728e95a3a0bb4fc72a26b089886754d322614b3848ac2c6830a3a0ee2624bd4f11d59d650872562867b8508a74bd29161314f1058d3f56c51d3113f28ea79850a7a3e72844874a9ea984b87b8e621c2ec7714720c97a561654ac5d51f09f47431cb714d4a4a3acea080d25694129a474890893a4494810ab9255f4a10812a49889d8d932a55d6148545)
(k 9 19 0x1dc614744983898a23ca90a91e42a4891a226408111254a422654112704cd613bd1d0a926209728c43a3ab494508139411e5489748444ca14a46c82045a52d1e45a83b8bb08f27c1dc4798e2ac2ec8317728e31d313641264289496a18e6c932888428652d25042ec690b28908875843e97621e4795204714e4c8c21d41061dc909526289d8a191d05e49c4ec9394511c514a759c28a28c4714f23c2ed4309929cf70d117f61c34893a9a50cad856a8aa58388ad0c20e234823c348e240841952909310534c50971f54f09f3445083291e0b61324195a8985182b47118a1563e88e28453a5e948638950ab23c1cc9f12608e484a3090b225046a44844125e3dd29034a42b0a8a15218e9489692b26a518aa9614852708318e2425689107712d21cbb44c2ea518938c706925d2109f52c0c663a262821dc34833943244954c4d93c42044ac93a823022a64fc9584088920c5685d9026ca82a29610c0976224710f20d21e45388933208f505810a2b02389ca2841549596a948b0a6a24e494252538929b2a28a94c46044a5411611562c2505452a43c8534063135615942a4892044ccc0a52106a09ca10298a3a09f13143c558879066ca2211236462822425cd91a42765389f56c3140f24f9b24aaa6102328458629021cc4481ccbb365450a71260e64484f93f3648f049a7a15a448479521766c9560710ca22c3993e07d25c658ae24e25c830418ae5b8658a18e21ca4190e1b24784091212e23c9308ea861124994e94a4214d4c4a08a0849c831022b44c87d53420498aaa6c84185d8ee9a82ed3527eb2849822c2a9061943887d12a5d8b087729d1d0d91132ec53a2228a5348898a17641ca785da561b21065d8fa17650834871314284ad09924c1f43493129d293c4e9))
(br 132
(br 62
(br 104
(k 6 7 0x5589f5452d59553156ba8f12542544fa3a156614b291d1d4444f111e5191e28c4447327c276519560ee1e2a38b74c4286518ab4a515)
(br 149
(k 8 15 0x106508439520e6539431065397d25e439460a321cd312131c20c9720429c2a6538d32045709705321c338a994e20c3dc4396314f28c21ce925e4095625e28aba8514914949f018ca71ee4084493e14e4184b88134c4b16125225a544a7943151286949462ae55825ca79164c5530bb514514979a61024196e12e0bb6248707b8b490e5192f68c53c638871e2a1828cf12ce4bcd351c494182558f15d49489498a2ea28d154441471164fa9e29c18c518e614e53c4c44088e23e33845a8e55831d211ee258368a318e4845148121d23)
(k 9 16 0x29a4b4514baa92328c512923a48ce509fa8a0caa691d14d4a51f1294544a410290aa628e698b70e628e91a4a27e2424fd4d13f242322b397114d0d95c4b2a62a284fd691212eaa68c596f2529689f9211255c45f41949316eb3a8a44b2e24e11211272819489b42a28952044a44ec94a8a45443d2d0c1474930328a295240a4a1021d2449491b291815c2784b54cb708ea764fd1115312347c2ae9291d0b747d3b12928aa584f8409129684b55b14b47d3f0c713e1765ba8623e4442ecbe911494918c75245313b13b47c4951d0d948c5344fa7e49c2ec5190f13e17650a5a3bb0a23a5341aca388149451d4508713f1ac51c7945451c9292f24e1029485489344ce5484a98ab24623a6384b16906b31d4714d3c4398475291e2143474a394e2ac9312f27e2a6ba8c5444411765583a9460812eca70ce176258918a720c1465d926242252499ca1264f83694d23a394a297127e25eb3a8e24a888ca12254c65c9f090b2e7b8470ce08e4382ed2f2a65b89fa8e2424445b87ba8ebf89193f28e6385184f9ee2acab8a398e25c51c91952478a62e213f5c44993e28a2269f89fa6249c246a2a5e5d8909253944941e53b47444c9892f2dc7758424609f48d711234fd45222072b3a4bc6ca8a9492714524e2ce948408d94fc2042c240a5272aca2925949f9534c431a36443d2910f5c5450ea3145c4e52229084ece512954c2ad210ab52450d4528e242918a4a4e8e894872a762528e851ac249ca2851d275242ad314554f)))
(br 67
(k 9 18 0x27ab393d4a511111584a287786b28a4c8889b22825684f912344146888993c414230923222be8558890ab3443c96e11f4f43952f0e527a2556514b23e4f42ed2f5148a8a9872a5223e54d0f22a14643d2f28e9d8a78559614f4a494728251494a3a15625c6b1292a6474d30448a1394628448a71422ec6ca8a0aa5685d88b255210bb23a2b44aa464985d86592631ca38a1051d2b3c41de49a5231c9094611622a2248112b51ca709104a95a90890942918a982243ca422445094748c48cd127c3c4408248919e2a98c72dd4305689f0a61422b4cb11eb1883143106444bb08908f2844a85092e264409a615a49814c31c6b1cc478b19065586384793e9186986990631c3596e3389481a57d2529e81ac308bb11444a8a0c711e22aca204204350f11260d2524a08c751c9198a078acaa09250349e29e82ed1f2264749588124a48d4508790228c78a520d624451956729521e225631ca10c74841e2568a12420a154d0f143474930890893647884f93228427c254b0a4256a462824ac509490c094218e2a5414f431c8951c2b4949a20ea2549584cac23446c88a8f2888d08d9056a26525151612560ea508b09120ca68aca0832ac284555142b444469b0a524952052d)
(br 52
(k 8 15 0x20c9089e8551cc419155bca1041a563384189e8e6488339532b425ca90f724a4c41ed2f2426983b94f30a2b51312d12a14e0924a8555143652507b94e225150952842ec339ca2522248a95a0b2ac2329524082ecf109517613e2582e94ea98418bb0ce0d64b84786309720c7893e0e929c8158c23c514f716928a4b94b25e6982986331c24eb1840a7655a8e11e1060ca20c398891441d4a2a42538a38f607329c485272ac23c3399617628a0ea9094e23c7708b0ab5d429c558951423987b0f244cc70e92421d29f91313f2925852712153c1dd2f03386d3a43c855a5ea3851d611b225458d2b14e1dc569ee4fa4612e0d627c27c3b8508a90f23d89754c22c22c8118e2ad6314c51c95843ca7a7a1423c8a2a4259d2905d9d2254f10e52044a52720c176a29432ae4844bc908770ab55d4f48c0d640895112081584571e26985149f1764842b4c744cb7)
(k 9 17 0x16449445494942b78970ce14450c3685151d24244cc792a0a7254524890955952d0a30672ac4b4a71d4514550bb18e1464b8ab15712a50c5194e8a9022ce0a11dc7792125c339672b44b494856a427b8a9aaec68a703b93e19c5589714e11e1eea29152ae27c2644491525c3388f92d29cad5c412e59d4d14d53cab92f12f50d0f14321e21e47c63d674ecaf85144d0f23455704ba8627c1dd5353d1d24c1763dc3395a26444cc712b284364639560ee2644488e844a8a205212622564852f29c29c3dc508aa4c46c89098e2569794f27d23043d3d0c713ea68969e21762ad6f027cc709f1dd8513d29c4baa64a84b85095b2ae968d93141a24a8810f226462a3a2560ce2a62dea4a561dca115327696825ca14f52504c9463443c89dace4fc58cb393f29e9ea2a8889386888927c4b8c7073106276698ce2a41564783a8ee2540d63395a06b2ac5d877226a28a920449431a9e4b88b17611e24a698ab27c2ac83098a9ea994306331c3c46389f12722a478b195651a8e04a956338a30a79121cc4a93e20c3dc5d47523c31c5189f1dd2314708f32c2a4bb03587718a7b8f127c408c712c23c454c70ee03a9462ec4a8811dc4784795611e2548998e2889709e95620c69897a4633a222624744c447ce523a13e3a8c53c409f454628eea98398d31610e64f83b976205450a992e55926488b7))))
(br 137
(k 9 18 0x1ee5189718e2c51d0932b45d825d1127c24c32835ace5bc305611213440a620c53cc527c4491d09f2b42b44f8cb24c970d14b453c9994523c27cc74a455c9994512e04b4bb1dc459e2568830bb23c7b85705731cd909f8929213dc9789fa9e59c3b93e15125cb184ba6624227ca89ee5182149f03b9ee4984991e5d85189985da4249aae748c092528a16e78894a3a26a2c6a091d2a229e57c8ea521670ad2045ba524fc4a52125e2ae919e21ee58cab9251572ce246a78ab96e908a2a6a1769f9d2a1878a222aa2b47b93f1113645544fd210b3b02949e22522522aa2a15a1b28a8e90bb20d450a28f14844d4a2a527283c4889322423c4e90e951459d294749311106918e28cd918124e4bd290f1111364638b3a5239490ada02c9761425b89f3c5450991a24442dd294752d0395451452e29682b53d2aaa082dc83474f10a2a3ab092526a25a48cd911d3a428a5d891a3a10a514ad26a27d212a487051898a1a31cd909e932454989e223a1b29a925262c48869122e24c46c9520f111e31cb09b2889220a91a22c4891320894844b51d3042c5310a312227c588a93c48885b8974848a8689e24bc444b724e2a298878a8a4f8909151d424c2a4a28991825b8874741ee4f88708b20c21c3dc9f24c5148f07893e2b845a4e5d84b87893e28ce511f31d2903b85929eaa890843962167544a31525d84392f25c21a5192216128cc7364252514a88f127e4c43dc9f8f12224b89aa4e4f824e9488e9e24f88f04d49f484970810ee3c4479467284f9212dc27c25cb08ca1611823296e4182dc284f11dc458830e61de4c49f11e24227c5b8ae0ca3c42c4551b21524088921cbb3a47d)
(br 142
(k 9 17 0x1490ab4541ee4f8952222b451a822224c84b9112c4304a4a622a40934f42b4f7162548569321eec488312a78826549344484215712c2225292921caa090210a4a54512931c2c21065ba52558a1824d453944eca2853aa60e61e422cc3902a1a421ca214ab14124e102102b097151490840892548a18498a1a425ba52748910908da2525a8910f22524c8a98ab252a49a22422d22461264b49aad290aa6344949620ce20c498a70ee31855c7755456829d552dc689321060ee20d650e5134114ad1625486a4569529182e29ea8a28aa08a2ad212615291aae27a8785b90f50c2b454a4274824c344554ad2dca792b5fc2dc95a9a50d293c41513c45592612212619c990f28a83ca420955a4588f115696a22438558a484483c926909820911e4434c144421ab49320b0a6a48c092d487120521182524a909a8a92ae53488ad20d2b08205691242c814635ad22c4993c4124444ab132102609a212a11224c2a4b726a908911320a3aa24c824a6a24c549e21e22acd114915688b120bb06329ca91611825583294608929c9313229e4acc79e2344296358d116721c344a7a421a2448908ab14e0f24986b30454c0f6548934cc519ee093304992dc0c1126264a763cb14a40b1a8a409521ee55879252095204314205450e612a5d916112176309561432dc7ba522523ca421622a64ad6511202a96ea2a526084ac24ca4aca224514612ac18a6354505d8a73145158d14522451ac20c2b686296126ab8850c95a8a52c5190f1614cc585815948114514324c286c296514353c4eca5ac25b860a92949ca26a29eb68b49625c4b094d28a4a4f13a47d)
(k 8 17 0xd92ac6384d4d1162554a894118e4fd2928a8a858c514a8a46948a30d9584549d20791551ca918548919d29a847d2928c7d1a69081184f8a71963185b8861212522a46920c5a49084f9526986c92312d2044b54728c4d44fc830b1a5251d230f70992529694634c394699234856d0549a6256a09350d9484948698b50d948c83514f104ad5109f2244c8a10d9524365610d92a42acc11513450d28208714115623c6358c998418b1364544a314948d150d10794445d4888baa928a8434a789294658cab58c3c94628628d4f454a89451114fc23cb15d427c6392752c979b225e5488a8c6a9209527c4bcab36410a6c95228c1162eca909724d3d3c53124431c22a51a5207d2046c8ad0a306b27cc18c62c6a38b73c43442a52125269854a8a087a962229f9334c47294503649593f5d53113152429293a821b288a2a1b24c5252453b)))))))
(br 88
(br 120
(k 8 15 0x1112424a49a862a5a0b4a9a524aa8ba9353654f14d2b44ad2d0aa8bb21e908294629554849aa562560ea909caac84ec2655939448c3643aab24fa2a2424fca49350aa8a9a9e9091f14748c41d2d26a4583148b26a36826c4589a946a786327677a225c8728a4972365491ca4fc3946d09f1a63b8609022555913f048996364634d40d35345198a36465a4227a149554d30cb09129269a6a808518c50a332c609571b2968438508cb1b225a348918fa4f8a912d39452a529384f82a4cb1f453832c7727a1a6a78a52542ae7497625234c21c890cb2a52113b3947788f97223e4b49da560a72544f89712d394c14742ce8891509f4b418a5349f14d4048e8808aa93e658ab91108153459c9f2ec2525d95a29a444b948434c2766292d27c5d8ac972304e504fcd924c4faa608892e146aa93d3146091d17677859cd30c13bc26c5289522c3b8a92dd13)
(br 148
(k 9 19 0x29a9089f85b95296856c9f15a2662a5214d42ec628c11b40e6629164ac4b44b49aa4e2dcd113b2921a21b44589f4b4294a91211022a4c114d12d3443449693e4ac5496a1a21969092b14a838909510c55242952d50d1d1334946c82ecd90a513a4d49f0da2d4364c13a43042ec1ae554930a89ae3e95925a26a9d90210712e6c8879551b45352b1ae5ca4220e4ac53c53d514d49885ca1e52c26a83a5a1214cc9694b2624d85445a9aea48a6a7e4f82e4c51762aa2ec9a9b22426089d27e7785552126a1729684d88990e5a90734511143083a3a56549149444304d919d15a5082a9111111e46c9721769f822299a9e0d953d270d741c1cd43262286544ad060afe276a1a861f45688920e658524c136454456942276888a8972908898b954c1a69383c9729f93e1ee20e6993f04b4c54d46993e36824c5da2623c1466c97211321c9889a9232e49f0874745f49b08ea5a5b821cb916e889a21332866b85d89b5249f8d111130429e5d8c112e6c9de0690a31569d97213650888a6212e6c85c8d121c10227c6906950d1d14f14958caa888aa213ea1827cd34ecd74ad1508f23a24e1a65c82e8b1a464d4d71a43143dc21d4f11214322c3c93e25cb90d335c2e44b88b12534c690692945584542a465156274d714a55443d3d24d3b0ada7614d14a689ee1aea193f0a4afe9384091316e5652f4b44ec4b42dc8747421c5d89344c34d2747ce5)
(br 169
(k 9 16 0xd705d9ae449570894ec4ed5923e19a969021ae2b26695652429a14e9d863176a18a69354b4a489d8a1564b9484749310a8a2627a90874a6225a6c85d89b524264669690cd364989490d9245411311b248ca493b16e5c8345692825242ec4f9b2226748a1a629a853cd90c126c3145ba260632766c84488134c559722422ac7299aaca2a2424c4344614b91a62ad3b19a16e8984958327e4c443d3b18319a13e9da2a11e3453d564484d70a705c94e958559ae18222cb708b34c4ac9093326c2acd10870d12e48993109d2dc559761214ec34cd72264c44c4365554fc26d151564f8fa525212624cc8a93f0d70794cc6693153444c484d721c4c86b89a93e3bd3b0912ac364d124c29c34c55a5610e5d85d90f1325b89d93f27c3354712b13e2e4909ae96a2226212123c4853135c274ac8a933416e4ea2604a9829891309326a6b8899a2112668e68083e84b8c63343f8268908cd18ca710e35c5d82ecd7093314444969822a243c4c474a2a16a9d92d27c3048791622212e4c56909322418255ab213e0772ec4492aa4a423982649f1122ac22269a921a6b48e915232896812a60925505692f2262ac85d8c524aa48a18a192b0711dd5704549b3054915a0d22254d09b1692aa95a5a9083041f5211314b4bc84d88718a255591a456479444244504ac9ca23e60847ce52a4e920409f14c4b4bb126156156969364387f12141c1264089b14925a4f8ee2b25b9a20ad136908b484b943484485311564b53b13b34422c688ab25a565570908d24b5490368fa22a488cd1835645652d44443d1f2e51d)
(k 9 17 0x12d09f4cc888a08a0a6693888a4624cc119610e68829231a563bc524e509b196908bb0950ba94d21c8907f26426ca93451d09096728e12a958e54cc919ae115344564e50d13644047295266822a6090149c3dca8895933304524e509b19690a3a4452b12a222779351515249089f9529889892736444421cd92ec1b22a9491ee1b2a88809ca6b8448a92764fc9987311d1f4989a22422a47299a202169394690694444d5150c127e394445151967489a8e51d219a4fc9a931504a909fa226c93abe88e933099a3a13127e2392217c9d82f8e53354704d9827b84cc5f0e524cd7099a3a4ec498cd25c2a49d826d313bc909130899332869083c8a90e64f88a8bb3bcd7018c4fa66909010bb44cac8a53943dc9d9a2478b70e51691d21d24fca4a628a94d20226216e4d86889744c66a224eade09393e6c89589283dca112d1a45f53b564aa855559226a78b71812943a9422b2ab8629334ec4b51f0c55254d484e509092d395352622620d24acab8a1262ac84ec4ec5089f494baab29082041a49f4ed4125a1492464f8a092120427c27cad1029a9b215b07515a6c840a76a09a28a88a92109f06919a458669de16f484e509f5444853116f3453b02b44090e1564d8a748435c9f03f0ab16766487040a9a564a487927c4c9a2968156969a28fa3a19a2de9694904b8a31562b24593b4ac47425c438ab4ac6ba0e26c22c22ca311d2ac318b70da2a26ba9e9083c83ca561464cc35d2b1211f4d90910633653f13a1213148a93f1b43154927c4841f49f15b665350632420d748cd90d922a518c294f44cef05b91616e3f89b11e21c1d4ab043a2a5d83c88705341c1ac9d27cd1444b9))))
(br 85
(br 145
(k 9 17 0x60a229986c8969e225ab18e91ee52895a4204ca1aa68254914d4205410c71b2504608d14549886c8ad98e2a5290869313c49494a0cb3952149c10e6584398e1e2484778e521a4ac5b821c92ab21769093d31ca5182a28658638a91d248827c2a47d3dc25653c449ca7484c54f48429e3e92d49cc11263dc3dd5923e53c4c93d304484e91cc1e20e65193d31c888e929432c8704f4cb1d449c9993d2242b22b2439122ee90a5a4442b25245490e499a28e82eca30b7484978508ad14a6c821c9394610eba82386c94a4fc9524212b5641cd2129c394b084aa5625a68851d2b5d421d3f1574842ec7292b2c6518be6381d2b1a7e4844851d1410995249f9ca2921a2ac8950874fc21d2131ccb12b050a567492f18e0d2548d1029c811cc5154f484c14243648a90923a39443488844486a8e24e9a9b21128e86c9154ac4bc6ca12394a3111094a8a608e51b290840890a0e4a415a4f92b3645b88e94e748548b1a561255248a8d239424aa48d921445418c854741b295aae1254a4a125a7b9720d150443422d1111d484728d12e424c10a869724948a831d2b0912542c69689114e868d14444acc10499a22843f9ca14e12d3948e8a72e44ac52942345215643045c8a112b2824fcc713127e4acd111d48429e658a124a4ace54244543dc3fa5625612a8ea4215353c438a10be10e42843996729d20fe0932dd4f02992643853ce52562f8998f724e4fc969214f44d49d2a40a921c63ac618e14f4450d27ea385bcaf93f1426388305f51c7ba560fe185424c72b4d93341725049a949152908990993644852909aa421ee94a2a1ee085484969728e8408e524224231d4d1251123345ca3a0c72563193224247890a528489992f22a12d2e5210639212853d095921364cd12f09548509444d7)
(br 153
(br 102
(k 8 15 0x474d117211d4b52109fa423484f5412641d5112022562c89131c90828521394164c11211324c49684c9654442950134444447480895922638c11ca182908d207f1ca408d12e45945053d2a5590969322a46086885c8659a286898a3aa084d4b923a2a52108693f20e0832dcd126453c4d8d12e42e5211471ae244c74443447284b51d29e54a02bc81a2869320993444b8ac89731d110970c144425d011728e85494a2822568091d1411a26091509f93218e488c105929e274d14454727e4b44e8d716e305110690694354112b13f1a5211212a4484435412e4811590b925a8e9114c5690a091d24a728b28c611d394a927e44448453c8e9253953511d2424c49504ea220a5284e5152959d213513f484971a21a24549289517c404a9147055c7314d58c4e839a5a88a5609529a889454044d52531c12a8888884289b51ca298e0be44481434d9)
(k 9 17 0xa909706329d2109f32c5b84097612a4846098e13222432c9d952688ac890a4e196a784ec959827ba5214f394958a93a41e213e80a4e4549f9111011b2444c7063a625a86c888a625d88694d2226084f8c716a1ca3dcc10cb3a4255111768e88ea4eac91512750445499099524498d909aa0247449a7621a409313449111d16e2844b4285270994f4c70b516e16e9e8f72424a474a6218e18e5652736424222aa0880932938434f710d4c44992d1154852922210d2567b85489355c4f51125a8e8b29313a4c126c2844844049087f284254548399422749ea5a2142244294663893051d1d1366393144451431c4a93f15228e96a62494d904751131c808e90c72a459d0d08098e9083d874874902139ca29e484484a3a629f99611118c18c338c73644f47f1571cc254932eca5051a6a1468884fa423dc25ca908114f4444d4a943449c2a4f71292dc474a7a220d62ae8e8f756420488a5e24a282549d26084088688d14a454d90939b29085284d06b4846c92f444d112903188f214969022dc294d11427297216a0a531c7b9b22e42925ca5229e80817294a1a4548e8baa0225a5451159c1722ce94a1a27c928a79514452f11d1494453d06c976224284ad0d92d4284810a892d4449a83e9025c89489aa5a474a9484d7))
(br 177
(br 81
(k 8 13 0x5c88711d15747c494988525674748716e344d931c5699a22214a7890d56434e52a7aa3821c21d1d222688d906c99a1528e94926263a569685b8868d133423ab3868a563bc870a09591321a2889721a22dc2ce6590e8e868863335474540c6659ee25219a14a68a2211131c4c9292843bc9592917629225647d2d28e639b213b11f524c729e2ae729968484f83e8912a42a45c9b226a14a244cb43427d2b06313e5d8b7052a1a2123652b33427a4d432d412922650110d36428417ca515a23e489e229232d0931c2e41521fd3514747413a2387f264cb09490927411c890fe52851d1d11a10932c815244d49494d14726a31c5ba3a8f89a9152845049a84fa522124348d047264d934527)
(br 49
(k 8 14 0x49ca289388547432cf122a4249692508a9a224429c30932888868a39e2404565090539961966ba2206732c889a24a8524b393132c49cc75249d92d09b44418e88a122226888e927212658549ae9e8d625211524a594729022761364091d09b0e52e565214c112918212a849b20f1394868a90d74a4528869b2424cb14510a5d9ee1824546594f27e4c453c4fa521821829da3a4443dc59c204973045da567482d4434c74b44b51509e8d28e8b3a0259d2727e4544c50d11d21a9a84ca5a658658e92124b5250408d295831d2714524e8e92d21426a86852a620be1024ba566c82549709529c4fca395129e868d104d45f14ea384c8914fcc7444cd)
(k 9 17 0xb73442445b84298e9e85b827d0931c6c90e2e425c4a48716e2ece917f29e4acf710925a6b84684684b9024e83044d1d47b831c8711f344d9334454102988ac9354b43a432c60922262848b91353351112d2953f031c872ce3a53f29e27e7ba521de928ab9671de3dd1d0850e92845bd0d2024553f15f1091729fa52172b395756417553c34557454334f74d41ee31c748ba1825d8b904d33468a3a0f71745c84fa6a3346893204d3448485645245c90a608a13dc3dcd911d212344cd0d90c13dc438cd3a48118f0acaae6693f09e93b0474fcc713f29d5f18f59c748669ee10a4394a0a757c25d5709714e25a55c4a49ea1263ab218221c2d4955d431c6093f59c748ab9150874b407e21c971029f88a93f11529d5f0d7364cd4452b068a5a3a41a284a7a0a521d2b0d133433421c969a24a821cd119a9a8438a489dab22769ea122126698e11d14d4a55926a1de31c7894aa28438528a6a52ac8bab1e4d44246684394a8085d4872ca4d5114fd1f1cc4a4564b90f74244a51513527a668948a726a4b43dc670f75dd31066ace18253a2213f08726268a2202fa5a668f743427e4b4cd13d35c455314d41d2a08a0a1a2944351126a928669350b5344968cb4754711d28a2ea8a93f0b91ee94a9e1962547b8244c1087081244cb1352e4344cd13c2ca7b8339a24b4534ac9290b54d42d4a532c6644048a90e21a53495364504294ac8be4d45394d3353f0cd27a0da429169385b8f1094a7e2dca910917677a3e0374f40be2e82f99a5b89f0d119c3bc7281f99a5383392a0cd2dce90cd22247c5b8bb21c2dc2054915914a4d4a13dc49c4f83f8673dcd94ac83)))
(br 169
(br 57
(k 8 16 0xd927c7497231d7f1211a231ca512215a24a48ae208931c5389e8f73051d0ad053a4231d1d1a266868a020b51823dc29cc727c26abf95a3345949d8cd22214e96a029f84c4c72ae5d8d70851571290852653b56447410a608d156549129159174a10f736413a8a8abaa23dd350991ee157365354b40a2908951d20a26684284749f5bcf70cd18e3e859c3f10921c13e608a13dc27cd911563d590c710e3347ba5a408424cd0b78a29428482ba5a21cc70970afa126382ba5a3dcd92940d95d43e892ade908a8a2a2744849d8b9262334c115f242564295571572b29e8c3a9e84829c6b8d9176aba5a88a562b2494a289094a31c2e53f0a709531d310a6a02668a8a3a1762d24fcc70b925c15abd93d29c4f4a0aae8482d45d84199a4386694e19a0ae62ca52ce4f44395926a63cc74b51f)
(k 9 15 0x21c4d82f99a218438608be13f17ccd5ec29c8b12919a6b82dc5f10e1ee478d72ec35c4f46390e958959aeab843abe3dc16a4389341c35c8f13b56c4d5614849e9152621ee41d292229f83e8b70be848839226082129093f5fc2f98e2422125b9112526b83a84d4d70812566ca4210236435d2923a7b86c9d25c8c09111114fc4fc8d11127e9a85c98147417c3649090e6899a458394b912551c222a3888922988182a0a128f8a386890e8e88f8873344f4d75ec24c478908c717c5c87b92135c4f9762982b85f21aa38cfa3e1474ad8720e29e7b88618721d3f0cd05f1094a48b1ee23c9f98210e2e4458c136426a6689e9166b84384588a92d33422d3d10ea386688b4fcd1092a8e0be19a9faee13f3345c90e1474454f14719a6c8668b914f4848388747c6baf610e2ee8e94f0f735c6bd2b1091ae2f8bb94f0d921d3f05f0a921243a3e5d90630e18e9d97f14f18e6b86b93b41c30e8a866a5a126b78f751c19a4ecb91b217751c9088492e2de8398205bd3b4849a86c99a4244b5112e4d718733e5dc28e668d92426b98e4588486c9722d42222e98e1161169099a9f84554913f16934463a223657b0d713d51c748bb8a73dc31d3f2ec63))
(k 9 16 0xbd8ef19a35c0b7344ef4ec35c66ace20220234467066acecd8528cd5fc45491066996344848c13944c4bb4fc1ae2ec4fccd4844fd1113b4a45fd1d22c08b4052108716e548ef07b85d304484528b909e2924f94205d116608cd14a2dc850cd1693452d0479162945d8509a2ab890a3e17b18c56c6893e2ec529b293b060cd1ae1de9d88b0c1087212658cd122252568bb4fc13c41d3f56c930c6d183942f11e1290acabe9098e2dd7f11d2224f8f707298e8386394d32c63865abe1b25c880ace4f8428b39968e884aae2fe2fe909014ec4843653514a56a4e19a1012dc4389f24e68a5e0be21c56410e96a9a23a9e86c8c752444452a12ab8808564d14b42e4d9043a5a2a26c90955c17ca549c5256f0cd2124c52f0749111e24245a8359721424248888934431cd912d0d917ca555d3b4ac48410232c87066ace4ac5f4bc8f8564988a50890a5041a2266b16968be4744549291125a84861d2d1ee56c9a97b1592129589592d5a48751c2e45447292b42423ab3947256968ac8a392b4b4ba98e2a256cbb85f58951d1508f95b0c708eafb0e908f74eda304d51d55ca79211350870a925a63a3a135344788a7a522ae849ca1964744b8b70e531c7ba422ce8082986b04731c478838c6568252c3a9e31c8393e9d8444d11112e4424cd05d9de52a5e1a225a25aa49252424d41726ca1abf8668b398e8083c49682b94a3344d06394a42a3a0a131c292b39b253c31d572ed2760ca3)))))
(br 148
(br 136
(k 7 12 0x6091524243d4b18258c4c51509b544b90a9a624f491a122962128f92f16748499a262424ac688778aaa5e4f859c9f44c4386885391628ca516a4f53b16721e2a29793d35c52cb193314d27a6086093327aa993510f212304958bb13527d21151434484998295331e49e92f35c424a596910a4cc14a84a422d4484c13454f)
(br 150
(k 9 19 0x17240459c9395a0c72b51f0f15544248088490222656cef0b3aa656d212241de8992726c52c8f96316749c424205270b54744caaa24ead9a20c12425c8ada021133bc4842ca3e0d224c810ef2965346395359d130439de2823bd132428fb0a24e29689a1a21aaa91223ecb82aa3bd6724289822677ace9993618e4cc3bc9a92144cad04547d15a898b393613211549ca32265c9091552c644d1d06115b10a4494a14a093474b1aaa999a2bf93d10f26a1ee728ada4210614a28c72ace2029aa4e1552a293a1a1632b68989393328ca592331c3dc8e887a1235c89aa62a614159cac93b4ccc38aaaee56cb7884a9648cef5842948489daee44c1ae328b38b0a3a22a6b91208b18e20d672b411235c56a423dc51ade4f4424898b7a3a688848a51534745c84190e11254cd70459aeb7b0e18548424c328c29123456716f4ec3dc2247b9a2bbafe77a8615a14a4247284d8d72b64f86995a908a08d724e5650d12114a2c28695219344c2b5330d726cbb849ab60d724d431467785c927226424424ef3452f)
(k 9 19 0x21234c2124f8590da9582b2a7a42314779022a453c98a1a15326c2ed6731c4d4494a911527c424549de6b87884f98210f25e53c9393218a788d3202728698569ca54820ca51360f126d310fa081454939726881d2a7a6650c9e9ca2a443a3a115474d108a8f134454a261a284829e2a54b27a152978ad394d724c9a85fd3314559c5198e18a35c4244088714a13e5c8d74ac17260a1a08313d26cf104c8fa8a88a90e688a992714b28cc7285650a104b9822d42049d152284530a135c14cd118e11211d48484a9e3dc2a63482e4970d2274c51a22a66b8ad10f1aeb18a62148b09908a902264b911d21422c6890e116214a51420891a228495afe59cc728c3dca790928a544304404d11ae3d830445a9e2983dc8b1ac31ca344c22c72872a1235c13e6b8a70d70fa1028a94527a909822425486b8a94d435c2750915a2a4ef101212474d124c2d2544a2a5614a26ab0a4209394eb08a78852e4e509914a6885090912735c9f05bd673945bd2b24297897935494d34ec3445492712b514908484638d20fa5547507d3941ca9798a2a63952542448422d09050a124d4a6899344a2854cd12565151d0d149c2122988492144c44d272466390e12b1461064ac8b3949a853450a9e908ef18e1214aca9084921204890b78a934cad099155474d12e40d3484810a09ca3c42b269a424583f8a31a622cd11211a27782f9520a311c28c5f14144cc72951f)))
(br 76
(k 9 18 0x628e91e223a0ca728b91e2a288ea021a64053510135c584454cd10924628cc71112744b48e826cc754c9aa021ae1ae23a6695944451d274342a286880a3a19a40982066a2ab090913a748f21022a407711d231060814ac549a6848699e24348083c4224c74741023ba124341dc42a025182052d1e24241dc8684a98e51835c834cc69a220814246384a8e54047886392b12b20511088a5a50493945202869365289d849a3a13612d294a33c42564083b92d584628518873145687f07526c5b0a31dcc70811ca3149192684852a1a2122568f92d26a4341d4f12e40ee26c8e88e92728a4598e20c49a021460951362e4a331c4189344424c8890112f222868b935c23e8493525a13e8890111d0ad2e4394a53c4d355454c1dc15a3b89e85f26d57077049c431d49b11109e1e28e94611614696933405671014d4c70c71111ac4193e14518e275352a427c3c48b08b40428442899a221dc8315523a4d8668d724d0d00ea639e296814631d414b455c4f51f53424d3b25e84835d2d2b2869351570f14cc8a95147442427c418919169689b126889de8983a95526a12d1266693b2268a85646d09b1e42f2a8961159444cd03eac260a3a2b222a5443f8b62140d6b29150c11163aa225c88888b14663896a0206b2149687f29a0fe16c4984b09326c28c438ee8e826c49843a3e8ea2612623a4d84a87523a898b95644d41dd2d03b92a1fd1d294f10b92b224c898334934742025455749c1261accd1592e489a5a22650911434d1)
(br 58
(k 9 16 0x3044352106b86394a88888a1a544455310813047904ead213a60a0213643450831cb519a285110c721cd104a94a4744e8c110e7881554852d2949e9150810812a268826cd101dc4331ca53c51d029a6698e2b45a9532563451d0a6a4218eb4896a8252a020968b49e2a08b4a9a2ae9094a2ae3c468a3a8691219a18e9089d8888d30bb31ca8a264c43950128410a638a10b52428885a8a543433443521121474893442ec22250a261a63dc25c2d92a22ca50b2344f108e902334c156430414a44827650a5669844498aa6294d109592e29cc113a408314ef157136284529a218a295113c40a555c8b0891424d811ca522226c2b449ca9936218b18a0a4e50cbb44c21c4e854d1126c508a628e282918f614a1124084da222225094663a1226a21e888a9a422229588e9114b418e96a960832044b44294a116568969362754110d2b259428d1512114142426d594b4594a115524a5651f12d14f1e250a6a12f3bc458a7a6a2aa6390d13326a68a22c188488f94a2629a8294f1212112aca5a050a1a528e5594242428788a08a34844f8ad18296a3a13e3bc8689694634c99a8e958d110d5549084f898936a589092d4d43bd51445951090528a3424508e547c3490d11d1ca435651571573c43c4ab9214748f90a14a3c425640863842902908529ca1ca4f8899828e840a6a968ac84ac565211e44da662144e853d2133453d0f12126a788909311a2848c28898ef2049093513696a22a682d87286b95a212698a72222742b45322c4f9330d315514c448f609f11d224c712122295884879394394a528c2042428e8d7047294569160518d6b3890a9e4f8d304f91d3bc7b44c0a516c4f91310a4448b0851ecd14ecb9)
(br 67
(k 9 15 0x424484f12b20e22a43c4891a2a08344891943bc18a45a4210a548d12e410911256a260432ed2309d9ca5198e19a0a72e4628899422a5211e23442e42b4548969728488f84ea4a4ece913b172628968a913a2b4f11a2a09020c21120b65c92113a8481dc1463b91263a0221240831d2128411225a8498e2e4d10334c52041fcb913a74818a14644a5a4ec9398e11f28663a020f628c514bb2b2908548e94d4344831a67894a1122b4528569210e5242b0826a8a15aa082a449aa644824249aae15208b54ccd18a9d87290947ce920428c5b14a9d84aca54b5432ce53c2955706b2152115310a5948d10947c484484791a4b903589b2240ee8482a4894b521172638a0a3e4b44087708d504c70c75642056114a112328969726884489686b0a31dc428448d263a021022245a8850930e2224ad0448ba24c4282e976234a91720bb28a4d47714547c2ed2d2945849e94f34c3443086b11208663a76044972638a7952349e28e87484085044993d54d4f484242408909169582e44e89792d3c4c53bc1e4848b934425a8985d96a28cc708b12d3bc20497a423c42ec4acb931c24cd148d11)
(br 40
(k 8 14 0x1d23c4205090b95648b34c748f12122342e53308d26a8984f8a75647b07d1352e4a30848571e229c424d30ee4584083b9165194a0b91a213e639460a627d530a793e8984f9a688840840a2215526a26a8a9020cd2054154c2a484a8a3c49304ea123c44042044f89b13a848f12341f43c46691a7484f88691a26cb911f11f344424e9089404334225091a211f31d0121a3b89d87791626c419e21e2112484348794048503bd09256448449e2109204d10f12e52d2942b240812a40a12688304c714a3c8628cd12a7490d02f8aa0fe28c3c8d63145297213512b164b91362044a8792751153419a17c848a09ae26c930669d24246ba761524252d23e1d23447890911521a136908d7123424930e92024242249d1e29d83ea3e46831c204cd1e425426cc7424344334c1434334e90692127889d44571)
(k 9 17 0x7488d0ac8c1262157305014742343484d86922450a12638508728d12424d9353c40aba26254690693c49b1ae18e84a2211f2ae8e9111214b49a9721e21e41e52103c93130511142142448989a22426b85089b1ae2545684a9a2848698889367482ca499d20ad3a51f11f3042252d12d28223a989353443a4628d1444cd12d13106510a908d14747490914218a10a5183c9061fd112e4810a10e947c1e2448790c11a45c88f9312123c49090215a2d58114513d484204d10ad4044f4a2a120d278851972aba3a1ca1d214284aca20213a31d090693c4285210f13a5570908d12044846698e0d24ea3e2e48d0908c70c1404564d10c1424788629728ea5a1ca3c49090d07908918e508d10969212243c8e91dc40420d091d28fb122421de39468921424224f11d218a8f9020c7284968d10c52e44244092d0b52848910147d592945d443d5104097216aaca5a0c52e52109eab27884094f14ab48204953a41426393d29e3bd090b9345110b424c2a6498550d6408c708111a584a30d111a304548e92024582988d1a629c4f8298d624a2142a9465c83144697224d110628a7152458a18d311244c4b97219a44c6b1a4182408b935c3a43a456a2a3447882a4848c1202344cd09f15a8987d1ae10f1ecb92342e42a453029aa64a84b8b515234459cc144c2342263492e2ce14c9f0329125489eac60b925c27c6915a11254aa629c8b03d1124099a27c4a87d0ee2122a45c98e18e468f128c2e42e4a70ee698549010749523044850907d344484d7204789268e822c20493077334898a31aea78d118e888848509ca204688969e21e28082563b8e528c484284e91ca112345011ec10278916a685c8e91a69a85c8d11e2256628d320229d5908b13a29c43ca3444a50b53b)))))))))
(br 136
(br 94
(br 91
(k 9 15 0x1e46b8f51e2254608949a212a1e451a1212b20c318ab07921c53ca112127cb915124227a6083a92122c304ef12f13d48475a5608552c2e460a764d43053d13522d9105c91651c999151e21ea4a4c127c4a45c85451d13d2a277a46518a88992b22e44ad2943421c28c1ea94906508419d25a94e22a544609512123c83ca2ab48a78a9915424558f147c46d3d07aa12266968f127a2c8475150fa22a2d453d5146c102a9a1216a9e8848af3c44cd0d2645542a2a9a3e23a2ac4ccf11d413278a7a153264554f145486ab20af3c43c4b5102554e908516a9a8b522a4bc9e9d622651c979ea0aa1f489aaa13e0b527ce909f3444c8752bc53c4549a9552623ea1e10f4bc870c135d2924c156608811422b21591ae2b94231c14a508d720453c2bc40ab2434c11e45547a9e21313045387106b0f525e4988307d1ea898d72620f2204a52845649889b8b522a7a9a29484a8f51294b4928a7a2a1821e450a7a12a494969511474549f4242a24947d01e5514b4951130eb21c9896a2525283ad2914a409d25d84748a8d726490815c610439426386d07d125091291c426481085106102298428ca1469584b83891621c4cc6b03d90a474a308520d2106b10e0da1ac3d88528d1512d1251b5092e422656d1358c5450f15b51c106a78a38a6ac8acaaa4bcb92d20812943293d4a40aa2c8469725785ca12788878af0812261722046d4843c5330955442044f85792a2652d11d1844b5093a4c5)
(br 98
(br 79
(k 9 16 0xaf0ee0a635c7b09124c5995b5449487b1714cc5d8244d724d4f07b12684884a3a10320c998d316314f4244dc97a3a25e298831a623a4a42454f14a998f60f64bcd70d724d470f11ae4249ba2602f53c53d1d09790e29822d372ce2c653cc710e9586c9091dc4cc8e86ca421665c869a120911165c90940c4b1211b24cc488950d32c4979ae0d74dca593305ca663654f1374244cd4710341c7b06c858a526b91d24c4dc5ccd744d5f1734cc9793f2264ac5287713341c4ac838772bd590389b21b2ad8588f125a94858a2a2443d92d25e21ca38a62cc419722b689a9e04a9b2968c722625236897a7e244255330d910a2841b444c8b2e52135c12d2648502caa231c544b92451d050a5a0bb4b4d90c2a5a26eb6a525444b436a8e25e21c911321228e84aa2a84aa60a70731d2638a32e431d4f053972438544b927e2c44a92f2443a43e8910e60ee9788ea421761165390e18e25a3992a84824c850b1244d7071252474365590bb3c4a49091222665c95e1ae89a4605453f424898a5284388388899420e252896a122152907114a06b2bc6d10a424a39d211542422642a5a4c81cc788c72542aa4b9291f4468850d72642143e87310e31c71364564398899e20e64fc89a1216f0e69b88a9e26c828cd916f4248998e4885182984b8f6116a38a30bc338519132062b8a38650530ca5193f0a34acb99131ac12140c8b29c25c5188d07b2453308990327e358a314e4cc4cc538f6266a78e626629cb32e53b)
(k 9 15 0x172aa8a72c64242642bc9117210a749094748981e23645c8eaaa88e8ce4245642aa3c4af53c46d1d113424914bc1720968494e244868cb29ea384b9511b212e8492d24631c458b98ab88548ca494e12e2bd1309718e22d4735c55429e488ae109244770a30a7922aa8cb25c1223b84892eb1865a8e2125388a8749491512e4851220a5244578a71d22e509474474474730951964894719c2444a49092e252658c714e6ba760961ec12b28c83226a789687b0bb564730c714e2ec25c53a5e34c2ec7354c4bc848a3a3644c9f99621215e1da3e1ac214518d929c23e638ce39851a9e0e612b53ca31ae2989090932c2448e8cb1ae89824487ab651cd34ec2c448846d4d36444cf10d91021b28d89d94d3c47d11d42414e6c8489e24542e4588912bc31d090d9122204bb56454c1eca725e35c1466c8712ec51c28d5147428cb14b52321c1cc5646c9222ec2448a8488b23a51d0d91024a45890d35c1469686c92954c869210a13c4a5020ce925a3891509108d1229e9072b225243435c730ca2a6af848a46a783e8750e69d9b20ea2445d9e22c4af05192214246ca38e913f3c53d06d4a44bc53d534b454c9e91b1226c86b8732642451d42493))
(br 119
(br 73
(k 9 18 0x2a22642c48190f5641768d9d228e1d211ea38a995928e3c8d72ec4c87586d0748a52aa7591321451a529685d95105da8e46c9d8f214f21c979594a5690e92260b13ac2ed135449d874a3e28e23a8f93211326458a7a1624f54918514a555293c43c44c96905a91b1e44caa24889d855054d1f252a682a9a54f4a505190f2943aa5a23e5441228f8d70a32553d5d50910d0d753455489a520a746c8992328e43d310a9aaa4a53b05da3642454494a7e978559291534c4246aa8bb46c35d2f21251c4a56711355c51c5a95f2ae8793b12f1ae46d514f44fc9d886a262264ed510bb46c53c98a1e9a8d713e23c408730af5bc5a8f14ec8993f2362ac1ae4f9472824fd2314f14e1dc4f8ab97651c5545d8b543c4f4b389e95e44c5d9aea9829c9f1572eca38948bb35d2f4b4d913d0564bb16227c772ce21e46c4f92e23653853d1d2b24248f90e1312129ea7ea985ec871d635c8794f51c52451d3d06b95ea78a4a3a15e0ee292539d621d5948d15)
(k 9 16 0x1b20b916a8e8a51ae5385396210335c2448e8d72bc598c710313d43c608878e627a8495129c23e0aa8ea6c92e518d725a46caaaa640c5191d29c2448e9669794722a14611d2c4218d908dab64b4d7047a2a8f95e51c364c716f2be4bc9d84bd2d51c51d0323606551c5c8a392f35d5129d231ec146918af2a613b1cc23a5189693f3ad2321e2d44f4d70919462d48329c14648cf10a312951ca9a2a2d46996203da5e51cd70a531c57823d4712251848ca312e2bc48ca720c1223d83d9ae31d3b3648704190a2569484196a13754412aaca5a1e29785449524a849132ec2ec14d47159053ab2a9a564dc51c5647548c29d674543c42543a8550b926a489250f229260aa20af3c52915111e2ecb51470a748c2e494a5612a4c42454f1ae9ba2a58851820d7514f25674895ab259d5314740c2621d2849761ad3712b52c424a5828d374548194712b25287abe14752c53c7597217225452a5a4c46b8a38b925284a5e1030d74549685e28e53a460e61ac9b8570d75bc2de9594e51d3b3649f08516a3042552b27a0872e49496709590eac8298d125424468a7a8a84b91d0eb1728a8d708aaa61ae9195e0318faa792b2443a4b51825889884893f23e4dd6307b48c4f443a7609524414cb11d41ac4b84294e2e40e62b95e958254914bc1d610e5c8ea10e4184388324420cc708310e53a8e0e64ec0ca4785a873254494b154c4b439a5e0e625e53a4613d29cb792320cd70919311754dc1acaf4543ad511514ec255091514bc1464aa5a4f9b209f106b18424951cc24418e35c730c629c1cc9bab24a8848d723c4f8578a711e27ce954c26ea99620b98ae3983993d29c35a5e25a31ca32ecab))
(br 105
(k 8 14 0x13b0b92bc21ca32a614615915c871294849f08709925e5780f69d8e64b947099a761325253707d12235c328735bc4746ba8e0772441c4af10e35d530af4a49f2c42941e443826294ab29b84896226e9091327cbb07712935cb0942948a52360f247aee13e6b87a90e10246d1d51c27d092664a496ab252c0ee7a88e95e21d3d1151294f53112d26221e9ea1227a6b85089f050a526b8af23a2ea84a420ee2646b9292c5530122509ea0e68e92e19c59c8707d2bc4249987aa526ba5e196284a98aa847479212a98ee11d1dc870f551c3c56103899621d291290812849e87735c2843987d14a2bc51c8713d35c8f4ec93)
(br 154
(br 49
(k 9 14 0x790770d725cb111551c9984ba5212f28cd912921e35c97836951252a98879632624753d05a9aea394e19636428c4bcb529c2e42e4a305d146538c705194e65a8e43828d4727e1514bd5314753cb197605c9624a4570e919c12235cb10652e43592e2523a425cb929c26eb68b151c58d3d099ada4f55f0b54ecd713b0f65288aa622664fc9d833abe758968eb0e65452f364ab1510e92ec264788794a451c52c789335244b4488b5264544e91e2a38a88d61e4968a71514cc909722da5a4908792a23c5292c40a6a38b094e25e4b44bd472566b8b092b4cc1c46887714b4aceb1032963ad313641d42a2a395f09154ca489b8f25881ac3b96210e53ace1b224447567254252a7a428a93e058a1e4fc6ba5227a41cf115612220c61c4f42649543cb38ee13e838488d935c4746b90f29c2ec8754c524998e91312766c82acd91e29e846d490a32646ca2a2a62666ba5222a364998c38d74a49f57c35c52435c78a7ab389f97608e9e246d7729e44c7aaa20ee35c538ea132364b487aa6687a5e16222a4c87a8a510e3c88d9291325a83e855906488969513a413e7589710e2943a51d17729cf104c4833ac6b8a70954ecd951c93)
(br 42
(k 9 14 0x5794f2e4970ee58841cb929c35c53a923a435c638a33643641b2579221d22e4974bc276538a351c3a428e749621062929797623a8a82952f1532bc5187594e6c8b195314694853829d491b2a98c71530a125643ca322694a7643828cb907912d242454489722929989092d4eca315b54c57d132669496207b2c48189090616a9991529c8a9534cca8aea51c9515f28ea583ad334841cc2453311614d3b14713131c438830ee5185c8d70b93ad2f3644bc5244c4d92a2a99132ec9f1511532c28a8f10508f213e35c35ca14844b4b50b15444c51508b1764ec52c589d62bcf14a408d8f25daa24f42ed152444c4898a315e176418a7095434af2521dc5284594e6b83ac771ae20c5393e1ae09f3aca7262a38a99611ae9d9b21762bc898a5075a8e41858a3a7492613d1625d8b50a315116a5889fa7a1d61626ba42948910a30578ea35c4884583e9224f9625c83c4b925a2949f8bb4bc3c45887591d2ec909d20872540bb5b4953ac528958b6a8e41963048aea20ca992f4c415c339720d614c2564a8e624c2549e9066b827c14c912564a8b909535d3b0730a517627c9512f204a7364ab)
(k 8 15 0x13e2440ae9489f0a313e25a2d4a89567497622a22a438790a32d44b4949150e91325a93e0da2d45c95658821c9d96208711655aa61562e4166ba922978a388aa9e146758870af1729686b89112a558b51ec2bc6b8988ce21c5b48a93313328e45491115296989d60eb0a64888310e5c851c954b49f36446c15e4c8b14b4488aa8a53c44c5150f11471e4284589211b44c5154a41f49693d1290ca2ac20d21184a88f114a7482ac5d89f3ac27caf0af35c5d457a620ea489b24984858103d4eb3c45891d1212e416294b02368c0aa22922e49109136412212252551126184b114e1b43c83c89113e4bd4f13e256c0855a7e25e6887922630a439720832444f9266c88ea42ba81b24887d0b12e54f0b935c2e44ca3a2522928e84f9722366ba8e27e6242e2c2a520951e4baa923653b4548d)))
(br 70
(br 175
(k 8 14 0x242749292aa1751ea78951116266578484b91324284a4b91e423aa3894a4a4f50929c3041e45c8ea2523050f12935c0ae5c8870ee264a492212243c2e4753c4b10c6a420f2a88a78a8a3a0da7aa9216d3049e8369ea495290388958b2122a49ea474f107314d27a2a925424bb04ac955345355912b5044cca6a522564a4919594f424635c9092b534b09411a92b22e4a687754428e1569582a9ae4a8914f5750544908fa226ac89109546d7507708744c20c8d9d613e5386053f35c5509f06b8aa5390a09f0bc68972aa9b205d8eea79030ee2cd4f18e29c51a760b34ec7314f51c18e9d90e15953c8e895925424614176248e6a48b38d70a3162a79094a453c18c399625c8788d917242494862558758b30a486c8eb5652b2664a8388639721e460a420d620c5d90e1093644c9464f8ba890aaa1b24aca3094aaa5889f8d91874ec4ac43a8eac84fd594f41f4c19472b629d4948d15)
(k 9 15 0x256c090306ca8e8d98d10312927c27c9b827cb91d69784dd2948d211216055509e91b13d604552aa4849512911b3641b29e94925446d233c48483a8ac9550eb4f4a70309e25244c8b91228f8aa9620752c4c10a74244849b92b1332564f8aaa8e4bc256909334344cc54d6314f51c4892b4f4d95d428448ca717205ca4225e4f94e36848d211763c8484a124c24c9112927a2124a493050a5227a849492ecf113d126ba855878ab224cb13d41ae4dc3b87e5ec55c4dc4b8559aebd849a1a2b81cd151ae3d57705da6e17622ca722635c44c93049a2a4dc971213649f11f27e27e4f90e29e8491d0913d47595629c27e498f532c4cc7b095a9e4fca990321c24d0d1372664ac2ed2913329c1ae95875aaa6c89327d470af12615e24c24ca31372cd4f11d1154fc9099623a53853d2b1ae266a391d2ac4a4484aca2a252998ba9b24fa760948e917252455554172aa94f2141725885554f2f68f84a8a7aaa6c8a49961b24f85c94eba8244b11293c4848a73d52f0578d71724748504786c95e1b24faaa15535c3b9261d65648493d23a538aa0e929235c552b24748492a14e928a48b11d22e42c475212147424434a3242538d485ca1a172aa93d365750af0af35c28c47caf1592ec8715927c21c9e89519c5644c9091dc474ac90924c55c4752129d1548d51))
(k 8 12 0x12a3c51d454b484a851a2a35c991d22aa948578913d47590e1e49f2bc27d474849594709f2d4f50f543c46c3ca3a13213213223c3d95e3c9ae5881e22bc59564750b122a13e09f3d4b104f942ac8f22aa7881e4f50ac9d644c2b24f9473d4f125e2c88a81cd5911e3c90d24454c578aa9253ace92ec3d42bc4882a8909231d4959462761cc6b454b913d25610d3ac12a75a7a15e9d9131ae5a93d2567589193e13ea383a9721229d89ea2635d7507d1224ac25eb085d49f4acb903e93e156458978ab10e4f4913ac89a4a1d628c3ad2327609690e5197227e51c15cb90b921c3b93e13727c24c9fa5e4ec9595e0f627e5889d89092f2e49b92927cd7554d9)))))))
(br 91
(br 104
(k 9 19 0xa3844ca51ec438438cd12b4845aaa625428e9c9320f6518334b328e166a996310e5581e4b904d83c9723a99a2841f420c7513926c9907504c8ea669094f42e44c85f28c2d41d4a121c1ec4c8108990f23a8a32541422ac75075214284971462041392ac752546109516a28c26451c752b69c8a3aaa11d4e53d07508e8ea9ca822c64f93b1ad1513311f16a16a234ab0ab51c2d50d4e44e40ab4e47511d20ca399a4b49909c99a1f42d49b23e19a4084188da3a26d471e41d48e8484752ad0914726628e2469c8578cd0cd265332ad3d0cd07f2643a84c94f474334810a1424254668511021323a9568a8a78991362728988a84096a7a93103a98284a524984383c84a93e1d41f4368a399a4c88115c2544c89b87d1e46509b1150795e4264a68a6a662be8aa728e8aa95f2d28781f4991d51b12b0ea24209f4b4492d44c5150da2652909b12e29a256b29550a34d479026d551b52d13513307f2647521e6684a4970972043e834c7f264438969368a972588408c11594848a8870fa1822369091521a5783d45792a06d254751ea1d49892f23a4aa361368681b4f516a5588d9820f23048d08d2622bca114d15e0fa9b89b10e58a7209510e2bc4c4751e569027cc13d45905a9ea1622bca10b51ea2c47d0f521c25e898468b13d49b2629484683aaca14d2ca3a8810aa27a2052d25428e4d89f146aa81d53d455092ec2264e48a8fa11a26407944c5888d53d3960427289ab215e2d44d4aaa7226e8aa7625a26a10e5a84ca2a23579182156aca3a2725280c71e5592829990f25a454c496908316a24c2542549790d26c458ea1655340e43c96a0ea8a8fa2365884a91a2953933501)
(br 99
(k 9 16 0x29e508c119a2d4788a9a9619a999210954e417b425570a6ac69ca4613e28c21c4a4a328428c908e92342e49912a25a5a84c87f3340953d5210951fc4d9828a847c2844d8b94cc424a30a14ed151ac0672e53324628c0ce559420e94cc4cd0d26c0f23a8b95550927a45422d1f0b951c10e509560ee9985c8d62be2cc12d5326c4eca34ac4cc51935014d095bc8aaa62524f49989eaa696a1e22a1725191309a92d2e53327c9d08314a2044288d06927411321c4b44e9367483494a13a3c821c8a93a2948112d13a8492a29a3492a2044f89b095a121593d5631360d25653120c54d331210afa56a99d608d26ca303b9d64849893d48c13d3ac96aa68984a84d8f213d54d13294a12ec0ee1324d84b5153a51d0949e25284f5212c611625a418bb54c4b43a4bb26c21c5986b4ed1306093a22621c5188d28421c8993d2aa4a8aa8a312d27a8993212a44c5194a18251c3a89595326427ca126c17652a428488983b94620c1063484590221e4e89913344ce90a30e244d3933410925c4e9d252c2644e99a0711064b87514227d2104596512320d4f2668986b08312127c528f60e220c4286b08512320c750f651810d531534cc4e55f1534ac4ad0d0650ea9082989c8d243460a8e4d9726288993916a0a351c2542553154c5650d0bb44c9b15f2a60f29689d09b2d4a50e92b24f457d6726a0a118229821c5357d2b09546c57c9c96617655d133ac1e43489d33501)
(br 119
(k 9 17 0x4a8564b312a3c9094542aa3aa262264546b05c93d2cc4d851c6327ab187593d48c4248329c21244d6316351c26d2f0aca264c44d8a39154240754249510a9e889831aaa9784349b2263caa65d8254af0632b22b28991526c9d81d55513a1944084d96a254eb2c410e748850872641f414c4b49ca522b2a891d53c27c8e8ca1323c53d44c20413e94a269d8aa81ed4f08b4851314f14e27c53c9d2cc48c1acc10f122a4b84393a29832848c29ade56ca390f53c8e9460b353c9184b88b1464f890a3ab0848ca34acb913d2be30214248c95ab21264acb10a99422c53953c0a624c9f13955495a7609aa26a792b0b54ece911b4744e458414629a9e4f91d08b4acb92bc4842e43491619c4e878a3612a9684e92d172264a321e184a504994212a2851b087a364c850850a52265530a513e25c51a6e27a27a4a84b49514657887077294f114f22621c264a312a4e814d6107b16628e51a9e4acb9424c50a78a113e2345a94625445428d4710613928c9092f48ca722614e4a4528994f44bc5093d0a144c4bc7896a14252976212518f62542465390e58c2648b0d62ec3045c8a11022185c8a654c51c4851b0951329e90606b56c9493d44cc514f08128c234848951427889924c1f44393b16315e4dc69060aa24c8790c10f240826d532468d8a792113e48c1b53914f30648d154a40f628e10c8728cb92c4d7)
(br 134
(k 8 15 0x9d14229a24235c89a522ea9886b102274631561254c5290691f44aad22629c81e4851562549ca3a6089983e829ea892f24c80a3a2264e89c87d4a4c10a7294ac93209d2664d88e8d71394c4aca5653cb90950d70790ee18d5114f0ee44c752645449c83a9512564c94e28e4e84584d89d4ccb909c8a28099a159204578d714a1291a45283694d2e48e87892d56417246a721682055925206d3c4564850a34b4669721760852e5290409364e427cb944c529423a84e8d70a797224c4d85c8d28985cab23345114f0999362d44ea262266b8cd11b13a4b4a5264c5)
(br 144
(k 9 14 0x16227622d390a722a15e5893e21e4ac9d9392e44ec2847a9023a4b5081162a78a7a2a29c475232e422d6921212629c4f50f3a41d422cb14e4cd027ca1234474b10812d4bb03c94e1428a8284534b54a42d5152124083e8348791fca8a522468d8508f240855529102368328a14e4b108122a069204b11dc4585da72544a111b1e41e4a70f145425a7889c92346cb110227a8492a2521251e4810da13b544958418998fe4fa2a2562a64f94e26a459726b85652914a16a2f22481d49c89f125590725885355909f14a2b22948114f03595e4f942155564528e2949e21420a12bc66ab2474528b210211623a5791a15e334a53a413e50a1210648c0a6b08528ca26c8b0a9a1e11641845a3a14a6ba9e15125245a562b6294555294e422c23529129094aaa368ea0751554d15b146226358a72661ed3b27c4ec5285294610a4d89f09f08493ea78fe1592343e88129a4b9665c98a16226c5d88d9261729c89c8b129c29d230f513613622a508968ca4252908a8ea14e9484189b0f6629724f85e4b113e0f2328ee02b91a4b92904991a3d51b07589b4a48512914d47c25d151590ea629722724a43c962598948bb2ac29e4743c9690cd1ea3aa361eaac8a693d4243d4652540f55644f8b21e48a83ea524243ac654d719a4247aaf264429c94820c9f45427c8b0c525c5586289f26cb9204c1)
(br 154
(k 8 16 0x9c85091b16a349624048a856cf12ac954e41fc404b51164c9291726b82642948ea7244c74852a6e4a92913a13a5c98a0f21133144c92a40845447d1b0b54f4749325a49c88dafa13255887a6e27405c9629c89922cb48e94accd06d0588c64cc8993214a1e2629d225e9c831422cb10c54b4f12e43c45c9390409725185c9d22651505c8da2d44ac5a4a8a2a4b4b114f1ea78834d3b25674862a96029a9e96a269485a8a51e444c14f1ecb9132628b112a1e49d27c44c4e9391ea2e427411a7889d2e412a9d8fa25a8991d3144e425a25c3ca9e0fe558a713a5c8e9334b3)
(k 9 18 0x4ecc509698a1ea26d1527c4b54f0e912a44cf1047c8b0da6283c94e1fc4ea1218a2262c4f11334b42c474a2a5c82f91310953d230b11a61b44f4a10792e4236628fe9c82720da4d8eb255550990fa1a4b109e92660c1fd152a212a998c61d614e5c8499363c84d84da5e13658a5213d13d4e4554eb1553d4750c513924c831514742629ca021262f6ad93e8998210f12522abda6647ca888e92d266306b1a9e0754549e8c506d2c452a722e22724a91b404474a788f853abeb188e9395c523334cd13a314949511821d69788a8c11fc538b88cd25e9c91f0b11151626683f98a47d4f14f0cd26614e60a723148faa62be53c9ca7619a4b46291548c4dc54d5723e5ec46c608b1153155314b94e418ab78c4aa6a78608948bb4247586694f46c9c93d57c54ca7a8e12d314544b913a272102669821827582e4c513a4a4538bb1023050948c8b13b1511150c14755f0b90f2274990c5535990848a3a2a5546b8849824e46d276948698570af28c1b48487914e5c88a851d151b41b4b925a4e4b113b06d2e4e96141a62ecb506d1326283c94218a4e835982b88418b10d71620f2afaa60b94cc6b0b928c91884a5e1621ad3b1d20d7554990848b93046b88aa76949024f81026288309d2ec334d754c0f20c64c85da124098218235c650a88abab2a98629d24e57d13b2f655d092729186b12322c4d891ac61369981024d88b0cd531331362ec530cd27659858832982274808e918d3705d8849475455325e04d982319691d6af84cd5f2e62be3192f06290617c438eb1ae2663149b12f2ed530cc57c304632a659a360752646b8998833a4ab2552b)))))))
(br 85
(br 119
(k 7 12 0x13917612291a92948da5197224cd713113126cc145435c60a4a12b2e421c45a9e27c4983585d96312e2e656cb19465c89335c59a6a26e35c950af1d612a6b93523a5a83a91f27a4ac13a4f85c9761b9570b914f4548193f27613a454eb51c17243a3a12a2d454d3527a2628a89f8b921c22ca3a3a12640d5715c4749789f25cd1)
(k 9 20 0x28e25e4ac3049f89551c971472068388189321c6b8668c10ea2cc4e4d10408c140c2cd491474ac3049f13326e68a2a12b455210688ea9784dcd112f26e55d211667a81d49725419a364d11022722e46ca061b24a85c8318da254948a49028a8a490123a4bc958d112a598408ba8ea4744aa4225619a689ea46ada0b308f344398998d91a24fa6e28e26c818479726886893e22d3720e13e304478bb1372048d83a91690815cd14ac24a9b8688c14547a9663f89589b06d07f23a68a061291163fa421264a90e0e623c328eb1471373444a86e11e0d14547f41c630478959023f93f04d93f3049f07522c4a94e0da2cc20e2364753727a116438fe688ac94111519a83902254711ae06503a9a26685ca3a0ae7a8818d1116838eb1fc4a89b86d2bc4fc688951164381b4cd29c1acd72355f091a8e4e48e86b91d11d28e364a48d72e44953f204524909162422421b23a91604cc970fe669722d45d8c10d74a429cd92052b09b0929b2908909961152e43049b2049f07508a88ea925c9393342e48ea4a1492e4f52cc1c44e8b51ea2441d65d9b226c955442763183a8e215440c8d0968931c43a9010d909f154809d61323e84f8d90759b23a9726886ca623d48e810e8ea721f4276388eb3649496a0da0fa0e2518631512664fc18d152449f35c0630e64a82c63193e489ae1222a23f84894e35d1d039a7e40c4f91b2523448708709f28c12a6ba6640caf11b2a2484f532c54ca7828d4f23a3d5370468f512f4ac9535c27d0705f25e09f9531cc9535c870499ae4747a8438d91726887f1162c64fa8e5d84394714e40c319630710c61d451c4393927658c3a9a295809a9594e48818c711221b43446b10217245a3a26e2565391d05ca3a4b9660972e4d733535))
(br 79
(br 145
(k 7 12 0x43860a8e1a226e909470eb0f69b972305154dc989390b92626ca56524b18c151c7f27e0c148481a66af8b19394ec2e42e4ef0ef1e41fc3b8d736435c778cb21c0f255438a421793046c92a19635d4918c2b2778b9265510d93649c9de2ec998cb25a4fc494454d729227e65aa214e6084e9a2948788369212e455489a721133c49f92121c2e4990952424fc44d391329b81aea78a70d741d211153bc2bd2b28e948948b51822444388b204c5)
(br 175
(br 67
(k 7 12 0x22a4e93f13f0b94ac9d85c8731ae94ac622a5c8c61964bd2907f1ec51d3b11e5186b8a5a5289835cb940c2569491d226698878b9a5e4fcb192b11d34c4fd130398d634d3b3c435c1cc6994e344344458d31fc45453a022ee34cbb0633ad53)
(br 49
(k 8 13 0x1150d13642e468a0e0d93445702ba0e6583685c8aa6b826cd730435c1e26589115426e6593322a9f87587f1221b4c112907f3049d07f167274d11940ee6584c5370f135c7d048a3a4c4529660a51492446529c689a65bc499330ae1fcc109ca6e688898731a26981fc7759c3449ba8e0f61fc1f4d325223cd70489820d335c8e8ca3d4a72d40989823b907176a986c881a8e5c89983f83f8ca5c9ae1ae28e2e4650d729c7a9070d71c43049b4a44d44058506d304a486b8f50e29083b97629e1c4838652e435c6c9360fa26cd14dc79)
(k 9 21 0xa614624c47829829a563f9ae0da538998959ae28c898d61ae23c35c931211ec6506297229e4acd72262b854d2141c1ac4547134426cf50898d625622a3591d25228d0726620634c5187b51c0fa398950ca0fe4d83c8d623c0e69c9031ecd70398c11941ccd329c9911d1462cc4d87b09b0f63583589d12c344d91dc53c4ec9486287f05356d530c540d07026c7b4a4172758698e640869875a66a986093520633664ca9a420aa5c890a263f826c791b2499ae0ae22c3287b0b31a60d6194932045c94e0e63446c8c11a6079182398e91b21d23286d24c5d8ee2b2172a88fe07b1fd290d629c35d5b11d5644950315b6ad212020a9aaacfa722264eca8ade16f5d48995958c166398a309b34c405ab10140c4ec69ade1b2b1a2a2062ea44cb3b0a13634cd113909b45426cf524a908608d316695a6608b0cc35c485531cc1dc4b04b1ad3f4dc1743144d8d31cc254364771543d85a82e92a2446b11303d0ee488499ae3ac6d04a96a16a3b8899a62443d8929162261e8d20f60e61ec4a8898fe1d844c7b0fe26d6f07f196758749130e94a493194f10fc0f653cef07b116305210c14ac2841ec359de1dc5527e1720f665a6a1963647113618222c2a82e46d182198911392525a98a1ae14c4586b8fe0f622cc11362020f66b86ba26628bb54c28e1dcc1051aa26b8cb09493732d350af14626a459210653045a98a9d84c87913707954d1d1690f29d93912b1369484087b2764a5591370691dd1334c4cc2d28a963098aa69c93f1b209d1fc2b8d34cd370d91dc54d0734475)))
(br 157
(k 8 15 0x1154846589f92a2d44a40f66b97215b21cd11e214e38aa6838b4a6e51cd107b12d28cd70ada6e6585c9e2d981b2be94705354cd11ae32c2b4d4608b78908873c454c59ca3ae628e454b925c43a9e0e61d27889fade3b8818a7a6a485370aa9e24dc134b914a4fd076cc41c4ccd74a420e94828c3ea6a524f108b54c4853f0ac22ca38398af146358a71669598a2420eb13732d4712629c6c93316a266172a39a29a8c118c15135d1320618c2b88192b2c63446b14e14e59881a8e1a24a4933bc1a21a2a38ae18a129195851423449705721c13961494931194389ae252538578a38ae35c4389b94e95835d3f2ce15e9b89894e27e9984089d26e3456f16f2564ccf11dcd3)
(k 9 16 0x3440c62e49f89fa524d8928d72044a84a8c69594954468a6618a518265371a24a42e56317535d370d741c21d2b28c5d4530a306b8cb18cf15cc4a4196b39490f678a669a88792b16318cef0364b965418298a9a21d0302929593935c35c9b1a2565370814c44389991d3c43366b94b09b564688874a4d3107252292345332064987a88086990351cada6e21cb78319720c64ccf113312d12a31b360f14d45c8d31de3a85989b0c51cc6986990e09b2429b8d10772745cc6890e2e6484f11ec26e3bcc109a9b25c8899a22a2698899311ea4e8c6ca87a89b166266318a318a0c6778d31331ec89a5229e3447a926978a38870d934435c68af61a235c7508713a2d421d150ea1726c8d74d4264609de10e1374543454712b4cd1d2626984381f4994744d89f8ea2945789c92126624cd709944cc50d70d90ca3f89995b3446083f84996d137544c116d3449b15b2567783b9372ec4fc56d372626988e93f0d726e8989c92608135d330910aa5c98aa689682bcf10af4b426c24caf2d453c4da260552e51531424aa88ef0af4d4d905710e4acbb04946926c51d5916629c45477a621364798225e51c4393725a16f35d2b11556426d8534c7a88a85a8d922a9a84393634cd14a553))))
(br 73
(k 9 16 0x911963046988090f20634c7793a1de8e8779ae1e2478d10a890f272908ef23ab78bb1de1de6b877a3a3d4a488b3c43bc9d13346c4750311b23a68a8e1b21ae778528779ae3d468a421ea59a5221e40c778d10872ec4ca7e3bc8185da4224234426480966b38698b325c25d471031663bc9f88199a4c4a7066a0623a9085da7e3bc8746c15f35c629de21c0d718c439764a84a9327884a8ef1a23c53b081155484404d11ea94a5e07712157c41d512ec62883a7212a689031553bca383c5212928e84ecef0814a4d748c3443e8af8ee20e4d8a70631325983e87110726c21c8395e2cc3d0b30ee1a2578a71de3c53b09715e21c4c477131107474a713b18218aaa9392cc13253cc5276779221872cc9684d9513047784b53b19a62848477a7620613677a3a69a1e0d35dc2cc9492e55ca388190e1664d84d88e9a64d4a70a72550103f13f3bc34c2ee4d85aa262947a87e2be544878c63b84d87f06d1c46990e4a41a29488751cbb03b98a27e4e46c9513bc0e66092a18a40c810609ea34c5286d18a1764aa420e61a4254d91324a53535d53)
(br 67
(k 9 16 0xa982ecd128c21e5c85c9de698a78d30d12d52b05d8d154c951530a4a724f51d1534b45652b1650d323a5aa361463454f13532d0304d9022264a843d0320235c5d85d92a1a6948c629e778948968c62e4d106d1de4d88134c4b87794e206658698c62ec40c7312c4d43448793a484344b911b3bc3bcf10c51a244d291ec4d47785386884a9ae5d8c61a23d8578a61368184a8254bb35c578a72063984d8a70fa1a2b68bb1ae69aa69786981d4d14a428c94a9e2524782bd4f14f22c40c408d128c244d32e415ead851a3e29c1dcd31cc0e63146c88199a12a204779292d4a71a223c35c69b062b629e56c8b0e629c29cd32bc2bd1f54c3442349f8d34a4909961a61472e44a890996458699de78a760d90bb32c6ba4240c2e4458951a24a4788258bb4844853912146c334658d108d8d9484bb57c8d12b0cd176252658fe1dc146668cb40c0fe484cb2541b24a5211c55106b9150811d4a315e344ef05c8f128c4741c475122458788ee2044849531523)
(k 9 16 0x909462be0d92e4a312a2be1ae5452132c7f02547f544bb1a213709994e46d5f1374847f0c11a23b9660cb22c32ca70cb23659859972166608519ae34422c6b8b32ec8d08a94623c688771822ccef0518af12e0ee5189b95e9a8951d41cc4d94e8185a86b87523ac183aa9e9083f87726e19a539660d71d6c19de2ca1a65a8598771460ea4b83b897265833441fc15e3453715c23a44cb31a21a2668cb08d132578ee2422cc7794e1393bc54d2135d5f0519a22bc3449714e35c4084085a9a290853966948538aa81dc753148b03f9161ae4782e4d728c1d48e94e8186283186ba066592a1553ac252628d70c51b4af05789135cb91371512426b87728cef11d3442aa55c57c631152649114e27247457ca70ee3447525259a461311023b8a712e878a718a1663a853a722723b8699ae90843c632be15b43d2116726e51c578d712e69a921962426292a29225c4dc8eada23a9083b89711e1a659aa614613a5788f57cd106b92511526e6689b9822daa98578d7146af8d12342543992112e1665c9490a7204c5057d5b2bcd340c2cc4041dcb32740eea98af22c518d70570a335cb901ccaf0c6405531a623a35c1aea793354c318912e49712d19a20e5c94e2d4af1a2254458c195b53c5245c92e16a5385396614e2cccb4dc4e44a83b96678828cd11a625c4e48086d2bc29cb31ae94a6a16623a9b88e8ee51c0ea6094e0d92bc4e88f1665c8488b90f212a6085791e6b88e9a234c2066b90f25cef4ec7b)))))))
(br 91
(br 132
(k 9 15 0x12a1123441d4ab24c3c92512329450434444906438b313b24d671671e42543cab22c2264689468a8688d6254518c10f23451503c912312688ea59452a7a0f622c3041ac43ac60daa9a4a1ca2cc688ad1124983044b56115a0c11b5250f2448a31d429e12e2648921c51a2a9484488712a3c43c4e91371e225621c8128c3a45ca421611e2729521d2256359211451544a915304a701e41e4c709a295610792e4295411843a52131420422c34479143234a98934f413d224ad14327a608b38c1534514a6ab24a94d53cb08a9a7a4dc2e69e9592c2a185cd3d57c0ea4487954521072a9e09518c0c2a990624c8914f3c428a559a2438308a928c58453495146918a28a7a8249c959372862ca304448b08c23c4112b0a82a3844a7a74843827c6314ea18b789f1dc50c90ae62ac3ac9083b93e918d303e952344a30c10f235c758af0a921c5683091249a5e5d8a28b32c69e9572fe172b396128e28a4ecb0a9e27a53d2f54c24c57a1a49c918408a3af613b2ac4592308134c58ca9976a284eca712e1acc1059a46aba5629e5ccb194124e48c9d853d2f27695854a7a5189596725e0a292a978752760971f4a518aa78a7a4e276918294ab28a4ad3d484f7)
(br 138
(k 8 15 0xa98205591592ac10e518850892bc558ad13b26e50ca71772764cc3dc6b25cb948459c156519595844acf715344c4dc585532765bd2103a83c9262ac538fa1ae25c891532565798228e0972cc499ee18289a362a62c212e24d9d585772be9085390e13b28ece946172aca869481ac7b8898f730443841946949320d2226948b9146255310ad1132422544a48722428c1848712a40825c8912a248790932521e4990909125c9a21ea2b41dc1c44a9ea305590568d121c214a72641a4389293ac2641dc692bc2b45188510210e4cad203194642897121226468992e4f1)
(br 116
(k 7 11 0x56aa628a08b1952924c2523291208957c948779294ec9a89686094f5149aaa67b89d84a4f729626a96aa68f89486131454c9a9310bb3c454c9496126aa2aca1292ec788f11269492d0f125a305590612cab4aa62e2a794326249843a7a184e514f2e24dc5d89d94f4f52113d094ae2484e51214b4c512925a242548c12250f)
(br 120
(k 8 14 0x15929659d130872a421c20d1308713e568b34a45c48724217121d652a45c89e91b21ab48a194721a2a6b29235643d45188754427a50c4c90e4bc51a5247ca705c89e8b92a4ac929146538a54cc1a29484095a1562944989f1465a4711610871b41b4830b090e234304831a4408568ca14644c4f4ad252389523124a9760530c62263583286b28c3a89f2a69694723e49c44d23276458898a3242439721ea948358909720e29482269490e408992b4434435610499524a499a7a5384b513254f7)
(k 9 18 0x112b48a70578d32ec5385a4c4a9e48d1b4f45840633d48746c898b286525a204ad15a9089e1e47110e16a498a0849a42b084584990e4091228e58450d210832262ad330728e2106b0926112568c22e28f84b4ef2421021c4225412428d82d4894346b12107a9122d4b28b28892051b21a538a18388aaa425842824842b54f5dd3d46c4851312515a5040e2b38c99814851b11b2420ef4b5135855312d161224a28a7155484494ad4bcbb0b48a746c29d0f26698a5215f2de54c869294844a48113d14f2a651d2912143561081242ac852a827b8449692b20f25442de4b8a3214545592c262895831a3649c46d412464cc9d8969451732ea9d8a996128aac93344cf7151153282898b3897ac2286266b0aa60f754d414b424a448b4a8224aa28a72a4266b08f70c2544e50c51672de22453c86ad2a68958b7a9ea8859cb792b21421444ad2aa8448cea363881b496aaa5687aab22be54c7b98f1ea4ec53ac290a521212b495a625c88d90d08913221a085225211321ca548408a94c4931135653302367aa4225489912057a36908811e411b484a2a7a54890ab25d91f03e92605d8fa25d21104584a714315516a9091218f4853d0a71f48b0f61c4598539121664f89912e029a9e4345a8fa224224d724c24caf1e44ac0aa2d533434ac84492b4849e8d60b3a764492f11f54c2ce9092d28a49a269485343e955224554394aa8fa5945954508929d2912156424c1f42ca3ea6644c9d92b4a454d5954424c948ab5041128d9ea7b9822b211211228a1ea448c22952108907d087225610e25a85a87d3052902b824a523e88909f094a42449592bc21e9490e5d8498991721824b48947cd1)))))
(br 145
(br 116
(k 8 13 0x46d410f74b4608f114511b2a4608f15844f429d45604315091531814f457c8907b31427d6f4841ee5582a455ca30ef2acf70aba828f87b8a311b2ed3d21c3dc9092728a1de314a2ade4fb260a95145c4b28c14245149f2669286291b13e498514ab862895949594a31572acf7161292a38b79621569e8a2a3e4cd3b1612363942ed091211522ae9a830a4e10e2e64f8a71026284d52d28ab28484a9224f70871093144248d1074d51f11b2ae49cb10ad06d0a70bb21d2118e3ad1b4f48b)
(k 9 18 0xba8c11572a617629c8d94f4f426a7b96290846cba92728a28e49a7a2c4f108127a6283dc589413c4628a70a89ee0f7226788a3aa28a8c55841f4234939ee2a422ca889f31427d6f07d0c55bd15484b90554a927a040a6eb094529a4f55f22a2de5d4b0aa217293a424485c4b086122a5442c4309ee2a2539e24c8a88319ee15124d131823143c4b10589825d8c52c23dc539451453048b092494a90f1151454589a20c1544549124842445bcaa8205554cc205510f753521090a2a22a204a71ee51d61121175554b0a822a21462c4750a0a6e7b8a70751ee2c4b0a42788539474c4b966411a50cc10f70b6a4e0775447b91a608c54844bc518609154847bac20f718c46951214928498518934548f8f714e3149904dcf7236909520c54841ee908b1454b911b4c54902ec5584094926e589ee1562a56f175454a8a4216222a9090714e2ae11a7b8a71cc2c5470a74dc1dc1dcbb12729c4554920445451c8931c2c453a626082aec190e45454c9b93e1eeb787baa24cc9881027ba425148a95129cb903caa22a25151f27a4cc544b134426e2c43bd1f18e2a29e8548932ed1314e30a5d410a5c8911352ec498995842bc49a8627aa8a2a7882a27ba824cc4ccb1495590608c61512ec27d470811525391f0a51266294603194e45431cc510d24ca31e41e21468a891126ba8b897647c2e4c521c18c4387894e12529e43aa2087244c50d11511a241c5490e8f85189945411a5d8baa2a49c6292a10217543551081584688f2ac8939250ea0a728e469275441dc5392628e5444c8b79226285bcbb1462a4264c547d2f043a565245152526e2ca54895949152a98af9492a23184a878acab68282439720e64c98a2822e620561182939ee2da292938112a297615a3dc9508929cbaaa22a43dcc548509))
(br 163
(br 79
(k 8 19 0x11516209c9d8254978f71722ec5882e5291623d84e565330e90f74a47d1a215c5d8b10b11764385882ba2a1d4b903d9724ecc509ca307518c0ae1ec328f109cd30271828187490603e86b25e254a306b8d6999532060ca3c4d360c182a8865912182214448868f1244244872ec244689312523a8988c129c3c4988e907d2e4b118c0ea1e25ca2a2620f2318e920e538c520c2a4a18639d62121728a8c512a51898a66292314424f734c31d034ec390998bb3dc628b110e162358558a708b2c45d8658b39ee24e544bb0912c44587b92eb185d8eb4cc630988505674a4b105317249c2e53356443ce921aa18424f716215698a060f11622c27b8fa2b4629a610921c3c49894e45429ce90873143c9062582ecf10f1112a08a08f1424255310539ca424424833a46894a282344589091d215221e38835c573047483e9152c468a5227643c3ad2f3c493)
(k 9 14 0xc528c25451834d093dc588589724b8589960f12c4518818a33dc688cb112978588e90a32e452451a124cc4c50312926254484a5e27a152449513044f4f129c252588658a30a33ac32c1acd3244206468d31822d47d056a12434d725c2649486b98209654894899152424868a53c41de87894a767494e0c12242a85a8c11123e878a1a2782eca50748d1294cb0e91540953c4749d62948494e19646c86922339261594f41a21ad3d2ec46c3c49524c19c35c974bc122788d1172518b38bb3a4152488d6549513c49a92e1526084a8949262b24a53321240c671333a4f712f1ee1ee6084ba12344749120e91722b4448a925cb10788d25243bc84a522124483185891a214b91091de748449825395628221551454634b48da1463c858c750a354463ac20bb0958e25185195a8a96217221e518b0aa621e499ca1a65a8a28518ab0a32e5150b55642c45d8225891325251554443c2ec51a2a949a20a7ad2282a28b0ace8d8c0a5a302224a7a1e54ac229c549461d454902146a08910ab2ec454d10a88a91224982e49dac2628499a21a62a4bb53c25c084a914a2642c2ac92212e28a2b4bb18ea08504a90a931c810973448905c8a934c2b4949462a65d8838294b928c499032acf74242a49d94316731442420c49a8a16928a9d9cab08548e21ca588558bb1462a6176b18cb2f650d6750446c58d414942ec24cb10b128d0f3a45a43a849aa20a33dcb38518f74acb912b2ce9d83a83a97254450d67132ac92908b0658c6248d322c958b6aa659ca1b1a2a650ceb0f71964887594f5444a4b546c53c4aca99ee59c9491f0bb454294568ea0c628ca7126848319430a920c25ea997631c29853ce528d0f3c487))
(br 151
(br 154
(k 6 9 0x9e8c52e44cca9484162988ba8969723caa22644845c9a21a2a48998c52d22d24b4b127a484e910f24c9929c749594cc64cf723e0a329c5d959544554b2874ae2564265512c4f1)
(k 9 16 0x4842c4f128a54c4a418ca89533c429d452ec28ca99721d61661cca7039aa20c6949762a254cb1129314424949a913364c5b5513dc9f1530c534c2c4a31a232c4484ed610ee224938d70e653829c770ae5987b85c90928c306519623143591f12718a1a6548949465d84247794640ca721c1ee2249704d1a24a4589563142564381cc891ec4cd2729c0ce3d8a72cc2c419cab04490e548559462cc2aca72ed592042ec484a90f118a5449ead21655849e8a9aaa2a6a89322a2244c49213442a5311672425a4e90544f716929c6ba7a1ee5154f1652a23c51f07543462a120e64245dcaf21e2ce9d82a4af21a7b8b796716628a778b3a425ec54d0f10f43497084ace33843d6721a14ea99ae9486292910d1e27b83154526640c315091561214a50d59c9e8d12de5151326248426509059212558448d14a551109129156608b49e2212868ea2624f454d331674a42a4a721a87ab2122212608e91ca538770a754c868af10d35c21d1b0a71ae329522c21d2548579624f4b09ca10e35ca94a44890931413d43d7b3c453c5786b90e1ae4b91f34c2127b88f9e21d299846d094f42c5491333449888d8f10e54b4999554a4ef0908c12c23c88da52252448910b12642642652908746c12272902848948772126882c89ea1278aa2c79260e625c2bc584749213143a8628989de3c4a71ec12e4a4a716628c6308905c5032a6848f62e41de558a91a6788559d23261d42ad3b484f70732ec069ac2a78c542450ce91a2212788424f7564286448848a9314788579a21467b8a74a4156112b0a123a468a7a0c5424748f10672a468a3e438484e91292a45c8d11221d4242949091a244849d091527b81cd213149f10908f92277921030a52688488e21a26981e5093144a46984c856a52779e21d2266908224654a41dd311563c4a924ca5))
(br 157
(k 9 20 0xc249c585511de7b8749121825881957712e1166285716607725cb10ab2247b16d0b349c778b996110941c3a4891eca70f717231434d150a347c3dcf1169292588538c50f147c7b9d21434a4938d322a47c54a124385887b946152628cb09731c304749312a25842c27ba122c22c2818d235c5c87329c2a4890328b529cb30c192e0c251875069a52588c50849ee2c462aa21ee8a86b0938a928d1f11531c2a25185187358481839aa65390ec7820481ac23c4abada5a46295114f18a8483dd0934d530f709ea12266b4aa690842429c698d71ee40aa6a48788bb91f1ee849de109614544ab8f71aea9874ae20fa286398f14843dc899deb7844853a122423c4a951435c50d4520e2d2bf94f14f5843dcb4945143081584839454240fa409d2af87b95f15f424f10f11671cc424789ee4fb660892a4425511093bc41cc0abe20e6895618920423ec49e213224255c83aa658569040a2aa488f93327a7488f85d44a9ee12a8faa62c262a12074aa6524b0aee1deab88f89f59c3a447d093dc54ca71aeb7b1e2be18214348477abe6b8a1ace3dc182bf93d1eebb86093e1523147794321c50ce91772863bc5dd8529257cb3b122121a15bcbb9ee59d6116925a59d0703045735c2a68792e3dc21ebf94e2ce152424a89eeb08b4a0ec7a52498778e90e92423c450d091a6948a90931292e47481eca313d122438951d24850902aa524f98a1d24a5330b91213a45145183b8ad0574dc912421465c85c83e95249c3a95615234c8142434c1843a9de788439271261c4698849de949ee049a264852909493e2bc559d210e68831c559de0873bc3c8ad4a41532c6559de49d1f4248900e624cf708121d09584988849313a4266938c5484a72945442e5150a99ee4cc53ca89612665c87b8b4aa6589894844c858826581454f108a97268868a920309ee315611e25a4315213a535)
(br 169
(br 79
(k 8 16 0xa192b0588ae3153710f26e4953320e1754dc315072667b8b7a562243b9ee43c4a53711526eba8b0a662523152510f26ea19070e43dc8389b89628677933262538514245413dc988a29312a26b83450d4cc12e35d3353c53c848f740c25c81a8616753499a1e1454a50724c4dc4487ba6626642475074a42424c50f75bc2a444d410a9484394e92124c4534f11a2948988d11e2b294a0d115c29d33068a2a52498895933544b10a924c2a4c50f11a25d854883ab2524f70c53a535)
(k 9 19 0x14e25c4a4b291f27a1c56d11f2a4a8854a661222625889524252425ce90832a45c8a49a29a8434a72be12b29cef0892a49a84a8929624d44cc7b9d24b9022521122e4224a93dc28a539333a43dc1e2539d29a8688e911f3c4952941de55cf71761de2429aa361024a468a3e0ef23e2590320e4d559047d09236778779ee2a4a521c2cc2ce7b8ef20e578534bb2361dec794f0ee8d8779670ee8985da3e7b846cf7286c38a788d95e83877aae0f723e5988da0e23e558839a661cab92e1f889862887aa23dc9487e4ccd708f8baa6635cab90763c2bd1b0d750ca708f9a623e5d8a788b2ce8d84d477a362128f84c909182a894e0a1a5247c9e94e83a525244a4ef1525ec9a8949095442424a4b7a365a4a5a0e20e8f95711b0e93dc83883a524cc4cd1f29caf1070774ccd713d13d4241094f4bb484699350e94cd0f0a914f5a43451f21252c1827b8a78992c42c47b9312a484a362362424a5332624d47902429a9ee28a77a3647ce91312523a49e92150c1e44ccd71d28792ebb89893512a2ea588e914952c16294a864f42123994343c44c2c52906095e999ae28a21a99874a6a4f48789e14eab88d92926a242a493d05aa524d513135292539ee2a23c474909292266a0899a1e21e9e899a621d2898899ae3b82869493d29c6ba0eaf88f81dd4f23e7b8524748598d714e948a1a1246853d1b0a741c55d1331426abda3e226318589a645855caf1ae9989e9752662628d9430898689deac90929250d5711361c2c2948ab97f56446d492127b8899aea88528a716225c839570c135c69a1e2b8ab86890940c18753c3b8a714f41c8b1ee3bc424752a22523c44b477b1eb38699210b541d3546c2ec11690a9e544ab8398a89572ed670a935d131351594f42365d8a74a46982b5211a684846ca7a7a74a1e0ea252c990f1522eaa88778e23143c5352ae41d1f21c93))
(k 8 17 0x5a4a94cc4cd2920e43c435430d74c448449d451694cc4ccbb282484a916a394484e90713c43c50910751468a522421c44898a52894a2a266a881d4449ee1125d85c8551e2344514ef2629487b9293141e28a88ab1a5444cc45463224544b11151e25bc535512ec4ccc526e24e4dc999ee10a3d424a99b1e514345491de22a98a521c88a8819372c44488a8c72ec6289592721aa889588a842a4214e60a922864dd8118f4cc7aa522964ccf712c434302839134a478926ac8cc8538d14cc3c4bb18a0792625c8256baab278899292345151592927b83c4f73a535053a6635c8190920e2a42064552b12b41ca78b38f712629c92a66ac8344831664cd27067094a4e4aca889b9ee4cd5920442442494a6e24e839031211214a51b054a529587b9274cca507b9520714ac999612362a4f113114a5c85c9a25244cce94d4ab)))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1.H2 := by
  intro c c0 c1 hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · refine use [(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H2.result
