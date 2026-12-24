import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 6 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4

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
theorem closedAll :
    ClosedState 0 238 (0x200000000000000000000000051000814000000000000000000000000001, 0x5d5448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000051000884000000000000000000000000001, 0x5d5458000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000051000806000000000000000000000000001, 0x5d54d8000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000401800804000000000000000000000000001, 0x105d5548000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000401000804000080000000000000000000001, 0x10dd5548000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000204000000000000000000000000001, 0x21d5c48000000000000000000000000000) :=
  ⟨(br 117
(k 9 26 0xae8e93324196a186599291765d4166aea7a1423c840aa228c6644f4c725431d2f12d27a55861d2b2a20b6838792ce4f48b8a316a46cb7095a865849e8ab20e2d48fabe17330c590b698e5f4aa93d0621145da7209d176a185da5e45c8f89927246cdb12515d4f49717e12b31c5f96b2b642c8f91b2ba4a48bb0a04116aa396111a164c891b5c44bc3a4930f628c8391721627d4f0574a11062cc328bf11e4f49291f16a2ac409862bc8585b9c60be93a58447b8a2344ab324e42c828c4793930c4cae21d44ba961762865185b1566948b94b2365c483883a5612928c858ab51c20e5095b2861643c9d94e442c2fca320e46c46c454f41ec5187318e2acd789314e438518c58b390ea981d48750c2296e27a8f8928bb29e4a4818ab23e45cb32f417e948970ea1e454d1d0ab4bc718c70bf2042ec9d16a12b29d2d22e46c20483a4a25e30c30c9d21638c3aa960a128c5789724a1423c9550ea2c8a598d27247851883a5224c9691b25645d4f0c71868f8338db0b630c958ab10e47c23c9d4f450c9c8c310e0bb4bc9d21631c4bc950a14942f51f14346c42d4b0c32bc55cbf1ecd1)
(br 99
(k 9 30 0x518a71264746789d0aa8c120c08ca315e2dc559370873a45398616e28c4e8b60ae2d69e9c626eafa562aa25674967306564af85729e8398f2ea0c32aa958e325239c97a4e0a74bc6288327a5ac3f89312e25e4695513d47c50d2711e5d85b92f1ec5ac979661c65f4b095d4f43a5371a227aaa94f2524e4a1819ab207f0f4e34ac2ac5711f1c63d89693929e28cbb16663c30c5d87f29e2acbe8e349c26e3daea2f638d832ce0ab9569587b1662ed2f27ea98608e31461ec738b32fc28e4fc438a3aaa4e49b860a7a35c2ae53ca9b5251a562562ad072ea2fc478b326c4746b8e715638c5f8930a253c4f4bb24e2a659c978cf4e44f46b14f57cb88aba3e166a185cd3d57450d6946c03a628a11666f4a989311e59c54d8917341c54d3711b1acb08bb1ae256a38a3a865c41429cab23a45cc95aba2ba4dd551375a42444e840a8e284314ab1d21c6a18d4a5611e5a8208593044ac994b5030a328e25e28d43095264598b507b2fc4b4c112d2ac2f29ea7e13d0cc8f0aaa7aba84f52f25c4f4e71595f44bcb39595a42fc51a5223a8d84684b49fa3ab38bb1ae67ca384a8abb025e53d25646c2ae9e8e3494344b38b528e4fc510518d6315752522e235d2f15550c2aa5197e2e260a6e1c6256ac8bf5bd0b)
(br 90
(k 9 27 0x2bc55ca19464dc9e85d2ec4a8af10e2ae5f828cc3102a596f0bb4fd2b055a568389107f0e61944887513a20c4d89598a4c8419370ce2ed1f05d83f95e9b8ab13a748a18e90ce61468851976938d493930424cb312e4ac3317e27caf89716620c498959074f44ac9e89328c2aa93a862a6cc893ade28649c33a3a2561465c54b4b42045b93d2ec4bd390a724e2ed1f10724e3a44e8ca1463046b89717627c9c8d124e5585589593a5785792745cdb12723c5f452ca9aaa2a6ac9511634ac1fd3f15525c5e52f17962c52d7f1372541329e92d27e2fcc88bd2e28e99912b5bd0b12f15e2ac4f8d4a722ec2bca307d23c61d63155142664979590cf25e15e51ac23a52d097a7a5543a89328620c858ab0bd56483aa626e24c67aae25e6a429d7d20e4e45083f11e59c7f12e1562051d40c16e545670e724ea58bf1d25846d9892564bc42c95b2a0e96151f15150cc699102dc5daa625cc3af2644b08678359a28e8672161a45f91709cae6978b088e9023445d8694dc4bc910576a46145e9820824c8e94f51b)
(br 96
(k 8 31 0xaa86b441236574d086533a62495062139105850aa8822ec9f8d49b651c8195d2b242c8d92f5c40b638cd689f0ea20a5a04a88d0227192d2be4fcbe91b25e2ad91062288b89226646449c97a1a44081c61d55517ac4836c9c9322f42f58913d254558656a44f5a105fa564e4939032161943e92f2daac99d25a6444f55d1642aca9846ab220414a4a4fc9524e27ea58ab31626c5f9750aa92a9b9671ad5b4be95f29e41cad90321626e0a51b0c2aaa5f44689f29e1f418903216ac8d6a5e14349c4504a92f6b459095122165390596642fc5192f13a204859591b6b88ab98d5740a41f4a190218642c911564dccc9710b2315255e4204348aab0a2f5290bd0b791b574c2b2216449)
(k 9 28 0x3141a428c6293f0d25b88d10311e5e8670a31ce45c508a70ba488d70a336c50c7b07b16e40c9d2bc8584dd2b1ce5bc418a1a2e47c49c8f4bca395527262c4784bd2b6c4ac9991262724ac6b89112629caca5a25ea991d2fa8183d819d2f40c6da0e11e4dd3f0578c540c6b96324e29c8591f2de4fcab08f38c23c4e84e9425b9861170872ac6d8d715f4dc7385196e091314a10a3344af0a14a418a5793a124aea36049a068e91f1ce574ac92922e36c929272164bc9709d14b284cf0818a11465785ea362ac718b8a164bc4e4db0bd12446ccf0db35c4bc9716e598b88bd25211a3c9851c6194314951a25f86286295b30a5c42ac39a565785512b2745389596e1f43c8490ca26c478d710225c8d90b17e36c679d20e33320b43a9460923d93f11e08a7493d2b236c09b1146189f9a21069e846a061d423c418230fa38ca30c356c7902a154584749220b328626c6187d574690d125e24c468691d250868b3217b1462dd432e20f667d3715951c9f8e199f4f4236d692213d0b43d9993a48127450c1ad2f2b236c9e8e96343444684a12723625ca19464fc2d9912722be6652f0e356428c8d27a36cb88ba1d23447f09b90b25625e28d4313f2566d8479a2b08968fa4e4256ac8b20a32449cb5208d24a53d296444bc4bcb706b1ecde90b28440c584cea6e4949f8db60c23c1dc4792229c3389b091154248510916c423c4daf609250ca323e26ed485188211ec88b09a22dd3d0ab2164ac9f2f45f80923588f2f4c283115619c5b85d33211a3484513a6297609e9662ad030da18a284c30922445384e86d13623c5389719e20c488596b45b88106215e4a8bf2ba36c99))))),
(br 129
(k 9 35 0x4c5712826344f9570734b44f9752ae59d712d2544a0a6e1e44b4952fe15627cb52c625a618bb05a986748c1942126234d910b5acac8554a32a6564a094b57c4dd070833442ec5584e98657c68a8e25a69c5d8d920e2fc9ba7a2be27cd705d85f9222b57110e57cac89920e9c83025d49c96917638d2d4dc5f8a3b2666cd397f2ba55cac9732d6638a794733c2620a360cdd8c725a5d45a874a62b88b8b5a5cccc96930a1b468a6e644ae88583da5a5fc418d7262574838cf29eb3874ad60d74fcb5a7a2aa3054b04fa96a495949427a9f92d1c628cad98b4741469b8a798b27a1ac7487b0c2254305311664dcab0fe102176469b2166498559321764d82187f28e1565d8a7067176be8932625d4c315117652cc393f0ce5fc399391371764d97e0b54e42844e9762b4a399e27a2ac989ab3662e261859aea5ac4f52513762c438b49712ea1a29c89753c4949931c2b4508c327e51c4c85a9b28ea5e18210eaa9812ea58ca08a72d2574a8855a624f43382e8c12ec2d4c70a12aa4981cd553025d4b49a72ba4f4a8875264554d1048a62678399062aa56c41b2235c4f44a95f11a5a4a8941151264488a12928e85085d8d615e28c244c730424c593121064dcad8bf0b524cd10872b4525554e51b)
(br 125
(k 8 28 0xb8aa664cba9692a26648e89f27251cbb95f3062ec1cca99472eebd95b13f62c98847ac6186146608e90c621c4f93123e609bb2ea284438d11b21cc2ece91561464c47f0a327d632a61769f8cf0a32ccb380ce8e8b304a946968cca4a146d99675ec9f98e9b81d55b13a3443988713e2dc638bb0b8946c995e176948bb89c95e27cb197d0c61cc6c9732822cca993f0ad2dcaf95914e33d4b13f25c474929312ba5449c87925236cac9672be58cb99530a74fca594713e24c4fc9729eb785689112620c9f857a7a1825d88713d31c31ccf2ba16aa88608ad5044c45a8ad1315c5910b52826b84dcd118e8e8518519821829e8d719e2ed390a34a51b039a5a29c6b8ad17618e8e92510624c0e655ca894734656c5ba6e5185d93e5bca7929048982564b78cf28e2dd4b13125d0b)
(br 113
(k 8 31 0xdb15a49d41525635045d2ba0ba9e89ba5a49498833a9e24e478a596629c53c9892e0b1a8293b222bc4f55b051a9e4dd2914f5c4c10a315e688b714b14f2ecbf1272aa47c234b30bb2b44d8c30ad2bc5b8bf9633222dc9497152c30445059a4e2ec578ea344310db296398ada3a22e52d390569b210e4e4254af29223c5b84892e2fc49cbb32a2ae418408592b4539173044dc9d0a32846892946c6789e8bf1394dc59d1f1766385793e13716346cc12de4749e8b192e2de4a496941073524a99a7262644ae95931c4954f10627c67a1623a49428d6329633d07)
(k 9 26 0x11f12726223ec18618d15c4af85da5e1a29caa62fc23e29cab8bf2c63f8975bc28c8f22e24e579290a31ae2644399313630a26d530a3234638911066089b0e22e8608b9a722b46b95623e5b85699e2622b4930bb15a6c89ca625045093912225cb78952ae6089319e2dc4cac615a3044a9a21062641363895a0c6608450c469c4e43f87713619c4387d2c61764e4510bf272aa8b71a2518558629b828c4184323e23c358b73043a8ab05191a9c84387111e4083b9222fc5389336c4e81a2558ea24e5d9630bb36ca88cf1822fc30449953176488544ab176568979ae15524d1d07f4dc2ee9b8cca724c45f93d0ab2bc2054b07f19e2ac9c8db23a2bc8715549c21d510b726c4c9465a86885a9b20912725592927e4f4c105b9465784891d2aa64c578d721c4e4aa93208f35c8e8911562bc418610d62dcb49b614e2929c84788d22e9889ca7e2449789b252a986891d24c1466889d33c272979512aa19c54d5f3023629f95d2d22bcbb1cd1b094a7e4bd0712727ca7854d3d0fa19c304b312264c0c754d3f142988871ae17b2ae564a89668e89f13152426e63a4a56c24c7f13120c4dca9a9e2a653d290638d91829b8cf17e54419cbb17b11a4a45a8a112cad88e8bb4f42ae8ea9226e3f8872625184fcc75bc2ec9e8a358c17e54ca093d2523045694651cb1a960c118e9893d25c24424d5328255cad8aa95a5741cd5119b4f44dc638931765449fa3a26e2fc638bb37a24c9fa922a6c98d713d1223045dac627ec892946d0b)))),
(br 96
(k 9 26 0x4b895aae5ec9484eade156252598a59722f45d85d49c49d1f1573ec5ec27c9754c176bd89f0941535ecbb4f42ae959290d21ec4f8bb1f64942b94125a2829791f1cc4a48f8ab11e256244e32822ecaf0718298ea489292e63ec2a87318a094a990725e58cbda720912ec439072562a64b8bdac652c54cfb04a06293a7e1224ac4f9291c652c5c82510e35c2ea161c64e4558773220e65b8c51721024c8bb0ab67c2ecaf0ba1661289d46c2ec4f9a64b93f2a621c9489911e19c4d82bc9f2e41d5911a6136958c897a13e418bf13f1594f4a58fb28241c479561221863ecbeaae262aa895a4a27c52d292164bd7115713e6b8b18c69565d8438b92a64a49f8d323627e5589b13f254b1a7229213e1755530e0629f8c330654c2aa2e89f69c2acfb1434bc928aea525cc27d410ab0c630c5f4b327e2eca9a72cf82b85593e2e42acbf27422e9c92f1255c49388f94327c54d631ae1565d82acbb38c4fd0b11f3ed7b1fc2ec718ab554b989125a25c34c871a74ac7d90717d57c2452f0bb42c5d1272e450c8f1274a450c9d05d5c45c49489392b20e1c6408ba194558b916642c4e96352c6b87d8cca3e42c1fd430972ec52cab2822528393e37a50c9493d2be4bca0a360cc93a4f85d15e0fa174318d762c5c4952360ba2ecbd6444f458d3111f1a29586325a4a447d5528227a2eea5895a1671897a0e2366b8bb1cc59c8f92914138c5d8634e4a313d2362924c8bcab25c4aa83f8754ac25d730b941c3ec7708713e57cd703b8ca2f44b8730ba18c268d728c1663f97e0b927cd107f26c1ae27c7f1324a8b18b305e0ee4b8490d127c1fc6328255843820865264108b709a1323498a12e2fa3a8ab2aa1fca086905d3147d040ab24f4a189893d0774ac1f93f5244a84387d3442444d274b5)
(br 117
(k 8 34 0x12b654d39832d659caf92f25a4c49e9170af93e838a32fa4e91f09d54c4bd1b10b1749c8499a62ac8e8750a30959324987515631e838a72f41225e8f6156264710b309d30cb71ae26250c5a55f2824e48b87317a47cbb09123c4e430c9f4a434ca99830d34a457cbb23e23eb58c3a16504ce85da6214e5e850c534e40661ea2e14329c839171fc41c958bb17e4a4ab84d8b32f442cb74bc1d45d8bd2ac286469852921fc95851102156bd87323613e858bd16a6b97213d4ac2ed430f64bc2864fa964e429d2911723c2545a8d31d434d6f0bb2ac45c4e95e2de8f855a361491d429d5f2ae0cc4bc5f1296a430eaface1363189c8ae1dc34d830331a68b8ab2e41024e87f10e2d427c711364e45789712a46c5597e16a28c59d8f0b947c9887d0af16c2ed0b2f4d1)
(br 105
(k 8 20 0x2d4344ab07d2bc3d85593227c2d43f87520416a4098617a27cbf11b2cc2365e99e16a5384f9761668daaa664b880b0a218436865042584b58ab1762f4c509923c0da3483106d1645e8751762048d0992729482480c4990329463c8978b625a83a72272578810fa67c1d4a092f2d4132468518f22bc4085185725e5aa56136272518aa16a54c9785391a4c4d388f2f65046d0b50711fcbd88f146504ab07512f2646194107f1243e85791e1e85188708d29c4da3a2c65443a8b52f65d85189b49cb9)
(k 9 26 0x6188389f13a23457450c7b14e4897214e2445591e11e4a8a997a15617283855a4e2545e88d14e20ca30a31172c69c8951662751b0a30fe2ac1eca722e286555272be688235311251c6a19412366456909f2724fcb709d1392645d89f0f6a58fb07954c35c4d91a5048e85b88f34e2d9270650da2349f09faae28c9d07f2fc27cab1322ecb909d13e13a4c87a11d2f46104c93ab481fcd114649c4f8e32d22749504c97228c388a71761f4b088f17e1947189513a3ec619225782d8a186895e1766197b2f4bc853a1635c4d8872ae0ea3086d0d21c4678439222345d02497a274408b30d22342e87f1462649717117a1c42e8b714625c948ab3141ccbd8af1f624ea984e93e25c2eca30af976a185daa20e62e4b78970da55d3d0711744c94b11a7481f65c93f144af99922e17228c810a31d4b88950938cf4ac5185c98a1d4398fb23e42c9910711f2644989513e20c2fd615bc2fc5d09798a20c4084c97e5c48587d09ea5e488570d247453a360b928c28c8720e49c2b87514e3ed5305c98a244ab03498a2fc3a8cf2dc264af067171244d7020c7312a1221d8492724c97a2561cc4089b09a1b43e89514e15c8e87509941c6789d09228c558691ae4b8318408e230c3485d10624c4b855ae22545e8b72ec50c4d843aaa12eaf87d25a24c1f4a309b146988aaa4e286a48aaa960712bc5193f3ec54c274710ae8f89888fa56146a196f1434e4be88f9f62dc9f09545c1265c87d4bc54c20d1b0ea2e42b96f27e2ec5388742c2929592524e45c50d4b25e839a209146c5d85d9561f41747107d1942a69fafa14e368559ae1e45b8288438ab1761684c88a4bc3e9992e40b44c85d2fc2ec368950452fc9d3a4b5)))),
(br 91
(br 117
(k 8 27 0x1684984724ca9a86b09269494d10e51c5585590d28c5a91b2842ac5305690ea097a0bd1853d0bd23628c868933643647102243aa2a5e85da8e29c674f71b21129e831c935a42ac4d8c7504458a394609522a5e8d92648116712e4ece3137484399510932420f22525ad2118e54c5a97522a21c59ca32849e92f12b025a8650a5a2b22bc4992f2642beb393d25e9d98612e25a4c97e0b509345428d252f4638af12a294388732425483152109d92e4a8d933231c9285d8d9204364390c52f42546d0ab2bc15541152648c08bd089142a993b0a11cc146448ee21e4ecc30730868d8eba5a11255862a7a18653844a2a1865f9b611527a4a9412562767b94713222c5192925e29c448db0c95cc664508310e612a4998a0953243dc9d98a20431d2927a36c53b0a18e1b662a1a48424a449521865686d8a09ee1eea28a09455d41a8b3a7a2eab492515a15616ca7129534bd0a18a630c398f72fce1)
(br 113
(k 8 23 0xbb50d4f1d48a9291c22649b9ce5ec364c70c724c2c67398f4b426ca18c731e3988714319e518534518cf13227d6327e1b43c89310e26ca9a8e09e941384618992723587314613cb985b0c32ecaf1872de8b8a194727e1767388712654ca71471927b87b9560a289e8ea5d92928e6aca9a861ceb58e12e620c4991726e33c4389b1563d85a8bb22e4dca997f15118e2869e929172a0863a720975046886d634cf97b10d12a4f4a70539b6d284e4c75d41c27b9750e65a49e89312e3d87b9b221c30c9f95e9d8a09392ea4a4b496b24a584b186da9e4dc39c5da7a1b65053b0c91424b85da2a1b64e49f93727611a9e8931362786d8da2766389d86d9764a88709b92a504138872aa1a46c95e28611c4b93728d1b)
(k 9 34 0x28e4e4bb2c23142ed5922e57ca0859d2922e4bca0b561ce9e853a7e0bb2059b16727a5d4cf93f2821cca289e8cd30a2fc1f56921e9485d92f2be5a4c793f17ea88538da9d8738a11295158b1510c530cb514325c4f4a905d9866385d83d8e70da184b98870862d4cc8af18e2a44b93f50c5ead611614504f43c8693f30c5497629c931452a2504d902bc2ed734ec6399911653c4386318a278bd2d6c989d97b54c2ec4983d9422bc6394633c31cf7051c812764f4678d92ec668a92d627a5e839a1e3dc3646198e27a518a2b162e6cc95358c4b5151722824bcab1362e62760e6b083645ea8a4f4a88cf58cbb09621c2865d95e0ab2bc2d49731445c2bce12c6458455634dc5ccb907b9761563249331c5a463aa619e1265d84f10e3342993d17e3dc4193617654c679461921929489498e4849b993146515550d12422842bc9528a142b98908c74b42eca30c75d411c9325e28e9d897973276b18c3a7a2fcc34ac19e45cba8439066c89e97a2bc738908bb5cc0d6b199a19a4f53b05e4bb27a454cb96f64c668870d6276b1827916b38558bd0fa434678c514229c5493b0f25cc4a8cd54c26cbf16304a95ea985eae628461ccf15f4dc4f4d91ce51827a5d9372765d44a8bf1324e475d512ce739610cd4a4648c52a63844388b22e1768aa868d810d285432824fc3487328a2acbb19e13f5451b2a62e451ca91160a130c4389b29e46cc79411162e4a9a521211cc4d84b29e7b86299a4f4169544b39854fc5f8cf0811527b8c51722e66690d0cd54c284cfa360e6278b194550c1065d9869d87ba2a0a94a49696316322420d6f0b54f4678a0a2a26c2d55313f14c282a99ee2a68c851ad20834eca189717226c632f41065d88b0e65647b999146236b189d8f718aa893d0bb1dc96a1e2c62860e64eca116a2365e8a927a102b18ab2ec46ca30a73445c91539cdb)))
(br 86
(br 80
(k 8 25 0x5195b5242ec81126184b39861027b85eb120ea1747ba521769089715e09e51ce312907538c928f70fe4bca289395612c8d90e0c20ba2a8a3a2a2a47b91a07730c548cd1a62bc7189745c2d41d52926431c9491b28e1fc5585d10e24ca68811c652866861a2a4f8d914714a4a431d3b0a318e95894a3610e168489562528b8b4951146108a3b4228ea48931526785e8b518e5ac242a294a554408d20af38c8183f8771162d4488af2ec4f8cf0ce2f438c9491b28c498ab1527386686696a33c6152928a2ac5e9c218631c678ab24a2a4c9)
(br 161
(k 8 23 0x31c891321674554125e624a28710c73442ed790c322ad09212a215e28a4396b38c14717a6888913249cc329c264468bd0c32bc5390327c514691150a317ac392f0d21fc4f95722e46c9d98528a11290a5204892a6186199a4dc8d871946204a292925e2f45f9c20af29c9b8c713e1a48191b06199a48430d471764f46391712e34ce32522e838cc313e1552bc5e89f1c6544a70e322c29d2f0fe21c8d86920645c2e4bb29410ea08c7122514d91811b22365055b2a251c514c31455ac204228951a25149f8b513b4e4e314112d2e58b05797651c6cca396b38d6f0669c627d3716f1769483348d87f1225044b89338c5c9290c35ac365452762d45939c30c39c9d9c651c578e09b21c4498a91d62e4c9)
(k 9 33 0x1411725bca9981106264398a0a7a1728a9292361124088d92928e54c758815449086c9923dc40ce115b10628a5d9173165bc9392918e27c518c914a67833ccd09138456cc30d2186a289f12e4545d8c719271830d510c70e70f20e4353441c6c499a4f42a2619321c4186689454a43484ac9906a525410e327c9082445e4458cd28a619c619a948690a72fce107f2a431cbc89532452468921364334648c73dd551562a20bfa7a4544ece738cc30cd3442a26192122eb984f4e34dc30c8b1d66643d9170fe25c4f915146344e359c30c2763ace3555af13932a4545291724e4ec9b9a16741229e9150c314ab797d24a32868a8a22a15538ccd4a434494a3614a5c82a27194e2bcc90a313739c30d2925e2a58b0b5146678ab02d9864ec0d24ece30e627cad99a16a8d840a5a2ac488519723245487193d146324eb0c31d68a85a86186924c6486690e2a48a89111a294cf5e438c668671522445c88b19e3ac519ee0b933c348a52765ac8b9551d622c28ca8949334484c936415e38c0fca72be618cf3162ac7b8619461d63444b8d94bcc70af11512661a561411b28d8a29d6294558c90ab4a43652b22e156708759ee156454cf2fc24430d511a24bc8b9411b225c458ab0d22a496867a426988a8a38f719e39d0313d30c948e12f459)))
(br 51
(br 112
(k 8 20 0x11546ccf08b5ec2553b25e2f45f96b11b36c38c9f0b518e5386191b26c19e8d8c31424a433cc74ac2bc2bc5198633c9592f1b63085e85388698a6189f25e33d270db0a72f46292e2521268a89508a2bc678c72a438c314af3244ac628cf18e7b85182e95230c4f92f28e18e408970a72bc8689e9c618a6489d8cf18a38c4ecbd3dd030a2a520921d515292554a69672f2186a888a895284458c727a26e29ca396a17a7b85093216a30ce309d9b650c18e4995e40c97851abe5f42fd6b0c71865084a8872d4c50bf324eb)
(br 115
(k 7 18 0xc308d8a3504504d92a227aa0a9a4a43e881224c88968b528a5c8aca722a2928a19632b212a519425d86d8bf45456c9e97b2de45cac94f28e4bccf0d924446c2a4bf146244508c326c284234a199114256411a868a917a979762444b86785e94a2fc5c9751926c86c9a22364e5150bb2bd030a31763442d4db186264ac89299233ce3)
(br 109
(k 8 20 0x20c6787711b0ee5d821877314434409921763187598628a94829d3b08b20c488cf1d63dc318b60bb16cb90a696a27c5c90f1367189791b28c286b09a62366882b8649763144d8c32522a4458a39432a2698a192b2e4256758b643c21e7589717620d3b1291a6176a38f72de8685a9172767192617e4089514aa18a728a28e4584919e1cc4a53b06913e718b99ee1ee8782c23aa8669871b02152648489d6968538bb09b1ac28d290891f42943e89b2a4648b39722763acf71670d61f4911412ce678b382e567252a0a7a061152b090f2d2604539252b24a4c516313b3dcb492719233cb791b434bd)
(br 103
(k 7 21 0x46cc1862a7a4bc07c9ea7625e2d84bcd321c16a519c60b657d6713b1c6418298d33062644884b0c61fcad8c50e61ec4f8871467b89589112d34c2f51b2fc4ac21d292ae53c3990d12f31d5911b324c724d3b25612c4aca511618e6294713e0963dc4987b8b65c82d92b62c438959462763992717513b4f51b0c720c2e48d93b2fc46cc90b9132294c08c91525849382dab22c2978d32362fca0a1a38d03)
(k 9 27 0x27a34c4ad591d63dc4a54704b14a1a42886124a4f4a083f9121265a83595222e3e88b9a25d8454950d31d640c5c8c726e9e95e22e2ec9b1630b65383189512640c5c93e10327cbf03649f4ec9e84ec7924c46c9b2ea17e8188d90d0da5d4418810fe2444d96f28e4f49509331c20c3587b26e5ecc595b2e65ac8792718a51cf7103494c909d93e45c4889913624c5c9c614e2064f93715e518819250698535452947b28e1a66892b2c60eb31c5287b95f40c4b8a318b2ec689261d63b89b8eb27c25ca707b2fcbd09285b17e4e4bb1433ada11295452f0b38d929e514bd11212e7b87594615e1d8b90e61a6818b3a361264a53b0d31432fcb18b51721a6518950e66288b095861126364bd2060ecb391b146144389512f25549b0c927c7190e0f2314939152a255ca498329a16d5b0c750c5f895a06464a30bf2d44a462ad645c11231d1516a244698a50d3314315250c55444d9494bc18a51ace18a9d8498c50f24548c90322e31caf0489121426291928a2e44d84096a4ec8190e1025048a891332276c789b0af40ca4a7a25626c28c949424642d53d27640c92850aaa2c2a484a4bd206234399492de4dca087127a245592ce4345285e8b0a5a628d11d4294a08c52a20f2204a108d2e4234c901f8c7192294771ec2846107514a238958a324c28c5096a2b20b69793634c4583b9060b92053d02d8a550c4189b59c1e4af2ec14abc88125e2fc488990a558c5c8c517a28a958a1a1a25e8b8178eb18a4348792524e4e58f09114534c5fa0617e648a3a760a52045e8b92929e94e13d22a759172c61ec4d88b94e2d49d927116142314bb38cc3)))))
(br 61
(br 129
(k 9 27 0x30c3442b216c7730c49a5e1769d85d95226c31c990a897631ca789b0c34f4ab0ab1267b8408c3272264a185d0c324ca709daa64bcd918a2ec9d8ee1e46c8911525dca79c312626ccd95f51c3ac9389b0f72ac7f05598e418178b4a768d8534bd0922b64b97d116544669790e24843b9a604b2f45294327622c4c873236224518a719a3ac87055a1a4f8e30f715631c228991725442f4d319a236688a10e24844f95e0f750431d2d0c55649c8315474bc4bc909b214aa8897a4a1564386d0831c6668618ab1764e4928d918a2725e8aa1514ed1b0c31272764bc4090d2ecba86d25a33429c5487231c9532428c638e317a2765383592622c51d5b03f9268d8509a61424344f97610e418264ad98a938ac8a12a29286c9921592ec6891527a2645c98118a5599e0ab22ab58909021064982bd3b12e49c538cd3dc5acd10f73243251b0c91862764999e276a18648c538ce106c97617a9e80f99a1dcbe8d112619a5c9472ae1763f89d95214e3988713617a21c668a31926782ed4730c4f52515628e2ac618a1aa24f52f048976494af05e8cd2ec61a2a28659c2ec504af56c29d572be286908ab46ce7)
(br 141
(k 8 24 0x30a50c3029daa69e95f13d56c2ad510bf4542ecd90bd43454c59cad91514e5e8af0c728c930949266985e93b524544cd16b48428c8a8570e24dcaf89b0e622c4b8c92423345d88717ec789e87515250c3ad672722849d85f9564844597d14e335170a738c28c24c4d9a654c9388719a2fab995717e4ec9293719227a558699c6678538bf1724e42fccd176529751464546888b2ce33473132176548ad92e25245c7088367c2ec7717a21c38c9b0c91c66785c83f97eab89e8e32d21766c90f11655d3b0810bb294ab09325214aa097d2d63249d8ab26e579ce1224544b85e95243c9295119a1062ec770a919a528a89252842ece31530e319259c9c8bb5cc9e941153146499570d333c5f9274a42da5bcb395750c398bf39cdb)
(br 117
(k 8 21 0x1025599222c4b90f09345caf8518af0e622c8b94a2fc50ca71c631c5d92d0ab0a329c55a8e0fc4395e4942ad3d0af4dc638a19c624c4949c8ee28ac785788729255c53a2e6185295327c5f46496718a43ca198f12627ce11490bd6744f8bf2425448b8e11922ac51d2d4bc4bc5f97312645c6990d1c66c86494534a5a420cbf1692ec67d5f19f5cc15e5d9864b44bd3913d51c2a662ace17aba8a28bf3641cc498d190614cf706497631c4b8d938d3b0a0a1a3442f462a522529684095225a25d4504fa8697859d430ec204c91472e62b90f0e645cdb2944b85d92225e8a92913627c4586196722a57824c774842eca90a914a6386197e1765cc30d4717b50c4999228e24c2e9a60a60a6698bf27618cf70628c331e515292824f451d732ae2fca492f36c17a285291022fcd90611221fc4b89b12634c6391538c34c4d8629562bc908bb0c638d1711518e4bc5595304330c4b8530c63dc498e33856b)
(k 9 36 0x28c24ea18e322e4bcaf87329c5287f0e32a66389f0c731431c770c324c5e96b1433023149695212d14a22c5494e3145195f22a45c9796b1222f449ae625a5f85cce317a678454629b626cad8b917e22c9b95f22e4b8204668db11528c0ee5198a19e548690b78ee1723f9260993149754c0e61b64b9424f44986950c2f4a28932942f46798e0fe87836cc54b45bca390f13645c6797e28e719a61472f44996f21e3348b88b17e2844f8a7364af92f29c6d8a311613c488471521fc36cbd12753cc782d9772beb996b12725e4b83197e1dc2953716f29e514db9ab26e57c5f8e351c4b50f14345c36c3f9a60939b69693e16f36c93029d4330caf8db22e2fc698932923992519e364bb09e90f0fe2e427af657cba887a7224c1765148a93738c4a89309ead86d97a176458a1b5667c4a49688922a5d44c8430da24c458d924a45c3fade186b58771290965049291725e2e43992e21c6789b17e03a549ce09228e04909c8787526e0fc3989310e14a7388b22e1c23293d14954c1956b50cba839a2a10f69cc7232618869724944f89b2bc14243d8f3021cc9b8831323344f8e314e1b664869ab605097a4dc708cd19238d535acce8d90a731c4589b25a2fc578bb3dc2ee51c73a8628e39c6194628ead8bba9e1b68793718e28e5791709726c2bc930975ac678d91eeab8398cf1ee1a6938e115231c578e725e55cab066852a52142929751c6514c318a10238671941112314558bd49c24c529162444f86899e2a43245ed3d0c719a3623b95b3025a4c3151434344af272494a489eb0a1865cc5e95f59c51d170cd2be2acb393e1255a443d5139c1862453d2cea28435272fc498cf2ec31c29c5b2ea2ac5486d2be54c5790f2ae514458bd3dc25e648649ee4b8224cd8bf116638ab1292bc628f728a2f44890f13e25c549c21422fc4f88712e54c4c8c711617a878cf1265d47b9573653b))))
(br 81
(br 109
(k 8 28 0xfe699064a4c983b18614c8aaa610d58cbd0bd55c1fc470e60fe5584e4d316c4bc9715727c4bc7712922a9384092f366254c3a5a2ae604aaa7a2722f4b496d2aa4f48c89729a5244a54f43c18a498b1a5a718a98c525e1cc9699e1412f4ba92f29218caa9252522a6a897b24255c9392d3dc1a2a68ab27a4a4e712d28e12e4b458c4f8a73064e4969cea18b18c624c5e893a520ea7b8c319e1cc5590f2ec2a69c84954728627d2931e286ab92d0e67584a5730a61763b99108161c4956928230e5cc3f9722b24a840a5a0c9b3a62c5da8e55cab0bd4f42044aaaa1764f4734ac43c25259ca8a7260c4a96330e5dd7312e1dc909551734acb48a8a825241dce30bd12a2d53d0bd2a69388a8bd142524a6897252ab821c530e310e23b1e17a0965d8d139d1b)
(br 115
(k 7 23 0x176cd8a19670cf4f456ccd13d55c4f4bf25227a928fe38c4d9830ee2a44883b9762fd370a117231866ccd17e16a498b92bc24c9546c46c2ecbf2aca795928e4bc2eca385d97226c24d0d15645438c5d99e1725f8aa9672be2aea889e97d56d1b40c40c258ab9564a4ad87195e4dcb188b5ec19a9693924a2e44993d43c6348d88da7a2368a9292f4316558a721e4dc50c57a1a4a4c3)
(k 9 29 0x5c903584751761722489524a26c2e4ab21e22a29cb389334434c95b2256c439871ee55c8784f0d620caf897256759631362e4a184b4930632ac9392f24a4346887589b156614419271029494d34c4550314e1763425598e5083a85c8d351c4d8bb29a10e55855892a083a8d91a24dc40cb927c2fcb18ab95621c58cd321e25e9394a2b222a4f4ab98e0c64f85d9261762d8ab8a8a1ea38909672fc51caf12f31e39ea384b26e5cc4faa60d15647705ca8e5fcc789f21c314ab0c522c1d49b0bd2b2524176ac94251ccd8871532bc2c6af95711a61ccd86325e21c5e94e2fc56cc394128651d2d07317e58c5d92649d2b03a8629152ac31a8e29cc398f25657c4f8870a10ee398909871794f53715712121a6289e17a1dc5397609551c9ea1e22a4a4399872be498c38b3a5a21d2f3ac5e45cd392ce56cab94115722aa382acc52bc31c97a4225ea68ab97e18a2d863a4e21c16c0f8931d64ac5d94e819860a09292ae5a49314e58c95855a7aa994d1b24949b8bb46c71846ca50c724c97852a561425481fc932ac4ac34ca156446c5099a236ab85aa8e1265f9670ab09110e6989f31451c24d2b1566182949338c1262955b28e4bd2d04c9571fc4595b2c254c8d84c98e2fc53c83256096488cd11a09e6185593e28e718a70c518670c5d8b52823442aca517e46d270bf1563988d90e8185d9371360929591b1412943a8910a714a6388a8a524c51d672f4cf0cf1265245e86798a254aa8818c61d440cf709e1fc4388d8ab2d45f44a4c53ac538cd08112b3ac63cc719e43cc30a7126a184993e0eb63ca4a5e2365f821e8d8ab1322fc932bc33c54c9338c2ac29c62a0618a0a12ad151291d4929553ac2acb515750c2785f9524340ee6199a17a524868952aa5d4b49250ea334a18c34dc30d0f0b533cb185a8a731e5248790319a33ce351ce1)))
(br 56
(br 115
(k 8 23 0x28a2844a85d9562a4438d913e25c126106528a92421d4b19370c629a469761422a4cf0af55c2fcab1a20412ec27897192334579722e65aa3614a43c8d8a916a25c3f8d913221c4f95750c2e45085d99e2645485d95619a365471a21528a85d8cf1563446c96a2a22e4c90cf1162789f8d921c3249713b27c13f61cbb0e64f4c311b1922e49d8509565785490d1722bc8d8871321cd4340c284a188d1a22e49e8b50bb2a4a389f13630c438770731fcab89ca2a6d8b51fca50c627c4d8204b508ca28652ec8a864922484458649b221a4689b88b30c6889910e24c2646884c90e5a43492922a6649e9211223643348d13e38e618930752e4a095e2424f46d95633ce3)
(br 108
(k 4 10 0x2d4908cd17238c4889718a264688af)
(br 109
(k 8 23 0xab2a624cf721e3acaa875976b99631124f433d5716127254490845a825549298a18a13e5c9472324f49789a2a612229e509563349e8b51a449c97a1a1395cd4313f2860bb60c4e4cf5cc9e855aae12654a361573145c8631862ec2989ea8e46497b1e1392845a92738c5f85a8f707312638c34871875aa258c772ec5448b0c52e427d470c521c184439522a624cb196728655443ca54f425c4f9510ea5549e88720c1065d9861c66883b8973341b44f8b51c620c6699e2362acbf4ec14a508229520949d81e98aa98c52865cc2789b17e30ceb12b25ec785490f3dc45852a8209f24c65061a4aab8529a61d40f5550224252a43a8b916c1256049d9423ac3499111626c7b8c50d34e4d8941242224ab8d11544946d4a4126315574541dc8a95529e4ac9f90f1a62a42e4f728e13e9489b10e0a953ca69572ad2d)
(k 9 34 0x9b8b58bb2ac4dcbf1721428d8636349587597d40c4f14a4ac3198936227c509692062449c97d2b213920646c9598a5f44093d6d4a0b7a32a948831362c218459c21c3d3140f491141754584a1062a822e44097e0a93152d12d12d315296143ad5534a122a886d057c8d98a2ac5097910626c40861081544279764a45513d13d254559c631a2540af634eb0aa2fc5d90309338cc50f7554545a50da4b85789534427a344ab21a2e48d85faaaba8818eb0f238c4888d0fa6144086310626c6884b89f23659c7193d2ed2519a0e32d4306938959591211a22e5031dc314c90508951dc929c6256499432ec27e8185db0e63cb993712613d2f121102264d308b4a44fc279290b69d8458b521c1dd750bb21e21ec096f27e13cb989913640c5a88359c0c44ec9098a50c2689b4f42063b8b5077314cd05a8eb315570bb0c1a42254564929a27193d0a14a417489126252398688a21221cc948ab5044c8c90a10932546d07908e328c18952a645c5a93b1262644888908b3350d2bc316528629562d44d89f1725f9864542c624c6185a9069d8590da61cb78870fe54c25e498bb34c54c50a4e1266885fa3628e9085088d33424c3b8f721aab8324a1236514488bf24e3dc9b05c9a6718508a91222ec938484692fa5642ad455e42e47d282256c585aace1473dc2d53b434126698a90d621c5453b16143424d691329785d8933242e4cd0d338c4f4908a09ee334698e62fa1769e84997e3251b40ccf))))
(k 9 28 0xaf136818c525a3dc8792b25218e9792645c24c7b85320657c9b8bf25e21ca19d620641821ceb22e43c928c514220c53a8e22e12625cc292516a508c519d5046c89134c2ac4a4b094e17a18eac9812aa20631ccd0792fd15116073284358752bc14239929104454611151154bca888b0b52fc66b6225e29591040aaa9e8539220bd454aaa8214724a53a1a286b383995914a244948b919a29ca8848a1a21a5f87917a6285a83b9430e645ca399a4ec43d670b62e416ca388113643ca70af2445588a84099a494629495641425790e2b222a4a9d6719860b62bc718a722e17a7587f25e2ac4b8a91ee36416c16cc32fc9f0c50c50a54f4978c217e548950f21442f43e9225544089499a12aa8819a50ac2928929b21b4c90c72d24b4d31811b46185e98a5088b21a59c2853b0d338c8d93d17e0a728430ca53343148d92b2d254c5a53b2da1b4ca93d24a525910a5244184629521426c8509952fa4ac1d9992362fc548ab2da4b49e88aa925a82446b18a4a42c90d0fa3642459127a2885e89ca0655c8d92b2765345a94927a454288c92522a5b10b52b246c524d30c22446c8c95442a46985498a364638638c24354133c3644ec5794e30c325291722865a88b0668a52bc48941172324e312f1222fc618d91366787192e27a5588d9527386785f98e4f430cc521e51c4b85a85498e30c7385a956324a695140c2848a86194ea188a9032362ac9d95e0cf40c3988126e1e4668970c621c4f8bf15e7b8978c317e2a4a68c914e758334b51274545389b92551c39c66a7a27cc28f70fa45c678619921927584a98a1ee3acab38ce1))))))),
(br 146
(br 112
(k 9 25 0x17633cdb26e5bca384f095976518a78ee112669750994f42259917e1424cca28b315a2fc669ee1426643e8990a11ecc50c538c3dca70974bc1c8978f70a92664c89f0692242d53907b25c3dcfb0f712f2ec5392b11651c8694d3ac2d4998fb0813dc4499a19a09e9f9330bf3ac4cd81272368978b19324e45993323625c4498e1f618a8d8f72ea22caf4ec2847b84f43c22c6185084f9522b4aa8fb0c543cbb16a21c558b30c53dc4a4cd13d38c1ecc747c29c948c28cc96a324bb16638ce70a7166116628629f64e4aa82d99a59c3ecdb2521168f89f0b526c3350f0ab13663844a5e1b63ac6292e1b62a4a107710f29ca30c739c2a4174c514236c9c95516a5786393b12b2ac7d8b323e7baae2a64347b84d97651426861087156128ad0ad1b45784d93e13d2ec970a111429ca9031d4527a584a889f1ce46c2512e1ee3691226637ab094510220c4f897142156a88b30559ee5191f14e948584308da1a825ca2912284538a3314bd)
(br 104
(k 8 20 0x25651451d571554dc878aaa6619aa693927e21e5158518527e4dc9c9451562f450a364ec2844088d11b1dc5e88d9ce6143350b2766d812845192634a91592a251c2e273a664ec9f94513321651c25cbb2a26d887186b385e8e71b22aa3993719e2acbf1191764ec578a69b29e84d92b06730d2f0a31764a4324af10b38c2ed2f1294ec17a2bd1b4e42b55503d02328c2ed2f2841122845a94617a5d8e336430c8792f0bb36c71a8aa198e28c5095f2e64e45d9630db4cc4b8e31862a264838d712de5286d9561334f53b05da1636cbd0449b62ecaf0974bc4a4af8ad14a2bc4b88727622c5d99d3351f)
(br 80
(k 8 20 0x1022ea4cc958c328c6796f08159c6285bcc71027b87b8af36c6143dc9d98e9c86b9451565bc7b94e1b62d4365850ce2bc3d86105a902519761ae5647b8ac94d27621d450d208a6d8c318a3c8266648a71861766d87b204ab9910c21652f03a9293dc9c8a534a2eca28cf10e638bb25e264d086d2721e4b791f1632667b9751841eeba9461765383a91210225663844a6e46c9d846d511eec48a8a8a2a23dd6f2d42341125d8972721e98a5e82d4c50db3dc28ccf23e2cc578c91861ee3d8a71b21120f25e89d8a351c999c51611ec8f81dc5b29c7b9761ee2f46491b1764d83ed595bd0d145179184648bd0ee29cac929081224a9)
(k 9 27 0xbd314c706d334aa81ad0b18e5486da522764e5530db2cc3a8264c70e6464879551667b8548c519ab982f4eb54419a858a735c0c54ecb98971465e9512ec1569d8bd1164fcb986396646c2a4db1461f45d99e09997a4489b19a35c4189711a17a5d8c506a28c228439321d4af05e9123351f099a7633ca919a43c3a8a31ee1e5711760a91dc890bf19a1dd8510b47c152b087d0ea234ac92921e28c3c91f36c0312647730c2a646d575442a44a51f1b41b65488d18a1b43c8f60cd09f2a53b15a5447b8a30cd47c3d8bb0ea2d854b320ae11a31473132578e213250c176b88ad1c4a28c716a738314af2163dc5691f17e33c33c6101126287d4ac278e231c53a76114e30668e3224ab8c51ee35e0eeab99e1342d8448cd47c759990db2bc33cd708930c54a1a0c0a3e2ac8d92b09e3ac5f8a92c2528a707709918129409a3993b10e8f8972242246912b2fc6b8a742c0f223e5bccd21aab9a51562fc4baa223e3a88f89938c5cc8f9ee0c323e528d709d9125a8cd1365d83487719a2a4ad04f46d8e62eca295925e2b45f8f71660c4a5004285912584b51766249713623420c5d94e16a5187904d27a2b41488d0da5497a0ea0e621ca916c266448d39511668582251f0cd42d710f621a5388da7619aaa8e3252514e72042662645e8c318e434a8ac2674b993912e19a31cd087d27e6784ec8d2ec434551611762cca198f2e621c459d638c2051f1ce1525784f561314189920a3051b024483e92e27c4589b25e2fc6b8a29762cc2d4a8af23341d49907b19a3884dca1a9a5f43d8bf2aa30ad393b28a4a45a4bd42c14c5f8f714e1a4558bb38c2a25a9454648119e104c88c51922b4d9))))
(br 141
(br 158
(k 9 31 0x4982d49312a66863b261ce3b9390b52ec2558509523455d15059554584c509d99a5c8710ad12a578669922ae2bc858db0e639c5f87512935cb31ae24c879730990f45692919e15a2558714e12ae08c298a62436d3b14d484cd0e70892426691a19a1cc9daaa12109c4a94a15a3145f8812de5582b4952c2454629b13124e4229552ec1264a8452aa12a8a8890cd15a408730812945d84091a688448c53ac14e3146b887254c960426439c712721c24995515a35c5395227225d4508b8cf24c528c39ce1ce8a8fb166152aa866aa214ac09290eb504334d70449523343a9c22bc6489a1c23342d4cf1d61560b18d68592645c9989b0c73ec6d86b8bf112758229921f65054307118e59aae19a0e6216638c907722d571b635c718c512e6446109519e5d82ecc918e2fc1ac2ec830e62ae5a99129e5a49b84aa82858ab1c6152334db0c9112334718b208e24c5396610b584990a7a422cccf09516a7084c8c918e62a762c29c8638cd1f61c26287195a554528709521c46495e1564842b4a90b5384b484494a282aa9290ea29a2aaab9321128a8c4a8a4e463d9139c690e11760e726eb390f1462d4470e11ac94870b2232a4ed510596244544a9635045587085d92a33c4390b1023ac539ae1362bc35cb52645d4c906d167454a909b176688ba8e70eb346b98649ae28656a8a2c22d42554129a39cc88ad08926453989192175224519891ce3244c8a729a4bc471a2146a781ac93384948a099e7d84dd151ae29c4097202a545584a09752241a8991a2176538cf2942e4528e11325043a85531425c569665e8605571575e4a79d10b54bc204692a65a45f55112f2cc2f4d70b32b4c8868a521022ec2ed2151410268a2a3244c82d489504112535412526242ea528b22e4388a69a2644879792a21cea28c950c29a529152d62b45a92110e54ca7aaa314d9)
(br 134
(k 8 24 0x19e17a2765d939172a894f2d4629392ce55cb498521e1b56f0a116ac889097e17aba8909171b6758508e728c38caf18e2a45842d4ab99e39c5399a1214eca29b21b22a29daaa16a364b389528655462839a8a9b92f18d0a131445c8901d33c539572de2fc66862b022a433c535615045d4b91920d2bc84c98117a6c85e85d92aa886793b26e2bca19732ce5ac4aa42095325550a115e53c348aa8ee332718c517e29cdb15128a08a28abcac2264b78bca9a12a3e8a938533)
(br 155
(k 8 25 0x1ce708e64e4b49610cd2bc334c537615ecf9ce1dc688c517658470866a725a4a315621c454ab97e1ce318629672f467cb30a1abe5087d98f2f239c5d9632ae22c558b30ee1cd450a1ace9d84095503895ab88a1342344d91550344bb1b29996707b5cc598e13344cda528aa685094d1c258c605610ee0bb1ed3b15e53c9594138c4545855733c35c364668bf5c4b493912a324d08e113b58439c9d87b5e435ccf09561c558a18ab9970d9704559630e2a08ab9431b2ce8d13522bebc8af8c71b221d5506ca826785e9728a82553351412ed38b8aae2ae398d71552cea18b515622a2f455b3a2ae38d4f14d0a35c45f8ab34450da10d112abc8a0ad25141dcaaac285aea1b2224ab8c516f38c32561073912b88ab0e74ec5856914f684bc855d6133c33d451792d270a422c61211a26ca8a33d2f)
(br 115
(k 7 23 0x266498aa86354130a4fc484b51aeb78c728a3ec878a30db2a2b3871a72276ab95f58d212bc555711c62aa5f8579b6163554d09736445ccc8b3a2de9c89c89662c8786c94d4fc224d72a2514b3a660ea18e1d5214a543044a421b25d8e327e59c36cbd0ee2aca51334544d92f)
(br 149
(k 7 17 0xa0abe5dc8b8ceac653c5459315138cab8c7a8a326978c2aa62ea5185792f5842f4a8a861b65c4584e114133c28270b3a364554cb98f45c36cd728a08a0bc5bd611922ec6297a9985152f35a28c669752fa5bcaf9432ae3649f88baaa266c0a2a1b6242628cf13231c549810c53246689094a2aa294389b22fc514bd1574bc364b78cd15e604c7b22322514be9431f655463ccd45529)
(k 9 29 0x8b9710bd6455f13359c718db0aba82858b1b122bebb85557154457c8ba9a29a55485a7e0ad45553039aae2bcc28d728a324334d917a28ab38224bd36c7d8c54a40da55c8bae63ec638e322a42c1c4a326643caf8d9284614d09a52e6644508e335e5147d96708b92a5e55f31222ea6857aa65dcc3aea334458bb5bc998c733e25ccd96127e2aa6155716f5dc878fb2e62bcb38b0abe29a69c579752c26489992938455579117192685450b7b3a5e4b8aa21c64a4db48455c5c5611215446d9752a65ccd28c2b3664c4a46cace1b6bc8948e32ce54cd299b14e42cbcaee2e6a28b88db5542e294abe2ce8ba76a192f28a554b094d0bd5c43a8891ae68c5ca665dcb796b33a31e2e4ce92115654cdb27e12119a2f4c517e0bd224a50c515529052a525544849498a65cbaa821c236c5042795e7185a85e9765383156f28a8b836cbd18a17a5a93f17e31c9099e3128586745053917e5ea2a17a2e62ed332a2266628cf19a2d28aa5e14355420d330a7266b999b31e45c678a8a5e1734ccfb13f28687863ad22fa66d6f0b088918a2fc6da5233c5ea82266554b097d282c2aae179544c288aae225e68897a9a2a25188b99a22a9f96f2421175cd430b343c544c51772c65a4518c5ae25d4c489917e54ccd9732be5ac62aaa175644448aa99a6243359d28a3144c8bf22aa09b20893346d8a19212ecb492f17e2aa6c824ccd264254c70953242acb919e0ab3642ecdb19e64caf89715e31c5f94a1b62aa28494a1633ca90cf0bb2546c8ab1411d4598bf2f41d72ec772a6364aa8e319e55cb515112914e324b0a42554254691672641ed390db2f457d2f1575f4c54ed4f))))))
(br 161
(br 133
(br 99
(k 8 20 0x2648b08b0a53ec3345052112606c970b94f40f62b4431761f49590228487a7638cc58298b926e3ec4086721e1b22d8ad0820d6178990d922c8714d08905e439462821124f49522a1265a8c91722b45289b916618644472cc4a447ca68d91741887505b4ec5a8438c34dc22c51a1e39cd119534eaaa524099a3644acbd27e08221d672762ce184691870bd5053d1675141b22643099a2a4439455c425a3648143c204abab22ae2f4a10f4a11d45d8c90a1104448a51522d44b54508943c9e85a8d219a568509661b229a42242224ac96716a2cc2646914d514b88a139c0f4518a92a62ec9d8931165c45a853344731573021769684baea25aa0850a42564eb)
(k 9 31 0x3c9b2509f64b4568892b21649b91517e55c438992e24f44dc8a8b797e75a5217e4a85db0e17a284968da0a655ca3121334116948a33444b421d3729e9f8498bb1d6484a92c62b2878b510f0a9a7a17ac0aae4ac9993f2c65bc4b44cae222eac86489e9529084b54147c3aca290f2426c85e941544564a101a4ad2246c8c9142112ac8aca8a555371551375645298927a324d114539c19a498a522a1463c8ac97628a9f8b39ce0da454ad0a314a35cb88a1242548871554f40f2449d6948e6181224a099d2aa27a388db3162769b89b97a112908591860955145d8992a62f4ad1173242b46d8a32aa5089f93d1324ccce8fb4ac43c5da9e17a4ecbf0951795548a93d2a2624ba99d29e28cd10bb14a2826c895aae2429f8d713d3ac4ccad2e22aa4b54516f3ec224a94a415712e4f4953344489688722e25d1511a22c35c4395209a6485d8db2b24f4b594f5142b48a8b31ae2a5810692944847d8a313221ca114f2f4146669215d43241ccbd1464f4509d6b09020bd1b22b5151320d4a693b24221c132298871262f4508d11f65bc7513735c6d8c311619a4850f0359522cca51211522a6534cd19236c61a7e19a629722424ec9f8db12a4f4cd8b893f4dcb192d12647c7386c8eb28c28cb91a230ce3))
(br 125
(k 8 20 0x1331152664998e4b4a286da5222c4b953126448499c21464cca707594e87849a1a13359c6884b2425646692d2a69b88a9632ae24c908cd25a544b98db14ebb92f1451b629d3b0953242566193d28a264284c7167384908309164bc4cccd0bd2e45a8459b615e6498a28a4a4e71771295bc9996713d1734a52f0c929e30c8a93928a58d5f0a166c4bd5319a0922585152f4343349ea1e2664acaf09714622c6692f22a54d3711517a4f46688b29e6389784497a54c3e9792aa20c5549532222c90a5a1934cc9493739cbb)
(br 135
(k 7 27 0x102a89ce53cce9813225c4a98bd2b25d8a912e28c5f84853b2ae5649f96b28e54ceb15e121544548a343421aa89454e41ce9e8a3272564c725a1420c7564e717a28c5792d18a4345fa661424e4968bd15a2fc30d334dc2b22ecc31c22f46295747c4eca89531d66c8758759b230cb3027a5d9211ecb19394ec538a318a55c24c538e72d63645a8c54cc5991f3344ccb9)
(k 9 37 0x57cb59a73565fca785dae666c4b98b15f3ad3327654c868b9133276638c0a7a3361332ec75ae620c94af625e2e5470bb5542ed41116096a529793322a50428e9797a39c45a6e17a30cb98b9a5e4b4738c527a2e44f53b58c58c29e998b0af625ea29532ec738eb36c5cc584baa5a25aa28b0abe5544a4e72821769e939302c38ca88d2a64f49d9ab2ea61c5c9152bc36c7585d8ad24d3f13b08b36d570c30e72525d93b13328aaa9571d65386752f2e654c9b8eb19a21c4c97517e4f4418a32ae22caa94136425d512de2424cc568a514e36cb894529e3649e9910d95042ecb530e5cc5f8871267182a22769095f2ec8118a28aa98b99b214e2be399553ac27aa9a8222a968978585472f655c811b2518978d922a9f86195e0bd2ae53c30cdb27e57c758a71b240a661b204f36cc51a211a648628ea6c4c486193219a708bd152176484a525e0bb554ad22a9489e8af84fd5f2ae264459261d45d95327651cc308b3ac3845b0eb3144b8ac94525a5e92f050976384a31b2638548af1265c86193d0b63246d9332c62ecac96b1b21324b8a7a762ee9f99b22e71a561b65bc969371c625e539661165ac16f514bb2729d8b78bb2be95895ab21869b82be61a5645ca38e726e3649dac61634ec9715f1594dcc297b25615ccf88ba8a544baa661592250d17217b2ec959510bb4cd2f12b18622c9e8d12a22e4949531375eca315f2e254c8b8af55c2766196608a88725c51ad62ea638731331ec2ec4b15962c6185d95e1454f53b12d4ace31732522e65d8e709f4cc8a9450675bc0929493f0da28c28d5720c2250d36d1f))))
(br 151
(br 117
(k 7 22 0x4ed3365cc597f0e22fcb389b0e1454498349125c49598f1322844cc94ad2544ba89326627c55d5f1ee192be8fb132a98afa8a1334f4b313730d61035a2a5e52d13d3642eca3971272534bc97f27e59cb58a32662565e93b674284c78c52c24e48a93312a5e46399d25a59d910db1c23247b8d94643ed21)
(k 9 26 0x1455ccbb18629ccf91925a6d95f18f2769c8870c630c3dc9dae6265531b225a4eccd11f1b62644a8bf10e464a787b19c51454cbb25c2c6a98c319a39c6cad617a2e63d85dac62e4399bb3460ec358a724c2a69da7e45427a28c7b91527e30cdb23e3644991929eab85093605b28c4b92922a294a293f242364b313b11f2324f4d90972944a9452721b28a8a90b30d9204548f61365842053d16127a534b19472b2b982847339c0d69eafa4b4948a28c51cea784b94f27c3152110d464bb08697646439c8114e1cec58b0b362be35886a7e11c5f9572a625cb596a0b61364b9ee0a52c224c53899272598c51ee3348a8d12e403e8f89c95355ccc853d731526745986b27e5e91514501d5cd6909b12a4552d08a8b65c84b88e12e73862826c4bae6a79151ce9482f4972fcdb4cc55c1ac618ac94d27e51cab96339c4d97d2321c25988a942276a788a94f584d184b55f2e4908afa1a9985b30e2acc708f97654ca68cf10e364558970c655c59a6e12e13d25c930ee51c8f8d71421ee6d8d916357cb4867193252639370f72aea98cd11f1b635c398b99ee334a309e8db1cc9b13f0ab3dc631911535a46d855afa4dc398630ce2fa9f8f745431c6b86336e694a293b27e47cc30b19732ee61c569b562c5657d352316af8c71515845cd3b1634dca38a89462c62b25595f53c3dd530934f45ecd7093276618639472a64f4afa3e5d86b9590d91f48f9754652b049a8a2ae27c908e70cd4ecac899af68683b15629c4cda313354c20551033af64ec335574f45c85e9452a663cb98e72761ed29157102958969294dc4ed1f0932a629c4f9572ee4845c9513264acd186361c598870ab252172a28519764b45c4a91c955c2ed212720ab2ece104ba66276a285ea5a55c811533242d45c99a7b829c295291614346689910ebd8b930cfb))
(br 156
(k 9 36 0x1b64a54f31e5fca89790c24b4b386d1722a4578948e6a98e72be2fc59d6b0db4fcab8ab11631c18a2f4a88e12325150f13622c548e318e7b9750b3a828f84ecdb14e2a45c88722e38c4a8af1530e65a8bf0db334ac871aea26c38c5d95655d730f728c4ecb315115743ca38c72b22f6b39a50a0a3eba8a330c51c282a386116638d171535644355717e384bc8ab1b55449f8a318e4a4eb012c71a2ea99514f41528c95f0bb53c458bf2ea1b4668b92ae31c5193d27eb18be91f29e8a82a68b9290bb38ceb17233c8f8cd4dc28a9e8e114227c9d8c5161254a099b2322e66683157336c5648316616a719290732e40af38c30cc75acc28c51ae1cca28688951c235c5797919a0e29b94d282544868cf2ec38cb316b2e4514a69674ec1cc548b5172254db47c55cbf29e0b9ab2384da9761d4d28389464a4868578a330a2544d92936c5c88f98a4ec5f8b30c53350f0e30b326c758db21e12a8c84a99a2bea28ba9527ba6613b3dc438eb15e36c5186d8ea2a418a6da1e192308504755d455cd109999e5a8a29561ee4a8638bb30c31d3d12939c2d4e10e727a8a82d4cf33e5148a89699a146ba93d1921865788a85739c33cab05727c0f26297221e2ece112d4a5370ab08733c7385592628c6d8b316f30c2de559855cc3152947cfb)
(br 166
(br 90
(k 9 24 0x891520fb674810fb1b259d3709b54ca793d2a24644f56342c54ccf2e621e17636c534ec364eb1862bc2ecd78fb2764f4209511d630c93137284464868af29e4fc9d8e71b27189e067b3224c4f1b27b8398db1ae104d093d1b23ec54a3e0d10e438d3729e4649093d3842bc5287d09710b31c579611364c8a30c338c868ab24218e7b8859ae36447c8599e1b275842d3d1463dc6697721a554909760a565c7393336c1ae9e92121a5149f83125a23e389522a270a82145344ba959266604225410b3a762083998e54c12e28c490aa2544d8691ae112254418931463ec3c8829e84083e9a21a8448f75841ae399321b63dcac8691461e46ca1a12a758a8847d512244a94227a2546393f2324dc7b9c2082114a92f447c24cfb0bca6e4f4db88bb022ac30c99ade62490a1613742c50a76266a78b79b62a64f49b99e23ea286195327a2ac678e10cd5d5191a70754dc7098b22e36c1caaa08927a53c6ba1633caa9372e619e36d332a44f47d9193ac18e7d8bd04f2acf70f715233c8fa1a23e1469b973266624a79552764848693d36557)
(br 82
(k 9 26 0x364585672b285897142664a097129e638a916f2ae2de5049d9a129e4f44b8b1b025450b5d428cdb0d92bc54cf70d915e36c598e345c4ed210b086cb0285a1e2aa12a5d46d8a942c448f711f4f4678bd4cc2845e9d6155334688a115e0c25c4891412f49489999e3acfb07b1b2484b8941152334bb21a2de216276ab8b8a66398eb1333ec42c318a31c6bb87d8558e65dc578eb4dc0f42f5332ec1d6ab85ca662c25d9211a26d89993722e9485c9612524dc9e8509b28788c8711570e34ccd10712ec9490d2c22ea9085da1e1293f0951463dc6d9330389eea786d96143c2eceb11f2aac08c08bb3ec2ed214b458c998d927643c224409762168f89088b45c7b86c9662422a4cf0a99026d99a0c23ac6c863a423dc8f8254615046053d0518b312e47cc726e1e4cd0611c4868450cd08a3ec509022ab0a0d130a4fd87044ab236c68b3a21e8f8f72ce1372045d8cf0d138c6cae20f71ec5082ac7b332c08e219a34885a421a15c519129276a882a82a89e868578558f60f6348bd2ce47c8c9514f5a51590308e32ce6d9761727b89ba82464618409162822f4d90a10c42c8b0b321b63dcc98390f655c8795906213c5088b12e4a85e4b3976a8850a1a0812d24494f12e0c486ae212a3886c9d61b26883895248545)
(br 74
(k 9 27 0x54c1a2a88688545793359515e2a51f0cd2a25182f4f76d4d48718f753c1c257c96a3e664c48eb35245c858a129e544a0ace26eac8c6a4226e564508db2425441a29ba163344dd2d584089125450c228c548cd46453c31c0fc811c2449170409127b844a3225a4dcab1663ac0fce30518972050f0f72ce9084dda11a214654d7912d26ea78b30bd282c68859374cc31d2111f2ac758509c619a8c8c20bd1ae5d95714639c458eb15e1e4968e31422a47081c8ba6d815a638bb1a215c718c21c4256142246381e4cd2045586695a2f4094584cd344345191c63a8668a08668bb2046b86689218e2344983c9027d8db1d6c090b38a664da838561242204248eb1a4614568eb154264549560aa5e8e34f443c7d86893d42c5e4e115e1573351f1d60490721d45799a7b8a914238c072bc9211523dc64a5aaa8249791421d4aa8c943425a4d99a1f4d13424f45e863a82484a898112e2a47b8a10c726e7081f50b2ac55442cd10c6438d703d91628c27d55232514509860c32666395e1568b8688a115e6d8284c71ee7182cd811815443a92d3ac1ee5e8c943575)
(k 8 30 0x10e6c8fb15654c9d88b0ab9422f4c717218e568e3039af64cceb0b9054114350fb434384448d91727b82e4f71a34a49ba9e29e28245cd90d94ed210ad4642ae508859b2505551792a25c4708891161c65e4ad155484d2aea14123490b0217a0611e4ad0bb121154710f7604ac8891c23441a84a2bc5649095229e4348c8e107d2a4aa89b1163dcba8891722bcdb13328c1026c99a4f44c8b08810a131c6893d12d2e42c25c8c71ce2bc618db14647ccd0cd0e238c868b91426042485523425aab93225a364ac8fb1b6155990b9132a0855847cc70cca6e6c8b8a5a4f4a3a16484868a110d4ec344339f60c2578719b621a18657a2e1b2284eb5d41d66c89e98e434bd1550d2484264c71a2434408bd0fb2ac2b4e30710fa26c4392115638c6887a11a6d85e9d62aa5091925c5043657127e4f4909291c62e4364bab0e54418cab0d222e8c9613dc28431cad1d638c518db1ee4f41e8fb102154869992ec75))))
(br 133
(br 201
(k 8 26 0x6b3144d8c5264458971613347118e0e23a9a12a2093454ad13718a31c8c91f1ce25c3a9120da2a86295618a3344ecc72d639c6b951254454639710ea47ce29852f42662aa639172a24a56112e47c738bd09db0a399a12944f438a8a13b31c2c8bd1b63dc3894512412a6285ea8a648515712d41154dd6112b5649e95123e05c4955843e897265550a951427a4a992166455a11611ce555810ad28a1a84a8aa2a65642a98d252754e29b134230cda9511565145994a22a4f4a89452d48104c8aaa524ec8117a104ca87107d28c4b8ab30a3148f91928a5c8081335714dca98c71722ac8c8ad17a3dca29b226e1814dd852a251456895aaa47ca104f5614ac9d8d7146254c2971152364e28c295a2d49f98915651428a9493b27e5e4b589b2c630d9d13d2cc8b9671ce9085552b21e4b49b8b3895b3a5fcc297937647ca9ae267c59c6d8fb5845592123222e9e8ceab22764f44d96311f4fc5592b624d1)
(k 9 26 0x26ebd97127e126564b78fb4ac4ac8b27626e5649e84f0b628c45a1e45c2f621e314a289526ea78db09d9529e91f136465b313728c4ec9f316598f713b0a91129e947136758668a126e39c548d92e24848792b6ac1594dc9e9216cca78d917a62c499511371168f90f1374aca394522eb582cc6c8a912a125b322a3dccd98b2562d4558a320c4f44b4ac991ac204359b22c24a94516a1611ad7105b3ec33c5ea32132648b09691b25c895aa21463026c8e217a4b45a92b232025a2a35932174a28951f6548c296128e5081ac7347c1b29b93e27a5686d9ae17f4f49ba7634447c969412a245c959470974ec28cd113b4fc126c39ee2c2878bd9f626e4f4c506926e4a8d73345e45a52b5bd5309e91f1674ecc592d27e51cc70638c917aa29522d2a98a298a18e25c548bd1a233c24c2d132126a991713662c7b96a3ec25c399060692a49512b36e3dcdb0973641ccc30b089da56498832a64b48c98b34e1067d89693d3442e5510c551c8f94f18733cac84087d98eb8895a2e66827a9592e5547d9474543342aa959322f2674c5a8e33c4f9892e253c5854128d630d90cd25cb59591b6152cd8950d93dc66c5e9463ac5a83598e51c585190955045840d2638d766c8ca7a23235c12ecd8a65c84fd2b4b453c8a95915a2949d863a7a2545a9ce2ce62c508d12e235cca92d30a5fd530b198e4aca795911518aa0840afa5445a84a91516a53cb49854f4504b912b54c6b9f62e21463345c93219e5646489f0ce30c628b50ea389290d235c132668b911a67c265672eace8679a22aa5683b95358418e4c92a099254949d62c22653d0c52822049705193d504969612de5e8a14dd33))
(br 125
(k 8 24 0x33c18e9eb9254459c950af92a505531411026b886b3a19ea7a6631e53d151212e4bb8639ce266968c30f727a5046791515531d471475ec5594521a324544c5152294538cf041224555a328eb08ad1a218e25c4989514e9e8d1a8a021a7a7bac60e720c4f4b32ac2ccb90b4a6655464d5127a166638ab53c1e45294519a134b48d12e2a98c34ec60463868a8a142998619152045dd9d2aa2e51f13d0d10d12048314238431c6717222c3dc931ae376578648e20c758c4ba42126b984b9b651c454c30813ac58c9091f19a4b4c589e98e518584a30f754c6789715ec78a8a9e2c217226d531ae674a38eb29e63d334ac15e15eb899d29e35c7583d8d69997b15330c26d6315618e5990f11639c224d594613333d2113d4ed37)
(k 9 26 0x1865c4868cf1525148c8971b231d3b27e13731c4f8d730a19c2d89721a8f8619465cc30d8b1ee2d645c9b13d5ec3148b29e2ac2c66386396a1524a863992544688639b25cc388498c525c6b8dd92d2e21c4689752b22844195e0e69b84a4a912e2bd2118b2fc4f4b08a131615ea38ba9ae4b4a794619a2bc9d82bd3717e2e2a893b1ae47c9eb962542a6139461463149d94712a2046b91f17ed789489313c5646728a2e409c6483591228a5098e23e4a48aa7e23e8c85a899aa64dc4f4c713d4fc4dd9711551c58d1f27618a94b0229cc32d4a298b15220c3e91f26e2fcba86b1ee23e3dd7314e3643151719e1525185cc62956b788f99a23e4b862aaa26c8b4ac0e63dd3325261c4cc8b95514e3629e8d89eeb99211ce2829693b28a2764b93f0731865e4a88a91463dc9091525a5149f955674b1899a9e146334aa93317e2aa4b87b9295cc2249dad212e1ae558948b65784ba8a1562bc2d88d0cd1c4618bf2e52b11618a434614a29ee8785193b2521ee908d72aa59c9e8cd1865e48691f166c49b615320430c514c945c54d3f16915ca389e95631463836533434508a2a521423655513d1922524f4e11451c450951282b58a292918a2a4464ab12a2046399d1324b4518c218a9b85853d454514b985e8c91861854713336c9d85147912936d5307331e7089515f28c3253f0c931c5cc519534f43649488a8a94f5374aceb))))))))),
(br 97
(br 135
(br 93
(br 109
(k 8 32 0x235212dc299730f620c6288f91e27696a0e5c4b6841cb9a763845b8b521c73841a4a23e8c9311074f439d7f0e75245ad6f05762c12683862862abe439111735bc2f91924a9588c87b1260bcbf8e736623ca6a5e2563f84ac6b2bc17c9d8afa564749783b1064c49705ea5e415670c145c0c52be2dc9d17a47450a0e4648b8e714a1fc4f8af4fc276478b715127c2aaa8a22464529491ce2f57b13927a15cb397754c09d23c5790e5842b91725e2dd23)
(br 98
(k 4 10 0x872bc649aa23c6c8d0a0e2ce868bd25214e70925)
(br 104
(k 8 23 0x11a12e838d91114acb58e32765249688ea3e4dc4e8a10872bc92a3e4ec9795326e3ec5c88325623c23c388a34a44ac7f0fb2f4a48d91422b55112f11a9189b92311e1aa2752922211ca71070d527c27c1acaf13a2b91f11a13e4446495512e28c445591474bc9d88ea3e4f47106aab2a281c50723c2bc4e93b2be51c95aca12a54c9b8bd1726c82f4d929c13e50a1a0e22bd2350c2a26a9452ca324478b913a8c89792312f57d17091a4a2748889293f60c3283d23224ab29210ea26e97850a8a0bd29c519250ca1e47d84e9060464791918f47c28c890bd4341e92f354e1)
(k 9 31 0x54d1d08d1924742247f0e75142b4d52da465210d521a5848886516a39c50856a4a70844871a1a918495215242dc86a5226e11e71a2e0a5143354928a312e9091720e95823d431f64ac5a9652524f52f12511f3543288f1261c44b8a32ca3646489116a43a52bd91e5ac2b8470fe25c244870ca29c41d3b09754c324b72ce2428e9231c224249483840a3a4490511125a364828af38c23e304a710e1c44a444a0e6044b844926958235070f21d44889312e17c918a70822246090511123c718e128450ca391f3025344b8e31922d5710a71c62e54913b28a354839254344bc4351d46438d1708d22225c5b87f2325193e16e21a39d070e63044a41e50721a38c9f1213542424084722217ca320a4dc27c8709f1fc38caf15a3184452b1431074acc588f2f22bca3a5e4dc25697a6225e9688894660c4ad051a72ee57c9da7a20e38d1d11d464738578a708d23a5090514a089574a30a10e29b84f88e1451c63250714639c630570e248c9d0892b41c43f9513542749188891e4dc828d525a26e4fc97923262a38892dc3551f0e7465211210fe2b43052b232a48528a2a3a48c478810913542dcb513a13a908a68b2a3a608d94344dc23ce32224bc9885ba764ad17254234304305430aa1e48881d4ad0873543c8a3384a72620f66c89312214e28cfb11141c5a8a506a95e4a4398b514615c7d8c61aa2245296b25e4f41ed071464b8538790a318247c5392a1fc9f08311a3840bca7284bd))))
(br 75
(br 113
(k 7 19 0x26e8e9051a5244508bf192264344b914a2d42529093e17234470a920b8aae9291b1454a49b9662429883545c42cd7f445530abaa66484c8cb9aa2991b0fe63c338cb4ac22c598a51212a695965262116b59471c2628708a2a3a868294c51aa54c888e129a5cc86a2e2d649519)
(br 108
(k 8 25 0x738b718a27a8291d21a4a41fc688629961c44c90d2521432947b14318c50caa93d12a3249292b25227d070811324345c84f94a5b87a02c93e5296d1163440f46511f25454cbd0d152c8ba225289f1724c49488890726e59481256344a490d17a2a60f51d11d52c494992e2090a4a4ac6889323a5945287a9781e92932c1d45292b2dc0f4c509527a82aa203d45c24d5316e434448b94645345e8d12340b325440a220cb485252be242738d111a464a4917117294628658b314e32a2c8952923148b93d1428290d27424a9586330624ca39492be39c86840a3245c6296a254b291e284538bd0ce2649485e90e0cc648cb08e111294b296e16e2089287b1322dcbf16557c8b888ada2863884a85e9326280ae4a97d44432ca55544844f4bd1661c44995f11a13e5b84a916828295174655d)
(k 9 26 0x45cb70af3443883f9b62cc1fc8d29241412124aa1873a8a4f4af93151c2f5111212a69d846a2e2cc8294e0b71929e91d1c249883899146354498db13e22c658630e22dc9791211111a4e83f96e196648bd09d41c488890ba28d2b0690bd54c2794d26218c345111161c43f92b09d4144f8db12645c5710711d494284952c224a6d9550db2929d86d9662ce23c6a89d9b627690a1a10736cc90909c2494be8b714a41c3855d192434435534dc2422ccdb4ac355311310db5442fcbd16629d05095aca29c4790d45c284b295d2921d4475250db0fe828bd4f4c508f0958e25dc92895a8a46ca684987d8fe9783f8e718c5555709d21a988839530713ec888bd51c1fd375448b8508bf20e434c187f2a617e6d86d91e51c298fb0db1f64443f8bf1162e4408c948432d170b913a2fc3f9372ae5985c94a5b851c499f61212250720a2cc5288697e4688b83f9114849e90517e5384e8b712536c5184497a17a5386a88b234274c90db2d45f917384ab98328e5accc98141cb9851a424ac2993115e5c4418bf1f645c324b314e1fc3845088914e1fc8b90d32c1e4989212f4c54a424c9e92126e2764c49b92b2baa892f29a39c384738fe8c87093117a1a2648949ce2548893d1295b4544b304fa4a29d430b5a52869371712d64a429d371f64f449a3a28a4dcaf859a86a4892929192628a28c94ac8c850c8eb2e46c628b329a29abb845a2221a83824551286ae8a19734ac41ca71294dc294e74ed1f)))
(br 156
(k 9 26 0xbd0a31a246c2542d93125a8693751c9590514745c32cb310d2dca2827acd96e608a38951aa294a8923256af8689373840b64893e28e5943451721a544d30578e25e42d895a4a39c5445b8aaa0e5e4932e208b2dccb0871a20e26597e1a29b869a5a20e28441cb73165c49ba8e112344738fe20e7d8698a511a538538710b7544b313714e5e88e8a117a24c3f8a709339c5556d08e9464683097e4b4554d30af1b68b8539aa8689586d17a70a5222e8c82bd1d2364a45c8699aa2aa1c923c8d11b384384d511d4644acd324c4ec8e848a462e4bf0e7087244948888ba27c8688885fa3624a9493d10ea385e8cb1a22b459895474344439aa3f869a5a12b0bd46c948a121cc78b90b916c344c108d4345447093e13d16cd308d2cc4b51929c3541aa8e8fe2cc53a6e12322c4745d18251c9b9291d35745992b51436c5f91d222254958bd1073845ac9f0e155c4a53728623c738b32d51f12f0b71aa4a8b2891414ae9491a61aa5389591728e1fc5b9322e45a8829461665f84594215e45c598692d6868528a11462fc53a520a3414ae94717e4a4e10a51924bd070911a3384b793d0a741c2445393214e509311722cc6597a27a2624a4b32a23548f8e12ca434b592323c41c4886708720e5f88385a97e5b81f8b728c3f82849790d1224ed0724c11e9492b20a5c8489661665e9b662851c872e228a6a87527e2aea5a86688992ee1651aa2e692a3a554a2aa61a2ae868a465245249f95741454c9ba9a0fe29668a520ce2aa4f5514ac48c4c852d1d60cab9372ee51c5994929a4a4a2ada13f20e3896a0912b44f84b1f64443c9071552ca494c6895a5a534ac84fa0a5789597e4a44acb538425648caf31441c7081e8b3474bb9230e251ca69293041f6a38d518223c539072ee868628a745c15ea191717221ab593d464e3)
(br 57
(br 192
(k 9 22 0xa723e47491847a520fc43890b1e2522526286294e1a431a0e18a1e847ade14e2b9171211165948c87f1664f46d96e14e1b69487f17a2646483d166294e71969493724650c4a88f1c2252629492221c248c88a5626e8b8631662f4b516e839671a22b44a91910e45c2b8173160ec418b328629c9f1071232d48e90510e2328b93714e1fce30bd08914e8f8478db3143143d0cb1125b84a49696e5a88fa46444a69170bd41428c528b929a54c9f8b716650c5a9ce24245c5394b0fe718458b527c39c478b725229c79124474518bd2522945b9110fe112538b30b536c32d050a33446497e24218a958db1a248c23d1f17a2765f8478fe242568a193e1324a45a92518a9b9170499254f4a895529a50c3f96e698538204b322245c9924218a5f90d0b32f4254d10812e4474890aea7a1126895112a23a9b92308113d485291a92420953b1374140f49290509e5aca68bd0f6a594a04aaba69942035aba11e4a89317a5288d1121c4524990a716e2948b88d17253444a962fc508c224624260d5d20a2f48e8d121a4648b89b89f17a948d31114c45753b1425244910503f9b34f4ac89ea0a4eca518a166294c90954c45e86292512a48c738c920a32ca1117264495496f43c88693d23a27aa988f10e5242dc65a2e23a8c8c52d4d9)
(br 174
(k 9 31 0x52a0e29c1329488f27e4bc828b32dc9e8c90932de6d836d2947c1aa5387f11a1c44996f15a5345b867106918478a74442dd1711f1c2464a183b17a20a4593e2ae20a3388738c1fc28cc514e21c5b8ad16627c2b4e31b64bcbf12912a2ce6d862a1a4dc20d1711618a22c6d90e10e6886da3e14e47cbf17a14e4f89e95a698709230cb3145987f13e2f48f838d2329a4ec698e10c623cc196b0a74fca98bd22e8888f9b64bc1b697a0e06b27c9324429c4a4889431164651f0ce2cce70a9a4a0e22565b83597e3143185f8ae16e3f85190e24c36d070650ea514ad0bf5953d1213542048894e276708b3a4620e1a22cccb11e57c4395714221a708658b71665383591a196284708d53144bc70a5a16e49a524ac8b8a9a429e8cab8a4dc9892d28a494b592f111594ce97d2e248c3a8e115a2646ab6a13d2dc838b314e244709ce2a655c9196b21a4bc9690728a4ec9f099091aa269cc798359c1d4e72e2246628cb1af4a49695f26e8f84c85390e18cc18471233245290712b246828539c24dc29d1718a718524e32521ec869211ce2dc8b82451f36c495572be26e70a9a4649d0c51612525285f22229c2dc9919234447c6294245c5e85392a20c2348f97e2cc568e30991424447186925e2b4468e719c4a46a8751921ac4189511e2f45f8b316e29c870889164f89208babe5b8a691e15c45c9693213222cb310616627c4108c9027388708b234544738ca14e2dcc509d2fc45c8292a29a2cd491434341165ba46256838739a21065e80ae3f8832944a459921274838a19320572dc8b04aa564685f8b913ab68538598fe3296b0158fe688959a620a50c9e93129a1946708d13e4bc4c8e329a2549d93145c29cbd444d9)
(br 183
(k 9 25 0xc521a29a47cdb1064841b62d499292484871212b4598439c61b64ac8690716e4a4908cb2225f85988109520a698cb2524445b92129c5e847821cd329c6588b34438c5345396e8b84dca713221c318db16622e478cb12615c5b8fe14e24c5b8b539c11624c418991ac4ac871171172548f2922566d88b8be3441668285b9b648cbf1f629a8385294e14e70873870a560e75456735e3145990726e8f82b87f16e36c5994918c2650d24a5c8d52d632c5a88108e08e5286d96e18c708238b31041987906b15c2cc5f04c87f204a70b721a628688b721c41c5b8689965fa5225622e5387118a4dc839c64e821c9d0e21246987f0c659c4989587f0564c4e322e4bc5b93e14a2cc4c8bd17e32c34ca722e0552941e4a70c61165a8bf2dc1548d0b306b2dc15c9294d20e39c4794955c8b88d10e14a688598be24a5393a28614a5389511a21c478e31a24bc8b9490b718c38d4d27c2362044489d2224944ac99092434484c51720924f87a07a23c9b8cb344a489597a2364144687523a11e2dca5192314498bd2a227c551fcd9)
(k 9 30 0xb391255c6886b17a13c5991710522e29c868db2744dce10b52a6948630a313220c2768f9052a648c8f15729c2fcbd3144848688311e45ce304ea7a524279711c21a27186d98a25a8686317a32e8b91b2444ec8686726e54c9e92911f23c6887b10e2f4318b3a2e6986285389e3446988308736c7187108718c38d1715c2747196723a4448292f12945c314d31372fc4849490523a4bd3d0bf10e6d8bd1111c6598628bd10e5aaf630621a5395731e1968b8630db3145996e23243441d5325e55c5ccdb17a45c7192612147c489051b652431870a52286698a322e54c5b92f27c4ecbd86322e55ca99232ce4bca19ce4851116659c4c96b2e257c8e9192625348d8539ce2a68292325e14e8b93704f93b484af92314e46d970995242fd0d09524c5ec689172d67189091d47c2469690d2d42dc8b8929a22346294920aab85397a6c87192926e2523f85f90e31e4a4a70e3252224e104a91e46894af621a4dc9f95323a3246d93b1aa2cc9798a45c23c498a72dc1ce9496d286384b3886a464ec29cc503d15a2d4bb90e10e5f91925e17e9b888a2e286102868b318a36c4996e16e19629c50a5248cc783f29247c49a5612a27a8b8389a22fc6d86d92627a73aae2521fc8b88d0c64645b93e26210e29d233064349b8bf38c314948e30e32924f8e722e36d0527455c38829d5127a54d6707111c1f868868a3e4aca989317a36da70c62a2bb88d16714e32cab97e14a29cab86315c54470a6e286738ab8869c224c738a711a36886abe11f2749b91d1c624c5e96a23e38c959531b68c8868b31b62f4c525e45c9114316624243843a6e11c264a708f1542655f08f314469190a71a2444cb0b2a328b80fe29450b4a4084359727c4987b2dc4e86892b0d139c8c90d0d121c434979231261ecc1886aa65b8a191910e4f88896526e8b84f97ae78166b896e50c6294917aab9b2a588b))))
(br 48
(br 174
(k 9 29 0x2648925e47899166464388598829165b90d36422c59a3e1b2a68e1068916648224d92e420a4bcd918a5344c90d296338d513d18a838478b724c3683648f2842244c90e11622423c991c23445090734c2dc62917246414979112562cc47ce736c32c45c839167187097a286364979371923845b88b1c62225997e23e22e718e72b42545f84c9661b65088c9ce1b6838d119143470845ca51c638443905534284bd1552e42544bca535429a718d522e5686d8bf27a45c6a91110ea3922222126918d324211c2fd2b1f64dc86853a0e4f4544cb1232245952f0671ce2347d8cb29447c91a8623e4bc448e21aa3189096e147354b286311636c9792b11e7085e8cb1424f4c50db1294ad05232518628a50ab92b1aca48930ca2e4b394721a36c7391611e2e42b90d14a5f8459a21124a85f1062847188b93d2b422d1f1170bf22c6888f21c21c2fcd129c224408e70da1c43a8b710736c6a90513d2542950d0953144acbf1711ce24c9e9160e22351f28c4a4aa9111aa314b30c54649d)
(br 183
(k 8 20 0x41c8b9c64a4b29051572948f11f1664dc6d17a14aa38314ab91e2b8931370f22b45f9052e4354873643d8790d1444ab8af99641c868d513d244254c516601a5e8e129c8d8ad23c5e8c9172254978539961b68389310e2cc29cc50d3354551432224ec948a18f241c829311962cc568e10da7382948f09129ca113718a21ca68d520e24c73a8a28a1326c81126c96528a51c7d9070f2c694a29c368ad14212a1b4d312936cb70830a285b88b91eab8d647c4a85f90651c7185f22c1025b8ae23e3d89492617e18a5390e252534708a74349d)
(br 162
(k 4 8 0x97a5e6293d0c550ca68919c647cdb957)
(br 165
(k 8 25 0x38c8688f47c3441c68895e539770e319c294bf1512869e89590d1b69488903d3142bc8ea6e1c604a538c52ee4ac255232522f42b996252464a6a2e0c646414e4845f92332c3d2be2346288917a4a4d91291615352f13d0e147c1aa129612fa5391d25e5686287094e24c4486325e36ca30a30bd354222539432bc21c8f1964dc0fe6a8ae10e318354871467089198a12935488a2e2aa5f92f1b4146a1894a2232c979ce11e29c5984a84a1b44a4db2dc5549b91923a43429d6111f146a6852a5236428cb70bd3144ac8f98327a4dd430b31022f4a494d14a23a6292916e39c670c54bc550f212a2e64fcaf1461c45f93726239c9e91714a2349483392918c294b313d2dc1ce4a90227a6d85998a22e4a50d0b34649793a25618a9b8c19c65e49896525236d05)
(k 9 30 0x1464a58323e4ac4c4869b62fc9b8caa7a23a36cc520aa889593734262448c9ba3a28cb596d21a57c8f9711555244ed4d0bd4c4535c514d4a44c50548447c4753726224294991131594534db11d3145f9051054f5690a51550342fd6518a07a828409652dc459b226e1469d8e722e48c445310d5146948948e318a9e9050bf13d38c5c8d52be48c0f54716e5840f537107524739170d54c44f4a8a5222e20e6da9a29a829161511721290d23248c4f57b2625245991720a5849488129c4f44653b13d4dcb094912a2fc95895a4639c8b93111d14e8883f97117a9485fa1a07a5245e8954153f27e889671c25b46289ea3a4dcaf95325618a8b88fa1a46431549151414435230bd1462dc4081292a2cc8c94e22298882911584256518c520a38c3153f06484a344a8a7a2040d11129a4749e881262b28828814a51b1372564c49e91913127aa18a48951aa27a6d9712a64dc9586aa1a12a4f4e35444ec9e91721a354c520a5ed8d0e10b89aa128a5075344388bd1722845555f1121492bd1d1462dc8c8aa98a23a2e4718c54f44f4a6afa18a5356d1234342dd2914d29282a420598c62f4128478ea22d4311a0a52044596e27a3288ea3223a6283883d414d969460c949052621c6a684a8c54f41e4828951a222cd9098ae23889e8e0aaa53469165465570a709e9a22f49586321a5183f91645c6d85390e2fc5b8e10a3314265290c54142fce30989a21d4958db27a4ec8b87b14e1c4349051052646492911a14e5e90d0752845b86a8c9314314892bc6d0344e32bc518c90813841a2c1a3e44448c8f1472dc51cbf29a28e9d871a2e0e34453d0b721a7382952127a948a391f36d2d)))))
(br 39
(br 174
(k 9 28 0x2dc2dc479070ca6c8e30b719c6584597e2cc4384094e0a522c4f88714e45caf92f20e2dc950869266a86a8cb2f44bc1c4a53140fe19c529b22e453932172092544e32b424c7388f0e23146c94225e8c8248254ad2a6719c22de16629c2ccb7196464d912617e718ad1aa41c97843aae3ec9d8b61b46549194728657cb092d04e23e948b71422521545c92625657ca194714c318135471c422c264d53142043f9b618a28e949c21324c44a54728618a708315c429c83853a86a9849a9a25211e9ea0a0da25250c8296529ca993d0f618c38a7618a41d2f232518a3a4a9f87508d39c5e90d14346c48d2b095a22b6853a6214e6a891abe28c38c95a0a4b438d3d0889b29d8838a724c39ccb10d1c639c631b611a29d171231c62f46d8c920a5348b8932764b4959c222e12a538b320e628408b315a27c5c8358ce9788b94d4649111f07f0da1464089529c2285b0e20fe4f83f9161426285393213e6c8518908aa464868db2dc20e8fa9a2568b8518a10fe1a23688321c3644f89323601a538c512a2849d9930f4d3)
(br 183
(k 9 23 0x4385091629c688b307927c23ca390738c2546296e1261994e47c2d90d0e218c689431962944f8bf20454ce751409a718d90ae264364950555c41545098a12a34c5b85ba0e39c1348f0992fc1a64f8e117a538cf8a73443649294d1c23544589320427c24cb711e21c5e8b3192192628528b92e22b8cd94e2a87195a3cb1a1024bcb88711a22b4718a71d4234438bf12a18c388ad0ea264de84a16e5147198224413e568b30d920e4787197e1664a44798223a53848a2e1221c4e71a614a5b87a23e50c2dcd920a524a691125e28a4385b926196bb84c91616e2b8498d951c364514a739c5148f95a2568b8539c610e23e2545f8db22e5348123a1a6499310a751c10e53a8674c458648991c2628a19c6252978222aaa865348e9172b2286a492f2622422f4658409822dc64a7a23a599b2c6832ca71ce488fe20e45c5b8b90d520a1fc1fd2107f2cc4685729c414c92ca14ea88538b763c388539c60d329c718e10b320e4c8710ae5442690e05b29cbf0e313e2fc5392214e628da12b4a43650d1222b4434c792641c9e8628b736c45ce308723c32ca19ce10e5e9790c52ccb5)
(k 8 26 0x918ad1aa538b293d55c6d97720a4ec8b8e70d551c49831a224bc14e28c9791727a3face28c7394d2c204a868439b238c40829d1d2ce445b12764bc8b9221b24acbf8a325ebb87189f03d29c6706c8a71fd2910d07a354a692f0fe58424a8e09913e254498fe5b80d029d510a74f4a30ce4a424c5394a22e6289ea0a1262e47511f14651c5dd2927a928438b338c3152f1b22ab4a17e23c62823ca11722645994e17e948344cb1fc315770a713e43917086a3e4a4e70a112639cb70a34bc6d28a0aa256488e728a24c3888d0c614e368991b610e5987097a2325c84894215c57c468e128c23a59c9da3e4bcbb93e45c27c384a751c384958872f618c388b314236457ca74a429c5152b0814f46d89e96651cb70e32522f44c8a110e1ec468630e239c6730419c19c708db2a6ab88715a45c738a70fe034948b71e42dcc194923e51c4750d09319c9e8c50c52cc444db17a32e8b88b8b339cb5)))
(br 165
(br 21
(br 90
(k 5 14 0x3c91912938c368bf0931b25b843a8623245d49044a1a51851ce3244474c50e338413e5f9b6286738bd)
(k 9 29 0xa70fe46429ce30bd47c45cd9125204414d507f36c29c950a71241fc8707f14e364e70992fc5088c94a1c21b22b44c8fe51c3389ba7a19ca383d0f62f4a985b14e21aa18d96944653d09427a3f8d957c385290bd1b2354648ad24219d5103d14e5084dcd9252494868e727a084908a10e219ca394a5786c91f1c629c8d0890cb14e4945e9b2284709571b63543398a11d19c9486214e51c9b91927624c828c51511c6599171b626e5e8338c617a3554d25e36443465c9f12f2cc4dd770e155c3d87104751c434570d945c2543898a0811a4bd10d39c354db11f1ce29c708e319236c8b9a20e311e5e4a39516946a8ad1c23187a488294568fb11e0ea5387a2bc4a82498a1ec6d8bf2ae5b84f85296e3145ec4fa0a1472447132211c3648927611e21d230f62222dccb0a73844a42dd3d45c45cad0a735448c4893b434594568a7102338448912f42446a9a21b2434948cb0c62dc338e139c354db57420c4784447f29c29d191aa384388609721b24dca39c63145f86c9511263142d8bf1ce3544c88d2cc508a395a28e29c8b9190c636427c47c7197e0f68292f2be2248b8db14d3848caba132468af892a3eb783f8bf17a1ec3188f12a3645284a14e38cd50d524c2b4438d939c23c498bf3149108115a694468c512a5b838caa8d116636c4f86308a29a6a90569427c29c225371ce45ca38fe1c24984798a354469220fe948b71b25781a28e23e448cb286464bb82718a54c59d370c52445b8e70490a9892958c129c29c930c65182f5250b335457c73a3e0feb689511f0c129d470c1344568929514f428c5384626e4ac3d15f12a38846860a5282853a861823188f8a33842545b98a23e5f84791f08927c314a71ce18c9110517e51c539370fe4a4e31b439ca188694e4bcb59611c6a283244c8d11722a6628a115a368b31c613e3388f9ce4648b8b707f04615c708c5232538a515e36479))
(k 9 28 0xb74a4414a71a24c42289921a3385ba7a36c9d06720c2748705b1c217c658831b429cb309518c29c4397e5b445c5f8db13e5a8539b21b24dc368a71c257c5aa860e127c538d92524745a9c612629c910d913a38d190bf0d92dcc50b50d64646291e28e55c9b96718a1c459a3e12219c4388f39c4844849f12a4746885ba8e18c8292f2a60e327c4088f1a22648ea2223e5986598a1668b8948e311e1144c8810712549311d13e29c434990c614a464951a214e2dccb08323a5984798a01a29c5b8b91a22cc45c831a531486844a3a5bc553642fc8f8e736c26e5f97a1b47f0a19b229c5e83f9aa1327089304a8fe71871ae21328691711f2523655f27a30421a3647f4643446090d17a324388ad1423189496e2d41fc5e98a0e72cc8687193e51c9e83a88f27648c7093d13e1ec649a21c28b8b5071314354bd24451c5a9b62224a48f9250954f4868bf1b62a259870a3228e2552f0e121c4a46ca0a10e6293a0c620c4482b8339a239d3f13e21c27e608ad0c65e85984726e55c710bf36c465170f62dc5b0b31a2142949312be21a62844ada24a8f83388910e47c3d95967c18a92aae222345550c54f419c868e20b64dc628b30e2239171ce2226549896d23e1c4739556dc24c6894e28651c6312928e60cb71b4af))
(k 9 29 0x5295f2ca408950b73246589921a344628bd10713e22424c7f1071c4314bf0c52dc708bd0e32cc28436ca54f4739162224aca991727a224ad04714a2844995718a27c2b45990e23c9b90714e3551f0afa5e8c84447f06d2dc5383388317e23c9f07f2b4509a613e4dcab95f14248c8b8479171326288b15a1b28388b9c220e4983f90529c4144f88722e2d84ed2b21a14e6a8b347c23c8893d36c2b49788720a18ce70e1464910bf0cb27d2b22c6b2dca38fb0bf38c2dc130bf16e838499665b427c5b88118c24cc50b72540683904ac8b2dc8703493e3284f92208750c8303396e3d88294e18a1d45093728e13e568fb14e70827cb918a2cc9b88714a2b427c7d8db1665b923099434314e11c645c27c27ce129c2865f9a22d85f8338d615c5b87b25e484498870262545391e13e20e45a3e0b94a42dd3d1663648f9ce24211427d11022a46958812be17e9485c8be3ec4f46caa628e688d08994bc414b321a2226d83384a96e4984bd2b45c2b48b90d0ce36c5c9ce16e17e458db31447c2dd2b14e344528739b61165c8b321a8d8628a73847f1654649d))))))))
(br 115
(br 112
(k 9 27 0x2bd070cb22e2cc8d945634648cb0b54449085353355420d474f445d651174144bc91274b893909c8ad4f4408b713a4444183aa8e28c4895129c2ae9e939222968819072722dc8d9592822444f4c929a13ab297125e8c8908a72321a28d84f18e52c5e8b32724b54308b94e41d1d05aa5e484aa8832822cc488bd2764e44f52d23a7d85ba1a27a2f48387d95e9284dc28d2529c869431f62d44792f48c51c45cc11a24e4538b30f21463688108118eb28448a14742286507f28e5e8b28d13242252f09d20e5aa520bd29c5697e23608f2b4610e631c13ca12ca2fc5e8890ad2ac928888aa9252224746083d09113c304ad17eb79a5302538568b3324122184ad14e554908c91322468b9a514531c4e8fe15aa382cc9d14d4dc5f8688fe3428e9470b32ac2444f12d45c1fcb38bd5145552111d166948244cb4354b091126484978892362745584491e51c4c85d1924b849856a2e31c474970ea2fca38bd2d4142638479664dc94859ab227ea58ab06b1266883b8a39a25385397a14e2f4bf0c74bd3947c10251d371922d4c489933a1425e88302f9422bc9c98b0af3244e48f41c2b283ae609d40d1908913a51c8198e12941cb894718e57d5516e11925251a1a16e45ccb1292668884790d2320754f52f2cc15e435070fe52c5991125e928bc8b721a24c4e9552325ccac8b529620c53a461962b65cd170b7a7a8892520e2f48d84aa1a51c5c4ab47c224318b71322bc5a8b314e5fa2a25e28a819410f64ec99817cad48c2b4b52aa2741fd152521435251f0c120c8289ba321332b4498970f2414ad8a745c1dc5bc814442045e860906908c716e434bb)
(br 91
(k 8 27 0x948c727a59cb783f09516f2869e91e252908839763644984f10d29c23c23ca1a0e4448e9020af2252304e8c114e449731fc2ed190d922a1026489e98e18e9c886a3219c8ea3608f176908c72fe3b8a189ea4217683a6624a254205973225045c92918e4c4545192664e441c8f2ae4f48aa5e17606b2ecb791b0730fea18c915e9094b27231d3f08d91e13a8393f0d613c8b0950da1dc5289916a4bc3253314e4e48a99622a1b28e8a527a4cc978c92fc29d292ce31c5c8c111a2f96f15e1ac4593127e1fc9992313914e478478a727450c4ba3a4642251508f1dc474bf11d19cdb08aa7a4cc50d1b17622c9f95a25e454b3)
(br 140
(k 9 33 0x9104ed5128250c90a0e18e2ec4e8d927e4848b889035922388bf16620c6588f91b434928a730240d7129422e4945c943244819072365b5330b9514594c1031ca51462cc539453324fd1f29243424cb29a223e348d29652ec92a7227245ca0a7a0b326515043aba18ea693d28a40c48cbf18228c928951a2568998b30a7304a683b9172ec494d905d4bc4c8bf2361b28a8cb286485050ad12250c6c89515e5f42950709ca3e53893166156608838ad2ec26ead91228a918db0d940c1072249d8d916629c4ba3e1d4ba8bb43428a568af1662ecc70a50ea1c4b290d2a22b4319032651d47c4e95132a1d4419072fa54c4b84e9724dca284e99621c244bf11613a9e8810489a25ecbe93710254c4c92128c2e8c112f13a28c4995a1462944992a14a274730975d448d2509d2bc5c4838c70d647c41d7b28a2645f87f0c494512268aba564a08a99b68a85185f95e81883821c9d304244389725d89f85ca3e5984a88f94622e599031062fc5791b364c9)
(br 70
(br 182
(k 8 24 0x9e91d12a8fa668b92a27827aa623a9089ca0623abd84894e2241d4972b2ba846d7527225cb89a54349489d12922210e8e90d12a17a475a509d1065fc4b9390ca41c8ea9a6f42624453d23a64aca0c12ac50836a520ea28cb2929364594b913a2cc730274c12a244451aca5d83a86d075194868310922ec2524c565304445bd15a154451592ea12a9b91b0ca264b89112ca2e4949a513ac681323ab2a5655d18d12a5d44484751f1723695907529c5c45510d5444749c87227417e8e9b22622722aa2220e242564d11122ec5f88b4a43241b4750b34a44ccd10752745f899115550d913a434598a723e20c124bb2a24848b88f0bf554568608951662645699215a81a8a1b21f65d91d2aa2245653717e50d050890fb4449490706395a28cc90c9274284d90732cc4447d88926e544489322a2102599b643515)
(br 168
(k 9 34 0x10d48caa94513a324ad8a510d4744085e916132ab9530c923c48c8e9a211e9d90508f23e57cbf95726654cad8aba7e9489524210d4e45188f50c29cb308f14e3b83f8d1534498518d114e54c8288f15e5693d0ad11223c47c9d26219c5788fa2a4f4519294bc4bc13d2326655c4c88336423e9088f9b68889c91513244426e92a66514a68c91264848e89ba8e26e6c90d40c264cb892ae64449e8ad13f47c23d2121a2e66c8d10b3a464ec978bd04f47c909467d809c6d94e254ad848a3e1922789325221a6c86494525e4dcad8d90675753d07f1b6298630bf0bf2748b2a617a36d3f04f2722e49e8ca089484fb0bd25c20c3648f14219c5186c97e1068e88e94e0f6949a21221326c88f08b1ec7708b0bf28cad0db26e4349ea2a8d82ac7f0a72f440c9710e0ec318830bd1dc29d530b91029f8518ad0fc4745e8ce28a388db21a2bcbb05fd2540c5fd3d147554ad94326e25e36c88a3e22c2544450336418c4f4ab204364578db23e2651d11d46c59440d1d4ec28c1dc5f94a3245684b94e25e478673445549c93723e475151252ba4e4475452aa2bc5d9154a423a17e948ce2e4528bb08f8924dc4889329cb385792e23e3b85f8be15e5d48f85f5345548f43507)
(k 9 27 0x6b2b4638bd2aa564b292912e5ac1d91b11b28e4f49b83fa72454bd8631b64fcbf12f13d4e42786513b2b45f9530c94848291e0bb47c531532d6b988d8bf20c46c528834342b45f93726426e3588f09ba3a9c91b2aa414c10b5a3e1ac4e97311f23cbd95327e45c4a4bb1654cc6c86894b2a6484ada7aa688e91540c2fd570d114746c9c8af12247c2724498e23eb98bb11b2f45945e90218e4c88f8b3a3a569572062a68a86ca1a7d84e4a31321ecb98bb15a1768b89d2624f4ab8fb29c344344a125e3224e894a8e2548d85194e2522f4bb3422ba4a48ba3e08f4f4811291b68684e8a72445149492e23a4a48f97e28e4a49b91d25e2ec9fa4226e4751541c27a51c9c85fa6e435671121829f85697614e17e91a520fe3189f8a6246a98868be1ac2f68e92127a053a3a2b4a117e9f8908be4450713d2522728691e176274c71290fe31c4e97f2e23242f9474bc4bc4bd290913642ecbd27e2e6919110d93242ecad09d1b26889e92f18ea39f617628e4149c91127e1e4a70be4bcdb14723a31c948db2be4bd330c711e18e4e93f10e18e18e3f95a15a5f8479461462eca709525d1f50c274b3)))
(br 161
(k 9 25 0x5795919221a2bc9d19617c5f8839725fc2fc89051a429e8b50c114619cbf89709e59ca38b51127d841d1d4bc2524e92f1066d84486c97e5e821ca315e5d8af98e0d941c448b513a3ec264bf4fc2f48d95a14741caf8bb4cc26459ca30994a43641466d97b2dea393f1220b64c93129c5686b13d32c2b48f1470d14fcfb0b7a4623c578891f64a446d3f15a54d370a9a3636d5f0651b64349e97609136c5191d0ea1225e8d90db30436cbb37611d4959727a24a325211232b4a385f12e8f8928a515e2b4918951372ecc711d18e46c9b95f282414b394737e4a45da66027a4a689bb37e59c658bf2621a27d8bb27a978fe8f89d0ca2d436c688c72442251d08a1122e82e8c613abd90514223e2aa4e8ea12e408519922b44e44e91f12e4bd4713f1129e84eaa6266b385284193a4a4578a120a9085291d2544a441cb924a5149b90d23e27a6388f95a54cbb06894623ca697115e5545a89d122254828c93647110d2424fcb3)
(k 9 27 0x11d15b1a94749ea5e36c2986c91f3eca9973051a3e2f53927e4341f66392f22e182254b89212a69993f4dc62cd494d5ac47c534ad20c2fe8b91f29c14e8f9962f652c539472d64cc9cb7e25e5f85bcb4a3e1462fc65ad667cbd8d927e54c8b12f45422c4dd4727e3ec5bcd91834842b53120a183345150a314e454530a717e9985e8a732c514264bf4a427253aa68d89b92f17e8184985286b0f24845084f47ca28b90db2d4568318db2ae2bcc79672a62b43b8bf1a24f48284f28c1926d8a11964dc9e9211a245822c8914623c2789715e4a8554d10da22c4c8810a54345bd2112a4144bc7515a4e8929112524cc3595709e4bc578bf2cc25e48c9093a8188697d12f09e1d50726657c3589090621a2392315a15c4386707e17c57891903444445531074dc9488f8912e2274869b628a2e4c92ec2cc2e83b88f434285210bb21a3289517141447459992102689b222a27a8d923264774544e88f20a56420a97a9654c495331764a5371892522b4829254c446c4dd152f652ca98bb2068684dc6b2462944995328e59c99a722360bf48ca38464cc54c6b29c2f446ca3242434cb11b0bd1921466c88f0bd29c82a6e4f49486499624c4b897976298918712423449893d26632c56906057a4a4c52327a24a48c8f0cb4ccb795f27e5fd7306ca4646c9c8bb22ab584dd2511546c9490d56c2ec81886a362b54d090a7a2ce81a225c8ad0e213c5194113f0bf4351b0ad22c988ad96b23a52c51a724f4478c91a34842f4cb14725414aad9472429785151d11b51c4e893242a4890a6615623c2b4a3236324cd8d907751c4e8e19160ad4757309d4cc2b53f3444349fa522e64342792913a20c658a39164fcb589291e9185ca220a321a2444eae620caf94513928e8d92f05197a298519764cc359b68f82652f27a23a6894913d4fc4554108932e868658894a41a28fae61328289793d444fb1fd51))))))
(br 131
(br 112
(br 113
(k 8 21 0x5142bc22e9998d1144e8c92ba9dace14e0f8a68c95d45648695d2ac15a8f9f62365bc9c97550c2dc8f857a1a45cae8b62769b87d91d4fc950af23e17c8c89d182574478972364389da4a10e949410af2ce292b79172ba51c4e48ba7e21c7d8ab4f427e4a4a09aa3448b87b10231c2bd1f07523c2ac9f09718e6485791613e3984448f08b2bc4a86928e0f4439251922dc1b46889e2044f95a23a3549295b28a4cc9b96b252204448b713a2acd28a991e4fcc111157521)
(br 98
(k 8 18 0x12117e25c2fcb70f623c9c8b510e16e15e3589097e3325083aaba2722f8868ca2ba8182591e4592f06b23a2842bd032aa29c4791508b57497b5a242308910ea1145a8a12bc4846d2762069788f117574284b709594645c4ca1a3b82bc558ee648308aa8b223a3a88d9922acae89d13d24447d990af2422648d85f956b58a391d4344788ba724a813a5096e08e4789594e66cb986492e1dc8192114743411d1f23a12e2d84597e6d812e3b95e1223583591a29c3a93909215c94865095146174ab0af0f22fc9f8951961ac3d88b1b624c48892a5657489087284bd)
(br 83
(k 9 23 0x9284fa2a2fcbc84e9b63ec748b72862669e886abe21a4e51911523c51474a7e15a312aa93927e6849e92b47c1a63a8a317a2bc328519822c21949d0db27c36c51a2a12e5f831d55484242689aa9487d93317d28474943122484255472e62fc4789ea3e0d1454a49212662fc4791f27eb483a49512127c6d895a2a56c3b92509534427d5316f5244ad035542429e92b23e1949c8a317e27abe95a8885757527674cb291f13e4acce8e92663045f09e34c418972764ac2749e95e27c5bd1f026a3e4784f937575550a4aaa6a8be8ca23e8c88f9331b68684f8c713b47c6093327223e698db09f40c4ba8a1122dc3a937055284274d510236c3290d4a42844f91f16e0d64e8db1321e46a84e9a22a627c8f1594a51545d5522247c51d0d25640ca98871473449488112928a9f95f12b2fc285b31495f45b89f8bf36c2fc2bce92065146d89ca7e3ecaf88b9a61cc6391f182c785093d15abc84acbf28c2b44f57517e9086385f8db454948b727d1d)
(br 73
(k 8 28 0x2bc2bc9e874a1a534185212322048187328a22e484971194fd3316516a254c38a11f6574a2a3614517d5f11b23c8e845d3d08f31c5e90d2aa2be6d89f0d128c21ccb27e11e908b2912948a0890a5229a9d88f3542bc4f97931e324a08a0a7a23c5546652b4e42d89ca322568e8748954cc0ba519393442bcbd454254b517a4188f0ad2446d8af98e40cc78af8ad5e46484181615a4583990322a4e8649032562f450b0e1424c8b488327c27c478871dc21d730aba067d8354ad16c2924acc734c21c2d53d25c23caca7e12a68850a1a2222f48b93328e40c6987925231c4ba421aa21a418b525634c21c6d0d52f43a51513e22e34c298472ce1ac4f98e2de7d85691208e818948d525c25c8b2bd1f)
(k 9 26 0x4f4af0974bc4f9470e6434328db1aa20424a8e19447886ad617a8f84bd153444a8e91aa1cc1aa488a117a0e4ab0bd096be8438af1421ec6588f4a428427c748bf11e4844195525c578920ce27c4a8972046d91212a1562fc892641566893d09a2549486b17a554a388f1924e45507531caf0f216c27c734544b95128e4cc9f8db092252868952846a9111165b8a38d52b414719c6587b1d24485d13209c6d88f2aa4e4888811922dc5708f9aa17a749891325349c86a95a0ab2f48104a91223d3d04e0e4be8b71b64446492918423c0922ac3994236c4a8ae99215e3582847523d1515a1845e85709e27c5f9460ea5746a92528a5544a8990ba36c478b71462b4c112f27a23c6d96a11711e56a063446d897554305610812d420c90a8a32a27ca3a5e266b2850b1215f27e9e93b25e40c4fa5612e2489913f26627c95a2227a554b294728a5055104aa42444979aa0954454d057a7a23d1b12f2663251921a06aa224acbb95f554a390311156421d411934ec5344aa5e46c21ca098f5142de568a118e5546490316a358409211e42850d09f1426da3e15e22420cd511e0aa5146b21a0aa6d847982324444a30ca3325aa5213216eae91f161204d69890a344432caa8f231c27c9ba1a2224a85b9b60af564831291b64788892b4f423cd54549d)))))
(br 136
(br 105
(k 7 19 0x38a564f42bd33115504968a6aba12639896b1e15e2f97f08a9429789991e08719d390811b6a888f8db11ea197b06897228e8f89494e2bc479b20d6344b592f26623c568a522a2f49097e14d31c9588b31e1c44388f17e1b4b5)
(k 9 28 0x4b84ba56978ad12212a17c3586d27c4bc4f91e33e458cf90e13e4bc6d8b631c5948309590657845a7e18e3551d2720ad17216d9f15e4cc9e9c608f0d12564e8e64cc4f8990c393ea68438db634254310ba015254689b231a4f4b508310e22c59ca50ca1745a93d1023a44c8d914459c6d9215042ec528953242ed1d27230625236c4195524225cbb276306358d90d91b5354311214cc2522596710e25cb7a3e5d420c9da562aa1b43091d1b64c840ca52aa22c4084792a2649310327a4bc90a4a11e27c6c8ca2aa2aa9086523ab4aa21763444c9412724a44ccd527631c8b92538c7114e0e36744acaa97d0814745543db5a2f28a9691c69d8aa9324cca68b4a4a0952ecab0d68ba5544953f28e4cd8309f24a2fd290b9a4a294aa8aaa7e1566a86aa564a5210398d62aa5d94723e23c8e81cca113a51c4915e29c0c747d3b1f614e8e92917a4f80d91f23a2ecb78a711e4b845555174574a09c614ab393307d94aa68174528955548a8bd2569e88a93d32218a863225f45455517a2fccd8ab4e45744a5532d64cc554aea862526889e98e5342868f9b61434a4a39cb1b631c8e9256244bc9491f24ac18929a740c47cab22eb28a98952522aa11ea09aa1942eca8aca272a68b2a7a1aa718a192b1762f45591734a4bc9493d4845353312909d4ac56cbb122184498d913d25655455a062866d88b9c68aada4684fc9292912112e3c93e4fca193e4aca39213061e4484934bc31d6f1462425384b95e09717c5683114638c538530994ac9c91a0972ee59c7193327c7304ba4227c4c8a727e31c1f0c71ec254870ee33645894ae613d2525d8c11720b64e9b619247822c9f12911e6c92123a3242c8953065f851c9d09d5bcc1af618e13a948e3242286a6865b0625e9e94714e7d8c49392de5cc9e92b12154c5a97b45cb7))
(br 142
(br 87
(br 182
(k 7 18 0x3144344b04b234448750d515a1c856a82524264d951c2587527a2648f9291a62826c8a72f42341144b4840e45d982072665190ad18231a3895113234c8a8b51210f2628908b51326c8ba1b20ea628bd232264244d518e1b2698459d2304930d511a2ca50ce322a4a4659191a62426c8bf0bb3a4630951a6256a884aa32454568bd2525f4449a215a454c9)
(br 212
(k 7 24 0x12d2ea248b50da18a5082491a6248f83694e1326986322a0c5484d909916e74824a8212a2b4d118203b1b28d87512a3888d9921122943a4d29150ea4b4338a125222cc51a22d4648c12fa558bea321152244f4a731c34c930cc92a1328c94111921c629150d94f4e3)
(k 9 25 0xa38a18c1aa2b793714365c5b827a5e66cb984bad62d6d292d15b26e4bd390d345431469a2e2e69f8689431a605a9484397a2a249851d511c64b48f93d1a6c18b9a2e122084c51921c6434b7187485bd10d22e484c48b4aaa18e949572924b42f59312b544314c90952de68836a7e17d2824fd471822dead92f03d5a4345750c53249689e27a1b24b8718ea3184b943151315a56545bc1954849badea38c6ad6314649a522ebd825dbd464284529210f22424b47522a1c64f851a521a6369490a12d4284951aa18a5e8308a21d25045f93218a648264d91d2504aa8511aa3245e8a518c22ac48713458108d0c9315031164c8c721a18c5b83127a38c264d910d68428529072324628511155045e85389718a15a71a4217e34c4a8933442dcc114121a34464a3219217a62a060283a4d51b23049288911a2443a4ab0e25f4948a109f2dc3444913d544245150968d1254e3044a4238e3149c9516950d2ec5ea8614a8698f2fa3244987709f25ea888696e2862de3091631c3eca88a3344435932922de51c689a6097544bd8a32864f5530a318e54c6892f1a6525390bd2568a8de85dab624c4191512e46c34d8945c3145f99f0d64ac9f8a70bf4350313d292132a98bf2d640d1916f1474bc112a392e3a44bd1531e5f48191919217a4844598a22a3143145d27a22c749260c222c8a8c72dc2aca365421a5085ba821163883148b16e34c4f8970da9085bace121314ab206464464bf0c90a268881aa214a1d45e8d11b229c8a8c923226469946c084a4650ea2946953714331c344909c618e8a8244791326a8458bd3141c4698c52ac354c10bb21a8c85f90d2324fd0356423)))
(br 95
(k 7 20 0x4089f12a2644686297a112a085ea422b447cd10c51c42f49f8c54a41c42acc522c28d150d118c16cb70a721a2dc5e9a623214e4a51f32c314658bd2d46484f85ba1a234504a297a4549f90307131427d2107b05d28cd109f324d9)
(br 79
(k 8 24 0x25d2918c519032241927d87d8b494212c6887da5a388409461125e9760b52ec4b8bd14a454399b217647cab0a30311421cca52423649f92632a14aa685da765049f9391562d4770869211c44c8c70ce45c9f9c607d9761744c9151464493f1c63646487222a1463895a22a1c43c8b51b62548330e47c31cfb2ec254730bb6343888f89a0ee5597908954447c9306b2769491506717a124868db156484748c112a264459422a650c4b9292be6c8398c70ca1244c8ab1d4454ad031982418ac92112a7191a2522949c9960f20926394e21a0a13ecc703e2bea381d89e0325388a9b222c398b595316c286969471b2908a39c60c9126238e312a4b82da7e32cb703451f2d613c39a5a1b65d474a7655c6585594e20c4b9250db4e4bd88fa5e23ea185d85aa1a50c968ad19655ca310d36425c5584738c25c8193954d19)
(k 9 29 0xd904598a32c398279262249b96e286638bb11721a2345b840951364178419b616e398489a21b42ec434b7286608af98e4dc2ec6c895604a70a889328e4f4bb1121766388b26e5685ec59cb75cc179591124f49b98712617313ca718e3b89b8832d42f4458c72ac29c5d90d0e2818077204bb29240c9c8610e6508a50d63449b85b86b14d12e9493731c4dc890932642dc870e92ac1ac5149b8ee568468634541022425b91526e1dc819426c8279960e61966a86516a2ac5b98a1024b44846da525d46993928c304908950a33446d903192314314bd11535425c4989111232c8193929421cad06b1a236c5e9761762524b8b718a7d88c8c52ac3ec9b8972321aa6282ec972ac9f8d11dc4a44494317625c8c8ab31c2f4bc09e5b81fab214e6393d156718c198e9c8ada8a10eb38a32de5544b94124a5449489ca5e11a86850a7a36c545470d1192272af94129a36ca395522a5453b1570a8a7640c9711a6646d8e2206234fb08184090ea299910d3166a8abb0628a7d96d0a74a42345a8bc94e638b39c62789d95b5242f48184aa1a29ccc8db31421a2555b34c31c31d492ae5cc4ba8605629ccb9672b631c56ce907e6cc9e8dfa8614e2b8418e215b276e78a71dd3f14931e07eb3843a7e4a44fd43097434434c51b6b58468a507128c568a718a62c1c50d04344a94927a5bd5117a29c9715c25c629aa22e0e2868bd1b64ecb78ee34c2ec7487925e36c34ca310205e0f86b1162347d93f10ec786a9921922ecc74ad1f))))
(br 139
(br 105
(k 8 21 0x952bc5f2727498e2ac908974cc1aca9a5e10ebf89cabe12ee98a089a2044e5370e919c2668a8a7242574ad02fa6624c6ca362b247ca99892325fc568ee2de5fc97af612a0e28f94d3261cc4cc971225744cd3d2fe4a4968ad22a364bd88720c2f4528d50e23646094115915e2be9ea525fca28294a12524f4a49414bc31e6cace06b2bc5397f2de574a295f11621cc515927a4a4b697737657cb294914e1dd1f4ac1d46289cace47c5c88f92129cbe88d9421aa46c3589310e284408b92f6c788b16e2aca297f2be30547)
(k 9 24 0x951b64cc9b9212e6344ca9592fa0b92754d1412423a8a2a52252b28be9411929e833a1a2427482b54112929c7488b132595551292fa564aa8e91aa36d91165007c6b2ed032e628a21cd90ad9765384f98b2f48683c9d224c256249212aa2424a4958c95cc488d113e2564848327a66d1f17359c1768f8a72364ac488bd25d5f0a0a522f48f8ad1d22bc4a4d50b632457c914541764f4c91722b4514ab141594554d517a24cc11291412fe9784a45a5530d95052f17b57ca389b9694f52b0a118e4ec458771266dccfa7209e1835ed3b4b4908aa88f28e38d730b0b2e54cc49212bc4f53f08f2562bc9b93f46c2e64fd5933e3542799b12627c9d92f25251cc197f2ce9985fcb9b1225eb0874ace15e67d3312925c4cc4d0734dc5b2dc0ce2bc6111e0c4d68648528bd2eca108b12e4c84e59116411eac89d082aa84ba52252324388e912a3685e8a209736c4395f12a594ac825443955284b2b221b41475852927436d6d1d2ae88d850a7a5d44fca50bb36c9586d88732474b3215d5649b86d0c9236508bd2442545d84aa5686825545252122b29aa0891033255534232cc892f252206968ada8a5b44dd3d1d290897855a3e1563b9b327e0ee478e906a8ea17c9c89d2bc5a8b721aa098a25a2ea59d450a54f4908a0a5e4dc40d3f13f57c595731395744f45d89d9a262d4d15727e5357b0b2afe5046aaa60c509747cb984095620c27c9509f3a44f4a710e5f44bd3f5fc282569324dc9089356c27e4859514d354ab857aea091504c51952a6998db32432a514b08c12ea55c47ce35fca494111f264254c526e4f4b4933242574b995356519))
(br 109
(k 9 24 0x4fa325ec81abe5bc318710b7abea182f8c925c3b84bafe4ac63850c4b9152a624c8f2342ec47d4316c1dcbd0c534c13a6294924a47c9694d51c4e4a396e18a40c40c9716e5f88f88f8afa821ac3a88face4689708d23e8a9491154b4538509612ce25c9592f2dc2857b1154945042951f4f421a5da9a11a2868d99224c4542ec325154ac1aa4691b25e4f4a296927e6051f071344434a296920654cbe9610c62dc97897534a4aa22fe08e2ca9ca3e63447cc91396b42ecd114e0c214e2dd7f0f219c498b518222c8189712f23e8a9aa2fe9ea322862be8f97a09146c3251924a4bc9e8ac8979aa8a89f92f2324ad410a72f467c23d8714e16c2fd731875151f3153b0991421a4b50692642988f912112274d515d4bc7124a594ce8aa93928e968b2a8a1468a8a70448812745a8752a248414c1ec8910e2742748f17316c4c9421128a8af8a124a4e4528a31325384f88914e5f96e15d555571392aa4984ec6317627c4992f3242644e8b55b424c50c8f23e0ea51c9085d9422724c84797243425d2b06d0875749c9993255f1391765389f84b94e2d8538b512e5f98a27628416a5b91247ccd89330429c5f97a0b60ea438a992667c4ac8330e4bc50d7929a67450d212f62cab58b2b0251c5e8478389325f85e8ce21a4e52d34d29)
(k 8 27 0xea1a224a4bca10931a29f92b102264658831ac2949f0c6654b684ca2a13e438638a522aa18409151e44545b89594a5186888d2fc3452118a1a211a28ea18fb2764f84fb462bea98b0a7e49421d6d32219d47cc8a5610ebf8b714322c6385ca1a176324c51612da3ec51ca291a4ec5e95327e5ec2345751f2765152908d18c47d431474b440d1508195e4a4a0864a424fc274873142d2a8937242928908bb1025fcb729222a1f93b27e51c948951324984b98a274438ad0972f4574c116a2a257862a4a16a27c47c7725225221cfb24a2dc579765252b0b711a6388f8d127e54c498a9a6645462a3209533227d2122a2447d93b29254c5691e978c18c5192cd9aa1122545c84995a20c8688b0ee29c479a618e126544d10f208d106688468da1d44c87918e18e5b8cb0d11c4c93222429e89297e34c5a8c511643555))))))
(br 139
(br 91
(br 149
(k 9 35 0x991fcd913a254b315a4b45093b2ae0bc1f06b3145a824c60a5e158d5b5e386338c704bc773644989e16f1fcaa95727a17c3328e5fc0ee3f9a60d6cd888a661d205bc334f49d1a64a4528d9444c78c5272b98bb02047f182274628a12326c92d0bb4ed370499b2458198d329c1cd2318925c13a4a43c8be31c3f82046b0bc258bb16518c284db11625d5f1390fe868b996f2be126638d523655c3f19709993a31c9c8c116a22c339970962389c91522271c33057c471ac9791104b19c9893b2ce1cdaf16751c066398950da2d457c6718213a6388909e2f8c399735618c1784f0e65bc3fafe2960f82556f25c03f1cd6f0da4e4bf9331dc1ac4a97634c2ed23079155166694ae84b126a590d1424c49d8d32720bc4a94e4f817c9790213c398e914a5548a83b15a25e598998961665390d18a2543b8631166583b8a511a2526c88698a0ee2f8ad056a2a4a81f0c626e8d8459aa0ee5d86992612a4e83193332c1dd2312e57813ca385f2725048e9bb0c6b78b786325cd28ab9112524e4b31114f43588726e63ce3)
(k 9 26 0x65d3d0e109d4fc55d4b23a1cc868775cc314569d24643052f10d3644c49f09f15528aa589d8ad31657caaade1b28682d55f21a16a9c83d8b618f1021795f52c59c9f06711127c238b52fec584a88123a3a48692e9989ea5209d584568b7a7a0bc9f88946c67caf96f2529199651c5d8a394b08f4f49c8369d24742aeafafe3362d86595513e9f8af9762aa51d2309f34c14b3645d98f59c7f0c113a1fc59a1a538a593311b4c44f89ea7648d1503f826a0a919870d64749f89192a67c4145b13f2428c8871735fc1262d84f18e2d45d816d1118a5ec7f4f44ed8f0cb119534889552ae51c8692e0792624f899a7a21c4710d13d2041986723a4e4cf94727e8d9c62369e9313523a92d1d2534978628892765cc458a565c2c96107719c4cc2bd152a68e93f10d2aa454bf94d1424bc96a5218a598304b09924e8315332762cd190a121a1dc408cb13a5381d48f1923f88e8cb29a3a4b088b0ce23a9990d14e2cc464753642e6579a92a65a4b09452ba4f43153b25a1ac46d5f29a5fc4ba8e1972be8a8a11962829e95309d5cc6988b14d14e968458fe51cad0af12d1532bc6c97b23cdd89fb4611c22a35a7648c1dca396f0ec539761391dc918a11964ecb791b38d37))
(br 99
(br 112
(k 8 21 0x11512b2cc4ac25d5b29c56c9d1214a432874a1a1d29784f464ab64783a53d2242ccd51a21ec1232bc4e8954541aa9c8e929c9789ca524ac5988123a11e64a6e2e228a959391a21ecaa88f23aa48ab93d0aa94e24ce921a56c8d93f51c3a4538bd1a24a44e89e91e3589e8b32e64ac9ca32ab93d276464254e922a25c464d508927c6484996a1b64e89ea222ae3244e8d54ac3a49c8d611e55c6a96613223d2f0aaa7a4aca105791e122539a28f81fcc10c12cc4e89f2221e48d8479421ac46505111484e31611aa11caa8831c615323d110a14e43f89f256434bb)
(k 9 30 0x29ad495b09c91e304198ab086578d50af20c7488faca08b4dc8f847046348ada921370e94cc688ab12e11c9eb7654c7b25606956ca991b26e4ad7f09e94e434ad92b08a21c4594d2f42929c97f08f3a49491513a358248ad91e978930568925f4749bf40c17a4c84784e89355d110ad1d45d48193707e6a90d08922a4f4e908f2ae53468911256508ab91607e2bc23d372065eca989f64c4e4514bd08fae66a89313a0be888d11055eca988b1ec26e9c9111153a4ab8bfa7e3389b97f46c2745993f111284a289eaa646c9589926e434e30a0912324688bb2ca5649089d2524f411e9b8b346c958b99c6ad8ab88fab612e958ab27e9789987682a2a14a35a6e192988c11374a44e8aaaca0f6c185395927e5046097a23e9e83589d55cd18ab8e920c4c58b2f6302a98999261d22bc608a713a4dc3fa561392aa3a49093d13a8f95740c48c9997b2a62ec4ea9a17f2f65849897123d2f11508f29d1b11f09d23c9586b1a229c94a1a1a2224ac92113a4a420cc127a4ac14e9ba3611e9788b56d5f23422a2cc23d3d28e2ecb291108f38c418e921a4692d276524630989212b29b9752ae62c9798313d2cc4185992613a95829cbb2244ad6513343456c3093d16625cae86513e2d4959d22ca5044893d2d25745292b23a5cc64d57192132ac9a910353429d5b1212ec29ac9a5e24c2b6a693925e13ab9a762ca3fa3e1122743a55b2ca54c5984ea5624c828d522c3242653938d19047c5785f2529b87329c3884a86b1ec475211335344384391f20c5346091b24c47c9f1334bcd3))
(br 87
(br 112
(k 8 24 0x3155515a4848a8b7a721244b4571391944f53324627c8d8aa91b4344551d09e93a6482b620cb32464784ba361ec23d0d24c4cc869aa2322729e91d07494e868d5236b286a9762aa5cd2928e05d4e48e8990c23042b260a7a1593143091517a2548e9d218222a6aa462465683a4771aaa38b089121a14ea391228e9489d0a122a5d8608c53242729e91515a47494a5e2b64fc3197115a3244e88f1a24344a8b346d3713c2183b11615c46c888d532c2745f2a64a43389f0b31fc20c8915b4bc46c7724634c0774544b28e4a42186313a17c91a6e15a3584192628e4f43c891a6e182949110fe24c3594e1d2868bb4ac4e42729b929312ac8aa89225e4c8a493a11e265230c92b42724789d24c174db1572aa454478bb4444a51d1373a444448555354525471754351f)
(k 9 28 0x23e1329b8e922241427c950ca2525e8749061d28685389d23e6a89b94713a36c918832ce24d1b10d10646c264a74ac35429c990e24f44789d21a598828d50791228a93d17a2845d8890925683fa664345e8d12d24f4a992d20664c97a6e534a484783f93211e568c5982624c983b07f40c21c5d9294bc2b4689aa8f81236ec4e9311fca70fc59c9e92f1b634481853b263381fca746c2364788b0d61162f44f9d223e9789308f8fe648d556c4344e4559291128f9060be11e3580ba5e11ead99305f12c1d88309e23e5d830a620fc47c9716715c3391b1c426420ce911f23615c868bb12648c458831fd2b11f23a29ca689d0ceab817d2b1b215c6357c65829486a662d44745d92335417696ab221aa08529921332546a949242828828bb53432c9c8c6a0a4753d047a5e3a4ab0d5176344ad891126564648ba94a3a44e4891b2156435650c94f42b45583a9aa8e8448a71aa658388a52744349e96a13aaba3e8c89b88b1663241929e89b85924220ca50c90ee438b091b474324528a1282474388ea382248a48ca14a8688db562c25248daae2749499615328252c9ca6e564b291f13a1043291927a5248e9290b346c9585912a9785d86d21a21a8e94712246c538f62f44541641dd612529b91f0c932cb299129214a8686509548c244a38951042553108b1744c505242464d514108e94a4891922a4b49e86d2fa2825645d0c25245e89ba6223a9080ee9ca6e40c358652b64c4a48b51124ac8f95712aa384588d11e2549f8a516a558479267498a1aa23a1aa46d4706756486923282224688bd11d3645045f14a53494a6e0915cd1f0a70ac454949060ce888419112822943a8931aa17c948a74ac64c6b0972529785388aa362544983b8ae00c3586525205c1592f2e61ec1ed1f2322ac9912b0fcd3))
(br 83
(k 9 30 0x3545284986aa6e339290be4682f07f2be4b84711f64c11a748891a20bc4c8a11c617c438f607f292af8a131221c8f0912924ed1b0a4a362ed2106a91abd8ac846ca520aaf89513e23c5d92b3644f471848a3e4ac16c9744423cb318f2be1b28d90d12a4e8ad8479d207e058c5a362424192b304262748970992745682fb1e2be8d97b272ab8cb027d655649e9450ca20c3a84fd1d304958594b892247c718614e498921145272688609722ae2949d1612ec294478c12ae27c1fce924232c4c89d23e5684a83914a2ecbe93f1c64848285d13936c5d47f1d26aa321321611fce912e34a1f93b0ea0ce1ecb399d5cc9095f0ca64cba84b93f354509570919712443a9961221fc9d09123c3a49ea3e13a1228ea321aa2852b06707523c6591d23626e21cd507f16c1b44ad715944fd311429c8aa89d17c4acbb31446c2ce4ac6723669c4a88890e3f894b2623627841a3e0fe0b88f8562fe4f92134c10eac9962b4d11261a44189f88f09615c2688322a408770812cc4f84a959274564418ad0fc3f867139126828aa8f6102248414d528e48cbb13d26e4ac4e45f24627c99843a3e17a9484ea8a2aa1ec918b60b66a827a8e23e4fc5d13f27a5d8ac93d12648d050bd08747c4a8fe0b213a9e8ce27e8698209624ca389cab223e6081e92a2ca868608ba604990ac8a118a4884912651c4e8d61222aeba8aca722642c8270f624ca387f17a3c8408489aa1268e9471764a4970754846d8568958b793d47c5693a5d4254c109ea668288a88f2ec4ad5310525671894a4623e4b85551f3551106707f23e9b9a60ad4f41dcc526651c244b3a3e2fe1ec7f08f25c4f47917a12427a4783f09a234a10970c12545f0c127c19cd33a4e1)
(br 75
(k 9 27 0x3541c66a9372546c8812aa2448891e11e444499a21aaa490d5b43244891d29a5548689f172af81c49f2be9585555f2565847193d13e528475a511e57c4f9d218a5e83a4c520c508958e925e1dcaa8e32da2242f9962d41962da64a5e4344f94d0954443245b45b4c926e4348d35427ce90ce59847c8d11e20c6589b91f08f4bc6d98a23eb9846a9a256454b89553a4294bd0611d2a484ac524aaac262922204474a10e943432ce308f4449908f13128a5348e93b252484978b692a0fe9e8990bb23c1fce90951748d1422d43a50d196c4838c5988f21a3a4348a5234a48afa06284418c611f32c4798d1262cc3a8ad847a3e24c4f9921025a84993208f2945746516a5148698a18a448324c51666a86a8a51323143d88f2742544185298a4c42f8b511e224a69890e9365651750e918a8e9214f4324829720afa9a8f9372ec4c4354c195d47c90847a0a14a9e9530c61fce34641dc434b326e23c5a8a5142324418cb0990775b49495f1064344589511e324718b69662566d8558be0fea398a166c4a3616a2ec9b85a9aa1fc4f85f11f3a43389911138c4dd1b21a1324f48d8db18f354889551d224cb308693d23224c6a8e910213a889665ccaf8e3121224cb384264828a511d2f4294d511f2ac1589f0ce4bcd3)
(k 8 30 0x264bd15a358d51820d62561729786c9123456d1422b46086c8c120c1728f9153a42be958ad4c48d03f38c2b8af8871c63381f8d911c04c9b29591a3187188725ec9867c9d2cc47c8aa9232c2d44e8a9ab22be32d0510e1c6908b38ab93a4fc3f86b52c11f6a54b1965752f0c11920925297d0e62ac5c8e33026c8238e32be1ac919761612044c90516a24c6a9533a519068ae213a648ab91219c5c4cb0b8a3e32cd911f59440ca993320a2cd7f1194e41966c9d21aa5d96f0bb4549486584d16a2b49c9c65548f097a561aa8c95f15a0ee6086c9d2232478b48e332c4ad23156bd84a84a9963a438c8d4341a24e865a225992f09a3446489315a4e4a38a117a22c554c14ac4542d488a3ec6849aca2569485684aa56164328bd0ee244458b53541dc8f0d5126344a488f9023a84e8872241dc608b625e2cab088f0ee4e44995d1aa8c86584b4342d4869d20d65d821c90906719c20ce4bcd3))))))
(br 143
(br 99
(br 112
(k 9 29 0x22a2925d89ea2238cb989f1492bc222474a389f1764985d93a222718478ba16a1ed1b59c2d42d5494944484453d29c12a5a88923624a176889192364f44f91e9f87189d4ac5244ad2f40c46d0d09d01949113a978a72524f4499112aa4785792a4749589f28e68847a4215e11b4549291e176889450aa254c909510312a4f48f34e15c1f89590e13c359212cc2644a93d2ac29c4497a12ad69710af5242e8578b611539092b5a4343d03d22ca285513f1b420c8d14123a4ec979372cc29c8e8e614e1cc4d0212f42bd2916f2045acab13e03904f4f49309a4a43a859a560e66d8ab13e4bcb513a11e2cc53a061262044e92b19247426a320ee252539126083449d10d1948e92123227c5bd2b12b2f4102244468bd12a498af1dc184ab22a1564484e85311213c3b8ac96a2acbb0890c2484969152ca56448890a2212a4e92929c454448ba1a213e5d84a8ee22495a5e6a84f45d0250bb28525055304b28558ca2ca4a9190874ac4f855889176bc8468951842bc450448c212a5589f2f21124888f3541544a93d27227c309710921b5150a114e4c85d89515e2ac4b92f27e27c4c9412d4e9)
(br 105
(k 7 22 0x2546a8908db11b5544eca187f48c8f4e49494314a36c499550ae1784b12e11e2249f12311248859d231dc2b55b28e1b62765c8a115e2b4831f62524646b10d2924bc6d93d4741266d87f25e48cb291523a958929432724ac23ca508f4bc9d8b99aa31e16c95a2a32e5aa221b64e427c418ab0ba4ac2da221826a8e91221554444495a2b64c856a6e0e95248692b474a7)
(k 9 25 0x18735227a20caa8e94742989786b36c47441a8a11d59cfb0b7a725388b0c917c3449c92f4a436d1b22a00b982ab92f08923c9e84c86091236d6b08911e4cc7b09515736ca090d3064849eae61fc7724264cc0897206184358bb13a47497a9a29a48ce30918ea2aa4a9452425684a9550aa5d51115b11d40cae90d4544fc4f5110f27484a52f09f47411835a5622411e4bc908fe23a29490976568a68e21821d84f4a6a5e6d8419320ea2f83d93a2462728ea2a1822b42a8953a4344bc94eaf84ad6d0ca2ac5389d27a294688ad21a2248a86da5e8d9252342be988c10f24fca49711234ac36d4130621c4ad290a7344345210c993b2b4688774bc4a4234609311a291b1225e8891d08e246654256535232821795b52f21a3048d089474254978472fe3ec4391d344908b8a22b392535415aa092f12365c9086da7a10e718a2a522ea4cc4b9a2089575390a52725086aab615a8e852a7e09a1848b0d12421b6b99291c6868564c11474e48d8d5302184185292821c6888448a73a4444ad09722269c9495f3445cca08e323a9e85d88324a61c9b8751b6224afa422465a52f1fc4bc918e32ba4346d93d2422385389093d2221e41c8551765d45f0d613d1849c9162b27183f8bb36c1793312e0fe284e911b11c21cb325e9585c88909d2ec5a86b27a0d6528919a22522ecc90db246978609422b4598649c60b62664b92312b20c4c84c8da13d38c9507f354494a08993064f4908db2742ecb54447150c4bc5d8a70979262d422a9791220c4f8a713a6a8ca8db1225646a52f1822723b9710c921c5ca4625e48c4589729a2446086a95a7489d9a93064849e93f2b65fc7495622a594448a713a2ba9f9810f23a4a69321234e45291528a5fca0857d2f4ac4593f28638cc195b1fc2543c8a095a09f2b4d104d27e6084a92215a5a848aca2ca4c8488890d6272688e9182978609c68e84ec498af27e29cdb46d19)))
(br 95
(k 9 28 0x15c4f88d0d121c40c2541dc264d919628c9f08e28a38d2b31625694aa210eaf82b49f16a2944a8a3172a184ac9f272a384f8a529c12a20c7f1222a23ba1a12aa484c88f08f434439293142cec78871721969483094e5e82ae948e251c648a7345230d114a2f4539a60c95dcb392b2923446592f0a750caba320aeb3e4349f9572765ac6594324a2559b27232c748b514a2e4138a308129c6c8c51a64c4bd1393445c55502b98a38c8c94513a6545c8ad11e1ec4593f286234c90b3b3ea389fa52919211669b84c8cb25c2241026c87f14a14e5193217a2a84707112f1441e883038887116a88b3494c508934440c979253244345185d27e1c48192b1a22ac4092f2442649b87b28a146868d146412e5383fa1a2ce9b9290832d45e99625640c2cd0d0e221c9f91a0a728c1dd3734c5049296d1a65e49e8b8b426449c9650e214a4898118a454e9137081224494a884f2065e9151032ac7195a8e834c890e929c4a852a52244236438a521a48c5c8a70874a49913e0ee15cc90a525e192578b913e34c8f07108d2649d0c5474db1550a38875447f14e4749281fcd94841fcdb13e0fe6884a85292529c275290ee3644791a10e344494db4541fc2648d2425c85a89fa364944fd6f23a454a49674ec0cb2443b88b4ac5c8959b227421d4938c4a44e88d1333444ace322a1a23f8a72924b83f892a865b46c892a525e8688bd11614e6d89f1553642452509f2d42648f34c24a9f846a42594a4915166344ab44446c22c558929222bcad0613a4244a705799651c6488d0ee6885392e4a412e648d11064a48f0e915a4f83b8872cc4ac991210952647487497a4ac6d90d14e6285e8a295a4a464899166358439992e24dc4796a15629c9491b4444fc2b52b2ce246ab93723612a324571474842349725215a525110ad32c3d90d38ce1)
(br 87
(br 83
(k 8 23 0x6a9b61a2948bd13f4348d8688bd1fc2f46a9291b4274950d10d538579125125385210191463544c9a62e6749370e11122744687f2e62f49591b59c3849d88d2cc48c6a92b1d25fc5187f2363b894895a4662849427523384ad15912923d3d0bb2522340fe688651061dca88912da1228a9aa1515bc8f0bb9f68d8e91a68885650d15f24621cd546455492a0621a5e407f21c709aa34cd10d15cc344bd10d1a250c8c95f4dc9e84fcbd11a6dc9ba5210e36cb30949c23144687f12e48c86a5640d1d)
(br 67
(k 9 26 0x24ccfa2271871ace2869588e91a31467d4116b4fc175192be28e57d370e348c4448f091a7e5587093a3068d88e9871565bc9ba5e2561c448cbd13e2cd2908f08f61c359b61aa2544ac6b14b12e688c50d11845e8ab0bd46c9b8af9f623c25c718b3b065985bce322c6446a96726e55ccb9214fc5bc599b62cec984f89517a2741e8db2ec3ec4791b1c6256598db26e8ab2a26e324d0832a460ca889410b39a22cccb99b1aa3a49ea7e51c19270a421474848d18a26eaf88e89d4ac464db15726e2cd1b1211122cc6aa52c089496f1474ac27d2f08f2ec504e1a7e27a4b89f841a864ac9c87f4443551516748c444919b6bb88e92f11e1ac3283911227411d2328e2ac9e8db40c23ca88db0ca2f4cc89722251c1c444a36242558d1065b0e4947f15152436d67167242234e311d2529b891a322ea8189b8ad14224c3248f08f2cc8885597a27e8d86893a4ac46c8b14127c55c95895a2251c3452338c23c8d9b612536c609214a4e16a41742843f8c11323647488b1a22d5110928fe6488a8950e43544708b24c5e95f18a09e2f413cb312e224308a10ee1c6459931554e4484bb155155644950750ad3549b9293441aa95a2a7087092146411a958709a257c628448c228c7d9190ee5cc9b8bd1732ad230d529a2de4e4a59551aa27a9786aa5a132929c225e9b8a6a32072af892a464549da921c22e62ccb495f2b652d370ca1ac5589340c1c29488d8ee6d88227e27a4ad290b536c4b46509fa7a5e8949aa4644a4cca9a11b2f4958b31b6354aaa921374b52f14118a114a6862a52908918e32544dc9691914d48c9e8db40c48c14291a568a82ed1515623ca087125212b38cb79413065ac46929246aa92129a0ee6d88a8663a45ea221aa59cb58818ba3244686a93e2cc458a392e22aab86aade284888ab16f524918959c617a9b8db4756d)
(br 75
(k 7 21 0x3a89927657ca092911a22c1c82546584b4ac4796b2cc12a6aa3223aa486a9a64347486a97a27a1aa4a98a1aa5d4448752322ec69a4218a27c909920d125697a06bb89f04b4848e91109f1a42b85328e2ac51c8d1211ec1e49097a242498909922422e8991213a41a2978931374f48ea062aa948a3895434e1)
(k 9 27 0x7f04a8748d51fd4329640c4581ad2924636c6a9460d22986a98a28671a8e1b68d89f12a4dc1b50d2521949e83c9c628627c9c87f2cedba8e1c6688db1f612950c6b15640c459c22464a4cb1290e159c8f12312b384368b8b265bc8a8648a51aa20c499932de455ad17a68ca094918a23c6daae13911e52d3f0894844a864a8e1c24f8709474344dc51ce13443842cc614ec11224d1d0f64ec6a94b0fe314908e228e3a48d8fb1969585992b4541fc8d84794b4a4db0db0e13444e52b0fe0f48691518a32c345371573ed23038aae314658949662aea093b1b62aea585994750c1ac3913c17328cd494748c6497713e5ac8ea062b8688990d12cc6589111e12654451a7a2464587f15688851c7f18a2248e8130a62942d83b17a13c3592905f36ca192b2ae2064fa5e20622c3592f4644682447529a2246c8bd0558fe2f46892b24236c2ad1b1234345a828d0d474184488990e24c4a490d1234fc908e92824449d92b35448446838a1a46c3f9b2a889b8d611a27c3f91b08d444e31151a21e46c8c9142474448bd14a182364068790922f45b54d2764681e88e4b4bb07f2964349e92d099454488b51b2224354a52ae25e55886a3a2467191b06c9494bc869214dd1905291d28cab97711a554b793f1924ac206cb848992504869aa2cc9085991e38c8d98a25e1a2485a7236434558830d62463a8d3b0e23adf89c96b4dc4b4c91b612f1fcc386b1b68188191212d4dc079bf11a5d84a87916a20c9c8912362365e8d114222c4c92b2ae38c14d0d10d36d471471423a45c48f14743495a2a088ade3093916f256978889763246d9030952ce1ec97a463664dd2d12f26e51d971474344bc2089bade4642787b4ec4bc688db2564cc5e87b2ae8aaee1aa55c8a93e708ee132444569430772228d83b89e22248c8c92b3548e8ab2520771853707717a222688b525a4a4958c5077435390db24c4dc6d947454af92f14727cd3))))
(br 79
(br 75
(k 8 22 0xd51513542f8449c2979f625e194b32ae1aaaf82fa862942ccc9046a56194b78ab0be8882248d28c0d54bcc188d14a5b4fb22257c7f0891a2698c58892ba5148689114a47438a3217a274458a1071294518489126585fd2b23a51c3a9251a6224708bd1964187089792b055344748e12425ac485410be6a8559412b64ec999493323843a52b444474748e11222e5190889a22245593b28c4ad0d10d34c770a50ea234488d9142204868ab0d52245d1210b9129156888911121dcb396d2ae6a85d1114744454923232c868e138c17a4488ea562848c8b921a256948c90654441e49d07738c99)
(br 83
(k 7 19 0x4ec8e9451562e46d8a50994a43048909113a6a8258ad48c2446a91a1826c8a1976095484d309d0ad3848f0ad0fe444e907923a126708cb15a2468884448f34c6c8699826882cc3f87e3b8398770f22444e8cb11e57c2743ba462e519)
(br 59
(k 8 26 0x8eb2e4356f16f2ec17691b2e5146c9332b652c558994bc568488d92664786d96aa88a8a8e0b387e36c0b8bb1cc959330b651c0f08f11c5bdb713128c0b9176c595b2664ad5123a514544d5071244608354a32b45442cea8a46bb8146958d55445587e32e868a59a2132718fe16b474bb891a229f84885148aa9648c4484c9b24748d0d920c558b508e28d5712f1232ec238a34ec61c1fd4b15748c48cdb15614b62cae9a74bc25e48d673522ad991220ea55cb91bf28abb83fa1a2464782393f4ec1fce346428c888868fe6982546a89125a4643a8b51d2344568994bc4983991e0fe8190d0bb38c9c85588f4fcab85d88f45438c8313934ce1)
(k 9 28 0x25e038a187117c5985b10622c4784a8d62acae8752722baae2ec13a7090e1763ec599571060748d12b0ab55c5aa2a0470571cd571764fc8a9b20e215db7147024457252388b511aab89d1162ec2382355723c51d21196718274870b628c498470e14e4818bb0bb2342351519434438c570b39a22d2af8bd29236c87266176db96d20610e9f8abaee10e0ae6c8bb4ac51ce10d124c4f05a8d127423cbb08711e6c8889262862cce30bd176238689723ed6f0ab93a22c6a82aa4ea2257ca29030e33ec3a84f2764749190e2e45189311a454ad0359822522d24a46a8122ac8722208e40c9590d12a518658ae4ccb588d05b28ea18b396628632ce314325661c918e314a2ac5988d14612d7712f24636cb915d15a418fe0ae0474ac689332d61ac658e31fc1fd6d15145423c719391aa468a39515245e90d24210661c4c92f1426d81aa5188e38cb59764ec38c15c3689d122a88489aa22c1061ac5e88751cb58691160fc718cb2662347f07f36c0715d1571290d63f8e311aa38518a123a1ac5e8d11c64382f0a332c99a862722ae08e3fa8e235b703f90e36c8e9570962e53f0258fb52c3c84397636c4891512622c15d573842ec3687f12222c238b95bc890d107622cc99151561aaa19a60cb28d19))))
(k 9 26 0x5b0b9354b89590d21125e84e9421767489136c6085d1432729d93d2e6ac8c7a8e20c43843a561212b2a193a12c8184089d36663c9c9661dc2f4db1251fce11291c23a46095712249859821cdb2442e86d8e1274368772062f436c7f26436c21c184e10ee1766d9aa1aa4a4a30fe364488e9234286a395a1291a263c46891242284db0e927249436d4725650ce11326986d89309d1e4a50c11030db50c608b628c1aa344db1124e868a6e34c4e452a3214a868b990e13f1a25b4aba6e304bd0911a621da90872062e44c89113a6246888d2325685548a9451b634cd117a12c5e4c121a2728c85e9f614555c770db1aa4e9c22ae364a38991463046593717a9485193910d3045298f2ea3552b48c256aa899165254234d527a196484810992b41a69094a08d275151393442052512511a454bd12312a2344cca50aea185dd5111a5984e8d51221224a8aa95a2725584a9662f42529e8ca2568a9c2888748ad0a497a2b41fc94840a3248c469a21e49f88ca8a2844c8c508136424c9121c21c7703b9a20d11826a90e4a839859cd11763044b9aa1b409c770d315ca38990d14a45b12540c0d109c528930ae2da1a0d1206bc87f17a2069e83f90321caf956292272345232761b451cd328657c9fa6e08cab26091112e14c9d9372cd1d)))))
(br 151
(br 99
(k 7 25 0x4b84ace14dc9c97904b85da6e5b52b1a22e247a2a16f4ac4ecbb27aaf85b0772ac3fa6e2244e8931665e4a69312ae5ac3894922248492a061662ec4f497206b38238a28d1455653061a22ec1ad2b51c2d623c689ab2822744acbb1268a9492ce535231a61424dc4f8ab1322bc9295b0c65344b84ed2b2cc5e91125a5e52915b4cc4a49e92127e64c0948d623a562b48886329a59d6f06b474224bd2e22eca392d29260cad93326e25d43)
(br 95
(k 9 25 0xb7a6e594408a5a8618a4a8cb22a23c6d88293a3169f91912907327c9d2922f54326e59c4f55d1d24c4ad93913d2cc4a86d84095d12a2f4568b750c3253126e3a45bcb31c356d1504aa6e48c770a32522765983b96a0ee5b89513a2bcc503fa2a2243b97209489d1223588927c5e8650772e42753709f4142dc8896619c52c431c326e4fd5b0bd15e9184c8e9172286948c551c25c953652b0948e23248e8911125149b8474d92521acc99464e428651d2b2ae1ac2e97945432c871662ac4787b0ee689830e914932d3313d22a4cc2b695a221a49d819c9d256488bd0ee2762f4ad98a256a48264c52465e4478b72241fcb797913d59d1d1491154acad0b39493153905ead214c9c98b24636d470bd16614a488d316a2e4408ad3a43142c2628a4aa22cc4095f2425c49897a324ab86916e12a658659a218a9e89d2769b8b78c91114aca393f16e6ca3609d4f41fc23cc5033ace27c9d494af88a9d222a6586c90e1b212e57c439156ad2b1560bda466fc7f4dd03)
(k 9 32 0x1671033ec384708cb40c4c91b1a22f4564b3182234314fb65c3256f15618a4548191e0ce2cd1d06711e94a6e16619c4792913a264468952ce13c889b22364983f94b09c998479762063d89f0388d51d23243688924c9987b09123c23c3d99608924c5f0954dc3a43ec8f2ec266748891a61ecbd25c1672cc9736c1764b8a4a6ea189ba460654a411c384fb0959f68193711a25c8c9211764e8949b23141129497a0654a4b30ad18a2e96b0bd12a498628929a22548a91e1964dd2316f08f2ecab12b232314d509311e1fc4dc909f68d90e22a40c0941d281a2a6a8a48ad8bb4dc5a89192a464c51420c54dc4b96618a3588a8a6a464784552b0d540d650569aa23c491032244948e8c93ec2064791d1924442d91912e9e8479232a26c840cc524a234368b513e1f6248d908e454319232fe4643f9562fa22a5ac9f91124212c7f1b63ec91a3619646d331dc3144b88d93711234455a3a5e4ad92113759cab911167524285392ea364b29411bb4b4a6840d374f41212f4b897d4ac6da4a24a989330819c233a9487122236c1985b1ac46c6a8d926624c9489d09d11c628be0ca6994351c314599431b24a4584fb11219c3ecbb14333234cab8e92ce4948c8932ca4cc918d9474bf9390bb51c464a1a7e24a3ecad22a13a9e88c9b62520c59122d52908114332c9d09d2b49f0318d64a96703592a9b84a488a2a24d470a3063364771153540ee9b870a465d85084aaca63cba94120a5149b85097f10e9d94b15a55cfb1150fe9e84a850a2a8d88a85d9370da2748a8632844485312e32c9e8e618f1924ec3ec4c93a2524555f24625c9f2e42244e8af0fe444db0a395e2d425899172274398970fe1345086b12632c6c92931413a4443388d0e61dc3c8365050cb4a47f52ca99573a64e454c471b324c1cc508ad2ae2344c89510e24dbf07f1b225d371f61574a4c11394f46bc5bd434ecb34acb7)))
(br 155
(br 95
(k 9 22 0x2cc1c6398cb0d22045ca42242538c0a7e2423095d099abe51d390b332417a8e9b2274525150b38e346c648b711d0972f45691523632d2513b18a5c5571295dc2f4e908b4e456c2b6228ad22c9993929227657c659494f4314bd09545422ce92528288d95505ba0a74939252a089495b0b75bc999150fe274a091d17b55c8d966958204528e12665acac871474384cb1922749888f1664a4d1051d1d46c51d3328223c6594b2ee23ab589da2a2dcac88e8a3ae25a4ac8a52964cd252724a44ea1a099b269297b2822b4bf88f2f24acab8649964f4364a89554ec9891540c2669c84c8bd54428c77314a08cb40c4088b1515bc50d29129344315210bd206504a49751d251428c459811d2ab8cb4ac4942552b2de3444acbd3644acb793304898ab8a1a3024ac29cc54741dc5e95a1a22b4908908c22dc7494923a2ba8683089caba47567256a383a45e8c54144096f28e4ac8685e9c22061e45b90d25419c8f1554744ad2910d504494d12868a84589116a12a578d938d23)
(k 9 27 0xaf1c20765bd0d48c4351d1155049e857a6623a4349ca3611e246869191c64f46c92d2aeae823c3c87314619c6c95748c810ad27a1389d84859f26638cdf9af38e55d2354c22a5781cc868ee264519152a64e4aea4621caf8fe5fc47452c74a1a21a6598f25a55c9ea7e11e21a8e91518c1973ed0d4a423c57a0a0fc1d20c265a4655c9f8ad2721ac8b11b1b24ecab93322a4a4bf9532cc57c4092909a54ca390d2462de9d8afaae3548e87718111b2ae5851d1764144ec8ea2a4949c89d9825445bca38d518a2ec86a46504495290890ee324748c122caf05f23a9688e8a71164ec578325711dcab94120a6c83f96f282474b31770948d927a5dc6a8d323a2cc4b95715ab79162849693b11d2bc8a85f0fd2b0a70d3284266454a10fb4f4b894111527694850912478b306b14229d2b1471662be949aa20a1424148f5244e4a488a88d23c9595b27a1ac8d8b33844145d86b27a5fc709491dc7185b0c124a2b45b87711e464a488928221c305210a746c1c6918d52ce1ad791d2236ad8949f625246cb5a7a9f8a3a5a0e129cbd029d392b208d57c6a97611a4e85da7666c3857f0c617638870a7a4782f2ee51d030a72f55f2b256ca994111e5ac598771a650c718c91232367085b13d3ec23c384af898afe4f49092513a82870a8221d0311923626691a9a0538f65d4bc9151825349e96b57c3b8b3a86a389092b5bc948b71fc28448c57d1b1425395725216c5d9151f64ec96a3a12155446d0511b38c46cb711b4344154d0b73ec43871a7a27a415290a394d2548692527a27a1b548ca7236828234191e4ad94106d4a429c6b0873ec9689496a23a524e592b21a1ac5594110e2f4aa89ea524b4894e414e9193b27a818af8829c2464ad9412d651c0ed3d1a621a5b87097a16e3589e9122da9494324a8a85090514729c51d031f6564a69410892dce92bcc7))
(br 99
(k 9 29 0x292252418a712b0b3a4611695a865ac8d8892be0b60b65394d10e2ce8d97a286286418a612b5fc4e8a72523582987d8d65b8931fc1aa4686305720c358db1672dc5d9334ec4449d92340c2dc16ca705b1ac2f16d0a494eafb1e0831568e9411f65cc2d98f126ad82d43549d12a2649993923625c558bd1262dcad90357ce11c60d625259c2dd1d13a2ac2d9f64e44a5830fb4542767daea0e3286ac82dc5f2eccb98f2be12a8aa4602f3ece9094a469089594331656ca49313063a5570e91aa2549094e17625c499231fc1ac71a662864ac9289716e6d814ea1a4612e9584f03fa868a8931c64184e92918c235030db2425fc3c85f0ce1ac81939176242748b71a225c558e3384b593e0ad2dc708ee22a1123844547f1260f64e886b262b2949060cc4ace30e210d20d390b62425644489d29257c9987f0ee2625389ca4a182868d2a5627259c870774542564c4a72ce6da4618c12b254e30c21fc4e9972864ccbf93d22a57c8d96e256818ab2bc14e67caf2de0ee8a83fa4222a4f8450b62527d87129a63c3eca189f2564eca084507f21c3894d5fc25657926256454498d66981069094e4a4968b513a5aca69250932dd2916e24ca494121a3a4a692d3065aca995b57405e53a721730cd6f0e125a24c8e841b4e5d84ea3202dc2dcbb1b619ae607c6a4a723669cc3a568884e88e96757c4e583176534ae96b2a6a18b984aca757c99a761063b84191e2367185b077071ade21d4314d2ec2550d0e35244ad3913929c16e2b4ab92b1821e49c8b938c43ace14e6d894a4a12138d331252ca52470a0a1392ba4148692538d1916d26674a462325589598b292554a68e92b259cd398731e5acad953306474bc96f13920c998e30b61ccb31391052b27185ea361431cd2108d51c5d8e91aa56c4153d12950431818d774444e53b3ed3f)
(k 9 24 0x4f9671d222cb7286184578a71a23844a47f0711161843f8813644a86ca421c6a486d98a1b2474bd17351c50c71b161322bcc789293a1b2748b799623c3a4730c2574b5a1a0ee2d4868c51b265450d2528a2e5190d90c90fe2ae56d3917a3644e892a961b2889324f438c33a862c2998268e65bc1329290e28e4ec9c8772465685686d93a53891929276246a38ad0b91b28893314338c364a709d11221c368791164847086ca229289684ea22384730a71dc1cc439111b25a82557331e4744a4b524650d4b08b4e4b70c90ee272364591454a49993d09d0ce0bc909331061194109d16e2f50d14b4742524e88921c9899614b1666c8612ba56c6d9331c2444828912721cc9e8b915e2b4529d2958a39491231dcb89051922f4314af1554f48e8ad09d32c0ad1a4419232742acaf0ee51c8ea662ce15ea38b713c2642955d11e32c5b9c61d24ac274db25232c5b91d0e6538438b72d459c38d052461225392919650451cb74e422c414b2a7a4c474a2212948ca28c92322dca091d222234458790aa2745a9b28d8889252322d4988585514cc8e892a8a1b23188c90e14c494a29312342b53d2da57c274c509298a56c5ca720649b2a28bd32c4744793943503)))))))))
(br 115
(br 140
(br 108
(k 8 33 0xb702ea8a0531d4ab0755744e8653044792109ba062fc5793b27e3dc999170af4bc45d1d0499025d8b74148797109091d304478b72e248d4d14523a54c9786ba2e1c49294d41c3491509f103040a768393f2464bc829172ec578b3116174a50534a52ec5f8829024a8529490a5504ad08f1464f5753064944d90f0fe57cb2aa65049d89d23e166818af97e1824f881a461ec304b286712e1eca289f2ec12a90a0e47428a1664a982175170c113a9f8108912421eca50c088b1822748a91e578275211665b82948f2826048a91d24a5449184d0ba154108450d21c49f90313e5699203095a18c5c8ab2cc4f85113a154328490e22548a92531a5fc8787b14e41c919651822fc4745d34449428d0514a254488ad22a8d90d)
(br 123
(br 130
(k 7 26 0x478c1244608a92b44b8af27211e2e86092a266d086397229c4d85997e24aac806259982b589f8c71362ec930b350c524a30c72dc2726384e982544498755742cc8b14923a2ec9799618e1962d6a7a721665d97f1221668e8ad96729c4da2e272294ac8b72e25fcae8a3176494a494d18e4f821cc114e2bc549751722ac4994d2a65c42e87116e28c8b94f18e23c99a4207529e9996f3161f4af8951465c44d8a52862ecdb)
(k 9 30 0x2a615331c8f90d2ba342a28e14e417e658b74fcc693d16b2eca48a19b6176226a19370aa909310c915e25cca8b72fe2ac5d98d27a224a492113e27475137226608b88304e109528d532f615e4b9211826489b0c92dc5bccb1722ac1acc7081194548895d45d95909125a5d4534c932225a688a6b2a2a6a88a88814f43444a8972de2ac5d89698e70853d5d674a50e1176122638cb30636d250c90a554c930af0a996f1526348fb5a4e4318258811d44e96626c2e85996e24c558bb1966546d84cab28a88a89c94aa0a5e2e215e56ca992d16e514c919649450d3913126c538bf0c720c31ca997659c43c7091528a1d468a922864f91321ab289c99312227cac8992e2196a298124a998384d109c89f23c9b9a117e2248a8529c22744184ea4a638751412ec4942656512a514c10a51c2568ab8898772549c84c8a9294514351211d42a8a19461b63451513711e2b45b8af4bcc948c2547092f1322bc528909451844e89c912132325850ad0c115a25c9989f099116ae92d21aba8ea1324d86492f1825c823e63a72b282cce115256ca70ad25e15a528811b629c9690d34444c998f629a5d84c93319347c909310a54bc31d2d0c92542cc53d1353427247d6f1d44b50d32c11e528ae9c2182648a7655170524cb5ac5587f15e2dc4f86312f24c418bf1521945186094526e998999b627e91897830a4a2b4d08cb1660812b5792fe1c214a9fa7a2b64dc4f97f22e24c8faf62dcc71712a25943a9414351d))
(br 138
(k 9 38 0x688a909315129e384bf8a924aa989d1a232c51854a3e5743f8bf32455a5e29c28c9f03998e5b8648d540c3244345497e2dd070c923e41c3a96f20c2ca978e11b649434475132354a295d106434a4a36057848966344aea5e6490323e41c418578fe1e46587d12527a4e81a24e93d262384ca891324bf12d2ac538a96a42a46484a9a25158d12f00731a9790723e1149e94f2be648b71361525191e0ec2494509331c65949206434558790aa1944f846ca90ea6a8bf0fa152538894e427253ca8a2612d5c44085d11e2acca8b3344ae86aa3e2248d846c325031d49e85d342654638a91125145f8a74eca48912b440c3e90d2a6384988bf12a2446d88f907324bb089892a9e648d511354465863a6e29e54c9b9c20c74dd5d0db47c47d4509b95e5744093923e2fc708a7344565491451f43850d48c1d49b92f35c0fe5f80fe4095a27c26cb735224c07f264a92b62fc56a72638a304385689f44cc727a62cb59311468185fa92236c685fa1a2725989ca0e2461468d92f3525649e93a05f8ba408ad35c31c388991ac28c979132b24f44499625e3a813a6a9392a44897613944c9b93126657c9d91f0d65ac8d90732a4bc6d84990315e524868db13e2ac4485504a4895927a6343a8bb1ae3489c89116e70821cd525e18e3593d2ba2a68d863a621324f899a3e28c4e5070479265fc9e8970aa1ac3b89b14613e838979512fc9d9b62ec2bc751960a936c4cd3729e4f4d705d2dc36c2bd0323e31c5d92f16e32cb3325411390ce2544f8a31662740fe6395a29cac96b04e51b44c599b613e2b4b731a1d46b8b597632d05)
(br 143
(br 106
(k 8 25 0x166286565075143da9a9d95b14159cbb266167185230b95b4274750bb28c4cc635671fc10e28d4d26650cad0bb2b660c99a2e2a29783c850497976a68d122e9c8908db35c2429793128a48cbd88d8db2469f93324c25ea69592b648c2ac568a91fc6893b22eba853cbb08117256ca699f5249f98328628c639592726052d0ad17687818d50d3b2ea4fc6d93112e66cb3a8a45c568d72e24e448d6d23624c5194e0bb0f24092d2ea5c470965196344ac8c70932a45294d12a1fc31d2322e8683092d1322a456939172504608cb13a4bc890a70a728c6b8599b62b44b851996152ac8518db3242cd51054982558791230c224cc714d0814b4655492be5141dd590c128c295512ed1d)
(k 9 27 0x658ea2e4b38bb2861725489f05347545ca489f1528e8c796b2cc9f90d09f31c25e3aa462ca3049b855166344a30814842824c91d1a21321ae43c498a334e474c591b594c10aa1a4db17e28623a6d91b13a2364989ea2e14e384a6a761b6918ae917485450cb5c428245c9194d0d25744b8990f2a284c9b6286598a198e1822a832aea3445f8154c1282344488894745192f2e2ac846d4513227c568870aa13a5f8b31452ec9785c9466484991723a204a886b0c729a544518a908932cad0c115a538448a72443082b4d13843447515614e324b30a30ee4f86494520e4bc638a321a2ac154ad2ec2ec6256515a4e883886a7628c8d8991c28792a2e65750d10d50cc48911024bcb788b36c5349d0d65145384e8c934429c8f0a32cc2e84895a4dc8d84bd3910d4749694511d2825d83f8a31741c49d07929c5697e2e20fe6894515a2e4bf87511625c8b921126ba84b4bf23a45c2a25f8a336c5c9322ba4f46497f09f1454cc9e94f4e4a684853b12ea18a193a2ac514bb12f1cc458b309916623c9331c2cc9c8990a899324441976484474891514f4264a328a29a4e4d10c75fc6488b13b099274a90830992cd0f13d1d464c4bd6b23629c9190f146498639372b42cc8b8931464857532ca5))
(br 93
(k 9 25 0xe21223254d0ea1b69799531a5b448c8392f5743c8b291224692892891aca40886a3a2cea28648811122749509db1a294a68c908927459d4512a21a8e9aa21a494a69450c9254b71371aa8288e8b92ba32c494bf28a43c9795a13b2a427ea286a89d10e59a7e5acb296f2ce9794f43c4bd5d2e61aaa99050cb0c68829aa21c5ca5e564b316741c418a745c3548ea1a1c2474828ab2a621a6a8c928c2cd370d52b24945686b13654c3f9410af304354969390d645d1d26218282857a6e53c50c9b9461074dc4f11d29d0308ea5e24c9293920a6388194120a4e49898b2de2ac4154916631c70856a3a4bcbf56c2429d8cb15a204609452ca4e49292f20a2a69886095625ea08a4a3a31c45d3713b27e5449b94f22e48498852a820a6a6a06102182979c29e8414a09535ac9b8532de1fcaf86b2721aa6b94f24624a4144a97e1063d840c6a8f6538a79052426586b9170f696833e5992d272474278c70ce1fc5595f2ca8b8d70f6494a894f17e9782a4d50d545c325a927235c4e54141c27a4b4a295124a41c3aa0641440d370d74fcb88db2de53cc192f50c53c838db2622ac9686b28657c829692a64f44b5212dd33)
(k 9 27 0x324929372264bc5186495a22422e569c214aa891d04f304275a50cb6045345295214e5993908ea2e8287093924a2e44194d1b6594ac91d18e81856a824c429c818a923a36c4b493262484a09ae192254ca951152534ba96515656c6b87f1125244986249d2ca5294127e4e4828db46c34464856d134e4b98bc88b8b34f49f9592a6ab8ab9062dc2de8b8c732c4e481917182b2882a3623625e63ae213e4e54f09fa8245cd718d24440d0513e4dc9f9211822dcb492f4948d8c914120a1dd45172206a98a297145c514d72da24a4145b9652362826b95914a9e93a2ae4dc9792517e4e4a789795346c9db360d725e594818893369e832493634205250b74ecac8912728389d856a2e11727497ae22761cc8915735d2d16712f35c65a3a13132c19259cbf1525b49792112535c9d48c1266085c9aa20445ce12e22e29187d2b21453044dd571b68e89f96e27e658305054c4908819530af4745b96615a474aca86272838919ae53a66282594275050420d4879311054942a5392ea2b55d))))))
(br 112
(br 93
(br 125
(k 8 26 0x5e88123a524548b32fe494db98b2dc28d432b64cc338b32462468188907e24a5691d2929789ea7e17a5785f0770fa534a28ad2861468188312329c234af0fe28a414a9126608918b314650c4d8a710e2d4528a10c119c5ba722864fc9c86729240c9f17f0ad4bc4989710e27c918608ce8f83b8530ba19c5b8ab1421824f8a516a2b5110bd27e48447c998872e648c41893272a28598be23eaa894aca1fc294a911f1254849f09f414cb0cb15e27d0d0246a78a2978970b750c3c8a4ade5fcb99331031fc4bd5f08359443881ab622259891aa623a7b85252f4942f5290a327c4bd1f0b324625e818a913e47c99899a0a9f851903434d5)
(k 9 30 0x2ce91891a9e4149e8f7097aa6ad86b494bc9550cb14e9093b1262a48b8499250be1f4b994d4cc4f897a0622e13d2b46589ea5227427867182978c70be2bc4f8d52cc196878d525e2445a8a115a18ca712e1ec658572be474278438e619c4749f15e5043597a1ee6389d25227a598a92764cc81a8605ea4a29c879362b43b95f15e1ec4f8c10fe2466588792313e44892a765549989313a2a4b70a983549b48d2f2fe554a195f02f9ee324ad8b74fc5653318512f316bd93d2765ccad8ad266534a193f40c48c538a99ee2345089b15a25e5ba9e0f21ec318b72bc2bc5b85f0fe182908d618235456435a5e8b86a9592863dc6492510229e6085f14e28cb310329a5cc999250b22b24bc8a887252918f72862cc5087b27a1acc7125286292a893332d3709e8a351cad91525217c5495f1665044f53b1ee1fc9991720c50c28c11aa1a422cca69aa5144849198e13f48c9699625ab28b29434a48a85392110f28c9b8b31964fd25087a9a3591743445c2cd292e624aa489b11731c3e9431aa0f64f92315688848c10e60a4231d372ca246a88cb22a56c495332224f45ad0d13e5f8568b52922849089fa52454304908408ad50c5494d0f225c498b514a4e450a8a142978554ad9828b89096b2ca4545a8a52f624c9c899a7e558549920ab305110998ee1824f8b30c12043c93a2426388b85e98e324c78a92f62b29f89f07321c20cbf36624a9085a47312e27c638872cc4dca1ab616b20c4f4aca9257cc59375fc484931a112150dab0a50c72424ea22242948484b329214c49911266c98d589348ccb12d16b2aa5352111d4fc9987b93f4e414d9705314d19444a8626e4849f90e286568bf92310ea48b58b345c53c9993923a4548b8ad4442cc9091715a979aa126234488891732f253444ab25243589d23a28432d234351f))
(br 123
(br 106
(k 8 25 0x48c5f3444b87321e574278928c621e459530fa2545552125e24c29c909562664f88e9232527d82ac878810ee54c5196a22c4f8fb2721cc4991e15e4185389d2e620c498c10a74851f1230bd3ec4f8abaa6182a18d11264bd3f0a194d29e5e92111e5b8484a32a62044584195248c5693916a3451312345c0da47894a9e5c4908af2be5249f82443a93926d371374ec51c9ca5e45c9985488f1024181cc8f33e2748988126620c49a3e08d44c9f09327e4bcbf89f28e4cc1d95b29253c418961064dd1d09c97912a62c9ba26344a194954cc7)
(k 9 30 0x91a265b8af15d4bc4e5371372fc4dc670a33ecbd0fb5bc3ed450ca23c1f6908b31451156a52f0b3352898831211dc2dc4b8a912aae85794215e9c8b9af227c5f99247c102294b393315e224b70ee2cc3295510623c8e8914942cca995a1462fca985e95e1ec498a95242fc9497d2de13c4595328a24c5289f0ca17e5b8439522bc5989111e5388a8bf16e23cb51371f48a91316654c4d9912665e83095a1468e97914220c4945b91217a8f89f14e2d447921126558a693a17e2a4a989f1f62cc8f8a99224dc2b52f1922753f11d13f324918b52264544e8892642a45b89b91311e9290508f15e948a0929324af8599530b34f45b9234bc48c4e444a6e3d89292f4843229297e24aa48598b74fc4dc4dd2f4ec23ca78af26e525550488734953312520c23c9f0a90bfa724fc48d7125e224419432644989f2424a51f09f9320a126439a4a8e98e23e05923c4e9290c61cc1669e98e978b50f655453a2e0af2de918296b78af17ab8a5e19ca292113a324be9292a611e9e93f0164bf28c47c8a9252461743d89b4bc5d4810a324a3384e4a34a537155122242579233ec4987d90624a4f9330578a92cc998970c911624d2328a0fea697d10627c2bd3b146274af9532b415e92a1e1461432fd3751c4a51302b4b329657c8785d0f6978af45cd111309d484948ab14e48c5e83d88325224a898930bf48c5bc649474842427d8b52ca414a294d23a4fc3293e2790f26621e31c9fa3e1554a429cab8894744f856a262548793b1494cc91859a5e2fd4b03d12f5bc3b9a532647d1701dc9131c3e8a998d2cc594bd0b315e54c1ea2e0ea23432a7a11a2084788baca4c8a48320825e5294e41f4254b313a3242ba9088f28c5b84e93212a5386391214612a538b72f429d171491925ac408b71261d49f12309112c651cc4749b9210653ec2b232a3e2a65b84aa4643c949132a4c1))
(br 138
(k 9 28 0x1070b34dc6583aa3e6489f14e0a93249d45c4bd132f21ec4bca3057a5e818b724a6445544fa1a2365f889099354558899172e247c3589d28e5549293d12a6a4508b72d414741ca093d0b23f8b326644c8f84356b32cab8ae94e1968b8918bf15e2cc9ea5e4e45741fd470cb3249c91746c25c978bf15e2545a8a9104142a38cb2722e8978578ea29c86a0614e6a848c9dae22d45986b0ba29c48d1d64429c6a8b38b32262ac3589b4e448859992a981fc4b89f2849c84b8b3272148a917e2bcc891d2dc1966a824a3a2bc1249f12a4497a23e3548888f9965c447d3713d4bc298630b392f4dca2a462465555d12f27a9289e897a6ea988b89192aa785785cc752545b86b2cc59c4a8a9a7a46c5b89f2ba4989c91b13e2dc45ccb414132979552228185b925075264468d51524bc3082a5671fc4944c9220eaae84986b27a8184c95522440c6a95628e5548190611e5985b9a90ea574ac92d24a254c89555c413e449911421acbd15d13e504998932723548d91f2e20fe558ce1224e44f99628e1aa4f93a11b24c5b82a8952065cc7524a1743389f17a64a262822829692920646c9286b22e5149da1a23e48c5e91124a44caa8af1122cc5a90d2fcc70891033245089b0924944f8972a611e639230bf44441c9318f2d41ec24c41cc90fe1548f29e1cc248830fa1423c88912a2044f8bd23e3a85789526e1929e93a14b27c4891d12e14c4a8bf28e2f4a714743441d1312a338970d6114418872a653c4f93b24623c579792aa24c448a912213929cb51234441fc4a9921924e94627645c4e96619224c5e8830be23c4d83c9522263f8490bd28c4a9230931744484894e2fc28511171274cb0b508725e4d89714610e538930a312654851a1a23a8386593a20c1268f90725221c9f02e95620427c931962cd13354d1)
(br 143
(br 83
(k 8 22 0x12509496a8891e2f49f87f2868e9172522544193b246564a387f12e434d50b621e27c88a422b645848c870f61fc3085a91625c8b8830b65684fcad242444bf0d12862b4b393d106434549212742cc90840a525c45691d0931aa8b8da95229660d9b08ea229989993f23ab384f5172524dc5fa721432044f8bfa2e5e852c838d52048b93f2729d85494b27ea383d91748cc1159126106398a52464445594715a1843c87f0bf2a48689726413d4ecb3143474549172221221ac5692617a2e827c6b12a50c8884b4cc2cd0d13922e444878f2116244bf13f21a3ed230a5484cb)
(k 9 24 0x10d25e4b57123a2788e8ab52c328d109f5fc304730bf51c294a38a915aaa85585495a51c338730921944c87923a3081dcbd1826a81ccd51524b848955125474508a50ce27c9698e13e072514868652cc9e825489ad6514ad0ab166888548b30cb2b4830ac9112cc44cad11aaa865883294919474449e9590961ac4788d0f221c3d9231822845289f09f28e2844a9522d4c727420c5ea1e0973544087709e1664785998e0ee4f9a11422f4444979250f620c568bd2942e856a3a15a9190f28e3a89184fa66152898568ea1824192114a6493905988b304c99670ab0ac094a111b23ca8863888966688598d50ba2e68892310251c508a513246c868ea0992cc9706096651c9191b22645cad0b313e52c4493d2522a255a3a16a23c2d9211523d90f1390c14445689f3244443a86523a46c6a90d15b31c2046449d21a46d81063a664b87305f2a4879290551221cc868a92843444488d92d2b454b261f6919961963544b90f0ee23c4f91b0f24846497321a27e5a85a952839260a92fc2a50d13e48413e5e99617a2428991617e22d8113f4e459c609aa28e17e5588b22221cd1068a366482b45497e4785f8a61964352309f9963249d05e99635429873106324a397314a4b84f495043996689132422948692645c59c328531062544789791b2a4508549961421ecbd07708325c5e85325223c919aa2ce254a28330be494c11a92742249f0a124c294750bf1822f48b31c7f))
(br 83
(k 8 22 0x15a88883a3a32c41c8ea4228c2728b868a069b8fb11150c45d3b2b22424748312d2dc485251174144fcbf143060aa69b8d52ae4441aa2f49b8a627c5f860a8626e244568569a22646a88b28c9da4a1065589b8519aa9c81d5214fc4e49e92627e7d82ba879461e45f98127a52c9ba5a26e63c24c419451563448889f485030839373049d0bf05e85e2fca324220cab84da861aa6089d1264447da46a388b8bd0953041ed2125a50c27d1d13f14c1ecaf039982c98b309555c3c8929321172747d91132c28e909aa2062b2908d529e5248ba0a20e20e54c9f2dc554564909f69188e8889a25fa6617a4dc5a8af1a25ea0e32c9993f10621e6089ea2e146548fb0d12cc50ca593e22e8e82aa1a09f50d210b712127c2c87d1f61826592326e4945790d09d2cc1a88d152aa8484bd19610e6093916a56c9294b27648c50ca326e45c598fb35441c909371072d4468a32aa5741950d2fd29)
(k 9 32 0x20c4854110244451cab20a22632d1b0ab166484aa9a219664889a2e1f6a28b38d122e27d1d013d0328e48459a9e4748d95f27e5245798e2362bd2306aa5a324be93727e54ca89492aa22253521052a42355411135949d84456b0af41d170c9242978968599aa3c8534fb14144d0511314f29a9092f20a4b4c70c72428d8978fb51422c4dcb32aa4b412aaa94d24c21d210b328c554af2b20ea528658a346c31d470c116a31cab1212664ec3393f25e46c31c33a8e2a4b711b18e2a417d1325a2b4555170955b4a284a9820eaa09929e87d8209969190f2749290d17a0c5a4a89a8e654a5aba4b45194d0bd3449e86515e2bab298514b28626c91a7e514614b51961064cd550af0af2251708918232c8b95563451c92a3a25a04f8892dcc8aaa2bc9d1a22a4a28651561648e88117a9089f9251131aa1942992310621c4696d17a26d211072bc5191743c31c929551560d515244a2628431cd124228cc48cb29a8684f860a265986089b27a2a4579650d12ba3a9924e45545549f1962cc5753923a1828b89e8b31aa32cd109ea7216a2247528e4cc9f91b23a6388995543c224468c70ba1d50d0cb0ea18e5a94222e182899231024fca290f15246c8399249a52121194bf))))))
(br 91
(br 134
(k 9 31 0x1462a46a8a513635ca8a3a494aa82694a0e44a8ab0a2484554752625e4b8892aca354bb05dae25a4aa87105da3a28e7d89ba4625c9daa217524a25cae8c751d2115159489053ae2968509722a24c85293a2a2474c489d3024c4289792e25954d17f1b64854116628e43c9192644c17441cdb13a147284289412a24c49b95f10243ca9a2652c4743511323450ca304493a2cc4093108936cd70c713a1e4469311b6126508971025c89b8a70e622c8981911a25c4d85521e27c2d8411722cca687f079594bd04b8e22cc639590fe2bc2f2449461f45d85d0d22349889317a6a8ae93116a2cc5390f142564408449f641c4e95220e1544b9731361c4449130921e44089313a2ba2754d1429082752514e5fa5206852944cb394f51c27ca3a824dcba891ad612c5d894a723064a50713735c2644a8d717a9689492332c27c899aa2be2eca90cb9529885e8d515231c988a11962fc53cb34ed150750753546588f17e4fc515211371aa5bc4c91d27e54cd71652748794d46c03d98ea185f4ec508990822f44eca194e2cca0851c625394a4a88aaa42296af94514728623d0f14365c1c4909252a22058514f4542aa5c89513a2652d02f98e25ca894b19c3553144c0c715e3a8bd21e23d1308f0af31c7da724d83397e25250454871142282908a3af2226aa89099728a63890aa64c4a683889d0862fc538734ec9f1434fc44ccb13b2ec43d1d3dc494c687725a1ae5a89728a5d44495914d1244a51d0790d22a2448485251f4b891d0b29124085aa8a2342042889207d494451511022a81d4b90d4bd1292422045d14d102ae890881274495150114948a2a89910ea45499094a4a2429191b23a07326e6b88d1ee46ca322625c8a9591c4102908bf9465d84a48128a4c4468a6925484558f72262cc8d899284d9)
(br 109
(k 9 28 0x26614346c90ae64cc3193a57cbfa7a2369c93b0a64c42863aa9e1dc5192d22245435c518ab0a616c4594e0e62fc8a88b27625c579931465ed1d0d74bc4f84e48914f286538411292fc4a4670c0a9e5745e9852ce4e4d19330a61fc9892f1526b8770a745429d1d48c50c29c9888913a1cc97a464545f8929ae0f74946723a4f49b13d152264298bd27651c918c12621aa44a1e09d43cb391d13e26c979430ee2fc9d8a71ae59865c43c5ccd712e28ecba520e2a88a1286448304508951c43d0508ea3549b0c71dc454bf1290a11ae51c9895112a234ac911266bca7a05e2c8264b9182338448c112e254528a117a3582a4c12a22f44ab4a2465442251517e65c0c94f286234a293125a4cc8887727c4f4450c1484a68b30265812fc2ba1e8fe23c1cd330bf64c4f4af15327c4cc772ce1120e26b8c74545ccaa93d2a44d83ba9e27a2e49989e8e61846a8ea13d35d0f12e4ea261ae4f4c594305394d1829196b2664bca0a9e17c7b93b12e1acbb0a72721ae13a6a84496a17e538550a11aa2e4750892f44ba5213f14e5aa3a11d152448c62521aaa9a2a13a50c8d83f94e51826435c9d13e28ca191d0634e454a5252c5e8953043326b89e95127651c891293044a46b9462f50f04fd2913aa18d52825742046a8a54840fea198228ab390f0b544418d932724b49284fa7625e12e949462d6559152ed07)
(br 144
(br 123
(k 7 24 0xce992519251425ac6397628eb98b32a65e43256703a95e1fd551551924b497aea2e25bcaaa6228e11e649292ba2a53d15514d14330aa796b0d6649912f22264493d0962ec82abe2ea4bd3b14e11226c44d471769193f16b1aa246a19052762264fd311664bc2cc478cb226928a743c2aa495432be51c9f931143136898d52a62cc9f08f13d3244a8bd14f51ca98b327e29c6589e9523ec9792513e15244a66252246a297e27a5cd1d)
(br 108
(k 8 26 0x889164a4494a1040a0e2a850b0a53446883aaa2bc998a29332a64a49f0a195141c4085d27aa084fa3a4c441d3727626e9186093b1562745f99d2524dca09234bc26eb792546c4748909293e554b90d70508e63a83a93e4c41a82ac7526e46c9d9453024589727a0fa3244491b2b2155255d426e5d85c93e23c2192322622ca5097a4a224225910892945588111a1121483a9722369889f1251728784699d1362048ea465e85453729e534ac95514622cae8972e62ec5f8931252f5050c921e284b59312de27c8294d2764fc9791d17a4dcb3)
(k 9 32 0x12a08b4f4752e46a86aaa65f4b9a0e142a89450bb2ac4f48d15220e14741cbb32441ca504f94e5e85dab25c41965d88b18e2f46a9852ea51496a9a15f445130a507d2ed410a3a8228a9e9251462828995917a23c5fad614341ca09122869886a83aa7a9b8648a72e257c6a853a228d841ca089e8a725a68d3f1124dcbb29631c8da3a13126ea3a0a0cb43cb393726228610ca74ec4f44953b23613c5e91d14e0cc5189da6e14c4991313e414fb1511124945595f27e60cd4851ad61dc3ed53126136988c115231c9d94f4bc474889132cc2f44dc2555114a2844496b143474bb1474ec50d2d29a44d230c10554b797365c51d313249f92f0f6a68aaabe276c28bf0fb4f440813acba4a12ac284aa7a8888884e9764bc9b98550c5c49694e14212a6489e9828e89b8fb224325410c68ab2ecbd1552e2564a693b2824bc2a5791722aaaf98514e4c491951236474d514712e4bc888812b25e45493d0a935ca088917a50c29d1d25a495750198a73ec4f44493a2e4a50b78608ea2ac5c8bd3ec9f92f15526e8e94726214c5fa0a9982e88d09d324878a31721550b953c9f2a215c3f9aa18435444cc71d467441cc12241124e8c10f21852d09d2cc24c530aa98e4d88986a0c724643c369135557315d4dc2251d0c726e9e88983f9aa41c7da8a15f5548e8690e24fc8393d08913a4749f9452826093b26e1e48b093182408898999532864dc8ea0e14c5c95213e3ecbb143236624a292d2461247d91127a2843a89b0f2224112458a9304598810d532ca70d52f450cce91b2aa31c4589f0a624cc48a1a9e3544cd111112cc3ed7327e51c87a0a2fd29)))
(br 159
(k 8 23 0x4c5430ee2751b2aa29ca78b350cc88a916a2bc888599b227a2a4c10a924a45971054a863dd310bd262af88d8b324d0f11b1ee54c888d525450cc711b1669d86ba8e4dc3dc5091128224c4e9792aa2a4ac94f312254978d948c26e4c46c8af25e8d8828b52b2c089518e53c498b31813dc3b9471769981425da1e4ec999372462fc4c859937364574892ae2668d85595e24c364449165544949d0c94c4a0aa207314e2ed2315a2543187f1122463b97f13335c3588b12932c32d3b2a624c494b32be4f89b8a2888a7a9491b13d3049d94b0a54bca08a5ae614e4a8a7aa22a6928aa9254cc13e948bf22d07)
(br 99
(k 9 30 0x25e0a3af28992325e7b84095a11305e9496f2d625482b1e50453d4d1233245e450a2a1ee48d31089af650d370979ee59911065d7f44c29e7b8ad50cb98549661aa4444a53d20aaa87d9924e891891a5e414408572ec53c53cc887725ea794515625c4597f3121dc96b06494358c193a55c9887f1252b5130a795d2725948a92544c4a9772de4443fb0a226324c099127250422a899814b4988978a3a52c4898aaa5bd3d09ca264c4599435cc2fe7d845a9e9d8564fb25e5d8ba8fb4dd5318f13d286644989551165cc56aa68d83ed430e64b49b92f57c2a65e44e4a7b121534a55544c9184a57b22255c9f13d62c53d310a788f0d6564988b31965bc3f9054a47bae62a64a51b14f272554b592d1ee23cb9b2e2ecaf92647451ca98773522843f97309f07f28e5ec3cb3e2deac89d0f71435c45095e254398cb0ee9187ba9e0f748c508972e654c358b30e61dcbf88f4ec828c8889142978449821f69e91113927a8d89192f32e51ca79052364995f1972364bcaf94f2865cc91a62136414b586b0ee1ccaf91b25e2cc9e9434742de8aa6e14748c9e92f1363dcbb59c1471ac889371922ecaa9532765048e93d2de57d6701ac7f18264c65abe27ca78951ee55c4b94325a0fe8987711554c559f61f65988995323c9484dd5f46c50d2f0fb48d33)
(k 8 20 0x43c4bca19b224c9c89f08f59c264bc89ca7aa78a789727a7d89e9133dc1f625e9ea525d56f0d95044a53112f29e3dcb789d2228a88aa7627a53c478f713e2543b94314a444548d522a4c4a726e21e262918519234a429cbf1371ac4a52f0a30ab0fe9291b0c62fcc89411128380fe519424c45d8fb4544a40ea35d1563d130a32461cc6b93d3221ae898b915a2a24f891a62226879051566c83651321e5989491309b51c21e4da5e3244bc4d9f645444cad0fb4ec5347da4628245891ace27c204bf1127ba72364978a69764dcb38899230ee2cd732de1f6988a727646c515471371374c4a7a2a26e454a694141c14d6151343c2cc614b9a262245d9371373ec51d1b0fb4ec44c7d8a8a2a978224c114e838b987f29e98a4a21e4a440856a5a14e928d912f4c45791b22a2b2448ac94d1122ec7b88b14ea894109ba2a35c448bb1ee29c7f4f5532f42a25e9232aa53d33))))))
(br 84
(br 189
(br 123
(k 8 20 0x11f0953042045349548443d2907b1f6828a6a2e2b428c4f4c714a1951d16a454504264b515a4dc4a50517a20aa19212aa1324a84b041a3e4744ed0f29424d151170954848e881252649961660ee5187f13251cc18318a4a3a7d87b1361024788a9221665694314343c4148e9260be252ae96f2428f85691f22a91859a9a9786590d1068f93f2b28e95528e2ae7d864d5550c4ed0f10d44c43517091a8eb688a9415943ed2912326ea687da5e0774ec9194d22a4a4448328775043248f08326c20c659a225e3f8868bb43c3454712128256c3189b22e48c9f09f44d5d0fb12150d05051a3a45c899152b4d5)
(br 93
(k 9 29 0x4dc94894a5e25232cac843a5e1dc5fa3e16f6249bad6206174879174f432cce92f1715149195d22a40891a9a22a286a095d1061ecaa9392a653431cbd0c7414474fb12a2825f8a319628a328a292621e4e8b92b41921489ca0a0ca948b28fa11f5147d92f2924e4828ad20645c8e88a246a689ea1e6088f8949452ce4fc8e93750c8295320648c50d2f0cba5e5f4aa9233eca6a422522948b91d0f248c4a865a425350d1152526d8b91262ac5187f0ee57ca48a49f656c50d231672f49fa3e29e9b894a0a2822f29d9a12e24a4aa8b3a2a8e8638b385f574b795f1b60ee4f8af2a64fca789b20a5156b1292921987dafa0a33ecad94f40ca68a9a2e15947c4aa1a16621a0ca30a865f48b92f29a26d2111d1792ca2250d2b631a9c90515a4bc94a1e6a82faa3a421aa608a10d54bc485371554a42523996a2ce8193917329a4a4a39035144a4305452924f4879373625348692f129604519032729d897b2225e48427a2e2728a84dd1524507)
(br 138
(k 8 24 0x196196504c90cb31c1364f5414bc32c4f541414324bf07f64459c59c9796f22e5b4bc9534e4ab8b329232cc895a082674a490d26e1263092f29e23ec88b32f26a84dc4398e2e62b48f14632cbc9121231aa32c8b92925e17e4493d1ae4748f92f31c6b9a927a54c949171b632cc91672cc51cb504397e3ea82284710db17f23a9788910627c504448bf11a5689120428255a76083504648fb21a524ab93d12f32c949552742f4a712f09c8be26e319aa23ad489911324c5184999656caa89ca921aa5388f9f626e3f89b9555f5710a11912f50712f1aa32c4191d0d511d32c932920fe5185125251c28cdb0cb41c31c8908f18e4bcab093226598bf08729cd1)
(k 9 28 0x8193927a538c90d547450c838cb27255cb59171925353728226e8288e9f64bc2b297a26242228a396a1aa48c318ab2265c49794d19241465af202f22e5397125eb28324a69050ba5d45a8a32724753d24c4bca09852aa1744c8bd2ea5645a8d532650c4594928a4349c90f13d4755b5754527c15d3b21e4fc9786aa72624a181f4db4145cd5b1052042e84b15513a9e91d0d54349b8a29055f41824194551c1428e89f20e0bca29f618228c3f9390ca9186a96a1073549193709f50c65860a721aa8e8b321e087344b51392848294e13e2268789099612c418a30813ec45d1d11353443d0d12f4fc435472464988984984eaba51c2e8c12821c4518b33549e992948a694731252844831c8925e0f6a191e1234bcbf20e3ec36d1308917c6b84e89f32c35cb3091929354a490727e4349e89d94a25428631d3b2cea28892ea4e4830d517f23a5149e9470ba2644796b4ecab13b26e0bc4188129227c4389d96a03ec390d1ae14a658b3a422b4a30b517a324514c122c224a10cb0d722d0f09c9962d4608b911a1946a8438d51062348e8c71965990f11336c285750cb35c21d6b05f1441dc7d93205f66c8e95616a518a50cb21a459261292d4468991212f44dc4692a30202a438bab3636c4ed6712611e2b53919629226ea39230c24a4525432422b46b946244d529c14607b4e4b591357c2f5650569aa4386aa4617c354990a341c4dd17126b382f46522c3546592a1410db3544face44c498ab29420ea2a5250c29c5e8cb43c12359c7316528c6a89315650d2f0c10e2624348c915a204a11fd1f))))
(br 161
(br 123
(k 8 38 0x10d0aaa822f4b78a5484a98951020cca39232ca3ec979311322b43545051f1722f44c8a714627c6d8866bc4694f25e17690a7608f15a29d3b6ac4ed93166254a986ab2a13725e28d234c427c3309da467d89094d2ca86886a8eae863a7a1393552904fabaab94b11f2d448d3f05f23e9983d8c98a39232d6324d517c688a527a28c5a953166898c695d15d17e9b891a72282bf890a1a53c48cfb27e2d49e93359c1764a9421364fc9794713223ca78cb17e2949e89115a4e4485331b6828484af0bd29c6590525e54c48d1312f2cd0f)
(k 9 30 0x9f10e1cc518aea729baba32c869030fe55c9f9bf2b635ca592f2666a90524221a2b47da3a27e4853d0bd284354952244c8a399259c598a682249f0a3a4227c7911326e26c44866242ae92f2961ae438db354324690fb52417ea29320d547c89aca25251c6511f43417c950c91a21c494a7a2f223e4ecd520428e638819922cc47cdb0d22048693d17ea0818c9528428e9eace2268293a19247c2e88124627ca38a343c27c9c89d9821aa908ad1ae2428e86a8949025a8a2a621b64c4bd0bf56c354330d12842b53d07b15a264951594148189088116641c4c91f13f4a53313b1b64884cd1d59c1946a92132a10e2e9052364c50f0c12424c49e899252262b2882aaa17a8686093a2625f85cd6720e47caa8bf4dc2b4329a211a264950d513e5a90351ca7064a7651cb28b3206236aa89ea1e2045a9750c717e2cc658fb2260ccb3889574a989da1a0bf47d4527e4dc3248fa5e2444ed3920a48c8e94a13703a8e9392de504a994d13a554b286da3e27264c624fb4a416a8e93929e2fc4e96525e4a48f95551c4fc4dc9cb26ae81827dace8288f9292de9180e9233422748f95a26e4cc4bd1f32c3ec91a6228e2fc8f9294344e4b295d2465185151d4f40e64a88109f2d456d052460e25188295a434a10b78a728a2fca493747c978a79392ca4bcc715a23ea38a2a524145153d11f474b393115d2725645196743428ac392f2ce4e5071372bca989ca069d8a291d09fa3a8f84fa8e21a9c890a6223aa48ad94754c4fc9088748c4bd0543cbb))
(br 175
(br 93
(k 7 22 0x9496b4a46a865926305170a61ec4c4a3131454b99472422d67b8a717e2a69b887a7622e818608d52e68e8b58cb25e27c9485317e998518539ae20c4a8a72de43d733549e8639962d656851a9a13e4985756b51c4ed491494745c5292b61268b8485334bd1f12920a25e8e92112132c9f9471467d84849ea7e51440d5b2722d68f93716b1cc4e4a319128a8a8adb0e11f24cb9aba15b4fd2911f2e6b78a29210935ccc99373ed07)
(br 123
(k 7 19 0x948ab92a4bc418ad0ca4c4878aba2e1829084bc652728f84aa262945a84c84b8963ec47c9e9262948786322635e4e83f992226bf85290617a294979466582b4c717e44c689174544e48795512a2d48994722a8689cad628ccb2924fc8699511a1464e4a711f5fca3853aae4bc2ad3708326c32d4b0af0d132451d0f15a4544395d13e28c65a262ae14a9b8c954c2f42663d98e18ebf8cb1266244e94b14e55c9f92f3ecd5)
(br 83
(k 7 24 0xbd1822b4bf8a32ba524868b927e9c94705e9b69d84dd3927a4fc4dab624ca986a89b27a4a43550d3ec5f87d825a6e6587daae2744f49494f32647c9d95343c47c9493f1b652ca991727a1a28a84c9228385e94b1064ec998af17e415210fb0bf4fc9989fa6e21ea9849a2a1a251c90ace4344851f0d520e2bc4a89d1324545e90536d1b)
(br 73
(k 8 29 0x25e2b49f45ccb28e4fc354af2de54c32d1b105484ab889a9a1ae558909175f441489a7a25ec98829420c6144a6917324534a2a9e998528c141c1969e8fb13e9c87d8d147445864a1e18241436c4590f354304af0af23444d170d5344142469721ae274ab0d51562bc828ba0d72e4c98ca11e2266596a9488d8478d117c4389b0f22545a8331f61925184b9562851508b88323a9e89e9966385a890a7aa485a8cb18e8689e8650cb2545291516a35417cd113e434468519b606514a2749791711a6d9721a92e4ab18e1454f4254c716a28c5c8871560346b89122a5088393925e59c5c8a33ed1f)
(k 9 26 0x4a88b2f2b591d3665f92f2b668c7d8cb16f15a89851a9614651d0f1aa1464f8b59ae45c1ae6492e17c14a459452ac46c2f91d22e35c55a6615a0a50e617c4c895236998b293d20d6705d3545cda115614c9498e12a0a628c8d17a12c408ad0e6508418829aa4bc8f91314635c83817d0736c1b63d97e2fa4c8508bf2b440c1054dcc88f62bd331061aa6b89f2a623e6d9130d141c324838ad28c61ca390320e272a5897a0a434bf59d1512920627e454a490f564454a4a8e12f56533038a5245c998c29828989792959410e2eaaa20a1a26a91a1153ec4b0d143410e6082f5414553d0489b62f4ba93d15a284b5046d85454a493d0fa434879a11426045c90519620a6092f2044a8a50bf137252282868ab28c254c10731f66a85f12e1b627cd71674cc56897a2e2ba658475671731ccc70d513e2acbd0bf18e1f4a494b2b634428c7d96a4381788720c1466d89e98e4bc998cb14c14146d372664f494a268f8828ba94a9091214a1323548d8ad28e654a5a822823246aa8a594ab95b14d4fc20c22c6493f0c143cd509919436d810db5942b26a866106be8814a444c5acc94dc11e6a8c115e46c6395b15a295530a28949b6898ad1023186d92a0db35423cbf4544a505086a3632ca38ad0bf41c8789f17368cab8fb4ec18c36cc90e631c1ccd71565252f0c91574dd0304f98232c5051f22a1569793d1175f48d83d8b3906648478819069d8658af13e7da661820d24a9052849d)))))
(br 196
(br 123
(k 8 29 0x4e44694f2ae5748b89c95a43c9f8a328e48c608c2a9a15947c9ea3a1965349caaa2ba23a6594a14a4097d13914d47cab1412745c8a98b5a2a828a6860a7a474a38fb484414aba522620e29496a22e53c8f93d2425ac9d8598fb54c32d0f11f48d2f0cb0d10d12951f08145c7d9472a644d0d29a9897d1765acbf90f1963ecad95527653c2e69ca3e1235345551769c36ca30a6a76ae89196b4fc4c50d13b22aac831d1321a53d4709daca55ca991306651c5a94f13620438b1a22e828aa9154744554105c94d47cbd09f8c2908a691729662c9f97f2e64ec6592314d47c7da5229a4a453521274d5)
(br 93
(k 8 24 0x276514ac89d47c36d410a0a3e5353f14617e4c50d14d4f44f52914754c8a9031f617327e8f851a8241456d293060f69190308fa9e8b898aa60db2466a97d28a564828b522a4a4d090f20654c36d174ec294469591aa4c50d082982354af4e46346b8c229c4d9912fa4fc869aa5e48e95332a4f49494520648c529051f69088b81498232ca29470c14a48e90329e2947d9210a34545f865840a8a8f898a461963da5e25e4e46085ad3d484354504b54a427c4a89d2844349f8bd25e4a4b69172425bcc595d13b56c498b9ad62849ea3e1221c4a288145507)
(k 9 35 0x65ace6046090721a53447d1b2aa5742f5732963ec8b95324661452d1d21a41cac95d1156443558159cad88baaa07260a7248423e45c438cb14748c6452f10d2fc20465454d08be92331a6a94d242a08818fb5143548ea1e2fa1aaa39234a447c60c18d71156a3898aa6484d4832a9a22ebe98125243c5f1292e62fd3f0a0a2a474949211a221d3d16723a25e9194115620ca515928e0ca44d4519214c9195522c22c8d95d14a434909451671845353d11517cdf8d511f21c8b846b524a864832d1f096419470db17eb88948c664ca98b311f4bc528fb2061b69185fa1a28a6a4810c717e3ec868d7192295210a09b53545055560429a52a7a29a29a6aaca23e0b347c2cd296149184195327acf83310240c7d98230247c3492a4e84e86311a5085ac8d8bf2bab38a3166534a5898a0645cab93f27653c4f91d1f65649092914a18287a0a2d441417cbe898a3694882b7e474b388d8b518e2cc688fb454595a91bf10759c45d7d24253d9d1051314a53f060a522cc8b0c091d41d0316548c22c51a1a09c93159c6590706927c59d2f2528a94529a45c1c48b14111a48cdab521929e92130253d130174533044f9651ae1dc4d8ad129194868949962d4648a543c0b34152913f32c688d7102324568952840be688a68d532c4a8c12ca36c4f8fb12128c234a10c12ac2526a97217232ca507331d1f24c1b65985d2a651c878bd20a28c2849885e264568bf1822627d8a393f40c305231570d51b64146591f4c4190d117e304871571961ec5e97911521d3d13a48423e5097116717e6091512251c474fb1a22a6908bca1a1724e886a460d54a53146c514aa8a9a421025a85aa7a16a5188e92a17aac89d11d40c3451541ca7)))
(br 138
(k 8 22 0x9c97123a21c9e8d12521ae3ec89828a6e2faa79552de5d45189ba361465f93d19322e6585199329e2629b89927a1f52f1710d54c5910cc4bc8291321a47c4693d342645a905117141454ca7a2e26251d6510e264594d11055d428e6a92f2b64349ba722e29195d031132aa82aa9bae24159d27a1170d541571146264a993d246a4846c511375548f96f25e51c9e8c94745246aab21a24e59159c38a8a6a95d246b8882aaa17155d290ad2aa1aa6890d4e44c45d27a1aa4697512926224caa90546c274274c917e25e5d93d13e224569022724a49912f6a41654c4a995d354d188d1322629493d352d084382ed314148691f3524f491a921aaac8564d52626743549111ac88be3425249c840a0a0ba689912b25080e8568be64507)
(br 148
(k 8 29 0x14529a6747b87f2f42f4651370b51751d0bd41c4789e9921c44843890d2ba28c839020fe24cb29320228a7a42408251322f450a8a6085a89f982484ae99d0e2ca84c8b52ae5344691d5544bc7b93326e27c7d89e8fb46c5da0a13ab295d2a64c49b91721a15c54c5d64c8f836a0e2e464c890831122982f9762ba3f825c6d29c13a3891629e54c518a718226c9918d0da2e4838510545c464c86b3a414458150e6468388c69362cc5c85101a29c4c8892ba188188892d42ba608b920a474658b51764c4650892f434489844862226b886894d4c48ea1e3261b6448aba622ec538f713a535811591e4d5)
(k 9 34 0x2ec3123e354aa94721a21c4cd4d1233dc8e9210c10a388124d4511d4145aca686087a5d851d1f46c1f65d8369ee4348d8868c930a5351f02ca1a329aa14145ca690f10e46c4c5130a4a9a5151f0a69034c48d14d23e9c95911f4343451d14507e1ee7d94120a4c84ab282ae178998b64756523612a4387da0a2cc9b92120e5381888ea0aba95d05fa82325c11921442c9792b2594a98a0a9251cbe92322e43c53821c5f28e0ee7b8a7a662b4be90f2643054d1166a84c8fa1aa408791652924a88993734425e514d510238815a4ca821f69988b2fa1145c8bf2ca32468b021415146514222e4bd2114516b5948d0991ee8693a0391762e47d8650489264c91d5942641111f29c505450912f48390d26e29a98871142204b505ea0e29e3268f8088c11a22a6538d7206b3844d6756c205650ab07b2f4aaa8e1373dd7d09b9714e43895327e40cb783ca1a274bb13722c47d0f13741cd509b9aa48c951411412f51b1592923444e9412265f48788fa0e97847d550332545e8812ca2d44e94f29254c5c907226999210909172269b89f97646c6d96528e43c49a0a4485ad1d3020d42b4bd06094e2eca79911ee5143ed590bb32c2b51721e4c4ae9134142365aaea11f2d4538c111a56449a0e2b22f54d13a11a23a828ad0514c4909812364a8474c1292644988d12826f44e8b55942f2a69812425f4ac863a3a28c8388117a504c91914e53d)))))))
(br 77
(br 182
(br 108
(k 7 24 0xc92262fc5c8599435543248b155344b294508f19440c88a2a47428cf715543c5a828cc91564145a8d12544f8888b919256851a920a226e39929172224408b523a43ca297a11d2050d0ad2264545991121e22c4f89310f1f66493215a9f8224bd12f254a28388ca17e4e85e95a24c2fd11145252222b29720ea2f4b522a838398ab1722d45693f21a51d1b)
(br 123
(k 7 22 0xbd14e28e638a3514b28ab30a22c3d8a71452f4474ad07528c2aa72132599592aa1468284c96a18e8a84548ea725f85692617e4bcbb08905d2642b49305d344cb15d123344b89411564146585c4d14c497863a5217a5c8244c72ec4e427cbb3065aca795b15632ca5a7e2e24bd1d1471292e69b8931134c48e93f4344c468a2e0b548cdb12f25cd5)
(k 9 24 0x4448b94e534a092113a5153d0bd46c6a94d26e272498fb226222979a22724887111b264508c90254c94f48892123a27a9c87a14729c9c91214635488a46638a305632c598bf28a1245e8b50db25c4e8539020d14e4909071461126a8971ae32c5e8811663a85a8f207525c4494218e3442363a89f1325a93120e354878d713a4983c89d32425d0506d9aa4142e95911a2fc224bd19616a2f4991561128e82d4d124c2e4b31530990ce8998e27c17e4e99239a5210f45c9095921a3ec4f51d16748c97a96172344a19050e25045989329a4bc6388f0a74446b8c917e3550310d086a3a8393728a4c48b9050638bd51cb293f28a45d2f17b15e2869689f28a4fc444bf48c4dc41d5b246b789692f32c4c486a1e48421a918cb23a2d4324254648af48c988871126a890a0a29e41caa89f23a2fcb790f0b9485110a311a2fcbf890a864e46590720a9baa217e20e6592310528c2e4d51662628884198e262485174a425451905172594324cb14e2245a84a8cb14e2b45a90e9e9761aa12f3543f88914e1acac8ab13a28c599222848291323616a4bccb09d25444c44c50a7221c8b89ca6e2544a5050d55144dd4923a1429e85cc992b226e6a9f61aa9889e8fb19648c4a899444c714921a41c519111661664c9b61325f8948569aa15a284c72221aa7d8228b34e44bd0707923c40cd71961f64f86397e2266d82ed711f61ac3f8a315a41ccc8510ba0f45089d2bc1661c57115a574838bf13e254518811b62849932425e6484089c8754bd1311e46c40d1113145c355451131aa62488917262948325375545d54f09893735a5693928e9e865844d3135565137196a4860d1b25e40c4f92d2528e86a87748c2d49489d434354354752362cc4f5111464a4fb34515)))
(br 189
(br 108
(k 8 25 0xce22a5f8a72924fc458d11562d43f8948ad17e35cc48519f64fcb79451565e85f13e15a5c8898d71ec878a98879a22e44589f2924a48f1290af2526452f27e5248791523a29c6b88b13e2ac9918108a5e88b544908a513a2ac3d8b50272bc5093f15a1026885385e95a5c8648be2064f89489d16a1c43d9211a22e50f12919247a4a2a628c504818a517a6485e8f65548e8398a311e455490be1328785e92f2d424464a9a1465c85c9232b42b4978bf11e43cd109911e28c8b0ad1462ac9510f27c9faae1035fc4dc48c5695b1fc40cb923a0caa285c9661c52f17e2469496f27e17c5789f21e5d84088196621c9493f0c244c3e899077242234818733245c4b513a2065f8a991616ab78950fb22643c8e9a235c35c5995688812551ca32f4ac8391662e4a687111e2345d8ab1268686494521a2fc1ecbd0916444758110d4a48888b0bd27c4dc5d8e6242a982fd112d4234818a397a294b90c944d07)
(br 123
(k 7 24 0xbd0bd1726393d12f3ec2b48f156282598a397e0c74949f12243c568a53448295d27e5045c45c97a474a388121a24643cdb1171b63ec9f03da46538ab0bd25e598a397ea58554b328e24a2825c8a1819a46568b31266385995615641848a1e29c4bcdb0bd32c36c4bcc70932bd1d1472fc610a794351c9785095a474489460ce17c518b911a24c3ecd513e2fc868af22e43cbb12325e31c598931063ec898b39224742cc9f12543432d491b645d15)
(br 138
(k 7 24 0x4c8d5324658bb1295f451827289a9eac8810fe26e839490c8a2e818af9b614e31c51aea2829e89c97e272b582e8db19292841cbd1923ec94a8e20627c7da0a22e3451104795a26e518b793e3ec88a4622e2eca4851a6e48c59a3a1674dc8e97f22e4f4a99471b613a5f8bb1171acc182ecc91b62f50703fa6e2fc9194632c6b84753d075494b30b31a24983449356c324818d117a13a5f88909924c56d531b615a4a4b544d2f)
(k 9 33 0xb909195e1168397a2465a8cb20a12f23c888d11411c45586495a2d443ccb12128c36cb321a3549193a2aa638978979922844f90713235c448b51aa474919391722f4fb09d19221e688b31564e45e91d1f631c7312d22613a908cb09d5cc9791d272225170578db0c944ca390f2964846589696a4749c8c74f49308992f15e41c518310f21b4a48ab28e2d49086497e32c6b8950a12cc324fb17a9e90f1324e48e9230c92262043392d28e2b4868a6a6e192928d517a27c8e90f272544919a2158444b524a1fc89897836a266146893f2469c9930f64990d24a2042d5711f66385a9aa16a27cbf1232f409297e1e49091227c7d91148d470af29c2248308347429d0f0b51428381a29e8792e2434a196a20c8886121e6583546891214e5e88d142444599161a22e46d90717a518978af196354c915d29624c558a72b657ca7852cc944c324bf1234fc2b6a59462269786a86a9922ac5390d45c28c830750b925e45ca68d5116649051022ac7304991e2cd0f0c9222c08308bf21a8385a9964ea5222225e2bcb89592ae19c9b9a256c448aa91e41c2bcbd2725449292323a2646a89f17e35c64a0617e4889b923064aa224a54c17cfb35463a5e21c1c5591374845f85f85f8414dc8e843a9257cc383f9f62cc969462ce12a2fc8ea86524d397f29e21d6f0a307f2f4498a712f4453d155123494a78bf1214dc9ea7e0d54949f8979f6285650a309d3552909ea5e8b89b89795313e8bab609f40c6385ea5224cad93d22e284909120bd244178af11a24c5091717e868b39175ac2450f09f2866589080d8978c65144bd370872f50322e1aa4f93f12f644878a70633ec4fda30571cc9488182485d4843550d05d204538bd15aa184dd0315e2fc4f8fb14e43c9487327ee58a3841b0645c9f92913f56c3990f6cc006818af22e4fc2f93732643ca789f2525ad9b0408fe2f4a341cbb))))
(br 168
(br 108
(k 8 23 0x86966244a993f13ea585f95641c43ca70bf35c3385f8b928c2ccad175107694af13f21a5a88ea920a31752045c8890af1ed4b0aa2d43392119255cbd1162ba5c4869652b220447929344262a3881192252518b8a922428890d20e4b91b07b96623c5f8d113a284444b51072e452893107146538a99561922d48894320e29c991cc3444c95521a4c4908931312e42e4a30f648c2f88f19241c6b81949921a26e518b915623c8897e8183251116a27c40851aa64dc488a70c92f456490a1a43c24cad10d514bb)
(br 123
(k 7 22 0x564b592126e2aead94b272978a2a1e27c28d4710f36c1474949e97a57d731434344dd4110f2869489e9372d68a8978878e68e8a59261aa7d88308e85aa7e5390f2824bca69452624a4b895d2421125d85e94217a4c85e97e12243c8f092a866da462523448784856751c9189f1472b513)
(k 9 31 0xa315a2454723a27c2b49920e56415e919733542f54b14744446c970bd4141ec4c8af13e244bc907222274438b543c3994e0db29c879071aa6b851cbd3ec14b51c8790729c9325e2cc8985c8519a236c0ea4488311a6a85d20a2365e87922215e44871494829551aa18c398ab28a1e4a995d1462d4889322421d4810db17a8e85e94f43c29c578d127c089344b524c2f4a11661022d46d8a135d290a114617a5a89d0a72b43b89f1226580c25c89ea2217e0ea578cb3121543c9a25046a93a0c44c8810ee22c4a8ad1664e44f89117a6489e8d11232f5030b925228a28d230b935448c4a8a19962fd0d053d2350cbf95f68c9e817c5792148cfb0474d52922bcb5a464f8a7ab610d5049f95b27228460d291222869793721e21a92843946838948a30bd21a8793d2be25e7d89f54c27c4890f44443ca19490a64442b9412de17c6b89f17e2bc9f86726e21e389661372f4ad1830a325e57ca69052724dc298b308a6a88712323aa093127a192908488ca43428cd70872fca28489420ea21c408892f42043a8871050fc5e95a1234bcaf83ca422fc2426aa8a26e2893d21a4c45697229d032ec2bc3f8568d50b39232bca9a364744dd5d3444bc9191e132354a70bd2ac408d709193d262265672fc2f448c6a9534dd490bd11e7d8688b527c8385e85a9aa41c132505672fc59ccb07619caa8449ae29e3b83897927caea1a0c92bc35cb510d2f4a493d23a344989b61f64348397604c9922fc6d8bd13a8996625e3242ed3712f54cb993d125564aa8d72725043554713e5247d891a1a56c36c274c917e5548689f44c26e9798329e2fc868ad4c4478224bd41448d1123a25e2fd071832262f4c888f1ae3eca394b2e656cc29492aa4355f40d15)))
(br 161
(k 9 40 0x2724448286721e4bc3194d282594484c90d21e4388b513e2cc6588d9a321e1ccc292d1466044095d2aa5145a8a72745288d17e2cc6d93f2b22aa8194d1f617e8da7a48c6a91d1371965e89f3440519b627ca71aaa39410e2448ca82b50359cc7031c7b21a18e4688720e354518d7274494b519616a398810d121a5f864a4224a5e8344976fc3f835cdb29c3253f13e24644d4b0d117a1a43087f20e1e4468c92822e539166948a393f2aa4dc4190f23628c9c91d2ba1b4ad92121a35c8188713e2f46584e98e2043f8949722b4a288896617a828a528435491056a065143250707127451c3185f2724c4d510327aa988190719c41d65183434324a391134631c5988124a9488692901b1fc7d94606340c18cfb4dc4844842bab7a8e6a8a30ce27256a4608351c9b93d15a54c638b324a28d6b1470912f50f098a466597609220aa093f0f22d4284732ca17aad9672922524091121e574598912064c828c2bd1b08d8a359c338910ea3f94f2f4599030812629f89f0be1322cca092110240d2f0a314d2b4b90e21724785a90f0bd2bd0709f1662448d88112a35c4c88d10e888a109fa620ae53cb320664859c6319240c68d2327e25a4f85f1234449489b911494444d110344c44cb313f46cbf088a5e06c9f89f2524dc4dd0710760c54c952d626e9196f28a2cc8790d15a5d9b228e2ec5f8a3a260ec5694914f4b428a5ea1e1592cd2f0ad28e43cd10b34a451c4095721a3ecb29592ce28441993061d2551d1310d4a490843976638a395d2820ac5d90527c4146a8cb26e9f89882f5712b42bd4731a1aaaa8a50ad284495bf05eae23446a98d4bc538b506a98e4bcbb21e26e5f8638b513e47847a421aa51a4624a48c9c93f36cf7)
(k 9 30 0x8d97686a5a32ca2883a72176a08972ca55c82b0653c2ed0f09320a9885312d09346d150a721e4348e9471b6b984355917e9488d8e627e36ca7a5e12f60c485733ec20c87b4625ea58a792f19618c9f9a312f2ce5d55b24252d1714b17325e8b9ee1a224c5594525220e65883ab62d69888b18e0feb98bf21e196298498c62b659d2f14f23c45cf71f69e846ca71b24545d92d27a4bc8386310f68c43483a9621ec98979b621e7b9462361ee22c6c9464fc415171764f45cd472b64bc839a32523ed370ad09793a5fcc18651429e90d17a27a29856a6e224d389915b354ab8a73261aa444fb0bd1aa32448a0e25a0e69885da6e2bcc990d29629c6d8fb454294979052824c48a9371b65182628a96a3ec838c918e8d88892113e2428790d14641cd954c2aa9682fea78bb4bca59214f46b8d90d54744748397e20e3555b0ada2e2ec9092f1b22acac87b2ae9b9730b92427d88aa1a81857868a8e48446d552ce29451d031031722243f88b14a6a8ab0d12445a852a1e171454ad0969294549f0399928b88da1a26e324a789910e2845f98511243c4f8ad27a41c9094d2f41425696713e4345e9960be1722b4af17e7b8688888c948443d2f0b52b483897a0623c4c90d36513)))))
(br 161
(br 49
(br 123
(k 8 25 0x1224097a16625e87aa65244a53f0bd484aa85d91a16a4a8a79aa19628c8987f13223c891722b2554a793931c17644a46083146598b918e254af12f2466d818259ab21f65d93e18228c7da8ea792110e274af9470aa182638971962ec6a95d17a2543f93b21e27c6d93f26e48cc905aa6e1294dc64a8e2aa9185197a17a4a8899295945993f2661322d54115928e828649965f860848d891f621c2a95d12e6a83597a32c408609b62344a48789f1025989195913a254bf0af12e1ac508bd1962fc59947324d1)
(k 9 36 0x25c3a89f14632c106999a21ec358fb2464fc388a11222244c89fa523084391e52c8288112a43420a8193e22631ca490312a514828d521a3ec83889a7a4b83548f06b31c4494b27e20cdb1031b62064197e17e36c6a92f1222d44f94728c2fd5d1331cc4a49789118e65857a1e4e8d704195e1cc8685693e26459cfb0964dc3446491e2525186384795e6d90510215a51c9497e1652750714748c9c84b9ae354b90b398e204828ad10e0d140caf0a613a40c5697e0ad274274bf15e4753d0af3546b84e99643c7f04fa422522fcd115a254b3864a66524a989c98e18e818d705f844946949b65744e45c44f2ce524a98d726646c1583d2baa390f15e6085089193e32c5f97a2526846d93d2cc20c20d3d13d222598c913b4c43253310351ca091d13d4bc19c3f85f10e9182353d122474998872b61acb795f25e6389f10519231cbf06511253c5f92127a659290c927e4bc31d2525a474ad9331664a5370bd2fe54c9195f29e23a6392927e17a908aa88292f2b5110a314527e56a7a07327c418650a617c3f93d15a6088884f93a21c519927d82bd2326228a9e8b317e6d83554f0a31b64494717e8689490d17a21a4a89493a23a284810db11d3041c4815142f4ad0db12a6484a8b79028884a56510251c4b8c915a5c8819212524345e8ad0ad2046d9aa8397615324252c878732ba4fc2bd232f425d031023242e45793e20627c8f09e982474948b92924fc4f9372662b4b311b17a44883a1a24210565ca317220c5793d16a25292840a3a13e9f851a1a4444350f24620e648b315a5d8146a38972f4474b50b327c52d230912e44688134440c408b5246182a289d1723442b51113f2de4f891a5216748d3114723a2650d0830af324a38ad0e6898b32fcd9))
(br 56
(br 123
(k 8 23 0x9f27c929021749c89491225c488a115a25424a59a0a242658990812e42fca509691f2cc8999213e2ec57a46102a384f9aa09f5bc484bb12555c2b53317f514564398cb24a4ed551592829c88f93b16744cc91552e227294a7e6385786a98e2646c8cb4342944f4c727e12c439530bc98eb88c92524e46585294609e4088d2b21cc324b309095e2cca3a5e2b243d4b04795e15e2946a9069186492913f494bf3442e29785ccc14a49c8972621acb395327e31c2993b12523e91847a664343249920a11e6a9470bb1822ce9c8610d64c4a389720cdb)
(k 9 34 0x304a31ae928990be2546585faa20db14b344c09210f243463a520af27c3cade14c3986106d264488951aa2e2564a522412a6d99220e4f4a109f18e5684a45191d13c31c7321e146a3894a7a24456894a661221e8952d447c2845698e36c9716618e1a20e69f82728231c4c97e0d547c689661429e96715a2de8788112335c4a5590bf08331d4712954c2cc578cb4343545c90d15e31c3a8990f42fc6b9b60b544c1ecc70a52e46b9050d732c8788895a14217252a7a4b8b789fa5260a4a48cb58b312a204ac92f15a2442fd712be55ca096d25a44c48c9492f1225bdbf28a25e9b9051f641c48492a6611f60d5b1421a2b38aaa7a0d747d0f0af4354b2745c49e86aa9a264a894130a414a295326e5fc9086a925554494d72764350308112927643c6593e3543c84f94213347cb30c11742e44fa2212a4489b92225247cc904087512a21d213ec51c4faa61024bc5985fa422548894513b2e4485530c14f50308126247c3ed1d48c1126a8a30d52550d0bf13f4446590d2a62a67d894a46638172448a51662545092d0874f420c9d13d31c28c6ba9e8f85c97e59ca982783da7a8182fa1a25c28d310831aa23a818a321a34e9d8870a34a428c4341c4742d5114ccdb2ec13e41cab87b0f2a287520a4bc13cb30ae494328af1122449b89708e90512a9086091a2446494617e47859a2211a4e85f9322b417e5996a1922d44e87b1462ec3253728e445030c146c2244090316613e829722b22cc5ca1a16f2bc9189d12a2fc1395307a222484b89511225b49997525a564a994521a4741444b27c13a4f88d1724f43a89521e408578ba51c2cc610409664b903344d9))
(br 63
(br 135
(k 7 16 0x8d344a720c3d84197635c6485d8979aa3989fa0a1764b8990c11763246b9460a623c4e9070da3450d0891a24f4cb08988334432453132534919051765684485da4614e5c8530a72467b91306543451cd116728e838a2a7a146978839b224628cd1a360e620e44ca354cbd)
(br 146
(k 9 23 0x4f8a317629c2ecaf1ee2429b9032ce06b0cd6f11e102524bd0d6448530891822bcdb17f40c2ec41052afe5c88f9ae11f2f448d675bc1952112923a2ecc70d94458507ba462942252920a35c909114fc639b65da3e23e4791b11f25cb39532de1064fcaf0bb17a4dca70f723e9086c8609064742f4a50bd4348889118e23c4e8ca18e51cfb05e92129c7b8fb18e2444e88f2041b29fa06b985e8bb4bc2248f850a5e4a45191121a6588f99207948c8e8918649b22ec47d4d2f46388f92344c29ca69ee0a728c31d132e6a382ed0354c2bc818c74bcad0bb14722620688afe3246095d2665bc7b881a5e3ec654948ad15d51c4a51112e5351f10314a4bc63a7e29a31ccb14d10e52cb48db20690a7a0da2465e9911724c4609650c74744348ea921962f53f060a3e9788fa2218e274c90834845d88986597a4385e91b4141b29b8bd21a51463a06172274988c910e4146091160c43463a520c147c1949d17629cdb2fc2fc2528f98e29c4a45e87522646d4711f28e14d4d1111cc5acaa90619227ccb11359c444658d54fc4bc658a30e69b84f8db18e1d459ca725e18e4b8831928e89b95e14e818a69290ea27c5f9b20d65d46c96726e4bc5f8af2a61aa8985c51f4a4871472262ba9794b3dcd1)
(k 9 29 0x20e28c41d290bb4345e84f13d40c274d11293645693113148c28d3708f4bc4fccb0990d52bc608c912e32c5d85c95a2f86d8cb0be25d1b11110d1234dc7d89751c9f853a0627a9894d2824bc2e44f8db2de1ccb293121a17e9197613d4850709097a246a693d1213444c8caa22246c2883a820aa2951d0bb09d4848e87514a4089193e6c85d88ea36275331912e229c8d8b92a64c44ea8a1960868d82e5034444f8db4156712315d2824fcb29712a65149cace4bca59052aa4f44b90d3dc4cc4142f9032bc4b85195a5549c8f70f731c1d53d099ace658bf44c8f89489f0e65d8f72463644e88f1a219248cad5143251108d0d440856aea29c5c96515e10d2ec918b915e23e638479b61cca505507327c638d128e4446d87b30436ca305788a4c8608a70c127a0c25d97a21c6c8af0c131c51c4c9ee274951032424bc5e84fa5215e6888899648c47c528bb13a6d840839a368e84e95a0a611e418bb13a6390d1d42b431ca51764485e85ea064a46c8bb13e2b47ba0a5085786c97a2267b8cbade15e9b89ca6617f2e4a30ad17243428cdb47c5545051b4f436c568d54fc29d030991032b429cbd27c17a14e9ba8e2428e97910e5347d9a213d2e46c8ad0d63ec5799228e4e4c19332aa4744394912a40c869452a64dc6892912e5bc224af41c36c868c912a1146a8a710215a68890a061cc8293a102192354db2063644a8509a24148f04893e59c9f89d222658a593f14b36c4dd5d2de40c6ca5e0bd294aa85395e2b42649d0d91944850510d3dc2545290e28e46cd111340c5c882a5215aa297e10d09f4a49b8c941c254539aa1aa3285284a9aa4488692926e514a683293e5c828c8948c2243297a0ba554a2a7a146184cb0a51725f82f5032b4172918ad2a628cfb2ed51)))
(br 123
(k 8 20 0x278811844883a992568929325644bd4b08f9664b8bb0c71cc3451305098e344538db1662445da72056906638db1a2a38a993f4142a24ca5212929a43c5d4bd4945da1a0c74bd210731cc8297527c27c8909f09c6c8648ae1664a8a117a14225e5990e1ec2cc2b89f36c1ec5995a2962f49095e0c92cc3d89095e51d3704f08715c5e8db2ecc10c90811225286d97216c4e8ae95a23e5e8609a21064f857a2625c27c7335417a599291aa43c48c4f97e36c59c5989111227c3549d1b65d86d8bf55c5784dcbf2b66086d9535d42fc344b313759c918db4e4a3)
(k 9 31 0x2cc3448785f1cc3384f1921462ccdb06490527c4193b1222ce688e62525188fa1a1249d12a2643d88689e36cbf04e84f9330ae4f4bf102398db09e3543d97213a5781ac398af21e4e84f49d35c278ea1829c81ecaf1664b85f97a2de4e46a91123a46cae8a509ca4a252aa89514a1d46a94d25e474888c91228f82b0b925c578b331c2aa31d33097324869532fe4ec6ba0609e09e608970762f4649672a60d6638fb10614c224d715e05b2247b13740d470638d119236c338688f251c828839aa194878b89ae166408579221ec448649424e89517a3089e95a1671122e5212a64fc4c85f15a16c4782992e28e8185f90e11e9b89f147244264818af1f64f43a92310e23c2d87b21e25c2fcd127443cb30910f230e518ad09125c2fa3e0f6274419292a628c599ae538638598a12b4398af07b634a289f10313f47cc10ad15e2423d89714e35c998b30a628a2eade15e2fd3107318e9b89b8c713e60c9791d56c294fb0b943c29488aa617e47c819460a32fd290bf1112e4948fb27e514638b315c21c48c8f97e35c888591422bc4b87b10618443ca71f631c9d05718e40c9789f14a0e69993712f47c305210c12cc9485688756cd50d51422244e94517286843419cdb13e44453a3e1cc43c7d0a625c5196720615a2f51d26e0b2949330570d52945f91d2522f45189fa1a90a0e5d80c1114bf2061d48293e2849e8890ca14c3d88394a1722fca712e176978af0952ba4c4a685320e4f4a30a31728685daa609e8d8509322065684f9ae1820a6518bf15a131594652b220428c5694e146828992f415a4f95532a43cba8bd344d9)))))
(br 70
(br 182
(br 106
(k 8 22 0x32e9497688aba1e48a871226534a29c10995c42cc9c93f20636c4a4ad9530ca52c99a22534c10711790ee368299ee1fc4e9c13241dca897a2aa2229491528a2f45911111518e488bd2b4514a892a2a226e8a9020db09310629c7d9372ec5e8c11dc999290db31ca993f4c41924c43894d1d494829aa220429a2e51f1025e851851a3e45d371312b447cb313313f47c8d88112628cfb0b929c1dc5393a2243246d8bb14e2245686daa68a88a93917681ae62a244c665152522525e94d41c26452cb91ee1228b8638e22524490712a2048aa1a0b924c9488917a43caa8ad1ee11628ca70ad31c6484e9172ccd1)
(br 130
(k 7 20 0x31ca78bb4bd2127e224879172ae2b425e5d9ae18e8a8a70aaa426c84a4c11b245c44a262424fc949151ee5f9473ec3b90f26221c5f8b30fe44c304d914e45c909752f445431d172524fc5552146c51c608892263648a91726427c89ab223644c8a9b61f64c416698a665442cd291171fc6d8a717e1828d8990c11b68984f9b248511)
(br 138
(k 7 22 0x2222222ec598bf1024dc2752915a2e28e84c9121f4c714641c264db0af264489110992548e86b1764a4b30bb36c1c4bf04baa6298888a11762455d05798e3d8a305fa2245ca293740c444ad0ad2044a481a0e648888af20611e6d89d35c2fc45d113644a50d)
(k 9 35 0xd14bc919172264dc535470f74f48d855a0e1ee48d890f74e46b890a3e22453aea2647508a0f2948a393a0ce192478b20255357110226e14e688cc86d93f111344988bf0a23256536a65454da11076b45d4688c920e5e8814f43248e9111021a88eaa22a2ac8889392a29488f83aa7a544649ad1021745f89912622851ae248427a274752463249b94740c6d11b2ca484918452b23dc948bf43429ab890d2ec1829e91d03406718240c5d8ea1a2649753829e97d2a24849b8812e22645e9596f447c2f460a3a484d295917e2ec4089d08a5c44c8c9252c685388fa7251c4c88926e6b45999517a3dd5d0909721048888694225c364c91a2224538aa14d2f4d095d14e264ad0891a25448794b1464fc818db2d654c9089c863a525349089d14e91894a0e45c2a6ae94f252485111110e22529c8389922658d06398255d1d1712b453488aea2221769c9291664743dc89856a6263888a422e2a68305292224e8aa20e2fd0d08fa7235c4e4a326e3645f91d13a0ea3989746d550c48aea526085f91e1e43890d20e4844bc9c91b5ac8182f52154451c9c85c8e2304d109e8453042e8a111e5d48108129a17ad095a0d9154908c11025957108128e5746b9392e22b4b290d0d413a2a8484c14a4a881c95a4f40a9921515c44dcc114236486932a289e851c149713042a9892a2a68bf12127a23c55ca317e2ccc913d56418ebaa3a0393245e95a15327e31d571b45d47911d17a408609a217a448a68a324243c324a3aae6c8648569a28b8a708e9822b49912111f474a694541c1462cc9315e2a66c95515a2ac538bb4448685791114e25c484bf23a48c6389346c95))))
(br 175
(br 134
(k 6 23 0x928d8a51474e49f85e93217a5c86ca9a40ca991306724c4e9170d13dc26e5ea2a0a32f5310ba22e4785c9654a44a4d70d112653cc70b92723884a4d129e554528559ee2265c88126229e5787d8a724c40d070d7454d5)
(br 158
(k 8 26 0x9486897a54c8e82fd2f21e414db18e4fc81864a2e29a1a4988c917e23e6385ca063128a840a0a6c4d088baba568979172525d48e8bd6444b28e204bc88f1261c4648db116594aa90513a1b6518d70d12fc1ae5e95e17a45c948ca0d15954d11f1372bc5192a23e4a48e9172ec4cc9b93940cc104ea262eca586548417631ca10b92bc5385c9b22a65187115a23e2fca508eb824a55509d1762b51509511f45c8795b27e35cba8a32263ecc90ab0ab44c8b8a716f4cc3055314652c40d4727e2a687a420ea2e44a8c915a14a5f8db11f5542ad290a53645390f345110bf1212ec8a881a3a32217690a2e2427d8908a6176474d709d1b454ca7116242948978518fe684c88d717225c5f97a22e36c7d8bd47d07)
(k 9 29 0x8f8d1129534878b98c753d5d1374fc4095105297e31d1d1832ce3068f93e1751395751f36c474b29754cc27c6d8812a25d48daa62ba474950aea528989b8c1a5e4a49f93348447d951211ee15a2ecfb41431c5f8ad22641c94a2a2362e4b894b2a25149d91736d1f26651c8288ba52266a988b9ee0ab1947d98e1264f8bc94e0ca2f4898ab23623c6d8324db14d1511523e276ae9172b4514ae8c14fc4bc638790e2184bc90512a2844791b10530521147192444d90bd14531c828bb1ee3649f9212fc1112f28fa9a1264788f9aa5c499855a5243c3dcad2a228c6c87d97a32451cbf16526e539a2989030b928a27c5ccbb26618e8a88a9124fc568d72b64748189d863a3a4a4ab94b2a24bc475032424c49f9f623e28c8891515a4fcab91b2fc4848892922a59443a2e11d206a291b1aa484a99110bf4a440d1541c4448a95723a4bc8195d1ae46c5fa0a20a1b6989292428988389c9b65648195315944c7d9332622b4a79052f5910a68892d66394723a55c17e8fa3609d305371aa18e5d86a94e26620c53932236a98ab91b12a5189d8f713a2248a8a72b24845f9532ae534828a7a2e6d88f8bf0d11b2484a3ad6888a795b2a645c9d8d143c4c4a395b25254c4493735c36c46c6d97e2248aa2626e4e48890f2ba24c9d888a2e4c4a98a32265446c95a2369f888889a428188e9151722ec499032424449f82bcad46c252908a6242898a31ae29cfb0d130644c8a89315a40c8b8db2a635c45d3f12e22a2eca741d55)))
(br 95
(k 8 29 0xfe14e5784e4539a2519570993dc21c6891221a4f8829661a23886891e4fc4f49790d13f6749d0ba9469088d92920a274399162ba46cad13728a4349ea064e89f14e40c1f8af09214c2e8671ee082568a510213a5c8c916621abc894a621c4908908b923c23cd107b206448868a50bd3444e51d27a4bc4f8b32424144dd0328d25039a3628c475652aa4144c94b3643249491f2d620656892a1a5d89992314656cc19052364a45989e92944c9290344428e92856d254a49d85512a4f4a289fa6624a81881a2a23a4a52f0d112a4f481824a3a4dc4fd1b25e59ca522213a4444f8a715613a4c89136c45481a261561ec948a748507)
(k 9 28 0x4a427c46d0d1a22cc2226b9b6554f714e27e8893b0c620c9b9232664a45987b95e0da13e4ba426a8888b283109a22499929166434d54e429d032e44a57109d10f3555923a4142e4518a71b25284c8b30b929ca112a0f734448d031025691507121a13d534b91b221aaa9370509332763da8a1725386d8a324457459a9e1948a818488a4a554a29152743652906d9463650511d22411429cd9071184888b30525285785c94e5148a89d1311842e4630a727c7d8979664844a9aa0d522a8188927a3dc8f90f20a474a28a11b22bc4a95a5d84c8650db224454ad08b0c648c3986b1b67b83d94e2de534d90d91124f84a97621a514948812624ec91a9e1532b49994f20636c918af2369782445395a688ae85793227c5692f2b22ec872420ca2646d96613b15eb58b91b64bcbe9594f41644891525e2542444115a34414248d2515a21c2a94e2262b4a78922621fc4a8a70b23c821c59137104990db1374bc8ea7a0b26c85388115636d1b28c3ec5c88315e22c4a8d108b1462049191513e4cc5d8af0a21247d94e2964bc6d88709a1944a88114e1dcd71292cc0fe488612644942ed1f21a449aa5e88884dc7daa62994f23e0a6908298db2ec3f84f4532046c84393724429e299ae1662848b14f274534a505d8a61666d92a0b32520a6a99465146b8b92f45cc5e9321662bc5c87f40c4548f87f12a484508f71b2294458294d51021aa6d87f13a5d8bd1dc1c46aa7e30623c5e8cb8ce0fc9f15317a12e998f71b25686d87113225c3695314646c9b881276474495332523648a89d94a26e4a88f1ae2065693d41c15a6a8a3344c9))))
(br 168
(br 63
(br 94
(k 9 24 0x472b4358a746caf0af236869211924c41ec9523e1322365692211211653a5217e4a4539720510f6538ad3642365f91f1472e56b0ad10329c970af15aa684b84b932508278ad0ee20c868a114e55859cbf2921328f87327a2946c840a621dc4b8569562852f1970ca19c288579a24f89b91f106194bb29c8f832a4640c528950b92b429d1b13744c172164992fc4f8830bf1144dc9e94113e4a5211250bf20c8190f1ee284a99922724956b08d89ca1a2548e9291a28f9b623624a9b9b21723449e91d21e1cc7b92915a4c44b8a11b621d2f0bf1422e44548310e558558551721e44b8d90ca4dc7b8898d6a683b85512529c528872eca311f1852ec558650bf91253839925146b98b98a71462550d14d20c31a4b89f48422c41a6228e56c94894a6e689aa12e1923dca311347c9f851a462424fc8694917447c9f0949a2538890a30a368c4b08135c47c20d232ec27c414a71429984b92307728c9910d0bb3544b89f244cb)
(k 9 40 0x176558930ea484409332a64fc989492aa6148193712221a41cc28650f6484a713e6a93d0a73642ecad0538f72664dc8183aa52a39a25c84504945690726e3a9765085690d0a2514448651aa8e856a0a17419c10736c9092526e244828ee284888d90f620a539760ce358830db23c1428195a1392ac539a21422294a14927e4cc9783b10217c3888947c9b8a50a64a45690311e21a27c9486d29c4b93215a2acac89f06890d14e5c8891032043d87713e1144c94b1ee6a91d0ad4141645d10e7d86886894a8986c93a0ea36424c1dcdb13e41c9e8ad1293649f972102a08498d514e36c970db22414e8f93122a4948d9370c644c9113a07513a6d9320f2229710db176288244d529249427d3f11e4c48993728a4e43684091246c2e4d922a29c32a1a2428e86aa0a27e439ae13e1763189e9b63dc6c89d1121aa688450ba47482856a2a294af133091a2a4bc2752128a575030b936c4893d11523623caf93728a474879292624f47d9a21ae3b84e94a1724085c92e1732366d96730a344a28a511e1469197110e2448a93f26625d1f13712e7b8d905c942294408d528a25ca9937122206578870ba27cbb3242042ed072221023245795b2623dc8f9aa5bc324839b62225385d84527c325451234344e88f13246c6892a15e4e48b04f9464cc3a87311e1448d8812925cc9b88b2b248c9f94122229c102569421a24884aa1a4a48288913244ccb09b8aca4644c9897516546d0d2721328e8cb25e254474d910e092648ad0954442648b0a51153248893f1324744dd252464c44950d0c94e5031031552b440cab27225e528cb2de46ca391117424a4e9111924e5291291562e42aca50a546c478cb34444456a9224a4bc988f741420e4e813d1f2944a93909d2bc264274ab20a8a8530911022e8528f613a5385391625219cbb36cbf))
(k 9 26 0x2aa521665a864a8a1b44888393a28a4a840a6e0f72fc5d95613a1668f9371f655c8384fa666b8b5a4646c1926c85992625e5d89526228c9989c9ee2242ccad24646c83aa627e2fc4e8598733648b06d13a2ec5144c8892544088b2ea4bc828f735428a6c8930f24743685d0a12544e93d10e1725f85c91222c8285094a9082049e8c92ec458b50811aa1cc5a8a312e274489132cc4848920a28a264bf32c1325c95924624c3dc8f94a46c9285d0f70a52ec5786d1161ee5a85d996172485230816045985d12a6a84c93a20e24ca112909b976929b2868a086a85a9328684d25e274204a115a4148e91117e8a85f88113a4444547514541ca98930953545146a9721729085c8d92244bc5c88951c3ec648951774dc9c87d95a2426b86b8c9164485851252fc255910d51725144e492b82554a69852762ad072ec5f4a6a621b21265c8a14f42942e4d94350309d0508ea2944e894911184a08509072d4434d508212a4448e933106488818d6126254928d515e2983da622da2e4999532824853d13b083354b32ec1b46a93205d8ee8f86aa9e2bcf709913a478888d545441c204b914a5543691512214ab885992a6481728f956086ad68f9292a648c999760bb41d3910d46c31654c909769285d9061763588f27a2bc829121722742cd1544c1025a85d94a1252949d11e1142e84ea0a242888c92625f9b65646a96a1969986a95e24c9c9550269aa5684995621e9e82444fae224d1512f16a22865a521562bc891292e427c7519d17447c568f710e1d4528ab02a48c448950d52d49e83a972408528b52062ac8a8b912a2b44a4890c448c554d56044ecbf04f9026c8a68db12922447cd522a24c204d90bf0754a4af0d53ec2041d4d517456a8e20e1ee9b8ad0ad2e46a89528a26e3dc4593f2aa4f4879332cc928bf2526482ccd51152b447c9f99628c578bf0fb46c3550319248446c578d92429986ca1a0812d529474d1))
(br 137
(k 7 20 0x3044f8ad14643c8389e1b23995514b23e5bca393315a4dcd709d0f428c610d12aa14a9e95e1aa304f722a0af4c4838839ae4f42acdb29a0d67b97a1ee454355412525150d06b97a36c9714125243c4b89f2aa27435d2121a65835cb91a241c6a94d22a818304db1162549b8ad2960ce688bd22a40c868cb0db4bcbf)
(br 129
(k 7 27 0x3590726e9e907122264cdb16534b89494bcaa92110754c4dcd70a627ab589bae620c484fb29614a5545d8ad26e9988a9173544bc445074fc4546c9175944dcbd8891324fc639391f63554713722ead84f4d91aa344998c912f3ec5795518e8e90d)
(br 153
(k 8 23 0x3044e95924222e8aa6e14e418530ce24c5d89bad626e9e89f34e3dc4748d99626e9484ea2253450445c9e95a3322ead489ea422fcb3a2226e8a823d17514514555413542fd1d06da2253468b4e14c2b45095526e514cb0a717a2ec5f8c11565a488ae22828da3e23e0ce5789911e27c9493724254c5f85334e32cd71670d12bc559292a646c6b8b919629c4452104f13e13a63a9a0ce31c27a7e2425d9f61915149e8752962ce8b95b1425bc18e8fb06534bc97d35e3ec4f53f2a64852f)
(br 185
(k 8 33 0xb593112a3644e89733e5bc949061215049c9152de514c791d25252482a361262748ba7e0558674e4c08bf13a324a39b70bf5bc2997b22a8f93f29225cdb0bf35c46caf0db0a147cbb1473dc28e4fcbb1ee878948bca7e5388fa7a27e41cfb15b2366583ed2920e35c2193122e3dc5daa628e11b5744e54d32262c8688130a4744b85290d1aa6dd4112a2d646d750c921e9091516b3dc344fb1395ed1f2922ba9e8b3aa65183dc8289d19629c6c92922a2728d8bb20e5ec5d55328ca296f27e31c8ba6e0db5acb28d514e9ca36614a289d2421568389521a31ca49172f64f447cfb102454658528914dc6c8a999235c2f62551f2ec46d050cb2d645d1d0b5a724f4948cb43c41d3f11d2524c49f8fb3dc73)
(k 9 33 0xa752c4bca52fa2542ad1d20a45452d211aa2427b88b13f0c12524f4cb0c146c4e4ab0c136c528ada2e25e57845d5b2623ecbb0c131caea3e5048294d19667c6b91d296236838fb1b26144e97d14148459d2f0c5a3e59d3d1760d14c49e8d75ac11f46d5d25e2fd2911f3dca304a5390d1444a320e5f4318344a30d13248a8bf1761cc524bd2de97856a8a23e7b8c71b645c1468f9075ac9faf6c182224a51f1ee2b44e8b3a7a2bcc29465c45d91711b4fc36cd70bb5acbd94943c4844f422cbf14e5544489f11e35c22d0722a25e6d8f728c32d6b0ab3ec1e865a7e45c398c710c1a28386a85e97227c49a3e142948ad84aa3e41cb298528a8d9710d14fc35cd192f2e22bc7b97b14e5ac5d93f3662fcdb068ace5246b9071765acb897b2de5149fa1e0462ed170bd0529b63644889717e2f4558bb47c4f93f22e398c770c2f69c85f827cbd17e354458914e4a48cb1414858328a21e98865a7e45c63a1a0d521a8f9071ee18c53086ab666c5d9072429b84a50721e3ec9787d95e4dc1ccdb0d91aa538bd0af11129c530fb45445cc717621e4a46b9462624a44fd0721a36c9798546c3045690f12628cf754c2ac41c4e447d3120e65cad98b08fade32c609971ae59cad8b94f56b2fa514688a0a1a23a4f53f17929c4857f083a7e9488f9ee2722529ea2e2427d85245289714e8f96b33e28cc28d92423444a5071454fc4e50d29a2728e8cb1213ec56d171312551b60c83)))))))))))))
(br 109
(br 143
(br 148
(br 112
(k 8 20 0x12b2fc27c879523245d82ecc728428683a9a20e2fc5d83c9926ac959174e4b48bb23a2a58927255ca688922e49495a5e1662ec5511720e4e80465d8ea664a68810ca61492a220732728398a20e2a49c97a13a2f64e4928f64ac5994d2d4126838c71a62cca188330e0f664864a8257c9792b46c345470bb09f2de44cab09d64c275550bca4a174115ab2a42ac5d97a13e498249232aa24c5e95e15e3a82a875157514b3147176628448af1521141a8652221764e8b310413ea58732d423ca28b5242a683dc654e4c1)
(br 105
(k 8 28 0x4344e51757c9597b31a5a4a597134e65c57895a2e2cdcf30e28c1ad471060b23dc458812a45351d05f29a23c9f173236ae8a6a1e28e628b797e25e2bea198329e5ecc98ab28e45c43d5d41c5386255f2961329685394627c4f5111aa25aa689ca4a166878ae97316a57cb48b9a9a5e49896d27a50496a8e14641d1d60431c3a2639454ac8988b166474878bf13e5444acb4a8e2568b851d2b29c53523044a26bd8a79ee29e5542e53912f5a42cd112425345f87b27a14e8ba96cd844422d0723ab79170e613e23c8e9ee23a3092d0a70c227c2d4f722e4745eb2631c2858113b43c5cca683d51c284388510f21426891709f6ac8689e94d24a309114e449)
(br 98
(k 9 26 0x264c12aca889d1462a4af921262284a58c914124a126868224410cab28bd2624f452d2114b1a4509ae14695855a2e23c4c4a3a1e31e31c4395f16a2948b9312ec41c35cbb1ec35ca58a59562951d15f4bc4949c8710f60e68e92f2fc5982944b19217a4c825a0e13b24ca322e2ca87835ca315631cd5063952988b309929c264574c10932426a86a8da0e2548bd2e42465a48e8962d24c8a71125f8fa112434928b8a3a2d4598a712d0d55749910724a0e28e95213a2a4b915d594434b29420ae8e6a892b2865bc9c8a146c53c1526aa4a9884354123a285691252829e85ac839ad25652cb693d3522245087557521604192508ab1652566090d2a2144388d70a1474134a30ab18e2ecd517a1aa908479660b65389211351c9893f2be17e978bf93224ab985c57355cd188999346c2824796629c474a08d717e958959472be53cac9aa2e62a48698114e4e4d192b41c55caf94f60c2d44c89352c9188d9210c723622ca915629c5ccb31764bc8389618246cab8a3a0e2ac6a89894e4bc23cb32e59b)
(br 84
(k 9 24 0x10743cd51322054d14d102a68ca2e4534bd1aaa282f88b28c534a2a7a1135146d145174242a694a20e5157b15f4bc29444d651aadf81e94d284102a2a760a32e25142f2f65b51d0a6ada4acb897b146264b505acb320ee79570ba10ca38a316546c5ed1330e20c9195d14d50d2514e0c49652ed2528224c4f85a9461412fca51652bc598ae92531c6246396546c2da409652824e4b90a08b6ae618ec2aba50c9c892a9a2bed28ae94359441ca717b134504b523a6a81c55d13a694b2943272204458a127a2baa091d3240ca24a6a8b51c4c8932c081752514a30428c5cb62484d09910bb21e324a392b2be98843cc4a4ab88594a347427652a8223a1745e89f20e2944c8350bf135450afaae2f25cd5d6ac1744c8988811956d1071462ecb51f42842fc9292b1ae3451b20e2ec6085da8a29c4989f07d4749c8bf96a28c9e8909aaaa82049d30a1749c87f17a24c2bc4f88f1ee5ec8b8a70c117c6533e5ac23ca508d8be838a68e2282534389320ba2955511b2d464d2f18929a16a8796b22e4ac5156d0b955464c4b05f5ecd523a08f21e29d4513e474b587b2964ac398b32461c4a117116b306bd90f14744c5ed234959b)
(k 9 23 0xaf4945a982284308a6972264649810f7354a3827d252aa2bc3c93b11664cc089916a294a393a1468385c8af0812d44e89f25e638528612965f84e88f09f31c508b517e41c6b85a90e20c41ca51465d8838838a35545a8519a21128d8990225552e46488135c5745aa5e12614a478b32ae1664e8870af2642bc4f96a6a88e95d2fc35c27cd50a33444788716628e6482247b2fc8e8b4a5e2e683a4aa885554b2ca1ac60c831762048d9412e630ea386517e1164352316517c6a83056b2ca2045d85098e35c5e53f2e6272b894d1d75a415ea5b7a30ec691b28e928158810b90fc2a93a20e979729295e2ac4f8550aa8ea9588928229448ca71412cc14a3d97e5341ecd10a30a335cbb14123c504a38a3a8683828ca519214e5e8b34745a52f051c7d2e44788730a2f42ec891a214e5292f1233dc35c9d0bb41cd55445cc63850a961cca391b2ba2a25d90751446c6242a83db36aa96d0fa4c42ba52a9a50cb484fade604a5850d892a252c8db0a2aa3244e8c12722e541185194262889551735349e97f07b44c5cd1b1395044c88d94a1734ad0712b50d650a194a1d489a5e173304898b9a36312a18bb21e544979075144e4a8843c5f226b59851a245c478a723631c9790722250cd557c7f)))))
(br 136
(br 112
(k 7 21 0x5943d94d34e484a492324a474b4955115274c70ab324688649071a25f81acaf14e478b305a98e454a896915e43c5f9170ea554bb9761231565cd39166274c110711a16a18e4e8af5543284eb1a11e4f8b29562ca408aa87b2d648c9d97710231a47b0a2464ad6d13b1395cd7525e62441c31c8f17e3041acaf15616a748814f431c648bf15634c5e8e94542d460a3ab782d455a721cc4f51521e2fd1b)
(br 105
(k 7 22 0xb9265151265787310222c1554f4c723c2848307f2cc2bd1d0911d2204608b51462b8499aa1aa2cc9f18f0a622d731561a71dc3d92f45c2bc4f959286534418c0a724748988f1941ac3b9a21561dc9098d2fe3549292f23a2f45a88b14624295a0e24a3548387743c454bf03687924a554c38532343488113e2ba0aa9c94214227cb50b92aa69c5f88122e26495a96142308aaa4216ab891d0b3244a7)
(br 70
(k 9 23 0x5ccbf0bf46c5585555d1565c8811554848e94d12a29a9282bd252f44fc5990727a28c8997329a4cc5556f2ec5cc17a284c70c729d5d125204493125944092b2e24ccc0b4a14e8d9410638bd1fc6511b63431cb79391542ec50555274574b9921282246a691d2b2cc85456f52c29a329692a255c5a430a4a4bc518af2965bc8d8bf12ac58d38b31760bb69c59a7628c5793317a46d150c19ae5c45385398e2bc494bd2666aa8617e2f44a8a30b935457aea131296534b88ea5445d860aca2429e8154a10e24a8cc94b2cc254b297e18e2e4cc91d27a648b891d184408b295d1942bc5f89f14e2ec598a895628c5749909d46c23c952e28a8a58792f42ec6489595e5645cc4e96631c5554f1822baa085397a22a838b9a666aada17213e11e638af17a1566b8ea2fc2ac9510228c2bc638bf46c27c6b16b126204268a30d6264650ae9722f49094e12a0932bc558d113e46d7517e0ea53836895182328a30ac1ccaa93a0ca3082aaa8ade714d29331ae5ac594c71566644097609330427cbb14e144388ab22e21c545650ab1a43449d0a71344e4af17a6a86383493a122538389923320ce9895e18e748a30b92ac324bd12a2ba1ac994555f)
(k 9 27 0x2ecc720e2d431c5c91d2fc6484e93213e5085d90e22c598a309da2a5784e8bb1461764fb160a31aa5d9ae1aa2644a8450ba2043c8518ea0d5266474ab0ab27c5197612628d0f0b922c2e46b03b9764e85c97e0b52545090e06b2ec4995e16a59aa209d5442ac5fa2a8d95529c5dc9f2261cc498a31664cc5345456b5cc9590f1952de28ca797b0c75c45e93311e918b78ee52c31d2f16b66c29a5c8b30a72f5670b92de534998398a32662cd7363c15d830c91821ccb38bd1762cc5f89314643ca590e05faa26b8830ae24c4e88f17729cb38af18e43cc392f46c5585c89d14e28c9594b07e21c4f8d518e4bc5e9833362ad0722e07e31c9c8b931e45c479670b7a965549e98b5ac50d6d25e296958a59690a42fc8133625647434851a5e2a26a94d48c398930d510e5986aa1e246558a198321e8d8a8a664c5a708d82fd653122ad395cca58c1a7a2726a83d93e27a8989ea56226c286a91350459d2f09e9715945da86262534a88d527ad38b991313e2ec0f65c8c918eb7941131354878b9a462fd5514d0810a63a8d714e27c8d8d54cc4cc918c72f65cc60c99a362ec559431075bd1557c7f))))
(br 139
(br 106
(k 8 23 0x9d23c7ba464ac27641ae62e6838909a655c6b92f0a71ec1a6df9192bcb584e82d91e818539734cc31d130f71072246b8e630640cb989d15e1cc4e4752de43868d3b20644cb597609a55c628d722a59829d6d12b09120cc51a2264608bd16a2e429ca50b914a1ed1316d17a5cc731032266244e8f722a4cca682f8e62ecab91d2a417c5388f0ee2a4af0a70a935c8c9972cc20c599a6c987f0b30b35b46094130a5ec899970e257c4cc4ccbb0b64ac5b4b307b34caf12b1765cc998d3192304a0913166628539120b329d190a721c1ec3b98b40c97847a0e1cd67)
(k 9 29 0x266639132962445985294e51c4188b16a24c1c4b91a132497a721dc4e85a8c913a5986b10214e25e499ae1ee1dc5087f172a686b88318a2045987711e29cab2642a4d10c7147314548a72f4152114488e12ae1ac4088729a2d43b8bd13a284991ec4cc599132ec1524c8988ab28e2948d0b95ec23d19133132b784c9c25542350d2bc156554aea725c4a28c714e384409a64741ec3248f16a5142325589516a284f71662a42ed7f15f23215c9591331c2844c8b31565dc5497116a29ab28af97a4344651d5ac1945d4af16a2cc4d08f08f2bce109911a2d43891d2243dc6393a0ab2ec708a914d2664749694b1c22d4af10330e63a5e15e206498c9ae61129185c9065fc40cbb2d63dc4e84b52f44d7b141272474709470aaa8211c478e131cc508f0ab18a274708a931c384af0e12cc3847755c2ac1ec8b25e2aa599a6608478bb1063143587b0862822e6478bb24c2ada714b4349d833b263841769c93d2821765587511625e5cc93292156ab90d27e2e69d881b4e638498aba063b8638bd2825348e9471ae4ed4509d2965cca705c8a087522a484a48a731d0309d514a38431ae59c1aeb592614ed38418731ae62d4b21a3f8a68c722a5541197b3465743587b08622ca494527a4bc5dade14e1fcdd9672ae51cd183b3165bc359872be66c3987b0ee52c31d031aec186cd7316740cc193b21c29ca088728a2ed2b0a734d0703d9ae2545089d0653043b85518a1725391516a464838e10a734c534204ab13f1562f9931391222048e89a10648d9725614e5bc39a7615eb58448f20b914e35c3324c5742f8b914e4550d13b1061242f89d15629c9513b15e29c4e8990d648cb887323a4584488b1ae53d130b513a5098e1a6484a516b15e27e8983f24624c5283baae29c8390e22a254608c513a2e45289923ce9))
(br 142
(br 106
(k 8 19 0x6895214328c35cbb0bd075314a70a91c40e28396a2cc3f02cc6b90e1f89546429cd30712322a4af5fc932bcca883a1e3dc3385449535c35c391071ae628598fe16b35ca59571ee518d30629222a4244d10fe2bc5e8b329d73141312244c70148c10ea8c8951661266b85296715e7b86994e2ce5189d98a18aab8a5a5e29629c7f1dc122258a91826049f0692ec5189308a2f45598a0fe688c90a523255c6bb122d421a5d9431ae38855982122304c71661224f8d31541072ec5aaa22a4878a312b2bc5e8830bb29c2a4c1151314638225511d229c3c8b51526b8c09a62ce2f54151c1126385d93e1fc1dcb31460fe6b8a59ee20e50ca7167454564d305a93e14e2ec8912a2f4648911a6a8820ca920e10e538c929a2cc2a8d11265443a87755c81)
(k 9 30 0x1521066088b09f0fe818b5a8e0ce5385313f296b9854a4a34c599230e94ec2064fa5e4cc2fc2d4815c421c52c4fb5251c918c5a5e1d499b322ca2e62ad070f222c298830931765a8a114a1823d8bd08729c29cc51922cca49825cc3c9912aa156b89791922f441cd1282156a884f96a2ae5983394a0ce384a705d8a9204a8a5e20e8c8818b3624bf0bc97e6988392343c1841f49f13b22ca184094a14a4a855926284998d308129ce95145145487112a50c5a9252aa1ec628750751922d46096d284a89ae13e0845d9461061c2a2827270956464628aa9a62444a82856527c5498218b41cd713b67c2cc6b055a8a2a4b789f19448d2f14529c3d8979467b87495e10719b4ac930c548c1529197f2d61acc78a62aea38608f6316818a094727a48d391071fc27683a3218220c248a11164e5430bf16929a609434bc2ad3312f15241ca39a62ae4e4b593328a62c9e96949448c205652da142bc83da6634c3589308927c305190bb4f42a4af0a14b459d1503f28e6282d89518a53862a827498e1514ecb387b0d63449986b96a1825584f976276bb86298e18aa386095e2725f92b05f8fea18469430b6ab8295395e427c6b8ea29c28a9d8ab2ca554b698f1731ae50c5faa21555452b068a32ca85e5391fc50cbd0a10bb5454d0a5a724ed2512b34d0714b302284539031762bce1165112234a68bd31e28a2286b8c22ca5096d0bf34c284a71591c4515793a43dc6b8c52cd0d))
(br 145
(br 106
(k 9 25 0x4aca8b760bed19761fcc5846a2615c3449d28655c1fcc11a62a44bc688b98fe2e6988d39732ec28eb9b0e17695823a8610d51d132ae1a24e95e1251c4688571461fc698a9182172ab88c9324485487f03f9465c87308f2ed0f14714c27c2ac7f18219c830bb29a544a189d21e55c548892d40eea697a0ee6284a84882d91a25454b1208416c690bb68416d5913a11a1ec548753142e44e8a52ea55c9589118aaf82baaa98a684c091914a28c549320ea2748109d2d45e94e11e3145d95f19250c2eca38c20eec88448774e41dd190bd4ac34c9f0a38c2538aa9472321841dd392ae50d81098b0214e3d88919350457d571412645e8ab0988be3a92f0c7a724789ca4a11e6091a6389c8a918d574af8d30c8a72304d08a8a822bc5bcbb15f514bdae62aa388549396242ac518bb15e648b798d272c08aa87727ccb8448a766c0ee2864492f2ec6987f0a64fca490213e2ec5192d43c29c6984a9464bc2645bd3b27c578bd4ac55c2755f34e52c9792b1a74ec55a620be3042995f25a234528a308f2a46747714e2f4d13dc27c6088692b2bc4489fa324545449d1152325a8a18a7973534bb10f0fe548ca89931413ac98af31c1844889929c2bc4c8a72f44545c85c9121845447f0a92d45e8c50a313a2bcbb0af31c6fc55c9d29c224628711762f4464af14e1fd9557c28ca88979764fcab16507729ac09552622625455d494d7)
(br 116
(k 7 22 0xa92648d2be2a5252748c877594a88548992a228492a8a152534610c134c5184c9121462a85954113a5c854a2a1822ac4e92a1725a826541314514bb14729c2fca19250bb464548a31a63565388d0712e42ed4d18a5284188918a22ca890f0ce1dc2a4bf16a1ae5c8a514e28cbd02282f1322a4ab8a72fc23c5b143045a8aca90e3124e94d04bcbb5c4a386912f5241ec83352292958a691a12b2353931c2ae51d4513a4344694d504e1)
(k 9 26 0x1ee3142343a98e5345386494d5445550d13b27e33eab8ab99262cb390d10d314e10a69522eccc8a70ea4349f0711c2534d30b3952494bb8f70ee2625788913e24a2fc9d07b1d468831ca9514324b90b91921dcab14f192628648f72ee2ce8997b2ed2f0bbb2a73cc5939302464a68cab1a2e2b790d09f17e254548810711c2b890d31a194c094d1a24694150c1dcc511e2825a8a0952284c495f1452acc7145234bb9a70a516a51410e5487f504709511560fe6497e0c92adab03f8ab286a08d32a24ac5f9720c528257cb281f91e6385ea2a11e7b85ca9a5dc55b161522249f0b68772fc27c59cbf16d53cc715d64451d430bf524224f704798e18e55a324ac2fa5e2de878a29552a250c398b92ba1fca687513a2044bc9f35c272525152bc13e638a917e2f45c89131e5390d05799215e5e8b51711c4c88c50a3aa25f85cb021032345e94d1714bc3d8c931c5489787b11a2a45a97721a708a18bf1c2356548b92052526450423c3a87909a274aa895152648d309d16a5284bcf734411e5058b3143243a97623450d0d1471565e8a1aae21c539460fe1dc34d412322a42b97909a2ed5d2da59c8195510228aa085753b4c4b885754d25e654ba9655642a8a1a4a13a4c82bc50ab24485495f2865c4ac9251565d91a156132a286a16a244a189511e16aca8a91422ecc50344bb1566548ca9a1a4448c52eed38234bb1422ac5a88918a5d45055724a86850d0d28c49428646a8a34c389192be5545345504a2ca408b509922418e4c98a29a559722862da29e699432dea68c5102464750a915628c5d8689ee5e823c9d08d0724a84d0ee1c4284752322bc55850ca94945199208d31c488bd32a25e558890c72743a90f054a8a20cbb21a0bb434224292bc27589384c1)))
(br 151
(br 162
(k 8 23 0x10299899a7644cc71a25dc5ed5709f15c3b8ab8c72665588188f41c3251b13b226c3883a860c72ed2d0bf89f20e4f4b498e6983f91b2f6a3827c9d8e1286c9a5613b266b39572865984e90752c4e4d48932a24ecaf8d517a31c6284784785993e2d54b34c968c91432ec999ee0ab44c9e84095f4cc9591b2866b8468b91a21ae2cc990f62966086299250c5a8af9520ee9d863967384176709512062ea5492d29650c628d72729985494b20e4e45992d0d657cd317a14159ca889513a324b485da66494a191311351c4954b1fcbf)
(k 9 30 0x2f423cd315140ca393d3761c29682f88f50c55cbf14364c1f4a1a76206b38a599314a574a793d0c750d191b11431462848127227446979352644355a11324849293d13d2945e9891674b4b9063a8624cc993b2cea682bc530bf40c9d85b22a464399572ce66c498a1ba6b48a59712ce494b3143262534a895f27235d1310720635ca38bb2266ecd593d0b34ecab09f18e18e8a8a5a4a4f53305588aabea088ab125b4508b38bd1d4958235153242352516505f24aa695213234cb50c916a1d51913d0bf2fea189317b66c385131563524e43990727a24d2d17f226698a195f11359c198ab12622a699075042f2324811435d4bfa6632659d19256638a78aea8220ecf92126229ecd869a9232650d4d28e52c53469a4a206534999566ab322a281a7a63c988a934655c3997501c5034f4bc93133a264b69754e44f8d716b5c44e44c8d70493044f8e944c4c47d0c718a969192420e14b549096ad6a783152d2626a85c57b14926253cc98e15acab8a91ae928b3a9a33e156355032ae2bcbf9490d535c5f9312e23dd4b11351c1725193d4ac2be4785f20e4ac6b8cf8661462ec7b28e10315e544a58a9172c394720e35c898b60a65fa86c585786998e66c5f9390434ac50ca697b1fc354571515acb381329597e5eca696b41c1ac34d2b3165ac8392655c1ec499ae1dc66c4acd30fe2ecb58e611e354d19430bf2647b8d32ae66cb313b2ac1ac4f4814cc57d130c711e1a6498af0ae1dc2fcd72ae56455c34cf72cc64d6715623257d3314344d150d71a61eeb894d2ca4845ed432665249d8a152d6f069a2a53c4e9211520c951c5e8b896655c9997e354a689d85f8d351d41139266af83f8a6a664544e857c9da7251c9315f1d457cc90d34ac24c7715627a8998e2d62fc9994f0a34f42686b29a1e43d99735d1b))
(br 157
(br 134
(k 9 31 0x1267b88d95e43caf88b14327c348c10d531c20c458bf0832743b88f1a228619cbb08f2ac578578479762f49307d176608b58bd59c23c57a9606616c4e493176182aaa6646815e6a8e913250caf8bf14e1822ed332341dcb514c2ac11e2725f85f5cc8d13327c1264f8ae3982fc8360c0d517e504a1aeea896618222a50c8d1aa2cc5e8af94e1dca30830ab2945188111c28c2bc5985298e1a2539aa1ac5f8911763124f86a977182244510bf17416a6a9431d2244a68a197643c09abfa0e4084cca58a53544891b16b13e9c8812ac14a5f89c98e348a494d0a715e224b51161a4488ea31e24c4e4c70ea28c598a7265190ab1465440f1061d452827266594bb0f25d44a8bf8a35c4458518b917a24c9124250c5f8b513a2849281248d30459c9908f18e8d86a8c151c2f423cd543c5984891929cc50a30a518e3045084895e14c8f05085a4190f0ee2ba4f828c578a518e9c9561aa2ad1b0ab17227cc48ea077354bd166091354a71730ea5e5650d510f24c4f97f0a62845e91b11b31ca18b315ea685389f04d304478e917e29a8791b204d312b2e22ec8789f30611a5f84795e1826985d9450ea3145290f184d58b30bf15e29883a860ce3a45d94e11e176b99154943044093217624ca5a8e21e41c5f94746ce1)
(br 141
(k 8 23 0x27e2bc525472663141ad830460cc469a30ee61c2185e9061cca185e94734c1a6b9ace15e272524af955306838aface08a8c8c3b6651c2745e8c530e2a54314134ca30c522a598a88b3abe4645450f165384558a0ae22aad68b2866112a18468a62caa38b289127450589083324578629664cc504d32fc2ba1c29c95518a498a91732341ac8715f2bc4c8af8be23c5f8bc94713a6549f95d17121ca09210e2172aa8aaa9a2be6489c8c927e8c8498bd29a51c7098310e1522b9a30ea50d8920c15cb994d09363c9094707650c629a628259457c6b3462fd3331c2f45a4aa89111e43919166484a704188757c338771660cc2ba598772aa699970a72ac4558709351c29d070a395ea685799215ea085c49311a106558a713a68c4e4c5232242a191509332408920c629562f820d5551c57849a6663857a1e1ccd5)
(br 162
(k 9 26 0xc4939384a18bf17621c3dcc90e14ac6298213a8a8a70a1067304385551024fc2754d2a24c8bf84ca725545a8c528e43c5d8c92565286097a1552ba534305670c75fc5da72204c3a821825e49e8a5232286a48bd0c72a44fcb5139284534d114e5456506114e3045652117754423ca59515545544394d272286479ee18e2a4c908116634c48543115544559932be4949c95527c5043b92b57423c204a70b54645317f51c224294479262ec4e8a098a2823095116629c670b30a929c3987728e68847a1e6a8935c4ca95d2b252cc49692322a45c8c10e12fc4383497a484a88539192726a8d493228e2b86aa9a1b72ceb99192ee5446989914aa08a18cb94331cb38d312614d2b0bb1892fd0f0b48ce096a18b92ce57434c8f28e4f9d20b612b5ccb393f366498771165ecaf8bf0810fa2beae967149464684a920ca58638a727ebf8b98bf07d29d470a92ba24d0f02fd412a23446cc7711631c5a4e15cc508991cc5348c9472ba52c9c8e12ac24c5f90f2962ac5a8d1176534709190e64f84195f10d07)
(k 8 21 0x14750cd497f2ca2ed8717e15f50c5755520c558ac9434642623e995126604a691964c554732562ba30a9c8e92625348c9a6262998aa859d5530a9c88a853a62494c18f752c57d3312561c52d4d0b3a969f8afa42131554c3a562ba6545e54d262878a1a0e2a25ec838af12a53cc48a92962f69c96726643c9f921464d50b397323ca197f0a19392348c8771852fe504d30e20f7194a5973384484a095f6544e4551752ca9e83dd6b2865a87098a608a687521e2f4a08b518a4f45717b14b59ca4a2a2fe2e4a70b998e1a65ccf72662e2a183dc9094f5ccaf86132a4658d07727c5dc27c872cc57c27d1529c50c2a44190e27cc797734e2baaf94929e564b3a5614d5046293314e2966989988346461d735fc29a7b98743cd516b0d5354b892118a4e48a94f13922cc750c1584391e0bb5cd0f2661a6bb84783598e498438a611e2245d939262578b89392424fc528bd176574a70449a65cd673a56f))))
(k 8 27 0x6ad6f3322345796d0774b4a291b4e4c681691b5c45349d27a18eaa88da86644a488911b4ac4b5470c512623c9e82f89c916558bd1392cc2a47d11a1344484793a2728184495e6084ac8aa36a885f94515e5d88d8a695e4ad0d0a2a7250c1555522a2d45295127c1fc648bd29a3042f8b50ee21c62890869a8e5589d09327c4584ea8640c40c6493927e4ac4998e8384f8b51322a40c131c8688693e26454aca224c49072361549d0ab09d5bc8d98a1325297100fa5d8cab290d116544469892e22642a8b553451d750a54e44ac624bf14b27c9c91b13f51c46c8b514e9))))))))
(br 123
(br 131
(br 142
(k 8 29 0x5ccb71ae454648c712a2d454897956156d981fb0610cd7849b0e68c2dc55840a5ea585599b16ec98b598b25c4d8358d71262ec5a8a713660c9f09d94b4fc8318325e2f64fcb584327d9f09318c524d31a30c927ccd9572e620c699461492aa59cb9aa605b4fd2b1065acabade2e6122a58ab13661c4b8d325a5e897869a562a4d58a714125e51ca49ab12f52c538d72aaa997b2ce14e2f53f0bd18ec185589b30659c538ee1a63189590610625c5b89327c54c978a9aa25189593f67c7f13b2524bc9f96b2961944087316d2ce5ac4b94b2de514bd1920a66a85e9ae1263586087727c314549192da4949e92d2de4bc909673465ec9f9761463186b8549764189b05e8932924b54734d0f)
(br 140
(k 4 11 0x10f32487aa61aea1896a422eca293f272604b9925)
(br 148
(k 9 30 0x14f54d5528454d7f34a6048a99130e494a693d5cca99593466b4b694d27a2d4a89152aeaf8b9b0a2aeae85714f63cbe855c9f4ac0fe508f616f2fea990d29e63cae97d5944ac3f9aa1924783ae5b9391066983f93916e20cc113625c688b919227c24cbb12b354a6a1e28e1aea788f2caa08a1852a426cca29872ae3244795d15663c53d0f4b41a6a7896a7a4e4b797f2fa6749286ba56978709513866ccc182f8a52a4538b70aa10c3a8b51535144d9430714b443d3d14318c4f4830a1a8a958b9a4a9f84592d0fe5cca293f2ae13c638a314e19c4f869a862ec1fc4f9062aa8aaf62a614754ca121a2be9c8878a35ec5d8ab8438a6958c5b06256318b58a38a654cd31530ec5ac4ad0f26c358a0a7e1521ac508c70460ec9f8bb1262ac4bae629c1fc4aca935c146af8afa7e4bcc38971a64ad432f44fc20c9f31e53c5ccb70832ae478bd09c96e5acc695535627ce19472ae2d8a198d25629e5b854926c385b843a862a4a704712d20ca304fabe9782ba5491e21c5393f08f2dc8688128e27cab12f1aa17aa989f16520c28c630d50fa49841af63250f0649522dc5d8b5256434a192e17613ea194f2aa21c6888b16a29c50cb75453b)
(k 8 32 0x15327c4185490e25c2f97b29251cb393d282454cf8a98a622c5394f1562e69283245e8b736665ca48e112e878ab22a5044f94615120c2388625a4946a83f09e31ca28ab22a5446312d16e54ca89411c23248f12b3062ca20c708a72ae5eca389f0c62f5254fc1cc43ca357c11c9f8879c21c45588f29e57c934ec244aa8c913e51cbf96f2be43ca992b52c494498c92be43c8a87f13e25cc589b0864f43195324251d6b0256868b908e2a4308bb2e6cf85312e33aa79511465845084f2929d94527a2f4a996f24252c3f93f50c2ec86947534698b293b0c94f44ed2b27e4e4a789ca8a286a48be9422869689da9628e33a959a628ea684ac5a9514f4ca86ba8a52454ce10b734c2dd3f2f60d326d6b07352c525210a34b435d4d16d3550f10f1464b4bd98b2a268ca697727e53c9d94b4952f))))
(br 149
(br 106
(k 8 23 0x25a34c318732ae2a45d90624d3b31e13e4d8498c7176314b98ce14e43816d435bc50d9312e106a784ed4f14c53ca32fe12e978a182d49b0ae25460a4625c648bb2ae16c4395e1764b44ba1e1525b84b8af08a16c4390f2f448c27c9b0a52bc1f88712f2eca797f0528873141f9670be27c5791528c146978bd25c2bc518a61512bc6312320c26c3892629e21e5189f34c276a891d31245c2f88d2fe1466989b5cc7709486331e499230a915e5e94926629221d43095474274550a312e6284993e12f2f42647709d3044488d26c55cc985326615eb990534e19c3494318a388629434b4d7)
(br 96
(k 8 29 0x28c3e9c2474c990f18a1c23a97515d28d4911a324d3851a0a5542a6a49231729c89791d4944bc3b90f29e3128b854a0a21d5712f0e1524990830b926d290bb077554cb9295cc2a65d95721a4a4b29a318a21c6b8b924634c6397316c4954316e18f07a948730aa2a44a8c50ea352664909851341fd730b718c468949920b762428d972da50c4a44eaae0b74a49941443c4189b45c27c5b9760d24750d11d524a109b34426c5b8b30b9a3a948bb13e20c979a70e12462e54928234e4994f0b74cd3f1050ca5bca592f1921528e90d11a1365b9170c921a8c84a8a9384688b990d2ec52c4996a578508931460e61796f1294341e8948ea2245a8979760fe43cd70771365782847f31c2cc708810fc26c518af2dc35ca904396e16e3f89513625257857ade15e5d83f9a64346b2f42ce51854aae574b797524a31c9f92f08750c1acaf05b2dd3b)
(k 9 34 0x9e1dcc713635c31c830c72441fc930be2a28785e99227c4a48a85f27e5986b95e28259424c7f27e5444689f06d1c4489720ce1292cc8a8a925c8c89f13a2baa495709b2e42cc9118e1365748aa4618e9d86395e9785e8c51a631c4e8712d445c94a1a0bd1a6508af13e0d363cb91511442f4c792f564545a52322a44e8710bd12e52c5489d2d44bca191913a0d629d511525dcb30d318e25ab28b50d22743890d30262825ca113a8285789f1660b6b29c21522cc4f9029289487507f14325e4088792f1cc50c2f52f23a4b8a18ce25e2b9572cc25cb50892bc1ccd70a91942f92d27624c2cc192979023b81cd5329e4ec61c0ad0f2ee19c17a5e17cbb0a525e504ba95723a1d42988d0fe2a4244bd12f2ccc507f11218c499192ee59c5492928620a4bcd70452bc2469793620aa7891a820ea0ae8289114224c968a90be4a4d32765c81dd2f27250c2e4d71524a4689a31a64f85c92920c494a99410ee474629191ae86820a3f8af54c9191d29c3146b88714e2341cc7f13e2424950f10f20c4993a51854cb30821cc16449284448571722643384b89628c25e53cd314c284c51fc2cd6f07611c28c9b0204439a6314b30d648d0f0bd0a19664742b83b1123f87e05e5a86994e0b32f55705c91d2f48795222e9685093a06b2a491a7e10d29e4bc4d8b9102508a92ae4fc4f0d32864fc1992f08e4b44d94f31c34c8b9232824bc4c89b17c43d3b12923a51c979572761ac9f03f8d643c4f89714612a3185f2bc28c918632ecb7)))
(br 107
(k 9 28 0x9c94f1494cc988c117666c9695711aa991d27e2f4c196b2fa4a54d15f554182af92d232868a792f16cc386084c95d13653cbfa5e2a25991d3025242ccbd11960c3d8869aa4e49fa9621a4bd41057c4ca6660d7f316a388cace12949444857a32504aa91530ea18830a885728e664908a10d54e454a524b46296727e464a494311eb99051af0654c423d4b28267c27d971062622987f19f4ccc39770af51c2a4b388d28a574408c118a61ccb9af2ee27d8b040997146bd8a4a6251c9095d2da5dc318bb4bca98978af057ace4bccb91e8c88c8aea92204aa98114e2845e9872ae26ca38a494d28a4a496a62a18a291918f52cc597726654caab0a2422bc8915328607f0ee23caf4c4ab88110e2f5732625797322a544ae965266514aa83da72224a48811422ac4383f91a106949571431364f8579324bc5eabe0960a7494ab8c224a559212aa1c44f8bb09b232478c10a12e4968968ca234a98892e69fa46157474948a6a86234a092112f2f4a498120a5cca5a7a26d252de4a4ae92125a4bc9f99310e22c3989327a5cca989797625c52cb30d54743054906a9394c49e88712651894a1a1534f54f1230c54bc5196d2be53c358932e654c449322524949f8a925eb585c90d3065cc518c528a53c524814650f)
(br 161
(k 8 24 0x14b28e929392aa324a99410a695e4b4294bb2725151914e11e4945188d2a64844e95528e708829255cc8a9812ae4342ca869412d667497947059a1a2e5570ce3245d8bfb0223c968a32a648529096a329f8830af023d052bcb695d4e44e52d13120c5349699220a509822ec8a891272264968d52be26c4188d146c6857b0e15e305770cf9572924a5391062525098b28a29d251570bb2bd551291455545c97112254c64a7e0af5c496a5e14d18725e9286aa5a4d95351d23048caf2e25bc82936136bf84f2ae0fc9f8828b621cc69411763244ccb32f424a978bb2aa9e8082919390918b6494af9a29884fa8e2f496915252224c295509c8962246396f17629cb082f13e51caf29e1aca295321a4f53b)
(k 9 31 0x16b05c98f4c4dd87f11e9c89d48c63d2515f2de1ac4995313223d3b0d10b346492a9632448d1d1825aca694521a505670b34f42e62dc9494e2f4a68630e624cb595327a3049d8530d64c53f2fe10d354a094d1c25449092913230413e59a322429e89189d16655c7096b2762f4a692949425c34c304bd09e2a4629191264b4ab9668e85fcd518e66c7091d13e2dc464c12bc1329cabe13e4f4c91251822dd3f4cc17a5b92d2ae4fc2dc1aa9fa4a24c869172522bc2997f29c3056b06b4ec22e5991e29a8c899146cb83053d09f9aa3844c87b1222ec6491d28a594ac993182534b59572a64f5672be28c869192fec58928d50ee464968931a667c8699316657c388530f626c9e94d18228cbf90651c0b3a7a494c122ea58929324844f88ea324b44a5311468792f129031c8f4cc544d34942dcbd08f3041eca314d54c4a49312518e96899a7e21e1469d8ee2525d8911920574a45d97f2be534469770ee266929752d651c90a7a24a4cd491532764cc3ba5e2ba4b4b594b2e65149290f14d25a574b990f4e49fa32232a085cc9314d464d189718a0ec5ac9b08f2dc1987b30610c464d30c68b826cc9a1e63c9c95f17624443cc930651c5189da5e504a99174c446427a8c94b4bc469732ae5349f94126208f4e5291414344653320a2729288b9312c22645350d2324950f1292325d9661532661369c95d25a09c1f95f4a4648b096b2be2ac4b8a913a314bf97528a3252120a2729f89d8ee1292763a8a31765ad25122252a38bd292266979410d345cd504990525255d55159252296869792a620a8ca722669f8a31765389d9731174a4cd95f0a634c8c9470f6494c18a320d4f)))))
(br 138
(br 131
(br 95
(k 8 26 0x2765245494128e5141f8ab5cc8689d97a26cbd92d16717a4ac1fc4e95112420d3b0434834ec8e9650f694a8608d44420d3b17c5b896a322764a5251474bc20c29d3b46c2ce2225b8bd1c246459d1d50cab88ea926a4a885324a46c430890b902da76474bb09d1fc468bd50c6309585b152b992d1cc1129492f0b629ca491d25a314d30bd25e5051313b0bb13e192a1a5e6ac8c92518a29c2ad1d08ea76a583397a2862ec9288723229c7f2e6232c188eaae44d03)
(br 151
(k 8 21 0xd58bb28665c9e9391434ec4eca31a232ea58a1a8e1266996f13b1a6958a094334a2ac4acb396f282b093b2be52c59cc92f6344bd06889724ca387718a2645b8693425bc344bd54c2f434dbb19211e2eca39431526888c8ee274bd8711fc2a454cb70a350c8983f9a623ce10d11924ecae85ca5635cbd8b75442dc66cc70bd25c498d113e16e2f4a314312ecb82d8318d6c981d4b723a6984f4c91ae558b493936663c4b97b2ed110d30934ad1707f11331c9c8239261924f82397212e338638b614c6884b84085312666d5f2ec24c4f94622e4ec7718b1a21d4a98a893944cc3824a5a504af93b24a558354a08991c22d4970912a49c8b917c5844f94352c59c504bb13a54c4b94b23d03)
(k 9 32 0xa34ad110438831460f8518ce10663a76524498ab0d745c8990318314ea58b09292aa4345c9452062346b8b700ea388322260cc70c72e4a086396e5aca58cea8e0866b85aa3a28a688c907d28a54849aa62862dc9687132666cbb09511107ca312d1cc31c57d3b40c16a8e8a31ae3245c94117629c445295fc40c5189363c524ab12925a40d1327c12a3248ba56b78438558a324c638d117261c5ba362522ec448950ee524a294b0a912b1524fa761528e84f91a18c4d8949c234c27cb70b746c2dd6f1293144ecab12b45c538bd25c2dc4d8bd14729c8e82f9522ac21d130b714e2a4b9a3628e1a4a99792ea66cb99412ce5547094515315350c958a98d2235392f6272a5abe1a6252a38888a9ae657cc3a5617ab59512965557f0a59174ac28c5d8ab474a096b2263b82bea1873126504bfa224f88e88e97a45c6a941524818fe08a324559ab152314624b522640c4452d1534ec28c5387f1525c89d2ae2828da7a0c55046887509da72648bb27a524968d533635cac96f2268c828c8ca7654cc795114b444318d320644d2512913e5249e9110afb1a59d2d29649416c3b83590d4b43998f0bb40c9e94918f494464d494b36e15c4b98715f4a57306b0e6a98292afa324a49305c92629c3ba369d8949ae2364b51705ca52464a494b282b782a52944c8f)))
(br 139
(k 8 23 0x648c51a648ca395f0c90f6888990b31c2868bb0b30a75ccc29972f6262698890d357cd507f0b30b346c408b90d51a6a385390647486ace1942cc8f11274852491869a8e57c4b8bb282b3b1618d2fe66c9c91d17a4b488a7a34d2f08e89ea72599231125b8598bd0b3354648990d54341665549c8c92ae99afe57c4c52f13351c4190316e48c9b18e17a2bc4985385b0d2698698c917c2a42a4af1c49d85e8ea17c538b50991a4549a62746289b1762be26c732dc52c4457f69c1d2578ae11a59874a3a2922bcd51110b72222bc9c93d27657cd34bc5bc4da46094a8e5642f8c718a6983308e1ccae94526648cbf86a94e20d93057932354bf84712357c8d8e91332467087318a2dc4183249d95f16e5792eaba560b709b0e22cc9e8771fc4a88f0f628e748934c48191123628a4cd2f0e920c4f54b24611115e5b92f4ac52d7b15f18a26c4e8b309d2dc74893434d7)
(br 151
(br 107
(k 7 17 0xaf17a4f89d1412acaf84695e26ca19193545c4af9d231e4f51d17117a9483548f1123a42e4712ba2cc518c52a413a52c9e9432822a4af17a6484cc7515f176a1a222262ed7b0b89aa2ac57c8f2321ecbd8bd22228c4a593296498b08899223a52d)
(k 9 32 0x40ca38c717624cab8772321920bb2ae59d1131c238a89aa65c2f8578ee48c66c494b087727a2758727234c70966126a583a55332650c699230ee2526385a89218e2e85c9123156f0d10c73a47f06a95e48c70a8e1522ccbd0d51471dc6389705e24c19c5f18a4ca562ce0ee4c8930d52622f45c8e10b214c892062345792b12616c298b93a4548c52860572ac9e92b1764b42db5e15664850caf5fcc70b515651ca088112a3845e85c9922395f0bd1ac1a26a8be2ce5985a84d98e344a195f1762cc9f0d502d95e4c84ca5a314599a615e3845e92e8984d9710a631c7485f05e2ec238771ec1671acaf0af1924e46aa264cc5f5451615049e89c93d44412e6a9112cc9d92346c2065d93b1262be25c384bb1aa344ab95e4e4598579a652c17689a46176558bfb2e27c8f05f11e59c15cb32064644994628651cae8bb13e4b4ab8a30ee2acb594b2f64cc81895a46bb8a384b85187f06b16d2b2f419c624770751ac5d8b39d20ea238c79691c228caf94b65c59c95a8617aab95e12c2bc8993e1c21aa898be2269e870a3204eaca254af17a4d8628bd1524f51d01789ea26359792624641dc5f23a8d84d8731565043b84ea9628c50d671a64cc91a220d318a264ab89b12e9596f13e2a4a09192261dcb30af1764788983a51317a5da5a05e9a65984ea8631c628431464cc5da765b88894307748c8e8e11521525792d0e940c2ce5fcbb272478708c53244f4988a3a463d8598a1a065bc9991927c12b275114a45585b844a565e848c4a49d1129585e88934cab93b35665c8d874a663145991917f23c495032644a4818a3ab21326492b1c22a25e8c516e4b425cbb44cbf))
(k 9 27 0x9d12323a4ec9e8b72823842d931266a18548b516e2f40d65b8384e916caf0af46c2a45c8be2364eccf8912e2d28918708b69284086996e94824d054c465c949aa0fe1724f976958a197f23a8189293132419d8f12502fa5259cbf9332624141fcd312e2ec2da5620c3b89327640c7103889d0753545c8e91052446495e204584489430d3414bd17327a1dd4114124c1fce118f26281a2625214e5044fa461dc988f60e2324ab86313a0e23a4649432722ae8da461c29d8bb25227c3a51d0e92043a4828b623a1ed2d09f24a898ab9395049897e08d16e1c49c99b27c3b93910eb789eabe5dc928af9d250cb990522613a5fa56286c1899a825ac13e88a061ec0fc539461434a4a591123c67c5b47497e21a5385eabe17e8988695e5cc2bd432569184a49d0a32dc919110ea524a185e88624653a3614123c4992931415e1fd2b2ae20c5443f9262263b86aa3a286475670690b74aca19511522d4999d246c474bf0d518aa497b0d54343a53d1292e62fc5b8e91364f48e97b2923d88da7210557cc798333e5fc8699313e518c49312aa434a59332f65245193d2864754125a2268185e95f11350c3d9450af4a4998bf15f3a48192d1295c4525391432c2a0857a36918a889f2522fcb893112318abe8e92aa4b52551cd7))))
(br 98
(br 131
(br 148
(k 9 26 0x574558a50f63247312d5057313626454847aa25bc3f947055b06a98a709d3844b4431134842642653b0692a452957136124b7a862ba698649460450591253912551caa9ad0b74ac8784e4491ec0da87b020e64e4a3a1a3246148793f4740f639a421811fc1254714e64c909460d22fac095225a4ed2f1811322ac528c71ae29c3a8d325eae83488e8926045292f2ec43cb28595811b4648bb0714bc43921152899422ba2721391d5531464b4b595728a21aa38a984f35c28cc90a74ac0f53f0ab2a414d1d03f91e2a46ba1e4bca108f25e5045388727e5b4bb17ecd84386491d0a72943a8229322ba97839a76509411aa4b8519390872841e83d8a30aa4b84b98e2ec548d30415045749696d0ea43c8e94128a9082494504a21c0c83d1524c8708ce2426a97a17635c639171462e6cf86b25e51c274648b92aa4749587921e0ab2e4bb0bb29423ca316a0e6368bd0b509928c6389e3e8558bb4e4474a910f4f42a6439a62a634c3393b2ba5385155321e2aea393f1534f42ac2ac8f27e8d84f4a3aa62e64394628e16b43c8f34c97835d0f2be55ca394127e958a3a5a28e226b993f2ec2643d94ecd8173585532264aca0aba0da9e9651c2674274879321741b53921a27e54c7912d27a8e8638e12d58108908793b2a2295732d24f4ab8e2274274a110f22c3e8b502f9ae4bc3f84f0b61ec9905f3842f46b9571ac53ca725c93)
(k 9 23 0x23a8689d95523a50ca289717e8d89c94543c4ed032b21924e428a3244c5152f12b1412568ea4208b385251730e14ac5852f07b284a190f27214644caaa361694bd032ae4ec4ed2d0bf25643c539a61a654d2507f0b98fe3045aaa64ec5b86aa7e1265192d15346c5589096140c52cbe98b2f6494958934bc5149789312ec98b7a8625a284979a61a65fa3aa389687f27e4eca19251452de43c9f92b2265f52f13b24a51d530bea2e54d1b13f22666c23d5355c2369d9592341514bd5940c2829d89da2e4648193925e7081c2c0a362ae558d297a514c989fa060fe6384ba861469d8649434bc2f4bf1a68ea7a256a29252562ba0e6a98d62ac43c931732a65048d9254345384ba8e2a6a58a9a3223225ac292528a434a097611e4b54313f10c4650312d15f57492a7228628cbd4ec6991305092b2865bd5d13258425cbd1253844b495047a1e9c89daa22761b51913d5042f489a8a978068b0870a724944897a4b4228879a5284a88228953044950d0bf28e5444fce12dedd874af2322978398349566484b4952d51d0c7a5e53cab9552c251c9d97312d34aa5886a3a28252cc109338418e8e85d8ab63c608d712225d030ab0e14e46b94b10e4744312d17651c3f93d27434c9da3625e5ccc78539a664d2b45d65))
(br 107
(br 148
(k 8 31 0x45d61594958935ad1b2f248c24982ae99104cacac2895aa214446c8793f22e388b296e34226822ca96c466d990a1674b88aba2618f1425e55d0a14f499a5e1422ec5b8b607f14260a3a12b46d211131514bd4109592126250913266674d894160455c9e94733a6048e8a329648cb0a5a0b71a50d0a5a624ac3493f28251c43d2f1064cc8b9132465fc8d9aa27a4ac2d9232ae354a097125e44d430959312a42e90d27a1243a867192224508b096e2564c854a825e8ae84c8959460d25b824a5e5544ad3323a1eca12e24346a94104ca664f4c14e40b71725e97968c3e96516a2742846d0d2172548a7b324f44d8bf0a14fc5755503a1ac6085121a5c525)
(k 9 28 0x9724c24cd52c2524a88514989472be95aa652ca78b8a42151515410934642ed250ab92651ca31134b44b5430bd12f1570bb5257d2a20d2a08a7aaa17aaf87124217ab886a8b6a383baf217a6489fa0616e5092d08da9e4bc648b097114217a548c917e2d423cab0742f44396e2c23e84c94619252498aaa176a08a0896abe2f41d4ab0791f4b909925657c86982b282f4d51321ccab92d0a14e48189212f3551948c182918b2a62292be8b285b0ee5149299513a46c5fa1a484b894128644c40d192569984c8488bb24222c4e8a93544685498217a89833a5617a5b8a125e16e575190991162a45e926182818559928b8978a096510e60cca9812e650c959470f646cc905d96e5ea7a236548d21dc968670692d45e8b70ea234538971561565189ea820933045b141354695330a91e4bc83d99227a4bc5ea421564b47105d9aa2f49c93d0f61c48d8b714e4945aaa20e64bc969d128a28c8793f1564846494217a28c87a1a8e89189192b17ea38919432e655c46d3953cbc8a99474c44c50f051a8eb88a9ad608928454d5144c54c931251922245c8bf2ee305030d52a25dc8192157c1aa98a2e0b74ad410a147412b50d4719b44d6f10346450c9891d1792924e4989193021ac538d2142928959920d253c3d917292498a48a25045b85b97a9e82ce9c85ea4a5bd612861043d95d2ea6c41899122624c27e91891a721469584ea1e5083b8bb146554b789311324650aa245c53ca8a3224ab8850a3a292a0851a6225653c5d5312324943c979172324d515717a474988958bd264b89192dc28c4ac9c94224c27531286464c159505))
(br 135
(k 9 32 0x3a44a54f166354bd0e21469d8599320a326c59a922842ee9d89e88cae2414708b794a69c2847f132a79292be4bc1aa5992f45c8f09719c1d2b7895976438598e91ac69821c8f44c10e464b7aca52cab88d1669587d12b54425e518e165c20a95a9e2647716a25c3388b22e2de4d91d0a132e9489588910e25c4589b09e46c46859a0a2569691723a3585952f20a5ac8e9171fc0ee354509051c23044c85333621c5a8978fe9592d3165e494a4601793a22d6f1292ec4b8730fe4bc3591e25a13a25cb28508ea948a520a1765e84e91a2cc6aa265b8a985ba764745187f0ae1a4b292d1a648c2dca160c3a42ec14c438570ce2749b06628c54d2d2c21dc2d96e20c9d9491a6a389687092517712e9d86513a1c48689d8a24144ec8f16566d7317351c648349323044ec5e8830e60ee294571394b45da461061cc968bd4a4474528bb1364685e92b4bc46c3051d2525989d92f11b51c5e87734c2f4484971828997e12e3a43f92f30e5dcb394917a4b49e8958ce3848989b11b41423c6090e25626d650b291b2a64c4d398311a57c3fa9e4bc2f96710e4a4a305d91e21cb592b3068b91d1a651c93)
(br 139
(k 8 30 0x11355496a9e4bcaf9192469c84da664eca485fd394345553d31c2266a90d1035849e95751c2583a95618e2c84792f19c3584d84e46744c358bd25a4842593b106748b790e3248e844c8191e21c6097613920d1b049a5e46d670bb0461ac4b8331165bc3f84328e12c3394b0b64ec8e96e1d224c7707491309926c7f0ae4ec9689304a4990ce44c2392e6992317f20c6083f85753c2d8998ee18e5d8c9077354304874ac2625b92d29e3547493d242474979292c24648d96b29616e9993b29240d3f0c10fe27a156748b71763542692e4a44992d27e21cb304f0be1fc9f8b08f65bcbf95508c9aa38453c24c8f4e49f8b621a948a290e29e9e840c3b9931675fce92524349d1422624f51b1672dc908348d5155234b308313359cbb0d51d28e85b88d8a92622449189d1664747f4aca7)
(br 99
(k 9 28 0x1ec8d89b1494ac284b594306726c5957f0a746ca085cc3ba465245596b0ce418fe17a1aa3fa520a11d21dd232525fcb78be24a4ac5da5a55c4a4998a71365bcab93924c12d20c9ca468185b91b1a550d1d05b8fe14ca08710ce4e4749571362f49687b12629c818d610e17c5b8970bd26c5d83b1412464186b04f47f53c9320619caba260e11aaa1a7605e16e44c1fc990ce5c4388e90995246a83fa36bf9230f625646ca7113292b388989b13c14c698ee0d35fc8db1e55c968932761131fd030fc4f4919452824848e96f0e94e448d0d2e64a450d330919c2929310a717a9583a4bd24a4ecbc89d2424c4a913b1c45d83d87497a268748b62524ac5a85b3042ec91891931242604a096b1dd2d2265f89285ea661a4513a4265551724848c93112b2866a8bc92129c5046b1235bc17a7489a17a9e8919824a41492fc919191a42752b2a69d8710a71065089580cca123a3596e1d250c949312324cc3892124a2dc5f0830a148c8f0a1afe0bc6a85708e55c9d83f0be0d65388f0ce5acc195323a4645b14125254d2d14f05385b30e1f9a723a4ec41a564980fc5b85586b46c3395741455d2312323c46c5f1062fc48d2d28689a7e025c931149085314357d2b1a61ecc781d49b23a274d58a148c4a4712f22564a53d12324a25ca18914cc9687484d40c2fc919560974ac3f96e24614c5f9762362ca9191e1560ae4d89112640c6a4c39411224ac6717623c8c92d12e12e2f4284b71ac2063a93311c4b4bf44d2f)
(k 8 28 0x4f4bd12b142c79232862464e8918bb23abc8898e231e9082851346c17a9596612e2f85d91e11e53c5c92117a28c3b8b313251d2d12b4ec1654949ea362749884893110e38421c46a462365e9d21c450c4e96e13a6085e87e2923b82ccbd24634ca38bb2922761525e89d2a29fa5616f4ec699431764144f54923c0d64ac4d8bb4fc26549332998ab8b611e2c24e90540c51cb793d2961c497a7e584118313022941fa3a40c4e91908353c2d87731623c274c90872ecab08310e22cc188f12e29c999472aa50c9e89092b2f491a5217a2dc82a2617a176a295d3164f49892b0ee4a4a3a5a434bf))))))
(br 93
(br 148
(br 112
(k 6 18 0x31c87823d1345c1f54708f17a2854516629cb98e6878971ac3192329e4349994717a45c2f4928979422251311317c5396e16e13a0a92dca144c418bf0ce2cc4996a12b16c448af29e528a3)
(br 150
(k 6 26 0x284b544c9e8d514a51c5184f93a5b8b90c611e338a194e2cc5f88312621c14a5088127a5043d8d514e2fca398e1822bc878bd14e24cd705ba0e43d0d12f4cc1c497ada2e664889a2e20e68923)
(k 9 32 0x44414a2e492a0e2d4ce85305b222978e259431c4f8b31122949da7e0e24383895e17e31c97a8e08f2bc888ab23a1744090528a21c4b96516a6b8838d20d71ec11c2425750724a4b94708331c4953d0a311e178ab0a60f6544909ae25eb689295e106528e250818d0713e4cc918d730428c28ca52f453917047a2222641c41d2b27a27a4cd8507a5092f0ce2220ea508c110e155430c124a5e8509250c12e42a9a20a10e208a478ea4085d0af22428c478ca37e4748692535414283850a262fc5792322e63c49af60b91d43d91d0a23241e4d50c9344978450ba2f41f4af0d52248285797ea88558a71720fa50a8a2265cca18bf14e2bc6a94a3f847843c4cd2b0fe20cb59bf3548e8871021f4d706a9125e84ea4a5eca190514a2d44f8bf0874ec5384993b31c4bc1ec53a4a5089793b0d73053d08e9ae484a31412560bd2054713e14f1aac4a7629a9c8afb6614743d6d1552d44ed2f11345c57d3f01a53b6243199b30645ca38b91464f43d92f5ec5cd1d04790628e2e69f9262ba9d91d0a15ec4ed3d0bd45c4f92f5ac4fc5354517aa1a0e5481844b89d29e304838d522421d3b2462ac9882bcc123c2bc9f07d1c42d8a308f0bd09d2947d13e0fa578348479aa1aa2e8a628c2f43520a548ae84497a2943c85b0a441c5f0892d41d4528bd22e0ec4e8478d628c810d516a0f64e9ae0d72425e94e1ec39943266bf80b04e07c6381729e0d61f45f27e28c2047f1470534bc331560d62ac5b0ab47441c2d85f27c2948291206350c18c6b0bc25c9d12f05e1d8a79130f617c9f83315327c9988e10744d1724613e28c9992313a53843d2f08153c3495f15e29c2047f073274d70730be12c1d46901a08c539450752465145d1731548291e5081429293328635c2d94d0b24085a8d65540ea204a123c23c9710e1823e9710620e42892120a16a5e8d5444b7)))
(br 153
(k 8 31 0x4788192d2fd2f0d52bc4fcb72325042fd672aa1712dcb3888a7a5555f16712e1ac7712f16ecf9310c75cc495772a60d69d8b38bf0ea524989532a2464449212ee2bd0521a4745cc338b721a4c5230b70899d265c9898e53ca195321a57c909492764745792325aa38908b993f15e2dcd1a46538a38222b988908e5b93935e2fc748930ee25c8e8c90e26395329e958979661d22acb89492fe3046a96b17d4944454d2aa16e9689d28a504a98b9a8e48c4942e65ba464f448d4d25654ca3a9e0934fd1905e9412de57d131135149e91d25a53c90953292979ae2322be9e9824bc9698f27e674d7860b0a16c2be9ea2234435c49b2e1928c93944c11e11e8ca262dcdd87b12e6a86b8b760c3544709cade59855a921ae868772762daa39771975ac1ac9787b0ee5248684b8d723d670d529c07647a4616e708af9114ad17)
(br 158
(k 9 42 0x2be0be1dc35a262a44e96f2dc44caf0ce18e4788892e18c61d432ee24cbda5e20c598898872fc2dd81292256b985b9822a657ce92d659c4953b29a2261434bc96a2230443a0622690861c6b0ee4b4b997b2da57ca68e12aa20d4713b11ea084455f25a5043d94f242514928af85595328a27444a7e5b8a92ce51cd70871a915e2745f8b30892ac4956b35c4b8444a496b30624d3f31c1669face4ed050a19ae2a66382996e1ec608731662bc55a3a12f44c7091d46440c51c959ae538d189316928a5346493915f66c52881846a221ae609654fcc18470ee2be958a0a8e326a78d144c25e3843b5ac29e888d725641860a7612e1c28896629e5a8a745c35ca30b30870f64bc968731460f62a5730af29438aa60bd594598b90e224cc092d44c4189292f08d444cb91e11a17a959cb14a60c899051dc4ac444b715e11c54c7725a20c4448f3065ed7712b68c5f88885f9d210e598b92624b49794d11e9d846892a562dc970968d754d67047a2248492931152a7852a3215d24289a8e2228b89f92f2ce8ea1e0bd23a574af94d50c5497f2d22be879b32ce5142dac992623a8c896a9e12d5ec8ead62764ac9694d2225443fa921194b4b795f60c64d3914351c29e51a4a25e4b450d1d24a4653f11128651521096b064e43598b16e4bc95a2e2be53ca38928468a5222b2a5e0e2b69410814b44b543151604495212322a51313f2ba64c3895115260cc396728653c5a96930a25ea28a7aaa242a385aa824ec59c63a5a2769289fa322764bd1d40d07)
(br 163
(k 9 26 0x2566b8a28fe14c3b96b0ce1ec8988295e4ec4f844cbf43c2865f9c21492fc4b4d715e9785f9562d644c3392b43429e6baa22568b86b92e31c0fe3584144a8a3156409ae07b2f2918b487f44c4ba5e2bc2848293a15e8689193e1972749090d43c13a15e898d71dca18978f62262983f13e11c9c94112e43d4f0af07748c8e97b0c65aca792b45c414204d717c4752d2765b82aa6089f18e9890d25e8184ad252865383b8898fe0fc4e8871234942f89725627c2d24e49091d12e6b8a88864acaf09ca2629c4194929e298a312b15e15e89a5e1134bc9303396e968a89434ec16d1dca795e878a1a066a951152898ab12e5243890d2424742e46325a11d35c931461ae12a5e92d25e9193a294578532825cc6251d20a21c4b8a32da5acbd8931dc0fe18c2fa46af8a69492be21c9690527c1dc2f44952f44c969730c624c518473841fc3184710e57c389212468181fd431c2418a492325a5f8a293f08935c9092d0d753c298af0ee538538bd1aa53c31ca90a65ac5195115e2dc8ea7614d4c4a996710e5ec3892329e3849090d0c624c5191d25a5ac9d94943ce909311d27e8186aa8610640d3b13b2aa5bca0917336574a796d272c188e96e17e2ac3f89735e66cb28bd2564bc5ba4a2f64950f17d2824fc9588317e43cc09832aa50c90a2628a4849597f2de2f45b88ea862929289daf627e9c96d29e40c89ae6242af85c90d4b507)
(k 9 30 0x2469f8bf11112353c81921554d705c9534fd2513f17eb38958ee4342dc50a8a0a6a686a93f4642bc5ea622224f8af92e246324528b38889aeae888afa15d1125b97d12e5e89f09d17a5788cabe5b4584c596f2fe5f49c95f28215e8c89f24225d4d017a91b3a23cb896ea2850cd7524c784784ba4a8185595f2fc1ae92aee9782dd2b173242554a487b15e3548c9ae2fc86a3a09732e97a7613f25627511292514869312a64648e95914a4eca70bd8a2a2650cc78d724a46450d492564ed2f13b2929c90d2aa0d50bf5853b2ce4fc40d2527250440d210932068696f2568e8524b597f2424ac6b8bf28640d3f11e44ca795f5cc2feae8a1a5612b1cca78b94ec9c9132da474354ab0ab2d44854d1772d692a22838899652425ccbe98523a5149295514e5248693b2061025a4be99728a5ccaa90d14e959c22460b748c5293b3a48c92541435c2f46b86b2fe28c57497a224fc598af4ac4ad4903ba564f8830d723c54ce10d72fc4bd6b1494348c849a622a64b91112a24c2f98365c359652a620ca29492324c4b096b34e2cc5f92f27221abba762d65fc524d72765dc8c90e25e4ac3126a9ae2cca296b0b354d670d72621ae9790d53459c224d7474554a49772b25ecd3995232514c184090d10d5544452b11e2e44e8b9aba514a4a76494b394f25e838838972be5548693107b59cb98d710e25e579810e13a43a4bd29e8984c45e9532fe899492224ec598a9a4a3549091d4150f)))))
(br 148
(br 83
(k 8 22 0xd31323541a5110ae9582dd4f4c45fc7b0af4f424a50c98a464f405b31c994ac4e4b751c31c8f12b4741ec9c93e13e50c2852b4fc2566a80bcbd48c9085b2221325092d0d524c2e53312b45c26d0d07f1549e8b316a0a12745488b2dc48c63c438ab0ca1552516e4b48691e6b83a8a12364744384c91d2dc96897126518919472561328897e05b14c16c750ae3542d4bf17aa98812fa5549689b14a2d51d05361c50c3fa562723389f0671f43559b02d8fe444508a1a562a419c6aa76418478d52364985b89b11e24cab04986920cb291716a5fc8e92b2a62ac9701f1065181525090d2ba348c722e484c786aa564f45c9110ae4745f92d34d07)
(br 78
(k 9 37 0x284b735cb592513e55c9d9111314bc45c8f2fe25e5f8878b72846b90508a2645282312622c448831aa344648af8452e4a8aba2ba5589f06b4b42225b95f25e5f88f15d2a227a5ba8208f2dd3b015d1310f1acb98c917e22c2298906396ea9aba4cc418b4926256a7844a0e0b62c8d12a2ab8a78aba46578af891a262946890f1063242255115e41c7b0a51823287a0a2a2650441c87a9e604a395127e31c9d8aea2e2264988795e48c3d166bd8978958978566ba861824456d02955d1a22ac3d14650c4bcaf3842226893328e46c4f8890d135441826caf3241aa8896635c4c8a18fe21e2848f0b515e1c4528389a227c6496d1365f85f8891362bc8b895942354b725c10e5786b93b2dc968930c728423cd11251542dd110bf20c20e4d89287b2bc5f8ab22e504c90b709b2bc5998312620ab7a1e1944b45c87b09b344478550d220e6489329451c448c93841d46b88321e1349689314217e688e20e22dcd51842842223f97221e4d8e11a21ae5584da2e222284970e116c2ac6909b2cc3453b0690b627cbf09b1722fd2d14d1816243e86b11254c9781f8813044b8570ce5048889593e1e45f8998b34ec27d0f03f0fe1e4d512b384b71cc27c1a43e8d713e43c414bf15749444982266b094d0c11263889722e0a1494d694d1924bca0a0e3840c74ed0729431c5f92507d3046b9320992fcb30c90c9294d106399227c7b020c20c9f2fd3b0b22ac5989b0fe1ec8b8d719450c6b89d88f31c599171366a89786b89f5948394d0692944bc4f8d743c82852a823543d96e038a6221c4f92b354708a11124f428423cd7192226bd8894948b86a89f29411e9297e24a6882b8ca2ccaf04509f21e31ca52e4a9)
(br 68
(k 9 30 0xab10731c3588713923c4f89b2265b8732420531543a98218e2e8528f60ea34ca30750752dcd70ab22c35d052842ac1823a8ab0c2509320833041908713327c6397e0aa13e6992e1566a8558731c44146395216e21c2fc418c11a618e4c8d514a28d3b22605e6b8d690d544558869362a4b50c13445c82843445fa56a18731561ec6a8979a623c9196d2661074ecb6a1e45c898d70fe17ea88b618e11e1822e50716a6991313e22c3543048f2a423c554d316a8b86089f17c3046710708f16a31c3a913304870a925c27c22e8998ebd8638609366b895907182434bda761ae34d510c116a688609c24985488f1421821d50f12544c3053931a1522fc6510f34c4b85f9a20ea5c8304752368b83a8a596e6b8b788e8a198286831d0d1d413c388da1442c8869420e28d8971a221cb509f8a3a1e5f8a396e27c8e91709f4ac5194a2860e2958d707124a899214bc124cd87d0c225c5285f9520bf3052117234d052bc41c4bca511b20e5f8ab12e20e434b512b26cb694f2261942d4d70d71d42645484135412c6b98228a2369296f2be52c9d90f0bf31c4996d0d312550c50c49a7e3542850f4ac4952312b45c3543a83f9420fe6391744c50caf21c44c25cd74142bc31c6b0d3256838970c720c20a4bd432fc2fd0f0d51566b86b8af5445b0610b6614a28b51c227e928d105aa866084394217e87860a5e34ac5a7a18215e2dd05484bd)
(k 9 31 0x1131c205728e979361171d4b532625e5489ea7e1c24393b14222c418a316d1525545c8bd54c9795d0e622c4f85516a46d1321a19caf8630fe2261521acaf51c354b308f1928b8579c20ae21d2b14687845c304c923a27c5cd2b0ce12f53d5f26cc991b19309f284a91c21ec6a88993119345c8f0c11aa86895a7622cc704c8b32a49710f11144caa88b1464343f93f095a1e4f88754406526c578712a43a88b04d18e23c549424346a854a261524b822ca927c152879472ae4bc329461325586a93927a1d4828972225986a84f94744c9596d27a4442a53907d2642f52f0a918cb91111052bc44cbd1565144baa26b8c788714653c9897931619c3589708f43c869a61565945c83a9361528784eca927c3047d15f2aa528638c12d427cd10d118e23c4c8b28fe1c431ca52e616c5594208e13e548b52364ec3587121e21c8b0bd1ae304388b528c0fe35c2a86b2f428cb525c31c2428dabe19ca088716a45c8885aa562ca9783395625e8e897a5a51c26c358872f42f49734c152528ab0ea2e41fc8787926c354c116d1b48e92d0a5154ca854aaa648608339361ec4ecd109f28447827cb52a42f46538434ca68871ae29e6490d0974aca295554507))))
(br 153
(k 9 26 0x1454bc40d252a651ca693d15741444d550b74ac51d21276434414a18a3a763451b05fa4a9182dd2535457c30848ae2206a389f0a393f11e27c5fada8988996e1922fc4792e1110fe9fa566387484ca2630431cb727a51425d552462568689f1a2708a592b2da5983a86a8b327ab68899c257c608a914b0c255c6a8971a2958579921d297a2e2c24bcd38e927a44c6897d2a643451d1b064a36c08b31574aca58d5544123534af2064f4136479472fe5ac8d8b516e55d4125e2464bcc913d2462652d11b4ac48d250c094b2bd511572a2408a08609aaa48479422caa19ae25e25e5ac4b95f44c8d89c8974ac2f87496654426c9781125598e0bc2ce65c7492f26d1708e2cc4bcb38be1a24b8b39528993b13d54452d1d15f2ae544a793f08e9595e0a39555b5130ab26c5c94b0be544598ee0c944c59863a5e4786384ba262229593e1822ac5e91d2ea52d111024345588f0c14744e92a23a7488ba8e25c5b555147264a0888899194474a91654645bcafa8a23aa88cb91928e6a94f1652ae4f43892d23a54c9094b29259c4d91912e544a7a5e6b83391729e16ca58ab0ab44c598970f627c689c213e222359a6498a388d98e4448c89f23a484264d70ba4ac24aa38d70ab4749d98f35435c8f0bd1ae5b855c9f92519c8c96f13e2a4a787f2361dc908d311e1ae5ba4611e354558a52b22644e90312e54c688d31c24ec828b6256474b30a59472365782649b55c3585e8d54ac2ccb712b57c166579262725581a4b323c2ccd707f10d34c4b8911a21ae8c92b15e55c4ace116c1d254a7e11a4752145c0b63848c8d12c223c5ca2e274a893d16e444bf88ba064948d97913e484a79431eca7)
(br 83
(k 9 30 0x14f2724858110747453c4854b45caf82f47f18e9588e91125a4946395f2b238414d3920624c46d4311d0ab2dd070b92442865ba569f87489c85ea3a8394a0c740c438b32962dca895f2864ac45d1b14aaa86387b11153c54859a2e28c5f12511b35c554af94b45c518b323c49416646a2e53c8282847089129245c7f1668e9a61a631c8ea762064e4d111d23664c475032624b44e9212ee20e8892b2ce256af89f9772be4ad392e62365b8d329e414bf0e90bf17a22c35c20cd52a4338a548c9586b85b26455c931a621a919392f448d252f25c44e86a8ea2ac50ca506aa862a53b12629e1d4529a60fe1422d9321793a49d869a4a24d0525a152494499312e69f85ea7a1aa262548d32364852b31c6883552323a2f4b50918d71522465a89f1561dcd514a2fc5e8990e921c31c7b1263443552126c31c2443f88b15e27e2da4634c4e8bd16a24c9e8d13844b48294610523a5bc3495727e6b85b1aa19c4f92d13f2d44589d0ee4ec708d32dc25a7490527e47451a060548fe4fcaf97a25c4885f13e143474909252fca884f8ee23a9685a88b2844845a9a21065c88e89b1c24987093a0e12dc969a629657ca307f40d071a73260b65b91d27e4ac6897f2ae46c0fc831721d29083553f2e62e6a7a0e11a1ec9f9931c23445a8b720e4e85e96707b35cab8d11328189d843a56484d345d47)
(k 8 30 0xb916e2be54c4993b2e645d5d0f430a5652c4188891a25e5184195218ea084bcc1244554b51562cc0c22925a9030b744c59983444a78ab2fc4ac5f94a296a682e46084714a52c548b34ac4994920645c5593b146494c6a0a0b731c5987525c12e959a22064ac4ac25cbf3a4548b714657852d170c144c9291b28622650d2f1462d44bd031060fe4b8d117e17e9da8e2222f6828b52fa2ae4ecb388f29e4b55913657c8b85fa5e2bc445530f61665c94d0549666094720e28c2fc6094d44c2a49343c0a9494a591e21e8d83094b4444b889857a1e3d88b8fe13654c92ace12e3984b90619c14a4797e182c194309b17ea38979564ac604a30350b914a3a9551c224c494bf12a2ac23c3f92f2a42ac971111ed0732445c6052516650c4155f10524ca99510bf5044b88b89714653cae95323659464a6229645c4ba9a28a5486487522e141152b2a9a9789594152445ca1a0624a968aaa422d4d7)))))))))
(br 112
(br 139
(br 91
(br 140
(k 8 24 0x898b2937132355390bb1cc8e84e95a2e68785d8fe27c274b313d0e64748794e1264352b09d21a27caf12f176318d324608954c8e88ea824bc5058d1614fc1ac9517115320559097a5a9089c8ad4f45050d161332a2a6627e192c196109e65cc696531e27c27a435532ca5645a8bb2c25ad6f26647467d6706925c5cc9c8fe34c23cae94527e91865a6e13e959c64f43e8a735e674258b33043484e95a25c31c6116a29455d4517634cb099515d3a46292f2fe13e2cc4789c93d112638c915e2ec5a9454b4f7)
(br 134
(k 7 23 0x1fce3296a285ea2a3046284f9aa0ee1e83d86a1aaa986594b12c4ac3c8b24dc27d75099a568388a9892ea35475096a2655454d5917441ca58752ea4b4898c51ac0b2a289993e1ec9f92326e32c3a8d52545846a9762a6354a385eab234d0f1331451fc5793f2820f2948bb47459d1b1330554b4409591522543d92326e54c4493f14e3045e85921e3542251d282294e9)
(br 131
(k 8 24 0x3a45387b08a1969b8ae98e302909390b22f4648d32e63544f80fe4b93a13a6393914e304889652e62f431cd309d3553309f4742d44e8a733a272ac84e93e2aa3e92118b4bc13eb0912126608539aa0ea3044f92f1aa5148f0553252906589ba728989329623c4392131a0ec8d8c913a15e44d2b1aa126a389ca8a474c50755d4ac98e5049d8cb27253cb38698ee07f474ac92929e26c9797a0812525e89b51c31d5507f25e9985e92a34a2f49f099aaa4e86389f23a7489c91e13a6a88e98a04e9424a55328214227c3cb0263c5e8cb18a6744e49332427c53d532a51514f14f504a29670ee0b69f827aa99425053712944455464a760ea6a8b293f4cc0c6a792113624ca087751c2849f99d31e46ca094528e4ecb38cb4744cc53d2127ce3)
(br 137
(k 8 19 0x15d2be88abeae93917a1dcb2afe61457c7198f26695851d5d14b4e43ba9e2ba9184e55513a9f8239231322b43b96912e4fc8f11148457c505215d423ca785ea8e57c9f9334dc314b0a5e2824fc3554b27222c54cd598a27e718c71332ec52cafb0e2be97894a4634c2462f9331762fec395f25633aa78b50c952c6983493e7b8af93325e9ba5a25e57c4b88111e2826396109a1dc4cd731424dc91a0a2ae4452f2744526e12a5e8979923041d46916ac58b49112cad7865a820d64585fcaf823b6e2d445b16478358c909d4149b9211b4554ab9652821fc97a9e1424b49088b2be62cb286925eba89795f4cc4e45e8c929625c6589327e57c4e94125e22cc282c982484c508f0fe4fc4452f2cd3d)
(br 149
(k 9 25 0x17f29e57c9687bb122caa08bb28e25a889371024a48e8439aa0fe9e8afa361ee8786a98a08a111114114411fc1ac4a93e0fec788a94b53c13ebf9ee2720c15554b43c1924fa0a12a1c6229962ce4f49b9712d243d1b0932be20aa789f2964f54113d2fe8eb522965545149ba0a3dcbf9412b21ac57d672240d634c6598e4a46289d1aa578348d687a27221c7ba2a27a4a89c97a0466288a9962728284089513921cdd89d08732c3c8f720ab283495313eab8204a3aca4b58f18f19d0f455d892d24f5451451374f51b09e88a2bc6294a0af6251d28419d1ac598c50ee8a89b1b32745d8b2aa63dcb8a5e08729c6386114a1dc21c7f13e2664a8639320fe53ce315531e448ae8a79c64a487a362ce46c8b0872aa0ba949411f5910cc951a4b78c927618c4551d08a3545d9930d548c4f85e8c71aa74cc892935e27c649552b212657aa61aa15e4998a1574f46cd672de644a58c90b69984557b53c2b23f97b29e718c783fafe7b83f96636626cd19af33a314598f74bc31494a1e29e54c9197312927a27d5f14b55428ebfa660d2578398b322c878bf8b31c62a64a98a126c784088b10e13e599aa2ce5fc4cd2d139454829691f42cabf97b2e268c9d8bb4bda504997303d2d42bd554f42cd4509d70c2ed110d54b44f4e317f0a92758f13d1ee458968fa2de57c4b5670d62ec2a53d12d6045bc7d454274ce97317a31a96a821421ee5e9551aa94b12b08638c091218e5983b0d317c4d8afae618e408638f22f43dca515530434c6309d1dc34d3711532c3dcd506a966628a3a46136204628930ee32c598734cce9)
(k 9 26 0x2aa8e8a993311e9c88a992274ae8999c64b4a085787b1551969993b4144ccbb12d0892bc5e97327e4748713356423699a422b227e8e9552429483b9534bc4fc8a93911e53ce90579962f43f871ae64eca788f25e5686a84daa6584474a127650434cbd51c24d4f2424a44a5552cc5d8d48e94dc528454695d42cc3497529c1264e98a14e1364989e0c71d45d8348b33248f054ca759c4b9573364dd5f15f26e9984dc5e8e624c4e54f1762b47b0c90ea2b45da8214e22a5984f2826983f8d307f15f5847497a26ce395718e24c9da3a0c623cab8bd1165cc23c639264ccaf0aa94753c47aca2ce3146394f0fe2ec549c716a6ac578638c6444454d32ca978af84ba6622c538e91a6554cb97b15746c1922f91b59ca585945f25e3a54f1332ec4cd1d14f4dc2cca783f1163a4aa8d34ec2cc8f063aaa4e4998951a64757303322a4e43a88f1162ec4cc430c64a4af32c4b4ae89da9e6b4a3834a724dc4ec951525bc4443aa4228e3249ca362ca55c539874fc13c24c7f4744fd3338d3d0c2aa65bc8294512a46c628bd2768789f))))))
(br 79
(br 136
(k 7 21 0x14b4b46a92f27231c9f863a8e23c8988a8cb0934b43d859a9641ca38c127e9497515720e24c3d88f25e1a665ace16613a41c7927e40cba94e20e2cc51d6738c564898969292b618289a9699851d552544acaa8aa9c6644b089d0f623c9f92f4144bc719332962cc47a921554a49992f276254829492ba9082564eaaa294568bd226484a493f25e7482cc34ce31aa274949215551f)
(br 37
(k 8 21 0x5ea561d2638749661aa718c92cc748811121946a93f29e608748f74bc305290e911521c9793312e40c3599614e9096b0f623c5d828e1284689aa28a2a2a25a4549d12f4a425e6091228aba8249a22725284385d8f23667b86b23c32ce307b957514b691d12e52c4e95a1ee166a58d320638c5d5212ae6442cd2f147504d50d50ee22434d1515a74a3e1571614e44555b2ca2bc24ce91ee2ae60874a8e1d244865a5e3552b2422ec47a0a19629c5986b2ea2ceb28b50a731c8287d0b32a64784eaba23e4e46a52f3dc14a6a8b51967188f8b53a51911514a3545988a8e92766592926652c60a1a2521064e8c70e924c485451aa23c24cc10e613a5a83b8af2b420ca70b538d07)
(k 9 27 0x10625212e9991327e40841a8e0bb44c870cb38c0ea5a92f34c2043dc999065984083996640d3b0cb1665f43d9422ea5e8548d3115204948bb16c32c5988a902c38c38659392ec568e31a617a868b31d25283e8a11061969590718e2cc478599322b4c90491aa134568c103d17647ca38658bb38c2b4971a220aac88299207257840865122084a52742b4608a71c623c2795d20e1c6c68bb0f25d49308694a14a6a8c14a448429c813a413460879122818598bb19615e4984397a3251509508330420c4fd130bb2ccac88999234c2cc930c140ccb15913f4cca711323c2bd750a72645ac648932c28a860a8e0a532c8995a0bb32c949212262b4e305790631c818569c61cc89a0e28e2cce907d6915d08f204684d50695ac355472aa1aa868599d214e6985d92f53c256408409d28a89685d9028989595e2b23a43d8d515a23ca4a7222a23a63a0e20e102609472426052908120e718a39032aa2329d8a11c61c6838af17a4142bcad21a1ee7494a0b313a608c708f2be8384095a3448a8e321e2ec6992611e2f4508a51322542651515a64aa6182514b288320e2944a8a11522241144e98e1d44587d08f29c2a4d30d3166568648ad2f42f464a2a20e688e310f2be5d8688408c747c5791517a6a8579324688287912a24d3329e4ac9f996484274ad1454bc4bd1f1ee3a49c8659aa192a384096a0f67183c86b2ec478659820bb354414c10f62b47488914a12b54cb595b15e3543d93b3dc2cc8f9062428189311532c4ad470b50bb32ce30cb25e83b0e126256718a12aa434ab8ad1323a44194715e878344b3196538b086a913204b58cb26638c9c89334c77)))
(br 67
(br 87
(br 182
(k 7 20 0x6a91125a8a9231554e53728e2b44548f236123315410d54a44dcaa89d2522f44994118a83894a4210355441d473a424662a7e137455050e918aa486a9ee0ad2cc47888a524ac505230c71ec2b4bb0c740c2b4bd03aad6444d513924c4e48b47c2d4648771ee54c6992346446c18cc72522cc7b8ad0ad27432cbb11e2ce23c3d8ad28e31cd10b317532c7498a20e15c9307513a11e629053253d)
(k 9 27 0x8297516a254aa8b309b9668a8632a61323b83f9aa43c2cd2b28e2247b8c525226e8d847d031968384e8c72a64983a4c718232c6a95b1a2418958639261065995311616c20c7712e2361982b4b34dc2cd0511b1666585d91f40c4ad0f1070934ac8f90f11615c6393f0b34dd555dc4dc414cb0cb4ac8ca461260c732d3d1394aca49ab0864443b86311f1574acb310f2bea98cf84193a46ca9a0e13a8c85acb34dc28e9b8a519f2ec28e9b89747c889531268188f15b26e206a593f066206a38818c646c4fcafaa62f657c8c87f1eeb992b15b1ee598a9a1e16632c4654132443c1d48f24d8112b11f32c88a462a648c20d1f0bb18c9b83312332c47d970fe25647cb31071962ed0315312947cf75dc59c3b8948d503f5ac5990654c4ac83a3622c5d88d8d616647d370b34bc52c7b13723e2cd031370bb107445030c60d64990f23c4ad23655c70284cb45432c8320e0d47487f17a08259877292464d30b309d32c6a85d12322211e818cb166e3841a8e2724a5070d534c0cc3d83da4643c59a6e2068e8479265380bcb309218c1d217ae6292b38bb11b68c4e87b13d60c27497a0628e3b91908d13d52c8f2461062d6b79110ee48c4c8748f62466589715a2e64e9031294bd1f12934c1d259859ace1dd530c90cb1064a49d1161fc6286312634d071291962224e8e920e2345e8d329c554a9864a2a2d68f85286540c2b52313d18e8291b15336629c8385d56c5849d11b206a38538bb47432c5d86112a1fc598c11a648c634dda9))
(k 9 43 0x1662f4bb16a594269290b610c3187311a51c2ec8318a25495913354448a52be2442e87b0be1dc508e9132166498a913a22c9f82f8a0814a7a5ec8992d26e4fc1264b8e62449c92b47c4f50309d15a44859a2a26e5d81668aa065ecad9293464ac8989913646c40c414ad27444c5f0b331431a5e48ccb07f12e2d44c8e9166698274cb30408132c6295d4f48c89b2422ec8e8a92b62526a89907f4dc8d9471824e46985f25a48c959c62562a62323a52f132598508be20c54c7725a24caf8bb1734fc4bd290bb1828f86093a2266a87b0c10f63545d9c67b84bc8189314246c3192332c6993f0e61367b856ccb2564585d9821aa5a8a90ee1962f8698fe30651c9595b2a646c918a913634ce313c0893044c8911522745a8c50b334444c9b1d21d2268771aa7b85d8b659c16ce32be48c9b8a123c1aa4acbb22246c9495725e4fca594726e8784fcad93d2ca23c2f89c93f40c23c9305f2448e996354a98431060c155c478309aa132398ab88f64c244cb1532ec0fc8b2cc55ce315b1372063d8e91fc4650f0931c647ca9a0e12915554c919826994e18a2269c97123a324a38f72be65c2d45f1521d24dc658972cc05e9786b1ee48d2b12b0752cc6287b12b25e5a8bd4544981f97613a2940acc11522642f8a10f63f8ad819cf71764d89313c2d4830991827189783285b1264e448cc52ecc99691322225297115211a718832361c6ce89b9921526085493717c24ce90c7a2a192b79661524bca123c1245d4629662ea528d10d62241245d0fe17c479110931326085e8f63a44e8328b32324ac4c89fa225542cd1d1a25a8888af94a20c5a89191e51ca29760b32644649d14a6a8508d5182474aa9a92a455c51d3923a23459911137304e347cc7))
(br 73
(k 9 29 0x23cb321e484af95b2224ac19617cb311e2343d87308f25620c8282d9ee718d115a2f49094e1394647f048b1e11e60a1a25260966444398e31a229429cb5116244b587f28e2ecc782f19216638c3993332a4843d8a72b44e90d47c0a955cc144c4e44e42f96674847ca70b66991b06985f27e2966594111a608d122a284528c516a2f44e8c90fe8389088389d2e2504ab8c918a6543b88d47c13c9902b46cb08af8be1332ed1116a1965388f84ca225994713d47438c7f1d2071996909a62428792e0c5206478950c62a48e88b1332f441c478b34a443d1911b11e6883088b14e4a44c8d10f651c8791f31e484570c12ec47c889072c2464c90991822b483a560bd16c8d8950350bc478a48c5304688bb4340673a4548bb0a45a8ad1a21ec4c93a02b8ad2f4aa8991d229d8f34caf09902a91e2224c8d2222ac83248f54c264350af0cc23c1993a132444b304ba261f88f88991e3582a51316646d410af236464a08bb27a8284782b93d11e50464a0e46c578330841129e93f20a2cd1d18b3dc9088f83f11e1a44884595e0750f5050aa4745e88111213c63cb50b344c13d2113a1662f4579232be8188f8e6132226829526089f8818a93042b8bb0c223c4c93910725655d532223761984ca8225c8d8ba0c6242148c09a220e5088391614e3e88690746caf83306734c3053312e46813c5788328229e9586b16c47d2116a57c0c23393a44c2847f0b52642849b0a7a76304b308323ce908f0fe25c2389d136282908889391b541c4b9064344e57118213a99890b1e46c4889ca322ec8e8f60a923c4f4c7a3e13a3082e9760f6295110b315c0d2599414e42785da4227a4fd1d32cc7)
(br 43
(br 87
(k 8 22 0x22d2b0ee4f4b317626e4b8890fe046a46aa90f12e22c4493616612e6598a0b248c7b07b08b32c7b8c62962c29b85d09e3dc879393124785986091e4dd5308283f27a1924b9662243d9334bc3249b9471124ac91a3626e0f2598d618246c324cb1a22d45e9491aa48c2f4c50cc1a26a86a98222a918c92424446389d11226e9789ba92474a3a061aa32c4bc8934c324468a513232e4e533035a6e818c10973543552b059aae224698975cc3dc4aa4647419d4747c52c3597d1762cc528d5ab28685283155914a8193313932c564c10c60fe6988f92b3544ad1112b2f41ac4da8e48451c69a3a43ce9)
(k 9 32 0xab8e304b32cb493d0a558474853952234408d11372f403e598bd4ac32d1d0e343c29c6096a1962ae608d511f23c29cb51a214e5e8831dc22a6a820cb323c71a220bd0cb3044e94e3445a8479662567b91d64c12932ca718a2f4418b51ee4d843d391c62d4898911ec25659a5e1fc0bd4705391e20a6a87f2563dc8691325e5d84bd3d0e620c9589c93244c9b911136648122538cb116598e325614e354749392d44194719226e8787f25e2f8444cb34c27e8e9130f21142d89d2561fc112539aa18c3d8204a73444d95f18a2ec354658bb2945a49921e32425447ccb21e244bd0539764689b8b334c34d2f19c8d86994b26e23e6585398a14e4d87727e274978c90fe838598444b323e1aa8191e3142e86a9322a4528978f61aa718648d246c2ecbd0bd44c3550d04c98a1ec4088f2261664e89789b0fa23c23cb32ec47caa906222538629c622438ca90c917c86897a3a43ccb12f12f4f4b49952a6234af87f11e3548889128e4745aa0e122474e905f23e554d325c27a2f8e305f1a6838538b54ac4189e8958be5982650725c17d130c11aa3dc898c51323f8548a71ec444c907f20e32c8194a14e1523f97a1d22ccac8a511a44c5e8cb43420e358831112d45e8c92422ae598839521d24b85292b2224e48e92132c29c4e9211663dc889aa0d620c4c89707e3dc7482da722447b11d28e4e4748d51fd1f09b04da563249c8bd1d4608b50f625c2cd1d08f92ec984ba762a52f10d05e29e6597625e1ac538670c62424185d8f61325a8978319062449b0a734c19c659572be1cd230a91fc25cc913cc7))
(br 49
(k 8 20 0x7b8b33544787b04ea224541765988a91a6a88b0ad2d43547b13227a7b95e0d14f48c9592564fc9c8f738c2cd0d0a53a48986a87b1d238c569a62242ec0a45984788a5789911222c69913304324478ad2ca524718d141c358bb21a0ea2e91124659420d072522944a8344a52ea4144a88f22a9e95e22c448d3226204719960812cc204cb04b9664c8891112342ccc90ce15232ca109727a1acb503f9aa5d83f94a1963547489916a1ac4f0a114a1d48686b22a3a50706597626c8886b1822741f8b50be3d85a9162ca414948b51663a42a4949234543588914925a7b84e8c94dc4e4648692848f09d09b2443a8830a51ac9492123a51c9f81f9ee5783a8bb2261fc599290af0fe2844b93a112698f74bcc7)
(k 9 39 0x9b91910222231e6a83d13743c978978d65048697626e4c85d94a1ee444bd13944c1aa14a718bd21a222898b59065d8a913255c7491b25c3dc538b517a254c511f13a434948890f244c6284b853a42274bb2720e648825c25cad1764bc9ca3e1cd370bb2a4b985da4618a278409c60c98c507629cc594b25d5f2765cc9c92353c13a5d9065ec2045f12917a6085d8a912247825c97b9e11c7712943ccb12957c4190d0c219432c9d07611cb88731aa3dc3f92e1966286d1132d43547711a25432d1d1d246c4c86a8a52461b45091b12a23439899102568a927243c25c888cb2f6254469572722648d8ad38c2824343593d2264e497976234628991ee4787b98217c450949962f46a97b08f5ac8991b27654c3f8f716a17a6091604ba3e4543b99613c949390a5272628b50fe17c47a0e0cb3144e8c10e343c3f8f716a4d857c3f92e4dc9c8c10be41c8a8890b62d4879a60ea27a488c113d2d41d49b07f19c48c8b2222722b22653723e11c4e52315d1371d4a509525c4b48fabe1376ec7b91e5382351514a25c608a909914a8193a09512e2d89120c1524784f0fe19c2949b13a25c23483114152b5a3a0a747c5490223a246564a714a22c2d8831225e8628a513a4749d8cb2363042792f11d2a52111f0a54bc53848a225543f85291a2426a871a3226e1153921a5d98e2d62ec7b9410891364347485ea3e10652886a0e1a28ca66266888b99334f420c7706d23c2724153314a16cc70b09731d241c8c906056638a10a523c869374ec20d1b0d509729d53041a3e14e2b47f1824bc8d0a123e15a658b51aa6989991f0d62b45090d16a23c274772644588892d2922b42b4d51222ec5551f11f1aa9c88a93d1763557d11563c18a2353913225e96905112274304bb0a52b44cd711073545d51531e9b847cd547503041533554a48832824b4a58419ee4648690f48caf)))))))
(br 91
(br 99
(br 123
(k 8 23 0x93164af17a5cca195f2ae1323a897a9e2ec0ea5793618a2f8918bd44c2ec8f1071262f4c91660e90fe9588ca7e44cc7895a0e126338a11411429795f0af25e2854305f25e2f4bb6545745098f2be46497a5a4e5474ad2f0be59c719871162560d8630f660c478af14750c8386989b4cc51c8e95628e2851314357d7f1332522669092b1392569793f13f5cc266a7abe256a389089fa8e898559769e87193e27657c698579074acc58c7a5e11e9683f8afa5e4e4198a655c50c27d3b23a7183f9660fe4bd4709091941d3f13f25e5585595f4cc5145fd2b2ae4ec558b328e2ec96895a42b9822ce8a864ad2307f15723c9192b13e89aa609f4ac2948f1074bca383fa661661f44d0d62d45484995e2f44b)
(br 131
(k 8 21 0x11e2823a93a27a9d91924a08f16a284898c11d444c7f27e325290d34e42ca2d52912b4444487328a46c9c8d3232af8a0848475152434aeaaa4ec8d94527e3a4928955ac1d454c7f4744dc4e99b09634cc19131924cc9ca5e13a2ba4ec5b0474ac1cd2f23650c4ac3fa6e12c4a44793f2ce184af9215cc306a183e08f4dd1310d2e69989293d266474ab13b23a4b98a12122605297890a3a126958b507d2a52902916c9c8731d22549f0c64f92f2725045593d26e14c1544a9921263985e98a3063f83f8933062e84a4974cc59ca989993a24c5e8960fe12cd303f11e2bc8e89f1321fc23c9513d504615551d43245e93925634c5049f15689895a1a8a81928da9e4cc9f87f13d0f694864a42242a089fa3a0ea27a8e921152454a095e2222548e92127c5542b94144ce3)
(br 151
(k 8 25 0x12b18aa38bb26d2325a68cb284723225c3d93b14746c5947327a1454ac2ec531ac9986ad232565943993d23a659830a38bb2ca4d9792de5fc9b84712e4f43585326621c3da862566989c8b79924783f92b2de5984ac4f0fe1966992526e2565988f2f260c99a521962841fc51cbd3143157113d4e4ba8b4aa61193158f0bd2d65c4ba96928e2841f0750691425d9752243143aa362ca1765ea2a1762566589ea8e18a9c9530bc594770bb19c51d5717112924627a5a09e4b4c91691568889192b25a2a4ab8c905151c9d0bb2463248f04f4cc48d3f44c1ac998a903e12c9c95f0b65bca387b17626c9f)
(br 155
(k 8 25 0xab93d5044b26c3313346c9c8a912e8e8ab14118c4fcb315f5e44e5591395344544ace32f65cc96a8e28e6a88e8509c669943057a3aa98254a78ee18c219431662ac3995f4ec15e484829c627246ca295d276674d5a8e0fecb93f09f8ce51ca99394cc51d5f12b1cd2312b2ee2aa2ee71957654c78cdabe4eca788a92112332c5e97331e1569d95f6ac2ccd52720b663c5e86312e1ac6a93b0fe53d4711d5fc48c6493a28e9e9695bc54c918959522cc4d98f21a5045593314a67c6a9210fa25d2913927a3248f08e8ee4f4af8cb0d6414438b513663ca193b0772fe2ac4d93b12353cc794313c9689d11e25cbb07f0be0676cd4111e286509052ae34a9193f44c1925788f2fe4a49c87f0d62467191d27a4b47b)
(k 9 35 0x71a565cc8d824a699c65794302fa220934ac50ce32bc828e924a0ee8983bb56126514969672e62944e9431c6484bb0e30be2ecbb90209e674b98fa04f494869ab0be44c6312b34c1a43f0e321d2313922c1112e689a9e0ee5d96f07617c2d88b2362bc7f02d8af30ebf97b2ba59cb781f51534c484e329a50c4d93925a67c8d8d60ee24c4148a89d18a3f8c92ae2664d9560d32ca29ea0855a228996725a474b7b1e1c60b5444648bd1268998f2ae474b792e17624695891a9e5fc458ab27a25c698aa8d31fd5f15f12e1a63183b09622c4489b30e32e0f85b27c07e274bf8628734cc5d89b5cc3308e0d68e92903668ca1a5617c2598731e18cc195315620a13344459cb2a825757325a1569e98708e1d51311353c0c0a660f87328666d5f0d523a50cc186663ccb09b25618caf147133504e30e316cb581d477147184ae8c91522ec03271912176254268e906a15c6a8c5274474a1092ae650d5316f2f417d2d18117653d330bb4444352948c57ca185f2f653cbf9390c660cb59533364fa7e2224744ad2926660cb3011d2b4fc4fc5f2a64cc278d581dc930e653c999291d22544584a9969fa461ec17cb30cb27c9e94315657c4ba762362ae9185dade3a4888d52be12c9e9292fe27c8f)))))
(br 159
(br 123
(k 8 25 0x13e409c641c4c8978d66543548f10729c4d88914a1fc256308308b21ac475532a413944cd5254274969292ca5048e8310961a8ae94b5fc24c5596f2d421e4f8a92ec28a2aa8ea0e48c908bb24a59d3b0349525944f84b2564944d9432fe60854845a5a5f84b52b28641c2f8e313623c0f8350fe3045a8bb32a6289596611d1764849320e44c628bf25e9e85487f0921e4368810b62cc5289d2842a43085492329c4984992322c41d5315628a2b419ca753c224bb14f29a89860c612fe27c9b0ab24650c948352fc24c898bf14e1d45582590e5a83157315341c999134f44cc4bd292ccbd)
(k 9 33 0x20a2f225e5049d24a4740cb4ccbb13a919524449693b0333144ac2751b27a224629130cb4449da4215d2424449991b2555112b276196999831924e4719662a20fe97844d2f26c8e91b0a914218a4d91310e11c29a462545997a24a2aa4ac89a664b50d02ed23272574bd16a38c6597913a304c795727a4b4a70b31732f46a91d29e32c648e31764848688f2469488b04484a433164164b34ac31862ad65048886709514a2a53916a12b4a44b073324c182a49e91d14e2252b3064a43f8959962ac4792d38c29c7192b10e22c38d512522f26491148c2825495a28289862a5e5f84ece32f22cc5788b0ea1fc4e8bb2be25e25899b3660cb595327c2d252c9c88b25e5cc9697e12d2fcb08bd24259c9da4617f495552222847493d0a944c4ac9d15e12344cbb2a6a389305f8a95cca7894a4627c494a6a422fea18aaa22254545050355434952f0a2a8648c5488121a18c8e9d217649474848543252629830d65dcab9550eea98628aba46898898c52aa24c53a8e2a214ea5957256554cb8e920a4844a9434dc8ca1e23a2f53d2962d45489f2c24e5532ce564305430e65445f9832762bc658c90c64dc8c91b2d622299899a9a302a0895a5e035a1e29e9093d142a98cb2e64cc9589092f222a189e8934e44cca197e0ea64a52266898398bd28e5bc4995d25e4e44a54330621a6095513b4ac4ad3308b44c4dcb51212746498a0c51965ac4e8bf95218a90a96564485291564f48988e9212542a53738d07))
(br 134
(k 9 24 0x1362fc2845a5470f634ca72a624c16cfb0bf63c22ccb0c1274898a994b4ac48d2d12b2b217e968d522663c92aca25a8c8224d50d528c1462a94e304b58a589714a544a78a144c4e89d99630e478628ba1253146b0cb226968609252fc32d214a43545d8929455448e89553499aee514b89472f49d9193024cd5333664c4e8bb094a8e8e9411532ce2cc5f91d266a188e955282ab8ababe2ae50d130c55d44cc575295344ec6594525a464bc8e90bf4746996f2ae59c599330ee5056b1471774ad1502f4d553c17d530a12563f83397e1765151d07732c2ec8f09b0775ccaf48c63c9590f2764745489d29a8da6e03ca425d94d1262a444979182252928450a72744c89527c5044c82a4af18152d2b0bd57c51d4f0bd3023549f14132c256a5aca2b2508e912a099494459412be2746091915532c9491b14615e958c51d29d84a91e2763144849497a5f89d8a90972de9b95d3221465f89daca1464e8e912a46c8c94b28628ea2a1e12a354484e353412e718891a63a49094317e2f45952b14b29ca08b78e62de94871a9a242254a90a95e45553747507)
(br 144
(k 9 27 0x4484b2d21b4af29e6a42f51b2324f44ece909495e254829234cc3a429cbd1fc6746a8814ac224578bd49448c8e8b3a862ecbf84da564949496b32c1fc8d96627a1a49491e33a2be9486aaba6a43551d0cb5e48297517551c5794d0a898a34c4b8a912a2bc4e91d33a748bc8d21f69986292b4948ca5e1c62765694716622c5e86599227c9497e17a2ba6aa262564ccb59590fb4bc45897a52968294fb24a1769591d2365d44a967444498a98fb26e5d894a5651c5f88f0fe3187712929c4a48b1372544acc50be9f60e91dc3a4bd4dc1129d97d20a4b52b28c276a78a7a52c183ec94976b786a92918a18a7494d25a398a8862a564a52309525269862894a562765d92614d4b4a3a2606297a54c96a5e0a751d112369289b847a521b43e8a508a4944a9524650f1412524cc9289b2aa23c9e8af19d24a3a4ba9550d2154998a7152448c90932044a45394a29a5682bc6a91632452aa22ba6045392a28215e5493a18f2bce312517a4f86a8c909538c4f5330974942548b0a7266698bf0a72f43064aca88c9555290d513a5292f4445ac9e937073314b79511c618a9992f22265a0e0be4ac8794728223c4586984e8d31a41ec279822ea548959262565193d4ec354279290c44ec568d51c641c8984f8fa26c7304993d28e44c839a64b83e89d925354bb08908f2264e8bb25228c3ea5a18227a4b4b99416a4979430d24645499220e4cca5045a1e6282b4749aa23a83975252564529411f61ac4d95127a224184c50953046746d0c10c41aa5489b15a5d862a5a5784b88b0951d23497e126274608a920a5985690f1a92042ad251952542ac4b19227c5d54113d2561f4548bb25e8e8ba8ea4a444c9497528251c968791025648e94d24a26ca89aa1122aca783c9aa1d4838aea4a4f48e8c92b25d4c52f4f7)
(br 149
(br 123
(k 8 27 0x1462cc8394329e51c354a908734c57581116948c50555532ba8790529e31e6985f0a9aba50c628aeaaa4e4829f60c28a8e30a128d3b14744c1aa314448731469da4a4641f427d3b504b795d4eca5925142254ab90526644c8c9671362cca09470beb98354a28c94ec7188714e26c2f8b34b49e84f8e91aa166ab97312d51cc99071424951d08ea5a1fc549052ae43d7f0d52a62a46491d2825dcd78e32263eca39670be91825464942276838a324655c4d8b34bc22a6285f2824bc8384915a26c6a84d93e22c948829922ecaf09d90238c9487f2fc14234c499511463f92315343c2fcb32b20842b85fa761141f62cc810a952c5150f27a978a589327c5143fafa276258a2a8253c07f2044d90e16c398a52660b62b85087e136c58a0a9e0fe5382d93e2fc505431153244bc9288b1825148a9660fb0bcb54a415210e53a1e25429c9f08726c63c8918f12c4bd4f2260fcd50952bcbd)
(br 135
(k 7 28 0x9297315e55cc895954c5395f2c253c9b8932224ec48c8b1022fc2e66286b14e564c99391a63045f88b332575452361464e8a8aaa52c5488384387f2a44f8a713a24c2852315d314af93b05095229c4989f13a6554505e96554cb78932462bc4e95f26c26e4488713aaa854897a4a358a29390b621c648c51361f48b0a718a5fa5227648c950954148c92d)
(k 9 34 0x21c4e95715e17a3f93d22613e6a99b2961925682f4bb15e28c891320af224c1017aa60fa4f95729617a4494727a66c9b0a90fe66ccb17e1421425198a14a4f43151325421cd306296f2f44e8a948c0fe6284e8814a4cc8a91a62f4b301dc9f2748d8810d651c54ca914613e6a9130a957c9188916a09f4446595f15e0bc2b8d516a698bf09531463cbb0408552843e89f1772544d8570d311d48caf85e13e6a8c517e1764489495e15f34d1b2f427c464771462de5fa768a88291d04a9a626c25a2a1969486599215ea98518e32be54ca38719929d865ae623a448b513b30432ca7074939254658c109546c249290e91664e8733142724a84aa766a89190509554c948314574bc39aae276474999290fe29c4d8cb2fc5d85d8a71421963f8a30a72649c85392a46c1a4e313a1424bd5312f21c15c9793b23a54c6091b2bc57c9192f12f4a44e8e355c4749793b19657c999aa5485496f266464af95114627a9d8b51363154125a0a520424a2eca10fa142528fe152538a91fc698411f61e42495f29e44c538cb0ea448225152fc28d410a71741fc528d32b44545187e112608b3a72112628b78bf26c2a45d8ae0b52fd5704d8ae5784751525421c4489517e2bce90b0a2a12c92897a7a8d84d8a318a2de3e88130a2cc5693314e25e4a83f354bd4dc4988b04fb0e1aca09530be2fc49827d8729c5154705f89edb8178548be1125fade13e9981f8cb1266289485e92914e698a91322fc5294108a2b44f8c119215c2849d04492f2f4c50d3252658888cb1cc44ca98d31f61dc93069a220e65fa663f81aca32a617e539392e66dc49a760c52664a8ad1161242b53d2724944dd1b2bd07)))
(br 69
(k 6 21 0x3dc2929d291562fc4a9230e646c3dc94b220411849687327a6444a98a2264f46282208743d430899eeb8841c64a52474398af17e5c49191b5843148787d9ee674891662a614f3dd0f22244ce9053a3a48d672f48c89d)
(br 94
(br 174
(k 9 34 0x8d9923547496724a5c43b91119650c8996f2be252102af84107d3143a889113354314551132ac13ca12ec13d7509b95728d391112b432c734bc2ec448971963a4c194b2e6444928ad1923f86287e09b4dc97894a2618aa184489b86d15a6252f22292a1e0a51aa1a4508a32ec9485da1e2524087f27625465a462520da928ad2a411257ca58a34a49f0c92cc1844b9291022b44f8a909f44cbf1370fe1ac2ec3f8b092e2844a95744c5984497e0fe1f89f454226a38bf1f643c5693934c0d51124d976608a88fb16f21c1f692a524448a89516627c9e94e112254a1851a6e2ac43c3f9413246a8812de34c285150892a48885192929c2a49f1822b5070a32ea5949e9510b65344a957296514a0894a761ac7492d2e62ccb392324c34c25ca1aa61a625d252e630441c2848127a518509264e421d2d12a2865ec9b10f0fc4a4358fe2865387307f45450d23034a8e31ea9a262525f86496659c24a948d51122549f0a1a0e13e89923504f7)
(k 8 29 0x314534a2894b122248e9670ee07425ac49510ee3148e93928a59c9ba5e25a2893b2ec4a82cac493923644444a4a5848e8d31254a54714306325e7dade1425d89715264c4a94d2be4dd2f1a6224b79412764742591b07e9e88793e11227a9b8fe07db1e6acb78ad27a1373ecc98ad4b52f27212c4a5692824444a53b28a1cc1f87f13d46c6b062895584c596f12f59c3ed4f32229e5689487e27c3f89b92548d33097a2625cb29573064449d96f266474a385595e6148da2a11d50c9b9292c259c8a9331f657c9e89f29c44c3f8fb2cc25a899260871fc474c51474945849ea5231ea285787f16c2bc21c7f4e45bc9ca9e23a0af315391aa204a28b209e53825c62a4a878878ab076164248d528a2289ca6622a1466282a92a2a46090f15e648ad11308a2862d8c927ca6a0e14b4bca192d29e1cc8a8ab8fb44c1f62998a29e5984bd6128653ce914e12953d0f0b311d41d732ce23a9989788948cf7))
(k 4 10 0x60a5e3dc4b87b9a625e9d9732361fc49911))))))))
(br 85
(br 123
(br 144
(k 8 27 0x748c109f3548e8948bd5141945e9f6152478548950c13545911d2cc4945fa0a0fb2f4184890e92fc5983a51d4f43a4a32260c26a95a1255ac4a8930c6604948a89aa164548af20a23c970a298220c8293a08b2246385797e52817e51c91a3a748d520e3049295d13a5648988f14a628979a92524f43e8c52ea41c464a51072a4514c13246aa6e3ec628a50460cc2183b8c64944387d88f28ca395f1534fc544524fb48c2f52d047a767188314e31c13d130fb24c0bd224771065789288d2fc4ec9f12508f5cc9492f47cbb)
(br 159
(k 8 26 0x8393312516517e9ca76a6a4654c438c12fe5d81dcc11aa1a48289947448c9d0625488f9262945688c91f32441c951231924581a4a92d44a44a4c112659817eb59664cc4a94727622c6a9231762d8948d54b4474c50b32841230fd3901f9664385392215c5f9772be26ea993b11d132998c48fe1391dc47cad93329e26d573542ae8f89c8675ada7049a724a405e8eaa6838d3941137414948d509b87ea990717e5dd7f09497ea38608a0a0e6483a5732ec1529993e638929511424a4b29070a14cc9d9231769789b93b1923ec1dc6a88d1f623a55c5456b2b5232fe11d3a456a661333a565133246608918c61391aa8f92623e9e829d1d54c324355574a449454cad2cc56c9283ba469781f87f15a494318c51d247c5fa0e5e89693915748c5096528e324a88a3a9a4948393d15a19d13)
(k 9 26 0x23a1534bc51c3fa3a494b980fea99412b29796629c948a994657c254af4dc718830c53160a554d2f15311d31d2906352c4bd2514f22c2be9792a8389791d25a2bc458a91262b431cb313620c71ae20a32a626c4489131e32454d292f44988b09753c538af12a7d838d1d0bd2bca79074cc4e4a392d2fc4a48f10724a1669789d14e4a49988311e38c5f88118e4f81763ecbd12620c50a522a62795f0ce254488b326623c648ad2e289852a5a5ac448bb2ca9789f13629c8391311e5f43f95f12638c828bf15e22c4aa321132fc2ba9785f92f1122445d98e5c4bc8a92764753711320c2eca715e4647482ec5186714e9b9f61f6458e311e9191f12508ea0e6393706148c718a70a90e348cbf0e310531c9f0d522c4e8508632544bcb509b9824ccfb0c123a59891a5a0b55ad1f0932b42729d92f246154a29530972d45092d15a47848cae8af126274a90bf4742a94516a2b4a892d14247cbb09d12648c47965176224578a320e47d191392464743695912f2ec2ec890ba2462d8af16a18e4a8a13141f61fc4dd232e624cad8b317e29d1d26627248c5f8ce13629e6a9222d624c99892a8e4bd07031a8e5ac9f16f02167d1f0b31121aa8f8e9102254c68a72b454c4bd230a25bc4f97315e24cbb2f549)))
(br 131
(k 9 26 0x18253413a2f26393e2bc2d52911228c928a28a32ca40cc10c2bf95d08f28a9e8d316525252cd495d15249429d3d0ae23e308a10832441fc930fa5e84fcad2fc304e322a31449463a7e5744a8870fe23c592065444bc2f50345444c8a9a20bf455111412525485e92233e12a8da662764189f15a18a24c998d313e2fc94881ab28f84fd3b5244645f9112be21c8a850a6e538504c118a4a4e34e41534bc819372668a91b2324eca084994a1f440cfb13b47c255210a111f40cc51150613152515308f4548f93d18a4944f489a7e7199223e4cc71a1aa48bf24238c628a31a6324b79812ba4e492847d414f4434a71214dc688a9a2a12a998908c617a40c608bf18a5249f8a524247c5a4fb1a69787493317e3149292144c4ecae95327e3144084ba1a2544ccbf1a28d8418670bd1f64f8af14a2fc868a310d12654c4ea2a25e5a8c50a3242304c909f21a4fca14a44cc8a8a327a4a450854cfb24c3258b0d55e4908e911547c29cd311f27a608908d138c2847495e13f29cbf445472f4b58af12e604174a91aa23e638a29d2324a885793f20662853aea23e224539772be4dc419532540851513e2063149fa5e11f3a50d05798a24c81a4202120cbf02134c5185251f146316a988fa7e5e45f8a3a1a3ec909a210d54c51851926192908a91aa25e8a849a3e9488a88a98e3046a89518c27c519290c2224498a12de4dc6a8d31823142e83f0fe2bc43862a422069e84aa920974850d38d1d)
(br 99
(k 9 27 0x2443a4a751c9c93f18a3249084347f18a274344a70e65e40663b90514e9993f1929b8a389ba2ab7897aca27c4bcb987b2ec484831234a418a4d947272304648991a624c94ab613a08326cc52322449c90d30634d7f1231374cc8a87494e18c39911147304b28185335fcad833a522ecbf097a2a4348c9713124ec5389f2fe484648979765ac57d5709ba2a2ec648f647418cc122259441a061d21229793323a17c3a53f2e662c2c8c91764ec25e8193f2b22942987324a4e4648d34dc20cbf4f45cc9c9151034dc6488314e5983153913a5349092d2de22a40c910e922425e9ca4620c5f84b440a2a4f93d0830ce28497a5228e8889985e98a9f84e53f31213c5ad6f24c0534bc488b50ba7490518a1aa3392914a48c49850a220fe4189f17e5d8c944c22a899230a93042763ba72182bf92912a182888a48f613a688609753223448894d1268e8a491d4f43445251d28e2946992922627cbda5e17e4bc929920a93052108d2425d89f841a261245d85da422529285051321c12c9f1254442cd2f12f474d50c10be3544aa0625e50aae4748a9712ca5a4a78971222ec53c7b1154444596f13f2925c53b15727c4ed9b13f4e44755b13327e4457f05da468182fe8190d60488abe22251d2111d1762461f99b0bb5cc4984390617eaf8d3a421730849f89722aa389fa7227c8986a92340d6b12124a4dcd294512e4fc3389da728d82ec7724244c8e8d313e4652f3a51f)
(k 9 30 0x4a43243398a12a484a49572664fc48caf1c611d3150d1a21c62769c95212338c8b11327e4758711521a51c448d124211297aee22a44c9109f9825397e0ee74952454528a318a44d2319216c9683152348423cd10ce29cbf22224c5095317a5d88289b2222642c93b07e20a479891d28186289b9764a49c9f6054a262f45cce92fc298d314613ca988b12a46c7d85da0627450828cbd3144d8930bd29c7190e08f1dc8e8c928e56c6992e20c26e9092f2365687196613f2fc525031c64f85e89faae294688991aa274478910d115a354b518a2fe5d8305232fe56c4b8d117a8686a8869d234e9293929273caba66242698c481d0a24f4908d140c474b305990e13a4b9031a623c10e6094e14e5a843a2a12e2d49510312aab84b8812244bc999760811924455744c23c324ad1aa2642791316a718a78649c64545d8ab8952428189092544c4a462d3f444978689a6a393e46c34440c2915948ca490d12a24a90890a5e2428885093e097a065d92e1a238c6a8994743143148f324354b58d324613c8e8952962647499f25e9b84a9212724bc748d311624d3b1772ae4183047706720c86833a7e55c5ad2109d14c484748c1206194a913e22c8888692a264508c90bb3441dcd351c4349f8998ee4bd1b2bc44c234d11570e351c4fd372f6292595711410d43a48d07d344195750a4a4a44c688e321ca915a1372224a525276344b30a91a2528688294ad4fcbd13f2543045e98a1251dca393d2da4b4ba94117a4a48d87f22225e4384794a3144a839916908919bb29c23d1509291a28eb58a51c61232ca52d2526e548952a22e2478a392228e4585497a46d0d09185251cb58c912531420d210915244c8bd22a2548883d9a24bc4fd3308346caf2fd1f))))
(br 79
(br 151
(k 9 37 0xae8448a9a4a3552b12e1ec5a88f16610e7da525248c8474928af32610c44d5d4a4a884ea8e28d070e64e4818609963043e93a254ba9390f6284134ad17a13a52865ada13a648408e62d4354af0c95942cd1d2d61a29683548e9964485991e20622440c7f31c2bc5993b0ce4ac4490718e4b48ea8620689863a8e0965f87d8c708912ca39a615752c2246b0cb3ed2512b1122849c8b52da4942cc7f4a440c6391d2522347547c3544e98727257c8188f2a65845f96920a5749692944435422259a3e13616688859a52284af03595e1642cd590aa2345089623e69881a0a20e1d54706887f0d68f903204274a904b224ae8468990ca254898911a220e5a89d1521962587d0a12040d65a91e1d2a38a3881224c70d117a5f84a4a12321dc4d89509d3445991311e2fcc945435424a53cc709744ccb11a26c6088f063a264eca28d12fc40c770c62223988f96612e17e60873222206748635dc2668f92511f2cc47cd51d260ca1ace2065148a8cb1aa1666889b2c257450d1927e59c2cd250c61cc9498361c53d5309d1aa57817e439531aac38a1abe1152fcb320644c2fc334ac1668f88fa6625c9091124a4acad8572c262cb79832521cc899432a618c479f62ce519760bd28e11e8991123230e9587b11306cb58bf1362842225192b29216c348a12043556f14951417aa88e628e9493b1835dcbb09b2bc4948c95728644ccb15368c494d343c166748911523244c8118b330425843cc12be234bb13a4a49d8af007ca1afe2949b31c2bc7b0a19d26a83054305b2ec4b4b32ae4ec8f0a5a4a99843d2b2ae4b49d8d11aa23c9992515e3b85e8a59663545d86998e1dc8ca3e15e2325994612b1f42ec9b0bd2cc2ed1f3423042ec690c14ec1fca10a49762849d91f2661ec47899182448598c10d1166a98950f64ec770b507f2ccad0bd3243042525d9af2f5471592bcfb12918e28c7d95f41cf7)
(br 157
(br 129
(k 6 22 0x4e9073a4c78c90832bd2b2a212a9989723a2b28c88aa9607e9087715a20e254e30e3414478fb0bd28c9f8b3)
(br 131
(k 8 19 0x10f05e97e86851860a1a21a4985faba4cc9f9534a40b632c8920417a3050d10d2fd1f0b390650c49a8a126126254cb35428c8f0bc97e22a519111264fca994d15c791962644e9190d6254a98b51463042b8810a32b4478ea2863045a9531265388f846a8a222348e62863248e99b1391e42345748360c928aea22464b497f15f54c16a7488e11f20c9497e22a204a995d2fe5344e51d0e62fc8c92a16720d3309317e4b98e17f14a204434a3272324ae851952444cb1ee15e3dcc70a310251cd289d152146a493f2d42545a9aa12a538474a593327e494b52ba4348891f3ece3)
(k 9 28 0x5385f9112425047d83054d14b1f69c85da4a4442545d9332960f2409aa1261549286b22a5bc4e8832965986592a234af8ce23c548d11a65bc868bf15c2cc1dc951a22f45488924a354ad0a908f1cd2159c28a534cb2aa0f63b83b8bf2b44843ba4a111725430cb65c1e49102b1968684a8ce21a4c92e16a2f46888b0d65a46090d0d32fca28719763ed4704591224c658bb27e50ce910d02b982a3a5210224292892ade32c7d852a7224c5551115f1f65545a94b1226a89093a1f617e9088d2222d4338bd2727485da8e12949449a7e53a3e4141f60c8cb2d24b4a70a716c3395d17a2429490534c5a83da22114a684992e3244a4af1771dc32c9d0c61d23983d87716929cbb43c0f653aa60832425fc29c1707e66c5f84b51c698732b638c6583c9391552528894d111494444d50d51961aca6b0630457d2114d1215a51907315938c8a91913a2242385b09620c999475fc17624c6514e60c448d524a2d4889d208d5a455511111524a68538bd2924fc2da72464950e90d638c5e8bf2522d44c875112294489151922424ba828f849a0a07489920c3388b51c6995b1c632c9c83e54cc710d0ee12ebb91915e5189583252b12b274c79790ee28cada8e53cb387323254c9f8e329a2cc99aae1aa146494948a197a0fa4690f18e1941dcc113212150d67143284274e90c71c66a84192615ea9828c39a426981f8a1aa624c6987716c1465f8d30b650c674ac55d330e35ac2fc7b11e1d210634c4b0ee11a7185e92e0e45acad08d3242ec9593f2de8785d9024cc34c998c71aaaf87192606b59c7189719ca5a3e0d5304aa8912c24e4a991d252344484ad1461a69592d0c151c52815a1d9a65e8579923063393f3ecf7)))
(br 163
(k 9 28 0x12d40c9489514217e359830cd9768997f24a55c4184a4c12bc6888b14e2644acd315a143504b493938c0ac2fce312b50c818c90e924c7d8bb1a68e88a94b2724844ad2927e88a3e1c68293312517e0f2888b513a4344488884989d40c4ad1f27216a4382ca0a14e5f9820c1226958972661a64d90354c2ec5a84a93a2f4448971a620c4c8a91822fc47ca73a44543f8892c225a4d893083242538949160be5d82d88340c134af9a223e4b9aa638a311128ce32961d45495d0ce2243f86894e274498c123e14e6a45e89313a47c44a422644b49c9d251447d0d2261aa17e888a115e47c28d0d10d24a608b50a354c5397b4a423a5f9395243045fa0a29617eb58609763ec74a7e1112fc4a4e313f41489aae8791d52c4989d29a3a4a89452de256ab8970d554cae8d10bd4845d8a5a5a23a8a93905f0bd5fc5fa521f69f871a1e2562fc718bb28c4b474ad6252525430e91822d45d8bf1f624c4c96525a4a49f96b2ae4e48aa821823a4b29331262b44c8a1242899ee2822820d643c4b9252724451f0bd4a45186a8c13dc2d5150d1274494569921ee254e32bcaf88f9292fc224519025144e42d58326617ecd89313a54c6a90329d07)
(k 9 34 0x14361419452d0730a2b48c99516a242578e92262fd4108d5c412c564484a55046a8994346252d1a21264b5691293eca488147c8789495525a584ad9492a25748995714e95832d1f2263a46080cd4112c7d96714e2fcbb11f0c14a4ba9512f615e6a919113252c09710ce284b294b2ae5749690f1322b4a49ee08192b232a08ad47d3908692b4a47ba7e16133e0ea5145291aa097f16925c6a8ad29e3ed33095a1e4b47b946282252838e94541f65344cc8a8961269c8870c732494a3e4849f88fa064ac2528fa0e23e2666890321e43444929242c988a8879765fc9590d1aa2b453a861ee51a3a27e31c998999ee828b39290a1a3e9589720a5748794d1395242fc959761f6519130bb4fc4550309ca3a99874a5a889291d25245390523a4644c8931c67b8c924a444b58d11aa4fc2b23a4a0a864fc828af14224c29d112665d8324608bd13aa18f71ec59c718ae0b23dc3594122a518538d515a2d43990d232304498f723c2ec959052960af354e311c2567b96b2ce504bf87b22a4cc7710f25c4a4958a3266af81c65387744494a9e2224148691d29a4fc99895966505570c12ce282af9650d211c4b8e927e2643b8ad24a284a791120a898539432264fc7192522211ca789731c2a49584a97a524445332721d22d8fb21e52c55c5e992304304f715a0a34a41ad1514b4cc2849709d2b4344639c657861cc72563543b8bd15a43c4994b29d0713918e0fb41d3340c4a44ac9992525257c4d847474828a711e21ea18972222bc6394f34d53))))
(br 73
(br 145
(k 9 34 0x1828f8a90a911f4e49913658454cc48a911123c5da2611147c239772a6af82aa8ea3ea4862511252574a29492ee504a993f53c264a38c11fc8685289912a43420c9c9522265d8a69292824cca2915274a491d095226959aa0fe4cc47a0a4845d9571dc1f87f18a5b4998548b511e4188f912152239212a65844ad4909d256af95514744c0ee8fa9e14c4d9d211f2ce454190b61ec9490524223e958e321a538508b514a26488841a6623e5d8470aca3e2988f98213347ca7252132414899212c218a74a560a64d87f0831ec47c549c62798e2b43144aca743c53419c4aa3e1527192b0a5a3eab8548a24e4b78aa83ca3e4342893b12b304434e30f6b988f8e32b443c3f0290a7354868b521e2ec609291110b5354648bb1a20fd4712b52c324ad62431d0524257838c7498e8d829cca81495e23c29d391028f8c92362b447cbb2a644c9094f4642bca30718192be0bcb589c91e46cc720a2b44389b25616a87887a4218e5e8a31a269851caf95d64c2746385e4a70d12bd1f0a7234a9aae5d431d4d0c15ac31c7b0a925654d490c12f28c8ca8af35654c990fa28429c608af21e15cd595323c9086099211f29cbd0a70be1fc3089914223c7193614d31c5e89b2566982a45088b16a2f4b5a3e23cd58a528e2b4aa85f21e4644d9532427483451f27e2bc47c5f11e6aca99611365d823ca728c4fc6089b1a24aca58532ae2f4a38ad0bb47c23c670be43c3d8a32be18e3fa267b829c579822be2bcd10a7444898e914d4842bca329e40c5e8c528e4348d9f61290616aca729a2ec4e87f2662f24cc449291d24146298f13a4847187731c64875c274951d2414c719c4447b0bba3e43894946266a08549f6454cb)
(br 157
(k 9 36 0x28c0868f90d5e41e52108b64c4853310f2444f57b2ce38c23e179292424744cd0d25c23e5e8ce27a8d863d0f53431890a566585b13a196649470879963446491e2d42f441d0718a1ac8293313228d5363c4fdbb10d69c224a90839aa6096f14707c28ec78ae2b451c832361525248e91922a22d7911e18a7182a5792568f847d0f11151d210a315a6881393f2f25d4ad95131e5ec3188b11f3448c97d2de4f4b095325a38c47a9a0ad266a696a1aa0a26293a0ad2a4c92bc2f4908d121a2a47193322a23c5a93f28e47c77121121304304a3a1e54c5a85a9a21963b94d0b623e5e84592e698624690af3541f90d29a65c469412d646c29d770c925cb3023a3e23c5195320a4f4b38b326619c959762aa434718ad1824449e8c789729616c9e94d4742b8772be4ad030c38658ac9a720c5705750461d192d623c1c62d87e28a13ac9abe0792aa1f8b3abe43495ae628a11a2d9391921dca6b1e1191e46a94925d1f2ae0a2a721dcb4a3e3a49e90d2ba55c4b91d46c2d23548a94532663c2d846a7208e9f84ba1a8f95313d21a9495d13d2d254c4b85d46c5248d9d20b68c8c98bb95f27eb9a5623e3a4af8d2aee4fcc7a3a838a290d29a5749697518a29c578e32664752111b10d2aa5149493d2d2256d389905e1ac4b8b4a362aa6089c9c68f857aae4cd47157196828af883a9e23d030a39550c20f248853460ace4344891a16c8e874a222ce9e92147c959a663847cd128a51c9c95325a4548e92b2ba15e2d85799243c408a68d548423c182479475249c8d134c2bc5397a1212bc3587313a4583a4bc96b2aa11f5254d34c9992d20e3448a92b13a3247712b4fc12b27a2d9794a47491d03e2dec39472ce1dca487488e20c6995f25a4cc23c9f846a0e5249e91d0f62e6b589c992264baa3e09e9522351f17a2bd4d12b484c70468d12c257ca48af64c43dab14d4f4d3895aa6256519672ecf7)
(br 169
(k 9 29 0x644fb565292ea59c3f8952a225ca29152425249e87b2d628e748a7a26534a082bcc58a74ac44d791661dcb386aa4221e968299f60ee3d8ab9d2264a48ad3dc2429489918a57c568d31a229c8894921a2bc8f0908d32de51d2b18e38ca693d10f444a087ba2a44c3d96b11e2cc7da0a2828c8a795b2aa51c4c9390b34b49e96b2324453f10f1f62cca094d0f657c4ac6a8e912e1ec3b87f2ea5aca695f3dc9c93f474354638c9a0a34cb58bb23a51c8887f4cc34c9e92b14612e578b321a3ed1b20616a28e474354ca96d2ea4cc3294d1a24343051d18a23c4ea421a29c95e15e4884c99231e69c6497329e15c4a5391c6264508e92ce13c479771226389e92911e505151290a163d1306292e518aa8952963047195d2923142bd3928a44d0f0c90bca7e57a3213d2bc6097315a15e748a12ce2549f9130a926c4793904761c878a346c12a314564c12724f45a94b1a231c315211922824e88e95a1d23ed1121e5788e9469584b93f256af88783dd0f0774844a90d4ac8d89709e97a4e4af0ad16a6888d98f31c2de5798f4cc31c8f1290d151ca48ad2324cd4f34d07)
(k 9 35 0x13f08f8b612a869031a2578e90d134c41c74b1e0af5e4a30354e31a647d072664a44085528a3a48da4223e53c771071fc4a49c8a92221dc3f8609a65750f0950952d54d0d516aa089d13d25c29a8f8970a5484355111f64f474825a57a3a878a6ac251435460a5213629c570651dc4083b9465e9130af0e32b4c90a092b52c4b91b27a3eca49130838da8f84a94615e4595d13f4e42550311d3a44c8773145ac3389fa1e5d824257a0e28c5d94b11d0af4a4748bb0ce34d2b0ee3ec2ed130bda528793f3dc2bc15e9596b236514969392ba274548d3304508e911f4f4355411f62369597d2de4f4358890ae5792911628c538770fa284b08fb28a204bd0b526c2f88a8fe1aa38cd1038d5525a579812ba4e4268631a25bcb089d102294a28fb1365689e92925c15cc9071a9625c2f8a71363ec9c95d0ee6291317615e15e41d2b0ee252879ee2525acad9a703e15c339572c24aca291b10217c3b89b1ee3ec89a7e438484f722629c9ea0a16746c748d12c25548697b25a4cc4349b11f0bc1f88d80e11147d3d2e623ead8f705f4d50cc2bc5290d1d42ec299d29586088d9aa01c7f11f22c2b247d111a64e49990d23a4c84191b1528985486a8772061543047512e344178bd07e22c554b52262a4528c49328f89b1a63dc99ad629e29c8692907e2343a51f2845749c8b9a2225c8e9c65bc256998672260eeb9a7e27a604355150a12a4ae86a93d4e47b91b0af3a4c7817ade0aa9065cc3e97547cc18f72364cca697d116af89755cc7))))
(br 67
(br 151
(br 123
(k 9 30 0x1f64acce88a87e3449c86517612d372cc4a85e8bb2b42ec5287f51428d650b61ec24a5942864da8a5d853122254e913241c1663047723c2ec204c116a254690bd07d97a55cd084b11a2a4b30f641d2906885da922f5370b35149592934660c4c87b0a548d1f08903f28c3d90715a6acb285b1322545491f25c25ca10a3274b333a5bcb09790fa3ec8f92108f9665286912a2a4828a10b61ac3d8ad20e51460863cb325c4e99211e0ca23c9091d24a43d370d216619832a5614c4a9471422749198a125092454878acaa64842ed2323c468891424a44b84793a4ac5480f6688a6838331323a42ccc10b318c3448a97b15a2d46089d2424aca306b254484519430f6324ba90722a4a4569231825e95e2ea294b291528a234328952da104748a90f6304ac89913a2245084b0ba48c478ba92111555c4e8c112a514828972ca6485190513225c8788912a1a44e8a1314838e612b12b50ca985e9f6144528af2ec2991f346254839aa1361661242cca1286494688a18b323c5aca1936182494a18ea14954d2b4dcc18c989b11e292929792c254c274a10ea50d23137354af98e2921d24b4b5246142528d51251f60aeb093d1521cc638651122842cc9b0f61acbd09718f26d071530b32f4c10bd16cd3)
(br 131
(k 6 15 0xbf17a12e2bd290c513625ca50478ea5a8ad12b2743984a4cb11215e4e94618a32d2109d0a3454a932c9e87317a2045289b1525145688f182355032921aa50d1f)
(br 125
(k 6 27 0x4793d29214cb287d1322848f8ad0e64a49585d93a11e548630af2545a82d4af0ba2cc5285da3e5d4d10af2f411e5291d15a47c8191223e34523097204a28479aa26ca38d3)
(k 9 29 0x32c69a2a34490828d154a49f82b92340c34494aa60b3454d511f252a38508891aa414648d32924fc9491b15a43c908c1152478166c395f16a9587b3064fc448a111e2428d82992a50c8792331447c368a31322d4478970ee26e8186a9a22495e26c28614a26e6aa0614a3183598727e224a91a21aa4b85b2520ee8789691548c2f4492bc2f43b9465143985e9025d913145054a2a9189b12e3042448f22651c2b54308f4a45a88989b8c6222918919a222232c4791361c3d859b36252c188fab62425244b9470c6414b295d27e584a2ad65d85d94322252c4c89bac260c449291961ec2988f1ac14a44c39976246548bd43c14a59a3604b23647cc19662265e8c12526282a51534cbf1764dd030fa2b4828530e628c5091b1114ac40c7728a2064a84b4af48c52881a4223e94868a8e1964dc829611321f4508ad28a254c90c91322848a8950c63a46a8730be5488191f0be2643487d14225c4a96a26c628812263049d0a10a522440ca193a15e6084a5932a440d391472d45989c96b2a650c47cc912e2fc69947246b38a68891450cc96ae216b0f22226892947c4d8b5059a3e5484947425a4751f1a69289188e97a254898650ee152449190a935415e659113444d86709b1ec4e48f0e91964444d8b32fc28457a8e1524c83a99217a2484885799251c8989b27426c5091d17a4ac2b9450d6264929472d51515d0d667c2590523626e2f4b894a1ecc19530a1a56af8575151154ad2308fa468e85a8a125c48c89a8e6289b96b25610326d5f2222fc50ca991323c0c2748bf26e2344888f23e32c4548f9521d490a461ac4dcb309b0912cc8c95b24a2fc3d86b16a18c8996f25c2ce818a3a262a6c9896a4a4ac33859d0357c648658454e926d2311f1ec3a4bf09d4446a426cc523d8715325648c8194a18744c3384b0f632cc193f3265ecb58d0a062f6a491d25623e4ad5f17e18dbf2ecc7))))
(br 89
(k 0 0 0x0)
(br 163
(k 9 32 0x419392521aa458a912538d0722a5c4968458bd1d22745a8c926e19c68a3e11f50cbb0e318c4c8838e328c20e71ace1c620ca9a36578b594329625c4591b36e63c83abe1761dc5195f14e46c4c8e92ce918fb13614e699132ba17c0a32ec918a123e0972d51119219cd108e9a25488b0539022a4c109095e4a8888fb29247c8397d2de18c4d85a4bb4dc34483246514459132365e85e8d10fb2ed29027521182578d49765c4369232c226cc50bb17a0a72eca4907444458c52ca2555d0d10ae1ac5a86094e38c2bc8934c50ca49114150f0d112a18c28c7b9070a62847486b08618cbd1072a42bc4e93746c918c7a263ec8f8fe0454831465e82b9522543dc8b0361a23184ea4611f304e32bc4dc689761f48985e9a606541c8d9130a134c7f10726c2fa5606a8a65acab91b2964b44d8f71f6a99234fc4a8bb0c64443e9132562a4e328a284529151152d46889711623a5385797a1fc47cc915363cab8a30be15e9f95f2464144da0606b12a0d65795d3044743a9362263f89705a8970f48b08319c8885e444a3e4fc3f95311f2d45e88b08b3dc9b9aa23e2266a93909e26c2d93731e1fc35a060fe318d30a90d6314829291921f41f52522219c6889d0c634c4b89b38c2224c8e32942249584f0ee12ca996f14a26c3f93f2ec2d43c9421211768f92512e2642eca924617623e5a8a091244c5f0bb2f447c3f11b28614c4f09d28420c3068f92b226495431acc789591316750c9293920a4757f1ee54cb78bf8bb4fc2ec7f08318c2462f95311a3045e98f1155fcad82f0bb1fc8e9361034ac898b5a3e9b8d33a4c708b0878e3414a28aba562d45290722a54890a5a0e34851107f15a29cbd11f19c46c29c71a561949688918a4c89584ba3e0c25493922a1fc314bd14e4a85e863152948458632462362a4c116a25c4d9292221fc25cbb0c15743052117a23e5286091f44cc71291733145da7e344bf)
(k 9 29 0xd4cd8549151163448d092a2a304658831763a44a5391434ac2ed671770af38c771ad07b45425aae0feaf98331c1c69495122a16c6589d25a40c570bd1374a47188a95e3a49694911640d410e30c51c65fa3a14938c8a8e929c3441544dd7331c2fce311d2ec224ad1372bc4dc33e2598e57c958690c55dc0fe5fa3a3325789b87738c65812cc715a2ab564a427eb392b5bc3662ec7733632c4792929c4dc818c70953a45049d1c7514718a294e4a43457725617a0f6638d122a22d436541d25489d176256568a70639825785ea5212b2a4e31a24683b8d18e926e51428a3a1a4478cb2051f0478a732a4b4a68639d21d2a29411b532c29d1d14d2745148e8a52051f15e13a5445388fa4a25432cd10a944c908639d218a8a85da0618e5e853a3a2a247c8a8828ee474469212bd3713f4a455ca892946c610294c747c719212ba544be96123627e948d315e4b5110bb0ad2bc409f62a212a2fc548610a50fe6389593a4b44ad410c713a9f89f9512bea28c10af14a2548a89d15a18e5d8811d42a4458d129c345290e918281a3e2ea7d95d242c482fc7487b296a28672d6264be9772c223c2f49595e14e4e9b70bb59c8991b0c10c1152a18c914a2ec688a10ee718718a506917a2a2469291491ec6897e1d44a4b513a2968e8c9136ab8304af1766282fd4334d0f15150cb793f16a4b50f13a2f4509552ce3145452b0e355c38d290fe264af9132324dc8a8e90e334c8d8fb54c17a5d92d28c15e568a99465144d8810c795a4943192b2ec3f86923a50447cbd12534c1765e98231434c8b0e31a64a85793209d2b447a7e0bd50c718771164b46487f13728c304d318a9082ed4516a4544a91f0fe2741ccc52ae284459d2282624418ae9820ca3a847aee0f63a43f92125a8e8c90a91767182653f1825247187f1762bc68a721820c2748af0fe958608e927e4a4af87f0a538d5331cf7))))
(br 61
(br 145
(br 123
(k 8 29 0xa18408e908f3545aa922925789baae22c1dd2511a16c22d1f29aab92925e564a2943136554514998d55242444d14a16c2244195e23ecd8609212341dca4aba32417e46a72638a48bf11620c718a4a3e50c951490c72bc5d8e354c50c54c92ace32431ce31492b52d0a928c50866cbf2ee1d46087728228a4dd1d25235429c584d531c31c9105697eb783f9922ce8792f0ad2bca98a19765e86091524a574c093923e3a45d8ad1468c8478a18b3a3e116718a2a6e26e298952a66a85a9252942ed390af18e978af91f2342b5190a726c2946399215e5184d97a18e698519372fcd10bd0ee284ab91f44c2522d4af2922f4fb)
(k 9 28 0x26e0fe538c92aa14ed589bace6d426c53af260c4bd6f03b8bd4e4a715a2ed372420eea48c5a3215229c691254b4455112fc0a34dd1550c898a11f60774bc545ab32c324524a72743142ecc713c4188b0c508a95503f11563cc531c315511463245bd2f4dc508aa8a114e4e8ad0bf2ec4545388b50c418629f65783a4a712f14e284279132ec18f4545f9131f653c2788b2a6485d308eb785f8ae0861525d8ee6345bd570bf0bc2fd9b15a20c8f1390af1d4d310d1a228c898bd0c7485291490cb0ee4948d9572fca98d10b6284e305d85d94e8689d0d132c4589ca060a731620cbf1dc718d305d89d3a44a957095554474bf0a9344624750ac9024dc91167206648b3a2214e5653931c2721322a4bf1d25eca789db1227409c951024b41fc57286638a167ca58a78bf1a22248e8819762852f04e88918a4443a91e2842fc8b04098e5d8a71f6a484a9032b40ea638bb11252c868a713a1e44c94917a4a46a897a6e57818e6a85f9822648891d59c254304bf43418a5f87e2842fcbd0bf2ec12a2fcca9a517a5449d93321ab39a930e634bd9456fc152868a15d45681e457877182aca062061762fd671aa5382329c8bf2a22f56730e6345691d0c7434e915720663cb588b0fe50c4aaeeb991347c21a38c8f94e5dc1dccb25e14e5f85387197eab8538cb2545147f0bf3246985194b0d5344af071a1a3389290d23e9480bca72f450cd38af2ee4bc9d9294850f))
(br 151
(k 9 29 0x99857a4254c2ecf727a2d43dcd30f75745e460a524546281213dd3712e50cbb28c4745f93909495e6491b13922a205670519925343a97125a494609211d254c7d9111424555d0bf5242d6a48a147c47c4095a18a6587ba1e1533dcbb2f4315130878c92a49490716a0765f9572ce4f43b91518a44c8f0bb1ee28c8388f8ee2866591b09d1074543253724a46c32847a3e13a5a84f11214a658a197611e2ec8a8c623e6995e22a8988991127a2548393314a20e8a841d7b47c19c3b92121e4648992912e8d97e6885782892127a28cae89b4dc2ed150af63cb5857ac215e889130b095e2b48f93d17a2eccb102474399452ae8189b84b88132c4693b09e1a2908b509d4442748f40c318732ec45490aa60cb2ec331372bc4b45d9ee0ee3389b1332324eca48cb06b47c88a721334e51b10326e8384dd3926640c4708193a50c5b1212fc4e4345151393dca692112e6988f8bb494444234bb15e26c2ecf718a8e84a9a90bf45426c838889a24e84da521f414c8f1ee1cc294bb324c7)
(br 129
(k 4 13 0xc92bca890d23a28d071c615caf8c11154b4908bb)
(k 9 36 0xc78c722a23c5d8d331c508ad13a1ac2384f2921dc1522fc5d93929a2d4c70565456fca68d359cbd86391b24a5353727a7183b8a660c18e63d670976dca59514cc1921d4c725434c8b0bf2f463ca71062bc2fc34d7b11659cc7886ad65342bcc95dc13a4b96b192534ac8c71774dd4347c484fb0a718e4dcb38869962e25e86995e18e888b3a664e45186396746c908bb15c1c659c4185da426bca5863a6624269890aee46c46caf0d329656869a6e8f8569f628c4bb4e12128a43459d5523a2eac78ad12122c31cd30ad46c9c8999433245cc9baf624288a3e3ec50c9b921236a48a357c36e15a18e5d90622cbd8cb2de15cc7857b4e61c948568bb38c2b58317714c20cb894e18ea18639a60c14344ccbf5541dc63cc732445453a728f8fb146a785faba54c1764dc57c90a86324bb98315a2bc50c5715f09e9988d8ee22c31cd30a51767185d89d0ea3925389995e1c63b8d325d1f1f628cd10564af4a4a18e929632c8f90512a19c5f85f89e09e5188f916196318830bba3e23c8c8fb1963b88f9a68788795355c23a2b4a71432bc1dc8312259c555151494e44789d0af2d428ce302ea1a6284e8a332415a5e95927222c278c90773442b9b328a2544795f54c12a4f45b05b1d42d51d0a72fc2948911d4dc4889ea9a0964e85f98f4cc29c81071a2a29457875324c70b994347c5195343d0702187e0a638c5f86711a3b85d95f0ce1e45f8891a42046d12217e5a8549a617e2a69092e081484a30bf4b463c5b09b96120e60c999aa578a1047a3e4c84089697e5282fd1f22c2a49518a35250cc90359152bc4cc8797e23e94851a3a1a650c9985f95a244a990217e6485391f1465d97a14e23c5783b2865249984084a992418539395744dd211372ecc713723e24a538770d663cbe8a513738c419331432f4698719461467d84a8aa95a6489b97e15e38c9990f12a47d07344f7))))
(k 9 28 0x344549c64b49d89d97640c508bd04c97e344608b512b1d423495b1a27e998c917a192239150479aa9795e1c63245689111654c5293321a3448d8e91aa4bc5d90317a3085d90d2924ec3a92d206284238af28c1465f88f4a44bc9488d26e4fc4588f0ea2643f8e309797e2654917a16c818a12242bc5a93a13b15e7192d2061d4454a116a2944149d112142898bd1134442847913f354284e90d50d553cbb09b09b454b789914a1dc4889d2722bc26d372323048988f4bcc72929295326e4bc3f89b14a16c106264c713a54caf1254b44a85fa5616a33854a4218226e639aa18e2bcbb0c13242fc1161f9472bcd10991c65085a88b34c2bc1dc5797e1429787f0bf34c34c8f28c0fa5184d94307e5d8b514a2bc5097a0c72fc2fd4326e26e5195313723c1fd2f3a42924c8c91028c86389697e23d130a32de7d9ee15215e1d42fd1525e3b8c11120ee5283f9762845e8ad097a2a4d85d8e354418ea7a2221a4ac9d96f17a23d0f15120c458578bb22a338434af11614a6388127422a5f9460fe20c9fa523eccb))))))))
(br 106
(br 139
(br 91
(br 116
(k 7 21 0x3da8e12e2b435c894cc1ec4e4c544c26ecb896266958538c522a4749b12b22c4dc29d3308b2a4d98972cc51c95af62668381fc44a66318b992b22641c7308a91243c5795f28e69829d3162486856856a9e224732bc8b10e51c999232a627d2b15626c19c4ad0f15a2348e89b1a422656a420cb4ac5b0962265e891a761368687f0ad29e539ee262484a094d13a2664484e9394b519)
(br 96
(k 8 25 0x17c5953122612a65c9d16628e9ba426945c8b321e4bc478870874a52d1974344cc57cbb41c13a95aae136578888fe08f2ec8296f12948d4f053a522ec5788f0c65945c8955ec242a3913624254d30c712a4b444c8b1722ccc50c1a5a4cc53895095226a384b1722346291213a2bc62a320d316653859ca74cc838730769d8bd8c52424e45483da96242c490710e2564c4d319744c8c92f0c61cc7711313f1571dc5f09523cb2843a2211e17815ace2262a4958d326e4ec438ab13c44c7f16a7189589d12a14e2d89f0822248997f0bb26c2245397a2e4f7)
(k 9 31 0x659134149998108a41c4391329a2ccc890d2f463c479550812e48688d08a534f70409125282ac5385f2e223c6129a2cc2252d4a43dd3102f489184c50aa919302514968632525a49186d32cd693a10e2ce35c812264341885111322c6281293a34812eb08c5184248312542d82ec8a9124bc8984498a2cc7704f067196a08730f617cb890f0c627caa89516616c2825d8ee0ee868510fe4c44108b1ee9084b55f1024645049d0965a82522d4691971dc144cb12e16a69896a321963083b9ae21a459122cc1a4c52624843f85b1c445417cf70822b4af016a36ae21347110e2e42e45113a594208393126842d86915e1142c84d92a18a5e827d29484408f220a8885d89516a2cc4385d88f2725cc5a9371dc2ec5a8f21964b84a84a8d22345983f0ee699310b64848887f38c4ccb9899b1641ca7899a5615e318ab133224455531162e6a3868d532e63b8539a62622bc9087123a5044494d21a7b851cbb0ee3dd131152cc12a3490d26e5d4439072562244f8838ee7184fc5990d29e44c439c6184978af23a29c4ed3321e51c458579ee2f444d5f55c2ec538899123dd290971330bb38c8f07b2b409a4094e0a74cd6508f4a435d150812cc0b23d8d722438c9f0b591e4a84e8f715e4584788112a2b46b90f15e4745988b1dccb2a45342c833a4e8b2948b30bb4cc44d8909d09093a2c895222c2826d21314156a3889a52b888105d91a254568751c44a47f071454554b909191327c838ab10e12a5488a92e2cc6288393323c53d371721fce3167113252254958c4a8e4e8948549762684eabe20e4784459712a998719472669b8949ae2cc20e71937166628888fe18a45ac22661528999524654c468b915e3124789689f38c2093b3dc1cc154bb1c61fc2689f1022e425e3e8970e64e83b95e0cb3dc8b1451ee9483f88b2a42341145d13a8aa6214b15ab893909f266a294123a5343f88b464c9)))
(br 105
(k 9 27 0x20c3f8979131962d49f47c578b320a26c2e4829311962b43b8b50f62cc47cab0992bc4f8b88ea20aa09114549087489f1822bc5987f23244c888a52aa438748888911d24f91f0bf93e9088fa0e1665288a8991122443f89f20a5585292a09a51c871214a4a714720e1964487b22c2947b2bc8388b29e12a3e867054ad6294910af1fc978a3a3e15e3a8538579224682e8910721162597a15247c990872241fcc107f14a4144593922612cb90bd26e11cc98892762a41fc7710622c658a3a3e41c29c5f09b4bc570899223042591f29632c749211122544c89c94a29d2305714a5981090723a29c5282bd7d26c17cb323e2729182f91f44cab0830af32c4d91f1663044594f4acc516525e5345989ba8e8785394f09732c294c509615c1128293e21c27d0f09f44c4448f9133045a9c60ee44c1d4b508338c568c70fe294af90f08e53c2d427ca90fe2f83f88993e4b4529360ee6285e92e2e42f49694913e2468f9562764c49094929c21d2f04492e20c2f94f15a18c5a88b1361dc878a732cf7)
(br 98
(br 85
(k 8 23 0x474a915e22c8d94a23c5849cad60964b81c56b104c79130a52823389d0e311f3dc505130925d8288ea0a5475210a09524843916b4c420644c419522d64688f132274539821062262e9ae20a1ee6091310535c54d3113b55c8d9211d2918528e31572429188312e0ee279131d22ccb906726614a3d89885493689889afe1069689709722681840d1322c2bd3b0bd29c44d5715b46c1ec9d95747c5850705492e71a8e0f72765acbf94f47c4d90512e4dc908aeac211e8c8b59ae46c97896a262268385487f4cc1dcb316140cc9)
(k 9 29 0x23c770e91522549b0a93045292123a20c14a1dce912a2251f11f3dc20c2a4af21a0964891d14a14a8f99623a8c82697a12a4147b9532ec20c4b4911822544c8892322945da2615e2a44a89d1224ac2bca508a96664857a2615ea38418653dc44c8905986a324659361472bc771130772bd5321c56d0f03d92e04b0fe21d6b16b4e4bb2061643685f11626ca394f27e2cc879c61761c632c871161225784d9d217a9089909131c3a881a3a1c66092b0bb22664a0e2822ec969452321fc44c6d1d24349c8790962f42bd29116264718a52e424421c9d22632c9788912a1742449b13232426ca92666b848c9510e3dc98820d313a4116829724a452841923172464468a54845989120e5386b8af21a4c423c5787194a3b84592219c8386b93623e35c7f16b0a540c1ece32ec15e3b8ea1c64b85d98e23e4387190744c22c579820ee15e648309323a4718c122a599291372823044a94908e1fc24465097282598a79ae1665d85794723e1ec878d71dc2cc3a83b8f698891a1a16621d2b1122428388789710f2ec839230cb294e31710af5044893125e89881936d585487707d12cbd05d89718e48ca91822cc52929136418418e08862942891d2425c4a58871664a48394e14e29459d3723e1e49583a8af3045e8870a544c2a4958ba1367483d86540c40c418bb12c12cb30a912a2945d8b332431c6ba0e17a44823cbb21e71b2a389370963a46495725619c9d87f0c923c8f8610af2cc4386494a09b44c3d9ee20c2ed0f0b32c24b83c8bb11620c899ae0671a4a709b41c2446493208351c5397a23e718892342cc23c4d90d0ce25c26cb317651c7496104b8725047b25e579071a129c51cbd1121765485993229425ce32e457))
(br 140
(k 8 28 0x324972cc25d370b323cbf89696b43c39859a560632cc4399641c41d1310f08f0fc830c92ac10259a26414ba9391324bcc71121f4749931031fc27c8f2ce1763a91d0a293a4b86495625a3a4b3a0e13a6b84b49f0f65949c91d1d22545a95e435330af21a9185d0a59494cc5249d0bb594418b310e176b08d131e48420a99a8a4349694e10322422da111e1763e8e921a534a50658d718e29d9313e2e49794b0834ecb38b59332724bc8694d2ec31c538bb09f2552314d10e52cb387517225c294af5cc13e32c873064cc9192f3242ec2ec7b1fc324438a714a5985287493a2e45d83aa062cc3f92f2ad1f06484e92d21c3f84f11211e324952ec4c85d97222c324ab16729cc8864aea14e47c8798212a224a50bb48c2ac5d16a2421526488932c19640cab93927e6483ba461322e4a70c92cc23d8f0ba176b5a0a0fa1fc48cbb44ce3)
(br 84
(br 189
(k 8 23 0x1341125598e2aac08478ee10347c7b13120a4848e8bd6d44d86394e23e29c4f9965341969d8c61035f47f10356c23c4f91f59c29c90961262594a08cb1561964e90529a54c4d8632bc27c1ec8688729c8186615e32c329531722f44d8ab22a52c32d2111229d290a722c28e538cb43c5149c95d3064c4b796521a2aca391f081206419231534149584e51f44c4dd0f10f4a4bb02828f98e4194d08f32ca790d0832ecbf88693127e5743194b44c4ec4ed231ec48ca714f2acb5889aa621a4acbd25e7b86491f1562428387baae17c4dccb047906a78a78660a71dd0f0770cb23c630a726ccb1560c4bf88d03e22c5c87309e4a4a784d1121e44388f9764ac8391327c4dc7f10740ce3)
(br 175
(k 8 19 0x8a91f31c348f71720b91ecaf07b29c1845399612e27c7304493e1ec65820c5f25c4384e91e06117ca70c714e39b261ee29cbd09d09d17c40c892ac13a989550e632c3f9923065d8a51214dcad4149d29e0be5258d1314bcb286591225e958aa90e2b683853aea52c1fce91312a67b8534f74357d0039060fe4d9070d71cc2ec8911b29c2ed1f12e15e4f84e8be1767b82ec6332c0665d88f9964347491320e4c47b1071651ec65ae614e2042049b07335c35d0712e0ba4f853a461767b8bf9965eace15e15e6584394e35c8191621a296918319ee51d0f)
(k 9 30 0x7182288b1742728a8c210eab87494e0cb5ac890488ba8185d97a113174f70e317a4c84c82ea628f828a2eae2474a69811c451453c912aa4758d09f0e24e84556b22668871a8213340c6585da0a52c40d2f0e355c2ec81a2a26e5384dd672e638d1f15d12f4cc8f97a4083451516a2f44a8b9a3e2ec8289595b3dc3dc41cbb1a255c558c744c4144394e22c8784389f16a16c879c6a388988991f51c47c4b1374bd2912b31c189751562d4819492661fc5c8a717c4a97d1164145f4f7141244434bb0a0912b390f0f723e44c6589f17a2ec4aa6226258444ccb1452d45c9c629e52d1505b28228294b2228a68a4633a1072c2ce93112a262688511021e49d1554cc089052ea47451515145282c693906d13a2266592f4a432c558732ae22c718812060441151f15a1883c8726488f889848d4d3dc5d8d717a988718ba0c73dce90d11825ac5da1a262408414272919eea69c52fa5aca28cb4ec38c9188329c38d1b0810b646c16cbb4ac43809b4c5552ba7b898a7e41c23e32d3112a35ca998d2da41d83206204b591b2961a74c5210a0a4247d450f20cb38c5da0a07931caa905166748a38d727e3a4438792ba52d652748e8a38aaa3e242838aaa96176b283f9473a45ccab11f1d291898a1a41423c23cbb44c1cc438ab11e17a3d96b23a7b89f8b39763185d8cb12e4c4559730772e418d3f10740c599c63088f92305d91f64d13098ad67186091628e5e94b4a4262ab94128a69c5e8bb2c251c2ed2b1a21e4949230bd52c6b8a5a0e2e674a2ac48a5)))
(br 77
(br 182
(k 9 27 0x2665344384ca9210ea38ea2963a49d075434c8897aba246454a710522653ca5937206574838872564455b09d2ba644ba8b52962647490d5044ac2bd4717a7b8275035153713a51c958979312ec3a87920e554a08818bb44c4554b13164421ca721a22a748a388d1454aca78b925e7b89890521a55cb28f728e29c3a4979034555b05a8ea5e88aa22be88a8b909113a4bc4a8a39ee3a8b08f2246b597102a14e2e88a9d2246688598cb17c3dc079321324384a22a12a5d86d05d0be13c898c61e41d4ad0688952ec8107527c32c9cb1a1a2b286890e13e15e6496622612e44cd12d4624bd1d2045414b91712642d43449d1723d87484aaaa21c5e8bb29c5042f5892e232ca39eeb38488a39a222ab58a3afa2fad08a0a0e3a464a3a12248ca3916192274325151ee2e43c92d08b2645e8a74a427c6489726e29c9489917211e558254bb0f2868899232d4414b338c26413eb38a7a8e1767188b2faa989797232c89)
(k 9 28 0xf70f71162d648d671068990725e4dc2ec6589f56c41d472721cc22c6487b26e07a4e98e1ee2f8419ae2240fe4e94e2b6d1891a2a29e32ca38898f6b98a596721c22c5d84f12917c53aa60831d4919072ac48c9ba062b65cc20e8aa0620c5388aa464ac8684ad233dc40c2ecaf44c4ac8a8bb172435651232257d09f1871564e48f19620c2f8a710e1fc41d0326e718ad899868a2a4344494913e11c3e8bd1eedf8bb1bf13317f2ec8aa626148388921a2ae7b92d11540c7505f21c2bd55123123376df93710e4cc4194e25248c998f71126584cd151162245d88292917621c7523c19222c95a0a4bc8694b2423a4d715b12e82a2a52c4a985322554a78a528e27c5fd2b2364347484fa2612e838c7aca0ae56c8d8a528e1fc7493a29c3a45c88d94e434529072263d85d8c116a294888a713a226a390e2461ecf709d2aa06a5d8f732c2346b8b9225670af14e26e414899221ee2bd6508b2641d4ad09931c7489b92f2ae41c9891312322621c5595d2964c5472a6608a98352d24e8a50bb22a648438e92b6d087b8bb14e18ca292f1022943d8ab2e413e9989ca2a818959330e91723445e9c130a6443c8872ba55ca5a2a8889194922456c5a47ba6644c5fca713e2feb99a1246224cb5f55f))
(k 9 27 0x4088f8ad1844f830a222e42ac7d12929c2e44eaae1723690d0ab1727488f92a1452ecd109d12f2ec7190510e254569661c648cc890d12e254b587726421e5d8910d1274ba9570c22642ece32963dc3dcb91ae13e5699218e3dc9491619229cd89693822ec24464b322b44c88aac2414a69410b30fa23c5390d0ee1664c9113220c2988e915ab88952bc1022245c8992464fcbe88b266a08504be912a290d2625341b4a28b911229c40aca17629c7ba525e823c2ed033443488b22a29c4889908193a6484f88b12a264639822da7b87b8c155c0fc608b92062f84e8419ee29c5d85d91e578818a709a20423d6122415e539550af3dcb390f1167485d8f722615a478a29a222c484a722ac88484a715e44c7b88911f4dcbd0ad11e2ac578988ea15e538c10a72e42bcbd1162962f5290bb4442ed4d1926b8294f711229d0d10318b0bb0ec47a464a4418f71031032ed1f12f2d646c418ab2063982ecd723e25c2eca711f20c638ab4cc24618d671ee8683d8d705f6fcaa93110315cad90d2523dc8f848d39304218c914a1cc1d4ab5cc23c2ecd72d615e8f89d44c62c639672aa35c8f8a741d1514e22413e9197a444a78870c656c274732ca5244dd073164bc29cab13120ca588a9d21d28684ccaf13e225130a73dd7d1232523248184f1ee458b988911e878fe32d5f)))))))
(br 145
(br 91
(br 99
(k 8 22 0x2aa2ec8a84aa724c48887736e4ac4dc989211114ad2f14f22a4849892b3144e4c10810c54fc86aca22aa1850495a2a4fd1315f3ec4ac4dcc918a2248991b3066dd2908a93e4349094133e2bc9fa3a13e998bb17ab38ab2824844955d13b4346088b0fe0fe1769da6e2f655d2f15e34c3a49327e04d93e17cbb0a6304304c509f252448af1160ee24c2f8c228a4a5151a6958a295d252242889393165d4b38c52ae18a9f91525e34c57a260ee1764a952a38aa8609366ac55c4fa262767d87d8be192969530bd1fcf7)
(br 134
(k 7 22 0x4ac9091328e4ac224a74a4a196f196878949372ec4a54113159429c810bb29632c478af27e1c49083d0891e551053a8e4dce914d4cc7185da2a1725641cd1329625475065a524f832d372565447189b1f68e8538908950ea29c5e9264b45a8e92325445051526e09312ab088d09a5949887b1361d4a88a757c27c254a71134a4c11962963125d9152365eca88b52bc57453a1e1826284f92d21e314958452422bc8a93728cd7)
(k 9 27 0xaf35c978609ee29c3052d2762c265894a222229986ba9e1362ece9049a1e32ca39161d29b8548e314e4dc771470c13dc999372546282e51115ea886251350432c9ba3221e1dc659111c645426d3f2ca35c89a521367b87708a2044a865a0a21e9d92d0f71d42bc9f98a29c1f64f9c613e8a86209495f1122543b85125a2ea9dba218a8e1c6ab8548889471ee224658750c52f1311854ec43d2922a57c6b9116944e85389b25e504a891525213e7188b01c49f2ce504309152e655c933ec65845a2227e96851c98a5e5447710f2bc314949aece8659110ee2bcab894a7651c5392d2ea14b27ca38c50ee6b861d5f1114a43b9750ce564968a72de4ed151c6a784a56117d5442bd47272116a09154dd2b10546c29a60860856b4a1a45a87f29a1e87905b3a40f4a926225e44c95a8234aba83ed4d22c114a68772ca4c4a892922a31453aa62241fc4ed47252454c08af1293044a53f1414cc4fce90a78c2204bd8d325e55c6095154c51d314dc1dc2eccb12935c694a718a2250f2f411e28e5da6e1924d85791d25226c5caa255453c9323253417a94a261514dd3f13b38c6744ad291c652ccb0692f2274a893b3a42baa38e31d25048991d0e3554a68931374fc8cb0228e4a51111128e18a1d4bd4bc20a32d3717a5353310f0534a52d054a8e3042049d1463423b9371962824a4af1731d406c9488113e29d831374cc274c92320bb255510791524ccb90c125a629ae2c2126718b791e182a18a1a1e182348a195228674834abe4bc4b44795e1824d8584c12f43064fc5f11629ace84aa1e0c45e82fa8a5742bc9f0949764d89f91e8982b4bd0be3248e92f13e16c2a4af1c629c7f3dd21)))
(br 79
(br 123
(k 9 33 0x1721ae1ec950f6574fb11e2247488114a29c5585eabe2b44ac5e9726242ed3111644c2f4c726c9d84b23e54c5184d8bb17a2561c44888b14e3a42ae49a62b691515749455c89165504c084093f17a8f93b15a4684d9494842ec3ec2ed9331659c9488f11655c9b0f65ac9285d94e44c519a21721822564d91a484af91f1a2578b68b588f3443d93b13a3248f8b538c2545d8408b926c0fcaf0bd09b2448f9f612a2f48d03e91aae820d2b2c259cae8ab15a64857aa615e988b39832be4ec9f95d28a524478fb17a6885a94e1ae3f895a421564586b87d97651aa210622a6b8418e222c478890528d727222cb29572922d8af31c8f8478fb2ec2bc138951f61545688f1167185788b0e638c5d91a0b52ec578c11ae4d84852d23e5382bcc11fc16c6b87d0aa2d43c8910a72ec65d4d0fe484568d123e0fe258af17228cbd50c494115490af126638c111f3442bd4304b1ec2e49b0c73ec4585694623e5a81cc1cd3f304bb13f0b91a24a451a9a898ab87da9231c5790514e43c45aa617629ce305aa926046151f2ac614b08ad13654cab85da9223e6383b9561a28983b9c60895242b51f21e34445ada086a1aba182182ab85a9ae29c8f92f29295850d412f44ec7491308b1c6a184ea0a475212a450c4692b0b514e3b89b2260b65ac4d92f286534bd13b17a4b52112b38cd3)
(br 107
(k 8 23 0x50c8312129c3b88891e4bc264258a932c44c29d431ec32d0314f32e4a4a996115a50c7d92b2420a44ac9d28c29c28c638c137e3ecbe9672c23f92f1923981823f95147c4508a2a4b912a1525189f95a44c47c9d0a932c608bd0b915a2a47f1833ec4a4a7129414be96724c4143a8c620a08154c8889129c9b0469262ac9788693629c3f98b0b920c658a90a914e7d83ca4a26290a6625631c544b914e484608c94641c49996a08a2a4ae87f2264a48288d0b95e44d8ab1130fe5844d86315617447a1a2f42d8c707f3a45685a93a1526587490d29c2e4890a932515)
(k 9 32 0x6322a2b4d198b1563b95112a978bd2be4ec2787932659c3985f0f62325182bc4ad1d2be28d5123268c238e90f65acbb13f44c1dc830518ee2ecd19132be3ec3d8fe2ce4785587b0648b94fc6711e4ace307b11e538534bb14d28c558450fe20c28cb513229a478a70a314eaf83b97a5487185c94e20d4347c4543e93630e25e22625e95a8e4ecbb95f12f50caf27e23eb584d8ce2264488311e29c718ae0ce3045e88907644ca189b2a64843f8e314e698ac8792264acb788f2d64fd29060a3e4a4688699c616b38cb917a3245182d91215e4e92f089b42474538232f61c45787b11350cd182bd470751dce311357c9792b11e5da1e0ee0830f4b916a22c519452062542a91911919c5e8c111e2241a3274448bd19219c1da3e38cab0bd26c53aae0ee071274498890fe2f456a3e2ce4bcbb27e23e5389f8990d3534a78abb564ac8f89b28629c56919276718689f64a4cb11f2ae29c698a933e4c43ecbd0794348194720a54c90a660e9454c18930ea5248292126665c2c85f13a2548c90d26244caa8a705495d2722542a47b29c28653aae3269989d2060a91351511509326d131334bc4bca18a18be1ecbb51c29e9988e28e1fc4187912c2624a499a8e2868a84ea9e28e5d853a5a40cfb0fb2aa4789992b2aa6584a83f89644416c4e94e11c3a48f08d0fa1fcc2a26091444cb0e90f6254479f6141234409120ca2b49c8a39223c82548d28668874a3227232d2f47cc7)))
(br 85
(br 113
(k 5 18 0xc69392de23da532e2345a9b726e5eca896d4fc568a723a7b8670954346894f)
(br 107
(k 8 21 0x3b8c50da274499490c64444d847d4122226c9884e89b27e4892531c478a305113a434af04e98e314368891c431c578ad62426c2f47492223c4e96a061314468af16a124928952a224c991153242f4254c94842263a49d13f23e4bc909ee13a4a84a97610648892a9e192518929362664e48f13f24c1dc2f91225e3dc632a423e52499a8221a578930ea146a89312428c85487118a2244c88d2263dc2a43b989226464908492a21f8498469ee264af11e414b9)
(k 9 28 0x17a40c7d20a28e5c93312a0955ccc523a29c6dc9b15a65c9089b9bb3a45796f1a61d4c1a8e23eac9150a94bc27e3988a8ee24c4e90d0ce8988994d0c6488628a726c15a89a0a1526489f8ae94744d290c548447c7488f98a4651d0a717347d3331c31c9b85648c83f29257dbb08e4fc9993b47c339930c75ac046978630ec5197627e18e0f67487124a314a88c929624a2bd1347c1f8638fe29c9090612547cc994b2e629c899531534cc4bc254d12422a6899612e63145847f11626d47147226314b5a7e18e4bc9088b2a25cc4da3a12a44c47ca71ec9488c8d12e651b1617547cc89251a65648c99715a224458a930a57468857a1a1fc829492264844d8e96340fe1d28f84edbb4fc5697509c9d29b98e1a28e8bb11f32427eab90d26e54cb787f44cc995131a28c979f61524bc7489b22654cae90d1164847d8ad23c1525d9490628fb3045698530227648845a820fec48e924a54ca881fcc718a5389b95e3124783f92f34c3ec479369c83b8b9a7e494c489520a2b44895110614a47cfb47447c255494c447c2a53f29623ca995f44c2ba6399208b152c685312657c4d92d2922b49f8b926229c41a420fe2a226caf1573ec2a45e93112619c968af18e34d2f51cf704ccc495e0a94848d8c51764449284d9063ec8f8698ce0c52ece90d344c5b52f31c26d5151cb588f94614e32e639052964841f87f25e24447cc934622ca98fb5dcab86491e4fd4f)))
(br 73
(br 123
(k 8 24 0x68a562f44bd210f60fcaf09913c9f86709b2a23b8811161a22426549b31c31ce90af28c31c5d95123c0b611caf27e3a48f8d729c35c5791311348422ce91324fc5eabe1ae0c695a9217a35c35d211fc1ae4a8419a254ca48b92be29c9d88b0fe23cfb0d10af26ce309f98e16720c3c9210fe578cba5e2565d85d90f1363d86b86320a31c8f0d111e35d1f1212be5385acaf2621dccb95f0831ec55ca70a69d84bcbb3ec2e447c8795f2ec35cc914e2d45e94622c51c234ae9822d44a8c938ca90bd18e23ca99211672a68781f8be1ec47ce328e26cb795f2d64bcd3)
(k 9 27 0x2e425657a1e254a2854a1a47caf1124acc10aa0b92bc6089d2340c25391325628d210ce464318810ee1972ce2567191f43c1f890aee51ca4853b166983048f27e5a85691f3242f25392132c43c698a92f44fc44caf1fc4d819c5494d2425dc9991911e578958d32421fccb94f15c7d8811961dd2f08792b2be548a392a1d4948631022f4bb019c5c8711d4898811f64451f24222a4d8a69c64eca98bd25228c4586311a1dc659a205317c4188f2ee22c9da060f655c9789982652b51c578662aa8988f03332c15e1994e1a62aaafa3e68c19655c9792b11eb68632beb7859c334542de1328f86629d7b06488353c959570a7147136a78bb14f4bc4194d05b2f429ea3a42198cb11ec9823cc513f09e53846a3e0fe5d8958c54bc23d970af4542bcbd05d2d42d4d31d444c4cc3323a29c2651f34653490a3211351c1a6578530ee3a4548551828f9210751320bca70a722abe86320ac484448fa9e948554a38a747cae93f2361890fa4651f14e28e4c8630ea23e8a92920c26247b761521331065491e464254a722a474575932ae4a5a308a9524a45d1574ac464c495d0ea454b29292ae53ccb1311824a4a092b19662895a420cb3a4d30a3a5682a7607e1fc51d392321cc8b31c304206152a387e1d4bb07526c2a46d11f2bc3043a92a0ea2a50d08918c28c5492d21a1dc47c4693f5343185495e5c85494e21a464b69511222e418ce913f32d3300fd5f3a45389d15e15f63ca32264bc65a2a11f28c579312321465c92f2262be5492132440c90915414226578a91893a4d183da424643188f25e2429998e10f2a42055f28e2243255123220c5c8a70ca4c8608bb22a5443ed0325e22444ca928228c2a4c90a92e41d50d3141134aca913631c4fd212a21d482a521291fc3b96522a5b42a4908952bcbd9a30b91d42e5510538b64691f2f4d7))
(br 49
(k 9 29 0xa093703f94629e488e90ad4148c8a908126c1f9210be5d89917a8a86d2ba1cc244950c2204528991151fc5485d9a2176449214bc07f2ecbd1823244685f21a40c4c8a965c44c82a5234c22a5d8a511926e44c528fb6fc2785f0f60e92ed4f10509e1e4908c11a2294571925542ed1d0bb6accb98e18e4dc29a434a98b92f4818a92323242ec75242264d70c74a426c7b2ee34d3308920c34c3a8b91a231a4493b2523248f1160bb12f454c725653c4a9515bc1e416a15a2d4548bd2ca2249b0c2a89190361d4608b90fa3ecb290d0aa574548fe6b96f2522664bcc709b32426ca52ec4589911e9f82669b98e3eca191322a1cc3f88b11e18e658e912a1dca898d25628c9d1c619212a5d81d464aa250c908d10f62f4af0434af38c8d2be4a450ca31a65bc45a1e11607b1520fcaf11623c2a45e8978ee1fc2a48f5249da6e2924196525a16f2ec4689914a2744587f65c35d250d7292ae8879853a41365e8a94fc1922f4af1168985191219d44c2ed2521e524a295525e04b2bc45a6e4b444ca30ce2f4468552ba204d116f2a622c9d84f0fe7d8af8d11152d42bcc1112274ae88111a0ee26ca909b65c2a4a50a516c4e52d0770af26cbd13f0f65d98e25e4ecb78549310772f49d9511a26241f88b106106bb95e15e9686712f4fd2b0772422a247857a921ec338608fe4b44d93f38c2a423c7734cf7)
(br 123
(k 8 21 0x8f18547c2996f0bd43c3f844ca90a94845a8651821c44695e11e4481dca91f62549b07734c32423cd323e1d814cbd0313244dca733a5143995d1f62244a91615e304418264ad47c2547703f2ee1fccd91e2be2423088f35c47ca19120c11fc47866c8f2a4fb07f1541944488f0ee2bc298c11314847d98a34c2bc269292ba2aa3487714a23c9b11f1524845e91a0ad2bcc28a709bb4662d8f11211e748539166fc7d8bb0ad5bd5331c6055319d59caf22615eb284d21e11c4682a4af2ec9683b88f47c22c478af29c2bd4911f3ec2a8304af26c2bcbd1466889d9490ce26c69854a3e1fce3)
(k 9 37 0x1490af94d192478af89cab21524ecaf9b73a4648570bb1c43a85547c6851d08d12a1e48315950cc715f06395f2ec86a3e55ca79651926343aa3217619caf07154459ca493909e53447d034dc59d9931a67d3315f5ecb294314953c8d96f2ba54c5750d03b5447f0538bd25474a1e07931c418fb29e40c3b95160c2a43a40e92ed1f0d23ec258a52a420c710aa63841a1e18e5144e95d2f654c648c117213c8187921e3f95115ea388b14d1d213a5393608f1824444892a13ca990329a3245c8b517a1344595115e08f47ce95d443c3b8a183f83b9526395110640c2789895e1c45d5330a726d471160a743c8f23232d2107114726e9091f4a44a48fa9612926c3b85545da8e4a4a795d24a28e7d8409362e4a73124645150314932c292a39290ee2e4bd9894842b5430bd54444a0a15e51c908cb26e55c4588913615e94a260af47cd30671671dc5395d2061024144b491252444a08d131c51c9b07932447d1d454254244a388309a4745392909514e608578e94c4a08a7a4214e1e4750a18d21843888d105244949592821d2909762425298e44c6498a08340c908d12861fc4d84694323220c7d89b18a5941792922a0ec4594e518af83f946079244af196176638b509126c4c85c89a0af51ca7099176c08628c75ac40c2ec4f2243140da9b95e4e859caf55c2423ec4c88d2a61848195d51cc288921a46428d3709e28e3b8be18a8984086d18e478568489192bc538e90814343b88297a2ec31c818be5741769c89d23c2b5134540fe6085198a604204c9077264c28b51962b45d84e98e1764a8bd10d29c30651aba2ba89a3e1764350f0af19668c4794b33e644c785d09e2246489d17643c8f8b517260c8692122628d2935c09529c3c8d343ce3)))))))
(br 151
(br 91
(br 144
(k 7 20 0x5d9533a46494310f10f2cc47a7617a2bd291021a62f4a90d35e44645d8ea17a3f84a58f1a42cc294e932c674658659523a4a393a2a62a2a183fa524143a9912ce5d492a2220e4acc11372624644ad4746c17a32d0718a4448c95f2822cc9d97523a50c82a660b0976838a398a4a4c88a51724652d107107176a185494332c6489310754c988658b92669d80cd4312934d2b0b9096976a18bd0ea4d8a313b304f7)
(k 9 33 0x3f81f5610584bb13e315290bb494b290f574224750613a443c5ca622ba584574f7282b78988a21825a87b92a2b4314a9941176a8844ace129584898f218f4a5111072a64097a324474184a0a521dc389792ce4c4a910f2741ee92850c83976a88a1ac232e498a098a59c8d89496644d3f062a260c144c8d9372965455d2a61f6bd99309b50c2f567129176518d3107286474c59790be17aa995715e4c4f713aa38899432be474b383e4e4a5843b0e19cb797a5ec44c5686108a6747f1535c42d52d13755c9d827d073dc2f8af11e1ee3c9512222a635d1b0e2226648e9454093455534642cc5e87d93e25c5e5bb11e226658899362b427e5ea0e3dca194f4cc504b089b0bb2fe8384d9ee50c4a51d1614e450cad13712e24c44d4f51c8d823cf72ca54c888af2be4dc3f89328e46cb390723a6986489695a27c2a4bb2de4749f8c146430ec18d318a59844c839a6232af8ab4ccc70890e2226658b3095324518599722de608730cb0a91122b89b2262e421cbd1462bca38308890712ba608389722d431d910b32ca564609612ba54864871474934a40bd5855d4442a4598771461ae4082bb2e166a88a5aca4440be5991a2bc13a649360aa5c8898fa13e5a84f95a1a6a38408931d42bcc50888b324c4384995a26cbd0d70810bc19cc713e44a2a0c5a224f81d17a3148e9b70a211557c1c55154c545ab1534948c8b396f28e6dc8e8870e628ce58c5386144d990f27e4dd9d1411532a23251150c50c8984b93127244d532bc24ca8a0e15354464ca32be25c9482fa869d8448a922a4dc4b89332cbb09309334c4ec5f0e617a4d84b99627632cc909b02f2f44a8c121c1a67d874996314c593113e26d8f1431365787daae1f62a42f9462a234d533dd2b))
(br 85
(k 9 30 0x11b0c746440d3726218e22a4c46293625451d9315222a818548be0ae9b83384da62206628fe16526c69aba8984d81f49b31c4492123a28c49a520af3148e8d323292854c5307d26c9f92129223a6290e0c64c49b92e09898e3248889d44c9f057ae223231d530c91728188198a18a2f89baf64944f8ee4ec46429ec198e40c568adada18331c9713b27c17d3309f57c53c7f1a68f826c6894f2322f66488ca3e1fc4652509b1a65698e13e4e96618e60cc995306396118ab6a264cccb85311f0c544c438d12bc56849a3257c9d97609740c439771664782551f176c59a32c244468a06574315490bb18c3985316a1a25984fa3218a4d83b97a29e4999330634c98831a3654c9faa22a24cc898893ec2665d8b918290965332524ad93b2de4448c89b0bb2a45e96d6346352d1254fc535530c928a6281212ed5123e5ac4da0618c6893f2de14c398a92b654c63aba34c40d130a6a66172a88c509091f2222a417a0656c298fb1034cc6397621c69afe18e21c4f9330ba34d2917913f2a6ad8969534a48894912a3260ee8197623e568e947440cc89610a9474a88899a20ba5ea2a0a5aa25ac689d30ea60c24cfb40c5e8a9149242be98b12154c206b597b26e50468a2a2daad9290a62a292825d4f152504cb937292c9854874ada254cb9791f69982ed0327c5b4a0a262a6524d351d0705ea261dcbd862afa062af6a999726244d251932543152d161474495490c546c4b51909354417648a222524f889a2a28c24cb30b317a494a8a3e2f623eaf9192a228c5991b484d711d1ae2ba8389313609131d4910727c26ca49f62924a8b5a3e2a69988f1492769f8bd8bd97a2ec3b8a527e9289293115a53c4791f28c17b4dc82952544dd9830e618a8394112657c968a8a3e2f6698b593609754533484f7)
(br 73
(br 135
(k 7 22 0x1514c48d90718a9093911e6acc98b3276444ab92d56c7d883aa62b65b51305da0eb28ad9672de2f6ae9212a21124c4c52f43265acbb1f65ed4712134c4c4f70a895b35c2f825d6d2ee61cbd8c124256d290bb44c55c9f0c8ab621c7715141c545670cb15d44d610cb3dc18aae9a62bc252a593b2725141ae62ac2644c38a99ee59c69a0a958a68cba7644cab92d25659519)
(br 107
(k 8 19 0x4ba522ed2b20e2522f85999345454c2f9d212b2a4afa3e23e57cbea662564fca99334644a4a964c4a93f2d660c998af0a31723a90711e20e2f98a2a64ad7b0e926641d4b12125628ab885997613e7b9650a2933484485a347c245490749764a84ad1517647cbd1213155112b1312ca2565d92e32cab92d222524bd93359c2be998c51522568a84727251c9491f19b17d1306092b13a32c9684527c27c9b18a2ec2ce899522542f4629a320e8e860911524fb)
(k 9 32 0x454470c70d111505f47c9f13269c6294f0c73a44c495a0a18a2e4a9062a562f48e89f0af1c45c88e2d49709723e3f84a48a88e43966152314038532a22321763268f95b0c69588fa0617c8d997193166a892e70c64d8d1464e4438ee1034549b11f23c4ba565bc9097918e136c18232524c440d6b276256a9857a6615e51809717d1f2bc4da3208ead895a3611e4ac532ee2d64eca993355c47c8757c2328f88fa5617c25ca32a223ccb0af88711c5f4331961dc63a260be5445444b4a8a3e1fcc198b2a611a8996623e2388c9522564d85791f11f30e8988fa762f4bba2a2264ec6391e13e81857a663aead8b60470b64f8b32320cc518cb00e17c55d510710fe54c999032362349710e4ec62b5e0a7997564af0aa4fcd387714632c9c88f15355c4da961512cc57cd12922d45e8a308e2a4659f606724221cbd1610cb2a4608b52522bcd19333261968c94f09f26c3a98e10e2f85e9f66980bec38959a61f434c3335e0667488726c518579764b44b51f2b652c34cfb12e18e3ba8e0c614d23e2f8b62f44691d10e01cd78c72b657c16d291194ec15e54c5a95f61d5115f31457c629960ee274a987d14a524568b517a3142a22be959492d65d8b517a314a9a0618a238be95219218a9d87531c4749d95132c52490a324b857888829a062f4a48a925c4d92d51c5f42bd5112d3145493b11f27c7487711ea582064ad5125a4fc998bd0a611d40c9b05f2a4bb12d23c32cc52a64ecfb07505c8ea5783a98e26c2445f10e23ca89a6838a88cb2be3a42bd1f2620ee7d83ba7e1072bd2b07728c2ba57c479072927d92d22a48415e46aa6326b584ba7616c29e7db060e2658a30fb2a4bb13320e4ac2d98e0ad2a454cbd10e5ac5284396a2424789d98e13b31c4b89095a23ccb34cf7)))
(br 79
(k 9 30 0x9c83fa9621cb308e504218731ae4b51f2a613325d2922623e7d8a887d8fe465070fb272264ab8730be23c4890718235c8d11f1f64a44399511a54c5c8772a414a8f91209aaf89998e11147c7d9a617a4d89296730e1d43f95127225c599031f634c6b8c611a23252c4b88d2563ec96a3e224318a91a651821815d972cc6395b0fe4cc2cc1e4bd16a2a44e8a1a668f88f91e54c2043f95b2664d83e89b09b2f461cc71a2838b3a2615e40d5f04798e3988f856a0657ca30c70ea2f4d70408ea698658d12251505b1031ae50c63a2a34c146699f612c4ea8e2a22324846388c92e8f88f84ba864cc1185911e1cccda0e06640c8cabe1431d223d0724a13b4545b0ee0cc5993907c988c39465993928a5bccf97b2da5748888d15264cb497d26228c28d5f30626c319a229ea9821c2449708612e6895e1cc838a1abe0970b62cd5123e81883b5e0cc518ad98e95832c972c218c4789b0b34ac07f0c60fabe1cc259330be1dd073364642ccaf1f42be83839a3e5a899826d0757c3ba260bfa0e4fcadaa2306a18bd2ce316958b51a266c274b306628c899533ec50c26d0326244cbd8a311f3ed472ec0ec3b8c38bd222304b316704caf8231515dc2b82fa0e0b35445495f2ca50c2b9671ccb58b38664b4948472ae12d2ec8f0ad94311223caf8a92ca4a42b9072eccb16710e2748886715b1dc9691915e518ada2615ea38d343c2a63ecbb086176318a59524cc484d30569a66387f0688b94949b0d755c2be4cca587326c47cd301c9f61787f2a62e45197a14b3364c49593654c5195e14925a28cbb1dcf7)
(k 9 33 0xbe568972ca174238511023ec6087d0ee2444c85447f2be1cc318570fa4a45e89932c5a8569ae2545283991e12e325a30d719616a2b51f1a23048908f1962bd3b057a8654c899292742cc818568b316a1e43e8811328a86891e13a9d8fb15225c4494613a23e65a4212e1fc40caf41c132568c91a20a2819a318217a5990716a484a88a314a4d8818d125a5244a8bd24252ca89071f647c5786b94923e54a8e15e2a4d307312e134349492a611c368a91390a52bc3a9490d21322944b2cc2f85d11f23c294891f62424d865a0e30431c57a8e11e47c770a91225e826ca935c4ac5994662823cb31ae2bc3f9471023444e91143c18c4748996f54c254638a20063f86596f18a66c2888191e57825231a5690857c63a26c18a18962868f82f8a1a069d806d530cb66c258b53063448f9212762bc81866081256444d711e3142889d23212c9d8c914a1dcc391f1cc23ea18cb2a635d6b05a8cb40c970639962225a9390e654425caf2cc1664785697a166578a9a26256948d10b325ca3a1e17a25c598a920647ca49f604d0762f4a38a189706d033566bc6b87726e47c0ec3f15e56c89889a1e0261585690323244c4d9cb0be2d818c3ba069d88f00986326d9b16a306306a19132fe26e9d87db362bc57cb51036dc66d4710c35c50c4799b0c6818c512c10c878975ac1368192b2762f44885689b1fc629961f612cc193b1961dc7341c1026b847cd72a4819465d84085eca330617a7d88f2be41c2a5430d14b42f43313747c4eca99212561dc478650663485e8b65d8990d717a4b83b95e1fc2ec958990662d43897d31e25c399a320e1dc648ad15e12a6299615a12a5d8565ab2a21d4658c1946408c1866146a38409323065287f26c26c5193b0c63246887f12a32c530bb0861dcb697d3261cccd98e0fa31c5a88925a23c658ae94a2546085b34cf7)))))
(br 130
(br 123
(k 8 29 0x698c70458a93125452112a2666389da5255857ade1251ecfb12157c2ac17cc745432c539392aaa1812ca914e9095f4dc608811122444c9512ae2543f94b28a5049c85ea52454484c721c4dc4ccaf0e634c7196f474262558605334946b8e312a4853f07d8c72424c45189f8ee38d3b1ae4f84fd252860c4b784d2ae2f4a59652c2544a09452724a48e88b11245426c7d98e112ae96e050d374eca99552b663cb98bd29a9093f0bd21c32cb728e4e44ed1d0a3a42928d71c68784845396d17a4e4aba665ac6b8e323a23aa490f24c2864f85d95226c2ed7718e13e9d8548439c613ea189b2bc28e59ca18a32ee4f9a61614ecab9431c65dc6ba1e2862bcc910f10e6587187d1123046b8c70e634c4c89b17632cc50934fc29c3ec1d8a312a1f62f85b27cdb85391524a4e4a194b2ae5dc7da9e17a4d97f09b2bc15e254712424c4cb13b1b729d0f2dd2b)
(br 107
(k 8 27 0x8b4a44f8bd2fa484a491116618c28cbb0fe26ca8aa650c3d9771024dc8d850c2ed774ac4a91b24a1dc7d9793064dca88af8c114660c5687748424c9f11144c408b32dc23c55c9f56c21e5bad609317aaf87730646cb594918e2cd1512122624cad94b1662a6314b58931669f91511e27cab08e93e818254c509327ca89432920c52dc558871225e895abe4e44851b09f45446caf98e1269f82566295e2544f84f0be0ae8a8ad10e4443b87b286898958b792123a5349c949146498fb1721ecbb11d2a62269492526e5eca889b2864845194929e3ec7f1150af2ec9f89f40d47)
(k 9 28 0x3146991511926c28e3ba4a2dc35e5785f08e25c29d4f2fe16e59a561a716c69a6216e51d6f048a4a24d6b13f1774ad5719613b19619d4ac8a9c650cae84d1661fcb595712b2f42ccc72dc51c2aa5ba562eca194e16638d3f29254d370bb088aa61161444c4c513a0c5157144ae898956cb96e116b78b2aaa16e69a8e6389f8c615551c930a938c658a79668983154727624d0306388b2ba34c499430af44c448bb1334fc4fd110e65b86390e0e91122a46596e2f89998329c29d4914327e9d8898fe28e8195357c1dc16e8d89b8cb53c498a72de6393125244c718f610357c6989d0d344cc185395646457cb715f0ecbb8958ab116254c997b2321f4af96729ea993b12e1ec6584727c4793b2f614c8896d31257c2785b1a625c3988b1471a640c4e90e1569489996e32c454ad13b2cc5e85b87f0b719cc98cb2565d89d8b718c4eca709d1760b6539290b72f46593e2524798e24cfb05496b2bc598972a61214ad8917654446d6d09357c0a74aca396b29a2f49334c4ace924a4dca18a382b976152399290be154060a569d94e6987106294e56c409110e22ec9315738c11c7192e438252a38b326ea9a2624208924c9732c484b088929e5744b8771c632c599311474fc7f0872ce32c631512522b44494d2ae32cb293922238caf91324a4c48f0b913b50c988aba8e1c657890a52252b695f0e334c29cbd0d327644c3b9964f84ac3e8a7996948772ee60c9296b0c6256898e92f22424fd471474dc29cd3029a8ea189b898a42a889091e05c94e2a45e911236494c19134a4b32dd0f)))
(br 136
(br 131
(k 9 26 0x2564ece91a226c4ad1313b29cbb11654c55423a38aa22d4648d10388bb0fe2348750c2f49b2bc29e5d92523e10e8a8631164a4d7015e438ba26c174d709525c57d4f51c234a70c62e52112912924cc709532c1ae1fc26c388ea17a5b48d05d90ea8a8e18c554a192d2665949296d22a644484d14a44cd13089aaa62c8e92d28623c418fb18e28e6b894a3e29ca99752ce10e8aabe08d5645655122a1c6b38cb2669d840d512be2f4a18cb52c2d24a9210fb4b48e87311620c5a8ad1ae47c6388d0fe29c8995317a7493e25251c24d2134c5ec485511134a44884fd4749469890a665b431d150e9226254b695f4b44544a48d4ec11f1fd5f344ab51ca19412aa28e5048989e4ecba9672b252c99890a5a5944849992a17210499aa213e7184a9332523486109f1c409e29d472664084088b2a238c8713325652cc18a516a34cba88b1022f4719251e40ea60a3a09b15a5049d95d324c722a09f0fc3193b1a631c998a395654c4cca710e22c53cbd3a4b7)
(br 107
(k 7 21 0x26643c24c908bd11f21c3f91b13f3ec26d3308713e3ec7b0969268185191f2ec4e42ed4344d4708f93e26c958fb226bd8c727c27d2b2ce5244d93325a266818499f608d44c7b2861268a84f91f1031fc5051321c1fc9994e25a50c94a7e2aea990f57c24c54d2b22650c878c61d24944fca8a3e3ec51956033038a565d88123a50d5f0a329c10ea398f16c928959f62ac3ed4f0e943c4a4a99662666491b0a3454b7)
(k 9 24 0x27c27cfb0964ec2ec27c9d20c298771162725385387d93a2ec7b15f1365588a84d93e21cb987724c54c3a457a664ecb70a716d45449a360fb2dc5384996526c438818e246c4852913c3a4d310316e21c8d8fe15d1a62422b63048d193554948ab2664f8468ab2bc34d1d0feaf8e315f3265cc539432ee156498d3266a889d31c608b51722ba50cbb14e18e8a8638fe5245b4bd0a89262985787728c4ac24d2134c2eca8a3a286688699561922ac688d3182474e351c25238d4731e60c698e90ee2049884f9a22ccb39334945445384f9a62ac2e634c9caba638698f2196a586395e172a48638a35545745755125434c3896616634cbd1a22aa2a24848d1d25dc555470bb6142eca315b29c69915292a18ac9492de34c718ab49431ca8a3a9da3e2364a415e648912868f88fa66256969034fc1f628ea18adaa615e29d512ec9488b15f2f41c424d5525a274b305ea8eb68389962564a4d30c91a21dc4a93926218c5992b38c29c5e86729e274418cb1c618c2b8772622cc478971fc3ec5453b0bb57c4fd4714e23e3f89fa3a11ab38609a613a10ea189329659cab88d28e1a6539d20d35743b9474c4256a196d23a6546993138c090976a196714e1dc7da8e2cc5454b27e3a43197726228e69a4a28651c94a5a4f8648fb1961665396523a4b4408952b23a4a1828d4351c4a5312dd0f047c7d929574b997518112b2da5d975206aa8639412bc9994b51cbd8e311f34c34433abe23c5748fa7e4b513)))
(br 148
(br 91
(br 96
(k 8 27 0x2f49b86b95e4b45317a4b4649370ea54c9085b0d256424cb32de1c45788f1b121c4ea1e0af17a9083d16a22424cbb41c2245a8d727c2743f8349262bca684391e3ec4487109a5483185e8fa4c45d0410a72a5330a7a564349293126e4cc4f88f1f61746298e09b484638bd2622246b93946c35c3894516a2245589d0892a4ae89f1392422d42394b0c62744f92b2aea785e8694dc2e52d08917c1fc8f1c617a4d84845eae61165792d41c55cb315d0ea1cc9c98e8984d9210439125488f05331c26ca313e08d24c8e90f1f618c3f84d17613c548e21520d8a297217a2d823ca92bc2247505e89e5a829ca913e4e82d4af020ac2504a28fb1125e9652f22e49889d1f4f7)
(k 9 35 0x8b18429c4b9161c43a9432562acaa8331ae9085e8f21047185e9361c641c9f07921a4481b4f717ab2849aae2829684554b12b242136869ee22a4791b27e4dc7195e5c8bb18e1ee0d29593a0bd079434b09411125c89d18e6285d15f21e52c478c50e24380f23892d08b1842964b4af4846997217a5d85e8611966389d44c27559044a5a13e3894a0d219621a968e252c3c8871262f4b5049a4235c8996606d2bc4548d0f734c4ba620f71f42f49c91523629c448e30da3ec4f90d2624989b1212bc3ec71a765e44385ca6e2426284f8820f259844a5a294468b513a25a289462262e45e85e8d721e27c1f88b16a2944e897276144892620f24789d96613a14a53c4e91223c4f8958532cc5a8e352c4ac718958d72a62ac4789f0f61fc2883097a449311748d89b8ac99624cc711316154c9d90d41c4aca70989964cc9c88793924c29c438c211a6384ac530fe4483fa3a14e4f863a8e1165785297217221e3097a7b88788797117152caf8ab272474a39ee2e42d8b30d721c43cbd10f2bcac8afa6e46d3f1370f713a308479962cc8684694e51c29c9ba7615e7189f19d03c8d2b98af17221d2b09d11e2e45991614e8e89d81e9962aaa0838a8a0974358115510451cd711b12e578ba20e1fca51432f52110f10f24c5c9465485986392b1664989587d52c9887b8a218e8985445cd2b24caf94348453c5987e097234c507b9262cc9093e28c4d849895a425c8638a906391e3088b0e24fc928a306d2e46289b22a474af05791531a484b2845a8a4fca69990a35741245524a4683c9521881e47d1ee5a47d85d18a22a38887136658458c74b4c9))
(br 85
(k 9 32 0xd105c87551cb088f3262e60baa394f13e34d6b0d34b5210909c69b8b313f23e2ccc715d49498851cae8b98d147cc71a526e325210ba28e83831abe23d130c716951c9f8b346c46c929372a238c4f92d11625cbd93127e57c4f020a3e4fc90a7611f1a655c628b32724955918e2649884f236538344c744d471262945993f1c626c699772a225c11a208af41c25d91147564b492d1134dc47841a7620eaf854a3a29d0d11f20e4dc448c91362264993f236494a88b335c314688b32ca2265e93f1a6494ac8e32a229c13a908d341c9693b4cc23e6886b88698e8989320e4fc539f613e0c551c688b92bc718a3a1a29c598a888998a6b92d09f3ec55c8f0fb57c2265792d09e3ec9288997a64d4f0d7594314af8d32a25b498a366449d841d2126e3ec9695d1764e427a7e1c699aa60579a2474ab88d47c968d30c654c0768f8a511225c7da1a2f48d9460579a2274498c51a61c64eca29b748407f2bca343421da305490623d3f12e63c224d747c3189b07f2cc35d4f2ee2f69b84394e54c99a960a94fc5b420cc994d2265498e25c3e8a711e17a3f8a69c62264f860a4a2ba4ecb294d23a4944f85b0fab084fca94c417a9f95354424a9f9364b431caf11f34c192304478ae952b99370752f48f88fa764b52104595e1f4638718fe4b45e85d1391ae4b4891074fc5391f09b8fe35d6b0992941a4b505b15e24cbd9072d64d8499a612647844d470a32f49f04c96a2255908f9521525e89f1f64b4bb434f7)
(br 79
(k 9 31 0x41c878b91760fa234af0a72cc16d2bc5998124cbd9891c441c899361ee5ac909132966b844cbd50c2bc594a92943dc35d311215748985518e6492d10f34c2264cc5199623429c6897a1524e88f96a0f731d570bb5942d4aca5a112698528a90fe578991720bd0e48f9893046b89087d9ee4b48694b26644c958c4aae3266b8a719634c47cc7039a26282958a9a7e4b48b0b92564cc9724c24c7b91f0f7344a993f2569888f90f11e11ea888799626c50d0711f0a9484d711310f48457b262566388791622696992af8b09265eca99ee1ee528e31664acbf93f196145296b88cb1e43dd510aca3ea1857cf74cc3dd5729e15d564a28ac982878a88a941c0e21b4a90aa0faa19511721444c87a0f226460ab612e10e6087d049ab2294710f25044c95118f2e4271070e321c7b8c721e0f2498879a6b58143304bdab25ac34ce30d3544528574a5144f716656c3915f4c42746888f17613a3e8b92963ec3eccb1512cc4fc7b9c6648176548e21266885496a5042a4bd07109a52cc916b12660846a622e8478cb2665fc8f88f95f50d210e30e31122e4608bb47c9684399621e34caf28d3b0e30c70f65488d21e22c2eca311f21e2d87f0c734ca98718d33ec242aeb0223e43cbd0d34b42ec41a7e21e47ca713628660cd7087a422d67192d1f655c9d92b083574a991541c35c8f993146564bd8b512b52c224e30a35b45384850721e4b4bb26221e7d8d312131c930711074853315f2d216c4589d15f47c5d95312617a7d94b0fb43c71820e5792647c638b50bd2ec719522ba6985e95726d130a8a6657ca59ab11644c61c4bb1e1ec24c4189654c57cc3a862822c289b0214320e57a7615e5190f0bd2ec2d42a4bb19251424ca338c35cfb083936968d33dd47)
(br 73
(k 9 26 0x1321322e44ad1523a46caf544448b517a256638cb15129c608a310d0f74ac908af0a747c22d6b30e1813dc538b315e484b098e4cc23d3f19d2ca57cac8af2421f82bcf755c31c9992b21a988345891823248e94527e2beb99331c643457a0e46ca910d2c24ac4b91d10d43c5e886a424c4b591b34c55cb591f23623663846a0e4c44aca33144ac43c4e51324253443d4525a26cd712153c699070e3296a093b1214cc2566b8a2a1e4ec9710f1a68d8899f61922d45e8b356452c52c838d74ac8d8fb29c20e9098e1074749c8bb1ae5747d94b4fc41c6252134444d31087939192a782bc5eaa234d2b107344b694b27e31c4ac34cc1192718a78af0b918287aaa27e3f8c78d32be9986992b4c441c2a469a56438af90f31e23c4390718e899eea984595312134c418c1a7e26c34c43c8f9825382a50f26657c4d95b0fe2f54b2265ec458c52a689854a4234ca88b9a3a1524e55b30221ea588ead612141d331074ec5551b0c1116a683dd134c44e57b25a47c4844850713a584a691b16a4c499a7e454af157068aa21ee458fb2be4ec89a0e69c3394f29638c41d1f10734c2f44596d46c51a561ee152899392d657464d532660fc24257aa226c4ad4f08b3ec63ca98fb1fcc191f27e17aa59ae2422b29588fa3629e7b91331d47)
(k 8 20 0x15d1a28385798e1763f8892ae17452b663ec5a9132a69583f91623e6b89094e1212bcd30e352c4d86b94615219d3445e8c72bcf71534b447c448e32563445f15324a9f8344a90c52f43c85d88b4fc5385d9f634c96a1e14e09e29cab88b2bc4b863346192a98a798e3ec71933022cd12a631cafa86112418479f618253854a6628c2bc4ccc7234176479c611e25cd310f15e34cb597a7b8a7a3610d1a254431d5d21e57cf718a8385395314334428e418fb31c4585399634c71850c4b18e55cb305d8b52ae258a76442ec34ca760c2b23446994e51816d0f14e41c8f0fb1669f8959072d638c8d93f23e484af03e8a74845194a0e213a878bd52c23ea189710614a688638468fa57852aa22ba518a707132c31d3f0af57c43cd304694e51cbd07d22cf721d3b)))))
(br 91
(k 8 33 0x12a1b45a933236505471522b44d84d0e222c8693f1822cc538810bd1763f8958ea08720e9f91218a4ccc70935e44accb049a0e28c5988907e29d3b07f09d912485075444dc95a2a17614e8a84993318ea38d316628c9f0839822ac6593b21a7189981d4a98874ac749672d66b93755c15e4ac4494b0af54d0713627ebf87324a55c08912e49a0e1cc259671c6b982f1a61c69987193e17a20e544aba7e4cc9694e0a94ac869961961969f8fe07f41d5f1467b88a8a318a38c9989d8890f22043886925a7b84f9ae1848d97319655c9b9f607529c5e8f712632c6b8fb2324949c87b875272868554f74fc6485e98a28649486939232585a11471a624c9cade102a880973dd0d18a184bf8771524649fa764dc90ae22cd0f)
(br 85
(k 8 22 0x1810a0a1a4cc438a322a8d8628ee28c579ee35cab96f057936998d117629d3704fd47434a98c914a2ec688774943252d13e21a7185e8484af17a534718f756cb08892da296225492ae0893152d22a1a62bc719151769ba0e21a8c87b85e4a8a7e1ee8697f0c52a24385e92a29668915292296afa0e28c9984f94e34c27a7627e598648b78fe7d883890a9610e9f8a32662cc7da061764641a4b51193242254913230427ca317a31c38c838fe14b4fca4a8e2d61c52514b2be504ac9492a42a48c8c10e286835ca32062f4598c73141c420ca916b31427d5f19231cf7091292504e90a534d1f)
(br 79
(k 8 25 0x19c47c409f655c3ec969ae25c0f88aad22bc9089981f3dc4b50f0c721e9f8968d11391fcaf85e9524844cd0d1361dcc787ba7e31c55d2b29240c4ad07107455530d161cba859ace8f8a58a32bc47d2b1d25a44acbd0a88b31768f9394342cd6f0af57c2a4fb2a61762cd0f11f15238ca70e90fb47cc720648424c718389662eca992b2be40d3f2ae23e9985387715e7ba7622a3dc5a8419522fe5389b15e102608e3166256659432d66989694b0c722a95852d1535c9c863a7e1072ece924a09b434a487708b54c60ca9a0e2ecf70fb0bb41d3b1670fe484998d750c1dd0f0832960865d8e92be12663a3e15f10c9989320e43ca70d70fe47ca311f14318231d2b2a64cc4ad611362bc3f90f34c1362bc8f93b1465d8d338d47)
(k 9 26 0xa617620ca1a3e1d45a85aaa226420cc50a92865381f89fa0650c9b0fb27ea988d9075bc40c4192e0fe45859d1f28c23e6892127e41c96a1e14631cf711f2067185e9a611f4fc175070389068193725654c3f83150722c14c1b17317a60cf707728c3444acc538c1fc628bd1f4524959a612b1166298e2d4af04fd070e643841d733dc8d8fb26e54c2a4a32061ee2a4634c5206578345074649983e8e94541c49f8c538c314b308728e6387b8971961cc7184b9a2176638a70e929aa187b8af2863889f92b31e0fa5d829d4b2cc5ad672e628c28cf70c52bc71d470272862cc410bb1663986892b38c8713f1672cc5192b3251f041cf723259c339764ac8188b1463ec21ccb0872bc639151c64cc6311f1ee18a29d0f0c669a7632635c299032421ecb591b0a910d26c225690c23a4538330aa22c4b98e07e3b85655147c47cd311f1ae23e8188b1fc47d0f12b152454504c516d3dc0d5930c54b42bcd313f15e8f86994e2362584fc8d95e2a50f41c18a608d338c1528f92b28c1468f90f3ec256628f722a38cc097b1765348195f2662cc639452322329f88da7227e2cc5cce343c35d2d0f721a4b49c97b2325348195f5242f4fb54c0e931d1f11f29cb795728e25c29d4b2a628c7b9210c508e11938d0718e1c47b9212bc254a58e915a584ab8bd1a2484b495328e9988389fa32154ab9210ee2cd0314946c7d8308ee639068f843ae614cab83b99652caf8972420c25784394e6ac47d3323640c47cb310754c518659f65488a8e31ee4cc518b31f61dc630b517a18a6394910e54c9096b2366981123ec772a45695f15e29c57d0718a2c2a588723254c4355b10d3a4544b31474850f4ec93))))))))))
(br 100
(br 139
(br 140
(k 9 31 0x364364969661fc5d99d23e11e1664a855a0e12a5687f08f1ee5292d1ae08f1d4af18e2dc1548b0952a4408d21b23e8a698212a4c8d10264970e638c318d7136344638cb15e2a57516e47c36468b2a2e43309095a304718a51a2268488d10840a45296d0da14a4c4ac9412724cd7502a05229455096344458991724f85d98d29e2c29f93b2e229455d59262504be96d2724bc2688a04916e25a60b0a4e84a94113231cb09951828e8608ad0e24c4072608690da4cc9593a1f4114b714d65432d3d06a2e412aa6aa62a44ad590390aa55d7d0d94744842c24e8310da1c4908b91154127227a528659a20a0b3a22932a285845bb3aa098109a5c4688810e2174968a295a474452ce31290834a9a0454e55311d41c43868a5e634244a08b71452b53d0cb1616943515309d2944089130a2a823c6912e22c6585910e2dc388811226c86cb2a0d23a8c238a13a2a4528a093b2ac6126244c4a85112f0d4249751714842e865a8a25aac995093242838a08a9474184719311322748e9222ba4bc1899512241c9092d1265c89c9211412ad3d31427c3045688a12e3a8a991613e5d9890f75dc7184f8953642747d18a29a3086c93d474304990b723ac089e8d209e2625484f95a2dc2f84395e2cc6b8c50694f4cb027c8f3644d9392622769e8ad0933dc4ec899962ea628578b91214ecb308f12644cc18712da3e8991936744f5334bd05)
(br 98
(k 9 25 0x25e24c718898bb0bb23c152559c61ac23c4b11b10c23c7f0ab2bc1c50341c2bc23cab23620cd7089a0ebd88b10709723641c4d9612ac7193209792e5041f899126479b314b4e4b309b03f9521c65d89312a839bd13215e8d8330ce2f446c8316622c4b90e1329185789e9664741993708f38c5d85d2464ad0f019cb34bcaa86b24644c419312560fe718bb13a7b8b086144d4106107c15c3513d5dc8e865db346c4c4490b368c236504b311e41c4d96f5cc9d88330640c9982ba4615e23c770a90e241c5d8950ce40c368910ee484988a138c23c4f4971ae4981c4a50ea94847afe0452425c4488ee0d4508505612a42c86d12a4e8484a909720c24c7708632e598419ee4dc9184b887236284488832bc8393311f38c6ad0312ccb06d1231262bd53142234998bb09538c264d912e2564e89989512e8384aa420ee658a0a360af1a59b12965c5749e8952e24c43689726e44d2f1571b22bc4592b2528e819821a4633a8985c92614422d31049364508918af0ec5841dcab2ecbd12f27232c46cbd0d255c8e9412ccb7)
(br 91
(br 189
(k 8 27 0x13d44c8e89910e26c4589f1561ee9592308d2ce71830a521fc2743dca59832be29e718aa2a44ed3d15e26555044cf711327e718aa5cc7d0f71c6478d70948aa9b81154551c3dcc684bd292ba09e7b9472cea28a92424e45793d4c4ba82bc9d1321c623c8994f15627a9b98e2464dd290ab2524592f1022f4750750e354c549992e652c5e8ab41c4f427cf70ab26e718228d217432a4e85248ca6860d530fe0a4750c48f74f48894d28a4687b97a0f71152f23a30a4c8479164a8c99232e654c116a2a2651c4c52915627e2464f9c614538d3714727a6b8229232e644c7b9471564a4bd11e41cd909f1961ee9891316f1526749c94d29e64c9d94b1563dd2f0e34dd0507187ba9e2388388f25e35c8e9564dc2a69b8d733a444558fe08e4f8839322a64dd4b0e34ac2aaaf93748d15)
(br 203
(k 8 23 0x1147f26e35d054747194f24609e8989992a28ac193102a9b24f48891a2c22684a93a11a3a829a46846a7a3a83ea8a47482aea2ea2348ea0e0952ec1d4e313a364579051ee9592914d3022bcb89592422a4a28499114f44e8cdb1e6645d4256989ee2ec4ac9d6241d5290bb47413c8b5544ec9e8e32365acac88126e68423a3fb021c6c4888a62111234c4abe32c38d0715e8a844ccb11e2e444c9d0d953c4ad1b0aa1d43994b2ea0fe9b9070d91ee9885156129659c82a6612b3dd9d09d4a4264674a14552f15f0b62c2838c3b2613ac190f098a22564b592129a918b31153644e44bd315145fc719ee13a4ad130d91554552911322c9f)
(k 9 25 0x95504b4a2a9893f296564ae87d17f27e6dd5508a93ea388a95e13113aaa9212ba52c97a9e196458a09321845c4b790f18253cac941115255851315841851d11d36425e30a38c7926226d2b31a12b38cf71314544793f306554b5975242a289c9852b2584aa97f27e53c1c8c11424848d8b30c24746c96b2e61d5050f728e18353c7526252c4793f13e4bc82a2609351ca994f2361114552b07544c9093f15352c978d941c1c608c9525e316828c6a3a1c63682ed050f44149d0574f7114c28c1242414118bd51423c3dc7f09e458b9a8211d11a48488941114479073644c497847b0e66ca384b8fe262b58c5956474a5a2a0fe23c53d2f08f4546b89787a474108a78c612aaa82547f25e26c2509522c6c8c128a1e5750ab17a226828bb22a578a295343d3d115133107455551152824e9572e622a6142aa8aaa64e4979732265052b09d1334ac8398b2e660ce494f16441ca0b42242266aa9721132743a9732de4dc6592331241ca988d25e474a7b5213e45489973282222469454a4514614a28a2aaa9994f20e4bc8e92909a13e8297558453c9591320a1ae32d453641335049d2ea2a68a888a5e3429084f8ad3645bc8b11529e5ac91973312828a7a529888a89509c98e22957226474658c2915204455751152a45d4bd11525a308484cb0c488a96a8a2a65048b09d5cc22d290cb3642669791318253c4ad1111682a7a25215a32d3127a2d653460a424749c90525e4cc919153dd5f)))
(br 84
(k 9 36 0x9891f2964cc4c49e89932c1ca6232c4587d12a34e4c83d36a28ac682eb820e4d69c52ba9c97523a05d5c4be9a93424f4a28c20714555919d4845c49d1392f4c0847d2f5042f4c0ac26545c49897532a564c084f93a484a991d282aa849825c8f9c623c4f84f8ba204cb1155d44548d0fa1fc5e84989725e35c4e4af18e08f6745088121c4f95a08f15e31c9c8ba54cae95517a2ac3e8952ec68408f2d6cea3e8a9320ad2823453d1321c8908be9054bc3498111a6549d0cb09e8e332d455858909a0e322abf88d38a21c7b92127a54cca9614a420a5d48e99627a5695d28a4dc4bd1f181664a08bd0610e44c84d252a681c48284992a9e8ab15e2ea1c5151322f4a3a3630248438ca10721344e89f0c229a689411412aa27c229211c65684f8e332c454992528384e95515627c348bd33a08a17a14a0a1f44c9822941260ad1143f92e23e2f4c72a625226c9f09d40d4505f41c13a4ab2a21c47c1ac9d09f2ec6394a13232caf11309725e4749885f126204cb3dc2bc274cb0cb56c4f94729e3dc8da0a16b266a289d23a4ac2547f32a534839ae26227a7baea2e223e5cd3d17a132254ab8d15b4344a123611e988f74555f0479134bc4bcab09527a8390f10735c4f4ceb2a28a988295075d418e8396129a1dc4584c9c655ca28931aeaa8254931422ac838772062f4269751452ecc10c74144bcf704384d31c6886320e6343088b2b42647b89791e578b586ba2a40cbf87ba564c424d4507727c8984eabe4dc1ac8aa0e13e8783195e07727c8989b23a4dc57a0a1ae2fe7b91d28a0cc9532d7b)
(br 175
(k 9 25 0x4c88f9ae20c9893d12a2942bc8f10e0992bc388c611a8d8418d731a104bd09d15e1cc1fc8311f22c2e48d86b11e4995a04f11e3f8ad0c725655c318bd254554af20a40cc10a29532c24bcd72ae21c4088f0af4ac9e91b36412614a5e8b915a5d48a85c91e6383f90e364a5a0e22a22a8395618e4f48192f256206838d70ab11e398c106b3653706b05592659caaa0e46c458632564cc4e88317a0fe4c8d90ce23c5792e1260e66ba2607f10227455a062724192127a4dc9895326648c4f51313320660ca992315544d110439063190f1114ac41cc10c15148297632d450c25bca590f12e1ac3f8959ae41c9c84e99640c24cd10630c724c6588b13240c4092f20e3a8274af15c11a9493e039982a297a18e4f5750879264a8274a10fe23cba8752ac23c4f87113221c4b8ab2ce2b44594a0ae18e3192d25e15e4989ca062044a89f0c72f42b49d0a9a7a8389788f27a254ab0979a227c4390759d150b3a0625c9983a95e10e47847a465fc6ac8190712a4f888aa618913e4a5831074744793726666d6b0974bc54d0f2ec9b07f0ad20cf7)
(k 9 25 0x20c3442b86313e13a4888f2461e5150bd0be4985691a0ad27c439c61c66089b9130d6444a592127a5543ca5211e27ccb1072942b49e92f20e59ca59052425c83f88f22c1fc40d3725654c9791106620e419232ec4150f08193a2ec5585713d414af04992f31c488971323a90711e4a42a95608a3182112f1741d435c950d624c948b915ca08d98fa20a5e849a3a32c8788b0659072529789121e18c5091d15e122478b9091504bb02ad2f2fe2049f8790cc31c8711e41c6b8cb042114879411162bcad0990b323c5587f12618e9c88717f4749f8cb21e718568c70ad5545792917643c2bc4391e22a2b81042baaa8395930a29aca93a1072ec5584a8ee22c5c8ad15e2445151327c1262ec718ea274978b913e3642e89c9292b23dc9e8e326e136838368a12e44f53105d8e24a8638ba2051532a0931762cc4f90f0612bc108d74449b88107b95e2ec688b90c4ce8124b928422a18b2a1766c91e12113a2ec508d94bc8194129aa285d5072f42548a8aa0f2634154930c745422cd70932bc4f86b9b25691ab691b))))))
(br 130
(br 123
(k 9 29 0x54c55424d1d2a4ae94f15f4a44e56111e2ae6c4c097128a58498ada6388eaa22764dd1505796648caf88f4bc4dca301fd234e4978a99663ecbd059a5227c4796b2e65c47195523a48c989332dc54c9b95b2ae5acb894727657c5f8a91c659c4f923262878a793317e15e5998a0ab0a995e5342649317638d232b663827a9b94f54ca597133a5ac5d9512b69789193e28c59cb71b28c8ae8b32664bd4312f14323c4a53318e25e7d85697a2fc55450cd748c18a8c92f2642dc498d921e718b5856a46544479434dc4bd3b4fc4bc6093732c53c8783fabe4ccb695b0b75444cca91b229a8c8c52d61969b88c8951524c463854a762ec2f6a796e0a93ec4395b26e658d70c51455acb34bc2a297832c5c9972e6565373145f97a2462767d93715e2ec2b4d70c526e478b31611662e4390609b2b68bf2aa0d22a459ae61754ec4b9451769886ac7b46421c719330633eccb50c57c2dd232762a45e90f2524fc9b91918a5ad814842cc5085f93b12313e5192f0d92cc5d83f316146578a9ae64cd4304f946ab8608b926614c3e8771664bc4b08113a38cab92622a2aa5493d12656897a3a13e0d927ca110e2cc5487128e55c5152f22a4744998126413eb29213022ec9f97309d50c319770bf36455d450a53024c95923a8c85f8af30254c9885b17a2869c8690ee24c570b315e38cc511915e4cc9496d17a2cc2b8630e32a4cb159063286c2a764f93127a17e408470b917c2fca59b308e2a4438950be9c8530bf93e7d89c96115c242585852b2c485fb3663c5745184b2fa5bcab94f4bc4bc4bc7db264983588125e24c198fb51c5949d92f12f4a4be9961774a48ca66119595730a31264bc5c8870bf22c39a461334a51d0872462864ec9184b1724f4c48e625ca388e9264cc9ca8a1265cc9198e1152524f8bf1b24649082b996474439c63664bc17abba86474b32dd2b)
(br 107
(k 9 27 0x2069b95d2a624c8792b0a9abe48c5f8fb13a9494d1fc929132364bc5586089d24627c8e9373122724dc28d2f1968a9251035448791b26c22a27c439770fe22a919731025ec6084a8af27423a94916959512dc04f96e56c7d93757cb591b25e54c3888f18e2acb695117e949134fc4bc4a4932ee40c9f90f2cc222a390f28a4fc9b8b0a5e222b691b0ba9082525b83fa2a2f43a96f4ac4591d2a64fc5990350c13a8a90346416e24d2b2a6043aa61fc9097325622ca1a3615e5b97a17a24c949960992f5230b712a2fc9d09515e1dc4c9132465584742f5652dca985e95e9f89f84995e8184591e6285b8578b32562dc4a895a8aa58b7a7e10ec988785b84a93e24c48a5619c4ac8b2323ed5d1232dc7d4a4ad8c512a13e5f98126e2845993d4ac18cfb0bf44c2dccb09f28c7304a4a3a560acb726e43c898c513654c578a112a21c2dc9327454c50cc08e648d1b00ee4c97a25e4d89110eb08a323a5e4389191423088f12915e3d854d1b13a1225e9560c51cca88932961424d8ab08b1ec52caf07a136598a58952f42de9791b13e444a6897aa250cc187b12943cb70750fa1e422c9d1660f25e8c54942751908b14b2bc6148444c518b306b43c4792e0bd2551505093e28a5f8b340cd9)
(br 135
(k 9 25 0x4d96e494438af0d230413224c3b97b2725dd5329e2dcb3023c9354d6705990e8e85099615e9184945eaa64f8ad14318a5f93113a0c0a26549432a228ead91b17e25e5993b1254444a46709b1c416e598c1236274d90b316e11e4998a1312dc5d9292ce246a78772b62fcbd1432961843694534a254399390b3314549812da4c88ea6e2b53f0bf1252cce306c9535944e8a92da57c9d9310c656488945166197126284928c1275651525b9771762862846290e1452ecbd0bd1266c86296615a2bd534f42b46916f27c2746c88148c2044b8518a287d27c65d2f0ea5fcb70935b41f47f10e0ae6289f9760b71f497aee16eb98978a32465cd3b0b718a5f84f9451265984b95754c28c44cb74dd2904992e12e5d83b90e2265f84f9b24dd5b12313e17e54ca938d2b09b2ba4c44f4cb26e3d8b09592d6514af8bb8a31665b94d062ab69284acb750c56c4a4d91725e85793715ab68b69431ec3658315917b4dc8d92915a5a4a294d2c2a384094329e13a24a279b2254568bd2525b55115d2ee2e4b38c52a65b4a287725e9186085ba222b4629260c5246b3862a8e61c5b9374c451c5f85fa2215a918cb38d21)
(br 99
(k 9 28 0x11145498abe5ed5f2ae9997313322a8d9771161cc9c9534ac2be95ac22f692895849a8e9e846ca9abead8919151dc3ec8f09193a5f8aa93129a818b30a3aca5ed130fb12e272534b98fb27a9f8bda260ee9284aa2221c3d8bf11e46c819c60999362fc90a8e1dc5992b27a44c9d8ab1c6152bb88f051c9b11e4943b8fb1162ac44d3d166cb871aee1268a87d8f65ecb71332564f48d91311e2ac692a6a788d88e89eb16494e313257d8911304f8952dcb097351cb593d0a61dc1f89f92b1fc5c8b313f26c25624c9d96e5355f09f6245f88f2ec4a4989592b65aca294d27a2fc9f91d24211151d2b0c1222898bb5b446c9e8bb4644cc949191191475dd1518229a4e50315355c5ec6b1392f44553b17b276718464af2dc03b15e508bd1fc9fa3a12b474bb14d5b537094aa644c929793125b4ad8ab1132a62b51508ab128d84ea3213a3b88991523c2328da662269b89997e22a6748c91148c454889661295b54704d11544c6087914a494afa062264dc44c95a462fc48c8f2ed2f)
(br 95
(k 9 25 0x36422a2b892a464752b0b72cc48471a365444ec318d95944796d2725448c8a90693152326e624598318a947416e9d9c62865da7e16627e5e8cb0d24ec9ca6616e4cc9c8a9136544488b317650c988a193315a2cc388872b65fca88910ce888bd09d23c9f137266474a195b18a4544b8e314326e43a06065d03274b99832b65aca3899a4613a8d89e95b624274548c21514949e96b15a51c9491b0d222ce309f4e41a4c54fc30454a3a455573145c9450c65ac6c9292b626c598e30b34ec9c891a061168d9372be25c48d4727a4554f0b28c54fc48c8f09d3045b9112b651c40d210a34f4989560af07338c628d917616ec49374fc38d4f2062ccb5a2612e08726c9597651c5787f2362e4364ab0da2a410e899574a45689587f28c46489a6604c90e6c88193e5988993b4f41fc958991568a823c559b22569f84d103184365331c4264bd11b27a5945195712140c9892b17a6284e92911b28c5989509d0bd1f4c509755c4fd832722628a8a911b4cc4fc8f2265ba5e17724247438a6e3648a9310c61825d8e313e44c7b)
(k 9 24 0x1f68d84ca6e2b8472460fa438a115a1524e91907b1f64644ba4213a3b83d89d18a4fd4310313710e4e9292366584446b18248c518bb0ad2f46589b4ac2742f4570b4196628d91242a4818a31361c4275151262b4508bb27c3143e8a915a2844b87529a264248d929e26c314932cc1ec7d92b1422743a87116627c4c8ad2e44fc5e91b09b4446095612a3645982eccb4745448ea7e0d94ac4da520fe7d80e63e93314626438aee2e4b8951262628e30d927415e908e31b25085551d454365572760c08fe46d2113653c28c772f63d98a5745d8d92d60af48523121494bc93115a4649e94313a19615e7d911123364b291927a3f8518b31725e43b9312ce50c4652327c50d3f13d0549462ccd9a520b34a4b38773664f8518972bc2cdc31656fc574ab873312464b095f296274e1ade04b1fc6acae89b27d430a32f650d470d913a594af9473469f83997626e4842424f93a514308af09f2f4314fb1722a49ca469586ccc989896648c8e9392e24dc4dcaf15d4f42549b4acbc9192d62568d95145446d334bc2462a448c3b8af4fc4fc9f4bc26e958a32222f4a18ab1c64544e8a92544e48a89d13e19c3995f15218c5595930662471a9e2cc4596b07e1ed132dc1522eca112b2a444ccb03a2e4b70e210e4d84f8871728a854a064644844faa213a2044995320625c7716d2b44a47512b2762453d09d2865748c937276454a88ab2424a89591328654c8189f176544b312109d1c12044c8c12da57d2b2324f44d891206254d90990a340cc54bc458be152027a661523d84fa52909571292ccb712f44c2ed5d0d2594a995b12f2ae9e89f921314484971213647191517722c8f))))))
(br 136
(br 91
(k 9 30 0x4f40f49b04f284bb25a5d46098e12a36825c9515c578a30a10952ecab0bb1543e8ad13212a21e5d97a0c72ec730c72628d85e97225e0d38bb1d40f53f0f29e89931c255330da28ca58978c229e2a831c7d91b5552107d2fc6550f13325e1b45f90f48c2be959961cc9d10f27e2e43993923648c899532ea5945f84ea5635c97aa227e43c8b050a0e5c4ab863aca35c5190f2962fc978bd4a41f41514ac5195330a5e4b292f1365d91d25451c8b2ea2645e93e11a27c4e96515623c9e89927e43c5e9b227a25a48c51d2110e6388388f4cc12a555211fc51d652621754849193125a4cd131471dc13d1b09f4acab8bf38c3647190f2ba1c64a96611310e2c8ae89e59cab87909985d93e2b52f10eb88a317e60c25295a965d429eaea7a12b275510c76b40fa4c87b2ea1e4519b213ec2844cc711e71827cb0a665441f49d9c64f48781e54d364c1a4207f4ac639210c427e958c722627c8b04d89912e21c3c8a31964fc9e8ad11a2fc3a8a11cc284c725a1f6558b92f44bc4850f18e2e45088d2cd251071f60c74bd651534e43ed8310759c1acaf29629618e9c97a12f24c9f04aa0e1ac6307f10e0fc4f8e615f41c4f94620e658e3092a8e9980bb3ec9531c928731564a471a460fe6a49892b09331c7193305d98e494a095148d4f0359292f47d8e31e41729589527a1842f5072fc4c4ae93d18eab8a78fb0e618c9e8cb17e38d1b10727a5748f09f35c4f46fc21d9735635e8d98f2fe27c4a9331c69589597e31cc18fb2cd15)
(br 77
(k 9 28 0xa9a0e498971534546c8e32862a65d8b30ad12a2a65e8ab22a2ccc19ae20e2545597e1210f227d532bc5184ccab52c364718c725250c5da2626644cc49732ba25c929431073645183e93a2fc5d8e326222c598d15ac24d1b08f2522ec4e84f9c687821c1f43c8951224fa0e22ca983891313a24cc70bf26413a4395a0ba4b8638f607f31c498c135c2fc6b9b213e7184aa1e28c24c3449d22a57857cc746c4cc7d91324a27c57d3d1b238cbd8c12ad4709517e2a66c8ab24223c5c9291412742ac638af4fc5194b0d92561fc9096743c495330819b22ac638bf14b4a53112b2622546392644c27ea390f2ec2e45d9c69189e89593d364365131a216631c9187b15632c3c8a312e4cc4e8bf2949885d9230f61ae498a08af40c2549f2a23645752b59453c9894324207354c5ec558a5142b49512f49e88f12331c5c89e93a40c2f53309d18eb88919431134ccba8bd15668a4a13331c6ca3a174ad17a274468d91221dc2b87332e5ac3c87507720e5d8b90c724c518cb1072bc31cb30bd15a2fcd711e1268d8a1863aba91840d5d23648cab1250d25b4a892d10e48d714552f)
(br 161
(k 9 27 0x13a2462e45749097e284998af2a63ec898f628c65871a1e36438d0707b07b364bd05ea2a6b85e85c98e154b097114a4844549d17e32d2f09192f11e1c47b12e4cc5191305743c31d0717a5d85da7e17a3446589797e38c48c8a91f1c65a49991b20e6386386335c9f8fe27632c5d9572460f68791f09722c9f8d712c35d2b05daa666463a062cc07131cad09d2bc25420cc72ec2ecbd07517638ca302fd394ecb305691a25e838e613a2bc59a7e1c62ec2ecb32ca8788384697e2f4d90af1766585f90f27e48c578a114632c2748998e2cc8d8e311e318598c718222c47903242166319ae18e5789912a5bca58a8a5e8f9531b22464e87312b25c5183999628e7d8bb0732cc4e5030955841cd070c72942ed0f12b13d31c908731962cc9fa3618e718fe438688c72522645088b10632c518949661b4568b915e0594bc23cb094d1322cc454c7574495131a21b45e88a92a13a6c91a0b94bca983d9468786c90f59c4ac838b310731ce312b1a25b44a91d2725346c8b3252614718bd27e8f82746b1462cc388e352c1f41cc5d88a344718bc92a5046c9610e454c949ae1463052105d89da0e5f85d98e18e8a8cb1662bc71812d2147c47d4b0bf35d5559c9597117a4fcb791d2624949184e9b24a4878cb10f2aa718b30b354c31cfb15e20e518479ae40c25432ca517e4a4998a688f49448cc71ae15a9fa422be1b241d3f52c31d1318c1ec21c3ed2f1ac1ccbb20620e4b8579b222c8f83594648c28c8311f32c1252bd2f52c1725da1e12e598909ae166484e31fc9f)
(br 70
(k 9 22 0xc70c7242aa88f13e3325784f47535c28d650c734428c5692a20e47cbb16602a9c6aa9072ea5f8638bf20e484a988f9ae2648e93327a2282ca3aa7a27cb88990aa4752f091a723ec4e52b081a8e9884aaa620eae91d1a74f41534bd2b4a440c6391f2cd1513318e5e90f25e2655d2ea1d4458d91c65542fd1515d40c4543a9ae4f423c97852a1e4989594b25e2bc5993d2768f854c9f08f2ec7193d41c2bc4a4bf1765d43b8b90a32cc2948f4844545988a9ae2742bc9321e38c6d12f0da35c9e90f1463d85d881890a767195315335c4391b09f284951150928625c8a12f55105d87d92331ca68931b240c8e94a0926b9310ea17641c878bf0c72a63044591321e67d3d14635c6c92b23a54481aca0bb4f435d752bc31c365751542fc2fc830c74ac818fb14623c8d894a262562fd4f0bf2e44a4d711b2b41d49f95e30648cb792927627c89a3eaa92f2ea9594b0da2bccc91f2f22b4c59671552e49e97d11e2548d8438568b397e9184ca561cc8392f12b24cc713d54c31c9593b28254d034555f)
(k 9 22 0x2ee27e47c8d93155421c518bf5944ad851554a49994b0b2a3e41c959412a62f4349852662fd3d16509547c6ca3a23a2366caea0c72ec658af0aa27c5684997a40c5fa5e20e2ca639560bd07b4cd672061cc27cd917625e508830a324c28c278bf2ac31c7509528e4590f29412668863aba2aa81863a5618e4f8b39472fc2f463afa28e31cd70c72ba25e95a4617a4ad534542ac5d8bf10e13e6588d92a23c43c973063069e8438ab13e5983b89c9662ec9987b1564fcbbaa611f4ace309f17e584be91b1c6454aa93d11e33832c95a5e8182b49f1c62e45d8ab0e322c8194711e7d88d9291032828a92523e4f4d715322a2f213ec59552a635cb08d930a818aaa522545f88f1c68384552f12f2e44950f0b31728f84bc9f2ec29427cb92fc1d45291e0a554c951472a611e49a3612a28e5d86c9ae55855c8792528e54d2b38cbb12a18cbb94123a35cbe8ad1961dc5796f0f62ac3688aaa61d471a0e25e24a2fc558be97661499a0e2a66c95515335d031c551)))))
(br 145
(br 99
(br 91
(k 8 20 0xa1286574959812aa8a8570f20fc7d84f0be48411628657a26226908ad0bd09e2ac4e82f26e1ec4592a17644c7707721c6245795725a4dca1a5e226254439f6a385789ba5e66c2787924265c8f1294fc5145d8909f65d48a9251254bd3302f89f1522b450a261764a84a8f613e1788992b13c1ed3b0952264784aade0ae474ba93b4844fd3722a21ce304a94224cb285f24a57c9794722a2bc7d8871fc50c084a28b79151549f0ea2c2af8498fe12a2ecae91d2aa4ed3f07187611c459134ac5e83f8a60be11c4795e29a2ae71a324bcf7)
(k 9 26 0x2fc23c454af2524fd1b22635c50c43a3e28e2b84cc9d27c0fe47caf14a2e49690314227c998730ae60ca3a5e11b23e479260ea7b8579562be5e89c8184f7594ac92d122554928b892f08f4651511d25a554a795f136494d894a24a3a88e96125a534aa9711260c2718a9232c08f72aa514969435c4a38bf0f22a4718b914a534b08a11c44dc92a6615f3dc3dd431c624cc18a9a262052908f17e6045e8af25a294ca94d252474b29a11722be50a3e24a4dc3a8e346c584c189323e604968f72b24bc9d0c295227222ab98590fa2744095d4642943f92f50c4a56d15530a3a88c92f2aa4cc4089d5348da824c82542e93647459c9283da2a2542f48f96f27e2fc9790e3f87909b44c9083883d8bd1fc464989560e44645593a7b89092f2ea4941fcbf07f3dd3307927e5542688f1151ec4bc5593a0ea5288aa4a258135a10a69451ecba9255e4249332061cc5051513646850515106274309210e622a7b8352a45545284d89a17a928d11160e49f14109d2fc285392625848d87927e484a68c613e152a69412421d49c84e94321c21ca113718c8991b24a11550cbf04ea861d48b0634b44544cd2d24a55c9b38cad07528a4ec948a114f15221c9d8990a1254af83a95d2561544ca3e4984695e0571149f0f714f1fc6307550c24c9d0870ee9285087524a5585f91624a24c3d0710aa4d89285492a0f53304a95213a4da062662551916511f2a41ec8f943254254ad08d1d44a4bf04d89e2a826a3217e929c61c60aa2549309a5eca184a8ae4645f8498ea1165689fa4a2ac7330423e4cc92a5e50cbb))
(br 123
(k 9 26 0x1451763144888723e4dc7d8830ee35c45971276518af10e2ec17c5522a5f8fb2e221cb70b72a42fca50a331428c5b8ea1132bc4c87321e47c6b8830ee38c534ac286a28ce09d1542564fa5238c9b9750fa6085f8c514ab587b0a51764e43a8c523c2a65b8284b72a49889f867304304a326e2568e92a18a1d47d91325a514464c12ac2566086097e22c4187d0ee28450cbb11957c4acb92d62a43d84f91e2ac810d92ea4643b87f09f0b612c41a7e24c6084c9ae16e4391d04faaa9c8a9139454528750d728c578ab0f6568544a09552dc558a298212a4c8755341e49f8b72d6294479191764dc5787b1569783b93710e2ac3f89790f2dcb380eeb9956264a196747c2b41ccc135c1f4a38c11b24acaf07709f35d3f0959462b44889f0f647cbf2f429a8985bade04f2dcfb2564dc6b85b97e2bc3ecb588f15e5d83989f17a4a49594725a4ec7d94111a604c2845116518aa8c22946285b8fb07b176478a29b24643f8830469b25f96d0ad2f415aae8952841ccd715d176519410d929428cc50458e62b450aaa18a1ec7188711e20c8c8d714a2ec5084e902308968bb2bd4305198a4ac4687d96e2bc6ba5e2aa4bc5085198a54a4209ba9a8c9472424c4b09291022e4508bd25a2a4ae8b8aaa22a4f8950aa2322e4508fb1525346311a5141f6af8bf15e1d4a297638cd1)
(br 107
(k 8 28 0x65cc097b2da9588f1562bcc19192aea58969832fc53d5f21e4dc6093f52cb994f1f615e519432f62e49c94d1564dc8d98351c13e94a260608a92649c9192569f8ad26e454498cb1468f854a661151264fc8ea564dcaf94d15627eae88f2364cd2f0a5a8aba843c9f8ab12528c8d8a12a45788d09d2dc3d8b931427e6c8a90b9314d391d15d4dc2a51529a60c8dace2522721cc4a86295295897b5664c24c4bd472e66fd5d147152b386caea0ba5d4a8861204c098d1295e499aa6286474a68ab0554a4979732362526597526621e4dc9799f28e13d930c24645485498a266c08af484262534951d41cc27c4c95d03f8e651cc10b74a4d91294dc2686c8ea15a3091b3024e45089118a17e548ba95e1028f8569560f247cb91511222851509f1826597a17e4cc255650a351c5493f15e10e24c3a8a326e51d570d91466589ba2a0cb5151f0a32e447c5c8ad0e63053905e9724dc5f92131503)
(br 135
(k 8 23 0x4e8ae26c3192b03521c5797615e3084d8aa2645691b05da4a6c9570ce15e5285d84f9b224a8f8579a24ec5e868a622542ed392422529685dada474bf08f93a4a545125236264518ea0c144c44d4f23e2b48d92611f23c4c98a25a2ec988d914231449856a5646c689c613e5443d8950ea2bc498bb12b3646ad2906728c5e92118a6581166c8bb494b98350ea3141fc3147709326c26cbb2f40ee5d89f0bd14cbc9830bd3645fa2613a1dccb05f9132f4b9971262a384f947254478628a38c52548ea422a4b7)
(br 95
(k 9 25 0x8185d8d913e9584097a2946884c94613a6288a8c523c3651b17224a344479212de5ecab1214cc615312422aaa0ade2ae2f4c50d915c55c658a514146c4f3022a29c8958cb2ec5ccab92b654515971575b42f46ca4a1b255c39a3a1572542dcd91567189d89d9c6548605432be1c4d491924a5b49c88f15217ab88b8aaa8a86c8c5282564569311828182b92f2763157913909b264ab8cb17a998989252d623ca18c122632c90a522c22521892f24a2f4d14dc146265030ab4943d95702ac7f40caba721768c83b8992765bc71929122504b388731410e819812a42ae8193e10e958959253024c5471471062f54310310e60851895256304c596f2d64e4549472ce4a4298e30f650c5708d0f66882ec7711615c8f07194512c308d10ce2545e9968f84c82f55111f2b438c8f2323445d88ca6647423d29136928928aa2549781f5251566c84782290222cb28a927210e4b46c919254948548772329298212555c569371b259c718549322f54304393215c9098a2aa3142ba360bb28a8c92f25a474b68bd2be4a4185432aa254b284a9524cc1dc579653644d8318451fccb0548cb4cc4f92b08f24219ca884ca561964f91d18a7186291a21c4d92906922c5e8474cb1563f8a295d0f25542a8ab13a52c4f9813641dcb92dd3f)
(k 9 31 0x50c958cb45454b124dc4aca193f1a2a393311513a56832c95a2aba85d94a4842a4a398a4c4454bd11d46c494d909d04e88d28c6c93f0b92b4af04393e40c4fcab1fc364950b91565e828cab2a42aca292b3044bcc598a09d3045c8871065d8a083d89792625e5d9a226440895286234ae8c114622c6287f23c514818bd1523144998b2ae2963445ea521b29b9968f844cab38c4840d91dc9b1f644c1532425d98b0f2262cb97a2b48c9131254b4ab89e17665892a6697929125454718ab817a5185d92a1b4398c12052f25238d2b07318a4ac309551324a4369251c62b43ca7e12d2549d12912f22a4a8be0a897630494a6e4785e87e2be23c499650bb17a9992912f454a95445191b2f25543e93128e50c948fb2322ac569330be274c09530991822ac2f89d23250c7daca3025489babe196b984a9c612a478274cb3065e4a3965252464928a3952242b98b910e9f8409b23f89291505a4ac2b84913a32c4795e09e0430f26043f89e1ccd927615a2f4af11332c4c4950d9274478a922c0991dc468cb3648a89513a176478a31722429988aa2609d4acfb27cb7))))))
(br 148
(br 91
(k 9 28 0x31c284638da1ee4b8a2972614388638304bd5148990f1f42f47915d182408cb25a21e282498ab2c226c8b04b94f2d631c4c52f23650d450bd32c6b93720e38c7f07d1391021e43088b0ba25c8d2c2b8832d2b4fc4aca312f12f54c898872e24fcca9850bd0bd27c438ab2e27b8a32ec0825e8810b24b4a685e95554cd90b906d5849d0310c7274509310c11555742c89923641c878d714652c8d0c74fc2853d17a15d2643c8a127ac283da5a1329785c9021ae41c9994726e43c97860a7e5054d1d454814c398cb20e4ec8981aca387f10e22cac93d156bd9b25e99717e2a64bd3f0bd226a18638aa0bd2fca5a66286284a313f38c3641542845d27c4689d8811b25e8364bd0c62e45949d1d425ea993b31c2045194b2ba2fc5cd612a432ce34ac3641285517232c50939152234b34944942f457aa214420e5e92f18e508184b8a4a595c5071272c089d05c9022344eb6214254853caf94218eb88bf13abc85991d152aa86146389d264468a910252c978bf50424a2a8d91521b424a620bd1ec166959373062749290714744ca1a5e3028e863a82ce8408bd0da2825499d0fe35c4c4bf1962e80a31fd2b1661545e88d0949f454a198e6743694118235c6c94515e32ca591b1132cc4088b17a4ec2aa52cd92be5fcd886cac2604658bd1722bc9da562fc32d0f05521e4cca98bb3022bc9d96120e7d93f25e1669b93d1529085081884689217c478da44c5f8870ba4fcd88390b21d428c7107117259838a82494382a093208d2cd7109715451438893136264790971072340415748387f15e4cc899431260e4089b125a5e9450523e8550621645c8754842649293a144c5)
(br 85
(k 7 17 0x494689c628c478bf15f47c4c8509ee1ee4549f09babe458d91fc264b30bf0ea60824ca110720c608b32f444c9e89f15d41c9f8a298223c5994b1132fc23cd126c46c9787d93644c9b9071461d5210498e22ec508810d123e2e85d8fa1b45ec54cbd10e8a83d93a2a6898839c615e12620c5098e7b88a88a9f6344519075b428483a42548418548fa1542c8b914a1d42fc458e22623389d0714942f4a31322ccc5)
(br 79
(k 8 24 0xda4ca2a22c3e8c708b23e24c2687d1425484cabe3645749d0a12f432d410523044bc509251f6a18499521524e9825847186c92526c4cc8991f23c24a47d434ec4bd5f09da8a57d8507b9822a695892932aa8304509325e87b87baa63d8979132ba5ecaa8fb2be0f25e9961825188995341c28a6c87f1ee2ec285071264ec579852721ec5186d17a555510990932343c8a912d28c1e8491253642fc9d1412f43383dd531463d88391e25665a2a2289d88d1960b24e8b91425144087d0922f4d10a198232d21234838aaa76364a88e306091a4d860b0a11a92897106344968cb033a0e3e88b12528c8a87b0f22744e4ab9720c1114458d12c21ec5185d0fa5e8aa12f22654c438bd1540e31347128c288af04932c4781c49307147c5e8af17620c5f89b28a32ca911611e0e2658bd0a2284968931f42352107a142484d90249a24e8a88a31962e27d8d91161ec5e9211e4a5)
(br 73
(k 8 29 0x1ae13d31c5c87f57c4fc6b936272578549c627e43ca50bd2eca884794620e07f28ca534441cafa2a0a915e9588f1362ec5e9311c662843d1314638d1b063a0e2945d85e9ae236a291f48414b4e53b0f744d7b0af11f46c8389d27e1ee3385d91525c4c89b0b928a274d71021a2718c713f0aa0aa5556d3044e457af6a386b8c71825b48d96612111e62996344a88bd22625c8797107f32c5449d1b24c4368815949587110f2a42a8658b698e4ad450c746c2a4d70a525a5785148f2cc5943dccb28a51c6392b0aabd85c8af28c1b49c9074545ec0b2529712a4b6854a8a1d41d50709715e44c7d8a313a1d483aa24c83884ac710da19c3d88d0ea6b87d15e23ca884e9424845c887966628508b30bb15429e4ac4e8af25a1c56d31c8395b1525e4b093d3052f)
(k 9 23 0x578992823045190f102514238a154c8f8fb1061365f84e8f70b620ea193312f5c45d92d28e47c5f88331c2748b0f728625e7d82bc3e8a109e4b45284317e97a0e44c09d28d7147c4bd1b34447ce311313b09e7b95704f0feaf86720e2044599617a6b81159d18226c6b91326e4f43a9612aa41d21025d07282978bf09715e2fc8f94525a4ed2112f1449c8713140a363ca98ba3ec1762ea5631e8f89597e2a6ae939153136688a9ae64fc4fc83906153314e315f31c4e4908971761ae2386395e2fc41cd150c2ec5788f93a2849f85193231c284519c654c7d90f5ec4542bca51765149f8c7055304f734451868a8624a47881136154a28b29ee574314d70711cc2f52112d17a528a188f31c4ac4c97b18e46d1504f15e14c909962fc31c578c50bd2a45184d9a223c4acbf07132d131070e61f641cbb1364ac198bf1969f8478529ee2bc154cb1b21465084ca2a1322a46b0c51465e862a421366096697818caf17a15e9591f17e1cc2f48397623ec184594632c5444696617a6c8549c62362ec46cc70bb344718cb11b2cc31c6891e24a5f8a38549ee41c5f50c29497a421460e25992b10716446cbd11617e2cc990298ba288a10af32cc54ec87)))))
(br 85
(k 8 20 0xc52ecb72361fc4e46717e5e85d0e227e2a26c9072b426c990a9a4a4f8b589f0c51fd1f10722a254b689f13212a9f9252a44545f87b95235c4d91b1f64945d91f31c41ca30a2a7e608454518e341c5d8bf34454428c61041d372664f5613142dd4512f34e4dd1b0bf364718c148415e7b9511821822651f151182978d11461a29289293e8c84b88c88a92d47d0718e55c24a345071662644da5e20e7d85f94531438c38d515844ec2bd1f18ea38979253642a4c10c548503)
(br 91
(k 9 23 0x3dc455150fe2546094131d0710728cb98cb1ae2fc2050f1b2314af8c154c4088b12a2a48c9792aa65c54cbb21e2fcb7a6e1f61ee63a661f631c628d912632c6b8bf51452c7b9671f6314a095526e27c8a8bf2cc59c978629391424cc8a9372f4658bf46c31ca68284c71fce309e88b254254c128a504514d90b33145447199918e2a4a2a4a9f84a95134e684518bf1b2132254548c74542553d1431c64386ca4a2c25d85158527e9d81ad3b1452fc2647f27e38cf70f71264ec2b95e25a544265411424945798a2a2304515614bc5142086751527a584639421024a8af27e4dc035255612ec4f48d98228a6c81e54504a5d45fa4a0a11fc4c850a7e2bc9d89312a2fcc52825ea5610f1ee5aca3a8a27a9b9550584979ee958fb18e2545515546c2546ca6627626e4a93f38c4b43655f3040814f49528aa689e8f713d544bd1450839b24dd6f0560f4154971f66042e64dc974f454aea17a2de8d85087d1cc254e331521)
(k 9 32 0x18e2bc2bcf70c713b484bf0bf5cc4dd330bf2425448c97b20c484cb0730af3dc3f88b23626c5fa1e0f74bcfb13307f3451f0c535c4bc909b225e18e5d8af40c2fce312d21e2645986b9512cc4b9650954ac8c8fb29aa98b295e554a29832e620cf71431814dc4bd3d2823ed1518218a838518838e65d8264838bb2825451524a4089092b2fc2425999613741c579a21ee286a98c52364dcb98834fc2725987b1ee28d1f02652f15c1c473116464c28811474548f9b203520e58481056856a3e3f98e4650312b10243c9f86590715a5f85da3e1ee2fc4907346c3dcd90bb40c28d5309798a5787b98e9d85f91f16641c819531ee1fce321c3042049e9192061ee9da8a4e4838d105e84510240c4589535c35c5709e295530504d72964ed531a251c7d8a523e454a312b19671832c9d9025544a8a518a59865a3605ea7a4a83594a154bc91b035454718b317663831c62a365792628a2ec3eca2839132a8865a861761285da0e102bc883aaa134254a1a8e04d2052523e256205150bb29421c2b4f72c21e45f8950f72444084a9a227e09a5097624c254aa98223e9292131c114a28af97e4844acf72aa094578afa0e43c8f8a536428c8f93327e4e428c7109f91a5d8568fe5149589915149441d1913627650cb311f27e658c714325647d1538c9f))))))))
(br 130
(br 91
(br 139
(br 140
(k 8 24 0x3fa5623c448b30424743d9371764eca784e847965304308bb2c24f49098a0fe474a709334c474479c614e568ab88f1334c4b094f1722ec9f17312b14e608d30c738cbf91d15a2ec598c53dc53c5953111e2249b89ca7a2567485d98a0993dd6123a27c2a44f88938c2a49986d12a0c4528c5484cb12f0c552c9093727e4ac918d31162bc4f9ae3c8c125e65cc695f0e21743a8a29ae4fc505370a55c4b59231235345784dd4d1ee4ac719414744ac8e98a1aec18a58c52d64dc7ba4225e4ad331414f42c2528c52ecd9)
(br 137
(k 7 25 0xc51fc57a5631c5596916127a6c855d5f554a2859a9e2cac484ea7e23c4f4bb1471ec1d2a39314dc4fd4d0d2887594598a918e1b24f49d0d953cb593f29a5c4559374bc4f4ab94b17231c4695a157296b28a93060c54dd473129c86c8b298a918a79231654fc4fd3126e3123d9c628e4fc5d93e13e4bc65cab13a55c65d4d13732c51cd919731c23ce30d925ea2a6625e1669593d2664c4d3)
(br 149
(k 9 30 0x4e45d9151b24f4a088a1ee10822d232e41151b5940b66c95514a2b4438a905b22a21d6514e699371660fe08a112568a92ea0fe4c9a615d2cd9307f3143641149313c1acaf0b31a62bcd706b13d34da316114534cab8d703c3642ccf713a1087713615e528bb4bc31c6588b05b314cb97f26e4ec4f50f1413dc504d910f34c5992314e2957309e8578331263042fa8211c2549b14eaf9a528a65d3304514153c21d7b30e48c9e93326e2caa3822a7655ce309195f12e18c69a2a0e23a9412ca1a62d8d718234a1c4d917f25e57cb797629c204718b9182598bf95906c8e2afa661c64486c871898a46658c10e64bc6b97f0e31ee5986cb0a22a749332749f18f2e664cc49af0b63dc5389b141312bf83583f9a61e4d71b264c4597311221c27c9d1335542786613e4d8c506b3dc274a766c27469a1e1b2514a504f8665981a6275331fc398f71160e64f90f16625846d3355c2de3f95738c1c6cd8d353c1ee698e314a13ebaa760d31e46289d1123dc508771b255d2f15e2e657c61d9321e68c2758118a31e698c098e14e6c8e30791664b86b8c118a3647115e0fe32eb7a66498719761722a46389d14a22c5d88118231451d310813dc55cd915738d232345845997b2aa51cd195f09e14746c6752f1d231cd32ae5cc57d3717f2369986395e38d1d)
(k 9 22 0x4cc9796921e5848d9961114bc8e926266468978c62c229a979a611d25e6598115e4444a8ab0c62e49b13323a7186995f1c6a08af9820934bcd71891a61b2b98a71c657d4f0cb2664fc978b08e2444a084692f53c504c52cc166b991128260cb394727653c478632f657c698af22c63c314b99331ec538ad32e14e468558c52e432cd305c91a594d293f38c5ec5393b19634c9f0cb0da48428423ccb27a4545d8a72a443ce917ac48b9851d4f48c998d32d6608658999c6a0834ccb1ee64c47a5e21e3123a8c534a584338ad13e276979663121269796f1164f46997313e504539ae988559450be32cab8af13a2e49d88f2aa1449c90f3426248886bb1653d4b0d74cc6c8bd1334e4bd8509c6554909614749183992353c65cb327618a8785f11e32e272304afa6628ebd88da424ec454b326217b534e30e35c42244c8d92e2d691a26626626cc529a13a5d8d908d5ecac93d0761ac6b95e1594f4b791529e48c478e332c1cc318af0fe584c094f1ae5ed4114f4bd37))))
(br 144
(br 123
(k 8 27 0x53d3b09dac22c2a796f1664fd2b12b17e9188eae629ea68a7a320c14ac7d97f1665056712b554534e31314cc0ae13e998cbb5623c9f847a5e256b989598a2e6599b22e6578a917613e5e88c8f60bf48cad0fb57c2b45d9963425642eaa095d11e2564f87b614a294d15a4bcaf93133e5444ad474ec48c5bd3b28e57c2cd7343d430b915232d81119176474a790f196b5a565bc718b328623c565551332bc5d8ad2c24fcb88bd15967c3d93129a2b27d899936256c4899b0654450ca79512669783a8ad5ac2b49d92b32c4bc5c92b43d25)
(k 9 36 0x1ae1421ae1828e82b59d4bc53d912625e8608ee5d43a89498a0d733a4082c262b3a50d291455045bd912aa5648e8a1b0a5cc51cb0a7e6ca86a1a5229ca38951522ec368772be5fcc788112f17e27c36ac226c5693a1b25cc5c95e1291614752f4ed2b14307b286bb8919614bc5851d12e52c50caa9590538bf1722bd235843b8a1891ac235cd929eb78d9966505370d328e2ccb998e25ec18a18c112a23c5f8d59ae6dca794b15227caa8c75e418425ea1a521b2bc8a0ad25d4569830ee4c4cb1731ae2b44d9830ee27c659895444a56b13760451d4d06852b364534b90ba32c368a518a63cb9981166504638951522b5190bf2565341dccb28271828e9b8ae35c38c8d1a650cc48a1a5e4fcb4a4a18e50c6997923224aaa96926257c8e94d2525443d9412d624c9d8cb1b24bd3304f9410a3aea494ce8951665a450a5e4fc35cb794e13a4a4bb09f5f4252a398e27e57d3319738d2b2a288825eb798127e6c8a912f13f505333065e4a8897a3224a5688c8f60a94fce30d729c4fc2fd5f25e5e4a69514741d40f4bd0af50428d51142274504aa86091a2cc8e945364146a39614ec4cc7195a1b238ccb0b09b297a6e2562564bd4f2be2be998752464ecc196f2e65acbc9512aa94a3624660c19634d2918f31459a5e0f2ba827cb0a52504ba9264c49294d0c514f4bd1b0af25e9584bccb274554a196f12f53d3318f12f4cd6702c294a8653ca5996af85bca595929e574598592461d4c18d32669489315a59c62a762664eca6b025cc4acb394324a554284bb4445dca711b31c46ce33ec4dc46c4448d1614bd291765645651d1375544dd4311b5145554729a12f50d25123102498b992a04757c52d2914623ca297917a51c9f097a4a25caf89513e24c318a31763d8a293b34c51d83089137236234509b22864ec5998a29c9495f23aa88204a10a7305310aaa6e27c5694d23a57c989252a50f))
(br 149
(br 151
(k 9 26 0x1cc264b93049e91515e25c5d8cb0b915c5c51309f63c43865824cc112335c658bb12a4f86592e0be4386584d1823f86c95e0a29b2455232823b83a9364e889a3612643d611764c465a465f4438919ee1325c95f2262d29e84e8b927a8a84ea364a44b9022ca0e6948772621849c91b27a1b28a8f712e2945d88714251860860a52204568cb10e46c9e8da0d611527c948a550c308890ee28e9193d10e44c6587f2fc46cc508114a224608b927a21c498f734c1dc9295709711548ccb16f2bc44d111570ee2bc3590e2522d95f11134c4fc4b0d34ecc714f28a55ca58c12824ec6c92928e9b83ddd30cb204358a31311ee498c11294ec5788aa6e1ee5d94707f4f48e82bd4312628c24cd30bb48c4f53b23a1727b8c7942b29522463121b22ed430531fc5b0a3af63b88906b2043651318a57c16c16d4543c1fc579a6102326948891763142bcb087f3465c91363c2862d8228e62a46297e33a3151b16128c4542fc5791b126252699121544a48a95231c6b84c98a1e4888899d22228788a94215e608408658fe7b90e2c2474518919d24949e9414dcbd0514a0ac2c794b36650c50c5bcd92822a59d18e4fc4549d16f5742826c99729e4e53b0a52266284556126e53c5493928a504be98f2ba1b26991318a2c2d9835a762ba52cb09b324d291431614ecc596f23a3146c8a52264fc9c97d4f4284b08cea9e396e389338664c2f93d3dcb3)
(br 145
(k 8 23 0xb931c6c845a8e2b8d312a31431d310c53041fc4d8af21e29cf714218e32c7111503d3ddbb1614dc182d297a0be4fc8790e1b23dc0c9bb10e4dc528c117a1c4bf02c8ae5484a85490f1eeb29762b429c8884d8879726c85fa8e31c4447105b1fc43d1312932c5d863911176718608af98e7d8888d908e3a4658a717e4e51510f1dc364a327c0af3649f9110af24c8a91915d13252d452624e429e49aae4f83689d29c628bb0572542bd370731365f84a90e43cd708109f14a9485f15e29c2b835cbd28e26cb906ca8a4e4928c5262228b29160e25f88a8d91762fc9d14b0e2b789490e21e548951471454542ed290be6389f87338c0be9f87f15e4e44fda521e3ec364bf14e21cf70bb94f4a4cd97528a55c5dd1528e3a4608459b29b91a2de24a9f8bf14535c2fd370a2a6e3dcd909f38d1d)
(br 157
(k 7 21 0x2fc4fcc72ca7184fca2a523657312924c574a327a24a584b9a8e17e98816cc74445cc9fabe28e2fd931a650c8d13e594d98b31822ecac8a91d21144a94315f3422bc62943182584be8574f455d3709f142a28ce8bb12a51460a728789c91150455d1913717e8a84959d23a4549c85ea862342e53105b17a31c57853926474c115d17aa288e85393e1267d8a321e63c1154f13a5082bd1d21c584ae943504f7)
(br 187
(k 9 27 0xc51ee29c52cd928223abd850abe266a79570b343c4f4cb15e2f6888b39a61968a89ba8e1a6514a593713a3149f93d2e66b82cd3713e13e639c62e626ebf9ee4cc2f47f11d2946c8bb0a61764386c8fa2662786093329c284e32221662ecd74fc52c9f93e2e6ab89fa8e64c4fca589735ea18cb0458a917a409410e2304c987ba862826586c96651c55cd72225f85e8d934c5cc408469668788e94b2ca5048c88d9c651c51d731411652853316134c34cbda2218e5cc998bd55c4648a96f2ca444ab89f1a6af89982f473314bd9191b29f834cd943c3dc43d731c627ccb66c331730bd1cca599312e3642f4f715e32c1ccd70bf28c3dcd30771ee65d0f063ac238d3714f21e3dcb30ac9ee35c8e88b18251c4dd930af5cc5988c9a62325f8b2a82166888a5aae26e8788a89e9aeaf859a7e32e57c57d3723234c59a663462aec98f75ed9b0e327e18a3dc7312e2c2a18a09b218e388398c757c31c4f0e32bc0822bc4b9430ee14c38a3a5943e83332c1cc8b0d918e598504f727c0e67b86c9666089ea220a71ccaf89fa8665cd706b0af4dc6b97317e16d470af1ee69869a1ed98960a1a8e4fc4dcb336428d151121ae5d89b8af38c2ce7193d32c36438d3f5942ed0f04c9ae224d30bf18263c8c9431a627cb284f9b24453302fd650b621d430e617a304d596628640899b0228c6986c9c617a285390b08ae658514bd08aa08b093f4742f4fb3dc63)
(k 9 27 0x46c6b096948e668c9e91903344c6591115e1292669b8a611a538399133645d82664d87e65c3f9262c28a84e4c0ae629cb78730452f466d3712a454d7099a6e3183986c92924d890e631c5e881232644a08934ccb488717659494894a7a18ca59611ae8e85e8d713f4a46c9152824cd43094a7e13629c6ca662ec9f13729644ce18bb2822a4a18bd1a318ca31a60fe4dc18d4312646c63913266a789c92914e2525bccd8971764e8a917a27244c9f12946d0f16514e22629c8d12e27c27c539131b316cb989515255c508660b9444928a7252bd84fc3338c34c199ee17a4448d83598e296b98a92ae3a49f8961429b834cafa363a4aba3a0c10af31c279571ac2f96f08e27c2844f8890cc6c8a729e2fc9f86393f38c7ba662260cc5f89f1ee35cbd9361424ccbb0bd24a4448d91312a27c46cd32be518638304d2902b091d26617231ce90b998e4cca095f2745d54525211335cb9aae2ae718afa363dc9317f0e36cd4311524a28c2b871302444cd91d2960ee5f84528a46cc79130d90871ee5e89f1526989d2664fc444e3099abe9b8c6a38b3)))))
(br 107
(k 7 23 0x46c4a52318a15f4dcbb0bb4bc6c94114324646d450bb2be236b99471372525dca392f48c478ab57429c9d1a628c498b9a624548c87f26e314989390da4f45d86c95e3048a8b31425e84395a1423d88f146275130a71b21cc8a93e09e7d8bb8b588daee4dc3154112559c50d1d11224c4a43d2625e89f12964c44c2e50f1d2224b896715a27d39089a364c44e96f23aa38fb22c2264dc6293d1a62ccbd1263ec9884fd2329c8a89f11e27495)
(k 9 30 0x9e84398a28e4bc9d96749443d4f14e50c4f8338d91148a85590f2ec21c5450f2865048a9ee13e21c9d95709f53c1f9f62462ec53887a7a246978d928a24644ca89814a42048d9455c42a291ac207f2ecc109cb5aa18978672be5cd4114745418a5d9f69b87b89f137364538c522a5985bd370bb19726c4e93b2e64dcbf88989b2bcb7845af6a3826c478cb1335cd370fb53c97abe16f48c7311525e599891472e2204aa9112762a4989a609b51c8e8772464989992f4f41f64f9770f62748a94123a3145793d0fe246bd98911e718a694f464226979833365fcaa9731c648c6297b55c5c460899a4a2f44988f2ae1f66594f2322cc5d94522a7b824ccb9832de57d3913a4542cacb97b2be29e4988a9a6a38315372265d84445144f51c54971176504e315f0fc4dc8999723c4bc4bd8324a25ebd93e0fb48c6592f3dc4bc6596b2aa1cc719413125ec5d98b16655cbb9732be3dd7f1132ca27c7ba32ae98e9c98a9988b12a29cb78bb1572a47493b2862765f89305dc8d23a9c8ad2f428a5e94b2ba4a45d9b260c2ec8e8931c62746c8e92aa4ed5108d23aa38bba7a17624c59a2206c90e5f8cbb1e694a693d13a1d4bf8a129e4445d85493d29d6513915a29c5d8e92863649d8bd62438c448931d2364a685b1764f88d89293e978978e318e8c9310919c6314b888b266554548ad2a225e262a397628e4bcc112f11c38c5c93e1c65f89e8e36243155f16617a6c94b1234dd1304598a2264988e9293642cca709295153c898a1aca4f86292a23a4f4bb14f2522cc9d8bb2a429c44cbd51c13a59a6e8785d89b98a4446394f145464c497b2ee2cc51d6b16b38ca593b23a4a5410948bf0bd29c478ab21e928952622cc4bd7f2665042cca912624a5ac9ea9e25e8c8c712318e2a4e33dd3f)))))
(br 94
(br 67
(k 9 32 0x918628d32523f8d912e31499246152748308d91952f0e60e64585fa7e2042a4a709924c19c9b0d914e888364bf2cc25e6c93e1b208b184e91022a44895626e5d818c57a2a2a42a4a72b44bc56a422841d25042fc9926e454c50991524d874a7a40c24513059284408498a14a49088aa2227c59c9192513e4443a4772d60ec9b8672421e4489760a94fcfb1151425698e0a1454748bb24655ca894311622453996176224548ad14234c6589b14e6082448891a32c4d8a122a0f6264c50d62b427cb303390326c2064d89e5bc598ab18a5d827c8b0e62865d94e182544898ab15a3ec819262461423d891252304a991113e4942b56f31e2862ec569474fc9e8a38bb4ac5f8672fe12e3a4608ad46c5dccb16624c7f07f156364599a66b81dc9311a48c8186b33a14e304a10c72a43e86b9321267484bc8d36424c6b98a2cc14a4c9a617635c5989b1d21ae62a26113314699968b84f4d9182518409370b31366c89328a11229cad0ce15a25e1b491936284c107f2645484c98a51c494908c114244c9192f12651828ca71b22cc5d897a7a5783993e1b226e5397e0d929c8b92b0a75bc45c62a7a56caf862a5e286a3859a2618c2bca30af24c2cc9746c28c264d734c12f3049b0992cc51853942166698a90a33152943c28c13c8b90f1b2598bb1561ac5388793625e5495f0699323f8979ae22420843c9909b0ee3ec4998e1ec2a8a91222aca104b4840ec3b8b314e2ac9f087932244af09114625c558bb0f2156468c71812a413250a72194ad0639425bc518ab13e2bc50c9796628639863abe0f4286148951124f40a93b2ec538a59532464ed9b04909f26d5709b2569c8a19521662ac2584d94348d250d716618cd33041024f43f9a650c9b93b0965645089332cf7)
(br 155
(k 9 35 0xf703e95e5441f8b935c5095914a22c454c70d6176658b31211224b8a704f12c32cbf1172be8d8978af1665eca195117631c5f9d20469ee5f94627e31c5f9332b42a251857a86304988a11f622e6b84d98e3a4568978c70fe5d89718a1ac53a8e08b18c6292f12e17e518b34ec4541166397f09198eaf8a129c898914e49896b29e2629994b2b228e748b0a7a246528b0af655c4c45328218c8995e18a92857aa22364b943276026a465447494e3145291315d50c48d6f0ae2929986b11230290889ad618c9e97e24629ca318215d48c9c949286504f70c11232a214e6b8c52bcb694312e14e748a3276a986293332c31c2765f9ee25c8b87922612e6b85f8c64f4658a313c2649c931152504509710d73046592123a94845c304af1463dc3ba4631c3dd3b2ec40c32cc512e2465d88195744c264a30c51135acd193b0d650cbf09e98a18aa88a129422a6390218a44d172520ad2bc3f8bb14632cf74bc7b0978691827b8d720644c2b8a70d72245451b25212e1fcbb1b218e6286288dada8b83dcc12a45b490951122494948d91ee2ec9895e0971845991315a2ec6385d94e25452959062284b89311022266b8c10972a4e90590ce544488532262847d8bb15325ca32ac4ecb789724a55ccb96b28e4bc4bcf712f50c29cbf07b1fc4bca318a56c949131b22cd0f)
(br 89
(k 6 21 0x8d1822e474897ace32c43c398525433dc50cb927c3dd6b0f734c1264994b26d2f2fe1fcb586719634ca19152ee40c8d9ae1ee1ee5695609743d3b09329c43c6598a04f8a514e26d2b2649e84898a3a465a2e21e3dcbf)
(br 144
(k 8 27 0xcb31c2b87712e9784ba1e2b430a565ac19694a4613ea19031292bc5f848d2b286538c68f62569995112f4942049488d0fa2e4a489727e2fc5450f36431cc51290a114e9590328c1161462fd4327c3081e926176298318ee06b50c4b12f1f427ca7069982604b99ae314af951089126a4897ab625ea78518ae32cb587b3dc43c97a361ee5584d81ae1dc293dc224bb12a364224af07714c459821aea88699412a2568508a91b24a4928559ae4b85587746c27c7b92b27e2ec55a661ee2a4319961ee63835c7b3144fc2a4c11965382ac9f28cfb1473424cd17)
(br 45
(k 9 29 0x53865aa2204958c11325d4205970d744435d6112f256a785d86c89f14ea89d20f63a4889235241ae888f73ec23a444558a393f48cd70c11d2638948d729c14e639524cc40cbf06ba5e44ca392343c35ccb11d25232cf709b09b4447491d1528b840d2f2526f49991d12944d6b5b42fc948a11f659c4a4f71ae2045c8c749413e4a4a7a4651c5c9150d60fa539531112bc1cc5c8bb3dc2e499040a463dccb08794e9d89497ea188b8e93146ba527b93129240cb3894b0665c8e82bcc11322ed6522a1dc176a2aa2132628811961ae558a90c51ee63a462fc99826c6393e1ae3f94916d2bc5754318a26448c50cc11327b8748c5132549330bb43c3a4a197ea398902bd2b35c43cf70d65fcb78bf2b64ccd30bb21e3dc5c8ad26613e948a90fe1264b85c95e246638569a60b92bc639322fc2265d8f72ac4a4cb12b13e444a1a2a2ce2fc7b0c72521ee878bf1221326c8bb1d235c55aba18e81a5e25613e638638f644c1fc810c11244f4ab1334fc304af0931b274869a1e0ca62a2e17e17e6990f0f629c29cc710f314315171569db7605d8a711356c7494b23a4eca79524ac6cb1235c32ca8a1e1d2918639f63dc44d1712944411d2352f2d655c4bd3317e1529489909f32c28254a9e266a4887a221d26c83a47f5444bcf70f717235c638cb3ec24c4a4bb0c225c4a4af14e544888399b22ac4c47d8a895748ce90892644bccb1134cc5f85594745c304f726d6d048c991d2a89531022e463a4a2622844892b2da43ca89291f63dc6b92517e32cc50d709792935c6586727c3593b0ee25257857a2e2fc5585334d8f)
(k 8 26 0x5ca463dc8893e4543c86115a18227cbb1d222a508af1521b25ca5646c455131560f71364f83095e1b48a83095232c699f60d327c365110c246c97065a261a63f98e2a23644b93b0f72ac998a92e211a6086b22292834c7b93e454898469761e4a88b91461722ac639d2184570348c2628584571b23042ace945c19662a6206729e1f48a95e22eb38c11461cc558a10ee1324e4f71961425450f12b22e698658bb0ee2266098e03f27c4a4af1152845c8ab15a6b92609328424d170aa3a45c8ab15a0f45783f88b15625c7b9430e62b44bcbb2a21e451850a1e1324a4af1510412bc55a460f624cb91842e45190f1562ecd90cb12e5484986397648c5c9251463a4568f71b24f8b08879d2b8894849942124558d90d211a5d8398aa164658ad0d9254c10258f62b45c8a913e2acbf0a10e62b49991514621e2b4454d72bc4a48a8bb31c4a4bf0d913d31d171330d94a4b9445a5))))))
(br 82
(br 99
(k 9 33 0x2842788f0fe1f448aba0243891d01a4c98a14229c124c54f44bc251a56d41264891127a584d30f20e4284a687715a2683f8d30a1264248ad0f20f42a8ea13257c5d90208b9222c913246494a691d0721343c9110fe234b0862942ba862af209a1541c94104a0f4c48d30c23149b0ae8b24ac23ca118a9481c55d0a2094698c52821641e83a12257c8e9250996f4310c510257d7106151404d2449da724745d87112a204568af1961e4d89813420c2b089f2e25e51902823b8710fa22c9281d3144093218c3f88d17626c9d04095a46c478719a60f62d8770e324c2ed1905917661430961274164c51750c4b909da3224c5797123a4a4aa9110ad4ac46d3724a13e65a4206155426432c55c49a262ba8c8af206a09b1040c59312a0b4210e7d8510910c49297927a9c823c7b9224a57109487ac08505192e24a51d10210e6048d99124a26c24c579969581f8af17e4e87192927c184409712ec2eca691b484a9)
(k 9 32 0x9509f15e69877146a988913a2e427c5391d24c29c570c65acaf8ad12e10e7186c9761a665857a468787b0d30f621c4994515a54427c27caf1662e52f26646521057a4212f2bd2b1725484a4314cb43c5c93355c2a44f8909261543191128a2b45c8e34fc46c28d0f15aa385495340c2a4ab12121e2ec3150315a57427a51cad89b2323652f4ac559331c64fc5c8a74dc27a6989915a2be1768c88b23621c5693d14e14e6986989709d2bcd904f9767188c91e6582a4d32e42e54713913d32c4f52f13d3a44b853a3a2ea2c851d712a42ba9ea9e2724c8bd845abea08748459968984985d92e2bd191373629098a8b85188b8992cc2a64391734c34c931211ec5d88b8bb1660af4ac4d88b12f2ec871174e445c7507743c338c494e0ea4785992665845c990bb28cab0c508b1b255a7e16634c9f0d31422cca98bb27e27c4895a7b82042a47d2ec4885d8888999d23e83e9522bc9d1472064cc6103a4bb40d3d0871fc13e9f9c61964bc8192a0a92069193211e264c508713d3a4a70911c6184ad08726638c9e89798a5989f82c98a274314bb25227e8e8a895a2765385d95e132a38a8a2246cab13f32e1469d8cb3dc3d8518918a313e6589506913b494a39522768d8a70712bc0c24cca0a765685452f40c4a511484bf))
(br 139
(k 8 22 0x53a2a29c7f16b5b49996f31c4f4498c1464304f70a49ee4544393712e65d2f0f71dc3dcb904ea621ee8c93e0f753c5386334c4444549f35c2365389511229e508b909b34c6b89e29e454698d72bc15e99a26222718508b313f15e4bca289f2924846091b2e44a89d3640a7464c11192cca49372262bc4d89722a38c469712da35c8f11915a3043184713929c3e85ca222a4719760ee1330e940d370843651d10e3dc5388ea7e27e1fd5b0c10672ae6384744c4e48d96638c46cd70818c112a578992822ccac8e92fe4846c897152478608772ecc5)
(k 9 35 0x4f44d88f05917617d150fe6a49d91918a4f4b588b24a22a439592ca8188a9034744fd472222c253d210a94a4bf09915a21c2a52338cad8bb9372cc152609f61d24b82725053f0ce204b89112fc9087515a2428c989126454a98b912e8d82468c97e4a4599152b63ec9f015eb6a8e2045c95b4bcc49192b248cc295d22231240d571895ac4455312e2cd1309f9290f64652313f46ca394e2de3a49c8931234ec29c13351cc546c9189d1264c53f06297e53d5713f2442de62849a7e5044ea2627681862ae228e9089cb122da4f8b59132ec18262890a522ec7b0a71765681f692a7ebd899923464474319450ad2ec9c87dade284ab8314e929a4e4b795b26490831a36236b68b6a5224260891a7e34a454bd9472524e56b16b28e236b6a269b84cc9f1152664d96f16644c9091b27662511093113314bf89dad61a34756d2424445684893a27c5fd890c54a44541d8b7921315470a92324ecad8a115a5d82ecbf26e14c8c89327e5bc9495b136bda5e6389096504c9231234dd0313f20448d1104fc912744a8992522066296f2b6978af09936656491a2651c315212365f8a112e54d510234489765f95112a46c8995b1c63ec4d8a713a4745089911613a598b929e55c3a8ab871a064f84faa625c2ed4736446c23663a5e44cd313d15a4fc4649d0932e4a888f17e2244a5210d30d3242464b33643648a8a727c2748a9f6094b464c8b91a624c898891b228cc50ad1d25d9ae18a2a45f89faa65449884f84eac2504a88910d311256a922e449827eab8bf31c478bb13e608a492f1723145f929182598254992bc24a14e609150034e4c71522e45d89f91e1ec4fcad09924c598812a25086089793e2343d8c511635c4a92336431427e5498226e4788112a27c698ad2a29d86294625e1f66c88cac21a6568d70952ec6386098a2fcc086b94d13e5786097b18a34c2ccd90d335cb898912f3ed25484f7)))))
(br 94
(br 136
(br 138
(k 9 30 0x25c3c8fb0d929cb717e0d64d87b06393e5081f4b72542e88b9a20f64884a86b0721e4308949b224c4893209531c6894922e5784f9560931ae959472e22fc5594914740d5109114b284cb0b712a0c22544688a364a491b29618e9e8228e63444885b9072045c82bcb925e1cc40c4a9ae1fc35c810b946cba8f20b60ee5783223632ca312f16e27c9191b2fc5582d84c8ab1429789e972a88284b70a1172af85915629c57caf05b35ca4a2ed28aca3e1421a6252a393925a504a79330d345c8d9030d748d2f2924c47d89894657c8f86998e2ac2625b88d11f54495035aa634caf8811f62ac47d1752c57c8f91b0c748c408911560454acb72fc5648381fc6c96e2ec5588129e56c8f8732460e665a5e2bc284c70ba8ab4bd511ae2761323f8632fc564910631ae47ca992a178838d729d8f0b72862566b92515606b96e1ec18e358971fca112b1e49286b922978178ee28c4184f4244c74bccb0d929c45c9f0d90794bcbf12f2bc1568b9a21361ae3f8a107f5ec4f93919616e5f85095611a488af41c1224f9f611b142638d110624c3c85d19628c2acd947c1714a561153164d48c72365240494a43c87322e2543e8a71fc8d94220eb58fb07947c9921c4aca5a624f4a08dfafe126a989b2d662cc1a5e2acb9895a9e56c5f85b9ae2ec45ca70978cb9671fc4c94f16a5cc5d8a717e95aa222e36e95b4a12f26255ca78bf65c4ca6617ea48a994f49446c5195e1a62b69491d12653c41973176bd8a8a0612b4bc3198b30654c5391b2aea18fb08747cb3)
(br 108
(k 9 29 0xe60fe4f9132762fc8391727e47c2bc5b93329a29c2b6a9a2e2fc2e51f20e2ba40c4ba8e0e69eaea0c646ca690711ab08538ba90f26c8b87b28634c468b72822e4811315f45745345c8b75d45d4810ca5645d53d1755842fc5531ab7848c1ec16640a5eb0883a7645c9525a27d9511f47426c0f6298951663a46088113e22c7d93d0ca34453aea2fc5b91d2ac22627c5f93b27e41c8f9172b2c288da7a229291a55444995b2665bc4193f25246c878af4ac21d1323e1a2a682bd0f4f444c551f622e27a5b8af1f647ca7095b4a46c8e93f27a2ac4f8b926c1d4408b9129172bd89f2825bc2dd530ca47507083aba2ac4f9a610254453c8f93328e50da521e2bac89a931ade84f45d9872dc4f86515e56c2dcb915634d2d12d12a40cb39572d25c4a095b31613d2dd2b12924c4ac9f1434ec45c9fac20875756f12b54450d3324629a8d88d8734744a44fa3e16e55b0a25647ca991b2664749693d1062362cc5ba2e29c7d85ca0e16e4d9035d4a509690f2de47c989511cc29c5f88327e52c818971363453d0fb0c626c9e94712e2bc6893f20e47d4d03e8b310652ca39435849f92b12e0f4b89510ea6a44d8d1262305290a52ac4fc4bcb71474b48e91f21e4096a1ae1fc458a50d655c545290ee0fa4084f8b32e4518948568fe5f86bac22ea5383f9531724b4ba95e16625e6b94710225c204bf0bf2e44bcaf26c21c4fa0e4ec4a451cb38d727e53c5452354c4bc6ba861d24b86b8d625651829d0f2cc1f53b1234cc8984085b2968383c95a1022d42285115a1e4bf04594a1d43c8250810f4969725b848898a262cc35cfb23a40c5295617250c5591d1a28f85b8558b921e264a5a5e47c2acaf0912fc1aeaea522522a63992b2d41ed0709b1565351d34d25)
(br 93
(k 8 20 0x1364944389f1a225c5794722ea999512513625c4394727a0ea4a96e16e2b850c2b8a516a51c3baa628c8f8af12e41c2a9229e8911ae2a2b087925a27a508570f621c951542dcb505b89e5586b87225a154750b726c22e9e9a247c2842dcb56345849798d07247ce92041d47493927e2d410ea184a9263a455a7a142b684a84993650d3304f50712344c4bccb2847d84093621cb704d96e4f8af89147cc70a10c7244558812a21248d02c86b0fe1f41ec1ec614945180b252b4a3c8534812d4418614b74b4a112f16e1e45294d27a485430251a24696d4a41ae3a97d08a41c41d2904a45c9991f0488ea1e85532e624b699531a57cc1)
(k 9 26 0x1a514a0aa6982a2928b318f3124f4598792e49c8fe10e2a815443a7ac68c48452f645ccc92f23a25cafb4a23a27c9f8b3332c284bc495232d24e422d5f1fcc70ab1a64bd1b2da11a57c2cca51564aa3e1a63192d069a0e304558cb1663a44c82344b95646c1a25c98f16621c35d1b1fc8e80fe254698731d24988b284578ab35a1968989931d1f04cc9315e698bf10e126a888f93e23e57d1d05620e3197b29423e0af544699723f86d1820fe254608e91ac24c8d0c62646525a25e2cd255d453cb9aa257cc895b2c261427d432624acbe88fa7a35c9c8fe18cc692d1a5154b6a5213e4f45792f2d409131c7508a474599511ae3a4688651022646085792a21c69465c94a9a3a4438772a25a90f2ba4d803aa9a9c94b12e2cd750e64fc94a660a14cc9796123a4f4b392b1362544396a3a44c899aa2574b71a511a4a425e31d252be2548d9411476542354d14348c9d852a2e22ec28afa3a24a5582452f12645c559a611ab6a3e18c6949b1a52dc34d2d1841ec1369e92a494a183f8ab21c5446393e15f1d4a189547409a1e57504ba8e41c9d8ab27a92b421171fd8d05592a9688b95f47c35ca1a5218e24645c928fe18e4f95112621c45caf294598518ba972185254c106d4a41fd330c127c574a50c25b85b86092923e344a88a121c5996a27e16e31ca50e91a265ca19952921164398507f2842d8c29820f654d514f465d7d04a936b686886b97256c509334b41ec6096a0ea27e5b84d14a12e748950a5184b685aaa247d1d15409f16c558b74942a95f2da25427d1d0b94e44a487234a7))))
(br 142
(br 91
(br 96
(k 8 23 0x27c24c28a9e9292c20ac1a843aca0e69294e0e62a69f90f3dc1261cc4f0f40e64688a12913c8b1292bc4a4a18949f629c9591b2665acb55bcd28949610f70aa8b853a6e3a45150d09fb2e9284498e112a18594f71153909ca7e1eeb28812665ac9513d0730ea1d240ade1eed288d16f16a44820a526c8a69429f87b27a28c878949264cc978af13e09314c4d91a0a42ca7b88a2522ac9990d26e534b502c86a1025a93213713cb78ab0da4b4ba8948fe16aa28b2b420569984c95e1cc7d0928fa1025a83fa8a27c53896a7e4a4469b21214a4218930e621e53843a4619c4f9330fe3dc8916527a2249b8a72554b01044d1145093d1122041cc750a284a1569e8a31421cc408d287a5952504bd251f496890912948878730fe0e65089f1462ac285290ea2a9760f70f74a49e8772361cc6b89f94e92881126284a9)
(br 80
(k 9 33 0x9320e25641c8722e4cc0f445159434c78968e94dc1769ea9a12b3dd510812a459937564ba93d2ce0ec9282498a1cc31449947272638e929a06b33a5acb389512e8a8c512653517166166658949ae20e538959762964aca68b32fea18af874a4a22a6994d286998af90d22a9185cd2b0b632c598a5a6645cf71252de35ca993917628c21d0728631c91b2213729a45c9187731d3f1152a432ca195327ea88fe12a5d4ac8b093d2949190d2a2114448ba8ea28a62a423ec15341c1e4c71247b87515922e9c8ad1320f731d2512b2863988a92a35c134e927c254598e924a28c4d8fb1ee0fe8395618e4f44fd212ea5bc8a8a931234ca88a71912d4132839468d8628afa7a55ca394d31620e32d6127e4cc5995129620e928a98a31154a4639a91156442287514a2d4928a927e2a628c69957126a593d0c7314908398d33dc2a6b4976958948b293b57d431612f654c9993929a4fcb385d8e950c6ba4605e35cab1434b42ec4ac5d8b489e4085d87605eb393329627c205210c22a4628519567d84c85bd2b584c493929a4849998b2be8d84a428a6994b2ae8a9472864856124a6941fd754dd2f1470e650c16c308909371cc2953d28e112748952ec1cca92362a216a9293d28c4f850ccd8a32be5d91b18c5bc90890a1a918b31a60cb1cc6b8b345c102a993f2421cc919ee24d0f)
(br 144
(k 7 26 0x308ad2243492a5343a4d9266084d2841cf71913647d93d04a06c83a254e915408e254348812b4c494d184a501fcbb07a52c4f89327e1549565434a7486a114208449512d2434a693d0c23a86ca52674ac92310e2bc6c93d1261dc890fa684b88a512a0d4a89b108a16c2a875282628579331b414e254e91120d625cb08890fa4ccda87f12a0c42fcf70224346394a11a365951454a43a43a5453143647510f20479069147514a9)
(k 9 25 0x2d416a4c9b2314ba8a9a2a4f41ee25e398b34acaf8fb224a59671ee35c599712662861ae286948afa6e3f89b95e2cd2b09b1122b4b994b29a9188a8c73ec1b4a35840fe4c8c8a5e4a4538a346c25650c8912b1463f94b50426e9c9a52a208456a7a18a2bc4c84524a254e90b490e1fc748d308a16cd294d1665584ad4522a6c81cd2529a2ac348d926e4bca193d1d241d3f1841cc0fea298e18e2782ba360ae8a8a70af4fc948d91e44949f93d43c0a71ac6b8c22cc0fe9e9b22826282ec611b227c83ace5d4ac832c613dc2650d12a0b0a66308953a43c83145c454514528cba6e928a325e4f45184a8a8931ee41c2d94d09c9763e88b88935c5144512532d611613a4878c20c45f83994e2529f8b521a5480852922a4c9332861ee92a5e0fc9e8b094e1d4254528550ea4f4928fe092d2817a1a43c0c86b8928bf18b286978934ac2de97a4616a7d85a8bf0d748c4f14311554d0707d85e7b854d2f45c5a475092aa28781e8751712d50d2242945d8ad06a1d42ca8228a252ac93d089544869b128224cc48f74fc1fc87895a5e2fcc485522a0d4a09711326c8494979321d44d94327a4fc1dcd95343dc2c8d90ea4545b0792c20ea4b96624a1e9290724544993d14e5a8bf0ce14e6b8ad0a517e35c8683927e5c43492a16ca687d08b26c3a854a1e14aa0835166164290f704dd451eeb08fe266c08529b25340e66ca2e4b42665d98e25a5155309b94a0fea292d27a9f8a28c09b127a9f8350fc295410971465f89ea1e18e694369592a6515253a481))))
(br 73
(br 105
(k 8 27 0x12319c35c25e9c8b532c1fc838912640d67b98220e518830ee27a8790e1ae5798b0578d721e4393b1961ec609f62b44f91f0b2894a3e6049d8fb15e32e6897b4f4ce88bae6584ad92d28a23eb888f8b552435cd95343dc364c12961ac5787925629a8391b1468690e0bc878971965aca59391161162b81f087a0e279232664ecaf8770f70ce1e45193e3448b84f92325625c8b9072de868658fe12a578a995b31c1944bd2b2923444a8978f2246518ad47c28c97a36c783d8a512f5149e8611522bc8783092a31521)
(k 9 30 0x514c7176508911a25944a8731322b457841956af883a5646c5198f0c721e48c9089f12328ccb0b613e4a4b98d90c24f4688870e6544518a8a565b41e4750952bc11cad15622841cd11b235c658ca07d106584b38732361ec6397315e4ad5f1325285d8cb1dc3645ccab2cc2842ac50863a8a2ecc112e1125784a8754843051b0af1ec43ca717515e0429e8812b415448881236254b2aa20912bca30c115f594e90c128a5991a2d411c358830ee29c6b89f15e5ec39949056aa28f8c70ab2a28d8fb1962651505d9ae1b25789c94e1cc558b298e25e9491507f0da31c538d116a438869f60f7266b391558451c4847527e9581987f16a2bc6390325618e838cb1561d4688689229e84c84c95e25e8d8cb156a8828e9e8d705e2445d921292af8839ee052558fb21a3a44090f0ee5083388b8e620e638772a64ac3d8ad0b62cc3293e10d2bc978878c12ec35cab13e1fc6390315b45c1fc51421cc7252979174ac2ac878d715e434b30b30d73a56b08729c4bc538f625e4549597332d7b0910950b5102584a490d5941488912f3dc6c9293042d47b15621e328878652c231c948ce0f63a82d49912a2cc9089f1562ec9eaa22ca2424bc7727a658ad09c8c27483a8552856d26c0f205e2852f1eec781649921c5585a96128c114650320872043295a2a61945aa9a129305210870ad484a68c14f45950d0638d7266a291f12e21c7b8a715e5b4ba9d2063b824a44489f2566ac7d92127a6584495e3a4438909462aca51152720f6838e9122284558c114a4cc5b2a4284244a3048a72658488f6122a8843a8214618841032122122c7879264264638910aa2882453916c264b31453a42a43a4794840e6514e9364c5))
(br 145
(br 67
(k 8 25 0x7b9362ec22cc52723044198e2c2328628d71f655c9da8615259ca193e1823986baa2132698409462a231ccb0f71474fcb794e2bc4acbf08143c3ecab0a53643a428e74981524b78a319634ca88af46c46ca28408d10e62346296f0d718a5d93b29c5146b9712fc2fd611562bc51cc7147161204518ab1b25ccf749415a6387b1ae614b994914e2ac9c91b1968a84bc1d3465149097319634c5f86b9b255c2bca705f8a759d6f12f4ac455972da11a26c3f83f1f61d4458a70c52bc585252760fe69897a2a7b8d10b59ee9fa6e1521842b4730ea29c184bb1b222a2a835cc714e3f8264c714e2bcc50c532c518518a92ac2b44acc157c5146516d1422ac7483fabe1542849919628c810d3ada5150306c87b514659672da28d511373451f)
(k 9 27 0x2661366c9ae43435d371475bc4590f2a2264698bf0869325785f94625e2ecb796711a18e278a321e1fc28cd30c722c304af3dc26c698409462bc41a2a1ae7da4226c3fa6e7b8c124a514468670c224a3b84da5e14e5d88309518a2343b89b17e6b892a0623e8789bade34443c74aa630a1fc908e91a626c4dd2f11f24261441a86125224bf0ad1d41fc8f92528267cc511f12a35c418a70ea1851531c5bc539f62922c224a569210ea6395116d304b98d1176314518d92bc0b6538a191f2bc6b853a6e15e9988f9a624a2ecc70bf3150d1ec3149b863a3e43c9093f22a0ee5f8fb1466583f8259ee1d44488307329ca38fb15e2ec2727b8449d2244c703a98e28ab283a9b24ccc10d311a2fc7da3e0d3514364c128e3b83c8950ea31c8a9390ca2a8cf99628c1b2749510ee3ec9991f2da0ee3ecc11462bc484d71a617e2a8609968693e0629152fca98f636429d0f1154bc2825f8a73a47d8cb089121314a09150ea254b29532ae18a9798e2dea693f46c3443dc5189112a3a4688d953447cd30a126c21aa69f62fc4491518a1d2315211151eeb08698b62425383b92513635c8d8da95a23ed08bf09b364061124549d26283b87f34c2b4a4a2a18a2426095e1a62fca34dcab))
(br 82
(k 9 27 0xaf1ee9785793b1a6838978ee43c4ec3b97620c4eccb0c516731c69a3e2420a45a87b902114bf12f1a61fc4186723647c8694223e21e6c9a212141c41cc723e5446ca061664a8b31d222454a6e1465d8308fa514195290920a918c81090a0e544a087b15a46c9f9531324d8978e61762449707b8fb2721ac909070911ec3991b0ce9793b1060ca4acaf34c0e6204d328441c9599613219c3d8771963ecc707f1225f8184c525e31d1f0a297625e63a060b34a48f8ad1366890e18a2fca98e918e224568511023444d94e10d1032a620c2aa0e092658b3284538748a2136688b50e93643dcd30cb1b2488748910e65189c9652523a4a927c2ec3b89726e2066286594e10657862a3623e4f818e26d0321a22cc98a72e654d5f18a838579d232e484b30509361364b90d1062cc484af1ee1ee658d115a1962763d8c71668f90f0ad27cd303dace32c4dd3b1a643cba8e923e54a2e18a1025193f0912fc1a8751a22842a8491b210641c7f0c529c314418ce0f654c9b0519524fc5386708b1fc4d925142748338af9211f63da6604714614262a0e698314a3544598166244f718e3f8e910641c31c9b14e2fc7d8892b4ab)
(br 64
(k 9 30 0x11f15a8192b23e3ec878832e64cc5197654421cf706334c4584bc7f1ee28cbf03195a9d86992f1dc25e22a5691f116a18771064cc699ae19620628c2a90d1ee4ac8f8771065bc9993b2ec254d31324b828c8712c1969784a98e1b49287520620c9993f23e22c9d8929462eca10518cb0e64ccbb23e264698831ae22c638892762fc5711527e3045190f1b217e698bb23e3dcb508912a244b693311643c6c93b0d72d405521ce91825d88a9a625e43ca31513dcafaa60a89ee5644d96709b43c908d14bc8193f28647c364bf3425981fc608a307f2ec5a8c751ca705095a0425a8a31323a4454bb12f43c6087b8654949f8508fe484a90c70e92064d82b5032ec3a48309b4cc21c4a9a60d31943d8bb2a425c6c87517629cb50978f722a2b4d321e47cb345c2b42481ad1727647c3c8f74540c94d0aa28cb28568a3304154e90a1a6e928b32342843a53f0ea1fc698af855304564a315f2fc2a53b16d1364eccb9890ce57c4184aa3e242818d311f28c22cbf51c5ec83a4a28e4dc748a91a62cca692546c28d510a8a7e47c698631121cc194bb2b41ee2ed4515f1d4a888d07f2fc26d250bb2a413643a2a2d42fc1792a0fe698a35acab)
(br 163
(br 37
(k 8 23 0x1764f88905b29c8a827d333dc9e8a88c71fc1524f94613e35c6384f9ee5349ea5246c2bcc514512263c6391b2e64fc468c52fc31c95a420a69b84f94d34c3b25219c3184f27e3042d446da92bc2fc431ee1fc249370d486b2bd5303094e2fc7b8c528a3ec2191624218c3293e18a26ea998e152194284c71b23dc4f9211826982b5432ec28a5da0610f184488c123e344568a12065190e0871a68f8a70d741c46d671760c747d032561a6b98b69a5256a983ca1a29a998438974dc7b8629d28ba2a4a49286323664c638a71ae2b49f883aa648428cc51ee1469b86712134c19d171374cc47d030e93ec47c7b8fb544ab)
(k 9 24 0x282284609211ec7b95b03da2e35d070c63ec959251453a40c13647b0ea314508632a263c909410a686894a5e1ee2768394617e4bc95a6614216c4ed4d2425649494150c15e3f92b10326c20cd90ce1a256881a66256698495332567b8689f61b27487497621a286879462528a93e2924cc9086392b50c4848314914c2ecc10c73a469490a36252519730c740c3f0611222845d8419251d26385d93e12531cd31a21a631d451455cc29c308c71422484c91b2d43648aa0618e6088d94614635cf721c4bc28c9090e242638699ae4ec8f89797e1a6524b515924268869a560f6869334dc2ec20d1f08340c45d2924254421cc512e31c4a4fb10726c47cd911f29c2fe519ee1a66b86c97e2422bc5f91f18e35c7ba7e1b23044892529a3ec8ba3622e2d890a660fe5bc998bf4dcab2545a93d0f2364548e90a2594a4865146454628b0a4a46c4847d84921e4a48d8c527aa28238c2146304569a22c248890aa24ecc70c159c3a90f17e2ecb985d92118e248c512134c1d8670ca2c2514928831612a461097143304d12a2062a869491f28c345030c72b43048d95124487060860a722a668851ace45c345490a35a4870a217e28c298d1136488a48d91a24ed1b0872ea515212669b8608950c2244305210ea4941455115246c6285343439))
(k 9 24 0x7b9070d72522cc519150e64cca98f712547c9f1074dc3a8c504b93e6389f91f1ee3f88f8ad1d24dc5ccbf1ae4944cc8f95218a3389b9460c141d031661ee21a8faa25584351f18e3449093328a41c818d72a62be3f8f613e698a9851a864dc7491f18a4950f08398a17e6c9151464cc87a360f620683894a3e0f29b88f9a2152609210832966986996627e6588f9ee1ee47d0d0c516674a2e2c254c5f8b314645492847d5f20628c909930a34dca99251214cca89562426585591f34c3052b11f2ca4948aa8623e4b447d3324a3d8a9886a86878508cb28216a608418ab19630507050a52698838c71763147906c9a668883a423a5170f704f9822242d8791321323048731c45d070992e22da6093311729254cd32869b83989f28c26427c36553304310a93a4255210c114e4fc7b91f16741c31d250f2a286987343c4952f1ac1a96522a2d42a97312e1e46c8359320a462859322948398995441cc5f94520e1824f8a70574a4d108916a34c4d8c50d2364548351d2264928ca1821d46287929222405e639224f49290f2a236427c651a228c7497326e288254cb24a54c224991d23150d0e559)))))))
(br 105
(br 166
(k 7 17 0x1070ce5fc35c7b2ce22c91898897a662dc1829c90747c32cad12f0a11e45787512a6b88f8770ca2b49f21e1828688724c6598e35cb388b16625c2bcb70932b49b8872f646cbf9131ac2ac4f92f10e5945a8a093213e484439826042bc83a3615e2b44c49f2dc2cc5aa1e31a43c6109509a43c528755742dc244af0d71fc6b3640ee2b435a3e29653cb32522542ea568c14f43044aa921822dca7aca2264bc9b09c8ea3e8b514f2cea390d13d43cf7)
(k 9 27 0x12b12b4bc8f827ccb16e2bd3921a2a68389ca6610ea386592f2c218e3d98a02908a51c658871e51510712b3649991f4dc41c4ad2f2722266093723e24431cc526427d210a2a5e878ba98109792e31c2569790e2ac20c7b06b0ba5689793d53c968af13e1ee4e4b713d46ca53125b44f43dc47c6b19620c5989590e2564f94a624b6862b022bc210a524632c1fd4723e4e4484c71392bc4f89e9453dd130b70cb3dd0d0b08d925e3dc4d15a2a4c489913e8aa822c218a35c52ade1f46294f2962ac83883236a29b24e420c4dc9c8fe65c4993b256624af9310d74854707b0d1242978c11964e4638ca12615a35d2f4cc5d4af0a51335d49c8ea147364b513e29686862a1e2565bc54ca29494e44bd8f27651caf89e92f4cc1fd6b24613e5151312b53c2dc65a1a484f701847f4e45794f0ba152ba9a13025a4868f71021022bc6892f4f42d69c879264ae9591b307f6054113927c2cd3103f13e65a2abe818a9590721c5b84391b4546c90d27a67c9893312b27a10e838b716b454688c126610e7b9314bc3dc62849a5665895a9e10e4cc4c8869ee4f86b86b90d41caf21e47c25a9785152f28257d2b2465ac514658c125ea584e56d4cc4bc4bc4d8af2b24b52b2823dc4891353c2bc958d0a3e23e89a8e43d8f59458426e6b86b2f62948a8a0a2652c9987f4bc7b89715e27c8691f0454b72ba514afa5e344609851452d44bd374ac284b28a993725e8a94f2da434328b50a14f4c48b29821424acb29412b2574a9a8a345390b912f32cc515d25a2d4da91551c594628471614bca098d3162c225ea095335c4bc4f02d9aea7821c7f22aa38b295e142688508b53044ad0d07947c43450906838a39072826ec6593335e5ac4184bc8735cb998b2be53c578b322a4c51b06ba8a2dc5789f14a4bc8796148529))
(br 98
(k 9 33 0x2fe1941965084931c22cab31a2bc4bcb728e0c74e4ab96d25e524c696f2fe514558bb10e2bd530990959494e48695721e46c4692f28431e838469494344ac8758427253ca160410e16ca10c75d4208570ca46c878310cb2a46c88d9222e53d59416e2968391f594c084bc692b29e90f6540b728ec792f1a53101a42ad614b463d5d594e9131091262578489314fc1a83e8922ca6582b9320921f898a3e0c21a48d0489315955314b2be9790f26e1c82266b93d28e51446c7495d4c5650d75dc4c51f096aca57898b0254c1152f0a292d16e365651225d87483243c9b8a22cc2c29b8b712648c31d9b226644418b3246142d89ad2ee6744c8e92920c4691fc32a44cc292333267465899322524693629f84c9071562e41885d942575150b712e35cae93322652449a5e02dd754f46959422a244692bcb682647f16632cb28af2368682ac579472664ac8a8b927641c978b71843903927e2081ec13d0d1473a4838b7584511390491fc9791b3a2704d888310ea281e4b70b744c4e4a39d246cb6a620991562dcb292f4e4bf88316151cc68b312f21a6595d0cb5242884128a2bc74ab226287afa0cb0d71ec0a49e96e2aca107b21c1251f15e43c6c89c9726c431c9908746c4c421cc78cb2fe4ac9bac29784ba962cd291591292a62529791b35a524989955843a90f2ea3a52106b84da0e3d8488ce1ae4c8b699608732cbb16d2e432ca50ab2dc2724392f7442bd531130e919641c5b90e4c4288bb2721855f0411ae44c188612462269c830aa61d4144bb0b62288994520e46c748af2b64548693d4dc1327b87b96e52c9e8e925e2ac6b93b4cc28e7483f29e46cb687f2621d4188511164188382a4d75d5210992cd41)
(br 91
(br 189
(k 7 20 0x2a649a7a27a6c8e931e59c4bd4b10f25e2bc4fa5627e24ca713d48427c64cd95d415313cb54dc29ea995921a59c90827a8232cc189f2ca4aca50bb25454c3fa2a30632c3990f0feb582bc871614844a86c90d3a48aa460cb4ac8692f0fe29cc19533dc83828a5d85d96a1987f1123643b87517f11c95823b0e13ea58a5a7215f4f4d712915a1dd230509766d49888d282654ba9454dd13)
(k 9 34 0x5b07721c43ca727e32ca798f0d74344f8a2a9a48429d3108715a2c25087729e0e6228b90c10b64d895b1e16aa68e921a1367b8c794d10e65841d4521e3a52113d16a98856947254234b98ab13e1eca724c184949211614f427d152622d64a4959822547496618716ccd89588e12655854c7343c2ac4315e5d8a582ecb527c9e93f30e17612e6ca5e2521b2979562ca3dc6baea10d364af1451851dc3597306b5947f0972964aa260d61b220e3466b90e20e4e54d1d208a86aa61aeb99470d94c44a895b1e25e8d89f87f29c29c4aa4212b6ad3706b926b588789e92f24ccb04994d4f49789508664cac90724232c32d6b2ec24cf713d21a55c558732963dcb991b1d213ca68a693e4fc908959962fe97a6614d4f44589512b1ac2ec450bb4dc83894a1a266a389493329c2669ba2a3a44385da1e2667b9362a64ac7490d0bb534ac89f3222ca988f715348465a460d660c2ad331832ec27c731834f45849e93713e4c45d54d4bc21a94a9e14a0eab28fe0a12ec4492a13e59c4cce91964fcf744d5f18b364b092125a534948ab26259895aca166358cb13641c3653d07f1664589c98e4dc3dd731521825787b8d90ee8784f864d651d58512951c4bc890c10ea364548352ca5384f4959ee4a8b98451ee21e9796a1475acbb050aca4bca512f4540b683967161112869a130213927d2b12b4a441d2117d29a988ac8955cc6b490a6e9982d5730a28feaf8a5a9e27e1fd2f15e2be528234b2a963a85d8731163dc9483310e41c4d8b32ac52caf827a9e23852cf7112674d58b31764b4bf87727c5349492f4dd130a707f4dc4e53f0f744c27cad1394ac4850f08d1764ac9c9212be27c9992922a6b8cb48d97))
(br 84
(k 8 25 0x9926c3e86b0ee4cc4f92126e1268f97f32c838594cb0d72d4890651fc0666386593e35c3f8872ec1963d89f2ea03a8389929c41d9509332632a1e5d48f94b22a4e4930bb40c2d48aae66588712f23e43443932132a985d94544c31c7f0879967bb1221a264af0a123e454ab11f12f1942587721a0d4ca8f72ea21c5953d30423eb68f709a1848795d14e748a511323e32c5d91b25e4f43680cc9316719432c8b07d1fc879311421362ecc10651365591b5143dc8391b25620c45b2a2d63dd751370c14843d91213e3a425ccb2362641acc729441c9b8f729c09e4e4b388b2fe4fccb21e29c29ce915635c3a4872360f6868f71325a88d8bb13229c6b9314555f08b08195631c5795341c878e904516a535650c124c31cf70832642ecd70bb20e484a70a38f647c989411ae8a89087ba261265d88f9065cc4dd0f2fe23e8188194a2fe4f996bd86b8650fe2ec1ecc70655d45782286527c0a8351123dcad)
(k 9 26 0x6b8f71124a4b290d1162e4ba83644095a558910bb2546386b93228a508a68a0aea4844895e0d127a8392129c24c9593715a35c6c8c4aea8d89e95d175504acb2a2ca7489c94e40c869372562443c95341c7b8408c71ac09e4a9d212e9783586395a4f8568920c729d1b21e2ca46c979152bc20c990bb1262643a5213045d45590744c2bc4a82298212a748bb08313e8389190e15e948b093212a4481fa6e27253883a2a6b85697f15e22ca990307b2ec998730d71d21cc4c8af1ac958ab13d2fe4846098907b54ca712146c0ae8d90615e47c6248f93335c5291b5ac18e4ca2a12e44c2d65d9ae2724f8498528954845945294120c8982f60c25d730c121aa984b8d759c40c899161761ec608991d24ac8d9292a622c5084321c11c898e92ac53a0e03598e3450307b44c508af2523044c91b1721764092b0e615cb588195624c87a5e3fabe0ad514b31960d732c3591312e15c4a49f0cb29a4ad330a75fc24d6b09555c4851b12b14d4f49ba5e07d22625d2931659c8694d20651d070498af4cce90419ae4dc899031163a431ccb12e438c496106ba5eb594d26e196998af21e1964f89b8cb40c5ad2312328aa983295a5d81989f12e1843a8508c11ec488d715a14e7495615b4cc2bd132ae32c9790f2462ecf707f13215941d2f12f46c4a8d11ee4c456a2a12208724c4f8309126583ba46252a38b294e12e2bc5a8f611632c50ab21162bc4a8b526432c435650f6196979ee03a92648440a0e624438a71eeca829c952d65044f8a110f3dce90689762447b8a70ea4bca098d32a5681d48d8ad0ca59c4c92629ca28955d56d09c89c982204488750f6638ab15a1eea39370d61829e96726210e0f69b94e2824f4989133a44a5211131ee59c869372fea684b52f21e0ceb593710e5fcbb06725e264d70994542ec2ec9f10335c578a729654c55a0e18e2be52c8990d60cb98c19062528784fa063dccb5ec9b)))))))
(br 139
(br 136
(br 131
(k 7 17 0x4a45389593a4797509f32cd915355457cb50b945454cb99ae27a61c9593b126254bb1561dc54c9591612a52c9592e15624cc713d05da2660c9583fae60f9151561aca3af62667187494b2722a69494715f0a752c4d98244c304d922a0ad364b90afb065ec4e93f2765bc8a88f2ec4e44b9c60bb44cd715528e36446ae60753046b956c485385ca2a554948d91152b41ac4998e0814bcb50932bc554a512938cd3)
(k 9 27 0x51c454255532ca5d44cd4d2ba43caa9d214e608bb06caa6978508d934c594aa95d5cc54c999892cc9484a8598c11d40d24847529c22c5391a18e3c8498cb34c32ca51211825c852d391964844a9361962d43c88b14a254538d32b44085a9d22426c84a4a11b22bcaf95311a2ca5bcc11a6878a98a794ea38658c11b24ecbb03b9421a6998a71161e434d1b0932e4598e91b228e8a9ae9e81c41a4909875d53d1022b48a83f9725ec558a51b234ccb92313e4cce31322c25644391b2aa27453c9697538c284ae84f932296b2a522e42043c9b22ba5d44a8d923431d310b310ea085a8b93a4204284948d234c5688d08a4cc358ba8f22945944e9720aa7484ea8211657854ca12ec554e30ba8af294d94f44f4529751752d44a89e9669784f97f27a1669795f15a0d3574d92e20f23649909f2d42d4bb13632c4e83f85da5e63865ccb2a6a7857d3d35c0fe638771ae2ec870930c60f24f95e15531ca58e312e18c8d88d9964aa5e5549d9c32de68cc985f2665949195329e2745a8af0fa27c3b8a99b22544d8a596132c364499ae74a2a95809d74d7b55453c4f9c62ac4b8cb10207d28455aea2eacb871b0a1825a85c95e1825d8a3895156204baabe13a5042758f1160ac51caf2ea2c2af8795942eca51d21c665ca38b52be4c85843b8ab2ecb38992e622cd7052a562d41dcbb0aa16a6b94b28e6c858465abe4a4528d92722b22acc58b32ae52c9ca7a2e4638e34cc4f47194716a5341549f25217c5794b34d13))
(br 142
(br 140
(k 7 15 0x1b23dcd909a38c711d22a4528c714518431c6992a1eeb28998e30e34acab9730ab4dc29ab09374bc5bd3f12f43c8105d48128a254c894a9e85a8584c7184c50558ea3149984bcb527a314868ba1024a8f70952cc3dcb59320fe4ec6c9c62a4c1)
(k 9 28 0x879531332f634c5395f07f5958b15326cc98454a11965989fb4655c54c32c8114b2a65989528251cab8c4a361dc46d3310f0fe6c88d98ab9832d734ec62c594d74bc25e6b95928264cb983f9663148d89713655c9d8cb59c3143a4d725e55c9d9562361732ad3315224caf0d331c54c8d9a312a64c4b87717651c608d903f0fe9992d0cb12a5793b0b9a7a35ca396f43c8a85791529a46cc997b3163a49d87f31c364659661664a52f0d92522d4a29552d61428a8b0a76296a688a90f3a429d3325a22a578579960ea979a61b22ac5bcac95504632c3587916a2944a95e15e6381f96643c9797b315371754e53d1125c4409412d25148d95533a4847b96531e24c314a689ea3631cb59414fca389bace26e534a29412ca4cd6125a32c9d9c627c27c0d6638a513e26c6b9372a6504629d236457d1b03b06b31caf17f4ec2052d11b51446c34caf3129484faae14e658304d1a8a52c2c2179661663f95f13b27aa989b9763144eca98c518255cc986c96626cf74bc46ce34ac364284568ab1526b89531e11c1fd6525a4ec2429792d2765ac8d8ab28e554931a31b21f8448ab2bc3643b03647f102698c134a2247705099b204b28c129c4d8a38d71564a439ae627a35c63a7e2a6484959472965549f0979a6658578b0a5e628238af2ec4dc6c98b3225542853d28224c6592d33e59ca393b15327cb998f2de21c4fd1b38d0703c93e2246c83c9651b259c9d95719613ea594217627c658509b2296c78d61321b25aae22b26286c9d212a514a693b26e3649498213ea0827d2b2e626caf8cb1c67b86286b1761e4a08749423dc6586c9a65786c8c71ae3049b92b1553a44a9412ae12a6593b5fc3146c9590b33dcaa94743c4dcb98e94fd0d))
(br 148
(br 196
(k 8 30 0xa10a129cc112e4c4838c717635c6583515e165550c114e5c818ea39395546b93f2965c4a08d618e438468754f40c75541a942308609162821547d0a10ea4c4b28f20f7594a08712644c52f1b2262434810a1196364459412e23054515230621a1a6304f754c434791535c4ca81986a12c9786d131226c785093a1b29e83a90e52c20e3487d2e25049888f0a71445d8d72a425a83896a2651453d3115329c53444d7f32c0bd4b0e30e68d84c8a14ac6950d0e32564b595204b50b92aa604a38cb2623dc9c9411c62a68690745443d21)
(k 9 36 0x459614e49994530e64cb589711e52c87aa64844851b17341c22c684b334cce8b0b1e21e3692f0c732c43c810c525e33824c8b29a2cc409ae21a554458c15942e432c8b1ec1a622d392ca2052d0a52a45bd412ae1412424349e94d2ca2ac3d87d11a3044e89b11e264c71162a4af16b2ec4f86c85290d22a5542ecf718a4f4368c110e41c8d93959435c1a4cb182549590e222a9b845a4220e5649e8cb31c22c41cb089ca9a2a4aba7a2568689e98a1828986c97629e41cb097130255c5d98e4547baa622654c9995514d4845854b14d3dc44d4514b3140ea89aae46c4ad3922aa08b28b2ac2704b894522a31455c63b2210f2052d2423569b854a624cd2f0a596a14e52907185564c89310a6aca978ab90751444cabaaa2d62952114b25e4c4c29551a629d150c13dc9f57c0a52e53916159444d4d26e102585072620ea60852c9f2d457c4ad655fc44d6b1650a55849b9310e253459a7a2d62e646a361a60ea6b9310d327c53cb315e4b44ad371ab33e64d13065a36a693f09f322a588aa6697831c60aca4dca396b26627a1e92f29625e59863a2a09e9898a27a4dc8992f485970579520932a4590ea0f2628d906726e534ac93d10e60853d132ae48c3c9650f65bcaf95927e3dcb598e2562aaa78b98ab55c2353727e5ac8b15d0aca9e4dc1fd3d29616a549651829c9612623655316120441d210afa560714ac9098d2e2698b7a6e226bfa5e1264ac26e60c8118e89862b0e14e24c719b24fc2846c8fe2ac36523081304579762ca4e4869370c626ea989ba9a16a548a9a5e27a4bcbf9968789b90718e204cf98321a4c44c8f72965ac90891a9aa388392305aabe899870791ee718a69a643c234538b952c605210690a12944e8a91321d4cb27d7b))
(br 82
(k 9 28 0x71a6e509334e49197128ad290f13e4341a54f48692b75cc694715643c9989f4b418aa64642a62853934c1eca9107364284cb0638cb27c8108927a314408d91443649b89d21a32ce90a10aa3643c85113a2a4ae8812e24683649f2a6908a985da662f6638659a60e2c884b571464684c89191b2144a298a0d94ac74937226314991614852f09d09f1ee4fccb0cb4cc26665a5e2cca997325a0712a4b391955c27a3a9a609d54c509472645c83dc813a420e4cc909761c6658d319b51c5985bd4f31a4cc4656727cd95341334ac2a5611c629c534bb32c0bb2a56131c204890e92722a4b912d0c41b238c8119625a4a88914e2bcd3123314514628a6a7a226968a28772ba4f5390bb13d38c62862a6644c38d5d0c7435a50490495143091a50832c4c9521962ec8104a3a41ccd91c62e46293a22632c5d889a5e0f74bcd31133145385491a1523d8e321c12a2d43b94255c1853d0a91444f9752e246474b22b284489f065a5e9590713d57c275330fe17b2252d09f13a5784f8ee25674947172077114978b315f27cd90ba9553dc3f8af2ca5ed3916f27a1dc408872aa2bc598c71323a4a39332b44cc316af89f15e51ca993921a25c55a2638c9197618e38c3f8311d2364979331162cc9098a06123c908812fa1ee4f8b904f88a484309b229a5d8228fe172868908bb3143dc5db622563dd2f0e31ee4cc868b931c4cc909752b44cc628612bc2a53d46541)
(br 76
(k 9 27 0x2548a8892aa1b4256ce98522a3a4aa94f28e13a898e218a8384e8d9067314a9a1a1c612b2265093719cc48cb1150d64f89592e2e26c8951152caa386586c91a5fcaa89d18a594969375156109f1364082d4a114e6344e92b1122045909f16a8c84e49692315651c468d926e1b286942274274cb12d4bc409191d42a44e8d912b3148c96509f32c2c8a214e2046ca1e10e2846c8c513a20e4789996629c5bce30f753c878bf90f46454d3730428a41d612462cc608e30a124cb994f12a5d4aa8a2a260a138d3911327413d0d0e321a5ed5712325a4e4f70c1060a727b8ad25e58434d0f1ae8c84e9333a54d13920e32c19d1521e27c548b91a65943a8638c511a2b251c314a397d4cd5522a25aae8af2362a64b90f1334dca112d204205191ae3658103aa2628a7b8959392264b4af92f304548ad1ae28a86aca674608af27646c9795714b4b49f94d2e63a49ba66057972b28a934c38d750b92241aea299d2de1044f94d35a4fc5155d0e34dc4acb306ba8a128b086a2244799112f5d4d9089a8a4b4439b51a64dcba86b1d25ed4714b0a9a96898a5a7e21a748b891e2967b8bf92e0d6548c7a720771cc6996f1527196a2362d435d4d152c082d43aa26634b793b1475ec74aaa3061ae2963b95324c7b863a4621a998899c628a5998a15a4347194f2aa25e9b8f745541)
(k 9 29 0x55304979210d623c698e315a4f49326635c3097520e189304af9652421042c86109322427d1509334c31cad05993e276958ad3020ba2d4a90a94544bc7b92127a6045a9764085948135d410bb1651ec4592a0d216a608b30c14ac69a5a0b2a7a5a97532c2b4182434988b3176a095627c4b89b12a22c4e8611d44ec4985b0b225c308b331431c484c51a62b4308448a92ec4e8ab92a5781d4c10fa2b430832c228c10ee2ec46a821fc2d8930549570fe2758d1124f44d0b51d41b48395f25a235152044e44b8b3156184c512a388698f227a09d18e34c718af10d28a89849504134550933dc3c8310930b289f24d411164f4368773044f4a92420aa4086ba2a4692d2e412b266485550933dc8694d30a0c2b28d35045690f13e35c5486092a454968cb16a748748c790d6943046b8a92b2ba8d32ba1f4a2881061594a104f98215a2e408a4c47ba8aa68a2a42172408e911223c2047d0c24684789f2d4578a286588f2049709f4b41132561e48111625c22cb95145a87111e2b49d0d729a2ec3893135a574908af1724ac56a7a2c28682752b3224f4908bb28e5c47490d5645649094228a598584b54542bcc521e6c8a7))))))
(br 99
(k 9 28 0x60a265bc9c92908994f2843a51510e4f4bf98f2269494310e5bcb49412725d49691512aae8baabe2d2b8848ce948409e899822ce3a45594d34a57c90890a269983a8c10fb38d3b1310a144caf1334fd471290a10b4abe4d864c931ac285530a144c458569a6a384852953c274c11294cc2ec94860a6622c399151a632c568791663a8af8a22ca4a49e92538d2b09d09ca7e484ba91d11e13caf9424545782a89738d1b0899331564854705e1dcb389991353c5a93b2465d48e8af1a613eab91b11e52813671a264544b8e91161cc51c7f11e13c51c870a14a413c8a8e916623c8e9264c8102609c61cc4788b12e28e2987193228e3c87f1474cc568369d203d0eaa39152745297219623a2a62cc499670ee5d49c9429589597235ebd84db062642ce8aabe25251c9c9832761dcb89670c61e45993f4c4478949412724b51314125257c3991d2724545d92d4f457c8e9830ee51c5991346c2ecab2662560d6948959962b45291311e698a789d26660a5e02d8974a42784525a0bb60c9ca862d4928555215cc2ecfb28450d131562264a83c93209e5c85a92125e7489fa662666989784a8959d24bc9c8d22343098306d4a42889590235a234ad09d2e45587497626515095a7a1e4968a52823049094d12150c9f89947459ca984aa2a2a69092523a2645c91338d07)
(br 144
(k 8 28 0x5ed95246b78aaaa6584558e32a2474950e62344b8610e212a3c8409d21426984e9b22e450c38cc11512749e89e92a4cc9d86ca461829f84684faaa46c91a8e116698ab0c225c274968f209541c3087914625c8d8ab13a204a101cc792e49e84f9422549984a97623a309ae29e43cb31d438c4082a93a658254388792746c8b910238cbf0952664b45da5e14e41d5511e0f44991618c168450da12b3649f0e225c4e84b8d24ec5984a9d22ac508e31764cc978812b43a45d91b0ea4a4558610fe0d6256839752464ec698a707d32c4789d27e25620ea1aaa102998b0a5a17222c9d93309f1644092f2469485da3a09b204698b927e4cc56a7a2868d8a3a262acd90bb13e4bca109ea1e5985d92a133274bf29413a6089f0813a4458b916626623c9f86593e30635c6996710ea98c1a8621e458a8a562cc899b217721ca394e0d71a622d5311e2b4b097d5c420e3a8fb2ac4cca39c64ed25)
(k 9 35 0x28e4a4308732de4c49c8899764748da7e3ec9185c853c4f9230e692849a0e9f9311f65bca3a1e166368598a191329e97a660ea9e84a49f0c21cc8d96f2724749988797641c5f8b532c50cd316f0d917e2d49c8c11464f4b794743c4f49d12e458598929a63ec5a8a798248c5f883a6651c5d94e1b212f494b32ea4f42cc9326664c9c8b52de2ecd70918731264c48e88b2729f91b1f64f483ace2664f443c5daa6176a396f254719152265c92327651c2289b0da1dc34c8116a1cc578e913a17c9f81e4d92262b4cb0e95c443832cd914e4c95704e9b2a78a1094831574879390e652cc10990a31b22e49d25215c538a523a5f8658bf46c274bb1510c14f52f2661d28a84086114e282399232be2842d8b91474a497894a7a2529c8c7976176439330af9428a9ae0af35c5a8c127626469820457d2f1531fcb90a51024ed611535c41d4c10812d42ca2049f9ae4c9b220e2ec518b90ae97230457cd719634d2f0d744d2918f4cc0e68390f29c4ec948690c65c43649904a11a2a8c115a16c4a8a52fc059265252824c49d95f0ea5f4aa874ae22d4968399231468a86c92654c594c102b0f21acb38cb28e454a722627e9982b52f1b43a4bb0bf2549d27c54c0ea2945086d5dc46857226275291254bc27c27d2f65461492a760fe5f897aea24c4a85c8cba525c44a8cb13253c4e8bf27629c49a2a13a9996638d2b))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000051000814000000000000000000000000001, 0x5d5448000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000051000884000000000000000000000000001, 0x5d5458000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000051000806000000000000000000000000001, 0x5d54d8000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000401800804000000000000000000000000001, 0x105d5548000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000401000804000080000000000000000000001, 0x10dd5548000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x200000000000000000000000001000204000000000000000000000000001, 0x21d5c48000000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, true), (112, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, true), (112, false), (115, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, true), (112, false), (115, false), (109, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, false), (142, true), (116, false), (131, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, false), (142, true), (116, false), (131, false), (91, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, true), (133, false)]) closed5 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4.result
