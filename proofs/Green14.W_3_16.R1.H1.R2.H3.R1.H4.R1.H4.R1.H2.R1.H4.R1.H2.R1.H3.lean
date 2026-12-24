import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3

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
    ClosedState 0 238 (0x200000000000000000000000001100004000000000000000000000000001, 0xd5048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040100004000000000000000000000000001, 0x10d73c9000000000000000000000000000) :=
  ⟨(br 118
(br 106
(br 96
(br 109
(k 9 33 0x41c28c8f9ce4340e48f2343d8d30e71465b81b4e713452d0f08316e22cc70859465543f08d1c423438ce710740c5f92e0b6246738972cc224639291761fcc48b312e1c4931592662249592f23a4a42683f26224cc493e22e2068393610e16e146879122ec4189b2066185f98d2425243e8492bc21a5789718c57969116634a59030a2908870ce2ec2cd5d2a60f42285d0b21943d87510631424c7d0af5242bc599362ba9491d09891f5741297507a1142c84b0fa4747130a34847cab15e28c4189b0a20f4224650435341b47d2160fa628b3252166348949260b23a839ca32464cc3492f1661641283d22e2bc2358d21a28e3e89592e22ea2a920891b4048590091f4a6b3a4c8a785ba3e1b4b089308f50ccc88f9215749192f0ae96e958c4a622864ac2dd7b4ec5ec7393131220c499075f41121c498933246024478d21643e94d1265c436aaa1762ae34abe26c2ec1a4e75b442c3995f2861865d8598bf1a44da921715b43493b21650d03274554578579364344c84d8e710638c5790d2aa9c88f1393125643887d2bab28acb0a07d47d451ad4c4434690ab27491)
(k 8 25 0x49d2324e4d92751c9c93708f45c28d4d09d0fa9084e8e21321f4c531c8393f40c2cc8b1074eca5890a2629c5d8b721e10b24650c63843a3a51ca6a0646c2065f8d247c4ed130c72dc53843a1e21a16c63946047aba8188ba3e43c5397523a53463a4212143c4d95f10e499a627e16612e468939762245584d28e2d42d97e12e3f8264bf4342d449cbf2bc206484af44c5b50f13b0bf55c4392614e2fc8794624e50ca2a0e11a5b9c612b2b62064d98e2065784397629c8b91b2762dc8990f4bc234b75ad0b24644c8e97529a5986330a57c328859320732cc5397b2e62bc2087d45c57cc712111f2dcb693a0fa4846391349c47c2752321645c9385d226a183292213717e6391217622648cbf27c27c418931761f45393b1c642d4f09f41c42c42c718a349c525590bf47420c51a8617ea5848d0b2cc57ca193326e49cba87d484554908bf1c42fd0708f44c42d4d40c40ca58b34bce7))
(br 116
(br 105
(k 8 25 0x14e11347c9b93b2dc2dd0b23609f47cc304b891254ad10d2ec6788591226415a2644593916e29c4fa2e42cb308b2764348fa4e15a1b64c97e1062fc4d94911e314c708d13444cb510b24c21629c6da3e12a244254ad4eca28564692642689c9212d42e2ae8896042728b95e1394eca689f3125950d43c2d4cb2ba4683492a1c4448911392d45589f2e2624ac90b02988331d471494ac31c56a8229a48c9393226e9d84caa244c2ac19d1f43454c63a8a0952ba9c844a8247d1b11724e4ac2554129a4b81e459887276ae97118a2ac5d87d15e514a68b548503)
(br 99
(k 8 28 0x990af16a48ca99330cb16a36c9909b2ac5991f45c32c9f09959c6183096e16e9584d117132628534db43c2bc8d92f14e4dc5f92b2a647c5192324e2d45989f186ab8a18d724c678ad0c314e4745f94916a16e558499360c548cae97617e2b5570c349c4751b11b2bd0715a21c4f8c31661743287d0721442c8ab2e2a483492a184a084e8ad2241e4254694e44e4939220795243e9bd272694558b32e2434ba86d5f45242250d0b2244b509b83fa4e24e4e8aaa8624d49236694c493212a1844481693a2444c97f1c41c44c98a2364bc95a8a0f630c4f8711462ac108390a2254575273122d462a42818558b71332d42d5231222545793712309b274bb1172cc36c91a1e16648c9395a37e3269389c89916651ca288326ebe8931561fc50d6740ce7)
(k 9 32 0x9a2e4c89f28228ca38e720e24c8d8ab35c5241a148d49434909452624dc9793308746c5591f0bf15e4f88b89b2cc4fd072d444cad0d730c4692b09b30c5f89310e1645799515549c5c44d9391e441d531065a86109093a3485f8af276534448a528a20c499530c21c4990389362243e86117e558aa96d29ac485a9222762fc244c328c32c28cbf5441a4b309113a4848d08f92730c348912b41731f4cb28e2344991f0e21ce5992b20e2b444a86818498af43c1962ccb518609d132818591ae1843488d112294bf0794848f90f2ba29c4894d23a4c50b0e71121a48392b11a2b44f96e0da524bf21e4ac9193b29a124458612ba15e9094128a2449d0bf2944f86594e20c234b31562242bcc30aa1c4858b736c2266d8d70db43c8b91d24646c8392b15a2ac858e72ba29c598711122649506194924243caf3142dc8d88ea0e514b8873a1e262ae873a164dc2448f1361b65f9270db0db1e50d1514842bc839861cea482542524228a434a094a1b65f95d40c49c2fd0332c42c919892ca5548d927282474869ae0e21ce348920e2254b307394f2545989308241c328712821e45f8cb09a5142a8c21212947d04d9221e839d3b09b29e44c9b907534b08738872e227c8395113b49c518ab52417e3888712a2ac6d95113e154091131491a5550592920d293ada1c1166908c227e41c989370e24bc8189b09b39c6b89f5141c49992756429a7396d2aa28c838af2064ad8904f8b2a08349312449d08712246c9898923a0e4a09712564844583492a1e4ad0e70a2a423c8b314e2448d91321e41c6b96a5d85189593632c5f88f14e30c568b311d1b45b87118a224cf)))
(br 100
(k 9 41 0x2525045591944c8b83d06226c6583ea062b439c8ea4220661427d4d274534319435742da4e879114282475031ce46459036a068d831a5624287845c908ad2c22fcaf0d20f43e91b14335c2a8711365743f8b718a30c9596609916640c5b88f1963144d92107391a3a8ad186114af0fa4ac8b0a318a1c48c87b0c624ca395316e4ec958c321e282468e725c126a58a0a06838738ab0fe5342f89923e4a861a1638ca28818b70b714e60d1713e564475070b720eb988b14643c21c2824a871a424e84e91a4c43089090617e2a8710951f443cb704f90eb388692125c24643d43232474a28bf29c1c68790328c0e350c4908d5448c89b07a154b339c26827c9d2bc40c8684d13e1f48c8af07ab283c86308722ccb07913a4352f03c9960f24aa26266484a29311464648e92f21e4ec8d91325649832d212064748d96125e4ad0b18a2062bc5390b21e619762ec9b16e18c8b91b10341c8c96509243c26c870fe0592ec8311623c40d570e213c4b85fa3e13613647c4793a8581286216e1a8b30ba1663687309d28c1cc4395615628cd707a12a53823d272bc27c538aa13441c4191916e4bca78871842cc5393106328c5b8d715e4a48384d1d41b42549d16643c124e715e206438d70c213a3c83d2625142a85d1f40fe3690d2ba25485927136754a296529a27446d190ea4c848ce715e14649c6189b166818ae94542c42d0f10b23c255312b4c7)
(br 144
(k 0 0 0x0)
(br 34
(k 0 0 0x0)
(br 76
(br 99
(k 9 35 0x15a15aa692f35a23eea9192ce4ac125654e4b095924e22c85aea55c498ac9ce6549528a272194579222721e89702b5390ea2546904927c559592ca2ca5182b4a3a7229ca990b29a664ac8932c2054aa89b1561e879302ae82cc6927410b5654561416634cac89b23636c3aaba1f4978a30f29483f89c97e5a84a895acab881295d1462443c97d25e584b297516a024a6b3a01a449302aa80d04a2943c9715d45a87315a12a3089707a584a2a3a2522522bc6924640cbe9752e21b60a71a55f4e43899d0559291a65fa4e1b6a18ce8f2286674a30692541a4598ab1965f4ba89b13949d590beabec092f107166266819471364a46b859a365151d0aa96a4dc959612a62acae8db0f228c47c7395f24e43d5925e8585792f1ce4ac8391f0e256487891a4e2ac6990b59442c6b5391ce8c8da2fa286ae8710d71b640c538a51a41052304d8d2a68564af1e41a50f16a14ace8349591ce8e857aca8684388b8db0ea34c0d28595a258bf8fa2ac40c1e44b26c4cc27e9191d12d8110b0ab12cd71452be26c4ad5d41c21640c973022545595d0d426e0d57f39c50caf16312e26c9593f10339cc092315e5a86d83d5bc42c6d84b86a254ae8e614516ad0897b329c89c96f25641c9983d16a274a289715a1669784e9b6a985686995e2fc8f89d0c98ad2fccb10b59c2fc8b12341c6286594e08b254ab1ae19616c48d0b13a97a4e12f1e4cf0db2060974650b15e1e45f8d312715e4d8d728d49)
(k 9 33 0x1e439c730fa11a10317c3f2be24ca19270fe1663e8074288b309e24c130820949b01a8da4784584f1ae21cb8913206a3826d4727c116b292923a4346102d8e303f2ccbf1ae2525351311933c128468ea27c51c7d164af28a57428c35ca389b11e47c4f97e24c6595d2565145983f2ac21a27c2c95e4883689b8fa15e464b328a5742bcab21641d1b08f17e35c498831124ac598710fe42c5592e0592cca50279662fc8386329c15e8193a11e0e67189b1472161cc5f92f1464344349b0af50c9f89739c33c830c613e246869ae1ae28d1f09724c22c3888692e6584b8cb4ac12e554a28da12ea49130c626c86966302272818b32da5449791330a49c0e75d4b6a1a0a94509188728c3c8448ca20c5f8351262cd490b307f2fc590b346441c4d9194ad73139252272b291d62423a3688914922c1b5190712920b42489b2cc32c4483f1445284113e0da4e8250af09f13c898d71659d08b9035951b2d40e749caf8930d726c8c8612bc9592a10e49c8b9892e24ec2d9330e66144991f25e5853f29a1846788d23246c32cb321e579292a251489891095074ae95a07d33cc50878d5a4623218d3325e4a48991f236236a18478e60964d894b2a28c2748d0bf40caf0bf25cae94518a6d89d91f19e1e40971a48b11e49c8f9650821943c8a315a5f89b12232c1226593e0e626c48aa610e5a84e48c94d2ea474a4a2e5785144d8ab45c8d94711f0fe8783998a0daae8578f22444b9b61b64985a82cc692fc6d88b90e5aca191306d51c47d1b2a228aa685994d12257895a3a1221491e4b517e44d2740cd3))
(br 89
(k 0 0 0x0)
(br 68
(k 9 31 0x294739532e22ac4b8e32861f49b93f12241c8b91f21e29c6b88199633c20e6188195629c11638d030f65f84790e14e2ac5f89b13c28c1169397e43c538cf4ec9489dae21ce2fc67a2e10b10e5f8831c61ecb891b252619073226149197125246c898834ec9f91712229d6712719e95843cc347c8c86784d34c40c558a30754ac948510962943d8618c66584590350c08b26c6d28642cd708597e32c4b9071a633c4391f2324996a08f86d2fc6790d40c5394319635d5d055916274538498da2062088d0ba21c5908690330c498e72542165a8a51ce21c9791f13a1a45196e12607f30c5289d28625d031c641c6b9291ce4f825cd31962dcdb09f1560c4279390e61d4458b49b61b6518d304e95681843a1e12a2ac9389b20e35c36ca730c216254a318459c2ac9d0ea738658e720e5b84d04a9862445f8cb0cb0b24749c87309e34c3e88f0625b8d223e24e32d2f0e72546988311f2fc309530bf28c3c85184212a1c818ae223e9488f2b45c48e8712326943492617147ccf1030630db43c43c5f86246c518a09ceb890b04d614184951296045d5271754e4d681d051156194911450341e49d2941569390f2da50c6988306d28c4785294e1565f86115d6943c87396e33c2aa1a2922062b261a4e4a48d8d714924e1d4cb0970dab385f8b20c349c49c8709e4a59509b4342fd71103186a987307522c418539a60da5583c92601d21ccf2d4c7)
(k 9 37 0xbb0aa9b638ce09d530647d035058d1031b435d170c326c26d850bb4ac538a089b2ac5947121631a2bc6d9d530a698698b297698898a7e654951990f42a97501361fd552546995e11e5d8a309b95e5387391f2acca8aab0a1ce8583d0aa24cc719e07149c858c7262658a090b5f436c40cc791f10e63857aa2206518710fa24c2550b09b39c504bb1c633c65a3a10b5642886985298e2bd4116530a24c6596119e348ac985544594d0a62262565ad31430a5d8750a2294539a732a57c659ad33242c8b8792a62826393a23ab6840c31cdb2a638c348d715339c87861a3e176388bfb4a09b0549d22e17630c89a620c65184d95642c45cd309d4fc9519e32d4d00fca711e1fc898d313e14d990c5154348ab0bb234718410f2174368971362754509d0e74749895a13e09b67421c4fcab2161d49531c3484e4c729c34d170c75141a640ca09b62824f98a15a28ccf031d0346c40d230f243c518818a316721c5389b1ae39c3ca4e12a2069da262822742da6224e28c9d91309d27ccb0a1a8231c8589d5642b44a8c714618e53d0321e33c6da561ae39c879265daba0a091e81917126474d693918e29c9796a21e38ca092f19644c32c898db25e5e5031ae39c4dc3f88f1ae29cd295d2ec34c6299d31c11a57aca06929c5103195e4d99505784787b31c2e9131c63487145c2bca7873976276698e34c422e4749c8c64f8254af1765d4ae8d3136a68578d317620c5388fa7626c2ec8f91339c498cb0fe234ab0a70951e44687513b31428831996684a31a128220c504712d50d)))))))))
(br 98
(br 131
(br 99
(k 9 31 0xa99b62f8a30ae174a917625c4d8b3a062d44a42456712e3d8549a133a5d42e8b56a459c9509b23e8b85195e14540cb98975f41c4cb09115e3ac930a203a1f44d9a5122254ac9372ca5e89688f09328c48894a3e594578bd43c0fa2f87f2ac4e45191d16a12a5287922c2aa9c8792821942889716a4747516e1242baa99a5206594978b98f622c93897a5a2c640caa85d16a53d2316525454d1909487b5749b26625e48ccb1533ac558948b9aa64bd590eb15658db512f25c27c818aaa465f8ae8eb1569b8ac8bf4740951ed630e22dc758cb16a26c5593326e4748ca3617a252ae89728c9901b495594ca97d2da2ca2caa097a564d6985023922ae852a8a25c2a8b50bd1743c82b83094a1a849117165254ae89ca464c84aa3a4a4e103f95224c488af1560e65f8b716a608308bb0e625c578a31265545b8579221c4608b50511e426ccf095474474ab28a27e0fab395225a48c9912b236ae88f8bd1564dc54855aba5544c8b71264fc998af45ce9)
(br 109
(k 9 36 0x13924448c9c8d29d94327e4bc4f91f069654b69812aa6b45151d25a28c4bc968969395749596705b48ca1a825488f80bca91ccbf11a0bb0fe1144d88b1862dcb28954e43a80d06a1743888d1461d2488f232c08da8a549690e6152488d223451a0628a5085d8a30a299e184c295d08a1b4518518e21e48f0ea2345d4a108417a5d8922a6284b798d17616c969512d2282a297b29674446896a06124ab0910f254c5108d1223281a1584a94ec2a52b1962849708f3842ec89ab20a35f42c252a8a6b4ca9652a25644b93235a23ea09750ba124329952d2544ac89723a5951905fd39145136a98a32e66044b87d02e8d24c9a533a12e3d82ba5e47427cb6849aaa475611a5099574bd0712862649da5a284a91c215424a521532a4ae9030aa52c2a4a312246c23c9b0a132c1a43107a194288509761f42a4990cb1642644f92e13e5f89c80eaba5b8388a12ac5b4a18a30ea2451d04da524ec978bb2fe4b4398bf2ca2ac5b84da3a1943e88a0731b44d89732a6844c93b25615347c1d08a4bcd691d234c116121e28c4ed532da2844755511953c265670c347c4fca9a961223288caba054abe47a860ab4744bd5340c2ad4717a17a8982dc5da8a9585185495629c388b70a72646092b07913251c9712b2842ad1d46c5ec29ea989732a10cbf8bb14647c9591325ec787328625ed2845a5a28a8e855b761562aa5b43a87d16ea9af21452a48e879294474870550e2a08c34a4eb)
(k 8 25 0x2562261429493b2b252c978ab0bd1b4eb09b24423a5592f07b2eca90b724624c4ac8b2fc1d65e8ca0a1574658ab12a4745d92325e35ca30ab12d2f537043ceb4ac9b9530be35c5592f25261835cab2bc1d64eca98ab4fc518b723c2dc91822d2b17e8e9821761969495d14651c6188d12a2fc9b88f2a628a5493e2262262fc4797516e5642a89525e758971361ec8d89f12f30c518cb2462bc7305b9d654c8d9231560fcb38c30c347c5fccb0962bc9396a1522acbd85e91326c2d87b2ce0bd2762b87d25e5945091d2b25445591925a59c478490ca518cb1862bc3999e1962a42a5330970964f88999e19e4a433d3946c748979821ae2ecbf11b255170ab16a708954e4348991520b097533da125ea299535a25c659690ab2ec1b44bab23044e4678968e95849f94325e564af0ab2c25f8be95922e2fca2aaa17d4e4acaa23ac2965592d23613ea2a3a2a625a558a932415e618cca8a304549174dd03)))
(br 117
(k 9 33 0x1ae8f94e31ca594f27e4cca290d1234dc1ae4dc439473024c8d297a94853a76564818bfa3e14e46835c9918e55a721142a54123a42c43cc3063a3e18e479330ba1c43589b30a5844892121644c2acd71ec28cbf88d0c751c1c88fab21c49483097f11f28c468f65046197e0b52649b8a98a323c639c225c1b629247c81932146499521d426434966054932a4b5a2da5d4a28e21322fc7b0a51142062945986b2641d25a27618824cc71662c8548971464a835ca92444683a8da30c0b25a88d14a2444a9c213231c3997a25290a5e20626443c8f9464345594208f27647c96a5e0a94bc951321ec28cbd20622c55992064891584b796d18e4c45ea5e4a4aa91d28e2ac8695e0611cc5f92112a1fc9785e97617a5189315e1662648f0479326d86d9312425083c851aba175290c912a09250862049264b087a1c22ba5e8aa2d424c878a14341462ec9b8924c48c94125e1549989315e1c45a8868f29c8ab09911e1e4c72dc15e23e21c93034926504db0871eca90a21ae558c30ea2941ec8d07b2d4234490a72f4252ce942142338579c223e24ca092b17a1ec6b92223e244508650d2388a384389736c1ed232a62cc8589f9262ac4a52109211e3898e1ae47c87897166272978c095315d2f5290c726c4bca29394ac4a45a894abaab859a7616a5089caa21264ed1914743431d1d2642544686d94f284284990aa17a4985796a0f263887a7615e8c96e8d84391318e484ac85d8910da2d4818b31652dc579214bc24ca31391669d825d1f30ccb12d10b09915c4789c96e87869a8e1ec23c2dcaf4bc29c95a3e0932a54f0b714e5584c8ca09ca1e4b4b710e47c5594336c26c86a0608d2cc579570f616421c8b06932a264a912f11c538b516e5f842c3987d264548691220963d8750a94bca986b075081a5eb388b2ba4e48f92610e47c4887d1261244587525a6d89796e2929096931cc1)
(br 129
(br 99
(k 9 38 0x14a1c24a9710d21c4b093712d11f16653cb0a7221a9989caaa25aa29372648e8b9a5e26e47d5905f30417a97a5650c2864ac6096b4b4286baa7269455d852c26546b4caa1a5b44b51d2b235a4bc4bc4132a25a938baa1a5b4c28a3a3a25e95b7e0a19b6ea8b526e254b59395544e51b0c14c4750c11534e4a91492b25a49889514a32cae854ac2515210abb7e28c8e92f17a24c8597e12a2a44889905f132a38691175649b89325e2f4e9099092b995f26e23ca78975d48d895937266ac89ba5e0640683104a2921e85592f1844e5550da2bc2f4e90aa2aa6088d936474124b50e2294548ae9221829894512f1b642c49c1793953c51ca783dae620829ae208214d59048a9e9889bb0a21648c748934ac0bc6594a29e8e86629e50c2ca9ca2e3a4ac8b6a4e266c28749361b648cc29614341b68ba3622ea286593142c5f1230e2474858a525e5f8748a94859312312b2925952f12f2ccb496310d46c4bc4ba6629e4e5310db5544e497ab22d64ac5295725e46c4e5312aaa382a5490913a55b14f2ea4ccab93925ea985a52f1d29b8565171172b29ca8a25e4c50b06dab25851d5f4122122264a705e2a54f08fa8e2f8bb2be2d45984e465294475850a51325f89892f42c42d3704107b48caf065272294a1a4e0cb42ca7a5609728c599312424744bd2333d67)
(k 8 23 0x52891a3e46c8b86595611732c5595e18659859c65a5e1f44cac24ec295452a614e2c257a8e23e13e93a7e2c29b85ccc32d45482364e51f53c498cb0a742ca191d1276149d9610538ca46c46cb095e0651f4b08b314255a2e0af1ec24c4c9d21566091d11e30c9b08d1323a52b34c608af22e2ec690e22a45e8b50e61e44a92f146324498a52ae474868ab2fc09b2a4bf0922845385f9561565d8a38ab30447c730d343429d4314714ea985598528c584cb091146484384972268d9b623a09724651a1a0d625651828c7929c1e47b13147c1e4d30a712e6da3609929c458d30e26148b95707656c1a653ae6a9836c9906d28cab09920c4c5130294708960fe6d87b1062ac69a9e244458b33622648f0699323289196115d46c4e53125a1225a91d0db2aca286713145ccb05293234c558b52fccf))
(br 109
(br 105
(k 8 26 0x45c45d3b0a721e4744f89122e8f88faea10f4ed6b2cc5389b17e2ac4f92123a4c4a084d1462368f88f91e2364699e23e2fc999171161164888d18625c9589b1463044f8ab51c23e9c8959171829d87b16c4ec8ba4622e2d611e919213043c8a323e1ec989415242726093b0992552d11b0c74acc087329625ca08a723e4c50b09903990f2a4209732561d44a8650d68d89710b45c4c47d1762acbd11b11731d430cf17a8985985991f4ec53d0b0a92fc2a4c712e15246d1711723e55847a2628e969d21821828b8cf2ea2acac89f0e626ca1)
(br 99
(k 8 22 0x12d0bf4e453d6b28a5fc5252f1552464ac4387d1829489c85fa5e4984d8bd25248cd712928e5b84cd3947c23ea093f2ba55c50533041952a28a2ace14aa18a294143425e48a6210eaa92103e8198d25481a43d0da5e8cb1c229529091132282518ca272282a79792d20cc9792b0a54a4909450bd43c4b9572aaa380da5eaca2eaa0a3211928224465a9e17aa190632c8792f0f21c43a9212621ecd721a55caa8c112a12a558a548d1b0951652a51d05493948c4597f0d626c5d8ab16e0d448c658bd29e3d8ab93347c066bf8b750c48c5709147423c4e54919647c8314309658d2f08f2364bc4d8b70f62accf0d710e53c2649b24d1702949932ca1981136574574a71432a46095317628632c4385f2fe5188b957246484aa9532ba4c4a39ae2922ba95a1e12e28e4c8c12fc57462d433325bca98c12621cc5fa3e28629c5854513f4648e93146c23c8f90f2dd0b)
(k 9 27 0x8da1e142132285932dc8b8cb12611f23d3914611a27c51aba16e3e94b09909b21c3992e0e63283e89b2924b4658a12ac0d25b8b31561c44b87307321cbf01949f13645c4c91e1cc4b922216a2a5e479672aa1473a4b8a5a35d0f08f25c3a54112d46453874a5647457444d4748c2fe87a3e25e4cd1708b92e33c2b8f613e2644387d12e60847c979821c48b99d2aa5742aa21d0f17ab091d282948a98679231cd4b06097355c8c96122c11954c7308710f3a4a08a719e35c8f28c29223dcf2ce21e919812c6166a98a9a320e69588f8bf22c1fc5fa66505390a7216a188b96112a1b4508d71464e4ab09308733c42ca715645c4b8d71292ca574bd09da52515210d70c44a44d23a23e21c529430f64ad4115d28268519060a52508b094f23214e958539ae1c4998c122e34a365485142f52f1264789f17e22e4a45591312e244329432365cc3e98222e2d92d1462dc254e909d9d2514908349824e4978d725208f21c9d8e925e5484391b48c46c5ba2e878ac897a5614c5e8ab0a34a4708a7284bb)))
(br 107
(k 8 23 0xcb2bc46cb518e2ac5d9211528b8b714f2542a44b443ca916a698b71564c82c214c4ca464989c916284a48b728c46d57282478a30e225c3386b0861cc49851a962dc4f87b29e15e65a5e13228c2bccb16e192558918a6272a7851a365c4a0a6606b45c4389516e4746389125a48c9097515228ca0b0a22e32c9193325a46d190cb0cb34cc295723624651a3e2722f4c3117296234578ab1761869797e05b86d17a484535cc8b89f10d28e2dc459372ce50c4f9175d42646512a2ae5fa2611a1e42ec5497a126648a112211723c5ac26c8f0a66395511654c5598129634c8e9712264c8508cb1c434c5a8ca13245cbf0bb2dd0b)
(k 9 28 0x9783f8792a49086d21a9784ad2f28c3287324c9b8518b647c2368f92f15c6c4a109582da7251c9d8a10ce59c9b91f2a4bd0bd1142cc2641f4b331c2485d23e20cb393b0e22846911f1d24b85993e23446caf0b31d25b83991b0994bc8c9511062dc26cb315e8988b821c5189f2641e4a531c229210991d23243a8912f412f2646098e3a42eca327653d610609272443c8c91b42f46496e13e508ab09b2422cc4896a8589197e19e6189504f8b99470992f450d2121c59ca299e30c30c6b0931e4264952268784c8c15243d8af03292628e6388d0f630c4b49f10f2bc51c690c74ac10e9d86726644cb305b2acac94123a748a192313e6148c92b2962ac3d97f47c2421a44696726e8783a50f4ec9487b15e47c5e90d1568b8608e91414ad7510f2e62bca108f11750c579872766589592e27644c585230e945c8692126211a54c61a5215e5589489929e25c7b23a276a0a3609f09933c6909a154968468791772a46384d21c3051f0a724c5a8878cf1cc578bd12a28c8e9410f630cba97e04797e4cc3d9412621941d22b87b2ca8b8a71a4908c308f24cc08971561268d8479462f446cc711b49c508a29610be658659211462844a9132aa504a597528e49d2d11b1864ac878651665fc5e8c747c46d1942cd3))))))
(br 90
(br 103
(br 152
(k 5 20 0x2da4f4e09c533234c2685d272654969650912f589059144a49712525045b8ad)
(k 9 28 0x8b881a4643c206a99461469488198e10328d0d086a061352b0a3103224ab0d30a928a8195a15a5d88190d28a1142c95314a20c9b89f18e2cc5e8d330c23c358ad1ce4889d9792dc2acd74e4898a1051a0610e89945039a0618cad87b11330c8f18e11e4994b11348c44ce10c721a9582266189721e2646b047a265d92b57c57d370a347c4ac89a2e1232a4a71031c20e2478c30aa18c3f836a1e2b4b30af10f2f55111326e8c85488994652cd710f21a5ba5e10d29414a939462dc4b85511243c2dc731632064b42294123a51c9b87121eb08ad1862445795904ca1ea585fa4644c5092138c1428189497a4ac5586b9130c340d0d0a138c226a8ac22b45843997d2562848f96f252242718939ae4488b8bd24449c5e8aa22e2f5191512cc5b99654d19544549325d4b890d23a4842e96528a50443d610bd4e45ccb28e21ae2a45ea2e1421c45596e1425388b96114e9d85495a10d2f2878b318e45ca78a724c35c4e4bd23c1425e4a09522cc594a322630c30d0d14b2bc1cc5ba4211e49cc738c59421e698e15148c93947c2f48b84ca1a2ccaf99608923e1949e91e22621c388751a652c57a821523d81cca92b423ce305362423cc59c215a9584794e053aca54af20d34f4b305d0b22bc2b43d8b344c5e87924418c3f9962720ad5f4a58d328e4eca9a7a5c45993227a4ac6586996653c4ca3a2c22a4a294143419125eba87115329c9f96315a5153d2f248caf94281a3608b284659292de59c49c4f11e30aa2815d2b2a42a54926e2ac399170a938c578949171172445e97608e33e55c6251b0f62f29d8e30e349c21d6711b2ec5595213c264af0910e647423c592ce514a48af10e152bc8fe24e57c49d492842f45512308e2aca58bc9062824f84792f146c58a5a3e0792a4a711d2b4e140c23a45c278792928193723e2566191b16738cbc92331d07))
(br 147
(br 115
(k 8 26 0x89894a924a49697a2826399624232ce30bd2bc22ca314a2ac2f4b70c61824f871aa62424a8bb04c96e8693f0c340c132ab8aca264885590d26e2dc434559c617a529530af4cc6b8518c126e2dc7198627c5d828c890a3265231229c8528bd13635c1fc5b90b176639521522ec488c312a18e6595a0cb186638a1122186908a50a31822643586195e2448b9372f44f4d71212dc4845e8d72544ec38c9b54c17a4d85e996505130e32a432d3f13e14726460a0613621c489760c7254ad50c30c5790310d28ca98869360c73049d0a325431c7915a17c26c32cc726430c23c9b12a4885e89921a528869132dc2f48692918e5f8a90912ec254919172264346589d27e6ba5e2062f411eaaa6e2dc4f8a322e2749f85e97613a65856d032162ec9f8cb4f42f4a185f49b132818b70af2866191f27e638c48a4afa6148b89d2a6504651a14845242652325e4ecd29852aa5e490989434e9)
(br 113
(k 6 19 0x20d1709732c9193b17634c7092d0e125a618a318e609390f22b48d94112a4ec5193f1c240c474992bc264bf14e1528386388d95e32c8b96e196304ab)
(br 107
(k 7 19 0x11e61a924f45f94b16e44d0711328c44d2d04f97a2a4c705e98e4351b1134fc4c823cbd2ac2acaf09c8a130c8d9411324d8898e921a46cd30ab23631c909962ae0bf2f45394f1362852f1161c48d9372a62aa74874a42274558b742c34c43434d1b27e5e88d8ea4bc9985b8c62724f83a50b52434d130a10e25d8579560c72648592f15e434aa8bb11647442cb732d17)
(br 105
(k 7 24 0x9c91e4f50f0bd4849b97f10f5acc798505698f43d6706392143d1f1212bc9594123a17a8b8b3a5217a4e50d0af32c4846391f42c32c86aea18e8d88695609b13e638a715e1c2568750af2643a4651435ac5f8aca1a2166586597a2ac26251cbe8da4348e8910f25e4aaa3615213c2a88b0f22ceb68ab15556457ca395530e58caca7a2fc9b90d4e503)
(k 9 33 0x25c206489364dc8f98e2b4448278ea1372faaf8d607b0d683a5e17a4186712f1fc23c63196618568954ec25ca308729c0c651c9191b10e5e48f95931c41c8f14652c9095609b31c6185d06b47c4a8ad0f619c4188b1463a455a1620e0c740c659125288f8478910ea13441a062b4518a51124fc60921091216658e20895240493f07229c908952b23c8618e90be2942f4cb1062ac4a87931247c9d88b1468689b92f2ca62ca084398e5bc4a9470f617a40d0b312174224ad146304bf1070be4ac7490b0f217451d1f2ce2b4a908184dafa4fca985f0ea42cc70919962fc2b86d12a478a48bd25c48d3707b4343584da8e4ec41c9792b21a474a393b2a28d86710322c4cd1f11b28c559320660da15932c4cc8591e17a7486b31cb38a70bd4fc26c7f0a550c484ab1168192b10b2fc9da2e10717a5244198653c9f8ab1962a43185f0c72942a4a70cb45c2a50b17e5d82f4538c321a6588d8c341ca10791072464ecac91713218e5588b94321c97a064b453831c8f2ec2ad0b15a28c5f9c220e09140c748831162ecc709513741cbd0f217a47c4795211e20ce108318948ca70c1272568a0946182a483a461a0659c5594b2de4dc51a5a08b0fc3a93226e5086392f42c18242cc71325f93e0cb2a6a091b21a48ca391715142c54a2618648441cbd226434b70bd2468789188d9370ce18c4a88da2627c3594b196274b7831a1a20cc30cb26431c484c30a32f440d370c76144a8ada921964593f2de52c871372364fc86a761c232c4b91313e8b8838cb18e2744c8e113e45ca592112a55865a3218e30cbf17924245cb791b26e2ac518bf142274899362dc8795e1764f4558a32264ec5092d2a65e529)))))
(br 169
(br 107
(k 8 26 0x1d645c4a88b189484b70b728c868b308f31c484508c4a1e2ccc308b942838748c352431c2495609f284548c725e41cab90d264b081ec892243292d2264fc59941186749570aa27c3f9890ba1132369e8a49d23ac599321321d22651b1b45bc7514b0eb1cc54a5e15230d070d33844f49692f12d6248d9210ea4c4949422ec2162e93125a434a88b326e4897a10722e22eb18b31d243c51d3d2f4a09552526d4a2a7212f3ac2dd1311322c3ad330c32ec1ad1f1132ac14654a0e2268b84d8eb27c2dc4c93725a1562dc4c8951661fd3d07f11251d4342ce7)
(br 105
(k 8 22 0xe623c9c8eb0959d214e9192914345c23c4f92328e22e4dca28b73a5210fe28660849a722725ea1e52c2444ec5389313e48caa92943cbb9670fe52ca391747c29c27c3f1525ac44822e7493e7089113223cb398718681848c908bd18627ca38c143c748b32165186190b2ca2f47593929621ea38b310f45c81a3607b23c4984ca424a4932622363a93622c2f86b14e2cc50d2b07493646c2f86b10320c5992b45c2648da3e1827184495a23e55824d0f2dc43c8f91b2866183a44aa5a47d6f1d642cc7)
(k 9 34 0x50c2c93939c5bc29ceb29e57cc11c6073304910be2ac25c990bd41c3aca91061e4389190930c139c7f0879c63d8e10e7146264a50b31431d228c4d8b3304548791c2264b08ad2324ac7193e1263ac53a425bcac9512825144e8952aa4c50b2ce16339d4f1525848c91d1564cc41874a7e1d69b92b0eb23a83895a721e48b8e32dc21e5ea361225d82525e96e6ec898732c65e43286d0e21e44889d2924fc9090d0fe48c819170e72cc244bb28a24c2f85e91e27d2f07f04b95b2de2ec879ce52c9993726cb088995a15c2b54310f3048d82f52323a4a48d96f28643c2fa0e11e48ce112327c4dcb708f3ac8c8568e738c4187185096e4b4285371821fc9191b13620c898bd1d29583050f26e5998621657c7094f22e43c4bc73a0e4ac8c8b30c350cab91b47c0b34bc9589d0e22b4609432727597309e524749810b18b197a618eb0fe31e5487585e38c559431295e44e87141ca393707492f24d0f04a9c68b82ad0721e50c3893722e2cc730bd1c68589ca5a0e92865e9675bc4bc4997612b24c5bab21d208f53cb0a5e20c4a9492ce1074e5231235544f55b12f2468e8ad945272a084d88ba0e9989c874aaa9b8a7a6223aa188da1622e2aa9b9c623a4dca090b56425ea791d4b5030c11734bc5e8608e62b45589ea6e136748979864fc8c8b721e90864cb392f05f2a4528c12ae46c98a0620e6192110350c24d2b2322365b89491642cac8b321e8f871894874a4648413281a5e2b43a4c30e925c9b09b22c48cbb1433048f8ab26623e5b82dc9b42c2b4eb39cc7)))
(br 81
(k 8 27 0x9591f059a5227d2112b2fc5b8a597a1964b93912a2a42dc87ac22725943d8eb22642ca59a624232c958eb2ac304388791121b4478951161a654a3621e304e31211212ac9491b272584d71ce5b8d3262474a593325e48c5992b0af27c55839cbf2642a51306b96e398898eb24c4b8918ab32c39ca10a92f42728791f2562fc6b8b71a62f44f98628634c3989725e2dcc10e738d0d14925247c918af12b32c5f8d71ce8384a8839c24845e8b321a18c5387f13e0bd434e71522ac8f90b0890e21748f8931325f8839c68187182a52139c509031962f4bb)
(br 158
(br 129
(k 9 25 0x4741c28d8bd14223d2f2be8395b2e64dc46caf266564a59864c49f8c323c8d9590c64c44c87328a2cc3fa2620e46ccb026d2f41c5994f10652c9f92625e5388e97e11b2569795f1162845385f11e4dc9993f2265488da7638c51caf93f2263ac7193b1862cc47956056afa32c9894117e4ccaa98e20c2b263a6e38ca58ab29e858b089ba769684e51b23a32ca58932624b49d91334c474858931961449da420c731230d2f20e4c47189ba422ec41cbd1132ac7493939c2f47187397e1825582f50b1322ac4586308f2fca185295e658498e31123f8264bf2a42646256526e39cac8a7a3a26e6250b0a91365f83058913264d2f1391264cc989370ea614ac84797a2545592204caf64d921286578be9592946bc23d2f09b3a44cd431665b424d890a546c26d651434741e5210914c5a131c5849c92f23652c9bba20f65947483ca5e2bc4988b10625e8e8a114e2b4e1189292604bd9452fe15e9c8a297e29c4752126218e8588e9c256450d5f26e698548711222f4288a10a939c698cb2ed17)
(k 9 30 0x232b3a1628e4dc508d32de2bd1d2624ec948948e92361cc5b93b43c8989d8ab887a8646d6f0b725c174d716160439c2558906d2f45f9520af34c6395a10f46ce90859ce4eccb0e726e57d1d484a4a325ccb595b2f65f4528b71422549b9611265bca184ba364749493b22628673a5e0cb46c9692922643ceb073a761cea392912a50c698739965944851d1d65054b08d8e316657c5b887a5214331cc359cab92d1965ec738ab2964c499a722861c49b887a662644396b11652c9d8ab14239ca3863a3a4a431ccb23644d07059a2643c3f9632862a44797a29c2b839a0e524638659264cd2f10652c4594714738c594ab24216e16675a3a242266759ce21e4bd590e30c12664c4969191c644c4891b32c75871a962b45593725e2fc288659d217a70a169f86194328e0932dceb14746c7493f0b7594a085f90f27e1fd0707f4745588393b32c43c948c731e1c49b9632e644c2f8b317e12e5487f14e9787184fccb21e4b8a942d2b11b2862f497897aca166a490f2ae19609b46c7b2662cc8792f2ae9c821cc713c32c9312f16654899a562665f87087f0c62949589321e26d4b2760af25e6593715a1fd130cb0cb302638b717e2b455a1620e26cc105f8b30c64c89b1c229c4589484398f26e8d8a928a4c4909492663d85f9264ac29d3b143304388ad0d72dc3268da1629e42ccb0d715e5585f94344c2bc4a87915a1c46588a0b7284a18a91264ed1d34c1832666391b29626c418908e24a44588596e659732262bc8792e14f31c8785f09326c9b8b32de5242a4509a62940e6638b712265865a721529d85297e126559c609723c2654526e2a455cc720e28aa1852cbd18294865a7214319622cb795b09e25cc71822fce339d1708b9412662a4d718642c528eb2564849d9490ce2847484909c9263c8488ca22e6984a96e38c28431c8b96e3885f95a18e2cc5f8c3156144748bd0ca738528e932cbb))
(br 191
(br 37
(k 8 21 0x5cc65844886a5e618b328646c2cce915621eac92113b38c43cd30eb51c4bc6b8c72368586990b09746c4d8ab2ae1327192f20e8b8398eb0e942c4d8ad20e738484bd1a652434d2d1d625e738739c618e569522764a42fd0d10f45c558e32662b465869a3615e3c8879d21d6738638cb17e8389d92f12b5147494725aa4a7210d3ac2f4990d73a4618ad0c321a57861a3625669a960e92fd1b4bcb31324845f84d93e6385f91618e558979d61d25e94308f15e39cc10bf4ec42d3f0bf38c31c8d9a62ae6588e94941c2664d92f1322cc718c109732cbd943099242698478cb2ac28a549222aa474ac9c22b2484bd45d030979522dc42ce921a122659192824a440ce10c346c32d070e952430c529422f4bb)
(br 26
(k 8 22 0x1d644c2ad0315e1ce3f86b8f21ce1ce7590e0c745ce30d707345cd311715243481a7616634c29cab1d639c4e92b47c35c3103c9c225c4d11f20621c959170aa34c8c90b1670732fcc714e0e25992132c0b3206a4996084c49291c22a4908bb12a50835ce110710740ca115a2ac869864a47497e0e4188af0a2274708819321543c8ab0bf38c0b2639960c65389094222c6194a1a61ce1e48b20e4ac5287397627447c991c63ac2ace10732bc34ca112e11e434c31651d26596e14e1ce6190717e31c5793908b1662ac23c592262fc869321326992112e14e5b8ad3042364a4cb18e2a4578ab1d63a41a632c6b2fc1b4b308f3845d8a70590da5084a98618e268a506b14b2fc8c8c31562ec4b87f14e3846509936a2a44aa1a154bd)
(k 9 27 0xa117a45c618899c62166591f1171473a4d702b9ae9787195e22e838659560673a419cb710b47c978bf0e909da262f4d32c630ca490b73c34c8fa36226ab92111738c838859ce25e2dc5f8c343c41c698e72bc23a6b8659ce41c97a7e132242388951593a4a18e10f2284116659c629256845a16c088591f1ae1d6739571132bc3a50f0c152432cad0d727e8d85e8e72543044f98610b4dcd30eb21e44c4ece92364bd0d20e1c635caa94523a27c979071ce8bade398c70e71c620e638eb07347c23e749a60892dca10c746c34ca097a0da1345989521e1c471896a0eb088f85709b2f4719320e623a6395a548658e727631c2fc8f9733ac5b53315627c4d85e88ba366989f93341c6185f9c61652f4979b52ea19638c4d4ac3ac8f89f3124c41e52928e5048d89525e8682c895952434b2a8a18e32c699172ce38c55875a8e2cc9b897afa434969551d2a4a7211332c8d8ad132524958bf0bd19654439cb73ac524e10e758c4ac658c741c16e7594926c31d1713b30431c32cbf38c2fc4650721a1ae898e130c970759ce1ce65843a52196958479c21074bc9f12a2768b8ab18623686846c65907136488952f43a5490859860ba5e92914a2b4a12ec0f651d452d658cc39572aa8d9863acac90d22627c5d8a70c34ec30ce709f12f39c4593b23e2b5211c61d269847c89a8e53c30d0724239c9f8c12ac658458d32fc3045289f196182618bf14734c70a3a0559a64f8a50d32f4978bb18232d1712b2664b49898717e34c2fce31564dc4c51b42d03)))
(br 37
(br 93
(k 8 17 0x5248190b2864648e9292b245c9f88187921e3aca48a11ae9789d8a115238cb710346c245071075845e83888b1c47189d23c8c8e1065a5e434b38e32442088712f2b4a48650d710e525390c741c2a4bf0cb11b31c878e7276504615071665644b4c293b2b2505a10794345e83ca9274b562066149097117a4fca92dceb27634c909171412b44b57110346c31ccb17aaf874a1a1ec4bc35d1b17e32d1d0714bd5f2764a47586ba66206b08e312f27e738aaa2e15f40d1b12f1522445991b22e4fc5e88216e8e8b895aca8488e92827048e92941dd7)
(k 9 24 0x2dc64c458e742da521a4a49b86b30258442ce925cad93b0c32169190f06592e8387392b26c45c8395611735c25d0746c2fc978384c725c8590d1664fceb085a2e6988d92323a4fc3a51725259cab8b317e5048586990b1ce5b849ac21264c88595a2ce31ceb0931ce979520a907350d210a92fc4fd6115e46cb399f21e41ce310f0bd45c568b31c64ec9f8bf25a304498598c324645c568ab39c43d2b0e358438d070af4bd4b07195e08a4985951727e6b894a5a17a73874956504838c311732c43c6b8931ce86845cd71528d854a5e15243432c96a562ca5e89792b48c21d1b10f2cceb4e43a43d890a6e4cc5592b25a4ecb084dc60a2e4342989725a4ac8593e18ea091d08f2564dc4593914a2acb5a8e10b32d3f1373ac42c1d48583da8a5ac2489f31c42ceb2763852f0a28e345c8d8eb50c4ac5f98625e2aca588712659c384979862fc759431c683890863a464b47190723a4bca18a1186304e740c25c918638d742c41cc32561ae868858f22fc2cc638e725a2bc6b8c127e25a5f8bd3ac4dc8b8c123642cd30af0e934c8d93f0ab39c978b318e1ce60a4217e3aca18d302b90b34c5692f1365084488f24c2cc990b72f445cab11717a8d95216728a55d491074ac3a5310a94ec45cd30a4a0e4b4908ad2629b860a8614557c69a3656439c2a4eb1c215a264478b324216626ca931c3ad0709b3049d873a8697842cbf4fd031030c115e5b91b21e2645690738d95))
(k 9 28 0x3c8269520bd34d6f14923e8584a95a474ab83998612a2645e88f13a1c4a107313213d2f0af1862845ea0e0e66084791720e304638bf38c514949512324c4638549261268689895e1425e88ea5a1322a4698c12b2a49d616e15c3584bc5b9525f89d20e0e6498ab0ca17aa88b78fe42c1e4638bf38ce70990e20e447cbf1ae2f44e8a48ca30c2f44914a2bc1742847115e2f4328a50d718e256748e3264590871342a92e17e7187390e35c558eb0e95241c8e11a64eca909747c2883c8ca2745786b8e70932fc2fc951c634c990b09324dc869590994649093109a154288e12f41526994224205d1c4970f261827e4c8ad5bc639821c224c9d8eb1560f25288f8e75bc1cc870a92b43845492e0f2578a10711326082e8950ca24ca48c115a6184c97a0c82a460c972262ac719321444e8a49661e82f4389d620e548d70bd17e42ce70e138c2bc6515630c6083885d28415cd304c8a11562c8872422b439c42cbf1ae4ec698ab2a45e85e8e71c641c950950f253ade27b6e0793a4568a51421c4758e302141c948390a51444e8749c215a3291b2c22f4bb04c87395242c9da5a564a89310c3524328a113a0c741ce30e90c49489f8e322e564a4ae2292568b30b72b2544b09312f49090d60415e23c9914e38c7388b0a91325f8b30bf25413a4998912a5649f8390925d85d9562945e8a10ad142618708a917a12426a0e0f22944e88f20e194b68e1144524508bd30425e2fcac9322ec2fcd312b1e4528bd18628442c699822c8528e115503))))))))
(br 82
(br 99
(br 112
(k 9 29 0x54830aca464358bf0a21541e83114eba8548a312a134228930721447d0f232c3530a69425e5d5614b4ac90d28a194449291220651963c8128fa4dc624911455644388692a232ba828db52c26a4ce91930a4342285110e1944889550417a4888910e1643c8aa30a5d53d2520795c454a5a1070b22cc9793d23232c968515d43c85e8aa194869450d54d04a92f5d48788b1072443acaaa3e2cabe95715524c2bcb70254f41641f44a903184bd12f1342540d07d1141ec3d1751d4328245750b28c20941692a0f6268acb3205e0683e87a1943ab7a04a0fa0c24aaea5ec2891907d2f49490f1b64fc32a9a0a92452d03d8938b24887d0bd1d4cb021d035d42295706747ca9893053aea564518b715e3d92d1963c82a465879165454e40f28692f2fa464a29890454b4438912742bc398951166041687f23e25e2c8eb24e48c8d90b23c0d4b314617e4a9a50fe5484a8ce3021e92d13629c16c7d095224604750ca02d254c2971136194a292d0fa3c89387532c0e8328a72445850d10d27499)
(br 84
(k 9 31 0x2869192b28c8f82fd6756c4e48187f08e3d94507a1ce33ca99030bf14d2724b4b0a4647d2f12350c40c8f94628a959b607e4988f88f45c2648f9561365d8584a69468582fc16433264398890fa1e4239433ac2641329192b12f40c3f0e745c8784399e1fc3e90b2cc2cc6d87b07d26c8c80391268440c5f12f2fc3c887ae25142908792725221c6795b12697887a864dc4d8bb1664acbe8ab1d645c40c5f1ac59c22e479b60d65192e03886a9c92f01a6941e8bd1360c41fc690521143584d1120e8a381e84dd1724e4ac969230fc6952928210328c948af11e3ac86a8e9c88b88e13245c5797e132ab895a8a2822fc998521263589738c28c1e51f19e23e33c8692e12a5d8471032cc28c719b61341ec5991f24c38ceb044a16a28358498e30f645c4724e17c8193712e4f48f03fa062644792f2520ccaf8eb19e4d8594930d20942f87112e1f44a89b1461e50f0b308c9431c66d93720649c8f0f247c5595e21a1641ac8910f11219c7d2f51b08f14559c8f8872562cc23cbf07b2829688fa1e17c1e4e31892361a9271415549d0a308959c5f83d92a1468d8bd1322ce2fc7f11f3ac59c8192e0e229ac092d2ac45caf02389197a3eafa24c5d4afa0647c1f91b13e13d672f62bca28732d656c36d4327e2549e92726e2fc9989725e3ac48c9322e4788189691717c4987d2864d84488f25a25a1eca327a2fc979270bd26c57a1e1b62869693324e4dc4b53f0db48c8b90312e2bce341c2ac25c730c61ec41d1b0471465e95706b42c348af094a5a7188d8bd23e43c85a6e09541cbb0e310e1cc8691d2425143896521655c959d60e638ce70e324e2be2f49395319e25d1b22e42c2bceb26e47c8f11f2ccb7)
(k 9 33 0xad2aa2a90b352664d69a13224648e96927a504ac9610ad15940c1c929067184ce95535a07315aa69555c40651d10343485b4a12a564be89f21a5848d8312e22dc5681a2a6b78a684229ab2835b0a0858c2a692d13d2b4cc9ad10e474b29550f456490a4e15a5e812a2aa824740e53d17a17ab0856ad22c21091b073042968b78560f41c44b4c091b2ce56c0b44f19626c5688cafaa688d8ad4f5210a08692b4578ab17e29c4851f0ad57c0b50714d0f42fc8f0e326c23d990422e23087d17a8181e4308e293aea0ad4f4ac9410fa4345eb7a1642864f4bd069464d09292b20e4388191750c40e90d4e42cc5789325642c8d8a71b611e1445991908f27c338ab10e07129a838f635ab084f5a51075d4ad0ad0d2858534a095a7389c8eb1c642c5d8972068d8b38ab2061545992b0a25192a25e55496996282464438cb11936c9e91d2c228c2888ea36c280aa23b4a11f25d752ca564458890ea1642893125a15f5949e896b1e53443a7212d48c9591b22e40c4390b0aa9385791f2acbd1432f2534535412622721274bd991666542aa5a474aa8439194f45350b0a6a5e189850f44e41c42893919628c31a9a504ac9bd43491159081a5e32c8d8b710b64c45881a9a2c26d90f10333d210b24e44885b9611962be8da1a1032564b4b791246c5850b2f64345d897614838455141126043c8e31962bcb78b316ea696123241cce8388b228a1592d07a0b25d92731225c2293a0d46641a8bf0538b350c2ad5f1a546457c2891905a3385914742c2bc9c96f23e5b92a10ea288d93a28a4f4328ab14e1f48c92e28626c50c9d1462dccea1a2ea0d425c9d0742ea9c95912e2ea9e86921a13a8c92925a9384e451d3d5d4b08650d256841d992e21cc538b30fa13c9687a08716629c592442241842553d50c8f86514e464479292b21f48692d2f499)))
(br 117
(k 9 32 0x20e41c4496e22c9f92d17639c1ac5712d1942dd0f13e20e57850956434bd06203e97a28c4a8d6548978958d6ba85486d8ad21a3592d2168f83585197a19c4489f1162b44c906044a72584438519522845697a1524c97513e1c49b0b7112554ba87123e4dc4d8e7154538e310f0612642f4e723e1c45095515259854a8a23c2645e90d13f28e1cc4fd0721611e5b92b2ea2ea8f8a29ce16e9b89b97a484514cba061065544a92123a12c9e82220e4bc5e9372163d8839562720950d10725e2dca312b2ae7195216e071094a2a0e2ac468e307a2285e8554a947c468890590c2578a321a708908e14b4224550992b44ec5187b242434968e72ecbf19d1324a41529d90323e4649689314e2bc91a72194908154bf28ca989b9c650c2a54d12b2845689111646c7910704c8d25f9812424644492d1c217e8694312228c4591b27454c23c36d1b2549084f95a15a95847a062be4682387128423c450a15444646707f2f443c2b51f42c1ac5e92b2422fca30e711eb885192b1128684e9070e228c718a709e2ec3f8b312125c5796e618458c289646c47883a062068f8352d213eb889796613e185210454f4484a313f39c47d0d1032fc39c8f89f17e252838912f4cb)
(br 93
(k 9 29 0xcb12933a46c713326c49598917a29c21c59849d9913e6144b80d32c32c73a1a23253846c9c9b64a92214223225250996584cf0738bd242658db4b441c41ca10761943588325a33c4d8af14e6188d90719e2828694604d93e2547117a6c4b70678b31c46707a28a2423c86a2fc1c4211074ac9685f1462441acbd0761ec3389491b21c33cab0fe24c4f85b95e6d90b06251b15e8395313e49d0306b4342353708ba0e4dce70e726c39cb309d8a341c514e72ca2bc3390326e434bf1072262ccad90d25650ca992326e49c8b88c92b24650c9996f24e2443da7624e8191b15e719520aa2ac8391d21e2fc328e71c65c4a28952b40b720e3e9521964f88716626c4b8a70ce30c5f8a327443c9791b0fe2444f8932064fc9e86515e1ec28ccf16626c5384e94532c49ce317e42c2f4ad11b06a509c210626e1265988795e6784aa0e14e41c54a3628a14e8d99612a5589393a13e858819231264349090b22610e24d0f13e23a7388394e1529e8488931526788795e25629cb336c21aa293d06a6248e9591566349083d0911c4a10534a91ced283d2f42825498909a4ac878af12633c659a1071164ac85507a0e4868a89451e42a4e1079144484692fce9)
(br 87
(k 9 29 0x2c297a2654937166025a47a269786536c9097e112559270bf3845085b91f30c18844c8b91e4884795a28c1ce47899156384a1a061b627a484bd23e11428869186194e904c8891c229c418a11660688d062534748b718d2a50d0731ce4e45493f22e20c49899146132868f20a691210ec693d08f45c21ca687a1223281ea7e31a599b649c56a3609b93330ca18e131681a0e12153447ce9274272264a91c2614aa94f5844397d29a47c23cbd36c4888314e11e599430a914d47d1b1394342fce914617e4e93715a41d0f06d90d25a5f8a30890f28d9c616e13a749391324343284353338450dc12fe1b68995127a2b45f9270e128c1b67094315a224910a7a064f88d88e24e718819331465445b84705927d0713f24245ca184cae2074b089d1c68c8165192cccb0509c61662dc71a1e17a8f87183996e2d88314e21e748e70ab41c114ad2420b638c9390732c3843389940c1e45b8e128c46cc284c9522844182d1562b43285d51b2f45192231a4e4a68a9434cf)
(k 9 36 0x50c8691b17a25a6781061a40f48923e2eacf8a0aca0d6ab92137a5b84ccb7634db24e03a818309362ce9690351413ce72322f4b79611364e44cd072ce2aa25c819191368b899a461569584b90342c2ad372520d640c5153322642c585891334b44b56f14525c949374fc2ad272fc27e41c8f8972966d9031564589ca1a24c3122dce72cc2ac504db12615c2f9291321ac4a88916631a868710f25183f8972062824649494642ce30479b615c718931165345193e3a48c92f0ce59c959070e22ca9c85ea7a1acaa8bd91931242c3f8e95840fa2693607b2fc4690b21c184349ce1060f51b0bd25c1ccb308f11a4e54536c9b8e307197e4f8930bf28c86a1e1b62324783f87a2cc4ed1d10f51428d751174f40e823cbd22443c8b11324e2252d10f2ae09a1cca328a8382353d2ca2248e92d0e25150326e206868599ce256224930919ce41c878710f224c9b0599b6558bd8e726e2dc9390738c2dc4792721a25c41ca31d20e6878919ce08740c739662f25d4b08b344c0d64487a1ce4d881859a1e28d2d0b72067197e679520db224598cf20e2f4718aa112568146879171165142f49692906126c9c89511a27c4b425c8f252234bf1072ac2fc9912928cdb13b17e7185b8a32cc2ea5ea3625e2f50b145132818879265485515a7082a8891c26585488c88d88f94640cb30a953c38d2b26e678930cf2ac1d50706225c2a48306109a448e90ca25423c5e98632c39c54a1a2365694514e48806aaa94511a584858739c618c1e8550ca1a441c1d13e0e241c591614bc228549d224c868cb2fc458449864e8a1)))))
(br 74
(br 186
(br 84
(k 9 31 0x1274354d484b895d3244bd23123594b095514e4744850b22e0a11ae758e324e1c68ba363a41267587324e1e4ad0a31d68c94127225e96850a5625e24253a0614138d0706b88f2dc9392321640c35ca757c2426b9031ce45c23ce31665584dc909425049691d2162cc4b8ad2066994905b9a642c7391925641c438eb47c35c4794f0fe41c818931ce1cc7192f36c4e4699272ca2ac748ad0ae474a092329240c8b90725e21caf0eb16e42c698db0e720e36d2f06da5e41c5b8731a61ec3f8a323c40c6d8eb2ac1ccad12322e5048990b1ce40c519c65f86d8930b317e23c5795d264264ad12f32453d2b09935c4bceb0af1268d84d8db2067481a43d857264479411121b6438d311b3ac524d711f42cab92d0622bc7387584ca9a568958d70db0ec449d215a6485f94f28c5f07390e19c3e840c871123d9270d615e708439a628c1887380724c39c938599c228c3f0e724442cd70bf0072643c8af0d61c442c9336c17e438d71262e89588709929a759272163240fc47a361ce188af17c3244c81992639d5f05b23620c2fc7b12f0b9a5e199260f2648ad09339c6907b12b21636c518eb1ae2bc2e87f2642655f2820eace11b24c0f22f9b645d07046c930be51d4f2925ac524bf2de137264af11e2aa8584c8792b451851a5a07f50ce738c16ca98d314d28e4ace30f6126758b325a23e7383ac699271c64ac5b12e1e45983122e858738932245196e0992bc598bf21641c2791f2acc7)
(br 100
(k 8 22 0x7388d94d1c229c9e91723215a7198e1c616b40cc741c41c49d032be968519561c639cb7055a0e898838709465f8058819ce5e813e5baae24c4b50307f11e8da1614625e499ae17e2dc8b12728444c5f95d081a9a568a31ae18e838508d720e8d826e9092e594ab89f25e5aca590324639c9682a90731cbd09916518c968a34ac2dc23d1b22ceb39c869412324cc9591b24659ca387918638c8392726e57cb7917057d5d2b215aa095525e818c307323c158818da594484a710316614e93a5a11e30c930492f449c8b31c46cb70eb52d43)
(k 9 27 0x1272063a40e35ac8f91224e282ae91725e4f4e704968413d8111e6243a45b8e30ea5a49e8d20ea30943216a49271d20b34f50323e4ac8d875a322325b96107b29a9c8a494d27c26c5784a2368e88726415e15e23c858d26192214f39c8f956638a087113618e3985d1263acc492111e38c5989128c47c22c249322dcbf04498e2448d87314e184518ab0c61d4578638f24b8488a48c27081a47917315e4c8eb1c64742e8610c63848988983b1c65b84c96612e5581a54d0c70e64dc8992b2c25449924e1c44914107b2653d0b724c384bf0af22e489a61a623e4bcaf0578d730c4c94653c8b80928e92125a14c4850d34c558979460f225ceb0625b85b9270c328c3f9ce07140c9392d2de1843f89f26e29a5789122e4ad0709b96e0f69392d2924ac499571c2264458912462cc818ab1ce36c5190738ca10e712731c8f8bf20e1d42e8ad1862ac18c569c21ce132578931564ac618bf20e1f48f94618e85831c991ce41cd7057932b087396e1ce4b81a4af26e224b09071ae42ca98ab12e3851309916e49c8b96b17e15e558c70bf28c869a61462dca105115a39c4f95926e1d611c1ccd32642650d0979322dc5b12f15a5f8698f60ad2bc538d70e64b84c8d328434c458bf23c3ad070868fa1d49390717e30c478d328c2dc838a315e2b4ab0af0fe1a45b9512167487386b98636c7592f20e604698b70b229c5198907f1ce14e478b7264c71240b734c34c6938463842c4f98e4783110d1043a459092544738aa04b91e2ac29ea09ce0725187522e434c7073946758478c615a57856883a5a18d9907b1462367590d44c535590af5442b44f8af05d31cac90d5843ac8392d14613c308639a64ac31d2722e47d39244bd)))
(br 178
(br 84
(k 9 30 0x878d27187f2fc3588311644c40c972163acae8d712f4b42fd1f136284a18a312607e28c399760db28ce70338d72ec8f8975344746b94d4341425d8d723a47ca088c8db29d1b08d9ae558438e323639ca18932bc4bc434e73a41a48d88d1262aca18879d26989f88b92313635c3090f10e9c90d15512f4e4a094921a45c3ac85a3248c9584c9670741a66ba1e11723648d392167184c8d31069388788323a50449a3e0d240cc90e123e5185189939c6d17f0af0d2368e71462f84c83d8da558535672e21a42f8a392725e474ab93f21621ea18499a64c8518d629a4bce71c62ad2d069a5a25a8f8e711228e9592f0c246c869492824748b9d20f61141a4d70ae4fc5d83d8691466d86b92346ca088da1609346ceb09923671851821a367089699225a558749ceae98e0c71568593b1d64e4719730e749c89885ac211f11e2ac5192742c3f0359b631c95a1e2c25bc094e318e8b831cdb09942c8b92f22632423cd71ce3ac20aa625c464aa88fa728d823c8712d36c8f8410ae2fc648969ae27e558939c20c924ce314239c4aceb57446c095a5434b7)
(k 9 31 0x5f08f30c17623d0b21a2345786724e3495928446d6127235c284a692d0325748b93934c46cc704a24e31c2840b40695e29c4f8971d631c8f0a134c23c1a4a10fa282558410a234c1c8f60ab11e5e82b8c70d616c4b8720ba4f8c312d1cc4487b2ba194a3244048b126d99d21a45cbb3623882ed3127a1f45787f146474968d70491422ec868a301d2bcbd04a5b84343492b21639c838b72a25248e94219434c878bb20e39c328512822491b12d31c31ca091218e819d217627e4f83d9561cc5185d21a5441c8a116e0d41a4509d233a389710c41a49694d1e411e13e169991462dcda86521a34a748128b706245c9e92706a4649c95e0d2b097a27a3c9c208941cbf0398518ab06222c4d98e24d2d1c62ec8d90d38a282ce80e85ba5a54c8c88f22618e7190d29626c509611564fc5e93d534146186838922fc4352f23e1ce5b90f17a23d8d05d96e46c8f86920e29c5f8c30946b84bc838920925b91b33a094c69d6648438b7094859030ca284398d29ce44c8f9552a2524478c227c31caf14e0254e58d08f2fc15e5ea1a18e8c8899ae16e2bc4f8a718e698e315618e6491d0738b712431ceb17e1a44d8db1ae34c14e3988b11e5e82513f06136c819712bd2d11d25a5c4ac9192924e47926421616c53855a0650c9d8e70a74bc509921844d863864a0e2643f8831c627c38cbf0fa26c6b85f9d61846d946224488d315e4e46d))
(br 194
(k 9 32 0x4fc309530c90d70a98458e2348d71532241fcaf266a68872a41363ad4d17e654a890f2b424247c6da9a1d4288c22beb489685d93a2486da5615e8b96e1169387391f12135c2dcaf0e6518c91a62fc9591f15736c739bd08217c6b8891463ac4d91724e25c5696e2e82bd4d0c22b4bd08ca9a7086b851a9a5087392225a0614650b25640c8b8a324649cac9512644854914105a0b9a9245cb795748c5b85ea3ec694b2d2574de869a564ec29231d5d3265fd2712754439c4ccd70a2624a596924e48c9da42142d28638e708749c5b9612262266b8510c72649d86b9a613a1b65ba1e2de14ca11272f52d3a460453443ca695225c939172822823096e1cc1886533217424854a5a2ae518309562453d02a52d1a62bc5d92709225c8b8e32dd1d0a495d21e5491723a5448589f14e4ec509211b440c44d5d2a647c8c9270ab474a485ea462063992b0a336c28c651271924e85b89f38c40d170ab15e40caa9670ca1fc3c86d90323c958bd15a25c248479d628c1c49d22e5f83494113a3121a5232b22825f96927a3242ba919ae1ae9991713339c39c8ba6e316938968b722e21e64919119124e30b0952124508e34742f4ad2ec25a9195f2d249c5688fa7e17a24e968a31565545b93f12338c9988fa32a0899a1e1231d2aea561569b8708e929a4dd591331b64ad3d0e123217a9e92b45c2ec2a6b395225d1d31d070db0db191574939132162cd412964dc23e244a7a82698535414ec29e638a916634d0314e1b657893aa218e568698ae94d31ce334a15d2a46d14d26440cc922e2840e35dc3d903534bc9512d25c4c492b23e4dd2115d09da9a4fcb8a4236c958bd2aa758388d31c242c7485d2c217a919332a26949b917142264369ae3125742f5950251176557711724c624db10b4ec188818f26b44888b93b1b41b55304395aa083695e9e831c6053d1b4284d70b334c248639d22b45d8b74751b)
(br 170
(br 100
(k 7 21 0xa949c7385ba3a27e89873a1a48c39ca70eb1ce6b863a0613140c6b8e716663ca30c71832ae5ba2e0b753c75a3e11b12d31ce313e35c758a30e330c38c9914314c50d590c724e5d91e22e3acbf10314159cac91f38c9394326e4744395223e5b91b05fa0699913296186a3861a7628431d3f11324654ce70bf35c13e968c73ac18e8ea7a2ae39cc48c745d07)
(k 9 28 0x4b4348e24f90321a4ec8b91321607b54cdb1465cce90e92cc2cc48a361b64b8899271ae5b8830bb36ce90db35c8d91f2063ac9d86306a28c048931861c4790535c43a85110724e2dc758db2262068f8619ae7089989138c0a491a24c6921a1b64f883ba24749d9761d4438af02ecd727a474578611a49384b46934c45cb314d434b70d356426247496b124f44793b2061cc578e328c34ce10a4a0e3129e88eab227a9b874a1a21a7188193e1d659986508879130a332a2bd2306a236a68498c245ca8ac215e1ec9388712729a5b8e11d229c890712fc4348d9324e46b42ed4106da826991b13b3aca489da7a20e1766b9031d25251706965422e5ba9a474282748eb24621ca49072bc0d26b8d32ae24451a5a0d227205a6d9764347492d6942346d8e934ab886d0a09b60d736d5311226c938b322e434a49031d64e86d9732065248b89b1461cc4995d21a25c5988739c16e6d92d21e4dc7389324e0fe2e8a338c0ba47cb724e474469c216e31250485957266474a397136c46c5387f45c7092710f47c4b8e71ec0b32dc8b91f34cd286d27e474a49030f639c4745721a4c86d8eb13b2829c90307e45cb98e312339c8594714924e0f6b092d55c20671b1226eb891d1462828689d2fc1465749b8af926654a9a4645ca390b09350c1b4db28239c28cb70c48da474738a3b02754a08314f448c2bd1b20645c878b73a4a682650316e39cca8932e2d288194d2164749389338423ece98122e1c4a493a13639c6d84c87b1ce498450d242c42cb710e28ebf93d07b21693883a3a1532dd7114d38d2d31ca9))
(br 150
(k 8 28 0xa36246392b50c32459d272dc8c892644d09b10bf4c4464911761443c8890bb20e6d4288892324dc9d9311c440c36cc7246474e90a113aa48c48612641892ec9b8a318eb49a14bc142c49372464ec4895e1493a5790671d22cc8185e93626e4c88f1461d26384e8838d22647104d94644c9f90324218c4e9921468f84da1618e5cc44d371c618e9090b11247cb70c90eb41c978af0c21e44c8914654d18919241d3d02e9762f44cae211f3a4718c711e698a68a693f20e2fdb50f26841886d55d1d2c0949332286b889d1120c91ae388b7342484c88392e221c5f9191125244885a1b62dc479230624dc4e9531a462463a5e16e624348bf24e5c5790aba169e85346d8c48860d25b89314e168911a635cd492b136464c699117e14d38c898d71362fd791121ac9e971174a9)
(k 9 30 0x979c110d1543087926e544174308d331a224d0869152ea864b7a2844e8c68e264427e5848f84122e54c978aa1c4308ad28e284548e113ac486258d5e43a5710a769452559122312989190174a3484988db25e41c74839c48cbb1d617a8d84d9ae23e818188bd41cc911e18e748708c22a8309a62bc4dc891d501a4c48388936a488b09521462dc839420a11c61444d919634448e11527441686521a2ac63a922dc2a8a90c21c43c8534846b98907b48c21a5b8d247c9b8b0a5e1924d85191252426ce90c741c4fc8189186a23c978af0c22883082c9d23289108d8d2325310a91927093a1123a43245b8819864e84f9a64fc584bd1671d68c86389d232518275c15bc31c98b4a2622751305e89323634c8b89fa321e45b8d21c4bb0e138c5495aa6834845da529a488592b21441a8492ae604699490e21e4604891ce9e83090d1a62fc9908c9ce2ec398ab22e5849589d15243c2f49e9a62624991f03ac4598e1cc99186684709171564c49592752431ce317e27604731c154bb50c2f489062384324ab26211e508a18bb38c31c6d8e329a4c55707594249c8f8d31c22241a96113245d0d0e11d635c73834a9a49ca907394d2be9093123e36c708ad274b711727e2f45d8c912244c9393140c12148ca3a8640c93890aae23e9895111e23e4ac7095a18e2f46b89d15aa48ab12738c4645fd474f424287a7611f2dd8f12b05d92655d435845f94613b2e687957089a1e2b98f13227a6d8e32fe0c723d0314d57c2b52b13d4fc36cb99234649389091947c5844c94d35c3ac644911ae98a3614931c6d9372a2564389130a34f49f8eb1234ac2f44f51762c31c81a4e22e508939ae1494fc81a3e83821e3088b93b20e939530d347c8d95724222c31c9d09898e5b8d22bec488d2e20aa288a32a213a7085913b1c444827c692442b49909d06b82d4dc4ea925089d94713235c63a1a24e534a93a55d))))))
(br 162
(br 50
(k 9 33 0x63811d21631c9e9533ac8b8d30243087f1261ec1a4c31d2a484d09f0c4ad0e20966d88904e8e147cbc9310b223cab08795a908eaa1a1f42ce6d8830e638cac84109e52c9e9210621b42485d1162ac4988725239c2b4bf09d30c6993929c4b4d70ad0db1a62fc658d71ce26c9889f0db2a634d2b2f61f46552d0db44c8e9d213a619170ba8590f1a62fcac94126644c8d9731b64ec8e84d2ca4b43a4930a24f4619992e2b09390e209d1ce5f4690ba35c8e82d0c20e428a4229c384ab21a5d846c1898e2fc229512063845d8cb0e267833c699c22648d01d25a0c43681505a174698990a229c558cf2441561a42348b9ce2648b14314339c3f88ba661d6958a19161d687874aa622e32c42c8ba3e54c969a61212344bccb2a6898a68ab4349f12d1ce4ece3086a1e47cc30890d30cb18ca70e219641cab0fa1324e8c309a5ac1cd2d09938c738388e72e25698e0bf14345c979732ca1f49487f2ec1ce2355f2ac69834cbf264274558bf25c25c5591255c1ce468d34ec2accb09a1565249b36cc1)
(br 76
(k 0 0 0x0)
(br 34
(br 84
(br 86
(k 8 27 0x10347c4d19e21c9f0c62063d8398d30831349309f744126399921c63ac45a764f424c19cd314340c8d07210e9488b88716c694e1027c6b1cc45c2686a1c6678399260971c45f17631c3d88708e2e8678bf1660d6388761264d8438b719e50845ce3136738598bf1424781c2678eb21639d4109599e508c219e34c738610c15c54905f91e40c4f8a10c739c6786792609660840c8f1ce5d85b88f09b31c5da361762dc5f83992669823c43a1e41c23ce74a44ec43c931ce23ca088713d524a59331572fce310326610e7592b1c62844d8c11a61263889f10331c3b0b314943c81867a2e4fc7592f07651c8389e98e39d530c912131c9e8bf20c39c678bf20610311cc723e26c19e438b72cc2cc13cc924c2fd130e318e23c5f9763f8d23a412132438cbf19131c439291ce182898611a4108291d22849d)
(k 9 25 0xcf0692cccf0da2744d84692647c384c92168d84792e50c7587593e39c16626c8785f1ce56c42d671c64789488f47c43d2d069274c70c707e558968c935c95825d611664a44388d2fc1e44d8690e239c31c9f2760ba26c6b99e11a1a49697321c5582f9426c435c8309491a21c4d89f28e25c47881aa650ca58fa0e2234bf067abe5ec9d8871ae234558a112917e388da0ba2fce10bf0212ec9d41c40c4849e8db31c1cc6d08f2ec6b9a623e0e2349070ab0974ec23ccf02a0e21a86386209a9688f8bb27c9c8fa236498a08c22ca9e843ccf22e3249091f1ae468468968c69b11166446911a3e89c8b624c9e9a60e229a25c7d39c1c44684691f4e49e96610729abc9420691d616d612fc06ab093a0a10f24793323a45c9e8212724ac5988317e7096e12e14216e8f9290ab39c104bb0e72cc1c91a12e4e85b8b20fe368458d216e3884392f31c4f84588d18e1fc4b9c125e11a738d32fc0da484978bf25244c8d04f134c88c70d21643891e1d68389b0e30724a4a192b0da2cc8389b02f91a0486ac4b0be26c2345d25a704b096b20e5f94d0ae6d89689d9ce4fc1566da5246c6994723a4cc9c889a561ce4ad4b12b07d1161c43589729655c59873ae629a3e24239d171bb16e5f49c94918e474b39910db52d0709b09b41c958b317632473a5ea98971cc4785704246c23ed091a4cc5b4b31922ec174ab034ada7188b9294ac57c9596d5c44acaf9992da5c41f51f1ced28a48839ce57c1a49f2746342a63f9d63684d87225e252738ab18e47c7b0b9a261ac4f8bf13631c13e94a0e51c4a52b15618e8baf604f8d67588b15d36c8da860692dc4ad1f1422fcd35fcc116528220643c839765c4a490b0874ec31cab09b0c40ba5d9ce19e2ac4f8e110b1b469885a0623eb297e276504504c724c5fca99821360c24e8932cc47c4e85d0c217c1c89f11f23c5c4bf2ba0ba1f8b31334b41e4e11265b8369424f4e9))
(br 80
(k 9 27 0x12e10e16630c7392e11a4f9826941663e93a11624a1a4e88b10638c38ce711e22e6590725c6b8349864f4678ac91a384db0970f42b4e90971e41c4ab0691b6084ac88d13e11a6984ea7e324748cf1ae38487879574308608710f211632c4f92919e3e93d05d41c242a69ae29a1e860a1a18423c869d20f620c8687d0be18c6b92927423c22e2e93e4d8608e33246641c66da9a7083e9660b339cad08f07d36c9786da0e33c2ccad1ae3844e91a5d844c36d0f23e32c9589da0e2a62ad1704f12e6998212e3250d1171ce43cb31ae1e41e82499e1854b10710733c468679ce27c438ab1591c434ce91928186986906987d1866086991e32c8d9b120e2783d1ae0648189d2a21844b8cf1c236881897a7e544a4865883a06738b721a1822ac2b52121a2742ca3e12b41c5ba1e13e2b4d305d11b20e3e8e10c31e49e86111a296699b615a43c6089f2b259827c4a48f1c62acc11c22744586120625c6d0bb35ceb)
(k 9 32 0x104eb1044996614c3e91a23c1cc9b0599ce50c478b738c6184d9b62ca4b81049f13636c6186d17409a4689b0e4c125a32c8183d29a1a40fa0b31f44b0693242a89590e2fc3f98203483e0d2258c913e609712dc2cc6d01f47b17f4acab8972b21662a83da9a1b4c10c14b4b8ac21761083981f2b45243504bcc11b639c304ad23e41c690691929686d1aea981b5492341048ba060d2a093a0c11b61344984110e20c3e93d19e5eca184f1a4398bb0ba0c41c856a066384d8ad34c31c368bb01acbf27c15a25c312cc348a992f31c2ccb70b30da9d90d05693e2696525a0966588f0bf26c3242b4e70d25d98216626c7d0ae95a81856a7a33c1e8e207d0932cc4d86d8e728e41d5309355c24c4f09a1b4c11a631c3893d19e40c5107d0a241c1c89f1071b424c7118e126698389ce1822743e9961829688fa9a40c9e9560a983e96e0e65f94b0b750c1f4bb1560fa96969304248832824e93d2060f4698350ba1c4590ad10321c6b8cf2b24f46d8bf18e0841a84d1a61642e88d38425e5d8b7049324388c205111e35c678d316e1b4564710520e42485920646a7216e36c5f8c71e403096e10736c659761265693a20c32c7d1a4b885106d98e7082b52f20e1642893f2ca5c4ac93b28e5a48588b23e39c59a060d22dc4d85138a5948e9711c25f88f9ae166368c31564f46785d0e234ce9)))
(k 9 32 0x63a1a2ecb713e18e2c84b8e124c2ec870e92fc2dd21186112d89690da348511610da64870469242224490890248bb654e09692da684be8d2a48352740547d0f21924685d2ea4e4268311a61431c209d2063493e4ec8f893116322a0890a521910c426ae20b731c7191e18e1c912292048e701898e6488f99e062598449212340d63191d0821ec9e94911a0c72249f0ba52c2824497e124599a605b91222c8e8210ba639d20d207431ce92ec3ac5d85f521012224948cb31c1348b07208931c5f8b719e32c738971760241c9495c4790e909d18e348e726247c4988b11a2cc20839244ad0b788727c47c41c658db27c31c4395a4b8568b717c2b486a9611a18e568533ac0692349712616c0c9430ce5985ec4791a434449860932b45b9361640a40523491a3685689f12e488244971f427c3687f16639c32c7192230c4387b1922dca706d8d227c568a70e31b6599710693249d08d25241c8b92b21a2dc2c8e314e1f41b44694915a448739229c8af81d8590ae41c438630be4e86d1290bf21c6187b0eb23c9f0e7092434a68510b246c7197327625c8310b1c65389b0db24c0d45d0691c427c5f95a17e2dc4f875a3e36c2c86d14e6985999623e638468fa06936c658ad2247307481d2745b8a719617411ea493e27627464a1a0e4388349221491a4591492b4bb3042dc244c71d22ec189490f234d2d))))
(br 84
(k 0 0 0x0)
(br 178
(br 60
(k 0 0 0x0)
(br 96
(k 9 24 0x21c74b4a23438c6da920b24f91b3120841c8ae8bf1a4869b64bc8f8bf14629c49cc31ce7442287b1569882898e0721fccc89e9b631c4f90d2621342c82114e36828a9a6142bc8f8671a640c7389711eb88bd0af14e644739310ba15e29c73b1a664a48a495604aac81b4410925185112e1ce468fa2764e4c294d0f6114368212e20e4a4861a7a1e8b097121e6549e927042624a986917115e2fc518ab2064f48f0bd0c4368c307227cae8e330a968b38164438819460c657a4e2ce95836a5e9e893a3e40c5f8eb1b643c69923624839a525e9685f91a0d64d87d02b8c729d4312f272b089f8aba3e34c879475c40d6368368ae29c6d8c752418e518b083998e41ccb10b0ac52ceb06b26c28cd31b65e852c5186b2f455a9a4349906d08a144ac94d2724349e8e20bd4bc28e4bd3949c59d2b14750c1a55653d4ec2e8ae9d217a8598d0124bd0d217c4593b1d250d3d06243cd28715849185ea3e17aa6834891ac25a471a5a2c2264a68beab2c288b92f27e4ec9c92718e06431c2f10e2f41b53d2c653491a9219134a9693f2c23a43888d22e46d7115d43489)
(k 8 28 0x4f4210724e42369e86b88793627c758da634a488f0920f46798e7388da7657cd293f06d4bc8ba7a26cc69492bca89324342e2b0956272584286b086db1244ca98da32ca886394615e31c9b0733ac4e4ab06d34c86ab209b21c3592322654c7587311b10e518a708f11626c4f95e69446c1785b0e621c7b0c714eb186390621e09e34c5f95e20c3d0941ac1eca70c221e22c9b1042ac224c70d30f44b8ba19632228e969490cf1a63ac250d31ac1251b21a4c94134a184988fa0a995d1849907a4c42c9190c61fc4b88f1561744f87d0491a630c758d710632c4d8ab4b54d05590722e21cac8cca5e46c6d3125342093904a7084b461282564c495111e1f431813625c89184e121674846c3988b0a73ac8993233c618d717e23c31cd308d8c763c208bf2bc2bce90fe38486831c892ac4e45908a28831c470d633c6987d1c23a46906d0c42acbb)))
(br 50
(k 0 0 0x0)
(br 170
(br 58
(k 9 27 0x2bc4b0da22cb49032c2534048b332c4fca68af20e638612b20c74a42652d28c4381326591b146948450b238c4d8f20a398e21ca591316e2bc2294d4b5812a20a1a464ec8592716651c38c6b1075349908256446887136a484a4691465243c9864c4a0846c4a4cb2648688d91a39c498870f238c2361e43530c1b6369360572cc7114d1464e84ca9e1c21c430d4d13235d0706d17436c4b8869a62bcb70579321745993e5089b8a72624f4949712c21743888f1c635cae95315320e518a193d2524c4a08710fa2cc4398e2e2a685050723e57c4990b27a4ec478d71c639ccb0b32dc31c3c91319635c538a1049c630b24e8a11411b4af434234738cb45cc90518a10746991d0da4c4ba93d0ba5341892215e30ca69124e443c2ccc70a10b246c2496111e2444e8418da53c244c711218e3ac9f21c28e9f91741c614b996129a46c6192d1c61669e8eb44c44c718c754c45c32c4c98e5245d0e30c90e749c718b731c3f8939a644c47ceb0c719641c4b88d2263ac9f28c11a418a10b21548b8a71611c64e48d92322e29ca78c61864f8710e332c30d1f11f3ac21c49ca331c11a7396614921c4b91f18e698639271ad2ba54d3d57d030368af12240c878971396648f1a606d2bd1b09912453c9d0995c4208a191b12e23c3e9460d34f4b32921a62bd850a3286b0825cd304950c57912146234e303f97d27a46ca32521cc4b9172be61465a0e12228cae98e11a15e4b93125a23e1cc8b88d15e4c8b093a13a3e88f1571d6224698af1465d4968312b2534a191d2664fc8791f02223c4e94235a2284751b66447c9693b11e2bc228a34e4b736cc1)
(k 9 29 0x8d92d1310695047094f0da21ac49d25f4ac898b325c44b4bf0b70a33a4890b89d26581c4894a41a441ccc8926482885d9920b4968450d23ac489075342ec8387f23e49cb885113e28c2ece114e30c75a924e823a5d8eb0b24a4989925c46d94911e144488611592247491a4e4698912e2664af9171a61ec3487d1b49f8590e72cc2450d126084228971925245d8b712907339c26d1710e166719272061369b85d8e32725bc6d8699365f85ba362ba0db22e49c51afaa497123c5740489127a4b847c9f1b63a45851d17e0ce4d89705140ca4a1a13e21c5f8db05239c17e499c623c4b8491148d0512ba638598e72e22724f92921a0c4988949265241087b16e324a70e22521d50557121a10e2fc469311a43a46d07a1368188192949c2c84cc4d9372869188ba3e1fc988639033329388ba9a1b63a55f5249d30409208d13c818da292868518e633a488b70a4912349821b6012a49760413042486929241ccc88b18e0441a81d1963a42f8711c2188649491f46344525a2e879))
(br 134
(k 7 22 0x7f33c8e8cb2c25785098625c9c88b1d62b2638d70fa06d284d30aa08ba5e2728d97a4ac919132ba5446b92723a4882646113e3ac710990892f4e10991e44dc6b8e725e26c6392b24e544b095d2724744e4eb0e2264b70991032845b9272b21322486d0f24acc90a116e2bc618eb18e4e4e3)
(br 94
(br 99
(k 8 29 0x391674e46992245c5053d2160841a8410921d656832d2f1a4b888586915a1252b09121ca4873a4215a216a489129e2dc4dcd324e104c292b10b4b4b095914912e3250709111739c83a7a608298832ce41ca18a72b25249c93d1366d88f14e6084915627ccc9812e24e4b091f2b250411e8583492113e16c91a4e5056d25a24c3045113d34c3f89b40c2bc5389f16416e348c9082164938350424f42a9c225e32c3d0579820529c8da0d312e2443f9821461485590e11e1acc909f20c2b48f8b71365649693d104288db1c21655d0e70c6324108b71432b461064a5e32c7093d35c42c458539b609222c4b9861063988715e06d14e36d2f384304d30c127a14ea992612e41c3d92b1ae20c3183112615e53a3625e12e9e99615e34ccf10711e4d8858eb1a632c8d92224e39cc593d2ac2421acc111e47c45807a82174439712b489)
(k 9 32 0x6988b22e21c818cf1861fc5989b19225c892260949987b10e1641e8b30fe1f4a68512425441f4579924e421ca32d620c4d89346c46c6d070a3620c498c21a660846cd328442c459ce13e2bc519220fa29c12e448d32728d8410a21a43f88310e15e308930af26c368c113e1925184f92f22e508859ce0e73ac818509461844dcd30d345c568c30b735c3046991633d530cb1824ac8b922398898448d319eb08e70d316e9b85b87a1fc858250aa07d39c42c97a4e24c538af0af45cb083e9b628e2898225e34c910d332c2bc9b093a06585070e70f6174498e11b629c534a093925e24cb720e45c678d7136a98618db1a632c8b85d15a41c4d8e128442c6792720e34c5794608940c5b89b0fa42c598d719e32c2bc4f4e11262cc4d87f1424e45185534ca895d1172451b0af0fa6491e0399412a64acb72064490b06ba362dcd314e20c36c9b19615e36869966122508578c22723f845c7d20628c6599208934cad0e720641c6d9492c262c3acd304b95d44c9392b22e5b88b96625a6250b304ab))
(br 86
(k 8 27 0x13e24e384348d32f250d031661ce64aba26463843982184978a115d45c47861a4643a4e52c5191927c0484394e1c68b89b0e324c31dd10c21e44c82164c98e6588f95609e47852c9933c27c4f4e328421631cc10a130c1c9d119e5444d861232504b303114632c8b04581228c31ceb1826988f9372825ec8c8995c43ac519c2a48a0a3a0aa2e22bcc309f0c734c27ca99d61a64b84790e23eb7861a6e186898639c660831d0312e1a47111b312558618c733c1a41a49f284154b70af18e23e699661663083490b2262dc6795129218c758491c63c840d4d14d4bcae9271274dc40d5127a15e24c8b32521)
(k 9 25 0x7119626419621ca189b08f38453a062063c8b308f1cca312d22e5b8998b35bc44d3711738c1b43106d94629c4bcb316e7584f4a33241a4910ab07134c9f2840cf26438ccb1372ac46c8f17330c525070b313618d4d0622b29081850332433c8e8b3084484b704c8f24f9425c4b087d0924e44895e25a458af88b16e0e64f4b31990c340d2f0a753c3ad2b19614247cdb04bc538e634c73aa60244493e2261b639ac210b36c818eb28c3ac8195e1ce256758af1961c481a0e23a9384f4eb12e4e45386d0eb41c1c50310349c36cd310b1a69b86d8fa24229c8b09f45c284cb12f23e45c5bd272bc112368b758436c69922089484a30532cc8f0e727a23c6d94729a45c5b9711034b4584d312752447ceb12d2068985349f0da36c738a72564dc3fa42242bc88191f2cc4749092d1d629e3e8c324e8595624210e284a591319222e5590740c518550631c423cd32de1fc9589116611e5b88587396e41c959332066d9c66089329c1ac690e236c438af0fe20c42d1f11f2ac2bc8f8ab39c13e25c9c8d209eb89072dcbc83502dc692246d8872e2524578a31061440481106a478859660ab484ac8af272664c48512e22cc7d11f12b14685891a7225c47cd31495645fd1709791e9e83e92f2ba9391d26417c4784107a20cc48510d211c088350fa0243585915e2cc4d03989709728c29c25c9f25e5bd0b1035ac50d391430d2938b094d2722ac6db4215e9e9122cc3f86227a648613021e4c7))))))))))))))
(br 115
(br 106
(br 99
(br 133
(k 8 26 0x255172a651caa8a2ad62626d898ada22ea48a3056a2e5f8cf23e28aac88ca7e2328792714512e908a289755c23ea2aca32a9184b8ad4a42fc4dd315fc5f9461cca997512628a598ab15a43c898b5a62246a191716e2864dca299228690856537614274c115924250cd10ab97527e50d4922e7088994532e9485d4ad1565fc4e95310e2aa5d9431b62dc4a55721e45c89912ae82b5436244ccac89b2be58cb896d29268c9185124227eaa89fb1227ebf8baa4e1363ecb49551b62f45b8a30872cd570d14a455c5199e8e89b8550d11e48b8db28e28ea18a4a6610359cad11f28c4dc26d2357451c4fd23624232cf98944c51d5513327e908688992ea524a293312222448d5d1cc4fc9092e13a5744d85e932304aa92131234456a52136122898cb0e2294b89214c54d)
(br 145
(br 112
(k 8 22 0x14729a9c94126649c8bab64a4a186244587e51d5513922acd840d475ec22c81a3a5ac1461f99617e07e65a7e01fa72d286d2522d48a9a209b51c5b8bd43430a1f97629a294b79152522d46889d15468c5553917649c4e4ba97921a51c510bb5dca1873126a484654d15b4e459d552a63324d84aa2e0528184d8b52ec2744c8da232d684897a0bb5545549d5242cc8f86d0fa2945aaea29a2745514d4a45d41489522a1b49489b0aa2950d09c9361848aa8eb985985ba7e33c5187f21e079254bf14353c688910bf2f433d030792ed5d)
(br 91
(k 7 29 0x4a5293255d1760a653d4d14f504cb84eb0a4bc8c82c895224484712fa2baba84f8a313c25e4649d12a3084e8891e426c949a24e44a44d95a15a578568ba92a8e826cc9095305651551122bcb50790fe224ca9290d2154688b54341d45754145413c3b92f26e4c4b28318fa5044491d2722b48a8b524e434e907d1cc26c4f9290b220c478b52624848c83d1462bc28cc10c25e81e48926248486855069144a5)
(k 9 28 0x12f5b453427e5dae63ec279571735bd4326e10d27e4d95b09ea48a18bb5944fc12f26d4d2aa39b961662bc6116d15709b1d290a862458903f67c5bd4716d26e8185249b27e0aa50d0d10d17e50cc284daaa254a3af65954101b56d1d24d90f10f324908c14c415e2ec9b20629426c5d9475ec5cd671164845f8fe4cc4bc899372f259455d6d4544a4a18fb19e53426ca30992cc5d8bf0e92865e87914a304099314e4224608a52f633c4c8bd12a1848a97d17e3446d90330a59c1f84da4222aa499f4742724d8b6a2a136949312b408f2b45e8cb2aa56c2086896d3dc988c91762546d9210bd28c5bd43143176a785e8992fc9b182ae894aba23d390ba141554bf13922665881b162ec9987927e2ae0cf28d755242fd8311307760c2f93f17a7d82e6aeaf64ccad8bb0bb594951031551fc4dc9d17633c9f98956462c4e5555ac5d4aa85ead6908ca9413a40fc94b262063a4598a49962067da3a051aba15c912521c45986917e2d4529210753245d8cf1d29884e5531d2878a793f0f63ecad8aeade16ab28bb0fea189f9934bc1a355d4926e614ae9632ca3322896f2aa4fcb58a4a866246899124232451ca18bd4a45282f5652ba98a1a29251c9b96f2ba2ecb29532b644cc893f0ea22628d412d64bcc4a2a9386d88e9664fc9091307f26cad94914349c4e8c9867ace8184e99623a5245e88b2ec0daac9490895f4184c197d5d46081d19e3451514d17650c5f8be0fa55d6509b14930a4c84f8f2304499892f2344529434e519)))
(br 125
(k 8 29 0x93a82a48791ee624b88a3a3e59c6d9530d12dc348a09153a421c5ba721cc5284e54155449cafaca14749d030db2ce69ca994f2722b48a96d13223e15693a8e33d13089a3e1335055f53455c47cb751447c2828f96e44c938938da2aa689031c4504a487f2be20c598730c92aa818cf28a5c46d874aa65349b16f0b749d4305291516e28c5ea8e868a09274fc13c5946d9362b45e8a313a28e2dc6110e132c08c9044ab25d850cb725c1fc2d51323e3247306086112e2ccb70ad3442dca30ad6243c8871924fcb6aba1b62265b8c1192388a19550ad575274a459c09e3e96e1223185aa52167254690e621a4d84b0ab12728c5d10e24ea4817abaa4e136ac94d2ce18d031333dc4cc568b33a40e6999b633d1d)
(br 129
(k 9 23 0x113093af63a9190ab1375cc99a4262cb584dab628ea984d93911e20cb595b45c464ce98b21a3a4aa9892d6534ab9532426d853c99937464ab90d2d64856712124e36c9995528a46543059a6613693a3a55ca09152d24e4908592be11cb38c91263a96b0909360ec5285b2d62b48f09b2cc2ad2728a2fd2f12f23a46453d3324e16c559c208350c5f91713649cbb05053911212aba8cf17655c8b89346436d43057a2a45d2f14d62444d0d2ba5542cc5fa3a2264652103a83a8a2a391917e17cc58a3b5665cad89b9ee2ec68c8e992624aa89f0bb1d265cc491917a908a51264d826d4910d17e4bd592a650489870aaa62c484c912f2cc474a7ad62aa528ab1130cc9ba4ec98519370ab0575ecab873146898f71d226e9098b0ab2ccb383a52731259c898a356c4e483126242b5870883083505330519365d8a093336c21a49c1d1261363e94912e2ec5992115a5149b89092757c479674bc53c4887f1c23046896b15a59c419334757d)
(k 9 29 0x29ebf96e9782ea2e59cac9690be0e604b0e64b99617c2b4bf0bb5ccbb8af15553c6549307b117464b30a096e564b493928a5589c9733dc1fc5ba629986594628614a484ac8b72cd370bb06591950d2f2ba878474868ad24259d431823842d84b12f43c648ab2b62fc9b9174a445c59aa62865545d8b321a1d45244b13314c5549994917c25cab192242be9371552fcb29152a61dcaea4e2b25ac3f8931ee1769793622ca38938a32dca686314a5b42e8599c24596f28a0f427c4c8871225b40aaba11648498926116389331274bc2791504bd5b09351c5b2668c8708fe15528c2b4e950c22d171171cccd8988988a1a8e9c8ac89357428293a2a22ea2827527262654b716d534574e115d5c44bc3b898aa63984c89317a2d4336c9ab2274458b70ba3252904aa9a17a8aa3222e2dcac8a512a14ab890d2ba13229a435a14a41329492622a64af612751c5e8a1a529093605f3264a52723e127504b728a1292dcf712961c3a428cb74c42dca9a5e2f28c8a395d5bc998274512324a5710a6aa629a8694a1296249301cab21d449ab623221a9c8ad30a4cc689291744348ca4214a8b95616e34459d290b75148b8b893616f0aa50d2f4344a58909ca1a9389391f57445d19262484cb44c53c232c984f87311e5b93347c5cc519961968b88b92f18c2dd6311f1412dc2dd2919658c8303e95622a5786313a0612944e8e912a5b93109d5744658544c4bc54d392921328c9312865a43c89519229417a55c5ba2639839a4212c5189727e45c9b1332524e44889914a28cb69171192bc5da1e17944c64c9b11647cbf119474db)))))
(br 123
(br 93
(k 9 22 0x14a28c5385193e0c64d88b14336c28c950b50fc2d49708b2b416a528db092274568951c45350f0a54e41a4878731365e84a89b2462464688fa8a0e2bf84db124c426c1f48d45426c52a7213ea185e90d0bd48d0f08d07e206af89b1968b8474a30b22e638c4589552498886a722744c51549c9104d97a1466d8952dc908558fb08d28c4ed270fb2dc4849394338c38d0f07d93a2f838c952bc21ca707727c24e9cb0a13e48c8197e608e32ba3e8fb07d92a2494f08e154418cb0e329c608af1370772349d08328c1e43e8af14cc284697e27657c978e315e32d2708311648c4f8fb2dcc90a6a422429791512125c2a89ca4e5744ec4488b2dc14681a8214a5044a89143443490a3a2b403449d5d0aa0f45194116a5e9d215a2465e9432e257410e3b9035ac245591262dc0ca4893e28a228ae8b209f244a510322e3c85650317a27c3c85916e2485e85ea9227ca30a52464585e89f43c1e44b87714e4a49789b15a274229712d4e1)
(br 96
(k 8 23 0x8302ea2624c4195636c57d1f11756c8e85597e2269d88195f4dc25e9389d9b6206c284f9272f4688953ec36c5f93b1f6918255750e24c46489325248c9f96b2ae5343f9170b53446d9c60e6a78e32ca5792725212a3888927212689851a6e47c2bc83103264988bfaba1a24f89d16a1467d94550c1fc24ce19c65389089392f3ec8784a8bd24e5789323e11a2f4ab27e2fc2aca72261b620c16c950c629c718bf28c25c8e94527e5a836ce31f649c9d09d27cb7)
(br 90
(k 8 21 0x14e4bd4513e6045153723e5bc4d88b16f48c1c43455530a754c087913248d2903f8aa8e33850347455450d4919e32c50d1714a4a4a996b27e93855c979a25b86891d25ea8850d27246196979291171e44c8a191340d65048a2e9888989d9890ea48c1c97d0b224e949a21e4498a31564752107d2061467d97a25225e2580e5275244a5551275ac18d3b1291c424eaa96e25e498aa94a196879410e345c49d5114347c3ed37159282898ac92f2ea1d48e9a10a22b2948ab2e252434551484505314344ec4bd511030fb5251d16e2d68f9271033a449d1710319d55d4115b23ac490d1031d2624970914c515)
(k 9 34 0x1d249c3ec9b19621aa199f0aa18417a55a66514879210e220c498d113a2fc8984e9c613a4584548e95d292684349962f4448e9226294ad15d0e64b97f1f617c4792114e20c4989b2f61643886314a6588b09b09b274468a536c344e321a44cb71171e41fc5688917a3a49f0bd0a74747191717e4c4909132542f4a195107238c938a512a51c5689f17e44c4d9321c623e5ba4617a38c5591d1061dc4589121e4549191322e2fce112709f12e5b88713212e2945395a4347d8db32411d072484b5956a78db24620c499791925244f95b14a13eaa85fa2659c2fce326e344a1a060fe49c2b4bd33c0fa4a85f8fe29c978fb2b614a4d8528ee2721cc4d9b6524678cb15a2524383e95617e4c8868ab24448cb68a524e4345051d0bf4cca994d28e50c97a060a52fc4a9c20bf09b1fc67a4625c979330ae87250d2704fa4625c97a9a20649c550911842fd2912322a2c8919c21328688f90e0c236c9994d23e4a44b0531c20128687f2522e83e96e26e0fe2725358926e27c7d08f15c5f84893629c4a9a22ba1449397d2a256436a4228e5685f8cb21a1c2259211b62dd1d070aba7497a5188b8d10e21e44a8992924344f88b09392122e15a918bf2f50314a07144cc913a29a4544d92f24649832481a1a534a18be0bf12245d1320617e68897554206a689307b2fd3309f1a210d44c9514a274b38ad2dc3444689d0f2194b989514d2442f89496e2648a9b62062fc909291924ec3093316e36d1d1210994348193111612c5293b33c2344849ca0624c708b72f626c5584d99e25c830db1a2384748991224e428d0d22a538908ad21a2644890338caf))))
(br 93
(br 116
(k 9 32 0x81850c8194a2a86d4592744b88192a27248c8f93e2b229c458530521f44b9b629e28a4b95523a9088e9210f222c4d8fb2460f2274a28fb2ca4a89094340c47490a4e0a28aae612647d5d11d52433a909492ba2464e92721e0f48a93916ad089190328a474a49c216513a514939032aa3842255d5049c839242144611414c40b6388a50951f49896d2ca454ae8aa96ac48598309c2568112938db25e4ccb2870a9aa085521e11f225390ba0f4a49312425e82dc8f9312fa22d451c226c939392da5342c9712baaf9430e625c9b8af24e16e6b88192632c2548310e14a458410ca41c5f85c4a526c6da421c4254b314312149ca69331f641cac893093a429786da3e07e22c498e12b25b4b98bf48c9d09d246684ad92f2864dc9987d2ba5648f927103524438831664c48e87a08716c878aa11d1547f1232064fcad11229a2620fa9daba0944485d0aa5b45683d2f42464ea2a3482245a85a8f21ec49897154a185aa062821492104588912e528590ba0b46786315e28c498ab5cc1e47d22a16ac484917a1123083d18d34a0e4d0971312094558510f24a95d43436c8a9510b514a868868fe16a4345110d25c4d881881a5e7088fa1604a94a6da3a12e36ca890f28a50c9b8e123e4349f2622464758912728a56836d0b57491)
(br 112
(k 7 23 0x5b945294591e4115ad0921444888b8ba0cacc85a83a16a5187d1452344549d1121591155d0452b42d4598620bf2445bcad0b22ce518b352424651a1a25253445c948af266474a68960fe918b716a5e81fcbf1a4224244288611f48c86915e26c5248d10e10e4e8bf0bd2b4434b30b321a5285990d1e45b443ca545d2f)
(br 100
(k 9 29 0x791f49192723e4f9070f613e5b84ed4d16e3b8711430a64c44590d2a2538598e64543325149d91527d6b0a720c0f240d2122a4d8438a72fc12e2fd213324348a9074bc50c50c39a8648ca09275749890b67416645d5d6046741907728a3c9191272aa29c691734bc0923ea1a12e8e81f543232064af8c153449c47c938c11f56503c93e22c6086312e5b8485450795748b8ae91727c574bf1454bc9b0b708a29c29853853a5e4d82e9822428387e08726c2c8538971f421cb30a71cc49d65073434988930f40fca683c8a713e26c1a4512e216483aba2626092f07a5948c94123a1886097b0949504a8a640c7d88707329c8e91528c22e0692903f0949895e11930aa284f92a4dc9192716b25e094a1a3a1160e8311432b2286a0a1a28a909652aa0691558911d28a148a288c8931644689b2aa5449399907d2329081f886b064a82a94e0aa1886da82b98564550f4515312945a48789d84ed5d29a3d845906665210fb242a289087b1e4a996d14612a6d8a7a16286948ac92126c10ea0a2e28a4649089b2fc2528395123222c6d94e13611a2ca2a0b21545b8db4bc9d)
(br 96
(k 8 26 0x438558911c642cbf14e1143e83e97a0f612ca316713e1464bd0307f2165f8bd08a2e84655905d4749502594622c4382597a254b313109f2cc979261061fc3993f16629c4585985997a31a8e92a14e22caf143624254930ba15e4f89c97e4c42fc690bd4a42fd1748c4644f87d92e20c2f8af1161a44495528a1c44e96e05b8823b89709708d1a4bd04a0cc8188b05eaba40c1283d28a1c45589e2460fa3b89725425cb587229a6b84a93e2d65f84a83917c5342ac252bc49c8583d93a4382752914348c48d6b20e498838a314e2e84e9454bc5245e945475212765f89f0e25344b89314658c3f9532524745152f20e40c918e30295b44a8a291d46414d0b0970e22bd4305325e42cb30d713a174389392522ac5788a12e0b763ca31032ac5b5070b715c4989109742caf82ba860e3234af10722c3884887a2ba43c9d1f4db)
(k 9 28 0x28c2e97a918ab10314642ca510e24e26c4695d2fc66c8b0cb17e0fca993f0bf5744b93e2462345294d17a8b89d8a0ade68caa88b13ebe85583893e21c4357d14a50c518bd12c4fc4392f24c2f43184d92a294458d223e1463062ca72474a694362445c4bd0315148c4fc8590329414a8b9030621a42595d09e28d4304ba064bc5189f63c45c6314d2922925691a23a57d7d056a4628cc48870965e84392f26243c8f9260bf48c255414356709b0ee19626c9f10d2944e87190e24e0ee9789b40c25c154a30f2274918c616a40c528a328a274539555cc20c4d91613e49c8f90d2fc2f42fd276241a448cbf10e47c14d410ca4355d09b13f49c0e51d2a223e40d4525e2948784f891a4e43c529514349514342d5911f14d5cc5195d14e50c50d2320622e71891a0e29a9786349528a1c4858290aa8e84f93143c1fc91917614274524770ca1c43e83921e6244b931062468a2a721432942a8634341c51508315e5e9b604f0391a42e9224648e92aac9150ae94e27d230960fa5b8930910ba438ad11d21a4a425893184434a510d11d21cb511d22c254ae9150520fc439a125225c568f225e27c5521610e4e84689f2b641c8593315a2744a97e17e1191ed2308717e5290d0ce1152b45d2864bc48cbd12e8b8b98fb13e5749385aa7226c4ecbf22a0b71dd2f09525c7192928c17e27d6b09f24c164a514d2728694316d2a257c55886ad626c4993b07e50d2f17a0691844992a0723ec534a523a4545a8bd1492324382c97e2e68685e9234bc4749356425e5e95521a1545d12717a2b29789d1ae4ba0627614c4fd232664bc81827426a82a690b14145c4587d1412f48781cc954642821f94a2865cd3915d0a421a3090b23214ca496d0fa29c1a55d15446497097a1a2f44a9492aa8e84e95d4a441c4895d12e1fc5f87121a8a9b644921)))))
(br 96
(br 138
(k 7 20 0xa496627c188451265c45b88c9a25142dc49cbd44c48d5d0b32fc2fd3f13b21c2dc9f9c62da8e854d1357c27e8c95f2d64c44c52f1c611a7d84faae0fe8983e9312925795d07d8fea29070b325c2f51d36c4c471a2e13923423889ab218cba90727e2fc4393722e266af87125e47503)
(br 142
(k 8 20 0x2d21232bc732b647c8599f18952caf8bfa861c6296858fe2fe216b4a8e13f22c770aa1432925cca392f14348c9da9623e5b91928c52c6d9933ec3ec8b87db265a4859472be465330b72d251c3f8aca162164489f92138c4bc519f6938ba2ac3197d2b2324499191b621ca594d14948c5353b2162e65f8a391924e9f8ac8859221a4af93f17a1f49087109f2d41d4b315450d2f40c3ec49c3fa8646436d1715f59c859070d147c47caa8554ec565490db4fc2cc53a8a292564489452d43ec6b8b312641c4885994e9783448916a515290bd0aa8ea20c49853104104a70ee2bc389072be1a5210c926497)
(k 9 27 0x4cc4cc83abe43c4a8a707f50c4e4b72324ec33eab9432d64cc4899342c47d4913913e2aca5a2e1c650d3f08b1b62cc9d094a0e16e89899a5e4648b90b1cc1666d84c92138c4f9331222acba84a94e1669791f097a527d92e13b2ae24d391c60f46356f1214fcaf89ca3e24644caf9471225b4978af07a255330a316e22cfb0fb246266898952422745bcaf1c63f85791945c4fc4ed6f50c17a28d391c68782623990f13221d6f146858b89210db3445cd4330a1c623cc29391122a8b99ae1dcba84893e156af8af9432bd4b06da4252c4c8fb12243c42c730a7a1621c4c97a224978d713f2bc4f81350b2cc2867d9a21b62cd1725c2861cc6b973484b2899a9e2244993711948cc7899ada57c4653f055a3228cba93322e9c8919214bd0353493847c4588f0fa4683d48c839b64fc9087701325438c9d17e2862fc9f16d1c4af8a19471f64eca9a2623e4b85252314314690a06103344b50a795e20c5fa2e12324221c50c75234c28772262fc2521343b91a4e83896a11c4a9660af38c4f8ca8aba765189da96146948519f62b252c898bf10e5989d9175ac4a4598e327e624c90e332a4a45aa62938246a58a350c7d94e1c62526d845a462beb586d9f62e22c98509d4ec28c25c8d3441f5390389a24484b927254b75544fc16e518db4e455c5b91367cc2828d235acba8a393f5344a5071974dca28cba6223e4fd3b16d5bca5889abe0f41b68391f25c146899372465bd2113710e36c4a8a4a4627655d2114f5140f57f17e146b585ea62296baa162ae48c6491345c146a597f2de45c9fa862724ec4e53712150d030e327644cc594323e1fc122519f648c1ec9f0908ea6b8a4a1609d345292624fc8b82ad212462644f89507d28c27cd72f41f45ac9d0991a494939072324b30c92725248749d5d)))
(br 87
(br 134
(k 8 24 0x970d10a44996a1246d8610d20bf1b61f5732642d4bd08e0e32d4b709714a6484c8d112645c6d9230fa2f49b0bf12e26c5590f2524dc8b87525e40ca59431a22dc148bd384166484c92fa454a493929a3a4708e315933c5b82517a2948d10312e2f4308499d24a8389792ea4e4978d10bf1369b8baa9a16c9104aa4617a898490c92da2f48a91a2945a87116633c7195116e9887b2962d46794f2b649d231ae2965188313625c9c86da1e1361d915098a964e45a54316e45490826c7f1c693a264dc52c26d134bc52c7186da2656c5289199e1326493b11a2dc38ce126e25c8b09092f49cab1234fc1d41323497a0fa5c4d112a184418689c624c5283699234a4684c99e1227091540d47)
(br 138
(k 7 20 0x598d131291859a7e0398f2918a326c55cdb12e17aa381b691a922cd750ada46979312e221c4e42454945c45ce909f24c558a08d109d2822b51944c525070b30d73244e8ac9220725e84d93217e998af9b6276c48598bd13b3244d87913b2fc33cab1495a46da3207f57cb50274a323c678308792cce112f3a503)
(k 9 25 0x40c898a320e59cb890f0e35248b92325216a9089505aa060da184a309d29448895344274db09184d87e4c9370fe21c5cd2728e57cb88a3a421a2948c49d21667081f89b24e385172fc2fc748b74c445c9186124e28c50c90a0622c24c9d92941c1fc6d90320e25c9493b2341b4b31216944fcb8a6217e41ca50995d4306818532b65d45b8711664ecd132417a4c8264bd06d93229655d131843d06892a5184aa4207a4d87903d14a264e90991a23884c91a31a25e254459592961e5232524fce10ad242264c907912651c988e30ea1c4568625bc3f1922343289b0ea33c9489929228e5e8b31412ae26c9f94b3aa524ad07f0c414a689c60c22b4290ad0d1254a38290f49884a15a2061848387503d4e4bd156344635131c64c4910bd0d118445cc9117484485470bd41c9882f5473a4484b71c609b33c8c8c948c48ce10299b6344498e11c625c915d4324908b313e1949f88320e614568951d22f47085e892244678e343c81851324c29710d126c4fd190c955c3f87517f1b60943a8a51c43da8653c9b8d72b65c4af8ad2da46479286998e32b64ec9b8ad30a1fc389512dac08b8a821144cd490d22467089516e242748991224ea9a0f23849388315a1a24a93317307e1f46d92114a598bf0b32f42cc690d14bc36c5e4cf24449c9706d9668b89989315a6482557b17e4bc489472e221c8391726424429c308830e65c4949a23241cc991c6518598831363441b4c912e166978678fa16a48853c4d9465e86494b21c2767194a0da2d44da420752f49517e2421662598912e56c4a8e324c41c3853b16b49c5f8e314a24c9091617e324db40c24e53c838fa1a4709171ae264ab0db3a51d)))
(br 90
(br 134
(k 8 21 0x711712525d423a5289b13e11239831b3a2f44ec915644e5cb0d717e2dc388b35044e4295413a426d4908924c1444844f8e24a5891544c86889b1c6448149ae5186887213c892d632c2292114440ccf17a112498710a32ac2fc5b8793a40aa6896617e4889909b103146448ab13238c564910cb1d40e632ca348c35cb307333c2444489b24c130cf27625e9c95522e12250d412be05e878678ab40c2fc9916628624c29123484a55cc37a8e9412764a48b90f23e14a9085b94638c970ab2a24bc544cf16e25c878a717e2462dc4c90317a27cbc9461392244897132a5288984f8b75645297d2a25c48a85f922554d110f146a184d8688bf1fc930a51551f5210931460fe558bf27629ce951c50531)
(k 9 34 0x1969c87e57cb595720e50c9b93303f40c498b996654c50ca090e13e7d840c5987e51849c6887ea8827293883a8224e8b9430fd3b1992820aca669c87eda828d730a45cd7117310e878b98689468f817eb9a2e50c9d95335a2cc5b89344c3a49d92e22e8589192713e345470e113a1f41484d122674c28819a254459468a4e6b44b8e92e2c48688a314354c4c818966948a4a621a214a40c31a5e117345c115a23e5b89311f51ca08388a526625eac89b28e2dd990ba2665f90b1d20914bc25e819a28989d9391c2c28598a707f2ac45ce323e9b88b26204e89a4fcd10625bc9889722e2b52919d22e4c84f96b1162744c8b895a24cb9931276a4a8a2f41e426440c9b2fc5389709714324e818a708a1444c90e2e23889394a2c65b8979c217e17e718cf292126978bd0fa29cb310317e2cc4389714a2dc9f0819332e226493893912b594145c10e488568f2114978771742642244ec871c22cc5fa0658c9484caa22465e9460aa2e6a8848d731cc4d82ad733845ac5113b624565290735142fd490a589b5ccc99072461584bc83a9625e21c7f27e2dd9f0a30fea383fa2e143524979172ea9382452f12622c3d0a31490ea5f4b38934bc9d94520e50c2ad3340c5444895a25e554bc8450da1243a89316e4a440c711c62cc973451d09f1271361f4b314e2ac49c5d28e54c4984309325c45c7f1122dc2fc4c97a1263ec871271c24c4a385d1262dca312f1f649c9183f9174e49983fa8a25cd10d12664c459a2612f0cf0fc7f13e2cc5053f20e156b5857c7f51c25e3f9462664993b09b48c1aea795b61c10d1d09b1a257c438bf16624d570d1936274af89320e4ec290430d11fcad15f1c24b85651312353c73123524c4a068a81fc9793b21614a2b927564da9b13026445f471a920f2a883f90b24e679850a524c538c89d255425eaf8ab2765242895112e28c9390b2462dc9d0974a42ac26d291d4d083ab124c521))
(k 7 26 0x4e83e94a20c4a8972cc3187b13e1d44c8505274648991d21a9d95329652449ce315742c9089da5e67889a9e29e6d8770ba14a26c8c90b15a6489312717a3f8d71d22241c64689d94a59c9b95b24e26c5e83f93223a264d70552a259d2f09d11a4ec8b2162b4bf0db17e5582729197e4bc8985fa8225e8e91505d3844d84ba8648844ccf156184a186d9f626c498891c62943c89d0ee35d47)))))))
(br 138
(br 112
(br 116
(k 8 33 0x1425b87d2724f42898e18461897112244c295d23a16436827e4e98e5991711327c3c8a71ae33c1744cd2f2eca584e94617640d3b11a13a1965b8cf2765442c89514e30c519321862dc275332bc5f84e5531395f4c48c4947434614b69074fcca8554c7474c894527a25c99849ae2196ae832cb32668b84fd2325e2ac4b93b40ca90871372fa51c4992330c5489b8fe1531ad1309b27451c9f14e2e26b9512ce4fc24cbf10328c4bca88931ae5584387d15624c4f9762262ecb708f17e2845387d13a2ac4f8954ecb5)
(br 156
(k 8 29 0x4785d12648c40ca31b43c887284558550ca1a4308be92229c31d850fa23441c9f07d16a598519ae0f25f93f0578da2462468986b0b30e42063b8c71749f86193618e164bf0c751cb50a118e5189113e4c8bb11732c51c8b89b2c64bc8988d2964cc9d81d64792f31c31cb30f2284418638fa4ec31d4514e19446a0609f31c7b95b1233ac46933276a987195628e23caf17635c658aa8cb4fc83828d2327e5f95216a23c598a119635c358c30aa5b824647aa62eca59070c740c398a8a6e5f44dd332b21529e93b23e5bc23d1727e18e4f49f99620e35e8199d2ac0bb59c6b91f1664dc9f907245192f42cc819552be20c5f94f14e5bc4f9450a34ec7189791e146839370bd28e9991f27e20e8b85b9960ab4cc758e335a32c9303e98e2bc5a8bd26e23c718b748cd1)
(k 9 34 0xcb48d5728a47c7b9652263ac0c732ccaa4612ea7832d5d0aaaba91a4e45c5655b13f47d410c711310d18e9195132c558e31d63dc6894621a3ac8b92713a4fcac84952caf81d9411231466393f4dc14f44ccb26e56d7f2062462464daa62ae2ae518c49762bc9b8a79d64cca29531ee47c8b9034ec4fcb38eb27a52c33d171c62ac8f8f72068e889a8e0d216f2f4a993d0f22244a9511960926d4d11532ca509175d40b41765e8922a4ce94125a648a0989664124650169521944a89127e234508b52ac26d53146634b194b246644b6b121136250316d4b42a2bab2a194cc85ea327148e99d0b52cea08b3ade2063d9170d1146658ceaf24fc5d06b0ca97a17aa09190955c44f4a95d4bc9172769b8b693a2ea12d51ca988d12ac4a1a1035d45d4a8aa64345aab205723d4514110d44c8b863a3e282ba95326e53c655b509d4640e41e4c95b46d54511a25a8e85486b27640c5d09d9529e864aa2166509592652f02f454a06ba8c923e35c2a4cf13e32c5f8b70e32d44bd890bd25c4dcd10a961427d6709ba2eb78ba93d14227a5e8baa8245c5aaa622ea286893a099a06618a3152614499670c933c8f8b717e32c99093137264b79671c63445b95e57462438ccb4fd07)))
(br 142
(k 8 29 0xc116e2be4fc2fd031b64cc9187596e20ece8e615f4dce90d8976344578ca2925185155f2b42d4608d115a4dc748bd1b628c4913b5442dc9f93332c41c9b17916757c688bd27e48c819512b64b52f1675d4c496d09ea5e2fa9996f25a51c8f8609b63ac2cd0328222e40c68a8a26636cb712f4dc7d8819465444b8a91b62ec6b8e915e5153d32630cbc8b72e613d40c9f9791b69d8eb12f47c6892d2de56c9ba0e33a35c598931d61869b91f1ee45c7d8a331611a7496d524ab1492664fd2714f23e504c48a7a5e51ca28f712f3ac6189f93617a6d89f97b1d6a493d17b2ae4bd3713f26e34eaba4e2ceaf8b785b95e47ca38550c657c4f9270c35244d8549b633cfb1332be49d1714f12f2a50331c54441c7f0db27c518cf17e2bc59c60a5a4dc5997518e3dc7d92726648ce3)
(br 100
(br 131
(k 7 23 0x13f26652c5786b1425a4a8a5e2ec142a9a0627ea389f17a312688b793345c2828194f0ee4ec4f93f2f2344508a927a45d3719935c564a0aaa133464b68ad312544e30bf57459c6895527e9685e85e9b62ed651410a336d1f)
(k 9 36 0x9f834aae4cccb12e5646c8af15a5bc18955d55304be84d98e0d144c99a9e24636ceb10d18e4fc609ee4f429ea08af2665b49f9f615ea8889abe18e43431d3d0cb52c9f93349c4ec9192754c49ca98e31ee5444d95b2b23ecae94b1b64fc49ccb5fc44c939192665b46d97313f2fcad8ad95aa38bea065141132dca085b98e4fc9996d15349c2a4939962768194555d310c4a62234619812d2564304438af29e5a498a4e1322662ed272462343fad626256898a8a24ea082d94526cafa2e0ad2a4608a31768f853851a6229ea7967186254bda7a27a6593323c23c1108f7444c5b51676645c42e239952a28a797b5a44f498892262238550a9a3e3f8a98899b62bc5d94b26c28c514a95945a4bc84cae24e92314540c53c44d3d4b422626d3d2f25b55911713a9382f5132dc54d3f165165564cc94f0a713ab3971362674b697d0608e62747b89b1d64c89e95211e56a321522745954534425c688f715322651836d6f1ee5792709d40c9f8bb5442321dcdb0ea21c9895b12644c6186d96653c818bf28a2ec518ad16e4fd411271421663ac2987712a40c498331422ec21c509465482e9361422cc388d11243049d08732627ab38b32625145095a0b32b4358a126257c6d9671821fc8f8ea0e62ce578c30a22fa599590ea57c40c9b0a947c9f94f16f514509322a659c3987f11323c5951f1663049f96e638818bd25a19e548b722e57c2dd3b13153c9f8518b729e2bd411412964b4cb13b0e2a289d14529e56c618af14e36cba95f2da29e1cc6195f1b69692711a4c8a0ab23450d4bc226282638bd8a317666cda97940c57d314bc6885ba5a5549e95d1411314bd5332a2ba7d89790d2aa684689032ba2ecbca46059946758fb19e47c478f715a57cc28979a22065d89795e6544f95d5449f8988bda46608918af1a24352717b45d37))
(br 94
(br 151
(k 8 25 0x1031a259d7d1192724d8eb2ce4cc609755655327e28eb28b2a765a444c658d127ea892d26227644cb49512ca4c527159434548ad165047aa61d6638c7a064fc28d6716c59c7317d262b484c98f1824e5592be14ea884c849d136bcce91f1ae4fc23d6715114223c730991ee4fc83a32438c48a313686853ca8a0647c9f96720e56c61881a1a282b78bb19652c49d3b16727e8cac62e88c82653d17b50454d5122e132af88d262be8bab1a4ec28a6e1531a256cb38cb1762d5512ca46498ae20f62ec465530b554450454d5140c565271534b431d6f1963449f8a0a1a918d49412624f4a89892d2594ac84d8b663c9d9331132ac4345196621a658c483eae26882ad5320e2646b8bb136b189ea7e0cb31c3f9071ee2aceb2dc2a69e8f713d20659d130ab41c2dcc7a3e262af8a995f5cc4cc2bc9e9692feb78a99ee4fd19089182d28a38899534644651f1572fcb989b2be6385d95f434db)
(k 9 34 0x2665644d8f70fe28c5d98b09b31c5b8eb13324e89863a4624e48c8f87f4344ec48ca946428c1b6a08971d61ec86a2614728d271065448c89b04530c49d3b27e2267b85b96616e3dc7315340c2dc5994948c2be2dc3faa61cd6314f45c45c5258f23236cb293f13f1b6919511414c452d891414b42d4b31191ccb1886a76658504c71b657c49d3b0e65448755c5f45f4a88b34ec4644c48c8f72f655c618eb1422cd530e61ec578c112d5bc99a265249f8b289945c2accb0f72dc58c60a3e1c1276b7ab22de51cd089b18627eb995934a65c658d723e56d2315b0264db1561ad1917e33c51a26304968cb14747c63d3114153c54c22a664fc48d4927a312ac854a2e10eaf98e0a8a828f88d26286a72232246a993f302bdafaa895b1562ec349a10b72a44386b2963dc46826cb588931e2ec5bafa4cccc8bf31a8c95f3029c91f38a4c4608a0a7a4b42dd5d2925a45053b0bb2468b8a09332d6ca84cd132be544818f7232b88505232663aca591f072144af8fb22e4ec349952e22582497d21a30d274dc55c08731ccb37651ca9889a6e4e4819631f62a22dc3a8ab1f63648f166a08a11573044e460a7645cad02ad7d464ae95911a35c5096f16e2b29f8d129259c266558cf27e4e42b8a12ce2dc7595f54c57d1731215654d1f055a726d89c96f31615c8b93f16eb289b96f4b507))
(k 9 34 0x9d8fb49c999170c341c7187d9363ac16a2ad2732c22eaf88d4e41c50302c89517465861a4e4fcda90d2e29782c9662a626663865a7e624555272ba5b89c92f36c16e509712ba2446d8c35442ba9e9550db41c47d491965449393a05ba5e9e89b06b4e456d0d2925547d8b2b1218e8f8e30b354493083a761b697a3231202da4ea4aae5d44cccb16d4e4614a48cb21a4d8a796b24e2dac4a7e272978e28a49828c865aba08a6ca4625e464309a731a4fd9f2f6276b997d0ae1f45a92d16f4bc1f42546912f67496b122e64dc99ad617e5681f52333c2463687d12a59831d8924c5bc5992e574a916b25e25e8c9572263ec9b98f2b251d5f0951062243a93921a0f43acb51361f4358732ba25cb707d1662d45f89b09238cac8932ba36c5b8af0ea518898bf12f0ea5ad1907f2e66d839a7a5649d09d16e2d5510af9365443acb713a2cc6d88b8b2464ae98652440c2d5392aa47c9689b26638cac8c30bf2dd0715325e9384f4a49524643a92712f48c1744f52729225e8c8932f626cc705d2927582e9234342d55117d29224cf70c1a32ac8bd8bf232544db0399521523e81096a0f4418890ea26c618ad2dc65c9f9172f636c8c94921a41c358c3594cb13d27659c9f9070c72dcd950499)))))
(br 82
(br 116
(br 134
(k 8 23 0x59ae6548b50a926c1c4551222745cc59d2f17647c938690290aa2f4358b356c1dd5517350ccb14322649c9092e19e1365da9e0ca578264bd0fa4dc478a71462bca185d8d6448832ec3599f3121945189d15652c4c89722645caf88d16626c5e9b629a5042f4bb2461550309c96aa38bf8af0518ee23c8f9bb2862cc4996a4742d5a92ca5145b86d8832aa50c4895b1271ac224a7206484bb11a12f2d4938971461a48b8cf26cc310317a2cc2e8af1c2234274690f2244554a927225e938db28a484bf)
(k 9 29 0x1fd2115f40cac9271211565d89095e27c48855aca4e43859908b9864e4651a54fc548558c337a2bcd297d36c5c4ad0484773646d91730a1144f8f71524e48f0a927413133d5326e2b454cdb05d9360882d3323845589d2cc5341b661aa62a4598ab2ca26430d411c25b85d9212d42741a5850fa30c9892f2fa908a1aea6954d2d20bb5bd3309d43c4fce12b213a2a9650f22445bd3912128c594a093f2d45659932c171505371b645c7097e36a07d052ba87708b2ac22c89266114128990b2174a927e43c97899943484096224a902230cac8e11321744a99d30a284da8450a21659509b88f3124bc0890f262484a90f412e348a11761b2c29391c228c5500aebaa624e487952264a193b27e4bd65139694bd1a11175f44c9590db2a68788d12115228c5d8d91f62dc9b159544989430a9a1ec4881a8e06929a90a161e42ec908acb0a364a993a1032165449797a2a4a6a6e13a40c2f53749c2ac49d6f1174ec3988ba5e59c4cd5315713345d375044bc9d8bb11a6245b9752863ec458db2161e4c2aca11e274a98a3156614e14f45f45042536a41c8f850caf2422a45f5554dc484c49652d25659902cab24886c8aa1522169b8bf196364b2a7e14d4858d1992fa6da3a0f74748f88e84bae29088fa862b450c9f0bc971484d90fb24c2a54b2660bb485530cb2425a865a262542426c98623a484bf04e841ade4fd1f2424f44b85da1e264a58fb16650c5f95114742c618a112226c899b623e2fce11210b52424c4c340d45))
(br 131
(br 113
(k 7 21 0x1526493724622c538e296a9a36ca78ad2dc4a9031221b29da3a048a322ca72272998a68be2e645ca90db48cbb0cb44c47891a1e0be5586596a2bc1568c99e1b633d5309530c2bc2bd1923a36c2d50321e45c474cb1922862bc1c9553325d4a28b5362644569394b4d1)
(k 9 26 0x9536c474d12de33c4f8e12861fc538bf13612a5d86c8bb0bf164709132de3246d89b45c2eccb0d12dc1862654514632c4f8265452d4568389763285a8731763644d92d0d94646d8a296e28c91b0a0b517ea28ad0912ec6c9ad0399762dc951929f8398a28b7534d888931229a518c917e2d52105fa8e0bf0a09766d86d96e48432c93514678a3342b99431a22067086592e6244ecc92a4578614711a523e4fcca95528a2bc898b70db1c440cbf2a4265590449955346d8d925e29ca28b51862fd210db1761dc5f8b5186364ac89114e1a8658c916a1525f8c30a9484450c9384485530c32aa4b4a28cb3449d17a14e3ac6d84686c9a222c5192315f6648b86893a13a5b89b0a31d64f48ba422d42d4bd30c1863091732430cb7a5a12d3248193328a2d4758a32a440c9685a98616b25a81a423248f9232de678818a29d62d4708a32fc34429a908eb2262fc468871525044c8e122eb78bd2bc8f057aea554919862fc5a8c911a4ec9795f28638503103344465452de52c25e4f489a8a33c30d3917e2f45a96f2964cc4e4af1a2385171030cf51ca9000d032ed3f0a6a0622c6895528e4bc9f9d627e30d1d0548eb25e15264875a3a55c9988ea46ba89d1769089d9214b53708195f12e4646195116f2bc758a323c534358a0a8a544a38a6b022a2505750d12de998535216258b0af0fa4ec9c97527a23d590b713946565035b168e83ad1907d4fd5b18b242474ada5a14d13b47468d1325a2345b8759b66888eb326843488e834a8a5488c94f16a5ec8f12f54c475215e436c2ed3b17a33c968cb0bd4cc8b8c314654d1f15312f40ce105e8fe38446881aa22dc65913284ab))
(br 101
(br 99
(k 9 22 0x50c47d33096a26a793d27e2662dd1d113286ac85513f2668c84f5672e627ea1abe16e6889893610e44ce115b23a8689fa4e2669090f0bf56ca95053d0b2aaa899872e22b44cd45034a4eac89e9a22265e8548e147c0e298a1a48449c49ce347428a43c9f96550c988e327228661d3d09656c4cd7b53424e999562661c6a19b627a23c8785ea72272a6893ab61c68e8a1a3e22d1945c2b69893f28201ea4230a8611766539266464be9590ba8c222c4d92d22e07a9091917e5656f0a338443c6255b0d587aa78db27e464770792264e45e8bf0a95046d84b1a450c4cce12ec45cada4e0e22dea688f17e5049f9632ae13a4ca1a27e27c938ad23e4645fa3a9182e88e8912f4988710ab4841c43106116a274450e127a594d692726250c791b124e29a998aaa422428e99d1462fc55ca19b629abf898ad62625e95224238cad87189f59c8f89897e6143a8550d60c25e97b5d41842e8bb1521c48909f30a5684cc6b0734fc9e8ad16b49c549a213d45c8f9273325ecb592d2650b08b8a6af61ee968b1b323129188b9c2564534a7ae22468c8308b8a864cca7a420892a51d09e94345c68a4eba93f1762745344b8911a222e59d3d13229a549790a6afab88e111d664474bea4e2ce988a6a5a0a9534ad9b527e38468a72d282eab88c22845d93f2ce5ec8e8b3ab62867582a4db2445d4b894627a3c8a193f2d4625231891991ad2d5944cc4f50f13d44ca793f23a23a9097d10f45c484a1514694a282e94d50c9393909336cad8bf4352f)
(br 134
(k 8 23 0x475272d2514af88b2621a4a08b29892aa514af95223a7586d8752ca29c4f9170752cc5ea862424e8389451224849693117a6c4550f22ca554a2854a761443a8a72be2f42a92113a30c5f9921562825a857c713ad510e30a196a688510ea3ac3c89d2dc3ac5a9423127089192d12350c2a4bf13625a6185fa3e054a8ab991f2b66949392d17e9793223e0572d430c9788349caaab23ac9892d4e41064e47723a2464d891a2e22ea189d9c62aa7092117e5c4bb0a29731b69d82b2f645caf93f0519c2978c4a864e4274250a94c43ac6b15b30c2ec979431542ec7596e21e45c4196919e28c2a8c32aa36c28d231ee3ac4c9361567184887593612e548b74754d)
(k 9 28 0x9e85a85a8bb2d26744f54d2742751945c46493b4a27ab28ad054a2e9c854a622caa18a697a22e17a5aaea15211e3dcbd95127a4cc9c9195bcdb0ba992b88d29d93d2a242ca198b3aa2768c87baea306c38baa6230c3c85534aa68b51232f5210c28e0a425a54d24e564ce8bf14e5ac5a93d4fc26261c9e99d3122469c8bb15ab7b3209703d1675d4a912648c619330aa6d45bc5e96a1227591e28c5d93f13d6952f0590a6b0a5046d95228245c919bd13a42c388e1232478d112228c6184e96a4e4568ca050c3f171624a9534708bf0ca2f4ba8b8a824cc978b50db2264656527e49c2a4bb1862b52d0db11714122e42d3312252c709652f62169f88fb125488992115f2328b89ea7e384689b525a978899172d45045494622e3dc9fa7212f45c4889d2163844fd412729395612e16a9f8a3152266a690b1b68e83acaca3e264a78ad02a2b393f47cd125c9e85aa722663b89fa5a12f3acb31360f27087b9162ec2fa9796523e5c50f26223e8585da3223ea0806b1c4b517e3ac649a23dc5da3a232474898ad17e4f8c283897630aa693911d26c978b2a622b461854a860b31862b5433441c45489989f57c5f8f715a2625dae2139664549751322b44e8973851700bd3d2a44d97b0aa544858a1122152328771862fc2ac4ba320c422eba91923a244d136c1f42ec649732fa1524d8a59562cc4ed191865454d0db284465590eb5d42acf71593443445496a90a8a0989432fa1f5172a4ac89e8ee2fa5942a4ab95926293aaa22e50c5b96559c50c9f91953416c4ccbb10e52c9d8b52ca62456ae24b445c9394d2b221c8c91342c16a274438ad2e28b96722c21c89a4622e5ad1d10f0ba1227b89e96a474a590b11648c439a22862dc8c89f21e21e9190b27229c44cab23a2445f8c336c1926d90b28ce3)))
(br 151
(br 91
(k 8 29 0x4f49f82d53d32a232a19791664dc3069c96528e29cc996f2864ccacaeaa985f5a55c45f8fb14329e4fcd2a462a68f89e8a91565d4cc8bf26e2d53113a13a27aba8bf1c23645a9b53324dd412fa4dca193b1f6a6891aa65a431d6f04d25c48caf153544539331233645d8bf14d3445349d0fb47cb58b527eb39270e11532643ec899362fc5987b0b323c23c449a21764a9a514311e938638bf2a42254107b1522fc6384c8f21545d9b61569f8655711b230c5a8a72f24ea5a07f0733645788f95225c31cbb1f6166d289d534a78a717e2d4cc93748423e638a9276266559272425a46652d2a20ba1e4b2ab217a5a93f1328e86186198e43c364b313a3ac5d8db27e1a29086c93653c2deb89322269e88f95a0c73dd1d11350431ce111f2fd4512d1a2274a78a6b4a29a548ab272226a29530a33ec5386d9764ec3ecb50ac8ba534bd0b513a29c358791364c81554d34a5141691d132594c31272fd0d)
(br 81
(k 9 27 0x1524b4ada320e24d8479d64ec449731134f42ccb529e19456850c8f30c2ce59a661665d8ba9272ac50d1f0ca8bb2661dc328ab5345351f29e5f4989272b22d52109e8e64caa62fc5f4a89730fa534192a99271528989b2ce48c5994340c13d1d16948ca18d90e6154344bd19233cb48bb25a1aca99191524eca58b395347d4d16a2060fb44d3925a5a45da7a2e28e896a429b85989b0751922cc448af21e30c54d1f23c8e8fb36c2641d448d67091aea3d889956206998beaa62ec17a148aaa6927175103226be9674f42ce9eb7a27a8785d455a9a908b38c49522b49e94313649c8c89ca1e1529985da4296847ca193359c3a89b2062668e92725a1768798629e47c3a90f36cc713d0daae24854d27448c174918ab1ee2ec7d93b28643c57296246b1864a4e2ce96896b4212e3e8c30a1a5a6d83a8611c2274af0e156413aa6a4213650c9392117e8e86196a2f62b2a190f0fe274a58b89c25f49389729a4c8155a54e50d)
(br 71
(k 9 25 0x6c8c340c4e84dd032d45f8f71d6324b791912714354c8c89d31c49ca90a9186634ac8a71562cc5e8508aa2fc7d89d36c49cd115b089ab23256f43c2a4504990755d4264bd1a516a509390a93844e55921e8b859859ade33c5f93718eb38648b786198e4a8bf1661444e8b51391331c4568d922e68845c4526c57ca199914243cbe9652725c4648622a25c44aa761591c44c9412722c8af9432a443ce15140d43447129e90834a639331549094b272344578ab2ca1ee4dc56c4d98e296578db2721e85c481b4a484a09392ae7581866c8c71d6caaa626e2321e95232a2a4708eb16632467ade29e2ac679191d64f4bc97d38a6d4568e11a21a2618553aa3286182aa0636cac8d92422b47d8b31925f4688ab0b41521528c98e43cad95131a594da9593826b4758d39a29c94b0a94c5a52de484a984a06d8c2244c729626c1884d97a1267b8ab1660fa708eb09134440c5f43326e26c6894b0be3ac5595224644c7d9211566780fe19952242da95912a2f4c907f1f63ac505032662cc8c9b2ba8678c72f215ab38618c72f626c819173449b84da26242a7a8a113514a784ca32364358870ca2bc9e8d6a822449d53415744caf21e54c2cc6d98e0a931da510f09b31c358e62e2344eb0db154266b79b22ca384a089da725a8398689b654cb493d1922d49d11f29ea584d867ace2f42f93b1a22fc558c326e818548611a2364c897916a2752115f0c750c50d0315a385450b2a1e93a5a12a15e129591326f46889d2420896a4cb8d109e504ab86519e2f4a7a9a0db31d450a295231c5d0b3186132548914b436c2b97128253c5388936a3842cd0315436ccd97e025624cc9912f22244c8bf25a634da9272825653904dab2272af9272424b4988388d15c4549792d50d)
(k 9 31 0x54c81975040cbd226559b224ca282acbb12a61855a7e0bd364cf1312fc6484f47f1866884a8f22cc4e427aa1abe286998b3917266664be96947448c26d4340c345131332fa4752708face43cbe9130335c545022ace5f98e12a0c31acc71a22ccaf04d98e4642fc7f16f26cc70c745c2ac7726e1662885f2761ac2cd6707f3ac328fb14e2bc40c5986524e26c559862329f83c97e4a82848c94303a639b61b22de6399e057030a4636c7b87e5987f0b328a7583d95659426c9312322636c471653ec3e95215e31c970ab1191452a44a896a7a5986184a1942a4fb0c31665f8618bf0fa1d4448733ac5386b0af25c5906383b9421ac6c93629c5f87d95e25ca884d93d36a564a889707f30c678eb1f647c53aa6142939191665e82f42b61f95214d2a4a09512b28c8d92cc2fd1f2863ec4646b093594a788f95a194539221455c45c52d2a24f45e92705e93633c4b9525a8558514bf5c46c8b51863ec2fc9e9662245393a0c728651c3593b32e2d5451c22bc549891395f426ca18e11033dc515651652a58d24e24e3852d05aa8a4fcad94b23a5f4488af1524e4514e124ed2a1a4c921))))
(br 156
(br 91
(k 7 21 0x5345e98e4c4b2b4a2aca994705da9a29a4c83f9c22ac938bd2a41adbd06da9ac68708aa07a5a8548bd29a5e4919414b449c5e8db2269e836d1f0b544ca197b21e2843ca8a23247c2a54524e0f45a92d4ec4649993d13359cbf15f23261824628a9a554a288d0e25f4ac8a296a2a42a53b1870fe4f44f547624d10c71b655c9f89da9a43c5797d1c63aca98fb26249d0d)
(k 9 31 0x5e833d8534a38430d4d2325d42f53d2642f56506227c33c4f4e11b62c8c29c61667b81f8bd15636ca92aa14d2648b86716a59445d3d2aa4344f81f95250c2cc7b1b62ac4695e24e5aa7a1acba95f28630c549411b64cc45d4d0620992843e9652ce5e8b2a1e10349d470591522f43e95b0ee3eca39671ec5351f26217a614a09653328c821c591b6534508650fa224a38ad2322f4166a689f2b226c938315d42254348c26c1f4a923238416a5a0792d50d31c1425a90d2ea1ac4189315e0ab9526390d2cc435430450772ce1f4869523d83108316424e8698627c2a4db05915a2cc86a5a154710bd0cf21a3321364588998e27a5e88f90d56c3853b2465a83590e0d67b88b91917a1e83a9b62b42bc534c318413731c31d1926647c55a9a4ec49ccf1274f44f4b513744c48d5522e434a90a925a1143593b21a759321548f0639c240c6d89b0fe2342652715557c31d170e156455861a1a464505a90a951c28286aa22b29d84cca92b22d43c8552621c4a391925a7184c9652aa4c4a8a7a5f82bc6358927645d4d25a25a5e9a21ee5d88c9b7054ab6ba8d11064cc9d824498a5a2b6938969c24cca0aa6282c68792b21a22a86896a2ccda8baafa14d56cbeb3a2a69e8504bd1fc1c68791f25a6d8a093d2ac06891316a2bd2317e5456724ead8c30e638cc393b36a5f46daaa12719e2ec5f94b2aeb28bd31e21c599792a2226a6889919614ac84654d504232a3a6e282998385275544b423c59a9a26c3b88317e91a062a2504d295326e1e4a38a928643c4d89da0628ebe92d2628694605fa323ac879531ee2e647c5bd470a087ec29590a9384bd98e23e5a870b321ac47d0d15a50c6648f9864c8bb26234545))
(br 161
(br 91
(k 8 23 0xdb1425d8bd15205b36ce31321529b8508f712e27c7091e2e25a84489b0c22a43c8e31cc17aa98571c66c825cdb514384b3121332332548b89190b40b49b97123a664d91535641745521a0ea1c4b50a6a76a29a215e36475879176568264a69864e9763d9f625c2d8730bb30c5190f21644c358b304fc574844b95f0734b49b059a5a42c2a52134447c47d232ca4fc858fe0d926d310612262648f89736a2dea095a16f1f607caca4654c9f8972c6184b497f1464cc989c6085ace968971594fca0a32216216a69412b24cd3d12d21a5646891927a4fc90a4e2162822f45d89913e2a4fb23e242938b34746642650b514c7)
(k 9 24 0x1c61b60e21489b23e3ecbb10d30c21a388e323c27aaa9660a24e8868ea384464719320688e286861a824848e8871c24f4af0993629b826c6d88f176b297a2aa1891522656527a9699d2d24849888eab2384a08c990f27a53c718e134a2a84b471274c71670b348c818db13e4cc4351f1a20e29099d23214731c594d109954c6d92117a1b63088ca3e33a5488c8c72465044e8e31b647d8914140d2d6545fc751c6638e121627c4194b12e634a989b0fb2ec5fc7f0aa2a68f838cc72a431c48caf0a94645d8db1365984cd2d2762cca3a1e1360fe9e88f26e47c7191907b3441ed6532418e53c3f9530445953114f0ca54cb2b6a25a688b3a7a1364f4a7b1a29e8697aa68344638e6119184af0af1fc2f46189e23e4b89ba962aa4f5270464c737e62c3f8bd2bd030c71c654826cc71f638d4f5d422e40c4898e122a984512d2ec6889eb4a33a9b9792a218ea28790b5a06638b7aa6ba88bb1a0b4c0830a5a4fc40c6c89169440d4510328c31c650bd52c5c48b92334440c168d132428c8f91925c59c9e976a685e8c93841366392710629c5d8c31662845e93723e09131c9e9a218e8b8a2a765449f94b47408f1fc9514624c438a712e114a58639ee0f731c9f09e11d31c519a21465986892213b2ccaf0358fe6188b9452825d9c65682768e92127a5d4438bd12e689411c22a43c89917630cb5))
(br 166
(k 9 27 0x5d4485331374b49f88f84b9561667b91913643c9f88ca5a2ae9b8fb2f41ccc30224a91ee624878994b43f85a17d44caf07b2ae2265e887a16152598fb26e30c8f13731659c61854a7e25da50af1a215e44c85a5a71825ca91133dd450c315447c91a1a2a63c89093a21e4b42f52129e5147d9d611923ec989d36e27e6d93d25a69442ca911f51c4dceb1f62624b8a793f4cc47c44d0b0e62cc7da422267b80f685a3e38c278f760442d0f02549b504ce9c113f47cdb8aba26694d49592f2604a38718db11628c598c5a3e26c898694b42424e8db0e65d5191574dc285310c4a827da4605548c989a5242868448990ab284548971134f447830936464968d92f4c711f24212a4d86b0bd2be7d8909861868688f84197a9d8919c64f44ecf70a0a3e4cc968790a320c3d8eb24242c9e9b60f64ed0f2ec3443d84ddb515220c5997a1769e8639ee27e7593b05497a344ab0c71a2a285ea42142264689f617ae2831ca2ace27e7b8ab2664f54107b17a4eca088936c5142aa1a1a20af3ecc710626d574742245043483910b0a48c9ad30a4883b1410b430d450c71d4468a99c208931c7111738c22c519921169f8224c70d2b88639a21223446508f2644f4a0931137194c734a40ca99130c75045983295e45c9890f2f49d857b1a2824748c9d61921945b8b315406534446951474e31172821948f0d121e4fc648af19e1565ea5a14144c2f51710f4c4479191c6be82d0eb16f31d450e10bd4f4598e328a5d8c20c725a1a4d28c234a578759c228415498a7a6042bd4b10e1323443454509922c9889f3dc2f4bb0622285589b081a6e8c82f57542c45ce308ba7a5d881a96232878a093124657ca893b22eb388f91712a54438c7f2324783dd451922f49e82d4fc4f48d171075464d109f9ee54c688bb2dcd902de194818752643498e0e42bcb3146154a58971762441ec8903a2be6493b11a27c951e4ad)
(k 7 26 0x25428913090a8a26e8e8c49230b485854a823885e898a764ba6e3644d88332625cd88591c6684a08690620f42a8b50f2284448ea2467081c4aaa429385c4d143444c9082d18d4349683d1755145f47113d5644ec434bf4745d0a927431c61886a3a2a47191928a4f4474fb0a936c31d0b21e25a28a39a2623a4b9272642625bc9191331c9693f1c649cad))))))))
(br 90
(br 112
(k 9 35 0x4b445c4da2623c439650ca284992762ec61828263aaa45c9f8b252ca3838c9926e6143c8b32fc20633cb290f54ca30753445ea726445d5791555c42ce63ada05d17e47d555244e4a4aa229245c75913302644a89593b26c4c48a716624c9987b17a3444a89d1465049d92d2169e81f649d3d16645d394a40a48ab146624549031743686b27651c990fa1e46896517a2aa5ba722759d08b97b17e594ad93b15652c458bb1d63ec8795328e4a468a72a289fa3a0369424eca093317e02e986be989276504879322dd3912a0ba6889123e48c30a2fd391a24a4b8a5a1225d91d2b44fc30cb70f6344b88952b65b4a284c93e2b41e4a70ad2cc2654920607b31c918d145c24c5baca18e3451d0b321e4f45786890e53c5b9712061d44c9460fa5d85b9ae2a64b4688818f6194ce8912de31cbd50c1863a85096e24428c479565c418c5095a1465ac5b9522cc5d45d56307211e9c89126e5c4ce9a523a2ccbd05d0c32260e45491e4381f66896e1dc5acad16640c7b0d1081a8a2e9711495d424ab212725a5148ea0611d26cc717e2dc6b89d1664c83a89916e2fd3f10306b05d2644dccf14e275592524745d91345c29e96861aa627425854d2d3ac5d8a316e504bc9512b26949ba46978276678b5a5e554aba0628c7588f13a54c9c88ba6e2ce30d291571a28988ba6635c2668997e2ce4f455875a5e2653f09b8ba4a4a09650fa244474492f430c8e96e1868786194b17a8f8aa9292965bc9787f13a2fc898cf17a38d2341c2468189b97e18e6d4cc93b0ac8d648d1725e4e43286d2ea246b6893aa65c45991f0f2618a49ee1321ac30d034b4538638a92b2554bb13d59431c9f0c711e43c8f8bb216194b2843cc74b4930791324f49d1132ac4bca089912a4f4b70a10fa174bd05da3e4ec6190b514e9)
(br 94
(br 134
(k 7 17 0x36a3a43993728e4b4b89510cb5248e8750a101fd0351ce91d63ec8b83e9962fc3a89112c4740cd27252524659a515243c9d8754bc3a41ca5e116749325bc544a1a820c6969292621d22a8988a1a825482647b55c2bd3b06c9d24f87548c23aa18a0aae4a43a8cb0c7a2650c9d9414e44fd951516944e52d2625b8b693112a524c48d12b21548e9290ea28521)
(k 9 33 0x44d65216113594c291f27650c85aa627e2caa990e14f44c85845a0656cc09992da4c453d1f5d418250d5331249c81b161561cc9d88721631c4b10b1824e4c28872b65b5291a208f15252c61b1e5d451d0b15350c47c8709640c63ca796330a87ace28649d491664842261165090e2e98e1cc758fb21e52ca8897ac624ea3897a9210e9d863a662cc1750b1034b451cd115118eb383ec5d2669f81036bc9f9071464d90f1763ad2f11357c9d8aca862cca090b05d4b5531634c4112ac85d21655841c5d15e7543993b32a6946c9d11a232c44a422ca26c57c9c89ca86ac86395241ca38b324222ed290b4a426c28447a4e27265859a522b2a1874aa62a65184a5274b426d070a11124a4d296b2a250cca8510752ad2112c2260bd531d650cd293b27e12925d0b08a2ec938224288ab2a23aa422b24a863a820e66c8979d227254844c5d0b24c96e9e842d6729e50cbd8458a31363454720618628e4d9432162cc68aa6216c28a70e6154a493117629e6c92148c594224478c71430fa1d4390aa9189b30a1325b897ba22dacc8818c36c430a6089630a94894b122ad7104a45ad272724bd592ea51c9089782e95f2822cc5d93345c1fd27242344a392918228e8589096ebea7a5c44899d24650d3701f5592ca58c9f96e0fe618bb13d42c3052d0c76244d8a9045c819122455916622c3d8770b71649904dab2b685b8ac98252c9d88b1662ec9687b2162a47328252416e979210fb0e660a461412dca495905430422cfb10e2cc5f9232d626c5489126e2582c8890da1d4ba839ad629c6889117652c54923292658524949826244c903152518ac8a31521dc3f88b0ea224264cb1944dd072a225e624839032ad1d))
(br 76
(br 142
(k 8 20 0x45c5989f1f628c26d031ae2a4678bf1452b4515070a1a8e7186399621612aa192717d2a4a385fa062864cc4f8bf0763ac8190b1ee2a425ce319e638ba152608c31b25f4b78d749c5194b2061cc718cf17d32c83a462ca28655d594a430c9b8cb16b58c6090b2ac2cc1dcc70c740c4d8678cb52c31d6b0c138c38c45a0e54426c26ccb2a43ec8f95649832c9b24e25e9181121cb3a2843a8931b21e47194f50c4bca914328c38a1a18e27e578a917e32c4d87d8cb27a42cd709341cb7)
(br 160
(k 8 25 0xbe96b1b26145589f1ae938cb20e4e4b291f27e2a44dcc710b4b42a64cce92ca17d49ccb15622696893a8e24e1c681a721861d6638d94dc838638a48c75551f1274fc5d07f15f22e2e88993654485a8a28a1d23b8c31434b49e88faa65f47195115326c6c92630a2728f9374342fa49d032e20e64dc61855a4e35c4e94345c4b49e9173123acc727e32a40c548cb28a86a5e15251cac95126e4ec388e324e42ccf065a862a45957d13649c24d3f2a642c518ad13d41d2911f0d617c112434a998e8989492d3ac518f713e2545790717e21a6b84a8eb20e61857a4e364b70eb1661d24d9512161d6a18e315e4344e4549650734b4b71461666b8ca85fa1a25aa990330c50ccf8a1ae6594448751c635d4910341c2de868bf4bc2cc938a5a1a5240fca912745c6b81f9466582790315249c4495a25a32ccf15536523)
(k 9 29 0x1d630c3587921a59c4395f1360cc9f642c4d98ea19170f6194ab97115a28c49c9e9961260b2594b72162cc8b0ab98663c5f84712e1c424cad1ae33c859271b421a5b93e16e1366584da8e2fc518cf1ae21c869520c71b4548ad1650732a4b70c715a228b6a8e25a4f95510d45c598721471b45089f3041260ba8ba722b44e4a11452ccc98f714621a4f4b72e2be839945055ca9155665131ee49cb687b10e6397d0794344e517166bf85484d8a924c4b5473823aa8b89e94217131d7d21a97825d1712683844cb387e32cc193b27e4dcb894f11350ca394b1ee28c608ad20e91885894865a2ea1894aae286978a292f3a43a457d1340c0e640c71a8a4fc359892163645f8a326c3a56d1432529382e8aaa524ec24d8124e28a1c81506d24e59c1c90359457d2f4e450cb59572e23a43c92712a28a9f92f2dc1674e4c72da6b49789520649ca494351ca881b56b3125fcab8d6a8607a44cad8cb2865bc99823cab1647da5e206a99511494ec31c9c8732a254d85081a6685845d4927642ca8a6e24e40d470b7a7e54cb380ea5e55d2909307b2b65bc9f9374bc578ab1462fc2292a13745c639572a62547d93b21628ca3951196458be90b12a0e4ca9661654a49396e9e89795f27e7146d5171ad47c9d88bb0a25c24e65aaa2e6a2830c4d96e5259504da925f83f99e28a654d911f544115294342866593327e67cb790314f5d42de618a1ae69c89497e27e49cc103f332c4859d3927e254b71b233cab84ea5e2928595148d59)))
(k 9 26 0x23cc11361743898516e32cab89e84d857a8625c2693324c3ec859132dc42c3886268845a0e28c5547b8c727c4b42496611212e0e2bc90b35225ab697d15541c2dda113d6242dd85107054c1071164c092f48409a9c98126209abca1a18e3c80b25b89324242c32c891c655c4d98e27a598d718927c839420da2daa38b72f25682dcb5860a42aa97508b0a11a218e5b8396243c8cc9129e8aa8d910e1e448a5a0fe252a38cb1362dda1044a522525b9031561dc930be95548438842167242c4a4613d30440cd10ca5e4ad0915442523892f3428683ca920960fe498cb20e49c42d230d11241c49b21a242a88790cb2241fd4904224451296398c70cb14e4992709b89e9183f95a2461f89b1d610e5f85f98617e4f88b99e1520fe558b715a47cc4ad61b230c318ad2e6bf819690aae5183f9c618e27c13e49a521ac568d726e26c758a316716e24c4f9332de49c919511fc27d4901aa2e8f8ac89f2663ac6c97332a35c8f9272464dc56a7e16e27ca78a32664ec5d92304f49c27d6f122718b391730d430499c648c5d83f1ae30c6797d28a5ac5fa062662ac59d430d145c948a10da2542b4a908a1863888baea29e50d0312928c2469f96e252908a4aa22be4a5370c70cb45c2dca91292b4819515152f1172862ce688c31464841cc55a0648c26c344b71867189093f54450c26c51525071751d0b731d432a66093b312aa863a924c4a890d129594a38d10c115525cf73021554a54b08732c1cd6b03b982518a49510714b52f0a19828187914317d52ce29b50e2614ba96f28e2dc989512b5710488618a941c2a4cb0920cb18e2e8b215a449710ad14341d490bf2dd1d0c74e41968e8a22525192f12927262465a1a20e6783a9b2a08e9))))
(br 74
(br 116
(br 78
(k 4 12 0x2293f2765248189f0fa42c7d8a715a2bc48cb3)
(br 94
(k 9 28 0x185054c51a46304ac8e62dc3046d91ec68c728e13730a43cad90329e3848b98e304a49990caae83087a26ede8638c10c22bc4f9474c411663844892304a392726e968504b72f6604709892d2544b890b30a53c1e95b2b2524989172ac5743912729e50cad9490e642c535233322422dd372b28e8248348e11550d0524969212e254444a462dcc682507aa695d2162b2559990726d5a512d0c298d07a41d235348b93b11a42ca39892be49c479371562460a95d3644b46c9412a25648698906b1544c92714e6f4858248c20aa3f8a69823841e9c517428634a97a1a5bc558e12167545b91f04921aa086d98e21a9f9472b26f40f51d1493045055d086b123640e56928247c8398518296842cc14c5650c725c7d867112156579430af20c4d89f04928c3f96e2cc31cc322e42c4dd0305518e4782d12728e60893ab213e2de3f94b1ae2cc518a748c56450d2336448caeb3208b48c448a115626426c611cc48c48cc313642c398ab1162a2ac8ca1561dc4588916e286a78919364b50d103142304398a30ca54c5590d36d75)
(k 9 35 0x132618f70ab1a430c384b72bc7d91d15a4b49392f2661f45794712d13650c93a06174991121ac244bb16721e574819271a4474ab1652aa624459231454343492d1121e4cc98144c4f8a09890d60695d54d30c0fe1e49386d264488490aa1a435b42055a9e30c599431528e87f0d65082baa29321541a4bb34a25a938348d60fed088a14247517051c618fe15cae932b886952323e1b48e8450aa5749f9270ba514475330d21ec3f88b0b71ac4f8c33841ccae89b26230c368548ba1a4358bb0aa22c8e92623e292504ae9230fe6244490d25a4c86936cc70b71421524c8a713e45c4489b12225c5190d1861a4818e11666b8510af0a924249c2a8972dc8d05523a4c4da9bd07a554369a530a5d49682898e514c10b70fb2162ac51a3a11a578b308d29c838369b618e348639bd2ec32889136264a0ab208792f2cca292d2764dc9991f22e0b4a389f09b2b4509652a2136518a70a757c4ccaf0b335c31d270c6234991373042345d2162ecd9)))
(br 131
(k 9 28 0x13d28a14697853a2e5bc4d89f0c935c7092d2820eb484a68d10a336c5685b9522426c86494e24428d410c33842464c8e140c8f0991033046c8ca06d952234499652b2a284c9b23446092119228cbf03acc122e534a0869132398911b626c5b8399522b51d0c31462347094316e5e8684474a1282399762463acaf0bf17a4ec618c58bd2b61420e44995b26630caca8a5d95312e11e2f4ad11d34440ce112f11d28a8f8b711d4f4999132ba16e96890aa623a29c498bb46430c5f92d17a9d9d617a0c25b8a9126579560632bc11e5ea3213e3f82b8c32dc558579365645e87f3044d94b099534308710f22ac510a1169304750b72b41cc690bd0ba4885b91915950cd109f1232f4d90c12a4a886188195ea084c8c317a2acbf15d05d30c5048e9550e45f8b728a2a44c93f22e7085e8ab16e1cc3c8710725145f8d90fa5545482f55916e6097624625ea691d3323329084cb4a1a2b491314323a5e8a6aa212328ce12342ec2ec4f8e62b23e8751b2534689131320e6518ad2ea17e6188b91e23a48c8993b1365b8a18d91462a4708d12ae54c9f9030734eca589b29cc94dc234618af09189e52ccb97b116524488c30b72bc50c7f1b66088ba3223a28c5b9a2186232819320bb2846913624245ca289b15a594538a3226464609b211d30ce114d2a430d4107f09915a8b93f155364121554bb0f22b49f12127ad288e8da22eba8609b61b64844d9462324855d0bb594618a58be2428989091e14f484478ad18236c6895348c48d0f32410e2dc479824cc2a50f13628c3a88b1122442dcaf282524618ad1b22ac68a5a718a08ad91f06a246aab12384d294925e4644dd2d05b98636c504d71a20e63a8d915a2ac3289115ea685b8bf1763058528a1c49d)
(br 151
(br 186
(k 9 24 0xd2847847a2627aa98568db26c8b95f5342858f0b4a9a52d371135ac175271472ac15e909311425b83989b18e0722ac63a4e2dc2dd374b40e46c86916e86849c3311229e50831d0d2dc60951282595590c30a951c5f8bd06186d95ea68fe18950d590bd3262a49687526c5155103f173505191492b2938638c31125685e8b7a825247595128ab582e8bda8a49c8c8c117ade8868618ba2ac6c85795a2cc8c8d6434d4a9a2fca58c117a286b79372a649cac8c9a32284a8896a926f523050879534a08ab29228e548c12325442a53d28a35c568bf24c1526385eaa6434358ab2b25b831caf1272dc868b315617a5186d0f228932075913136b78a9a6e1525189ba06a689ba821515354507345c54c44d454cc40cb78b71a22f56534a11723c971171865ec4cd1334a5153d15309745c50d031031fc289210b35bca289eace2de96881abe28425cb71b60765cc518b71ee26c3e85d2a4c711725aa584b5892be464608971523dc9994b1f64c4a895928245d27026453a861a42a85f2de178a18fe59c8b8a111e146938bf1ee14eaf8c19171ee514af89711e53c7117b1f65b8a69172a50d32411e3584b8a926c2a47b10318e558479f624631cf706d1565685594d2929985790d17e0f6548c71423f8868c318e2fc9114924e2845b9692b252c998f714e2b40e8752a21aca0854d474f48c9461562dc51d3d3ac3ec7596b0a240c64a8a708ad8b7a6e46448d4329e5a42a51f26618e9689995621aa58638579f64b4990c721a7b84ca2e21a192a78bf2ce2ad0304bace40ca194b22e6645a537126568609590c13245697116f3842a4995141f6c989b23235c599a90ea52c568af96e62d2712716728a819372de9e8a28db16e49c5796f5451d)
(br 178
(k 9 32 0x488c689b0e66486118924430d270c6969491265188695e1e4448d114d2845484780d234a888c92d1522356f0af14e2a43d14d0630a2518752a22bcb78e227aac86c896946a081f4c90c730ca49191122843a8a72a25644889b15e368a690d47428c4894d0d7474449b11362a4499412ac4342868692711e47459cbf28c6883d0aca3a55824936142a8863b7a21ab7b3a19229d450a30a9324e10a298e2bc51815c512ec2324c58d2f45352d0c30494352709b31225c2f8bf1ae1f46188f1b61c4708a10f45bcc68988ba1c4969411925496e17a48c15e5e8db2062fc1fc452c6474468712be5347094143430cac8db07aa98969261b21286c9ae0a3364c90c91e430c6d1532844344fd6f2a42fcab0bf10d35c5e89b2dc40c5796f24654c549ee17a474eb0ab1922fd450a695215eb38578612f444d0f0ea04d946969b2226618a1a8a24e5b8a107d142558578b714424ec4ab62062a4eb31c9919f23e33e5188fad61d63384791f3dc5bc5354545c23c538c748c48cfb0fb1b62bc51a3a0a94746485121e48c8c85397a5d8548bf40c1ae478a92dc2f4638c949cc1)
(k 9 31 0x9b90d1c237a4c9712825bca982dcbd0c162440c5b8c4aa60e654cdb07325c2ec510d21762e8284492ac2dc110ab1954d1222928687901e8ba434d90913840caa69492a4b885b90d4758d09914d2dc8e9312822a4bc97131c31a54c3d2626f4b59492f21a43a88d2e2474ad0bb06091e5654d0972dca082d25ea9a638d10b7182544a4a3a0e131c91b4a5c42dd0d1541415349eb1a34a474b99792d200c359212e221ac98551761e92609e51c498db0992a45586124e5248198d0bd3121323a8579b21523d85e92216e5d84798223a3cb16176305530a69322ac549411cc2d25ba6e0ba1a5791414349ea5a06915a4f4689490a2a693a2a22d2344a795327e40c638b35344d9173661a229aa786527a26d432d25e4c91522e29d9b32d651c2e82a4c9684538ab13618d7b08d16e1ec318ab12229cdb3a21970c95c4b71a407ba86a69794cc50d0f37a53c2095a29a09b14e174c91a22ac3096e289490544d915240ca799d5349908d6644dcb394f08f16e18c488ab362544cca62434348510ba634235c127a5255f099654c883b8284b72eca88411a22742dc8188f1b6538ab1661943053d0b72fc2dc9b56415a758b3206264879c215623e758730932a45985b9ee0c92ec638f74349f84d89d9768b8398ab36c2b42fcc740d1d0fb18631c8995114b2646c8bb50545096b120f6c69372f20aa525591591ae9081454d00d2324caa62a631aac91a2924757110324e504548bf18e5c48f1c2282534624988d2a9a5e92714d4749085111a868818ea15931c16ec6aa64dc8ea7a274a3)))
(br 161
(br 91
(k 9 28 0x648fe184709411ee5445e8c309e4785e9212bc2bc670b31d64b93f0a7952868224971ee2a82f464a1a1848f96528c3dc448c118624e9b84c893a6e5783250d15e17c61aca4fc6d8479ae1d6a28479a217a3089212123c688bd2b254c9391d27e43c2a50d0a93dc1fc670d71a2518518aa23a5642bd0d0a354c648f71244346893f59442c384eb5142d03248f8fb0823e8eb0a607f5ccc315e2a50d1124649e8c115a5d85d8b395e3844b8a91214f44c8caa765148c9410bda4e3dcaba1a0f24749f16629a5153f04ba3a6d88e8bb24e9989f87f42c13e5d8f715e969c615e28c3faba604990614fc999212623029e84d82bc892f4690bd5648685187d932938711272841a45509b25c5d8a68f23446542a83a8b30e24dc998990f42652d2262b4ba85da4e29a3c84d9461466088990b25cc908692d07549cc95541f4498bb0f6146a68eb2a41ec8f90f13226c8c854a463ace11135144cc918c494112e3acb28c24fc4fd0b23e0aa5d85da5a2a428c4d90b264485271bd127152655752e28683d8992ae25c54a8a0eb15e7d8c357c3ac939c28e98e2765744b83d1553849380f6648bb0d21e4c3654568611664fc654a703da9a2286483e89226c568d713e2cc9f8a734a18475049cc96544b9332a659ca891928a4ec5984da42434ac86155c654af0e236c9d)
(br 81
(k 9 26 0x11d18e2641cc5399265c5989398218e1f839a7a3444d82851d38c192298c31ae1f4488d123c534d38fe23e38c4f88f4dc182718c31a2504af14d21a878548a68aa7084f246284549552926393127a1532d62ec4990342c730e21926250d14749c325590c32a26754106c97a13c31cc119217a6187f1b627c6b9322a25743389b20649c6893d31a42c8d0c910d1925e88c9863053b1c20d147ca7a3a14d4b47093b24e304478d12bc36c7085d11e24c968c913e2ec879c6b28324c31824e8ad0c915a5044d93124e464919592e23449e88790d23e3441928794917a5049b828a32918b989e21ac48464c927c324ad0d724c30c4189323d5d09917a464568b31a224461d2318626c4f486a1e09b4349b9333242443985523d8d0a6a420ba9393338c49ca894127a2cca693326e70893951151484b89553224f49189347448caf08789110f2f459cc331c6b8a706323c8186893e0ba9b84da821ae4984da1a4ec43ce311f2068e84995e968488b31ae38c4d88f1af2bcdb0a09922cc3f8ad17647c388af2759504f090a465785392703926ca98a951c31ca79c235c2f4d10bd0ba4c4a99372d65fc598a94342bce30c136c0fa53cbd1b64647191e11e18c3d85d2a62fea398618e38c9306b19523ca394d2823845492712730c6b8411364744999221a53c5e85e8d12bca0b7e15e3248593d142474b58931b61927192317f4347f0939321230e4b31d635c868509863446d8a947d75)
(k 9 30 0x4849fa4647cd89192f24c4b494507b36c45c524b327a14e24d451a21c66d921564345131224b42658908f246b784c89751c30c4c89f1742929b92126224cb292d40c2cc60caf13e1444895d12e3a826448cb353453d312421d468ae228a0ea15461a461862e891a3e3264c8619a22b28182bc59a46b787190324c15e71a8e12e234db009a6e5488c93e8e88184ca6ea985384dcaf1322a43d875122a68ca0e32842cc9eaba23257861a4e1426d8550e223a5cc38917262224328972a42849f31c2bc7593b053986918919f60e685875a0613e3d85388317414c14d2328435c474a72ec464b30c71662245d95336cbd13a18e4f42845324649c7d88798654c4f8bb13d29c9b83988591e598aa9951524e8bc85653d2cc5d85994e66427d1d0bb49c4ea320874849d96b25a48c938b2a1e2d6618bb07f2469b833a9e14e8e9c61c627cca9372e64fd033242f4b59912f2544538e331a26429a0451847daba2ecbc98e132328019520c2c48a09c61323a927149182364c491a31a2ea462ba708a6a8a32a9e83906b12715f40c4b98e1b425cc109b2a470848ce329c1e4c33243244fd2d28a45cb899115e47c9194138a49d1d0c952c3043f8af0ca2ec8e9260c32f41922ce26d235742e9690c94cc938b391924e968eaa7a5acc7047a462f43596627a7087094e047992638d10c94f4a497f38c5354512d07f51c9b9172d6136578a716647ca89712468e8324e324c15e6c8d10790991d48e8d131c548c128a24c655d442c1146189f12e1848196b13d3441d4c1292ca8af16624c5d93a5690d)))
(br 166
(br 91
(k 9 29 0x2ea249370e36345d55711a1547084dc7f13c7088d17a0b4558db26235caf1821567b91913e42c9f81fd751b654ceb02329e8f90f5bc42ca99312664848f90f5140c90ea918bd26e46413d0b21e3dc2a88d1233848fade478248db0c7345a51454341d66487597a4fc3081ac3a8891a2638bd11f3042cc27a6e18431ca30f22ac71a5a26e47d4514523448ce10c703d3250d0c119298aba17a0c923eae83489b2f457c4f0612bc47d1d0e26381121a51431ce114635d410c70c930a5549e8d71824b43a8af1b64649087a1a49d13709698e5143fa264cc3ad2127e16c2cc49916082518890e1344344649c615638d3b0991d61f459a162bc20c689b61d61662e24c8fa0ba4691d1126083063ba1a4dc4782f13a13c449ae54851c9999210d23d3b0c91668f93f1b627a44ca291a23e8584cc892ac4ece113b26671875a322161ee9d91f21a3ac4da3a4b87d86498e14f1dcb185f1c630c6b8af08d1925482f93623a8c88f8e34b42a54108d36d2311f24236c75a763064cc6da8a07d47c7d9ee1368789d9561421246d8d742c35c869120c331c5595a0fa4dc6d98226630caf8fb274bb)
(k 9 33 0x12d27a38ca489babe12428a2095f26e468ac8e20e20a31041e843aa60c41c8da9324dca2889abe548af90f0be2645083f11e28c1c91a18e2489f1866484f9120e62a81cc8d1451765486b946044248e3174176624718a3af61ac2a91a328578a224451c639370ba27ca997a11e15e2ba51a6e48c3245eaa625ab2891aea2460925d96613f2cc8e9c62a64981c4b30b447c4f89717419259a8a1765e49191d2a5191190aa1244f8a32be4e89b832537242246ae8bd16f1c647c87a5a25cd2a3231c5083f93a234750a111f0a240ca784f9321043f90f1225184ca962a413e2845498e8e88d2de142264d70c727a4dc2b88d16f614b30b327a53c9891d24c2cd4509f08d514565370be2cc4997614647424ca11b648c5492d38c4ea1617a09f146918910e253c879172660f67b913152524d293d2be6395131e132328931c23446089191f23a4b4c90932ac3249d10b18618e4d84ca322a430d6b2664c43ac8d276544464b31c2226558598c324c24cbb5141744d8870eb30c5e91309903a99248c4d8922a44887b149262168aeb6a2f25bcb4a8a6383f8fb2a65ed6726655c9f97f2ee57cd89690e22a44d98e634a2a8209b0c948cc717643c89859cc75ad8304b98e26c31c4f11e4f8b38e32bc246c484799227c5794618214671926232514e105d15e1a26386b1262a45d8c11940aa2e8934f424c4c8c70f751cab1511c22a4578b31761a4384c30c2114a493aca85185e982216136a395f14747c32523123244548648fb11f57c8708e93645c8986930c45c9192d0c247d1931c30ce10c91865148e8bd08f364b30c924c2f47089122e2a44b89f069075264c7262328998c317a1acb593d1234dc7d8932625787094711342c8c91d12655aea5690d))
(k 9 32 0x1c2474599525149b89907d42c4d8db0a935c5f8c317a17a06b4351d2324b4339d6020952868d11362bc6187517a5185785ea1a9382f48e8c311d345371842f4ad0d11524b854853ca93245993f13e2fc6d8750d226c4ecaf2b27189b8aa16f21aa092702789211e1e43f9324641f4a9324504e107524e2cd1d14f13e4fc86889142384568a925c38453c7089f8a9504992623082e8aa13244d450990a31d4448611c2504510909f651d5f04f1321f43d93f21627c22c7f06b23c26416b0a2264197a638648a909236c9090d2aa5640fb3247b8db15e4ed952b246589274654938aa8bda7a13e1d52117a4dc2f6ae92715a9187329e9e985276564bc90f15a24c4f96f2b64fc999232e24dd0b32457c6513307549c990265235654902d2a4565190124c90a21d55d2922f44510b22627a6544389f21e1445e89111252c2d0871945bc7136a55431ca9a4e2a52d0719591592164fc5f93331c9b9311ae9e9232aa2e89b9552622a4575273aa132da8250da2b2c491a2de38c8b8eb1b62a48598d2964fc2f47d8a918e9687317926291891aaab2825a89ae23ac42d371ee3ec6d94727a59498a8a26e15e7d8f712e56449c892be1125f88594e28eb287ba8a18e4dc6b0c724c4dc4b88b28a28c9f84b9b63f85b87f1472fca290626e1d66393e2166ba3a2be4f49b85c4b74b48c9450b724e4f559274c1))))))
(br 162
(br 42
(k 9 29 0x2428595721a16490a3a5443f8d711e1a49713d1d0fe1649c8ad2ba6646b96e1b4438749861765388191d2342b4469665085b8ad2da1ec818d71862cc3c8650fa164368bf332388658c713e29c618bf01d2ec9105981a49738c3f86d0b313e5d86517e2b48d30a29c2c87105f0da19c2c8710fe08d1cc9f0710e3474a69591740c83492e4dc13e2345ba52478478b72da3b9420970e61c4690ca23c5f8b334a1f4ae98e0858d227ccc8571861648c88d4749130461a5232c3087121a31c55c468610e25248692e0f4818869762ae8399908a11a3d86509f29c488ad17e3a49d1132421b43b95f0c61fc8c8c730a06198e4894d2b427cb707a11a328468f229c2c8611d24343e8720b31223aca38c317e12c38cdb304d105b91a2fc3448e8bf216598a691e22c538e919631c5687d2a226cba8710c21e5710bb16e166748870da19440c5995a18e4982e8e9554274d713e3dc2b4cf0bb2342ecbf0b20ba3c881a0e096274d10bb0e4e103c813e608c7284cc9031d226c86ab21945244695a1a51d08d5c4598d113a6c84f8a693a22c3089b1d229c27c911c21c43c8a21d20c2244639c24342c87d1b21c54104e97e30c3e841838d211f4508bb2dc4849b03f9825385321644c3089b234b586722e20c438bb23236465827cc1196a196624232c60c5998245ccc8bf14e1b4770b34bc166458f619657ca184697613a3d92f1165448c89b14e6d90306d0ba6144e86123226c5d94d07d13a40d212e22e21a8b317e6386594329a4bcb884b8da234574491821a4ad04ba425448c90b13622c1a4b72e20dac287b1961826d861206ba81064e9596740a8310a21645f89f16e1f4d104918218e38c6092e40c3dd4d05098e978368e615c5d87d1c413a1743896e1b22742dcbb1ee50a1a15d2b4614b895936267469053d211f6074ae8c71365b96d30a1654d0e24b45d8cb1e4c9)
(br 50
(k 9 31 0x2a4559b62ae3e9820f467c4929a1c43c8cf036c4795260889a2e26c3893f0921e4cb09f51c1743d92122e32c3c8ad10e33c4997e5643046d89342ca18c30d10831748b12d175acab0c61b44f85599f36c688189ae29a2aca389720e6449eaca50c2a44789a29a618948ce28e5693729224238ca18db27a3455930467c8589b3622b46897e252498a70a933c8d17d15a27c5f86b10e1f43c83910704999e5689f21a5d9471b6564288c31ee3451d0a901d174c70910e26c82b451c8e8db1a41a9524e4479510a2a0831ca93a40ba1f60fa4e8558c223cdb06126c1a56b0c122c4e50f2a41f44d8734b437a5490b40c1524e9d61822b9492b23dc3dc6b0c135c4a44e83929c0c222c719521c4b586b2b211a4e865a16544bf09f129174cf0678ba8e8a38692923ac2289d2e25743695a18e61835ca90d6498a49432e220e50c7490b564144932826c9321d21262accb20e234618490a91865683589326430ca70818933a4418a717e25c6188195a1442488d0725d85583d9c62b47d8eb11a1965d87910e24c8190d1861245d0679767b85589d564e1)
(br 70
(k 9 29 0xb59820a9264688a198223c2cd6d1294e43046b956182838cf0c130c4d8721824e88b0ab364304a117e0ce0ba1c88696e5d84d85d1865683045f8ad0714bc6b89927e68459a521445b5710bb5448586896e2e268494a863066d8b31f45d89f2da21c4185b91e29e6b8399b641c304ad15633c2a4a118616e19c71099144868388921863085b8f2a68558a4932344569b21822765b88f27a344569922782ccc11a21e40fe5d8558b330620e948990b727c3456522e42cc10f233a648bf13c4d89d5644bc13c569922ec9c9072d6274e10b717b1421a259877043a9e4588ba720bb2a459ada176859821b2868144ac9823441c88736c44c989171562cc9c92f5ac678e1071182648618c926445c184d11821346c95a17651c499591b63242cc8f40c2cc2b4eb2fc5243c8390d9564474a91a21444c8e141c7b0d70a93247092922e25e598ad1ee1a24e8c30ad40c2b4cf1211b25f875a0e1a233d390ad1422cc9b8479522745f85985f9522dc730db42c4c42cd290ce4dce330557)
(br 76
(k 9 33 0x309c63ec758d719d15c478350b2524868631fc26c730fb2ac0fc8714724c4187708705f1c4398ab0d220e4d89313e1dc6d1ee2de5081652a44f98e2cd39574248558c916e3dc8b90d2065749c8b314231c8b05b8fe2a45589f0872cc458730f660818e5488b1748394b21e5c4a48c917332c4995d1ee4345999e06d3046b0a1966384a891917e2dcc306d08c99219647c6791e398d71560e21843c82f1a43244113e22e839030b730c358f710e16e6087710625e50cb325c43444cb71426c826cc721635c3c95116e5643587721a3dc2dc8305d2fcae8c30d92845990f3a41b6558719661266389e90750c35d4710e19536cab92f0931fcbf2a230c27a5492f32419265a323842829f841ca7a82544619b63a4164c721a2825f89693325e1e4608ee5b93a1522fe719030c727c2a5990cb41ca1863a325ac4d8b30db1dc36d590e9166498a49424343a571077252ae86d89727641c358b354c1966d9ae1826c85599e0e315621c9798e18e4b90b286554838771ee1ac4991d2b2464598722a63ec6790325e23c38cb31364343b94f13e464c913321a41c8789d25e12e9f9530b8ade9686ca3e12e38ca914136c285390d9152ae8ab899939505192dc7d05f9d60d25488e8ab3842fd4708b1525b83f9b20fe0bab78c2a520be2088b0f60e46498e13d31c7b95d296192658b721640c1422e8b7282898491b22cc7486b12641c9b0b798e25c9f84913a0ba658b321c524638e930cad)
(k 9 32 0x18e27248413e21c67afa548bf2a62e8568c14fc4e8c31660ba182718ab0d620c4d93d1862cc4e83595a2fc0e254a5e2422ed070fa4983e89b0a142d5909f95207a90a860ab9361268594721a508a692f20e5a459903136664868e229a05d24ccb17e51c838a695a54865a325441b4568712a230c3ea8615a07d1a4c10b21243096902f13e1fca10c11c4a89993a230d6b0369961c62862e982545590935c42fd414742a463c1292b42c93117439856a8e1f66096b16620c38c7d2a4868d230c249590e426c5081962e88f2a44e97b13e45caf89497624c7d9522ae858772866090d1a41842106d5640d22795618259823c9e8d22ae4e97e19d28e21c5d1821c860aca0ba5ec8ea82182a68349866d86086845d2a4309413325c48696e05d4742fc05d31c3982e91e20d2917e2cc5b86d1a4a913a1c4b88f21590c11f4a13320e4a09b21520ee27c388c730438c3f87745c284b30c130c2b838c3087f2a45d87b05dad61f84ea864341ccc71862ae5f81f4c12cc3c8608923483985491e1524e82d0ae97822e36c9f9521cc7b8b332c6189d04745d8f61c4a90e30d62cd0b17e30c979853052907122e2cc1cc3887927a549260e213627c7b11e3184f81753b2a44e87713b18c978b321a5b844ca911e678ab84f4690ba8b8c30f61c6678b88c60ba27d2908f1d69d81ad2f40cad3242b45b8c32062741b4569651b630c4b49d3ac5f8f7092688c28284bb0e2524b790b2821cc368d250c3c821186564868d90725c4e901ee649d656832c5d2a42a5470ab31c206639d221645c569331a23dcbf0ab19230c4389f0b25d825c8f98e2a47d90713e1d29f83b95a4e4434b32325746896e15a40c6889f09b11e51c558da1dc439550d62cc8385696e30c174bb1ee1c83683c93a2dd593845341cc3e8792dc51)))))
(br 170
(br 84
(k 0 0 0x0)
(br 58
(br 96
(k 9 30 0x2744ec970aa1cc8b8d10a25e455c4f4719430b731d210da18e258a71430e450c9e9732cc51c5ba9a59cc287596d41c50ca988b2f25c4b394b13e112838c329a2cc4e88734448cafa2e9485b8a11741431435bd690da5f419cbdb321345757919f41d2929616e3994914f1c65b4a695322e47ca493f2624b4a589091f13e2cc3692d13a524aea86b883db0a6d89112912950c9f91f30a45c9699116e41c9e92726449c4f54729a41c4a4db06d8d14a4b706d2fe63c9d9472fa5b4a99072aea593f26225a2cb122da2a6a1a061a229628c6c94721e2348b8f72764fd431994f46949720649c989495948b93f50c638a31d64ecc794708d3ec3884b96e2527b97f05ba52ab863a3e16ebe89197d4dc25d5f0c896948527171121664be957246818689212d2525071212da284b49492be63c55d472fe5f457d070d12dca6ade2064a46d91705531ca49571a229c490319c64dc5bcb71b696a3a14949c49c9489d27a3440cc992baa18a720e6582aec48d1474289370d25bc3899116e5a4bc931025c7b96e1c43f92d475712ba23ca99495d44743689936a144989792ca664519d10e36244844e9531325b84cc8b9372346395314d28ca38cb2760f4af8992624b5712bab585988b26e5bc388b727e45c4dcaf08b57c5385352125247ca794214223e2798e16655c5a4a995f2ea5ad2149c2863f99629625c77129242838a192740c2dd2d0b8a5a6b4a698533245c94845264c909395d1b618e6245996e1b6b68579a23325b4e3036af66d4de83126e114d28b750c23468af294807f36c688a71b5295942c82649392d2f21b4229174a58532252539)
(k 9 30 0x22648cb30a0966439964844489195e51c2e8508c72ae2bc90917166344c30721d62bcdb10d2346b90302857f37e53c468318c713a5fd0d2ba4dcaf96f2a647c8b84d851a7a5988193729c718d150c9f813ca31543e99205793a3448f93d25a6489e9c2474718d70ee4a4458819b627c65a0e0a19416244f54d30a38caf93f0ee1f4c923a3844f8891a2174f70578c90c92cc3f9460e4498d70ee22c4f85791a20e478d13640fe2bc991d61746b89f09736c7b89491a11a908cb06d92e0fe3095d2841884e94d0ba1e8648a6a420e2cc864b0a35c2e95d2e22a894921192838b890d5943dc28d2d08d484899b223e4cc275570d90f4b792738a6c4a6863a7a3dc6585527e17483a820aa3651d1571661464e8d70620f4358cb0aa4fc7b8a120e70821a909425749691f0c929ac497120e36c85870a3a505751131b6484388492246896e15e36c818f7142b985b1f627c6184b0d6174438a32be0842846d0b754c6d96b0af1b661cb587f16e57ca99315f44a44c9032924b56527e1f4448490f663850a9a14621a5794d4ec1325785d11a3dd1711650539))
(br 160
(k 5 19 0x5343f184478db2921b42c8bf2fa41c648910fa144388d92ea4e42e91d)
(br 100
(k 8 23 0x1212dc5dada2e92e2dc41c4f12155c36cc30c129c4586d97629a86942332d88d112109d176a68a70dac08869662fc1b44e946182106252508459292dc5344596629c5f9b1484535810c10c128628c9488b48438d6b0b22fd1d0b71ee8689494316e63557129574754d12341666090d03996e28c3699d0c219c6889b1764349d5c43049489b0c22fc5b8d10ba2cc758bb21a1c4cb046a764fcba8a1a4e2fcb594b14d1f4435992e2304689072bac48908a3544694658be91765c6390b24e544538bf15d4a4c48714c45c52d)
(k 9 35 0x9f0970e634867332524ae98223c3087f1162eca10ab8e23049d0891ec2423494d09e1dc81999292434c301216e1086097518626c5b90d116274a715918e1681648691d2061dc4595917634b120c155d71044ab2518182348b711e0846189d284450690e4598bf14b3449c8758434a10f60e4bb2e24a46b85d8989466649b95f24e2dc47c8e93b21e45cab93d2cc5349f0e327a49c9b99956c1c659a522aeae98229c21a61b122ba16e60a720278b72e247c998c313a48cc12a61123985928c858db11f2cc7596b27227c8188b13629c309a22fc8d04e98228c332718f72fa5bc4989b13e2ec508c70d28e8cb30a5d43895d11d434a892d2624e4479220ba13a474498db2a649cc48c714e6d4c13a41ac2dce9176564a58a309e196758411ae45c1848713e1645348907216e2e831cbb40c5249109d1466183a49d29c2062eaea2929c828c5d3442848e8599d245c9c9ee1d21ae5d8f72343ad0705d2fce10e916608f50c234730e3244a391727613e29251a4e24eaf850d295bc2ae518a15742ba50a722868187d0b31b64e8948e26086897e1461fc618bf2a242c7b89b0fa274a7034a52b88da29a12924254c9f8450c61b42583917e2448b94d17624c28cdb0ee17e8189f2340c8a709d1a4c109d224434598e25d45648b88b176534ae98903a0b4228491366147190d0da1c444a7223a748a20d710d30c308bb234688bf16631cd9)))))
(br 78
(k 0 0 0x0)
(br 178
(br 50
(br 94
(k 9 26 0x9391f1f662c558a70d62246b9311131f628d2f1821325bcc311f2fc30497882156838a49133a441c9c9431f62a4b38eb216524988448ea3045fd5154c25e59c87a7a58c2650727642c749312a2be824ed4aea868892ea32ca91d628c9e83108221c39875044a8e6381c8558a260844afa196224518511d25442287543420eb584110e0c4be88f14e68829d2d36412410c3593e0ae548c694e1466c93228e28e4d8a39321e8ba14650c74a3a04d88b33c5395234428c3910e41c3ecc110f35c21ccb04c9466183993925e4ecb787b17e504659d625e2ea869b209f304434a92ec4342ed531413a48392f5f41b4518608ba1163f8cf0c24c46c82e8a32ec6198e11e28c4390711a5f48695e9184e44e4a6806332a0860ae225aa18a6b523020490d0969822e860a6225ac8a464bc9ea5227210eb789e8fb31a64c8f96712950ca483055d464304a9b122ba9d8609a2286a883d0e44f44d9563844f4d915d3a42ce638ab4743650d08e8725749c9415d40f4ba8baac85d84695d0eb2ac2ac7d14e1468587330411c3d05f946308949c2146748559b21033a470a1a129224758e12d60c2869960ab3046786114e1822fca3136384658da05d54c5f8ab10d2863aca327212e6586d0a34a4a90c10878fa548d927a2fcc712c1b41ac2ac8911a286519820892ad3908929c224cb06388d2bc949321121e865907184304a19d21430c622c990af3a44390719629c228a326c31c758c11123a50b08d11650c5389721a31c878d715e5d8658368d88fa2bd29342252b88b7b7a112758a307d29a4e58908b5d40c2b393213218d3b0cb08923c1fca31323984bd295f43ece903d07d4a44ec9954c8e829d5d15e2fc4591a0e62341d07f2f627623ca30da0744d9561bd43c48ca09315740e91d25a2ecc72a4db)
(k 9 37 0x31c9e97521a45c4598514e55cae8558c70418910cb43c0e87d0be27cc70658a36245f92d32227d0d0cb2ac6b85f90d18e27631d4d0c7054ae87b15e678a71c64c82e91a29a2bd2912d2525249895d28223aa69765488e94930ca693d11e2447590b2925cca089b1231248c81d11217cc712d0f62e95127623a7188713e35c538639764a461a862ea2928695d1443a485861a864fca89412baac84888b11a5d4638e315e23ca083912c50c63839196524ae92d08a144478558c315ea69a20a91c6464939564bc7d8a3a861263d897a061d27b8559d621c1965493e4a427c499761d2be86594e0994bcaf09230c4695938412c32c51c26d4d34e664a08ab1f64c8e90e15f42687f13e19650c384bf1a25e47d93138ca90a221c4488d14e35c265290e92ec619594e438c948af11e1c2a9a0e09914d5d51d2824a475010c4992d2464ec1f98b06151c7b8499c647c7d87d2644f8aeaa61342b87f1122526b84ec61252174638e30ae2243f956344a905499628cab8c71c6434a497115e8e8a713d11a5d86394127a4b4a58eb1461ac4b94726254c5392942c13232c7491d1ae344a92764e49484914e4354320e5643a8c336c48c252a180e45789f26527564af84a53d42c28c7f08faba8c8caa8e1b65497106d5246152d2621c43a8228ba0ba344b88468e32322de2645194b1d240c4f88748c6bd291565ac4fd471471640c4511291742518d27a1e85482561428c5583f9292a4af8919c651c8c94b112ae84a4a30db28e5585d1d4094c706db0a5c52d0f75d54d0a6932614258751a24c4968a7244c1))
(br 94
(k 9 29 0x5128c979d14e41452303942ca082acc713e2bc4b90d2242442ac5792916e18498a72258858890fe25c5392927a2dc5d0e886a124948452c68385592921e20c618630fe4a4893423eca19412da42cad9713121fc4f98e25e8190d0db3dc31ccb1d621a36a1c946a685191a2ba2c81248f16e3dca990d2e2174659a205b89221a2e8fa2ac918979122eaa085bae21462582115d234839b21392dc618d711e27c6885b9962241e84494e2bc24507129234e10a720e3ac6c82e8af26c658970624f41e8a32ba648838e118e09b28c8e95308f4bc0e507216072da9223246d039864a523090d06222447844aba25c1e89109b084324e1094b125b90728416d4a48f072124a985b0a21042e8858a12acb38830a115e3242e9310fa1dc970b729c4f83e9392063ac858cb1862bc3248f13e20c1c94611f2dc9786326256ca494b2da1a29383913e50c4185612e7b8538ab21c224558a70a11125b9270b73dc2dc9f11c0fad29890920e4368fe1894b46d94d292322ae83936a5f46489f12e0f436a3214b4fca38db25e50c4a56d14d4745746da62524c891a0490c3285890a14a48c8a70731d6624b70395d421c5d0a715696849ca1324574514f41442bc49c8595635c4b89f23a4c4390ba31c3b8d0afa48c448a1244c1)
(k 9 28 0x2dc36828d41324949752dc6b8af0da29c4bca086d0f72ea4bcb74348c897a9218e8e853a064c85d50d2248b86393e0c340d070d7244534ab0c7192234488e313e23ccf27208791f30c434af31c3f8ad9b208c2dd3f0f616e0da63a5e186a483b94e244192369852924e4ae91f0c33ac2dc9789c929286ab91f31c2dc7f14e25e8e89136c4bc5d4b738413663a2e0b70ba948d912f474ab0519b66b8918771234e48593b22e29ccf0db16e8384c86c96e4f9420e131cb886d13e1f4a49170c72ac488490ee22c6199623a29cd115d049c3914213e46aba50c50d2f139694284454a423c770ae93910e3687116e63831c99164b581b5296144c57123252436c1dc6d9561744494b30a28c9892f27a094638af142262b88c95345348b8e340c52444aea0c728c8c8710ee2345b86d91727e558b892938c5247d1420871b58506d2928385c4e3142a6897aea8e84490b23224e1c89e96e286578a70ba3dc3e9753440daa492260827a4c89788a6386d1164a43089f1b629c838ab27232c8e8818518af27a6391914d36c5c44508923a32cab0c929c5748c88711628c7d3044fce30a314e708649291e41b4910c92061843688b1b61e47d8cf24e3ac40ce10c930c948e313e2ac658914352d)))
(br 142
(k 8 21 0x1030a124c5347189663831c935c441da70189c6558cc881a5a2e84992f16b15e6653d2968b85350328291836afa22e50c83ade27a504a697129648c939074dc1566c8b6946868979430972de5049e981166b38ab24e5b88692354414d6247194229a608790d25c42f448cc10da1a48920e0da9e9b61820872b4e31b227c3987d26e2f46d85120e4343c8910ab544d114d2bc4f87348cb715749c2847f3326086093d1c42dc7192d5a450cd92fa29a838cf0ca10b2be4b54d28e33c9395629e978b38b74342dc9790754441cd105ba7a41c719230fa5c4a1a6e1e521)
(br 96
(k 8 27 0x2ce988c48c483fa5ea693714d6852112f49c4f493a2e28eb681a52148c26e90931574072a68ad0ca45cb6853abe49d390a229e2bc29a50c692841cd5f26e2ae14d285430fe2dc4587d0ad1242891e16f206a68a74bcc9131244448a713e744ca96f2a66a4ae96d2f4c88e330a344cc97935a27a49d890a22450b00aa909a503aa789f25e0e450c9b9125e87712f5a42dc510bd1fc719851a245c32d5f5c41a49c96f2ba49c559370421446d85d52442c9e86310b48cd692f2be1ac89839362684cc9912fa6249c8b724e4c82648596e1cca59032a61b4a498532a5c43293d090a9a40c498a314e194892da2b42de54cad12153c9b8931324f483a8611321661456a9a558479c62164885ea4e968a68e2099206a689f1b6654c48210721c44887d112144d08311a248519)
(br 150
(k 8 26 0x23c5785e9922648184c93e17a328818e619232c4f9c65bc518925e95f13e22c9c95a2441091f14342c2accb12f5c427ce11262dc1e8348aa638710d69923c84589b246324638858e61c431c5e96e11e8391936425e648bd30a38c9c8cb434264db24217a17a3849b0c225e86871077324384348869b215e64864a4217a4f8a753c385370ca17a839191565c4718fa15618e4f85e9b230c8192f15e29c22c6385e93e4dc348e11c65685eae20da868550e12448383654d4843c84c94624c89)
(br 104
(k 6 17 0x3843e89724e32449cad0af1842a844aba3126c8324758e124e544bd434525710e21e485a4e2dc3287b1161444989f1565c43e90d23e4846593931c38491)
(br 158
(k 8 24 0x4d8e10cb3252f2ba8b9411c23243dd6f0c938cc2856a929388b036cc72f53916e41c1c2818ab28c2068ba6e0bd325310508931c632ccc8b3192518449430aa25e5b9391261fc224e103a32cc7056a82c28db0892bd130ab96e41d210e21e4282cc8ab1164dc659131b66149c8b72ba4c844c64a5e6149c951266192a193116e28c908711321e54d0bd1c233c6593142c31c858a32a62cc9088b26223c618cb0e21e4a68c93ac23c858931ae30c658b70e638c5594d1b648519)
(k 9 34 0x11f14320e91850c0493222c438a32b5490a20ad2f48914112c498db0d941c4bccb53447c1ee4497a5b833cd912e40cb693325e29a4bccc9852e232c569128985681484b0ba28c3f88b1243104cc91997534a79071964bd4154416e4bc6194728636c998395343d03997a2bc0493330a1fc53431292625390aa29a98826d131b62cc9196d146544859ad28622e0891f36a614328e320e27247c5390b574910bd1229380e4bd09112c6d9072e21fc6d15d46412e5b92f11649cb8937484388568f217a57417a63824a262ba71a8242c45d190ad49c5bc791b615c3992132413636445c918afafa48848d4d25e4c42896e1b22a85b8420895356d05b9b234853c838cb14e249920694bc8f8d962432448a4e5e86c8c95c48c8e30e22647d010a6252438850d492644e5850995441543105b8bd3a22ad4d4846d56d09197a4e44cb420c724252cd68992baa6939063a9a324610bd2ac718af122615890a318e4844ca4e6644c4649492422646d284324b196915629c4f8a32860e22bc6794b06123c5e95f1d61b49b8690421fc8b85e996508a195f16e4c86ca3e24606394240d4d15e22cc90610d43891f26e9086486c93238d711230a2a484dca357448c5090354428d390a89324e428949262484328e314e3c82dca1a9a4e4890a11921c43c89949c2d226497a9a1c49143417a52c86aba27231c5b94f2069196d20e324af8971392825b4af8eb29ea190b0c745c2652f0c94642f4af23e4cce1)))))))))))))))
(br 123
(br 112
(br 151
(br 138
(k 9 23 0xeb0c92461d655db554c55d7315725a9f8b9ab229e5b89b8ad9372a29194113e51816675896b1247d531533445797350c4fc9b0a318e5646b06497a344578634ec2ac838d751c54d4b1392e21425c55927617ab28b0a322a2c88abb0e16654d8d1d62742ed3723a0d15cc59a8a0e619e59a9616117ab98acada6acc7907276544758b74f52b1591d62a4a08af27e4b8958c745c0ee5e85995347ca189f94e18eab88950c3496328e25c4d9612ae2bc3b93d272478b293d4ec23c650acae64e850cc711f52c3b93927a3d85383983f2cc4d861d612e2478ba8aa51d2d1612962ecb988d19e1ec598c923e5bc639ae0d1674b0a8a27a23e8c96133a63cb99631191cc31ca3282839b613a0c7264b313e514a98629aa50c28ca731e1eca78564bb47c2aca591f23c4f4b292d28a544ac8551455c4e905eab2274c78a710e838639071766485d97325c2bc63a8e35a2ec4ad2326c282d4863b265446685f27612e57853a8a12e5d826d7328cdb1612725e4a89234dd03)
(br 142
(k 7 25 0x1452324b4af97324e1d6518972965449d8d515e18e3544b16b40c668a70ad1462d46a8a11522f4bb1532927d8a38fb33c31d3313b45c1cc4b85096a314a28d51362bc518a992b1125d8a99522768b96e1f66b82ed512c25c4b78c919a2dc5a8951d65e46d4b315236a638c690719aa68a396b5d44ad8906aa929ba462a218a5d4a30952dc0692d042694cc84917518e3a865252514db)
(k 9 26 0x48c5ecdb32a6949993f21e4ec2eaa9a720e617a4a9572ea12a8c8ad26620e9195952447ca984aa928186949f97a2bd2905293f6949d08f96633c668ad18e2ec948b71544fc4fd391235249490f35412e878b51172ecab9371ae31c5994f1563ac5b45aa5212e2ec2ecdb1ae31c9c8eb0c712ea4a3e2e625c47c748a51b65d93b19e51d035149384ccb31d6594a78c5a0e2326b8e92861b6578d29421b68b8bb2761ae93875a6e2ca49cfb10714a51c9b8e91f636ca9a061a2a2a7a24648c4f19a2a48792928a594db08f49c524a32722f6524b2a96246748eb063ae6624529761235bc9b9492522d4638eb176688518548d117a528c51d62d4b70db4ec0c55cd4928627c8c92911e4ec4ed8936a3ac73066ac215263945252225330b71d65687d86389197a5a94f1d643c5294d13e464688daa521d6a28759934cc5d5270b0a4631c48d9523e17a329522926287d85496eb28534bb4ec0fa9494528e2c2879731321222725194317652c668754645149d0a548cdb54c286b08d729a26436cfb2465046287d9235c4535950db1d22653d0db1d68c8b8a922763aca394156c5b4a49892b45849e9495153f063aca174a49712ea5349e96114e48c7d8c909f2cc47c639b618e28c7d87313651d43063a3e4f44d93b24e4c85999e1765685d8ad18ea293740d2d09c9295cc9b8fb19214a5d83a4bb5c4688879aa1765685d96a52c43ceb0b367c2ca5096d0b3584748b99322ac7d8ad2a29e81769da8a36c598bd2822769485da3e52c57a8615a2845d874a9236c838d514632a5e8aa2aec48a2a8e0be8187d2464652b)))
(br 116
(br 145
(k 9 30 0xca9411b154cb796136a2ded6aaa266558991492843283c85529440c2a88d1a626c4a89914e33c5f9173546b45289d664166a4afa29a2cc328a50aaba8c28488bc8c522ea4aaa1480fc9d11a2641845514ac485cd49332b6819a2ec5b96f136348a717e315550ca2642c87914ab886d09518e5f44696d1ae2ec328cf17e5486a88f0920c22a97a1663345295a2aa504569891565b4ba8d53322f4a9a8e4ac18e669472f25f4b696134a6342fc9faaa1b45cc51947354ba8cf93f54c4ac2553f6244fc6a95a0a15545e8491aa3142cd410ca2a8cf474264b088eada5542a9470ba534ca9753120c42c8bd112284568a94b452418ee2849b5a0991145d03f0aa3d8b74b4524c68ca05aba8bd14a292be96f11f17a1f43d9565449b8ad1aa5a84e5532ae2fc9d94b11d4fc2342343f2764dc3d8b71122fd5509d87e8b92b15527e25a1444cb121a48e8d55845546392a12a0a462503544ca82dc8f96f23a9f8c71122645cd375c45cc1495508aac8c489d0a1474ca8d511a2a896867ae64ac5f8ab1754e4ac95151d15)
(k 9 26 0x2fc4e88f2aa4fc574bd1aa1764994d14547c4b418a9691f2dd130b72bc4b4a295617a9e85d8b71d62845388f0f62565591f4542fc5484ea7e2accd0eb2542569694529a524aa93f27a49cfb05f86117613e499650ab2dc47d6327a9587b2f2534d30d32269985249e96529a24c8a94f27e57cbb0bd4b4ab945266818638ae93d12a2945dd454aca696329618eaf9070b52aa23e6a94514a4f4be92b40c1f64fa6e0fe598af9d623e294639451665649e9554cd1f16a4b45f92b16e2344c89515e25a40cd32ca534a28ab1263ecab9331d69d85b8a9849a66a69270c54b45a85b8ba266aa9372b22a652a2612b44c49d0351d410a9256514398a527a2ac152959272ae5e49ea2a0ab292354ac95728a9da6e31ca68b333c31c6994715a35c4b94b17e4ec538af1461152aca90a927c468bd0638c52ac418ad1362c65f8a71462fa6989595e59c314cd1ae2fa4ecbb12c2ec4b4a48a134ccf0bd18e3d854cc51aa554b398f072998458bd3ec296958c70d527699866a7a4b4aa895a2a514930c512659862895a8a53ca9875a0e4548f85999a3542f4bb0d51664ec9e9552e27d88a9652aa548a28ab18e4b4aa9a62829396e8e869843c5aa56638a50c733c31c6512b44c628d512b4ec31c9d1132f45784ca06206938554d516e2f4ab85714a1943994b2b65f8aca3e23d17))
(br 131
(br 142
(k 8 21 0x9b97e28c5596f48ca789ba7a47c9d95128a12612aa889bb163166795718a0f2a2869945146a08508c69585e8af0c533ca491f2aa55c9da961424ad2915124e6b8b593e4fc54c318c915331cc18a315e2fc4183f92b34c4a495a3e7587589daa6b38a993b2ce49ca39992e65bca78af29248ce30b714225c4f84927614e6485514633cb08750ab1942dce32525142845198a18e6687b36c2bc648b52aa5ac6d8bd18a292638a89ae2c652d1f0db4fc33d2713b1aa3242ad2738d03)
(k 9 29 0x256a284ecab4fca28a90c74acdb47c5189d8d740c1569d8af29e52d7d12b34c4b8a9a6e1034655d18f26eba88fada5244dd3d13b28a31c5493729e5246999e2b42ac5293f1a2276818d749c5243253d18e36c4f9452d64e4e30e327e2766d9375542dc9d98311f54c699a113b5643ad554cc55433d4543c2fc4ec4993f0ba544648a916a4544b97529655d4115a34454d3909340c5288aa4e4ccaaa2622623e9d9031274fc9e86d93a31c9b8ad57c13a47c6988fa66352714ca99d2da50cb297527a38cbe96136c61545292a095d1aa344568af21e33467a9a2de4ac9c8d52ea6245789ea763449988aaa243ca495529aa3831c7589f94e50cb389b2662ca55d1311a28c930d216a6a8cd1a604531c4f8ad192508d713f2fc3448704d98e4eccf0a916a558938aeaa65949e8ce9d61429f8aea7627ea183a96a4ccbd14316b3ad1f0d12bc5cc2a4a10b52f43489caca4ec3e8a99895741f4d515e50c31d1f4ac2e65085ba3e1b44987b30255c54824ca9324295650a694a5e8aa8d213e228a2956194db4a42ac548ad2a22dc2f8c287f18a9c85e8d35bc4ed7b05728c2ac9d99e12612a5e97e18a8786689c92a4684e431ca095ec4851ae615e6b8d313651c2a88997e17eae831d8911a154a70a113a31cb755418ea48d10f2244538a513a2bca88e335434c648a315e50c8f8a11b63349c8a50c72a4958654a414a718ab13635c6995d07b17a2a65b8d718f38c54c6121e2bc9510328c1266390313628c5694710e34c6b95d08431c8f88f1c635c69863a823345710333c18e4a8b72ba264678ad17a348a1af614a4684d8d117a9485e8991a2334678ad2a6a485e86395640c9d8af29638cd50ab93934a638cd2925743b94b2864ec40cc90952f4a388d36d4d0a998e1aaa494b2d523))
(br 106
(br 142
(k 8 23 0xbb27cbd15e26c5f8e313317ead863a9e5c431cb71471769583da965141b52912b1232f53705b9f624cce8bf18a51cbc9554ec2ed3f0b717a8b81fd532064fc40d171034ac369852fa5c57f0b8ac22ec9f86d18e314228ba20648c639890ad4fcbf92b22e8f8a092b2c647cb794b26e2544f84d34e45ca397f2aa31c9f94552431caa91709b1ae8193f252ab86383e9362fc5e8d709f31434c818612462dc718aa17e448718d71363f84485f8aa8f8a094926417e38d672b56b)
(br 138
(k 7 20 0xa0a826989b13255c578e320618a9589d1414fc3442652b4e45048f89d2fe55ca1ae631c2bcb5a2e24e4ec9714b2be5cca09612aea288989da56a38a096b4dc0c62ac911062344487916a0ee31c6993b2b21a4990bd1122655104c96a2344d9430fa544a3b120da4e8488aa0892f45b86914e2ed5d175272225ad09128e33c4495d1462f45b9a2918578bf18e0b65e8b51235e44f83693a21c93)
(k 9 26 0x31c9197647c4f8a71f626c998d767c1a25d94b24e2468193b22eb98149c634c0fca08e327e5f86994118e2743496e29227cbc82493a21c52527296294a88452e21e4b50b5a824ecc687911a544b8851d992446649d35a2d5b506393f0c652c3f4dc4fc565491a6286a396125c244594d11812064a8b50d2c48688913322550f13918a2244a8bf16a51d130594d12d43e89722e2242259d0d22349d83447f29529069a0638c529710552ec8989f2660551562461491f5d45d98e4fc2549d09c9731c626c4ca46254b788fa06a485d92e29240ca59571c62bcc493327e274ad091a9229299a7623e1c6918b734418e5246b93727628c4ecbd2a2919331c65dc438b713e52c4bb4a2265254704e9a22a65e87915e948a989193b4fd0f1491233448190f2e227ccf534958b585046b8b597e2586b8d32aa58c7189d51caf8568f62766788706d45d271594dc38c7f2ae2768788ba2626e6394d05598e34423c5197a17a8182494e1545d817ea48bb34cad0630d72ed0f0a715a33d570bb1e431457ca09762ac9d48c2724ac3488f28653cbd21e45c3c94d13a2b4b70d348c950d226c448310f25245385519e2345d93f1a22f44f85f88797a20caf8cf17655d3b10e25c4ac9d0bf2649312b08f1564ac538bb1f61f45b8a68c22c24b8879ae55c6dc5598e0f4104550ad1f6af97a1e44ea52ae816a9497634cb58cf1c651c3b86922e27234c6788f93909f34d2b0ee4ccb58e327e5353b0d331c4d84a4c72ac5ad491434dc38d570d740d45)))
(br 91
(br 161
(k 8 26 0x11e1764e9272aa15ccc82753b3ec49cb315327689857a3217aaf889a8e62c454ab98e2aa4ed1f0bb13aa28938c729e7188fa6622a464a29332566d88f8a0a5aa693f554689672562744c89515a5749f9792b22ea555391955845bc4e9f625a5d46993b15e718438d117a5d42b8e312a564bc96a272a882eab08e354c5749fb2a23ea094712b2bd150b52a6938c69752b28c80f52d2ba1714b555092a68b09461535546292b17a564a8852a9a2550f48c09f2ec688b657c2553312e282698bd2ae11e668a90bb2bc44c7196a11547cb18a12ca5141a28fa7223e9593d2660e64f89c95e638b291928a87a2e0f2284348d10b62cc649390ea0c25e88914a14ace8ad13a2cea6868b9251529)
(k 9 34 0xfb5044f97718943caf9332e619aa991723ab08ba88991e47c8b85a246be83343f5942245e8926042769191f5bc4b5471611521844497d23e2549d0a91611f65d46893b554b79c62ca614b89470ba674ca9334ac47c4b439ac25948b9131c6604992b223a2f55107325a8c85792d23e2fcb189fa2651c4fd2b29e22e13a9591d4ed150a52b44748a93b5142461335047da3e38c6992a2a623ea094a095505192ca1b74cd4515343c48d4705b1529d8af04aa8a554548b31c62469689b0795843ed0f1414644b94723a6d82828f9192948e97a24668a9a04a94224d2b2ca51c4d8a72be2bca78959d64ec5d8d317e256718fb11e266559132321f696a7a49c4fc0fa54a8245c958b50c28611a24cd4d12e51cda9792b2555531614f42ad8914d5944f89d0b515e3c8298424742f475089154248a68b530a2c86915a514d69994a40750b3a563ed232be51d2d2fa1fc4a8b092d12a18a4c95f32e5ad41142594ac94f27a2c2948ad117514a6aae2aeba8a0848d574fc9595115a2aa9e8a11564a51304c926564a293d464282b094d1422a456975232314559292f493aba24e24e7187311e36ca784ad4125a276548a52aa56450a2627e758ad2be276ab8fb21e51c8c93d0d153499895a3e146146a082ad416ac3d8e313f49c23cfb0fb53450459d4d2942ae4997508a3145852d17a4ac55d6309353452aa60c254c968af9422bc8f85d9f649d5548c4ec458bb18ea28698688bd2943445507d2a42854519a1a456a5205e98e2285095224c10839a7633431d1f23214a18456a8a28a5d89e95e282948594c72ea15e9e95531a154574508750aa3f8aaa1e4a4569330c7514690bd2ae2a6aa91528a5949d8af0c728a8f8cf24e3d82cd332a644c9f45d39))
(br 142
(k 4 12 0x2c5192a124a48a912e2bc1a4cd19e0845d929)
(k 9 33 0x2461265d86b13734c4f945038c598bb1a65546b8ba98e11434a5a5444ad1511a29a8c8d7a8216a9fa461520d128c69a4625c31c9312b53c2d4d72de0c671a8e246574a690f266455591232ea40c999b60bd15e36cce86514c6ba5228224eba99d0d6234c51410a3124a682ec94b3e524568d12564647daa636cb793f21e47c6293e11548c959272fe54c9f94f23e23c4e9370d6074b799513e1945a8c51a64c85dabe1a68b88b8e3515431270d754d6504aa4655827ca28cd21e224a533c25ac2896a865143255522e1a22f4b29452d450c5d0e355c6d91505d31413a5a8450ca3142bc7b22e36cc291507a1a4a287715624834cb526428a534ad25c49c5694e226678bf4ed2331d1535a23419e8aafa232b295f04556431c9129a154534650c498e2844689f31a154a503a98e45891a8e29a454ab08a98e43ca393329a6985492322a47cac97e1366b8a6855a2a2947d88d3ac6889e94d1d65e8a697617a9d834cad1a254c558db38a594ac85d9662ba6391511e51ca6a8a11723e2cc9585b0951a4c70d62ae5f96d0bf5749d85299e1d4a2a8209187e3aca098e36c478ab1c635c2b4bf2763445e8bb2bc1d45299a0ee5045589129240c508a50c72ba51d451474ec4f86b3140538ea2ad2315e114a48bf1524c9ad1bb594093594a91d62cc699535045e94d0991d61325591f1b633aa691921e51c3125849929a918638f627c188d117a528e326e9682bd854a4aa8a3847aba11e8a8d717e524688b331631e21cc717f1cc51cdb1f62569b80a4bd46454d0f2da2922544688726eaa93d113534998aa85fa822bcb0859d41454b69a125a1562c25faee26ea682cc5d91e34c6287354c2a45689517e295890af1ec3443148f17a8780fd5315e2f42950f2aa1aea3859aee18aae8950932fc1661f95d29240c6b85e92a3147b0a18af0cc8f31d230a9226142959191a2718638bd1a52952928d39)))))))
(br 109
(br 142
(br 131
(k 9 27 0x15740c5b53f2760e32ec65aa228c48cb713633e5147596d0e64aca08a331433e4f56b4642424fca29291c62dccd87ea7897883336b18b19a652c25e504608a12fa5ac8a98e2c2a78eb17b52c55d2b16f2969e846a7608d4ece31510e3124a588d1191d4488a914a9f853d2d27e5f52112311f2ac8a92b25ecc820ca90a526c69a5225e3ac615232565442dd3b25229e9094b154544698c9355892a628a1a6948a995248c5399a2244985297635c6285b0ce22c33454942124524c10da0ce3a83592a1423054511517667821d2b34c284608cb244ab0ab0c51762f4a9194514968b3a767185b869a420ca4a94929a33c484a50733145e8aa18a38ca30d318a2dc609aab9853c2587f1364ec5fc872de27c3ac9093b28a3153f0c516ebc8519ae558528bd28a9483f89f3543546551c4ac4853f09527a28545062a7e9d8a28d3276948959462e6c685e9d625628a9db3e09e5256f07315635c9493e34e4eca693d29218ab6862b2a1465e849a322a66b8630c92845cd294bc1425b8910c14ec5187f38c97)
(br 101
(k 8 24 0x5489318e1f4518771921523f89d90622c3a9450ab28a628314910fa1c4870aa122a882489598a508628a93043ec14a9990319a38c508d6464a28c10ea154890578750e6514208530fe464538d638c598c531222c154579425b87195152c2ac508a5a5228c7190d15e20c9b08c92111626c224b72946287198221a2a86517a3242ac979462ca15e5ba520a30da5588b14d484294910fe314609572aa5482ad6b25e324aba2a276a2ae61222a45987f09a4fc2486d19a15460865112454aa860a8a1529485296e1566285293f2525e8488a894a8681cd4521a5092e0c5294224bd15e324d5)
(k 9 23 0x4f98e334248751762844f4998a11cc1d4af23e21a9d93f252514254a981d59722e51c9d96b3145e8af13f5ec5152955c08ab08a918a47cab1610c745c918a923e3149fa320b0af653d7314d28a86862a4654c4acc710d35c9e862a3e11a6343685522ab68ac90d0eac48548632da7d85e87546426d294bc4b44544a9ae18247c6b98a23414a979672aa58c8f95715e534fb15720c4bcb318914d1550d1162ea53831c2f19e5049692326c2a4d305494a949460ab25c2acd71f6a88cf2843a87122a254698639122ec2248699a0b60e297ad60e61c4830678d32844d8751241c4c504aaea5e855d970d6254b38832325449694518a28aa7ac21061a8418a91d658c9d8cf1a619a7d83ed7511a5942a97a16c96a9a175284ab966166454b08af13620c9d8a129a2a490854aaa266868c51a12545649d8aa8a147c8ca8a2ae1d5293042ac8694e5b825c5096e1fc3c8911465b48c8bd99a3245295113e718608910c128c9d83ecc11c620cb396e2ec8f84a8bd0fc1fc8f9a60fa2dc9f11516e11c5d86310334cc70c25b93b1261dc458bb1a638c9f96723e35ca889f0a42dc26c5b97a2a8448bd1765382443d9761241084d3021543493f0ea0eeb585389f1f4a38713142d61841a8592f259c8f8a717631c9116e5788f8bb13b314ab89320626cc48af294176628af16e3c89086292e12a5186918e2bc6096d324d5)))
(br 139
(br 106
(k 8 26 0x4898a29d1f0d49987315657c818af654a782f9822547186393618a3e8608489766884e99614a0d22596e3565b4a18bb22431452932122136259a60d12443e95f132314398d312a5e823cc51326ac558d10970b65b8bd0fe1ccaf85395e53c704af90329e1cc4199614e698638cb0cb2bc224b70e634c4190317c1965b9c630832c8312f2ac9184194e2bc26c6315f1cc5e8d30a529a11eb092f2ec718ee12132c53d430c623c448bd1a20c750c7f1332dc18c870cb4ac4cc81a3e11e3988f9822565d88f89934c34c3f8ee29271831c7d286314608d31c617c529552be2dc9b5fc16e608e30be256698a710618429c950c12443c8539a21c6268304bd26c38d0304d91e2b816c8198229c2898a22c2f44787118aa0851c4786310e38d8f282434458bd2864c8688ab10e4eca088b21e1fc244c51362dc9d0a7206182a1992182ab825c989762446894a11e1366088199226695895a8e2da398b72bc8d)
(br 101
(k 9 27 0x27423e464998ca2dc5947513628a6293226628a4f5412ca08ca8a35a3e2723483ba1a21a534a290f15626d290a190f4cc97086a8269462929144b784b97752c4f53b14114325d2b103484a50528b0aeaa187719e614a296d145314570548c714e2dc509322742dd452cca193b29640c2a4ab16e3342ac9714e1dc25c8f13d2745ed451365282cc970d12dd0d1031212949998a9785d42ea694a95342cc5b9a212ea2843ca91423459f0d1152b894a304348388b7296304a497528a5050d10d2e26285213a5d44b91911629a6389118a3045513f26655ca484bca557ca285513a4e4b68c118a98850c948891825dc2283a4ac5156f1c6534988a0a7618a288bd8ae2863d903242ae88f89729a40c909312964ec295331393625d4a10c524466cc10eeaa8b284f4b2a52509211a2244549410bac48b984bd4150c504c51368a89e8a594a2524b854a2a2329588aaba182206638ea18e304550974349d86396e0aa9088198a06b2940ccc509767c2a53b25216c908c14cc2dc629665e8578971422944e8454a91c4314a1a660e23a85509218c635190a690d2950f12f4842645f49d5141422a543304c9)
(k 9 27 0x818beb124ec325430c631c628a1a6628272c558c50e6c38b314d4648786742bc4b97a97852a1a6143a8a1a2a1e41ac8b08f2441ac4b99e274a282cc9d11e33c2d8ab10e26c91883116628559a617aae89495728aa38e313308f2ba232539472c64a4575231474cc22a549c64bd3914f25e38c8f8830be959ab04da566798e4c95515f15f51455459a8629a549850651365543a9a64640a1265651dc554b2b2a14215e4cb120ea0ea94a7a1592643503d9522cc95048949534508aa0f629a51caf89b156284869432e6575395d42ad1514d1654a4cd85732ab083a8b311523c4a8a6a1a12a5d49e90d194464549655dc1d5292f45ec9484c94211e5e91f1061c64685e96617abb8770af27e5dd5f55c5d4a285eabe5ec31d1915f5f411e4baca11a1485e95f45498857d454a52f0450e32fe52ca7a865849e8ab13257c3b9193245dcb292f18e6298225621e95ab21523588f1a2464a7aca484998a185294e97850b2a11acd81d4c162450c4d189069595290b9a5eb887b14350450d4d15711e48caf020d412945596b22a4ac909310ea0be2ac479a527665d4d312173505290ab0e6a78a2a320335cd2f141276256919292325fd650990994a4d347c284628551652948a88b29a254a08cd1a229c9b11f14a4a4a096125e5984c84d92a1d44784d98222a598a1115154434d10c14a45489e8a917625c8692b294264c509b53c48ca72f42669d8b294a0cc515290f6464cd94138cb7)))
(br 145
(br 174
(k 9 25 0x2a41d4bd2b2132328cf17628c31c17d23c5da721f4bd3142a5890a927c13f23cc13243445716523413629a2f4c72ea608cf176694518baac22564c48c9612e21e4c51cc29a27e47982324b08d718a5589d16513b264e30990f6764265652ae6245d8cd1a2c28648a1ab21cca888d2c22ac7193b2de5c4bea2a2721d529060a725843054318aaa81565486d0c65349918e1548a9ad17627e1a45d8ab2f4669551613243e8e313a225411310a12544acc517a2cc2f575054966b084acbd26c538478753ec23c638aa25a5851511518a2f46889fac228c31c751f64ec4685750c132a093a11a284e311f5541a2aa961282535292dc5949d9392820d2b089b1422245483048f2de2ac990ac982be8a1aa61a4448ea22c398d319a5345185713e0d45494106091e27c955d417a6388f1542a4508f20990995049d8a30a93246691e1323986497623456479242304c509698a2349d0c911a718468c934428231cc95540ea509471921a45ea52838538c909924241cba93918e524c50aa2863186490323431c710a18ab31c16c8d21e4a489094932699570629324d86b8af94e50c5d92114643c2a97a0d23c8519a214629c4d8690aa0f46289d93a5b840d3b1ae34c47c7709e23e3f8c72c64fcaf89f0e627e4d88f8692dc23e69844936264bd304d5)
(br 138
(k 8 20 0x518892f45485f1a23244ec711713045f55506097a5047f19e1aa4e457d652a23045bc9cab268c64d3b2f44782fa5e3245484c93a38c698628bb1a635c578713559f15917a5b89c9d629219b265591524bc968acade32ea096555c5057109113a264478b9a82be9550fc0ce4c94114607e6a84d03f2bc4fc9b0bd5442645f09933c6895558418e5e89d11217a33e51941272a48791a23244a8a4ae22a8ab895a864e434c8f0c9554718cd16e2b22a4c115526c265190d51822549f9552a24b56115127268b1217a11e2acaf09b28c6483c8ee18e286518eb59c2ac9d25a5542bd410c91822f4a90a88c51466a9892e233467879139304469551926b82acbd0bd5646a96e13232428cd52862dc23c5b97a27e2f8cf3ed47)
(br 150
(k 8 23 0x13218e7190710e63a825c45352f2a4518770b896e688a68f228441c68883942948638679524c94a15207e1d4b72f418e528a126c244c48a115420e5281f8d10fa6742989b1425b84e9221d55512112a4bc1c45499f11f33e51a865b43a9920ea2f4d312919e3446689d026854b3ea194a26c698ca12f0992943d8c291e684e593b04cb3eb787e2ac4d85cc3f2dc2a8a19922ce2ae50c648a3595073142dc978992da59c5e9393521dc55cb28c913e28caaa0e54c18e5ea9216e958a6956152594c492b292244b68ab282334649c6a38a18ab94d2dd31)
(k 9 28 0x65c51cb98b720e5e8a91c634ab09431472ea5ec289952b25c4a894b27e8c844852286908b29a212a648c68b792a70ca997d50438c8d047c5792a245191525049097d62412a194c11461a6558c707a2445b97d4c46545c4a4871952344b0aca6681a64c92a624b08c91071d466b0a0b741cc72664ed730832ac239790f62de478beb121330fcb3136584344fb14163423d210c94c427683a8e2de52ca993f2424ed430af38c2ca38da51f650c9d94131a2de8f932528c4830a5b94a324d287e15ea3859ca5264194c12629489d838ca52522ecb70af4bc3b93120625ed29491824e84884894632a2f4c116f2a6838c293a14a7184496e4a455055a8e182468a48fb11628e6394312a67cb790726c2ac3f1215446984ab1212a988a19a234a6486394a15150cbb1291e423e128bd0f214aba96e26225490890a861824d9852762dc9d1032ce524244d312150d8d0cb9821465e8b7154d506994d13b50c6889b0c92545497527e4e4c110329438d4918a152a085348f94a1c6468519a21c66092114223ea982aaea12a4d8948c112a484a396f21e4fca9ac25b89d85195311a9c887a8e29c4d8af91f2c24ec4e9472ae819512f652ca18a1a42525070578a1a9260929143324a88c514e2062bca50d698238ca684892a614b0a7215e244711a628641c4a94d2ec51c648f228e2ecd10c128e47cb70a528e4489d9571a2614a89890b7534949431514fc908cfa9252c314a88b74c420e62a062425bd4710734c3f35555))))
(br 151
(br 138
(k 8 22 0x1432f65492b28a28a6282498e2541ad0d1712caa38a0a7e4c84897633a448cd1821462bc4ac9b14b35c7593b1635bc23d5312b1ae50d0d05b4b42ad1f13b1365bc58d5327e55c959731d635c57a7a0b61563588f21a3985b98f31c18a398ab11e50c5b9660662dcc78a195e2cc2d9590aa1245d88c98215ea884c9d62297a519630993047589b13e29c5786096e35c6786505b31c2290d0e23344e8ea1e428c4fc9711f41c4aca2b360ee6389d0f623c2644a9410e29e8ac87728a6084a89914e25c47aea14641c57cc71563044c8c51244f45cd4b2864ac608b9ab28c8264ab13a23ca190d0f2659920fa2a4489393459f17a3144f95f13615e32c9592e0892f42d97613e228d298e5e42c2a08e217a2a8578f21324acc91515c44e86291f5142e26286488f0c62ac4d91a9885e96e0d72e22f429332514c1051344d5)
(br 134
(k 9 23 0x2f41929688f4848f92d0991c498aea3a9a516b254324cd17611e4a49084d1a22ec9c88930440c65a065bc9890f2c654d650751e41949109931c5d4cd1462ed7b12912e2546684c8ca28c638b59653042f4290954c44715904aa865656524221ea6871165504988c6274163694a0aca46826cb893129a225752824a4469a51543264e4a6ae61fcac89714e0fa0e2534994a45057d2922569882925e9291f5210a32fa9d8468d72c232d0f354063234c119e2865d8ab18e5041fccb5142f464881b4a1cc4b8d113a33c9c85189d18e2623899634a2a8b309695e4e45999a18ea288f95623450c5798d3545d94a0aa514b28a10bd34a6086093229a28a4c8f228a1e8608c7274112909652624b4509455d428a5d92d2546946a8bb12a54d390a5334b703f94a2e24e8c714323c518d50d54c46686a9761925944d1612aebe8b2a062f43357510f5242653912b3044b44e8d54842f4a112128a2849c88f292ac809251ae62acaf84747cc5)
(k 9 25 0x1733122be9f94b1710a4a512255ca990f584b691f11f11f54c8c93929e156a38aba1e2862a483a7e15281aca18e206228711565e42acc914f08e4789d28e484c511f232ca8b68aa152a48ab8b8a524fca389b29e40ca48c5504304818629512866a9751322e2b789b1710b7664a8a561294ad39151244a582c92e2ea304d128e584304234c94c4a485f49d1aa18a648648c12345c5610b09923ac638a12fa5284b8a15d43048948459452d294b42625b8b318a19e142628e654c3154b0b35b42cc912723ac638a99312eca4a1ea286689db4a164968cc9954fc2e93127250423c26c28ca191e2ec1b4731894c43da5224429d530a90651b49718f2c62a6a1a3214e1c4cd11ab295104e88791e4b4af97d3622ca2e9392325445e94a124609a232a2a854852aa650ca8aea2724fcbaa922ca43ca49512c24ec4e92b25466426529292325452069e945276608a51212e23085293a2e23884a4a28b717a4e4a53443457d0a51e466823d2128a234c909b5241a23e8c11572343b88f0f2544b68891f66a8b0a9650414a689954b42dc9912225454c7d94b34a564ab8bd0fb65c4a58915163cce95f15f4c45c44c89d19a654ba9295b414aaf8b72da3ec3f8a2aa24b5211315251f0d292d1a129e9098f2ae262ba94b19a47c505711294fc47cbea0652890a76242469522524c4b89972f626c5e52d27e0bd1d4668a958423d3d11f61c54d4f14f13261d6327652565050c59b3e58cb98bd0921f9650472a635847a8e0cc3245292e18e2a8518ea28625d4b1530c75d44b83d27e14a908a98aa584b18cd31a694731755f431ca5896aa675832899296484cb93f0c6294ab4645845946548f20ea985e81ed6129490a5232a4e8bf98e242584d51611515c54543d4d)))
(br 140
(k 0 0 0x0)
(br 157
(br 148
(k 7 26 0xcb2aa2c2594318732ae4ac7196e29ca082da1a224505332863ac5d9211a42dc9f0cb09928686ae20ae5194a0f22844e8b28a32f4668c91d432c41c999532729693123e27c869562420aa554b73545942855513a2644346508a2a4c108913a0ea508991520bd152879652826595f0da4841d4eb0d555c228655740ba20e294609aa4e4b72ae33c4c8c95142ca6087914e584a08650c1354668ab1762a4688b28ab1525e8cf14f5acd3)
(k 9 28 0x1920bd15343d2d5944b471a062ac6a93d2a2524a28b2a725f4ac8628c93224b45d89ca1e2a22d64f9572ce53c579aa272318ac88a96b15e6a96e10f4e4d30d51822dc358a71964fc6797a13e7185e9152a44b457a86262322192968bd50c35498aa20d615e264d54e455ca1ab218243d4504aa7269a1a9585189685ba56869532aa40c5582ec5ea862dcd51125f4a289594f5ac4ac6a88f112254ae8872c6594a29551529ca8218a2baa1a5a5146799530a21ed2a1a354aa93d145544a485650d25a5053910f65cbd95f0ae9aa698649523048194758434c2f4cb53453c294b896e2ac608324c15144ac5455729a57ca197d14340cd514525a4f4a69032863056b17338c4f450cd528a65a422725844e92d2b25e4b38bd1562c29f8a91514f4aa97b29250caf94f29a23ca08e341c2ae908ac9f632ca0a6615341caa8a1a820d12dc5287d93a52caa85ea0ea68454c12426489988f28c484a2869982314bd9152be55850d450c953441d4126664c5e8a3674504a58519921d45296f15e304d39216242dc538d119a2ec5794b2be5cc608a6a8a554529071469c8a194d32c314608cb0f2294a58c9841a8224c5595521e57cc28770ce5d8ae95f1412dcc098909d54d070cba8a2445e8e64cc5344854316e2f453aa20aeae6a19461762ee5194329e14a28d730f22653903993e314518a714518569d3934c454af3541462baaf94b2aa4ccb99aab58518148912b26a94113a2842542ed452941549f0c11a4304ab0ea14e154bd13914d154a18a113e29cd3089143173534349822855d19a02a9226a98a2825345e8d61aa2d6518b7264354628bd1564cca5871132504a699228628ccb4341895cd4d2a2324bd99732223ca59a52be314958cb282554d39154c51f))
(k 9 31 0x174275571544182a8ba1424498232ac488fa1a2bc284cb2c213a3882e8f231e4c8a2b4a0b31a44f8a71462bc5d9610e2624448b71f4a69ad17a156304aa86a145284b09ad3122dc38879112275852822bab282f4174c72844b831d651c41cd950fa2cc4e8d70926c4b094d0abaaa2be9c9332da4aca58b8a864f450c6d30a5345e98205d0dab293313a2cc9b05e825d65304a103328c4d89c95627c538b32666c4b094d34c2ca508690fe3c8a18509a626c27cb7264750508751360d5553341d41125798228c699453441423a89d28a4cc4ccb29071562cc1154502aa0ea98fe5045149f07d2f4519922a45791f2ae58c5cd4b1c6b292b0bd29c136b2a8609b26585282346389530a927c2a4cf15d28c558518c141c2f4d30a92ec47d950691e432ccd1a21a23a9330bb2244e8ca13f050b1228a3096550c5594141ca394b19e3ec1524f49f91f32ca2a1e26228a435434ac23ca1a662864f8a398917aa9841c5583d2a42f420c359523f89992e17a4d9470c7654b884da8a2a68693212d19a54cb28bd50cab8af1531cc312a98a99068f8319f62cc32eb5850887106c49534ac5041e861152718c489719a1c4d109f996694ca9451424b53313309654c968fb27cb70b72865342f42a8fe144c485ba1e3123983db4a1924f8558b741c5d80947f4e429e32c87947112b88f21324d89d28ca5047cc11c623c4f85b11629cb712623e4c8528c62866989593614a4ad630890c65d84c9071124ac6915f15f47cd116315f50ccb0cb52c3055511f0a32dc5e9f625657820c6594713e5b8af2968783045507a2bc308992421b43e8d11c450c6381f44493147cb71363445793a1323c83f8ab1432bcc904c95e294a286494e0fe558b70ab13a448695a32f42f4d34ccd5)))))))
(br 106
(br 139
(br 91
(k 7 24 0x1391162ba4ac4b89d12b254a284ba1a23e638bf2ac2683f12317e2d844a860663c89f1a224634423d430959a22244ec69156164538a519e4184ac538d2458528a718c2bc9f16a31c23c9d97a1232f49b0af63c0fa688a713644c638a516ab29760e947c5e89f16a21cd30bf14a23a349c6246ab82b545286528ad13612e449132762bc418cf30e49c5c47525e1e45e9a23a429c8b0a517a3484b956314648318318bf44c71873274cb)
(br 100
(k 7 23 0x1dc77314189851551b4a695d23e28638c8f0cb29c2950d09995e388551a225438c32c3148f5843c857ad620cab97e21e3984388f2b42fc9f0bf2344a48f93b23a4c48a92f29a106a08818a1a7647c39a8a28a3889192f2561ccbd8438c54ec5791a07916c468aa14332d0f2ec1c6468990a72745583997e608818fe0a71fcc7)
(k 9 23 0xfa0b6136b191262421cb52621e4454e916711e4c4ad0e3234234c518911a2b4a2a4215a228d1069ae65143c9550678e311e55860a424a48f85fa1eae8b98ab2d427cd10691396249110f17d27c49cb517e5cc550cb0ab34c4d9432b440c488b995a43caf0d352c27c27ca58d12fa474ad21e5ccc492908d0aa868948e211e4a860a42594625551756b03f89f34c26cc70e92b42fc3f0c755ca185591e0832b49709b17c2ac819c614934c5e96329654cad89d20638cab88f26650c4b14124e56c478ab0ee604b790d22a52c4b8cf0698ee54c998c728638d2b0772fc40d132d42424cd032761827189d97e1c6ab85a99e17e628d11492265e8ba29a40c6395726659c4592b28657a8e286176819330af14e25c9d84c98a11d3148b0592245683187726c1149d89721ccb0971766785d8a726618c950b515a29c8ea420b390f50c3b85132c5389119e6885d90d2be4683d88d1365f84d83098a558818c71fc136659c6175272aa84492a6543c8690954c410da109521a5d43f85513a2d5611322825d45aa3a34494874a429394a14e2862baa49761765f89b0bb22c4ac8f9560ce59c6889133c64d731dc908c508e4cc9f90f0fe23c1fccf0bb31c34cbf14e5e834c989211652fc87aba33d3b093a9250ce313b55c13e5f85f9362ac678d340c5a8af94a23e31caf85da86578538879312425d87528e5cc50ca516a1c6ab98915b2ae8188198e17e12231c989768f822cbf10331caf0bf05109f0e4bb34430529554574524bb08f5045f8488e631c27c7509f20c2ec5695e55c5045da0613e2f83a9360ee13ea49c614926cd10bb33c55d7d45523)))
(br 145
(br 138
(k 9 31 0x6784894714935d3f36a07eab860a3e1c6614c48aa2dc2c260aba2bc2bcad09115a1cc2a87b0921b4559570fe07f2d4d714e2fc13e5d84c99e518518c2122448518ad1261fc5389954c5b84c8a315a6981124f89307f2ac3a83d15a698bb0d22dc6b8555745942255d14934c4c9911472dc8e9821822d4450bf33e29c398519762de4898d13e2bc5b957564bd23a3156115d55c8f9a52860d71365e94314eba84cb1217c3483d95e604bc8e8aca57cb692f09d5645692b0ab0421324784d27e1367d85509b2ec16c8915d13631859cd315e24c558fea484f89319e1ec559d22ba15ea189327e2924d8a4a56624979820c5176a089b256be8b70ab05b26c519850bd314488c2a6e2923189b9a62dcbc8ad4e4c707f2b62fc6b8f225631cc91510b2aa2654978c10e42a8790e22a2568b72fa5241095d1122745e8c93444e424c550912acb29512c211a26d7305118c2fcad18562426d470638ad18a9c8fe29213e1ed5f17a544649ae17626c9f8caaae5d4be9891aeae8a88e21362eccc94918e2745a89f8fea086389d9561764f8b514126c5f96b34c59c7d93f17655c5188f1ae4bccf18934503)
(br 142
(k 8 25 0x7d0349225684d8524ec4f87f524a68a318e1a4890a2624164a518a15a908488890f627cc102c8fa5ccbc9810c21c43c88914a1a649d4905d8d25681f4b5484485891543225e81908a534388a52422b551026cbd27e1d4528c716a2a8d33122dc44a820da6649099209b31c698b527e294991510a52564dd752541769f93b55426e90890aa225e9f8b53322e6a98578da29a698578d331c28d570b9976a48c49ae0e628c699371fc4ad4b057a421a52709524e2665f9510d31cc49ca50fe1a66389595e20c5cc978488aa628cf93f35d030d71764fc3f85d98a1222a8ad09a26ec08609a65e87e2ce2aa3a52104d54c3c8932ae524a5860a7e09133c638890d73044cd8109a294568d307f2f45593f40d47)
(br 170
(k 8 22 0x31c34a9218cae86398229431c950719266489faca0a2a881f849ae69c849b1232a0d29c9892a638d310630934fca996f18a55d410c72e69484c49f97634cbaa9a0f627c7d8a347c2ec9883d1821a427d2124e11a4d8399165b84f88b0a331c8389b0c1524a58e32bc2eca0a7613b2ec67c388b724e2b69d89095e1f9470c133ea48c4aba1266481f44d9821d46493b13a2945f8e315e949a215f2822bc3f18e0ee628b528e12751d210af976ae88f9a606357cda97e0ea5040fd4d0bb57c528a396a2bec483197e2884dcbf2c25253b0a313f0a47d8c75cd03)
(br 166
(k 9 31 0x2ac5d8558fa1764490f1226082249f15428e608911a41a8fb0bb59c678b7173091584c2aa615d48425e3e8530fea48d719e0a4a30692b4136489160aa244e91212ba308ac8e21e452844c7d8832f65d98507a0a44d9470fe2b46b85d8aa9f84ec459590ee9091f2da4a4a088912252c9d09f18228c4983d0c21e46789113a294559321572769099215a2ec458cf2bc16e30457a427184d827d5d25247c1f9762ce634af0248ad2ec60a921f66785794a15a33c910bb0632bc3b91f1224cca58a52ae4e9a20e20fb54cb71ae2642dcbd15d26c25811c4897a678478899265d44c8c215d3ecc10b72944bcbd8ee2bc2268f85b95e524cb97b2ac58c568a52ce24c898b715e4cca9921067aba2dc5591f2ec4f14912635c5798523e184a996715715e89a7211f1063ecb70ca524568979361dca30a1a924c4228591a2614c496f25263cbd9672a6184525395b42623ec8f9562948987d96e2bcb384f92614a2445511348426d4313a3f8154bd0cf26c6089309128c5b8ab05b9568f860aca484d331c2726390711e4bc9f8a528222c519510fb11a678489763449d8a88e23045452109f1562b45e9732825442f5071a2182c488b2424d84d8559762f4b390719e484d314132503)
(k 9 27 0xb72b47d98e559271c612c248639432b6524bb0be24c3c8552060f6286638e3274274d70735042f45393613651826c26c6d24e52c168bb2f49f09f292a88308c710326c458a70a26b43492a18e2ac248d719e154938bb21e4a4ab84e8bb26c43c8d0f228c7185e96e3e88184f8ab21e24c3499f14640c539a62525f89d09d35c1cc1b49b22629240c4798a2b44dc7914e0d24e84eb4a282c484db022823184da7e1390c65590757c26c678ab2ce94823cd321e44c5190724c2b47109317a5054331c0bd23cd313a24c3143995628ca196722c719324845042429d95f12643c9b9765948f93f0ea26440cd71274a44ecc395728e67cc793725249c8f946206638254bb0d22fc3f95715638c5196e16e40cad3244849d8a327e33c8f8398bd0daa495709b2fc9484e4bb31c26ca702892a5b86249b2b41f456aa22861f48f965324d10909264ed3111f2d64fc5bd610b73ec939892ea23449d9f2866348188197655c50c6394613671847cab1462dcbf15729217e5187f2fa1d428cc70aa2dc9f0a71290e24f9ae07327e2fc718d72643e89325431c4f8d71c117e2349b0bd56c224fb0a34ec27c499761a629c750d31762345f851b1a26cab05b2c65b8e317909b624276b28e635c954e42aea48d71361a43f8a198e2dc718952744a53109509d26cc783f0b6276b98b3a0614e6b8b78ea1365e8818d213123cc493b28657c7d484c1)))))
(br 142
(br 129
(k 8 19 0x19e25a4e174b5147254b18a48ea5342bc8715a12a0b24394a23e1f45a82e8b2292258ad2ac47c1ecc51a412e51c9f0a52ac3495729a1750d09f95a368678bb0f618c5688709f5acbd20d9d2943189512735c718c702526c604d30cf3145641f97e2b24fcbd0bd2ce56834d471471fc658bf23eb587d8a51a638c6b90e4c8529591325b45a8a317a0e45f84f8ab12a2f43f8aa97e2b267a4e24e718d707b26c16a67a8e31c890d316a13c5f8af23e1fc4d93324228c31c4da5e05526c8912b1364cc33d2f0e21e451ada4986b8831474ac5d93b1c627651d4f16b2fc51caf16b4fc4fc9992b0ab5f49b0be9764ed2f07b2ae41c9793327e5649312f27e694b5a9a6084f84a8e32ac4386d0aa1cc3f8ad0c52fc2b4af052a5e2b4cb071aa2499470af35c21cc70bb304c9)
(k 9 27 0x13720e2d42c22d53b49d211ae26c7d8578545454fd7315e5d8fb19e54cb68a30af49c22c4ca921564d86d0628a4aa65d89b27c18a9d8af12659cbf13b29227ce34ac54c7187f1ae2e657a961f612a71a6609098a1365f8bb27c4ed4f0992d44accf1215cc26869062a563a4b589f09a176499161825b87f30269827c839450a292a7492f2ea5b45d4b88993822d464aa228a948948da282a494b4acaf8d747cab84acb9a76524bf8ad2aa28c4a5271c652c7d95f32c0e4122ac99e51cb58bf13254c2564985d8a354c27d470ad33c2456b17e6985d9ae2d64fc7f0d189f4cc2243396a16c3f8af1761f65195f13334c568612dc2ec12c3d8ab12ab58b73142ed210fb1960d25d865932154e92f44dca38b7a9216ea28bb2ae18c3ec9b25e2bc154cb24228e9f8a386995a9988f8cb29234c7f0cb23ec498e17e38c31e3e96e2e6b6871a92314544d72ae24e8f8718b72bc3ec93048a4e264498b71926585b8a899607925c1e98a3984884ba66304638af13e624b795357c38d8114913e12e658bd9ae1f63d957126a5825c659f638c578fe1f615ea389f0af38c5289319e32c9b0e325654ca895929216ea0853a5e12e20cc526e26c7d94d2ec1225649713633cc48e934c24c524628c13020fa5e8d70e64f89b0e351c4ecb70bb4bc4ecc913b1a620caf8a72ea4cca587514a3251f0b755c26ccb12733c294e91550d))
(br 148
(br 134
(k 8 27 0x1cc26cc12ec4587f16a124999a21843686097e29c16e4695e11a5587906d1364484498e2764ac9915f24e25c638a716a4bc5589b35c304579810c24e45d92709b16c2d4991120d12dc4c8e622ce305598257c3c8d70c12bc978b718e34846846a765944c8ab18e2d4fb09f0a71a4d303d91216a29a5b8fa1cc3a8c70412c22a82a8b21a43084497e34c1e8992f42642a85b97a324cb08d0991464d8fb16a49cab93b0b52dc3445d1a66781552f0fb1fc448ab0d2264a5)
(k 9 29 0xc7044a9a688b589b2825544855f44c24cc11132ac4845593327e0f4bd1552bea98484aaa8643c50d391734fcc2976196a5824cd10d132c4586930216e2ac5197a11a9f8a9b321b44d84fae27d8344cb49c17a7d8cf22618ea9ada16a2b4468891921b4388792da1a4558c109f4fce304696e50c50cb54ec06d234b88b534434446aa64fc26cbd0f2b285a8bd1366992b0b709a18c2356506497641c8b2ae5b42286d0469925c42dd3b2be55ca5815274164468cb2628f8b58bb272c28294c90da3883695a18e5a87f0a5a3e55c9d8e330416e9d8a1a5e234678bf2d616e959531a54cc25d6d32a34a719130ad4e432d4b15f2865d81f5735ec38c9995308616e7d8658fe14ecb97b1674e43ed2b0875b4ab87da3e27289b3e1c6a39a225644c4689f2622b4a38ab2663ec9c94b37e38c9b08f912698448638b234a8a1712ca638cc93e4ec5158535a2bc5e932344d144c9393729616e7d8a70c61b4459471562fd9d0935b447d5f09f6044c8cf08f0ad1821b45589924ce31271f657c16cc10da2fc67957226b28d70d126c2563988734c112a98b730255ca39131f616e5698e0994ac2dcc708996e68895aca604cb02d85186d0b71362d9273441f8a7304678ab1ae1e4458cb0c424c9d8cb0c714e57c9924249c468791a4156348750aa18468826cc124c23c5388b1960b41e8352c21544d8d11f65b83ecc127c31c698b21262356712735c12e298c71ae51c3f94b1f60fb2565b9823e8688c58c12dca30a313e4c8698449f628c4ac7d0fb3449d84498b32c34c9912c1cc25c6d1363ecab8c7146154ad2f55d))
(k 9 31 0x17305fd2b54cb09832c618c999575145187da0656ca486287526c1035155114e5bc578d71469b94b5fc9b99914e2bc55849a92734c89612de64c678b70cb2e69d8d72b652cbc90f1f6af8344a687309592e1cc5689da9a23c25c9f4849f8648af54451441d2b43c7d8bd2ec1a2a690f17a659470cb35c266a287532626ca3953256638484cb2a2ba881946a188792b4e440c242a88e918e32c3a49b5145b868ac22c247881a6635c344fb2964e4a795b12b5d462afa0c10b72ad2b2fa4ed3114521e26ccc8d1292b68a18c516e16e65a8219616e14d43c9f0873446597633c6b8499561b45786598e2f4519410a8a8a818a5a9251c4daca12e47ca99431322544688929e5bc2fa9d97618ca58478890ee879370cb29c25c9f0c535c4d85b89f3ec15b2ed0f4c44c48199e206a389d9a515e5ecb794f2e25d4b29630972ac58cb6a6255ca5953286176909470bb18a4850314715629cc706496e3141dc9113265a568685d877332256282818ba2064984baa62a225825893122175450972be868499a221a6b8a089587e638638d15ac4ec5443f18a9c89f8c118a35c6384b0e21e44489d21a344550c7151264c914113b25cb7065a8a52c6395a1364ac8694126e56ca18b751c32c55a6213b2be4e43988f2ec2585b2862bc2ed370bb26c5393115a51c31c818ad28e26cab081a56678a89922865b855a9635c9f45432ca990317d2dca594324221a3257510d5b41f94713335c4388199e2b49889daa250527)))))
(br 103
(br 142
(br 116
(k 8 23 0xa92bcaf8bb2949189197e54c57cbd15a136598351213ec57c518bb4dc4ad450651566984c8e608b2945e9532be152918cb0a53ec6996e0a1132a28a919a6389e92113657c4ad4b20e3ec918b2ac2c496d13749c4ac93855a464fc4ad5315331c6f54718134c9d828ca55045252113f0f248c268730d6969450a49522f4970a932cc505d10d2945686518a51ca59370a549c295230a134c3e89111a2a89586911a152334468a39424ec93a920f24c89bace25e9f8a4a2e1442a5891375c4285590b75141965494509a2445248d31515)
(k 9 30 0x5d8a2966524c18632b652c3287320645c1292a55722a524a58245612425fd45095a1a57cc5ac61631229d94f29639894a9a21a5045498929a4f5031454b445c455454fc4357532c32c9d94d28c28d2708b852ac214a95996316518a298a26c49d5f17e60c5cc95a762846b94714f3ec5d9561192dd530fb07354d2309e97f16327a59cfb2dcad8bb0f640cc709da469b8294b305694a9594912b1754653729e14a4ac771375e49d82b4a53ec3c87d92b2b64ec9b961292868295751944353f04d9032565284917531c9f86d2762843294921a4c831b2a1f6948992acad94f2761c45b8fb2461dc2ad3718e5e4248a4a1a18c5087d10328cb50568b73ec7b0b529a6247d89b2c2524245952ec13d2acac9374aca7a2a1292d4d709b04d926524298b52ac9f84d97656c3187da460a917a27c6b28cbc87d9ae21a3d87da06b28264a7aa22dc2ed5f0c61b49b84d98e35d4506c52b2ac9b8fb0f21343d8599461664d8d7314126958559662f29d8a32922569085592917a7d8be8318a55142a56115e28c5da0627e55c4fd032565d4a28b7136869969785d86394527632446af20b98a92465595b40c9d95725a594b79422a249c969612c655ca096f27616ea2a562429b85a91528aa48518c716e4dc908e62324ac93947276b38638b50ad1ccb18871793345e53b0ab2dc56d6754c28c91855a065449094531440cd7020c548912a65257b2ac5f8b51b2292a286d0c64dd4b12b1162a4d587328a4d851493a064eccb0c72061ec629530a90ae40c5696728c40c6b1235bc9d8bf1ae52c6597a2825149d8ab2be49c399534a50709e9372b2544a689ba46504a792728e18c18cab14f1525d85a9454a45947305a942a4a0e45c9d8b31f6434d3))
(br 139
(k 9 28 0xd229626c44c8f2f4b885ea8215644d2b0bd19c3889ca762e2818898f629a256b28c528a469135348a8a117a29aa794524e29a8689c8f61134e48f11311eb38bf2b61364acbd95b166bf89c89394a4f5610ab4ecc48a0ae24c811e2a65b98e3353917e56ca587b20646490ab229a21e48cb72ec2bc5d8a117e2ccae85528a14a958b54a42b4ba9921262824f4879192ccbd8d929e40cd583baca52c2cd451761eca689098923c3995b12b4ed2f0c711529a9197f0b74ac498b6a1a16e628c4ab64a44e54f0a292914a5998718a52cad87311e53d2f0b31ec53d7b276ab8568489191292a44d8c528a5745694d1b24c8949311362ca5b91913b16697843d4b276398628a915c5044893925e9392114d242515032942bc24d3b28a2b44ec7314144c2a48c92711681889a526488689ea4e25e9498316627a8c89ea0657462886a2a5e996141314a69150ca2d4262a695a2fc949a614a58c4851310629aa587311348ca98c70bd574484c50c521a31cb30c549cc496d09934c294868aa454e9)
(br 145
(k 9 36 0x9c94126ca92963ecbd1394ec81951126126508ab0af96524e34d392322fc5585191eac8670a12dc2ca9ca9218a38879176334524559b23442f4ac9492ea3345d8791a23288902f4a096f0da33487a726291a5c4c492115a4c45843649c83f0fb2b454aea116059464b334a3ec5d8b715a2de5e89b2949d897854a724dc451373169f84e5893442ac8d0af1192cc56903292668b29192922b457b1a14a5249da420b7294819530c7594a4a621b22b4a593f2764c4b08ab176334688a95754d0ab11924241c2952f0a8a5ead8a0a76a697925629a41d3717526e575851215b441cb098a0752dd310c5114c9024c669a529457a9a4ed290c90b894a2dc9d8bb0ad2f474831c5194a4d85291e34c3287d0752443255d53462849ada18e5089091a4a4688aa31234c584c48a113224c7d96f136152599650a334c669311764788399211e11e3a96e0d31cc9395a2064bc36907272314518a0a9216e26d212ac17a629d20d91d4578ab1661e4508d119a3a45485517b131534a510757c0b30fc699a54e4a98e92be4c4a394916e628535615c4294ad10729228259a5e29a0fa5289115251c988e914257cb68d36242dc95992638b29532e24fc1e4a9296574a39271a65b456a5296812259cbd23c2b8650e6574c487115628e1422062cd4109b2f5390b76244ad2f2ba4c84ac9fa729b84c95a1e46884ad5726e649491d28a8a089096e29697831444a5a5584cab22822a90f26e20e948d915a4c4b5)
(k 9 27 0x9da8a15a508a904c9520e42593b30a28c578ad24e5645b921142344599960572962cea69871a22cd0f28a31c4785496741c2a441d7748415683aa62264f8534ab28c2dcad14d2345147f13d1469385999a5285492d27e2f45d85291a28a4d94726e52caf8a2a762be658cd0b728c1fd270a15b53909c95a534b090d19a2f4549a614132c9d9711774845652b0ab54c2f4d31414342654513e2b4b50659525b45b9270a5534c91451961cc838b295228ca995f0a94eca394d26eab82ed15192434a284cab2136558e9145364a89492cc2ed6514915e2cc631635042ed070b31654a4cb1394652b25a534484282b18ab99616e4f45da7e5249c9752421362dc4ba8a242a8a565342452d10d18e54cb689b32261ca092d2be8a8328c498e838a7a3235c9313723c4fc68d0d1636dc4f9531cc4fc5592b0d158c2a53b3064dca49530e643ca289f52c4a45e8478cb07f54ca68ad0e91324d94a21aa4852a560a52a4434bd2d454d210a6a42ba8af8aa136434750a523432c9f85aaa6318af88d51443c12686952c182f490aa6a885e8932dc13232c733142bc2bcb50bd1946586594a2444d9a217a11e484a527a4a46285da8a2d4a88b72ccfb0868baae69590f2ae3144e4ba92130668c5989732ca891924e15632c8694726e166a893145496858d2b12e5b4628c722a65c8c9572a249cba93d292a0883a9a518b98a517a4b4a387311a5fcb88930cb324639210cb5144b5410b514a514468bd0b65445693d4ac1429398b28a505072962a620e478c72be132a28958a911a18c5d89111e55883a822625686296516a282548b097a1563a9968a886847a0ea685148d18a4fca59472725cc9894927a594a08991524acfb40d2f))))
(br 100
(br 145
(br 131
(k 8 22 0x256a1893256528149762ba564452be49c31c550c72dcb69510952be5b4a695d24e27c47a5a17629a4786d11a5642a87f2f428c528c72ac5742552d2566887192b1769486385512a12aa988d0fe304a5aaa0ae92a5d838c9514e2944b4bb17e2bc144931ec9585d97a1c69482954d2ad210b0941274a68c72320bb27493316594578528a12acb684c8ab142a888d05b232a9a062dca322638c3685b8c657c259512322346693b29649c11e28cb72f44ac4f0ee344818ea17e2ac468609032f4948a935c28c4acab12b2fc585212aa44c8184e9ae54cc5)
(k 9 32 0x7f31c31c7b13a4a44dcab27618e4f8e30c725647c9d8bf14e2bc0eaa692b3ec49822a5547355d1311311354c7d8a3a562ea578ba8e666822a8999a1167593a15531c958732d666455d61276ae82e24e8a11d4628ad22a1425e8d1184264555614a40fb5cc7513a5589f83f92b31c4f8fb17e7196e10615ea889fa322583a84f9563b8aa8d1256274ad8bf26e16e7190323424d4d11a1fc3e92d14e47c5988311f1ec4ecfb0e622a958a117a22c22d752dc31d3711f2ac5787197e294948c52a46b88c8e32ec9384e8ab18e5d44a8d711e16e398a922a5b45295118a49c9b9460cd53429ab78e32ba52c8193b27e4dccc9795544dd6b2b22b42dd751574a42aa5bac24ac2ba4aa322524ac255315944fd1502b54d2548c92b1565b48aa3a1295552704ea9a454104b2ac229a0b5311155ac2548e8622aa1a84d15e2f4948692a4c10654e354cd289f25228c3088d0a112d38d152ee27e2592707b35ca593b0639461ed130ad18e284fb09f5945e831c56a2a5788faaa11f31c8a89f1c618c6b9d623e5d86c8478a638c1151915e43c8f93b0aeaaa8a89faca242568718ad4c427d291154acc111f1ae6285382b49518a479970c52745048cb3218a208548fb15c18a4eaaa22e48459ae62a6505151950e64b52b08f2563ed6515f15e688aa85992a44c1ed650952ec758fb1752b45ccbaa622568a84a9a222a3ad1931c2bc5983da265bc9389d0bd3ad8b04c93e24c6c9270d91fc4793b10e718908aaae29496e1a20bd1fca895a24c31ce318a2ecaa91714e52a8614a49c50c52a9a2ec8e85d88f3142ec770bb29c23cd70bd5948f854a6e0b7485312820969562cd614fc3ac628bb11e6744e94131a5b4b2a3218a5452b16105da5ab29a22ca4fca389fa5a3449b9414542a4a88c51a218e518ad40d2f))
(br 139
(k 9 32 0x2645696643c2eaa19c618c2b4ab09523438d452be49cc295517e2ec2e62d90311925663856afa12a8785daaa1769d85d91a2569394b09eaae5f85dabe2bc514ab1732be8a85d871a2a549820ea4bcad173284af9411324744f8a95d4228a1b3a28aca8bf0555ec4198104547c44cbb1132bc515851611a29d8959132beab84b95d11d4ac1e43e9760be4e85c4453344648f11d614950bb0a90d68f8b31a22bd550a292b2ed1515713124e47454a7628a9584cd3b1526082a9193645f515097142484a197622a559c628a12a5995513b2ec5e8aab0a21c2cc878ea09f24d750732643655f15e113254ab23a4596e25e2ac534e32be6148695517e2eca50bb22655c3b85717e2acc508b1520b331a15299a7a47d770aa43428634a62152b88aba9a0b65b8529b2266948bfa1e484c28598a75142cca298a0fa3b85288712622d1914d0e21f4de8b08350fa53462a8a09d2655d0d95d41a4310308b68683a89218a3683482b94d4cca90ae98a5e84c55724e8aa8217616e90933145364465570992f4368c129a2421b4499524551d0a92d61524787d2421549494d13a14d4a4b78bb24e21c868d913a2acb594a2965d51913b4742ad0310f16e2748e8772065f4a094b5142743a88721a16647943256464c54bccb)
(br 148
(k 8 26 0x2cc50c28aab907234550f2166a6863abe49c4bc4695f28e4ec458af14621c5b8e2166062508ea171304a68d717e32d0d0b761441c978a30ea3045f92b1964e863ac21664c8ab016e4c98e35ca687d18233422c8d1d4439555945f95f0fe275450f21f4ca87b16b2dc968a30c741c514e324e534b089930a5945793e2c21c4d10a711a4b45097a0451423983511a1f68f8ab12652c9695a2a40f49783884b84e91e979532a45381c4d127c2ed450a32342e87f28e1d63ecc70cb49c4bc1d171196718434cb1d622c9587f18e57ca28cd2ac2acbf0b0a7e154519b532a504b388d0e251c9d8a6aa6474b29271a50cb534bd0a125e4f89ea5629a4bcd12aa838838cb24e59cb8897a1a51450d2b14731c991432b4a5)
(k 9 24 0x2a46694d0cd3ec718a6a7621a5f8af0fb47c47cbb24e514c717a1cc7d9271454ac31d031264ecd297514e2fc5795a055554a314d19924e28c35ca910d2ec5985498e1d62ecb713b14224ce3254b68d089dac2a284a9994642aa2aab26089f93323e28c3092b24e1fc368a11325587589da8a528418970aa464af87b2a20f4ba8d910e55c4594513b38c3f84596e152aa99613b27e1fca897d0aa1a44594514255c22cb717a6595312a27ca39373142ac2dd530ab5147193b11a57cba93724e51d150284514bb3ac57cb70eb35c578e62bebd8a2a7e2322ccb69452be638ab97318e3ed3315f176818cb314cd254998eb1322b4368711ae2d625654966146d18a2b3209e9385d93e28a2ed031032566389586d4641d63046b93224c5d94514e2dc628675ec32c2f52b0775ed970a513e52c538a98973ac7d8fe16e31c62895ade54ca69732f235ca2a7e5586096114557c5296d1454842ca5ba9a1b4c48cd34a12abaa1a97824c638559465bc9d85da6e54d2b0a3ac2554a689ba7a5044ad5725a47c18c294934fc4555115359c9d8833ac2ac3ad5352cb18468cd1425446296324e2fcb395b2ae4ecaa94b27e35c2ad5328e8184b49506d4ec9e93724e31ce316b25e2a45b93b24259c2a95532d07))))
(br 139
(br 91
(br 142
(k 7 19 0x1553161968c9652de4a432d6113b5fcaf92114e4bc32d4d584c59292deb994717354c34d4f0d32ec166998bb59c15eb094f2ce594a9855a7a51c4f56b21a1829492f1195152b0639661335cc5699627ca78bb26c5cc32c63a66ab82d8b314d31c658bf0f2284e3)
(br 148
(k 8 23 0x9c98e31c611d4a111a18e6983097a25c1545d075584a684f83a8b24c88b050aaa5d98d0922aa4e8ad0cb15e2b42948d33431c4e95d21a49c4b8d317e33434c8d1a26b4978ad1322f48915522638c1290d30a0d4508bd25627c978bb136264c11272c660454d331a63126692b1635bc44d2313e12e718559765a8528308a531c5a88d16630432cd1266a297e2244590f24255c6695528623c5a86392b13d1565a8a7112554cb2462cc698a09c61964e89f11f23449995142574a9)
(k 9 28 0x3044e8972562ac458bf0d22a421c534692542558112a3649f93b0cb12ab28aca4e2355d0754f48685595227443819656a9a27446815276364274959331a64e5410d92722556551416b1cc4384f24e2a44508b2547486a4c84a94113a5155503989d24c9b08f13a13a9999a065a8248c9d88912a4e86395257c668d3182344aaa2a1a632cb51131562b427a5a916484549551063444a95e15d27a6383e9855145a90d28430426c950b222c3c8d11421a66c8cd22a2a81a450444d191414ac28295a8aae9152761564a90d264578a113e5544d98a28221a3049519a5ac9798b15e454508c52ec4cc3341ecb312f22662c4e93f17d4ccb790d32caba9a27a9584bccb2ae2cc54d395141964ed9b5542fc5991a17e364639c619747caf9612865349e93b15e5ec419232ae55471812eaa95229ada8cd0c72744397108322c3a45b18a266c28b31753649589da8a65a8224e38c9f09914327a9793611211220ccb2ec6143649f242508508508d90e323c31d1332c4b88311a16a31c50cd92262a4a988d19a4586597e0b627a43ca94ec1849513e2721eca691f25e68850a460e332c6393618e5daca528ba88aa56294bd93b0a522c4a8a915e5942bcbb12b5bc0ea3651329e11c9195d0a5182598a717e254284bb0af454ab0950921563a91526c2264b87532c2ac1d455966698908d91d262850c19ccb1a61553d2d44ac5950f2c65341851f242256978af9134fc4f87b1430b621895a660c21986583e0b532cd307512c4ad150ab26650cc390f0b657c3d9151a653d5311348cc718109b4e45d8a927e114504a694a314468b50c4a562fc4b93f28e57d1517d49c53565434bd)))
(k 9 26 0x3989554cb30952ac3456513631cd31751a23580fc599a61b44b8912ae1aca190d454184af14e1232b48697625618ebea5e20627a5596a50414eb28552ae534979a50d661529081afa1d44a90f23252c919470952b42ed1308b1b4ba93323c2545a9132864cce908998e2ecc505589b28643c4589331c9d92309f44c4b8b51522bc599290a2564a096521a3a4a50a914e4d8d912e3055d16a2948a91d29a2267484d95e4bc9388d23e54c3b90d1661ac22c8791e4c8a081ecc7594598ae933232b09150e94348e9212525f83286b13b21a0e94f49391d2acb78c729aac85f82d91e3d8464c70fc508359522b447c0f6ac91d2d4550478966286397d2c2ae89384b18e17612d7d45440c45423cab18a5cc86a4e2fc878c72764ac8f9490914cc548a19a61cc8c8b2a9a4845d02596a22626c3e98222c3986104b0f4348b5952534aea5216a1364387d2764cc4886108734c5494d08f5d4908b324c252224a90970ae4798510e1528e9750a91734ecab0b326640d2703d94d2a50d1272b4464508c2a1a534551030478ae1ec430e62645689317e4d87493928644cc5294cb))
(br 85
(k 9 29 0x12f15a4fc948412b21445188d31217e1a85934a6141fc6986316b2dc56aea5941d4691930fb18c4bd3f0516a49d84bd6b2dc2242d56b4841d43ec891969e85a8420492d52907509212c6d1152b44548d13f2ec47cac92924283982049454568c21591152ca609236d49b9490920b4869292840a11fd1525a1b4568b51141823a99d14e35c568a311a6c92222c518570ce4341883d17e2cc538772321645d4a116a1443189b0fa1a4108d92942241f44914632830ac29793f13e1fc4888d0da4dc3b8a320e62c2081d0b247c6b8bf1361821988b142194a90d911211a329d208fad618ca48d721a3a80d0b70f4cb81527e1221a8bb25211416e7d91f1b2624598365b51222a4b08d215a3a90d1461442a45908a0d4748652940b72240d19628c458310921141a8931822063a8529d227c488971f42dc56b2a152468488b295240c468c12921258d5341843ac57897069224b705baea5083d0d36248a8748a22d40a83514606a488a52e224c950978fa25a2825b9070fe6746583d11a5646934a3640683522a284c5)
(k 9 22 0x264d285eca50e651ce90ea34c3a4749761665f9571ae34c19451a0e9b98a25a29a5295a0d341c34c7361414a9b8bf09f34d751231760aa3985f94a6941cd590a31d40e674896614630bb24c58c74aca23247c5d4932ca4fc48d4934a132c296f27a126ac84b28e608cb0a9054a7654c12e9d8ca27c992b225e249471423043a8ad0aa9489484d8fa2ae448519b21666282d06b1245457511a06caea595531426c49398918a584750893042ea534938bb29e3ec8396154c528e905a234550b097529a49c83aa63a46084911a1d8949514844a96e0979321f63acc11a6092284cb1529489113729424c65095a52304a8b4a1a55b4b29532065250733a2d6ca883aea48cb5054c91a5e3994120652427d071968a8ab94d0d34dc9f88b14a2068392b18a2ec29e8187f1523148c86ba6656c9b92b4bc18aa9850a5e748608e909b564fb12f1423048c87f2926045d8529521828a84da5a3144dc2a5492c2838b68bb13e18a5487f14274826cbb1524653f1b51d23146ca829184987532c2c67d896a560e6998a112351c4ad3d0fe23ea787d86b34c3ad3f0959a64cc7d9965b98e1261ecb095328e124ba8124b52ca114b70a53a43645528216aca8504e917651c2dd2f14a4a82a9750990c2224818bb254488d31a52a46ca9a255332b649c8f92b2ae5b4a593b2d64a49f96534a4dc255490966085bb0a07d96e248a11963a80f4993150d))))))))
(br 117
(br 112
(br 131
(br 142
(k 8 22 0x2d4618bf2de2528f8259c617a6289b05d32c69ad61965492b59c9e92f2f6236604aaa9252ca993b13e1a2a293f2061867192905097a1325a8bf2ac2f44c98a17e54a8e12f174174c32524fc4f92b31c1564ac689552bc30d1f13d31caf87f2a628a31c9f0b538c38c63af227e9492613f4f45355322a27c5494519629a57865b320474bc9f8e312eb389593f1162acb998f2be8d85e91b28c54c59d3d5d432cbf12b544b7056a764f44552f2565945f88a97a2aa6291f1534a49f83695e648518558a35844f8b70926945095529a16ea28979891ec155290489562a42e8c307b29c650ea28a12ac298a17e34a3f89f0bd4f42fd3f16f54c2dd2f3a4284534bd23e24ca09575d4db)
(k 9 31 0x266514c714d30c5694716e4ac2dcb517e32436d3d16926e465131372f444c7518a2ca2ac296a8a06142a28b711f36c5481f4d163c6585597a2a29b8aca322be564a38b71922bc8c8d6ad29ea2a18e10331ca2a5e18e5551311611f40ca5965232324628932ae44c5b9b631e57c5585b2866ec4396f2fa5e85ad1f4fc47cba95553423e9f96b6141b697a7a25e465370c729a5146d9331575cc5495517aa985551f52417e9baba17a5945f89f16a47d2b0bd15f314a289d1964cc5953d12e4dcab9492862ae478b295e2928f89c95d4551b5042caae88f25468a362baa989d09538c3c8e9296564be861a8a32c5151f0528a9514318a32fc5947511b3242f4a298317e52cac9ad12a29c5791f3145150315918a9b86184597e3245b93715e54d2b15314660cad8c52824e4695194bc3443a4a91222bcd68bd4cc53c294bd14e50c579332064acaf92f4f4314689412fa1a28d96a2a64f4ae96728a4cc958c923e12e8d89592f33e5b8649521a26585497e23e17e8d97a25e9b89c95e2365f446cc33a43448d9c68a84fd1f5553b02341ecdb5749e9650e6b08650b22243c8a10c21d4548595612d4554a50d12a66145d0a95145e4658bd0a550ca28229426748f9550aa6b4aea9a0a94ac348a115654c3a8c52ca18a229990da2bc6189596a16ad68ac9a21f44ac8d05b2f44f5371595b42f48f8cb15ea68d28c530a9f8314368c7284688611522fd5d4e529))
(br 135
(k 9 33 0x869d25b8d6b79391861d2564bb15260cad8ad5144789c90d2f22a44a95928c4b53729225ca58a98b70a28d6618a192d4dc0aea28bf65c32c7f2b628ac18a34bc2e29797a06b5157d0324d15156d09598a2fc18c9529225c4787530652d5d1490d12e2594d28932b6524bb88f26e6044b8ad2969d989272a88688bf55417a968658e6554ae90d30629cb992b17e4dc718934fc4dc4bc659374fd4d12d16e54c4188b1322a4498e321aa383a49c9494ec50cc312621c9f92b13f54d1b16104e87d1865b92f07755c8da5622c4987f0f628c1769d86b186564c585723c4ac672da55430c832922e64b94d28e21cb389b36c5b4b08d126e564a391b2de25d130db2922f45350d0aaa9e9d94710d50c15aae91b2de38ca88db17eca86594d19429c5b8ea29a29a6d94a15a23cd10d12d454d2b0d6b4221aca8890ea21a4c8b09921945694d03d2945c4d117a0a65a8e34b44b462a5e0d12ae479a523523027c5f8ee5cc9c92309f51c594a495e28e6185694e1d2a1a7625c5342fd4532cb689caaa21c96a3e25e14aa6852a7246ca289caba12d594a309d17a174c50515392dd2b096a5e5a89c94d2baaa8ab8c54344e44ac7929a174628ad94616e89853a464bc4b9969489794b12e59cb791b29a524514a98872b2276a69b638c9b8979a25f4b695d4640e3514a195329a548db25a2362b4d112e29a27cbd06d91e918968e929c574a6a525550b)
(br 143
(br 116
(k 8 20 0x10e2f50d2948a98b0aa2544355728a21aa38a38bd25c9b8619a62b427cb50db14a4dc6994712a524a78ad17a2d46594e1b6514859410ca4dc5e8b9a3a65cc50a293e28a619430775bcab91d10d51c91a560db5144fca516a52c9192d1494dc2a5150a9184c5856b2a2468696918a14a5e86283b952124ab2fc43420ca917a22c3f88f1a62748589719624d1b16523a3144751527225e23aa3a8a25e5ad7f0bb17f594558970ba564919a915e3142488b5042561944b1124f8b994530c5049c8891422a49697a12228a4c8a106b59423cc317a27cb512b11d1dc1554112e224548a3a2a0e632891a7253c22c6124cc7)
(k 9 28 0x5482c8a924653c5f85fc5fa82c298e14a57846b5a18635863a5617e4a85fa9227c17e3ba762722ae6d92d04798912e564a396630c399131762a4b294f53567142638a7863a5a564a089d048cc723d4d40c1a26389911253c670d129ea28c486b11a5649d85ad6731230c8991e1b639861aca1b6a897e1a226e1dca3a06514639562f4344b28bd13a2d4b58c528a22427d9729e25a5f8a292e2eaa3a9218e2fd1d0c723250ca48b31f64dccb94f28a2ea624bf23a2ac2fd475ec18a3c8c74ad2f21a26e26436d2f1674ec715471a24fc4ed651414ac594af12b12f5058923228a4ad390bf28a2d44392f52425eb396b12634a18e4e9b615489a9a0c515229a688bd4bc5054916725c5054712661486aea1674dc5e8d31a25449d89ba9285a360a54dc9f92b13a32451d451a644c5d8959452fc4fd1b14525c294308c9344ad1750c726e3445e89f2f2594599454e4a711b4a456425c4b0a532429a8693f4a42e8a68a288f2942e87318a28a8a85c4aca8a4e48c92b292314b296d33e0ba8a87531c27c568bf324b582fcc72e25252d1033ec8d9294bc4a45693919c5382443c92e4fcd38671594346192917e46c2e96b4ec4bca290d15a8e81e54521a1744c97523a5dc3096b10e4e48d8c724c252528af1862a453825a06524568670ae24c8696748ccb))
(br 99
(br 151
(k 9 26 0x15b45425455654969392b6c48d49672644e4a114359436c6b16753414a8192e28258468ab21391a28195712e2fc578bd64c1ad23d131b61ed3d14d5244dc4ca8a19629a91a3a22a56ca19860a4ace9192d46418a47a5212321c4c8db14a514358b89869583b8cc8ab26c50d711522fcb38c351c5245092d0d22924b53d2523145e90328a8586d84ba9264c018a134a1348a8a4a72272454b295e23a454a997a13a23c510bd1ac48ccb46c312226558c32924dc5f8b32665c49911e11e2884c93e30639899a7a5a4358a290342c284bb17a3389b88dace4acac8a6a261892ac5f98751c26c5da462466592d09518f514a1059124254c307d1121b45085532a5e8174bb12d48c249470870e4358c313e2ac5e96a7489c89bae224653c1dcbd2be36d4103b464bc9692b22549486595732aa6889a7e29a4e51b14d47455c96a7a2e2a28898cb272514bd93f2d24b4af8c311eb282ec2daa630c899372469582f4bda6e5c4c193318628e5593f19626c4b8b363cb7)
(k 9 23 0x4ac4e48d95715e50c4995514e2fc8c9b62b22dd5311b1b629c968bf5dc4a56b0db0afa365b8ab0aa2ed1d14123c16721c55d135048d838cbf5dc5055914112c32d1d11b50c2dcdb149069504a192d1414a48f05bcc56acab8bd1525344a8b52367488d8d28d2534a4a7227216e898e925a2f55348c2ac32d3327c2fc2a5231568582ad4928218129295abe2eea191915f5344789997e56452430c8ea364fca791904a9d2a68b7a82292bb95e579c614ca78e90be4acaf8c091e1d25e89b2dc2ce3091b50c28274ab29185fd412be514aa91527a9c85b8e915f59caa95927a475530e94b4315290b70972f4a1891a7e5bc5f85e9563a496a260919522cc5597d27aa48973025dc528af94255d0b4dc11e74a060db50c4dd4d28a16e15e7192b1b626d1b1411ac50d5912b4a4418a70a196e55ca696f2ca8989493e1531c69187912d2dc5289f1734cca692928a9c88d8b514a5143496f22a18c2d89f2aa4b48997e26e818454524bf0fe53c4f8af5544354128a23ab288d92e2265e88ea9a574434aea5a14e51495a0622a515393a42dc948a0a2616e578a717e254a48d125a9e86998942d47))
(br 95
(k 9 29 0x16a2944381351514a5e8a493217a4a88695e17abd9190919d295848ca918c28a7495a16c4ac868bd1c63146911b2cc2569d9412ba464504aea462765988696b5dc4ecc30a916cb712314a434a293b34432c4dce90cb132a495d074a3a5054527a23a5690b10d2cc32d190b30994ec2dc474c51dc9e84a88b2b42b4bd1d227a578b894a14ac4824aca0e65a89d8af1221fcae88b29271848cb732d1b4fc5197a27cc094f1b65b4ac93b0ca174568b515e3446594931229436d5527a594999452329c85b8cb28a42c51a5225643465821d233a4698a395e156a78a34b42dc8688d88f1664dd5713e32cb28d11b642d131572ce11e25a6d8ad16a918971522f428e68a6e09744d3d02f4b7654ac93b2929589ea3a15a51cb292d19660c998973323454505791d2e22b4658a55a44dd3d2765941854916a22aaf8b0a462ea5489ea322caa089ea722de2a53f0548ee36c61869292a2a360b346c4b94f26e44c958a34a52f)
(k 9 31 0x7d93f2862ccac8528bb18a2ad231234b459d1513e10e11548d6723a8184555914a958b89492061928e94d0b3294ac92d4dc21c26e9596b12b56c7714a60c9189b26650c4fa8e11e25624a5225648c40c77156252a39b611d4ac7d93d23258434d4327212a4ad1b2521465995710d5042ccc910d1662a53f09d92a3d854ca144c44d2d11b0fe474948890952bc28cc50a94342bd3f15326c5a97a0872f450c8913a23c6497609c92a5788f30c2a44e89905e9528a85493e15259850b325c4274c915a27e15a95a8a14a2a97513f2543a8c50bb0bd2564f5371f62ac4e9461962ccc313713d27430d1b0925945588f2ea534af1931f615a5da5a28e30c5e9430bd44c2bc9b1662ac2eca912b16cdb02ba561365e96a9788b2dc25e5349e83fa3a4a46dcbd3ec5d9812fe27ab79150fe57c2f49ba2638c2cc8f1b6a98a0aba11e1f8948b621a5796e22c3b8619a232c4984dd1b5244cc9ba0629236d19094a2640c9f14e4b90b))))))
(br 109
(br 151
(br 138
(k 8 24 0xb663c5789305b2344d88f17627c1ac2fd672c25fd892be4f48c9435044d95228c2fc6296614631c4892a1562dc478b356441c2ea3a1663a818a4c8af1ae2ed4123a1443a8c71c42a4791710ba594e901797b2862bc4d8732f4890e95e420e5e9a217e2ac31d1f0922f23a8790aa314618b31531525d8549ae13d2a49d90325627c4d95e0ea2648391a20e5e8a98d728c59ca895325628d1b0ab33aa2992192514af9792a65a49888d27a2543a95925a32ab084d1d23449d)
(br 162
(k 8 22 0x6093b23a30c0aa34a521528d841ca91941423498e0c72a49711d2fc3a4272949522acc511f12a314308792362889d95725a224958e912a524cc894ae24e8549030a92ecb88c718a30c74a8228e25c2fcbea06564338d70ee23e60834ae22e2598a3a5a12ea481949f30c664b712911a5086186515646cb88611524a93213a2a45f93934425c224a19862a430d1f0971322a4a392d1765f86196617e2ae9da3627630c5d9992424b43f96e0c2484a111315153c2ec54ac248430d431211291425ba561768f8671e5131425049e92923a19c9589b15650c2643303a4844a98716e5a440d2d31ca508d0bf11a2dc629529885485484a98230c55aca1a423d2d08d2fc23d3b23a4842ee5d86b28e2a51f05ad0b30424c9746c2a50311f3441865288795223e5d91b09b284818d71ecc9)
(br 98
(k 6 20 0x12d31d4716643c2a4bf0a92523589696e16eca8878e634a4b863aea63440c8f09125a2a88e87311e4e4a58bb18d25d531ad2e24e855864b7ab78a18970fe1dc398b323e25a5f9864c45a4a48d746c5257d)
(br 78
(k 6 27 0xa099d3322aca89712943252d1956241a29eafa25ae28a6a3619222451068a5a3289e8bf186714cc87925a5b8b88421244f4e913d234608ca9321a43a931242284a496d)
(k 9 25 0x46c349691425e423a4654d2a24c49eb12234665a112d5c42f4a9ab21e46882a91e2924c8c691d2a421e4a454a7a2c29092d0f20a45191b13d31c245bd11b3a4448a09322b25f8d10b08b091e1665584b98e2dd4d14d4744b4991d229a9c896b3229e59cb88d15f431ca793f46c4a48da7a29a4b431c8f1468185e93b2ce1a49994f27257c44d0323e5acb897923a54b4a5286d2da17a27254c8d91d29440d2d2e223625c6709728c2a4b711330405a12a64a9a4781521546b0ca5e8c11a43244b4c317a2cc5f97123a15e5187e09131c5b86892d23ca488ea7a3046311929625ca08a9136166a494309f23cb08d72565b45f93215227a3f95614a2ac9c88f21657cb68991575048907b112232534c11362cc55cb70a14b42dc8d9461941123e9561423125f4bd0d218eac9221462dc5309f3440d15346494a524b88d723c12a216a4a9a4c8eaba87489907b2d62acc70bd2fc5d8970e64c442cc307b13264831d533042fc48d1d46c3244f4bd25a19c4ca2625a6886493929e344a894926228c9e8a691a2fc5d8970d25649d8ab1224783f89b2321924683d97a24423cd121627c31cb79bd2e25d4b70a12962ac9891b11d296b79391074f4c106495e2dc608c321646ca31d4a084784797e2bc4d83098e0d2bc84c88a2ae4b87d1392246485ea3a16109b4a49697a0b4baa9a3a425a4cae217a188618479226884789e96e2fc7491f0fa2644e54d31a5484ac9520e29a548e91e429e4786197e27a89a3652a1650426d4d0ee1524a84520e126478c30921412a5990da4b43c8839a21123a80eec497a60852a321a54f48e90b1416348d0c717e3049592d0ea085a106d2ea5e4229190f2345590c113d2a4690af12d31c6088917e4c84c94325643c2f5071a22fd4919565)))))
(br 133
(k 8 23 0x17a08ca9246d6717a9f8b0a5a55ca689310331c918d31d2548c30329822fc9f0c72f4688439768f83a51f28417a9f9292aa464be92d23a52c818bb2b253846d1f1dc17e8f9572324a42fd1b53c14ea19460c528a6393613e13f5249697e5982345f98231c2fd2d2aa504b28bd14a1dd1305e89194218e478a716653c2d8a94fc3b8bb2dc29c970b78c109f4a51f11b5243b8bd14f25c3049b0c5aa634c4e8a318651c2fd312c2464358b32dc96a1e25a2dca14a42dcbd12626c4f8b328e52c8e85e92e132548bf14331c4895f05b8c528a94839a3a2fc2650f09d2345d9490bf40c31cbd304166524a687f13e57c81893265410608952a45f8970ea2f4304b32aa314c91291822ec818ca0ca464968990892845e8772822cc538bf47c2f49e8b71824742dd55093514598bb3a4d7)
(br 142
(k 9 28 0x17e749470c2284e90ca294469731562f4a922a2ec2fc970d30ea5785d8c119ca9854ad623617a7495717e54cb712d2cc3894b11b1231454fc5e98213657897156312454e912616e4f8c935c48c59c9e8d72322dcc71ec28431cc10f61947489b14a514bfa9a2de46c1526086511b1ec5d9ae24626ca396e1424f89f96f4ac4fd330c74b4a290d50c46cbf9461d21554a463a8623450d4508b2ac51486a9a146328d30699d23b8868a398e628b99a929c304699a21452346997e1568c95147c16f1a457a3647cbd8d329a4ac46d4527a5f4869192a250c434a32a65844ba7618e48c968a50c12bc5f93d12e1fc538652825149f93b15681817695a7e27e5cca38775ac4fc8b1222529d8c188e58424c9fb3e28c4b8c718618e4a57f14527e2f462a06039ae62ad3f18628e4baa634c27e55a961554a45cd652925443b94b1a6514252699562e64989f8971cc31d031fc17694919122584284ab13f31c69a5a146179594d318620c608a913f2242e84b8e61462393b07f2acab89346c27ea292963c4a44a8bd0a916e464691a628a9694b0a4ae6558c198e0ce8197e2525145154311a464a88819452e65584fcc1256a58338e94ec698688e91862f45497529c31c948f613b4a4a347d07)
(br 145
(k 9 31 0x5746117a2ceca94317d134fcaf99708e59ca78a3b5612c5388314d1dc29c7b17e2ba29d1b12d23c27e969d21420ca4e4bd2b21543a95311ea490331c12c3492b11354c0f49b0bd5342f4773044b4a69431761ecc90638624bf2dd3f13f14a434e90e915c4fcc10c75dc15c8f0f654c3b8c355c15629c5d9410a12dc4e8a9206324c71d225a5293e2362dc2dca52da19446d0d2724b4af14117a2946096d24240c5791a28c2ae478b7894aae152a38ca98e21aba8bd08d44c6298217c23451a7218231c869952fc28c638c210e31c5e96f2f2538a885e86553427ca325a314e905f9d2132638b69822f42de9c97113acc8d395628c8c8c91dd1f0c51292fc9c85baa62265350d11e182b38528b28c5304aba9e0fe2bd2b0a5182226a68ae083534bb0c112b65c5d9460a918a9482648f4e51f047a9a14aa989928e4c44e9d214d1dc578a129230c4a4bd46c27c9699287813eac8bd26416e18e9c97a2743884b1413142f4752a6134aa8791d2a38d1192234434a34543046384c98a0ea4e8892c2114328a908d98aa087711a2828682dc574a13049c941152a686295629a5782a4c52e23a4aa8b72fc234a68e92ec0ea608a95d44e45753107f26495021d292847497117e244ba94112a2a8d183081d1224349916e2ec314a902ed4d12ad19291126084a8a9aea288558b616529a4a8a937a748288bb1562dc578e90ee1520e868c990d24a887114305212f451c2dcbd1766243c88f1d247d150c118e2745f98517a2be26d5515e2a4309412c220662915324d7)
(br 148
(br 131
(k 8 35 0x1422ca4b49d96e3a8ab81a6618710fe508ea1745198213e1c82c9562ba5d8bf0ab0fe5e81d4c11f4284348f21822883f8670f61744e86110625c3c8bf0e22ec304ab1142f4608710f219c558570a22a64e9410d4594d10558ea6484f4891945542c8b29823243694317e6645e9320a12dc388a717e2242f4c128e3244e85526c1f45589917e1eca092d0f2224538651862ec9d8b71a250d4508f8a12763045d8b729a4f41aa8a5484b88328a50c2dcc322618c1fd81199594664c2a7a286ab85da5a25a4d8a30c907d2ec518c314e498a189eb4a6f450830a5a224348c32f4a54ec3d91f28e50ca796b2ae4fcbd8aaaf25642487d0e2604519692c2304d682bea9b0a28c9d34a2a624c6d2ca30c2ca4993f0aa1b5992fa1863a8c9145484b68bd15317b53c6193915344c54d2b23e272324cb97b5944e44ec995142d2b9a7e2daa0aba169304504a34b4c5)
(k 9 28 0x13f2a46494b1664c55d29a4f42a8d11121ae2dc60453c9e9ae3f88f29657c23d570a19ae57d3f0752242dc9b0b727c619421422262ae478b713a1ecc71a62ac4d8c316627c5d94b304555330c79732661ecbd8d32be638b313e4984c8ca4b451c6395e16e44c5792d2fc28431d5d3124e49e86529e434579434ac0c32dc5e89313aa390d29a46c3d88f25a5289c9614ec15e5094625615225662afe2bc4f94f0f6272b58a28c234cca88f0d35a41d4a3075324284628aa14618e3154f10e514538a7945264ca8a2a5633e47a8618a4e4bf1a227250c891572ca093264539693145d8d119414e518599322fc698552f42fc639570e2154a689d0c723ca516f14127635c53965146549391650fa5055d17119557471054aaac498116f50c1945e8558ea294598c31a2a683893f2bd1b47c1a4c135c698bb09d2dc198bf0ce51cc486098608a1a8570f61a64f84e4a1154448a315e142142ab89d182344a38ea30a484ae8a91762754d0991852a4518d10ea3285b8a303f9366097a28a6482dcbd0b72fc688c91762746285b90e61ca50bf17a3149714514a2cc2a875192284af8c314628e578698bd17e594b709314f4ac9d8b32ae5b43392e1b12dd530af0ea2f4d7054a8a30c9c94715335cc546d0f))
(k 9 27 0x8728a15d5345791b34a314a38328bf2f42f5152aa14a1d2a68b30992f4534c115f23c62a1a0ee2fc3399209f2646494318a46c52a8a8f85cd1b5842ccb72ae5f4a985f91f0d2aca86886a8a1d2b885b9663044e85fcb35345dc9f13929a4648fab210e10e5fb4e13a46cac8b30be20c564bf65c34c5995923c5745e895aca4c48d95513e23ca6aae11a2ec54cbd10655c2dcc50992fd4f0a92362fc5ea8e0c12fc4f94f2564643b9928786485297e186ac85ea9a4b847cbba36534515594cc165314264a3236464698a947c5b95726654cbe94e08c8aea725f9451a62ec454bd09d534a18274a527c46ca31928f95716e25d411435149c89112e2ed591a26b4bb989021d1f3142a4bf504a4847c9969c5182dd455345055527a1d413aa2a2a0734ac689831522ac6094d54c22aa99922b24f4a0ac210e20c5048f97e23c2956511928ca18a298612e508b38ee2822fcb70a916e2454d09329a689490a930453a3614e146878c317e584a984f2565e88c9451822849589d31229c3a8bd28296a0e12d18230d1914d584a788d17a2744b9572664c4a38af21a48503))))))
(br 133
(br 91
(k 9 29 0xb32264b49d99f31e5fc2d8d359cae9132a64c4a18b511221c5594131c5e889a5e0bf91e6149ea26604a28d934ea693b0c725a8c9230c098eb7a6e11331c9f1531532cc5596f28e4d8a704f8fe6b81669eaa64bcaca1e21e18a9b8c726650c4f96f25e2a5291532362ad1d1232364ec949c623a0be1dcc092923a918b30aba26226a089526246c6051d14d4f494a6e2862f45b13d2ac48ca715d0c4b020eaae929286638d956423a5e9233a4594ac8e95bc2529ea1e1312f4b7a5e0c917a2d53725e5944985b21e50c539524ec4a4878a1a464748993e2ba3049896f2764b49e84f1b22ac549b718162ce34fc16550cbd24660c7189e9ae5142f5131233a4ac96725e4654f03153f13a5d4b895516a8d91d28a0f41169fa7627c4b8d70d93049692f2fc5845e933252294a79ab31e29ec087505721e9e89698a17a3155d13b30a2089794f35caa85e9131c623ca29552b253d7517d25a28a5f8d0a1e19262887aba6c8a19552624f4a78d71923a4c490f28417a9f8972762fc6053d47521)
(br 97
(k 8 29 0x11b29a8d97d126314a2931524ac96525a2ca2b2a4a3225a648569a2234344a316f30407731d374747485094927a2f4a3a861824bc74a060c746c609571d223ca725211e3245e84f1661ac5f9291d2ae8252a294d4bcaa8e94845fca193e20c71812f5645394740c468a51922ec8ca8a624bf8a32d657427cc117a25e948b29292822cc5285292e8d8948e94742fca4aaa25228c8ca9a08f3445e8e950c514a394126e46c5e87514a2d4574a72b43045584a8ea29415a529651121ac60a5e14a1dcbd2aa46c2b53108f5049485341e4952b4a291b30228a5295525230499060a3214a68ab263a3e14a4a44b4bf0d123c324ad0ad5342b54908f1664b8ac9292650f)
(k 9 28 0x8fa6e539292d65d4ab92f13251cb08948e90b2a52ab896a1e47c5d4304b54dc53d47091a6e978c535c47c4b96128c4a4b089734c48c29696a5e5f8a914a4cc9b9930a616a6997e1064d88b0a948c29c5a89250ca98630e616b2ba2585d2422ba919ae2b429c8798217e17e278a51a229ca98630e621ca31654bc35d4d16624d1b04895a16f26c1cc2793e27e5398215a534a51652a40bc3f8ee314206224c10c129c549ae17512a568538893051f0b2a7a4b48d95d14d4846289528427c5a897a364a48f85aa2614a568c513f29c9913d1a64a44a55d11647c9f86322640c9697e6386c9470b897e9b874ab227a40d2f10628e3a4a709925c898e315953c4782e93e0c74bc8d8ad1825b4a38d3226624bf8a347c2824a51f5744dca495111b5748992f1c6918918ada8e9682de9189e89b4dcac89113e12f2651318207f2645f13a6394f10638c0e4b311f2ec5185d9d223d4d12129664c898970bd4bc4694f1462b47492604a97a504ae98f0be2fca282ec9528a505493a43a8712522344c89318a31c31c9091b4bc2348f1666b95628a47ca598910304c95a15a5496d2d2638819561269f8d117a154514b31674f42a50f4bc31d5d0952ec234a983508d0c723eca9691674bc4a5212a6a2887a7a07331c2b8bb50c18e4a854a5eba98221e15a1328190f17a9792925c1824b4c71322423055d29e32a8f863b0a5b42f5651d44b4b09210ee2745595111a11359c305212a6a29411214f418d030c11d4d70ab92123cc50bf14727c3a97d30a55c484772ea5b46287f08fa864a4559750eeae8a191f25ca30b784a8ad27c3b8971c6638bb26e47c4dcbf1563151d0bf0a28ba5945f98e28a978a323e17e27a6ba1e17a2ea90a9e17a6884b9660a39ae9096521e1ac5f8e310f2cc17e8f946ae8558d715d31d230472ca47c509572a64bc484d75bc38c2ac9b1572cc7346cc905f93b46c689571320f66389317627d55)))
(br 142
(br 97
(k 9 33 0x6109521a50caf0a72645294d19222c508672b25788707f3a4264771431ac2a89b8c638c5981ac4ac772bcb7232638959822fe398af9152422b41ccb72321d29597e0b757c2f4224628d1252a38532a6174a18e31062cc648a109e24d1b25c1fc5b93e0b72466382bcc71fcfb07f2565d94b04bae22f4a48af97e344a595355c658518a384b8d12fc4986346c8c94b2860af4ac8da5213c2d49f0af32c315451761432422496e16f46d2309f54c2fcb306c89125a5f9490bf27c4989592e32c5d8fb1cc4dc5f8b3232558a187707759c2d9372324b45592331d2f1671965549587b15a5ccad90d1823ec5391940c2562565a52f4a4b58e912a2ac2da74a1a28a435490e922c14686b1e1474ada710d2cc28a4ba0625653813e94a5615c5e94918a40c748b895eab8af8cb2da28cb59192ae315670ad0ee464c788b0ad18268a6e2525b45ace90a732c5593723234cbf1231a664c978a692d4644bd2b0ad5ac2b499a860ba2944caae2565098e8f8558a88af9031cc57c5da5238c9f09f5fc40c8b2ae14a4bc448990a5344518ab16a4b8468418470ab1dc9f25a50c7191b26e4a8a183ba5e5b89d94e25625a9798e1032564f92d2e64dc63b1e26e234bd0acabe4dd490a29a218e97a3234c484818bd31451cab92f1a21b29b8a0921206564bd19212255869a924a4bf0d90b52f4508c716e22d6f0b293b1a6959152322dc4a92d25e2562f53711b14a112baa422de0c232af622a5d84a8529a27189093e26e50c9798e18a294ab0c540caf09512b276468a298a3323696d14550c5a4bd1a66b4a49191925ac40cab097a324acc747d07)
(br 100
(k 9 26 0xb71212be09f4bc9f8bb2dc81a8a2aa688a6b826b42dd850b72642fd6513712e27e979522ac2fc2aa3e2a60aa9f90335c1b42b44bc9923648c5b95927a24cd287d242229bd25a638ac955154a688d98e62456a421ae3d96d2ae2a41cc55a9617631ca9a0e18e9e8a314547cb29ad28416e31d213326142dd55146ba8bd10726e22ca391b2564ec5683583f84f46c4996e25e1ccbb11913f1ac41cbb08a25c14cad28e2066888b1472641fd1b1f66385b82f47f06a46c7d84f926638a348c2dc819452fc2cc4bc7f11635ca58bf1764eca88a31268f85486f4492ec5f95620e4ec31d3f26e2fce32545783f8aa6f4d2897a8a25c4bd2b2764fcad15218e26d1b1060d65f8459660fe1e49f10328c46ccb1761462b46587724c18e614ad1464a465a3e13e6c86891b38c4ec4ed1b12f31c8189d9c612f31d530a98f608ca09752ad0729410e5481f5610fe35c6c8a11964b44bd450b74fc49a422429489496128a48d2b04a93f484ab129054b1a9792b28a22c5d92d27ea9816e95a7e256838e211b2dc28c6597d2da4b449a5e59859a3e1160ee4b495ac25789796b1664fcab9431ae32c5fa066285e8aca5e4b4ab85593e16e31d471b25cc3c85b9462ec998a1a460fe7d883b0a18e4184f9c62365f82dcbd0bf0f2978d10b728c5d8bd9234dc548e34ac50c2dd3718e5984c856a5627c5595e236658a2863a0e8f82b4c70c741c718ab28a32d030c735d15)
(br 91
(k 8 23 0x25e5787f2a62ec9f85328e9b8de8c229a5489f99645432d2d2ca0e65389fa8254426e8697e133246a38b995f24627d5725a0af55d3f13d2a41d4c117625e4dd1513728e4f5532a218ea089799604da462bc6998e4b49494114e2cd434ac2d4868c528e4544a9ae26e1d29f92f31665c8696522a4b4a8956061264268b29b24a4398979120772bc9796f0af5d4508a312e5280f5814fc5f81e8af2d41ccc109934a2d4a6952132364c509ba568aa3618e534ac8e927628c9084f17618c9495328e2ac25c628e912a12e9b8919562943385b0892bc1f4990a11544aca313e30454a5e12a4850d0af454fb06ca36254748a10d92949489915330450d6713728c15cbb11b2a414a2ba7e1765a830a5a2368a8930c0a6e242a18d30d35347492d282638a993f2ad07)
(k 9 27 0x40d5f196548fb1a25bca996127a27e5692b25218c5a51b09f15e4a49709f29c47d3711f0c740c1fd1b35c5f85fa7628d470628a94a4818a99a64dc658bb16931d0711f1961986baa20ca4dc4a4ab147344319570aa23e9d98517626e8a86396a2ce1829594312b4a42ad3b09e47cc78a393e52c5d90318e838c791f1a231c2d49f16640c99862a4218a51ad610e20e4faa617e4a43a51f32a54c6387f26e614968554fc28e608cb0b541c558e935c4b0c70bb2bc5f85193e60c9989b9662be8185a89f1cc40da92365445493b4bc0c64a4af23e2869b8fb07b4cc4d90316632c51ca70ab2061ecbf05697e2ac730749568686590727ca981cc9919613759c5f90d11651c7d91f1ec41c5693e25e41c5598a6394a11f4dc2da5584dd4946c5687494e2362383da1a26c57c6713728c46d512fca688f90d27c2acc112f18c47d430af2ec304d310d32ca989f99714327c5587b1822be255371433ec3a51f0755b43b89faf61213a49698a1371ec7497e13e47c5f9a627e13e74996256316292a1936584294bf09b2bc0bc9f1569798e2e61825a84ca36182578a5a3e2fc2a4e90e91825386091f34c304bb0870c74bc9090d32c29c284e92acd748c18e2066090d4ac4ace92e618a6b84bcd70ee7d8bb0d71ec3147490d47c2bcb30c112a558579a62524353b0e929c2545a9150ca4f82a47da5e434a58a70fb48c908b310e4eca887492135c699960ee29c34cfb28c5686447484f11aaf8af9a60ea579d337a22422cb51522a6b38afa761d26282792932c57c9f41c93))))
(br 100
(k 9 29 0x48490a866b98d32e5ec959592d64ec3a959276908a91a240c578a39ae4ad370d755c2e29baa215535d890818eaa088db0a2562fcaa8772ae40cc50908931424ec4c989554aba7e2361261d4954645acaa94118a4fd650aa982b6840cd732c4fc6394a11930465a3e4bc1d44a8baa6e1214c44696526e52d470c72429786390e2424784846192a4f93b09898e18e60a0608731caf03b98e8c8979a23064bcab9654fc12a8c89998e8f8a993f2ca4ec8fb0a07d54c8189d1322ecc68a913f57541065a8223297897b4a18e18e5ea4218ea394aa6817aa68a530a314b6a42878558bd1161ae27c9d17e23ca18b0a563448f85753f0f244ca18d723e2fc9798e16e5941552f30a47c4fd552ec16e638ad0c143ce30af18a31c5d94a18218297a0616e3145e89091e65a5a0bf31cc2850d2b5445797329e5b426e95965464aa8aaa362a2688979434b45541fc5d8a14dc9594b25a5655d0c747c2369799618e6b8639372a681a2a28a09d1862a8c10da13e41c8d27a18e3a8a68a313a304c093722d210515211c62fc1c99525a608c75c42842a8e216652c991370b741c8f8cb2e2694cb96d6144bc9099d2a455c28aafa3618e838cb5744bc50d1b20e5545b8bf5942a48d98523e4dca794324221c5b9812b25bca68552ba41c9e94b4fc51c9782654519657c919364ec5f91f15e28c2699f26e41c9e9854ac674249852ca5344e85534415e609bd3624b452c978fa5e84849696eb081a29fa0e22c5983097a27a0c2afa361164683e83f85d17a2ec59a9a27c5f9b14845ec7904186a4e89093f32c41c2ad4d25e27a3888daa634a5e8a2b3a5489f8bf18625c54cc7116564aa93228a20ea1a5617e47c1752125643ca329443c9788da422fc838bdaa625e4856d0712845784ca5a15d1f4c296515e2645483114a28421c5907a1543a97a0494855513f2564845d31529)
(k 8 23 0x10d2544589ba425b92d29255c4dd03103594564e30da34411928657c95534c8834d4d22a40ca49192a6ac9211d20bb4dc8aa5e14a3a456a560a54dc998931c64ac5da826385b87d871aa6638472ae1dc9f14d1f62841d8551a65e89090605d97a6383f95e544629570be40c6889f29621c5188f232234a710313e274cb09092d31cb28c51966445194b4a459c46d5d2e62baab8869d229446d551c66244e5292da594968cb2fc5c54d2ae5646285797a554aea6e274c496d2865bc9488aa5617e15e1dca318232d0d05f94a2a250c8d3441dc3a53734c4a49b89ba063a4868d329c294ac8e9282154254bd1674bc4392931c294534c72ba1d4a58bf25627ccc8d14651f0aaa522c2868b3a36484434a51294b44e46596e21a12a9088f16e5549c86355929496a864bc2b46585797a23c5b9575350f))))))
(br 125
(br 133
(br 99
(br 166
(k 8 24 0x27e2464fc47d4926612a968509b62741cda52524c8c99290b75bc8993d26250468aca1b2aaa6e564a093325a684a193d2be5245d4d289f266919211b612d5bd472aa1826ba3a16e23a349766045155d09491d2b4cf08f94633cd086089112e4cd130954849e90f0a35f4258db25212a0ea918891b6478304a309621c89aca04f2244a96e27a254a109f16f2549909e9752fa6147532cc0810e5b93d12223c952ecbd08f92a44c4f4b70b250c19e5697d11f2dca389727a4a56709943c28c55c894842f4878b732c4a49e93315f54cab93728e5ec6cb022824849e89d0f25643289112a9f85b91f0e628e254bd36c28ec4959344a504b8a285ea465a4952ee21d370e669c21d291295946d88ea8617a9986d88fab265821ca533c474949462664fd0f13f44c2b4a39652f65c46d848b2e525313544b48e85b91d1968f86594235ca390f10f1ec474a313a2bea1833cb736ccd)
(k 9 34 0x5ba3ea285c545474b897b1c660cbe95314a335372662b48993d2be27a49c8f13d57414260a422aa518cb1214fc26ea296d0e628c564a28d12da58c91a3e51c939691b65944795d1934fc899333555711f4c409914e1325197128aba89d13f2626d8b509559c5d9aa2bab292127aa48618a29926c8b889919e5a49093327a5249f8c14b449c0a52a52d2aa8f8b39462aa4dc8f27a574af8cf2b6364a493f5042924dc6492715a5f4a08092a0a265b8b7a6625a958aeada2e2908a992116a26495a7a24232d5f1aa14a8eaae27a354cf2625e90f13e14755c5bd4112b4f449d5f09919658cad93f2be304648a0a3a1aaaa9591a28f89f19e48432c6a9ae43c98b124a436c5244f97a1dc3c8871652dc66891a4211ea084e8d532433c2cc7716e4f4668c52be8e86a9211325049f99d3024a4a295a17a2dca09374b40bd5249e982324ac8b728251c3b9462922dd0f15711e16e9392914627c8792127e5280ee9b93d14635ca393f55d5513f14115d31523052a7e9e95912d4cc295550fe156af8a4a3a2ca878a096e27e6a84ca8a65852852a5a2f4d958451c484d92824a415a9f97a474aa84f8c30bd4fd2d13f5245049484fa3a514aa9494dc13ccf96f35c2924848f14123a5b86da7e242528479b2ab836ca128a35cc09552465045293729216e968be2ce2264757f28c26c958b08ad2f4a291d3542260c64387f12e10c57c6b0e61b6ac8ac93e9f8cd15a3445b91d32c3343052114928c2f5471b232c568d543d43))
(br 135
(k 8 24 0x12b13f47c999270734f4ae8a193a5fcc489fa5a304b74f46297f14a3249992b54ca89312fa574bd15727a574aa9474dc518a19c628a568938518cd196969c22b255c8f9aa4a40c14ad3d0b717654c4b9ad0ea28cc497d2aa908324a90cb2dcb686d4a4554a2aba14a36c5ba5a176334e10cb1b6484668ee2b45143695d3544b4d90b35256104ca8a32c47865a7e2ccbd98f0db55c4f53b0a52ca968479372526884a9aa1b62ec478e116a56c5953126e13b515291a228cbeae21a2668d912719d385491372925f46a9512622b69497a0bb324be896a5290a5e0a31b634c548e10e64c52b12b4bc33cb30e14cc314608b327a2d5490db5b42648d12f2f451d2708f484aa9d20c1354618a9897a525e85e96e5f42f4988c328e55c468911614bc9e94912a274aa86994b47cdb15325e4c4a518526266811a4f8d3514458771b628c6687494a1d4524951b22a65e8d74854d)
(br 107
(k 8 23 0x1b69094525c6c95516a17a47949156998ababe15609e5e94d2de5d8b784b9b64a8b1aba09e17d4f52f18f32c64a4e0c94bc4f46594d23ca38db1dc25ccf064a6649c5a8e119e2ec7f0bb0ab2a419d2719e1769794726e5b84795f1c22ac6789928e324265571b64586592125a534458a6a9217a6c889aba4f82f4c10b398f2ae51cc1129474db095274708cf0a130c304a726e3645a94952c3044594713319e48d5717650d531472a6264508b514d0a9484b734c25e5d889aba274d5)
(k 9 34 0x29a2d44c8e952c5697d2561460bd1744f8c312a54c5294e3444bd4d15a5d85d823c5297a27c419132ba345271866584fd4d1163845756123a5d4b19332aa13f47ce948c1d25d8c324c2565394b1a24dd470a925e47cc906597a2d4a988b27eab829d3f36c29cc494d1822265e8a696f28a61887121584d308b1a636cd514d18225a1d227c4b99655c8f8b0a5e54c2ed2b1262a4a70e623e6989b8a723c34cdb2cc484549c635434af630c2f93d2aa2944385ea6622c3f91f27658ca28b50a2976959470e90d52f45092d13d5342b8d134c47ccd1521aa4cc308a32ee48c5495311e59823d4d48448ccb0cb27447c9594f26e2cc6893d28e4ed2f1332561aa8faae2762ba23cbd08f4849894709f23e9585994f4f432d2d04a9924e89ea5e93827a97889a3e07e6888b11f16a5155310e28ab19764eca38b312f49cab09b8fe27c90890a9e718698d513621cb18e309e25c6692936cb709594d186574a495925c2b423cb51922945b97625ea58c50bd16a1768f9312964ec979aa1aa5348b0ad1aa27a5a8b75d41666a85b97a698699b61662dccd05d89f89baa64acd9294ac8a999a2924849f95d3144dcac9a62ba23d8f0a52dc4849b8b72764bc898c31665582949ba9a9188f94935434c25cbd36ce9167246534c7959192252152528d505d2f4649761765f46496f27653c6d8a95dc5bc5709723c5b8a717d16aab84b9b22accb33c3444d95d11621cbb8c3276594a992b29e51cb19571b638d43))))
(br 142
(br 103
(br 151
(k 8 22 0x648cb0a91713444487917a25a5245e8792de918d507f144d083fab22467096a16a0f2568a111a55c6499a16a25ca505aac262856a8a314648e13124f4a992d28e4dca489b10e19c22952268528b5097624b892329a35aa48b8a9628a64862ab2544990d112e54cb38db2d24b4bd8b34a454c498cd1b65ec9196e0a946ca48db15654caf96d16e5ec6a9d20a946c4c8a507f2ac32c4ca52334294ad09b34a9b8a58e12a25a8b796e2ca7489491b2462065295116e6295e28a2d418cd10d15f4ac8b78a125a5949f1232cc62493059aa6256a294a28a5a50d12d15a9083f9731ae15c438e114225c5b92332c1712b5510932a42a48d1c28185bc55324bb)
(k 9 26 0x3a4535231aa246ab8a68aba823144b9692a6694af92927a34cc398e2c21322a4629152e6a08971a65245a92927ab18a4af61d217696957514141564d540c514719290d321d4b1030f62f4a08cd1aa6ac868e90949321e4a28e94ac2b4b69892a2314af8c72521ec64a422425b81449355c4f57312b2aea48a8a468d85a8749a640c868ab0d331c6d869a7a33440c5a90d2a25246694155c10eab8b716a22ca893b48c31c525232b638c668a51a22d4a593b11640d2d252276a685e9a60f25a85ab12224708c94f44f54118a294505451033446b4cd14535454cb70a912b31ce90b79634f4a98d153c525230bd4a486a36a389e90315e2ac5d92107b334b389f21a36caf92d2526b8a08598a4a3651d3d13d534514a48d152c868abace2a6ac8a4825d5921c70869a965ecd506685b94a2cce087111a5143985b8f652c4b8c355c699492f6315210b196e96848cc509f34c34cb31865ec5d8ac95e384968559572dc2a4bd1aa24232a28e8aa92534ba85511232ea28a2a5a2bc5e98e74a6e0a92463145b94513ea797b2e236cb08a725a5fc399772ce3544852921a4eccb05b96a144a488b28211521cc717634c5486ab1226e3585b94b4b459c730b532c52d3b1694a4534db15629a668152515472da5a4ac97131ca693b2824dc1dca78c335aa48629561525286397a256578bb3a51f))
(br 143
(k 9 30 0x14130c548289b654cbd9490c52f4b69272be60cc7126384328314c71452dc6093307934c314609511665145152b2664a8a3a92186a58bd0892ae2dcdb1672a69b93b354294ab0b72dcac94531253c51d2b0d54cc2dd65156638bd1b64b4a495111a3845493b1a668832e57d75246604c492d24e2f4b496d306304c71a652cad0639aa5dc2588720649c5a8d32761e4a706a98e1aa9993b32c948bb16f2ce60412a698db344658870db54ca59a506d9a6b682ac951a2324948bb2e659d5f0d328c1b663a921a236cafb122a6a886d860a668182ecb73854d030d53344608bb35a2844688b0da61431cc915240cbd92b12634c31cdb0e629ca486519666863830d671493455725a384498bb14d36cbb93b15632c959293325788186a92e52cd38a2b0e51c399672521662dd530689aa4a4a59472a6bd8cd0919a25ecbb8cd152b7957129176538315452ca264a395f2a655ca58c119a2a45ed290d52dc9da561862529595e1562bc2dd290c1354a987336c2966a8ab2a651cab85d94ea4855cd129654d374bc14731c49ca096e56826942524458e119618e6286395e2ac31ccd0b7292608708c716e234a90449aa5e86a94d18e17aa08cb1462bc30d4914e29ac48a92ec2bc54953294e9)
(br 107
(k 9 32 0x2dcb286d0e649c5a8d50f65e8cb12e264a38c725252c668a31212a4ab97d0ba384a485d85d90e818918c12422a4abaaa2463c8948bd1562dcdb14518a206aa99210350c8a9691425444385ba5a43449d4b15651429e4b4c14cc434949b606097ab0a6e2c2a489493716ea685a89529a25c6189910e51d970b76042d479028d0349c648c532e604538b72524dc5e9aa1b6544b094921a2ac3594d2aa6045186da526593e1122a46094b19a284468790f6524458c70e22664a4db1321b65181fa062462ad270db5f453ccb0a316e484c9133156498972bc40c2bc818a8992998c705792aa08a0a920cb4cd4b1532f2c894510350c439370b73342bd290c14f418624c44aae142a78bb0d24a457d2748446c1ccc912606332466a1a1c4638652a44cc5154d28e1d46a9030c75045493d10e384949b63f8a28449210da5152923621c314c90bd264264a30c5384434790bd192ba86d8e118c4846d92a0672f43996a0c62429386da526184a50d19636cab9aa13e1e46da9216e2d4434358872a6448970a323438879096174a28930bd4845097d1452a4bb0633352f)
(br 99
(k 9 31 0x10313348c968ab16e594a48cd19207536c3249531e24674864af212c524a290321c224538c5354142a1a524f88186a88731622c648e31861645b9672de344a48baa1a4f89990311621c5194948ca286110d4a46693d53435465c999292f51b081a364cc9e8db2b2524264e910315a59cd50a52dc948fe29a3025794906b0a527c3a84fa2a3542ec2792a13e7497a1d23545154f1826285e86314212c454b78af1c6a78a92fa1cc2e9a61aa294558b71fc50c48c57cb72bc6a86997a5144d96330c54ca38a996e16e278a919a96a6e32c26c2dcaf2062dd212a65242795b2ce5149e85eca49031fd2b1463a42463fa36624bf83fa862849698614d30c572ee60c16eaf8a32b64b4c195328e3d84d97a24654861ada0774dcd507536c51cc50bd53d5714318256c2f4af9415842bd5514215ac78528fe4ac48d0312346c40cab2525945853d1434b4a482550306493e51881a7a3346894951c2c65197b2de5a48d813d030d2166919555d44583face2fe2d83f88755c5b82ac8716e55c318bd07e3b9aa0ab242918cd27a2bccb04f8568951fcd53a440c969490919a21344dd552524b4a39822ce438cd0ac95e9e85786894155c529a72524346a89e9425b8a19471ec31eb08b71421dcab8a72fe25aa39211364ac9e9af2c65185789babe8d85e85b9aa4842e9d261818c439470692dcbf9291563443c89babe4f82d8ba13e5291b07915e6486a9692c646cb292d28e655550c955c2dd3d5dd27)
(br 147
(k 9 37 0xd502ec70a5ea496f2aa4cc90a465f4ab94b0ba57c3c8354438e915a57cbb23658cab94b16621a6695530c48d3b25a4f456461a5219a5282ae3ba1a64891a6e13e22c5a8979764a4529560aca1a97a8e21a698618bb4ac286a78c12d23544b97a4b4a887b4bcba8e92ae51ca093d07e13c9d8868fe13b434c313b3344348b13d1641768692a12a5489e966152c284f9a60c13552b1591434a49d9511925549e87f1d255d211432aa2843f93b27a48ca7a6e2ce4bc32d0d46c1fcab2dc0c346c558c519255c598791522d499a5e2365d95513e50c9d8d340c324a79c612a4540ea5b92f1291592548a8b521a608564c12525e98616a4a48a91b0d22dc5492132c3125b91b1826482a4619292dc1accb29456c9492b1563445e86b1832941e4a70c53840f2919593061ac5e8924cc598b728c504aa8b712e2f4a789b27a21c9b879236286958a930a454709492641245d95a2523445e87916127a40c458c530a21c3c94a2a4958ad24215a5d8ca23632c4c88727a53caa8c7a6e26e5594125a2fa325030f20f295aea26e324236564c33445492b0a5435571432364843053b1763342dca511618646cad25628c4ed7715640ce311b0b750cd309d95b2864549693d16660caa97b0ca524c329e3846592f3a4af)
(br 171
(k 7 22 0x2ce2b95e19629436c9d96f10d584b70a51660fe688bd4dd2f0b721a498344528794bc8709546d2f0e615e6293b1c222c818b51523046590d17a5386d8629966486d85e0e14dca496d2a215ca197f13757c458b515240ca787e1b6a2866a8e54c13cd5)
(br 163
(k 3 6 0x4dc8a8a92de46cb187f)
(br 109
(k 6 22 0xba8cd1dc6689b0f2528910aa2544989f0ca14a818559521cc30ca316754c1ed4b0b71925388194b2ea434c118a514748d5)
(k 9 38 0xbb2d24cc95b025d4bf98f16a61c969ab1464ecaf0a11865e8790c63443a8e95ec5692910e25c1765b95346c2bc7f11b33446c651892fa5842bd6554446c990b72ac46c8196a1762865b9c22462dccb05e8992d42f43b98a99814e5ba3626c6095928654c99aea08d4346092d1564cc348992ee21c9da8a1d216e4ec2dd1b30ca294a0a1196628d128625250cafb0e5443d9771363854b0bd12a17a9b8ad1326b43c8ab0c24a4368d12ea1cc8193b2962941b4cb3242dc4a89718a384a908d1322542b8b50c92945e85e976186ba8a5a6e0c55245a9c22aca99452cd2f0a695e7185791b0af434959a60330f621a7098b2ee58c4188b1665b8732763a44dd2b13225c2bce307f09e25215c7194d12f1c2688ad03b96e2350d0a714a8d89b9d2324af07f34cc30278c34bc630990bd2dc3f8a91a229c5995613d1dc5a8cd25a25c3d8b31522ac99aa65256f04ad3713216c5186d2962d49984ca06186948b318232c4595e38c23640d2f16a0ec2786316622c548bb0d21dc508e312e3f9490ba2ce4dc3b96348c2bd770a518a4dc5a8a9146112999412c652c314a195940ca48cb2f44acd30af1962ec6085512a5147199254c3f0c90bd0199730a518c469152f44188b0fe12cd58932ecb18bb9925b8b9aca524c190327612619254873146334a5949206384cb05d9650e661c5497521a40c96a5e154b7a4615a5ccb796527646cafaa61962ac959450c622c3b95304934c3f12d38d4f02de5d97a278c307e1fc9d91530232cd50bd13729a53c6287f11628c2ecc10f2344b70f62641254b22a40c5486192134c2a2979c21c2565450ca25e568124b710e6585d9560fe24c998af2962944388b0f25148186d06b2a4518ad156648628992a21863f8a91363844b8e605b93b0e64545194b4dc5715652449953246748a192138c344608d33549f)))))))))
(br 145
(br 103
(k 9 27 0x2945045b9aa899392926384d92214a5782c6a696e6d85b93b4842926387f3a46585d8d54bc2944dc9f94928256cc711a4e55707914136c14a6d93221c328909d25b46591614a344a48af2ae70859cbb18e8185ec3555d17565cc70a52ec57498b120af2958d0ae98e25e5d8cb1a2328a4a0607ab686d5940b72be5284eca522caea9a234369491b625e8196d0a5384cd15d13f5949896129267cab8af2ea1b490aa22ae2be638aea6e174339491d21c44c9b218e628a916a15e16e2a4628cd31c2646291316a2dc5351f1ae3a53911f29e15a548c54a44a4a0ada15e2ac5b99614a26cbb0994bc2f463a0612f2d4578bb196534ab8e31d270a5a0ea264468a51662dc14a908b715f574c70cd6142456d1c2344548c516a35474a360f236c2a41e4af11a1b41e47f2424c438a5e15e2a4b72ba14a5d85d91e30a14ab29590ea124368db1744fc65a260a54bc8d8c93342dcab8bb11e40c2aa9a29a6c86689096e5646d91316a27cc70c72ba5448d92f2ae1fc524b52626aa1a1321572bca494f2c635c819521446585d0ea18a5a89c94234444cbd0c73542728997609c932ac8f246c5645692d2a25c4468bb1427488d9b216e66857d1b32515)
(br 112
(k 8 27 0x1b628c504504a4a5a53c8f9b6524c091f1a24e495aae5f421a61b2a1a2a18b397553436ca6a7e21a8d8ad2bc53414e65a5a2b4519531d246d850db2a410e9694d2ec2bd370c557418623d2f18a46c9395d1d26145492a2924b4265390e64a4a993728e2de748a929aaa8aa9c625e6a826456a723a4a191b1165b48f9291524fc688bd0ab2eca98d52d43543a8792561762943ca1a51c9d868a3e55c3549508f32cae84a8fe1964e8869c62ae458b30e3176548948e313a1543a95509e314869471462aa5495d2c66d89692f2d4b711b25e50c4fccb17a5344a8b71aa30c13318a4b52f434bb10321c1465daba2aa5489fa262922a44bcbd2d4d7)
(br 109
(k 9 30 0x265474e451d291924542dcd52925b4266c992d2ac748cb0b72f45bc8a8bd192294bb9332bc5ec5b8ae22a57c294bd16ea189c8bb8b7304e3023c5baae5dcb39435bca993f28e3552f0cb14a2dcae89f95d2842949119230c5e8b33141969f8b196e3a48702dd650bd254398af147314c730a554156639aa15e488a394aa786a8354a526d0302dc55a723a46594f08f1cc278d519207e5798e09e2bd330c740c7193e17aa8857857ade2448d051d393143f95d15532c8a83e9822cc6886397a2dc4fc8914114a7188d1925486a92d2fa5744a8628cb292154be9212ba4c44a8d25543554d0ea4a4454c114218e818a392f2944683f99216e458732740ee6a8ae9152e26249692110e2cd3f0c218e5744797a1e45089893a2aa5284ca522725495111a2dc818c929c18a17c5b8a922a4e44f92f51c57840cc715e67cc3ace12d31cae921272524399632c25cc5793335e60d7b14e2343f9512864ec18621c8a93b0fea3aae518548c911229a0ea5b92d27e40c62a5e11a5399a2ba57cbd84eaa24e4a993f14e1944f8c509faae54867d6f2ac2659914d4bc4fc4787362c54d030b714a7485b9aa16e40c5594627e948a69150a925222c558a317a608d50d3aae5ec5e8d519a1828a8a9a665b85355f32c3545386a8fe7484c9151923a46a9411462f56d15f0ea0b9b1e2756d2f64c8bd12b4a455d9713353cc505288f1aaa09592be30c9887f2ba22a3a94d0c52f4650d513257c948af95d30a45495a724cc9f949224c747c3245e8478aba665488aa7e157324558e612d4cd2f0999393054d1394a428cd5054946a38c308d27e4a4bdaba1821523f98908f0fe51ac60892f4aa83b85597a6a94114332c304c525a1aa2c22f43d8d53152913f10e2ad3903f89d50432cd51422ca948bd21a604619320a126c9c8c08fea698e0c11a42ad4d0ea6684c49c9410be59c53cd528c2193f1521525e8548fe2be578a740cd7)
(br 106
(k 9 31 0x146618b747c55c7f2c60fa26cb50b746c3985a91616a9982726889996e8f8534bd4bc4bd4908f25e938939d213e598868fe29a8197615f196539332ae9f88682aa4e49f262c19410c1534534bb0bb69c2f85a91e2925592909f32cc894611e8995311357c2ae89a7e099254bd0c109f8a6a66289765449c8cb13e182519571262752f35c2aa0fe538bb17c9525629286871262af84aade50cc194f27e47c1e45298a12a12a3d93f2ce314a193e33e6581dc49d412549892b2dc2dc5d97a2e63184884794d14911e604ababe14e2ed5929e1768694327e286a089f97a4a9310c632d5d061a721d449d7329e4fca39612366548697d2ae324d09433121a46594117a2e89c9752ac2543f8ada4e2ac5689b2fa594a997517a35c9591b2c250c8693f29e4c5910894a48a8a481dc39863524de84d282a79292aa4e44e51f22a6244d83e89d13649cb714f2daa682dcc4a3e35c2f52755c27c18c8923e6580631d5275d48f91e26ea194628e28259caa8992b2ba898a8616ea687322a4e4a997b14d4fc60c30c8f55c53d5b0bd1065d8658ab15c5ccc51392ba5ec39899122154618712a6454a7844a824c49f96d47d1305555f4e42c2af94f524a08a3a9a5945b8a0b0a2be554a094d1762b49c9574fc454504b747c17ca69392ac2c6af83ba4e47c389896642dcbd12729e9885ba567498e0bb2dce3)
(br 97
(k 9 27 0x1572564ecae957534ae9212624549d14a2ac4c91b29a64941115364a48a493905092aa68b7a822cec78a512d33489a8e16a3056d1594a422a4f97a63895aa222a468478b72ec658aa8732422ac5a86514a46c969153a446cac863a42544338e910e334398bb2522f4468af29c2bcc7946242121294bb0b746cb686514626c3455105ccaf2ca264a395317aa6aae2ca5a895a729787484dd592ce3349092b1d22aaa4abe2ce978bd2624b49d874a8228eb688d14e5450314925a2f42bd3731411e4b4b298e2ac528a331e11e8d8e91965444b53927652463c6583a9292ca2344a87b304748672f463cb31a214755c6593934e2de9693b10e5b85958f40c2722529091b1a23344922659c55c8d90d0ce1fcb71d232d5f1432de38c5593b2ae46c659af1663342de6385eb1e324528cb23c6ca8225212d4a5670cb26e909311374e4a8890aae52431d4115940c11cbd12d31e50ca315a21a8d8a48a32268a95e21a2924b49097a21cab9392a22742bd4119297a4e2561762dc81abe2de4681ed032922d4aa92b17aa88aca2a4b41b7344a887f2dc9595305b98eaf9492da40c5e88d55c59cab8c4953206a695117a5b5630a525253881996196628468a52c655c5b8c722a7484687f166314ab8d116e4ac53a5e8f85b8af99213293886b3e1923145ba822d45d826c8f2f44348d05d97a1768d92d4bc4e44dd214a4d7)
(k 9 27 0xaf89f2f62822555d5d4b395924228627d0d13215eaa9294dc505891032a42a6534578a94dcac9132526096d1431572dca7979302304c496d2b28a84854328cc72a219d15e5b976594628cb129312242624999764c4608951665d44855715a2868a84dca727e8d8b784a96e4fc8d9c615ea08b28ab14360caf8b2a3621cb08a7ab22869b8990b7abaa08aaa5214146ca514326e8a8aba664fc2dea09292b4c71431436d4ae98914f45431cd11612b42953127d2702aaa092b26654c5054d0ae304c72b229d572da262af8a6aa21412a64ac9f8ad31d1514a23462a3e1552ba5ec4f99f2ae14ab793f5048f8508bd1522949b8ab15a47c4fa6218e608638a313a1e45293f2ce4ecc08872263354d05698e538c52a24a5470bd15e16e27c438bb18a49c2a9962b253868aa247d2f05349b254504a31212bc54855ada12746c4f9414341364a96e086a7e608ee21ab081d4c115224c4389f0952dc14c5b8aa24253aaa16e2a58513132c5552904fa1a5546c9033144fcb297117a11ea084f96e29e659130cb1dd150cd077254628a94bcd7))))))
(br 148
(br 109
(k 9 35 0x2c228ca28791922643987f1265b4af86094221ca58ab0a123e57c558872fe4f8a50bd13a514559330fe09a5085e91f25a528730a2a9a5fc989412c65bc998ab0fe1422954744c2856d2566382f65b94b13aa695e15f53c998c10e63064b9412da59ca58871464eccb0a538431c9e8652a416e6092b0ca1ecb696521a4b46194117a628584c710f27a608e128a9f8a704984b4c532c648c35845e8a711251cc49131421525b8e10b72aa5785ba8a6b82265286514635c39a9a554a586912634c9f8a918a0c53053314e1ae6a8af2564d8b094b18a23c989412a653c3851f0a94ec9594732a34ca299e0da498832964ec8f9670ab21a6085d0da0639822946922ca38d311f1ec3c98a33c5148f1862cc438af14e1822666b8570ce21c618d319428818a1e4aa88a6390f35a194698b39331a62e6a997b14e2da5ed3f11f25ac4896a8e548529661662950d0c10a931caf0c530c2cc328da4c8d108794a44852847c99314a30af38444caf92b21a574295530a951c4b56310f4cc708a31ae34c6096e0ba2a8574c715e4fca78450af3043144d8c32642846d10f554314a715d51c3150d1c2294304d11d4294314590da2dc86869a7624c6b8791a226cd54e4354628a0ae634c8693d2aa0a351c3094b31230d2d15e4ac66d652a64ed430c5087a5a5349e9ae07a2ad4530e182a385e8aa1d425ca514515c274549461366a85e8a111221e6589b1aa3143c96e16e19c6a99f1363f8d290f13f2b25341b56f33e6345bd0d0d70bd5352d16728ca78a1a96b282864bb4a9995e29a8f84b4a918a2cc5cccb16e23ccf061aca294b489d2424cc2a8b727225c6294529d2f)
(br 112
(k 8 24 0x8b1530b733c2f52f2d29e89999614a16e5a85295eb399d061a7a5685a8b74ac4e8c516a568b715629c9993f1923144b99d286274618b399635d450cb15eaa8628b528c594628a112651c5285485b93a38c9f89329e58ca393750c2a8aab12868514793542f42f4ad0d151424c8f0f231421cd51271ae2dccb1921994bd5912d1a25951310f28c54d55065a262ca1126a96d25a9783291e26eaaa1a5d82f4d50bd2941550d0bb2749b85daaa2f6a285086a97a4e49e9591a2514b70d528a5985d8d128ca385d9aea684e4bb0899765e93f2964f4535591424b42ed550d51149d87528eae8508d515a27a5a9550875143451f1ae2362b4cf0d52ccd3)
(br 103
(k 9 25 0x16e0c926c24ca68bd2dd1308993b5149695214a0a929431d4544c469320d544c7f14d2264b85b9161529f831d4d28aac8ae9451162cc9690d3122a42b53934c57434d4552c1429c8931a62f4b2a7a2ba29c5697f27a3285b852a1e1fccb06587196e1fc4694a31aa686d2bc2ca6997d2e24ac4f97f28a226868b71aa28a68838cb711e194538cb2945e96a173264a58cb18654c3885d12e152ae88d1a65145992b17a32432d591aa6282a93f14518a65a4221e0a951c47c5baa657d130c767c575ad17d64454cb5145132958568b72da5f4b494d2c232cc78b54842a490a7e17a0b72d45d92616e6986d10f5f4294ae92115a2cc638b7142c082dd8f32c6485ea8e9e8528b729a16d4f5652bd1b0c52fa27c5985591b5149088f0c53244f4cb1a25640e619c4f8ab112484a911a1fc6888f0c525ca50b29323287112e564c6a1e2243f9692421ec4782511a1b50d08f2ec57c5d8c936a2f4578d12b42f4688931665b8a28aa0f60872a4930452425e85e8da27c8f8c31661323145e94f2969696a15f2949089716e14aa2a9a29a434514568a50da534d13552f)
(k 9 27 0x11f2dc6284117630c598a715a584c729628c4592f276b382651f4ac23e4c92f176a985651f13a22c5192b5b42dd4d0892f435c5d8d31661b4348c70e21e42d4cb18a868438990d72ec4f89d1664985e85149732c2d49f1c630c568a52da5344e94715f24e6385d10d28c5b55512f10e49897a7652cd10bd14711f2dc45a2629c4b86593a1ae4993b0bd34c5193909652c3c8c557427c13e6884f47c4588f96649c9f86883931c4bc5d0619261765b85d2f430c5b91f25e1753b09618e49c9b0c327e24c7305e8ba44c5a89d1466b82dd5d2aa594b393f21a2749d92b11324c4b94b14e3498214e1768f84e98e2bc4d9272761aa6583e97a2842dcad14d0a32bca50d12564fca99471472be54cc70753042ecb71aa24d4310f2865486190f10d5b42bc6d1365f4b292b23e51c2a95d31447c2be8f98e29c6b94727a4aca593b1212864acb293d28e4ecc15142cc47cc715e2f49992b15d51ca086390f28ca593d0c535c51d4315d2ca3452727e16e30c599470a131d5346c1326b82a573514528ad27614661860a560bb2953d0c52dc2954d1a534424c274bb354344548af14652d1f0c52f421a1c45692134a534af17a294754bcc9))))
(br 99
(k 0 0 0x0)
(br 151
(br 112
(k 9 31 0x53c5156126e56c6599e30c5644486113a2645bae20b5564d112b29e274468ad139344a90a917430d470bb3244cc81b3a1b533c6d5151f0b7334518529672bc4a851454a3eb68bd0c9a8a2f4999674fc2dc648a544c44ca29b60538b5564d491b47c7494731e28c65a921926b9270af1272ca658bb0cf1965b86d2b216aa381d4d130c2d45d9592762dc648c30da1d459a2614a44cbd0b735c28e8194e19e2c2ac8d752435c40d47256294950a916e6da7a04ccbb32ca38ad27cab8a49362dc9d8548f66342ed6d0bb4ac6b8950a536c898c319a28c578bd43c59c818732e22d4a49531b633c2ac398528db2bd1f1ae4dc2a45682a49d2bc5a94726e5250f1030ce28e36d0f5142dc2dd5328a23cbb4b4294a38a12b22444a866aea44c4e85293236c6b831561142244bb36a15eb69890af534264a685792a87836ca517632c274b709d6544c94f0aa40cba98d2da1243294719a16e8992769416ec6a561135044a9521612bc4c83088a15e598a10996242bc490aa4dc2249d0af31454d030cd1742dd4704794a2f44888926e26c538a332a524b68d72ea2cca904485d146529769686583244b9525286496e3446294712230c6b97512a36d4518d28225440ca53550d)
(br 109
(k 9 31 0x15e6baca30c5994723e26c6789f16e5f4a78c144cba9712961132665b55729a4fc4d94328e53ca5a5a524818688a919a27c6091f2be27e6b8a716e524bd92d2ac4f481aa632a1a2a693a2c2628a30594a38b2aa69e8a329217a2bc51a9a15432e9e92a27a9891e5444e8c543c54d2b0a69030e228caf14d2062f43985592e3243c94a3a42f4c10e92742f56d14e31454a4202f5751d4bb96728217a4a87f2bc3188d28e15e3249f09b29c3045e9ae1ae2a83a8d114230ca088d097304b70c12441fc878ab1662f4ab88d13625c5b8cb294132ca9571665b4538d718252c6493a31425caf8a31a52dc9c8c11ae314ba99a07f2649c9a52a640ca385511e25c468c533d0d068a9a27c6596514121e51c508c5156548cf29240c5b4a497b2ca3147710319e8f8492b21922b8548ca21e9685489719e398136879926b86b8a11572dd0d0734ac25c54a4229c304915142dc4b8910e626c818bd13e16e5194310f35c5149d2922968f9412a229cd5)
(k 9 32 0x2dc6895615cb383f10e29c318b3514bb29655c4e4a28bb43c2ec4389f1922644889d262314cb04f9969f865a4e14e16a86a921825e88fa8215629c3c8cb10e27c5b8b5192274d70cb1a52f4a298d2ea264558ad13a2a2598d10bb16e8f887aae21c2ecd711f5249da9a27216ea6899136126b68c524e2629d8a69a22cc6595928247ca8853a925185d94d1968185d55327e59ca48d111b40c4d8206478b2a7e15c598d1256c49692ce5296554c369392d25d4a787f28e2bcb39491a240c5b92b5ec594818cd31a234598d92d25b4325132761b4bd9492ac2f5371032daa08b29034b443cd0ae22062955910f2060ca54abe0b52f5510d916627c688568c92bc5d8552b208d57ca50d12dc44d2d53457c4686c9922bcbb8bb2ce2ac6b8a712e2f4334b72a22a49ba4213e6a84848d16e35454a3e13e08a648b50a5344324b716d2cc1dc50889a064ec9692b07347c3256d0a516c2950f0a51949083896a54840ca92422dd750d51764884f8b511a2846d29209b5949586925a152658a114e2b4468b718616a5989129a354ac9492645b427cbb25c3542ecd1192a884850306491b40c7f12e4ac5985a864a06a88a6ada15a689493654501cd0f25640c9b9521142c84935a2844886d16a2cca888d15e524909591aa2dc2bcbd3141942bca90a29652a42b8a711a0945b93929a2822dca29030ae29ccb0a925c2dcbb2940f2329b217aba85e8b314e2844b8cb0af40c3193916e294468ea1a22f44b86d1962a8a08a29925a4ba9390921b43a94917a234909712b22dc5098a2722be529032f25b4b89312922a49696a2be292449aa11e324cd434cf)))
(k 9 35 0x16e45451c5b8a92ce21c5bc7314e16e578a699a6245289d0b71662ac4e8a6982a9a3e0b747cbd1391d214eb78cf21a4b45ea96242b096320625c25d570cf2ae29ca8a7e12e2bc9095929a334a795111f2dc6099628c28c244538b30e62f4d310e4fc4e9aa2ee28413c9c96e11eab8ae97a52c2dc610e621c678cb92e2b2534af14a2742942dcbd4b42952118a0a52dc608cf334594a285b8bd23ca943ca18479372ca2dc4e55512636c5294d18a619890ba34c398cb11e16143c698ea54c2bce90af594328ab0c34dc5686196a10f15c2295326e27ca51534e45754d16559ca5a5a2aa49c568952be53cac8b52ae53455a6616e43cd50a725a36ca689f12b30ce30cb10d50c970db0b549d3f06694f16a96896a6e524cf08b21a2b4354b513a4e49996729a40c4b94b5142864dca98c318a2d46793f12e51caba1e898194688d512e3149fa8a1262ccb51962ac4e8af1395246698926e186aaa3e2ae1868195d12a51ca496515636c998e30af50ca994f28a5353d0b711343451d030952a49d95310d4b46689d99e4e433cb312d24e5285b89f1434f4a290d4ac2cc9b92b4cc24e2ecaa96e236679032bc2cc33caf2663545e9b30ba2ec6ba7e15e2f4b69452925748685b9274ad5908d8d31762bc2d8d733ca68cb14659c4b89f2ae4b4a193b2662dc46ca3a26498959b62ce3342cd5314d27c36d7b28e28e9c95710e2a6a5857a9249c2b4971492ec27cd50e90b351427c9ba9a55d030af2a69f82ec4b9472b234d4526e5342dd651aa5243a8c515e6789c9591aa2544c8af1b6294c4a5614533ca494746d1f504e109d8ab23651c4f83f96e9391f1ae19a2a86ba9a2ec6286ba8a36c14b46c959c28690f11f21e5546b94524e899310cb48447cc122a354c9)))))))
(br 116
(br 109
(br 106
(br 94
(k 6 25 0xb711216ea094d176544628311364ec8792f00d12e29ca492121ec68b31752bc50c4d83081a3151d0a49315750b0bb0bb22503095312128248b231a4c829c9916623ca893b1562dc8589b23a2ec3d0aa1b4468a3)
(br 105
(k 8 35 0x862645583107a1143e8872ba4844590f14627c499450ae28a2bc1e8872ec4b829a30a464742b9451266385190626c264b309a17415e308991361dc8184d0ae24c8d0c729c5f8a0a0e0f228c878711326284ec8e92a1868b8a31552b22eca717e14d234990a343ca2853a1623a839221172543090f0690348594d14d6842c9410e20f4255032762482642498a8a84c88f12e26c4985393117e544909152bc8789f2b228c8990b20641c6d05b8a747c2551720e13441d0312643c8591210729c55)
(k 9 41 0x55411845387d11a12a3c83993a22e294911411aeaa91504acafa1e5a4b092b44c53887a722b28392f4ec8687113b2ba5843090d48425e4cd1330c1c58913b2269895515d454b712224c2e29d814a8789d4ecb72c629c4355926635ca1aa217b20e8f84a89d0c697a820e28d84a92f15629c349072364552329212f1aea893b40c25e25e5291b22a574790aa12a41c911ae29c438ab1fcbb05548793a5788b16e574bf0ab15e2944f88b1ae1dc5f85ba2e8e82fd2f1155444550721e11a8b8b71124b846843976224a295d5b412a8792312251c618ab2821ae8191d28c2fc8a89797648c8e91722622e44d431462dcb302dd1723e5648196d22a4bca88bf2be504ae9452742a8578c224c9191d1126584cc9785fa2a24c6b91329a5790f20e09da3657a3e1264552b15118d4bc3c8a4a2a554498a316150c9588911635c839865149193209d45ca399316e22c448a5126254598c323a48c839360610a224412aa293f302584879711464ccd688990f2e2b28b2a365a42457d05fae23ca7654417e43c694c49084aa9220e47d030951c446c83aaa0e21a498a46246d088fa8223e20e9da3a5d94711a45c4c98a20625e2fa24d1b0e6484b898a2be2f93f2565043148aa0e206a68979120ab1864c41f92b19629d2312f2724c495afa4d8c9a8615648c578c544c48c4fcbd9070e68f8af2dc4382bc870952ac398970aa2442dc6313215e538184af1fc32a1aa9211e48c4b12326c2642749b18a818c98489565f8558872420e4d085b22a524c485f2065f448ad28b88d9432462ec44939146514a987712641c8b15724612aa484d9128e8579231122444989923e8798e08721e4fc958bf0c6144619650c32465388796e2cc47ca52aa25e295032ec8e88d22e2650b)))
(br 112
(br 84
(k 9 40 0x6583598e1952fd6532a1acbe94d2a651c5588b11f28e9d863a0642c655145381e49f2ec0b43083922443c639260bf18e3289a19624c9191f09a27c439174740e409916cbf17646c3d90b20635c1848913629c4ac8d93b21629ccb5142443503f134250cb2dc50847c818a0a36a293b23a4a8a302c28e94725e329395148591709a21c5b8a14f40c712d43d651940d055aca14947c952764b45383299e0ca5f8329762842687a21e4b4a691d28241c699032a644c5d84d24645c108b76344b45d89710e42c8b91b16e25ea491d1f431c22aba0a0a364ec8590f11d5c4bea8a3689993916e29a918aea2e28a6788f97e27c32d0b25a08575063d6527227a2d92d2f221ea68ca578a084bcc6a9aa28932a66541152d1324f425aa69965f4d68af2740992547908ea8a2eaaa11b514b308e97e4686582fd1b276a297d14622ca68264bf2dc4487f13a1122fcbb32a236195751261265990313d044a7a3287921e23caf09d5543e94a19e2a69c93f1ae25ca389c95e2cc48d1b17e2ca4689d16d6b44b53d2ea574aa89d8bf51425a97913654625070bf18e18eb092b1ae1344e92319e28cca86d0fa234ae9475c4be8b095515e8e8af9472765b8578d318e40c4e4cb3122dc9d9993225c44ed5512f2fa5c51d13b5748fa2e8a821ed297523648c8e847a5a654ab933194518a10da574bd)
(k 9 39 0x2669e88794a2fc9c92d133554af28e574a49410b294d1462ccca975266544a493925a0d42295e234bd24654c618a10aa314a284b48991f29a5950f19e1945294527a0b744d2f08327257c96949246314328c312224d2b10d50c339411562cc18a44cb72ce2cca186715621ca093e13b43c9194146c43c9710d2bc48c868ab2821843489f2fc14a57a0625e294a708da82174aa92335c5741e8a114a5e88693f2b20c4b297d0ba1f4cc971112575152ec2ec8b94518a8e81ae5ea1a584a998510e2ac9c94d20e29c4f95d12e5544c87916e2446289d22a294599452541543699514d5bc5d8835141e8a106a0b49695d14645c534af09a4f44b8490968d2aa8891952ba514ac9714545042114e12a5741a9492820d245461142d68790da4e81683493a48834aea12a8e89f91329a5741697a5f412f2dc438cf11629c498bd28441d1d22e26ca09bd0c22fc5586d22a2e8999151f415e1743d89f22a4a9670be124be92d1764f452455a8a1e4488c317e1f46514911240c9595928212a9c88691d2823e97527a4b44895522ab282dd1522e5d4b295515e33c498892e22442c86529230c2e86d14629c4a8bf26425c5248a93a1564c85051f2461146109d27c44cbe9761f448c4c922282454a30ab22e8e8968ab57429cbf0da25a184bd314c70aa93d2662cc8991d256224498c311f27c524bf17a14a5385299e574bb12a8582a883a8a21a8e8a2a5a16e398352ba46c9e94913228c558af112134468b30fa1b4d3))
(br 142
(k 8 22 0xa5aaa4cc328c7282664be96115628627e4a97a144284868ba0ba8a8aaada12e31c4898a286528628bdaca5b4d294308a6244a86d14918e8a955072284a90630ba15e22e5993b14e468bf1564bc1ccaf14220c1e86d304638bf1965480a99e2f417a5485d0e2329410a79524bc5f87931a29c2a88d2944fd450a909517459cc717a28c6088d3143145088b94e5144accf12a1425483fa86152579a68d85f85285297a59c628c314e8d85eaa61241cc2fc53a365d86b9173045b8a342c694b28c714a454518bb2a60e6a292d47c2941ccc51261566986517348cd298912b26c2954b11a1424b957146146314bd12328a3129f8a32ce55cb18a29a60e4504c52aa548b9aa61565f4b3ada50c27a549492aa514176958d250453d3b2461161fc4f4aa9425249da860d29fa3614512a349a52da534254c50972f4255890c5194305150c55041cc498a12a4514c331d07)
(br 94
(k 9 33 0x50cc129a26c1884d9323120745195f11625a87896a7625c3f88d12d634ba8d28c745c1fcab28646ca912d1242bc3d12f2566f4ac8a931a2be9c9120af0e60c6308875945d98918d56498971044b2a2654d0989175345852d3045044353914d48c9593125a18d7510d2c2265510585652a250c459316348d08f28c20e9690318654c519512361cc4bd434ec16e918a88571461ec9d9532c2a688f3123044b91b614952da15245c5584caea28c50d1b4f4304638732a25044d89595f09250c818c713621e518ca12a4b80faa08d713643cb89522cc28a6211f2548195314646c54b0a21e96844cb72ec90aba0b79232a42a55325621e8d85487a1a45b8a7142b293302d9523092102b952584a30951250b01d8fa3d8670994bc518390965f45386390e15cce89317d2aca90691fc45d950c70d44b50308f1342885d0c725431c3d1411641880e6969495945d8921324b832ae25644698a2e21f4575410fe184639510921442c9231162ccac88d25e368608baa1a1a4305850c540c434c70951f44bd8912f6642ec65236176a08610da5b49693d15407d2464bca98cf18a2fc4d8872361483f93243c9084593d2242280d0ba6f4a900b2559530ba1148d952a090f276484de9a50725643113b1325183295334a2ac3b8730f4534a9976254288a121a1a4a5)
(br 82
(k 9 27 0x29a2b212a724ac4b9711994c412a3f8b7514a38b291b0b721a40c8d8ab51498a765041f5174ad0d1a54bcaf1161768785ba8a41c5382696621a5185154d4c43f88d13612f504c51312fccc93a122ba815e34891262254591326649c87f2ea26c509650f45543c97128a188a191b4f42eca299906593ac288a09d6644a87942c54ca28b893a2ccc48c34841964cda51765bc958a1a3629ac695330a1569099528a0994f4b3161236754ab9471736f4c691f2fc4c4959332a651ca289e97e41d75089a9a43c9591b2869c899aaa2ea32c51caf94b262a293311a54c4d90321646c5982f93b11a4bcbf05b1754ccc29531769e865917276958a350432c5993b12a1fca391b2062425fa4619e41ca388592e714d69a12ea654be91b12228c998bf14543c91917206484c51310b2a5e54ca797b11647c9983294f1665d943514c28ab13b484694af1975f42cd2314d40caa8bf0a2aca8d97505dd5517e4e92f37a694c684d99e235175c4a903290d05b90d4ed452624f45148592a66428a45ae225c11444c954bc2dcc311f29cbb22e48455)
(k 9 34 0x955746384a8c6a626949d93d2c652cae91327211a16aca5484902522e868210194a919e2444c91ac482ac992843045d0558c7595415340b72555d6f41e42a49955431c43c4bcc7194838a133229caa90d4b431c6d09509548c85aea0639521ec3b8a713e26c518af2542550b21a45d852fa1960fc2a51f27a4b444831c3995252ccf0ab1ac65d2b2ba16e9d89d9161b48d84397e2824b85b9071362acd314e12a59891186a28b88a214508712f24c22c5b07d45c859551960fa4d9524c84a8a20c4368b588d28c4b4b31862dc5d98a1821f4ba96518a505590574aa82fd0b514554cb126234990534995057104b932399520e61f4a88872ac28231cbe95121a1dd4509a25c389712dc1f559054865264791122444d8a114e1ae598504c7684518c11762bcc489527431c31caf25e34d1504cc9592325e50496886a8a234991154ec598952742e8972ca42c08a1b54134c508bb182348304d289d15535c9791f0c219483a9a40c8d8cf14e2fc55))))))
(br 133
(br 107
(k 8 27 0x2921844ba82514d32ca22c8f89f2aa534ae87b13632c5acbb16b2fc91891966708608b3474504668d21b23048d0e124c2ec5493a12a32c5994513d2d4ab13d2aa1a4b291d28e2344f9571b23346091754c45c2a96e152194cf0a916b2a64c4509372ca0e48792f16e24d3d2ba364262ae9a52364dcba89716a58448cd92543046ca3a049534ba9652ba2fc9e97d152a489b93122e40c5388f2ba51c4b8930fa5d4254c10ca3643688d2da4f4552f430c678b71565c4ba93d2fa274284b528a9084e8bd2ba2424994510f2ae2f4b31211c45549911a2248b94712217a48c9089312726d0314d2ba4c4b29552ae45c599452dcd5)
(br 105
(k 8 24 0x2a408d3154114e6197d095534989210394744752309191b314cf0c519eb5853ca994d13e8b92612a594595312825b4368ba22e9e8468995542846788d1542650f04792a5b8879172365a85253729657caa88f29e40c558ba96b4745d51f29a44c98921514a921e5649e9752665545a8a112a29c0ba9b83945c8988ea3e1454ac930ad16a81851cbf0bf45d1b12b48c4dc40d1f2261749e91e22e46cb30a112a2825aa4e13e558b591b23a49c9199e708a3847cb70e61fca492a15a59895ab20ba7085b8e22b24c88912216e1744495912c254a48ad1122648b04b5ac23a5992148c2cccb14514e4acb50a71562444c8b523648caa9811964749994b12e52468c7724c2d4a289340cd5)
(k 9 44 0x564b54dc8b9572ca24c2fd1f0bd4c4a389ba462aa6c97d0d55843146a9561469085ac5297ea282fd3d24e5b45e8691c214a8f88d1aa978a08a53342954d0a329c4cc47a1e0fc499132561844b8b318a154988878a6a2e4c4be9992e24e92324226c288690b3364ae96e18c368bfa3e1525f88714e12e4f82d54121e3f82cca549c2d48b94d27a574a486d0feac85a93d28a27c909862fa2fa9e95d28a47d03029cab24252a3627e5148da3a15651812687a362fc438a716e2ac1e87f0a214a448a10a709721e13c289872be2251717e4fcb58b72d4248610aa1a4bd05494a47c9092721e2fc2268b8ca5c45a9030da27cae9551866685485f94a514438c316629c294cd156708919210e61846287b18655c9892709d45c498ab23e2dc5e91d29a29cae9aa6588b94d14e54c9b8551662dcc288d23a60818a5ea9256490891a7e2d45292b11f514514b70a516e4c4d509194e818b78b75045848da3a14a4844f97e30ca983ba6e2ac459761171942645e8ba29a6c82a54526e8e88d1412369182e8da152ba89711d28c2a4cd16626e152a288da4229c4dc8b15a28a6c8909862368b85d9062b64dcb31651451942d0631669e8459373342ec6c8ad1061665e92112e53c3649b22647c27e5d99629c338c31cc5042f53d29a518598cd0d925c45854b3254c518bb2ac45c9f8cb1634f4908a298649c2f4a31064794a14a5155905983497a23c32d212943887d189284116c299a29c1c49711a664488ad94608b2f49092b24e6644b8915d4294e10da5c4ac8aa0bf106458b311a2b44d86919628a3f8a10a92ec4b85497a1242f44591e17a08a2353f26e25c2488f3643657524e28cb7070a564c4909272361b4be8bb11a28c6697517aae8449490f2514489210cb2ca529aa1492825f4a93422cc8b86d2424c4ba8a0ad62f44855d0a22dc6a8e12b21a44896d11d234c533c25e8b8528ab47c5989b25635495)))
(br 129
(br 112
(br 107
(k 7 24 0x26e61a8e5ac9906d3543e8619225a8610d222454845c61a3628c6a85b13656c2496731c5088d0951aa2d4bd08b96a4e82e89b29c1062845188714127d6b14e3d8af85d26628c5399616a30c4d8a923628c30d0d11a32c9f8bd48c152918c353431c91966152284328af0a92f4274d528a2cc930791521f4308910d2534454930b5354a28a117a594bb)
(br 105
(k 7 24 0x11726c9911e25d4705f15e618690af234186a39421ec4f82e9120af51cad04f98e45cc182d54146c3fad62cc5aca395626eac8bb14e27252486a3e4b42a48a8a594e334554b50a732c468b31762b5230918a0a0e0e68b96a16c5586194e2465685393e25c21c9592d21a578b199a2ecbc92606691e918b32864f54d11722a246aa8b515624cbd96528a53d3b)
(k 9 25 0x23e29c8d8539126687b013cb51b46286114e838a38f22d63985a8c50feac86710725c41c2e93b24422e5a91612e27c968a723e49818d2f2ec4dd1522e2589baaa4b42550d08ba8ebe94b1072962ec968a3ace47883ad62b222447b4a08b8969b92b2d6ad8b5897a6e5051f08b8965989caf222a4386aa9a29c47c9309928e24c9b94d4ecaf0b30bb47c23cb548c48cae92b24e2bc8a97f21a15eac89725a126538a08961fcb59462b25ac5a8228bb16659451cab20e21ad682d9aa2584d9a911e2849715f6441146289511212a6aad221a5e866b0e047a2a508b50a959c668bd12a28a628d5174875f4a910e899561545e86912d1f44bca78c60d6174570830d22a49d04b04b5ac6196912a4f8265471564486a94623e5945a97613e2ac978f60cd30c2c844956ac8ac966a08ae8ada8a4ac3d9a12fa49ca98a3a7a5548a92d4dc5ac838a116626c9e95526e5f42ed5912f44d4d14d04fad69591311f4b45995720e5549e9262fa2ba504a4ab65ac1ec61a662d69789323e53c5744e5071668d88d85b2ba5044cc932fa4da2e1aa2be9b9892ae26ea089ba1a2cc538a6a9e31e505270d55b49985da5e14d58c9c95747c2551b25614e53cc48b31364bc958a329a51d2d0aca726289b97530a29e9697d1aa6551548cc714a0ab0a15ac629232aa354354bb0aa8964f84497a25eb298e0c712c9390d2365546a95e25e1740a9832ee5548983925c24e8f94a18eab82952f2465549ea9a0af27c969152aa534ab9450ba48d3f0ab24e29449cac8912ca6294e04b454aa8668c517a294335555648d9232ba8b88689f25a52caa94d28a5045e8a707248cc30328c545c9e96d2ca434a5915156514a692b14148d7d14128ccb)))
(br 106
(k 9 26 0xc50cb2fc4f94d28e27426cc70638b8abe245452821268694d5f464d1f0c52bc68c838a298ab388a91a2ce3145f88d15f4344394a09331d430a549c454489490da2f49090724ea886289b167434a18a50be27c8f85d97e2342252701ea1a2d4248792bc265511514543902be6187b1dc4f932254598c509934c34caf8a347c27c5f97616a49c5d8a513a2349b8ad25e34c630b517e32cab0b52f428c4e8cb14a2b49784f986a68998c313e1b4ba96d11a2b4528c517a24457cb541c12735cb517a184528ad13a5345d8b322a4e4468c52564bc558d35f41a6a096d15628e4dcafa1a28c504aaa362be4352114924259d33256155524196a498915aafa4e1125e85349b24e34d3915709934c4da2a1565544c98a63a4626e09929a69a0e2749593f196458a885198a59c698b510e55cc485795d49c4e94329e4fca3a7629a2be26ca1921276264488a49212b4699132862f4c727e4ec31cc512259c6babaa386384a986aa85696613724227d472d409b49cc72744ecbf1a109b12a5b49f84d5045344e93f1ae2fcb68a68d2a48a0aca2345e8c524291824e638d348cae94332c3141294116a2664e94a16a2945d1a1186614b49613263144dd71136292658348925746993b31e6241a57d45517)
(k 9 32 0x9b15557c1fca51326242d6a68cd2f6a0852afa08f25e35c6591f28e6254d2366656514e2fc4cc9789b25617aa088f94a8689089b2d45045049949c2aa4d9654b42f56d05faaa2acb290d14e0da969a62426285f92f4545f44f44d85e85591e4a89114234c594990951742f44aa4611a2a86094155444d7d09099a36448999294c30a0aaa9396d0a150c548a493920e618af0ee20c398592ce07330cbf29e1869b8b2a92142548714f45ad430c32ac4dcd314e2964f9312425a85e8b52cc1b2334608a914e2cc952365b4be93d0991666949f8a732a284b28630f2244b5099554d70a704cacabe94d2da13d26d5913d18c9188daaa1c4a18551a6574cb04dd592664bc8d9865945796d2c231c9083e86d1162a4388791822d4b685d11a34d3931423ea4a2a2751708a88ba82194958690aa1c4668a52424c4979650c7534504d30f22b4608a697a2aaae846ada22a4bcc530d710a48d3156574c49132565c49892127246c9688b86995e41d4113d2f4a895f22a17e86986534a793f25e9d945)))
(br 131
(br 103
(k 8 24 0x1155245d8b189191d5049e92714d28a9b93925a2466286a94544ca911e314c78d515a244b996b2ce55cb284b25a23649939454c7113294474a48d51c24bd4b0bd1c23553b0c71454bca4897a7a15a8d97525a48c5e84f85514931c368ad08b19449c912ea122264d511215a469990b20b22ac6a94a1861aa5d9652362844697a14a514a08bd3145842954113b514a488d22a624a94752b1471aaae80d32b4579473545b4775249c8c528223616e6695b296504458ad4f430c9f0832f427a55952122529230a50af4dd4d0a116e624b69b24bc15e70a7618a2bd1345c236354a48af18e4b44ad4514534c548a30a230cb496d1616249188d474ae94d22631521)
(br 82
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 107
(k 7 18 0x4751d46c6397a918a9093a469788dafa16aaa8b3a66266a685a8aa2dc30c4589995689815663a3a4fc549552ec8a9451170be9652f45aa461748f89196e2ba89891aae23644caf057a36a38a184da6630ca888d2a6574a591524cd509928c454998469862464c9a61521a62466191b27a1868e91512349c8985090f2ce9798e12aa38548c717a34a5785a98624c8992f45c30cb70d557445c55a7e27ce1)
(k 9 28 0xaf1a51d1410af0ad22c254b70af28a5586d0fe8ea561aaa68918a6a42b395d0468579c257cc31b21565394129e15e4c84a91d282554b70ce88a92a7096a26e0e626e8a96e3f82f98a15e1864a92b2922d48a9650ba48cd51822fd170d523c23a48ce13122842e8650bf28248d2b11a2bc3851529a484968c52a412a15e5a95d05aa097d27a122ac91b14615a3289c94123c3f90f15e47c9518a4fc45d210c34cc24d1b0da5b49e92d24e2a426c26cc32d44b4a309b2ecbd09b0d22a91528a13622a6184992a5b457c5ea4e34ca098504d5d42a87f0631a45482ed2b12134c47cc327a5b854c91986aa85e8919762a4c50c313d5946291546c47d454741760923345598623c9512d2dcbe8c50c345c475a52da17a9e861a2a4fc30d3316a51450c9692716a4549f91726643c548c52644b5134bc4ac34895a3e574aa94d22e0d2698acaae1a630caf08b95d5ad1b12f2c625ea296d2ca15c3d95d2aa18ca691b1dc5244bd452824988b94128a555330b725e515130c511b0c32ec49a9255cb78a691b2f455c7314d44c2f5172563026984cd4d2ac50caba3e292b2a466a84742dd630996942d84d0ae2752b31e29e504a49392e64cd5304b26611e5ba5e15615e8e88f46c2a68e92f18c514175491ec504bd04b27c5244752b23e554879332724988d96325eb389b8d35344bc1b5155644cd3f061a36ae85e89329a89858d2b2a655ca78bd8f626e8d85556322cad8b19364bc9f89ba6615530da50c35041ec6196363c2dc5eab22742851345c2a68e88e96e5182a8ad9862f4c285e9aa1a65a861ae65b44bca0a262665589c98a23ac48a4a364ad23384c7)))))
(br 107
(k 9 40 0x4b4871aa2f4909311b25944a9769186a86a9562ecc70d65ec6188329a614b895d0b52f44a95b0b625a8697d0ab5ac4b85b94627c2ba5ea8e55ce10e11aa3d85da428985591610e2f49b1231573844b88b27a26ca28c1266244548952cc2dc2e630d2f44c17a6a8a71422a4b888722a27c6194948c15543cb74cc384ab32c0bb21d231aa1ac4d94d11651448ccb12c1aa70828a1e4bc57897a8a0553128785127a61cb192d28a2ac709761c2a78639534cc3851524c2d4658c3113354a88bf10f5141528996e1b25e95d0cb5249e93224628e0ba639392464b45a85ba7e708caa2a5144c50f24e50ca495d2428f81863850d27e9192f52c21e52486a466983848a9312ba4fd131133548d02e91504b43ce116648491a360bb22625c4f879236544538912822bc708c3156b28b70b7514a4921113354a388b146154508d919a6791d0b70b55f455824e9e96514330cb516624cae89505d44c44cb72665e93104d8c35945f8d319a2dc3689d1664cc8d0c316e49c9fa4616eb888da420952dd550cb0d6174a3985142124998b316e17a55844cc130c254549a61866c85599a2754d054a8e46c5984a9865551d08f11f2dc1dcbd0956143087d0f25d44584a98e2d46c94110d3344889d0ca2a82cc6392a16e2544f8b306b1dcb511e16a6185497a2664e82a4d31942349989313a2dc2551d166574979361522849ca4628211649a26152659c209195252c9990d236574468bf0cb30c8f9c216e48d7126252455a2a24622a8d9132a630c6c8551232845b99e16a1661dc264a713691861a8e33c4386593e16a1c8918b62464a8bf11a27228eae91d29a2543088d21e32cbd0cb47c51c6595e15e13a6395617a2bc448919962344a89159c458898cb0b5274b70bd0bd26c5d35517)
(k 9 32 0x2826189d90d15e6a8a92561aa679150a5a2e4c867a5a5145546aaba05689945c2548d276a68918af1662a4678cb2b23654118a22e5a92d22a514ab1171173549595d49c5342dd5d276544117534d54c45091528aa381529ba2a594ac93310e2cc9c8c70955044b8a7aaa1969388f8cb45ca3831d235342dc2dd17574e109393b13b574658b5354b686aa1a4b4a2a421172d41ec255212a64e4478a94ec958a6a1a544ac94925a51455445cb51aa5948d91323e4ac4ad452a248c86866a9a10d4ec8d8d50d66244d8ad28e45c5d13b2464c8919454b4e127a0af2cc9e8c115515e5b91a0d2264b898a15e2b43691b2922344c87b28a54ca39592f617b32c4da1a1b57314e59c54d3724227c6385e8439369584354d13b5149886d18e28a4c92d0a538513053a1a2a88d0bb21a46c958bf14e264d510d132514a596d27a1248d8c70b7354a492d2cc2cc4d8c7113634ab93b25a1b4ac85519a3646aac69788690615216e5d91629a518a298a14d5946a8911461b42a9272da2769c92b2624b431cc51b2918a68d50c75946685518a234d3093a1a095a766a9a646c46d3d0d3154a48c51c28b99e08ba5615c9995521a2aa91855055152a688d10d14d48c65384514d52624f417ead93b4b428e45ce116a18e6a93e1aa908c515f15921a328a6855354ae86d25a1aa698c514d5142b4508cd0af2946a93910e45c629c2146514668c51aa284c733c4e9268791d))))))
(br 112
(br 113
(br 131
(k 9 30 0x24e9e94d28e15c9b86327244c33d4f0b524ca29530578ab14681a32554ae88199224e9f8ac9aa1aa4fccb0cd22a4f8ac85aa8a4f4a691b4cc1a2aa95d29a464a293d2dc254c30af16e51c9f854a9627e2e8a9a262a649846ca94ec49c8b10e1522365184f52733c5a88f05d3546994714f4dc33cc740d410454b294546d3b156334619b643c2a40f45b93b27a1e42a5450fe22c51497142196538a3294b28284c7152ae86d19a27e36cab18627e1d4af05295e3285791a2824fc3d9471866645593b28a344b515d2b4344d54a40c3334ba8d313a5086d0a12a4498cb19e5444a4679a22ae8c851d552bc54cb511a12636ca994b10ea08b3a760af31c334c32b21fc658ad0ca36c5594b0952d46794f5242d4688a95b4524638a9a1e30c5b8aa88a4eca78cf574534d548c2925a8951965bc3353f0cf49c4f47f13b354649992524dc918c316e29e49c9f8db26e27e50c9b96e4a449d230db664c70b527e324658c328a664638870c72544fd290b53549f0cf0fe2aca293f13e15e33d4b18e33421cad11223449cc319215e2d4b70cd27e658498c919e31c3f88740cba8db3451d0a713d32c4888b0953442b46499a1524385b91e3542de5a9865642a4db137129474cf14309d1a426e3fa0627ed78818db6741fc6b2de14e4f88195d23a4a4998fa272c58b591b15215c6d94230c1e48985089e2546d96e1552a49984b94e6589b91b20656ccf12935e272aa9c312e5248f31c1428985ad034f4a48a792616eac8cb19a21ca193334c31c4a95529e2ae5a93348d17)
(br 139
(br 101
(k 8 33 0x1612c22288594a524c28a08d35d42a49b1062e8d115b1f43281a515624695390da24c3248b0c927c1a46995d29c2a4a107b126488870aa28a0ba9e85297e62432852a7221c488d593e5d85089208694a5f889334124a293a1a606632467927292194c291925c4fc878e617e4589b08f2742a49f0db29c4391d1424c84f88f272176538d30be33d0305d30c0ba548d319a56827ccd1d44fc4fca187d36c4f46d91e0aa1984c87513a8984c88227e35894a1609d23c8711327e6884c94206a4f44f04793a2485b85ba264f82499a1520b648ca293363c4991d14e11e8584790e2e8548a51652aa9f89f4e42ba4e4999272b65489f2d20f2aca1e0ba4e49984ba7e23c418c4a1e5d85487913f23c668891222d6858998d61548e97e6384cc2790f2ec1065290b11e2dc4597e2b4d5)
(k 9 32 0x29ca904f4c72a4d592b24e5ec6d9330a922c8785497e2f63b8a29850bf4542a87512a284911864ec31c4d87713e4ec0962949926e8189524643c538ab97e27a2689f8ad2324996a0bf27654aba27668a721865d86493a1924b8998ab89f2f616c272419232848e89e8d21424757511d226cd895a6e14250d9d0bd89f55d6131e1572857331c31c7b12b2745f83f8ee0834ad271274ec1ec5f8b525c2a44e863aca30c688bf2824749d9b62ca13e9d9765b85b84e4b7029c7f4e49921e4742549f2844688792627624cb597e16e268598a297e2845d8d20679425b88b2922cc5f8bb11a2d98f21615216e5090e16e4dc91a260d62b467a066984e4752665c49491d2fa1749d8a134a6545a8a53349933ca92464dc4186796626c3a85499a18c278b38fe17e2b81dcbf12e6985684f1a6818a28931a415a5491a166338859a219a648509860d32fc8713a14230c3c8871a617c818890fa1a65998e07f2649d90313d19c278d10c62444e8cd12e17e438771a64a82a5670fa50c8689d136324639290ce8784982d461b5e58c9b8c717e6799d0a94342fca517314a599430cd43c08eb58cd09e2b443903142274688c359c2945051548c7b0a520631c618a10ce4fc649760952a49d90d2863342685492632468875186132528bb206284db04a9030972cc5d89318b2fd3d2da574a193f27212e63831d1548c5049da1a12e31c5fa8a145312be9392841869d9471262956913f246878b29814a48f07d16a276c786915d1266989e98e2ce9b88e9920e65285a87f25c24c8713a1654f45151d2ce434ae87b192274a11651522743d91d0ee6d84cd3b2ec23c639865ba3622615a1224a86d21e1fc4589709a23c2d97e21c2ed0314928a5c48a8b309a1f4a18d12d42fc8a8a716e26c2689f216345570bb274d5))
(br 135
(k 8 30 0x9fa4630ca389915b1dc368954e4b69512e24dca192704aaaaa48b51295748c8a3a8a246468919272c64cca19451924fd2d0b2996274a495d16a3244a94728a234439a214d5a49f14525a51cb09372926785295528c18e16a4c9454e45daa62ba4a4a295a0a515a94a560953445152b35432436ca4971246312958a2a521943a9961965682fd3712632c8c9512da59494a3609931ca48db2b252c8ca9a30c26e8d96a49c4acd542c16746d231b62aaa485299e54cb29272a24b4a18a39465150d)
(br 147
(k 9 35 0x6785face53ccb116234618a715656ca58b51662549b9510954ec688d50b71769f89d9421aaa486a95a919650d554c3554710d1668e8659465fc294698329552a4348a116a16a458950772cd0b0b50a50ea5046a99654ca3a061aa21aa4895232246a08872522525286b12e246a388699e18e434b70cb4b4b28a327a0f22fc5a9791665f45b8830d625c6688911a2851d0d52b4bf95e16e16e32c5993f25a1965f8cf0a52b44b4d11aa91867868a46c184aa7610e1e46a8cd15a344af1535945554925625a818554a48ad196354c68d12de684bea46292ba92b15628ca99292ca33d770b5206a393d4e410e53c9f8cd1a22b432ca90f6196a5865a1a1424a8d52929186395b256a3859ca4a469d93d0af28c4b97f50c4f46188711d2b42baa38bb1664fc8f099434658ae97e24646821caf3545048695d45421a918f61aa948a385791e25c9e85d20628c3da76206648598c91412d45093b10d4546a89d9962964f4af25267842c870c930c658a31aa1ec9c93b0a5a8e34c638872e625c858bf33c5d9295944fca38a0a562e66889b94255c5749fa462525989fa761aa8696e2824aca395b33a35450881a1659c68865a524649c9232951b)
(br 103
(k 9 28 0x35e2dcae94127648c949590b328ca99671674e496842cc744c226638d15342d446caf3545246a93e0a548c6a90327a2d49686a92b4744e54511d23223ca496d2ca44c4750d31616a9c97508f21aa086891d4f45752946d4719615d29a918454a295256c959371361dc898a146c2828a95e1b681846c99192294ae8cb29a8c881a5a1b640c4f9532b2264c592e4f416a8d9792ca15aa295d4a42fc59a3a2524acb388b2464745154d14e4b481a1631644ca491d2521248195929a8688d88d9b62bca49452524ac3c91d27a42cc71032164a48992323a574a690d3540a52d41b647aae8d97b2d266a7e13927616a94a2635435523113594bc94511343440d7f12921ac5851881a568e86d9235d448c5b93b2564f4668971464e5570c72269b86aa1612959c4398b27648c5589191629a4549c8ad25262cb28a327a57881af21524b82ca3a1523e8b732c8e96a51c1d9492ea4a4a58631162244d89491331c95885a6e32c1d4c924636c1645087d2565288709e96a5689585ba7a52cd312343414a548c90ea2b4cd0a110e2dc284991123545695e1b6294a28d315a2d4bf46d4f)
(k 9 29 0xa082b88d8cb4ac4594921a53c19cdb0a925a32c6996e5f857a52236b294d15754c4cc970b718636cba94d4748d88d11e548bb14220c4e89315630c668d31a216636c9995e5342dccb2569d815d3f2aa4b44592b11e858ab8af1422464745588f12655cad2920ee6592912e54c2a50b29abb827e36ca913f4ac9697e11eab87d142434aa94d1a2a388d8a10ee3d89fa8614a514998a3aee4dc36ca38a393944c9e88da6e2ca958a3a921b696a8225244cc312b1364e46da7e29aa38c489e2ecb71861764e47f09527e27e6d8cd46c4fd8f1395244dc4b1391476545d95d35616e619492b663c12a5053f46c8f09311526e5dc6188719a59cbe9752929caa6141153294db2269686251b2fc1dc5344c8d265829ad5a825d4a490d25a5742b94328ea7a4626e48c3989730613c46cc32a65fc958db28e25ab78bf19a8e85251b1ec11b4fd230f61b64f4a1aae29aa396f22659432d1d0cb4a49592d42cc70872525548a9712325949d88f02fd1b2a64b49991531d410fe2ac20cdb0f623432d0b28c28e94865a322343b8a310b4b456885a565244cd3b23a2bca193e0951565995516e1232cd4912223cae89d12b34c2e97529653c5d4d113e27e8988e946226a984ca1a21c4b8a48b542c434534aaa6ea38cb3545542ae4e5232ca4ec9496932a15c469372a69f8871572dc4fd330c767448d4f0cb4743d947123354bf865aea28c5694e1b6236a79150f654c9693329a55cbf98f19647503))))))
(br 129
(br 101
(br 145
(k 8 25 0x66a0e4ac968bb29a524968ad31a4cc9c8a96ac1dca71425452f12f56431c968570838bb08f21dab2a29798d26619c4b29659c22ad592b1661568f9491753144bcd513322ab3899a96176968a695b2b2544a094b43452d552bc36ca592d35c2cd5705da9e5345395d17a154ab8ab82252f5d42f9492ba63852a0e29e5755518a15e6182952f23c29697a1a0a26a8838872ac859462ba2bad58d52668b88b8d729647c36c6119a55d3f09798e342a48b3afa19731d4114125e838aea3614a558a09aa156998518f219a8b8555395644b48ea1a3629f8319ae9388e8b392f0f26a89c98a14e8a92d21a15e6d828d272ac294b09520ea1468d90d18a534288a534641d5706914a5d99e24e3343b8438f252cd3)
(br 133
(k 8 22 0x49cbb0bb28a3148f92f14a8b897952236668d511f07926449cd513d13d1d52f08210e57c5e8a92bab5826497a7ac78a1043a7abe84643c94a2745095913e358b099a13a314a188914e2ac5e8920cd4bcad9552325f499a9a3169e96114e4cd2723e14a97949087514345590a126449cab11d3544acc50ab3345d31c514c909e84ba5e534a18ab31ca30650b323c558a2a3628c3a828c4b9766a8c533c10e2a46a89f23eb58548ba6b84785492d17a4748f9190ee638b099233c4bca310630cdb)
(br 139
(k 8 27 0x35a7a50c9985393e2cccd94123a23ec48258a54bc12c5e89263967093a72142978972664fcce95b28622cb397613e5680b331c9114e25ca2889042ac89906522a548ad58429431c5287d4e44489906298e249671522b41508fab26984384194a6a94b09e94a8985144bd3d63c9f8cf10e5845153323a2b4618679aa27a13d7d0e634c5d09793d10652a3615a2949f9331162a45389f0ba668528d12e255ca48c523247c5654514e2ec264a91aa46c1aaa29154bc2654b09944c668ad2ba4e88d854a8a64827463a7a524ba9392aa35cae94517a3144588314518a4784e897a7a538c7a3216c4bd1d19a15e4bcc30af21c2bccf04932431ccf98947cdb)
(k 9 25 0x21c4b81acaf41cb3843a8a55caa8aaa4e23644c939aa15e59c4b1a619e59c33d2728c14a28cab31c4ccaf94b29e4aca19672aa9e86389d27e5548a99a1926b89684e95e3564ccc712e35c3b93d146334db0529452ac478938db41c6b8ba0af1aa23ccf0ba2745e8c71d427a4b51514d3545685d19a4345e94530ca194127a584285992ae258bd2920ea938b0a5a272a6815e4e8965345ea1a13d2745099a22a2ec438ba21a53856a8a46c12ca28a69422246296504b26421cd514e2f42e8ac8a128a44c2e9566384e5992d25444f5a716b5d422a41d6b2261d4b395713e25d8b0d547c6291b16543459c2e9515144f4a711f5342bd4b63c2bc638cd13e49c5695213d23e33c968a72acb894518e28a46c8709eb4e2ac5497a25acc825d1f24e3d84c9653122cea2a1a20e4e4c506698e4f8b38a6a1a6a94a12d14e8694b29e4aca894d22621a8f86794d46c435270ab14e5485cd6715621c4e89b514455073240d62bca514f47c9c9572a228c294cf29214a4f88f8ea30c31c534af19227c7704798e47d2d0c70ea2bc8f89d11c2f45510d18e53833d1341c2926398a10719ea091f2b252c6292d2a208a579432c6324264ce96d2744b4a1a1a8a88f91b08d98e4f4a894920e4fc6884913617c618ab13e4ba8a6da5e07f0fa1a4458831155f4cf14e27c5d8c52aa30c3a8978c35ac46ca290e10e25eb595e34c174628a70ea2248d99a12f19a2844bc5517ab591b12e63850d2f1ae2844f88a8bd544a491f2825545553311f4b4628558c91425348d85510e3444f8c311625c328c55142a53f14d434db04185d0c72ad6b3551d))))
(br 107
(k 9 37 0x14f05a854a6ea0a925a96951cae98513a5ac5d86716623412a2e8f63125793f14628e67a7a54c2552314132451c5051702356152cb38a8a6e27eae851a321e523454524c52da282192258bb15e464a8aca15252c5d96717a5943c93f0572550d061a8e50545054a8242c598bb15e33c9e96553423c4553f36c534baa3e8d9330a91435945a8a118a072bb88b98622e4a891869986a38be8cf296594a392731e36c9faa61522ec5ea8228aae8b30a295233c30c174998c310eb588b8ae08a9389523e19e26e9e94951c968aaa46194b514111a54c6192336c2465a98a4c82a44f8af1868a8b51662362d4cf12a3149e94611f264a38c31762f451d1b19e4f48ca9a9c82d42d4cf17642c91854a825446184d8b52f4628b0a8a5e45993f1273244f43da9a27ea1a3657c4f91f26629e96a3a2662f46395d29a4fc255270a90af25428cb518629a5e88ea8e146aea4616aa285a8c317a46c628cf09389d30d5d22a27c579452864fc49d1923c33c6393f11e274619332729e89e93310e17a28e8da9618e8f899ad618e0f65e96719e27c628c34744ccc90ba92a2a5230c71366da2e838598a0a0e1b68d8a994633c46c8c9332a64dc62a8e28e93849aba2722ba4fd2713a534499334f447d0d1394b4afa260418f62cca595d48c3189713e54c28ccf1121472544e87924645caf91f30c2463c9712aa524b509326e43833cb342c4744a8ba1665e8a793f22e314bb05d126464a689d44cd5)
(br 109
(k 9 28 0x50c8e8af29a5f49da8e1dc31d2321a55c398ab0a18a9a466387328a44c998a29860a198e53d392a662862a764344e90b1924c847cc719e1cca692322654c2b89721a2748591d1ec9f8a3813647caf12258d472ee3244c8c31768698b2a655c4b9132a48f8731862ac5d89732a12a2951306b22444d731361862bc4e89512e3a82950d23e0e82a4a51762ad3d12328c8e82a51345447c578a5144c70a798e54451897292474c5055cb494f4f46197313ac59a733252c9c8c52ce5248e91f45c2ac288638d652cb98c303aa28246a79151692c257a5a5644555112d5244553921622a62459cd12e68f863a8a11e2ac6b1692e68b8b39431768e94e2d21566785395e3148ea7622a44c2645d86b0e619c3d8a50c35351f15e29e5189723a4fa5e18e48c48ccf09908f31244c9c9491a228ca58ab99ea6862ac20baa1aa68af25c31c31d1f29e5b451a8229ea8852d4f514226639490be59c358af4f52f0af4fc33d0b14720c25ca2a2e1464f54323a18a1068b91328a9da3611923c11e254af93f2f51b22e4742a51511512e6291f0a1152294cf08c9562a4d10c526c4f8294c5334aa8918bd23247c8e891192334a70c514d2944589127a47c4388f1cc2ac6515529a4e8919390ca4543994923244cb985b22e5fc8e95f23e12e9798617a27a479a65145141ed1d28225ea188e91b28c4bd390c92644bcc512f294ae95529a29e30c5394147c2a5130a74642a4c18c514e4bc5e91d48c5044552f19a4f4ab31d07)
(br 105
(k 9 27 0x16b29a18e16aac94b29a47c47c9311f15a534509272ba524688bd51c33c7927a28e1666389f10e44c9386399e18e2ea2e9c90b08f98e1e42f8b32d652ccf8cf25653c66a4625c51c216a396b28626c8e98e4ec26d17166047a8224e9c94731d2314711e2bc9704ca6ec18ad94733450c5996b11e5689b94752c24ea7847a7a0542586b2e628e9590d22e6785a8678ba8984d9430f645c9314726e6843c9432a61ecb39272964ad1f46c132638961dc9d84d0ae144b30aa22e5a84ca4e0f20f25788b1641e4690c71861ec258c216a3e85991a12a4883097a22418cab17612645c870ba16647c9586902a244474931862ec4b8ab11a2242e99e22e5682654135a5c4ae90d1662f45694d05d45d1335422e50c5d8ab2b45986249948c8588719a564a70b511d0972f47f0b529c23a5e95a23c548ab17d30c2d44994d18e50c478be12a1269e9770aaa2e9c95e1422968b99e10e50445caf59c18e8e853b1e674a19671aa95815e509172aa23d3d5ac2969b92b56412aa091712b51ca9a3e28256433c5d2aa9388b95919e6681864a8bd5d45a8548c496a544a395d554b68a08a6abe51d6708d52c26eae99a47c2b4cf1414744e52b48d07)
(br 103
(br 131
(k 8 28 0x9d9854ed3d2566545594117d2b42d56d25e15aba8d68934744f55928e1a52d45791f1565e5491396644e45a9493440d124ccca2a52412647a7a0544547d112234ac8cd59424c454ab0a3a2a58d4b149334a908d2824bca508a94622c498a516c2d5230a895648c9385515a5845294132414a578d15341264389f11a1e44188b3161748987d14a224478ab35411d59cba8ab14a09e9c91f11d62cbc94125e5a95951416a234489474e44bd5128a62866844d392566289da2a5346a94522eae8a49451195348e854a8220c6688e8959262942254112f23caea7a0934542a53d44c20cada2e324c7)
(k 9 27 0x11f09fa5a47ca296a13b4b4a32b20a55052708f2ec958a991548c24e518735745788f87b22e21cad8a0a566388c9534f42b49d9230a61ec4188f0c72ccb090b23a4f54d0cd1948688e8aca1a4f45a90b296264750ba23443889115244668af2be2d4a59535ac174ad0c72ec3146509598ea38508c516662c2d4c70ad1ec5d50d14e224ab29a1325642b4ab51428c55aca28a434689693124e4da9792a218e2cd4d1452b43453d10d2eca514f14d08761d5912e174969a314e17691861a961665288f9272ac4353b0ab29ea388f88a9763585a8cc98628c5990d18a31c5da264788f9130992c2598ad2563148e85690d5145d9929788f94f1122846285d14a2b4ad95719a5242d54524e19a9590d1412d624c9f93914254cb2a7a2ae3354d0c90c9514a68a50a54f44f48f2da524258a697921aa38af92b30c55c548ad11230c668c706b2ec4785147c1325288f17617d4f0bb14632452cb36242ac535732263da5e14752cc397329a1ecba864a5e53c4ba3a1662b68e85f28e4346285a8a21dc5294d48c68cc48cd0d68b8568c31762bc44c9c96a52444cc52ee45c939454ed1b03c897946146468ad1762acb311225e244c70af52c4b825a2e20c49828a3c90d11a2b48f18a2bc3b84153c30c5aa8e25659ca988329a56c8c90b24e4748708e88b18ea797915625c868ba0ab1321752f0bb2b40749707927c3d94b1066242ecac90e12b312439268f88c85aa8261c3482d54724c2829c98e282868571a321c4e45d24e45d130979a20f286868a721a2ba8ad18a28a2ed1907916a244af294d5))
(br 99
(br 106
(k 9 24 0x12311e27cbf84da9e14a2bc5dc2ad4728c43821caf2feac89393e9b84e455b7e2ecbf9272b646d1f2862d628c3ca5614502f9594dd7528e56c938496fc4cd7d1468589397d64453452955232174a184f22a5f4a284941c2cd1711711546cb5961153564b6849a325949392b12728646c8a95529eae85557d294a6a2611e5044359529241c859754bc2cc978950ba1e412abaaaa534a2a3a57cac87d2ad4710e28e8da6e56c8e8a0a864ac938b312323cbf84791925656d0b0b347c4dc8f93e12b49d9105292a2ac8ea0e23a8b85553715e2824390b21a072a195f13749c5991720e47c490ab25618a1d49b16624699868a162568f8a78492ec51c9f20e9789c886a822822e88f24e47c2eca50c3554ae91922e89b260b348c246598bb15e2aa25ab250ca091d10b28ca7859875132978528c31744bc478c61760a2978af22a574938c30ba554af91d21c2be91b1225616a85a8e23a47c8312f41c4e4998439662ba958a30bd41c9314d44d67)
(br 131
(k 8 22 0x14a4a95644c6184b0ab18651a8233457c3347f0a547c5d13d050a725d559352334a496324e294a6852a8a32457d1d0a359d2f11d2723349992b27a2bc8307f29e2828f89f156498ad8a329e57428cac85b23ea984a94165428c3b0a9a9ab39ab03d8f29382bcc34cc0ae5189607b5056b0af0c528d1b0a1146558aeada4bc2929999a11f5051d12f4ad232f630cc195b1595a4b19150c6574294cd226325370c34cc4f51b1061424991d15f5ac4cd1f0790af5d49ca4613613629d594bd17)
(br 141
(k 9 28 0x156274508950a39863a8c514117c2d4c488323c23c5588749c6244188921621c5597a04da8e8a89d12a314ad90b166018979920ae1154e4479432d23254727a57851d4d1761748590d18a514a5036b128b8a18a5072af83189b2263f8c48a547c26c29e628af1425585190e5fc284579861364bd0b09b57c4bcb312323c3244bcab0ab20c8aa3e25e30c418979668b93213726cc193d2fe4acb38bfa1611e8b95f23e14626c629a322e47c2d4c31921a328ca1156978a699a2585191316650c0188b9325348591d11d4f4a291f1474ac9313d1465dcb287f2a61469784706615c418a09264749396b2264ac8f8bb1660fa558c91ac2ac59cb3246d19812fe58ca495718623c534b39612924355f1456f45fd5d0994553712f2469c852aa6246ad897a9e29a274578b52725045114d28a5057d097a6e2bca30b98c930a5b4b09232325f44195b136a6b1217347c5990b246b589c94149c23c9b9832ca20ca99274f447d430ab47431e2e857a462951712324c7b)
(k 9 33 0x14712e48c8991f11d26c899672860ec3d84a98a15c918972d43088913a47c990919325384c8b6534264a909b09191e44c344512865cc43a5e59821c9b21647c5385b2f46245cca3897147624990a227ca514720c4bca38a54ac50cd58972163584d8c328ead89e94521a534b298f22a314bb0959134bca990b0fa47c258978924749197d27a284c095625627c4f47b2b612c47c5d2ba55ca78358bb29e1765991e11f2650b089474265170b31322eca295d2e65848995b25653c55872176a184f90615617c299570d650c4195b216a388fa9ab585289d26e29c8992b23a584a28793244aca08a3aa653c5792612d07b0c64d88717655c2ed3d2d625a52852a4e246a684d8bb44c275491670f64a89ea560ee4b4898a12ac264c54bcaa89188a86b4bc4547524e246529852ca25e48d4d12f2aca189594e246ae8978a18c2a7848976246aa89798a9c8a3859a461ac618ab29a554ada3a2864981f43c91d2ec1ac628834ac4b8a0ab61ec4c8ab27c59ca094312e4dc4795b0be5748c98f1335348e95542ca3))))
(k 9 42 0x2586b0ad47c958b323e224b29492324b49e94121aa58950ee0ec35422956282ad88b1174ec8e88f8b30994dd2b0d512f47d7906b0d545cad859896c78a3afa09535497a4e0962aa6a82a26e5686a91d0d512cc597d5acaf0ad0ad2bc8705ac938970923145695e3552f21626c9d06aa2eab84fa2653413723e9789b8d52bd5910e5f4bb0568b592722e2587b2265344da5e6689786285090d23a35a56518b28552ba47c968668955d4628bb2ae5f48e95528a264a70a30bb1469783447907f21c5593b16752c534cd08b25449ca30bb29caf0991aa8b81b4d516a3345193b26e9589b48c14e518ad3240770c947c4398f1760a21ca5e5f49196b1664ec4ad272b61668e812d4745caf13644d1b05992b13d46caf14629c930a719a25e5189b25657c4c8b52d656c4bd1b1aa44ca68ba15551c6a94529a14735a6646896d2ca514aa94d63cb586b19a30e25d1724e4791d0a395661c3c8912822d49b8958ce25d2f09f27450428d3d2aa19a4f497a76464a291756417449d2f29c13e4a8d12362b4c918724c2ae4658f2924cc538b50da2f43b91d48c54c07cab12e3548d95924e8f850515097a2a5ec4b2e622c4bcab27611e665550455ac455790cd48c0e4a09491322b51d1553540d628e9e91511a9b845132354458ad23a4a847847a6e2ac8715522a4e82ac9523612d4d04710e254b498724c454c92bc16723c9b8872aaa39652b249cc18770d625c5393d29a24ca4915192464bf92b19a45d5d0b50872644b87313a12c17d231aa1374648d92723e16a9185a93a25c8994d282478c92b20d6978368910b52465344491e5586757d07)))))))
(br 131
(br 105
(br 139
(k 8 24 0xbd1aa16e948a70be4cc5691f28a2a45085e8ae15e398bf95d4dc594959232825a49e91b26644cc71650b72f55f0b70e60b74dcaf06d26e8d89b95f10e2f85d13753c2d444a522ce6a91f0dda72918285bb2366db0207f4dca589ba2a5b48c894a3a47c4a44391f23a51c5a94b5557309107b12c508a913231c4a86695a4e46a8aea4617a6d861a3ea48c393d10e47c3d85729646c3992622a4dc6a94b16a514b394933c12c555370ba6ec6d89996e44c9184392647cbf0b2a8a57457d8b0b631c9b8579420f6aa87d0c72528f8aa8bf266918525452ba47c9199e28e1671a4cf30629caa91f2f6a78c5a3214746cd70a12be89b1e1260b514e638fe3446683995a2a4468c30932fc2fc3f8b2a525e8b28a4a9e328ae94533c1cd1507316e35c7707715a6a83443ca8a4a4aa9331aa48d1f58c266a292304ba664acc711353ca583e88746ccb)
(k 9 26 0xd4aca2a405724c31ca10f69c96a18436850b3a584a68651a22244685099a0d2568d50b294d4f4568d11b61a444835475574bd14d1a25783a8d532c24c54c2dc8f1ae674b286a9262ce5f93304b5244ccc30d54acbd18b1ae5788d913272594949675342accb167514aa8b394308f54ca484b18f1742dd1309557c2bd2b17e638638c5a56678a489992a12a5b94b47c12e5e91f25228c2a8c336d4106ba7a2dc9486bca6a6e33c9496513d46ca89450d7504aaaa650c4dcaf0cd15e6886d97e32c2dd270db47c24c24d1f16e17a9e8ab26e18e4dc5694223e52d9d05d1526d85699a1524382dac222a2647d0c735457866a8695a3a2f4bf10e28c2f4950ad29ea185e9b61e4aa8b719a32c998b790f19e958ba95e2922fca923e2ba2f5290ca29259cb5153544524a88ad344524a88a99b66d4156a8a565eca585f9aa23ebaa3a099574c297516a8c85e8508aa1843c8991412b45486196a234689b52da18e5785e99633c6d51f256195390518a495221e5b85e90e35c3f8cd0c715236ca114913624caf254658254bd2926a8cf53523))
(br 99
(br 145
(k 8 31 0xa9ac6a099f33a6ac15d571891a4b098132a3445cd492f61146195925212ad289d15b2de9b8ab99a0f26a8b7a1e16f15232c518b7ac6675412a626ea490f05b85728230c28d4d59c29cb9aa645c3354911314636ca912711422cb54e555051b1e32c5f83d9192a64986317b2dcbb83da2e2ac4da6627259c879952ae274a792907b69460d3326e3551b1272de2f48f94f2d636c5189ca1e46cb3a860ea3145a8bd15646d6d0244bd19e9c8d12863346497929e1469b85ea3214e4e84514119e5b8ab16f29e2fcd5055a7257ccb0bd4a4524a904a9734e4314bd0bd674615892b2154228492aa6540ea9ca5253ca115b17a1263f9830aa28ca790f19e5e4659295355d0af2ae65cb58d10f2334c0857a9233caf8ada6e2ae8f86d97e146bda3a1aa0654e57532a50cb694121e5249987518a2d493a5e0c54e4a08cb21e50c5792f23e17e36c979395252b)
(br 139
(k 8 25 0x5098624c93306505632dc44d5b12226e348ae98a16e4f4d292b13e12cbd0f611f2dc9d095ab2538adb1e17a454c91521323542a9732941429492f5ac66d490979861869b91f4cc12635c3f9332861ec458a18c31264b8834f4668a52e68d85e8b72d623cb199b2921ecad8a914a4ac5b04188d96e6184cab261cb98930b622c5295e0f65f8a792b25e474a291f27e56c5cc1f4974cc2fd1b2be27a4199628a4e431e2d91b4f49785491d694958670922644e4c50a92742be508b190623a4b88d99650c4e85b2dc4bcc30a92fc12f19d4313a538538a132450ca295547cdb)
(k 9 23 0x1190bd294a296115352429cc32b20ab535752da324578a295347cb5865ab6196534d08a332a5b4649134cc9382551926644c9ba7a28a1cc5b5732c26b45189d26e334578bd152524649894ac2ce8c84493d2725e84889936c5654315257c2dd7913a186a28d11732d2b586d9924dd152ce999272c62aaa48db0c34f4228a908a9866645489b28a29493a5e2fc49c558a314a18c8c9962d636d3f1156142de9f92716c4cc939922929b85eaba18628c8fa5611e156678db12726eaf86da9e2bc658a4a3e1b65f85ba7e8d88d92709f2ac46cdb18632c564b5a5e2a65755b12f4f4aa8b5a6617a15265a5625667a26a085653917a2d42bc63d394f4175890c51921745489d0aa4dc978ab28c27a8d9991a25299d13d189595430cf27a5646192f534574d50a32fc53459d2f4cc16a61aaa14d54ccc8c50b5926aa85e89d18a3545f8a9574574cf0c355c978cb0d518a958a19a28984e81654d1121f4aa8a13325296519a4f4369ad2ba0792844489d1d42956115d1542243697a13a248615392ba1b45e92f28225c4e87d0bd584c536d2912f29229229295a7a344c495529a0a346ca091f25e07c4bace2ce6a97516760c30caf92f2d64dcbd9492aa53d4309ea369f85597e14616eb199625e1635852b06d5b4d2895b1250c5151f2f64644aca9a7e28628c5baaa12f54d7536d1d)))
(k 9 35 0x236a48b50cd1561a25a8a58ad17e5493b25e43d2b02aca14aca30a923c1cc4591f45c45d1311d12f145524a95e435a8a96523a6285188b28a29268ace14d3444754922e295231151a23155d0b72a49d2762b42e92f14a164629752ca354a89192464e44fd4d13346c4bc54a5215e2aaa5a3a2364cc9c9592463688e92f4ac16e9f89f94a24c419175141744387512f355490a595e3544e91601944b8baa283d89b13252883226324919892a48d89f35a1b4939650654742a88e9aa2aa8a9692fc2662394525e58c454a127e44ca496518627ed685493355455a7a22a2aa5494622a24d5d0529522528b965116574628c3292152558558da2aa14a4e49fa522acb29a21425699a658a684f9565743297a25408b2f4508d518a33c2d4b70ab27e5782fd1d48c45c9d2ba59d1b0a917a1742a52f12e21ccb05097a6188b8cb3243249f0ab22e48caa94d11532d1308a99644c4a92628cd70878952fa21e4ea7621e4a4479465bc3f8c907b2845588795347c314508274c52546890f52c2ba878cf46c2ac5084f8cb0f6628da18a29c8a91d27a3248f83d0d2ab82a8750ca1ec5387f5240d25f95523e2dc5350f0bb963069474d088e8b6654bf2a6534a18d1126a282fc4533c254a10953341564acc98b99324f422c4196e27d451266584684389b13ebf8bf91654c2fccf095334514ab10f3242365f9226542ad7d2ea21e5544eaae28a9e8648fe19e43c9329424c8d8ab1965183e9412ea5e84bccb0fa554a191711e2a69d89325627432c1229c97a324b68bc97e5745057546c25c2351b2646844fd4147d152a4db)))
(br 109
(br 141
(br 101
(k 9 32 0x1751332247312215c338930ee1d4418870a93448690b2941ccbd14d15e574c2869186474970fa27a3685791611e2645148b106634b48a117a21c3e88a10e2dc3e85d17a1dc5f8970d63f8578a299e19c48d170ea24c618bd10e3284bc9716e50cae9510ea3442a51d1632449c8a08ce2f4918831264ec23c6789996e3245ea2e1528f87710e8a9062f42b91729e1563295711e33cb39511161fc4cc9918622a5b9690ee21c3c88a99222a3e8a10ea6b88a897aa2132a098529e094949490a52faa291f1335344893a0ee25e6b86729e474498bd18642c4389728c2481cd2f2da2bc15239aca45c898832461d4c4839a165a4498bd146544ae8c321a8785518a10f0774cc4a51f68c9e91527e23c15ca30fe33e1349ca5e03a8e80ea16099274af17e12f4e44489d21630a4b94a106074508670451e43e86511e5489305e8a52822bc4c87f30a328aba2a1d44a4a1045274cc8a0ae23028689cabac482984331617c6b8870bfa5e8986308723a47c932ba20c09a97ac63589784493a2949c8a26382a463a2a0974cc8f94a2663b89493943c4f4491151b420ca309d1d40d24e98a284cd)
(br 91
(k 8 28 0x1423b92b2e621a448959061a64a8ba8fa30c45862956123284990c225e2849d1a22266683d89ca5660c8a8d319ab38a387f19e43d571891572649c9752c225d170638aead250a861a65981dcc721e518a28a10c723a4a9521332a4bf0a935d4132a1dcb796930a434458a28a2a82344cc9764fc534cd09226495886b1215f515391454644e515066a823444a8995442ad4713b20c5144a97e43c51419c950ea654a387f34c14a2a44e9a52ca6b4598c31a65a54d4a44544bccd5d51f0449521f48f95113306131c9507d124948c50954e4508508ea11e0c26394a18a878344a531a1dcae8d31ae284878490aaa689794623e5997a28622e9e88a91e47cbc89d09d434948a504c8e64cc918c307b50c2950d0a935d4d0a9474af)
(br 61
(k 8 32 0x48c2642ec5291e15e10b59d2f194349452fc23d0f12a3143e8a10a798e2988a94527a594399531a630c5f1570a92fc83028a2e498578ab97e24c508831dc5cc629451263586393a28c2fca88832965f4c299f2c6b39532e2264498872944f42ae9797d33eb396310e614999412e2574a9a2a434509192923144a9451465fc454d32cc45c2cc572be43c238a310e3144b8bb34e1dc638bf33c2bca78b9a5ebb8a0897a9a594a298318611c4995312f2662fcc707333c878830a914531cc28674a40cc2b8470fe1cca789328a33c549671664e4c28832a6bb84a9a60c755d0b0a6a522cc678c31325d4b28a112a5c4a497715e4548747c1768b88ba524748c8a311f4cd43097a1e8980ea5e95e5844e85512e30c5f9292ca28c22a4e98e1421dc349b133a55c4b97517a628628ba142a68a28ca22a64835932254d7)
(k 9 30 0xc90264d72ac618a10c08ee95828cd7574c7095956418d1a2612ab78648a32cc5744e4af2fc288648b31ac2843c94d28a254c285d23a53c628ab14a44c4185997e4a497075451b121ad41216474949260af2925f8650951066385781d97e5985713a1f41884d11316647c93112284a91a20b32965794312e5e8314d72ec31c508a315e44ca68c323e2ed0f11512228c2cd1f28a44c2ccab8a12a4458970af35c1a4bf176678a38af286668af324ab8490a62aca38650932fc2fc8b0ea53c4487d0ae1dc47d0f0b3284264c31a22e65e859a8644c4e851906166668c51769d82f4bf22650c949491a22944991f0bf2ae67cc694729e1324e51f1172869f88a88f8fe498b3939356524a7a464a4af0c3276b495d11f0652454d14911f30c3b8a1274186a695d43c48ca489915e2acc69690af43c4e8c335c2fc6499e1864344904f4c92bc8793912e1dc5e8b319e5184ecbf1aea28c51231561526b90f06b284124b310f1ae4e824459aba4f44eade0d719e4645f8d110e194a09154e455055a2a33e548a121e27589115122578508a28caa68879465d8678ba95e4e4558bb29a1665183292f252624aea1e22e3591333428247d4d30229a6b8a7aca42c8b89ca8631250d0d13f29a4bd571392863154905ea46ae862a521431ac8ca8a0c34bd3d041a3e2ae2845da5e14487a261522bcbf31c8f051cc72f423ca91322bc8a8cf15642c5d8a18ce1862ec4ecbd32a5d49992947c474970874ac8b88f96608f0695148a9332a42a8b31265f8948a334423c23d0f334d3))))
(br 133
(k 8 27 0x4f4a52562744f94514e2fc31ccd1660c71465289d28a43ca486919a2841ec9523e5484e89214662a5e55429439a6650c6b89f126a287d14e2445085297a21ea695d13a28c248550ea09e952a29550ea152668871461525345197a28448c8f89693d4bc4bc5908ba7a1dd452324ac515852942fca68baa8a21e5e8a10fc1155d0a513d2f46689d1542f44931c47cb30c717a174508b319e28cc50a330ccb0a391326620c918caa8624c9e8358e6548a10ea31432c25e659521d45092e18eaa88b0a928c6149187d2264cc9e94753425cb30628a31522cca6996ae8519864c828a6187b3122f4114970aa2952f2eca98d3)
(br 137
(k 9 31 0x17621e4b45e8a52e651c25c950fe47c509523143344fc972ac4545d94723e1fc3b90d18a339754bc48cae88797a64ca90ee19c6789f0bf47d2f03a1522f97d0893343a85e8613146186197601497a5cc9ea5e1dc6195d1762a49594223e51cab31c2ac8b0c517a5346887519a2844911f17e2ac868551a2324618bd1760ab264c50c73342653b2521d4458a61522ca18e4b91f1862ec4f8b313697a8612d0ee30c4b98e9985d8a532a47c9d13909745cc189323e22e679430ce21c6b88b2663d862aaa12231cd3017654a9a2ac1d4cd14d0fcce83b93a0eea3823ca9624ba9392945946917531447c8692a0fe4e45f54d2c25d4868952665e899286132314490a917e1e4868c31a23144a8cd19e2644e92e0aa25a6294d0ea2744a9572842ac47d0d2526983a89694a2644a84e8bb1dc8c8574794e4275410c225a6682652d45411e8a8a12a42844e52931469c868ab35e0d21dc2ed0d50455d29332284548d322a8f8aa854a7a274b091921a8b84547d28263c559391420c2528c512a14225c55185112a697a6396e25e0c28786b22a1d42fc7f2f62aeb184ba7e19c8f897a6622e488c51864345989f2d225e4546293a0b31529795529e1245f89690d43c5084f8fa23c9e91f0ce4fc4c8868fe5b84e8ee21c454d705b9152ba27ca92ac35c5f89d22c126a7957095b360cd3f05b47c5950f01f27c47c53533256558a0a461dc2f45350d22a19aa08a6a72173282bf95218b23c558a11ae9e8a7a3e97848d9325e1244597e638ae8ab33ccb)
(br 139
(k 9 24 0x25e6389d95220c498bf19e5544e51f18a52d7b50cc3296a286198e1869c90f4bcb595515f2c6358a2a7a51c4bd1910624cae91e15e34a514c718a1428697d4cc25e30d4522a51cae90d4ac8e863a460c233c3a9a628647d290d714347c508aba7a1663f90f1434fc4f5192ba58c55d450e623a9d84c93d04ea2ab094f2c6152a290f2322328ea5e26617ac485eac294831d2f15e43c8f13328a10663aea1894a42f49d8cf0eea091948c4a48c8c522a6ac3f90f2aa5144ad1f16333c978b1a4628a9998f15d08f5153b1332cc5bca28ee9c96e13a28a1523564ea5e624ab91925c4597d23a4ac22d3904cd154f4af054aaa5944e9851ae51462a5228a5550f133292314b290f29e5549595d116474ba8ee13235c5952f2965d44591d3124acae9292d6514a1a1a18a19a4e899124334ba87919228448ad223e4ac4c92f3a25fcd5826c331ae9984f4a4a66574c194f2aad28a28c62d22fc931832669c8999736ec53d7531e6380a423dab27e4a55727215c2bd3321e14a5494348c27a9992310624c618910e65a45145f83996e438771742946294533ccb)
(k 8 29 0xc3575390ca294869772c61554ec47877122654acb1259c5f85490d4cc2e89908b1332dc518830d213a9589b13223c438c731659d2d1ae2768f8952a205b9969d8bb0b74e44b94f51428a2543297d2c253d3b2ae58c5195d27259d4d11a3363d895a9214a4e435dab2de2545b8c70cb09998e9c8ee272308a8a1a2724b4ae9330a330d4d19e234caa462ae5949593917a2a42bd4d28a12332d3b10ea5829428a5282a9a62f44a983534b713b28cc589faae5b4b09490d699129e1f49990d23e5ba5625cb38555392da524b590d2c23246194b26647cab89d12e6baa627251453c9c91e31cc59632a626c9996751c13e5b8991462bc3389746451c21a949391654b5612a2196a496d2a635c2a9950a698e4a86598a17e1674cca916e2f29d8c351431d191532324cc9d97314a2dcbb01fcb7514548cb24628c57a5616e1965294d28e54c4a9953352f)))))
(br 133
(br 101
(k 9 26 0xb311f28a4f8c515a3541e50f2ee17427cbf27a136284aa8a533a2b46a86315943c6885297e12e438a491d2ba4a49f45c13a6485713e1063b97f04ba8a6797d24644caa843c2e89332425d3317646ca68ab1662f42fc9f2565284cc9717a48c5587f2ba525752a42a4554ba854a5a528b30bb27c45c979232743a84f98a15287a4e1765646292f1922aca287512627a529752ae538528679aa55c5986aa563145587528c48c528ab0fa2fc8d8a90b21b43b91f1552cc5083518a1741751710f534569753342a4598979132f42e8c92ea6b8ac82b465514aa8a288a17a6a84f8ea2ac598aca3e17e918548d123e1545994e17a6b9a60472cc4482e8a129a1949785730a25c449752f425e628d119a26c448a15643d823cb3274564aa93e28a27c6a8a2a5e5385d8a32fc28a329520ba314ab11745d5f49cac95526625e198671364657513e2b287896b0a4fc1522245d10e1543a851122b08978ab2b246c9489b27e3e81945d0c218a3c88a16525c665452324c86154535450c44d3f1674bc8c98553446ca18890bf45d1f0550911752b12930e44c8791b05d4fc8b97d09e956a692b1aa29a8c9a2528a685d23e6244c8258a6ad227e9e94a0e628454a8a2d26297500321e5d4ab913236232c491f354554c495d10f4b48e8d52363b88b96735c4cca1946498c796f14a534b892b2be29a62c938abaaa46c314aa97159d3f1ae1895549697547c554a30b3a9a5d52f11b4cc146554ae8d76ad4348cc7)
(k 9 27 0x12a07f31c59ca397a1a43a84ca9e20c2e94d14943c31d450bf4ec23ca10bf24ca985f8b294559c638671671749d8a145c3351f0a12cd1b2aa29c9914653c4595b28a4cc5693b1492cc11e6391725449d651594641a56b25214e9585f8892da594a895f29e49c8b9190fa2d45588715d25cbd0bd1748782f4a48972965d48e97e498aa8932464ec9492b47c44c31cbd534d509527c9686882d545166284c482645996ab58bb1a2166548688598ab2565494a14a2d46195a12d4fd1316b3344ac2b5491a25d4a3052acea681544491931cc594f26e34495a469798f2fa29e55c18e61a6e28c1dcb318a146c089ba76136b28509532945d4d10918ee5f8598cd47d1b03baba22e4c812d495144b8a48ba4a448d1d15d3145153b0b355c514ac97d2d429d65145294519aa2c22945f8732465d42a82cc63a8a5d4b291312e1ed2f1062ec4bc75075334518c5324cf28613a17a2d42d4a923c99847a4647421e2d4ab8ee4c8a4a8a13d31ca123e25a1ec5bc4d89715248c48cbb15663a5e2d626c9e89734646c46d2311654d430950950ca5495553412c9f09194d28a979662d61422e88f05d2f426cbb1410545992f0c517a1c85da865548fa2e23a21c9994d2265ac5d85d96618e9792912f1765e8aa96a28ea29aa0d305a8d32a66153d174a295d02a1521c8d546c599332465543c94d226be81dc5098e6484a91324cd7))
(br 107
(br 137
(k 8 20 0xa3a7e4b4b58732ce1425d82ed4d2ae8685b99618e32c628c33245ac7b0bd5442ce8a82ea722fc9e95116a5185b9660b52dc47d470f60cb31c930c759c2f48a94b2e25744998616a5d84792e156be89f96616a4e84a8c732451ca993716a2dca305d34c13e6a82cd612aa5494d1325749684a8992dc2542288d27412a548bf32447cd34354106a98e314284b50894344684993a30a594a90a92cc314c94a46285b2fa1d4a698e4fc2a4274c732c6a8b51a32f428c5996e2ba4c8950c717a354519710bd5745b8cb2ac32d4b0b51ec43c8f9a61464bc17cab12d30c6795f28e57493862a525448785196e0f6ab94b1a686a460ea2dc31cd518a3245849e85f0fe1b44f9732d6254628a12749784a85b196548aea321323549c88f2d517)
(k 9 26 0x2725d9830b69186b0f634ca69452ae644868a4a360ae65832cc713a4649b94514e2ecd51234fc48cbd1292dcaf89199e16e21c5787518a1ec519372325449c8d51865243244398e2365e85da9a186355230c70bb1524dcc7a5a28cb54bc59c8b10d0a92d54b0d28a6a5e52d49272174535851395545a8aaae2354534b7192594a292a19e2fc2dcc317a09b264a58a90ee5243290d2522f4cd8284264b52529c90d17e1956b10d22cd30bf18e6a83c96b56c4f45b91e2a64cc4997613230d2f06311e4bc349290f260415e638d51862fc23c2fd3d2f430d8f0ee1864a839a5e1ec9b08a95e2d4b3a461421ac9d14f16a63c4188717e59cb195321e284ae87f28a2a4b713710e266878831aa2fc2fd232ec0bf15e2596a06112cbd0bd2341ec91186254264391766ec254508732dc5145b9521422865aa6e0f62dc5d34c2ba9193d1522d448d1528a2f4b305b95e64a3622a5ac479430c91744e479075554455852ca43c4582dca90da27c61a8a13a2a8c78ca2441749318f34c1243689919227c8714331426c579aa12646cc70af48ccb45c3243252f2462dc2ccbf12e51c2ecc30bf31c2fc5992a24656c5d8bd2e24a48695329a32cd315646d1f))
(br 78
(k 0 0 0x0)
(br 135
(k 9 25 0x534285391522b42b4a99aa2a65a85f8aeab2a28aa9450bd5754711b34463c254d5176264658ad17a5341747b10d5dc8d8868aca7246cbf09f21a33849851a6e22d6b06aaba5943550d25a938ac8d5236a382fc539aa32c514a915a46c4cb061a24ac8695e09f3542e8acb0a2d4aaa2626e46c2fcd50a732c4c8960b621a6a8bd1a22aa9c886a3623212a9c8ad1aabc88695d594236aea9a5ba762861aa9c9632661aa6542a50d5345356d0ad4a45a8bb95323e32c6696f2c2544b194f266234a38a92764344e5290c753431c5a9aaaa89ca560ea2e25a8bd29a6552d48c2d450c4495d2c263cb71a22a45f91915e2f45ad4909bace2bc5094346c554cd18f4342dc4c86517a6589d95d2b416cb389510e2f4869aa1595156345c59c2ce958979424dcab82ba7653446d791392368fa8a2564bcc70c72568c89fa8e1522c84fd450549535156b0ea51d4906aa524648daba11b5243e84bd452846a95715e4ec65a2e0d658ca988318631c5a8871462bcd112f276898688af2762a4c58a123e52426ca548c16eae8b51aa6285d89494618e2dcc50b534c4e51f0c730cab8cb28a4ec5152b4b44ba365fac24a4248a328e30c919372a25245084b52f17e2bc9193206594a5152f30a6ecd699f1064a48f8c353454491ace14aac820c209892ec328a70f630c468aa0c74b4750a5052952a682b69fa5e4dd2d2ba5645f951186898658a3314534448a72ba314a88bf2b26a8a49a625e224cd434cf)
(k 8 23 0xbd3555d2766a91748cca83b96a2725048baea276a186aaaa11748ccb15d5cc31ca3ada4f42ce91a9a276b28604c725632ca10cf1969691b11b08d48d1f05fa466884a82ecd548c508a319e46d0d09915a32c9712b23e45c9d851a1a46c434cf1174f45684ad394b44b8a391750c2d4d10955345d0b598e4aca78a099e14126eae9332d22fc679812e6555472be4344ad3b09d92aa68519272762d4d514132c57ca692928e8f89494d34453c31d1f27632c968afaaa49c5aa460e619e6389e99647c9d8a0a1a2aa6a91945cb7)))))))))
(br 133
(br 106
(k 7 18 0x5f8a7296196938cf2aa08b2fc909131dc2d8a592723aba846cbf19236ca389740c17e8e91b14e5946d93128c2d5430cf29648ca393724e36c53aae10345c988cf1960964aca18772625549b923072a4aba0bf45c608a32621a4598db2dc16e60a9a1820e6598a30732b40963b96a2969188b9962dcd30484b532cae94d0b61a460a1e081a3621cbf08729c518d31a22dc93)
(br 141
(k 9 35 0x9b84988e8772dd172fe2a4689212063061cc9ea7e1663444f0b717c49cc70b713f2548f0cb18e614919370bf4fc24d1d1b260c4394b146334689032944845495714a4fc6c94914640c668d123416a8e94e0a90aa28cb75744fca794b19a5fc4584597e31d291171294f50f04a8a91a6344658d92dc639830d32aa9089485d1554850f29633451a9a27a1572fc359812ae544b596929a31c568a140c59a7a30a2394a52c8c90f26e4fcb68282529524dca689d96e5f46388727aa286d292282ae8d10cb5c4909230a9334524ad88d1322fcb494127e4dc285231452cc2d4a50a128c14a50a9e1426687d4744846593b13229452c63a7e28c688cd2465752933c19e31d2926219e918c597e474534c313f334439632961821944594112a24c4e8911292fc5290314ea78a30cd0b74fc5fa8e22e304294bf2344fc598c11225344e95d0a92646794718e252918aaa420d246891ae21dc2354912a879b61450c14846d84b99a8b94b1460aa254bf0b71466c8d398e1b29182a99615223a53c954f412a63aca16718e6b44e8991524c5551172826553d49c2543f8b712324c478cb5d427a5a44e88d1162b5451862cc5f8a70aa31ca39951463349b8d92468789892913a53c9b9191a245c4f5212822cc31d551462b4819751962426c8ea0cb2061e46d88b1422343e95d1322cc45312474ba855146334cf04f50f32c638a10aa274568cd0c740c254548fe4ec43c6794628a6c8879a214240ca7294c9)
(br 101
(k 8 43 0x18e25234c5482aa60cc74fca517e5b9312924ec14a6d94e5d440cab186152648ab93e1522fd4f12951427e9591329261cb49212325d4ac93125a48c2a840ca549ccf0ab16e27c27cc719ebf8638ca12d36c81891a52a68678c747408c8d2294bf23a4853f09f31c608b2a4621c898cd2ea554698a35ac030a525485914e26c938891862b44e85f16c9f97130a21ca4959276ab8912325a40c92e25d5572a5210c91b42947713e4b860a9a154294cd0ea24e6c84ad570db4a4c709940c9882dd4d18e8e86386397eb585ac9f25269a2e09f96e4c82dd2909749c918c719a28ca50a52fc2fd7f1864745596a13e1b22945489eaaa21c6689f9822b45a9412064b96f1295fc4a47f24630c51a860cf5ac2942625298e3445089d19a48cab94d065304619b650c2525854526248cb587f2425fca19892e2274ac8a314e30c6099225231c750a518e2a8528c313f31c698a35541524fca52d50f)
(k 9 31 0x17d192638d90a68a695711494a8a13e468a292118e6986c8c95d428e5094f26e21c3c8832ea22e69aaa2b21572de2298e66427a2348baae4655d10e5346786c9a64c84b82a98e1d45993a1926896e07f3245698e2ae3c89729e4ecb711a274458910e6364950ca0478cf0d11fcc713e1e44a83caca0e69693b2dc4888b095324a517d26e8194b04c8fe2426c8cf29e9384b4c924651c9389309508d4842553709931c31c7316533c53d270cf0fe25ca502d94a969292dc329520935d44a99a08f1666989520652c4589d13e334ab0a695512a564b294109225aa3850a3a1e4b598e5d4b08919322744688329e3443b9b611a49c1843997f16f25c3f98f06c89f2dc96a6e2926788ba4e0ee24ca38a116cc717533463c8b15652cc305d01cd5707324cb798e49c20ca912a2ae619210a534496831ca147425d3b2dc2dcd919a52c818d31565a8698c719e52c53d270fe2fe3b9030ca14a5a8cd12613e50cc915619e568db11e5188b8b720649c4189729636cac9651462d4558d319e538ab94d2ca364699852aa2d46d8a69864a50f13d13f1329593b2924c49688729a12a9185b9172c28e88ba5227e4690329634c518325170734b48e88729c45c98aea1450ea5b9311166444c90353c1525b92d2064ec31881a2e29e439294dc2ca5d51719a28ca595627a11e9692129229e8e92949c53c4c8ab8ea5ac9394b206244b51291940e624e6391e5ac9b88d1a22de8e88b25252cc305ba7e2644e9312322cca489491d0a1264348552ea26c23d4513a638cd11723248ca908f3369686520652c519b612a4b4d284d24e25c948334db1861525094d1a61324a4a31a2b28508a916629c690a294b2654914d3642526d8aa2ca514a488727a535850d91944a4b543cc104b1221549495919a2dcbf))))
(br 139
(br 106
(k 9 29 0x17e434bf23223c224db0ab0b72321dca73444656d2862424d850c9505b9b64e8ad1a42dd07095302a78464bf1a20f434aca286599760bf2aa50cbb15624e478b340c1125f91616e3445f09b8918954eca18649962945a9762464593922a07940c4f0b55942fd330e61b49f10333c17e5da1e1762fc7f10d08944d7305f8ee34445894a422cc81aae1921a28c895302192a187f11a26cb684e9b629e26c5585f13e33c5f88f166818a191251c1a44a89f2dcb984ec9528e295652ea55c970c320617e9d8cb26432c8189f1565d48985dada24e5f8a193a5ccab85d5271dc4c84a8d226c910db27e5b45698329e49c81868afa5ac4f8cf09d11a49cbf12751cba9211270c65ac990b526d4907f0b71311dc4592723a5552112744cba84e834a765f8558b75941dc9111907749c87077242468478398398972745d8ab0ce464b70fe6d89c91940c40c3f9132ca2066d93612117e9388ca8e25c48c951365c46da9221a2dc81a9e1664eca392316e254a785da062d5430a743cc10264b32fcb989710e11b2fc9887d0f226c87a8e2ac8983495a17e8184392332c21d7d0608f617e4f96a276525210952dcd3)
(br 100
(br 138
(k 8 27 0x608a155c266abafa24e4c9812ba24eac97529e27ca988d34a65c5d449c59ab26044f99b262a1aaa4c49f96f2c624cc095d2ea2843f8d91562ecac899ad65b8b893351427aab8c129e4c45da562860e2c497519ab489886cad24ccad0254972a46d89f13a196998c71261fc9f9031562ec66a8218e2dc9d8bb2565ac99a4613e9b86246c97d28a5a4a096e3051d1412ea0c74fc538a15545f8aa96e5a4b78a096953c0fe9eafa0cd6242a4bf5c463446865a7e3645f9950bf24c31d232e22848f13b19a40cb993729e678a1a8a8d81a4cb13e2844691d17621c668bf2b22866cada27a2369d90327e55c50d331b61562ae9e973276ac89baba5b507)
(k 9 31 0x30431c9d03585b8ea30c8e89903f4fcc721a1826d83499e43c5548f13e22ca10b723413649d551dc1d4cb04848e982aa89940c0d6154c72b42dd3b1071822746d8bf2ec15a284c75b4264a19b2464548998a694310e29cbb11646c8789d8d925c50cc71215bc4d85058d256284a99520ad5f4a986ca8243d5714308a8186384fca08931321b45083b32c2a89d2a630c3f8c711a22ada1322fa549951b2474a6a32a28234a12f624e568cf04a1c430c9d06a614878bf13e23647919152114cd13d2349e8bf2562dcc10ba19c284711574342fd1d0c75042849915749c655190b99424ac4d8b716c6248c94d132d28669570ba1cc3113f2b42844db0a232a2816c9724e50c4fa762f649c2b54329a2ac50c9f29e2850309f13b2b4538bf20622c878d215a4ec624c6a362ac2d98523c1269d90f11626cad97b1b61ac508ab13e5ac770a293f14e2fd3b0a924e3b82d91e14e50985136464305832d64aca19762762365d85b9424ac8e88d87f5d44c9851362ae8c8154b724c6690360456413d50cc1654a29ad11a27a8d85521a53430d19156614d90279422ac339370b7474a08a093d19a15654a76266485a50a111e17d8513613d4ed191892424750312109f48c8e92629a464d941c95050d5525629c50827a9a3353311627a3f850c9f9953025c4a69532fa5491930aab899ac62aab483fa361962651d038a0e2364991d08f4645f98e2ae196b08d12866848c92934a654b495912a4746684c98e9385f92728636cac8a10aa33423cc743415265a1e0a928225c8d9690764ac558c323a26ccb2b2284cb85526e43c2ed191261529d87f11aa289386694d50cad14315a5349e927364a5))
(br 109
(k 9 31 0x5299a07f53c558d113a14a2863488d2da4b82dd1b2765b48cade29e9c8a18ae1421eca709d5042dc2aa5219c1fc87034a362765b91e11e3b85390728a4649ca9243cbb13228a0a52a4b333c4ec4b855d4146cac85bae25b4a487b0ee24c9491d2fc2da5948d92e554504a946c4988714e5dc5599f2ba2448cb2e19c4595712943c295030ae2523d8818a0a6629c8c95d116bd85493614aa198910f30c2951d0aa65821c5f92b2649c88f19e41c1395044d93241c3c87d122498a293a5642544e8791121ecb70a230c538bb19a0992a52908f16e4cc9589123614150cb290d12a41c9892b1264b84b94e17b53d9b23a1652dca107b2ec252b9b2e3561a5230a943c464bf0b72866194a14a189155474b714e5084d926524295411295b48c89d154c712309c9232a4598bf2062ac6188d19a1525d88e91211a2dc8ea8641d412da34515067a3a14a619770f66245394913624c6696d1224646890f05b40c4589d156234598ea12e2ec919151861265997b0a293f4744747f11e2745555714d2564c83aa52454b709d9292dca6b2e2762565b8be16e1fc3a9561421424c8c30f6244a489516924c8186522a274c71230691948a9550952dca90b328a8789497e0b329a4c8b7464c1)
(br 103
(k 8 27 0x9193725643c27a9c90f29a3448689709fa0648c4b9960fe5b97115a52839a364542a495ada2323a9892b22368e81424c8b2941226174919150f66596a14a8e87d0d21232a4bf1592cc32cc30a52b42643f8a12b2474b749c49c6884584f91e53432c6b0f62243f87d2261b483952514a92ca1543e87114220c3690d1a222c3f85120e27c6191d2b22fc934a42cc8a85d26c1fc5985088994d264b72da4643d95b122232838285074746884d8b2a4e8d84c8a52a441d031372b241d491292ae504a495a6382cca115640c5b93b0be59c16a4c9221f456469112504264bf15216a949a60a92dc2825497e2946195920e468638b711a4a4548cb16a30d210a5121284a6841ca5292284a921a454cd)
(br 91
(k 9 28 0x2ae504a18a28689764a87524e2fc514276a692a1e4d315d6041825493f24e2fc3c9591a2b2861a2a242594869b209191923663aca2b4cd89d16a26c9598e45423c870fe50c31d0d15a59d4112b54c358ab8639965c44e9151e42849516f08f31cc30c72cc2d44b97e23412c3993d2aa50c5f91b1964ec938b312e53cb78c710e6983c8b51b218e8689592a5344d86b17e4f8ae8398898fe2ca6397312e36461ab22b2b890d1662fcc102d4cb5046987912a2fca926425ca08509a62cc5f8ad1b24543c8d115410e4f4ba9b21422c8569a24344f4950a2a6e90853ca120e584b195928651ca09333165ec4d96b1864fc68ae60fa31c4d8772d42ec4a88918e2644389b1863458111b13d2423f83f12a604930348ad1a227996049a9e3444f4ec4cc2d5212ea24ca78d127e29a1acd90a131c4cd671365944652b06932c9f0771322cc4a97e8e830424c99086a3a0b2349420eaae98e05d2d4d10b5514514ad11a1535cc1ccd113e2ba4e446aca674c798134c2343497618e598bf15294818e3c94253c4ecb51755cc4393f05a90d2844faae274598a91a206b106478891a21ec3c86393e0ab44d3312b2662d8c323a18e4399608992e0d64c9963443d8792a62cc4686593e1965049d15921c32d1b1862545f0cb27a1963c89513a21c688ee06b31c8d87b156274548bb1863f8b084dd456742c9272322e259d412621a29e85095a2e24c8b309d1664789e9572f60c54d14527cd9055597232264b28972a4595272b24745047f2fca5)
(k 8 23 0x5dada2b4b994727231c1c95716a0eea08a51822724984da3a20e6c93b10f32c43c3052b2d24cc9b94d31c5d8cb56431c9f15a2ca838acb0614a4e4cd05650f294a6a7a276a085752310e25c468bb236534668d92624eca091e15a9085fcc7475430668ad26c19a509212d4398d106325c3f88d1763052908f16a16a4c86733e4e44e4c7176196948658952528789491a22614294931292174869150cd0ba259821965688da3a9388e87f2724a4498a5065a4e6c97e0b894a658a297f41ca695d23a0ab21e2d466907564a69822ec264690992cd19))))))
(br 142
(br 131
(k 9 29 0x141186244569451a64dca589709f12753c324b718c60d7f08d24e578504b71d45bc15a4f98ea48a193713e13e6894127a5145290e13e2549909316e9f8528a1986948334a593e13e5794516a4f4a4a7609f4ec90a0609f3242b5031a25244889095e52ca28b51a6a3a8646c9e93728a5049498312e15ec9949121306938b7aee236bf98527612aa79631a652c2d29da7e51c2ed032a61f89396f2822944c857a5231cb195322c1fc3243e93e2dc488d316a22ca48af2ac32c244a48790c30fe624952062b4949a21222c868aea12a6489929654c1d49d84990e4a44ed031361fc5589930452c4c9810d1524659032d4524819a66a85d8c7063921292254bb09730425c9b53cb7863aa613628425c5387e5346889d8fa5ec1f49f11612e5286d0bb244498cb19a16e63a7e16ea385289f2a69194b05d96d27c5b9560bb0e22dd4f192294538ab28c2425d8912a631c21cb6915176609410c15243b89307540ca585d9563f8c389730cdb08188a936508ab0aca06579651212d4564cd0cd2064589f1b63544dc4c94a2341b4295792442828d8db17949c91b161b62dc46992112325990b51923e8454a1132a48938c728a5649b89f18621c5794b2922f2488ad11a4a4d10a4a8e276345272462b4345512422342944599a1466488195b31c40c7f14b27c5b8db59ccf)
(k 9 28 0x14f04acc3292578cd14e5dc648a329e9385b93621aa884a8f61b212b51cc329e24e3d97e25649c5989b1164384fcb731c0bf4345183f49c639772e226c4393f24232583057b2e51ca487b312b586c8c724c16e365370d549c4d9512962fc499491fc2aa434c08a32ce4fd475b45449d8a12866d85182dca10ee5446593b2821f45190d25c458db052a1a5786dae6316344a2a9634e66cb30b32fc2948d1272929b8a48a8a1a4fccd33c18e95867a4252cc185d2e23349d867a1a344b58a797e6985b97e8d97525a284908458b32b42bcc329a21c4a9331b63242b45b8a9a9e63852cd55ac18461a8627e0c2619b21aa698b78f60bf2b4a199a1b6354bb11b18e564ba96113f50ca698213e2865794d1214fcc797327653ca48ab1a623667815e5b9151dcd512b2925f8608cf465370af30e2dca18c126634cbb877176334639960b75cc5d87b10e594a98cb1b24b46485798329c678b097e0ee52c3387b2ce5053b05f8a719650d6129e2ca678a12aaa485056f15e638b796717e2dc4347f29e3246794118e8d867896a865646088d99a2dc5f8cb4fc2cc54465921434439791424fc6495693a4617e2bc3f94d12627c19a2d4648a517e8d90d0fa5641c4a30a516a5d52714952cb9941093a9ec5869a9a2364348d16613b354a3ace2ce8c92d33c33cdb08d8cd33c5a8bb18226c46cc92b236ca99194fc2c29e92d1b64ac6497115666cc18bf2325346989b26631ccb0608d551d430d55ad03))
(br 145
(br 106
(k 8 29 0x4792614e658b70b71214fd3b10f44c14e87a9e27e9b89084a91ea480b35b42cd271a4c11a6324488cb11621e958938c915a2944ea8e0d29b860a425f829d210d15248987f16a34d07047a0e50c4d8cb29e43cdb05bccb12a1fc559292a65d8d326622c2fc9327c34c9590f24e1345b8a715a24c6588b2ba26c348a529a3449089133c2fc9381d0626b4cc86d16649cbc97d2ea23d492563b8a72ca53c4584f18224e6889392a2dc455131564c494867a9a51c5350f04c97e6d8938b51264ec5587115a2fc67a4211a2262fc4a9212629389fa361322e660a1e093545571213445449f03ca4e2ea90a8626251c9b0bb53424e46c4d9326785a9a61964ac8d8bb26616c398db0d224c3f89511a5ba1a2960a5306a69492fa4a4d10d22443c96d2ca5d4a089941caf)
(br 109
(k 8 25 0x1843a85492a578a713f2843d89f2724b451cbf05dc5bb564c99625a1a8570d21844589b23232c9c98e27c3d8309863448694a17e2544394d13650c3f89f0a9284c90a50b72bc23c638992ba9f86393916e8a99e07533c2dc33cc726651c3d91b2944a9552a250c60a9e04799227cb094129a4e49f83d8c31361844494a2645391931ca493322a52d530a115627433c4c95d2dca889f17e52c7708aa82554ac85529a1d4a189514a4681a48c98e3246099a1822dcbb046c67899234438c725a32c99929272a686ad5510e1fc8695914254c3b88d29427c950a5176265510cb2a25ed8519214d3045988725a4a44f98527232c4a8a518e3aa1e25a2dc4389929216e609850a51325494b2362ac53cbb0b732c46853cbb4ec31eca89930a4ec6095d4a4b6831d4314f46c8789c93616ea994b0a10d2324a95542dc8d93b2ca2accf14323616e50d2d2922ac6094b5d507)
(k 9 29 0xaf41c608b748434457989182aa8a736a4c4328bf25649c49d0d1130aa95e4a84a96e4ac21c9f12743425486a1e1423c8bf05b89b2543ca0e2749908d98e434b525a0cd16a224458991211549d8cb5541d55d16e0ea4f844b4a5343045ba1a2fc958d10ca9484a8c724e182948d119a5bc2652b31e2fca08bc98f2d5650969390912b45b91b25263831c9495e2ce969272a62aa87896ade29ac79a212a4e48d96515632c31d2966443d4b065a4e24e8da1a2e24a4790cb4ac5f94a0c75bccf8cd1a22fc9590d45428418e278a70c71fc21c8f1862343048b1a211a21cb313e1825d860a960aa3c860875334564bf5541e49921e2a42aaaca5a60c9d94b2b2838992e218e53d41256266868a78aaa4ea38638c1a4eb282ca93a9ed285085ba9e9b8a68c111e4ec938a6a86264a091b0b723455a7e0932dc4693e0a9304bf14d0c129a13683b2a2963b93325649d0f14129a4ad5115327e49c3b93b2ae8c89d9372824b49fb0a4a89693330a43c8391b15621e0d54d11a544d293b2425686c8ad026c4f31ca12ca52c284b31374ac24e63a1a15a6684a97e14253ca9083a9e4984584a98e2ae5f8b325652d2d0ad16e4faea0ea6584990f2ea4dc9887727636450d2d08732c2a4498ad1b22743f9592ca30c3c9472662349395327652c658ab14e21d072a22368c8939192ea4ac4c87f18e2b4bf29450c4d8568ca91e53cc193f2964ec55a4e2ea53d1b1435ac236a09434dc46d8f13b27c4fc6397e17665893aa28a9922ae2a418eb38528b74fc9894125229ea98baa1a1743458d292a686d10d1545a91b0890d25f92110715a49ca496d16a29a9499a12132431c2a51315a41c6694a5b52d1a616e2bc8d0b31922b4658bf57446c658bf08f3345085796a1d43255925a2829c8d3454cf)))
(br 97
(k 7 22 0x11e31d6d0a149c9093b272434658909821325a8469aa21e5d8538fe16a5b8bf0c725a1aa3050d2bc5b4355272d62dc9d9660cd5b4528b518e32d2b1471472dc668cb2964ec958af2362fcdb0d514a4f4a29472ae2d4a58b32e254c15e839a24343f92b24ea1a5254446d19)
(br 85
(k 7 28 0x1070a520e24ca50d25487513e284368cd2422d457a5245414683a324c4a48b18d327e868b3083a5a8189497e1650893552930420e948839372069089ea4e2548d0949b64349b8b322a49c9912712d41d3312926e958958949512666d9372625248a9191b22cc93a8214f41c36c93a261b66a93134e61c4a57721a5bccb)
(k 9 26 0x11b0cf05296e1c45188f2ec3aa0e43465915139264598c108c95227c51ca32a6234a78454a929c4c881aa22cc6099219244d312b24cc266294a2a7e4b4a788d13a5ec5d8c109fa825b9590af544bf0455512f627c838a72ba4e45ba7e434519aa2325cd430cf4844fd2b0c72ca0aa838839432949d843a4e2fc2851b04343a98e1ec958a3152594a12dc4fccb1211a64ac9b8a329a49c8789092b1265945695e12e24e9d99623659834d0f276869aa0b516a9e96528231d3f46ca689f0b715e534a389f2daa797b13f34455d2116b59c31ca3aa60ca51cb6aba27a9d8a6a6e23622cd51871a63550d0a52ce54cab8d513943527032932224689850aa2b4648509452945a88694527e484688b295e14a6487b32c43527057a4e34cd543c28a5486511a2a65293b19616e6895d1aa838529272ae14a8396d10f2d45ec9399619414a34b129699e0653048983254b1821929f92b33a1ecaa933272584a6a1eb6829a1944543c578a52664c84e56d21c0ca8798914a2bc4f84e5132964fca093332c95a9e0c131d472a40a11a4c1154154a30af1d45380c2c497b25a5945498e5b93b09914a045272b294b28e2cc5d93b5146954d2ba3242a8750c4952aa833c5093314e2dca91ed1b04c8c489f2665044c99621cae92d2762dca90451b40cb6958916e5743d89346c114c91125f8aaa863541742a4a51324ec658c135a65c518c90c9154a08a189314632c4d899182c485294e14ab28a18ea0cb2a44f94728654c9d8a30fe594448bb1421a21d4550348ea6096e12d2f654a1e1324b4389951a2324b288914629c668555b425a5d8ca3550736d29)))))))))))))),
(br 123
(br 130
(br 125
(k 9 31 0xcf1821a62cd2724235c9a9370ba91d354c90a88c15cd990a124e3c8909275e455c6496e16e24624cd526a23c9f9322e624e6aa8a19228a6a9352b449c9b94547c16351c8f90e4f46b99611e9d8648cb2a4564658b32fa51c4f8ab1924d4d48ab96e6653115f027c639366a9ae24ca79451925049e95925621c9091f0c51562ec4f86347432c9916134c469351524ed4926a4acb29412625b8bb23a35c6289d99613a6495f11731cbf88baea2e68f865a962c45989f19e2763052315649c36d37292578688ab8cb36c4886d2566a4598cf2b231c55cb7156524cd09aa6238cbe89b9821544d49e94119e348870fa5b44856f189224544990c953ccc9592c22aea9945131244a484d9aa3121a4538c929236c4b8c126e34c5d83f27e33cb09531aa664bd0a715e246649451624dc9a8d319a2ec678bd35c1a25799617348c4853b0a95043556511751c45d451650d52f4668c50fe53c908af2e632d591215e42f53749d4316f2b654c4ed2b2c262c9b8b32b26644a8aca9e5241c657a422645185b99631ca28d50d5196304d71431172a4558a3166276908c72962fa9b93f28e312a88499a615e484b70559364fc4889d9b652ca798f4ac34c56aa622e4ecabab29886b93b2a651471a6a9c863927149514a79531274aca093d1452642be93b1224e32c7f0579895245b52332e5546496116357cbc86798a2dc57d4513d50448d5111749d1d09347c5cca18cb1c628c4c8d5246254598b72c69c8a48c735d1b)
(br 139
(k 9 29 0xb74c4214d30979aa9d89397a2c6b785dac22a41ac27cd3274ad8bf14247c17e2a52732c34c659560bb49c488db23c514a484c922598978b327633d4b0565314ac5f859a860f669aa606093a9892f0f21f4658b711e52ca9859112264b088724c17ab0a460c11aa33c5ba622626d923112264438e60a931293a362421969d87f32456c978d531c272a194928e57c939552b25841ccab06d8cb354b091e1591cd6f0db196a58b09262862ad4f0a49765cc6d8cf31647c4ed6f48c1265f8939762dc29cdb14f4ac6595746c53cc70c6a365995e18e13136c9116e21ce306aa7a2a4cc9812ca4fc97854aaa27a989211815142647913d0914ad490959450f22443053d585590d525e2bc5657532432c2452f4ec3046a854996ab85bccf8b6aae19263a92584aa94116e17e9d8c4a5e5146295f24e8da3a1431314bca58692822dd8930a2caba864a3a152b589114124e4aca79850b22846096546c594ad1a20925f48914319661468891236b687914f262d48aab022e2ac897a8a2ae2ae958910fe15aa295318e1a655855a622342accf13e2366494127ea48a28e30ee31c3888d91e2a43f8549964bc6089f1492ac65ca191b3142c4549a612b34d8512b236514a196e9c99a1710c92dce3296664d49412e647c5053b15e1c6c087192626c38cdb2462cc13d324a2b02664ce86253d504a197546c264978790d255c6249d584332448c70f238cd511f16e6989d94511e2ccd491b3026d45dcc0a7a504ba9612aa0af46d4f05b8b69885b93b4bc55c54ac618e38d354e4224718d32722ca6d8b3564e1)
(br 104
(k 9 24 0x4dc6a85b52126a3e95e15e6a85b4af3244d57d4ec2ec4c9b53165f4910a1976a986a9360b72656114924c32c9b96629295826ca31221ec6d8932ae5251b1432365f45252b26a3249b89327e54c9da9e1b61aa6597f20e4649a9752b62ccb095312b46d8117331c16d21d2734c13b2a4248590f231c598fa1042bc910aa1b6244638b32a6a4971332464649c604f8a907a254608411929d8a8b521aab691b1665796118e54c488cf1cc23c3253b2ae46c678a093b32c3d96316631c398e31b624ca4a8a0792b4658a935238cc88b712b5c49786daf24dc9385893723654d4118e15aa284ecad1442b4c117958446551189244cd13f0b74ec9388d9761c69792b26e312678549661412a4c716523e4ac9d95317646c979c51126747911b2a62ecb10db0e624d990fe1dc4d87b10e31c9585534c368b32ae2ed4513b286644b89511622245d52f28a124b09812ae9a8164a33549e8978792ca544a2961236668a88d5246634ba9470b25f4b296d3024ac9e844aaa5149a8792440a948c8d8951552ceda90a134ce9812ba1242dc599321c6b292b0994d49e842a8a648504b290a11b6048392f1355e49931226aba8cd1653245d8b1464e1)
(br 83
(br 181
(k 8 23 0x629764748d89311a126698c52922ac9a90e15212a649c22aa668910b726c24cb10bb2bc6b89388f96e236978af13f35c6996605f4bc5b8d329e2bc8786527638c2bcc911e658d509388f23a6045090f08f4ec3d9591aa5d8930d532c0d25491d27e43c3d9c612349d5312323a28cb70e315e4d8c684d9821fcab2f43846687b0c62a4658d31c61562ae9c8979922f48d87099a9182bc66a5e2ac9303daee25e559aa2ee17cb787f0f65fc878af69c334708d715e2ec32ce363c38446c9b1a6af98e13b0fc9f84988f96623c51818c8f50c5b80fabe1ae6a8e3136386578a19a61189da560be2bc6053713738c5586691e20ea286293635c6a9210d716e8d85b8af4743d03f13f23e2bcaf94b28646c50cd70f47f08f9c235c8e92126eba84791d0fe47c5783f9aa272a58d763cdb)
(k 9 34 0x2145088920e4e44c8d31c610a498cb15a304588272a29c21fc8d8c12ac1126d8da18e3b8264d5196514ac9071c64e4a19212a64ad770c74bc3851d11d17650c519531c6564bd13525634cb71530875749d8e11cc384638d51824f831c9093729e5155d1b64bc9b0c71962dd310c72442b4cd12b2bc25e384e318a1f44689115e2f44d8d31622ec4f8b72466546d95213e2ec5589b1222bc548cb23648c5e97e2da384b304853b1565d4b0aba2f45686996e48c5191d17e3344885b9361a62ecbf8ad2c21749515d46c584d715e2e647cb313b32c97a4e06a9ae24d5d0d534c5750715a4e4b086daa649c5992f0b346c5785d97eaf8919590c731638cbb88724e5649aaa65ec4d55d136272a488d92f41c28c9aa76156584d308d9921c6a48d7136a186ba422426585d870a46594ab88519626c8d89a966474b70e1182564518cb19238c9d8d311a50c5b9aa14b4dca28bd9572369d89caea1390cd4ec6a8af08d430fe2729089da6a35c2dc5d5434c4db5e417a719212ba524bd89b2ee47c938a5a8618f4bc3246a9c649c5685da0e50c5985499626d2b13d2a64e4aa95d2ce35ca48c717e8d8a191b2dc25e9598116e9a8499071ae26c938cb23e2acd310f56418c8d8bb57c28a9593910f524ac95d1394d42a5211ae15e21ccb06d33e4acd30bd46d3b13929227a565852a22869d92114b4744744753b16eab86a8d335c4bd1b48c31c668b31c621c9e92115e13b1a52b14326c595370ad48c2649d8ad54c2b51d06693e5b85496d23a8d824c6935c27c8d07f0c51362649111a2dc699391126a8355231732bc2bccb13b41caf89da3e2dd8f36d87))
(br 76
(k 8 29 0xab2a432cc728624e5e8b314f19626c5752746c9f89f2a615e16e9da4613a26cd308d98e488aba6a5044797a524508a32f21ec4e89715632c8797b13e2fc698c72ba54c9f8c91667186589514326d4505e8af18e3189da4647cab8a0a7e29e978793020a948c32c9327e544af91b0d638c9d8b312b4bc0fca8aa617a69ad6236514b092f17e5ecbc96712b2bc2547d2a227ea08a92dc4bc7193e8e84acaf0714d43d89713e5244ed4118e1fc4791b2f654c9f95d36c1525b8911412f25f85493a26c5884a98a1a44bc519392cc4ac5488f27625d1b0c9284324af13f3540e62bc3f9561664985f0b318c4bd7711e26c142398bf13a5dcb29070be23caba7e1664389f0d534c4f4a911f5042bc548bf38c5cc8785f27e23ca588711f34c578e32aea78918851422bc8f91b2dcc714328a5e418a838332d69d97513b46c3d89b2c216eab96511a1a4498af16618e3153936ce1)
(k 9 30 0x5751b1b62365e9990e22364d48913934c524cd0bd32c10e10e49843ac64dc5d14909225c6917a17a468650771645781086a2ea2fc9111b4e43843493a0454c4488c4aea574b28e229e8c9520215245792f17e2dc54d391274d44e4248d25141c5190a9234b08d510abc8bd41c4e8e314233c639552ae3146b9812a2232214892b232c544d523617a48450a92292354b105890e5647118919e5943494927e24e6a92b1c208949d5926c35c938b151417a349531c2b089d88fa3a2a48d9432c25648c89b2724bc096a39791665644e8950ba2dca589149ca2846c8e97641c67aa626e6386b9434d4718a48912b29885189f95931c9c8c51664bc2a44496e17547d35162236498589aa70a8226a58449891072314588a32324e46a95e23649c58d3725e668938e12c22c4468ac9aa3c85185551b31c6696720e35c479432f654cae93f1c24d42c4d30b12dc34c890a15e42f53b0d348431c5e9c60d22429c9961223c88e8cd18e156698639c211e5889c95d2f4678a0a362729585957551c50469a322ca5b49a95d524a909d97a1ae2bd4935432c938911c62246993b1c2aca9e3e8c9))))))
(br 112
(br 106
(br 156
(k 8 21 0x5f82a9623142c457a6a55c3e820d0328c1f4bd11729c2fc5793f22e488bc8a722e718819ae10a0d26996e15e2ac40c518249412ac95841a6a26eb2862a5e4c86935a27a5e857a2e0ab1643e8bd2842f4b70558d30fca72626389e83f30a6b4369372f2114299730468d2539313320fa3c976428990ea2ce5f85d92638c4d8a71812c448cbd0cf51c9f8870af45c4f8a8856d6748d2b09359448c49a3e23651c91a5e176214b70af1461763b9431064bca287f18e29c4c8e34d4d1)
(k 9 27 0x14718e11e38caf28a5c4c08a10af4d454455a3e13a58ca291f2364ac8e95124c3449d8b73445e89da8644847c93923544491622d46385922e27416211e5d9a2164558610af13647d1716a33c2f4b718f09b12c7189327c11f2652331d412da11d17aa894324631c8b89d0b29596508b8991ae448b52e23162f4d109a9e8a0863aba5445ac9f114345a562423c48ccf1422449e89d1462bc719350fa344628bd07d089274a28911423142c8bd27a638d70d12ec3444caa228a1e46b8bb276d2a0616a4d4578a71c616e07f146c4a4e4ac9e8a125e4d4890932444f58105397a2bc590b104b34c7905ea822e90e4dc1a21421943e96a9a89b15e4bc5f8c523a15d12e9a89a8da2825f97307d3443451b28a28a4d4792641763c85196a26c9789790e4fc6b8264d1236678d314e2ac508c554426c4ec818f22ac9f9235ac4682865a8c71562bc628a717e35c1f4a14d42651f3125cc2a96b27c15e4c95d18e26a3e95103a234538610a40a34d4b509f2465f87d0bf2bc2d4bb14e2822bcae93534427ca111a2c89d850a062e84f868aba5baf21792fc6289d15d14327cb097325e25c27d4727a48cb5032a6a6242a9471354f4c70c718a2ec958090321249e8b71620a4a894e135286ae86d2240da5a8c513531c5b92753c2ec4497a0f22ba34c8396113638c9597d1462ac6297340c0da9a97a17a53869a8e16e29d2314b31c2285a8b219e284428630b238c991f421c479271034bc59c9a88363c6445a92f12621d1f048932bc84c98a2dc4e84d1630c4264b1505590245352642ed171621e44f4bd1a466531))
(br 131
(br 142
(k 8 20 0x624beac643a8226ac793715eb09521e4126638d323e2145093226ab696528a132718a0b2209f2d46688198aa889a92b32a6143487926e4ec9e95517ac08c2899256654c69350c7256be9652da18ec08818e329cc9031d612aa174a9122192c095119a3143c8b136c2a43253524e46c9b92f27a244c38cd162284d0991352544c0aea23627a81881973264664d31451369f8c7322a78638a8a264ec31ce32c20c92ac6289f9a635c6389b40c40d1b0a705d324db0a919a1672a5415d579)
(br 151
(k 8 28 0x2065044a89f15249c2f84aa762844d45393b19e2a447855a823986316218e5e86d8a92763d88717926c31cb709ba064aca309d91e274d1053a065cc3992b27626ccd09c98ea78334ab16e5a82acc7146c186d8a3312584b79451033345aac62063148f8bc9522345886397a11ea08a108f8be4ec938bd1424f8870a91626792b29e2d439a8620631caf05394113627cbd0b72e66899910a0fc2f59f26a4fc879450d126a2dc4c96a1a24e85187313617a1494f31c29e639791393445b8aa27231c2a4c92842dc5a95e2ca2ac9d8af16a669c616214e5e8c508197aa091f1422065ec7d0bd2da9a8cd10326ca78b515e4b8d7)
(k 9 31 0x16e0c54ac2dd1f1392c446cc936c4ad130d12d4554a915e2565f8bd12b56451495a7e1529b85191b49c6b88d8a79a27185895f13a25c4f96b19a3249b9512ba2d4718bd27a35c539552b28182f88d94f18e17c8f8d32b22bd3911f59c47c7532a272a288da6e28e59ccf0c714753c6499515e564564cf2cea188d8d358cae85e85194712e8d9572b652cac96b2be18e6989d1032a49fa262d647c578d731259cbe8cf2d440d511531392f45785316a574b7028ccf16e8d8632ba27c47cdb14f23e559590af4e4b393f28a4dd3b057a3654ce30648bf2fa54cb1a765853d0b5aa62765b83908912cbc959192192b289913b3448f8cf13e2bd2750455cb68a9b3a36c9ea822062f45d2ca55d7506115255cb2b62332649a114209d0fa245752325388c8b72d42f23087d122514508d116a2c83e85d1424f4a29a11542a5b517551c152bc8d2179185910b58c914e28cbd93b2562c435604255510e31e455d5d1192240a940d7519251c4655719e1b66283e9192f4b293b1421e4588b52a2248448a119224429c355641520d6574c727e5446b88740c2a52b1262067183d9a62fc5b86a45a8d71b624cab8a72a4488bf0b65e881aca2bc2bcd15841ac9594b2760cf504ab143514245530a92825181f4ab51c40c89a9e15e2a810ea08d651cd34e425c18e33c51a868185a84613a1922c8ee1b6ab84ecb71562d8a089731431c628d21263e85594204b2d42d4ab1793246885096e0c938d3b07b13e8c83d89f36ca0836ab22b236d570b72a4256818ab5845faba20638caf0db2564ec4f95347c44c2accf17e314818d3142a38718a90a3344504db28a2442acc50db29c33cb50951a22a467959206698548d22fc6b26535)))
(br 141
(br 76
(k 9 22 0xc717e17e598ab2064bc6d85f9c61a24e8604c725a57855a3e1035044985fa7a6042a52d0772ac358db0d154440d450c717e3443c981464210fe18e25a688bf09225c508b116e448910819662acb395b23e38c2ccbf0beb324652b1220852bc3c9a22ae515816341994b4a8b4e18e2745aaf22bad49610fe2446498a0ab31c898a59c647c4685497e36c9d87331a1843c8b71031fc2865796231448a721a20af48c2f98e2fc67891849a8240c97aa625aae80c26395e31864943166274628b116e18c344952f253d8117d26e958a0895a5e5756505f8ee18d3b12f1632ccae8cf36ca311a1590e24c9b24ca08a933ca982ea5e27426c7312e18e418ae92b28c2fd1d0bf28a274639921530933445a96712e274b306c50cb395318a31c4b0598d648cad96729e25c9b91f11726d030cf44c2bca791d0874bc45cbf38c45d3b10311f5045985497e2729593b2ac5ac9786394348ca99670d65bc958b123a4ec630c90d115e33cb318a31c4187f14128a5451f14125e4ec4194615e31ce336d73)
(br 139
(k 8 24 0x49ca195226c9789335e6a462a822fc4294f15716a24c4894f18ab1854a766949598128a16e0c553c5142bc8f50c53d2b21c5849119e176b18b9b1e2fd39023c891432e69e891624959452742469c95f0ee33cbf850aa62fcae97128238cad95725e49cb992b16e59867c6289b3864ec508bf1622a5390b7594429452e62d4ab9952ba5c4448f22e6152a0a3a2722724985d10a6249d8b528225cab89d2e69885055706053d48d751754c448d9931a1422147f0a1474675450a2a822ccc0931174c9)
(br 104
(k 8 28 0x9ca062f4598892b644ca791f24e03d92a2d5231527153d13a1149b92b2e21126485cc9cb124acc693721453ca9a8e312978c49735d416e9189316a5444889d17a1244299911225e24d895841e4978979122a59510317a3245b89712a26c958b52e6654b889d2ea47caba320a331a55d89574112978a39372144987d13a2d49d89123296848ca316a634ab8892c41611e5791922fc8c889162a2850c930fa25c3181528e12c1ecdb1752c41ed8905f95231c5d05d06436c5f8cf16631c36ce313a5186d8599262c4290638932a4588c496a15436c9113a2148f0669622141ec578b50ce51447885245190291d44644897a059214c91431925e4a28c70522f4598752324e4b70429522fab0aba232272588b513a272a98a20a992220ca30ea5c44a8412ba3344b89b16e5145aaa20a91f41dc5d8bf23e55c1eca9214669450ca16e5a8750a92c42c46493a2486495109236ca985d0af47c9b89d22541)
(k 9 38 0xa948ca8840d2f18f5f449a724c423e0968af0d59913aba82497a5486904946431e5e90a5145d4c50db15e31c31d5d1663122f4468adaba5494532436c4a851912514234bf23224454cc71742cc548c71262bcb29755e4152a18c50b344d390c713935c7184493a13635c598e32a42a48f08f4642a44799e19d31c578c911266a060fe5e8a31561844191e4c42f8549b635c67817a762348f853cc723e33c770851563485e92e16e4d93712627654c4493a334628b10cf9521884c49b8aeac25485d29e47c58b520a9276ae92a2a6a881845897a9c8638db24427263af225a28c2a52726231cb305da725e40c72ac3d8a3124bc97d1c617c469521765885591333c4bcb30359526695d40c7d50440c26216654d412a47d33a19ec483fae22bc5fa3a20636c8c89316631cca98912d48d67031d4125e06148c934645593b0b318e67881ac228224c9d9a90ea21cb692d27a544b09220ba50826c0ecbb2e647c4998e29e5581d89311e5988194638c40c678b335c5f95215207b2a5230f2b38c4962076282ae96e08f0ba47c489432a4598a11610ba614ae8af0a25f49d8b712a1d53d0c211e54cae87f15e47c6b8b323aa09512f4b513112d27a544b52725752b))))
(br 151
(br 91
(k 7 15 0x15b3124f52b0732b62a97f4b49396315e59487a865142ecc18951325bcb191f4ec9885489517a4ac4c8a29a26d8359452a6a389192b16a344a386b2762aca313b53cc90b62ec688b62da2e5ac16d3b1aca78518af13a2a8a0a6a4fc1323595656c6252b0638aa91854a62718b2854cbb4ec97)
(br 81
(k 8 21 0xe626e9189194e0f61d49b8818c51762f43aa561ac8783d94e638438b111a2069a93a1351ec81863a562d4af0c735c2ec9f0d120653c9886b15b14243c4f98e478971032b29d84e54114131cb688f2a61d44f8b11535ac11a4493a17a4dcd10c71a295829c3f0968e6598d128e43c4d897264db0b89535cc4dc5b0a71b63442846d93b5cc3f0b696354d0f0d14d4891ec950fe2740fcc70d143c2b88f0ea234508aa10a31c9909c9b69883b8d62bc26e4e45098f5cc54c5b03f1ec29c550a74c45cd030d659843cd10ae53c98843a6e9584c83b8853442a8af17a4c49f07b1a25a9c60db16a51cbd18a29e638cf1ae1ae91871ab20fa4485499229e38c9903b9630a126e359515acca9314acab)
(k 9 27 0x2e854ce327e40c9b85d966166a590e16517ac48752f63186286123448cb11892a64fcc90e327c2ec9b99e14b3446b16b0e34fc8193615b56443cc92ea314538cf2962bd171572b2988679371c6314318a715e9d853d3b25c17a5a9392b2184628a799e2243e93112e324ab09ba06a3852ca1aea286c392318725c554bf95721e8b93702a4a72322ad8926e48d8f05397a5e4550772a68f891891a862ae0fc4f8af38c9b83087d26e6385e8aa12ea2a8226e58d470633121c65e93b13e2c63590f1034dc8f864a8a0b3206cf9892c42f6a1a8e6885591f1926544b95521e4dc9e93922e989b615e2b8d120663444b3a1a4564b31526392b21e4dc3f0c921c125b510a4ec4f8a19370b61fc2ccc725627c4287d29e6786485987e29ca89565140526485981f95e4fcc70d218e4293b1225643e8ab38c0b331c7187e508344b314e2ac549360db0fc599621661dc18c2bcb308f36cc70fa2243986395626a5895927418e8181f9c625431cab2764ac9a96a1711b65643f14226cc506389b2ac588cf3163142acb50db17d470c69c65949d95b23e4dc4389b1370af2accf0c923c33ca109129c879451353142ccb50c63588193b0c5166a193d2c24645a8a129e56c8f86d9564b93214e1895849ba461b63195b27653cd7)))
(br 91
(k 9 25 0x15e56c9fb3e0d115e58cac95f17a3585e90f2f228457b3e9a89aa8e26a4b4bb96336a53c578db0aa38d4112329c2bca0b122aa4ac71a7612b4ed451452562ad1f0a34c44acb296118a2fca093d2aa59caf93f28e4c4578d5a761c69198f16658c6ad1f45c59c9931d390b34fc9e8c4a3a958cab3e23e3d891ab62c2a094f17e2822fc8f12b2ba4d847a7613f2724645f93d2ce5ad5313f4ac5e49fa762ba4da260c744c47a8e14744c254551614d4548ca2a64ad310c710f22e6255329e1ec4795b27e51d8b16b2564f4ad90f0b3a46a994f26251c9d89f5bc23295a8a14e2a64d51f28a4ec3293115e26cbc89598e51cdb07f0472bcbf95317e25aaa8a091e07d4ac9f12367c4acdb16614e9885f5352824c44295545c3128b9231232bc988a317e2d89598b2a62cc6d8bb4fce355c4d434c9d1a226aa286296a1323448992a11f4d4a709d9a62ed590c5106a08bd09ea7644c8f0d12324ac55d4136c5f4c495313e718a282bcb550495a4e26c4ac899662262749589b3065dc938952de53c698a79c62cc5784e9b633ca30479a6a3812a6892b18a56d3514f23e60c67906514bb9590572d43d8e315e2644d838d3536c5053113557cc70bb0db15931cda96b2b64ec5d8679461f868a8e28ebd90f03b2d451c9b0f608751c4e8fa27e324bc8aa07e1549a8bd14611e9394e0c71a46249f95f2562a48c97954c43c7b175564a096f24e4ec23ce3575230bb1a612a9e9352625044eca909d58c4ac8f9661a2a28ce85843d262a2b3249c574505355644ec9594532457c87ab611e5949f8c4a4627ce345d43)
(k 9 31 0x13e4ac5984b0af16c538d70cf1cc1748f14726c1ae9b8f61a687833c5e8c913a9a9762ee4f43449588323225c5ea6a6d863931624464a088517aac86ba4e26e34c5787b26215ed790f14e284b78850ba2349394f11e71829c439632f2324a097512e9a9131ae2bc678db11e40c930850993245e8a718a35c67cdb1372bc1cc4799e9d856cc721e21e6b81d48f1ae6d89b1672ecbd88c8af33c43d2b0992342f29d9812a69b82e96f19e58a4608196658ca948c5e8790fa254a793716251c4f9a2464718ab11a684b29590149a24ec8994f17e17e498cf13e2ac07b276918da2f4a902e95246453cbd1564284f92a5642f5470ea0cf51cc493b1763447d061234464a993b25a6283e962a08a106383f48c5894e091afa1f4d0b620e6b596534627c558e34ac28212a688c513e1643a8490f21f97929e2845887d089a8255a6a03f15263a5628cb69172c6312c08690fa2544689f2cc2a46505187e9b82c66892b48c3296513e5f85f9625640ca638934d42cd450b126a246598549b654423caf2ac1465f8af4ec2bc4794f27e1525987913e634428a317e2ac9d87d2b2244e306d09f19e45ca78a70f61f93b1620f64294204292a2cd9f25a684468a10925640ba428b20c28b84a8f20b24893b13e26a2298a048cc70fc9b98d27645ca90fe1e44dcb12b22844b4b326a698b5850d4119e54889a6a1465f8c51424ec2c65193753c2fd172b2a39322262ac6396f17a38c2649f0ab2bc5f8a98cf1592ad2b0c536caf863a8e2569f862a1e14140c9f90f1762f45f91e29c2fd170bf5148f93719a35818447a462ee818e30db4b44b53b0bd6246288ca9e684ac891a5628440ca70d116633c5892312251c36a6a2a84aa629c91d))))))
(br 109
(br 76
(k 7 19 0xbd2f4912f228ca89591121e45689d1aa5b428c4b55715967c4e58d13543c568a90911492a5410770d623c8f8fb0b228d5132c5646a941152104c90cb0a923c23c6312a6083881ea6a27c545411513241c4bd04111c4b4b134416f1c53526e3528d8852b223e6a8518d526e1e88f88f10a6483188e1aa87b022a216c16c3888d8c64883888d91a40ca3946292878a0a5a0891ad351f41524344e95955c8791f2dcaf)
(br 142
(k 9 29 0x14b2924ec6a5510468d86511b22446d450978ca9b8658e34fc38c918831a6244c70c747c26c449560fe3344d96f07f4bc2b4af0f215e6486590ec38668a918e4f8a88631a6174628691921e8498249120fa2e83d92a17a518510aa092468350cb2145f49b03510a6488d87d54440d7b11f34c46ccd07d197214bd95111a0d46498a5654105594e2b4649622de4dca98665892a28d8651c638820ea99232a4598cb25e4ac568791c646ca295918a1525896e0cb2c46244289b0aa18a4897a18429cc90892dc61cad09b5e4698710f26a85386595654c9b8213322545b91b15e194610cca825557908315c504328570ce368530e221441c4695316e4ac3291b0cf1747d06ba822bc42992484979521e4ac8d5114608658b72064ec56851d9f46c5852f2425542a44192b55c52cab94e31c9f8a095547c40d4511f3542b29792b28a25c4a94127646c6a8ad19a718ac8f215712269441865ada8d8c70cb47c5689b28a23e6a8b5a6a38c69a9211b2a44488d18a38c669928b88f8669123243249f1973045494927a1aa9b95513725a55c668bd0872dd610ab98e5b4af0a28a916e2ac57a3e6586327633cfb)
(br 107
(k 9 30 0x18929250cb091b23241c55c4b8af2448388ca5e12414d7b2f43f883a6a1665185798e2ae2283e8aa20e224950bb9526286593a26a2ee41d950e22cc2bca3324236648469125849c8913340c40baba87111a4dca909d664b15045247508911a11ecab160c7173305491634d49e8710bd2442c98b0f24bc9c8c935452458ada17a29258b020d51f49ca8a0a31661dc185070ca26c389190c9214ba9610c9514185351aaa08790d5305790a94c42cc5d8cd12a5ac2da4ecc950c274c50ca26c2ec7b11b5c43256509b2f43252f15f4643556107b4e4272588f225e3149113b25e28ca90d521461c5e859956658298a915e27c478651361fc3d87d12a214b0879272bc88f8c4a462ba519191434bc2457909d2a53529c5bc9a89a98e5544d9712a22869e9650c72f448d990ca52ca087331618e9f85eac22ac2c5390cb43408f31d230ab3146594b12e4ec3c85198211e5e9aa0d54d4b0a1e21e2bc9c93b4dc29d451391aa276a19412fe4dc4d9754c41e44e4a34b4fb)
(br 174
(k 4 7 0xd528233c59860ab231c5b8a9)
(br 102
(k 9 29 0xda8d96e4dc7d9494ec2c47d88a5444b455996292d482c4a94c4a282c4a9312b896120e2b43ecc1054a2e4b49e9612a25149c9071822b448ad604493e688951445144694e149654790c11d4051517304489626043ca924344352f2c241cb8ab215228a1361366587b2ea505491521965588faa6272968a0a464dc4ad1b20e25647c5393728a434a1a5e11a2923cab209b29c7d89c9a2604c897125a4c44989125e0eac495a0a94e4a49c50f66c42994120e104ce8d10cb1b4ba8ad122624392c5650b20a631219613b1dcc1524478a19121c414eb2a7222e225411712b42a5072c46912f464bc8ab84a8b89312c6548b123e1dcb688945c1fca70a1966af84f94925e56846aa215218d0708392f21e5487f0e2305791632b251443a3210d4bc7b07d86ea388d87711214ca8a826484684f52f09e96d55d1b2a4448cb1f62545b87526251456919122584688c21961362ca50c4491b13a624be88ba1a6094106a4646a4989594bc464b720e588490e2164368d12c22547d)
(k 9 25 0x23cc929cb2890a862b2a08429524e429cbd12a17a3547d0f213a0e26491205332c6a8a32be588354ab94e9a82a4bd11a354a187113e56832d1733c47c4887d2b260845d572dc56a6a40cbe89d16d5449693d12a0ea449551772f4978c4aca26a2dabcae2192a08544c96a43e82146352413a519621624e4b716d2a4d10a9121304649231492c4aa9411964b48f858a722ae4e5350c12ac2149d15a15a525373ed3b04a96232c4789a8a926e23c4e91a25612623d17162274c90c91522745b9b112a9e84794e5e411e24cc911a2dcad07d0c0af2539aa11a27a54a820cb1144a8b311e544149b135251c9e8ad2f29c8274388b10f613a7d8b311e348950ba06a9355246297d2aa23cd48950728b9822e6a08524d51f42c42345d2a43046aa7a0554d4ad08693b2a64dc4789d14e674bc91b524790b11f69c92212245c7d8a918e324e304e4b10da1d456a2e0c145c4e9221c4cc8530fa27221e40c69282ac85241fcd52aa5f4a08b718e8b86d12a4e4968921f6549372f24d8a08d518531))))))
(br 106
(br 139
(k 9 32 0x9385f93234c8d8a089fa3a574cb04b60420c9faae5944d50313547c2869395e161474c094714717a40c9791f2d626a0961b96b4749911d17638c4756b3424ac57982285990939362bc7911d11f1892bd355c45041f51d1749081fcfb23e18cba96b1353ecb5a3a32c5f85f2ba5d4b99411a659c47a0629e5ad2b11a2568d92127e50c4749591b1f62ed2711d1632069a88d24250c5d08e90650c819212964d88e895ad6a28e352449c5cd492824bca2843d814d53b095ae62ecaf84d9a638c8d9414c45b449c4ec71922574cf9750a1484398b18fa286678d318e5ad491276f4525812ae9182069a89dad657c918a190328257c63d232ec4d4ab17e31c5d52113516c40c7f1362dab195e38c2e8578c12c64ac8d8e3176988a39a628ea2a7213150c7195332a21c6896324e4746048e97a48c9d87928a5b85d8b71a223ca1819681a4229eab80eabe24ea58a70cb4ac50d0f1572fc8d87f13e13e5b8c72bc2dac0a4613a7d88e8fb38cc9)
(br 142
(k 9 35 0x3f1e429c591ae1c6488488af1ae2b5890524792d45b8971f4245410a399e314608bf12e16a718ad26429c890bb3244d4608b118a35c448b71922842c97923e7d89f8892362dd755041752647d544c08bb16a296a9825c7d1ccb88610e21322ec39a2615447caf13611f544c096124447d2b09f3142d4d70c4ace9e8265893ec1c6cc8ab25e27c5d91f16e35cc109914649c4ecd302a684918c10722c8125410fa604b11420592a61f89728e2ae9f92f11f5acc095f07d94167d230911f63045512b2e24bc9eae6ac8538af25e47c6783918f16ea78b5a7e34858a4214f1f4284b5282244578cf2ce2b4448a717e35c51ccb15338c26a9b8932a649d3b2ae2ae7d849a3615e4ec4889928e33c1c8a110e3485a8e32823ec585270a326447cbf26a34d23524bd0af8fb24616c9b9125f464c5191b0c63ec990fb226a992102f53548c132898d23ec9591b19608acc957242b387d8b20d21060cc99236124c518f0c121c9097903a29c4847534c264348ba9f62245e897a8e4dc908aca462b48d94228e5645ac8d8fb48c1d52b1232245d8518ab9f69a89091b1464ac93196091a7ec99a6246246a38cb0c634c838ad26250a922be1124d428cc1564908ad15e27cb70ad16e3ec3f9926382924d4ba92313e7055928a5f45256130267c909732363e8ac8c117a27d99392142bc8ad31212e10e2d6499a628c488632ce0966288fb121a64ec3faf223e918659c62fc184711352c612c5195e25e28ea79364c85083f8a117e2ed5f0bb1742587d08926c21c4909f0921fcd716726ac485e5351ae2be5087d0522c84989b2c26996a14f564c497914507d1dcab8ad13e1365f84d9820964385195e4c9215440f29a84c8fe314c911328e28c918bb31219e51d2b0cf4f45447928a32c2ec5651f55c2ea4f8935fc504a29535e448c8f9475244acc913d18a8d93b3ed03)
(br 145
(k 9 31 0xe268838c69932164ae95306294327c244bf23638c2a9751a6a48a149c3ec4d8af56424e4dc5b37663c2fd4122491332304589352b29396b2aea484c88a127564710c20fa2482c8aa15926a4cb7a5e8248a498234c9a8d20790921a5490a14ed210b717a3458109f2929585183c9a2264ac8ab1f62dc6991f256b18524d109f485790d10d11e4730b6981344c918e26a1896044785f17e26a5789b1351f49915d6544d455057a6a51c5051f07d16451c9d16b4ecb9ab20992f4449892e64ec50a7a27a2864c9353445645eaae17e564790315352643c8d11655845093b2d61324d42909955cb989b5e43ec4d4991632f43c9571a4344345432ae15ea08fb0d26483e99d30e6544889b18a644ab8d13129582bd5911a3142c8ab15a184ba93d17a624508b998e3252144c2869a92b09116523e4ecab9f65ac244d104112214818cd12bc344452e61f428c68a8e189344678aa26a34868a5689862a6e1324ecbd13b58c51c5097317a3149b0a98d32a24d4c69776f54109f2d62bccf97325654d5913552462458a422928d85f94e9c8244fb0fa0ea28653853abe26a5598e2c22acc51492ba588cf17e2bc1f458a821265d82ac6546321e1fc678d224c1c8a4889126e88cab322bc589511814d4be8caa820fade97a1561925089c9223084487f1361224f8a30e25a8609394845947935c0aba7e0a126cb518aa48a4a6a4dc18d390b15042d47d97933c3ed3b17a6b8c90a1184688992b234d03)
(br 154
(br 107
(k 7 21 0x9c9f60fb2253b0af32c5589ca7e2ba3ec2d49f1394fc6254151c28c40ccb156b582d53b0aa50ca29312ba32c908c72821c47d97616a2d4893ecd097115e51446891044a8ea08c51822745097926257d130ab1f60612f47da763483685393a504c90b519f196578ab2262ec4b83e9624843890d33c3252f)
(br 137
(k 9 29 0xa334231c21e4c95e2ec559452961322acadaf2744508284ab3ec2a84c8af2c4b88890a3a7232c4e5451bd6d47184913aa08b53b23022b452cb51122767d85f8c75042649f09915e6785e8cb1c633c5d8b1242124308b52f20ba2b44491f27638c658bb1629c9a20b22ab120c20f627c993240990b56d66413b2646395313e23458b1219e7d96b18220c2495f1121e44e8c5192285590fb0cb24c690792dcae810f5ad4326424d8115a1124f8a31624c8bb1564ecfb0911642d54107da8e2b4149414e418e7d8d21613eca195d5143c8c494128a234cc8c10b21e45d0af16a508ae82f91f15d33cc738657c5ad455642ec1c4c73242ba0a9070f21b45e861192628718a10d22ac5d8c71f6244a08c5192bc831cb50c25b87d93b19e2dc508b11822bc504bd08a2a8aca4218e28c5d95f19e1221c5791c60aa5b9a243833c992be5e49d8a293b1462245f8bb11a2f55d0ba2725b8a09922ba174448658da5058914221e2964e5431425689d9392f2234498a115454c6914115d43d5915309327c20ccf27628cfb1cc325310a313a284579a1332112c1854d8314b1f69d941242435591831442c45b83933c2bc448a12f44ed9f07717a1466889f10638c514b71a631c608c513b285390ae85082a24c2e939224ab12109310727d5d1f62ac224b72ea584cf8d157c2b2608b12c26246909307f12643c4f8cf0721243caba2bc990699462d45b8b097a206448a10b53449d82ac991a2234628b71422745a85d0b253ccb0991a25884c8d341c182b09071a433c698cc9963c8c4a56485471754c47d)
(k 8 25 0x6c4cb17e0fc40cbb15a2dcb3a9e1c65e95e54c1032bcbb10338c55cbf2f60fa87840c5395ec386787d2d45b95d11f32d3b17d12e5c4558613122246485793229ca48818e352cae9374ac16a819274844ac41976524938732f64fc50d2b2969d8b1abe106a3857a5e2fc5b95314128c25cbc889192524a987b38c499a20e314633c5b8bf1329d89d95640ca093e16128cfb12b1f6574a088321a0a41c8c516e32c718ad1620b250869192485310691325741484919229c6888917654c7d98e2b23ed4507d8a727c5a93b142484d3)))
(k 7 17 0x21a31c9d886a8212295971584868c72565449da42256cc91b132262484af94323638c5b93d2a25794509913b0af2c695a9e15e9095327e594a08e328a9c85b53927e50cd706395664849c9cada244ca9451792729d9a212b272264af14e2729888933251c38cc918e5144c49b1ae4f84f4504cc9325b4a88aca8e48443979142a783f9a24849b96515a51cb1a72654484258d22b2648c52bd03)))))
(br 103
(br 142
(k 9 26 0xa3963584cb2a432d590cb2b46553f2422c450853d2f2824fc93af25bc29e9789922651895a920d230e4bc99514918518994dc4ecbc8f228a6481cd035fc4fc264519132423ecbc93f2a45f98919a2f44bcad2de504649575d425e958fb22634c3c9592462ccab96e14f1329597f1a640ca091317e3ed530919f654c4894f26e1ec4d8ab29640ca48d32262825198e14118a334504c71469185d0bd62426493256126a78598bb09924cb5036af22f47109312316a5994724e1dc958f229231517062932be8bc91729e5b84c9171665882f451d0318e45c28cb332e1cc5e57d1970f2919321172c46d113625991732063346ba7a2dcc2ac25c49793b29e5944ad2d1894c49b89dac657c5855312d2c650454d4724e14644d6f17d52d990b094140d231532fa2344c9612464dc40d415e4126c4858c852762fc9ba46326b08ad19a2c44ca9254853c5327a0cb2a62993d5045452b15a154988a88c530e2dc399532267d82b52b2923487d953256668aba2e2fc3ecd73251b1132f218e2ac5889b28a2f49b8a3a3631469979504509ad30216e3c858ab22b428c34ca78a92ac9b9450ab25e20cbd98e52c4d8b992a10625ab38a3136a0844ca932c5e93226a2c48d97601ca6a2764996728235c668ab2a4109470a2604126548f22c424c388af24e34c6293210e5b96a162908549494ad07)
(k 9 30 0x282a38ad4e49583f1a21921f654cb085b256284990d256426cbd31c1f6638aa18e504bb0fb4dc25629ae62b20992ad532e626ca88a1ac2154afad62322c25496d2b2ae81a54132a5b42a8792b25e4628b1142136ae9a6899630569926685e96a2c62f4b790346c2f51b2e65bc2d8af1062ac4d94b276595412d616aae88d9a22366497b2b259c9f89f2422b49aa4e0bb4dcb78610a62644dcab13927616c8f2ea286b08bf15e24e4d863a562562acb70478508c915e59a4e5b4688992e240c638bf46ca31372da28cb78c72b25849a89955c5049a9890e22acb084ed0327e4848f08f2f43c8c935c2725050324e4dc9095311e2cc18d450468fa6684c96a24220e9d93919224c8193729e5e84790348c33464a56086996578bd13e4b45d9950ee344ab89328631c9b8b3246515350a90a1a96a08a3a1a53c9d92135c162579271ae1329593f24621a49c959a24849b0ab12b4344793f2a617a918c92420fa4389a95f28621cb1951242818b310331c66ab2978549413121625a8468c29885f450d231965ad270934c43c9212e21622a65dab21523985e8b31265a848a8a28a56855a6a4e44c4d316e31c648132c1a761311c54334e4f4a49990c962c4e54f10a1f6ba96b1434bc32d0314f52c2ad630ab5bc2ad6124248c599270b2926284b88b726232449c6d1661369196d2762d51b12f236106648b331c2626395a5784989388da8640c918652ce2fc8f1492b446d7113b12a1e4b29391620d65789b2dc2dd5933517))
(br 100
(k 9 26 0x11289a8614e719372c62864c89e8e349c49c9aaf20c750c610bb4ec27a7d8b335c55819a1489f8aa4d4a725615e909a32f231c2ccd720697855a8e15758ca191329631c5d8719f61f6ac97327635d410d72aeae893871a26688a99370550d15b4bb94117a132ac92b50cb189ba4e18e4ac598bf26e1ec4795d28229c7dade2865bd3b25e2aca31271f62da6388993226abc95d113344b18b194926aab9711574ec19a719822fcad14912f40cbb8668632bc2a5270a09ae3ec7f18e1aeae8d11328d86285996e146658691121ae4b84298923459c89863a564ec2bccb0818e6524a594762c18263a462264ad6f12f4dc31d5313b2fc4bc2a4c71bb2fc32cb71061cd1b2645d814625e598c707f2dc9921c558bb17e7188d99a10e2bc31c5b8c12ac4f4d70ab32c17a97897a762acca95f17e31d1b0438e631c9908714f2f487236624568932762649e9371214acb685e9212cc5b9314bc4f93f12e31c5f9c65388188d8b72261cc5598e2365997f2a618c2dc918a7aa649c2b87326e35c8715f51c55cbb11b24c658e327627cfb4741c6a189f23e0c138c9e86d4bc3f86095615632c9d13b28aa48d49952a432d5712f31c12e274cb18e47d412e2196c08a299f2ae314a185f18e2dcaf9812e28d90f1430a1897a424e90f13b4345596b32c8e90306d46c3f8a198331c55c6886d2d64bc4790f23e4845694b14e4992309909798e8d87718a23c869592464d4a1966236b189891b2da32cc095913a4848e8ab11b214bb0632963ec9592311b242a1a4e19623cac89918e2aeaf96d15a49c9a97e5789e8bb0da27c6388e8af24e5b4a4a565cc2ec5786d0d646c54a7616e2ec46a3e112508c48921122a42ccb723c3045d08d1dc3ecad08f16e3081a51b25e4ec6386b0932b43057b12f5b421cbb16d15c2b49f302718718c11768182b52716e5582351b16e49cbf33517)
(br 140
(k 0 0 0x0)
(br 188
(k 0 0 0x0)
(br 139
(k 8 23 0x2844d43ec9319660427589156182b192324e57863ab22cc2bccd090a4e2e834499272a282bc9926c5053113b0989f646cca9272bcac8b32a62720425486913e2cc2cd5913a46c2cd45334434988d34d4b10c73520fe8d8b31421f6ac8c4b02142718aa8fb4ec1667da3e19958caf11f0873344d8af32c5d4d34740e618e8192b11b4ec4ecfb26a1763587da3e04b2eca70ee48c48cbf1665785d821ccb2ccb72dc8f2aa15421d591322aaa484c9222b42dc6248f32c5653f38c38d3528e1592cd6b09b1595249aa1a2fc2ccaf16f16f38c594ab26a504584af17e918b283d97e32c5983fafa0bb174a995f14e2ac5f8af2ba5958916e5ac245551556651b1a69389e85654b1f69a96f2c659c598e32e62d6aa843aa64eca08548bb2562b452ccb1f64ec4bd53282498658e32765049a93f12c13660a8e19657c9796e15531c958fb2e658c5793b2de2cd5708917e554a78a096e4ec9396f2be4bd1b474bd)
(k 9 22 0xa88b0a6a718d313d2dc1c69aa0e15ea086392f28e6584bccb20e9f89b8b719d31c9b14116e27aa385b98e08941d3f0722062244ed2b1a618e9f96f07218e2dce35ac38c504994d45cd21276a091f16e61c9f95f1a6154348492422ec558c11c438c59c7195e26c15e448a09c655c958c12365b8b32aa35cd096a25616b24c4f94726a4c8c723e684264692458904acaf276c491f3ec2ae2068d85bb52a084391b07f10e638ab8ab176a98bf11b58d610a9935584c49072b49b829c55a7a608638c116146c22aca11b5c49692731252ca38a9a823329faaa16b5c42dc55ac26582dc4915625c468b54bc57c5b8a724615e7d9554845bc8d8bf20e9d8b89425489a8e32262469e814a4e4ac52d3f0718d22a97312e51c0aa54d2f16e25eb994712e55d4f0838b731c59951162a08578bf1a632c718af96e1323e897282398af9612564f44bd73065912a08baa8e2825b860a4628cab12b16e7dab22aa2ac10eaf8731668d8b39765bc9f81fd4732c2bca30932fc15e8d8cb38c29cad0991829d8b591b17e55d530cfa468f8538fb1a62d49d93e1672762fcab1761566989a9c6092508d723e0ab4ac9f41d49))))))))))
(br 125
(br 136
(br 107
(k 9 27 0xa105194212a206ae88f2c44dcc509f1422c85bae2b48b50db30436d3f10335455850848b0a6384ab122f49a93d2544d93b14e2d4c188f0551829e86394618e304618af0fa254590d533c6684f9b626613698881a362f49a91d08d2ec4a9621461861f45e89513e508410a21c8508bb2ac4c41f44923a3089e93f244206248c71aa2f45a99510a1044a89115f3048eb0a0494f455cb29692be4fcc19750cd415850fa4c448a6e1d72c4558931464eca889f09717623cd520a5bc578c70c21765e8a8a7e182488c553c6c4334638c31b62ec3e89219a1688d0cd244244d513f3144a88502d1aa26c4284d94e27a508af18e608d216a2e658aaa0fe23426d3720a2ec4a8cf09b23c3547710346c698c311b22e4cc8e90512a24c6193f4f426d431e5491670c71765089ea1e24ca793b14f1aa5582e8d52d43142d4a113e414cf0bb2dc176508b5312504af0c536c698a08cf3345d4164d519a4142bcdb1052dc36c6930a1269d9820cf2847104916d1172ca23d1b26e11e4a955266a48a4b0a3342546ab0229ebe88b8b1b463686a9b625a53d6f10327c1766aa7e12a2d44dca7a922928d8d54c46153b09113636cab0ab1492d5352c53903990f0ee578588a32764f426c772466a443cb7149332a184daa26085250315eb686aa3a2069a82bcdb27a5e8136989824a8578bd46c4dc4dd0305791e24c539b66683083f92a2846684a94621c1fcc307b4d41b6578e2638668b70da5599218e2ec33cb51466245e8c32f22ad61)
(br 102
(k 9 29 0xac9868791f2ce4fc2b4368a71466d8afae221e4fcb296f26e23c619421b656451a5630a5c4508cf2bc26267a0a0c52b23498e0c51535455911a304ab069069262488c51a60d21e44e9428b8ac9416a41a42d46d8f2248564a0b0a5884a89e8d2c48a19a208b94e6d857cb143c628a116a22e5d8478479371828b91d2462568f98610f23c8714f11730d1b0db0d345ccb0db5842eca883191729e609c608f1a24b8751264fc12e478931e4169511221c823c608d145cab0c318211a4e8bb23e1d423cab16434426e8b91e828348c331c2345086896253c498ab0c7244a306988d23626c87962314a88610b14145085d9430d3344c312612a5585914638c639612bc1e428450d030f24795116a162698c70d31644a8c533d4904a985564518ad16a274308711a229e4c4a88c72b2314568955a4b70b102858506229ca1a2e2c48f18531c1b44796615630c614db32c59ca30a14ac568588e2105114538ab3043b8631a64789318628ca991b1c60af45ca715f4fc28cab0da3145d808966276678328fa2d428ca11174ac5b4c716d53d490b126e5b81ccc308f2dc8d93b10f38c4383d8d21c41a49106933c6385ba9e0e2248468512ac950478478f238d6314620c5584912630423e1d56325428d471634fcb685ba1e1762da58a9e12a1d4c70c10a42c9a29c8c08a886780d362a788bac630c8f90f12329cec92a634504a88da0c25457904aa46c48678c31b69d88b8b1a56062ca9793122a29dae22c653d690cf17450c9593f11e36c639171644cc959432766b48f86d2f25a56d0c4aa2b28828a18b298e154228b28fe2345b82488db622749f9ad5049531a4f42e85f57b2ee62446863a7a51c9f9752cab885e5715b5310479170771eca193a5942e89d91d29e16829c9d30431d7b2a202d23ccf524c9)
(br 97
(k 9 26 0x40c34c584cf0fe0c6a1869aee07933c9b11a314a88a39533065b851a720fe81a6e16e6d8638be5b431c3c8bb3124c4a18a399228c17cb70992bcc89051b65dc9ca5616a2f4958d13065ec4ad7f2ba26a6d86d8be2cc5398f2a640d6306d9052ba5245991b27a38c558bd4c436d512da478478a8903282254b19611564e4cf5644dc1a29b9a69d85d5370c733c6897713a1e48293b2a258c6d8b10c728cc78bb18a23458d1b2069184dcb716652c5e94118e26e648a3851a76a884ca6a5a43045892b2c61324dcbd0993442653534c564c512b2b25a86d8d318e46c9ba722764d48d9630a1634b49a52ae544489592da21c5389197633c2ecc516aa4a3e12e5645a96109758c34caf16e56c48d550bda569e8c514b0af4e49da8650433d3504eac626c4ca0611e58c4e4af28260c9a93d23e5d89585bac6b48a18538cf4e51b1692725244890517f5ec6d8b1a8631c9e9354dc11eb183498264826ca116a0f2698509aa32c1b4ad0772f64f46390515e234c10c6962c48b49492545b43685389f50c254c115e2cc8f88d31e9c85d5392d22ba6096e03e8d26084aa926345a8ad3326257117a0fe34c468e32d22c8658c111b26ca19920e355d354c5171c6a894328e45caa860a5a21c3989d0b734c52c68a6a12eb68cf11723c254c913e18233c9589f146818b28e334e0f25a8cb14b1ccaa871a5a23ca189f23e5787184627a54c5709ea6e2a66d869ade60cc897d16935427cc91962f25a827c5711a3248f1535653b1532de1aa958cf1c62bc9ba722a6354bb06093a2b4488b12ba2549b84f9762d436cd31712ae8185d8af4d45645111752436c7913733c45c4f9c626a5ea62136274509371921cc4c841a564d44395331d0f)
(br 142
(k 8 25 0x5aa363c84c8921a22c9691921a4cf1362cc21c9e94b2d44f93525a1a45ba9e286ac8968e608d99e43aea2ac598598d107f19e6489ea924d84d982132578318852be3142a65e936604aa8578372545a82bd49244524c11a20fe33c994dcc709909f31ccb01b8b526e3446a99e5882bcc72466a4bd9692921fca394614933c3246093e6d88d9691664dcc48db1463047d09b8b330661cb790352c51d5f09931c498a4a7654c554bd182624688a313d2dc6d86daf210e50d5934c1aa1aa56491a7a6788d13e24c718ab3222b25b9531465d9223546d9332ae2f4599632761cc698679922aa578210fa1e4588871462465b8cb0c72d45550317653834d492f24ac2b4db122624ac86789931c292698c7354245690db3241ab4acc70b552c870db32c2449a8b11822d4a48990f23458b13718ea98a49532ed1f)
(br 67
(k 7 18 0x688aa8d99e36c658bb32419231c412764c8b513b244628d30fa25a50ca89415a453c8d8c70d3264aa9691b6b6864b1222e15a6393720a48c558db312595392bc276878a796a276678bb18e22e2ec639531aa36ca38d35b5491231232564e45598e1b44b8559461243c8b1176584a98d51a62d559)
(k 9 25 0xa49694dc5e9332fa21e648c51220b15bccb2ae13e6083cb2222e9188f9562669f8b507b15650c698b527e6782dd6f4e471832c6889f1175bc4b9625d4a596113d4dc8784e4b10b12ecb789f0b52ac27681ad2584cf0390aa244c70b22de4dc638cf15646cc908fa46518638bb18243cbb92338c264648c092a5e89988f89148c5b96328638c5893b35233c4987d0f282a9e5785885246dabe3f8828952ec18eafa1e0a75248d0db15633c63a061623c8a39460c7574710c71aa368bd0db1622f4678794d52b22e19e6a89311e54c608a713a38c8794705096225c678312664f4879a617660d0315610f5246995315629c679b60952ec188b31b65b85d8da0712ecbd0ad1821145b836c9d15a304275050520e62cc450ad52cc90cca0a50882a721b6254208bb0e21ac148491b436a4288f18246cbd09f8ae93a3048d9929e98e16e1fca39464d833cbc8f231c698b72d42c42ea6086092a2863c8e32fa2ccb489d36c5a8369962ca2c4cf0cf1562c471032c772c4d303c9425a5710951822b45a8292f25b83b8694d41fc2888d13a32c698b22f41b44f46d93a2acb784e98e214608bd0797446783c8a308d4d465b6a6495e98847d3b05aa7628c699610f243c638b32a63552b09216f36c488b10da1b64a82acdb2cc5184d9a62ec16e60a0a0a145ce305787d2545189105238c69a7220a2dccb05d12a2c4cf069936244b50999422c41b6349226a8574cc94220a6a8db0fa34c5905094f08a54c2d99914ea197a98831c9517638c4d8db0ba0b2518490db1e4b09531aa2d4c48b12e6574a3a4616f4ec53ce318e2769f9612e651c3195326559))))))
(br 130
(br 105
(k 8 23 0x4fc9f065a4e6a8a2a8e2be6d84396e4cc32c5e88944c2cca8a3e2729893b0991275846594914945d1d09c9826689c95e272312609ae17a16e8b9a218e44ca90d524e588af8618731622749f1c617a6a8a4a6a0fe6d84face186b784da7e0d236ccd07f51c8982149d179304d704ca2e49caf02dc9f49c8f50c24c328af28e2ca6398f11e564c08d529247cb099e594b722e2649e8a3a72474398691362565785e9ae52416e8b96254c3522dc669526789c9aa2720a92dc5ea4e2e86798619e19e2dd1d17a334478a324c51c958cf2928f8a394519e2cca98cd4fc1412dd1f4cd1b)
(br 99
(k 9 30 0x5e927584b39321c4598578ea608d104d97a488cd12a2742651f131284484a293d6a41224d83f932a482142654917a23d75124304a311732c2466b8cd19e44c579a91b63042859931423e6a95924ebc8a295a24e2ea34ad2292474c90694d43025796e2a42ea29e4e9312d238c9984ca2610a3e8cd2dc3244cb563125643391e3444886913d26214eac86109d5a4c4871069244564bd1320ce688c535424457c8f1a228cde9ab26aa484385ba262644889b1c65cc518ad2a62f4a905497732c5089199257c8b8bc9862f42dd6912a564a48911ae1a4af098ae2584a293d0b71862264cab21868b8478c31cc4f4d707f0f645c6d8b23143243d9522f24c4a2aaa2442629e95308f5648fb121326898213621c2bcdb132524624a92824d4568bb4fc0aa4d8cd15238c5799eab8a7830cc10da2442ca62182a2899834a8e548c519a1b66b89993f44c51d490c0ab2302ab9472be45c668d7292918a48a932c2a65686794753c6b9454d53903585953f524bc97d5b45e9551865045549f9332ba504a2abe2f257c62b320c357d3913927ec4851c992469388f91d18153cab88e92b57cc484ca4e2cebc83eaba5b85991f1134f46b8af1c654c61817d470ea48933272b488e93d0e3514a993317a44c9f84dae230c6b8cd093a4623aa795e28a26eafa3e2be515493251b)
(br 102
(k 8 21 0x16e5782b446c16d3924ca90772dc5cca4966678648b33049985796e22e8d96d2a2624899331374fca48ee50cbb157152938a312727250cb985315a12e18d4f0fe6582a5491124849583ba2e5e4b48ab99648caca3e09715e1fccb12115e589511175245d95327e4dc56891344344498b75841fc45cc92a22345d937186564558d10a92bc9d9c635c4dc2dd172be2de4dc4dd392922ae658369ae2ac7195e2ae28d4713714652d1f14323e9f855cb72729985788d23e678a187f324db)
(k 9 33 0x8b88b8bc9866a4cca6e4ac4dd610b751436c9d15754c558b314332c03f92a28c5e92b55c4e85ea861372864795e2568f98618655a4e24e47c4791d1261cc558af16627c488c516e2a4a70b711f36ca986917a1cc49c6da2e44cd50cb26e4ec8989128a9c858c4c9862a2648b88d1514bc9391362a489a3624e47d4f12751c112ab86492a53cb689123a6a4cc94708f49cb086497a514574d50c945c45c6da722ae4e51b35c2bc2dc9c9b699832a6a9312de4dca28db35c4e4912662648f86d92e0fe5391b1525645989c9569f85ba42514398b30bd3546b98231463cd113a2c43547914367416ea1ad25e4514a9060a869b93513732435c930935241a4588c915e678938b72842f6b29270d254c9f92326a56848b021522c6c59132b6544b395f050a2ec093f11727e578d52929c84f9451c654c9c8ab14333d730871ae24e9199613e51893a6647c194a0891246182938618b72be28a8f82b99e12a1992345c24633c5e93512e28c772929b826e28cb71dcb09391aa50d51065a2e3984dcd144c30c8993a098a6e3b8a92c21a4a48d51234ac4996712225c478be2e224649c64a425644984ea2e4d4a484ea5622e398a199e578919c615a45d530bd07f45c718af15323c2be5b8a31aa23c9a9494dc2dca929c1dc0ed2326a6b82b8cf1ae9faae16648c2bc214c92824e42e8cf45c9f89fa260bd524bc88935c45c9c8cf08f24e5c4b38ba54d7d0c324e324d108925c284959232664e48992612e54d1f1411234f41fd372564cc518a0a3e22ea288b8c628a678af96744c6b8a292b4e4b746cbb))))
(br 139
(br 141
(k 9 32 0x618162c196e5d9492e65d4a3891a0624e2dcd314f4e44c8d498e5142341fc5a8932be282918ba8a92be54cb98cb206524668b553cbb8af8da18933d6d2c4639455c4272669452ea664d49695f45d4ab8990b12ae264a91835245580dcb75a415a3f8da28e272b197729e162988932ae5a4cf18e5156514712727a2bd412e24dd4b1691520a98ba35c35ca93121accf2aa2bc2dd5b32e376a18bbb4a2241754f1494dc5242bd892ae5cc4994325453c874f40e263c59854afa678c113d2bcb193710e57d4b13d0b75a59102d56d31258c6299e558958ba9522445a459986524b10a38b715e3fa4e28e54cad95718a50c639631654dccb8d72fe21c9395f60c04d2a4be99e224604b73351d01fca92d22651d59c2eaa091d2924c450c23aa0b1251c6b85d1a611e4c5274f42a42a5472c44f53f0c0962255230b49572c29e8b737a654c09651424f56118a5bc699c7356674819532564dc679811694c4b99752cad4898b323444c8c113d10e6b9632ba27aaa8488891324aafa27ab397a0b4a7a6992728240c2c4598a713ac49310a716e9c8b2976272be89b98e0fe1743b8bd29643859c87162af8608c726453c2c4d748c3224f5234fcd50872962c45689d11e176668c10334a750ce315f28a558578cd2cc21429cc149c2bccb0cd18240cc314b3141fc4383f95e334b7081936304d714511d2841ac42a9260c5e88f0bd2aa5145091d0d66b89ea6229267857d7530c2ea9ba061565784783595e2dccd31cc9)
(br 156
(k 8 31 0x23c1b45bb0218c1e53513534c5596d2d4ba9864c85511a16a688db13531454861a8216ea78c090a28258cad05a8c730c910c324621e9d9211a631ccb0cb1865d86d8c330448ca093626e36c559ae15e6680ca909435646992b15a5042c6344c32822a49d9431769189326a27c5bc6094315a4d4cc90f1a66d84ec5aa6a26ca388f43421a9a94135c4848f8d70c326a8696e153154a3a9e0ad5949193f0aa33ca38d7242244a7a6e58809a9a64f49587f15643499122ac8db2aa292638d111e32c568c126e504909862ec32cd711f3354502865d8b72c4509750b14f4d70b3aca3c8679a61865f4b18ad1a2504b389928ea28819b6256524c112b4ec52d1f3542c44d9ad34235ca488d27a1643688512a284638cd1520c4982588ab10a284254c325627c5a8932a6684678bb0a92dc368cb2b2514638e35943549115a5f531)
(br 161
(k 9 30 0xb48818cd0c369cc91034dc49d3b504b69650d32c45a59113154c4749928a103474a29275842bc8ea4248c5d431d311864ec5a8b199a0c73246d93a276a98669274fc2a4d311d2624ecb38952bc475650a9344594b116518e4cb1210a6242bc4a93248c215210c749c6b93111e175284552761a6a982649551427a56499194589370af3321a50d0c736c4745899a0892bc5e9a20af4749394f16258c9d9531ae1942bc8f1654dca28cd24238ca91892ae26c668c7142514938c4a624e8698e315e49ce499d2764342d55717635c6689d1e41769893d2aa334ac85ea4213a3353b28ab4aea719362eaae95f1864f4474611520ced38aca8a2c4b39530554349b88f06343c10a2bcc713e4e85d8cf186bd8c08c36642bc790bb58c6b85799a15e9d9925b949049cbd27654c12a619362469eab227a9889d8e21b65485eb3227aca8938f221a5889d0b14dc5842b624c5d8571274fcbd2a617a988a991a1949d85a9c61643cab22749ba420bd5646389d26e17ab0922242524d712751417a6395328e4dc5b8e30579862843c99926e524b38b115253c7f0af36d1d1590db474cd05d2ae2f4a288f162674a49b133229230c30c9327a58c174856243c88799a21e9d84fce340c30cdb06d98e578aa95f28e48ca794935c515370af26e6c4b98b9b32524c48b71c68e99260817a564c721c3c8ac95e30cb690d2762746d89397d4844ed690bd29253d3109133c4c5450bb15e5046d8ad2b23046190d32440c16e21c9f31d1d19a141344b132c4f410e589a659c689a11492eca589d93d132514988a15f4514818d713a245691493042245896e0d72ed2316713a4fcba8c32624f4c909e8cb14227ab490e164608992924c4c709f98e21423cbd1964ec8191d36cd5)
(br 171
(k 9 28 0xbd2c45387527a4848195b15e52c8f2c626431d1d29e262a28d106da629f92315f4ac9d83d8479861e43290d16258d2708f16217a538af2ec19a478c31662a452caf29e4ec9386dac22b2a291d23431cc504d8c310e478db1522f48e92b033986638639661668694f14558c1762aa8223a57857a4628a628609632aa1e43392b24654c8ea762461624989716651461c5798623ab1a6a246246578218ee194a28b29413442c4bb1232a4338648f2186d58a296618e869690c34ac9d96349cb70bb0c32dc688970c923cc089da822cc19247a9219c3d9610e2214152608c72826d86490e1623c8a7a6a1522dcad1222c2578668a90db30439903106448604c3264225692742bc618991925d49f84b9821826d8628733345bd4108d0c92745897616e5e84ea0633c36c5e98e206206618cd51418e8f8cf474cb12b087af6988b998910f5dcb2a4e16e5e9232762b24889399a1929f829ccd2a41522dd312925144c92319a21c5393b36c4b8cf2824d4b69c605516921d75176514b396313a10e5a931067ac649cb10679763247913205d4f4c10b71826d836d494fc9d85cd1d11a43c5d8b4a62274b189913f21c36d670c12d42ecb111d40c4748fa961824fd3b624d5)
(k 8 29 0x10e08f4f45697d1812f46293f13a27a2a648b1266411e9e87112c525230449ae6d98e112688b889fa9240c1c9233024c8790b1a926088eace24e34cb1060a929897d282274b3a4e654c09351365b4b18224608e349ca789b302ac92b26e26a27eaca42514504af0af2565cc3998120634c9a8f215e1826b9b615e67832d2712653cb89952ca58cb68791b61aea28872a432c32cc32b45f56909087927c9593d26e194718ad1b62bc67a3a24e35c578609862b45d9561a62442ce938bb2b62c6a79530cb4fc4782ea964ac871473040bb59d491e42929e87226a9b821c55879224b189d2ce2ed690bd11e2c68189918227a8e9b616d0f2a49033322644e8b69b658ca7a466aac20c990e36cc73241124391d0d72a46995913226c564c116f2c653c4995e23a619311623245091f2765b8cd)))))
(br 142
(br 141
(k 8 23 0x59ca494b57ca08d31965f44b8d104389b992638b30afa92a789eb1268458864a8217a688919865f449d2b2bc0e348cc71620ecbeb0629259d471492be5cc659aa17a48c31cd1292b88d3aa624c25a2c49ead227ab08a3aa25042a5232e231e688c18a8aae514a18b125a4acb794b52454c2654958cbc8958d32a69889e9492625446296f0e66484ad312925ccab94528248d5f06b5472ea699132ae60c5255f24635268868af2324a1a6e16e2be95966678b886395e0f2679ae14f156a382e854a9e9ead2504ab88d132514a4866aa2132918a89ae25a334c50452c655cbba862d22a4898cd2eec48b31235e44acc914f1a69899e15eb384accf57d03)
(br 161
(k 9 33 0x4392724636c2ea584908d131c5d8d529632a958a48d52b2818bfb4e11351c5dace2fe51d271271aa61d2328a0996645d92116251440cc924e5cce497953c354a792719435c730b738c9f0909491491f43287328a192a993e3342dcd715338c27cdb5bc2f4285792a2514b78db25635c27d892b24846497312b524a596317624260c27cd716e344a28651c66bcbfa4e32c4998616f0a336d9555c2de918bb0f226468863a92194998b122624c399351b608732436cbd12148cb786d8e352431c4c893a9261a6e24e38d4f2064acaf0e31b62f4a49891ae1ae6a9472061cca994f4ec26e21cb28bd312264c70c73049d82d5212765b8bc9a618e5d959186524b185d4ad2b24ec498b755c48d2b15754d5f15355d534dcc896159c5894517944c3189f3325445e8a9ade3342bcdb2c652c4dca99a618e26ea99672e6af825aaba6ebd86489baf29085d4c951c2a4649470a9a9e2a4488734d46d8b1a8a29eab8a740c36c578ae176132699aa28a4b4b79512c651d3b04b9471766446a95a484c095707a15cec86696e958264d32ce3249096319a2bca28bb30226a36c90aaeac8ac8d35242dcd7145292658ba8d52ae5449694924252c658d12c61cc578bb624cf)
(k 9 30 0x544a98cb12236cb38d127c5b9791124f4b4961354a28d70bd028d4111f226a59312c26a9812d235c549652aa2966593d5d49698e4ec16727c6b9270d75a4a48d11352dcd528a2a46695305193e1272ce5bc5e9aa09f354d30689aa3f8a95d41755f11f0fe5b88fb0e1aa5589985b9aa2f4db0871149698ea388199238c5e42fe638a48d72f46d8b72d25e56125a4ec8fa6e04f9ae819491562449592112a3445b8b515254c2246a89514626c548ad09f304628b711f2261747f1612f2558609ae3249892d31c6686a97638c0d52ca4b45693eb0a6e4ed4f05a86298e1aa9a92d26e36c4aa8e64cbc859a9248c40c2f4c726e5254f27635c31d1f1a226a58828e89a065486a9762ea5b8c919a678ac98e5243984b09a1ec818b311a2155f1421864389715228c658930c74d4aaaea4a9591aa5b843a8a12a9b8b495a2a42ecaa8d559c182618d62b23c8a38a752c2dca98bb1aa1cca2a260a73549305baa66697712317a30ccb05191321c6687b24652c2f1470c149c54b068f89b9471662ec548a312e1a4b88cd11a1964389363c16ea992326e19a304aca4e5244ad471522f56f0c10cb354b10c72066b848cd553c9d80b45b9762d4a48590d5344166439520c098e5b93248431d4b10332c6b865a76334cf05983447f30cc72264cc5189315f2ec4dccd3061aa3c8bd29e05531ccf2c6176a88639ae2a41ae21c678fe3990327632cc905b89a8c91223141a4a931ca2a3e28a6b8a392e63c9d85b99e6daae22616e5d89ba4624c3994f1b616e57c6293515a2d419b4dd5f27a65cac9412920c92dcd129644c315830b731e6d98e0c730c650d15dc2dd3b060a46a78bb126ab8d31030c736c3293b1566b828d2738c47ccb0cb33caf)))
(br 145
(br 103
(k 8 24 0x2c62b4a788d94140c53c5d996192688658b146c4793d2c22ac9b9ae6542b4cd2a4325211395ec162504bb28e5b8589392442449c96a1ae1925ba6a23632c569431433245a97a2722f49a9410b532cc311b0cd2b4c70cb18eac8a78b52ce23c62862ab22dc5489b1b64c8ba85d90d17a5d4bc9ae31cd516327215a1425a89311e234628b31629f86397a16e5489ca5a18e8f8282565394fcaf0af1521aa5d99628e6486399a0990a112a4d5391412dc968590b72f45bcc931c3c8639526345652119658d7544c4e45b8cd1aa50d3b)
(br 106
(k 8 24 0x9e8bb26a2cc1e55f17a16e15660c2ad1f0a126c6284ca8623eca8ac97a304c70bd1412dd5744c17a5bac64cc8d8524624b295913eba9411132642ac4d8a12745855f16f55c8d98e22627c718bb2ae9a851aa21462444f89929c564790cb2c5271572729d8479430ce898acade56c4fd670c153ca498e4ec5397713a1e45195716258c9991b2be3984d87f40c40c28c8193e1b69f88d97a3123f9410d211e5d82c50313d17a608db2664ec4f5272a2af84faf227236d13028c512365d4abb2a24c3a8a11496845b8b113b4e4791612864d54f060b2a44c9e9922da2acbb9272824e45d89e8ba3146082e94231e2aca30a353c36cbd31cd7)
(k 9 34 0x51c16e5d93328e9b96f2a629e304388850e61744a93d1766389315613623cc08a13345798118a544d714e1e45889518215e5d8b712613d23cbd1a254d1b0cd5b45b4668952e23045598128e0ab2bcd70cd2ec46c558fe51835d1b29e0f65792126a5eca992b09398e5b9632da24e19a6397610e688638ee24c5f0af14e18e6b93e2da4c86699930e2acc598f2da604b197b2be23cb79510b7434a989b9764849e9352e689849c21caf17a6386391e4d4b88990af6245395f2de62c304cd2a64ac398ab564282639662ae9d88d98f19a24c5586714f2ec4f87338c181524b89552822bc2a8cd2a64d4c72da5ec35d572420a24989f2c624eac8aba264ed3f0a1921146254c7302334558a70bd4f45982bd4146ca893b2b40c7554a894926a4fc5989d2bc4995347c304558869ae6581ecd740c0af5049d8b895318e4d4b0a6e52454d470c72649585b9352265e4d155c18e44d612f417aab9ae2924f815a9396d27c4e8b509f324588cd2ae2b2504a495719a6fccf8b12bc31d5f26a24e9d8bb09f35c95a860ee2866086baae658aba0616340c595372264842ad351a735c9da722ba19aa49432722929e9810c751c2f9710c735c8196d2a68d98618223e2869b8e315a5786baf62e25396113e282998ab94731c30431c589969f8668ad2fa4dc608c740c1334dcc108f15e6391f2f419a9c90d1c626c4296128613947cc117a4ed5913f23e18e6ba6a0bd35c898cd1432bc44d3727647c65886ac618653903324db)))
(br 141
(k 0 0 0x0)
(br 109
(k 8 32 0x1130a0a063151323e1566a92d51cae94925652ca98899925dc354bd0f657c40ca731c4fc44d392bc51c9c8d52dc16e6a98616128e6b94618e9b84ad6318eab9950a9a262dcab86495eac8659572b22c28788991a24c8f863a72a281524e98e98840cbd89314e52c7195a5dcab87d2da344588c51ae18e65863a6658cac854a8a30c44cb704c98e564a3256a18638bf8bd30c538cf1452dc57863a8658c15e5b8d523e5253711f28c2c53134c17123c5c4afa1a19ea18ab13a28665d372c44849890d13238c3992b10e3145394319e648568a1955304a48912b218238d312564cca98a30e62ac30537196314bd0c12729f8818b710a4e42f89913e314a893f5045bca0a3e0c317a2ac598ad2346291f16e50c438a73541dc9b9032be59c438a713e51c8989727e47c5695328a2ac6a8e313a50d3509c98621ca98a92822c43990d15e2f44e8298d14dc43d3f34d3b)
(k 9 33 0x68aea2cc5a9451c6324a489114716e24c3c9a616c498c51962f4d88d11221644490e2ac3493311f0d30b62f4330fa66c4e4ab0c60e45b8552f25645985baa66384c93a0f2398a3033c9153c9f97612210e2dd991435643488913aaf8a08c4ac29382ea6390e2ecc917919e28d3744c58451c9f89d2b26392e1622f4a70ac858867ab21a64c8bb23e24c8714658c4e82d4598cb2b24cac213954ca3922132c4834c9f13a19e498a316454c54cc722419ea994318c5644497a5c42d46996113a2cd5f0a10c524428c9316ebc82c4b7272348638a1ace5847344c64a1e2ee51d570cf04c9734e45689334cb195113a4dc649491c655c4b8a74ec44d310991662aca187f0b527c07f33c3b96a2ac64ab21925d843cbb2764884f93a1474f4970bb55c40c3b8bd13927ca30d32c25253710f21a3445e89d0b550d4b15749c34c5eccf5d43248694e0be33c5fd0326e524ab9271494f444cbd2622ea50d5909c94744d1f0ac8a10be52ca190f26ec18d326244ca331cc30439121fc524c30ba2345089f9752c46284394e6644986395618e27ca897513a314cc913126af824af21574345916e2be30cbb11317634831c9f21e6484e4bb21a67831d3f2f4d7))))))))
(br 113
(br 139
(br 102
(k 9 38 0x2da19e30cd695313a27d43262234c295b444909452aa5c493824e61a225c48696d19636c48ab2139244aa8c31215647516327e558b38931b62ec4694f17e11a2e88790318e21ca787f126508539361d42b4d120e1b6658a18db4744449f11113a55830c4a8730ea4dd112461dcaa9070be5bc498ab29e4fc5f9825c54905689b25c50c618e631c30cbb0ad2741ec6395b20e36c218fe15abd8550e232c444d117e092558478cb235050a19221544e8610e249c14f46d431a49f91d11a2d54103f877414a08a113e2d430cad24e1426087122433c0692b4a088913625c9fa920d22cc4b84524c36c4998e1dc24d3b196234558bf4146088293e49ca916d05093a4fd2f10f26658c6d90d2fa5d49093a55c6794f28a4f4aa8791a44993f12a10c29ca12b22ec97a8617631c4b8c363c50d8109d94524e2549793331a4789895a26c9b8bf46c2da0a126c6d93b50c5592736a23a8d95ab982ae93899a7e478ee2da4c450d412aa56422a0609f2b4509570562fc5d8a097523c3b8ab12649c2193f5ec32a5b49d08f2549e981262262b89850ad1751114909711e24c5398529253d112065ec5089f20e2a44e85527e468998a997d1365991b1592844691d0a75ec3b853a5e26e8388395611a5d8a490f1366183f83b9762ac8da4e06329c9f97b40c55cbf09530a888bd93128a5f43a88d18644571304c905699e27ca09710a21d4ac88918246c33d1117e6989d86d1b60bb21e9c8d31a22344e97109c96627430a6231d110791225f82e9122d42ec5a8b346c34c43c8f12e29c9189f17e5484e8791754fc8898132431c4789f0960e42e98727e46c698c91392d50709d11213e549591220ba508ba8f22d26151128a0a121d3932ce1)
(br 112
(br 105
(k 8 23 0x132658cca366248193b0509524a8b390550c46cc48876042828d8bd2fc6249a9aa2369883689d16a2846a95329e17c9987f0f25153d07f16b16e678d51662ec5e84a93e16e27ccb0d543c2a4bf5a417eb4a225f48793f2845e89f0bd2dc2dd9d2820b34dd031962fc918a9a222d69a9892762eab281fcb758c1ec2dc5f8d60fec48509764ec838cb07f46d670bf4c416e548c717627c8883d0fe2cd054e42dc8893f29e26c2e640ca1139445532ca142638cb0995dc468510b20f25d85b96a166c49410ba99644850a0e2c65f89c9072f559)
(br 99
(k 9 24 0xb095950cab9312465ec21c21454ad629c919110cf1545988f5d44449909556c24633a0a2ae9584a8a91114bcac8f60ce2ea5b9960672544988713208719c19c6b1fc1ac2a86225ecf843b1e1322f82aa9e2ea6784aab24153d0ba9524e4ac83397a21e6588722225c618bb16e6d89196a2664bca989110e20ca083b5a4214c92e656444aae10e1526da062e6cc8325031ac5a44989f10f36c5a487122132448988db29c2255932c5d4ac90f126414214c928454c254c92ba0c29886d155344ca8b326a584cc89108f264aca224e850cb724e1b691891a6612aad98f1572ca978505395cc5542dd05152564c493925e36d0709924613a9e9969f85e897aae43c6053708626e9c97313224c1acb312312336c1fd3710661c878818be33c48c818a10d65ec4194f20a4787b1764ac670bd0649425b8b31545642f45b0ea1ec498a7142264cb0611221669c8972c23449a8994445d09913e2d46497e0bf48c9985482d48f12a24c2c97329ec5a7a4dc4fd4323a23a81823ca917e33ca79035745dd0d13d23a598a11031262244ea8a28a264850db2ae53c5fa621125744c8b4942214a291d2065cc215313244f4aea2229e29e9b843ac217ad28b34e51b)
(k 8 25 0x6489b41c1326499620c9e84191e34436c870a093259864a361664a88d82dcbf1fc4d89f0b717e265391422cc2369c95725659cac93b33c58c5f98623616e3f97316629c55cbf49c2dc5f97a2721cd4315943c46d0310f0b311e6798f0992fc538399372dd2f0c7a7a4fc97a0e16e05d4e52f17e624d52d419641c4f89520a43ca92b22fc5b92e1541b641c6595940c449692223549d0c918710648ca093d2624795912e1244293e53c88864ab24f41145389f23425c8707917456491187284cb1874e45a84f9862f413329d1121e6d84f5871fc1423f84b91eb182348f2222d4bf05e8db2724cc3198f26a29ca7a1e15236c448912722d4bf20a19c4b9372469f85a96727a25c5f89d0d113e1a56935426c4e8a12464fc978bd16a4e454a3605d23c27d3716925c1fc870c393a2f450ab20db0bc4393711e978b48a147446c8324625e2b25e89f23aa784fd0510e174478831111e4c92dcbb)))
(br 97
(k 9 22 0x1cc7916e0ceb18ac92e15626c7f13a21e4985099612f19c8797a13623c508ab11d11e0f233847a460bc1f8bd8be4dc2554308f484a716f21c1365383f92a25c2e21589b2e616c3d921336598d130632d0f04354343c9393727656d2f09733e4dc730a492e6d84e44e4a19b68892b13612e9d8a11264bc9b96e41cc116513d23ca194926e26e978a199e5049197520a2fcb4a3605bb1e4348f15a0fe4a82b47f3442dca113767c5e86316d26c61c47a5e1492b2539234d426e97a0e34a16e8e9312d25b5870fe3550511d2545a887356484488ad93a4bc4793e1421435649aa220b65e89f43c5241e42542550f262888775643583050f48443caba5e11e3388895a0fe4bcb749c23c93955272524bb96d11a29c9189b33e192bf94326e8d97617a9e9652ae56c8297326e26e9987b1b630e3f92b24633856a4e11e0aa33a2204f8ce50895132594b712f2d40da888a111e2445649912f5142c8d1112222514ac90552427c97a0e4e8415314e40c6bd97f0c910e9383f0be24c908b707b23c62d2f26e12695864a622aa2f4649b61a2142319112ba55d3504cab22faaba8a25e8e9820a15fc979052da4449885f2722466793746cc7)
(br 142
(k 8 24 0x5e85d89f1962344992105d2dc8915940c4149907e236678254912422c62dd592d4564791810a119eac9a60ab1f4254598ab26e674b99492423f8d53043044b8c714e2b450d4936c0e21646589f1f43c9050e636c244d515ab48c91591922f5553361f8cb0b75f4a088dae61920fd030935a43054912f36c4dd0503f3544882d83f0ba5ac238892b216e418972925d8ab05d15624c828d51b62d45d8fe07f2f4498ab34c10a6487112a10a4c8b31563545a8d11121a63c84fd372ec54ca1a9e266b7890855992818639224f8508a19925646d92f1a2244b99631aa32c3c99e4d85144bc9096958c659492eccf9812ea61cbf8256bfa865acc79af26a65c1789729e20c6598e1062ec9f0bfa5eb783048397a3545652127632c2dd052d269897860a8613269864a92244b6a3612e31c5383f8b716c418ab1a6938b79b64389a95920a36c499030fe32c468d317a244324b716a4c4bf)
(k 9 34 0x31c4986399627c4b8b317e20a5d9521443a88d14e2acac863ada14f31d111aa1764e8c10f21ed2f40c359521e423c851425642b47f1660ce4f8879221b68891b054cc122219cb191b2f4568792ec3a88d91a1764e8658609b62ecb287b25c29cab0bb5042f50516509f2ec305431226a84b86497636d6d09f27e36cb70c233c5cc6d9112425242f5590889b6608490a20d24e8359110a736c9789f29e648a98c92668289c92f46cc726c0cb2a4609212f45f96d16e124b526a988354569922f42f49505710643c214c72c61f43c8b312e2e85e8d51423f85e8ea17a5a88787723418c8f02f47f0fa20c4c8673045a9411422744687912e3d8688b52ac4446b04691e304254bd09559423d11099976978ab0992d4b707f04e996594a096914146c5e85e9524acc715a29c468b31233442dc29c5b91e1e44e92f2ec5f853cc72b6234b196d2b250c9793b0fe09a67ca197f22225c9785397e5d83b99618c13a5d8b66481784e91b0c1236918fe61c4189711a17c5b85b91e4d8444c117a1e4c98ad14225c4c88898e2aab19650c11ecb0a1e13a282a4885142176888cb16e2f43e9aa0bd2ec2ec7f2ac1763f90f19c8711b2821548899e0c121e444bd12e29c348bf11218e21c4c8a721e15433cb530e4fc6085748c3047511a2ac4e87912335431d6909b11e25e678cb17e16c43cbb0f225c538ab13aac9229385b84c4b28772f4a093651467898ab22ce8884d54f16a2f8438fa10e558608fe1524f853a0a4ecd301765e81b99219231cb713e2342a46104f98eb68609aa4d826cc72421e44e85b9822ec3e88d11125c25cd50d527c82a86126698b188d1a66786486495233c5b8d314253850cbd2d4234bf4c44493513221c73)))))
(br 131
(br 130
(k 9 32 0x1132b213a2844288f15a11e4a83b96e15e5e868ac613e3249f0fa32c6896715a5fcb58bd4d57b10f2762bcc396710e4bc688c618648811a9a93e6d97625e3f86193626a43c6789129236ca31353842dc6da3a21e4ccab85691d2bc4e8a3484a794b13746c21e2ac8e97a284ae8349b60fa4e8ad0c215e5385d936324a78931c29f82229b8688fa28cb39871222348e9411134fc9988f21e1fc5689a8d12bc474a70c34844d9764b85e53b27a5a4a48912324e4909330ab4bc4996b2ee5b4308a70db58c648cf1c253ca9135264a985153312e4dc8d93f29616e4bc2dc9d15e25e9f8cb0b736c4651b26689844d3553c4bcba8af2422b646cb747425e16cb68db19e3e8690bd26c48953142132a289719255ca487b2ee5489c8ada6a474a5888a5e26a5789aa6625ea988d98629654c518cf15536c3d8cb11123c5794e7098e05d0cf31d492425449c863ab21922ad3f0a91f42b4d113719e43c9d8d127e6d831c4b2bc2751133415e524cf0961e44488515a5644e8d52ca4444c8549962ec07f384c094f0f6355330e621c8d93f2865948892123a5b854aa6334d3)
(br 136
(k 9 36 0x304a493b09725e4f4a99864b428c87a6a0fe2eca4a3a12a0fe3190f1352ecac95e099564569392a62744b89c96e1a464ace26a6784d4cf18670824cbd1334e48794919e6985d96727c2f64d84d8bd2542d8a10c32ec518cb09f52c5244a8a333c23c6196e296578488a115d38430cc9296122a08cf1a215e9c8d66381829a867a928795d2a62dc30d3913a11a5d857ad21a26485b9a626c489591e4524524d119e59ccd26a4c97a8e96314e4ecb49573125ecad87b1965b407cc92e661c638649822742f4bb10619ea890f12e11a344ab05e9492c2574b68a733c910c154c265370791a26a8a1a6626e50ccd11d34c1a25189d16b06b52cb18832b64ec2f4668634cc8e868ad20b2c495e26aae8a585799e20cc713b4dc4b84e8a3156a985e85512e33c478fa26a699c225e29e5e9368181f4a199a17731c5b9c2614305672ba1929a95928252428c638bc8b2244b3959143334359410c730c3e8c147409d31ce1264db)
(br 142
(k 9 25 0x16e14e0f22dce119253c5d87e15651870a762423989119a20607e708f61c24b82f45694e2ac5b88310a2244b8732de26c3846899a504609b60e10fc4d8bb35449c4b4c730c1561a65b87e25e29da90db0d6bf85daf21a6b785b8e653c668792b25a44887d0b730c3d83e28234d490ab1464b4a88730f21c25a84d9921765b8648aa2b42d4970993541f4db19a0aa2f4908850f22345b87316a07e5d94e31e31c8992f2a66193e13e17a1a2648519c28185597630c0bd272fe2dc6d96f23634c870b70991362442648713e164bd15319a384c91813544fccb09f5cc40c5e89fa2633464864a7a49cab0518b9992a793f1695acc39950c21e42f4992f21cc6385e9c217a488608bd3541826499a312384b54bc2ac9f9355241f45d84ba7e334a08c736c7f16b1c244c508a59351962ed2f05a893384d11791a410e4c9aa1822965ea761262d463849a061643e82f58921ca88a12241c24d45085919a4f43494f1aab39792ac40d690688b52f521034a9e2245386b0f2334c19792822855914326aa488992f2f250c4989f2766195e2a609a95e4ca0640d351a25d4568f249cc5849a3615e5389b0bca06284569562066585798608e4d4bd135146ac8a096e5a4669210a336c344468e116e2844d9271322145e99214b3249391326e1923d8a4a36192968709b6638668e115a2bca08579321e469135079206508c4b2a62ca089a9c2206bc92134ccf)
(br 151
(k 9 28 0x3541529d85b2a21ec2e8d496d32a9aa061566085e93530e5bcb198f12a4ec4893f146ac889a662b2554b5a1e0ba5d86795151443ca8aa60d290815eac9454d4a9986081a421dcb3868a766a840cd526e6a4879950fa1dd3528a4fca989618233c6196e2264d4a298e2ca4fc44d030d628c638951524b49b0c10a931c2accf1764b430c2eca91365e86394e3544fc54a7652c519b613559c55891186304d09210ee4ecc793f0c398254c4d89113a28c9d93f5645b8c749c2dc6186d936484998d117a35444c870c349cc913f206668358cf09f19627ea5a6a16c4d84faa613e31c3e8a31362244895313aac88d1372f45ac7b14b21c344ab09b8ab1ac63d9f0e632c9a85b2dc27eb58658ab0b65b95362432c58cbd1745ac31cd13342f45b853ae6344558cb32416e2acb526e4ccb98730b652cd08c92b29d84fcc726e52c9a90f2a658c5593b1a26d8ac8688992b252d6b19a4e4518960cf2653512a578258c21f43d89b0a336c4785794e1352a4688baaaa214c90ab17426cd50998b99522549f0ba29c2d87b09f14e6d8b59a2638878a71a2234ca94115431c5045d32a4e42a8549b61425196507230eac89c93f4d45797a0ba28c4c84f9aa33c4d96a8189b85789f10e29c93a6a2ac6896319636c6693b30ce1)
(k 9 31 0x27e1f44c85b951089a6618f16b32d332dc2653b0b718e27c65a72a08cd0af6845f5890c959416a9d87b21e4986590e2066789d96713209352c41a0625c4e8cb192296638d319a21d1b0b50a32bc668c73421a653c6793b5f5270c70cd4ecdb38436c5e90f1762bc9c98627a2646d8890f25a46488c9762bcd50998bd1aa54467a8240c9c9c130aac861a924842dc2dc6d87b14625d131866542d45e945206564ca8a315a2543488d27c5482a45ba262d4699322b2a18a789f2ac2066d8410aa17c2587329e69cbb9431fc27c4c8d60f250890a4e2b253c2bd3b0d544c4a86193e1aca18a114540c54cd315228c8715313f09940ca595336c57a1e2ba29c9d8a31132647508724e30c568bd1521fc518a118e6484842d4b7a262ac9b9aa43c618559a649c4a8c915231c5199e2825793ea598b2f61263d8b733c2bd3b14e1325585512e30c9e9590b527444815ebc96a5650305a99e5485ba7e2c25e8aeaea15e33cb399617a6d806aba9526486d93f04993e4e8cb0ba28c5b8d10552f452cb50b72842f4c315929628caf0af1750ba2654b33cc709317a2bc8193d35440ca08af0af114ba93914e0452d4ab15b15c2ac5b85721ebd85ac8993733d4b0c715e348579a23540aa5b8a932c2bc4dc7f21e5e85b92e699c29a89d86697628c4d8aea1e31d2d)))))
(br 135
(br 130
(k 8 32 0x9d1961c29786494e2544688890e2443849b2b24fc5e8a89aa0a656853a6209723c544d51a217a569861c29a9432aa4f4b4939256234cb1422444389794e2fc498952b2524908b315a2f49888894325e44c4e89517a344565512e21aa7084c94b2865649c9134d42745086306727c5849732cc31491c2a784e4e1179264a486da2653ca92bc10e344e11aa1d43088d1422fc4a8ad1661c25489a93229cb18bd1265ac4cc4c8932ba8994f28c14e2845693a5246484d49d4441c24e98625eb68bd1370a94c4958cb2ca4f4b08ad2265644ccbd29253caf070a22a984e5231929f98e1aa18658cad1a21243887b1961642bca913128c3446aa265146495d33c4d454d3917a2266a85ea86344598ad2922caa28a30a933c8893134c18e708b30e136c688ad152222649370e14e414e568c95ec56c1ea861c4324b18e12420e131cc329e3449c8f61a2112579460c92b53f07915e4fccf09f34ccd)
(br 136
(k 9 26 0x4d42a8570992bd272662342447b0d21cc48c9b2e22924d4a895512e34d530fa24eac8d5021c6333c958bb1321fc5e8d311a26c5552307d54c999a72e25384d92614e40d6b13e0cf50c9893329627c9e935206ae848cbd26e21c4c89d12e40c639351463254f1710a748c9793130633c25e5394f49cac9391223446999a0fa0d12b4488c1272669b613e2f42f4a312e0a74bc4bd2d19a5d84f9a619a28c6392f21c31c931b6192144d109c94e334610671a65f82ec6593e26c3389710a13e6d87514613a6a8344a73249c84e9a648c4d4a10c224c4a8f212a284cf0c71a64c86892b286678db1ac4886d99f4cc344630751844782646b21c918d511a1a25e8a18aa9a22a83c88d10e33d691260f2234a706b1a41554f14325c16589262579c226a2aa2ecae92b0d623ce111a1a26a9430ae2c65086d8d52446484695a15a36d31091139384568a131e4dcb197a0c65989b15315e4ac2bd5949c50cd4897a4e062b683f9b625eca893af62e236c9730614b49c4d9a217a49c53a6a1b62f5313041c26d9310c649c5997e09f52c938b8aa61422da43a9260c26d3d0ad4e449c9515350c2b4cf3341822b2a990e2f4679711061927084d8e126495893a6a1c24d49592f28636d310e112a4d47331cc3)
(br 151
(k 9 27 0x8d5644789b13a2f44f8a92bcac89b25a4f4b98bf15a54ccf0993245d8658ad26e5a8552628985a89aaa64849e92d2324dcaa95b2d252ca198e5dc1592dab597127a3445d93126e898c913e50d870bd19e48836c4795e464a18a113626a2869198e2c69b85e99e1ec58cad0cf4c410e5793713654c869431264684c9192d44d4bb1233246598615333c9a98f2ce1dc33c6498e56c234bb49c24e678cb0c32964fcb592b13e4c43d88511eac8a32062d45d854d590e659cb192b13e40c5190e244a71351921132b2b58db0fa2cc5394b2ae32c1886928626c988550f26788d24e2445da8a0952b4c18873342269a861a8a65cd38bd12226c8c8a70c1334a19274cc29cab84f9862b41766193124e2b4b485d8b65e86093309650821ca713344c2d4c35cc12ccf1270a72f4cb0bd36c48c11a9098632c49d132b611ab589394622643812d5927ccf89395a18629ca59262266d8348349225449ca6257889a066a86385505529c438cf0bb2fc64832d3314c14eb98539466683f0c70a6358274a31845cd8707713e2f5890cf24636c3595e0aa21c8f0cb17a12c5387b0ba15e43849ca2ae66246d9762ee21c6b0a313e6386248f48c1accf12d312649a22d629ca893915125ac493f1514d4ca89a95e192d0864ab214e3e864b0e19299863a461961929988f26a4f8bb93336d9f07b04b26a4f8632465a827ccb03f26c5a88910e13a3e85a94655c4781f93316a5f8b39371b6358658b517e678548bf0a44ac6590d18e50812c2bc9d0fab992b21a23ca893f12a1e4ac8a129c32a1dd350c732a5149a86b5ac31d8f02918e919a216a2fc5d059ca9226634c49592a2818a31422fcc926418e678538f60e46d9354c432c1b44a88f1422446595e24e5a8bf0ba2ec3d8bd08f54c54d2d30c2bc28ab89ad1222245193e0e48c8a89a22da5653910309d2ec5083e97a18644a6a17a9185ea621222650d354e1)
(k 9 27 0x2cc5f98652caf0ba1eca28bb126224a99031a628c508959530a8af226e6998f2c651851aae27425a9c9a225c2bc538d121c8199e53c9985d14e24c8685511225c689aa1aa5f827ca32f42fc264b513a6185f85a9324b4818c713a25c5eaf60771a21ec9994f12631ca5932274cb01dcd527c5f8690ba5d9c215e53cad0cf0cf5ac3d93f176196638ad29e13e9b93318625d131130bb54cbb98219e385310e132415ea595129214ca29570c254c3d89997e3243e8bd1132b49b8579822ec6a8b3095ac2354ab8bb18e27c2f53932a3845698627251860a620a331d5d36c0cf11254d612b26a9791524b4a4a4e0c713d21c699492642a95d2ca2f42f4708564c132e2d5350fe2fcc30991c25384391a2b44d4c9087334a78578bb49c2b252cb29672f69396b30614e564cd3025f43054f26a4e4709bf50c1864fc8993232426a61a4e34c5d88d1b6334a78ae0c711e60983152384309950ee34c384bf11a53c938c95dc32466b1e15a4f84c8e10fa30c5384b0b655ca48b5ab22724d8899a6234648cd24e6786d8574349c215c991262f41b6338572d64cc5a9864f466861a4e18ea186693e11324e50cc38692bc5e959186678618e1324cb0b98c35645854f0a129cc489e9222241fd390688f2708939791dc6546989f19e242c38bf1762446193d1c249d130c336c304c935523))))
(br 129
(br 103
(k 9 28 0x16632c428b3a262f45f89a96a1a44891118e0ce4fc468d512e31d2b0c72224ec8715a1511c21569a94130661cb993d18e1c22a52d27ea786b1434648995e484272444e12269889a97734e28c5a8d332a384648c72f261ca099b30654c61d132762341a23245dcd50f62ee31d1115aa799514f5e4a499b2a6a1a3a23a4444685090e174474ad2924ec9e91311d2f45f8a927e1526487704ca9e234648a78ba53a361661465a93518e286888bd15a2fc90aae26a2bc488d125a56446c8996711e9d91d36c08e6488d9c246454863887504388a791e1f46d87733423a544a311d29e1422eea88b32c64849693152c469392bc544acb120b1ace23a7630e3b853caf2aca2818e8e9a2b69571413342b25e543272264648a5946538468d118e5045b0338875451316a2e62ee578b522655d3509919a5f8a18c714e6ccd28870fa54ccb95729e12c2445d19a11b29cc928a19ab6853a6a5485188f099222324959661d4318598fe21411c770b310e3d83249f146658a99671b6444199592443993227c439692821ac178630a629c9593b0b31ecb598711e1663092a12b52ca10b33540d64aca0a96444658fa11e15e5199a23629c9d8a913b3249584b2c614c4787b53c31c46d4b14e5a8548a313f2cc488d51423343e88f1962d8648b39452d23b8cd14629cab3852f)
(br 95
(k 7 32 0x12f264ab9aa276a89192721fc9095e27cb89350a94c4c09792665b43a8b0ab22665d84c982574a28999aa27643853a3a6d82349a8d33545393f53c13236c3195e5ec9896d1a655c99a220a9232514912262ec5194f0993548e95615229c898a31a62f5530871526484d51323a6385399a091354b5)
(br 75
(k 1 0 0xe1)
(br 171
(k 6 20 0xe12f44d9135d4e787b0d14dd2f2f6464a197f12f4d425e6db0e17c52c8f09f53c09d4bcc38992a64ac9a95d2867091121c154930e11b625652c87226524a197f12620c8c85f46c4bcc1)
(k 9 32 0x9a8708cf97716626c36d3152c0cc870bd16c5cc6d8f60b33846bc8f1742aa70a6e1b6a284e8c130e12c8d8db28a4dc569320bd1328e92697853c254a7166709310e21cc2d96d09b073384db26a21c418d32928886d8be05393736cbe82aab253c8e8932227094923266854cb59c225e17ab59b626e4f85f10634ca595b44c334a085a463444ac8472e666c9081d98e1f42f4aca3a1ac1e4d10d12ac5490e10e668b51430d64e49d9a721a44c9897f11e2a4598c724c99854861c21a965049b84dc911c2bb85188e3444dc9916964cbd08f2741cd6308998e498888e13342f4ab0991a26089b9766d82225654b2645597d2821b69a843a3a60ccb0639a2264508ad11a304498b526632c4b0872a227a4c867272384559731360e421d352b244c6d9aa15631c358e11b608e6585f1662825d84b19a4cc498b527d2f1a620caf0a88438c71222849d9533844d82f07e1fc31c508c10e42e82aca593b2bc608cd2626d85e4c71a23349887f4dc2648d0e127c2ee4e5612265149e9552a6998bb96a26a31ca90334db2622a49a95e538708f69782646d98ed786391e24c7706da962ec608b51aa1a25589997a9f828ce10599c21a23845e85586aa826d89931a4846351d0ab1f4be8a19695646d470a221a22ad6d0b98ee998b50ad2e621cc706daa250d372bc1c2638c119a2ec4dc8d0ee21c5996d1412ac5a95213b36cb694f28a4c45a8cd23a564428c119618e2f4a30e62cc2e8ab0a924ca70b69785d49b91b31e11c6d9c2474cf94f2f65b48c8831a63dace14b00fca7166708cd29e44c19ca9242ba89ba5a4c4a2870a3608710a7089f0bc0ee709531fc2647130e978265432b425e7096b0e218498a6a17c4bc4a81eca72ca574a58bd166284e11a2264318870db4745d45b175166b38cd92613e2f98723620d1112f304c9)))))
(br 137
(br 103
(k 9 30 0x578558cb0b74d43448c9733543b97f1634e42bd3713e2c6cd8430cb5ec3d8730b746c2469bad654c4d42bd3f4ec1e45e499474b513f272a585b07f12b1aa9b8af0ce23c8685724e46ca310e07110e548bd12226c4f89c9461d430825e5497b122a08d216a508a0aba13e4e4d11052b42d5590d132426cc31231af4bc869452ba54c95897a6e63c9912d13f2bc5ea3226e53d1d0979b64ad3511b49cc70264d549cc98a32ea4e45952f2d65bc2b8db18727e6382fae616a5f8c3b0216ebf88762c27e8d8b998e4b855865aa231c54937282574a29535cc9688d232174498a90d2384d99a720a324c393719319691a7e16c3987b0568855845b9452b24b4ae9b62469d86daf626e53c91ad61c24ec6a8cb52c16a978d51632dc648cb28c2ac5489514223c358979962343d8830d221c6497549c1dc938c73344bace14f2464b41566a94515250a6a16e354e113f31c4b89a93b2424ac638a9246154358972ba9b86695a41441495a3626a4fd1d0d549cd3)
(br 99
(k 9 31 0x2465b80b73854120a46449aae1c2415392fe1b6c793d4fc4ac8710519648c688b517a4e49f0db66c48d59070a6e20a9caa61b65682bd231c2618a313127215e9b94b2b669d1b0af17b5fd6b16b19630cabade15e4fcc10a99c22723049996b36d351232a6a78a989f27a5fc318db0d24cc608cd1532469b93518664855ca991b504518ad17e2bcb28c126a93836d6b0c1584499592a627d1d16e23c470ae1d45d8cd12a24c488ad2e63245195b1c23996e4ac2f4af067464a28c105e325871222b419811cdb26c519320b6438d113e70c2dc4ad190bd384c30ab9c2a785b8a99865a816ce11425b456a3a25a4643248c9311422b5870e146c53d2b4dc56c9f94516a24c359b11762b46594135e2dc5196b08e53d3506da324d45d49691d10e16c9a94f2f42dc4c9c213264853d3746c5bc4dae626e4f9af126cd8c19711a256cca82645e9b6594b595b17130d4115a2326496f04c9c22bcb28bd2d630d551391c28291d1891861c25ba5a19218670ada53c564a9a6a29e5bcaa93f1a29ea4611e0fe5d8ad14611c608af23630c4da4e0992bc5692717a4153311b0912643a90d24e4d449923146414a789986115a658872a656c5d92b262474384b52fd2f)
(k 9 31 0x908bfa6a618cc82ac771aa18c2396b1365e9370bd4aca796d24e0c136cd108d18286849c9b94f12a4b45098248d3500cd732ac5695707e1aa6196a2ae2ce5a93e13548c9396721c53caa8c330e5a459d51474344354b517a21c930bd28254a5e34c17a6a9752ae2823446089911d2d4238569aa1a232c3593124e53c6a85697a2d5570d15a417655a8a9782ed4126a4749d99b2f6618978db15a57498a661b68d88d84f9aa2725e88da320ae264e109923a39870a4e12a4e86084e93e2bcdb0bb17a54870a669b855c4c89d142708af2722342d4498af11a274508bb1372f4d50ab2a493946246418434709aa2d68d93915e32cd32dc3442ed231064fc5e8ad10a23c4e8a91561cc998611326489b83b8fe564aa95706611c6997628a4dd672f618c9583f1b61b62bccd8a12b64f92313730c55d5d2d225e5188f2dcb59530c2264a7a0a11a414cd036d3715e484998991522d4cd9892ea34cb7236474ac89326a32c970d509a96a48ce115e4ac9090d08f262548aaa3a2ac2b8c90a32362b49c91d196669870cd24c4b8870d53043849591d1124d44c8c118616a8685510e5b861a0a25e66c4d4992a61846188736c4dc9d92734cbf)))
(br 145
(br 147
(k 9 29 0x6092f4443697b27e2b45a85ea3a27a6a86a8951a223cc493f15a9089fa762743c8709a62364442f4e11a6624908449aa1762651911b0fe5996e1aa484888708b54bc4d85390e5586589796e5042dcb52a43549112f2226684d97a4bc2b88311a2dc6889d1522ac3b86d276538a79a72da2acc199530e67c8d95d08a5ec9f8cd2ec29c5f0c119c26d330a61844f49f8cd1524d44a91b29e7083f932504c905ccbb19656c32ca59531dd2f2ba5241765389d13619c8f12f46cbd99f16a6182d4e12da474a488d112244a993f0e212a3188715a274908b32223046486199a19a30cab0c90a7384bb2fc0f2338659321c2548c915a1c25b81752f17e444ab11a1a49088711b16a6682f4d310c2d4c30675ec6dd530d326c4445b0b520ccf05b8aba6a4849f8b51dcc18689c226c2dcd30871aab391106990e4842d89b16e2b45a97a17a17a2b48896e17a438689aa0f2908c60e14342d4bd2fc6246088890e5585a89915655c4d88712267823463334304a586709121c3f83b85616c354bb07f21a4fce10ac8c6484a48d7a223548f07919e4d96627e33cb98c115a5495e12f30c25a9794f0c61fcac8b7047adeca8c110a284998a732425e61a6a2965785a8bb2222bc8d8ad1112b2a494f0c62dc46d1d0852b2648a92f41365e8a916e2ba524868c332a8d8d10911864785493a34c18caa89b2ce4345b95e23a2b264b0615e2dc1f8318fe2742d8830851ec2743732e34c4126421c4c9351221f446c5b9362bc5f0b72864bc57a7e0bd46c24511087344334a713209785ea195d14e4649b11b30c25ea58af2422d84c91134c4fc4a96e27e2dd7b14b20ccf05490e2bcbf0438994749099626a0ee4e8b512d1744d4950b52f45091108f29c46c9905b12a5785d88d90e16c88ae612a4457b0c92325645499a26a2245e9192664349f85baba0c6548a114e14e3d8bf089334cb384c7)
(br 151
(k 9 24 0x6494e13d5645654326e50431d790f261863a664d46884e9322655152c5e9211965ccb38a1b0e17330d57176ac8ad1a2608aca7e1865f830d5933c2646a8ab2822f45648927e2ecc486199e2b4b52360b533c55cd51562dc2dcad11218e649531354cc828b6a36a797e2f48890512230cd48bb1b617e2ce50cba9875cc9fab20b55e4b70c314ec48a1a6e1564384c8aaa7e6251b0b72666486d9433342f42fcb5286334a98db13e32459a9615e2dc9089b18621c688c926e67852d652f25642b29a9712f4296a1a224843253304c97ac785b9534b4c74744d4679772ce4fc6898312219aa89054e44d49c98911a2ac608b51b62da648bb282548304bd0c617e3a86490e2ac6a9372ce0ab17a3444898653831c669866d82f4638c930c551762a25b8ac99e4fc23d052368c8538684b72b636c4fd1b2ea53d5727a16e969731aa2342dccb0b524432ccd2221764349d296196434688bd1aa1666186a96a2329b8951121563446d90a26a4ac990b52dcaf042a5646c8703b96a52c658732224b4cf1a528633c3b99526a5bcb099d07732c8889aa822de9e89aa722324f58704ca6a32c869890c48eeaa92b14156450d8727231e9e8b8a2229eb38aa8a7ae24d442ae6bb84c82f1762f4958c906136c2593927a54c67895aae27abaa7e17921abb93710e324d294b2322cc5089eb16674b38852224e51b139153554888870f6274d68de987324675990772248c95921a1962eeb9a6a2968dada0cb2a4888bd16e324a0a5a132324bc8311222f51d31ce1)
(k 9 37 0x177282709350be5943988312255c5689f2565646492a18c259530b70a0a36a78c78b32f23251d063a9e2dd5713d3540ad6702b5671e44b0b712b2d5590b62accf14313f46c344d52f62445593d0b69d815d31c6494f2ca1cc46a7e8d89f28656c3d8ab1aa4ed0506391d2bc828c94842bc3994314e2b4db08e8b755ca096529252c4156d28616e2f867a9e0bca9a7e0a12647f1435bc4f47109e9c24787b13e1434745853d2b43252131c55d5909523a5a8791b63549b05798e54c9593b13e2565690e0c74fc33c2b4c92a211e399192de59cbb87111a34d1b10e2acac99a063a3a312284e11772a45589f2825946a88e96a4ed3f0f23346490511a21ccb0d30cf2565b4a5863ab236cd69ab25a2f48d93b1962eea085a9aa7087124220a66a7218e5c4a49512ba1f5110648db2f4c10698c70ee23466853c65a8254c2d4d53845586d8c93042646a99e27c46c7084998e8ea7e16a5b8872225f8c31a90c328634c8d96a244649392224cc2365793b2aa5dc4fc46cd32ae5b85744e9a66a86a94e0f6a191120a21c6d9c215a2225f99a1a64d85f9531b656c9f957186484ae8a7a6a15ea189ab2a1c28d8a999e0e146c88a82594384cd13e5245698e1b603ea76bc8991524e46493327e5b95318e6082ce8d8ad254909051b64f45f9a91435245e48d9aa27a3445094944419e639222366685f9492365ec9f9822aa2f49d89fa925949088d0992149e9350f22fc46cc11aa64a3a9b8648639c20e131d0511d21c6d89598629e2a48c8c914e5748d97b16a9d870888992474239411665f855ada182355590d10fc1aa2868e9112922a43d8871224e5371962fc9f0cb29e668638a723cbb)))
(br 151
(k 8 23 0x1c22389b1662bcb52aa36c51868a9e16eb388f10e07b384b68b99b610e3254f16b30c8891d13d11d624b70ab9c28c98e18e4fc5b97d49c3548c857ae66085b8934ac414c491916e3044394e126ad9510474b517a6782bc7714e6d8608b54ac2f44756d232638264af17a26c688b316a3569f9c21b61c2594ad96125a53c6898e474a29970c354495b1e18e438384c74344352752c11a3e9760d15e4438e115a2f4ce8911424c4384b30d14e44d8709523342ec5b8c146417670ace0bd2dc8e96a2562d4cf1711a26489e94525a55c988c936629ca7941382554c74dc29c11a6da662646088c9261266689590e27e6788e96a2566185a8952dcbf)
(k 9 29 0x8285dca1a822f4a492d33c27e2646899e4b4449494744745a88e98e538bb867863a0a2aa8e93111a1e53f336334a48a090e4346a95e20a475830989333846a88d2da47431cb718220c399b627e2d4cd85aa3a4ccbf0db0bba824754f5bc2722dc69a0ab38189192355312325153f5055704c48c94b13a15e599c29f8db0a73249e8a320a2665d96718218c3d8874ec4f4b587d2725049d8bf44461826cc7286544ab95e21c3e8d511d2ecae8598be444b196f27629c5f96e4c43d8474af1571a252ce128a2d631d3f0e1464a896f2c623a6085da766d84acaf2824c4a58bf2d423a15e9e93b2ba5b85d28a29c6a93129626c5f9a61c2668708a12625549d96f11a5444ac6896f1c25b8b51415244d9432ba618cf8c31665243d8bd27a4444889b0b72562f29f9672928e8b7ac628a5394b2622eebf8bf1fc31c5793f14e5245d52b3ae67c439312963345fa9e23a2824c4599c218e888c31111669588e9a62d6a48a0a32336a18335114ec4155d13b17d474b533d3706396729e888772ee2dcbe85b8505772b6254b398e2fc5a94f57417aae9522226a84ed112cc4ec688a92ee2dc5d0609322bc3087d14e2d4bb8b498f2dc63c7f29e5f51d13b05d31e8ea7e22227abba5643527))))))))
(br 129
(br 101
(br 139
(k 8 31 0x4bc88a1e5a4be8f248c9e8372ec13aa29923443a89f97d264514db09d5d4264ac8bba664c98730233c46847a7e2cd6131232421e4ea960dc9c98d2d25784e87d132438888d10b2574429392d225c3984795248826c43caf0af3242a49f10e244c493a5382ed611b652c2a9752b225c648598e62e8b0883a664bc8f931272618a28a9284272674ba8991e4c50bb2f44e4b10588ca2144e92317a2cc48d6115e698a299a26219e979231232ec20cb11862626d8b08c528e2625489c92250c648372bc1225790e15e698678874fc4e84bcc928e48d5708f3351b0b10af14f5b44d5611362969194514534cab9434e4b893d177272c485d97a1a651c58ad229e5a5110ba176449aa10e4f46a8491122964bcac8508a75d4bd3123445d84896610e4e81ec579b646c4f9520920f66d91133416c2bc4393a4c84391d2fe43cb493123e29c9c8a934c4d49e93325e20e22455174c7)
(br 151
(k 9 31 0x9f21a9995514e544259631361926895943c29c730bb23c43d4704b18c214db1660ba624cd0a748c25d8b10d30c838549564f48885e4a91765c42649717a1cc6888f0d130c59ac235429c838771694341b8878ae36c1e4971924b4ba89a9562cca313519226468883a8a4391b05b16721c5d8452c6314648354872cc428438972841f47720e21a5394508796126286832ace41cba85725a53c5148f1621322c51b0770ae4748993927a41cc594b29edf8a12a451c1a22344298d25648c3bac64b56729653cdf8370ae46c6185f142564838a72a25599e0a126431423c99122b08b083a13f29658d7103a5b4ba9511462241e46d1226b46493a0ab5c4690554a0ac2b89ad0c420e21cab14e14e3b8b311e3986883cac2284878a7166234398c54e4594584ab1662c243c8d262474508c92a421c590444d159c265471475042445a4d125d1b0a19792b25d4438a32a24e429cb318ab0a6a1b159c919870a1634274c326613683883a1e25c1dc25dc30974cccf89c9a22b29e8f21a25c45999911a505690792e2349aa16355429caaac24fc29d35099aaabc859d772d233442a8228e26a539732565a559030aaa4cca089719a284b486930c264d52628695e0ab2ce48c4f97729e334c48a1146314264a70895646a8bb2224e8750ac956439691664e4274244a926a13a878a32b2354628cd112266264a10992ccaf17a09d52c3454717f6eca18c4a7a2cad494f07529ea08c490e44421c50ad210e59a5a2ae2ce36d470af1d45d8b310e3345091146cc7)
(br 145
(k 8 24 0x2ec5499f0f2146a898b1365dc4e8d311f2bc33d392aa4b457458b1a33433c8d90e2ee554bc96d3025742ad4f14e29e9687f27210e3b9570f636cc70aea8e6182aa284c71aaa3a7a19e9a85790d2ae62c245612362743189b1a633443a7e28e15951cab93f53d33015c9926652c639472bc51c6393f23e5746248f36c28cbd1923145d84c99e21a588c32ae26a33c548479462c49c8c729c31ccd43c2365493d0b36248c8a0a72236588d514730c868518af14e6486d90d4ccd7)
(k 9 30 0x13312c0968f857a66544b18bd19a2754716b4fc41c7711f23412c518cd184272578ae18e3187b0cd0966182593f46c14625a5a23e5d49699223e9888f8ba0fa13a618610ba1ec439ae0611474ccc708d35c6489c96218e4c8c31a223e8c88fa5a1312bca311b1dc1f50736c2bca7a7a2bc6b2c6544ab94f28652c4188f0a92ce9697d10e3548c88d92d28c2bc7504b4db2a4438d51f412cc31660b65d89687732441d5912e28e9e858a6213936c8f91a6782ee44cba94b264b096351cab93d05650d264488c1a8a574b08d533c274c517a2cc33c8708935c27ca294e35643c539a62ec354b58c51922245499d2ea4e43993d2c2274a78ab2bc21e2c23547d21a50ca08a795d35d4714e56cab9591474fc8f8bb27a9981564c8558fa2bc8c8a73021754710e5e4ac91f27a638a191f17631c998f620e266b09310a944c51d4328218e8f83fa7a15e5585599e21e2a53f141266a29b613341cad98710e13e4c45797b12ea384eaae13a324d70d547c52ca3a1a514c34d428e27ca798f16211227c8712cbb831c9f2661c8a70b32c61564397f31e2e89e94526a618b588726a28d790af0d229c4488d2ea2149f98b28a6486192d2362bc9f93d166174439891926b830d1f1ae27c7b0a71ae15261c9698e2bc6491b18623e689b62f244c46caf2ae2cc6d85d10e53c4188d946284628a09625a44ac8d8972625449f9432ae63c438c51663e85493126a47c9f9432aec382bc991a26a8a717930c344bb33d1d10713e1424cc6198725a4c4aa95e1474cc970cf1ccc58a3a3650c478619ae15e538b317a13e21c688a3a661ecbb98e1475ac4f9a61a633d3f1763344fcdb0c713351c52caa857a8e6188f1a63345e8bb43d11))))
(br 109
(br 131
(k 8 27 0x2829789b30e5f49a96309b4dcbd0be43c518792f2162504439552a26884d93b45c2ac2c51b2a2584cf1430ee2244d95914e5545896111e4c84c8cf12a154b095127c4e468a8a2c61525e9221626b85594533415245cc91a2444b088f28a4f49d10f5742644d4a723e4fc589872d645cc5043d3728c9e89da3626c8b91d1534bc2186b0a329c46cbd0f613e4c8650571cca295f23e6184d93f23e23c5389918617c8791119a6985591f12623cc989f09c9524c88b8d3136538ba9462264dc9d0a30fe5e88eace11f2745e81d14645c53a5e14e3a90f09a94e26e55aba09d23e5389530c564cd0a913a2ac4d4c31ae59c8991923a2f48d91f3243243253522659c8f93d19a51462919154c7)
(br 136
(k 7 26 0x27423c4c8c912f2bc698872aea189797a25e3b8a18be1cc8792f5a4989c92c64cc4c487aae4b4325a933214e9a84eaa24f4315390591a25ea6e0c74dc265175cc4dc5851757c2bc7f08f10f2f29ba7e26e18e4e8a754c25e2ec698972d65745190f192638c32be1dc9f89b95e4f86299e20c2bc648c51462345d96135c35c13d23d1713224c3f8c91ae578cf46c4dcab)
(k 9 31 0xae87d18648cd709c9aea097d156578d310e5149a95321a5844e4c70c723c23d632b244ca88c513a3244f89726410e3449922e3f89918620cb69310fe5646292311e58ca295126a54c6989f1762f5391ae25c898f6063a72514868af51caf88f24625cae87d1ae45c5d93111f26a50c6485710e194988d721a5399e19e9f8549451462745d8d7068a722748f17aab8a393f1ae4dc86a7615e8e8324a30489a24cc434b396214ea18cd1375843f87319e14e6395e1924286398a1a219230caf47c2ac1a4a72e63248f97a18647c25a4c8c31a21869b83ab0e4fcb18b39a92da58c448d15844b95e146a8864a7633447c4918a1325893a26e11e638c5137334a2a2e17a59c648c70fa11258886a663142bccf1ac2f231c752c62745585f2a23343f93617a15e5384788931c2651f08f1cc23cab13b2144ecc914333c33ca30cd26c4dc5f2a40ee19cc744c30c59d170c62c4a285d10a15e3b87f0be54c868ab0af47c47c530a333c23cc70c75cc899762e618e538cd11e286b08898ee4ec4dcaf1132a24d93e97857c47c669a92a29b9532964f4b193b5049f89b92e2264f5470b19a21dc5889930e5ac1323b99e31458c7d09709d31d130b1a6e6189b94712e2fa5e1323456709711e4dc9fa8618e91842a3a26e18f23c989412bc498872ae14323d5f18a1524e93f1321fc679731928b88993111e4f48e9231624ec6890618e0ae9789323a1fca30c70452bc3e87b0c211e5e8970a94fc4dca58c519225d3b16126e50ca8aae13abc95d07d28c45d7f1171468e828c5891e324c309d47cd746c2640469b89911334423d1717328c67a5e57415289a6626e9d84c97313751cb09572325748b90a28ec484cad620c8f92313535d0f)))
(br 105
(br 102
(k 4 9 0x4799e50c5396926e2368b8aca1e22445d07)
(br 131
(k 8 25 0xba9c9aeafa2629ca18af12643c8f8499352ea5889aaa2554a288cb2215633ea399e26a2589aa7e2269582269a98333c33d4726e26aa991f2c6514aa92b2a2a599e224b29471324642ad3f2c258c4d55d186296a99892a25a4a288f2aa46d6b17d135504a296d2c657cb09511ae5545491b2d24e4958a14f45e49f9a92c2544b19553122545452b27a186b4a3a0a3a329cace1352ac5789d12b30c5847909d29c2c55327e23c1553928e215590958d650c4394727e54c428d526e5544791d4442642d4af18e174588931394fc52d350af2a41525a8be132b58c305b33c5a467a3a13f4e58914b56424d6714b47d17)
(k 9 32 0x8f88f98654c57b1e11f51c5b15b43c4ac919595ac31c9aaf228e2b69a95321e4ac51c65136a783b91f58c2824f4a998e9b8c496618e43cd1087a46c689b8ab23e9f827d7b13752c2cd350b348cb5a2e28e9d86b8504950bd132a5850a7a23c8988d27611e618579622ac23c2599e1324ea8e08f21c23cc31562c4b383fa2e1aebc833d474fc45c5f16b2cc5d02e8cf1622751707f35c4789715e2647b08693626e4784388c8ba6b89b96608d35d3f03d9ae3c86b9622f2c684399e91826ca196751c958c7a2e4986397509333c8985d17635c598ab47d1b1590ca57426442a72544558b323a4393d0121346187d1994d4a1062256368550850994ac5d8b31644683e97a1442f49a95d11a1b42c8c20439664c88211e31c9d05389945c5589721e274d102962496513e60cba9594e4850524f45986d13a23589167296bc84f8aca864ac6188d99e236274b30b385918627d394dc2ccd11e42b28b8bd5a41869e9ae11752c694441668b83b9432a659ca390e31cad8850c74dc16a638ba16c498ab11a224618bb0af2f42cc8cab21560f2a791e08f21d0f05990e1e408750cb51662ec868ab33c9b8c34ac0da4393d26c22e2329b90f21c5993a2b22ec47a3e142075284b5176274558b304fa861fc8f88b9663e857a4617420c9326e2864b88912326cb10cf0a12ac2ad1f2362ec4d90f0f60724789ba762761756744cd5)))
(br 107
(k 9 31 0x31c2c48f19e4344e828c214b512e1cccf1662746284297a2d48991927a1944a89733c358731061412d48f0bb4fc48cbd16643848d193125a4b291d2864e47b0ab8cf2f25dd2325a61867a621392329185895e4fcb289c9412862ec518ba9b91f026cb516259d390832bc4e826c8f2ce17c6788d2a45989c87b26e5d8479128ba360964f855c4f5312f2504bb9132ca574b39510a351c5794f08321423d3f46c2cda713e236465430854dd3b0c512323c9313928e9a830ca315229c48c9a98e44c9991732413e1dc5d54f28c18ea7ace10e328ba9362eac881dc950ca1f43c8bb11a3488b9372be4cd3d0b55851116104a8f64ec61a725e48c847a82474428c951428e9c93f11b4ec46cc913e24c3253515b30c30d4513547c2a420caf18628cc71990c727e8d8970b6478648c71864ed33135445070af1692848f923146434bc863b32214b298923a274164892ba51445c6788712e24c5994508a28c4e9622723e8ae8c3112624318bd13e2bd510b49122754104389b0fa1624449e9422444f4bd23e30c4dc9f2769c861a660b2c489d2e25748e96a2762ec5184116216a28c57b32644ba84912e4f44ea6a14151c9d89f13b1625d89b13b2249185a95e27a2e97518a13d1642753518a27c4d4b128c2d479464d5)
(br 103
(br 106
(k 8 20 0x15e418618830aa5084c98a23c48a72214208871321e48f94320e3e86384ca2628cb30a11324681e4c5142b48508519322cc4896215e1424c8d20ee2c44888511a16c4793b45c28c558419622cc2cc9f08a1621548f09214c6188511a1a4bb0bb2b228cb492e13218e598578b328c3a8c318a8c8598c085f264508970a22441b4b11191226884b9062f258c8387710621c248971742642e84994220c59cb313e2c8308910721644195e10646ca30b30c445c438c32561dc4d51f12644c15c8308f23ea3859a322f20ed071e4b5)
(br 131
(k 8 24 0x4394630c2389ca961fcc388e5ec4191923e5ac114b1a764bcae9112d42d50f0b54d49584a96314e23420ca10aa27c1ec47922214b49590ce5454503b2ea16a8d95218a2d88d99214b25e358852721eca29412560f6548b531c232a591b0c728cb195123a4bc9e92b2761ec6195e26a2bc4d53b0518934ed1b22217926434a3a26a8f84e4af4ac29ebc94128a51caca5e08a2143d8992ea4a8578a71a246cc90ac98e5d45e51b17425e2bcc914e5043e88d1861144893d0910bca29695445148d99a14624c429190d229c478730920c43f8610a12a4488cd16cab)
(k 9 30 0x4d49593d10e23c4b463a6a6249908f2d4af87b14750c578730ab29c31d0f0a321431d2b4e49885384baa64ad3b14b4744ad2308f45c18e2bcab2f221d1f07314b23e29c95932ab82bca30c747cc313506758d4511f0f66549e95d2a25b4b195726262cbe91711f5148e93b2cc26a23d2d156544918b32ae5d8650a712e4d4548670b5214438898e6156638af07b28c31c5599227e30c6299b10e2bc428a71dc2d42bd79091af258c4510e3251f18b2d628c4b17b2a2a28b5a8616a18e2d47b3160746693515e1ac5196614526411e2cc9928a63851b160d12ac618c725c31c8507b3345b0cca9e1cc2ac47b1650c358479661a2a994552c4f4a7a7615731c47d2307d2ac3c95328a4d46497619231cab93f10e27e599450f2156b18bb4ad2f16905593250429c265134b4264c30995649f94528613259a5e0774bd311612ec0b66390a23e23d230c714328d2b099146345574342d423ea394f52c5d8498108a351cab2621475053f0935dc51d5706294151c9713f12f53d5f13f2ccb9831d1f1a244c52d4f12e28eb18ba50c51cc389727a5dcabafa25e1264a8c523250c9899217d44c9794747457cab9a92623349e99125a5f4b491914625e648a3a965752b0a792e13230d4705f2d42147719a4bc578572ee9d825e59a9625c618c945c10a298513462ac28cb319291a3606396a598ab29e25c6185a97618e2ac4b90f28c12a628a30a3284a709e9322ca5a9a209a96a4c979176624ac93d1a2b08cd0358ae2ce5189f28625cc78c315e29c7904289931cc908f07b2c243c8b96350c918731662ac9d90610614e5185b09116a14e52c992ac28d690851a45d99127a3343c86396356431cb34ad11)))
(br 97
(br 131
(k 8 28 0x9b91e8d99936e5cc9798708f28c26c9713925e3b8978c608f28c9d051a6e57c9793b142244a898712e4f84e95d19c27ca891d16c0fa4e8890ee21ca89872362844795f2ac27c1ed3b236bf81f4bc93e2ac3185927254c1b87712e28427cc906b06e0ec9e96a61d3509d1266883b85b29c3024a9450f24d41e4a32c451c4c8932aa9d8953161ec4d8a114721c6893a28ecc86528a3544bc8f13525cbd96b30e58c344b143c1e45589d47c23c28d1b2fe43c8f89f14e354348892b25e89e88794726eb0862d2f28c4757d09d5644f49ba661423141e52f3544bd391392c43069ba3626e26e8daea146332a395926a47c4389117a0915dc951594ec51d3d1472d458956578bd84449d11e5195f1751744a89315f66c4bcafb561462a828c9d56c56caf1331335049a9452ae56d6b12f2b29585049d09d2569785544c27247a36236282baa3e638689552c2514889593aa4f4cd)
(k 9 38 0x5a9312c65b5473165f44991d2464d4ac8979122eeb088f9665ac5a93d27625e4e49e93b45c4e58d0a39371928dab608f5a4670ab4cc265192bc248ac8ba55c2249b12328c8982653712662c9a8c92d65fc1ec950cd47cac88d8960952bc5aa5e13a5d8bd0b611b47cab09ba364bc55a262261fc6709d1ac27a9c899284264264a11132f4cb8919a256444cc92325184785d55f1474bc648994dc5983348f56c4bc9d26c28247d1b08d91e8997f2b245c5f31c4bc2ed1f0479122bc559391366384dab624c8c93e064a2625e26c9f0fe2ccc70c747c31c518f6226668979761664dc2b97d2460ec6382c51f2acad8bb2bc5d4b19512b647d575cc07e5187919a4ec4f88f22e1924ec5195e25e5d89329c27626e518a5a8e9797d1475ac26e2bd2f1ec4dc4eaae11e259191262c224c259570ba1ed3523e45c91a1e18e28c8799119a4f49d9370a709d13e518b323e2c20d6c58a5a1a4c48f8b31925788d97697a561321dc4d93d28e21e2bcc712f46caa8bb94718e624bc9555844b84ea2e23ca9816663a962964791726a15626c5dd4b5d42ec518af2c643c9d94e1464f85954b09d5545d96310f2c646c5d9951ec31d53276978478c71355d5570b1ae6344a3957146584cd09c92b21e5793b5446053d4dc46cb093d136ada2221e0ee4389b89995e25cc197521e8f89aa2e26ea588ba7a0ee51823d0f30e5d513117176ad84dcaf1421fc8d88711a44c4bd112d648cab8932cc332518ba07f1dc24d1f11e1221124e849a3623d1309313e6255f0b51222e89b850a2623d7d0b345c17c8fa1e0f628c4795e6382d44898e5d44e84e94616a3c95126cd5))
(br 141
(k 8 18 0x2624b49b92327a594b395722247426c334ab0cd4ac2555f0d61363249303face43857a8610e2829195323c898a7893226314bb91d156c7864afe09344d1f51c28a9b94f2624749e855ad63d85184384d93228c53d232825fd47123226c18b59762d614c478af47c47cb316b26e53c7b0599ab50426c613245946889c93288a5e0ab5044753d41c7f286644628bd16628653d3d09b90e5789b8d626ec189b9392ec2bd1d2622466489b84aa9e9783f88f2720f6a789724c4dd070a933517)
(k 9 29 0x4a89b93e47c5ac88a5e14e4bcd10a945c4bd3d11d18c41d1309921c24c4d91e0ba24cd51591aa5984384f9aa5d819c5392a0ce3588f13228c91828d4f51cbc8ab04b0f623c6289906727c1a28395650d2f06495625ca597f2be20ca188f126b386499a09b4bca390e14221c4f89913624cbf95728623c629530c92f51313925e8f83195f15f14e5587f13e62c438838d647c1ac8f17760426c55a26155370ab07d264509aa1461545389306247c3f82a9aa2b24796617a3255b5d413627c478ce1fcc580bc9b0be5ac5589f2b64ac5da9e1aacf8444671ac0e6838d547c26c4c891099284198752aa3545a8b311e0da5da5e1aa5d45a8b344c668865591f2624d42f94513219a2584cab2244215132863143149f22e21c498a1176053a226488718a2ec6911e2d45983d8ab08524c4388993212c919473124c4a9049a262844d8bb28a21cd50428a354c4394728643c8f8d111e1aa5d8a716648d1907d13214c4a8d122e23c538851361ec4bc5da46192a180a9524493a0a7a2227247851a6e26aa1a8e584bf87b08f12359d0f0c933443d1306b4745989185eca34dc3986b0f6146a189909b2861cca794e14e5984da1e0d64f86889923c2cc6496b44d2f18b29e26c9589f1562cc8992614f22697a3e96844464a2e4e4af88510e2969799b0854acad84996615941c508332ac3445051935423d2310f26450c214c7a0e5e49b85590e2229184c8aaa229784991e1265992a22223ccd0a5899a5e3d84da8e2ac418872d623c4cd2b06b50c4bc20d1128651ca70ab24c3241acab41c1ac9f28caf))))))))
(br 131
(br 105
(br 139
(k 8 24 0x28628652c34a0a33cb7987322585454acaa9411432a69f8275356a41cd1d14b2565489fb1212b6053d19913ac78a28b0a7a8d96306193a234658b119a2d45f9411a22e6328505990ca548ac97a1528d9c94cc2564f4993542c29a98927a1e51106d9324444a8bd0d22246693d1429b85053717b53cac92b31e26eaf83fa7a0d65f9af12b0feb38a79522da58ca792b2365649e8d52bc4440d2aa94f27a57a8615e504505652e6444cf13331e2aab1a3e11f274c78870fa474d75a421c30d4511a3342f8a116357c5494f19e4fc578bd04ab6a14eb98a91622fc344c30c72f4a7850a8a2225786da8e9b8638874d44dd8f0c72968f85a88717e6343c8990c624c5dc950ee4fc6884f53731c1fcdb07f5b4998c2a8a8d8a78a7a365549f94b32d39)
(br 130
(k 7 22 0x16e5b91f2a431d732be54c61854926224468084a9254124658af60430c3dac613a438549622565f8959532ba4d4cf1591266a86599a18eb284288d8a718e4d44791d18654c54ca28f21ec518cc96215ec493210a24d6908d94128e5b91d1461eccb161132558cd0479561125acb72a6549a21a28881cc558a896e9a94711f5046788d0b72fc4ad652c64744accd2724f4db)
(k 9 30 0x4fd3323e0c74cc5a9653621841fa321474fca191b60cdd85b2f25dc47c8c8b1a66564b589b54c5cc54d8f17e31c659652a23188d863a7e564b5b0a09b2d6999432363d88fabe2fa22654c588b3aee1568f8bf1965b94b0b75645bca9abe2d6b1a4e12619646c4e8992b244c4995f2ca5b94757454c939431391431841b4d12f42f4cb21c4fca989b10e44cb18a317a23e8c85489713a28d732ba6d82f4cb2a69e854cadb1e4cc9f85ea32266aa9431b6264bc86755d2325e49c8b115eb2a6e0c7114344265390ba284b10871462a45709c84c96a5585b2c24dc508c70ae3384c8d228e2c42ad372f42bca184aa3e3d86387b15e2a4bf0bd0a3956548c732c2d62a6b2a32146bc8b59792a4898bc8bc8d15accb2560f6254189412ca18eb0ab2087224ac97a087156359752b2146a39132a236a39a725b8bb94311f31c5e88790e2c4899b617a2644e9530bd1b4d54d413236cb09371134e48c8772f29a84aa8e26e5f8579a20e61b64e8b509d63cc493915658d1f13946c4dcbd0a315e266ad89b23647c6d92b226638639aa0922d48f30c254254a112b2a4a594311a1524381ecc7126bc88f0a92141e4a392b47c4d8bc91f46c4d4db2c66785b89584914e2dc5589594616a898a09624f49911a334ba9690d226a4fca10db2f46a8aa93d2a2c48ba9452c224ec48db19e5b4bd849af22bc514a12fa334b488f8cf4aca94749393727e688630ee23c28d4325667c54d553225d40f668a960451864c9b613530d511351b416e4ca3a4f431d591352842fcac8b21a26698909d5a46a88d0184c711e21d392aa58c9391d26a5acae97a2726b84d4db1a511)))
(br 99
(br 141
(k 7 21 0x8ea3a504c31962ac5f8931a24fc8c828d5d1866d88b96b4cc63d532be47c3249b82e946274a293d27e2bc508cb49cb38474b0b025152b13327e50ca59853764ac558a32b611ea991f2ce9c8bb91d2e657cb28b2ac229e9c8d52324dda508f93954c9b93314259cae8cd5e414222850a722a4ab8cb12615630c5b93a4cc52caf04745c14c2e8a09265dc8b8cb266b982749357c16e8e89325c54ca31332fc2842dcaf2ae5e53718932505)
(k 9 29 0x1331335ac3242116e5acacac22f6888ab1362c2958aaa7213a248689323545acbd92b19c2f63d83ea5656d051591374ac8f8ab1aa264aa9572b60b64ab0e09d27c4f55957456c508958959565789b21e554a30a123e43c5d12b13a28ccd12f23cc3097ae69f94b01ad35222998558584a93125a46b19a26a888a5873086334415ac2e655a5604d4ccbf13315c1cc4e85f9068b8978c60b61324e9460d3a6628cbb95663c9591717445cc79260a0a5e1568291712e1744d8834cc4cccd0b65b9960a10862ac5e8770c913a33986186498a1a1e49c50d5b3262fc2757b2ce52c9fabe19a4accf11f0a10b744428c9994123213a2d62d9110cf4dc555d44dc431114ac4449b156618d511f264428b517e2d25e93f13552c5493954c2f407c24cd10a1274ab8688aa0d62192b09d264274b513f26d5305b93a6183549d32c4cc958bf146338354504cb0aa9a84fd0f2dc4789f93613e3385b89d3244cc5e98617a51a5e0c3284428a916a54c2192b1362dccf44c1fc5487d06b8a626c9d23a32c89827e5ba2623ea9a8219631865aba137274a0ae623e44c9e89f99655888a2e2264189c91109d32c8e9174ac2742a49914e4984f91713d44c730a908f94ea189f9562fa4984e8ea43c670991534442c86d2261dc4998627e14c4184ca2645cbf04a91129c3b89325632c1a4c50fa214488730a72fc898cd154444444c325632c9c8a928c1f44ac9a93a4fc215651521526594114105f29cb5a3e26e8e8a197345c1cc504672fc112539791223344e9411554b0c38ce24c878b70a74fca984189626e324b5a2628c4acc32f4db))
(k 9 41 0x2a26d93b2aa5849c92f1923150f0c215c3987d14e21c508be9351421843e98b11a15c538db28c3356f0af2dccb12a1aa334aa9862569b8668db4fc2564fccb51420c538c323c4ac61a860b75849d86d84fa564cc32d3f1926694311e28ca9047895334c293616e898930548d132c4795116e1f44a89994e30cab0958d52324e49e8772f66189316e2ac5494522636ca788f33c14e55c2724a9852b28889fa3e1b429ca936c8986d9561a29592729e28499aa628a27c2ad3f13629c618c51622646a861a6a2144988f2a62546d97e504ae84c91327623c44c958a327cc48bc94f4e4c38772c62a42bcd12d44ec344db0f623c428a113619a5199912a19c3f8af1323244995d28202153b28a474a39a2a995718a604588692ca47c338a10d55744c8c315e32c4d8c90c636ccf46c2dc8d8c91322844f9330cb2a432c4f88f26c4ec632861fc334cf11119e5795312619c41a2e06aa6a5a88da2e5a4448c912636cd7045d1b2ba584349691123246a8a912632cd716e36cbd)))
(br 109
(br 135
(k 9 29 0x11324615e514594c492d0d62f49895913e30cc72ae26624d051ae2ec54c639461529ba721572dccd0d157444c919352d22647d0c710a28c9b9330fa574c4899a46a38a594514531c8688f0af59c4b8cd17624c6b89d45c25c47c419732fa28ca38973448995d2d61764e8d71654dc2ed0d1372bc4e5171454cd3b0a991e2149d89b9a22bccb84299d22444c5187318e3b8638c32265645e9362a6b99231610ee26c428a915e52c2b8cf2326b88692d4cc44d890c315e45d2b0c312b21a578c526415e4cace26e51ccb89598615c6796f22654c4f8bc8c92324fcb79392b227ca98a94cca287316e2ecbf4bc2bc58811e4ca8e624a5858aaa5a4ac9310995444687d09925a19c6b98686847ad61612bc2a96e162248c50cd2a45448513245c9a89f26656434ac24ac9d92d22647c1a8a59471615449695908f28cb5a1a2fa4d4a910d324b78c51622d2249312742c25b8b122ea288b8af1469c8bd0930612645b87709926a5649894510624c9d12b3145f8b493e28c4ccbd31c2e64e9231462f43498f30e4fcb2aba65812a6888f4dca989b1a629654caf92d2b2584cd0ae97630c2646b15526a348a9a3e624254c90af26c668aba62256ac898955132b988face20c9d0aa9512964e99635c4dca986108f34cbf09b95e11e5d92208f2ec5b9173145a45d8c92b25e8275510fe254979231962444b8c926652c4b5572aa54cb384ca3e3145f8d75bc5a49996d2ce17eb092329627e9891709957452d550c92f42f55931d11)
(br 137
(k 9 31 0x3e89703ba5e11e6b8cd16611a5493f1220ee2f84299e13a1a8628ba2c4624c31260491865b93e13a30cb9a3e5d89faea1769c85a4b732cb5813a2252f17a4ec9c8950b126e3b8cba3e214b711b4f4468429ae998990cb0a084196e4cc2c24fa5a16ca912e26c658930ee3e8c525e4e897a5a17c6796f0b74dc4a88923e4746295525612e23e9b8ae95699ad214454d5903e9520fa4497a16e10a3ea321962c84288713a4885e92f0ea25c2a44489f2625642a8951065b859122478c909d0a932cac97d0be0658c64e96e1a43396509d46c2748daa62c2214cf19950c2acc90592442a4931991d446c6598a192c09322360932a44187f19647c9e9332643b87519a2ec5ea7204d93a5b9730b625c498bd30cc708f18a234488930b627407711212a4299d232a089ba664d4b296e32432c930aa12a2a47d05b9525e85051b3262366596f11b5742d87314125e999566385b96630c6104f95226c4b88312621c488ab12a33c5e89d13251cd10ab05f26432c9b13e24c2a92d176132628b10f60926888f1334eca88751862dcbf0cf13a2346689b13e30c33cb11664ec5e89708da6e31c9a8afa86574a89632aa5849e98119e18e5052d2b223e82867a3a48c50d3b2dc11d46d3728e5848685b18e5f84493d0fa27c9189b1655848c84ca722fc1f4bd23cd3)
(br 141
(k 9 25 0x26632c6b91f2a61ec318c928612e4189191e24c35ca313d11e27aa09791412545a5610694c4225192725784c8c919622462a2e0a18d74f43b91923cc309d1324884c84c95e5f842a3a0bf23e5789109735c45c8708b95ec583da3223c224c30fa28e4bca30694c4bd11710e4dc9895f19e1fc25c988fa24c45d2b0f647c4c88313f085264bf11f1964c45e8a18d624ca98b08fa28c14c8523ca9045cbf23e5485f9662442ccbd11220c451664c42c9231262444482923c08a8b9920be4ed790c944445cc50479529192f23e6384899e1ae998b0a2e11e4b92b23a544628792222cc7d23c5f224c287728a4c49e8450fe20c2252b23e2bc2f4972f2314b70a08851f51909709d6244485b8fa464b108b88f17e54985156544a98c54e425c4ecd710e24c3e8832be5e4638b72c215e4b44193a47c8c91118a13a6492b30c48c35d371514bc5b85499e4e44bd2b2a659c4194613a224648c30fa2c433c930b325c4192b08907b0ba488c92fc214418cf18c4dcab0a925647c5e96e272888a3344bb0d10cb13f23c4392b23e19ebc8832a4618ab08f31220ca896e2ecc688b87728e4dc248b74e42744ba8a0f2488689460fa45c498ab1462ec3b93315e30cc713318932c8b91f28a448254b71460d2224c70af2c4488cf4644648b81d0824cc3d8358a61e44a85d2e64ac504cf10647c44992668bb96d58486905246af91123a4e4b392d13b2829e94b2a254cc682153751423a48c88a6e31ccf0b316e3f88e8cf13f4452b05bad224663a861192864cd7727e5b4504bf2d2474a293b11d4ad471062f20615a4548cd28a18e4c8b12724654113b59c888a99370774ec4ecaf29624c3392d222688a0a8e18e2cc47b0e0c75048893b2da3e8638b72862765fa662825146699e8f89993928652c50c9d27e0994e4b313d4ec2ba9da821528e89d87b4c42c49d93f5151713717a0b721a9b8b32bc3f88328cd3)
(k 9 24 0x2d6baade4c49597b28623e9c8251311244ed3709d26e124bdac626252d0d07917425e1a2a1a6e2d2b095f1432bc8f923161222ab8b1a561434bd0d2ec29655cae9594445488917a35c26e578bb1ae2152f2c22fc2ed0d16236850d2f19a5bc2ed112562de6594b6342d28892b24652c54867196488888972e6664b08fe2d226e47cb70b735c2f87f27215c868c916932c5fa662b213a2869b9761fcaba7e13347c6496f0be33c174428cb4bc5f8b194325c2153f296a289905b51f4e410e5ba7e26c2dc730651fc4b89317a186564aa8bb10a334b493917a1a5111110b730a5ccb09410922cc4d88d4e45f088a6e67844a1a13b4e49999317a224ac94b21a5f85709c932d488f93f2b2164c68730da5bc9c889624d30a70a94e428618cb726c2f85b8aaa5e8f85b90635c5f82198a19ea58a199a26e59453844a3e35c398bf23c2665399227a2e64ca4624c50cae93f24620c8f9a93321649593d26a12a9c8258b731429cc90c535c335590b72ec5f86497a2ba3242f90a88809d4bd3316f48c8f8551ec48c7d03d952668c5057a6648c8507b24447c99b1e20c398bb92616e314870af2fc16c438c3b4a244bd32cc7))))
(br 100
(k 6 23 0xcf1764c4a293729e45c4784d49932d0f0bb174ce9752824cc31d1108f46c4b4c323e2cc5584d4d70c31562cc4da5e344a787b196265130991ae32c539171662ac4e8c32365b8cd)
(br 107
(br 135
(k 8 23 0x4e42e99657a768b89729631c5f8870bb30c4a886a261962746396110e2fcd31175f45a434d394142ce9c92d17a9184fd3917e25cc495d0a14144aa222226645e8b229e434a31170cb34c2993933229c5194329648c9f9131863c81dc790af314639395e41369c83ca5e30c4a94b0c744c31d890b2274b895d1aa28cb50c519634c5a91719e4ec3a89c8f62dca28b10b26a45e93713a4353502ec6b26229cae91729e2fcb711a33c2c4931352765185198e146a589b02dd6129e5f4bb17a2c456d4510d44c234af2960d2638cf32ca909a97a584a28cb2ce57519)
(k 9 27 0x46410e16e9a9522442c869266314508931f46a8588971521b43f85ba66284bd11b2cc4bc868f2152d48474999351264c4a19892ba5498517e3548c8c55e42f4c32d2059a6a3ea720ab17e59451d3317a8c8951425a42245ead61614fc51937123274418b32862ecab88712610e339520830b63e91e25e0725ac4e8a127a434b3a8e8d84f92f2362fe9f93d4e4254285692726198e0a389d46cb590d5042dd1d20a0fa918504c707d4fc9993b21a47ccb0610a92463e91f2769a82dd3513b4fc46a7257c1425190d30cd308e92f21c51c4fc6a98e4744e9565ec58854aba1372722ad3f106474288d51622748c96e1d43c89f1862cc354254ab2329a88d8f62c24eca32d42f4548588b590d18e13f1ad6123633ca918a28413e69ace1a64390532c46caf0658bb28621ca92140845d8851e431c7b0a2827ccb4cc625432a4b706d18e6a93632ca58bf2662145888d96e29c46d630f227c21ca10bb30c1745d9aa2542ec1e4cb1aa4885ea8e0a932c8d93a0bf2ec2ecd52bc27c5783c8fe47c25465a6658c2153b17e26646c692960cb50c930bd12a284869372361c82496223e2fc3f8ba69ad217a28232ca9166314508791642dc659732ca152a598f0bb2244793b0bb46c61a5e0d32dc2f43b8a146c4d8b32d42848293317e27c5887912317a5791f10a32c1e426ca110a32d990872a44cd2f0a94d4214b711a05750c5b9891526a4ce94135630ab28a7a6a27a998bf23e4bcbb14323653c2a45b13e9d8998c7136214950b316e4988d9412c25ccd995f2f650c9d89f2d624c9892304da364f5a12662662d8c1ac62860f68da6e296c48658b531c46d051454d4d34e517048d3d30a59c2f51b11b53cb193b25e18e58c9d92a28e99a725c4b095d13b4d511))
(br 105
(br 135
(br 136
(k 7 25 0xac90e4c4a393b28613b4ac9c91f56c299170b226c3493e4d413226a6593a29c9c8590bb45c4da0a20a6185d1531acc184e99a13e0f666a6e1963345b95328c26e4f97e11f4ec8f050c87264518cb136644829892d2142ac8538d2638518a11361f44f88f2f44dc16a4f8b754c638b3a8e67c8284cb526444ed71179574619611394d42649d15562421d691ad2f4d1)
(k 9 32 0x5643cad62f44c87b22e60c6a9175644685d14222e2aaac96234460ca91591fc2c4bd1612bccb1171ac2c5670a323c638b288d1aa5f84653b33c61895abe2544eccd0b3a8a4fcb490e1961aa9888d0fe2bc678c310e1646686b1a22fc4d8b113e23c5193f23e554a88954142b2544a795b19eb58c344c264a894527e5dcb288d126334664d494511e5549f9312ce1ac969c307ab59192b22fc8f89dab626c43a8e2564cc4790d2762b2508bd23e51c8baa604c8869962a4aaa7631cb0ad657ca991913b51c9691f6241aa4154f0d54fcad865aa230ca3886aaa2a24b58919d2f44a88748c27654cb095d1465a4988c75ac8ba6e0b6189334ac8b1226224b7196264b389fa0a16e5848283d2a25643689dab6264918d11462549d0991595a4b08a95142dd1907b1592dc4edbb17a254898274b7414b384ea462bc6788a0b0a2e4ea8e24e5144e92d13e464870919964ed790b74dc256415611a2564265451ab32c54d0d17a9a81ac5394651c2751722656c4d88f0a332cc70588cd2266245496e10e918a29735e42dd631354dc4d5472ce4fc2549da2e1363688997a32c54d0510d2a628c6391e2e85149dab22c42e8a324644ca39892d25444ad0510545c988bd0d243428c3d13b56c4d40f4c728e23cad945464d550c31c6a8bb1362c46195911e29c6595b2560a95e52319a2a6354508c72dc4d4548c744c4d4a992b18623c9f8a29625946aa0a2765e84f8b716731228c5b9612b64fcc1905354548d10cb31c18eac8a91a25551315348d8f15b0ca3449f8c751c63c50cac8a116e638989aa8b86a861c619050aa6c52b0d69a9791a20a15146a8af0ae31d1712b4fc2f4b390a55450d1925a14291896a9e0d54ad1312b2fc2647b0c751c5186393612a47895ab6438258b74dd39))
(k 9 24 0x4389c8bf8bd32cca93d1622fd472be10621c3f99e0cb31ca304f9aa9b86a8870cc93316a33c3e9aaaca4e0cb4fcc75845e53933e47caf98d2f60b13549d99e26a354b51393441aaa398629eb58b5865ac29389c88f99ea182848699e67431d370d547c33ca92c22fc28d2d0a92f4938438d50bf2f44699f1566348f9960c732cd10544e47b48c50c972361424b45883e97a49c2aca3022a8e5acb18b332c48c27cc723c0b64fa3e23e4e49590d12d5acb098630651d430bf1ec4e45f8639961cc5590e11f2fd5f14325c59c2548717a8d85fa7626a18e214a308515c3d8650e631a2d46396925628c4d9aa28e5ac8f0c72cc86961236678720d551c5186a94217e6184e44798e8f89b8f6236af8a78509aa142a187b10a474b088f1394b42851b20a6788d92e12731ca38ab2d647c5887b32c12a434a199e2d69b8972369d8ba2329f91f13960c4e95d0cf17a4290d16550c4e59d1dcb48bf29e4c43d8a327a4cd5b504465810ab28414267a5a23e6189c9762d650c4fcbb2c22aca396557c25a558969461aa5d94348c4e5050b0a6a8e9352d22846896727250d472c660c9892d06a98e9198d0b598e9991d13317f31d1f21a5ec5f99614732c869312a24b4415272724dd2b11f1354dc868bf1964cd3b0891964149c9310a908531d6525a30c5089ba7628e30c9da3e098aca4b4c723e4eccf08ea8e53c9ca561652a4b48a108a5443c8a31414dc6192743449d6746cb7))
(k 8 22 0xa91aa1e43b8832eca39632462dc2eca912a5a85488a0972d46115e18e2dc2148713e1d44b4b10911dc8f8970a92bc4a9a218e4eca709196e57482936033a26638af28a4c85f92b2868b86a8519a22fc8b8a8a6e2551113922216c538bf1420c727251a5626c444508f62c431c519a20f228c3998718a16c3487f11a2c4b189216a2e85199a0e65d888a2e1222644f82ed191e4b188d35420c31d1314e1cc4b88d18a2c45f8ce17619c2a96319a31d45099434c30d12c44288d2a2314b486314216434a1a15e4882bd612f2548bf117414147434af28c4ec9f07d44c4d4bca961794344f857a8644ca595d18a2c6428972624645488a5bc3444bd43514cb))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001100004000000000000000000000000001, 0xd5048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000040100004000000000000000000000000001, 0x10d73c9000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, false), (121, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3.result
