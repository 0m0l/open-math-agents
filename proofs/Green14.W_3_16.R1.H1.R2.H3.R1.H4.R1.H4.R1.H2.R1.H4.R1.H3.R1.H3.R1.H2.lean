import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000001000804000000000000000000000000001, 0x4105d5448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000003000204800000000000000000000000001, 0x1d5c48000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000081008004000000000000000000000000001, 0x1d5e48000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001408004000000000000000000000000001, 0x801d5e48000000000000000000000000000) :=
  ⟨(br 112
(br 133
(br 116
(br 162
(k 9 30 0x8d85f98a2542b45a97a2845385a95624a554b313a17e9585a9ae0891894945693b1d643c4f84514e5e9522c635c5495748455c6ba3245424c43d252667386d8d71ce8f88f92b14a244458ab0d72d47585e9668182b475875926268250790e4b48fb27a3141dc950bd26c254ab2ba1228a8a88fb2844086111229cc308d9472ae4cc8ca961ce2792f25628e8f95d0e71cc4f444ab236c25d6b05d102114878db15947c2057104aa483292528e3acb890f25627cae84516a5bc4a87336a5e84f89d15a1b6398e711f17a408bf0911744d1471614f4bc86d93a4ec268bf14e254599522fa5ac4a93b31449499a2a6089d8c51ce678b381692b0f640c9091b20c5a52f26e312c78a9a3e23e6d8908bd57c14a29c458ab11e0f456b122847149d1820f648937112238aa95331a6758b0e74cc6280f42a97a304544b531a2065e48f82d36a39c4d05d4542f4c513ab88564499471746d9c533a57450b9a0ba31a5e9692b233c739c50bd72440d150a5314bc89d66429e6791f28643ceb8fb16351c4989da661126d8b5aa62d281a9a1022a246cc8922284e289d332a48228a69b667447d8f1125ac818e71692f4a489118a3089e824c559152445d07248422811cb50ba3c8c513d0a15449291b15626ccc8c118a2b4bd0c217a28440c912a426c628a924a29c508ad17e1548a91220609a738c50aa47c5082a85e8471741583524239c79294224458832662848d8299261e436c7b29a39c5293acaa924ac568a913a204168a514243c598930792f4a98e73322ce8d8b38f624aa7895a7e29e4b98f0574dc485030db0f664c43d1b33262caf9b36242f54d0650c122cc78a51b68c89b9034557d08f84daa236c8c97a2cc5698d0892947384516a30447cc5504bb)
(br 138
(k 7 21 0x9283acab27e2444b8db1dc5485499e35c498bf18224a5d8628c317e3045da661428d8c515cc32c65dccf93f0a355c3f88718235c35ca91552d52b1713426549ba662d635cd697d1565988f2a62668c91b40c554b589ba4a266ac89ea32142ae96f0b34fc8b85da36544e7)
(br 146
(k 8 22 0x810ee2d4266ac9ce314204d897a09a50899a9a5745648f23ea98538cd08f2ec618f728e2fc95a7612b2663129e9b11d6a98a9abad38a49331ce47cae94d62c58c9e9592a644c508e723e09115f694a79755f4a99574ec4ec7ba9625c4f4c191323e54ceb0bb29235d8b2ac5245584d2f25c4a68e723e23d990fb4bc3ac55c8150c18a95aaa0db2ec7b92f0fe184459471592ac33c910bb28c75899075956618b899a5ac5faa20ee1d6a3859a76091574629761ce3085da7a2e26b86ba3e2ba16a5eaa210e2ac5d8ba17b604d88b515252c489791d6664ac93b23e55ca50bb1466645f53d4ac4cc519572a635d0f0771594ed550c0a9e674ca94d32e664aa844af250a6e2a657c8f9752962867393b2ee61c8c97d10f57443d371436245acd707714b2f4a18a523e17e7393727613b55d634f51b)
(k 9 24 0x11e13b19a9095326e6345d4c696a35c485470bd26e9788c8952de55ca89852ea5f4a989d654a193309d5554d11f055a9a908bf29e5b4a191925e4dd4112f2065556114145c9589598a276242aa86131a45c31495aa623ee48aa91e242ba9a12f226ea888125e2acb0a9246c276908c5484478bd276a394b28645c9f862a5e12ca98ac9174dc4eca0a36282b584e8bf5546d8a1036d2b1562769098a26eba97925e46ca8a9219a4bd4d1572f2184b598d186304295471b64bc5e8491212751914115229c738db16644c1525da4235c66917121464aa89daa617a4794d18649aba30a1fc518b31034cc478b187398746cb50a55f42d53715d51c36c6686d94a30c5f8cf26e9582f5a558458c6d8b319e30c609612665f4c4aea2568b8a98bd26e5f4678c31565844e95a19a2765faaa12b23646475aba236c295715a2d46d89ba3e30c368c111b14a20c5697a52417a528ca2a8958b1a362365d93728e97852cb3a364dcac9530c314a36c4e86719e958a48bd51c0ee9588714e23c4487914a25cc696317a1b4ba8cd296be917103266aa98a27636c679572065d42ecb30bf2d4c694711e4ac3355518212e20cc5186908438958ab2f43d88911a264678c113a5844988135d3d))))
(br 96
(br 115
(k 9 25 0x28a0e4811c6274b58bd50c5e49ea9a27aa48a4aba63c4854114d4cc2d4d49d9322968205210fa28c4895713a504d49331854b4898bd1342f4ce95d2244f4718bd096234c297928a4fcad94f2d62051511f2b29b86345fa8a1769e8892ba455171211024542d52d2764dc38d1f1763a8a288b9854f4ad94f22a4dd7d04f51f2544e8552ba12a909a525a1794f5753242ea454ae94d55c9695934a2ac4b54715751451d3732a47c5da321710972ecbe96b266a28890812424ec9526e0a9254c90c9276ae89e8d72e25751546c50ca697f4a429c3345d8961764f8fb0891cc4584696625c2ecab0718ab51c638974f4224871150292345e88914e3d81b456afa27a5e896a4213ea68450e428c5d8c714e2d45989f10e3a8ac94d26468427c8d17d1945f58d04d514164350ad1145d51517d2b29e8d6a5a27a5d4bd17127a50ca389122a44c4392d1d42fc7199a408c295909f15a5345e9129484097909f234569450752444f49932525)
(br 129
(k 7 18 0x27ab498e1344f850cb51751d5210a6a329b82b54d1c6968a6a664f5370c626ca793f2d65352f17611a2ac4f98a242be818c5da422869e96b2fa4fca692f26eae8baac213e2ecda862a5a958a08a995a35c9f8bb0bb4dc38d2b13758496b0a0a20b54f45d0ab314a195d46c26e979532326b44cd432e20c351c4ccbb13335caca8258c4dc9f31227a50cae97113e958e315b1a154cac8a1a8e9689ba368a83188c92a274c9)
(br 94
(k 9 32 0x18625c5d9411b629c9d88128628a598ab15a328911462761924b92a1860ca53a2e106104488d712a28c638870fe0a81289514424a5da5a1462ac6d4f421e328a2976da84a84f8cab785d85d9020944884a8ba1b58d0bb1f42042e9130d61024789f04b2346d8c712228c3e89a392534969892da5a4a087a04a8baa29132921245d97d09a0f43687d25a4947304894628e558d72562b4538bb0ca1a84889d8512555d0a70254a72d69e8b49412e243c95b46235451561445196f13e14e5687d1542042e8a2a9a5b42084f8da36cc683d1921f4ae83525a94836d291562cc3685d28e0e44a8ad11428c1349588f1cc1283d1635ac5ac9728e5bc4f4390da1f4b50c4966644a08eb33262c2664ad3d5f4a39370b536c2569e94726e504a32e230c12a9e92b28e12e6489695a5046d9855841e825d3d25a5f461b6a1466396f16b2fa2c26d4951b66355d09518e448598a34a44f8d295d25a5d8ea09b4cc4f93b1564a414cbb04486b87f33a4d88714c22435d3d1764ac64886928448fb13b14c130db0cc35cad05320c14c758bb0665386d8e628c156205490d44a4450891f4a90db1631b630cd71412445f450d6151c51c9f171157504b189113e1aca315625a4f4b31612ec23c244b7a5a494be8ab26eae84653734236cb798913358440b3a17115ca0a8a1414bcaf8ab2e244ca285196314e928b88d74dc4946ba5a1129589f0a90a329c4f8ab51c2cc3a8b513e27a5192b254504255191f58f08d2ba63c5d846a825149689f4a515)
(br 143
(k 9 27 0x145129534d49d5094a968d819c95176c98a282e8625496f13b25228a409372ea4ac89b3a04091ea294729a6145da921764fc4c89d059534549134b418635c4f92ab584884493e2341cc4395a15ac98a593218653811a9eab25c45e52915a29ca912110e44c5dade92846a7a35c495852a44f92b1861ec8c8590810bb1ae4f8c72242a5ad09d6541146d1221763a87d0652b23245487d29c29c5d04108111aa28c92b44d0a69561d42b8c30915646d81fa1e35c9586ba8e27c2cc619f65a88d92b11a38c4493d0ba2ac539472966284f8c308d2ec4a97523666897066a9a2f20954514563c514db2da624b492d28228a2a5d92562f25a82c88a112208cc8ea1126286d8bb32e4bc448ad0a94f4a08b516f12552d6b092902a693f0bb51d4904f93d09f2ec959b65e4448e3312c882ec9f8a929c5685aa9a2642287d18a5ac6d8ba0b2494c91a415650cba92f32652c48883186a2852cc32b430d6b0c327c2a4d70c715417422c9529c6684fc951d427cc50a2a86534bb0558872b421c9f08f12c2ac972a61567188798e1291d4a70750ab564c94941f654ca936c5b)
(k 9 30 0xab102102a183509d2644694d13e1562a44f97606b494c312515a17d4f46519225459125252224a68fa0834944e8ea11331c5f8329561f57509f14e254ab88f11628e558c71c6174c51f61455c46d95226c4b99513e2ac5c48114e2b54913d02508d4f42a440afa4dc2a44f5455ac1ea9228a57c5c53b0fa9085f4ca99d6856936a328408329b6334c6b0a2864f56d0db574c480ca2a45696b4944483d20412a9a14e2cc4793a5045e424ab58db0812743e92f13271413d4d09d095492265a8a28585252fed095d19a5ac97856aae14927a38d2522645ca595d19abe9692da624a085489e8ca2ac978c72daa69b50a96545a89d51c2744943995d11a4f8a7156334c51470a936c715452f25344088a0db1762443156b1124dd250974f4b694113a2b419ca73123a89ea520555f45e4b0a8a0945a8450ea504629910e42929e96b09a26c5489e96a2d6a684507244c9484fd493ec6b87d08d28a628ba11e484128753246922a08a93d134d48ceabaca8aeb225b4b48ca8bb2de31d491250b44556109f14e0b5ad147714495850e29b62241d4910726289e86d84d2749488915a315450db0d2a68ab04954d5848c8a33524f431c518ea0b21a96d2d235a2243a96d2d27249f89d524e290213e18a538e1a861f46d86293a23c4d85d88a08a5f80e4c52ac24a2288ab2a548454a961425e50d9551419436ca91592744ca9a0ea574ad14d24a224d688a8ea4085d8a39866b8b60538ca4086d15a1ec228a91322ac438ac8fa3ecca897a8e0b63a8519b65342ecd71744f42292932444c29c2e9491526b5430d63ec6b8c529a23d7508f0db0ea43c9f0731a42e84f0fa21c558812d52d)))))
(br 86
(br 146
(k 9 36 0x8f83d9ce2ec4b9210b613e329892522525087711e35c1a4f712b29658cab9332363ac5489f2f40bd2ed4525e44ca585398635c2d55707a1768d861b1e16a54847a8647c968a19ce186484a303b98675828ccf03d2ed530750735e49e9514dc2a43a88713655c6b86d31e50c518a74a411cbf08f184194cd0a32fa3ac8f8cd38c5d0b51d65583f87d81c87b0fe5d89f2241fcbf1660c42fc971852845749112d3ac1845193312223c4197a22c6894a5bcc29772762f4be9792e2276b0b420e4539492aa514d492d01a19a248092420b52ec5188b19a1fc57d212c659d3d1570ca2688908b2964a4d48ea0462847388925219c1908fb422345e8892f21d5750759163346107a0cd2ec24820c672d48792113644c33c870672861846d05d1ee3f833946136176618873ac1141dc472fc1b4bd5ac5449e9ad17a28c309222d647c5d850a924ec5e8bf25a224a90bf1662a24f4cd13d2d43344d0a929c1c81b44d0b51d6a893d6b43345f8a34a4448948ea17e1948d02e96a6b8618a95f41d4bd63c25a50ccd17e19c2ecbd0bf1fca28911753ac4857d2523444594a408158de8a327a4ecbb24216a7189086d0fe66861ade1d6ae85da261c607a7590e18607a5e4eb2ac29ce71452ea1b44897a2867b850c969766b85fcbb11214e7189910e5482f46b976194668f71162a4478e31845e4334aa88e5fa8e02538c4d92d21e2cc618e71161523f8719d62ac2344907f2845e82c94e1542f4a508b1d4c9)
(br 141
(k 8 28 0x33c9088315650c7187f1ae1b45d1432fc5985e90e52c2ed5d13b244688a29925bc668508bf1852ae669750973ac4894a17615612a062061564b92a1a24e8529a3157484a304a8c20e4669a536a4a45e9ad1a1534ba89d0ca504be8890bea769e96f14654851490976274718b31461025f8d70950745596a13d2fc668752ba19aa68eb0e626c45c7f1211dc25cab0b555c4785f9462543385e90e39c9314d0b328a3245f8a32929b89d1262de99873a5228a97849ada4f595)
(k 9 23 0xcaa822fc508e72ea718fb2be47c8791318954ca484486baea14aa094715323e9e8baa421472d5b50a571435c9d19296825c7514a274b588127e5845252b141254485515bc4851712d4cc4b53713d4a41265f96b2664ac4cc9123e39c2d65f88910e5485d8f74dc3981ccbb35c22c8f0a73242ec958a90bf5e44496b4a42fc7592b38c6549d0873426184f4bb14e274174932d5450bf2d651c718c499a27a2487594a1764783aa6e44c294a99472e2968a3a4219a4ac8fa8214e30cb794526e57ca98eb1662ec7306894a5ad291471ee6b8538b30ce23c6b8bf28a2a4bc8eb242344c95545143284b49d0a32eca291f1452a44853d0a34dc9999e5542944b4812fa4644e92133435c669554a42745a9260a52243d841072174ba9491d61943489d16a2a85a8cd14a55ca2a8e12d23e4096d0ca544999212aa1ec209290c2284468cd3444848f88f2764dcb086128a43c8c8891564a8aa8758c25144f49699a4648989e84ea8e5449b8e319e134898cd2825a92915516a5d89e919252514818ce27a4848188912a6b9861d628c224329765d45497aa684ddb51562545858d2f22eca89491521a15853d09f25a5a8264a51412a2c58a916ac48a6896a6e6549d0b54844843255f0c91b45e93f082242b589ba56112a0861b2a53417a818c351c27d330619762fc648bd2825353b11f295450a511e4f4ae815156104368399522742fcc90ca30c518754a52f)))
(br 81
(br 146
(k 9 26 0x2945a8eb55c4dd550e3544a7850a9a0ee268a70638ee978958a12364bcdb03b83ba6e27c1f84d24218a9e9b30b6ab94d21e618cf17e0731424bcc71d61565a864d2b54c4b83ba9e46d492960ee30c3355716a36c52553030c7755d3714a16c67a6626e598142558810915848d9531dc4693714a5d813a861564ac3f92f4a45644c8a193d294564310810fc6d84dc7751c14d531594642eca194b1524549e9551744f4294c5114161204a98c72422e8910b50b41b6d698a50d710ac8e652c8a861132204750a52aa4545c4a90f21d46689965433c5283b98a1526d99523230c6891e08a1d41dc5f8ba31454c7b1667189594b33a62c7190f2c6554674638751862d547147264b89436242044c8d490e3144887515933c6191915934438cdb16c6349794728438c628b522a152ae95f2a6744b08abb062949e956176344679b5166264508c316a16c2845a8e36354d4b431e2882882884e302b58610515d5870b31d6a98308a754451c63d0f5242d51911930e5d84793727c2444fb3a18a5580ea9a2ce23c5994d1423f8b096b17e36c1695d09231c40a5e14760423c9f0fe2fc8d8a718a1cc63ae21761cc68a5225a08f4f44556751c958a7a5e3024b48792962ca68a89296748d831c2715314c978a150d89163574a493d05e4bca199d1421645c51b18a2aca68998c32c659c9793d29a50c528ce4a4c704b18625c750812d42047b13e2ce17eb89d61d62d43a94e20c204b31acbd05e9472aa3448c88911a2649b8a513ea98bf19e2444dcaa8bf29a51c4d94914250c4cc52a9e5d8a58bf16633c9b93d106234448751227185d8cf17e2451b13d2aa3452909b9360e626cbb226554ab887132344508b331c2d43ecbb2ace7)
(k 9 23 0xe4a593d16b18e5b45d0e61a2528db102464a689b8a0a324f47d87da562c2b183ba2628e4ad8b09f535570916642ac9d0c529a62d4914725623ca78b31793145a8aea92296ac8a529a8184acc748428e818cd17a2d43e8a91d62cc6d8c7176534a10c52be5049994b0b66548aa5226e26e17a8c94d51c4e8a50a52ec464b314d44c1aca107d13e558fb147314a483aa421763152909f1565a8949b696a8222c6199d14e2fcc29210c75344f5131812ae9489e879314206959322aa508a089929aa4895a5e2664857505fa565a873a6e2a687858c4797a12f4f50330a38caa9571854a4a985f9574ad151750935845d5b32c6674624baa8e053102c4aaa17e5a8598bd2c244d4d08198e14a71a8216ab885a9474bc674aaa6e14a176d0a52366294a38453142fc739470a118a63937264314418a116a264314c30a523c438e714e2cc624e325e14a948ea0e32821392f12b2942997536d2d50c31cb58db29e24ca19490ab8912ee9e92f58c24589092534948b098110319b4dd1533a20c4dce71b624c2f5291034842c25e98a284535492ec2ee9b92943d1b))
(br 71
(br 141
(k 8 25 0x27a639032f4978751a21e49089513238c6787328622c2ac678d704c96b245030ce1cca18a514b38cb515328662893024c71a421d44c88b31c629530c61cc5e94b26e8786b93a1ae4185e9662c66d82f48f8e721e2849795f05726c284d10fa1423689d0d72544f54126e264a90971d48c8c532436c19d1f27a1b64845a98a1b69286da320a1a9a908c531c8a8818b522a46436cb34bc25cab13d11754cd709b12536d0f1031034f4b5a6e5d89b8b32e24844d9490ee21c5090f25e5348a8b51c636ceb)
(k 9 30 0x13d19208135a2c95d18a26cc5892136a48a11896a45d4d11754848985da522243ac30cbb1ee2944b8a918a33c648d7064a3ec48c6a8658cd489e9a24a44a5131745149d0399863248993217a2ac5d91313a8c832475abe4549b8a3a0666c174bb0f6206318619a216c2ec61a86136898488c92ccc711917644c2d4d72424a4528db28aa68a19132320b368c4d9471426aca1a6e166558fb0bd1422867b92e1521524ba9613e3148a9432327589b9451f64542a563186ab859a922862864b93740d610e313e1a42d87f0ee344538cf1b623e43c33d2d2766488794a4bc069302524a933c6d8a125c25e6b89b14a3249d96f28e1ec4f8911865e84ec9744c2d42d8d717a5584b96624210650c2aca70ce458a3a2630a6b8a189691328619c8b4f419d2f11f12d44c618a393b5bc87b522864b84bda94dc08cb314727aa983b9472262dea989ea6e50c4850f11328459cdb25e2b9761864387751cbd0c2af8a10ea55c238630a747c9d85b31e4dc47c9909b22c4b861a861ec4ece30879c64dca90bb136a98d490e2a650c5e8e329425c3188b44c1369b8992ccc70a697a16b2965ea5e33c639370a51b65545da5a1762d854a5220cac863a8e26e688615631a25085d96327a2ad3b0d7166224aa91925a564c78992ae2945a8c519e31d131130a951c773dc31c18a4c9221ec4d82655530c6888115327c5290f1422ac6d8639521a214e618c505754c598a12260ae6d97605d2ac348c50a9134508598fe1ac6d89f07730c13c8f976186264c7324eb1472aa3444390f14e35c1ec879432f4464b313e20c44cc939d25))
(k 9 35 0x16b0ba36c9992f2324842a86512650431c5e88923e21e3c8ab19e0c743c9b0c6a284d11f4a46885f8db294a8838d0f07931c268771a2154ba891126254529d6156c68a10c72cc1dc494bd18e24c50b5214a4eca49332a24bca08955fc252638cf31a20c6d89235c1dc2493a0a9515030a933440c5e8ea28ab68638d71b62fc9d88919e22c718b309739c5fc690e7334a4877126156c689d2069e835cc730239c498750912cca198d19a2851504ed0f1563343388b25e638b32ea634758d119ea686498a28a0929e89eac21448a93708d1122a4bf0a48db23ea2b3a2be5852f11f0832948c9372765249ea9a266b782494d292674688a693a2a46ba42121574a699a19a324534a507d17455052b12284750318be2be2bea1a7653c47d530bd2cc398b79421426b8ab49436c9789797a2cc5587d30a674498ae99a5bc4ecbf16114425cc92426297626e3ac4acf70c5584528db14e25c2acbf1ae166454a916118a2844a99215616a9b89ba8247cc4b3216aa687d8c33341dc3e9431663268f85998a18666896b4a2ea2d8a10cd45447c5986322a818b5a921aea698e14e21e5a8cf08fa1e7183492e0cf55d3b16612e558a50c512b43c898c910f2a4618ee10f2d4a10b526e7b8668a726e30cb08c917e26e7b85b0d219254867a76525330898ee1c65f8db1360ee538b31471a418a5fa9254c1fc5b0a71925088a952758648bf39c4b4a48a907b314204ab29a13622c5594d31225c599852841d4629ae0ea3153d07539c4f46286294a22a549220ee614628e71c6554448cd47c1843a8c543c1d4878cd18a2ac5b13d23e1d4598e71426498e9284589b19218e5f8a08c2a3e4cca4ac60d240cb31d612a0feb08b5292274a9052a7a5b45b4b512ad696f064a7ac48668bf544b88a10c715624c528cd534878c48e72e23246685594253431c629ae29654a4a12240d1546c99))))))
(br 139
(br 138
(br 116
(k 7 18 0x959b625ab197154c2a53d1ae186a3a6615e4f51f29e15e49d430a15f49c8998b32865542bd714dc36c971ee0992bc3d8491b62665389b16e27c4b8a9142126868813ac554e71710eb4e4a99372c6334608d728e49c8f0b313913635c6d8cd2bcb18bf0af5c4ca92f142624b495d13d39d1b)
(k 9 28 0x832820e363ca9a7a274758b32ba33a508479b655c38d4f12626eb885da528d8b89374b423d1f05d98146c489572b247d4305e8b52ea21c5fa3658c4c9411b65648f92d1ee3acab8922663ac9f25655431221c668b30db50c5a963189264c785fa562d69b8b19ce8d8f708f132758a991b4bc25297ab226e7544d9711b62442bc8f28a4a45e8d1176618618a715227c5f92d126186509591ee132758d117671a720af23d47286a28bf11e1cc4187ba524f4c794b12653c9b8c489e92f31e2bc999372ed2b1435d4a989b0a92cc5d4e30af2ea6188f92f2644cc5da5a2564cceb0932a60b60955849d1366192f13e13e5486199a3dc334b309f0b6718bf075aaa4b85790625636d6355c19d1cc599332f4499290922744ad57302176a985d8f6282ba89593225e50a361632864dc4d8db0b523c4a8b32f4718b18aca56968548eb3dc2a4b1aae2ae6686189912a36c5d92914211e759572bc3dcd484795e11e5da3e9c96e09595e26c97a6627a8d94512252c5487f0af19c47855caf50c2d4e30bf25ca388d8b736c2bc3d8972aa29c548a113e2565b8e309528a17a9e95b1b66189487b34430c8f13315e4c92f3ad070bd1592865789d0e623ec789490225e96830da131e4b4579ae2aa23d7d2d60ea4b4b712e3dc5f85388311f25c4d88f08d27c4e8913566748d89b84499a578bf1ee5d88f96b2aa2bd5707f23e28647c5e9a94cc5d9662b22ecaa8870c34dc8394f39c23e999072860e65b88f2d626c598bf25a1ce5d9270beaaeb083d90e16a55cf70bf46ce308f17352c46d0d13321aa28abae217aae8a0b3a5642bd2908f12e2ed43057ac255cce9850c64a4d4a7216a2bcce94b2864e44797328a56494aaa17613a398af4b40e69988f1334e4578bb25e8f90736cc1))
(br 134
(k 8 25 0x5fa665bc4e9271ae56c5052f2961454bc8f04b822a36b088b28e47cc496f2965b9b508da8aab86291b1d44a58509d5541749505b91b174a38351662a44e89f0ea254cd04a9524b57510f25e30c8d9320b0b2a998db0da51c4f84936a6249495529247c938c32324b4ba95e25a3148f9372aa2ec619d609999a4a4c30953aca58db25e46d0709d0953342aaa094a74897a5e44a962546299133657cd689da8218ab99b52ae99897aba09d51462a6e15229c5145d1c66b447d4b3125757524e226be8a2b0a1611344487198a5d4898e94b40bb5249d25aaa8aa95e095224bd0c525a94853895464c1)
(br 150
(k 9 23 0x3345bcc31614cc30d130f73129486d95226627c30d2b2bc3dd4521e03c9864e8399922f45c4af3ac0ea2d4c315344d190f709d2d4a28eb09d574629c61760bf1143a98a1768986db0a08a648ad11216a4086daea27a2ec948ba2a42ec62a8a14e08a47844c73a4e2fca29c6224948c523e0ce1167196654c9986d95519a174c28bf11e29c3a9530e35d49488928a39836cb70a7174eb1331d64ac6d8a918a57aae10e36c898b52f4c1061a7a22c4f94131a30430a7a33c8f95528e6644986089b0b24795d29223e508ea0ea3e86d9590fa328f72522ea47c9489118a5e854caf1823d8aa9522aa312504649290b222cb88bd0c2304752b444c6d8af1ee1ee398a91d62ea3adad0f747c30955265390c52d48998f34a2a44e85da8a1e41cc911b61f41b6a28f64a462a661769385694a1662ec295333dc4cc2a6998e649c990d71862d44d8db18244c9c8af8b0a265d88991e53cb711308983e5d8b51322a6ba99b18a21c57d5d1362cc9c8a28b656c9d8a9a96758a585a9952e247ca597554cb1a6e9782744504513e08a4793921e628228e618a49899b4a18a0a9472aa35ac482dd53060aaa4e8db19e23c44b2a17e36c618ba2aaba87597a204e9)
(br 158
(br 90
(k 9 31 0x2c2c698f6943590725e6ac52cc6a765b4a19570bd6d446c6098d1322b4978c52763a91f684c292111b0514e4d692b16d4bc5d89795a41c23c318b3186c6a9215a4e5191a22c2d48ac94b2422a6c29452562f5910bba722c28d92f28a24c6294731a47c90ba25542dc4c89cb5ac084a89b97a0cc47c8730a186908b0b221ae8c92f5d446c47ce32b250c29cd72aa2ece712725e4e44654524246c4e54b0bd35c1d4e70bb13217a8392f2ce23d6d08f242c09750a930254ca284d555890930993148f8b31b63dcc489d3a451c7495520e5284188f2964ac5d8e9181484a992f26e30a4ad1b0609c62ecdb15514aba85d97a23e6b850d21296a3a821612dc30c55c53a3e524d299312e49cc114708f30ce92360ee485890bd2be24ca48aaa0e514ab839a3e1d2c7843a8238c9ba56182624b091b20ebb86b9ce1ae2a43f8972ae3dc75a5e1d62cea48af0cf2dc46c9314147cad05eac26048f9433125db2a0ae06715d2b2661c64cd41093176204679871ae52cb30bb166938199a212b29c5d97a0d7504608814842f457a6e13215a498bd11b33c4dcb713741c35c8704ca92628399d22921cc5d8b724e0dad693a0873044998916e908d214b5243484e95530441d211493a45d8bd30c5249c90726e3a48d8bb39d7d)
(br 98
(k 7 15 0x25c9d96e266668998a533c274c31ae1865f8554e94844ec418e3304182575550eb4e4908f72cc0d25b98125e3a49ca3e24214eae9762362ec5b97a1821746197527251c4bca70a71864c89316b3a4a08bf17aa4835c5d89346c46ce915550c3a52b09c8f69985d96e1761849d09341c23c554e930caf)
(br 82
(k 7 17 0xb723e2fc578e90e726c324f7049a36598998d11c62447b9912c225cad0971434cc7ba26166554748b723e41ceb0a191f2c24bcad2ec43ace324548b328e15c8388f15e29c2ec451ce0af2cc439272521fc3c8a926e584478491ec9591f0ad3a4bd)
(k 9 28 0xa09292425f4ac8db0ba114408b70f2182c28342189925ad39312504b08a4afa1dcc123e2d6a38648af36c38cb730215e5e857a6e26e6b839d5d26e47c2dcf706195a909591aeaa8cf0ad2425d85b9492c250c5e9071213ac979592041542b55d07a948ea182276b093338a5a4d884515a264be8c0a422bcc29d92b232a7493a02b4af5d44e8ea4bcd103495d3122fa609a1062604ac868a723a8d4b0a155574990e311e2cd370751e44848111216655d4934a4bc2ec9d0c10753124cc348891765692130a27497b2a1867484533450c678739c68d8a908f96e4bc50c8fa7613a1a454b1211e5e82b86795a46c8d15539c2f5390c888b47d2909729216e5eab20bd2865d97528e5549088d9436547b9570aa9769c85eab21d62ec4e843ab22f48d8db1532dc5f85396660890a520bd13b584bb34455038ceb2662a91b16e26c5f8a919e8389793314315239d1b2de55ca58f70cf38c2f4eb0bb30c3ad0717f27430d4725615a6b856a3e14e54ca18a498626c5985390e1766d9290bb3dc2fcc793710e448a493a23e958a984d986a384694923e564a38a938cc11954515d11f514909691b60bd4e4909271393056f20e296a18b4a6624e28699ac22749b85d54323e24c228e70c12728c969312514469c628a4dc4e95351c2f43ad7559c5845e89d19a264938af5641ad2b09d186514549ae2b2d68624cd12e1146b8a926e274b09ad17a565810668d22044e4e317e514ac9c50ba7546b9371a20c460aaa2b250c38c9589b19a22cb718636c5d56f13b1eeb089315e224979370db41d410bd2723046b9ad15e1c6c2a3609d054908188ee16e2c2569260628f9190a72c2ac81894146cc4835c7b95a39cae8648bf2a45848919a0ba12666b2247c8c9211a447c978a705b50c4990716e4dc8d97a13a6448f92b17a154669190b235d8165495))))
(br 162
(k 9 29 0xb506711e758618b536c878c91ae2fc598bb099897a924a4a99632ec4d8c91ae2524dcb307b33c9594f08f0bf2ed5b07b5d42f50718d2d475a361768f84b8b0986344295412ea1b4184a90c322cab84088b12e2845288a54c1858911f1c64a8a994b08a2b236c978872a49093718646c4d89706d2844a8a51025a84cc978cf5849d2dc1762aa53c49b3a26c71871aae2c2599751d61769c9192dca49ee12f2ec909191a212f2ec90a5230c5389309d9432ec248998da55c4b854a360b091a4bca9094618ca294758a994325e25cab9ee164bb28e33c3f9d531e55c8f8410d21b4548ce9a232a12646a9225e5e8234528412520d49c9762a45d2320f64bc5995719e464f71841433dc5d92e204548720a90c22958d1ae29235c550612f4688c32443dc7591b52c1522690e2fa2a44896a0e33dc3dcc910e35c9d0ce88a1ae3094114a0c45f8bd2542ec528bd18612a758d71524495a12b28e2dc648c338cad94b17e21ca989525e2762fd330770e412f2ec9d1667b82cd3b5043dc4a89bafa1687b94e13b1664e88917d55ca18d7684286448b506a35c5d36a10e2d45389f3142663dd4918a17e52c9ba5e46c9096f28251d950e330a6544787715a166cb847aea2aaab8eca724651f0890bb1127b84d9b62548d8b316a5e88f89d25e5bcab90f26625c2083932252c4a9ce12e2a4674bd4a4c1)
(k 9 36 0x24246c2947bb226a4b68b8a9e3a4b09532964bc47838d2118652ca992756c4ed2b0f75644eda109da82b7873a6e112a387192729c51c7193a15a5d89b97a34a948569421a131ac286115233c5d9294e43ad490770a09829d91b1263ac2ed1320e2362752b0618d297871871a369c8b794918656d3709c91e5e85bcb712f3dca10bb11646c668c14a4c50c68998a08ea9d8b328649c1c9c62049089d04e87730c598618b613e2a8d11ae13a748a90ad2fc9ca9215a13a7b95e24e1c69d8771b62bc7591e0e9525371391d4cd1ee274439b517e3246d8b71d22a421cb51ae2b24a8a50c34845983ba4e1c6a182649d2bc2dc5490224e4781827b9475f4ca88f19949c51c908db2722dc9d9434cc23caf12a644c48d212ab094e27249c4c9832b651c7494205fa82524409534cc479372421c6b594b14122c7489b39c38c1529c8672927b9330f656c2b875a0e15a4084ea4215313a269213a4479261ee3042b4b584511e19a44cac8db0f2244751922a45b89595ec68719021531d45a93a13a9b81d4e3484529762565046a42b29c860a823a89912e126a4969149274a385d8c33ac5049c9692921c9c6292292a19021952749ca6e54d1f181054b222546d589634192a08a097e654668b2344a488113a286b885b85da866552113915a9b89989d3a4610c111e41c0bf264878f74e44b99514227c528bb20e718304598bb13e2849593738dad099a72248838e348438ca49375c41b6479d216638c55da915e284b093a12e43c7592115e23c9b8719423a4564492dcc506895e484314eb0ad114ce850c7547c3148d0e31744083507f13a3ac6d8693dc1026685b9d6274a51072727385695d14a5d86685096e3dc648999271026195b0ad39c41c7f1ae2ec5515217d484839392ba50c348a93052955454c49cb18f71264ac5ea8253ca584aa8e5249b8bb0bb27519))))))
(br 151
(br 138
(br 109
(k 9 28 0x608c14cc5394727249c55a5a2862dcf70cd6744b8998771393dd731d62fc1f42748127a2fc558cd2ec3041ae2fc9e92b2055705a26832a228ee6280c15855d21a29c7ba5a25c5595117e314910c51824485852d2d423c40b3219a2d4868229824a8929893446a45592527a5d4b89392c2244a902397354cae95124a2ac54d7932e644b69431532ecce834877272c589ea562668d9296b41522d52d1573041a4951395e42688912e4ac5d89117419c2d4b718629c868bb1531762d853b0e14e2dcab9563167b81fd3327c2aceb1250452ec24a8a1412ec668c112a3145a82d9ae2445d47c13e2ec2ac770ce29c4887b1323ac30c3a93a17666a3e2fc5191a146146478c30f62244d8d70928fe23ca91691465b828ca911c1d46b89b25419c239d62962aca705dac6152b9abe0fa204b51072fc50c5b89b0d62e635cb188a55cd185d8ea23c8392e2261cc2ec9292e112548c11251fc5a55106741c0c4751d62d8518750ee1fc5f8b51362ac479222264f46b95714e58cd18ab2721ee4a86186124428c531361ae244b50973ac5f8b72ccbd)
(br 91
(k 8 22 0x750774ac57cbb26e5143493f12d31c2ed4312d52c598f71362cc518793122252d1862644f84f8629766b4839422544a463a724ac314bf1527585089f14f15f2ecc59532962d2a399f0bb4fcb18d74b4a28c74cc4b84b8c728e55ca585da563dc57cc31664dd1f0bb27221c4a8990c654c3a93316631c4b89b17e3ac5192b46c51c62c3597625c9f987346624ab96313223c4d82d4bb33a284304892ea2651b0a14e44e54b0892ac274b314e41ce70409461025a88f21a674a185b2c60ea4b8c109f3148f8a902d89b09758c1cc4518b4dc6b08914450c73b122a425c4d93e2be8984498a226479760ea25c4d90e256176519ee2665389c8c12cc0e726d6316a2cc508a90f623c8989513e6b85d8eb1460f49c85b14e4aca5861136254438b32acbd)
(br 163
(k 9 27 0x4797631c838e90a618c9583f95155d130862262ed932f63f8a708d2743a84d0ab27c1d46b8b624e5d84b19e21cbd8ab9425182ad132f62fc9b15719c2ae898bf182664d299b10e18c1ae5597a39d3f089aae19d1f0a123e1ac238bd0ab39c264bf09b19c33d630ab49c4fb0e18e9b92d08c9635b4468bd2d65049c9452d25d4b08a113241caba66146544f705598e2825a8990ab3142ac73976156b084ca560ae1465d8ce0912ac5d9d21566085d93705b3042ecab27c2ac4d84720e27c5392b21d03086a06a589b85197e31cad8d750c07f28c8f89b1425589917e132ab84a4bd41c9984f8ce7584f8c988191e1824cab21424e83b26e0c15ecc595b4b4564cd1c749c23d4304113329c3c8cd2863445a8a118727c628ab2ec5f8638bf3ac43450899a5a4a45583baae09b8da8187710e4784cd2d31c6b92709ea5aa183b97e0a140c62d591534cce708f14250c8683a98e2ec0bcc524e464204c7a6655c4dc86ac65e9460bb14e2e9372861e4ae89511e21c4f84511a2640acab0672d45f8eb0da11e629d21462fcb985a9d6334ad8ab41cc3)
(br 64
(k 9 25 0x16d27a35c4898713252cab92b24a5d4b89611731ae5089ea3e3266356913d4645d4d69192d24f8b899a21a39c60a5227a284750e938a4949b95729e1d4b89291032e244ca182e9524dc7599958455dad0c15d49e859232968ea8509636b55104f89b44c2cd031ce31c5a863ab613e6183f97a13e26c7509f252338b18cd2e2a588189f2ac27c5f9d613ea1840d5f21a2849397118661c57d3f2a25145e96331625a7582b8e950c514a1a3e1d2738b38d99ce40c28d7112e6344f850a3e5a5332ec41c6085d98e5a48c8eb03d26455cbf2b628d2b564266618544c340c938970ee1462ccbd1ee2a46885e8d13ac224bf08746c2f447ceb4ac3045f89d11225c538c31563d89b92d1d62cca111335c2566193325244c9e91b10e668b898e1714cc5451b2524948990727a7381d299aa64342252925646c4cd452e261c4cd69028a9ece8739862f69b89b91e182519510a712eb08dbb122acbb63c44c4f84fa064f4494ad89f2a244c508cd30c9b827d0352c3dc81a861464f51b07ba06186519431529584952b27a6385ea5211f27ceb15307f1ce1429f9530b69989711e62423d4315623e7589ba560a357c4f4e91824350310327cbb095abe50c998a32ea27c8f8a135d6b)
(k 9 26 0x18e2ec618491d21e43b8cf266684468cd0d70ce608950ea17a628678a318a2ac4a96a26e25640ca2ac22f29c8b0a322c2c895135a504504685395d4511322843425c4bb24a1d4489392961868c88fa6e0c72ac8713f28a6b88c8d11124f4e70a31612ad4108d9ce4ac6b936358618eb21a12a8191b23e0da5588f02297639d5f07f5d41fc9907f17648861aae0911fc610b51a230c868bb1323a8688a319a67b121034ad070eb1ce344608cf1ae11a39c67a6627c218689862665084fa5618c2cd432722ece724a53ca89572c2236168d70924345594b16616ca18eb25627c359460d658ccb97f11b18e8f90d2ce146d98a0b1627c2ed430c74ac2a228a9e21a27a7398618e75a062e639cb1a0e2587591b2ae44c958cd19e30c838391824e45989d13e9488f83d91a30ca58992b62e6a99292ae1462ba6198f19533c758bf4ac5cc818ea13e47d4310309f2850d05d98e30c7588f0c12acd685485a47c40d0d24458c4f8c32e2968a99710c5514548cf18e998142638bf19a468368ea2dad6836b6a2c2b88cca0e9c8638911522fc608b513d2ac2ec4510e738c78608bd1442b86191e0911ac8712b2c2818628c15d42ece902d1ec4ac9908191e26c52ca31d617a464b30a93a44b86185e9662ec3117e12b494ab1131666648196126423d2927c5845e8bf18e838618bb0bb494749ce16718ab0a721c84884890e3348f96718a2fc2458b09219499845091087584c7161122a2859d451642ceb0b324a4a1816cc718a30c19cbd18233c2f4bf4ac1125e8e911e0841e8cd13223e5492d064868134a919a2d4304b48452f4b8846860912cc83a4510c4114a12ec2ec40c99952bc84b89c8b61465d8448322969585ea523ac7517559)))))
(br 146
(br 123
(k 8 28 0x156959872ae35ca695129e51c4f97b3065aca584ec50976b193331e256a485490e2663d81ccab46418e5e8a1176544a683ba9225c9387b28c2b55f0a49768f84a53b11e1ec9b9871ae52c998a328e21d4314526e5d4c784733262cbf8d728e26ca5a5a28e2ec29d7317323c5989493335c8386b932166c58b08a29769686b9632ac5cca3028c7f27627cc98e658c6b9434ac2663b8bd464db1432666ac2cd4923e5c4968a331a464628d118e2c25d93b2567585b8c10a89292f45493d31a55c679661665389f956182a384d84493e6d85e8ad13e4a4a31291b66b85598a276668ac8b9abe5d89f94b2765452b0bd2e652496a861ae57ca39434dcfb)
(br 93
(k 9 28 0x5e4fb0ea6186188253cae92719e4f4a88514fb57d891275acb189f8afa5a898209d616e3125351316630cb1a3e2a2ce82d423ca914a968749ce5445700ae54b124787714a234a891316a49c7587f2322fc4489736c324cc8a9ac2998b0a563145ccb396b2c25754917924e1224cda107528c7594523e2ba1698232a17336c585b71454a43ece725631cda99f12962c25a6d90d36a4ac63b0e49c5ed5115d18e61d9d17b1668f8b092d3ad892c62c2998b09125246297a28a2fcc38c5226574958bd93321a7d87daa628e5588f92e67c3f899a3233c54c9690d19e1ed270649f6286c399d544664619612569b8a495f30e4dcb09195e45752927c47c5ccfb0fb39ca38c719e2b2998b9a569083ad1f0b661c318c719e4acb59ab15658c619371b650c57d131660c318a9bb3a2fc186a49462be4cc758f61335249593d4642baa98d11665dc679612c62929e89fa262fcaf807d5f18e0d72dcfb17e9984884fa666285f93327a6d85f93d50d2d0b39612b25ea522a6102998c11561ec5992918e28c868acb162be9b84db0e49cb584ba862fce71ac6bc9e8b8b2e31cc68af9a764cc197714526654cd3899a1a6ada11450ab4b58913312e27c4796715647d4d09703e23ca98c723e2ccbbb3e1455652912d17328aac94d292434e70a2ac621a99a4228a11e6397325260c4b8cf29a4855d0bc99d2e23157b23e9b8558b31435e49991f3ac524628bc963226524c492b57ca695d4fc2ccbc98d0b75c4ce98929a8c8b98ad29a314ae92d49d3b)
(k 9 28 0xeb09f18e47c3ac56a56252b9875a8623e50cdb063a528998d0a95c4b182a4c72448907593e47c6396312235d330a915a598a5aa22d412231cb1a3e2cc6489b16e1664f8bf1ae36c97063a3e2b4cd0a128c938c32b258cb88abb363446b9454cc4d8a29b617a3f828ca94a41469992933418616ca3ae663833b0e15230d2b0a11924ac30d6313e484438a957c30cbf0ac93d28a999ce0e6a88a595f17e31c9e88f12226c7396a186304ab14b2e639c55a3e064a526d92e0a330c9387b091186ac8609562946d83f8a32a40ecb72a221c9089e9661462cc8699a12e8f9f65384dc5593d16625ceb0b523c51cc1137182a585aa7e1569390d0a71473acc71491f64ecd687b18607764c34ae22f475a6612b4ec584bd4a4304638489d68f8398a32564fc28d2924e25c6399a1422f4c93141921ec6896b16e999132561924acb995d0ee52cdb18616a26c9598918652cae8a2a929f893a8e2842d48f12743452cab26e4a41926d92e1b627c9b92b12d2d49e92928c525510649661dc3245b959316284869f612e4a4db07754428d4709f5249b8538a330c9599a0ab3ec8990d26e4a4e70b19865e494889a76136998e70f62665998e2260ac8e6598db13e30d3347ccf)))
(br 162
(br 141
(k 8 32 0x39c4d97655c4a89d26e3d97127231c2eca511a4acb18409d223c4389b12a1763a4b50bb0f62ccdb073244670732ac314af9910e6a9819c5988f0bd26c5597654c4889e27613a3d8b30fe23c438951223089e8b32c6ae833a961330f62ccbb25c6c45e85996e1fc4eca110e2443d8b1aba52c4b8760598f63383391e4e42ecc925623e5aa062662529d95a13a3ecc105f31e4eca084e8ca2761222f9762663f87397123e534648fb1a2b383297f12e21c638c11364cd2905d91e5e82cc8f2dc3b84a53328435c8911f192818678b71762844d94129a1669996a09d324950999762cca688fa064a4a50b74aca905a8d230e679372a258c4f4e72ae2dc2d4c513b4a45e85998e5f89e94f2ae54c2f4c51124aceb)
(k 9 30 0x819972e616e958ad29e1a46b8bf2ae31c5483150311ea38b3a5a2f23eccf0b5a06b681a53b3044dce70db05d9829e8a513e1424b4f72ae52c9989e99231612e7d9572962cc4d87f2b43dc3eca10fb2f46d95753c638c314f27a758648c713a06b13e2a9764f46b8c5152304b70c10c34f439d7951c2ec758c14e42b4174c79572a6248c14ad2913b20651c5693913d3dc1ad432961ce9996312283961095ab235c2b551152a480ca608a09d23242ec7b16d2e22f4398cf1925d4c4b2631452a5a2423095d12123ca58a39032a440c7f2f225c83a1a32e1472747395a508ad0564dc0a8b50db534b38e7082524998a52ec2b4cf06891e548c505d9a22b42eca93242865246287f1d62a47387b02a36cb38a52ec679331742d43acad5d42c64799f1ee60ca999330e55ca58872860b32b4eb1ce3ec3989f2664b82ed7331c2b4648e72ea30c4e8fb1663dca19331b60ba639222666b92b14d2ce0bd2ecad0ad27c688870bb58c2ece70ad25c2749109131ca38d725633851cad1b6564628ac8db4f4a492b2669c8758970a49912e23acb6b1e5e4cb8b9a1a2e62286d98a504bb1671ae5482253327c5cd4b13d4e4276c795a1862cc5684108a64875a8e055a765d9934ac224a0a5260813b5cd3332223c9e8448823dc484c52565d89510e13314cfb27255c4cd4b13b15a5985d87b8e650c598d728e4e4548952ae6d8a98b34344ccc32dc33c67cb18ad1422e62e6999974ec4ccc4a7a1b31ccfb1532acbb29621c2c662a0615a7581ccbb0eb4ccdb13d1b69c8cb93e17631d470bb0ca2b45a9472ae58c4a88713e31c4b94b1566b8558ce9491225d8eb4ac31c564a118a2b46085db262549c94b0ad0db65c9e9d6133174910e750cc33a51f))
(br 98
(k 9 26 0x21c6398211eba95324e284b084797a17a5b824a2617a9484dcbb2c24a443b5a2b24a53908f32423c990b097a52846ca529236cbc8b0a8e3245053716e0c11d29b8c91496548da4218231d5911b0b73a4b094318695846c771865648193205db423052131a1a4509a9132644525612365442c2a8b5a2945e8921925ac5cd1b4e4545131392b660cb49512da6b4caaa611e31c4b8a314a0d4bc8b98519d644c619420452849d13b33417a5ba5a1126085db2a94aba15d12c7d9a508d5744cad254c7d8952569d89714a0f62ac959912a2295952be1929b9752821b6062518ab17630c295031ad54c758ee1b6644a08e91121645b94726e968a39395640c51f16b26630c599ad28214417e608a318631c59d612ec9c83b8d63ac9f92725a40c2ecb0ab2146264b397932aa38a088f5d4186b581da8e9ba9208d5752909da4e83823423ce91225d8f71d6044a38caa564b41451f05a1929d90714144c085290c8a52248d4a725ea7a11f54c5cd8b17e53c958e293a6d4749792a21d22245e8992929b85d13b4e4b0ae21920eea08891321a45e8a10992ea47c6086086091290860a360a219cd715956cb8a9208a2cc6d94b27e6b4b696b133504b88c92f2b08565272e229490aba0a14ecab84d36235c5e91f4a42244c9632b218e4895b07551c0a86d97a324264a54b50d)
(br 90
(k 9 24 0x791492ae654a393a4e42ed5111b292624839475b44dc4dc8cb6a46ca894b5e45445448c9572e231ca39432c63ac618d747d750bb16347cf711b13a47d33276ac93336a5d42885d9d62a4a190317e28e7d9332c68f8bd29270c9f9391b6544b595957c4ed8924e08eb08938ab12a26c6d9195cc3ecb18d71769b8a9a561030bb6545999e23e438ad13619e344549ce1765f855a766d42054d0cf6241ce3b8ad0d26d48193a12e274b70770bf2ec4e9570fe6d87549d25475a369e87d89caf241c7386b32a57c2e6bf91f23615a4e84e92a41c57d890fb4ec274e713b3126386ba329e89c89d7142ad751791035849c8312a220e2b4d1232284cc92b33d130910996d43e8871b618eac9471562548f8da9ee5449b99d2e20fe33c3a9ad2e2226b099d5d436ab588d9b651c7bada31ec599938aa082dc9d2325252109d31235a2dc9c95b1a2b083a53d13a58447d4727218e5384f595464bb8439392ac49c8f9ee13a54c9f5641763ac6daa631c819130c12f4549d532258ca09393125856d063b2a2c25b47508132a52c6ba9ae2870c52aa6b8849cdb18e3ec818eb2666644f513031c752cc4790306b30c558eb47c2cd8b29aba8b88eb29a26c4f8d7272584ba8a31ee2e25649c82d2ed371712b2322464754852d)
(br 186
(k 8 27 0x9388c91f12e4e4a89472d6a994b2c22324f43351f2d662c6889733c49cf713612d3dcdb049d6123c40cc716e26ca8aba24e4b4fb03da06575370a3a5a9085b8b31462f423e6197931c4b9214344cc5b9570fe2065186695a25a608970c12f51315d27a8d863861a3e758a69790db4f454ceb075a3e9b854d3d3ec23e5e8fe29c465991195745752114d2f25458b08c9b6b0826cc723e2ac9d8bd2a255c665032661f6b08eb14d62d1311f11f4f4508bd46ca50738621a25689f1ae2a45353916e1899147c3089ea4e1a2b089e97a6b423e9eb125c44f49b961504ac89b8eb54430c7d8eb1ce4dc55aba28e18218a4244c51c8fa1a2a25089e9412242251b12167495)
(k 9 37 0x18ea6a3214e2746d8a3a3e23e6b8fb26e3ac1a51311923e49cad25613a3345f8a91322b51b4f4ce8a6a4217a17347d4d2ba4650d14231215d22413529534488ce95a1124c8aeaa21d4748688992749585752919a50856899644285610bb25a5848c97a2422f58d09d5e4274678a6976176574e70c21d25e8a726e1d28c874a3e0aa2e874932132968ad04d4a53d0c709b2066345092d2325d9610c72644889997e13331d2912d2f50d089434a1534ae95f2e26f4ac8512ec478e72c625223cc90bb15d2dd3b0bb2ba52cb192727c5852b0b3161534a30c741c4c85d89d3a4568910bd142759910e714e47d190a6a5252c3f9631424cc93891256264568e9322274b891f3dc4a47505d91915a28cac89a1ceae875322908274ae907312634148d1132a68f73221d4aca0626e18b6846892931a2f54d2be43427c4e99919e1945395b14205d2dc9b58426e5849f12436c57d295741242e8a31d44387591e0b317e2ec5eac2488869592c24c8758f713a648585332b52d056a42bc894889b3a40d510949520c4244e90e95743ad611331f647d2d08f29c584950838eb1764b55d2b46247489115a4dc95874a062ac624c709692b4ed6112ad685d88f2523443091f0a309b2ed4d14e31256847a0e0aa7497a0b34b4b08e91f64dc9591b1132a4994f5a52949c949)))))))
(br 157
(br 146
(br 123
(k 9 26 0x11660c4b9ab10738c5f8959564e4938bb12b33c2bc910548ba2b45dd4d04899e5a8558ca35a9485b99a0b7534a285a8ba36caa844ae2134308aaa524082e98a0b650cb18c515a5e8678ad0992fc2ec6d99a1c6628c117a22825c4188e312b9860a9644c2d5b315e60c9982d44baee7185b8892657d06091e22c5a8911c6314194bd1d46912d2c218a7195516e24249c9c94929e559290da31c8f94514518e33c8b2ae31257d0729619b2dcfb0fb20e758839a11825c4678ab06095a554fb2be52cbeaee1f638d331ec3a42ec8f20e204488a915a2ec4c83ba565dd7d12e52c3a8671222b42056f0811ecc10e329c2bc5d99a176c48299a22de18cbd0ab33c1825593318d2bc6688b19e34452a5217725c5da8a06b28a134c11d22b4bf1131433ac7195f1766391a2e2554af8470be19c1f86318e1dc5088f2e651c679632562bc7da6e0ab304234bf19a2d45e8bea564b4a1860a262969393704691e182a18e919e524aa97615638caf0bb1ec5b86084b8549025b8ab18a44c9b8cf3ec9f)
(br 113
(k 9 22 0x4f2ac4b83393e33c51c8f0b51827384ba6626e5d8b79452924e4aa8eb1ec1ecc70d49323c8479b614e39c554af18a1921826d93f2aa314990a92941dc418609121ec629862ae6782ae6095e10c5285b14e1824b8c92ac1ec4b95514a20c5551f2b40a630c5d8ba1763d8790ce16a7389e98e18e6783d89718a2d46194b15a294738af3342ac5d9820ab2ec638c315e3591e0f639c3155529a4dc568db14aa1a4e1475542bcc50fa31c67a56073912ac93d27e3acab94b18607d4ac9917e27c5384f1b64ccb715306b39c3d9472560f69982b9762ae6d86d91a16e6186684b96e51c9f05b97651c7395615234e4b8c716c16a5b9b332e51cad44c1dc324b726e464a58c512239c324a50912d439c990e7192638a687b47c2fcb30e72bc49cab9b60f62453912716eb185b85692e19c628910ea2d42b8a50cd234638569ce1dccf46c5b19a4f4b9854a8a1128c8a526e27a4b82d8d63145a82995e15e4f8688cf52c568a486b2ac3345b9820e612263a260ee16e4b9b61b630c20ccd13e2444487d15a2d6334cf0ad18d2a4c90cd18230d1310d3146909719a4cc6197b0d113d614aa95e1569f90d39d07)
(br 103
(k 8 23 0x2cc5a9f62ac5b8530fb4cca29f62fc5987712219c5592920ca384fd7755c23c6691a16a5bd2726e0e68382a4670a91926248389715619c3a8b527239859a661523ba3613d46c9f8b31d212e1568daae142b391f26e41c47c8d9b649d5325616725c4cc25d892dca990711b4e49594744c12e5a85a9167389f883a4e1ec1c8891224a4538ad0a74ccc30b311f2ac6488b12e2dc9b9572c60ee2dd1b28a29c30c7b0ab49c58d070c54acc7093947194638a51425e47482d9220975bc638675fc8f847a8a15a39d330b0a26c18c91931ec574b796328a57d6b1274dc44cb72520732dc7387396314c478bf0ce25c508c48b544c639271661669ba3622620c3e9294acbb)
(br 98
(k 8 24 0x2aa2942e8308c12ac4f444c95ab2256ae89e9b6a98a48ab14a0c44f44697acd83d8992665bc451422365159d0ab12236855986292554644bd2728f85593326e5f48393e16e27c6d91317e41caea1a29d3d15e22c668750f230c8387b16e2d44f4891222645085ba664345bc9f1a42ea8f93d16b256d69634845f4ae8e91426d4c685da925d4c894330258c5f56f272554bc99d13ebb88689c94513758caa94947c6397919a44c44d7d2a6292d485bac22fca792b5c40fb2e241aee23c338af25647ca29590af27c8393716f0914345f93d2c2264758b726e41ca285ba561d67d9861762d5131134cc234c751c2dc558a10aa44c368fb0bb36c29c5d98211a5988986d27c3acc305d91a6680f4bd34a578cd91f20e3245da1a0ea22c4f8af11a3343c90d29529)
(br 93
(k 9 27 0x13d23c9094517e0a949cc12ce1864f4478ee27a3389710d36c2ace732631c06749c47a8e2a4528869ce74823d7338625c5f99b2aa57c748ad28a43473a862de39895a6e0d230cb716611a2426189713f31d130e954c4ac9f8eb12e39c599374a42ce3049b9271665e53d1d2244a988cac64fc4855d2c2122a489e98e36cb89390db5145155f46c226a395f2ce49cb18eb26e2cc7389716e4f82326957f352634bb863a9a484c98b730224e524acace54c50d4f127352ae893a6e9e9712aa4e4525452be44c758f60c12341dd5318e30c568a996e0d224466c7b44c2342dd1b1cc538938bf2a64f846d530ce57ca394f166554638bf25a564488a713e4a4e71675153304118528a3129e9a132628a999531854a4b38a1a362b29c8d98c13345bd13352af8c68cd554272af91b36c684908db16356459a9226ea684687b19f30c8d96315654c9b96f08f0ab57cc707b1064cc971452de2fecd9772a61b69f853a6658cb714749c2f4608b51564e4a993f24e2344851b1662842ac6519a244284558610ce7489495a554e75cd1f)
(k 8 31 0x3eca3ab22f49693f2ae4cc63d6128a2445294d5fc8393d2ba31e9586086d8c34a48b1372deb88b88c212b27cd114749c484ad0c344c39c958e61823acbf09117a2fc838b715a4b82952921a4dcb8894a8e668514c358c1861ec831372449598e1274cc1326495e2a44b89f16a2fc1929e9ce22c528b709736c1ec618a60d23050708146427d9d09e8c316e7da8a1825582ac9993930cc70db2de3ec55b1218e9585153321a23c638e92de624558ad25627a908db16675830d0d1562d430cfb2425145b9071730fb30ceb0af4ac5554310d2c24fcb38e91b6334908fb4cc4ac50d3d0ea184a288b2663acc71cea385f8af2663ec608c915a1165586d98625c30cc70c333459a522a639c618db15623c59ae21662bc304eb2423a4264db1533445bc949451591cc5b8ab30c4a4305533346150d051d3d30ca187b2aa2cc6698e8f94e15a58d1b))))))
(br 162
(br 32
(k 9 32 0x2ec5e91f11629c498cf156284ad11b584ac97d11215a2a82ad1b3ac2ec0d0c90894854d0f215a4e9470a119212c4e947124266568954e417a75a0e1391923d98e15a32450561312534968839424e4351b60bf1922244e9611ec248570c627cbe8db15653467856a721765e94112931cf70bb13e6284f8348a117e568bd1565a838c830ab0ba5d87b94e2fc50c5983523e5684e8bf11436cb513d2542eca484d0964b4348bd2245ac598670da1cc46d7d0f6564c5059322564e709517a154c92526081ec9d0bb19e31c930a927c5f82a98215127c8b28213a2b4508d21746284e9a52fa449d217a2845688c9512548386d9531262b49996717e22c9ea36119185390a191f5342e88b2aa5a9370228308ba348b548427c3487b5f42549c8352fa1542e84916a46418a56191184a8a8217a27c3054d2242562e8a12fa62846d730db43cb49392de51c1168dace1c69b9612aa21e8c8c711b3ac314b31192965849b9472aa3a53d0c527c4f57d09d09a554319f641c6149c93d3dc4f48c91f2a627d2b5dc38c9e89d11629c598fb2327383dcad4a4b7)
(br 47
(k 9 25 0xa593314a5d51f2c25248c8cf17e4a49c9214855f2ec5985da6e0ce5a89d1373ac286b8aae4fc3ac5f92e1371ecc512117e18c5597d25233c9e98e8d8a1aaa12153547090a3639c9c93329a27ca995918618675a1e286968fb25628e4fc86854a6617e8d8c725643c62a0e12e12b2d50736c29a8792123e314f70a0a3627c254ad2d28f87b232a683ca726bcab84fa6e236be850a1a1927d9072aa1f69692918a17633c628890c2344638ad29431c8f95751c2ec124452725852b0a115a55c7b9072565045285a86298e4a87b11216a4f4a91412329985d89539c31c3c98612e7d8ba5b82a4db0d639c5b8b311f25436c3d97612a1a8674951b62284a9922fc08a5b8c311a2365988395651c2ad2b38c2044a96a1412dc1a4572ea1dc638bf11a2b4f705d11b5f41dc9725a6298213d2b24e89f1860f609a4f45d2ec498db05d33c5642e8aa13a4a8678c22e2448b38a5a3e50cb09372ea4cc839395341225089d12b33d511515044f411d2b15a2cc8d91927255450afa19e2cc458b72942948c92108b114599412fc4cc46ca5314e9)
(br 17
(k 9 29 0x8f88fa860bb4854d0ad0c717e49a42344c48b397e4dc4f56129a5d8558d61894f5030bb3149c85d9b618e314eb14252c3ac9e9332541dcab85d9ce24c6794b17e4dc6d9c68d8648ad1b619eb08a518a4dc4f8c32664e8a69f612a05d2445d93946c618568ce2fc4f9591b6294aa96a14e0bf2ed1b27254c628e71b65650f11928e4a52d2562522527189ea3618a5f875a1a43c4a46298605d4a4db11b53443d371291b695a0e20e47c6ac50a523ec6795310719ea696106615c2b5392827b8254972724a42e8c318e0d4458ad0bb31420427cbd0bb5348d84192e2ac34895939254204ad1372426188d942314a096a1912f4568c2159284478831162b47b89623e14e3c89521a4845092d2560544083986a504129290c25486189f1922ec508a70950926448c8a11ec958ad1523149d04f96a2742ac9709d39c568308a72ec2b44f916504a52dc27a11e4e92b0b22442ecad17e20c14c810312545508c8aa2e846d490e309f36d7d1195649692b15947c6194712a0ee2e83908f3dc2754d1942b4419f60bb4f43b8391ce31c598c313e2b4bd14309a2743b8c716e41cbc91609ca3e484952fa5386d96f1ee4b48f94109d39c5349727230c5e83b9c65a8468be8924cc96897314614908fb28639c8f88b152235293042946394717e584aa94920e4dca995918614a8f81eca518e305191891212953d2720ae1422ea56095b129e97a122174c511b2a231443cbb28e3ec9b955272126958a10c4a364885e8a38ca8c8c35f45f469cbb17a33ca593716630c9c8678c515a8f9030a54342751912a4f8b98e717e565330bb1843152d0cf1d6464598c718623e5e4bb14b3dc819432724b49b95b0f75d454d332c241d4d0a5504e9)
(br 2
(br 37
(k 8 27 0xc10e9156328831162d65684513312e1dca90c22ae4dca394327241ce30bb2043a4b305497a4985494e08a5b8a099e151504c91a2176508a68f213e26ebc9512d45b97646cbc8c915a1ec2e83d1d61244b86d0be96a9e825c813041341528208a468509cf4a41a225cad1841e4250bd12e2d4a9624624608b512e24c5386a28223427c973141d64b8a116a2cc2dcdb18a15a9c825cbb0bb14e408b50da60894aae16e1ee59cbb1e459c46cb52a42ec2ecbd18a2cca69d2a988390f2324ac338b31822365b8e31a222c538611ee2fc9089ea5233cc70fb17646c5b8549d2344234648cf2b43a4a10e91522ec7911b2fce7)
(k 9 26 0x15a2449987484e8910912ec5354308d4e4c305d2a4248970ce8f88f8912f40ba4894d0bd4e41aa32122be8be89311a8d82322293a5b87481694d27a2f4c32d44642344ac5d244be94d08a3dd0701768d8f627c959222dc6098a04530c308a915a6345e8489123152d0321194ac5b92d15a5347d97112e40ca090d0970ee1ee5b8e909a40c688879ce13a5aa420ba25c4854d18a2f48f14d5f42ac95a0e11e38c30a721a22f4ac97d2e25353309715a4682865d9ee254a38a69b614d5dc4f27a2a6ac8a19ce1826183ec975c41ee268c54e4634c88a4ae21e83159d09a308a68a99823ac62a9616ea08d294b27a24c184a6b0a05d986bf9411cece85e54d38ac98bca7250cba9d28f850c8f9b631436d411d24845f95d2965f4739030c90bb1ce5b8a092636ce30ad1222fc758b19769ea362a89095d13e2f4688610da22cc48650832b4838ae98a0aa1e49d2662a52908d8bd19e9e8eb18631c31c648c34842f45697e18915a8d8568ba2846702a0aa12871a96242a68b50a69767b856a720ca36cc794d2d638c4e547266266968b511b0812868fa7a09247d2b11f50427c44a52324c10a911b38c2b4931422244e8db16a2f46192a0ba4cc5f5393149723e2cea69c52aa13c538afa6e1241752d07715a5084497a1768c96b119584998719194e4635410b55f4628598e311e20c49941112094634950455344f48b0392d4878c52fa2f51b1911422248ca560aa2b45ea525b80bc59d391c6e7985292684272b3afa272319932c21742d44912e4cc2254120652c9b85ea321eea688da1a838304892fa17650c4993a0c307d031a554c5f53d09088a46d5d09d2545e85e98a38a67539022b12309413a469))
(br 57
(k 8 21 0x7191b2dc638a6a664b446d3d15155caa88ca722b27baa61829087d87499ee284f51b5f41ee4f8db2ae31c55cab16e958a985d182948a187b29a2fc4dd2b2c246c8d11b0db4a48c937296534998f717e38d0711912946c55ce31761768f843c2ad1f14a5d85f9c625c4ac932dc3a4ab99e2be232958c131c33c4a53d1c64650716f2fa3ecb99eec483151f31a4e43a52b20e5548692d23625ab08488c7465410cf11e47c8793913929c5f92b2863ec33cb303ba3650c9c8c913e2fcbb10f31c41cdb0f70c927c3d8bf18a4b49481eca71746387d8ee608679511ee50c3d90721a46c8c8878f747ce90ab88346c748bf25a13c4a52b2de1068f89f2961b6878959612725ccaf90f10f46cc19672ec47c879ee1c65996ebb82a49c9c627c7488b0c10672fcbb08333c31d0f20e21e53883a0611947cb30e93ece7)
(br 52
(k 9 25 0x2ed4d1c6609332565ac838a5a364f4908c7a5229aab8508927145f8a991b4e4ce96108d94d0bd255532b431e5adbf0c24f4a38b73a4174a68194a92b47b88d96a3a40a89e98212e5e89f0652443a4a106509420e9e8e313d4647492a11b714aa91f1c64640a92b0ca4344a82d0ae41c9d09e92a2748d0bc9211262e89d17a1ee5088d32294b1218236c2e8bd1d2628478e9322674448a13065c4b48b32f259ca49550aa5349b93918a2928dafa18222c998b312a47c27cc51d633c4990315a2d4548c9504232484b70b74a4a68cf23e2ec38c38cb71214a43da360bb46c685614f4818c891f29a4f4a49612727b85f85f99e2242a8bd1ee27a5a85f976274ad0c7a7a38cb397128e3ec2b44fa523249b845a56252a094d0fb52c8689ea5a25643cbf07191e2288f96617652c8794729a2dc368b52ba2a45684513e324a4a4260895895976534a192d29660c484fb20e4dc9c8c51391372ed1f18946c818b33a57711b14251c38c9ea3e1d2569071474cc9691917a27a6490f21a20e38c9525250446c2dce32fce7)
(k 9 26 0x27cb091b2562cc478c921e2362425d8972066fc738eb13a4185b8ce256a082244ac8b1265d8bf04d2d4628448a9274a08953a43248d0491ce5688782422b9061dc3384310f39c318688cf5341ed331665b941027ca72ec5f8b5142314e910d23e4a4478932062cd5519212e1165d8c90622844195a168af94d2c224c8193311a554ba8a68f60f68798e1ce2fc629195f4629472b247cbb2aa5c49c89cac20f65e89e8e931cab88da1a1d24f4b38a71b615caca8615a4349c91a15a7b82ac5711a1ec6298223e4f8a888918a5547ba821d27d874a564b41ec748e71f68792226616a8c8cf13e4e4aa94721e3dc2752911b25227cc50c50ba0789e92923243cc741c11a5845f8951753154110224441cf70f22746346289f14e1343b9820c29c81dc878fb27cb50e350c314609d20ee5d8b192d1595fc1768fb4240c999070db27a8d88ca821b640cb994926630a74ae25742ed7d2aa2329c8bf9394ac1ee568c14a5530ab0b52b4638f714e15a598bf27221e46ca69762366d8a697d2723dc8792d1394ac27d210538ba4f456a521d62d4b0a8213e25c5a95317613eb48a61d65996e18a2fc7b8db0bb33ca087b98e4f4a38913a42427d8bb2721762791b0bb2f42ed290bb2fc2ccc73057714d11f50c9996b0c12d64cd1917e1822ac998ad1763a45fa3623e4ccb30ad4a4635390e925253855a0e4b413a74943236878fb39c55)))))))
(br 170
(br 148
(k 7 29 0x1b6d99511d4de9a9106324308792746683a84b4750d2608150608eabc902094304351423669c841d5d56c2ec27c578d68811a4c117e228b08cd2722b59d1850b71545f8af174075305851b62fc578690f23343132202e9822a87d3120d420eb08c12745fa1a0f72b4590c115d2ec5695935a24c2e9430c12045f8af2340bb274468aa2fcd11430ad56ca500e9822ba5b88388a50c3e85d14a628a9)
(k 9 34 0x2c21822550d14a27a81975095264176a08ea2845e4e91ce8999d31236e55d4d076334ba96b32643c61a1a4fcaf9671ce2fd71089a567b8ad2864e44355b12b51c5387baa623c33a0c696e99a2623c565b536640c4c92b1ad152609395844cd5b02a50f2749c98e51c2dd0d1332b63ec959891822a4a390d3a454ca68c22ae9ea5a544504a987bac2628aca92266256ab95121e534ae939152344275495f417627a7b88f2d65444cd3919b4ac2dcc70c739c1ce6393241c63ca69515044e4acaf21ce8189e92e51c2543a8a54351329250ce314d2d65747d96120e5d4a595732e58c8197d166504bc93d1c63dca8a6e03aa7a27a5d85b2d229c7d8c521e3dc5653331a51ca8ac212a154628d393a4e5571ce294314714c91c528e618489ee5d4204db1ce0c15855950c5049f09f2824b499b6a2862867baa627a9b861481282be8a184e9c6a484f44a8a50c24dca19c627c7b8db0bb14a2549d272a681d47b18a5249b9b525622c304c313a51c528bb31c2750d10313d0fa564c28a12a2344a68a938c338c116a18657871a922b22d44a86b0c120c5293a14aa090f2963dc458539b615e4f86d8c33144f430ce34dc5f83a94d435070a4ab22745d84e8a7204b595d13d36c5354709f2a454cb094a1ee4a85da1a29a2c29e9411ee3147d8db4cce949c27e5b8a72562f65a4c096b1d66d4534ad2c663c9593327e52ce304a8931827189107229ca08994e412a7198a2725055105687b5344cdb3274312534e3674564e1a92256ad8a6860a9234a5a4bd93f21ec1891256624ad8c6a82a98b494b18a564bd9632a29b87197b14e634ba9510c1af260a1a09b93a52d4d5c51f))
(br 98
(k 9 26 0x34e5f45f4bb8e946c5f4a5b5a938c908a24c99ac211e2f55711f2644a8349496145847488d0da2941127497a2543a5212ae2647b069182a183a47b2c63dc7d89912a51c958bba424ccb71851a55f5531c52426184acd697b2ce54d611823a49994741c49c5d8c912a3045bab238a304d6a260bd46c235211532542b8c318151c999492261d28faea0c946c838599223a45791f2266a4304bb0c1614958c294a30a584baafa2ea5e8614bb2424cca894b2ae41c5f56314a605ad504614d69a54a441c4e48d99a24e748b70bb3043dd0316951c7d94f0cf4dc6855b163256092528db0a55ecab9070bb2dc1768db1a24eba94704956446cc94f44f4eb11b2722eccfaa22fa5bc16c8da72898608959370752ea744499a523427ce331a46c50c4997611a3db421d2618daa82325210c728e56c8d852a426b50f05098e52c2269c8e60a64b8350f20a14e4bb08913a294bc8a1334116b08971762743e87a21ead85b94b12e29c9c87b1c660a52ae8485b5286564a89531c6644d28992c25d444d395c41d25855d0f6484bf98d182121574b497126638c938c16b49e8715ad564132da8c91c6898748c12d2c2857445694286609474a42dc609472522d4749810fa1b4b88c28e92f5390ab11e3244893922638c94a820e92f57509d13f2645a98511632443c5e93928254c719611565b9292422bc168a71262444482a0fb256132899212dc608b0a6640cad8c928e5642264ca7a3a85e9752952d050464a365cce321e292be887a5a2e2a393719e25aad88d95b26689846d4949c8f85f4ae9829489097529269551157564564ae9410db1242e8c912a31cda89131a264ba96341d0d)
(br 90
(k 9 29 0x2f22a28f8e918240c8389c98e5841d29caa62a28d8bf9515d447cfb0bb4dc4dc60d791c69380e51921e5d4a8aae1765e88c8839516bcbc9752ae38cbe8c16342329c98d226485471791f658424ce94cc55c49b8a0e90e4c68db524484544bd2c233ca783ca3233463937292305a506d98211f20d8309f38c484ad2a2292a38ce94930c6889097613eab85bb6a1a239d131210bb31ca39513a49993a0cda424dc8793a634ba91329619ea89ee17354c9981d261ac219cbc99120e46d271275448c98112762454513147336908c09332a646c5702dc74b02a68c12f2244af99147c5ac8fa5629224e74ab20ce2a44a8bd20e1d453893a8e738ab3a4548e71024dc4a8bd31a5446889926654cac96b0e949c3a51f12164447c71a8614d49c74ac22c6838b38d992640c6cd7312a0d29097f26e5ac73a362b24848fa32da8568bb17e2f46d8c11430ad46c5b99117a24e1d55114e6043a52114a7385d94d132544d49911a21085fc696242ec9111b15c2b51314d2d656c899072f255cafb1a2928c88c82b4bb15e3dca58751228f96731257c9b94320e55cadaa62a25252b074a3eacb0a1261571862a493292568719ce29453490a8e186338718ae23e748b19ee2fa5389131222646cbd5d53d0a908f91b20c3a9894f463493961127242678c326e23c4589e93258c24c950cd5445f85d2b4b88a1a5615223c6d49912a5fcb889f0fa749390992446084191b18247c3a4a191f2a2484bf95a22c7b8599221f43a971272ba9c55041ee5b8b0a1e4ccad9711665042dd430bf0a92dcad1134f444d7509949c27a5b94d4840ce638daa7a2f4e90c29022dc4c89f38a51c9994d3052d)
(br 186
(k 9 29 0x13d584c896b1a26b4be8c70c299130468a42604b89590bd5045855113d4cc3ecb714244c16e8992627aa489396146415e464e346c44ccf09391b2c233d3d266344509ad2b25257916728624eae95929227c5094741c3244c8bd142868af9412a252cad95913e284b1a3e1a2242648bf19a2a4b08c71d21ee9b97113241c8d89e92227a8987b8c728eea8ae8668f715231c8995b4f45b8eb38c5e8a111b67449d3314d13d3451913718e54c7196113249c89a5a29a464668a733a564ad8cf09f4846394347ca50c715d3347589398251c8c94926647d3914114160427a448234bf1a2c09890f618e74a422362b4938c119c2248d9a9126b48bc81ecc1a7a55cc120e2c68d9411a23a431071a82b088d941342294d6937242a89590719062ac599130a39c656aba23e2c6ae8e90f6344d69892b2488a087bb52244b09515c4334534534ad0ba1d4a0a3e564b0a3223e031484ab9195bc719611224f89085049324e44c559191272cc50c430d69e8aeab22427d9920b99c65044489318e9e864a36236b18aba32584305671f641c4889f28e6b4b89591d29981c6d09612de54d3d12150c749ad2e25648f94e2260ad53457a3e51c3dd2711b644d49611d227c598a72ba1e4ac97a26649c9b91b031324368eb060a9a908cd0ea0eaae98d2a229c48961434342ae8e32a2ce8a113323e27c3594717e1d4938b99c63eca5961122504af8a74e495)
(k 9 31 0xad0ad53464a42163485512d234eac8d4a821564c858c569573225a53d13d352a097f46c46c47d4154c5345b856a823ec670e323eb886494d4dc534a0a0e584484e913d19214d324838cd16671a320ee5a4748c69894f4a0aba15a6846d9532829385055d14b2a68f93e27a282569220ee18e8fa1e1ee1434853d0ba1c6448e92c22849f91922647d2b13d1c631c4c91f15654c6d91920e43cb89611d25385d86485b8c91329e84f4c75744786712a8d8be96f2b67492708d83353d3a4bb5a4464ad9370ce41c23641a7ab1836c669762657109ea365745d9d60bb574ad8ea0c257447c5da822bc1243d99a1d6a98e72b424e748b715d4dc8f93e0c9176ae89d0ba39cbe9591d2464b896313e488484cd119274aea1e2861d2a095313e41c509194ac2445350f26e56c53456a4249c38d1907b4f44e8939329684f5074a452c58cab26e49c8c85d1326f4535592b60aa33ce917e3345454112163456d611712c2534a989f2b22acad92738c46d5d0e918e8192d20e4a50d0491535449989527e52caf96133a5c4879692325e9032b638c7b8ad0db324668cf11b31c31c992f61062b52714b0b74f44f95b4cc31ca101ea1e38cad8c724e4652d5341ee54493a9aae82cc998f633c434b70af2b4bc93f29651caf95b10d5443dd5d26e27c96a4229c4892b04905d99e2f53d2e23ac8788c99a2fc53961089574464758a72c246cae8bf15b484bd963434574a989f2c65c4ad96121a2e2a8af219e7b891171232999d20cf4b49e93713d49c3a463a3e4ac46874aba54d5909ea3236cc2899a1a3ac879132ba4ad0708f23656c46d3d25a94b4a528eb8fb356504a98b9a4e2f28c89394e9c949)))))))
(br 148
(br 146
(br 115
(k 7 17 0x1469997a14652d1b14b35c3ecc305e9f655c599594f44544793344c5f831ca133c2ecc9056a1e5388d86396e30c89a3e26621c899a2236838689c617e35a564639c62bc15a3f9862ec8d85d9922842b43d16e1a48699a08f1b41b49f15e2cc0484506d2b43e8c90a229c1d414869159224ea8cd28a4081f5793321888795d0ac912be985166514538a32f42ac41d370655344585b07221c64845104c1)
(br 143
(k 9 24 0x18521e2eca39450da11220c53952434328a297a112296ac96f35acc84f844a8a148d68bd6a45ac25c66a9a9f85d90f0bb2bc6389738c224a396f2ae634a288217921c4f9594e455c9c9852ce44c9e8ab28a1f67b95a28e2e82bc5d93e338648a5a7259ca890f0ce2b4668d718e8d8458c712e28a5d99e1d61522ec668cf0c930c4b8a61763247b95619e2aca5089314295510c91b3334ad0ab11230ca118731c36cc48568f630c55da719a5dc7f14d1b62ae678a130a3485646d27a5345689f17625cab97a13e08a558db04d1b61f41a8652b2548d69862f26b4b59952b26684497a34a8698210638c598732863ec6282b9823ac2ac6d91631c618f75148f07514e27255ce31472b42099114211e6887198659c4dd530ad12e11a60a8a3155517354c5e86d27a25c458ab1062b43a9122367185d8b62cc2eccf0cf44c344a28e315f2ecab8c13dc4345098a1ee3ecb589ea362bc5650f17abb82a8af09f304c304faae30ccd14529454c43d1b186638878a929cb7)
(br 87
(k 8 22 0x3ec3d5646d98929a28616e7197f1f614a5189babe2ac27d931661762dd3309f1126d81298d0a11ad2245e8da16e1a50d0653346d98614623c2893713e46c8d604aa95314b0c33ac1864fa5615c2fcab0a31742566196e1d63d8b594714e4ccdb28625643d1b1922cc36cbb9eeab8bd2acd28a9176324348869821ee4783d15a43c34a3492b14a5b859d533ec1128d8ab2562b8a893926e3d85499a21e38c448a71f63dc54d2b36c12c3ad471761ec6da2a4cc0ac0f2a3a2a1cc5b8bb07a3041b45099a176869430a33ec1e4c91b661ae60a329a25cc88bf306294eb1b60eb4ac9f1ee1564f46da361464558904f94629c6315a18a29452ca90b72b48688f12b46ce30c111551cc68a115a18438ca91924343987b14a3348d11b0a32dc6d9f62a646c958fb1c63acb98a5ade6045f827ca99122845f8a71a241d590b58c92f657c9f545330db2cd8f)
(k 9 23 0x36c5687f12e324668cf14615a6187b98e434334638ab08d3dc4b90d1522b50702b907236669372fa2ac7d8434c53ac156569ee1865b85992e0c33350f0a935c04e568b710d1ae4cca31ee14a668c49b61124ac4d93e5d81e8ab10e2ee5b98ec087b88993f13633a95976176568cf16650c30c8998e45443c970ad4cc1ed3705d90f6246491515a22ccb95711a5dc638c490e8d83d92b2aa11e618599b631c5399a19a31c139a329a4349b8b728622aa38c328c186519131b616e548870693dc2a47b0b725c5686d99a266314c941d7327c5d87b09f1e43f9071562cc27c5594616e5dc97089a9e4ac9988f29651c839b61473ed6f0c1ac21ec8793313e16e094fb0b7286bb87595610220e1fc298a718a05e6d8f25185489f1b5810c91665349b8f755c13943c9b9331ec348a295d2a4a38c210d28ca191b1ae2cc649450da41c44c8f12e1ec8d0959336949b8d71372665b93d1816ac28c871811b4a28c957c234af8998f6638508d111e434ab86911534a408892665142250717e2b41e98628e5acaf9772b25341183d28a694cc98530410e23c4d96e29c51cc117e16e998d713336c5fd8316b25c2acb30a7166bb84b98a22663b1e0a2b0ac793d26e3246b94727209b9d6d098535a6d4deac2322d48a287a2ce53d9931231e28d5129a1d6664bf98531229d5d176a984b915029d0f23c1e85ba36c485bade1892a46d0b3a363f85b8bb1ee19c3f8a711e638d28a9a2a5181fcdb14e2ec1eb3623423ca28a730c2a45d95a13d5bca29613045655d12b08720c568a30972ec538235133dc4fd4d1662de64861a6e558558ad16e4fc4b8c70c729c998c307b0c2534a30c359c7b84789731429a518a912e46c89881235075ccbd))))
(br 138
(br 96
(k 7 25 0x224a18412ec5593f29649c1fd2b0d61144793718d4cc598a708930c63ce2b0ab08b08bb2664dc2da5a13351ca192b2baac96d089912738cea8a22650c7390735a5f446aaa22641d790d729e1569594328a5b4bca361c636c5d91b2560a4b68c321a05d14c2f48d14e30cb385e88a4fc714c6b0a28cd486da1a0532345108d3142561158d26e21c6507ab08ab8ea4b4af0ab1ce2f41a9a905d9522ac8d14629c968c30521d539)
(k 9 26 0xa0afa50cc692d1915a43c95d28a28e17a28414caf2dc4aca30a327c19c7f10723c4b95514335c2f4bb05d8532f51b10719449c5099a2ba2f45591b19e4b46d88a0c341c8d95731e1422b85e8ce27c329a204204238c6187f284598810d711e2484b9b62a628c8d976334750a10508da6389725a35c5d8c50ca334289410f21aac22362842361fcbd44c968c511b4cca285da6e2aeaa827ca141c7b0c351cb589741c2b8610d217a6d98f1952dc8d9ad0fa1ae4ac5d895a8e14661aee16ea38bb1464490d166114ae92d1866b4aa8595042bc518bb27c41ce704387397a2e90208a0aa1b4a10a139c4f86534441c4f92b35a2dc6d91b1ce6682e8bd1ce1ec688510fa25c5d9550721942c8610921e4a086a0810541a95d28ac4b3a23641c9b9532f22844ac41ca38ba54c5097704520c24c28cbd27c0f21086a195610b213e9688d9ce11e16ea18cf1264dc4f8e70ca5d8bf92b1024b4938a32ee54c7382c99a27d5502e88a3d95217a0bf186838bf98e2bc598958af31441c5d0ab35c28cbb13723c28c084bd50c2565e95d6056108395246cc099a39c8d01ecaf071a0e73824d1328c958418872dca93021d420eac91309346c2a4b707534422883a8e1261e839ca30c741c1b4b71a21d58f0a31766685b8af1762e828caf18e604870c72864fc5d91b23ca11461ac2285190e23c898d70a350cc294b0b72cd610fa256a885487d2eece83a9a21842c841ca12a636c7395b0c26143eb5211a1f4d4a8211e41d452f42f4688a14b46b4674aa92d17635c5f8b319a33c479ee52cb389596e9b83c830ca315961423d4b226508bf0fa4b46d8cd31539063846889986338b310716e2bca30750f40847b15618a2249f0a915e2ac8314335c28cbb05197623c6b8b746c16e24d431a29682dca120e0f45d89f07236c2dc7523624ac239c9d))
(br 98
(k 8 23 0x14708d50c26e5088d90f28e6382f4c72dc4e94b24e27a5046b92e27a5d85751b13a1765099a0eb156504ad94b1f632452a1a0c44348d0cd2845e95e17a51d4358412b2855715eaa83ad5d19a2ec8d9b117a0f42c84919217a9e86a2ee2ee4ba8a0c7514aaa3e16e96883ab246c4696d22630c2ed67296508b313e1071b62eca128c17336cb388d2ee52cac83ab3222ca116627d550790d26698123e15528c6d8cd4b46a4aaa7a11a1a47d19230a57a7213d6141d5212f2514be89091a11aaa8d48626642bcbe9432c24b50d05b5744b44d12d1f4c1)
(br 162
(k 9 31 0x2ecc128e43c8908224cc496b06a0e31b62fc893dcc893d2aa57411f2ec4d8e3116a68cf17e5b852a5619d17a528c146c11f2ec89274176568b734447d7911b0f25082946d8c33120d4c89791a28f96b0650ce8d95516e2848f0c11862aca689328e17a5b8a12d610f294973ac5742acc155c09743cbd41c1e48d92b13a0f4c709099906257450a9a1d6ab85b986052648a697a10417a8d8839426d45927a5542ec99864a8655cad05384b93a2b4484408d718627c890822f51f0892ecc102491256cda8c90824f4ab95517a2852d0638ba18e83b22176688aa1b62dc3dcad20e30463a72060a864cc7d85ea56c68c907a5ac8d9070d724caa8a68b26242943508211e6882115a19d295910838bf6446909317a9c8a12a44842ed91102564618b713a324bc8c118e344509ce0fb27a7383251b204b58a51b627c618cf31e51caa838d1b1792046189f1212b43c86499e1062b49d0c4a369e8bc8ad186565390ca18e27c618873442086d9428f8508db3dc59c568bf18e3047ba9e1ce99856a561ce8381a22851b2eca389f1864cc9594b1d641c5f9591ee304bd0a917e39c4f8b31863444e8c71ee2b441ca5644284689914b445)
(k 9 32 0x35cbb0ad1aea398f2ae3444b49f0a741c438e308690f2ec3e959102344e70bb3ac7b844c959571a2a185094d30c4398e186334b30bb36c3351f08d32413a2c2619421420f47d0b21841a455d5d1a2568d72720ba3c96e08d1045d84e8bb0831c659a3e10239ca713e0828392b27211a569613040d221a4b4a131c6d8bb0db0bb1a4ad9590596645783d4e43e8811393243081042dd2d5841884d0fa1645d95b272248ad8ba25a55c2a95d12e204509131463dcc795a13a142568610a66884f9262dd790826a42885911a09a649531b66b4c79390f2574b08299a25643e83114620444ca190f0b256c9c9214b4cd10719a3f8bc9573520c4c790d11a324ae96135c334a18fb2262866487d0d11743348118e13a509ce19a5ec5b8fb11630e484bb04095a8783d2b635c7b87f18e3ac6d9910ad2851f00968f9071b6348ad15e6a4b69d9072124088810e70c5210b79275e48793709d52cbf92b6146158913720eae9412b215a9c8aba5a14e30a0e88f15a4ac1888d5845cc1c98d2722045798f256cc9823a8a907b1261132ec9f88719e11f17ac28a12c26544d90f28e32a4f93f2661f62ad3714710f4dd872dc36cb394b27e344678fe56c64a9a17a0f62f48f8a99266251b14616e95857ab651c96a7a0c94fca098916e6749689f28e28c9b91e282868c395f2a617f61cb733630ea3851a5643428d5b50c1761421e86113a29c5f9412dc5744d0fe24c8f95b5542dc2844489d1d629cd117e256638c919d51c8f8879262aa1fca32b633c2dcab17aab8468aa8f617a6d8ae95633c63c9f13328651cac94132ac08694bd4f4174aaaae27a2ba1556113a2ac4f92621a554578cd19e27db106495e11226e878af2f4508e30a933c2dccd087aa663a9a838668a10b324c8f86895e2f428d2b0c917a51c679f619a8d8ab09307f12133c46a9a50cbb2b4a5)))))
(br 160
(br 138
(br 131
(k 7 23 0x51caf16e24c3d87513e20cc130d3319e31c9f8bf13f3dc40c8713723c39ca90e30679751ce8c9af2ce9ca261c6628c1a86232a584cd8f3ac2f4db0b194310321ca58e70e767433cdb4e49b93f2fe5ad1b0c349c59ca39274f431e999032b63dc5f87b16344c2fceb10e36d55)
(k 9 25 0x6b8b30fa6155336a39cb599d0b21ceaa9470ca2ad39133645130d74f42aa11a63a728f94511f25a8689996322416140c2651313e968d72aa644af96b2c6564618651b638c1765b93d2a68fa8626609947d394dc44c8f81f4898b34e49913939c2647b09940c6b8bb0952f42653d0bd1444885e8b218444a3211216e35c5d8892be47c4c843a86286a38519b6286b1a5a1769f85b9660d216a2dc488eb27a30c994642645ba6e478968e349c1b68f9332b25f44cd4727e23e54cb993749c584585332ea1ec599892be5ac71a061034dd8f0b1a4e55849c639332061d5614b418e4ccb797727e554a3ac2254b591926e6745551f2dc36c9994f1864fca28e32aa50c9b82ac7d286554c283a9868182ca3e1675f4a295b2aa50d891614b42f55914726eb88969529c82c97d16f1328c8bf2e25d4ac9ce2d635c618db10d4cc58cc79c62bc2ee71a3e13e2265584b27e73836c3da265b86191f40c47c9e9ee0ae47c4f83f9862ac5b871a5a40c8c8e72cc2fe4f88f8892dc7390318f174a39631d438c5b90313e50d3755cc10519822a49f90d19a13909b35ce72663ac7185198e0e74f4bb19ab5858c4f4bb5ad530bb2c635c8d139176af8ba99e1564a8998178612c69c92615620c6789caa623e439320a92ec9c9812de38c8994f17e1cea58931614cc4dd4327e3024cca99434f42ed1f0d721c6748316126435c678e31265c48f93f312265572dc2ac498bd16a19c21c8f18215627a499772061757d0931d42adb309b94633c5a93923e52c898bf39c910b9a7240c5f8a318235c24cbd15e2ec9b9272cc244448cd15257c678bf0ee18a558eb0ce2ae5189e96e23c4c88f90618547c47d194e41ae4f4b311e578af9614342f48fa8630e5dc9336d1b))
(br 98
(k 9 29 0x49c8f24e3ec9f92b20e2acc108228a294639d20e96743b91223e3b2aa8af4dc25d1b0909d249826e7d87b14536c758ab3046485b11246c4994b5d4c089593f2f45c4350a9a3e4dc749322561c68fa2611f26e514abaaa3a4ba847d5515344c578ab2543697117a46d3915528e5ccd68cf1ee59ccd971126b08b8afa22613e608a514641c2bcb72a62f4be8890db46c679610e349c46c654cc49c719372b64cc4984fa3ea484fd1f14b46cc09391464ac554b5132584a488fa263356d0e901463e8c27489513e1d45289706a244c88892f42f5612ea2b69b89919a28e46d4909338c156939ee1564dc49ca330451c8993911b1dd5707711219a5288d4855d0b52ae1d257849c95ad625cab1922cc156938b32ce2d43a8c92aa254690ab41c20d5f2a61d211e939861469988d86933c2de0db1dcb52b230c2da92254990b095e5d4be96e23621ca98a51216054317329e2d4c288f2ea2bcab847975484aa92608b089484d69d2304a39370f623c112749762cc51cb719555c2644a9ae28e61575192182aaa3e095264554c12fa6b4ae84c8d241d1314713331c648d70e94ac584bb2f53d0cd11b2ec2c94b186324268a512a0b31466d8ab30447c9926e0cd46c690c28a54844dd1b2bc3053f15f58424c2ac6944c28c4897a41d0d16328e2bc448a796e24c19a4c8c11b60ca478e350c36c911672f458d590608bd2b64cc93b6a51ccc85b8c14347185b95627a1a860922132ceafe3240eaa3893b5a3241928996eba8664c0b529c85d4a3294564648b72663a5610a55152d)
(br 158
(br 90
(k 9 28 0x1815546d46915236c528ab2a6286c2893ace244598bb0e34dc2ed030e746c2cc3b8691b62dca38b0ace6785d8a1a8e1dcf7103156958b388f2f441d4914706946c5b8c11225545e8af12a6b8a38b74b446c938db28e484839674641b65293316e2b4368c33aa554614993a411e3283351b22657c5795311e2fc4a9332b42f45d095a364c82c9225244ad611134b46d51924c4ac5285d1821d4294911c64dc5988f1b5554485471762da3a46d5a92325242dc4928e56a3e2c6554638d72be23c9b93310e1d4554c31ce146678479762b449ca4a8e26e5b82cd1b24c0b2da8dab228f846c6d2963045585ea3e748da893a8663d2d18517a8c830caa89b1ae2ac6d91f30454a4218e1c66d84891b24c24d2b12b2ac59874a3e23e6b88399e2927385851b2ec52449849952568caca89396b05d47cc092d16e29424e60a8e23e4987183295251d131634643045ac7517e33c498db2362946ba4223213235c549063dca3891254484748c355575)
(k 9 31 0x29432ada98230a4a9323ac578cd152234148413242e86085a256d884ac950bac497d0920af49c958a3a062f4498fb58438c6483d53424c518c117e3341564ab0a2f4ae94909541cad18d1955745699e0c738c8f8c90b24649094917a14aae8334950622a5850950b43684919e2288389598233cda83d2922f43d8990da0909c6c294917a1b4be8c319e51cad1944ac528ad1ee124255b5044a3e55834ade5f4b088d99e525c50c2a86584ad9034b42b433c5194a3dc6385e98217ab08aa1ee2263dcc135c32446ca994a59cbf9372b25842b4e311b36c618b09822867b85349517a5b8c692b41c2dccf0b75f5330f72661030c4a92ce2bcc28b38ad2f496838d2751c0c2568c71823ed2113315a244c28cf4643dc609ae02d224b48991826c48c98919a14d2547d899122234a191b0823dc75b6a1242b45eb0a1945499147ca485188d91f1c66244c89999a568c7181312585471470b7334f708f11f304d70ad0b731ca50ad14a30ccf14718647c839223a85b8d71822545e8cf11b0bd49cde8cf0d6b09851ce13732a5f581464464411520ea96992ba87383d96b49c9981829095b38c4d8970fe2444c8a914a31c5fa0e186b08fb0618a515a718b5a661cc6b8b328657d132a615e6d830456a425b831c619372be81a5616e36a1c6535211922c9371526a46d8254b71222a5852a68f8744d49914842dd331f6574818a38ad2668397d0ad4aca996124d551210fb2862ba33cad2941d44505518533447919192754348bd534164c10a68ad28e714548c2244651854b4a4976195176548990ba1541e86509255420ca9937236ba8bd186304194ad18e35ce9))
(br 168
(k 8 20 0xcf16e07d534bb19a528908ba1d4554294719755746689919e568d48621b42ba4c9550ea2ec4509919430c30c5b8222ac5f9b50c319a2ac8d85f922578c78ca35c9515519a574558bb5b410430c255550ca2c8a52361343e87507561438d910da484b50cf1b64cc4c90315e17666a1a11b484839572663dc1b6184488eb16a52a3e15a3689551446c2365d8b70da2b4b388717ea29752ae49c4494516626c4b9a926e2b45197510627ca55345d4a29ee21a5793903094629a5792a2d4bd059059574c9)
(br 198
(k 9 28 0xad06944c748718da1243297d24e23c90890a8a4643e91b17d5742d4cd1452f4304a295d2565849391b19e2f48d0e33245150d09124e23c8f90d1d24846a47d25a334248b729430c9595716e574c0913191334e33626a4c4aaa1829c9610c106924ca39212de968a51921944c8968b093938d27011a60927484e319e83890a1a14a26686a3612b272aea323a81c61d28f86915a5496a484468550922923a45d96125a6091b0e95148ca9a23e38c8d8ab30a5b4ae90d0ca0952727197e16e194a399a19a4346b88a2f40e330c6baaa4e44b8eb1222f4868ea15e96854a8a0b711e51d5527246c868ab17a4647487d152194bb0a919a6d8a6907324514cf05b9c6434a38ab1955348394519e46ca518433c38cb7a4e0bb49d4317a0ab15a6647195317a55c6b8c16151f2922b686893a8e24ebe893a0e163584a691f2e2564c097d24e5240932550d3a5330e317a3045fa3219e30a5ba5a089a1acaada1213045f8b729a3347489520e4648d99d5d441c2951b28e5f4b68c291b2acc79330ca47d2b09699d2ec348910b71166094729e584468e312e5acae9070bb15a35c54926254295032fa2365e95751489)
(k 9 23 0x1822265a9613026244857d1474ac0b25aa862aa648bd0b52942d42c2aa9829385aada15a2ae9996b2565841a52717ac8895b0a139764a78e72ee40c7d95326e5846452730a0b2b68bd5d42425b8ad05aa8616a9c926304649474b44845a871aba838608e72062f4618eb176294568d74642dca9a361328694a63a9a194758db0ba19d295453a4a696d2325144891b2f42944912b2643a4a297e2bc574ad08198e28c5794924e484514a914547c36a661160b72acc715e28c5f89926e574c2a1a14d31c5509530c16e51d5d28a12c6d97d256614c108fb3a574b78692da584a384d2565247b90d334574938b697551c958932365bcad9851ae2bc49cbd23e4cc750609431322a45eaea4acad8a1a661522f4a290d2942951f12753447ce94b42f41b68d94a14a5b8910c32b4668999ce29aa18a6a4e21a578aca3e52424ea6b0a5b41952d1451244ac8dac23043a97644831cad9451b68d9470c741c54839cbb3a44dc939d52ea6054d0894cc6a51f2da0a52a43e83d0da184b08693122650d14d4b4126529572064dcf70bb324294a690d3349c8a396a524cf))))))
(k 9 39 0x8c8b594314331c8a95d2fe4f44cc672ec4c84eab652c4f90d11e2ac31d3918e5b4a32de324b18938bd29e749692aa56c47893a9a18e8c8ad16e1254553d0ab55c4e84958f04f8fe9c8952ce5c4a69822a431c868ce19949d2113924ca183595524a99a2624a4542753341ca293f04cd2514a15918e9294354ca290d2ecb195b1262549094b2268784e86798e2a4868ab21e4d85bcc122c49461854d2550ca712528654c9096313656c93a5a0c75248985c499a728a95d1552b4a5874a5a25a4553f12d50c14a74a1a24e31c6097514e254a19154f41768c90d5144cc9e943116434a5a0e0b526641d7d2ba4b44a94321a2245f4a7156694ba8cf28a90a0603fa725c44489514a5544b5751768195908aa5a544be95d28a554b186718e5bcacb26176a690d2422dcb58cf2864953717f27264c2d8b71122b41ad432da2d28a97b15352c5489d1254343392d1764f49f93728a8f8304aa88f25a93847a4a47ca9849a8a2fe9f8938c140c19c49a861764cca492d2b654cba939152274b19032869b860cbb24e29d0d3ec16a24ea19464ccaa849cb514b11a4f45f96b2bc2fd330bf2ec5384c8bb16c23c671270b648835a86325250b54fc43ca18c317e22428c8d1365d4558bb20632454a424dc49423cb547c5d452d251925c4ae8aea262ec549031255349b8b89134cc5f847a865685692a2964cc818a95142fc4a95d15228c1999b27e40c2044b2a644c5385b2422aea596b1394cca19370549168f853976072558cc98309e2b43b8b50af2ac54cbb12752421e51aae29632447c4b22c2eca58bf32a5649108b29d250ab2d64e4a6855a264dc8196723e56d1913d0d6a298209c8d6574b197b21a2ad9914b55c2585b28a4b49f93717629ca19832dc2bc6889b33a5d4b496d2b233cb38c92a615e9b95d15214b27e90ac62aa4650328a24a878ac94b4e4868618a344c4f5430af0c94848c8a71869995b41ce3)))))))
(br 115
(br 148
(br 138
(br 131
(k 7 30 0x38c6186854f1f43992d1595a4b686b15e4dc3055517e334bb226176618d109baaaad8ada8255d3306754f2aa59cbb17e2645688311e29c5b85d986344668af2a2a38adb0e2b64d87191354c2a46c8af1a254cc39511c649830caf5bc2bc2bd4726e4bcbd8bb2ac38ccd8ad99a9f89f91336c30e504a296e126ad97f0875f44e53f049aa6d08a98a9a8a6d8a897f55d1b)
(br 141
(k 7 22 0x6441743355526d7d2a624a304508fb1525b8be8ca1564c4d10b70e23448909912e23c43865272334938a91553446b9b624a7187d8cd146568af2244e8a91322ac2996f2be5c4b68bf25e49c999412ae38c2fcad63c4c49992f1363347199117e4e55b08317e498a08d715d27236cc1142364aa85b9c626c6889c9262662725e8b219c6789c97e2b6554ab98e2664e8744b716f63cd089d2b513)
(br 146
(k 8 25 0x1592ec6d97f2ee1fca995530e5bcae8af860a16a5856a722166384ccbb4bc2fc51a8e25eb9839aa20a7a664f84bd332ecb79311ae4e4b994710636ccd13317a3046d9312bc27c569a219a2f2998bf2de2bcc31552ba334638db1064c4ac9452a254c618bf2e64e45794755c25c569c61a209f304305391f6344b48a595e99866afe174ae95115954c1fc71a8a36454c5b93331c27c50a6229e2bcb78c10fe1745183fb1e5682aa578d952cc09711af0d9434989560c75ccfb1513340fa7da66a3827c3a87d55c4197b28a25cdb1332ae9785bd4735d130bb2665cd3f)
(k 9 34 0x52cb7306544a29592b618e31c9919e52c3a9460e628cc114e0c719e898d72cc28c4c8ca12620cbf0c1344174bd4e4266518c712640852cd3a724d86688f11a33c6089c98e7182de305134cca28c716638cad1732b6634cd9560813045b95f6244ccab9861554ccdb1390e32ae6395b17b28ccd89ca962ae4f8ab95a57c36d332daa982b2c78db16d2e654d3916e33a3894f2ce69453c2dd67316999d10c12742755544d471452965044992e0d12dc28260ae2564a896d0c15143f8c70c118e568db2a666cada161130c11c617a51ab22ac618cd12636caa9574e444cad1025dc9690d13951cc495121654d930579b131a67cb48d90fb31c6c4abb1e62cd39831471854e55b03dab255cb395b34ebd81990213e4b50b13936c2b2aa8b728e6a4a89a525a654bc95d2daa987da8a18252d5f14b25d135fc52c56d472a62b299a4e1464e4ad8d715e1fcb782642e88f15e2843596e9985b86baae608b3a8e5cc6192715a24e718870f22fd371590d22bcc39764fc38c858db45c051166998ad2b626c61976284689513122ae2b69c8c12f2644689511422b41b41d0d614611235b6e2f693851cc71534e59b0a9af649c5714162caf89c95b4cc4e4559ae16e6d85692e8993f14f52c9ba5e18238c9786d8ab25e27c328cd0f224c4d8ea35c304718fb2164689797a2ed31))))
(br 146
(br 96
(k 9 26 0xa313e0ca114bf16629c29cc315e0623e8689560652243e8a11b25e87128cb98a113e4ec5692f17e2728985da9e2242ec358bf08907289ae222c4e417e46aba7181984d3342f412c670726883487d17655a8e22609687863a162bc5090e0bd2e2274518872243eb0a03951c368cd0a39121887d9420ea1a9850718fa284478b30da35cc288a0749903e8da18f116468224aaa963a946054388a584a236b393d03a1a45752f08d0fa2249797a13a1c4c29ad31a43c3eb620a311642c879126a4b993b2aa514b789f13a146a7ae21422244193d17a688368bd15e1321c5710e643c4b817aaa3645989f13a0e6858bc9ae8984682a912274cd0e323642cbf2dc234718bf0311f46694714f2f531042c41704d883913e1a45f8b311e0d24e89d9072165085087535a14c858e32720c5790752ba51cb39691762fc128d0a1e4480c53909f5742f4ab2d21c6e0812af228ca29550522fa4e8b317e025710a128e25caa84fa1e274d100c5711d4710bd4c4db08d1715740e6469a20d22084199a4e42283a9b60da3e89914429e9783e9b644c71812a7a15d2842f47d2640948708d4c41f4bf01d3342843e93a10e2644e9790d42899232a194449a931a0ca6a4af95713d6144f8d70e60ca68afa112b489eb5a554344aa8ad1b253c7189d3b2634d488a0ca0c42915914513a554b4b82bc8bc8aa8c928e43c0548770443cd10d169c3294f1ae1a84f82aa960482a8d127e112c98091c61940a8471450c41a24e88725e2fc718891cc1e9d531a2b57107d0da988718519122fc5d8ad04fab23293d2aa264cd0d11121cc9897a0e635c4c8ab15a27c38d550fa024438559a22245d89d1b23a811a229c1192ac8ad29e6345e8093521a5564cd04534a634a78896b45e47509f1543349e83517a5f56968481)
(k 9 30 0x16e5d85d8890d24e8164750ba2ba2a82bcb743426c8f2a221ac284d94f1b41548119e2cca105d8ea204204892b42ec5583a93a1765088f2ae4581eca13021c44684cc7b1b646cbb17e0e42bd711142740ea4e87f324d108787f0f246ca127a644c086a15e4bc6da62564b72e25443f91b1662ac4692f1362b4d493d07a27c578d111e0d1544c48690fa1e4468da25e1a8509922b24097a0fb544308d709e1745988d97a3245393204bd072844d8892ec41cd104523c23c9788921626ca710e27a6b88b1f638c558688c92b4204568d71a241c8d16633c4c92e12f23642c9995714e63c4585da0e508552e25542889f061102448204a135c5f86199e344a30c894f16e26c4e44387f25e2b4b7947224a13622fc5749d0ad5c42047b15712c136284b710e2fc8d89913a2b45799229a514b4991176176ac8a30ad4bc649b12e22fcbd12f22628d3108917a1c84ea7a16f23413ca11122fc6749d0b7204224970a11ccd131c2f44e8db1593449e9452ba0e4988811942a2c08a316e5643c8bb1362fc3e83111a0a4208868204ad13228c4512f30c274af2842ec568aa13ad882c8544ad205710db6442ecb890d0d42645f8a217e2349c8ad16e688174b709f102468bf15e13256912132274568891a20c317ecb8cf25e4694e102114ae8ad2e22dc690a30a391a688ca062062688a11021145785797e0b7234791b619531334132598a78509924ec8d9072dc9e84f8c933c13ac098e14266826cb718e3247d90727a334538655740e2205516a40e63897e16e2ba648a319a1744c9850d22fc0e95a2a2c885f85789f12e28c669472dcd115d09b324419850b728c4586499a6a43885bb022ac8689f0a36445f93d0ca1a4bb0a29025e8a384b89b1921448996e5bc348710fe22c4791b0ca2fc668d11569882049938cd9))
(br 162
(k 9 30 0xa70b7106718cf11a24c4d9426488111e344b88ab17251c2ac7f0c94bc1926097a27a6b89f06d86925c688810e24e831caba2650ca589313e4bcad09f2668385ea720b727427a539f642c234e319e24c4d856b2219d1b027a72186a68bd0ba1426d860a66184409070f21b64e89b1263228d83d0e687836c36cc1102a785095b0db5350713625e8d84093a38c284ad0812e42b440a7a182b89761762b45091608d304c28b70c12f45c8469a25c42f4690bd2042e47114b1824e8b88bd1a2569b20bb27c5c89b0db2f43c88712e176989510ad1726c82fca69524585691e1b69c8389393442b4b31860a71741f44689f0e620c9c94d6a4176558a92864e53d24235251c1f4db1042ecb308d17aac83f8b31c42a4d104b91a21c44d7d1b65c85d8b31566c8a38d11720ba2344f9025684684194f16625c538d10e62e4569472a43398538cc10d10db11a608d9274650c701a4be91e1366487317a5484929a09b324b91ae22c22cbe9760988ba5497e2ad1b16605d33a8d8d71562ec5994f25c2acd913e11a1263247b21e22c44c6b82e9b2388c309f1fc5d84697e152364870934f4a895a27211e1fd2f1c64ed4705d92133c688bd2261766c93d17e5450701e4bd226838391262acab8513625c4548bf1a2544598c918eac85089b29a2ac5c8284bb2f4618b317e344db0d912f31c598bf0a12ec6d9712a21249d1210bf46c484b913e55ca18db14225c2a4c92b22cc618d10aa152484c71071e431c174ad1863444589f20e4785089220e6c89d2040c92a44097e27c9c85d8d21765090f1f613e4b8409ae10210e548650692742048d2cc6884097220e3445989f2f441c38cb323c1521f4c91f64bc509472722f4c70bb13a35c598530fe194c309f15725c8d956226204a38259c630c598bb17e324ad30445)
(br 84
(k 0 0 0x0)
(br 58
(k 9 27 0xad09744cb78db26631c9bae253c30db11274b438caf0a6344b786c95a5043f8879465cc5ed5b0c31b6a3871a6e29e5cc38cdb1a256d3314111330d1711327c52ca730426651c1364ea5a182468d90b728430557484b69790db0fe22c4989b21656c579a216e9886cb121a2568568b215aa090d53461c08128cc1142ab95b14d1fc438a69ae16e4783099a2e8266ab93d27654c718b88cd172644a58a12a271cc2a2647c7d96e36c96849c89b52044c485d03a614508812fe47ccc9411f66093215e226639b10e3434ae8cd0668c92ba8993b16623c4f85910e28c134b90a21c45da821426d8284c28ad14e7197d29e2e4c109b23436d3d0e317223c6d8c13453915a53c4387f2ae4ec638c3176648cd28e38c51cbca4e1029e830c7171449db114710e304334c927aa083053d19a688abb22093942648c71a23ece28930c9535210578cd3245da2e19a24c344d942c2ec38c8f82293a3447d89f304345390a11824c82f94d2e22421e8d1334db0304519f69993928e2b489889af647c9e98716f52c53d7726e38c9d852c66a1636cbd95f2e6435572dd430af0992265446888d7544e4312421c60a4ca94e14e40866a1635c4b860946274304b88d113a23cb98d712e28cdb0d117213218b2213a234c88812ec3046909d15a6c8ca82650b334bc8a324221ca693907196e365130c90e33044cafa1026d84685217621860869274274d11cc13468893132644988bb0fa4842643117430450d212725cc4e9511213445390b1ae2ec1a2609b61b24d9428d84ec29c81304ae8611ad2846487b12626c6c86095e182c2838ca32ec5451b0e2434304324bb14646ca69b6186c88304db3444b468951142364870c9182a082b4c136236c5d89d0621c4228590719825ec81136264c8a7a1332862866d8af0c92344cd1b3044d83fa9a644a894148507)
(k 8 22 0x1312a223cab8c72422f621e5b84698621c20cdb08d1741a4208ce1c463c599a507d1663888720453c508bb35c2748393e143484a73040fa388a20509826444d8a7234388b3071204d90cd09b9c636c439431f630c51c5b90719cc10d929cd106b98223c348592161f45d8db0e25045389b0c113a2dc4b89b2161a2538bb16616481126d886085b91a51c4d890a9a14428c9f1b611a5d9721075f4b88439b23445b8b92b42345988b0a26c4388d10cd29c304bb0c2504a8a726089d19a4343082b4c10ad274410c1364088590b72e4b88510e2182a08bb2a21724088d91313698860a723444eca591b14e4e43889d15a24ca790b1364c4a88cd1163445d9420a141c8d89d36cc9))))))
(br 100
(br 146
(br 133
(k 8 28 0x564bb0d90d95645f8b32748c8bf13e2044843532a6085d4ec2b24e88127a3c85bb12184226a78b72841426089b0c21e41cc4f84a204479890ba31c5f99918c48438cc12362fc4d91905b93a3d8b4b1a2a6cc8611542047105524438ca3890a76204ca8bf4c44c45105d8bf46c5994a13b2f257c6daba664664c129e6c47511b16ea885399e2a25682c8c115d2848c89133231c9913d03a9365445fa625e8298bf071a421fc998db176614ac94513e2fcc10e346c2ec771594645ec3998e13e388234735e43044f92216e4d8608a723c2746693219a5685689d544544bd5c438cd1)
(k 9 33 0x1512ec53457d591594853311f57418e4d8609762b29992123e332899b22a25f4a299926e9e8599031b6232a897a2f25453109d344186998b32ba25ca78db0a72ec9b951136b884d8599f62ec9b99e23e8682744bc839bd14f5f42045d14a5d8c71ae2f63fa661769e8acaba063275270af36431d3913618e4789f21a52c36463a2614e8f8cf09d18215a678a71862dc1dc4d9762729e9f61362267d91621a47c538c11332a65d9b615a15a638db0915c44c8b894e27241cbb06395a3389f09f2fc47cb719e71a8e46c16e5d8af14e3644e9850c21b28393336214423c6c9551c61843a9024f42ec5b81a897afa4e9192ea0b72754d20627a5787d88f27c2bcd90d917653cec84d15eac8c6a6216e5f8b305791e3346390317e2ecae9692b227ca794a23e30c5988b2063345791b1b250a42176274718b719c43471132102568989072445e8565851c6164469473626a416e29ce317e51c2749f09d53cbaa42244564811591c433a3645994f28ebea3215a8f94d38c9995f2ce47c6c9952a64b4a28ad132244d887123255caa9751026158d11929a9e8968812ea53ca18411d45f4469b115e284ea81b30a0aaab24e88d15e0e4451d5164d383115a1d4a6af22ba17e53d214c45348c8a13526c4229310ea5e847d854e4c11070832b45f88b166264488731c623c3885fa6267854c7197647c9c88f2ae31c6191b03c93a27c1f4979762fc23cc31f62ccb704f97646c9112f09d47c8d90d09ca36718cd0c123ca394e1765e85386391e5286a49d17a2cc5288b0e251c2ccc72644848f89110e1dca397b2322f69793913222ca791317a36c7d8b32063085385e9326781d4c10812746795a1f62664e95eb88718a50752bc38d033453b))
(br 82
(k 9 31 0x27a1a297897b4242cc73021cc45826c498c31165747195aa09510d94c42b47906125e2843c8732626684ba421b233a978a721622c39931242818911412325786693a1131b64ec7d91e2fc9b9032ba548bb07118954438a7a5e43d8db26e364a89bd2865544e8b915e2ec554bf1cc488a10578e66885d823c7318e534e31263ec4f52f0bf45c8588e1191c63edd3286244539790712fc68ae2132ae8ad0a18ad0932fc909755045c8a11a226e8c88ca5e2e2bc8638bf24217e3d8a7106132398af14d36c4d83a9761755044d9f69e83f84598e3345683114d484288a112220c81abad3869c8197125e1d45e94d0d926c31cd11eca9841aba45d310bb27a2322b5a72a64bc6897129a26c2ec730bb36c31c710308f631c1893d122274bf19e45c1c62f47318e47a8a8d8488db216604818cd24243c2a47115e1724c8bb2629686952f13b31cb78ad97650cac846c46ccf1c6124489316843888db1aa0866a2e34aa38af4342bc9f0a0b520bb4cc1fca8a361e4d28868aa388b914e274668d921e51c17615e61a9a4fc9b9b530a5d52110d1441c49b9222429797901850d534ba979266544aa9131c62446c9423441b68d9031c607a45d330a94ecce8512f229a6892f07143448a320bb38c8685351948436cd11815e45c8d94b507)
(br 74
(br 166
(k 8 38 0x19a2764cc9691f274b89372f209d2ec5baf6674ad83618c2aa36c7d9452754f0aa4f4468310ba35c438970e627e4ec2e95b26e614a122e2f429e45ce32cc8f89f3044ec9992d26e5e4c29750cd44d810304b89c63a8e20ea988d10718fb13e40c638b3304689192b423231c719823f821a909768384ecb32e22dc4d8bd29e27c838ad21a604509320e32743993f17a634988d3a6656c9e8fb1b621c3f89b1ae8d83ed4713e4b4478cd262434398992063441765ba0e4984b8c71862ec47d9f11f4349b8b313340c4d95b27a9785d86396e2ccba853c479671c415cb30b247caa8668d2718d717a1c61c85d8d616e2cc9f8bd1f640c8d8d70e331c5d8569363a85491f1761549313e434a2a821362748f8d125e2644f8a115a2f459aa207318e4642f8e312d2824c4484209312848c8fa0b34ec873044c83da0e4344d850a361c64e859919206504c09512b4d9)
(k 9 29 0xa111f24e27a8b89d04a554ce8a12da1372843b8bf2aa4cc2093d2f251d451456c4226bc8e08b26948f94f05d5552d0e31433647109eaae8c8bca5e6089eb0234417aceaa22960c14eca591f16e4fc4ed1321654c47d434b45e4b4a363445084f463aba1748c9731029d9824fcb59b520e6041a8492b290850ce09826048f979122554508d15b438cb78d12ae485470a1a5a484d289113e284a791913268468a4e1b2a8847c5b90b554479792de27ab694f4c49789085b46a53d48445d2f23218e5e9820a16151b36227a988711a20a716e8daa212e31cad0bb40c4f4989172a452ca79031762aebda8e2a255c9d515891072361d44e89943425e1664bcc73044c8b720e54c4587f0e34b41b28194e52c3651b0c74dc38c6ca2e09b4f4a91034c412d55c98b1250c4f94b13d2a431c992063449b8ad2a2858ac8a149c1cc1d52f22e2b49314b28e4345091b26e54442d316b449c9892f21a4dc8d8c73025446c8a133454490a66ba89882fd3312e2ecae9472d64fc9b82ed174c438c61937286908fb21e47c14e3eca995d21639a36286b987730468855cb313e334548b71c450c8d9171a256829d7928e274ac99d2b64b43aa5e25a8c84bc7143446c4e96d2ba33490aa22324cae216e16e4f50b13641c49893871a7a4c48c95317a51d4f1072a48f8bb13123241cd92a20c116e9e86395a38ca8893a9e4dcbaa8616655c5e99d0d95543a93111e464a8859932398668c731a35c35cb707324c5d83ed3d26c335511553641ccbd09b2451b0ad15220e5dada0598b71d4471765fca391f2d60e64c48f98550ca889114338c83aba24e07f2b42b4711262f45ba861b2908a18ba9823344899d352968bb0ad2a4a8919136bd893871aba4b4478b727c30663a5e296574999030822ecb59a90e22a411e6c8b712697a8a0e32dc4bcbb43541))
(k 9 36 0x8d859a9a28e98969172244689811475c4299530c242c5b885845d212ae54c5c891286344b4b1a49d7514f4ec30466a820b753493a1a0c114221c6cb1a534710ba091505510b74b4304a895a09a544868d11222353915d127236568569ae40c6d8a08c131c2b4970fa13d264464ad2cc988ae91a5342b497927344574689072322363f8970fa4c44599e266488ae9421822348d92f0fe33c9688b48431c42d892724c44f57d2da4645094d24228219c36907272968912e412e4088d142242ae8912962e48d9511a253867867a265e83ec1329ea2e1cca7172544639410ad534939372bc3346094715e144908811a22f4a88a72ba42d7108da5e6348b94318622c4890714e2dc57a1a29a12286886846a629092d1172f44c4af14d5445456d15a262a0886af21228c8389026c8272939bd0e641dc11224cc988579a2236af8d914d29e2f683937262909b113b54447c9393b4b44c43651b23e53553089a8eb88a68a12428682bd07050a624846b9822e44c8c495a31268853ae22668f8538a1302274b89768b85d8b72e255c4789925a31c1751f22653cbd92142c4cc9f8b311627a22cb70990e63ec8187f46c4d88d95e18e9c82e51b21a2cc8f8551ac47c870ad18d38d270af45c8382c9b24c425c4c97519a2bc989821722665792219a5d840a42a0aaa3a8a39411221ec3897116e4349685d2723455914d0bb13a2169897108a2e48c96e3449711a1dc3694b1f616e458db1021fc2dcd70a131c6185d9060ee4f88709d2fc1762284a1172844388317e46c2e89e1165984e919262538348722f4364913046140e5710babc8208a10a11a22e4409795a4ad312236305410b72ea53456aa215a154a89310da6c4a08d11c44bc4691b2a21cc2e84f1722f4a087123c0bf5c455d590f24e8d12625043895206ca9a5b8710455c4538a693a2444788c99d2a4bc8d12a229a5d9891845f43085ea829c8344ad4f545))))
(br 94
(br 160
(br 138
(k 9 24 0x4cc49d635f49b91725a4c4b384f8c30cc58c9512736c99a0656c598ab29e6346d861459a3231d1325a564a291f4e43049c93729e26e4e454a32624988db2dc5f4898ab91f15e4fd3926245c85afe28a40c4b90d1561fc4dcaf35c36cbb0611671229c8752b459c5b94713d2269997d0894dc2251f24e10498aea051982204638d955c4e4b70c135c4b89c95a2ec4910316aa8840c9119e2fc5489b048baa5183697518257d391672a24c88c96629ea588f92736c25cd717633a4f4ad0c72dc31c89a66352266be9692ba5449b93f17652d5b4bc0ea2c623c811122a4ab18e33c3d8bf15e1521822d48f0f633c4a8d90752bcd706122e568990ad1240926d91f2b69c85a89b95e27a6daa205d5f428c488953049c8ad0af544bb0b99b640c4c56326631e358751364dc438a99512e2ba86da721ae4e54b0a32b45f8960a94c48f899b1e52c9f93913d1469b88fa262645bcad137614a996e8d89c89c92f51c9f96f147176998b70bf46c1d4ad08110316d6713352c63d7f0c336c55c4352f0bb4dc8b851a5a26e27ca9a661b661ac608f40c8d87d21d07)
(br 162
(k 7 15 0x16a0fe608912ec4d85a94a268ababa4e4a588ca0615a1a4d08b712a3085d99e2e46389b9330bb47c305170a89768d860a262d61225295a276b889791b15a254d7097afa838a8a8e2665d435d2f23255c9694d20e1668bace1d2464898bf15a5b9b2045464748fb21a4bc9691b2266d48f9670bb4eca9)
(k 9 25 0x9e8891d22a4b891f3026442259d03563449d6d2b216e968449320c3264810b33044dd470e92a22044ca1a2441545293759c59c990db4ec4f4c112263429460912ae8575475b42544f4995441125b8d09d22e4208651ae36c2dcc1152a686d11314a16e8f9274b44f57d11717d2248991f0c16345f56d25a1766c8a694a12aac889a8e11e4f9711225a86b8bb0961ec4f98909551c858b71d429a2d4bb13251c44c349190e652cb71521340c2a694a09e92a5b9ae14a2657d18929aa88a88a527c47c910d914d3049e8ea2e83a4b525a6245c8911321d50d6540892dcc705db3a0952ecb38a31362cc612945756d13e14a188b68b71043a82e98227a4097d1521b4ad1632e21249e9272062b46392f2361d4a696b0e915a244c49590a61ec2497625e6b87492f26e4cd4733c25463971254e90da1f4c497d2b227c518a902dce91465d94a15229a4b4e90c2364411721764085d85a9126086d85ba16204ac8a526412a608ea2447491b1463044c87f0b735c664d9534b495918d5445456d0c11d44f42d2fa21635c810c104aa9a8d88f1021122d8c708a21c36906244868ba176364488a318e59c6b9710622a4de86d2da16e9685b88230431c488a91824086c8ea5f4ad0ad09f3a4b894d1ae67b0a19e2ac598bb1229c8568a488da764bd7111b634418a48b94cc2953117f45c5fd271272d42e4c8a722662928d899a2649c9793958c5341b25a912112548611722bc678911026b8ce92751c47c1751309146c5a9671b645cac98d102b68568999b225446d0b28e49c28e638c11664ccc887312e6351f22e1b26b8569472bc20ca913723e31c608c31462cc8186ba2645c8393b25e11e999270b333c2096a9e88f8a927a23e63933302634b78d727251c81867a4e5646d899a762668b8af4b575)))
(br 166
(br 133
(k 8 32 0x12a1a4269421941c93d0bb14447846ca10722a22896a13e144d10519a225ca2ae223628c5d8ea344749374f4419032264cc8b8950826641e9710f6184ae9692924649686913e2b44b8929424483c83b94b1364b45180e4a8b42929194c429581125224c48ad0ab28e624d136428a989720a52d4c687b131514969191121a4b88b715a548236a896e27a6d89722645c5c9492324b45493227a44cc70b50ab5d44f84f9ae284568a93420ea2dc2dcd725436c8708725a5a4890952d61f498889152284a48ba1ae2de6d8c726436c5583e96a2ec81a8e22616a748c715a21c2e8b31a44c4c4971514c1)
(k 9 27 0xc30399561fc4f8fb1b6608a88a2104599311461592d4285312324f42a27485a8f228897a4a4b446c9d90f30413ea8a8a5d85144d14a2629e95211f4c45695129e5ac4490327a41c518509522bc6117227625c7d88313e2cc308a91464942dcc7264508891ae26cba8a925e41d0d0a12ac4c469182146156508ea2a2578bd90710740c5794b4dc5146d91e0e90bb564a292d23244c51b421f66098e2fa31d3d07f2e430c9951c2845451b6042944bcc70bb5144ed2528e4c46152d2261a12ed2708923c495811511761845793146c9b8b94cc36a4c4bb0bb13136cc115e1769ea2e1d20790d23a89894a5641e8528aa176a289d92e176c684d95250852a7a05db12508b9132a888d95945c18683850946224a88b31321ccb533c1121122ec558b30fa21d1f1365a8552062b4c68a89462bc4b8c70d224a18e43d3b15a0752ec998b551c4a97d28a608989521764bc610a2a624945a88933d7103a9454e45b89b15a2bc4b89f106184819a21454ec24a26d312d221c51d2f27a7d8b308f9274ed6b0a540c4ed191276244c852ba23a249493ab20b34ccb712f13635d1b3020bb4c51716931223c348b720e1e48d88715a564448991464bc928ba11b144ba87f12e21c4d89ea5e4644c828a4a5144a8ad5442ac7d88190627c20d1b344d9))
(br 190
(br 133
(k 8 25 0xfa2a4d088936a654b893b2fe614ab94526cb52a4489692be5c4c689ea6e364a896d081a8a4ec671a336c54ca30fa26eae86b8d65bc4f47546c174c4851aa23ecc2889232514438a5a7e12446cb195f4f44f94f28e8a8a285ca7a28ab880ea1e28acf98b27651ca799d4cc28e55c672322849994f02e9224f85a47d3645756730a15d365493121b29d887060a964c5451a210e46c878c7176b78608a4902624e911536c2ec890e91821ad3d4944c45141f53129e5fc44a4a4f5130e915a304514bb15658c5995d22655d17)
(k 9 34 0x2e26342b57f1631568d93713d33c2cd490c14e4494a11132664e4911575444950d0a743c6d9270c111b5145090d232244bb1750774953111b1b249d5d1311454655b0db27628c2a533182899892d25b4ac88126256ca495d27e4ec455071312ec678d90a33ecc095116c4949caae24a4c4689814f4454a89751428682ed2514e878304338b9296624569951222049e97569527125112748a513d2d444c518b3a625ec4d8cf1032969995b02d88144cdb1312ba7d8818fb3645490f0e92eca886c91515d3052763c272898bb27e1828195b14a3ec4c44c5273a49d9071574cc87ac615e4f49c96f2d65d4a88c70a34cca58455032d698a6ea382b4a8a8a3044c9712b627ad8913336574574750bb2245389e96927e52cae9b1112644678a1312186689314944f444d472c656cc6951272ac860892aba8c8ae819c814f4608b949c2ecd2919122494538929b2868a28998b54f4a9055a7233c4b93d09136428e3e97653c23c5b9ae2be36ca708f1253649c9360fa27a6db6227a44848aa20fa1d42d467344544a114b28a998ad8db16a2ec55850946544988a38bb1424645388927235c43b1e2064ccb31034dc2ce1d95928e9e8d60910745d8b71ae27a998891425485c48c8d64f4608c72c62a4d89320ea19c5d90d41d154bc1568d92726256ca98830c112f13e284bb11211b34a9c8a112227c4ca2a41c20d630bb4dd3313d26221d3b2da11b4550d11557441c9999e11b1cc46c8336411e398cf24e27c8788720e2b4ad8bb1064d89986d9825986c9d22664e49892744d17))
(br 172
(k 9 25 0x4948699e23e4e48914e1224948c8ab09128c5989c9422dca88a745459cd90a2a4a1735151f2b654c2a299a3226c938c498e4dc14648a1a5d85395108930c4d8c714516a9c86710e4dd3d09b8fe40c494d916e29cd111314610f44cad85e2bc4e50312f41c41c2452f3644e4a709b0f6678b8a7e063a0617a5a06736d251072ec2ec8985da2a998a8a9650c2de9393321a4b4d293f091494a792f3ec2929990d28640d370839765d46390315115627c8193915ec085518124a2dc43551454548a8a8a4f441c8c851a5e1766c85493913e8986ca06176879820af144a294e2d85d86d9031768a937072142a88d91513a49696d0c146436441050976c08929a24f44551c0a74f4515470ada8a5d98233c868449422e2529332ec3c89910e6449c8a536a43467945082284a3a4a10f304514bb14429423cb531a2544c88ca8a4889e85d96ac08449371372d4d11391d22248caa211e26e23cc12bc12e9292d0b64cc4a93d0e933c2dd81142434a298e0fb24e4bcc113e2945149134255c9682fe6097651d25127344c090712540c615130a4966878c09454345d5513653b06c9a207d112538879861144c9371522bcba94b0bb091364b31562d42ecdb226608a521a0bb205811421b652c4f48f45517)
(k 9 30 0x24443435b1a46498835aba4e4db296266a78811575d49b9692ba1532445d9392d21a85da1a112d49b125a4644e59d1328a84485d92235d2518d2be55cae96d17352c9f92528653d890a723e22499b6a0db2d428cbb16e4cd51175182ad84c9251252eccf1a916e344a789b18f56c8c915262544ae9b224a182c48a927246c638c4a8a524ad11f24a1845192d0b4a5a224a8945244514ad16756c8694a086a725144bc4cd674c4559a9454b695d2922ce7d83ed2f4944bc952a21254cd192de2fc69428c751a51021e4a2a4a57411e5199e4bc5283a96e2fca888aac611533ca912f365130fb2725448c8bb47c26ea28a8a4a52c2088121a40ce905da4a47d4312f05b4942ed0d2de2bc2bd1323e6d8898618bb4cc2ecdb43d4716d11f494d191911f4b42946b14b30c46d491f625aad93921c1823a48d9b2133644ad28e1b24f95116a43c3a94f1324e45ad490d921e9691904c9b21b24882ecd93a50d0a52ba2d44a91212231c2d4a399e1d25da4a1524cca295128e2bcdb4ec3ec266514814dca791308147c8795d0db10f50d2d11b28a5b85ba7613352496a3217e3445a94f11522660a6222a59d470a28773645f89b29e464449d2043aea644c730626231c43ace34428c988890d660863a2629e5b8db0bf12d2628a96a16a3054502396a51551176081224e94950b)))))
(br 160
(br 82
(br 170
(k 8 23 0x1371724fc9889b97627a5d9d2134da87f31a1848187495e1764885d95227a5a85d9728d84c86b2dc38cc095d2a22ecc313729a2644991328e8686345497629a20c4f90d0c223ccd1729082046697e36c548e928e9389391717646c9090b1d42e4598af1d22dc988988e928642cc48a894d4844c53b1212dcbb074a428383a4815d44c8913642b42e45191328a254b70bb46c04498871a866685d9b61764885c84d2a51f02ecb70d92b49987117e3081d0621442d48114316e2fcb90a3244988126238ea3645d88138226c5f8b926227a5aa361765490d0b90e221ca186928e1745f8a9484c7)
(br 162
(k 7 29 0x488a91372b64cc2ec8699e838b30bb2dc4bcc304d152478b395a04d9763888f10e254418391161a45493108b204569d20bb33c5692e08746ca698e464e910e4b48b91f1f644c9992f2360f6c29910811642049514d6742ed712ea38c2044584f2961ec4b8e32dc558b306a16e6384f91e1762e81dc6789b0fe25c5b9132620c44f9d2418558bb2445348391b12f2ec4383110652c748cf2b4d9)
(br 186
(k 8 20 0x4f8bf16a30c639310c20895746c99119e084748312b4484b919115a4648d8972a241c364992442253305f91254856854a62c68810c2ace8995355cc193112249c8b96f0c747c3658d0b9534678c1a0e2669788192725ea7a5a24e4dc5c92d51c0712b495102332a3849ca315d47c2dcd915d106668a197e206c291209558d192623022b4249721b251caf11f2d47046c93315e2d4e910b19e25c8d8e915e3652102f1064dca69072364cc718cd2a53d)
(br 202
(k 9 36 0x19e2fc9b88d8b39464dcc59b11f62cca199108da9ace828d9d1843a48b15d6243a52722e1562427488b0c22a44855d24e4ec8bb1a0c247cae931173484c58f624e1fc8b92f0892ac4b8670712e44583d19905746cb505c9d26c89e98e1435346120e2164ec7d8afa3e4fc979074857f18d2424649891f1b21567497d2dc3a4614668d91521645aa9a25c5d15b27a50c54871a0e29a5ca5a5d84853d26e49c979432624b4cea8e17202113607430a9a2e4164711665d94706a2547508c8b31120f49517217457933089614c697d25a0d911e3092d0612fc5799112d22c4a89710e1745903a27c31c311d25686382bc61266684a6889095164ad0cd6343989715d28c2e45103215a6c81d0622f65485496a5f43652d0ad0e23a9320511275756304597606958c4499a9082ed3d2a41c49917d0baa396703893b27e4848d9764cc27aae8956344c8b347c16e5d9434b43a4aea6219a4f8ad20c6d4908639327244f8971c1334c892d0ea4cc548668c89192b4d90ad6144dd7d2622d43898d5c414620ccd2fa55c8391b1543a8670bb22c5c90312e31c1a8990bb2d4718611520aa6c86c87a17696838aa217620d891512b53d157674b4896a624641365d91324e38cac8fb23247c6cb0a1b2b889f2045c4236518969372fcb38db25e2a55d2b22d42e98d2fa4c4389221d253448841c7116328c3d8b719a25ed49472ec6752d06a2fa6845d11f25a4c4e33121474bc47d1b20e23ea195702ab6aad84b4712765a8611c64c448b1a09158ca693725a4c84c8c69d21d2678bf0bb0eaa3874aae2bc7189b99a6243099d5c50d)
(k 8 30 0x14d0b91b22fc8688928617e4f4e90e912f4345fa0e10cbb15e44c4c84485fce924e4dc998519714848b97617f31c6717f4b417f2ec890c2868749023424f4968cd18e1749b9332a436c4f9722e28faa25bc8592726e5ac639692b615e7485726657cae8de9522fa204d90ba2e51b0236a6a3e0d946d2114d4dca792714d50c2a45ca7645c2a59d0d907b2ac5493319a2369d91717e33c408c22769697611b1d2388a31c64b50d0d919e2dc756340b39d2458670339b24b466a9a1ec5189e8e221a6788d8fa5d86796627a5f90616e3a5570cd23c2fc635211b638c46d3d23244c40d2d266838224952fe20c598872fa4b41853b0a32044f98920e0742282a97212aae8e92b40c73347117233c0e92d1b20f418881265850c72ba42ca79373524c4679072325f41c4c68bf0ba869631860e29792227a48547)))))
(br 64
(br 138
(k 8 24 0x2161f65bd3315349c524b395b30a254da91324486844cc12164f4af93f13653c8baaa11249c81a6e1562cc27cb74642dc9389f2925548690351c464478c335c5541823aa263ec9f87f0a21068b90312633d310639225cc4c8b9a3e53c4484ca1a19a9e8869ae0a921a48a322329984ca6e9785b9032ec27a978932a2614aa8611c61863a8b70c310e448bb12f464bb95ab191929236438c870a336c1ccab0fe23c3049512619c4d858c910fa54825c5d34e24c4d976544364a48750912fc4796a10e2a25f99e1768684384a90626c4c90d0da2d45499a146254ba8ba952264890b50a30a32dcad9821ec47843952364489a722e26c678ab2ea6b8de95516e5dc448750c15bc305192b51b0bb14740c5590d0bb38c4395329644c6d85da3661468c2ed674f430ca487116e36c43aaa5fd07)
(br 162
(k 6 14 0x1d2549d24f9b22e25592f304364350d946c0ba6c96e1523a46104d9b28383058d1b404d19430cc16344395a1d21666c92a5442e441c8993b20646cc2975364b5)
(k 9 29 0x668ad2546d84a84a9b21567184aa3e6086089a2865c863a5e15a304bb185112634458d925e2ecb716d12a61455a0e1431d4a494709a4bc8386a2a4524608718c71561825992f1d45b87103aa5e41c890712ec0ea9794319e51c5b9072b49896a1491d4610cd15a6d4818870d24b44b8b716328e6389b16642c55842cc713323ea996f26e1ae2b51b04499a9782646b8ad17266926216be85999e41c6545591b0b333d030a18b92b41d54704741c8d87338d750cd36454828d1b01d95a18e61a860ad50c9311b2dc3057d0ad4bc1cc8d8a333c6ca3e45c938ab075124548350ee4cc5c8ad206156978b307550c4a8858ba2866182dd1b24e45c978ab1666d9ae2665244bd471b259dad1630ab51d072d428c6c8cf156134498971362b41822b4951560b4891522e42257d0b5172304750925da7a1b215a13b17241cad2625a81325596a1fc668930ba28cd71061725d9c51b29e86c93130431d9d1142ac2e88382e4c10cf51c858e30c2518bf18e3353d13d24c2d4970b92cc4d8ba93e5c41729e97620c2ac6b89f194ce8518ab13e2d4951222a85f8a38990890979ae4c93f47c1c83509227cc495708928e838930bb38cb51222a42ea1a3060e2364b72a64dc4388f2e24fc9d91f0922444ccb791326e2fca793b20655c47c9f27e608a931205b8e344c85a6661cb198d2a65bc818a926e5246c93f264352908712922a50710b23e41c4594926e4fc5d95a434166998b915a2665d8a90c242d170e3152988c68398b52644d8910b536431c38cb517e25cb90c1172136be9ae16a6d85a9892ec2dc498399762444d8611b22a8148712926746390321624c5697519a26c524992a21345d0e343421ca946c172264e312a5d4da95113e63c28cc789f2a66d9470db2768f96b11b14921cd949d55155176342364cd23e2acc68ad0ad1742ed0d05542c268cf18d2e43353d1525f4e9)))
(br 138
(k 8 27 0x9b4e54b15a5d4c58c12de5f45582dd3913344c869f62b671831d335ac4cd0318153c4cd3f14f2b647c558c11364fc44d6331a31ebfa322ae0c14e5192aaa382dd334f48b8a3a4e28e47c4e5031362544396b17e49c8ba6e09216e609171220b4679470c16550b08f9134cc4e54b29e4fc614aaa062668b97d2166549396327a23ea39195644b4aa896a264648592727a6d8358671b62b60be544910b5166244a88ce2dc6a4751b61ad130ab4f4145370c32b499a5e28ea48578931c628c24cc493925e28cbf87b2ba2a4c70a233c31c2e9221525584997e0732d4591821820ca489b61b62b5950718ba3346d8b716a3644486727a26c67afa1822dc8588fa7a2fc938ad20d1b044982464ae8950c225ca48608bf51c4890d0c12ac2fc3395213330c6d9260ab2d4cf0cf36421c830c32dc1566093e17e56846d551c507)
(k 9 27 0x5d58d3427193d25e2ba4485b8da1c6668668c227220c184ad0da4988f9ae0a6aea668e22442ba8f8aaa3645c939b209108a499720da5c4a4a5a2c623ec78b708a1c447d3d20e4649b93351c2cc09b46ccd1334644cd1327e5b8638ba45c304b190329a9682dd1363ca3a163a8464b894724c96831cad1ae28d1f0e61522e8a3ab213d104d911f1472b48399d1121528c9c62e22fc968511460d724c7199a5658508323e364b598215a2dc390d919523e498614612dc608390b735c39aba0a39b2ca8a39820e46b8c329a5ac66ada15615ea383394618641856a3618ea68b32b22262a4b71ae16e07146c99a7a28eae8e30933649396d33a28e18e44a5a0e4ac99a191334510d70359462bc891522cc8b94d304144389d224e4cc8f93d4657515d28e4b45593e236654168af2766690329e1642e8168712a4174c126e9e86b8c318253c4fb6a2d6c78209b211f50d5928e28e13eaca4e1b251cc78b754431ce90e315230517554950c10d625c578ab12616e2bccd2a20733045f8af2244f9391222e4db06b0ad334a38711466784a8b72a2614488ab36a2cc5f8cf172868a38b90945d5bc278318fe2de138b32b41d92f15221612e718b31464bc6707195a5f82e9470e48b8a39b2226288a3a5a36c1168f92f13f2ac8b90324e19a42d1b11e25a144d917d2e4549ae23eac86d94320e44c8b98d25a2a4818b32c62869b93b43425ea399e0b1a7a36428c819474cc4a856912434338a395221c458a3a5a1cc41195084c69262fa2d646c1c91718ea698d17e33cbd95744ca593b16640c718bf614ac85d24e36c1d55528e36a5553315136ac081d4a695916eda87131a968aa9ae5d454a720fe1b2718bf19e2668590d26e2bc8192725a4f86b92d15526ea3851a166344b871a0611251cd909516e1b644903534225390d927cc1071a1a2fc6781533a49c5c8a929222696859244b5))))
(br 166
(br 82
(br 133
(k 8 24 0x5d93720655c878e631cd90616148d86c8e936238cac93d25a4a8928449d2334599421d2388284bb0c74c4599562d443c4947493d2ed990b72a428c8f05b98e5c863892aa24c8574a88750c255c7189d0e222451117604929590752844789936c1c4ae89b9422a43091b1326786390f2360a20b53651b0d92dc4d8b32ec1ecdb0d95542aa5d8e21762865b8b328a55454ab221e2a46d91e1335642dc692843649f0d09b21a45988711e5544f9d211b2eccf0a30b746c9990f28e55ca187b13a1949e9550e236c5489f1123ec4790613a10650ca798b2666c8972061fc4a8a90e233c40cb50ca0b72241ac4d946638a113e3a4cd4842a2668c72b41d427cdb19e2ac6688301c628a36418a1a8e28c464a593727c36d330a398e4a96e14646cb915f2b4d1)
(br 139
(k 6 25 0x266484bb46c5095b22626c558f6144478cf10758c6897f0691b6aa8868cf5c4598e90b327c46c9e93138c344a28a1176684ad08312d2ed590d147c4cc9e8d14bc4cc678af27a36499)
(br 157
(k 8 25 0x638ae942112909031b22ba5d8b92a2a38a91210c7334a887121a2d46d85146c5c55508f4c42069296f2a6514b88b8a361b2ac8b915531cd1099976b1840d0715e2665d94327c2ec839472b64cc6194343d334350f25a23c36444a361863886c9562cc4cc6c9c60ee1c85da6244c7d861a3e1862848d84a9c63ec8998e11b2ec3891f33425498844a42334a91321c6224b90899c61c6418890e327c7d9a20d113e5fc8691918651ce3152ab8908710f24cca287d13218e2ec3e85d99ab884c9662e46c93a5b85b8a7a6641cad8651669786c85999e30c15c669330fa1cc4183b88921a19c4f93747c5c89d08333c979072ec285550b919a878494bb05dae65e4ab94b28e5550d2fa4f41c4a89552f24f4249a16044794510d28454931172264db3a41a4345250e951431c748af284878b89251d2264349b22665c5810c70972653d1714b4ad)
(k 9 28 0x21494ac94f574998952c60e43495b25a4642fa99a422a2288a887b2ba36c6194320698890809151144ba8b52e4176a88db2b647c998a2ab27484945a97629e9092d131144ab89892a1768c85dac63a8999524344c8a88ad9d2242999450ae2a4484c71213643653113333c4c9755c458d3d15f266689d230a4a33c5b8b926e31cad9071f623ea290315118e47c4ea5e2ba8c84dcbb23e43c929752ae2bc5105bd5d1c6a899a4fc52d8112525ecc8509b212a9993d25a2a415219ecc9d216a23c691422dc71889a8619e86886a4a98858cbb2a252c898c725a4645493115e25a81862d2d27e2bc9b90338c24a71a1e19a2ec4c8a929630c968cf20624a97a6623e464d95c425e5d93d0ea52c678ab0cd18e819450a947c206638899562749895530c2ac53cc715e508494a7a864c45491319e52c9fa1a12f30c5d97212516e20cbb365210b911f24e718618e32b6478930833649b89b9f640c0ea579450512dc5c8578b727c6da0e26220c365252ac4945a99e0674cc44d1f1033642e4cf0d941d2f0750c25689386ca8616a27ce30e344c4bd310e32dc49cfb12747d8934547))))
(br 70
(br 146
(k 9 38 0xd092134641c6785131231c6694b2fe27cbb15e14224234a6622c838c719e3ec4d8ab16e59c3054b22628c284224bb09d3045edb528aac8608af16e31c9b955334304578d70ba41c868fb6a42f6508895e423e6084499a288305991c42426087219ec487189b29641dc10618668e244b021b626c868ab1212ec9b8670e233c6151c5246252f2b40ea27430a8e4c87912f1f65548794320636c51c6da66748639216c424299850cbb05d946184e31560e26791f0fb27c86a8e07151cad05d8610941a8550fe1d479090a8e74ae213e2665145592f53cae879136988aa85b99a19ab89a20d12965e4978e923e33c7d9371c6a38ab12130451d4913269c2e8b315a1cc6ba7a16e13e274af0a1554988d109f0c25585c5552cc67853cab0c21c45989f0652745cc4494221ab78cf0ab4f449d4713341c484aa8ba166224390f25d8344e319e56a7603891226c9e9531426695928a23ca49991c62ac308b898e3426d8cf0721663c84f9a20d298835c5ba9e1cce88a7a626c4d496908708728c898e919ab88989b6072ac9790572244853d09f344c10d120643c6b8c72aa4c4c08611362ac3c89eaf20d674866912174510670b75c4a195a13d3042243096e1c42e8592650b)
(k 9 24 0x688689721711c6988513042ac5790707246c5c8d10c249d491a12b4b68689894f427d2121a0ad024084d928447cb890d1424c82a898851a4e4e49b809ce340cc109889e6c8908f22423083f9132926689393d2b449c4f45ca424e49b95ea380486c8ea0c1484289313121a2c08989b2ba8548b21b2484bb03653d17627c5b8e92f26059533aac8d081ca626b890a1e0ea348ba8d7264304ad1952846d447cd95c430c3a8d70e22e26ca1a4a89d0a11b223631c2115253c1f453c9989a24227455332608508d210d36453c454c44cc8d92141c2a4ad0a115203d942839762cc5b8ad0d45b44109d2b221abc8a213147c8990d20e46c8b9691861e434841242284950d91c43658908f0870725b4c112a1546a5210824357107925e4e42dc4d2063648391b17913a288b915a072c48cf34423c1729091b26e4cc388690825c41726d85d2ea2558d2b260855a0e40c6390d15a3285486c92a2cc5c4ad0618d250831ca11542a465185450ac8b71211824f8ad4cc16ea390b172a79c623ca98c715a18485ae246c2aea78e2344634b88668aa45d310754fc42ca79272b29b8564554ec1823a8509a2da8b8af20ea304938ad13244c1d51717254c639792764dc68af60d1144838ad1d2364345891325653d15206148431c908d14f448457931132344d393b15a1ccd936a54c9b91f0e327c8d92a10b04ca7a2489ea424a94919a1345d0931769c860cb78992725094714f242b892743555))
(br 96
(k 8 31 0x7327a1749d91910633451d5d1522326645a92a13e8b92f1425d496ab2332c68d70ea6a44bc858a90a34945a9732326344495d36c5487323613c4950b10e45c36d7519a1a49b87d25ee089e8e31125545d52416a495992ba614ba98d13e4b4509197442ea8c82ca7ac489e89f2922f64e85d2aa1149686928e5756901c95d38cac83d9122923284530a2a53905649527251c3a94f6642257525a6b40e8451751471464948b92f12542dc103aa48d8b0a2a53312512508184f09cb7a8ea498522e35222d0b16e2928c8a48cd23e38d690726244dc6b87d31247ccc8752541c6a4a7212a2841c91925a2245d11f30a58c9c90b574352614c489f2543a8b1a32ba8a9684564a38d735252c1c9693125d4d90a494755485839149614216438b70453340a8312920fa25cdb0652d46b84b8a32923a88d94305b4ec28e4ea663820a896872208a3a5e9288fa7212d28e554750ca2a4289a15d4224d906525571)
(k 9 29 0x51caf5c45689713627c818ab0ba2cc174cf0c311251c525810235c430c9d1d20ea668512d416a33d0d302ba846ccf15e2ac5992525a6c82eb0a10d5c5550a142c1c83341ae928970c247c1a93a30c718890cd36413d0d1c4435a12ba5b8a909d1945c49990b3420e4548d92549e843c6b96a1748c897ae25a84f0f62244985d13e388971472b425e5a90b106518929665d42169e89f1662b49510b1d42b461061574818899272ea1c64e53b2bc5c45a86133c12a6694224a574d914727233c839852062bc5bcd723246d0d051cb519e104ba892b02574c319551049a922dcaa90b2324b41c8ad0fa1944493d13a15133d0d0a2574b90679422dc2e8a92b243c494d91136142246796a12516e139c6142464a386142c16a5b93a16a4980ee4ea4a6c4868a92924e4438e30baaa85a8a225a43438da125411e5a8a91949e83931c12d2546d99a2748f90b12e27c558b319e2e41b6d08e921633c4e9b531a4b46c96a2a42886527a0e517))))
(br 82
(br 151
(k 8 23 0x3449119e334711462dc538bb2ba124509a10913641c45d119264226a29473a45146caa21a22ec51c5d85da763444b95d08947cab867b5e26ea88c988eb885d9420b5244a71713341d2409b2332176a3a0e9285cc8c9872963351f29e41c5f8a394e56c2eccf4342742fc838cf152344518992ba2661a418a4a4895b04ec9d2444c8b719e624a78a29532fe52ca7a4a9685daa2176508929b2c8818e99a4a5144dd1f13b434cc9474844b4a28bca26264c891724e47c16ea2aa23358d0929765fd3d)
(k 9 28 0x494898688fb0d141c9f23e31c30cb51125c52515255c598bf08b31c41c5d31a1ecb192209141cbb0ae92d3024e9072644cc0715151f17e53cbe9762bc296928af17e4890710d56cae9550c344ce90910b75fc494d12c65c4d91071d2878838d29553a4ae881a4a44d3d01ecbb5fcc997d29e2bc9b97516a41cc69132ae43cc48d913d264aeaa228a1f644cd91125743895131a43c86963132508a88d10994f4448bf29e41cad9531c6a18ae8929222fe5098d1c63444955549c04497650d1f1b25d4b719e90847cb721a1221fc579270d131c49ca30592ac3ecbb0ab276c98a58db43c29655aee928478bca7658c9691f316514999372b653c7d943206ba8a191f2264349392d31a4f55509d93726643cc991315e2fc6896f0b523d2512d2b653c9b92121a33ccd0d15142ed5529640c548d95c41c649c8f8ab1b22ec87a4ace814e4489d19e364334831229289390f2ba58d5712555447ca88fb206244ab8e312629cb195513a6350d12d4f499092a264cc4953b2b619a6d8519764348f8a92068c8909890cf4946c828d250fe144b78ab27e58c8195b2865d84ed250d151496b3a0a899a9293224a9ea0e13f47c9992721e142ae88f9272baa895513653c819072264f4434b898146449cbf3a54704ca4a58c176929d26644a83faba19a87892aaa27a5489d9b21b2a28544bf244176929832ea514c708916626c3d9452842a29299128a5d4a593f23e634509632ac494494c755c495130992769689689d955494d110f17650cafa4213b2d45584f96e4785a8879662fc2fce915643813b2ece966cc691325a264ba92131224abf9571a223ccf42c1c47492727a48458d751a255c4857f0e923c4c886ae243d17))
(k 9 33 0x5a90f25aa395534a7145399d36a6348389ea3e45cbe8aab0a27ab688ba161149b89f15516a51d2d1555acba98227aae90d19546455444c87aae45d710813a45c52f0894e44e48695d5444e4a1097a925f4538cf20e4649c95d2ea3649108f8d93045f9271f640c9b8364c117e5bc4b9330fe13a878c702a36d0b0db224538cf1c614238820e2293a43c50b2a2445a8469716b41b24892715e36c639815f49e8caaa221e4ec5d09d11a97843c2797113e08a6698232ac08cf18e2bc2747107f18213a339b21821c849c4f8ceae81654b09e33cd0922434604449a132a41c578db19e30c2c88d2847145d0868ba1b5510be9123640ac9d2d424e234c119a9ea8e1b213a204b89b53048783898e24e64486860a7628eb8922284304cd0baaa8234c116a704c89a10ba1471b4c290d2842289127a9ca4a30224c6d92f152684495710b88ad98e41c9c84e83d8c331cc11422e256d0d0a126d470a145c671a16c421a2bc67544174e309b42c2fc6c89789b146b390d05f31c524cf171494304fb08c87236d0b02d0be4e4be92628e6195110b1744e4e32442a696828c5fa1638c598c332699874a4e24a8f96b0bf45c4950709114730459a7228ea89060c128e44d3315e49cd88ab2d66043891f21a41c748a12a24e46791710d2fc4e4e327d15)))))))
(br 133
(br 100
(br 146
(br 148
(k 9 27 0x1f47184e9d60a7054991566742ae4b8c31d6418759a2132628aeabea7afa4dca58c6af243d6132a4ac1f59d12b744a18ab94f19a304bc82288250da115d0ea44cad14b26eaa835a8a19a26620a6214f684638b21d65ec608410c716498897a9e44cea85d5a43ac57cc734433551332614a10758db27a18259aba0db285450b8a6252c63d613325486744b2fc17b16635aba4f42e8db0f231d570972942a45c4610f42c25480d0fe1e43e9692046885baa25e8b785a5130eb5642753d18e11eaf895a8a226aa93714a9d8cd23636c5f9761b644c568aea7a52c6695117b2e24bc6d9672be5a4ac8311322f45385ea7a6089d0d127a2389b94b0f2b782b49f1424b86185b2ed1f09b0450ab8ea408715840ea2987113e60840860a263d8204c138c18289a5612e5684ac7d15ad085687114a3c8568a117431a2294518a2bab097e113284d08620bf09e5545286b2b22285d0c21485095d13a1f415ac28bf3043c92f104114ae99515a668a892b16434a5745f85d2fa54447881584a285913e5e85294f19a38c5f8a993a988408bd3525545f871664d9)
(br 196
(k 9 26 0x14f2be2853b17e2cea98a7ad614a8194b0a117e668558c73645745e88114b0ea1362f4a78bf36431d470c74ad610fa33414b5852f5442fc48a864f40749d1511645444e8a719ab893213a6342c8bd13e1f42063484e94247c268bd46ca90771ae558770ab22c7190f13e33c598bf12131c2948794b1425444e9553341d40e84d1e45f43a8b23d89096f17e554a890f4ac28e90b3213a33422c3a8cd2a230ae225622c4e89d99a4083f83d99e2fca90c71562fc6689d30613e508cf1063063f8a90941a46c89d19a1e42c8722c23341295113a53818e6c92d0f2b08a70ea50cda8a927a5f4ba9b12e25444089f2f4142639a25681e4bb05d8f2239130a52a46b83c89d88e484c7041a767589e92e18618663a5e1d62ed430c71ac8d861a960921764e86132635c6789b1662645294b15246c4b9b615f186908a92b20ae8997510636c69ceb1134bc2f49da962a652d1b10f1521d67185d98644c264c75ec5d0a384a1e4458452963ac6b93e1b20f696853a9646c5989113d2f45ec2f51b1d631ca915f2ce31c3b97625a6d896a1e3991e17620c5f83d0a223cb8897b161e45e8d109d2043888b15207e2f4508509b20f64e8ae0ba2c25e84b9424c8ae8bb17a17a548509329585446112d3641746c9422f21f4a927a19a268398771021f49d09953cbe814b0f5613646887d2624f4508a92f43508b17a4b46c8995d427a638ab2764846888f1061525e95a0ba1e42eca90a92f434e4e98e27c3648b09b116a5845aea1165690f07d10622c4d8c313a4c8365a12aa4f4289611161c4a89310991e416d7107b2f4549d623631c4e8bb3342509d12d0c763c992361b24c58b0bb47c1026ca761b252c83099242345750bb18e364bd1d4b7)
(br 184
(k 9 25 0x9b875899b26349ab19a26e2784b8b6674c387f12f2264b4999212a612e6688b55c6844dd2d31c54c9908f15713b5645d8b64bc989370e31a49589b1325143112146c5e84798a5442cc264c714e304318d719e2f48d8ab1a28181d44ec4d2b42b8db18a33cce8a716631a614a90a924416e268570c63345f8990997143a8cf1b64e8bb0992ac8785da360c244c2dc568ea674ab8a90791b6be8cd0bb1741d47118a5a41844e8c5234488d22c24c4288db2a22ee5491b2f457c4dd312fa43cb598528a5648982689613ab49b51436845e84e99a54c6d982a791f0eb18e54af2638751562dd2d05b17931ccd04d23411a549221473ac8b0fe26e4b857d3326e2ac4895d1550a23b98d2a2ea82dd2d1221fc4b8bf19a3484b89ba5ace85685d25e8f8262ca91f51cb59512a636c59a1e46c344558b095f17423c4712e2444691b2ec4c49b94728a54c38d1f304a78898750513144c4a90c536c409191a2304a897a17553c6857d2325a455890a8a544718afa363061453711b54d0369c23c5988d05b97e57c4cc1b10626e3a84e91e174388538bf24420c5b84594e3d85d8962cd3b13b47c2be3053b2663346195a14e314bd0eb17a5dc538b31c61fcc38fb2ae4dc878c72be22c4e8571b65484886295225a2fc9d23e11e3b8fb0a72f4668a20bb29c274ad25e17e48a0613a13a23caa8b34b4b598d0a93140a89da2653c314818621525e899aa24c847847a425bc358d716e55c638992ad7b04e83911413a228d23442c87108f4ec43c5d02a1fc2cc7909d1f4174910e30cd274458b08fe29caa94504d5e4ad0d689d91a2443f871304678aa05f9d623c5988b14e3365d8e31f64dd3b21e5b8484ad21e36c538d10fe2445d8c147c0f2409322062b5510bb15a38c5586723e344264eb0e223c1c4971222a4771331224c44e92108f2ecc51512f49f)
(br 172
(k 9 27 0xa88a70f255c6c8991bd1c4b789109905994b264d908a1c48f80f475284a289d0fa484468552042045f8c508229c5d8913321c49093e021484484a105d20411e8792e11e4859905591e0e840a9e3d82cc5388d18a4bd610e2818c299a0eb4846755157431c6c92d2064ec468bb0a891e5086213a284818cd18a1c49593d29e102a88b202e8c54ecaf89911a4845087d12d274ce91e40c8f83129e5484e84d8eb2fa1a5610ba1c4d923e31c2687d1761b2614be9b12c25081ab3235a2a9020992043e99a06b2855d18a13b5848d15d1042746c8a20ab274409a12ea314678591161764690f07331c274cd23290855ccf0c72429d87113b27a62ceb0fa2648f9525b85097b0478bf27c229190fa08a11a9d8e611ea98399420c61a8be8a211e2044703fba65ec8c8ea4e83a96119a2345f87f11626c4b84693e28471af20a19764649d0bf93a81a9e2062064e9322563acbc8a12d60e65d8a79662fcd6839b2a26c2ec630a157c2fc9f36444c4b819a7618ca388f13e0faa797926e1ac2ed0317e5589da3e30a2744c9ad332684ca8a907523466a7a6083b92d14a25e50855073274ce95118b47c5449f29e40cd1)
(k 9 32 0x52a762760fec2a9643ca38c70ce16c9eac211c1cc509692aa25c2393d5e4574591ac4cdab22609d4ec810509522e825e5484521e6148989a3b8638f22f21882d22dc598a14ec8d8ad5843183102849d52c9e9ad2d660834a261d4eb01d46b0fb2a42f69e98e18a75ac21e453d1328a5e8978a2a762f519046ca90692744ec790a95e40d6c79452aa23cbc9a135a5083cb5618271a9631c4d9134c4cc8ba8bd2aace85e854a9644ccc99d3440eaab94b3324c4a295513e674266ab8758ab2dc8d84721e2be3045092e2c24eccc99d63c284c7275210b49a129e29eae8c52622953b2d654caa9761561365084e9021dc1c69d8632be3e85096614226cbb04e96e2ec5991e0b72749f0a131423c898a12942054f05514a2e89089b16622c3895f1763c865c8c96103a47840982488a58cb9612441acc108f29489881232664bd0d08eb25e908c28e24642c945147664bc83917a569b214b48414b364296c193a9086c89e2aad5856b4215a2e86c8e2b0856a8a6648c969199242c68284ad5e40e365c4d26e13eb58a51a21e4aa84728a1746b0d754c584c540c2a44f46297a3ac3b88b33a2ecdb)))))
(br 141
(br 167
(k 8 25 0xe2aa8948669424bc5fac2364285850ba276ba8d6a82161266aa8693429083495d31e4bc6cb121b24a89d9311222ecbd0934640351ec4a97a574294690931c41ed8f0712ec4e8992523353d07b0bb5550317ed68aab0a1fc338d719e29ccc86caea63c68814b022844a55d3422ac504509d62f4819a51525681021b23090307f1ae2ec4a89d1d5551551a428ac2164a887113b2442e8d12f2103316674c68f663cc0a62464558bd5c42b45f8ab1b61b25983f92629c6286c88b1265b838aba2ae758485570bd40c970d92442b44a93a2825c84850333a364bb0aba425082cca92862ec719031b254c9e8ab05d245890a71764844e9031b238c679290e22fca55145a42acd92c64649897f2824cca986c97a1349d93d0ea40cc1)
(k 9 33 0x18909514224cd89954845286725e08b2b47905092a1e8568bd5d4ce84b8e20e24881c4692fc6d84b87114218e47ca28831162489e12a12a388bf17a284bb13d23e608638504934f4990aaa425d45fade28a2aa909b21b22ec3c92f23e4c4608d740c1ec1a49513222c58c4589092e2ec2f90f24c2fc719b212a4f575071284818c13342545d53d314419632ac4d8a706a0942546d0f218446838c5db125283115a1544c8750a70fc2aa5853d2f2548a298a31a2689e85eb7a9485151f282544948751312f44cae20ad4f57d11f1b65085dade1c61c69da960d169d7507b12131cc68752a22c25da061a74a42551f30440c908693342ac6f4bb3645d08f0b319e29ca18d72b4c089d93227a254b888f1a2674989192f44f44d16e0992dd5506b16e24c7109e97a335750bd13b4f4bb0a52aa575030a197a4f4c11410cf4c44c8b70e350cd90a911e38c5d86933a3648198a141242aa9190978951b2b88aaafa4845f5192ea36d450cf12a5545d8a71a236c9094a2764c5890cd1313647505b89328a30487a769e8ad93b1b2674608bd4a41b22f481a6262b7a28a2946d8951a22aab08c530a26456894a865082dc4d9192624dcc793b334338791ae2ac6787f12236c978adaea2a42cc6d8d72542a44a8db2f43ac624bd5142845549314a4e81c53b12a284bb0b892a284c10b79ae4848c94319e6c8ba856a8a818ba8509c6364c569c73))
(br 151
(br 162
(k 9 35 0x11f07d2f4b4877126244d898902a40c308d90d913a6a44a82ecd91f62a4348770a629c618b31261848d12140d6104a95a2c8568954ec1b260913362094685292842f57d17212a5f42a5291f629cc48c323e98856aea13a4a59d04513a365515f4568512962ec4888fb324c44090325a4ec4a87d97a7440d2988910a22040889d276b88b906091ab08988209b2da86084a17644c908491724a439060933206104d95042f417c8d073284611292c2d88608795d45b5510c7674550276469821743bae2284cc92d1266c4a09510c25f4ab90323e674548e212923e60903262584968609b225a2e9752a2bc8584d925630c5396913aac8b08ad0452b2d09512fa9e844d612946282e93d2c2254b489318615744d5f0d94c47d94b25a4dca185309b4845f4c50c365c4f51f161226304b88a918e4fd7b15f0b331c7584b94a5683ecbb33e4f84d9131f464cb69973165e4a199f0fe31cc78974cc4f4f719727a6a4b88c51764ccd88c14a48f0711515f4ac94338a664ae8a582eab2b0830ae21173ad7507311e2ac4d8813645643145d1e41766c98e2c2254ad13a0aa60830571296574568c55e45e5891523122f496a7a16b584b38d0aba5a4104d92b2316b886ca621135845706ca62be8cea4217e96856a3e0c15f496af20d25453d09d92e9988a2422f4ae8bc9822b45493d4a4b7)
(k 8 27 0xaf889afa27a569b12326746d98b13b4f4568ad364a52f2664485610313355d102244184a916167455d6d15d1510415049899d13e4b8d90f62a4a597a15a4dc5b9612964cc759993164a844cc7156464a59374b4485035d425a14b4b4ceac214aae96b5047595126e40c584d93162c24b5a51424c8bb113047a7a364968ea5e416da11132ac128b4ad640cc108c8548bf23e52a5a344468450a562c5b95d282544be9375642324845f8bd15619c308b736411923c5b9b240c308bd3424844caba2a4584a7982544c6ae202ac972f2ae8cd1262442b8d91411221845298e204b6aea2a85489927425a3a90312e5c85588f0a15f46184c93a2e4a58a192b2ec2647320662c4dd1f0f644c9098a03886d2dc9e98a1d4a89992e26347046293d0da1d4cc8812e25049905098abe838b6225a2643887f1762dc368cd2fa3645d15d1544856d1822b529))
(br 96
(k 9 28 0x3646149593326e1a5431610e444d8912b63c6d850d3b25690825a322c2988af89e27628494af20f62744088f169584aca5a2a6b6846a820908599525091a226a98969b614f4a49591911e258399ee0e454c691213ed570bd9c62524b89d0ad27c6d9191768f85b88f11319a5685988f242b094f26229c75047a5a2686252d2fa2cc47a7a2964b45387f22e26c5d9a111728a6c83ab0a43c3dd291432fad28be92d3125c41a84d1764f4a09b60eaca91f2325e890a060a292e2f4489412c21665d92b06a0f4d912163cbc9192fa5b44ac29e5b5452f24b98523251ca093f26e3dcb493307a3355715740c9e91f5ac614504898bb364988f717a53c356988478e2a281d55f2ce51c878e30e22829d93322e3dd3d0d95641cca7af225a11a2ecbf9530ba6c896af228a4e96912d4f42baa09452f428a4b4da97a754ce9211b228a1ab120cd28653c8993f1360b64e9952f256553615610c497f364468bd11e65471869d954b4a100d42ec8d2a6a292b07a6cad611a8184ed89166484a093132a30ca2a3212e38c27cbb2268f8b4896a2e3ec4d94f0d946438d0f1452844b4bd2d61b29b89f8c34ac0be3ac508bd23c5389f29658c6b89719a8f86185728a1b64b8c713e19a5b8a29428990355c9509d0b888b97614f5851333a55c26d3f2fa464d92ba52cd095931a43caf9b12e2ab81cd572f4bc8ad1021c4675310ad4ed290d915a2f4538a11a45f43196d1764ccb88d906cae2b09312324e8204bd2761c41c98f09d1a4970204ab8e61fc489b250d750bd2aeb58a58b70f65ac9495d50450c9fa3ea290309a1d455)
(br 161
(k 9 26 0x5052b2d255c2eac4a42276898ab989174a58aba66284314d921e4dc484a0a3e3121c4ba8a90ba52c8793717e12a584628f7264718d14b41b26293e12a2a8989612822c2388bf1a238c9b93313145c8f951242b885c52153c27a629212c2ac84c8eb4a451cac8713064cc2e96b22e1a28f9372a22ee9d86c9332424dc8f8eb152a08a10d398e52c5389713e02a3648d1d61c4628d10d92ec2e829a7613a2e4f723e2c23147d8c71a21f42e89967435c6c9422a52904ac75204898bf22e2e426561142544758d128253d8955408d5bcb499f22e55cb38c52262ce5fa765649f88ba6e4cc9885449513a2e45123e2ee484a897511a9e89992b26e52c9e97a276718cea9e1376ad6b07126294a8a2e260458454a7a52c68abe5aca393b0aa3644ba262848782e95f5d4752c251c2a8c5aaa2ea688a11729084849527c5d46897a234485ad05e59936a23c4ea5a6045c46121e2859512145c57cb59174cc52c87aa225a575a126e1554cc25ad391331cc0895ade59c5f86c93e52c255030e348431cb90750d927c8b9372c22e5751553ac31c4f847d5569c758d91541cca95044dc31c618eb1b225ca093326e1265c8e3256d38479ee2cc8b84793e5289595f3422f4a98b92765054f0d5a76758d913a254364a512e909d72d654cd88878a112e40ca59216843648d12b45c4ecd0b2a16f59d3312b0e458496a7a276a89370a147c4ac5097a5e45ca8a0aaa766391f25a24c718b88388a10b71663084992e2e2a2aaa12e2e8b08f213a5145917a6c8969860fe29ca28c329e27c388d11c65285c8a52fc31d3d09d0a50fe274458d09ae6c8b914e2fc718d12a247ca093d1865e54b18d2a6654b68593420c2b897908a4f49f99a604484a94a4ad)
(k 9 32 0x18b11308992e484d9152152bc830a1e634285592a218e114f708d1b2458908ad4a412e308c72825446d16118e9e8228d9252758a78ca9215845481b445012569290451041288d2e24e843d210a92f2584948d9684a88969795c4675cd3163dc355141162aa399b219c9492d0da0c25487917a4f4830ad316668aa9371454b5751210b4a52b88a10d23447d9414cc2e424c6695a19c6896f0a229eae8a08920ce2e87d0e22e29598926e12b5d4b8a5a16f4b4908772044acbd0cd45c8f9594dcae8e329e4ac9e9412a2344289170fa6c43893b23e1b43389714e24cc38c74a431ca10c30cd24c459891ee3ec7193d3164e90f1412527586c897464750969d62e26691912e0e2124758a15741d47b83927e38ca5945504274a90f70f222c8784117a25ca79512423ac4e85128a3453d04ba7a5544f57928a0fa4e8832ea047574c31ae26c31c9089733447cbd2a222675b124a866852c204cd36aaa89d0da0c75558931a2aaca83111f60458461d416149f8299ee43c4b95907a19a312aa9594f4559191553ac3343892a19a55494aa23a8a117a2a4991371412b20e2a292d5c45e93d13729e1049e97d25212ea0ac217a5c87592a1444a4a123e1b2908908eb274c5))))))
(br 94
(br 148
(br 138
(k 9 28 0xd91722087f1123dca88609422ac618eb2b62fc5a4a8a86344498c28308bf26636423d416341f6a094f142ae8d10b0902174c113318e204ad985514a895a28631ab0a622ae2b452c9996e50c3dd5128a5a42e84f9b2929134b4af99108f6249f9452a2604ce95d13e282208a1ad22863c8635435ac2b497a6e2ba515310b76a45ac5ba4a342304b593f2bacd8b085d24c282c48a8a8653ca32ec3049883ca9e56c1891f4bb44c5a4ae8d92be204d5945494618b09266042fe929130f2ab85987d1a226c408a1172518ab8ab9b23aca893f20d7d0a197618e5f94b2628d82a5891126d86a4a79461ee2b4989262a43dcbb19d30428c8309330cad87b97e32650cd919363c5a5531371571cd3312f17d53d134ac2b44bc9308718e25899a362dc44c9786718e25c499d611e2a4638b33dc2a4db08f5442a4584a11b25d853d3319d504a193704b51412d8f17f4b450c5b9f61866398218215a2dc5d2622ae7588f13361453d1b0b7b0aa18c7a4a5a4a887915f2ec1e5810a58fb584d9204d7)
(br 146
(k 9 31 0x508d710643c9e889a8a0998a32f62fc609ab12c638c3584b792b15d54cab93d286133186a58bf19e54c308c716628c9e92b5a45d84fa9a17617e98a8a2aeb88ae931142a8ad60da22443873182364d11610638c22a4194ae9462244cd1b28a2a2b88519a21a2478359821761ee6093eb5b4a03dcd712c8792b18a30c5185199eb587b9762866386095d2a26c83ad4b4c40ae9462cc611822ed6b0e431cbea262d64482ea7a15a4c4bf6842361ae9e8bf15a5bc32ac2754344dead22c2d29a917d4c487875aa231eb88d929a27aa286c97611e30c4c8f20348116c9b4ac35c7527650ca88fb14631ca683a97d2765d9370a1176b484bc9583d0c22563aabab88958a32644ac1d4571d628d3d05d982448998a327c63cad13703a4c44fa1e0da3c8518816a45f81a860931574d910f11f2ecd103d2e23044ac1e8823644082ca7a0694509f06126c2ec8308f2245f88790e35c8d8549d62b4284a58c12ac4f4b30c728c26e5094b21e0a64c45695209b284311cc27c959371ae43cb893213e23c4d8ad36428c75aa211e1565d9a2128348870fa2fc9e9a91325c46b90f314b710f34a075942bf94b0a166cd49710a143d89053976688628bb2243dc60a560fb35caf8be96e3586b89e9ee3040f49593d2f61648795221eb89321761b4959460eb1426b8f72f623e5d8a302943cc087baae2255d36c31c4184d8f62663e91b12b21c4f8eb0a117631d0f0d923c518bf12b3224c83088f224574a90894f4364d1079204a5)
(k 9 27 0x2c21764b54d3622fc478990bb54415aa1a1e2ec6c88923e0460e88f1461ac5ca9a0f72855105d15a418a68621064cb0a1521e5b52ae2ba978759a20a12dc568a327c50c8f8ad6449593104bcd726ca182ea9e1765b8a51122fc1e42e8bf12d6250f1331529581754d36231c468791722fc4492b104b885ac499420ba638a517e14a3c86516e43cb8951172224408d92b42840aa3995a2d2639411722245b4d910217e9885d8db2ae3654d0174eb18e508bf1ee4b50f0b915a10856ae21412b46c8ca30857c16ea184ed514bcbb21e55c8d8eb284209411b20c23282a902248286a9b561a9142a988f36c4085d9125f4204b58db256b488d92b23e50c408aa0a11b650c5d08229c479f61129781291a0fa5b84d92f25698982a285d8c092d284518890626c4c8941079204da8d12623a82ac878bb194174ad04a25e5486da860cab598215ad884516e295451465344c8b90c2644c08a6a82352b08751a29e8508208878d72845189f0a32ec585851b2ae85d362132a1898a7a514c5)))
(br 160
(br 138
(br 151
(k 8 23 0x8181d5471455acce86193305d4f430d8911921c7b9135f45991e47afa4092d18e4642ed3d1862aca295f2ba60826cc11862ec150c1176c38304c75d41d4624bb19e2fc598150a630c4f95a182182c3b522363dd510629222e2af93328c15a30ca88b515235c448b917d51c811761862ec730ae1ae314ab15f5141642398e0ba204490b32668d9d61861243ac0c6a88a92d623cb1b3a4649e98d2044dc9f2642e42cc28cad28e1cd671561122e4750c55f4584570bf31c3acc3a3623c93089232674244f71d64f4d483d9726ac5a82d57d46c3044b9762ce4c89ea5a236a88b0a866d84794718a6749f8c73160fa5d86da62172bf84f8ce0b927da327a2b455cd708f2ce4f5330bb2261724f8992d61a42acd715a23c99b1e15a304b30b0956968b194f32245c479312a24f4c5a861475c43ad434dcb7)
(k 9 33 0x81aced587556b13d266b38d90c322440c9b15627a2498209b59d89035604ce899a2e2ce51c9baae18255d2d16116129eb39bf63cd084cc4cc9b3045f8b90c14b4db1611452bab3985464304638609224dc990db18e498b58a3843a8663c10299a26b38bf27e53c9e85d87511e49919342568b18eb12d52ce19ad32e23c2869893d51c5f89712eeb8e64c45a8a331627ca3a264f4b48b39765ecc7847aa62fd3308109723d171571ae3042624b91e63ca3840b0e54c338b513455c23cab98e5c58116108f55cf715715a55860a8a1434b44c5811f635d6f0c2aae19c7b8c7176624569812ba4f5190bb262182968ad4fc4cc585431ee55d6b16f53c5845996f27e3ac4395715a35c5f8c0a7a9b96e25a31c5689716a1048b89b81cd2d11eb0848a6260b522c64647b94b29e4fca39131b231c5a98913d1ae15707310e4795227ae389bb362624194f091464245a91371d4154b31a92245c58558409f55c7b889584638b32ba5d4ad99d2d653d7f13f624b787ba2e0b25a8998fa60afa14f35c35cc12fe6244a89b9461372ea20ca316eb883657558c4c8ad1752ba2ecb49532c6624bf8c4a2edf85189ea62d496f06b0d730ea785b8baa5853d3d24c4c4be95736c2ec56abe1b69f8b197e8d860c6b8bf46d51))
(br 162
(k 9 28 0x26e1614c4b497d16359caf8b0aae52c8193b2a22d244c6b89153c31a6c96117252c81ada47c59cb096b2d25b4be94f2a2b888989996e35cfb0b72069ba5e152166b09574b48c8549750892dc2ecd90d76244394b13320c5f8b91512445d4a59332b668c8c94f17e568be9714ed1b023d1329e226448558bf2a45c9372064b4a5a5ea381b25bac631cba9472763dc6191f2069584484492e5746d89b2621123482511a1942288d8b725408a5d8c22cc2eca50b718d4bc7b05d88f3649f0a50ca6d44d8832321ec8d85a9125486cc612c64649984131a35cad0ad06c8aa6b8451b65ca9a1f60650654ecb58abafad089d84a46c978a3ace4485598e114598228fb2dc30c5505d16e0d22289515a5ac254971752042ecfb07d31c464b3153574d908da964ac568bb2762a4b38961521944a97d36c25c4b5532ae4bc4f92b2d4c1137392398a22569d88f0625a8c50a91fc2d8da92e1b43d9122b416e24cb517621c478c514a08455b1a0da0889509731a1346917209a4082ec9d93723e5b8b515416e448b92761a44906295223c6189b15a35c3e8670fe1a44a8f70946a40832549b93b2ec5485d98a3acb708a1fc610629571ae899030fe2e435c9726e56ca793116a3dc8cace0b7154ca9ab152114b393b2d2254c111929a2326b9892e22fcc295708158459cfb2b618aa786713e46c46d3715a2542dd1f15b2269d81ccb726e3dc9990328e5ac3f8954acd907303092b2764dcbb07d1045f8d90bb3dcb79191d640c1845a8fe4482ec892de4ec2a8a51ec5c86d544e9)
(br 150
(k 7 16 0x5d92f1221b207528c48aea498608962ea4ac8ba8e0c2d48a914714b4bca196a10256a766d4559471461545486132ad082a51323e2045c8a327e604958609761b23096e0922d4db09f28e4ac5d8ad0ad176c28ba92215a30e5b92f1562e4b78b526251cd929444c2245185b982365850892a45a856a9236d4d0a30b7264559611124ec9796f1522ecc5)
(br 158
(k 9 28 0x6bafa52cc093115f4cc519432a21ae224e918e2d68d96a68cb4860aba2ceb085a89129446c8998a06b28e4cca8aa65a4b08819561aeae8a520c2ba152748896546048f86131a2554d102124609692ec31e5a95723e51caeb122fa58499a56035d2f2bec78ab2a659d952926046293129640cae8caa56b18ad17b0c716a528b701a2ce2b4b0b6a15460c9112b5f41ee4881eeca922be84929a2dc2086112ac68c11025a53b15146c478c71564ec4985d14a20c5196a176408289821842a9892ba1ae4a86094331247c751532368b8a9a2631a5682a98a1d295b0a0a916a31d950b73044088d932624c28ad122368304ae9811132a4314991d240cd711751c2dc6fd4747c266a9ace0e625c49aa20c747cad3463022a4b1a7627625eb1947226604b595313b50d2b0d711f25e68c8b94326e625b725618435c9905591e28ca92ba11e9d94713b2b45746bace48aea18e2042089936a1244ac558b707544c9b89592e2565f91b0ad3ad750ad1b42b54b0a2102548549ae244b9)
(k 9 24 0x993642ec6c8c25442ec811121761a46385d9b246c204c1063226448609b64a85c8a8b1a8c85d4c11126045bcc70c140c30816e568c15d44b91f1635ac4bc3d2326c84a9763a84ecb1a3616e3048f13f2aca7835cab0829785d98e1ae2eca49172da604ba88dafa9b8208548310d235c55b1a1264aa6216e4645d42ecb718216e4a9632764498d14f1061a42e9851760885d9464c481077093464304890891043051314a1a435c5d9020d61264f9463a96a12b2dc518988534d92dc3687f0ea16e3d8a6a765581fcab2a44ad432d655c488628751b29789593214a3196ed084132eba87b352524b593f18a25e0929593233aa6835d1f6144bc4ed2b2441cca68914c447d5731c14a6c98d1521d46554d1224c4b58ad2ae8c85d52f13131c2dc5252f0ea24458ca30ad50cb58db4ac19c6b932146c288baa60ad1d51958445c44c5d91f1448c89915a14a2ac47d472a65bc5484b22e4ec9130a4784647506392aa38731b62acc10beaea1474ac75b2a59c98852a3214a3a8ad29a11954cb72de55cb59850b7304464529662ce51d1711f30aa1a6e2ea12c2498515a18e4394b18a35c35c731b6176748569461d6548c146d5d)))))
(br 184
(br 146
(br 157
(k 6 17 0x1470948913e132628b31761765a84489a1122fca98b312c8d85a9820598c223c7d881584b726216a688408999a24c43dcc12362b4308ea25627c989b50bb3444889915a978608bb16a264e9)
(k 9 29 0x6b8991134c4ab9430615445aad66191ab588923635c5acad25a50cbe93128a1ec878bb1532a2478b0b6a0872d47904caa24c45696125a1e5ad07922a4b49880d28a3ac5d8310992d5a120410e8a88909b2eca188f18668830a06584b791f2ae53c4081526e152a284796a574b4931226b588dafa3524c44f87f1121e4a7a6e5257516a5142b8a29ee1ee1e8afa6628a8989ba5a8a815ad08b51025456b2fc146819511324c4ce8bf2ba47c9694329211e44a5e0e628c6394525a094759031122a4ae97d0812d652459d5f18e46c53d3115f4b428d330eb1e457cbf226574095450ab2d51563c9103097625c2be4dd1516a292a9830aa22929885195346c5454304b22428c7b25a5749115a3a8a89d225e16154c618591a22ec5a88728a5241ac40ad68a86391310330c538bb224748a4b921d24f9821820ea409511462a2a1949081684988408c20ba8992f25aa683987b8e923c58499012235896b598e2acc50608a7102344419126844f86101191e624bb0c30c331c4d8a713e56830c8991223cab14f1765184c8c135c224bf0bf2a62ac30848946515510c58871765183dcc717e898c7a8a25a758518bf1ee64c438d71d69b8559371762b8558a354c25a978bf22661a2a13e2ec11e68c4b14e1dc898bb13e21c6194f28c418ab3145745d88118a74a8e10f16a6083d28a4b4639a10ab0c11348911e28ec084c8f20c73ac448c21825d8609524c44c42aeb0a5e166a29ad0614c15f430a261528c8ab97d5ac205690896742644dcb55445d895b0228e9688996754d1505aaa2748758bb18e628308f710e6896e3420732655128e2ecc48d111e4b498844ac22a41f635d33262344a894707f0b6408a9946146bd8548ae25e7b87bb1228e7586ba36292514bb4541765498a1122a42246b194db))
(br 98
(k 6 19 0xa31529590f0f644c8a854aea1841aa622244c84c8a912651ca2a5a2442cea18b71122648798e10f13e234e91941d2cb91e25ed899d)
(br 138
(k 8 21 0x25a4ac2ce266b095310e685491561b696863d4912d4c4d0abe2625b84cc7dac24dcce96b51c18eb0aba2be4cc3e9853226247d84b51429631e54a626743a9b11126143e8512debe9822ce8c89baa22962963a89325a2ea2095727e28e8c96718e26e40cb49632264fcab91933a59db718b51499898abe33a5149f9b6b094b35216ece95b0b1a62a795f26616e9f8cea322be52dab3622622a45187d27e144c10c10824ccafa0628a31c9595b26e4fc6c947232ae9575f44ac28d37232568b09321a22dc47889232624208ce93257cb58db28aa8a5e166316818a319d58c5f88901513115d4f14b56c175190a320cc095716129eaf8ba99d2ae26260a66081a5e2eaa22642bea295a29636cb38bf326545491032925d4ab95154d1b)
(k 9 27 0x30585153584688568b096e5a49ba7621ec78b0a5e0ea6d947075061344ccb2a968226608bf2065742646131e0ea6da5a344a38c2ad206db0a55d2d5b44b59525e959192fa5acda8e92361b246c25a51cdaaea3a8a916e08a362ec8113e51c51d431494bc54899147236ba84112d28e694c1119664365b511b1344ed7d1d25a9330c113b1822dc3052d2d4264511462a47484d36a87896a260951a2968c21ae36d6153408131a2d52d1d49d99d34243c1825a444aea2d4951955b44991915a5acbe89936a46c91097aba51cb591b31267407d21e5196a4bc36a8f90f1d45d9c918ea68a92da0db574a397d33a2a426975654d08da9d20b74b4749612da46c0faba89712643c968c72c24654d0e96544d8610b71a4584a68690aa46cbe90f2da3a48d15d2445d5473653102644193f08236cb596aa69b13122b4be8e92ea50c89933256654308915441943a4810e910f0878ca2768992b684c117e4483d15a0e9584550959331ee52c4d0f64dc8f88725e0b4558c704d6d4410bb1e4154b0913352704da90f2da6442d45d2442052d05a8cf0ee2345b8ad205c90e914415a488891841632a6269872d62d68798904d53ca1874a9a2fcb084ac4d40cc8b1a4b5310224e92ec5989f0aa26c568569221ec24497102a880e6638a715627c3f88d97615a1e85116a2441850f22423e63cab8912d62d489544225b511e08f112a89d22ae1f657cb4aa297830b1a4c4950234259823dc5d9851344985115631cd48a896a1a45f82e8c22b44a83d1145f4a994b2d64fc53c9b93f2ae52481a3612c3388d8bb4c42ecb71310a24192d0c12622cc4aa3e0ab44c81a8e18e0553a4b726e40d2b04b9821825a8b34ec4ec7d84b26251cb389316eb0826ce90e95355103309b2dc6109528625c3398912647ca885d17e4ac91131182256a893e2ce5aca3849afa47c5b55116e194ad36545))))
(br 166
(br 146
(k 8 24 0x21e224610ae27c5188f3525d9b10720c42883d0a104f9464c84c9ee0ad6844c91255d5107904ada8a88ea097912308d721e3dcc70b0912608a8a6216e3043a97d0fa5ac05da76b0b4a1e43e85d1a49887486129428ad08a24642ba22451092585510b0b4a46c5297d18ec089d945624d906c95a0841c8c111a224529a20bb05d25c20cab0b7264568c71d26d5a5262304ea88d14228cd080d14a1e48109998b1061464fac2704a4852a621763049bb4215a6b90f0613dc2dcd10c151cc08db4b4548a493b2062b4584a9302344449514f416e0b72250f15758c548bb1a21a28c8d096f39253c8c8d12c6bf9c5614a39b32d64b4be868a76312cc868a061a2a48e488f1b25453105b8b1a96c296b31651c6799f13728c9887bafa60c615131374f43649ea921ae8184498e112748db6044644c57d304b5)
(k 9 30 0x9b11b53c6888915a614d93052d21e51cae8eb1ae25a3e8c3137104128792ea03caea3aa62262308ca9d2182b48988409a2a88204e91444b4a11611531b68c9124a8b09851ee1d26c8d22c231a8c9322a436c1528c94645c8798517513e21e47cd906da5ac088caa21066896e32a464409d21025449913121e2ed1b096902132344612b44bc44931284a50b93020692ed3101a4954c4eb119614294c70610a253c545751312dc144e9151614b4852b0210456881364254c11540d72dc35c81364a38144c49b223445c8d90236c89976102e086c9726c457cbe8748c25484c4a90b7365a1079095364204e92b44ec4b8bb3dc544d094b2664ec9694f1ee46d0f097897b120844f8ab2ec3f8a911e2c20921559d20647c4d1023a4a10d910f1ee4bc545630bb2864dd612325286511e1764b8e9152448448a11b24bcc70b085712a5d4890aa55c254398bb3643e8511536245842588a2c27d844a1e1b298982a288194721e28e40ceb276304254bb0d14646645c8aa276295610bb2ea63835d754c42c6638bb1d2c0846c9baea2ea8991721e172c2828c8104ad2869232584a88d10952ec4b8ea26254a7a0a320436531182a486c8236d091e2553d13616ea787504791226ca18a99d225d5105293133a53c255452dc8108195146d8913123e8984f51f2ae204a313113153c44942262a48988674b745d810c9aa22eaa5989226604a38a92065bc6c89f22e4c844a5a32e1769e94913253d2f0c293d26ea886149927e2ed1b20628c969951521a44f92f1d20d2cc9b129262519046d3b62444d8105b976b782dca32765585191b33c438204b72864f4a51814dca389ba5e1768188d9d61466d9a21a11b6c6844cd727658d3d0a4b424486653d112a588797536455c9d92f5f41749f14923eb586d9a225a52d472060811ac46d891b64ccce87f2924b46d50f28a36531304b5))
(br 146
(k 9 34 0x524528eb11ab093b14e1943e8d928a2d4089311150f20142e86d06d26c28c8f0e62ac4194f66c4f5b10ab5bc51cbb0c51827584546d18a134291661865292219b2446096a1b24c45255d1f5a106c91523cb58ea03ea9223cd92562343a8c51474f4d88b2039244b788d2b43645a9a207d28cdb1310c7ac21e4a28592de2d4512dc0a22d5313a41743ad6b16e36c2c8e92de1f420ad20bf982d092b09e43c0c89592e2d4cc84ada1182c891517644c689632242d6298c12a42248a8910c14f4529a52d2574b08d14641a25245127a3a5810a996335643c52d1b2560eaa7847a761f4b79222b46c95d0912564f5471b62dc28c8a9312ba2d4d133a32253c568a927aa286c8b5152c08e962412e23c4d8d12d25248d8e915a2d4448c10845498f2842ac5488d02ca62084b493d0ce23418847922304c0a2a0b71b66645098240cc08492923a8da91525c3042b891224584548ca2622844507b11e2249e8478ae6282254916e604b50329821229891b0921cc558488721222e89896a6c85b82583596e1286094e28e3284518a44c3c8db0fa364448b51441366c8f737a3ac448b508f2449e8492940fe26cd918274812cc12b46914f28e2ae2c64bc2b86b95f5d53d2d6352a983cb7a1ee2c654a8e146a783a9472563ec89176b08c0a322c635c2246d5a46059916713d585891422766053107561451c31c598ce58c5b823c23c911ae21c5989b09a2256130a6b4c118925c51ceb0672ec284790ab8d728e63c958bb0f2b0889142664a945459c3acd71f66c80ea6baea6044b90f26251c5da9211225c548a3193304b18a12625a83a8d91f45247bade2d252489947362624529310a91745688c9123643ca8a0ca5a4958d91471ae25cde8350fa5bcaf9696045090f1766c4449313a481)
(br 138
(k 9 32 0x2ce2e8544b1863982518791d624c3492b58452cdb1475d42a48d96e44d311614fc248256a996b1d646cb755c8b898898a9e3ad9d19d2ec2eca92ce56cd895f16352c144490a346c5a933059a9e46d032040a91222e4a316e9895f2cec48c70214fc262b08db136314998892ce44caf97523c6c8519371ae25c5b8eb55c675a9332312c88a88a8b3a55d1906b9d63125d9332ce56c205472ae6a440d4f23236463ad21022ea8198207b40c1754f11e31c9f8d92be34a5e1534c4999176842c6608629466846393f29631ec484d881982a388daa6232af8a79635ac25e6b8b71564fca59771f6314d09532be45c6897f14651d5715725e54c3058f1611ed33153146146af9312a25a429c6ba5e45c9b8abad63152b0d8a5e1b651caf8c715654c5d9521444bd3716e24cc284ba2e18963d1911b20c63c54cbb2969991e1a21768db020d722e16418889084288a91225ca7a0978a21a46cac20d66096f28e55cc492b57431e98835d572369e93326e53cc29190c7a62a9860a8e2aeb588c93168456cb196729e3ec8cb3a1312b6c4a060694bca105d5a40f623c5d54545)
(k 9 32 0x2c6314baba23a2899a111b1a56128e4ac46d0321e4880d1172362e8b916e364c081a4c5284294d10a512466cc4982674315850c7b12524d095f28e44c9593b3025a82ac8d95317251cb396939240ca5937266654a49611a13153d3020d65083492b2d23145c8a92dd570c4a7a304ad05d90f1ae634569372c253d1b2ae674c88b91b214a89843d3145c5d46090f32a5bcab94f32254c9ba56062c0969292694c288914274817643c512d657d3d1723444ed892260478a29e8b915a1ec58d131a252d2f0ba8a4b422890f15a3acb78b922667468b2a364508a7989256674e88b9142364b0a621894f585544624749173226144985d34a124449693020f2a88b915a344b0ada25625c5d8a917546cd09513021062dca88912261243d88f28e2b4a5868a3640c5d94a30225c35d171573acb588f09746c5d4ad11713ca388d8c152c46d030b52ec750b543c305852041a49ea3214f0d746c999b229e8b98516b4dc9d898a8e23635c99a3243c958b915214925e44ce888b90316b0f28d9134c49d89da325444d0c1124204b93421826249893b22e6c898b22c684d83f8a72666245a96b1525d4899470974ac2345a8a92c697846b2213346d3111b152369822663c84514a14a1e4af8213524644c4528819672a4810a55a49b957276524e90515444bcb94f429225ec4b1a31a248c69d21822a81110245c3b94205aa364ec6189f28e5d48992f3044652b0b52dc2082e8a21027491212b4f4409192664dc3051b16e33c498a50bb544c88d911256846d3105d684c50b50b50c16249d85118e1665590311b2a45c8988f624d3d04d0aa1c9690b5544304d92321b2ce88d94a093524a895a14a448c524545)))))))
(br 148
(br 91
(br 108
(k 9 31 0x12d04693e2ec8d9131668a8c7a8a3342a8510c503498a3c8bf1ae25e5d8988a60a54c48b01cc8d25e714ca89b1ee2fc715c4295592822b2608614991821a43d9310e2534be8898fa2089899a18a28822d2b29a13c5089594a1611d4a685114aab8d291a15725662d61184b8855c7518a2955515518aa083a07d2940c46951413e4b8c74555d0b913a5a45f8110ba1ae5092d09d182684c58571422a94111a184668ac94a2fa4bc1e89725643c968a54cc38972684a68bf24a5641a48335a234b881e8cd2642645d05192b4545d90f29a22cd698229a35c5f81d35a09ac28712740f42e942b0829a8a35a0a32eca125a27cd49552e235c608a88ba18e718bf0092e4a08cd1f4810598c2142478930d7274a29ad10e2044587d1330fa2086b8ad14c35c830aa902644ca92d33415aaaae22e47184698a2fc5902c23a9592361f4a6a666bcc38bf0611760aa469060a611ab098a226a0aaa1740e25348d1022b5451555f4554608ad574235a1155256534c397d21e25e4d92d15a6846294a908ce82348328c338a125e08361cbb15743c4ccc71565c42ecad0ad0e264c499130822e4929160bb1163a81d5612d253481304d1)
(br 143
(k 8 26 0x50c4b92f1465ecc89672b23ec9b8992962e28789793e1325289ea5627e4f52d2a20c535c879812a2284a099114a27d570b4981172564c50f2544408609326682250f3161042998d1ae2844ca9a18e3355509928a0ea6384c94a568294751822b4419c60ea33a529a228a18e718a3132548b48305692ae5750f2364bca1945060a1e2eda110f2ce25c3d866b02a58a9b2213256852aa229a988688ad15215a13a87a6e112c89312a2b882053d0da6b8e31510ad345550ad0ad43c548c728525)
(k 9 26 0x4ba6661c9f9431f62ac9b836cbb5644951311b4545689298e286a58638bb3dc35c6d0a7a9a90855946041234568812a44cc36d432422ac9893f4ac20c2a49715518e3a87113a2aa5c84ca7a4844555d0b91546b8ab21e0baa288783999a2e4c5090aaaa685c9a225614e1d42a4a293a6b895902152518a2a42152688234c13dc4accf11525c23c4488312e11a1498a0b7aba43cc12640e66088a8971d4628812aa1e45493e2fa12b50d552a64fca694531ca10c70a13dc43ccd12b21e5c4972421426884c9165684793312b25cbf90f2955706894a2aa2a4678bf15519a8d8d22c22984c8d118e2a45b09914e1343395917e3ac7b8a95c44ac574a115517e758b92426284f51b2fe34450cc761455849a5e1d62249790f0b64cc5497612b2aeae982063d55166ab85d25e5f44499a3ac549851824f8b39412264bc9e8a1a422565c97117130a52cc121e0c14f4719710e28da8a14355c8d863b0a22ca58d11062865d83499a2fc21e3a9262a4ad075b1a3dcab8aaa6e2a638d2b137266978ab92b2ac306ae9575bc2567b9f618a2aa508bf5142ed1b15531a21c8d93d2ae264958bf1553ad6905b1a2668be9371ee1ee4b9a909727c5f8959f638cc116f18e3ad7f0eb0e62046893d2aa4bc22ccd19d3dc8d84f12e2aca2a9692a760ad1524557f1d64f49b8a30a50a52a42a8eb14631d550485555346895d1525d819aab8fb2950f15728215a2e8bb21e534530992055531a27c878a1b0e0c45352132a14444981181614184a5113286534a10c7504284bb1d41645492135c534ab032a668419463ac9f87d4542a9432423455730ab889b8a51ae3ec52d4327a97824d210349123885d942628629210a2274368d135a2a42e84f9321345648121e1329e94d3041362b4bb21e2fca08892e23146b8c15152d)))
(br 109
(k 8 26 0x19a15529ca11ae1424bc4f85b10e4943d952236284519661526788b9a211b19aab8a310e5c8509ee08aaaaa18cd19e5148984c9ae968bf0958f712d35c8794512530c5145d1a2614a117e21cb888122a608a192d126a190f2f65bd610a354ca8896aba182d58d111218a9e97f2625aca68a529e2ba8d95525623692897b1e5d8494a71664ac668929430a72eca308751459d1b11b33c19a5190f2e23ac928bb262284c507590f314570872e419c344870d265c7193d12d28a2cc5da1e2ae9598218205d305450af8c34f52509311238875a5e1766683daaa4acd70c1040982a295545d1f)
(k 9 25 0x4e47c2846b9710a127447c639329297d0a14ec2646914b27a1343090f17e664908bb19a5292d03348129612d2515947c2052d1720e2284c51575ac4ed7d0a151428c4c94a18e6ba5e0aa95750c44caaa6622d5f0b627c758fb17e20c879262763422948998e0fc3f8a7079102238b784091331d1f22e10231c454734b44549d04ed252ec3f8a727a27697afa1045148711324c5f8498992d60bb294a11124ecd089da4a2fc24ca72fa668968a524a4ec9f2b4564958bb2765f4ab89d82791f204a592b4943444099a176ae840a5a11a15727d25284096ae8bb5ac5645da2a6089795729a5fc28cc705d1150c74acce8979766084cb0a5fca689b85d8d24ac6c851136264c09510e2285255642ecad0bb46c1694dd2d1f62b6a293117147c5658527a1322b52b12b0755c4ab8ad4944ac56afe1765fd7d056a4a47c4b8d927a5fc30c6397624a9589ea5a1d53b09298e2cc5c8831172ec5492d28a2b4a114509f1eec692d53430460cbb46c810b795a2968d89905d454969ae1761d425c9f07e2fa494478a5a5e26eab8ba2b2c28d72366284ec9eb261574bc75a2626ca88569a2256b098506c95aa295336620c5f91b16638c9305452b17e47c5da4a09317e958d91952b52f10631a20d1b17f1a22fc548f615a15a6ca8a0a32b44e8a91069688f294ab1710c6a5a56c8f97d30263c9d93d14555cad12f584534614bb66c634a34cc9787127e4c4a78a114e4ecda93d0ae55cc5851b4abf82ccbb2fe8d86393d2642ed59113132958978978a315a6c98125a8a85094520c11e4085d176102174ad1864b44c9ae25e35c418a331446c2ec4ba7631c3ec9b9511068f94b0a91426b863c5299aab85f8a517619a5693e18a2ae5092f27a958998bb0ad2cc5f9ee29647c998a513e51815a3094a0941c95108227c4e97d2b2144388598bb2042945d15d2fc0f640b5a2b2cc84aca1164295310bb344d9494cf)))
(br 160
(br 82
(br 91
(k 9 21 0x46447d2f13d614da95517e61c1844ac419526145d89f15a9986712a1645a88f1d647c8907210612411e54a66268c28ab12e634269373a42d4678419564088d8a9a6655c478c72422055504c8e23a8d254422c5a8ab2ba38c338184990e6132bf96331c464eb0832a447ccf13e25e958bf13713f47c5497608b2b45d92b29a51c9885fb1a6552d17f29e5bc639992563a5211dc31c5d91f15653c9b85da5621c2564499e5540c2549516345f833ca925d4511f28a23c458458cd04223e518610b21748902299a19c9909a25cc507715a152518c398e25cb90992244c94512e5857503a264b083112456aba15a2de28b3246c1d24198726e25c6798d2c22b54d095abaaa8aa99115a3a48cb0219ea58ae99a2aa5c8348590444bc30ada9452ae4bc8c8b50c2174248a24cc968b92361084ccbb2aa266a28e0ac62aa89844a8634ea38a2a5630a2264ad614b45549909794d5d48d2042ec50c810bb1cc519552364cc2acb919a3126384ac750ab2b45189f28e2d441aea1d262a4216a1d25d43108a7048c9ad1431848d8e329e2e42e9614c4d9)
(k 9 23 0x12f2ae9baba5bca685725a1311a44ec4c8912542ed4d0693ecc706392aaa81325195723e24c8baba5bce925e9b8ad18e52c4186117e24c9d92d3ac45c9588f2764b4c50254bb4dc969472ae23c8b8c75142447594326655caa85da8a0a21120c24c849574c70e95bc590c720652c759812de23c9b91922ecc8239c609a5c8b50e925e3acae85c9761a4b788308f5140c6639470ea45cad19a9089e92b10627c3a55522e0e65352d1162ec31d451473ac0c24491a2444b54308f1223484c93d0d25a90228c638551b213b44d2f11b15c31cfb10645cbb18d6f44c84dc5fb0a30c5fc9e98e58cad0bb2d447c758e31662d4618c526220c9b90331aba8818ae93b27e364569034bc5a97d30a9588f8c391f26e4ece9256a284b891206478c28b91d62a45a8c5122ab8514bb1c61034bcb793122e61862a7a5841d5570a318e1844589122e568bf51c30a8f91310640c5a8bf1523149893d1172ec959474b4ab0691463345c9171b215215a28cbf8b35748f9030c726ea68af9610ae4ecc59762622b5454bc5bc4652f55c27a55d6328a534c68cd1b224247cbb46c4f44188f09e5143388b12e2fe5d8a325615a2eca2840b1a4ac2ed31364e90c71614bc9e9671ee45c9892b4b4cf0cf18633433ca325628e968a18972ec718aba362fcdb))
(br 64
(br 109
(k 7 25 0x650bb174b8ac2968e325e25e499194545c89796a1490bb4b5150c24fca792b2324858512d1dc5248d112544be8548bb1572e4609491c65f4959850932d53d0b55b42d497a9a16eaa81a54918228c668771754bd1b0c129e2fcb6931232554a889516a1525b92b514524e918d2564fca896d27a264518a294b1863044c96a11b28a5a99e23666860a5a1524785a9c614d514b913d2e2d68a298d2344fc2d51b5551f)
(br 103
(k 8 23 0x15a28a8d9032da5244889935a3642dc5d99a16a4389f6141a84d08f1d43356b1ee1f54d09d85d8e6a692b26247cb58bf2065b4d5b6a26e364a308d88f1461f8ca1d50d2a68b21672dd2d2b229a514518d911f40c4c85aa5a524668a94bc468acac20cd35c288bf03f055a362dcb516f2b54d13d08f35ca904d95a9681f92216a0aa9793e25ed58b693131a44c9796315a13c5f9615142b48d1494ad7513d0b725e6c8ad0220a4c0856a5a6b44bc590e20b9365190d91a40d57d18d1665c46b98b16153d0329225e98a2a23e364e9)
(br 97
(k 8 23 0x17412a3b85a946a68a68ca2ec488a6972062748b8822234be8304bb0ee2d45c96b2ae13c3985aa0631c2256f1223a5450a288f16e2640a8a3254610389322e55514d1322e4458911461722a8692de6045a8eb2924b46088d6342d416a818ad5d42548d1031cc2b8eb1c624c2a94316e2062dd810c216a2acb08c12ec554cd1d29e8638aa897a065a88d1753043509109f1366095506a268a69494f4c1356ba9590ce4ad030e615a2685c4a3aea2449594629a4f52d0a6982b7848873254146a596e0895358112d226b082d96f23e5b44aa8614331c610ad2065bc4a84d122aa85a9432ec4f44f4312621349f8b317640c5a8b0a5a544cd1d41594655727a44c598968bb0b723c8b9820fb584931032344f4d708d182ad88b92f2be1dc5a89331e28d310995541dd810e3262a4838d4950d15)
(k 9 27 0x56812ac293f08a6693218724c4196a1344b44fd2b3047489d9720ea4ad1f0baa7aa384b54b19a2d47588f30225c718891d212e4a93e0954b4bf08da3e6b866825ea58cd5342a84527cce96114f33ab18b0a566047494711a6c86c8ad0cd12125645c3b91f09928c7511a1147d86d2e43649717e3a4348950992d5550484668951aea685d2d42285a8ea4c4b087105b304aa85711f3a42d4aa95a234bb08719a1a41c87d2a43041725c44504ba325a9b2136748154972242d4870d92cc224a90bf544174610c72b42d4638c12554508f1570cd1cc1f8d744c5f8bb1133042d8690751326c81b23a8bb60d4312d15a4385c55727abe86ca2e2c22e54f0d72e22d45d8bf1f645d550584753651915529e464b885f8d74f58103baae8d86c93f1d64cca18ad0d962c304bb36622e349450d96046ba6e2e246860a628a8c129e5d8b31c62dc638a91464ac568638c21b222899145176c282e4c13024ac518991522b58d26228a6b9512924f423c2e4d90bb2365b85998e2de1166b95a176518e313d13d5f422856a9a27cc106c9761b297aa25a86c8991722b49586b18e2cc9893d1aeb083f9031710911c6ba9850c22b48f0ee1b25b89711331c23d1b11b4fc365810931b26b8a697625475044a8a1768d97e11e2fc568969762ae3e91b0c72cc2cd3d0c13ec9885190635c46c4b4751c6a4a2a083112608a90922b43088d2922649e8553a4ab))))
(br 76
(k 9 27 0x16a27a555032de146ae8a191a25e7589b9a918a2aaeaa2a16a1663aab209624c1247333424ce3163161172a3828cb918e2587f1163347193b0d2608fb28663881a6e4ecb596f1151ac2b8610e624c4f96d29638c6295519a26e5f8b79d22e80faa388f4543053d1f62cc4f51f06c85d4bcb509f25427cc512f4ac1d5850978bab68478c330a2fc3e89798a2cd5d11510351c830eb1861844a9d22ba6b86284ed1331c418bf22a38c9303a98e22c4b8d92b4ab0c516a4549b8e304f93d2ba4dd2f38a2c68a985564418d712f2b4cf0ad15635c4a9551068d812a56986334554668ba0e4548d919e1727491b25e3044fa9a0da2542d88906bc5692a9e8512de6386688a27acc866b421161266395218e18e4a9461aeda95112b1567b8eb08f86b8c75d47594d27eae9b22260b22551f0fa1b22d82c8952242291b0d24fcc117123e35e4a88f93d11f0841a57108da96b583b91e2e25444aaaa296ce825d4d30a1dc3107727646c958bf5bdb507314d1dc1444f19a25c548955d4236aab3208230e6392612a1a4368752aa114490cd0a24f52d0693045c4d92d416423c468da5c896846c9799a3ac9eac21645c58112d2ea255b513d12ecc89f98225a6654b12b12e4fc9b89fa5e3ac28d1b1b513e2544b9d11824bc8d8d719a8faba2e4c513f1560b61dc27cad4b42b49313f4dc4b8229b207730245ca98bf4cc5caaa0fb4cc308f728625c5191a13355c8c8f711e4181a5430d94dd1b09f28e60a2a5b83b91b091554b188da6625ec5862ac226647862a5a0ee8a85b0b911e49895097ac2a382dd1b1464183b8b91134b49f13d2265548c9810a347c47d1b54c2929691b15547d6f12d2929589591b38cdb)
(k 9 32 0xba13751c4bc5d137584c109f069305151ae1828d8a39360bf51cad0c10ea46d0314518e2cc9e8a308b2ec6b9520a951c9512f2e42a54d08a9722a428cc52362fc63871136499610521c413c8909f47c638b33041c41d0710925d844a7a1b427c5d8b20c509e608492422cc2ec8f8e31124f8971a447c46cd91843043888a1dc4841c48924c1d44ed452e40aab895d17631d4d0610825680a2609b250c365ab27a1845986d1728a83088f86117e4f4452a41842ed1f1120d2568bf13611e6b92a12b1ae3657533a2ec5483098ac096e1572fe40c979822a424d1b2440832ac4f98a2fc598d73a424c8994f2624bc4ed2b242276548c113b4f48b8b929a1b2248aea3e668a2895302524ab97511614525e1748931c2e4710d215d2548a859d032c22ed470c722ab588aa921a42ec8fa8a5341ccb730438c3a8671452b491091314314e904994638c398608e327ccd30c17235c3b8ad1753648a9311525b9490613a48199e1b20412dcb90ba1ae2b4950d93a4364f70b74542dc51097314454758d927c2e4bb0c522a1882dcb91c41a4908c70c226c8d81d0ea3648a83112a2ae5491f1c640ccd07118a5189155417647ca90b0a2a6089b0c13ac5183488b9763acc514d60424ce90b39764a8608a33dc47ccd0ee0ee38c52ca91d2604c38fb22a2e45f8972dcdb))))
(br 166
(br 82
(br 109
(k 7 22 0x18154c22c891dc54ca112538c3394512e1ec4781fcd13ac598b91ee2a46049699e142a182dc97a5a5d82652f24c0ee5d868aaa8d82eca13a41dc27c879d254c7191b15216e4bccd02394646cd10e919c5bca28e31f6224878b31ec8b86690e0eb2e48f07f2a250c9f92d152284990bb33d1f)
(br 103
(k 8 25 0x1d21211b210e6388f1cc8d839a0618e3f86ca2e0e4ad0ca1864e84f0870d12b4a311622e4b818e598a320652cad28a46c5b88311625c670d91a25a8a912e4cc7196e1fc5593f1522e4618c70cd2b46054f13b56c4b51706696e1b274a6215661c7487f2b653c8b93f2664c8968c744c3649994610631d030ab11326c364a34bc47d1b06896a31c20cb719c103494830ce47c908b91529eac609b4bc22c3e96e1948d84f912242568b90b709e57cd7942206388328ad47c36457c9fa3e7481b225c2f9062842796e194818b31524dcc992f2369d8184a11d236424890a9e0d2c08170565ac3393d0ca45c8d90315cbb)
(k 9 27 0x2421472b56357d1f1369098e0f6b09512620ba508568e2316548b90a33ac1d428cba9d66885da360f64185d8a33a400b2ecd925c15a6c8610564943284f08e1ac3e8a12366347481ccc71d4870749762b84c43a9b231cb50d138c6046883389f12118131c890c72ac4cd0f0732b42247d97616a1f6448bb20c7707d976112288998e220c988d22762ec9b9d21a25e5511811a211215631d7915a2ec4e9a10cd544748988d10c71a2668e9204770c71a59d0891a227c878971d2106669590d119a2b8638d227425ce31768f8638b78ee6044b8a913e5c86390f1f62ae4d91715621c55c9711b20ca88b90f63a4a102e54b19a4f95507a26ec587192e1a46385195519c5584595a1365d90f0968461831453123e6bc345570f61162ad3b18750c484668d2242a289889d8e6334335533a44b4e320c604348b1a8a296909171a228c97a666c96e18e12a9986713e2a46882ba8643c3188312640c18e5b9c6194748a32be4781b2668274cd156968a1584a891f16a0ee31c2c91b15247caa9463ac31ce312640c0d2398631462d47590323e24c334d922e54471b022e49911f05585615c23cb9266102879193642dc2b4c72845484bcd927a28c549512642048316a24c818bb2cc142264230c74ec41809e20cbb284519191722c2358e32dc13d3d13a04f2dc5189a1cc2e42644f47c18ec18fe0a12ec9f0ad18e274d10b50ee0ee9d87f23e4bc8f12f24c2b4558bb13e23ca3a062242b44c9610d16d43448193a2069e840b420bb40d511c12e420468b32146988ca2a24dc2b51f0ad4b4495a127e4cc8b95d0812ea40d8128a2065a89e9674846046908920c12aa893725a45cae9320d28782d5250ad31c6693322e484a118125a494205215555705b92133a2063389b17260420d1f2ec4c9171031fc5588f2ae1163583390315a4844c96128c112909512d42e43984191e334933a4c3)))
(br 76
(br 146
(k 8 24 0x14713e3425681c4ad09e90212c555030d25a9610813046352d0418b64e82053d13aa4856aba0ce7498613e23c3903b9032044b8a919a544d705a8ea3046688928451c610c71ae6c83e8e31461945491b09f04f2d440cc31ae0b5084cd2041422aea896a3dcb08a925a3345d0b30e425a7b9632d6898b79892e2638284ad184cf0a109d30c3e8ad5442cc6c93a4ec7b8c30ea2847919e0a11e4c715638c13a544204cd1523c84610225a3c8722e2cc8508c21b26083c9711162ba6184599e0b25085b18e25c284ad0eb1844f4a90cf1ae3049d1710972845489d27a304718ad6648f12d1d638c63a2608118e4e85699a38c6caaa081364609d534a1b22e81c93a23431cb7a7625c60ccd18325a548478cd11a51c9dabab096e0775845086109b3343886191254425ab0b0225ac5850a8e50c2dd3d33a16946cb395d1d630c4f97114262ca392f25a8f81f87738cdb)
(k 9 31 0x30a569472669e87d13a674c69c50cf1948791b1d223e1dc5597b6d44986789d19a59c89a7651c9f92f0a28c9990f633a328db033cb51b64fc328c712a8c85104fb6613a8c9591b644b0a16a7496d5c41034bc7d95f27a43c8d96a2a5491810979815c45251b2d44ab4a0a234ac092d31a15a5c8391d60924e8cd2062a4da85b6840e62ac3289d6d44132a10635c2ac9f0d71b651c558f729e27c8b88fa5a156c286da364dc99855a761f831c750952924f8a916c25416c7527a664b70c30892dc693042920d46394715a4fc3196b19a6d4ce96d0a21157130246c46c5b96a3a4879b20c34f422ccf09e2e4c996f08c88130c9990f23625e6b85a8821862888fb023b89e9462324985b1573dcae82e42893b12ac285ca3251c4f8c333a6683aa0636551018e3a8d9204549a12325457521e308c68d93026d47491b16e2aca88612265080532dc4e99a6d4c68d70771171d4c32921728d8a92064084d9b21b6508e912aaa889830c1196e35cd287b18256418e5b85ba6e3a4978ad4ec95155284328d923636c818ab19e52561))
(k 9 25 0x13d0ad0b315a27a6886246c47cdb2e24a8954f4a593732a5842895934a5b80e4c10ea40d311d2062062ba95223e4f44d0ad1a46859d3022e44e80c12dc5c56b09712caf89321e2ec754c4d914205b98631d211b225c2626c89f0aa4fca18a13344c4950b74f435cb31571426d843d212e45e4a90a127a7485b8b32262844b8b915256d3b0d927a5690355412e1b23998231c4847b95f2ec154930552ea57cc30612a430c5d8a918246c952660a10e6608418973643c89d0c230c364608f72ec274351a12e44c57502b9c65489d8890c71849515a262208b8a665b88d86195a81820c890ad9569d89320632861875a3e4c4db514554554ad0c128c548e95241135e45c85ec99b4250845d6d48465c5ba620ce2a5032b211e224655149e9491463a4cf0549021471761024187d0ea6095611e6b81ccbb0ce6887714214663890a360f6458758cf3a411e1029e8611a2549570f2154d08890e23a45d0c68ba6844095a16f2eccd0960314f47184113621c3b8609a21e4204ad13d3a45ec7511209ea387499a19a2e9862ae2ec3ac4dcbb18e43d3315762c0c22bb421764184e8e23dc204a312e33421e2a8cd2240ae6b8c313b334518973a42a41ee20d4f0754f44cc891c63453b3166083e83b94520c8b08d8508ea2696b2aa1e44e9810c20a12eccf15a35c4ec4499a2e2688c59c62083988921e1dc718ad07313e5d8d110f31d1f2dc1765b8d70a11f46186507513ca588f9d63343ac50aae27a598609362a674843867346554449463dc4b86085999e5486185496e3045136d25)))
(br 76
(br 146
(k 9 29 0x224898d24ec50871b0629c2796b09991e8789da566088f9021c41c6478b618e8a82d8a111a4f48cb0225643c7715d2562c26053b36425a108b52265f85f8ca9b21a4b88f20fb4ec5f94a1714b46c93b12d5843b8b8b02284c50832a60be4d8a3059294cd0a517e47d510408ea2c22261f4284a54ac4d94923e638609c612b44c831133ac4f8b30eb16640c638e326e5f845aa20fa2fc5992203930428d470b32fcb192b18c3ac3dd4713e479560bf40cb194b3065bc4f88f22620d5f09daae38c3f94f2fe2a69592f2061666c8c0a5a18ab489e92f28c4f5510f70a35c5371032c65a45fce32a65449ba962d28986295311e3ec4ad370c55bc59a662661cc5190312b1f4899671664b44789da3e364c70ab14620c478b3284cf05a97e2766289b0a3a5a8a8e323e36555161013c8f27a64c81847902b088702a608aa89121e638a48519024e84546398228c458bf0e22749e88a2c262ca50cc98e1ccb509598eae85598a07218e8a89d334a888984f10e4cc6684596152c5f8aa9d628e3f896a1e47ca8ade19e2ae238239975c41dd512862069d9990691332dd550753ac33547051a06a58b89512ba878b895547d37171157574a489e98216c6689d98e0ee4092b22a719860c155c40816cc14b4528cf02a4c101e9824786d0ea3488114a1d63b83b99a555610c5284ce8628a113ac08a49c629643d1f153544db)
(k 9 31 0x12b27a186133454a59132761221d4d69674b4c10a49826298513d25a6d8cf14ab0861a3e18627a61cce92d041a5a4cd6132227ac294b12d47c2049f191574b75849e91f32e62c518910fe29c7595d16631ca489e88a9752be53ca587f44cab28e4642aca39863164f89e9c625ab788c8afa7a4ec8b93322a478638b75acc155c55c968ab995232615612d69b8464a396ea88478ba88988a87d95644c6d88996e22a62ac2226ca9822ea4dc71095aaec883c96a96985095a2a8c8ba91933c464ce96d5743056b28654571060854ac22567da7a27c59c9d8a533a5b4a3a320ee28e96b16256a4860aba25a575370b08ea2d48c89d0b0a5a304818d93328a85b89131c644b696129e6548a98a6d495ae225a5088a93d5452f17116f28636cb0b2a69455d4926616a8b8aba325ad0f0d923e36ca4aaa115464529032da18133459a7a12a454664b530c4f5550916746d82ad1552427a36ca9922628a88911020d2528a333c2dcd91492aa5085b93d13e43c4a97147ce9))
(br 116
(k 7 20 0x1421644e90331aae8bf544628669b21226d9b10508a35746c933604284cf0618bb29e2fc9b981574559b10c4634322ae922cc8618c5232684ba8a319a4a8ce9520b798f256ce855b1657c6785dafa17ecc95330a51448a4a4086da1e45c26e43c5a8a94944957d25e2a28f99928a9e8818d927aaa86c8a904ad452ec9e8eb21e28c548cd22e28aab90224d61)
(k 9 26 0x3b8c314740c9096a1a230c9ba5a25c348931b258438cc51b624a36ceb2ba16aaa8b316325e28e9b89318a3645489731c47c818d922e4dd4319543d6321e4aca38e32a66541762ad611dcae84bccf156334d112d6442ad9d0ab5440b22a4a7b8a5ad8112b26e51c5d8c533a4cc315611a26c88c8ababe4984b52525653c4a897a326d8929b31c6664bf85da7a6344394b28e4b4a9a061c654c9b8c5242634af90f2568f8438afa3ea1855c771b2254ad8c715624a8f98d206c18494c3554a30b525e314344c730a3dc3f8d912e25e4dcb089715626c6c99e36c7194215d4948c88130a484628971d658436ca915619e6c8afb1a1c6aa861a1e45c59887a86a28344ab2063644788fa865145089f0ab21c2855521e60c8b93b1ec2269692b0c54f48c94719d25a6c838a96afe634be9850b0a56a284ad4551ca889599e2ba9b94f096a5659c8c8559b2344a7b120ba3a84b53714b5fca38a5a8a53ca8aea28e2d2959192a26c53d55c36c68868a5a8784f495aae20cb189726e43c5d8c547c2ba43d57145284c18872c2b586145fa8a6c49e82eca15846889b9b262c4f4db2665d43aa8622e27ea298726eaa843d831a2554998419334ec3e89d18a1563444b58718a6c82248347c0893652121e6454509d8891366c9811c66443a8f2157276c08794644ac3453b10ece8174890f238823c55a762ec3a8c51a44cc5f8c713b3444395213b2043444ec814b4d08c513b1026c841a3e1a44d0871564cc909451862ec8faa207530c2ed451213144789713b31c4d89d9a22aca103bb06276b188b10647c4cd5713b1b263c8f9570e42ac9995322628c71a56176548a7187344cf494b7))))))))
(br 139
(br 100
(br 98
(k 9 27 0x2ea548bd4f48689ea9625ed094729e5b4a19852aa1220a95f49917a9c95d0c2b086042cc5fa721525e93213296846caa8ab0b63acc08692a53d0912e42a86d0994343ac26475a3627c9713d2ec184d95041329c9421c6ca87187590d2721c51c4979a52a42489d2652902b9132a41dca794317e4ac619334bc2e896a1a38c4e8bb2aab881f47701d4f54512f48430c3b89c9c69889c95e11b1724b84695e2f41727590d13e20ca58b31860ac9c9a130a0f5410a208f3ac610eb5c4364ab07111a5c44c8fa2263ac2ea421d64a86188f1565082e43647d25c4386923630c9c9c60ab38c7592f1b227296845a1a2f45791b0612e24847d0e321a3b8bd9394f4bb05da6217c43877132564a58a107a2c23093a5b838ca1057539284bb17a2862426195e13b57457899684b6815e388bb132174348bd5853d05d9861865794b4b411e1c55944c3082ec7594f0fe52c4b8995849109f1210865d8911595d44c9b223614250d2926625cb690d12f2645f85093a14e6c815638b4e2fa9ca7a1562fcaf04693d584489b12ea57c9db2a34e909262c64cc759210da52c8d9730fe2f4ab94f16e5d41a85d0bb5542724795e11e6c8574a52ae52c679d30ce2e455a7a25a12a9988d0da55c8d8bf16e52d0d0ab26415e5d8db17e2ac54d130bb4b4a950507)
(br 82
(k 9 26 0x46c3dcb32266788725220c2649b21e2767187ba3e5488b07f236264d90b32345c88d8a11062e47b8ab2aa3ac4d92e236a186c91b29c2cc43c4b8a146c459210ba44ccd09127c5f875986099364af0d91161cc2e8cd1612848c87912a0c44645092f2c24dc2288b1721613651b4845041d4590f227c189196542bc8d8e227a284618e317abe8a715725e7b8998d914e5147b8a1172a18ae86355519a26c5593d4845e87112113ec292f4a40d946c3b91f1864bc6115e4b41854d1214641c4cd0710c57105395e6895a2ec344ab92b12217e3451b274176948868aca7a2f4c29b514e5f46045e9332e65bc8da522aaabac22521a4468c321a52c9695e25aba8d0a3214e908aa9210b24649d95930a4e89499a252584909b20eb484ba8ab1c61c4c295a12e1d61d4bb11e2b40fe5d95e10d184e30eb2662f5750314842b49087a1761fc57892176678309b2a0854814976284d085d14e282758d91552643089d0bb434911190ee4dc96b1a37a276d3a7a2541143107a1545ea82284585290478c2d084a98629c29c4795e13e2884ba4233a4e823d4115e2f46352d0ba6845d46113a284910a13341745d9b20ba254d88cd2b595023cab534578489861745f8a72325d4678ad34507)
(br 74
(br 108
(k 8 26 0x8b2cc27ce30ad3ac176998339d64ac3ad2f2d61024887d09744c514bf08f55c1f54d0228916149b96b2ae5342f87e1d60ea5989117e0fcab9c60ae4185f90e1d62ec8b0339d65acd73046147192630a44cab1451335c4669272de604d68538ab2bec4859a9a4351b0ab1334b45055d26427c4987f10e20c2b8608ad09f2649e9d6166718a1a560c12cca10d622c534ab0a10ae0e655a361822b4a70609c646aea0a0a5a534ac8872425bc8d8931822644e93d15a54d850bb29d07176228e65ac29d1b304668790b344cba85f2ae1a4958609d61ac114a08a741c1025997e0ba438831260453048d8e20e2a685d860a824586084135c46c898eb13d5ac4e88f0f229cad08b2ad95)
(k 9 26 0x66966898b715a1dc4792b30443cc31ae07316c6192b0ce36c408d129c4d8399264dc38d1b08151c24c508719823f8ab0e32f61c67b8ab26e3451f0d7aaa60c1dcf72562f4b68ab8c14642b52d12675823d311e42cc23c1895a2ac398f70d22dc8d91619a09b554b714e8682ccc30c329c9794112e4348d8691362f4558f724406a5584885714e26e6198208a5545092d1865b847a1a24c29aaa8f216e1a51f0b718529c4d99a15b2aac6a364bcbb03a8922765687724e26697897ada0928689119509298824b5a30a8c8c299535a49d2d12125a8384c449334054228b994232a624b89474b4b591b08998632a718db55c2ec4f9ee0be1d436a3e4bcc105d95927c8d891182142348ce08b2b45b9270b73043f8cd11e2ae1fc7b92f4cc2dd1b1b635c5da9a4e822c2dcc317ec08d106246c4c8ad1d5166608910ae29c534bb1a72de15c4c4d0a728f84e5611142dc2dcc317e2ec568a7122236b08d216e35a264c34b45b4d7060b2a5d4498912f40b74b44c88d29a1a5c118141c25a4088f1325346b82d982b09a11551392dd311611264e51b0609c63dd751810cd23c6085d25a908d11531c11a5850f71766046891b2c224cbd6245dc16e9085e98252cac8d71a24e58913946d4505e976564999ad13a344668969ee5352f05f8cd4ecab92d16617c8f8558693dc3f83f95a4bc2ec16cad17a19c979072c22ac935053d04e86641c338d70fe14e2b8bb0b328236c5d9771562345b1ee1812344c8ab2828f855d451763dd2f0539312dc8394125e0e43e8ad1a40b63887313619c3492f11629c468388b734423c2c86d2b45549924c0d421cc1284a9))
(br 162
(k 9 24 0x236678b30f712f1fc4189f1ae2a46788d8713642ccb8a8626c46c7b9c615233d392b444c6791b2562fc2fd432b23649d0cf23e5043b8bd23238c879772862e4458f736c4bcc308d1362f43e89d1c6464a197613a256a193923613e25c948d394212e38d1f55ca082acbf1ae2ccd909d1b61b4129831660e4279412669d86c8bb2f4c112138c6095f0812847152d23e2b22491b1594cc9d18d4e438846a8225a2745088d0610949095a1823e838ca91ee2e8468a913c1851a5894f4304909711a24c4279390e25057d1ae2c2284ac8c10613dca097a12f1cc348af8fa35c2744116611a418b0a6611aa086097a1062345095a6c96e13a1a41d69792e22ca98d107327613a4098d062094274d909e2a627cbd09d2b42743904f9b248821c9d2a64bc2e8d26086c8719821b2758abaa62444e82097617e2b45d1295642846886119c8d047c9d304c31310bb3645c8615043044b8bb0fa1b2508949022e47109712f11f1426091b2fa0ee568aba9a4e87ba821ee5e817a7ba9a136ce8c119d14e3052f1a2116568759869484081f4bb0e6508868b20fa388a5a42176988279575bc5c4611a746ca08389166c96e0c22e415708cb097521ad094215a458914e455)
(br 186
(k 8 22 0x973ac6093b24e334ac92d04d8ab38c50caf06b23c9b89b0a7204c34cc21c578ab2441cc6696e0c14cc7195d1b626c55a0e1862443c93d15e7584994122c093504ad25c38d1b066a669781999e0ee29c7593915e23c5087188f20e49839aba4dc2dccf2342bc538ab1020c338ceb08133438c8b08b4dc2bd4f19ea389986698641d0d11b182142718578ee2f42f5071ae1fc5592f1d62b8608570911d69c93b0ce11e97859a6650c4f49695d1165dc97ac24349582b9b6057304e30ab0c636ca70ad33c4acb712f15a22c38d0d182469ee0ae166198770eb2bcb080ac9738c38d430af44c4cd0d11a14b4bccf0eb41c3dc4688c9d65bc434e32dc1cc718ab4ac4c51b36475)
(k 9 29 0x38c7588d38c9f0e236c6b8b71d6204688ab8812752929a4dc27531284a08ae9614e45058d0a099a19a948db47c50c669072721c4930284ad0e2949161824883ac5095b23e948cd0d21fc4e85991f304458d114e41c4d87717e36c9706909d335810c10bf1864e8db29649c389070ba2b42fd394ec2749390714e174a98cd4b40c3504b49272e25ad3b236186a689b1264e45c8a10ba2be9485ba5a5d823e4ec9d10e4a4c10590c416e19c31887304411a224c288569724b42e47d0f2139304910ad174390eb0eb30c9391b0fe2cc4cc239372961dc9d92e1742b51f14335c5f8a721a4e441c3f97612e274f7122308998eb24e2443990d24c8f87727213a3ac7f0ad20c5c53b0d612645847ab207f4e52b2bc8d820c930ee2044588726c1865794213a3ac9702e27591a47c2712d30cb70cd11f3acd708f9326d88d84995a2dcb311f15c3ac4587597155cad9271a2584a18db0cd46c2b507113284489c62c21a2478a195a38c2bd0716e53829a6255b41c2345096e47c9c87f2ec1573acaf19a2ec9d96b06622c2e8670ad0e2b895b14e23c24cb312218c6d8573dc19a0564b95a2c24e91b0fa434288539424c43888b17615c2b4ae90d2622dc7b8cd176114234310a21c4491220a115a5747bac24c4b894d21a35c188590e23348f1a41f423c3b8a116e35c47cbb0da468810af2644f53b0d727450ca725a16e234488ad0a113a13138d8929c9b8d20e316e9d871a7215cb89290993ac2dd2d07321c8faa614e49c5d85393a3061c63990e08e898a1a3e1322e83484d25a6684c46d4e4c30b3276242578b70af22c6b8910e32654130475))))))
(br 94
(br 148
(br 138
(k 9 23 0x979763dc308bf1b635c8684ac972c21fc688bf0af17e33c434db2b60e65d8ab282178d763c58430a860b99b6c78d72a627c618a71062341cc9b3043044686ba822fc3c8830641cc3d8c1266408838d123c1267596e0932dc47a622b4249a62fc4bceb1b61cca08ac875ac2868d70bb23c34cad0db1d634c810db52c50cb995730c4cd5b06b8c22b4509697441b67b97f3045a4509812ba5647b8d29023045f85b95634c56a5628e4bcad84ca723045586997635c4acad0db5044cd4b11e2665bb1e1b64bd3116c51c7592b1562846754f13e2366b8ad1433042a4c18f726c2d2234a994b28e508958a10a14e460a8628e2c86093e1326284c902286a08979a21566b9a61a61428d8578b74ac7b8839d65fc50d412b62b44f8d711ec88699b215e50c608ad30c87063d4b1534bc5f92d16eb09311672fa51c5fad217ec085baba1764aca38af2de4cd074dc1065b8a106121c23c3906124c21d410f726c304811761322dc6b1392fc2fcdb0794c4b3)
(br 152
(k 6 25 0x608549361aeb386b9067546881547d1022a46881860eafa32976176528a6a8e31e959b514d1828783052f574b396f514ab9872be26cae90f1a24f4c896936a1a2528af152604c496e2fc1a8750c358486937)
(br 160
(k 6 19 0x15a0c341c2e8d92aebe88929a6144104211240a8a0c2176a28451eed48125456d4112308af0b62cc4f88d0da0d4548412dc5148f1450c41021498216e59c9907d31418475)
(br 64
(k 6 18 0x12d5dd8f304698d93121645b8b915a2cc5499d14d28451c5d8ad1614f4a28a91865296d10f4341942a88f1e412475)
(k 9 37 0x34c968c325e5f43f9a215b31e41c5f83d225c11942247d1661641826890707a1643494211241c36c758fa2fc54cf708934c678a58a146c124696845c8609b220e9782847b1842265095207b41c790d15b410e13621d0717e1525c8b321e3dc3e8d9115910c10ba1842c8a917e1e46c88917212e3043986d10e6895a29a2cc8f9432963acc694717243cab8310c246c41c689a523643d9d0a13dc548d92940ab13e608ad22434852b222cc5c879152115b151450c13e9693728619d0725651d61058513236236a596714b19cac88d1523dca10ca364978c12daae84689312e14eb39912862e4308a50452b4d28a926e2cca69070655843ca7a25a8686a43048786da7a46c5685d2242ca8a644548790a51145c85d9432d2534b68c318221c538f730a5cc8f8891a243c869421a26c82c95e5849b8b323c1a6838c329649c418d721e25c2fe8392d2ecb68a2a364acc502ed4d2722b4a28873223447b9421d65c8a90b66b43688d1660c26c98915e304b714d1591a558430883256838529532dc3148f36225a9c8d92da6243293d6040973147b8d9152564d28c1574c68b90ca5b49e9b13224349686d26405092614224c449331758f18a50c44d4d19155c8fa8a3226d86da5a51cac95d02843088a35c43a8a3643c8730921943e8b9112d09b127a6044b56121a0f24c8b71041844c96d21a4b45c8f71a62a43447d0822b46088d0db1b4350d11422e44484ccc50b62e4584d309255c6c8f21b4314eb0822bc608ea0f7041c8f12f2b4bb23e29c498730c221c2b4f751420cb704b96e7584798a12e368619820fe184b691a5081b4c1322584411a9194d889c97d10e124a98cf12e5a49e8c795a6142b46118f5b42e96126e4b4d10a120e25e608610f224c868fa08f2eca68ad1d43442dca12e40bb314a16040fa6085d87d2c21d4d136455)))))
(br 160
(br 91
(k 8 23 0x1b625c358930af0973144687523227c3aca960433c2d4ba89a4d94512a2563dcb390d26233c8f9631b61eca38c52862bc4f94a0af46c830971ee14a579471d635ca693915a5583984f12e54c4d8ad13e51ca187518a3647b91e11e36cc10930b4ade27ab088fa7212e49a661028393b12f4ac36c4308f0e6a189e850cdb57d1b08f07336c4a8c111c63c2254d43424c1cd632ac3043a88911b4f46c90627a60c5a91b18a41c9d94325e9b9762667b97328659ca5957272a698316747c4cd7514505da9a3ac892ac1614cc97a9a4c41cd2d58c63c7b9b20a53dc7497513262c6c97d5745f4870af176a382eca6ac22653d13909947ca38eb1b2a98678f71b25c87598f1392bcc50730892c2a6a1a8982fd1522624c628cf12a2967b9391ae294b3)
(br 157
(k 8 24 0xad29415a46cb48db2b2c697615ab18569720a5654548af1722b48f05295a488479954b458cca9d205d584c512d2d2958568ad8838f60e65694a23c6d8f70eb1b2a698912b3a4ac8495746349698928616a41d2f2de47c7b84f9d28685a8d31ee2bc758b7a564c85d8ad13e5f4204d9152574c127250ca5364b39372fa204ad1724b44785da0e047aba5292220e5a88393e15a9582d4d90bb224c10bf15e7488c99e1827b8678559ee9c89c8839764f4c50c10934e50d61425646c979b23029694b24e2a4ae8db12b3dc3dd3933a272574a592f26e8f8b093733c2bc4893723662aea13e26615a8f91224c24cd910e2fc5284ba5e2de3086d99e31458d0713952cab85d9d61a61a6899ee46d45)
(br 179
(k 8 28 0x892c213e2cc9b9b254c5354b12f6d431eb1aae147255430c1126c28a294d27abe86093d0a9515590754e451d3323e524bb31e2e46794b15e2cc7b8410d62fc1ecad2ae1844398145417652ca3a66126618d32d4112568569b22d4488a92942ecc50bb1062bca39ab296534b98bf10e4f4cd8b911e56c55cada26266a9899a86838a59131754e4979432b60c14b48998527299859a2a4c830caf11f18a2d5130b3364e914513329417663c43afe8384b96a35c224e9074a66498a29ee20e2bcc50c54e463c43a2a3026d48a94d264eb0bb099ac21369c9430822fd150c23144cc9e91f21a9798116a28a5c8a5a0e1065285d9073ac47c2253329a898a693d3a4db)
(k 9 29 0x14536c838cf0da2cc468a50a26d42c85509a114308ad0db2968a869972107224679022bc11e608cf2d42cc26cb505d2bc6789b93e11e558408479561ccc0a5a136ae84794326e11e338960ba51c56d3728625c6c8b313e3d8c7a1a176a681566c91e498479152e42e444c613525d46188a9825688392d15e51c868bb13d11ea686c95a528ea16a4549905dab23acba99d2da574c28449262b4a68b0972264a28578b536c41cc51529c859843a7a0931223648f07d3047508f1b2244a50810d9294ad04a8a51d46b8811ec4ca363a40c31ac2d4c10c1455332362e4c129252ca79b52ea33cab9731b228a4542ecb51245ca5e2c69b85d90604790d1449ba2a2d4578934e4124a685aa2a4c85d9334f41825d9391262e44f9664ac0f7304bb1662bc5295718d53412c9f1722564c9391f42ac63c524492ec549812263641749f15e1044c85489913e6789335c1545498a0c31ee0e94d0da574e910d0bb4f412e2ed2f27a3ac439814542ed490bb2b63d94f2324dcae847a8a0932ea979390d34cc514db19e09923d3d46c264410511b2154c50b54ac2ba629d2198ce82680ea2a5d9812ea44c6c8cf18a11e498a508f27c5c89e9d24aca3a620825682cd1506d982618a507b1828d847a9211e6c8c50c5264569220ab11e448498979b22951b12f4c41762e9822cc24c678d944c11e4898a11e35c6292b21c2acf71071612729798928e3dd0d1072e4304ad1d57d))))
(br 190
(br 138
(k 8 24 0xd90d5a7211e1153d266302a989794b2cc35c872ba1a26d89cac61314e4a78c7a7aa28c495b296cea3611eab92b28e0998af4e49e88910e4dc4f481344345811813ac584a99371a2604499752d225c5d5a1284514db2ba1b62724993328e31e9e9534c425cb32dc5148693d3022455912b2ae9596b13659c4794b36ca9898b3a364b9854caba5e8684d966262a795b0c34dc5844790e1454e4f70598db5cc958d314e30c2ed3311b4c459d574f4ae8b089e9392ec47ab2608609590c11a61425d8b71262b2c08b907262426cdb15e3442245c98121a28a725a424ca3a7a182aea0e04884511e2e436849585391b2604ce96910257499)
(br 162
(k 8 25 0x2a54926256ca38cf0f22d44c4b711b18656caf9331134bc205492d611e9d8b30d155d3d0d108d4f5071491a25647d0d12e4234418978fa1e4ba89313e51cab9b22941b6989372964bc8d9331ee55cb69d12b2614cea9a0bb30c268d10aa3dc3c8a91660945295a1670a29cb920c12924ece09750a22042e99117246c3e84bca48a52eaac9a22a957312182134b52441b214e2727ba7a6098b26e294988bbb3a27da118b18628e3dcc163cad8d91591a23648d8ce1246516e102ba8608870c159d0718b6842b6d094726630c979c96746845a8d953454cd08ba13625c6b1693424bca489f35c208338651444886894a2b48906d14a50846c83898a7a5bd3928e3dc4e4b712e364272d0aea144c5)
(k 9 29 0x2663ad3d0f22bc9591b3021ee6987b99e564c89370fa28451d0d0c1244224d0aba21a6c8608d925e9889986c8d11d411e244bb1393045994725611e244d713717661a7a6743a26cb8a392c892f18664495a7a042488a73126844f4c11ee5644f99d5d44ad811492b26246189f1364bc549c5099a9a9c87d122264b692b0e44e46098133a3644d0619768383a8a49613026c8b73228682445ccc12561b26ba7a5b45355720e2366899d302da89c9422762b69796d35629ac094912f63c598db26e305311311b27489585b9ae25c878bb142060aeaa4a1a2924ac0eb02302b183295227a604a492b5b4305390d76440b4510cf24423c4e54d2da284b19a24496a27a51ca984b9760f6ba96320e4ac15c9913d30c4f89ea5e0a2ae8989a52c61a44f8bb32a575690bb21e4ac749122b44ac2ceb095a55cb19226744c50d09ea5e3a4ba95d5644c5911a5262574a12942a427a34c7589f2642ed312ba979a10a11222644c4a50a28d8ae89225e4f45d159139574b710d1045249c93d0a2365810eb27a2a4e913341cc509eb42564ab9d52c65b4d8961153434349bd0da4ac4f8ad2d20cf27a44c7bb429c88692213d3045092b18a6f5910f7574684a507b9423d89c97713d304b496120e524c587d15a1ecce8a13458515d29a09519)))
(br 172
(k 9 33 0x2a63140d16b4bb3123642ec810bb54c634af1660a15fc9b9d65b88faee22a6188a81d2444cc30c9f0f61b62c69d8ada264cc16d8d16912416c9126e5d8998bb1522dc289371a29c8409d60c52443ad151022949b93210269a5e272145454b48af26e28a689190d14f4ae96e9583a85d87518a2a48a89715334ca10c55dc618a9b1a14448b4212b4f44f53904b96e8a99d2ba25a86949232c08585892722842dd4313e34c86937186245470a112b3026298d1390ba3a84e4959428a96712f2dc2849918126e4b8510c52a49e85d9375bc52986122d285da9a2fc43869ac61b42ec7f12e1869995708d3ac11e5093e52c314c29321225489988a1d62be5d8d313e11486a2a176558488d30fe2a4248991443ac9b93328a104288ab2dc1765084395253ac208f2849993d1322ad9102197644c699b2186112364bb1a61765b87534429423c2ecab244af41c5346150d16636ca28d31862450f13d1b22d4e90688449766d95b0d121c4c85148729c2869e8ba27ab58e90afa3e4e4b991944c226a28bb21e264a4a9a1452ac539b20d42cc450d114530c284db1a65ac4d8b088c9854dc4f44d89e986a289eaa66d45159d2ec1660ee4f9761d44187d13244c579b20d1515752540ea4bc449611661f46d93d2ec2ec938af136898a393d1b22bc509a2292ba8899569685249b9192ec5386189b4f4578b308fa8a25c9393336c7489a13b52c5d53914d5249e90f2327b87592b21e49c3f8810ea2244b81fd2f2ac2588f26615623cf716e29c2cc4d12f26c134db11330cb50579b62dc598410ba35e57cbb0a29b657cf705d11e558514bb34c23c87454c1)
(k 9 26 0x28a635891524dcb990f23249c9696905c8d15146c8c20f25d45b8e92d2408350b09021448c8e915423ec6869152434b68e9172144e48cf3629c828a9c86921a4b4e49b532a6c4685692c22dcc11a2364891320b5982225a10499b2c48bb1b225ec69a12a646487a8a47cc49022c23a86c8d2232748990b78b09ee9681d4c147c8d94326e4cc2046911927c6b896b5243d850611320e6224c143431268aea03ba3ed0a724a868a9212d2ec9c9471b210221a6caeac08a285b9b64bc344ba92a25e6c85493733c364e94c4434988989023a45d80d2308e90f249c4c8af2661456130a5d4890bb0772b44188121e27cba8513023a4449b21b225a44a3216e8f84f947344a50604810346096927234e3dc1fc7b9a22ded88559265a46b98119e3648daea1aeb08408252ec614451520ad5846894a32a1a43a8aa2325d53110f2e42723dcb098225c678bb1524c4654f41d428a5d91b29633c4ccad6844e51f0bb624478e91320d2264951822a4a109f1ae19e2c23453d2ec879470d22261129789529636ca10a116e46c5d02e9025484bc5099e4c84ca3e2c23449393313e26c698b321e7b84f868a7235cb098921e272a39820513044f9d20ea23657d3d0a91a44bca128a3053103496e1046984a98222424c3e8a511297869a325244648f08926428899b02182604b31a14c4304e9364b5)))))
(br 109
(br 148
(k 9 29 0x26627234460a864acac8264d31a23345d82651f47d152bcb48599720ea6686d1ec1a8a9136608bf5540a91ed1517415e29c4788b0f24544d98117647c448ea2b8344b089b22a2249e8f6ca8cf15622a1429c92620428450cab8d2a283a8bb41c2a825d73181574ab9152e24f4c50c12aa1825789e8cd2aa2bc60932514a688a9572042e655a0e1022aa820b643c3682265d8f62bc548bf136194a0887156609950ba1542651510251453d070555132963d93915633d4d4b42364994d2ae2ec0890892ecaf2ba8d92b66c3145991e434a292d23e5284ccaf32a17315e4b41b4b90694f42e94d0b2344b4aaa2a5890752042eca50a51311b51f09d1321985086a23e6288aa8a14a2a96e0548d25cc6998a25a5087d07524c4d95729a176a2847c8f1ae52c3a9732ae408970a123e95825cbb2943ac24d152642ed1b12b25a3ad074bc284ab8438b73ac554cd11260427a608d14b420c55ca12662fc598b914ea286093625a3ac990ca14d2ec5f8cd294698a192d2ae838aaa2a12b5cc459132662ec930b71a2224af069942334a08b91822cc1c4af136344a69454e4c3)
(br 160
(k 9 23 0x11e09b4548399529a5c83488927622a16cb72a42ec668e223e5d8311a653cab8bf1ae5489520e1dc4d8970a9225450699126285c92222a0e32a433a3e4ec6b8349124ac47c1568f912a285586d17255c6b836b3e19cc512225447ca48ee2924d83289504a16e8688a97e1271949e97b12aca94f06709a4494d11b3344d85d9ee4ac36975156579821562cc838af13635c618bf020a722fca392b2c235cb90451c4244c524c25c34c1f48a97622a6b83496a2248d8932a42fc910bb11235c5586d0c22fc650869122a8a28b52e46185b99a11e4346989719a2d4b30b726c66a7634ca39450b63dc8f92d1261848a84511a174aa88f0f64a8958ab12a0fe4891f11312e5d84a8ae17e1f8d707f1ae22a349452cc4545b89a28a2324bca1a3e1152aac68896545c92727a0d4a91491ae3ac8988b08a2544492b26c2d44cd154b4c1204314598931521a4678b53a416346c83a764c49388393d4b4998f719d51c5348d8f61062c68daae26646c959d22663dc4387f19a34c7594b2ae5d42f8930b955495a3e1760f68d95e0b74ec7b8b30fe26c8d9571264b47487b4bc20c8f03898a1dc5d82f859a76308b515e47c41ce30e330c45887244a508fa7a3341269e89ea3e11271838d551a447dc525a434b50cf16655cb88cd12b38cb194d21a4b48f94a0cf4f471a8e2ea0e35d53d21a7b89e8911664e44690d29a30c418d7172334228c212723625c1a4a90b334c1a55d1af51d550e329455871a261262aa9991e0ee7b8a392b3ac554664b91c64bd1f0a9113304759071a62d84b897aba2d50d09733435c938670773ac698b94b4c510d554578bf2c66742d50d0593042e5611a62e6be8ab4e46a54927a286418970af49c4352f18141c15e9c98f25e49c9e9572928d8cd049aaa1748f90725e4b4578aaafa18c9145499)
(k 9 25 0xa292d0bb20e97ac260487840ae21862448f0715744bd7730a20eaa897a1a1124f51909d10247ce9096a2a23e5a871b4a2c2aa8ea3052f15e55d7d12a3489c9155d44bc4bd152d2464451150c522a979551c44bd0d03aaaa08f4bcc512a5741c889644455815553d38cb78cf1ee47c585152ba6048c99d21a5d58912f284304718c51a633c314b313a25a74907266272978bf1ec2ae52d1f25638c1a53d33a1c662cb0a924ec8c8f7266c288a93d2044b49391328647c99b8a0712d416a3a902274304b31a62e22746095e29c1c6ba9421426289e95520e29c748c51425c4ae90d1494bc8cafa0b520c4786095e464968d317e2fa5392261838d0711927a9798513d3a45094a4c85845a4ab9c62dc8793223e49c99a722723884f4c12aa4e86087b244294ba91523e978a493941c454e91611d2408758bb24e8683acb725ea291a16e20e979a212d584aa9854840e347c47cb7166618af2c24b42a4930892841c8618c20b7182aa88a0ea3e8608b5194c28b092d236bb84cd754bc30c2d8af2e24e85b8e30bb15e2e28d92727a3d97712d236498969324bc1c65b8999761fc758ab1a65dd1f0c33a4a50eb1a646ca28d712e2365a8ab16e2ec548ba94530a4489eaee1522643a87b1446885a8af2c20e42291b1566084cd611522dc810c36245d13914a51c3d88f976678c28a50c14bcf706694a5c41554c4c12361265143ba6628ea1899093294749071334bc1dc8da4e4e93908faaa5241d4d311f182ab88794a2de8d8b792649c46d2f20e11274899634294274e9312264af0609311c6c68ab1263a4308811a22a45290d28aba85d4a29124c49501456b744d688109330c5bd9b0a9134528e920e1025852f1211525782ac811825d4aa89325e4e5570b909a5d454865242c4858555264265494f428a25eab93a5d4a12354d)))
(br 103
(br 148
(k 8 27 0x998999452b654c719871560a5256604bb28e698bf1475cc66a0e20eab8d70979763345f9572568d8528d10810ba484a68a54b4b5896ac2186ab866a3619ab98590a529a5849e93714d614619660b35148d1ae56861cd32968f82b51f4e451c5c8c321a55c8f8a12644f42f6b99a62e2969210fa1322489c8da1324688d93a25c6d4434993344e51f10635cc50bd91f2d65286b1563dca592b14e1ec4595723624c599391c635cb712d15a5d94d2426c42845d9a6a295d0716044ad7314547c5347b04f2044cd4b24e55c20e56a360712945d0a29b24782ed2f3dc236839161761065296e14a3dc970899ee41c8d8a691a4e88398a28a9c85299a2a83c8598ad1722ad7309763c71869b0230c15a6c8992fc4e8c08a12ec46c6b1334b42fca58831362965989d18625d570d910215a2da4c94b17646cca8812849899a1a627255d4f3dd15)
(br 160
(k 9 24 0x2562447b915334b688d96a4b423c8b1812e42a4911155f41d55d4e407112e5b9324f49086132a27c54a9a15944c55d1b24e3dc95a5e12669855c488ea6544f88d8d3454d91131ee34c6c92b51c1522d46cb0213289a0e1a61265489a1723188d97612e34c9391b25e2ec4884b1264842ccbf2b424c2dd1f15a2426c9471ee454ac95718aa28654a686b2d42664eca988f2ec8984d11546ca9026952a282425daf61cc6994f21a3082b45f8ab12e0ae3596a19446d8511a4482fcb520e6c84f89715a3a84783592f11e49c5f96a454990990478ee176568b73021c43496a152329310bb45423d1f1854342b497a5a1ec4699a25e2dc7191b55c266478b72ae7b9020d3234264cd3a426c55c4b8b74ec3588315649c3388b1ee51c8384c88910751cb507ba8a4886986708b244a909316a2ba8f8e328a958838ad256604868e946c2668f886a0e5d8908c51075344586b30e52c4f42ed3329a9788f14d3344cd5724e2ae7ba5a1d219c4ac54c6b2ec2b4b309733457474953102335130a696e4bd2d0b323cab82b4bb46c2dc5d90711f2b545364a5)
(k 8 27 0x2e24ca5a5d43d85d32a5f449d0d28e6044348130a2ba748c8ada16aa48b88a50992842e98a0e952515099897aea434e297d30a4c91506c94a1fc8ca0e25a44c618e323c455470e2b088391a0c525e25e52ac2364669851662d4c8a7a0ce12e47a8a31212e44c71aa62329787b1665b84545592b226234a91332d430d4b0690624b4d30a1605390388c341cbb10734441c5ba4213323e5b54514249c9c94927a6046691b0c30ad3342ac5997117738c24cc30450d9204d31a5604b50d903c96a1a6358ea5084985b12e2745c8610d23293225e4dcbb13325e43595145484988514b713b2ec8f94927a2e4d11d213b23e56933083484b586b0fa15a5988f0ad194ab897942604688e312d29651ca79732764dc8c88b13259c478ad27a3450712f43498813cbb26e38c9d9632962665988b2dc1266997308347c548f72ae1662b4d9121284e915b2664f51b2954d)))
(br 91
(br 148
(k 9 32 0x285550931822ec2ec95a3e6055f08d364ca82855526e43c9c8bb302186b9a6633ad08908345452348315511a838899412a6c284491f0d60643c89d12625c6d10d0a12044689312e22c5d0933340da5085d1729681a55508b364ad0668972643c8810bb0bb30c439422365c8b30b9a0e758619c62827b8484a111a3dc668971021f43dd1f11625a5d8409a22bcc11d4bb0e221c34a6ca9a4845584c4bb242a293d09a1865797131e5cc7b9571162744b48919d12e8f90d12b15a274b90bb55426c719a22a411247d9d15a668284c315e1765688b0ba3dc548718e2334690d90bb2b4b087123e2bc86881121334aa8f7152a08618cd2641c62acd10f22425d8b3116172a089913ac285ec7321e5f94a0ce0e25784913e2a6052968478e355430d5d10e514a112f29c3e84493a08d224971411449884583d13e30c2a84693a5c8449211428f82846d242176a295517432aa3937266614969c526250c528ae8b34bca993d282514d919a0791c4718c313e614aa91b27a1644e8cd2642aea08459d643c8d86d2a61565784593a29c25d2f0872842349688b2ec44c9f304c50558cd236578ab96638c2ec59a5a25e3357b12d12454cf715750ca284e8991ee2bceb0b9102264608ad1a221c7188d97e132468cd3640463c83d2b24344b4cd10e19ac08bf30d15)
(br 160
(k 9 27 0x2243693d28e35c3385b17208f22a6195e22c3acc509b46c314ab1ee1ee718b309319a4b85a8cd2fc334a902136447c554e315e26c5582e9866087b91b1c64a9ee4ac8d88b27a21c5787d1663a45f83b8d90e42bc952aa1ac254410e224c308ad13335c5c84999a3189993d1331d671871a561168f8b0a5a5a44f4aa9472764ac9caa616a36a448c54345ca261120e31cc770b517e4989d98652c7588b25612e334bb04187d2ec9528e186152608869120ea66895116b982ecc116a2a45c91528e27a5f92b3dc1212ed3b5142a42d4c30892ec2d4f70bb1142a86092a3a45c85ca8a1ee5f85914d22d2d1ae16f224bd8c11162649d9570bb25c2254b1ee276598ab25617625c4989f2ce5bc548ab15a55ce309719a5c8e947c0fa22ca993d1ee52c8996a1cc25cbf10e23e5591b0c20559065a981114224d70752cc3044493216123c3e8b3154668e91726c9020e30e260aaa2fcba8ab0d6154568811d22a41cb1a2e42a4669260991723a9ee07538c3388307535c568609769e8408249722bc4d0e30c11d4268bb2240959c69d88b0ce9768f8609ee41d8d0612542a43551422c52c5149744cc0835976264578cd27a6c8aa871a8613eab8578c2256748609312e425c988c11161764f8af36447d391af0da5751b0d92641c64b8af242514a59391af46d7504309f38c618930da2acb9a0e17246ccd3144f49b8d71c627c418578c14c4c888d98f554264c485da6ec0857a7217683871a862cc2bcc31432a655c38d7b47c47c9ea968a84487718a204c08eb1d20ee5c84495224c3144b8da18ab988b2aa22a5785c8ea8691a1320c220c8393b5bc9788728644cc38e652c47c8b0c321a5785a91e296ab8671363dc2bd1b06b3ac184c5224184ab0f72fc2045d9c615611223e56856a861f46159d0ad33444d61161314bb11e176718399666c88d92b04b9b21c4aa86b3ac4d8b31865c81067197e46c5d8ab2a4a5)
(k 9 32 0x8f91511f4342d4af30c5389b16638c434d91562fc5550f2ba16a1cc7188115e7b84093a25c5483ad6113a644548a71c6674c2875aba2fc6289721e3dcc10c10895744ea3212a069304b522a2fc4095d09d2a46c9850c13153d060a662bc6299133425a6188b12e2bcab88d1452745f8b32aa314558d11ee176718a91333648789992f21e25c548d91ee2cc30ceb2aa6fc7193e07b4b4b78d112b38c2c2968d130c559852fa235ad0978e22ae68a7a044a8a33a6c9212ec57955166604a59ad17e3345486c9a2a18548389456755d0d12ea2eab09551b2334878bb15550caeaa621e2bc7b88b18a25c5083899a4bc9915711f4bc878d8a862a44bd614342fc619d252855cc119a2e20ea3345c8eb0c22649c91a4355509d35c4bcd107b2bc2648915208a5d851c5ed332ea50d3b2622962ed1f514284759d205db1a4347491a0cd234748a9274d0846a7a224265750941323a8a121a4b46b88b23e2044f4bb1212bc5486a1a218255ce325e26c5488b1563ac57cbb08d1a45792d3dc435850f708d38c508610e3344a286921a21a618ab157182408449d2142d08d713a4a8b888b21e25c558eb2361c6608c093a0e46b9611ee5a811f304750c13446b8e9234549850a12d43a48125acc80ea1c4ba9a222c4ecc10752844c86095e142c091a12615e5d99a1d65a849a5a35c4f0a2899a5e35c878af0f23dc4394b1712425849b9733ac4c91a2d46693d07546c514691663a4d913357c4d9872864ecb98830ce58ca598613721a619712bc5a8230a113c274e313d46c1c8b315625c38cd10cd3dc30d0f0408e330c5093209f38ca90bb3ac5c8909d23320fa3d83e9121028c89d11e4c44bca10bb10c458ab2e658c3ac9997255c7486696610e71871933344d92954d)))
(br 148
(k 8 20 0x34c498668a18b32b51509322c2b4b90992744541e4cd1544e46534a25a9781268faaa5d88f8d35142866998121e22c8f81d4cd5544b4339812ec4bc650aa4084546d0bb4bd5913309328e47ca690d264eb09912f284c50698a1a9626c5592b17e0e3554a2a664bc9395a43c2bcbb13a6047594aa38d315e234368b913a504688ae8bf6044582ed1515e4f4ae94d0ea6685d83aa5a3284392f29a5049e8d13ac1a26692f17e604458792ba4f4a50ad12d0bb5549e94a15a5ca4211e29c2829c95e27c4e8cd1370e25043397613a4c98a1a214290915172264338eb13657440aae2ae106998bf515070bb09f4b41cc2a87513c5148711f68413c6507e6945081a48f89d5144684e9064cc285730a16844c84e0348ea4344c8a1226a388209e2582ec258aa1d57d1314bc2623a88d2fa26c4c99a2aa4c486a2a11a4544c88729a2248991f2bcc1)
(br 160
(k 9 28 0xab8484c123e1824855751c9d8244ad1d62247190d0da23c931471764a8b30bb11a2442e50712a08f2ec4a8731a635cba8b32ae1768f8489d61d6a58244bb50c51d2713d09aaa875a2a56976154b796713b1364a97517513c9e8b30bb28a399732ae5242ed5513b5f4554599c62aa5d5270aaa3e254b50ab0e32f65d8d0a5e5f5150eb23e43982408aa9150c1254af04a8871162344d90213e155254ad0bb26c9784b4bb174c112f24c5f8b52722bccd0242559122ccaa84a8ab0d23a982182515a10bb26c2553d17e17657849d572864e49792d1d62bc5f86092a8a84a88f2d423c935640652bc55a0e20e4498a083314558ae9552b4234b91822d4e90f64f420d331565ccb788f2ae1225791324283830b022048f94b24e34c3f847c8924e4cc6995509524c40847a421d4ad1071242ecb50bb26634c5a83ba0e5c85c97e0e631415a2a8b521a8f9271027482550738c22c9089da6e1243d8751c623e5d8b525a4bc86955334a5060aaa16a292aa91317e4bc598b924c2d85a8e313e2cc559271821dc950cd71457860aba4346052d0af0932d49b92d25e204248912ba49ca507722ca58499d61c6304578ca12b15e3ad331824b4458d32ba52db514d023c81534a192f26e4e4acaea11e498cfaba1374cd550933ac0eaaa8a52e433497a1a1d671a3e19a41c2e55d14a5c4748528c20fe16c458cd5243ad0d31411e5793925a41c9b8ab10734c21ceb1432ae3ad2f08f47c2358145499)
(k 9 25 0x25422a9c89520e5089e90227a9e93336a634be9632ea3344f5ad41ca194a2c28c8a1a922660ea479131020ea3f9371c65f44e9820a116a1b4274969820da8a8438bf142314a597524ea48a48956045847110720452932aa825a5d95741d450609324649e88a9221c49c94521e2ec265815745fc838a515549c9b86717e44c4088aa5e6050d11525e0ea608650a72546285d82792223c3f8af23e55ca194b24e528628a53341d452a1e3d812297a5a2d45753922a115264da97d32a1c4b3ac250c44c97a1a122a2955176b885d94b27649c8f95d286555210b08559821d4719321e4268a70a224c4e8711220914e4c5089932868d89762042ed452424689987f24e4f4a18af19a688584969491160e45298d0fe3149e93214a454910a5204b885293d4649c8c13a42d487927113304a58eb1a61e457893aaa1493053d0750d42d44f4e32924b45788a21e38d610a1102464608c0a7a4b4578e9694126a38ca1493044ecbb0f21242eccd2ea1571d4a1060976578578751948d0ad1c62bc688ab1161425d8ba9122e4611752aa284668e90b527a1a44f8939564b4508668c234c578719124c84d1742aa4bc751422e48689f11217655c951d21342b4508b91a238c930756844f4b509908d0c2334ad02d932608e909a4080fea38eb2646699725e1e4478930a115a184811761345d4890554844f5311a23a45d47c2ecc694325e4c452cb4a3ea288386b2261769788119a2bc24cb50ea2542d4ad2745841d4a101d5a1284bb0fe242554ac88f27a6051f1334c4b883f87495e2326693d16a41c9390f0af0ee284bb22434c579a22c26948c98126425441cbb171334e306b1764c4408e30fe47c9d2954d))))))))
(br 109
(br 148
(br 146
(br 143
(k 9 28 0x5d84099a5b87b0b62a2478d30c31765085095e1425e82dca1146274250cd3148906d0611ec6684490219aa98691514bc9d8a8a8627ce0991061a8e5093926423c508b713e28c59989089265850cd1941763395710e2dc264af14210e408509ee388204a532e184578d318a57420991272284a68b897a5482f22416caf11e2ac4341906921c224151762cc2254d3621142643e8b31465e8d89520ea4e86154b0e646c8793f14b514549021eee085d8a192f27c559472722bc228229522a63e8e210e154a114530a4ecb886188715e434b89132d6296758a90fa66cb9967382a38a397acb9820fa1c4c099135c66ca8aaa0f654c6188b3242ba2ac0f4879321465d83493a608cd18a29422cc095228e69861a7213a648b4b12184c8a7a4c42bca888716e61cc499b19e27c5584498a6045d8f70c22e2264a5062aa23c85b88b146314678e217154c9c9452aa16c5594b3121a42e9912a42a42a54b19e30c559694c416654ca9176649c60731562bcc117646c2e8cf14a2962ae6096e13e9c8528c113aae8608609466685b95215e2ec5197a146538c908114a0e6508248ea4e4308578da182188304af1c42d85099214a66830ca52742dca923cd1)
(br 87
(k 8 30 0x1512963ec5b9b33064f49d93f30223c53b7e18127c4793f14e6b91b18944c7188d8c12cc0f61326693e4f5ad0d76acb989e94a14e6984fca92a24344f91519a304449760a71ecbf0878f64c4bd10f13e2f4449a20963055719214743c634a6aae1e4548a51152ae5e8d308712e1f4cd12b50c9f83493a1426489c93f2ec27a8782f50f51cabace17951d3309eaae4ac6ad391925545da36192264509ae2aa4ac5187b29c4cc4b90f1a635c9f9f616746c135572963ec55a76a985c49d14214c3487f099aae1448698214a51815ca58b7142448bb59c648224c0a1e38c6695327e454990d1142438aca761a2a18608870c1344344a32aa9583f9833ec21cbd1572cc2ce7d94e2fcc3)
(br 94
(k 8 27 0x132548a746cbb28451c8935a5a4988f625c9e825c6b8f65ecd693d28e2dd432ae0a12a54b11b2729f8284479762250f0b320e7b85d9313243dc694a91662ed330c90692ec878f720e4f43c8a50a95143a90212e2ecd10599762667b98221e15151c7b3ec21ca18509329585089713926447a7616934628e8992b5cccf93f1694ecbd8d711b4cc5a55712b0bb12e8d97b20eaf855cb485346c59a961332dc5d84bb123150f044a1e7d8838c392e51c4794d21e2ecd354c132272a98a146c2ed0f1ee50c298ab1f628e21d2b0d33049994606725c1f4a314e1365483047d1125d850881112344c791e14e26c991510d22c84c86794623c5b8e628a2ba3394a2c233cb98898c12ed4d07d132304c90c12cc182408c50ea1f4508758f62dc5d9ae97843cd30a12ec528a71662fcc3)
(k 9 27 0x9f0652ec6289792b2fc1f4ab09d2cc304c314734c584a708118a29c188c32dc20413ebe982448648ab16e6886289905b862408ea09d0ea2a49f6041162043695218a13e5d88716e1d48f18614413ab88bb0922045993323652ceb0bb3dc3dcd319a6849c92b1762049e9790b45f8450fa634558a92aa27e0ca4b8b70ce30c4fd2b09913cabafe16e0ce4fa8e2963eca3b5a12f52cf712f6cc25cd69c66084e8c509d6247d81f4711143a8f71a63358106529c224548548bb13e29c628971a622ceb28a1e46694a2c21341492b3221043a87d11230844c9995318a4bc8f1062a68d84e97e30c3dc7d29e1d452a62348624bb08919e30c4f0b729c4e4fb0c18fb2963341f18251c9f0eb4ac28ea18a9a366985d9ee1892dc3da0e0d25b88993e35cbb0691844120e1fc4e8a711235c970b733c114629522867b8619320f6156839a6236264cd11b2cc314fb6044accb90713e3dd2f0c51072ec7b9311a63345d09909f304c911327215360c699334eccd85b98635c3f85b8999863d8c087b2cdab0c110e688448a716e344648ab0891861866889e1a26998f08720e6288398247834cc326c3dc6b8c51563eca19332560f66994610f314a68d113a324528810c130c2a4d715646c3146194e19a29c990ab1523e84d96625e274b70b70a52242dcc512e29c688c91ae7585999e1827b8cd8b3156272a9946ab82c8750d093b204c295d1072a4868538691041a4892a225e3128394a12f28e4ec9fa0e1049588a5d89b0df9d63dc698cf15626c438a919a688539321a641c1ecbb21e4e425d5510e6088d89b2664bcb30ab18226c4bc3997664875862a3651c6248727e10e89887a560ab1fc274a310233d070a91563125d94e20e9d8b318714e648b093955434c609f61d6abaa636e3ac51489a1e67c51d4b0eb4ac5653314716e1d85389d1163353f0b74bc51d4303b0875656710755cc35cca1))))
(br 138
(k 9 22 0x791022ec418f620495971366132198cd0811b4a909919a35cb91511023a8838990da1f43a8a36642e44bca19324e8e30791360ea4c86d19e29c4b87d13a2a4268691662fc610c51ae44c418970a350c8384c99e2ac264eb09d30c4bcb317eab8504c513a6444ac692ae5c425cbb14e184599311022fc2eccd46c1ae4c45d87d1462727198a26c4f8a72a21d45f8cd1740ba838a715228cd10c10ba1f4411047d0ca29c9907a13446c6d09c93230832860932448548f20d713e24ca90b234c1e8991c4a89810310e22247500e21147b88f1121d430b5a368d3264609720f23043ea620ab8991ee49caa8d21f4c12a21b43c86104d2e4c09314342243049f3442a44c89b17e30c448d1274af14312f2dca996f10e29c555272ba56449d4715355ca58a59550c12ec26d4714e18293a1a24e51cf727e1ee0b65d860a8e1a4ae9591435045052727e838608b935c4cc5b89b24e4fc519473ec57cab8a9a5e2e4a393f1433dca58fb4e42ecaa8933452d0791392643e89789885d1122664ca565044cc7b1471d41844ca7213225cc107923c2dc609ae14e41c3448f272224bb63c17230a8613261854cb0aa6958964bc3d9b309928612e5b9d62a6578d72ce25e99883a4e0a34bcc3075a0e4cd411613ec25c4c84491e20d130c128628c839390614b468854976e885858f17e1265486891e988b62a646c20c46c6728aa183d8ea1f4628899ae5c428c408c14ac41cd10a318226c418d730c938fb21c4e4608992ccbd)
(br 98
(br 96
(k 8 28 0x1a5731524c4be84f9476b4132a08266a08d2228a091269427d5317d054168e781a567554a190f12eca8bea8a04927c1f4991062245d4ec55d9b19b5b411410e22822ae6584989431f6508aebaa054cc9710fa3a83da42282282ae81f45b0d22cd530da66490890b36082a296d0c4614265414f40e62ba3f8670fa2cc2cc8f1a49ea5e10e23c3a8893aa22ca08b9146144104348a92822ba449321322e84e55528430ab693127c26495889674174b88a95151f0e64f9331a654c3294525e1ec478390321741885b2421142897317d2745987d17e28c5c8971342c2ab84f97d2d655ca1939282574a392f12e9d8a31762765587b17235c2da114978d212471a3e276268418a28685a454d0f34a5e4ae9593525c5ad28e1f443d571ae1611a4ab8bf146aa82d8ca09f43c5186d4e4074132c288a1429086d1d44ed070478d22852f0d735a1d4458bf05413926445504284548a31ae5045c89a5152d)
(k 9 31 0x8d85047b08f4bc3acb71575f4a1b3a1d42ec69a1a41c2dcd8a5a0c30a91d6554c91952aa3487b13b504334751a683823cbfaba55c6b94b28e4cc64ae63ec1cd3110713e4ed2117350c2841a49d2dcb888d824a0e30cbd0878448d25c45ea764cc909810f634d85090842b684fc249a930e2ac698bd33683a5a11e41c284bd13b4ac51c7b0d353c7d8838b72e23ed2d4bc28e83850a6635c4e94b1f649c879571d61425b83497a86ac20d487523e134b91c4584891421a62e4bd10f6c40e241c9331e2dc9891f07e16c50aaa0ea19ab08bd4342844928c2ba8384ed075f4c090d25a28c1cc438438fe38c248519061d650c8f91e224644711851d68688b0a910d4bc8d8d20bd28c958e315635c2b86911eb682ed0727c2ba8398627647c998c31461fcab89d957186b09511aeaa84783fa0e6485490d1862eccd284b8866c1574ed0729e4acb6afa47cc092d266334448a317a54a820a713eae9572aa1341e86d1562cc4392d08928c6696e9c82847b0a107b0e234a0e2aa6491f04528c28cb70389523e80c98522425650ada16e5554116d1929784497a2e80ce5ad6136222c2e8a72624ec17436a8254898a3e2f43a85847523e2f48906d1122a45e9722425ba7a13b2a430d7128206941ca788b13e44c6990f35a30c3c8a52362721c5392ae43cc09bd34e5ec4e94f14f1ec5f4652a44fcc324c0e88da3e1244e4cd2e223e5b8755744e40a34e4a39524cc6b8b750475a5a2f41142e85915635cab95512e0b2518cd13e2dca102e94228c3898513e5050d0d306507a548a093e166b688698634aca8a092e0515042299a21a4e8aaaa2a1854475b4a28c698a8a3e55c5e9414bc1fc34cab92d24e35d61186074b48cd0b21245e90f4f4990ab897a3627c5b8651720c43388919123d392e24843e89d26214545))
(br 82
(br 131
(k 8 26 0x4eca18d31162a42e9411453452d0f225c152348e22ec1e44b8448c3484184691242e8c908a4ec3885519e66c4f8a690d4bc1745ba5a5d88f2ae17625c758d119e2ac6191611e2eccd28427c2ed893024fc1ed2f2a63f822d612a2504698bb1021e44b8a90fe3382fd0f0c33ac6993228c2ac43cc30c933cc28a71060ea28e878671062649e98525a698b997e1564b8388c907f1ec184eb21e142a28691862244f8c2a5a0f69e8cf1465d84e8bb55443c5749f1564b45d93b09b554a295214633c548ba4982ec49b120815852f2a620c204a30493444f42854534c1845502f1a4618308b9504574a69452a4bd)
(k 9 29 0x1a652c7d8751065cc338fe21c5990d25a09c4b819cae8fe478ae9ee146548ab19e49d9514e25c4b4cd1661120ce8f9762fc24cc94bc51c3acc91022e45990d2aa2fc9906519a23c5995e13e23ea68d36144ac519312ae176ae8308a951cbd21e05798150c5e8cf14ed28b317e1a29688317643c1fd5507f55c1e8ab192248498a89eea284c8a330a554a28bb0d12bc5d09908f3253b059871264690d32842cc1c66f4a99522846892107b124a287199a3acc90bf16634d0f07319c15e3d8a10d147c3249d09913a328cf1c6d386883d9a6334b88e31563a85388719e19c418419c6478264bf27a2f4678d20ce25ca094627a5352f0b314229c53cb917e1ccbb0a1049c7b2ec53b366543a9710e21a4478832a615c4c85f90e504ab9121462a6ab85f8b91562ec8fb0e6742b92f14e5152b46c3ec898ab87917e3ec5189d19a15727ca9172aa830d5761c1c41c424b129e85e830d555c440932061aaa95afa0a162433c715745542cc4c8b907a2f443a86a083d8cf2824f45d8439120e2c3a362362f4a395723e43c998a1a5a3623ad3d05f0f47daa62e22645f8bd21e0d250a1a2821a4ab9560f7176c48c495255c5989d514145266204908a30c343c890af1f44b8710a120cbb0af3345c8cf27a26c2685795330e688a08a10a2912a98a327a344bd0c68663dca3956a682f489276654ab8eb29625c4f8bf25a2e46888f08f17a5489d19a2ba28a2485d2664b4868d20a34ac994bcb7))
(br 162
(k 9 33 0x9702088f2f46897605ea72509ee484619b10a62cca08670f608211e988204a92ec539711a222c908871ee2fc598c30bb084650bd26217a50951282344369a602d92e2cc3f8fa27c17412d9d2665346b9572da21c9f0f6156a99124f4088b30821d62f43e8692a425c8fa624b4204209a2328c30bf17a2ac6d05d9124c45992d0a92f4250548ca4d86184d8c32f4a109725a26c509c6608be86089f1562a54d0816245083e96e0f44848f0da0949c97202ac692569d88b17e0ac1948f9762e4a68a9082284c125a24c1293a0822b26888929a2e4548a2082156448a132213b1423e87b23e4092d1a617a478150c229c2889f11608b154690a130c544c89211662fc459b126230c790bd4e4224409a22765349d0bd624490b913629ca08bf16630c5b89d1a212454ca10553043504b8870ae1ec59897a9e2564f89b1c66089318629c3c8b92724b44599204984da0e13941c8f2f4718c31662aca117e082a08530bd11e3e89889b20e0f47b94153434cb911b544285210a20421742e48f2042f45d8b31723382fca90d41f4d10b32740be5d85d91e38c6189f0ca02b2847d2ae4b42f4ab11b2749894117e19c5989212617a2848f186274c909d15618f2ec4092e1767b88b08f1cc4ac369a621c22cd70a130c0da5093e0ae204d109d26c12ea789f13a2046485e9365981a92d07b12cbf0812422a54108b28e21c22c6d38c534b930445)
(k 9 35 0xd22ae2766187f0b747c284e31762422043f93d41c2ec5d29a608a306693b2044e97120e26cc88a754c2ec7d25a24c2864e8f605093e55cc12e24b45999209d304508e332229d1b05d1e441cab86094626c5b91b2a64b4188a73440d750c810ae23c27d3b25a26c3dcb70f230c5389d2e40d22e8a69829c85c83451f25a4e8a70a125c55d7313618228d39071a3e29c99127266a38ab871a4e5842ed1313629c4bb1e0fe838458c12847b0b72641ed1f2360da71838b620f6288508711765c9991ad4c4c886baa225ab8859099434182509a21822682847b1a22e47d09912413a5d95d23e55c269711723c82847b1726984e92d335890cd1713245b8b905993a2dc8384f0a123c2e4af12e324718d3304570a309d2e49c83d8d71d64e45725626c3c8a70c1324838d30c12dc1eccd1a2438648b91ae2cc4389924c40810453ccd8a69687d0d21343f8d31424ac1fcbb14e47c2653911e26c7189309341c6893e023c691421f45c93a0c4998811c66083487224c284bb09e13e538d31923453b12d0812dc47d1b276132649711a216e49c1cd611a63dc3f8a31c62864b51f1275ac4b95d03493a8d84c95e020ac238cae9671a6228710fa534189990454c4a1031344c11332864985c97316e264688cd0f710e60a720d33050754c1728784e95e50c938d30389425d89395d13e8f82ec339826b84c8bb6442bc7f14e26c4b4a31570959828f8e61135ed730a14344981a427cc12844d8d308129c2689301e9428689d8e68382cca11761c66087f0a2534688cd4e4c31d40c147c8d8c912e1824ad3120483939136a08a9))))))
(br 157
(br 100
(k 9 29 0x53b7a9e91f46c47d3918627c46c670a7434a385cd1f3dc484771214b43450f1f60ee8984a88d86194a5389f28e8c89c92d1eea182991917615227a9094e0ea4087da8e2428f93111f3444bca117a2364f4c50af21c4cc124bd1dc13ceb4942748d9190a71894bcbb11b3ac688af186488514a911914c5d85d8ee236464eb087334aa96715ea0819ca72b2534628450a7334a087734e51c9989289118aab95313e30c558f714744ce305e88711a8d88999e16ca392b0eb47c5087721e49c4cc8f93946446ce314e3341429c8ea0812a45c9431d629ca3a5a272314f721a13929c7b9552bc0ea96955274087184a90e2674188751c65a42487734214e578629d60e28f866942929320ab2a69e8628939767189ea362aea68969852ea55ca691b2aa51d0d13d46411e19c912a62e4368992ae3a8a899a12e1225d8aa2a212a9e9475a44b44f4bb13e30c97953256544a38719ee2e44b50d10d464be94d19a528958f718a87862427c912fa51d61067204509511a24e84e52b2822ac97862a5a464eb05d8b62f4128c528e2a44f451cc33ac679b11a292a0e11f2ac514bf18311e28495a4a4f44a8c317a2cc5795927547494559273124348d95312e254b497130a0e44351f2de3dc1ee9592f28646c8c8b315222c3388f2ce25d4509518649c83a1e11e434b889d24451c929452364bc4951f15413c8f94513a2ac9789f53446c979710e653461a661422bcca9452f4bb14323655c298991521cc46cb311e13c1dd470bb41c1f83490e226338439863125f9c615738c468c35d410e598af156114a28f7504c1)
(br 94
(br 166
(k 8 24 0xa388d3dcbf87ba720499a68782bd0f2dc5dc3a9561ac59a3e1eeb18cf12e15634c4b9061390b53a460a3e618514a91662bc4a8a516a5446714516a614ab92729e1264190714a5fc4e4cf12e6549ea822a22e699a5e182c292f11a504ca889254328514ab23c3dc54c938fa9293d12619c5982d90f266544a08a08c2578578833ac1cc3388924a5481f4b741c41c5514520e6185092f0aa30c408a90e65a815ca11125285b8a8a5e2a2d08b1a7a49c544af09333c9996712f19c839470a12662d4c33a4bb)
(k 9 25 0x2ac44c8f1ee47ca496912243cc68baa1a13d2ec53874a3e4cc488f71732d2a1899a7241d530b724a3dc9e94724e19c288e920e6283053d18d2446352b0eb344585c912b5d49c858c8f31463c8fa1a978978699a528625caf9332324f4b9a8a296aeaa21d21424789914b2d46884795e176608ab8e66187588f2662045a96317316c2a2a2a1e1a64c81d5a111e2a49795318a929192620d29d25d8611322d44b8d3434514464992442ea0bb0b551465684c68a292a15e61912112ae89291f1d4599313041024c89116a4bc5d9311565143a8d10c523c60a5ab889e951139344c68ac8f70f74944c95d2a2b088fade2e42a2ac92515e86868a3607d544548a13a4988398f729e4e4ce9852ba5d4b893130447c688c2c489e8438c12ba8d9712a218a5744397547c33cb517232e41d2b0549071f64c4958ab58c5b82e97644cb891930ab08b08ab16e54c4987326623cb88c53dc1223dd951632365da1a2ba24c5ec8faea9c85d8bb97f2728f8fb1634ac224c10bb44c44c21d1f59cab88f9ee41d4514510727286860ade96a822365b9772ae53c9c93125633d511453145dcaba1e1d2a38b1aea3dc9385485098a20c5a867102928a087ba4a838af12212f544b78f71524cc3688116a2bc8c93225e464a081504a1eea2982055a8e4cca9a4a49c338811a14c4838b91225bca890f2323a8a29492ae3acca947262264b08b520e5d4608f715ec68578b717616a488a728e3dc939071d23042d4305a118a12440a4a4650d0a9059a825d840a560d24c87512551c2d4959822e4899190c35145150f11b1d22655108dace68849d254cc4acb09411a21762d9190c544c938471f62cc5ca5e18a2d4baa6224e23c5d8cf28e3dc914f57d))
(br 160
(k 9 31 0xee5d96a2fc2685d2dc8d8552a20b52a5071a630c23c699721126682a4b7236aa84792219a30c5f8ab25a24c599551a623c9505d92e1b43e8350ca2fc7184196a16aaa8a2a5623c5c92d1221765984f8652621ac718351162689e87ba8a4b4ab1332a451445304514e9047a8a3a46108311f0c623caa8aa891126286959c69e97104aa9a9c89ca1a4b421a5a9554cc4e49590d33c12627a8f8baa9a27e678f721a5a95d54433c2bc7b8a919a7193e18425c174aaa3e182939611d241c16a41a3621a1553057d1864e47b922272978488b5a3e9584892b25e47caa9672669e88696324e9698a4c88f95d2e22cc4aa3e2a447c870c2584488971ee55d4509559c83897a863a4a7949262236266a2aaa0a915e4cc4baaa33c449630ca2acba8eb1d22445ca7a12a4c84493d0b32ec5c99a28a58cb79a14ac38c254c113e204558b949c1c64f87493947c1cd452361761f4ab0891842ad3d08b1a60b6669322367584c91f0872cc9108f98244c4d05b25c3a4933141764ad4523650c55d1329253c25d3d126236748af48418259cc50c52ac2486292e244749071321543049515e5550d2342d402d244bb15133c1265d8ce0e262a0e5ecb494511e2ce698cd12b1242ec959d648438d2d14b13246c4b9271769981c4b192b41cae8492ea554b897b2625149995711e484f708dae28f8af03892129a1766195f1f652cb197513e5848911f23650c9892d2ea4f44f94b38cab8971d61762a53311b2fc4bc9595729e41cb39531f623c9893325a58c869ee0712665d88329a25ccf12b23e4c8c68bb5543345d9213142a4b92dc23e548670552ec9395112128a2495710d0a947ceb01f47717e2c6349764c4a58d316649c5c8a913224c4f8872d45155513d2bc49d333a4a5)
(br 166
(k 9 29 0xca19a2e4458972de2cc558af2749c8a10aaaa641c5b8b923619ce327a13ca38e9126184a88499a60af0ce1dc838ca184aa8929d63a46684f0fb21eab8d310724c35e718eb2a28c92d30c27c609511724e427d2723e7b81024ea4a4f4a886108a24cba88fa72284cf06793e13e7b95123e4f52f10f0b9a8a4e47d93d2d2898a2861ab2a28baaa6434c12d65a4b39430d32ce8d8e32924f51f11b1615153326211f2eca28612362849894b2ea15e2a4398ab08146c3391224c514e3254254b4a4e2e61393dc4f8608eee296906759c938a116e978a3a0e12725557069a261424c43353d29249c54aeabe86698d31241c5095d1a25a498b5e0e346c2ae899af29654c27a663ec2744f8a947c498279ee1a255d390bb23624cd30bc9a693854a0eaa812a9e982524aa89d19e184c096107528499044a3e7481dca79820ea7184f9ee184448719564f435a49cc1156a3849cc10f225c308a92e25782bd6133413e549a209e554a109f28e53c3089927a5848d97d166554999a61ee6784f89d1a611e3e8479521523382794211e61816c651428388383b8fa50c548cf60c4bc7b91f19a27c4e83b9565b8608a91ee49c4f8ab01a624508b713a578204653acbb4948d06195e3ac30cb528a3445cd0715616a678b9107232878388ab11a5d85d8e32664f46787b9565144f9190e330c8f86891b26619c87866a3e1124e8719862e4278a999e12a1424f8c32a613e1c88d2324f427c892ed832dc43c619a623e3dcaba5e18605b9868f9550ae19c938d326243c34c9f0508619125b86724e50d5120e5d85a95e2a69986191a22651c4692723e4e82ecab4f44cd2f3a4a5)
(k 9 33 0x13d25a18a4a8d26144ad751075243a48f8aa98250c5bd3920ea988f8a9a5a89811a93aaa4b53313d21a4ad2f0879272eaa999d19a4345faa221a3049ea3218a21e8f88f91634c34ca70b5244224af18227a4bc9d139182574e330c272938af2263a46087592a19e9987ba1e2244cd2f10d47c47ce31755448c93e13324e719a11331c64ac6986998ab086192d2e2c186283893e558aa89993e4085a89d33c304af14e266304a113314e4ac584d32e650cc188127a35a719ee47c44c998d317147c9e8eb256a98be8a109d0eab0b1209d314334f715733c71897434266b884eac66aca590d2fe2ae9e91f4bd250618e62a24f49591f3acb789299e49c2448395224a4b883a3209225c5489f3343acab04f912908758d324a49c4092119a284b30752bc4ac51d2510e114a89532aa5a90f11921a544b78e328a224264a915e4841dd252fc2ac508f724a5741c50d1c6514a88492ec4bc30d0734423c13c4eaa6408952ba25ea28671530c45491222c1c44533a1022a65493e5d457d2d0418e20ee448a221e4684bc894841dc8695325a3c833c773444bc3b8792422343512b47c2745d85d8f7494338eb25a53810238867883166b08d238cc88951a21e43a8a70eec489286711643c1a85a8e213c7592d30c24843c408e619c4b92f1164c88f975092464a1aa212e2ec4a8908792042d5610bb434a98e311a2aca104e976334718878e3344af2dc4aca39ad26622c8f88fa1a5d45154b10d2d44ad551511c45455d0389265489eb4223226640b0227a938af17d49430c9292f16e43cd695314b1c45455d179554495570812357115128e33caa8af122134a13a4a5)))))
(br 94
(br 138
(k 9 36 0xb39933048c97521a1825845d8ab11e28c910d30b6a3851cc12dcb4833932232a883387d21a3ac208731366452507327e3ac9c9a716e55c9e96118f1ac6291f4ac23262c7f2d218230c5f89312a29c5b8a316c208b321a2641904ca7e4e4af8191134348d9692a20339821789b2ae2e6599512bea28609510b32dd4b09113155d530d10b38326096113235c548970ab2448f05491e226558f714e1224c92b07328c54d512961663a8ce8d11325b853986132758b6b88b90730bb1f446cd70ee2fc4989509230c8681796a176518a59360bb2dcab1a916430c990bb54435c5b95128a26c8d8ab21a1ccb91331332ae2dd1325a6b42dd8d16747c8c9514e441c868bb0ae1ec6087716762c4d8178a30744797323657ca58ab2442449c85183498262ca88471ae5156717e4345b966a085b82ac8f12e30c504951ae26cc11590d2234b30a94c4868b90a9674504410c224e0ceac99534a6c4d39252a646cae92b2642724caa2132b48791a22282e45d46758c618c50fa1a4c399727e5145b90d16a1cc7b92723655c758ce44c5589727a08f2a4bb0891632a4d750433ab1a562c620855844c225395cc4dac615ce886b3562c6958b19ae60816c1d1564882262c29c9822648392b1ae705730822e648b4a0a36746997f05e2d41444554458c8d92b4c421ab195d0b635c2c660aae6ace89311d44e48c8910fa24cae87b0a354c929c713952c65d132a23ac2459d16e4c4296489325985cc08c5b38e1eed587558c2295717230c698b53a23acdd83e8ae688282c68a332e2329994b0ea55ca38eb12654416c549223e89298a1d62dc41d2b2e43ad390eb1522986086d0ea49ca887926225c7588a1221d64b88f1126884cc97126244b508929c23c608bb16a6188685491e1e46089116a4c8478c116e6b86987f16e2d51309727a19ca887911e2dc9c8b914644ca58eb0a624c538a5932494b363d7d)
(br 158
(k 8 24 0x19268844c68976b0892a4e0aaa686894a17649cb532229a1d2a2aa21922951b0731d254c2a51f2369585cd1f25a6b4a69192c249ca891b4e4494204a996a46c585453226b86243a99234cc892517365461151064a32156b0ab246ca292229a3dd750c92be9885ccbb15d2566792d2921768f8c91ee59d410c91414ac9c8d71222ea3a972236145565513145d5571523a4b538a62464947161314ac9693262369c9450eb31268c678a71ee5ec69aa2236315310d31f644c9f8bb0fb2d455a4e1d25044e5612d651caf95927e5a4a895719216d2b05aa36236a8b4a12e4c4d10bb3042445a88daa223c5d86b9025143dcc11a251c5c9075242ac49c35ca911e51c64ac21a25d9910b319229454a8a3152506d4657d)
(k 9 29 0x1270d326c6b8750911cc7591b125182898758d314d46d1f05da9a23e9589129447cc306999e29c498c32aeb18b185a947534368c10608e6ba85342b8812d4d710d1d452c304bb4944881cd250a75145b1729982ecb8949514d4841ca6a8a1255d2ea16e1565d98229296847d4564464cd49ee11f134a11951915d47505ba6655cbe96d0ea574a494314e6bcb48f720e4b5610951612d5271271f69885d8a3a3e6947b8752c6958608b54640b65d8cf1a625a7b8a99592828f851c998f7224519893225a496b4a16716e465330b55f467907132624a18a1262564971331393dd2717518464a1a2e64349396908f93321a51c0c95d2242dc998c2a08c913321a49cb4b4a4b42259114d25a50867a6221a4c4752958d0548eb12e28d4116321a99961074b1e4cd2734a2c26492b05da1a8d8648a088a8f851c5d8c91ae5085123e928a99131921930bd0d11e34d710912721ee96848a3e514748b72ba23e5046124a5989284ad1f5c53131423c54d1f17d2565b8491661565a99105d92ea08eb14e4cc67a8a47c4795f46c16c47cb54641ed75119264174910bb28c122ce98f0e66984c4bb49c3ad4b1194e434c14652976282629315745b4a2855aba584489ee262326a2aae16a33a312a697635c5145d9ee2a6698c92c2928b8893892ae228845102a48534752c65044ac7b94a33c538d718f2c2628c92e551)))
(br 100
(k 8 18 0x18a2ecab8678cd1768d8479d651c0c49933a49875a4a2ae2f23344949b236478ab132674a109e99a754909455444ac689512721a43387129e4f44a92728a2668c9ee0aba66508f70a2264285753044848c97924a44cbaa0ea398d2f246433490a66344a084a97653c1769989b08f335251250ce3dca910d41c153132b09434953d0a927a48827ca919a61c5f8ab20e4e423cbb142345130f749c4f413aa68994cca089124e5d44a982968305253dc998599d6304c69512be4f495a8a1534947515f3145c853a361d644cab0339766787b99a2651f)
(br 160
(k 9 28 0x15244a2a6544887f12e5d44d8d71662fc4a87718613d2c28a8b39121fcc105aace4989589b16e59cb904496e49c4b891126ab85d89318c6545ecb39711226b48da2a4345d5451d2124cf0b92ce1eeab89353416e5488f98241cab8d31461fc2496712e0e90baa285512246c5189724c938a29ee4f5a904b963236134484d71d230c930d71a49585492b16eb889113d3057d05185ca9a52ca29072d5511470bb4f5490608fb31653ca68f755c4851f0cf1ae5c8b0a5a095454af91f4349594933414493896a1a4649098f2e621a3095109f1462e51f27a46c3a44f93d24e41c33c7f16e1464088397e25c47d1b2ec1d22ed1f11f24c938cd25a25c7711f11f1dc9684f9ee55d4d0cd25a31841d1323e2dcab08d8a8a8a8f9072c6958b18711862ac599570b323c8d8772fa5440ca388f728a8f8b5244a5113113172514a790d17e2cc52ae64849591b12e1a67482fa0e14f27c498cf14a2ec77093173484f708f1722446082f9563a4224b70bb1563b88683da8a244a50b746c5152b11b4f41a4cd47c166558cf524294669151823191a115232574959131dccc84548f17222a488ab1135f47b9192360be9594d2a23346b92616a16e528c52ce6749689ea2a8f85186692623eab88914331452893a5ac582acce92d15124c66a2a534958b629622647c654b54548d8ce94625c31e8f99a22a4888f9ae11e968668c618452a1a2364ac9392d16a5343dc6352499)
(k 9 26 0x1711490cd2264552d25622a9c88d5841dd7d09d24a2ac8f1472664794f286928632562449f9132da4649c98d096a4a465153044b44899129222a7b92624a28e5583a91e5b49c98d2844955111347c0c51a62d5611023349333230451d492a22729691f4f455cb992b574464238b712e26c8387711f5fc55d6b31a4f455d632721ee55d2b24e25a47c8a9251e43ad1301ccb519a3a85924c4f4669391222cd5112712551ca891323e4aca104baae4653f54c16a28cf713627227ccd11530c5f87b8bf2444ba1a09fa8e34c478731255e475897284434b092624455d130b0a8e514b894f12213ea9a66171494488a1176ce98d0934f417e3ba4e21a8c84e8a31ee19c4c85d8ea4649e89131a28e938b1a0e0ea7d8a789927a8984c9471472850d4b454cbeaa2152344a895d36628eab93d28a0e669861976232cf89d1454ac28e2f8ab8e6558a28fb156bb869a2628a52c4c99b2ae3dd3309e9d275a3e5286b88f9422a412a4f45aa3e46c969821123884b4b55842d4508a927e4f4cf1751844e45c89b20e50cae96134a674938caa32a886b91f2742921f4c109d30c668d319e0e247c868151ee0e2188ea2c29e83a942184a8a4a0cd4944b84fca18b98d34ccbb27227c4c899aae46c759425d454cf712a1713042867b91b2663acbb19a28a5c4328cd35c22430875292ba8a292a1715cd3917912a6886894b2a698a3e0ce12e3a9391252ed3d05d91f51c6b86519a55c3a9210b95d42e4f712e2cc2728fa360ce838e92924991a2624b48f8ab86797247cbf93e11e758b0ae625a1268f9a616a508678a30f625a2d4d31d44b8b30d128e1ec4791b132b88ab1471ee3acb70b733447c28a8fa8e61854a7a14247c7584a8a14b4a18999a646c938b9a0e25cbb2954d))))))
(br 74
(k 0 0 0x0)
(br 103
(br 148
(br 146
(br 108
(k 8 22 0x7b13a598a59f60fe2642ac9d44c46ca31a61769985da5620e1023494a1151841e9450fa6442c9512f41423d89d4c4294d10a514e35c5e8fb15146c9f8c8a964cc668d30a52cc3ecc387da3647c699332ed53034c71142228cd1761545288f20e47c9f01c55119a2286910e23c4e8a8889869142308bf1921955d3320e22c8529a25694244c4f92b15661c7b94b1f60fa5984c9a615d1843994a15d325990671642849d1152f4c887d9134c48f8529a23564fc9998d1ee5dd5107f55d2f)
(br 94
(k 8 24 0x1371fca39a62b22045b9525a4ab83f92f31c1365691b28ca13621cc3ec7b87306134c9c8698671fc2847da2612e4f8a50a91331b42a4698fe55c6958454cd70638592b2508812ee2944f8691ae55c8f9060e618ea39862a628c8d9b118e4bcb493f0a917446c6b0a33dca28a78ad2ce294399611069d93d23e5d8308a918a2b4398bb0fa30c5288112e28a3291208127246da53025bc2098529e2942a53f2b20c4ab83d2d25f4a2ae213928a51c8d9a62e65d97718647c142698bb26627ca30d34bcabaa20fe28c5b8732ccb092f15a29cab8a50fe2fcb394b1844b87d28a27cd883d2a20c426c491022ccc9057561146548bf1929883dd7323e55ca593b236294448870e620cd1)
(br 143
(k 6 15 0x14a33a8e698b72d61424ed1b0a1434408409521529f88daae2a2648698551922745151b27eb89310c314a68846d6b2a64ec5c4d318627a9f9571474c4c7)
(k 9 30 0x1a404fac22dca98cd2b234a6621c1ec6d1165481c58131c15a1a4369791848d06d1529e83489f18ab48389920c91c65489a07116c6285919a2a4269121523254505494512e2cc5b98a3dc328bb1062246484d092234368c30c459cd114a0da2ad575742708d4ed471161a44e8972362965741b45689669869869896b584c9660d24bcbb0518bb574ab9ee14e2343112b644514468a32ae4aca98b30f65482ec4588729a31c3e8a32a44c8ba2ba12c234a798e67cbbb3261431c3f9532262b24bca59a608aa285d08766431d912665289994518e614234a913255c5989794614643854933174624d715d294b70c2a766487b844a266145190716654c6989b43414a619a20a307f1b5810fa6145985d16e2ec4e8d1192a884e85d28e1a131c1e8973025146d0d2272132258cc8ba534d305d334224ae85d5845744504d96e30c97a1a1865748d92b19a12c2ba348b25d813d5910d6444397f0ba584a385699a514a50f76142dc22c8719a1fc1147d3021761384b13616e599522a630a529770f6a885289b34444c44d2f10e514a8992b994216632414f104b708f16e4d999284324a50d328c328bf1c627668a6215a16e18e55843a765086905b1ccc087f0f7274534cd17e22c266669660d71eca315913b2cd5705499a4ed1b12b156718b88c730c0ba20e2b53b13b3346b8b744c9b85cd674bc41dab3324544cc9d88b18627c5fa561ac4ecf714628ac3866a7e1732851b05d3ec3347f2ec534a29512c26a4c697d035174054d715a4c4b88651a2154648120668c31b45d98504511a4fc8d9571246388aafa5e4548638ab99a6647da9a2a2688c0a624eca101aab2268a38a399a2ac5189718e1564191b3521462ac5b8bf4ac5d8a758455cc91071921424b8a319a2a866ae2d68a282daae3445392b4f481))))
(br 138
(k 9 30 0x15d0e35c45051b10635cd4979081174a3ae64acb682e46295d1ee334308e35cc958a3089952614ad584a88b08b9a5644c2a495881614568b91511649908113227eab9392e250434b0219a3dca09671ae5b844ca9172544838c33022dc71a1a13e3dc38ca94c45647b9f608d91a23ca389f20e714c08c31eeab8518a9302d682e9812b4a886692f14625c24d1b20e3144683696e1f42e932099b2a2a56131a3ec8994f34a46cd68a7ada5148107b86d4e5991956146044f85d1f62ec97a1a1614ac6147b10d51c11a9c8a321ac082652b204a282287a0ba19c8f0b0a0e5d82c8815444e4bc96119a6b440a3629e23c4ac8d9130965acab8e32a2838c335a25e8682c946c889c8592ba314e282c932434599061466b80a84086a1024c84b28e1261295ab98ab92f4c4a10184936b42845d8ba688a79952724fcab95916e2b4a58e30a12ed4f26e34c4188395a62444d391792ac209b1322272308d72e251c9f89ca960d271883aae2e850b5a0d216e9b9f61c55845110d2c2a08ca97205d2b45d9a29688390d0ae91a5c4c28ab12b264538439a627c264bf584598468592b42b4fb0ae942988af8839852824b4a296d17b0d4be9ad2042c90d3221f498972146689b20f74ac44ca10a121c6288313e2e6a38959ae27e7d82288725e314a38d753c4ac35d4f25e5b8a998f1ee564a293f2e6284b308759cc08584aea9e9688daae12d2ae5cc618b94bc508d32a26247da1a2c24b4998fb30a9b856863c5b584408190690bc518d10d11f419c9390e2c26185da361768687ba6e838b088daae9882a4be816cbe9426993f29655c18463a5ab088da8a1429b9410611a64ac9b8509ee13ebe8c3ab22261083161428cc9ae21a6236c2aa20c7284c30b72cc6884d8c32ee4fcb592d2a6344958b715a57c0c82f0a13dc2b55126e28c35ca9166504bb4e4bd)
(br 98
(k 8 24 0x6d19c5b49d9572e62da1a6b0a0e4c55d067174c284c90743419c698c714652c8f13325e4ec8fafe1472852d28a1574ac4792d6c40fa2844f8a71863345585e896838b908728c2ba5e9411520b41e52d0920d4ac8390ba4c86391a1529e85eaa29c84e84f897a5638ca59372663ec5eac247cd89851394b44e5455c40fa4f4711a42e9211424c4a90e629c5c89d14a13e6684c9862f47d83289c8bd0ba4346927a294989210da6987a186142434d3256694ca89d10731c4e4413622a4574512e21329693d14712d4e4368bd504908b214508d284931132c252cc0a56272a89312421164e45ea7a2424c45d0690b266a3611a2845e8509324b44e96e1422dc5187d19a51428c4c9122944b89d20c19a4bc9916e6b827a49a361348696d062514b885d24241c3e8838b6132968bd262284c9)
(br 162
(br 86
(k 9 25 0x21c5e8409a625e2092659ca39421cca7a5e29c448d20652a48d11f2366c8409920a7484a511325e47c5292d0e6224c71212a24bcf70a5102544508f20d25b890a760416153906d5e447cb694d27224c368793522f423eb6822a5e5ac9c879121614a11212242f4d90bd192365510a91945d095a5e504a993b1861528f8d955c114548c323644ca084112d484b6811cd31945f92b41c2a65087b25e30c3dcd70a56d4d88469724accc8652e2104a89391a25046c86a30a2f4d894b11a2a45f8b325a186ab82fca556c2dd8f23608d2844383d17218f184a50a11c4449571a62a434c6d13a4985e9ae07324d390229131ee30c90942126b8852a5a2f4166229b214a1b447a821072a4650a51e4448b71a41e42d8689b21ab2222606912635c5eaee8d93915f4bd3d0528a92961949698517e32461172224698174a125a3c84d1214f40722285d1422cc968bf29a614208bd19252c3c9b207b2f44785d1064f4438f718e2243c8712423685086a274250d30c29a6a58c736e3dc968485135bc5bc5591b1a68382f4d32ae6646485098e504b8aba4e43642265086525e5e8711125d8908d10da5c48f84d5e44e8ae863a42186698b317613e6c890a5e024998c28b728e5e825d215042dc6d0bd084691211b2684698bb2721044848d4f455)
(k 9 26 0x2dc19130a3dca124210268a0e47c4845e96e1a2d8838907224bb0b70284a52eca687128e3ed8916627cd90508bc9412da4c48fa9a5d8a6a8e639711ae0c72845ca7206c97311a228a741c369312e227cd30114bd10e484718ab0da0d4a88810e629d0717e2242f4448ab1c61cc468712e222cb73622eb0a26c6893127a52c1c9412ae1cc3e8871662942ecb913e22441cf702ed070a64f4558a507a2289b13e224d31073644f4d716e47844c8f12e4b4ab9311ee3644bd4d2564f44e8b732432452d1b27e4b4ab96d096a26564bb25e47c2ec8913e30c176bfa0e38c614d310751c25a52ca130abc8ae97128225e3dca68870e62e4538b327a52c3d9712825e85b9921b4aba7218e179534bb1713dc689392ae16e6488f9b2388aa16711ea691f071644d493d26225cab85d9b235c35c294711a68d97109d20c1ad2b0ba3288383f85991e11e32838a36294bb11b324325571073125b49e9312ae1945354710e12841c9994d27a2fc7d9a311b5ccbb1922ccab8649c6db85343289d8e222c508b314a5d85299255c71afe20e25a2849e9312e26c43297655c6486a13341c9f0bb2dc2dd2b06527a6b827c9794235ca3838ae24ac23d1f191234ab94b1a211e6493d4e4a9))
(k 9 27 0x226a69210e26a4c395b0fe66c64a264ec9f93725a2265b89daa621cc894b17e3dcad02519c1a48f14117f236152a0a9a4ec9b8a7a563244514d22699847d4d27e4ecb5b1215a2362dd4114d2eca31532369e86493d2664ec9688f0d220c534549762b8c48a0a7656c2857f26e29a9986496727aa989b8a14ad070c695a5fc2b4a325623c9f2e213d2c25d99914e5b8cd8ce30cb5aba14246c9931627aa388f14f3165e4a398111e839331891af146b0a5a2ba1329e87a1764c4689591425c4bc92d17951ca89331646142ec8991b27a4856123e4c4c905e97634432b6214e071584bcaba4c49f1131614cc2265d89e49c9f94b1c625a7d85ea8e2b6c79371074f42ec6515f47c3ec9f04f4c54d1331b238c9d8fb25641b4a12d1c61928991f6945b89d92f22654c8f85b97a5d86908f28e4f85cd2f1a65187d93b1766645e91f3124c571434ab89e86684bca15749911f28cc5850895a768384f5073244bc41cbb434264584598bb574d90b717638c8d8632562e9b115727c46c8393d2b42641e4ad0c227cc68c92e228c908d14b444c9e93b2564347d9062fa13ea096929655c6c8c92b22dca893125646c664ad4cc266b9849a3625c9b91f13320ca58fb1c615313c9099220e2f256aae1414b4508d927c26466c9319431a4ccad34c5844fd811a24848693d1b24c438d5731e47d4753595)))))
(br 100
(k 9 28 0x2725e8b9a36364a892d122464ab8398b3056ae6638970fe564cd0c75741b28da962365389e94d3ec4cd2111b17a938245132f25449e97b24265cab87f11e574a58fb2ac5ccd39a2047936638910bf2cc558972421fca58568d93325cc5e9611424844f48cb4a4c51b1932422a4fb0a7a3623656aba20e8694a2ba4b45488a2264e81eca592712e4ec68aea7b81d48c8a7a3644c9323e9582ea638cd0e24345849917549c4349725646c4889d1d42291f2628188382f29d8ea1134cd2d0754644885eaba3dc2ad2b098a9a7daea20eb682cc7d8d95d48d91f0e24c49c89140c364266ba92125a5648998e334a09394344e8aa0d91520c23651b4cc509892ae4b4559032564841146c8d147c115470468c2478989614f42f55105498917a308229713643657d27a544ad12211a2fc558b088d13e6c8490ad5f44793a56446c5c8b313e2845589d226a68638fb07344c4b89115a4ac5590329448423cfb3dd450548468a112e2a4b70d95f44785eaa25645349d25628e9093d14aa2857c2dd1b27623c98886a3e2c2665a12420f62dc35514b68a2aba16e9688fa5640ca6b120e2838752ec40c568730992cc6687f17d4cc2acb70b32965ac988a124e1fc8689d26e2ac0e64cc9ea26639361512646b0898d92a24d98b0964844f8a723e55c4e8872d63343d8670fe52c8f1b72062ac4386718e4dc4b89d0b34f48fa760fe2ae4ec9894b28e2848f9520ad2cd031032ac4f8b73ec4f50710327a9586c899a7624ec495f2d62666f45329e61cb184da422e616c7308f136c588f8af93b6f46b03d93b44c39a0e2262dc3995605d284a7a060ce15cbb91f13659ca3883a261dc4b93e0e69b8a394f4ac1f4bf1f62ccbb4940692cd3b2ba5449087717a28441c9323e1fc4b82450740c9585990326411e59ae20992a4b89f62dcc5)
(br 94
(br 190
(k 9 44 0x2a67d93f31630c5d94b37a5dce39ab1d224a448c531a53d612f641c2052b17256c1ae9ea26664ae89e91350427a27a9394b2c6b9889ab60ead5b121ee9b9691130488bb58525282574b49570826c889ada2c2a681d4812826ac3155d46c27a314914e44943693d2826351914127a2dc74947102a283dc5cd33494b496d25646ca695b28451c9285d96a5a4d594b2724647b9a2176534b49a513e6449c957142464928618b331428a1a17646c64d732b62045050d0d35343ecf72964e44952b099465711254c4236a293154412535c8113e17117692881244989410d75442d498a4e24a5682e98a1429c8ac9861f62ba69a8e0a346c9f8f71a651d2b12b1222b46b8a31362eccc87b26230c998b329a4987b8b534434d1952464452836a4a5d45685127234498889aa24644351b08f244244c52562a24c48daba1d220ec8a8a07b4945d9ee15a49c494bb126544c68a4a365ec8c9131a24c41acc52563ed3d4ec17344c9b9762ccab85da361763d8409ae1a6a38b99862aea58b99ab23624c5ccbf9992d29e9414cc5845cd131a61020c8b990e52c8d8c8a8a4c4a89371741666c8a920e30c6989f1aeba851a5614114229d7310e4f461889946744db8b30910c49b94b25627a8d8508a33445cdab2a24c5391131a616a34d711b246c5095113e4c85a8bb2dd1511329a584294638a904b8d65a856976236a295f0c495a7da7a1414f507048a7a628628a53dc5855d0a14342ec238345751eca283d9f652d4713d1329585984095a29c2889f2561f45097118a4c5250bb13e1ec5389c9721144b89105b23c59822a3624a5ec730118c316d4710705b30c29c7328c58c518451b23445a8b90ae2cd131672962cc8d87b21c46ca38bb1a22045193d0fa4c52b45503)
(br 160
(k 8 24 0x2264b93706326c7b8a913b24c4c94b18a28c2d89b96309931c868c69d22262dab216a6b89f27214a4dcad13916e46c569374542d49b94514a5c48689f29a46c5c8d715a5985b94d226ba820ea2a6631a4c4b49614547b88ab522364eca496d5d49595b0d4a8aa888d9152929e88a8b757434c5498a2622369e96121a28a7489e95a52ad61222c6ba8ac96a0bb454a89492e25744ad7520e29ec59375ac454b91ae27c2e5390352bab685d8a32b406aaca5a0b94f45d4b725a5285c8529226285aa9a43475584749312925b4d392d27a0b6818c516751440d7b0754ccad87b1152ec958699f6146c58b716116a2ec5858b6ec31c548b71d2868a2aa24dd47)
(br 166
(k 8 22 0xd924a12551cd11d251450819c7518627c790d91a4204890688fa0f2568b310d27c74834942544250791b231c5183d1764982cc568412a26c86c90241c4b83a9422e4551521f628e46d611d228ca4927232c68a89321452ec494a1125344c68a95642247484117246c8384498d584518991a228e28d5119407d2ecd908111e988a90b72244c9072c220e6188708f27c9c85b8972b249ca58fb28e4e4d10930fc4b4d70e65a81865d96a51c4d8b92722b43a85a9a2236a88b08aa9e86892d494b98d132a1a2a2ac20ea8995b23e6c48d85daa217651d190fb27c2364b5611a250896b1a102748b8a1a1769e868aea23e55c819512ea5c4a38b74c4a5)
(k 9 30 0xd928e644c985b8664ec958f7514345d71321d4264c504d96e1132dcd91225cc4c9673ae8a8b08872ce75c51d1f5d4a8898a3228ab69490b7226114a49194b4176455c50874accd98b1f60c2229513ae9288a9512ae47c5454b2363ae5b9491f61c547c7b9514ec51cc34dc22440896892ae655ca59031268a8a38890ae1cc688ea2d84c4748bb1ee529252925448a8991ae4e4b30cb8753064888129e5a48c99112530657ccbac22bea89312b652c54431d3147c3153917536444d8d14546c16c5188710311c4b8b72ea55c5488da6e1372ec571033dc5ccd31310572a4c70e8aea6ca2a1252ec8da922ceb6ad60a340c28cbb1d24ec35c4ccbb2dc2eca527227d0d0a99324ac9c8bb22a51431c7b8fb31609c1d87f0ba15c59828c2d94b09a4ad532c24389d98d2722ec7d85723e9b8bf0391dc28c6728a0bb4dc6c94519b21c4dc9b18a4544dd3d1374e41545b23c27a4648f0b6a388a9190ba5845f89b16619ca29b324c4dc5d89905e2cc2d8f64884c96e11f0911533ec9da4a4e49990324e44c8f0ce644178b490e53c2d8650921044c91216123c9ba0e23211e25630ca3494c694908f4f4b68a892520e525371711b24549e85923e41c44a5a11ea289b8f62dc28ab08b8ac64dc3d844aa25b4bb16110e1fc538670ea176479450922dcb32042ec514813a434c7d9372062cd0d0c705d8aeb0a2a574ca9b528e49c7495b2da5244497509b4943e8351222d8b508f1860c8b094a0771ac5189b0f64ec7d95b23e2c29590e18e30c8698a102598959455445853728427a8984d976514514c327223e9b8fb34559))))
(br 160
(br 82
(k 8 26 0x30c69a3e635453162acbe96120e53c9b9312b65d89e93b46436563133664204ac8a93ec23e365451024f459c8388727a9d8cd24e898a293146c1762b5454fc654988ad28a81847ca931428a7491905615a4c96108197f57d3d1a156c2ec519572064f849ac627a838b098a1b22ed271273dd5d1511b22e2a6851a6220e998f715d4f452d730ad40c27a8dac613e93aea13344c818cd1731f6b0881a6252c4f52726e55c8ca8e2b63645151f0c531c7b93d10208724d3b11318a47dbb1450895748194f46c9ba5623e20ea29672063dc5154f26656c62a4218e244b094524e2c26289ea3e51ca6a5a1122e62dc9d844a0e15c5c97623ca389d9d21a49688392d09f47c9086128e2fe74b1a13e628668c52650d)
(k 9 31 0x4989a3348d8518930a3244c50668ea514338a31761466296e18a34862ab209a06606a2f8d7051a665d91317d46d150ca3341262296e126a6830a76524449521721728a8bb31241cac8a4ac26c853c9307516e8a8229b256c45447a8e1f69d92b24e1268f9212da524ad09f3a45242e6898b30b31c4ab828e478b711c8997f25635c8f9574f40823aa5a52cb51b25440c55d0cd292308ac91a19926646cab9712c24649594b2a2da8d94fc2dc2baba926256ca8caab226e23d490c31dc5453f0754b423e89a8e49cc50f70311ac40c24d6108f4f459a262068d89e85f50d2ba15aa793d40c335630ad55c5cad62c220631d132fe46d3f26e06ec7b24d734644dc9c8b913e15656a3e2665b84cc8f29e21a898b74b446c81a960826ca2a16e13f4ecad9631ae5ccab9032e2364a489f25a52c1088f2d54d2649ea7e8d9272b227ca38bb13d4ac9b859d3d1c48f8b0afe4645fd512e2624a59312d4e282d2421b22a4e902c281a7a47c9f94b2e25a9ad2925dcc482d1d24856d0358bb28e47cb896a2e4a48fb1d29685142e5632fed089b1ae2643e85d89324e568e919a0ca548e48cca7a5241c4cd5f54d1330d74f427c684ad1d4959450d72dcb68448cd4b42ac90a8e2fa4885c54d25aa583294929a1869e89a02b91e27cb50420542695216ad683a94725a938a3ab227a1d56b5d444c8f8ad2342e44c8534b517e6b44c8d7224308cd1d28688189f1ae1f4328752925c49f8bb19a48419a499271764f41d87d534a585aa5a132868a92621ec4686109a3a4451330b309f23c838d70d3166518ab1ee25a3594f5844b46ba1a17e334c310d1645cd192ae0b555d1b09b1526ac4f8ab1a631c7b86b1462dc5a889966388488b912e5cc3d90729e2fc8d8ad0fa3dc5188d85721a27c5d8c72cc2b44c8b281881856a36438ab91927ea585da6e2069884c86b0cd4f45d85c95a21d1f45481))
(br 166
(k 9 31 0x4f90230c5c85196e0a10892052507d3644e8b90a11121c46c91f29213a408d25d8b09255642a4ac8274a11521852526228c210a903da662e4ae8411525d8f720e49ac67da8a4dcc399927e5ecad96929635c6695717247c6c95d292292988a4a4ea38176d089f284388b323e3dc9e8890fa2a4590a108a9c82ec98898a8e35d250e9152898930a92b626c6194719a35c81236365710a91250c257561102568928928cd204208ad0a9184651330a958cc38a4ad23eca591f0bb2dc2a46114b2361528193b2fa41d4510351c6c95b4842dc3497107235c568ea16e1b2494329762a4514ad2721d4d103a8aa11f4c427d212e43083a9a22a4514ad27a524574cd0a95c5750d90f23345c83385488c9265689f08183120454a262c2868338d935c5852d2d4654868822e23085848991b2d44687d16e4b4a10750730fe2745a8698ce2a4ad0899025f42e9471524f87d91335c2dcbe95928ea58a4971152208a38ab16e2cc2b4a9185250a496a2e46b815092274209510d218452575194292d0838ae29c93209b0a39a6618ab52c898932ba1e43984f9d21a6548698731523a4cd1712cc52d070b513e4f4988b319a818970ab186184988d115234c338b323e24c34c6b28c1d49998e2265b91b03b054499574cc8811253349392126e41c8d82503b694ba93d1a2cd9451862ae4f48c92618e1a62ba669268f857d25146232d29951215d459d071a29695a15b57cb893312d28c2be50a0e15a328b08a134c204434a13a441c7499924c112408a16c45155113b4842f224cad0ae2742846715228c8d9511694349ea064c4484698651d25c51f2eca5)
(k 9 27 0xca89f26e69444cc69a52da4356111351c5fd1912d5c4232b88a110d5854917157453c13e81a1a4cc27d192261c57513d4aca88b888f98e274a48d910323e4f8a104f97d5fd970abad65845ad3d4ac5b8b08b52aea3854c11eb1ac29d9991f626c50893a8e52ca8a669285b41d5750fa34c2e88d19a5f47b9a52844dcc52ba5c42885a9224cc2d53d15254539063ac240c599c10a3a069e93f092ac2a58a3a662268c8a393f1224f52b0931334b49f95723e24a8194b5c44cc52d2b20625abf93d21a285b106916a334518868c7284968369221228f8594e4494b09711252a48c88127a36444d2d34c55c55ca154515575453a42c8811ee1d49695b2ea544688bf24e484a78968ba93e49c90ac21954b49911f18e3444f8bf16630c5c49929e062a88399634cd250fb4342ba698d92662ad0710726c52c4f93726626c869460fb18652d252ae24c265191a248449493a26232998bcab62ba4b44e8d928a2a45f93614686883a06a3812525a23e9d9224c8a320e5ad631d211f11d5116356c4d8479a24cc7da7a2ba2844954732263440d512b616a6c89e92618e8f8c59461d28c85193d34428c81a4295847d132764cc51cfb2dc2e62665b94205a2d53b2ba2a44ed7114615249850a063421c486a3e1465c4d90a921ac885b850a0e2cc7486206b4b459a7a10d1c4748a211f28c968e907730c9100c57f4942caa22c25c4130a7a4a3ed212eca5))))))
(br 146
(br 108
(k 8 28 0x2562567191b1762ccaf88d95628452cfb04d852d61614452ba6646684d97a2dc189510b22c2508a28cc8b2438f60fb5753107929644d0d0ab055ba689855b7a16f44d3b34e53c3048719917a2c82ad134342a2a59a528a25c7916117a4354714b28a4356713b64c1e49d9472ee12c9b87f0c659c558a714a5d88989d4c452c7597b29e2ec3daba17b1d652d614f44c45853b3355307d1ad0ea508c52fa6641283a98209b2845528a2a24e8ad14a1026685387521c13c598cd15a274b98790fa4349f8870a52ec7daba0eb6349594527a2b4705691076648697d1642d26084c825584bd16117a53c558bf13a98a5e1747d8e250cb381d266134a283d3424bc438410a26642c85089b4349889893a1564087199a08a5d8558aa294164ad17a3049f)
(k 9 29 0x7185d8838fa3d8c310e1a2304558871325382695a1323a8ce8cea0e4e86096622c4bc5f897a662cceb0999d622d4b05398e7d89787590e22c538d14ac1c44c98a0151365b8710a913355d2b19a13630c438713044c9ad3320b74ec878b313229d0d12b6141ec20cb714e2644bcc50bb5542ac8731e3ac4da9e0ea4788995a2ae2b41ccbb34429c8986196e25ea98979a22764186331e61c44cab10e1766289b41c3ad514ec4793710661c4b90f23622c568fb16626c75827a960c13356f086a265589798a1564bc638c11664e48728a1d60225d92f34444c5d999166674c38a718aaa8758ab19aa8ae60ab21c978fe508998508972de4dc6088f0fa2cc1f87917e29cab89915a52c20c9d09d04a2684e9f61765285098a9d90f0fe38c9f13b08796e4cc8397626ccc92b0eb55c5981298627a2747515a33a284ab8c317e3345713215355cb993d1865585084da264f41519d0a10e22b5772942e2618fb29c1324e8fe0fb156a993314f3ac9e87f17e334458b363c0fe508a51524385b8609762b49f0128a10ea1fc438ab5ccabb5a2c217e8395116e4f4c52bc3ec8d82765b9074bcbb0ae9763c8978fe176318608ab1662a54b03e9764f81cc5789713ed28790fa294a8a262fc2bc870a125e29e6087f0f22fc438ad102a28548bb16621c1e89915e6297a0fa2a44687513227444c6695a08e9789c821c7b2ae718a71822b41c6bd97344c15226b0627438d0d12e2aab3ae21760f2618a72bc1323aa7a08d104bd08715a25c5e8cd05227459cc325ea88758a91824f8bd85d2a62a4558bb1c62f45688708715a899a215d2a4638bb19a274b38a717a2bc97a621762a4ae8a1a964bc4197930a564668b32aa0bccb9733424343ac9f2851f))
(br 98
(k 9 32 0x23e548bd12619c9b95525a1326b9d61d62f47f2662ba958490971d43c9431b20549ae8d9422342fca50ab2e446c9d13b1614f4af07b21a2bc9586727650c459f615622ce309911e5381cc6c93917a29c4ba36087364878389d62a25585b17a2342493223690847a6259823d452aa4349e92d17a0a646d610674e41ec9326e5d8548e315e2fc6c83e976a3838c6b9322ec9f09930c05f9264349c84f28a23c711614848f89f17629c8d09a2f44aca10a20579d64693b28a434d28ab09a4bc5d850aba2f44906d15e3a83687a4b42ec5512114244cdf8b0a5e54c538ab07a1d42845d38a2cca08bd3641c47d0758e24349c91b0fa1645e93d2824c825c6d274b71b12ce6045d85da1a2fc1762844f8ab1c4a895e44c284614af4844841525784e91e3ad614b42a4bd0b911a2f454ada1262bc758c316e1d45c88d17a0d541079075897484898e31b45e8310b20f25487d282ce88695d2642345089921a38c4e8a70b22f4d90758a92ce4bd9d2722fc5387d14a2aad296d1320f45e8d90a90aa0f43e9762e8498c31a73ac13cbb0ba53c188b09b26145e9394f507)
(br 82
(k 9 27 0x24c5fa8a3d8d92622bc8f85d46c25e6391e38c9585f8a788daba4c850a8a484988af1533448f8638932762bc8f1c618e95b4a0ba53439b2a2a6a185481ecbd4bc189991612be689210d1614a2a7a27a1363456128a9687189917e4f4364a2aa64855507b92d15528a8994d184688a198e0f71846c87b9a2af8184d12ba9e87907b21c0f2c295529a908638b315e508499213344cd2f2b44c42648f85d15e2f46c88986233a97a3650c2a8aa99a48496855852cd94ecae88719a2e40e92125e56a820c72642ace31f63ac578bb51c2645091f05919a2846895d25e568eb1766182e8b88d144c9095d25630c2b53d26e236aa88da6216630c8da8615f15d30cad0e2274548eb0974bc5782b47125e2f4bf0bad38ca890a862845592d2f62f5611552f630c5e8575551564bc2e8bd2b4990ab25e4ac718ad2662bccd94353c13b38c8995a7baae13324c908bf4342bc4e87927c25a5d857d550f2234499132564cc6056b12155cc30eb1212c2ad92b2665054714717427cd904fab64385755b13d0f4abaa6038aba554acb4a234cd9b32a64f4a0838b623453b04992e31c9e8d114e2a4238a897e4ad2f09322638c4d95514208a604c30c343456d411b24c86395514d51c5cd2f1fc276959792421ec30caf21a4f45395606394223c25cd115220d6113e1e4bd0af1533dc999432261e4250ab15c508d124c338873920241c450953266156a68bd1a23d8490969562e8aeab215e4ec96aaa2a68689694d4f44dd2110f17257c4e9872a64fb0a11e1ec5454d282484aa83114d0cd1cca10ce152334991b22421643895e10e2bc6caf629a2e81e8c327c4cc2ace327686861d4d4b448438b620668c2154a113a144335512823659d6541ee398399c625c8d8579b21fc5592f2b507)
(br 162
(k 9 23 0xa90e61e4458b32829c89c87f2b423d2d2ae1763ec45a8626c2fc9d09d1664e49f0c615a61847ca911a30c0a87d1c430c9c9c613b2b46752f3641563eca1aa646c1c44f84d8ba1452f07b17a3583652f2fc2ac7b8bd2ec2ac9793951c3646309b38c2ac57c972f20f66392f4ec204989390e23654106d30c284a096d2d63ec3e9770e350c97a423525043892b1422f49891b4ccc10189414e44789089728450d2d08d3644ec2b46388f4bc418ab6742b4c324c0a154c4b95a4ac4589b2be38c304c70a114d13e1ccc12ac3054709b2ec21d432626c81f4c12f45d91f172144d89592764b42b496af26752f0c12662ae4f856a26338978408d93054106d0c213a468bb1026185589f14d2864bcad1862e47104acf72e62b47191f304a0a7212125c930979822b43888d2820f64991f15d4ec9c8e309714e26c508c72ed1b04f8419ee4b8312ae29c718bb3423e8c28e630c368d090e0f4a888128410e508e217a9c85e93110e55c104a71864843c93617a968539160821c49c9722420fa2043d94f3049d01e55d234b88bd1364ac36846a422749c9261422f4d10931c61eece8c32724b45389d2b4614608412e244c9794117a2b45545e8b20821c45089d4c4d92dc55)
(br 42
(k 8 26 0x8706195a4ecc72365c430c3da3e15a9c8618fe2767b8619ae186388eb0c30cd2741cc8d23613a3f8619f61864d8599d607330cd73044ec24e568d11021c4a59864e475a5a23e5c8304a72361fcbb0bb14e47c970a69661f44095f1d62265d88d0eb30c1667b8469b2274408dba3e608619724f86b8c31b231c9c83d8711725d8638ad3342ed4724d130e24c4688b314e1b4718832963ac24c24d5f61c44d3b04e9264b59d1132849b8a084d8a60ba9d8970e28384682ec8d1c62cc532824c4389b211320c9989099a2cc6193920e568ce9873ec57c234a09b28d82d8568a64c4ce8d10931f49d83109a2842b82211a674e081509a16cbc9312761c44e8388b2434288d106222696831c8d2043e85d5c42b46687d0ba4e420d4d0222e450a3e177036508408eb4ec3686c93e0fa5383e93a142618898632ec12e3e8c713a27c3695f27230d1f0bb0fa26c5999a3ecc109d19a20c46c9993624c7d8c335cb7)
(k 9 25 0x27241cac8bb236d9895b0e0d154c44c93b662eca684984990e8dae6336ab89c94216f2e65648392655d5b03d8991b44e8bb2822346683d8315c438c813045cc5d8668b89ee3ac484bb20e49863982266ac88d90e55d5f13b12629c41c7595e1265da8e13a176298792821f4ac84e95d36436414cbba42564868ae8e23aa5849c86d32a5f486a82099304312620a66891a11a2687b9072662e6304bb91a544a10d90611613648d1a2204188694af3042344d5c42b4508225b8128ad0ad2746cd390b72e63ad1b18d1142bc1892618ec38b9ab60a13055915d5044346099a08114cc38c11d638c6d11b2722dc509710eb3043c85d2651f0635531eeb08a1ae251c24d5729a41c2ed7736206640883a429681e51b1533ac7195714e2ec7f0a587312b0c4b70ba20424c331ee434229ae15a15e2966c96e0cc5cd1b13b5642bc112722761882989a2265088391b24c2dc8d97314223649b5606c8a64988a15e2269d8a726e52c938fb1392cc5d94d28e46d5b06c8af22651c938f63343e9211026084e48d1fc54c499271ee534409214b44b4d718c274478996949388112e6344ad5d13a35c7d8bb0b75343f9b247c538364992cc268b927222696826cd913a1fcab8a70b68381289908a35c368d10c22744d92b0fe56ca115c31a3ecaf1763ac15cc710756c2a6d9896ab6d387587d95e2ecc105b15756c68a7609a2aed3ae22e61344852d43431a1344725a3acb994b47c4346882652d5843c9514e4102968b093250c7d92b1a22348fab22862ec5344d04d2561cd570f23f83044e98e1825d83895e52c1b5391210444846108fa424ecab87b1a219ca88611327590d28449c8693335cc3))))))))))))),
(br 109
(br 137
(k 8 38 0x30a1114cc9493e16e445611331dc54ca39430ee25c4f09f28e9085089f4c42a6c2a5a2ae224cf8e709e19c639a330e21c5da46105252448652be47823cc70a15fc5d8a61126142ec9325a2cc5f05b8fe39cafa2e09f17c55cb765c0fe5b8b51664444455f4f417a2e5472fc5c46091129a5fc3053d2522225155f2f628a1ed571571dc1dcd51435bc4a4a08a127a4483b8893a51f1672de50c628c71762d44b8bf0bf57d190bd59cd09793122e4ce8c1166574d598f16e5a491a8a50ca897d2e23144a8b5165454928a105ca8a3148a8b3286504c923e1765f85e8994b43a855cc12c22dd2905b24650cd505da86888cd87716148d4d09716e23caba7a2be8b8548994652f)
(br 116
(k 9 33 0x4e93e204479210f21062ccbf10522c4888192e16c1324e8f618c27c89142105204bb08297eb885aa2205993a828b51a48b85a8a20b94448289924c20aa090e0812845d0bf09d17e2cc4489727c8d0a12544d85d9452a655c5c9550bf2344b89b1665c48a89516a284a90cc91a4649091f236264598b522e53887a3a1334745c9250bb28aa089d14226248c24d57414284b316a60848ca10a123a444a29054948a8d4a2e4842aea68bb4bc349412324c4b70810632be48c8e86521e40c8f8a1b0a20647d2514f286c188920a5d88fa32234438539322225b89b35405322c4b80b12a48ca9a9e43c118830821dc328730ae21e598ab92626c1521524ba624cc9ead610f2cc8e89526615ca387d10e20c9197f17222c4d95f18c1aa59a5e0e646c279533044bc548d609b11a3f89907f25c9797e141514828d52241ac5396a10626453a3e12a2245049790f25c224b50e62a4a884492628451439a7a12e48d532ecbd)
(br 140
(k 7 25 0xc11222a4a894939c8796f1ee584af94b16b1ce81854a7a1cea69170d247449860a3e18240c8f9614c439c8d9532a24f43b832a065245a89b12e2ec4991518aa085ac5c9323248a9254bc3042e54d4b44144148123a5b89989919229a5c91718231c5988196a1ce918348934bc878b592f47c26cb70994b4d5)
(br 146
(k 9 31 0x10523e18a1762525b85b90e2992117223423d051665082a45c8732dcc791f25e1ac338831665e88f8a70ce17c9787b0a923c6282990e2cc3e9aa0a11d42e8bd16635446a221522dc3e8750d617847ca72d429c819160b922c5493e15748cc70a91034444e86717621c5988f1942cc354652aa1d44393d0d619c4447b13e4b854cd50e2474508a790211e5b9360a12d44797120a21c6389b11625c4191b0d608d3125c93a16e598d51dc4a4234a92fc40c274bf08d2cc40ca917a648544d50fe2a4ae838875324638c50e72dcb28a70452e44b41ac96a06b085b8b51a4a48a88a70fe2dc5c8a291650c6392d23e0c45a97a12e8282f5290f20e43a9750795448283c8b52744a4b920429c3f8c711e1cc9787513e2e4598b716a2baa690528431c1ccb90fe2dc5f96114e889324c4c19612ea5a4ab9872f65dc9792d1ee5fccb96b2ce47c9eaba142418978832cc54d4707394f2cca389b25e0a647847a463dc20d2907365c4b4c552c54cc711b32651c9497e2ba26c3f92f2e219761d4f17e4a5430948b61ce3984c97a2fc35a6628653c6302f88313e31c45a3e194be89497a18c21e5e9ee1925084398a1424788f8d65484d83a94211a0ca4e93e17c39cbf0c61ad030d50f629a468810fe4742dca925a4443188720a10e5f8bd2ecc1)
(k 9 34 0x8d88894317e94854a5e14326489143143504ab82eca0a9ea69472924bc292a294d48c4a4c708304927c29873176448aead617e8e98229e0fa609260b3264888ee0bf50c24d2f4b446c5152314b4b4979aa14d4b50314728a544b69612d6594a497b32620cab96714752d4317e1dccb9ab2d655ccd9af38639cc187316a6ccc996746c46d3322a3dc8b95f1114b428e5fa3a153444c59772be5a4cd97b32e70c8b91d25a6ccb09932ce55ca586343c2ea2d54347c4cc59d4319c57c3d8c9aba47c879292f645d2f08f0c9952979261521fc5c9660930a4738bf14314c9992d2221525e8629451265c86296e21e624a10531362a8a189085254ca3a960632cea186b17e1369990f60c189284a3aca43ca58811125d44a8ea1424a5051532d41cc45906136274274b520a2a4b330444450d1f26623eab86720a4b5034f452429c5a8c746c5f8b301d4bb284cc8950ca5d48d88113e2cc638b50e22fc648cca520952d5710a15845d4bd1434551112f1ce524a9063a222fc2ccc91524d86288d06b1365e98f2222e4978b313a4b48b90f2dc25e8d9332962ec538b711e3390509117617606a4d8a725264caa8c512623c2f85ea1e2862d9521c42a4952222cc24cc914f16643c3f9ce2924e887a5a1722447714f1668f8a98b9136454598a79525a817a5491a2543b89b2dcd50b32c22dc5490309539c8f8a19062064584d84d8fe2beb097a25211a549720e22345e8b28d24a44188f98a22ca69110ea5089796a11e4a49f09b17a4a4388831662ca4e89316e2842cc5b89f1d45bc14c7f5d450c8b14b10650db716540c2525347f2061d41d49f13c1fc274bb29a4a854a1e2e20fe5ea0a11e0ea948b7314274b50e722247c81a7a2427ba9e0c62ba9489518a414bf30531)))))
(br 94
(br 116
(k 9 27 0xd0a4a2cca984aa424bc4851d12f326c7892a0625e4984955328651c998b294953c8b890a0609770d1f25e3644c49f04ca8a0fe8284f13e254b31472fc790b30931523c98526e23ab093114e2ac4d9aa0a151cb511711d43cb88c7a425b819c8112651cbf82b13e13e26d2f15608360d1b01852f22ec68409b24cc8e93d2cc53426d4716655c8e90f23e27d4303ca62494b765c28a55c9f14229c5b8ab08926c224b506330413c2a54326e52d532829188195d1b20f22e41fd0f1aa2ad250a68f2116ae92a505112ca4946c9025c4b09231491fc548929aa22454d51125284a088796a27a8884686a8b31fc4da060f66244988922e1ad5d07f57c2d48285ca4a4f88e9052fc2a424aa792e24a538a11124f45686b1372fc48cb906ca3a49491a0a1724f89a27a28e9294d22257ca09051262a29189b96a4746308929a36450d8d4858109312f2cc8e93316e4949e95f29e09b12eb78a90ca444bf0a2a7a494a1b1217e53cc998f2f62cc499721b29189e9120bf4949191740c4f48d9371422548b94347c4945245f5255148f89523a5744491727c534a29032d4246a294123a4dca78a19662245253d2667b8ab88b2de45c8d93327a4dc4b92554d6b08f91116eae851d3115222491a424cc595170a09615744a8a1266544449114bc1fcd51822d425c98a0a61423e3ba4a89850d4526257c548624a8a8a308891454f4a08a2aca28a22848d430562dc8e9692548984948895353d3315308151d0512515353cf70c9943246504928908ca2249991327aa2a5e1312463996a11d1fc44d5d29e4bc9ea6e206524af9432428f8b29612064845b88729212e1e44189a1f45a843952312a885106926c63c89079444d50a988953c8f92313368c1388710657c13c632acbb)
(br 106
(k 8 29 0x1322ac4d89111248c54854a965348889516a2ec494f701dc7b9363143c9220c64b88712615a898ae9122621361dd491120e86393224644d370875ec12289a2e2cc25c559724852f04d8b30f620cbb0ea13113c951162d4488979522644bcf704f22426d5f1261128984ab0a6083cabe2645487324624c998b725229c530fa2cc4184892a18232898a4218e2dd13091a6e2a58514939c45d9114709b5fc771111222c85989b92e484899722fe29c3d89312e7b84d8b90ee444918930fa2546088311624620ca708b2dc414609662ed4f0a8a4616e8e92922e4cc46c91aba448fe2da5aca191d2524b49798f16b2ec545851312ba5b8a2afa2a6888a98ee262418c2a46242498a7a2e33a44a1e25e2922cd510ad64c445430ab44c4bcc7129292df8558ad45c4950314f1529089091143d1f)
(br 96
(k 9 24 0x26e50c418d316644455d231431ce2cd4b20a18c3a8650d624c7b96132e398358a712a63898a52252585130d90ea31c1488b2b444c26c6b2421d44a96e28a4493e15a15a928562528d85985993611a2649f1421d41369b94510231c4995a22427c0d56105e445131131690bcbb15f4f407e9e96a0d92cc4949f52c11211a5987512a48d5d1492ec44d172222845a84d98e4f44f02f25248c8b846a2624c888fa236515214bc24a9489784d2ce50ca49171cea588b242684c6835a62252898979760ca4bd3d09f22426c932a40fab597f2de45d37262515292420ca8985395a24627c95105252448254731d45bc8989524a15813c631a152c44a9244429c98aca116224e71652964444454f4f43dc9e87ba5245c9089ea260ca738892a42664a89e98f252a292124a24a828c7a2627a254571372ccbb1fc2422dca907f056a984a55314b48c9b863106278a99a645c4982dc4f2cc102a994531e4bc418409260fe599232f60ae9685ba2e5da1e09f126a78bb2d631d030b309529c4f8532de12a56894991194285651291d429c4a4b3176644bd9654944dca2ae228a4f5210a746c08b1ccad14e63852d3d2d4234bf8b2a7a5482055d0e75249091b24612c8913d40d1f)
(br 86
(k 9 32 0x2047f07f07f3644c8890c24a95711f4442048f83e29a998a687e5f411248449a3e364408c950427aba92115652436a3a29a2552d11312a584ca9110d94c49f09708118e27c9693724252c954bc324448d92fc47c498110b24743f8950622044c86115215344d1119465446d1143c1b2a083652f0c71ac3f8b88f243ca891d0bf46c610a95344c43c85cb1a18830898a5e21c3c8651b446c9796123a9e846d7113232495064a860c29786ca9a2e4a491d28290850c652fa1b48e8c9065264b895129234c5d9020c220489040ae25448195325a27c1acaf90329e27ca9a8239d570450e631c7b942a282551b1372825f8e71ee52c968af94126e2ba5f8bb2669782987f48cab82fd37167184398b31922e429a860fe575890a8875020a5ea08a1574998b91921fd1314145c246292a18fe24c5592d16e544299112ae8e89194e3122fc8ea0627d1509724645c5d8d307f4c45251d12354c0fe98a061429085453722c34cc714327c45d131212dd051ce3091f29e43c5f8310824bc4f8870d20140a8f736a4849884d05b8c250830922222328329022ac2441849723e48c978b71562344f94d2225c8648309423a84b91d09a43c9194e091184049512ec5483688d26621c879751032a6a78d325a2fa5082e5494bc8f95d10f2b69088897e0da2e50502e84a5745d9892442a54d4f4264489371561a44444515d1d41957517d5242654517546c8e9b201898e9794517240cb78324254dc4459510353cd094904d2fc4dc1531252c5389f45525)
(k 9 28 0x4f4a784aa862269886c97e13e968398d91949481ac9f454185285531762e45fa1e16b4f44d8bf2ce1ac538d92d42a65084144891112a5088b1fc358891b248c0fe8794e12e5a8c717e2a64dcab08b29e63c3b9712ba5ac73a3e05325c359a68d84d89f11b284558a197624a90888a5244c44c3597e978918c721ca95843b8b329a2923c8a48ba32425c7b16724c5c5971369784b4c757c314b290528260c918a72ce50c54a9e26e18e828fe18e4f83991626e5350f0d921e8e89ba66126205290d9444a986c88116a04f1ac6c9220d64b8a4ae24445084d88293e3f9971610632fc978790b965c4d8d91845383f9051653dcc70c7286548a58a12a6244538b93144145f9616044b5131614a431c65133296414a1937252a78308919051fc3149107727c284f71b215235850966252888888ca18e538598a12055d494990b307b46c29e4c8ab34c9988992627c47cc928e1fd1714313d08717f52c35902a989522a10e9192d10563c4f51104d90f2051b0890892a4bf15d55c4f4166ae91634c918bf2ce50c491531a624c2b8b50f225424933296b789e94f0a943c34ca112616a4d86b1534c4c78e61a654c5d8872ac24a9e8359a6364b909b8bf176224b3aba24cab8ab44c2ae8993328e28eb08bf2622549f0790d3494648e707d0f26c8284812ec948698bb44c50c8791224a54a4213e2cc3a82f18a25444c890ee19ca189b1212265d8bf1722d43ca5e0b51cc5489e9a624c98897b06156998998b368c4c49b8d631e1dd1309b2964fa2e5b81729b8b51ce5143583fa6629e6291d12617e438b3a5a51c8b85096b47ca69325044a84fa6248420d3d2be22503)))))
(br 115
(k 9 27 0x87a2253a4a5f89717651c4995313a1ec479650a91826a85987550454d110b32ad4913d4a443c8d14b324524888d617e8281c4b320a5c8a796e44c44c968c912a53c5596517e16e829152be47c55d1123a51c2fd330f623c9192927c40aa648cba8a729a2e42a65350527c4988715620aa084e8c2224204bb12e22645860a5209d3244193317e47c3b88729a27a9494112e2e455a360c9514115432a4324609130c24f49509520aaf859d4347429a4f4c116f44ca391f2362ac948d90791025c8610c925c2dc1d4b91c511030454a9e555310ca1dcc69511922cc22d251331161dc9d30a2629184aa5a4a42dd131366aa4229a1310ad6b0f623c4c8b59722d4a591b11b4f464d1f14d1268988d97f23e27c49b66166c785991b325171410c92864f95722213a4395f27a2224989b1524dc20aa096627a5a84455f2ec8e84f89916a21caf89b12e1fd4d04c89b13e21c8e97134e9297e26e1b221c538a12ae2ec5aa4a5345ca8a0fe464498b92ea55ca58990a93244788b16a24a4b8b335503)
(br 106
(k 9 31 0x10f01d52f204498c112225e889550b347c1027487b0ea555311ee22a8283fa3a1664a95f28e24aa9a921494c48b1552624448f8c916ea182047715f24c5591d23e91851c18240b464cca888b12a5554916e48d3725229296913021d492a42ec9713a0a7524318b90ea2ccc112f23e498c516e1266482bea4a624958f1312542cd2916115a2e52d11b09351c8b11f1268982748f863534558512f2342ca95512a6248e9710c222ca89d216624aa192311651cba91323a17299892a5a4a51148411e8985f14b2ccc396f0fe43ca782eafa51c418c9a3e23e54c3b9211494c48799311e2dc8112f16c20d8302dc951a43fa668b810e47ca5952254415531162622047711f24caa8608932e5491922dc94843a5a44cab951222b28889531ee50c569210cba62a484ba4a45c1474c49791157d2d049a5e3b8918b626651c88b3624657d570992cc126cda260fe495871132222bea48932a6464ab14319312f18c692662cc9198520a44cb7a6e24250c9789692344c9b89791225e485490b345c4851947cc70970a64b95f266254468409524742547324656c4187d1372644e83d93624a638fe0fe8b957116232438930933146084dce90911328282e90e314a58c105697624c928992e48f0872d420a4c84dcc126c4389e29625c1791d23255c4444f2cc4dd2d13716b31e51c9694552c484bb12548c6389347d03)
(br 100
(k 9 24 0x794948295526253c9e8a1b0224c4a85ca22296968aba26414c122a4943a8992826048897123225e558548ee47c5f8608bf222598928f620a5c854d5f25e2547b8bf23e22a4f87b9422ac8295a11e57c8299b30e2be9184c83cabe08a988b8a4a4152f1661234445997e17e2ae35a32073304f708aae248ca09054dd6731c55aa6414c198f2ce5042e9652465bc4794717e246979710a14949b8a923247d1b0d92261ee166568a0a9ea193d14343c4146254f49453c8299d1dc2545ca3e08f2749489523e97847d6f46c47c9798e23e4bc99850a864b89797d23a53c629052aa4f48f92620a236ba88d98a1dc4f893604554a392325e4cca096f0c216631d250fa2828992907d07522cb9095226baa2218254a4228a4b43645bd2f26654d6115d53c182464d952caa8aea7a28a308a7b561b28a882a362624f5811522268fa2e18226e828246a291d2fc828c118e2fe52d3749447c6b11d51c50c26482a4a51ca0aae2864155f13725447c6090524a9091714744503)
(k 9 26 0x4944dc4851d22651c9892f1374a4d912f4b41a48d18a4545a96511ea08a5a2661c8794f0991669b889b562ca26d2916726e9689ba3a23a9085756516a9e8b7aaa3144a5151d229a29a5a86d2ea4b4628992c2c089893d0a1474a0a368b84841664ca6e55494859a4a6c8bb0da28645890926226b286c9a648d0508291d5944e85728646c9092a16a1422292522a484a917f31650ca09372d644c5bd2955c2e4609331253645f96707551c5d8d324644c6552f2ae2649891516a8882fc284448c62a4ab91f25224cc706984c97e17e97957524b30bf292888504bf3a424aabaa618e1b29796a03a966a49722526285f92f222244698f610e3dc8293d09e1eca788e9d247c419532ec1eca692a04c856a9a24c9eaba25e88849b0a2d4628569124cc5498e57c3d8e944c5f48f08295a284949110b94942e8888da15a5988298a2fc47c9e8d312e4a85693a112444c71520bb444e913d4752108f17e2ec5486731665cab93725244cb70488399662325489d1312d4628318d3524266b797616e9684c98e1768fa5e54c16e414ad0d9264748a904a96eb284c96a28a2d52913a15a63a9a1d22dd470b32a63a44189926e4cc47a361d28ea2e55903)))))),
(br 116
(br 106
(k 9 27 0x8989f15225609f44c99899ad61b4af17a43ccf11342c42c9709d2d52b13e1fcb89313261dca991d272434ad93b0cf2ac8b05a96e15c408890ee2742689718c2ac2ad1315e738534a913a91867885ab6a48aa85796e64cb190d24654c958972922e45a93b17c42d4308114a2f43b89f21a1cc9197e2562462dc5e88f16a2b44e847952898958961342bc610b74ec48d152a6112a187b17e638639a125a19cc787b15e5f49784ba9e1275ad4304197e5288992314aa68b98a4936a384d8bea265582fd234550309705b92b1024198e16e5f9931ce8f82dc5ea162867393923e4b4868af18e5384750d23e5245752b2e20f6aa88e91525a5241c8b22d69093111d5042a43b88b10221cc4873156644989220aa9c85ac912aa81867189206be83089d15e2ac629062662aaa092104b9062fd4324e47c53c912960f29c841a3a1228684190204b50c7313940ca5039a6612281898a1626695899a4ec782449c94124252848a1a4b4ae88144c4849d87052b1369890d14347c4ec6712b42c20ccf13b474a584490f2564749d8cf21a9989c867a56938218a18e64549d8cf0ce4754f07111e4849889c8ce8996e6581851f2565542652d15633c5393b04b8d20f68193910322c1a52b21615a2d8ab0b51dc50ca722463c4bd2b52440c9b03095214a5383513649c1851d089244184990c715c474bf0ee09a5a996312434c788725a2642d57113118f1c54110258c204a71493849585499e2923c8818aaa924b4868cf1964884c4b542c14e63aba15232c5c83b95629c2e4bf1856505ca924c43f8b523a25a70870a728a8554cb141474295310725944c9a113e524a38aea061365c83b8d20fe8f8a3a5a0a5244bf13129c555231610a94c515314d3)
(br 112
(k 9 30 0xb31ce1550b2e624c9992d09594a39d6f22647ca193b1422b52b2b653c508ad2e650c9d91323e524b692d23a55553246594608a706290f2745093b2dc1425990b2540831364e93f2e251c4f91d2464e49d8970e623ccf18229c73a2a14e20d0310b2e656c358e728e2043d94926625c4d88f2462b49d91f28644c81965182254650a505994a14a6691f54c3084492a13b554c10ca0952056506b1662284ad5333c2f6a98a91532cd150409664b49d9492ca44c8f8ae698608770b7274b50cf18a1068195e16a40c898c515e5e89184da2625a24c3fa565ec3355b28653caf90f13e115246598b513a594a10b322a3045a9ce2bc5e91f14e0992cc18a6794f23e284978874acb2896a3a51c8789f17a29c5b0f62a628e9994f0816948f97124258cc792f15939c599390663344857d15548c53c598b61ab26c9309f272b5a0610324289a7608711a27c5994233c2589092613e969030cf53c2d43b04a96e23449903132194b59492ca2d8a48f618458cc7a3e19e58d3b06b2aa898aa91209da864994e698334b32be224908e70a7a564e8a123a5945391f21e27c5793b05534c5e8b522cc70c10930a931c4792d23e8a8bd12b3345682ccc72d448cc50d3294bf)
(br 115
(k 8 26 0x1724f9711945e8692161848684d27aa08d9112274508cf14e32c8789111a2f48115a18e5984f4cb2aa8e8b5899133474484a091d2f4204a0a1a1824e84999a4a8598bd09f216408659554744b0bd2ca24c668b91021dc968b789f1725949b14e47c5f8cf48c484509711222b498955126132a092d21a5a8938678a72ba284b2a1e4ccb896309f44c57849a721728189d9131064cca09712866589c99a0cd4e4ab14d2b432c6c92209d2cc908af5542e4bf1332168e86593f24e2848e93b434a511d24642d15)
(br 103
(k 9 30 0x81244434bd2c654c478831b21964e85497e4c442c8d09b31c2a4cd16b1265c8bd94d51c44c8ca4619a2e4d309ca9a23244c9993f28e54d3115a2b64d89cb0a196c88408a688115a0524895727e49d31272614289755845f855d310ae958891712645e84bc5e8fe42c8c89719a408572fa4fc9392f0454c45356516315623d753644ad4715e4e457557266a089c8912ae644a592b2e62728ca9e2c624e8c94729653ccc98b21e282a993b27e48c99891ae24e4ad9615645089f93b2c651c5699517e5d4a79134844cc5ec9d8931bb34d2b2a61423b8b316149c8c8508b91662b50b0a990213ab094715aa686597a11632d2117b12b52c9d9332161c4a9957242a0a7a2321662fc4d8830fa0f4248890ee3345c454a8222c9095634a5c8a14744643f94f28e4fca98bd8cd4cc1c51d2722244cd1324e2850d294157284525614744e87109f932c088114948c2648d1495c45f50b27243498a2a2823644885299a2164654d0a548c26d750cd4744b8918932f40524b89d2de2f4cb159282364d308121a8984f54d0d95042ad1d0521742cccb17e14a568a097229ab0832c9d434364bd226c28610fa31c5512b2b21e49f96527231c2aea092f272594505611225f53d0cb2dc4f53b11d53c475491414c4295752da2829685b89d94a32c87aba34c14a489712fa4856b099956a38908ba1965e84b465a822f5130bd48c5c48e861454c5)
(br 91
(k 9 31 0x4f4308892764684cacaa684984629a1883f89a15a2544c8d22ca578d925a4ac5085596a1264ac2d49f17e4cc4ac9b11f17253c5fa5a266a3863a7a0b54ad0d11f1569180d26c98a5985a9a6126205550d315643459a7212a42c559852722fc9d97525a364668c516a2aa821662d48693114d43c2648689d2542a867272554cb0a08ab27a2c85590b19c44cb5182284908868c72164f849a1e11e918b095a13d504b30e65e86985ea421248695927a1a62cc1884f906554a785f0ab3344785593932c2ccbf028a563f84fa423154104d18a29a909590b42a690b3227627a485531472ac568a729e1569590d5f432c156658bf13e388868621fc598a718a3645eb021560e25993a11a1e44c9721b22422f4434b514e4485592a314b28990f22e44eac22562a45344a8a934c598af051156658b097e2b42cc349a14f443c4fa421165ca624ad1947c9987f27a2c2448ab22653c2a93b17229c569a612e5e8a910f33434d0d13a1565f92308c9b22743f93317e2b48694d0d943c9096627a27a4ac535193568792124e6589d8598b6274999210fe98887845a76262c59752be4843faaa4081cccb0862ac569232262cc2746710627c9b0409a61143c8b515e2b44a89f1322f434d3921a5094a0e24351503999a2a4b18a71362566286d1160ab204b312a28218c9c94f0e62045098e6249089f16125658cb394f23e49d3b16124c2945987313e49d6f165434224638b7a56aa8a69612e424c4eccb2c68a847d1914e53cb3aa60598792a625c458a92946389da2a9e90d0fa20c284ad13e13d564a59472aa53c5989f1b29589e84faaa208b28ba87f2951910d2aa5f8b291f2e4d30a79022a46690f0a10ab53c8787129453d5318227c9f84a96146428e9593b5bc24cb912b3642acc542d1d)
(k 8 25 0x25e04f34ccb17e40c475630cd1a69986592a0c55756f15a3045c95b2262d432d4d2a621614a1525585b13d4848789091e6584997213e818613148785392a2b44f88b09b4ac224730c548426d431726386288198e6c86596a0674f432cb52842ca1365a9964fcc111f11ea989089b29a9189c89f1123143d88b1823644b8a544cbd02ac458bf0c126c448c50da6397a1546983394a20c5391a136474878899564acaf02966994a4fca690f07e50cab8559968596b09624c9192d10b2ba4789d2a6434639662968a955))))))
(br 106
(br 134
(br 113
(k 8 24 0xc10a52dc2dcd318a1fcab9491b622c2245f8d33045f9565342d4b70db1d48a9291492ae0b75cd654c447c6113108a34cc50ab11636c71131182648d217e2dd410ab14e2d49b0489522525a8d14b424436ca51365d90f0b71121fca492d0f614e5a89b17e08125c5385395243cc10a93144583e97625a6889d8a525a2d89a0fe4f8ba849c6d92254c6299f31aa48478bb17e9684dad634c36d6f0bf17c2ac3693e2f68e833a562765345aa3e0911ec60a722d649c9c8fe0ab2a436cb555c11e548d343c770a90a944c2f93b13b0e64b89d97609121e5492b1dc18ca715b26650c9b0548ab23c4c87d13622cc896f14e3445d85d96a938bf0b50ab16a5496e3121544c8a516a2824b8bf47c2a45f9a6658a189724e14a988348ba16a368a1902262ab8368bb1a26485d8b625a8784f8ab2d64e47f08f2d6468b58b52fce7)
(br 105
(k 7 19 0x13e4485f12e2ac32c910488811c4770b526ca496a5a8be4a49896515232cb08b5a921964da9a1221dc535412f425c0a4913042d45ac9b13e1825b85d12a10233c5b14a3e83b88fa9a2f4b90470ee1fc6088b2922f4658b71365f84894e09747c638cb14f4bcb587f09b33c8783d97e1125b83085b097244a763c1dc1dc9f13919c1f4be9360ee6d8b58be0ee418a50a7a925384dae6256978b9a260811ec4fa3eb184d84f8fa1d43c8a510622c45)
(k 9 35 0x5b95e15c448610ce5ac2a82d98215e958730b718c2dc4715717c1495d09b4b4538156579552ba304b599344c2dcbd2fc31d630af1ec1ec4c4ab2c66785f96b30658ca589118a3b8cb9892f65b4af89f2c62443b8a547c24e898cf17e5a9491130af20c3b8a72c624439a7625611e60aa615615e638b714e548a38bf50c106529ce25c16a1dc5058744c5f897106604ae85e97d31c5056511355425853883272a99490c916e2bc6293928e5248e8958a95f493a762762f45f897256524330c712250c6304194a2452d14339c16e648a92ba54cc68e61ce1dc4795529a4a48e8af13b4b45ea1e09b50d2f11d1434eca9ad65d82764ac5710610650d0f10f47416cb70b72865a8a9a925d95f2ea4cc810a90aa88f4cd7f1162d4af819a4e2ec5384196e2fec19ab0688f624e5b98325622caf1272fc4cc20c9733c5cc2ac711dc2aa4ad27106a583b8c62da1ec4c8bd09a1d45288119e20c2a82b8a70ee1d55f0a96242f4648a7132254528914ec5d8e61522729594b18a2544c8671162443b8631762964193629a2045ac9b18e29c578610711a1534948549764e46294a0ea5b818caf1022445388f17e1525b8e732414a1757f16a2ec5b98b12a4ec4d8af20d430bdaca49ca189b18a624b58bd16e1e42a8489a2176408b52ba33c31c5a932899962762964192b23e2f447cc198e0fe30473095ac65d81495e256658a3abe13129c52cb518226439ca492e2f4578bf99614e9381d555272304a084f11a24420d3119623c9b16317652c9c8812ba16c39d2719615ecf8b9a924ec6304dac623c5d8c94bc5044194b2e695a8611e2e650c318d12bc0cc5f0af0c6cf829cb55fc4759d0af25426cc715f32e29c4305f3042dc4d8a6a862e49d9634bc5590f03347c23c730578e643d2b4ccdb)))
(br 137
(br 150
(k 9 25 0x14d28224e6496d67411f2b4710b7484324995c4535810a92ec47c811412e42aeb698a2da55c4094f3422e52b1413122046292b2ca5ac209816d45745e98d16a5c41c4a9081604909655d415ab89122e22b4911414e4112b68bb2ae7085695d27212253cad98a2ba8f96d07095a9185289cace1845507131e9589596a1225db2207717617e3099b18e2dc8f171176678aba727142e5b716749c2ed530b90ee4f84795726634c5b95f5fc24652c5f93328a29a9f91ec5891a56b0824a962ae9faba5d4b294d15e112384ad0e17142543917348c252b88ba2c29c836b1218a1c2919223122c256939324244b90949c25a85854d28a4fcaf9a51a6764d69b13323143899132a19231573172385211756042b42b5613024845792716a31432d7317234c2d491922192485032ba27e2dc6992367c3f13f2be15247ca789f17ec695d09d5ecda83ab12152b2831c53c3f5849115d49c53cc49c240aaa19612a5b82a9765842049b344204184bb0549024e8529a218e245231571a2958b28e327c184ab052aca2e8638b52aa32cbf8815d413e548811342ec52a72145594268cb34c0e2b285593a1345f89b2dc20423cb70b73445f8ab16a4e5b50458912a45b848a82628b28b71025c86385c96a2b4750bf09d2ec3b8b909d1d422caf18e34460d0b1560ee188e732531)
(br 162
(k 8 19 0xb696ab09432e239c2f52b0cf32c11269a3e0fe689910b5276c484e9823145aca386895a9489594d18a39c6584fa3e5aca18b6ae26242ae6094129a948739612e418294a42ae81dcc14c459cb28ab88f48c5c55527e1969891f15757c34d4b1ce0bd22d295bc1243e96e27cc10c259465879122132c484895a18ea3865a620ee2865e9723246884d9ce9c82dc9d9612ca5fc830ae2f4b397d0834e415ccb08f9314e4c50cb1dc5858b13f12132d5f2ec26c638ab17e34c9d8bb09b1a24ece311648503)
(br 174
(k 8 17 0x17f27c988989762828f92b2d617e0dac6a721612ec5496b5542063fa9a13a1365e8bb4a42f6409960d215265832ca91365e88b1765b8818a9276a385e85e89f3049889b1ce2048182dd3132c85aae2821dca591f05b4ec504cb07f2c69896b27224e819a62c211e32c418870cf17a4c86793617a708559cea0847d3b1ce4fd311552ea4ac3a8e10f2594811295ac5049583ea52a390313b25642c739031362f4c131c9196116e5d88309d1f47557d2d6206a38a397a0fa628738bd2e43041fcab1a631c4a89d0523a84e95a2c650cb095517a1764e8ce95a2343a92918420c20c9d18a5281e47538521)
(k 9 30 0x16c638818bd27c504ce92358c58c9199f30232cb78c72ec5685e97f2da5bcab8592ce665470578fa136a59a233a9f8ceae22e29d8558af1a657c5a8bb12255c6894b2de2b4b1a3e1ceea94314357c8187d15a32c739af266c69730c11d4d085cca1b1ada9710c131abe8408b21762b4b909d5043044e8aa1232a45c9713326849f8c16942dd1f1612e6282a78a928657cd29573244a4b399d286504d08592d42dc2a8cf1562942dcc90772e455d8b143184274af0ad2aed085789d2d42ad290d119299b0a9085cd8d2ae0aa5d88f18e2a4344254e450423e9c97115a1a6489272423258528e302688be94b62cb2aea23e16a6994305da86578cf0c755c4e4cb0b50fe5b85da8213a47cc10af4a433c5785b8c70ee33c5789b1962b5732165484889f246304948ad272738558c726657c484cb1225d4739929880a46583f1c6274698529472fc67cbb0bb24e4085d91f2dc102448712d4164e1147185104b95040fc50d272e6095504b28b9094204735842d4488e1624585ad15a28247c709b532a594b59ad13962591065a66b882244f8b95045a8c914f2bc4d9c12c2c086594f2ae5c4ce9b74ac0a49c816c812ec0a4af0bb51cc897116a60834c49c409962ec919570e356c5cd1f2724ac20499a76a08204a3b1ac48ad2a41527192b24e2344f87b10626c32cc718227e47cbb0fe5d44ed0b1812fc31c5f8af39c6f4d30d315e39c5f9992e42a4ab8690fe2e48f8e32764e4bf98a9882ecc121634c6588f8cb3244485d8d31c65c8549c218ec387f0af19673a521a61764181dcbb13a2d46295b2a4ba8a19361a6bf8939c65cc26ce72d655c694c705d9825f84c41fa3e5b873a1613a6586746586930656c9d0ea16e24e31b32282c086d0cb42c2757118a196988b08c569461d290af18aba8634bb2e4c91410b7644e148555))))
(br 143
(br 113
(k 9 26 0x16b242304a192312a17c3488f0f224439836c36cc510625c228c92745c8ab34263c3b862ad61569c9761393145c93217668855972329224c41597620c1f84d0ab1b423d5705592233833a660772ac4f0c51825744a8771121845c8fe17c3044a9572661fc818b90ce3985d8c91566586492e5482e5430e227c8109d0909766294329e13e398971021765c97e048952204bb19227c5595a185574b98ad0c525c5c84f8bdb3e988a1902344a50a92da2ac918db2d42ec2c63d98d2fe4cc3f8870b6415492825142a53925620cba82fc8125c4e4a52ae7082ecb197b1ec658a197e20c5345724214ac784fa721fc2e4ab34c27ea68648bb23a53ca69675042ae47541294454c0b4a31a9185496a28270846aca105514d112b4a41122745d829504908cf84d3042d8c909f11216ce10e12d42944f85b1f42ec2d93b344484698d10b6b1aaa07b25c2fc9d0da2b41fd050bb3842247316a0c22ecd105b5cc184ab1391566d8344bb12c2669d8d348c1cc3d93ec2854890aaa304408d22aa2464e8b527253c5d869aa69684ec68aaa59cb78552e64548e95d25a5041a4708a91212d57512b55c21d390d11212a4558b5305910a909a0e6608608b62ac6584695322a1d46932a2ec55cc92729884189f14a0e6958ab2e4b7)
(br 105
(k 7 22 0x9116a4c4549212526cc91a765da461fc4b85f88a11c2d94f2425fc7b07b1dc62d4d073176d084b9960f64ac538be2462465d82d94e25c6584b1d417e2e4549b32fe25c9cba2684908ae24615c3fb1e13e9782d88318e1143894d0e61ec4c9b60a72949187b0fe0ce3b9561061123484192e0fa4f83b07e2ec224a996a07e27cbf0732e45cc4492a04d1cc58c831b65384497a2ac1c24a8b60b64843e84b0e24c42949732cb7)
(k 9 34 0x9d8b72d62f4242a196f262524b29392d632461cd108315e3153b0af184249531ec328418ea4e4b6808ca712caf8c69391cc3449f0b72ac2dc4796b65d2309d906292a1ac60c748ccf8c931a2dc5a98b2f65acad8972a62bc9084b10ec98418a70ec2f69196b59c384628919523245256b1852f448cd131621c47090aa6a79762462dcb68c50fe21cc58972be53cb99430cc106a19233365cca98970962bc4f8bd97f2e25bc1f84b0ce2744f97312e2d41996e4bcba857aae59cb58574ac08d50c5c8230c20cd3b2be59c4e8b58a1a463244193e2c616c5598a0922185712e07e9597516e55c3f9832e65f85b88352c2565ba6624617b14150c7b0ce12c1d853c8321cbb0c911c27c5b17e1cc3f8571562a4a5a062ce16b62c40d5b1235345ad3b07624639855a560ea978309065d84bcbb29c40c330fe3b8a18a192331256ca68c925e5d4b583b2e69d96d0a71d448cbdace0ccaf87f11e52c999ce17c29a9f85babe21cb794f0ad0f66ccb68244a912c2a42b4b75fc2dc551a10b75fc5fc6145d714d98aba56244224751cc17457caa9575c4c08af28a714489b32dad585b94f06c2dc568bd192198528873154313307550d5b09085f1c41eca940c2dc57d3352c4ccc18c52921eca694f29639d6713314d50c9c929133272aa93f2b65244744898a2722ec578bf25253d671434aca5ad614d6d45ad430e64842dd454eccb05b90e0870eaa18a70a75cc6585d9932dc2e644af64182d95e0f63f8a18665ac68820d2b1cc5589d8198cb2bc29cab4cc10e418b51a24cc608cb15ea584e4731064ec4ed43176478234538bb20c3d8ab196a784ed731dc16a5b84e46729c29c8f05b3443f82f9551ec29c770b72acab8548419762ac3b8e60ee2d4468b70b76149595e91820cc714f32c2a47308f69c2d8529761522385c8aa2823b82f94f33e1dcbb875314096629560e2344909552823f94540cdb)))
(br 149
(br 98
(k 7 15 0x19687ab652d7315e19622ccf20c9789f1431765f815e50cbb20d530db13e2fc3b84b13233caba461762d62dd232ac4b4878db1dc6785d1b6338bf9362fc2a42d8ab136b584f8b8a1ea185290f32c29c32c874bc27c9794121e2ac504bb17e5e9a60a920c4a86993e36d3308712d42c5b89f26633ce105da5a1dc27cbf2762ac19d5728636c21cb708b1565dc9d96b1762744c87732ce3)
(br 152
(k 8 28 0xc9152b092f2865f4ba8d312e5b45a897aba2165149794314f1925146384e8aaae96d2ec324210cb6b42fc32cbb41433c5f8ad996b989c943524ab85c4ba89713e4ecda883286488b50fa04a388c929442c584bf09143c4f84f862524ba9395543245486593a50c3995e15d28a4149d2ae6084e92d09d2ae4e55528a22c528a90c2268aa88114a50ca29052e41d436d571925fc979392866242bd7528a6885f86796e1525a8529726b42e44e9ad2e6268ae9ad3042e45f9432baa48134c116c2a4b196f0bf31e9c94f2e652555041a5a688a192d2ec2ec4d8ab1061769695e0ee096bf8e31435dc9d8d316e26693848a9e122679961522ba348771225145a9550b0a769689d9822e50b5944bc5b9632ae514a494706950c55c9b08332c19265ae615e6d8638b513e69a2a1522bc32cd10af45529)
(br 62
(k 8 26 0x14e49cbb2ea34c4398f4ecb78b2a9e5fc1a56b10f0ce3b83389927c13e3b9362926789d9b609b514608b922a5049ca5e1b633c4d8bf5cc5b48588b55c674ab8672ac94850cdb28205293939156474998970e620ca395e2ba5142d90b332684a092913b1c2274638b531e224bb13b55c4f8d11b626cb704f9a615e6d88108e132918cf1163844ccb714e42c1dd0f0b59124a42b97e13e2fc579565e82dc4b97e2acbf96f21e12e4f9c621e1a249ce30a516d224414d11551225dcb590521e4bca2ac23242bd1517f5245fd2950c554a28ab4cc25ea08b7122684c8b561a25850b0b51dc12ea08992aa244559a633ccb)
(k 9 27 0xcf06953c472dc4d97f0a29a6658b711c4b89b0be36cc99630ce51c9196a25a99848c6493911c9489caca51db506790b2ba304591c226cbf84cccb21658c918c92fc94b0a2fe25a9c8db5b416c48d2d27c11629ca988e27cbd09c9a6b98718a908e42c6daae15311c6d8cb17625cad839a9658ca7a1e0d32fc4f88d06a2f4504238bd2dc11c731c262432d571734a44cd0f136ce84e49693e2e26591521608e5d8db2c20be5b89b2664a461c970474756b0b717332caf0bf21605f9a69691d1c65b9410879a665830a66196938aba9e1c64ed5316b52414f1dc5d8562ae87893996196266abae219634d8f08594a22c32c812ae5f8718d317e3849c87ea29712ae5744b9ab32e26ca394b2662bc6596e5048e865a921529486a21e2e6658a7aae29e5b9472825256f12d0ee11ce08c11b62ec4d81aa4e2345c94919c2925f9571714b5750b70d12e2a7846aae1528786998210e20cdb1275bca48398ad2bc2dce115742c5143397617e5d45794f1dc51ca28c89c24e4609330bf5248e9291a2b58b233a0cea4825a8a0ea1891d2822d612d3905b2dc948af27d5525e2ee06920cbb0b1a7621cd30bb5fcb985fa2a4bc2fc9b12f5042fd290c71a62a45392312325e5da9210e524db10b55c36ca092f18e4a436d1521e1cc4585da722fcaf14129e282b29572da5ac548829a24a449cd589da8aaa83c8991a2578689454e4554579222728a85ac815244eca793943c24e5dd5520a4bcae96b2e64eca4893a2a634b294f584cb05b1291025046889110e6591516b524ab987246272878db38c08316d3b09626c4c9232fe4a4ab8e30231165e93ea18ab))))
(br 152
(br 101
(k 8 22 0x3d92e22c5cd4f12a23c204a7ab609d2049b13363c484e315e25a175ab14f36c16e50c2f1c60f65d94a1a63b83b8db18a294b299b4ec5545da4e29a63c99a722ac5346844ea665141d47709d4ec3425d93950c152408a512c4b4d310b17417e2d53324e2bc5d8770a54ec356a292750c4ecab2fab2834ca19332e6528e33144ed1524417640899ae62665b86333c5ec9395b13342c205b510b2a42dd4315a2e22049d15515f286b89271c65f4108b28722b4a50b886113a36c4aaaa4142052d22a288b88db4a4d10bf1b61b6a793b08311e858e313b2ac2163988f6ac2a414e4ea16408948478e65b81a8418964ec478bf4cc12d484810a93148a9290ea2dc6884b95a2682a4772bc574558bfab636c3b90b49cc9)
(k 9 30 0xdb0a991528a594a48af1ce5fca692f07658cbb32e49caf95b53c15631c6dac64b4b39cf37651ca996114d4ec53cb715b64c97a1614d2ec6798b1ce55c524db27291823d4f2ae4a4a987722a6ecbf92f19e56d730a98baa92a794d25269839c2d4c131c5a87b2a4529b61cce2836ca29ced087389a1362ecb90e755cb08a29a22ca9c8738b61ce568c90bb4ec4ed0f09b29e458af94f0fe6989da8e29a39ccf9572ca524b989b0fe918688e71062b49f0a498130e5cd4d272176325152ae5786094f15e282ae8812ae5cc6d9451723444d96ea1813f26ca69b6a186719e27c5b85790f16e479573162b439d0b25a1b69d87315656d3314312315a2d48aa7622c5c98f08142c5285d9921a642d2d0a55d450d3303d8d24d97314312d51d7f063933594e7049276559291432bc4b4b72ae5f82d4a688aaea16a5d93918a2e5493121562757b0bf34c568a506297e36d3b0911a64ec9f062aae64819d272da688528db1a2274b708f16e2fc648a6a4e2ae62893aea12269862a1e16e9c9334b412c5cc5f8d2a185c4b51a23044089fa862aa4e42d4ab1822ed6517e2b42ec611a13245d51525255ce70db13643c4f88b14a22a4e48788b11a2b4690ab1b6648c98ab1dc1dc9d1a11841dcc504d8398d2538c129a22c5a8a518a268324a7182314398770fc2aa2768a8d25b8d38b734c43c909760ee3d83d89f17634c9da86176325292a4e3))
(k 8 29 0x828cb1522b53311655c39aaa14e304c92ba2925d94722a20a9c99b32253c4386584e4cb17651d554a409b1822e4db4cd03129242136739a127251c5d8a69473665248f22a9384782788f25c3a85d99216c3f847a92242999475041967398129240ccf9570cb4845cb0e0692ec14e5146932e5848a94d1924a4db2f691865a761764ec6585714e5249193334c0ad12929e64aaa5748a9651334149d854a7227e5d9961b6c39230fe5b8112568a713a2e5492ba684528cb13b2dc2b865a8205d996a089127e4cc9196d28a314c90731761ec568a516a5143688f39c304b1a720da39c5a8ad26615d031274549497e1ce4e491a1e31a13a9185d8c634ca683b1362942753f28e594cf891a1e2246293907b4cc459152522dc9f))))))
(br 101
(br 103
(br 134
(k 7 25 0x9585a9314ed0f2ea454a08c927210ca496d18a4644d85b0c6272272a0a56b989daae27256cb328a0b5126b395b2922ccb6919136c185e8d19922d49491d2ae2bc3153b1814ac4ed7527249ca48ada9a998939760c950454832899594628b50f639d1313b1925b4898730ca49cd9)
(br 140
(k 8 19 0x9d25617a2ae54a0a2449d2ae524a09212d427495b0a2baba96d26608b2ea1ec8113639cc2a5a2244c53d02e89d226988d13122f44caca12d2644887b314534274122529052a4999925946c8b51761764b499a06478369331333153923a09d294828909261944d882a5620c3d84b95a2044c49112b2d431449c62a068e840c9c92f2b642c499131ac9907514a0ce5a8492723145b83d93259832491272414418b523cab08f045a9a55d3113247453d2d10336c4d9a31312d68989311d52c62489a5621e2620ea664e545)
(k 9 26 0x324958bb89fa624e44c98a256b783b91e20a3993b09d6244c4550a518c4089f95b25e5acab88284ba56a4a160962065bc2cd5b3468594b1164ec5d863306a2854b2e10b4c45483b8a6a629994b1316444cd8508f17622c5796b5b44ac5792f56c31af615d4fc60d3b1415ccb5863296614b714d1022fca48db2564ec8e94b1614ccb588f27e1669793949c206938938a95ec9096f0c552ca293b17b60ccb84c5052ea4eca599111e614a2b121cc2cc505030c94145051517e66cc892130a474a49572d64ec73a16116b6842d832dc2ad9353c2a4d194b1614cd29093a62284216b092725e106958398ee33e5b8b59b35bca78af2cc55cb9b460a093a5998a2e64789594b5143265ccb32424c49796b62c166b9927326484bd90b28a2e6d188b36c20c345272d64bc54a760b518a2fc5bac20f4ad84b93b24e5585595e24e2bc49c9d29a5984b93b5149c8978ab20a4e4a28e635239c9694b28a4e4bf8550e6594a090529a4846c8b50be47a662b621ea5859c832162a52b23a514630549051025acab0692ec458b0a8a4c4508c511e52c49c62a7215a2f8af0529523984c8812744c54140c06952cb32724c49799315e59495a529e84cc4e8bb23a0f4949874f427452a762964ccb69151cc414528652da6cc9780303e0ec8ea562623e898a922562cc529310fa558999835141cc1a52b15467ca79491b64c45d8a518c1949124c27428a4e1f4479812960c49c8bd14220a54847b46485331ce1523285b9162644a44195e296a798313113342c730ab18c2849992b24c5d9360bb294a08a0aea17e2ce5bd2d324c38baae652c296a69411ec5144ed612e659ca592715e245890bd1927384cc85a8a1ce5293b5ac1ce6495227e26648aca099534a59411225a82fc5da8a2f66254115653c515af1612cd2b0af1529c88594131513)))
(br 158
(br 115
(k 9 24 0x5982a49c94a898338ad2be17e2fa6620ca29194cc4657310f52caf97f0752de5fd131562fc5d8e62ae2269982f95a2ae9494b0bf4745d839a1e15252d391a452c998c728a8f83248788e956515332724a44b15511f44cb394d2be36ca293110615468d0b53c21e9994b56c52c630b7b162b417da317618c9894f3669789793321644c5da76192554d899131a34498921272226b791d17e4a44745699a20c5da4e12955459889a164bc8f90e07515a8990517a564c58db05e5049084b2ce4bcad8bb23a43c41936073324aa8a519a1d45d8870aa18c4d90f23a2aebf8aba720ea2fc8f95b62427254ace2ae2ec41a762aa5ed3f15b13323d2738c6044854d2ea20a5695514d18255cae98924eac8409554a46843aa8216a6d84cd0f2642b452921302534a08a90832ec9499207531d391662164cc548c72725e89484da721365d8a2b66504828609c61364c8a7a7628a4a4549922424cd2710c2b44c875282564514c944d43)
(br 109
(k 9 26 0xe315e9581d4d3a0a63895b3262ca28305555f45cd752422ae4141d52b0f62a5610aa8711a4910958890af2650508a2058d1152ca9788f82055529e55c559224bd411650f66242954116e25433921182a68554548b722a254628b32c2a088f0ea2ac55cb093b16150c4c8b31565290615e4ac938a716e2a4529b312b2c257c9f96b15e1d4691564bd290870a118225639850905262304af1c6334689291d44594508b20c338156528ce4a4a90a92b21ecc492207562c8f8b318a4c52f4e43043392b1a220621c910a924ca685b0c70b6114a6a66484598b517325ca097a095166564a690329457d0529e6cc8c9451822f44c8aaa5261c5f52f42c1569f8c729a0a15cd2f2aa2cc9490b16529a52caaa664ec578aba5609e7196714511931c5b855a66504388e318a8f840d2f10263d6147442d2f25ca58998e238c558632de4ec23cc511611e4e81cd3314e12e1a42b843252204c58a7634bd88b24254899abe1551a44cd0b4fc3149f94f4744645848c94b2de12a4b94514a274558c523c498a713122cafaee04b23ca297b2ae11e1564eca92442a49d0a93048e95f19c50c99a4e2323148708592208f2a57b142256409292425145f0a5838a662049495221c8c92725642c4f0e326650c9488718a5142a4c147c4a44ed6f1332ac4e95e648284599552ce292414c54cc59cb792931e69cbba9653cd995718215516e39847966c4897a9a2561cd3b173276bd84b88f24c4c45094516e554b792929e62c318c5106af899a320c5ac24ccc4921252c985bb665544194f29a68d0b0c5025aee414948730f666c8eac2534b798b29e55c8c98938d0f)
(br 91
(k 9 25 0x1430e64fc3d8c3a965bcaf89d8a967c4ed2706921e14e9d9430be0cc41ae6286274909363442865285d8bd26c419150be22887a5e14d1ec979a61062ca4d88915249d2b0548d96251308a9522ec4e992312286b292f23a5785598742c2f8bf55cb58bb15e314b290f15512a898aab3252c555293162969c862d73474474b5a8a18a8c82ad1342c978af894aaa5748a8c517a52c2949516b2caa285da5e28a8284a9453243251907b2b29c8aa8bf42c59485a1ea1a9e071133585431924e40e635a3a09b31cc506b11e2bcab07310f50c8a9391a62c295a5e25a4a48a9052b42bc20ca91161b45848f2ba3484ac5d51d5049f8ad2728f80ea399023144b89d12a23a4589c8da448475413162b48792d0d28c845843d6131c548a08d620c4145118a4e42551d30a7044ad1f6440b66387323a1ac4ed0f1063644b816d0f06625e26d1d204574bd9672d64750b11d252568c92840a125d4512a26c478c718143c5a97a4c89084487924225c4d88718425d4525215431cb518a3640e65293a1d4184184c721e4644486d2645a952554959850aa47ca186d28a2b28a90523a314908d90ea388548484a921eb08b52320ec2a4ab1b22883893925626c3c8750da24c82a6208324c3a8a71361524791d10e2246c8c620a1d4568693245645492f17a216949891051e44a4ad192688962d650c9492735663c9691d1d74cc558d318947c4a57304bb123649993f21ea58a58972162ac698b5a3e8989398b2665348f9392ae53c4391d2de978388d91321cc8ea8225a42c979a22824bd2b2cc5044490f14123a958412524bc8c8a1b220a943d3115929a688689294e4344389762b4cd)
(br 94
(k 9 26 0x15244c15c4784b88f42c4593f2722b4484bb08f2a42ed150b311e5aac205726650c8f0bf4ac5691d10e2649b29e17623c8e8ad0e64e42052119452d1921e2328f8bb4ac9d86716a2448f92d29652442d032321894bd7d24244c4653907b2ca878979192c21268293910e648a190f1921ac5991f2ce5bcbb93b226ac8819611368e84b8bea320f64da66a28264a12de2cc3b86114e1ec9089110e628358a2ace19cbe887142142a7850a5e10eb794d040a5e598c512147cd311313f11ea18a296a2ccb991d13952c4e4d310b43c9591f0731a65f89090f2a45acb9850a8697a520ce24c50d3911f4ac2850f0733042848f93b23243c628d22b44c85354323e0bc910731361366994123e314909034cc89850cbb2724745091f15a2648718b2663144b027a1e23c5087318a29c1f8bf2420bc4c8ad06b18a2fc4b12b47ca931c4642844f0d347c47d3f24e26c324c511f2d447c629392a42cc4ed1f136284910810c93048f11f12f34d2b1932fcab)
(k 9 30 0x16656ca793f11e57c4ac4ecaf23e2fca089792b3144bd4315e18ea089b2aa19caf8bda4e52d610a12ec2edb115246428469941232c08285772964cc57a7228212ebb8952c2154a2a62528979a210e5049788a11f12c274756242fc284a51a22a4ad1810a5584085310a21021c8870a5174284930a55642ac7110f344a08c1050902344548932b4c48f6142143574574d3584aa8d13625f4a68ad2324c45f52715685a0a17e948a784b8d309b28449cd9176156504a90a52b412a5298a2d660a0a29a304628b34fc02c5295e09e9495547449c344790da0c63a85f18220438ca190e13a1045683129a312489990a9294ae85486d18412ac4aea5645dcacb420c68a854893054a9e478ab28456455d4d20411e59881304908d230220ac4a322762428ca8a142254548913140631562944c91ebb83986925ca68610813443c87706921c4584a9b216115c5695e24412cc11c45152905791e2c2528479560ea4089993a071584c518218a20499157614484264c5084254a18991612ac20919143614450a18bb24e718c52965f5150754a5410c512a574cc8d113a2ea2b90529e4c48f8cda860e6438599434ac152d284a98a26682931312c58bea2a2e6b79290d15152f17d1c628493882ac224262890a8a152948af4742ccaa9331822b44c95f0978d12457529e2c29f8488be25ea1899a1e6142ad15012d611a4c51612fc102cc93b0be6148a931242575450910ab2fa414a913a1e45d8ad2945152904b1762626092f29e096a18488972cc2b51316134425c878ae1330da55c909132be2ecaa91d14e24d612a45152915639a1664818c285812ea534b093912b4c4a083a91e4a4474832262949f8912ad65)))))
(br 147
(k 9 33 0x16e2ac999651a234cb78534558a7aaa818b710b4aca593b1411226986491e11e5a8555314cc34d15133485612d625615699a72266948176a7a064e4af95b2e6978e70aa96e414bf1324549094d25213c1d8570c92bc9c86511e4bc9fac239ccd8b08f65ac4398b50c2d64fcb70c15345952d28623c1acbb122264535390ae3162824a5612162829699214f42d6f19d25a594cd89d176244b78991ec17453cc90b32944094317e73a262c25bc4cd2b0a6a9e5bcb296715e57d8b16550c949b629a4ac4ac912722fc5a8d32524849d889a8656c9990522a4bcbd0ab29e8e82052b156a48b58bf15e14b5848f2be14a9894913929a9f8a5ab62b644c9d18d2dc9789c95d29a595430648b7584968b518a2f48ea562825943d93f25e2f447ade11e7389c94b2ea5b4b295b29250c4789d3169989994315e156819b68c84a8a51b629e8193311e5bc4c8ab27616e9c8479765dcad8aa94113a2946c92915531423d772664ec504bf25a648b29491325ccae8a19922ec9c99f31e4b42ad6f13944c3692127e4cc9d9ce12d3466bcd985709669ccfac236cc796d32e61c4b5672fe5f49d9192724cca495b2ee2641925faba9582445b8db50c94a2a17e282a7a3a718508bb05096e958a6a72142aa83694d102344a91652529888e9b225a4e4a689596f4c4aa915189262c684755520429a2b9333446c99216e1428e9492ee3444bc572d423c5849c91d324d5859286524c88d12624884d91d15e204558bf11d2444c85ba723647b0d922a4a4c1057a6657c524b286333e5fc9da865bc418e336c244988a10912ca548a695623a5f89d12f2d42ccbb39d0d)
(br 191
(br 48
(br 109
(k 7 20 0x2442a4a514a868e325c1c6a794223e5e8a790d23e31cab1312cc4cc9c8ea09112c9d10518a3e83a90320c4344ccc70ee38c4e8b31cc1066396e0914644e53126c5cc63a3a23266848a1628a2ccb98bd2de4849495d29e4fca695743c50c4e4e31224382d9430e347c398bd25e17d5145bd0f2cc4d8a4ae64cd2b)
(k 9 30 0x14a294ad272152a19812da584a49312aa2628787508f95621cb696118a4c52b1a214e6c8a1414c485353325a4849c9452aa43c5993f474414a091d266514ab898a1e4e4a48e310523c9f9555f43149c98b23a5344896716623c878ab92b15a8f9451615f45054325a4fc9922a1022948f8c0a3a5cc879552722eca193f59421625c2b4ab2e65842952b1335f41cc3f09743c2948f414598529c61ec47c8727ec790d12b4a423d1311f11334c44d031661543b8a710e53c25d4308994a12ca491d20a53cc50958c515297afa0b33153f05b2425f85f94325e4749f93628629a86a1e2820fc5386b0ce1eca684f17e12d0b2f42642fc1ccbb1c64b49c97515a2ac5994a31e9490523a22647cbd131166ad8830c6166be88e9290ab4c50b39c1e43b8d11061c61665d90e2fc5e8ad10218a434528bd1662844188f2ac2f47d08713a398539430ee2ad0b0ab14150c528aaa164882754321673855841976284488872be44c2ecb318c3151509d18a4845750514d09436852922216aa8e709117a8a8d08c544c43c55a52549921394cc3242ae3d96526642c5acc762d430a1a16d98a19194bc4646314334c192a1a8210662d551191521f48297b192254479851325ac4089d1562254f10b25e50cb30d1143464871295cc0ea1344086715625c6c89d2f6a08bb106324e3039b1659caa95f29e8e8c48675455aca08a1a3e5bc38d611415cc51498aae4b455d1d073216b29672669584485e941294548d0b12594688348ea36459431d4126428aa08b317a9989992913a0d24394d32461c69a1621695a260ce13c568bb08a1b46284092a21e4183aa320f671866a822568e8a0919106584628a11c64c83397a21e4589597e0ce43c9d26cb7))
(br 59
(k 8 19 0x20a2acb99552f657c2c29898b4cc42c55a260bb23c2ad3f29e4748a92f2f44aca78bd1566d898897a9e2f44389f90662810e6d98a44d4509ca267382cd2b0db4cd490871ce718598ab0573143d8550e218c738db4344bc61d0b17e26c4787b10b294b29452925acac95f23a26471a06216535312e6295052662442956511339c4cc82a5e28a1564ac4c44b1cc718b55043145f0e71052ac9b0a098a3051d0e721638c3592b27e318c585f1ce868858a4a664bcdb0c5216438b28731ce4bc3a88793653c4cd0b1b64acc197a8c84ccbd0bd4acd3)
(br 26
(k 9 25 0x1494ac9f84ad6b2326d86da064c44fc7115a1b6c4899aea1b63d8b98b30f62f48f921145132a48a4a6682853d652aa2668e96e1222dc8c8bb152648668732aa624bd8b31c6a08ab882a66858a29ce14139c9f9331452dc5e92b1411415549f94520625cc917689820cb711636c4e8bd1564743a85588f364474990633243245511d16e31c20d0b1ce1a23248f1132ec27e8c90322c4c4d31cc4cc7391d29257c44d4f2b62522dd550d142c20c5f0ca3e873855a1651415a52aaa2ec5e8c923a34c91089a9e23c5d93f23a4d81b698a6687826c8f27e57c6991d2aa47c8753455c4c4465054ccb7898a1a18e8792908b4aca793f0bd2fc4ad5911f21c595130870a5504c90c709b4cd1d07b29c55ce74e415227e8ca6629e2b84b9194ac5d89994e26c534ae94f2d6478af94129e8288709597a5bcd30c639c5bcb714923228259a1622a1a639a6215f4cd83082a9e5046494d2b25bcc589b1ce4fcaf98323ea2898a06978a29872da294828c91ce3154513a988871135044a55914565c3a87383a8d320a68a3e22ab98458acaca8c87394f2e6454829492324c89489496eb58aaa161454c48c9b62525dcb99812ea5b4c395d0ca20a408db232274a490b2829584ac365191b6528c50ea5ac9096d322524c49392e634ea089ca5223eaa91531c554595451714a45554113f5244fc810db1365148c8a727e998409332fc4e464a0a34c4a4505332dc8785b8c928295873941484e312922a4acbd0670e725c2d4db17a1495ccb30c992ed98c71761664586894e23e958178648becf86d941334232878c928223cd992b2dc2cc23ca522a1d4608650a531c5e8d30e718c344a7099192316689412dc5052b1cc4ac9c86306308f15c4599217a3d97e1a23251343543)
(br 37
(k 9 26 0x30640c8fa622169f8bd15665c53d7b10357cb38a7aae5cc53d3913118a10f58565056a629c9412424bc85a661b60db3151f52447c6490b16ec48a6898aae4b4b393923a514a09292be1b64e4a092928a47444a6629aad84fca7a622ccb70d1525550bf13653cd30ad9312822ca96840939514419214cc18e5e8db13325c9089d176106858c917e81856d0318c2ac4d98b2dc5cc859a68c84b91f10b17a6ccbb88c8e6478bb1362dc245730c634caa8b313331c94ad612d2724845696128a9992923a16e5cd3f3122fc23d5b2ce34c8795529e7180ea648c521e1ec5849c99f2922ccab94d36c1eca096e555331332be66d830db17c3184653320c4657b017cc516a5d42b96523a43c419554cc9f97b0c66cc5bae634c5fa1a216738454c914a51438c910a757c4189b0e725cc382ed294c439d0f064a8a52444939414858989294bc2dc244a925e2ec5989750438ca493922a414a28a72642745b8812fc324a295f29e20c878ad12e42c4e94d1a228a9f9332624bd191452664e4bd0319b64cc3989f97a67c9785ea1e2667182f58b282274b71392fc25c5384e9b615c2f4d116618a9785496e6488c8aba622fc9494d2ba2829999f25ed9a1aa189485b8bb1b65ac199c64b4bd8a19063145e8d32fa584858c71662ac8708928616a455892c23120b7625435145cc5f0bd3124d95b16750420d7b14517a70d9f14364c4c4b0850d4562496993156a794906390e23a539410ce18a5590f38c224408834cc16e31c6289e16e2f8bf21a59c26d0f22a4749989121617e5e91f34c53c8289d18a2d44096b14a2acad96513929e50d5d0aca7250d0f10b0e6ab88fa5a47447d3308752429cbd09110f344671452b)
(k 9 24 0x20aa190b294418e362c599334fca08afa62c591950c2cd6b12f2826984b8aa8e634c4a88f4341b2878bb272b2847c99b167191d2dcb9a6241a7e5bc539672be4bcb99571664cc8e90f36c11e504b717e2d6c48b329234c50d0b06929c2dd1f097475b30c92162cc5d8c707b23c5f83f40c4c55b07311d2fc5e8671b642c638ae15b23caa8910ce31ce396523a57c6990b2062ec418c626612e5b85ba165cc6d95628610b2a4448bf2d62ec8f95f38e2524b97325e1ec25cbd1b62ac7339c2724a44b8a29ce5cc594c099f4649f8718c6a18a2abe4746992d14342c47d2f21c21c4b89c94525a2fc9997b5ac2184f0ce0b71cc8318929c0cc1b0c567c2fca28b5a5e5585f0ae90e858438c610e2ce418a712e6d8438c95bc2dd0f4ac17e39c9f9c636c8e92d1932cc989490e743caf85f94342c55813cab34c15ca197a12f4ad5b1295cc4c44bc859925acac96522a4e4a495f25a4744c8bd40c4c4b298920a26442d411414e49691d25e206ad8558db4ad1953c1a62a4a78ad0ae5288115f2ec5053f18a176858528ab24453c4796b3121a65b89714357c9990b0c54fc568e71392fcbd15f216584548948e72b46094f122aa85fa5618215f39d4518a40c504738ad16e204a906325421cbb1b22162ad8932513)))))
(br 59
(br 105
(k 5 12 0x2b52b43cb788729617a27887a9a18a1f95f22638c9885f)
(br 224
(k 8 22 0x9093a2aca915b2564fcc5a162de5ecdb0ab4744fc4fd0b10640cc50ab39c2944c88791d42c73887276a28a08c533e36c4c8871360b523d8923a262879c616b42c13a548bf325130db16144c324b08ab42d5f12f18228a6291d1c657c5498b1cea48898b325e5e8498a918a276529550c62bca69b333e18cb788e8e6b998b3261ac9d9b620c36cb30c938c09b4cc5997a2a47b14b0e64ece70a59ce8985495b6246ca1a0bf4145e9332be4fc42ca693f20ac594b33e18324c9f9361662f89995e20c4145fa061768982949305f1d44a9410a50c65788718a2741cd0b1a544cc90ab99224c9f92b38c25a21aac96b68462887b1625685859a8a20caf9031c66d89f95b2ea434a692f39d19)
(k 9 25 0x5d8454c917a5490313341444ca7a162162a452a5618b2665943d89b2a4898e714a7189594d1c62ac609032424e4989b62164ad2f02a497a1a99abe1655ac95882aae4bc595032162f4c5090a9e09636d0325e68c53c4e4a093f25a36d335cc4fc6312f11e2fc5794f29a18d5b14f52c5150f10b14b36d6f059a9e5d82cac5a6653c45899a16498a68a69565ac9992d2ba5945e8e712662d131454ac534ab8c50bf414739c62661ac5585786b32426c9313338c24d8b3122ec4fc5789b25638d5b0bd1ec73a1a8c989454488b7a0a2e64acc510221cb289893f10353d0b103216c5855973192a6852ca796b324b287b5b4af8628b52722bc608c91566d85594f4744144c4ab26c4743148584d926b09332642fa4bd3130643caf8871324744593b51424cb593f1b621c8e8a0a761b6629c608f17e85a2620a4c44094f2b638caf98b152a480bd133165ac5d8e323a56c9993f21e4bce705fa56314bd0ab22a126b28af10f26c6281cc49ae64ecdb0879b64186d9661b626ce312f2b63d89892f39c4ad89155192898958a918d0d06092b2ac4bcb31054c44e85f1312fc2acaf10b5bc2f48f21e31626d0d06720a2ac1cd0f05ea58832261316245051321643c9992b09d31424c85a5e0d68e89790b26240c8993325643c8e83a902598958a28e629457a1a6485288f27e4ccb29c635610f2ccd196552c8592111e64cc1819d612d68185aa8a1415cc4d8ab4cc719b626653c4cd2f272434e7465d7)))
(br 48
(br 224
(k 9 26 0x47897a5623a14a11e40a321a68f899a0622c549910ab1c428a9585292f31c5d84d2923648e93315ea08858ab2842952112b43c68a0a2162ac959713125148a8751b2504489394c455d2921a44c26643c6292122a4b82294d21e16c9098e1a643862a26136484115412fc4ac878d35f425e282699134ac969212660e6ad95709e57ca691d42cbd02fa0a23c5791317e4fc9992b13220415229a4492d22a514998c54e4408449764c4908d9504314a690620a29a578bf27e4cc9595a25628a57d392f42643a8550551ec999a51314552918943c4a4a291512b50caf88f1a543c8c8a2b2e2565d8c893b47c628a6b1623299a5e2d655c58543252454a6889aaa23cc18bd95d4c44ad6f0bf59d0b0af0d347c2c25584a364af8c72762aa7193f21643c90a3a5b8684a51194742248ea8223a4c8528a0a869c8909052741acb78a70be2fc4589715a112489211392ec4e9262e2142d08d0a9256c68a8a0e32ec50cb309d2b46248143c47c8e899a0a4c55514322647cbd089a8a38c869311521d44357d4a424d1539cc72565f4969711052bc948951a25ec8689591214aa289ca2a2564888f94928627244a9a18e4acc50a918a414958ce15218e9597a152534689060c55143153325c314454bd9522c25b8e321646486a3a2565344a9151414149493a4844a4a6895a92514535673163145851d11d46471a1e6d8ab8459a117b18c8e90b15a528b70a515aba885a2a1152bc711194cc5e89992e14a548464911540b2ba9b22265548ca422724cc4e88ca42365050a92322b43e95f0a52744650b0aa204388d910d4a45b96d43c164718284ab2a44885492b36c858bd20644c4ac9d314c9)
(k 9 28 0x5b4998a2aaa38c9096712d23ea795b14f11d4b48fa7e216c989697121653d7510f524828738998558e62585f2aa15c5e88b3361c65b8b9933292958959b61ec52c87119099324c51192565549b0aaae6af895a1615e38d0f12d2565041252110b2b42f51f2664fc98a262660bf62487a5642c6892128238c988870bd44c9355c28a4ccb71052b4858c711e1d48a90d13f2824ac455291292b4290ad44c20a2e8529c68788790526416ea098a1454ac8f8b2a1e5e852955244554529450d91c44891512b28442cd118a414c950c2ba949311b652cab89d27e4cc4892111e2aca48630914344a50f1194b4574bb0968e664836d494745ac99899a1aa289490515a2744894505f4345151d14f2ec4653325a2ac50c8f24c3245d55f40d2f082a4223c5785eb02242464829925d4868992ae2526884498e121324485552b431c75181192998d08a0992488738ad4c4a482749909d32425a4e9225d4245651a9684a48a1a621322b50b20a1193252108112216e828992244c48c9b6b88324ad2162e2489b229e31c4d8b8a3239c47cb729242c439214744bc9896f2ae5ac5153320a2bc6d886a9642c6989796e4a4968bd43d4d10d16e558d60742ac512aa14a43d6f1156241f95d15a18a26ce30ab28682832a5221e3c9450c916e5d8818aa10529531145252688478db0af2dc43821126414718ea133504194912ba414718c528a2849905ba869f85d85cc7323ce70bb16e2fcbd032a8a2f44c92d18a1b4ab8911664cc868e71b62a440cab67c2e6578a520a2dc2dca926239c38cdb22c1c6998bd34d39))
(k 8 23 0x26257c9f96709b36659c294739552925b49fab657d571332725252f0818c762c7196747c4e48ca8a10e2e6abb0620647cb989c95e26cb3955126524438c75ac2ce8f90f1334e46d97a0e34e4b7057ca95352905e97515e57c57d390c94bc36d490a9534464b7081192aaa6662455ce717618d0d13316e47cd302ad195cc439450e356c4656b1ce24c5b92953c64c639292ea2fcc392f32e66cd988cb065acb3897a06858a784997e5f44094913a29ea28b318e47c57831d4f21c55d2f06356c4ba5623e5295710e524ba85ba42152648bb0294fce30d14e439d5d22a0ba5749c843c8139d4508f192818908da29e514c59661524c861d45129174bd0739925049990f10f2f4978752442dc5e98a17616e2f50f12b244245390c15542dd9f18a11e62497849b16648389a686832468a1a1a21b45d2065d4489212bd43)))))))
(br 96
(br 161
(br 109
(k 9 24 0xe12522f44695726c1062f952334c993b04c906414a10912bc3a8c907123226c3252928a19c5c52f11a2a44191e1364a57f0911062853f1671063349d12939c2e417c439062f45785b08f24c2449b28a55464d0d1392c69d89da56638126478ae90663905155204325710c495e3d81489610e2664989d4ac17c470c734d1f1390832729e96124e2041d5471721429891908343423e418ce0ec23c2651f11c2856305f23e9589d8a13144e89b0432f4b711f08d524c59591c24143a8bd24e25e9e84acaf2e4274a10b52c24fc988af22a9489e89e95e234c911f21aa285e94909d47c484af6742843a8913164c48c9ce29e20cb18670b52322045f08d4344e88f0af26c930691c2628d78aaa7e5fc4a4e718a2dc438bb8af27a8f94555cb307b13a2425995f25609323d2f06891e4184789e1425484796e272579760962ecb284f0be2ba19f2544e9668f89198e23e50847a762d416c598bb30e58c5096e1661fc970bb2e49385a89709618c5b8948c92844f4bb08d4ec71d270a140c5ca9e0b35ccb18972922e62f90309739c939194fc16c53d6325661ca392612248c2049726ce3)
(br 115
(k 8 23 0x14b22610c4b85d2fe49cbd88314e56c948f66cc819312a60a7a825985995d464c3898abe2fc53d4b0b320c29e59ad613e5489499a16687863a068588983da065785994521e59523056a1614f59cb32062bc3a8c714b48c2cd5b15d54c8785799a2d8828b912327aa2891aca5542e5030bf114bb04189e94e5d92f11e44c639314ec176246879c25145151f11e594a687f0ad0b62046498e152a088f97f2723248789727e27a5d9660a92ed2909509538432545252594bf03da724c85385397e4984c8932d4e3)
(br 112
(k 8 18 0x4f4a297e47c58529093234bf895a9217e91927059a3ea9895a762ea514bd15e40c5b4aca729217a8c89315e2569c8a4a460529089588a08a898b18b71022a44e8a2a428f8485531672447d12b43c47d292ec08d2feb1a5621c5485f8734f42ed0316621e54cbd08116658c90a3e14e27ab0a5217e2b894a266985b94e27c21cb71662a4d313d64c998bd15e2765250316144c64d5b15f42c2dd1913643cc70aa8811a424d2b0935948a93d15553c5042ec8f40c5249fae628a58c2d9532069d85f97f4640f64e454d2b17636a149895545045da7a12e20565097514524ad07b464485730ae8f82a54943ce3)
(k 9 27 0x43c26c2b221c9b1945142795f142434498e61362b9a648c9d93f13b23c858a9a8e13612b1fd670571d4c993b21a2645a9021261cc4f8b340c26c4ecbb11e89834d152ae5948592322623d291232d611c438a98ea4ec54a3e1390d34549b2066382d92316644caf0bb25649c9e93b2164cc8190d126538538af18e1fc584568332964ac3648191f2fcb30b32f431c5782bc8d2fc2352f0ce1764793d10b2b440c5f94e12e2bc3b07317c9308f0be206598a7145464938ad27a52c8710316615c4692708d18c4ac859064c89595711947c9d85f9b22a6818ad2c203e418af13249c9f0a297e5cc3195317a07d2ed3b1b21d499859a062064185da1a2583482da761521584391a5041d48196b28a2588f9663165d86c93b206ad8ad8ae7199212653c2324191e6ac27c4790d26216ca12fe57c9592f14e11a878ab95e14e112a0a7611e6483da3e18c43c948bd09b514409132822aa9084d8a715243c6890621eaf8c52ecb98a5841a166c8b520c539272664fc9797f322284cd9390f661caa95f0a947c1d4af2762529597317c4f44c56111a4e426d2b0c65fcd592719a2e425d3b2465cc6c8af23e8283d90f10632424c6917208c2193b15244c8687309b55cb991f2465f85344bcbd252a59192820816750512b55424c0ea95896284ca94d5cc21cb992a1594ad152462261d85f90f08627c9b14b0294ac8695308644d1f09d296434ca9711366296612b106a087508e16c20d291612fc454b308129c5ac9905b0f61324687d276508234731321d454895076335050d92565e8448a90b231c368a1132204b9053a3e5d9a61922fc8f88f9292822d4b884504b2525f8d94ac45494aca0963445a96514e3a86483b56416d9f04b534998c505b29e4c8ac9415fc2ca3a94128e3d8948c923c554629764fc4fc9b38cb7))))
(br 151
(k 9 31 0x34c475190ab4c49e84885ea722b4a29291324742f8b30c75ac5ccc91c22dc42d830b9a629d840c6da7a60cb5abe11e86823a4d9a61b65993952c2ac4e4a09b6314828b323a264708c917ab184d94b1c23b811e559410b65245394b1b68195f13a4a4a28e12f62ec9d9ce21624e598858bb18a2cd6313d36c638e74654f09490d1322bd4f0be384648e70ee23c8c87b2962628198b54c13142cab56c49c504949392b22b23a85a95b1b65049ca7a166a68868b73157313d29a57cab9531425c50521640cb29454cc21e5d8559b621c57898a161266384153134c29c6d85e21a2744889512e1fc2ecc918e0fc29c9f17a16e1786990e08c1d8af1b65081ccb720a62c3f8c717a21c6d88e176d781a4d317c4685c8989a62dc2b44f8a11322f4930bd344258b5a7a2628285b8c617a5d85d8ee126a48af26c382464868bb2dc5487754cdb1222344d90f0be254318a1096274d28a718e324499052321b221a5e86913a0c63995311a0fe6389335e12c4d90f0be20a8c96e28aa487713e1b657894919296344268cd1521944a8db55c36cb513d2ba156aba160bd514bb2cc2cc9e94520a2bc9d96538436c36c771525944b8a714227c558b720a4ec5798a9588193b068ac6484a680b63996e524a704d4ec2b87b12b2ec5589917a6988f0ab2be2dc478b995f4cc48857a0634440cbb08e34cdb0db1a2638958db2066489d8bb39c2ed5b13d064ad66d8b920a16e53ca491931c5ccba90538436d4111958ca68a98c74cc53d4516b25c27c508ad122698ac94d34421cd99632a653c8f25209754ccd8cd1425d8999ce18e8195b2cd1f)
(br 156
(br 91
(k 8 25 0x18e1c69d8ab31a4ccaf98f28a132b28d109521a53838d73276634d307f27c1a4bf0e311e4d85594b1364c4b307f1668784c4ab0be4cc898bf11e12a7190d1c22244d8c5232ab83f8e322a134a90a992a2349d94b1564548683a91511a5ccb288a14f55cb29332e64f45f90f4ac2cc4f88988a254718a70962a8474b34142343f8672ca414558a92e49309312a19c958a70b62460f6898db25659844d73256594ab12b43c26cc703b12a6997a10c99314898d312627c3f1562ca5344ac9da823255d0365145e84f94e2ca314368fa141314b90c5554688a901490d62468a2a052166ae8c50962ac2351303f3442fe4ac3491d264e303f2a4450c70c72cc7184697f36c6690d2542cc29c6295616c7189306491a4f4a11721124f8bf91d0da24ca089f1721cc468ce17a688aa13b3249ea628f826c9197f1c62549e9535144489e8ce44c0b4a92ec0ea89855a2a1929883f20a2ecaf)
(k 9 28 0xd3094a1a2ac59a56699272be4fc1dc244bb47c34d3d13310f04527ca787f4aca387b27e4a57f11e5e9032ae087a565546293128e4fc918b90f623c9b1666385f1062661fc548c744c2325e95e16620a0fc2f4770c647cd321a51c479130be20c9913b2fe4acbf11924e2fc6992929c71822a27d894ac818750c757c514bb0bb2344cd271154eca59293244ac2fc5d85d94e23422899514578244bb27e62ca59272e653c8f0da0c54ad0f0734cc47c5708f44cab90316b0ea26c26c07ab5a564649f96627a8990f11f4ecc700fcb36244fd5d12b21c5f85b08729c488538aa40cb98ae92326ca385995a14e9d89599215a5d9c608258454a52708718719052ac4694b09f4cc38d1f14948c508c4a62152524819315542ad270e14ec2a449c751568982cd231764eca295329240c98a2a57ce70698869476244797a4a44a9552e22a4939a20c70c747d0317a59c5d90f11948cab9291232c640d5f11f3849384c96324e99854a76132164a48a90ea5c8438a134c27a47832a3e578a593328a2f4c597f29e674ab8a693d47ca487f0361349488fa2a58cb318920a5349394155457c4c9a503638c8c81498a624c692943423482a621c62cc5acab2522842cc5c8a112643455957252504990ab2ec1c2ab95e9586286987f2665983f9362665c870aae1662550f0b91a66388c8da11a5e85997607f34ca115e11a266bf92b09538cb08e10654a45c95220655c9193357c15e3fa4e228434bd15216647929344db))
(br 176
(br 91
(k 8 22 0xbfa8e52caf8aba8a1429f94d16525671aa68e97252c9f8e30d24841ea9e1534ad750b96742ed4104157f296958b32de484b995f21e23d8f0205551729888918a5144c5051c24753b1151725f84cd2b1324ed270a2a621728294d365412964ac4d8b924203a97249a0a2ca998a915329c4152716a28a4c8e11414745d8c54644c4324ab11d4ec4cd4b13b2ec6d85fd5727695894894aaa4545da4e2664da1a12914f2a6959662ec2783b08e23c5fcdb13648c1d4449471764ed952f42a69595e09b2aebf8932e66b47085e99542c578b52522fea6834d2755442c5eb3617e9d89f13f14b55c5daa61b25ca2613f2cc5f90b2fe31c42d5d14b0b32fc3987f22a49cbf96f4ac5d88e92b38c898408c717e43c2596a066574349b216a2542cd1d4846dc878954ec2844ece336c44caf11523a324a90419263645a8751522bc509a22262e6344b32de57c4d8af2f53d)
(k 9 33 0xc92164f4938d117f40c8688592a5545a86494e4542ac750d0a0a254a090d106454879452ec2ed4d1034742165d89f21a4546c94227a4548695323a5ac8cae623a256205055941922444b844a0a5f8a114e4c86c8ab17338c7f08c97ea483d8bb2bc42c559030f60964f91d1325eca996b22a4f45c98e0ee28a5590b1a2554a591555c4c440c898d9324ab97357c1f4858652a442cb585d2466283190b10b4fc5f93615f3252909493e44c7195f2d66983d96f1660d42384f2be63c3e8508bb206bf85da7e226a784f9292e609b166958ce4ec53d130b307753c7b07729e2cd6f0750ac44c7d10d57cd30b3a321768993b266478479412564cca59732be2264ac3d98e9e88993b2561d45987d24e5797a2d627a4cc4e9292cc58ca99c664c4a4bb1272524cd0b099ad6ad854cb348c9d85f8e355c0eea486927e2ec4f8bd252bf859b3a10331c4f98a2ba3e85995716a29c4d87d09b0ac9d8bb1924a4578bd18a21cb790f28254c42c5eafe16f34c670b31a64fa5617f1475ad2b12b59c629552762bcab92927ea788193b2e656ca496321e26ca59230755748a94f20a5148f15516a34c40c5e96659c5d849a524651338425687895b261725ec9395e2ae9889ea7e57c4c4938b953c256b593346447443d2b69c1c2aba8223253c53d3131629e4d91e1a64cc5c98320648cb993f32a55d6514b27640c6992314f4345705f48295d2825cc319294aca788321a314aa8fe2568785994257c9f93113355c47857206bf868d3d26648cbf96514b40c6390d1ec2d4598999c22a415287a560a123c9f98a21a94895a3a10d5fd4f123176938548a0a3249c62857192474ab38c4f487895a8a504a694718e52c4791926657c9f92124e40c40d3142cdb))
(br 171
(br 91
(k 8 26 0x2aa4ac9f85b13e58c918c923a43c2aca7ae654c48d3b23e05f2d45787318a07a4d87f0b658c831632e659ca70ab2169984d93d07652c5384b57c15695a2a2264ad9314121a3248e9930864cc948515552ce5cd2322a16cbf0a79734ad6f0ab1065481ed4b13212c8e88f88f12927a2a8cd22a5584e93607344c558c732643c4a8cd42c42c259192a444c430954cc564c52cc54c599231136541cc4b1125fc9993b15e70816695895a52c494108f4f46888918a4fc2cd0b08f26c5557b28e262b18af2764ccaf9b61415ecb2945155256c48aaa2664ca98952662d4b18948ac8c96249e9412a648d1509da2a628324734642763a92b1c264c4f12b27a5cd470c72562ac3692126651c8c8a12a4e3)
(k 9 31 0x27c9313259c3e91312b164c88278ce17e5394921e46424c8f13d12b2cc8c87e1c64ac5390e04b4ad1f0bf1362cc9f29642ce12622aa454a296526642c26c539c62843490d2623644ca5218e5794d12b12b474a086905b15c5087095e27c818d4a7603c2322daf615338c7f0e242c0eaba87313e4a4578c72ac2cc8585b1c64684ec5994b12c578ab2a4c912928248ca99591325c4b1870a8a52ca4890a7627c58d1929a20653cc58cd2de52cac9452528e93321e2bca390d2623d89589994f22611a9183326c8f97a10e42ca58a92ba434b290f23a554384a708d2bc1c22593e4c4c50ab57c2d65589fa16156478af1a2828b393d0a74cc2fd732aa0bf4f54f08ca66ad88193352c40c54d0b5ec26655a762824cc9d9c616f42c558bf2aa56ca591551440c9d87d1554cd3f11311342cb293f2e25049999d22a9481ed1948c2ac2d9054c42fca593157ce714715623cc74548794f0aa414a28751a210e4a8910a9274474b90871ec53cbd0c72849985492659c5a820d032522c640c709c64cc4cd2b26c26d4911f1332a4af052c5596b22a5bd7b2461cca48af2664d91f09d4ac771631c252c9d93d11f4148e9672924cc9598a0a96245788f2824fc24652db32de2bc8e8ab17270462a3e534385212524c4999660b34ac9f90f42c5ed0d0c957cdb))
(k 9 31 0x1b656c50440c919764ccad87e166a58718d32ac9d89b21a152bd82f43f2f68982ac5d8d30db26d6b57c2ec6d82e22659c5589b2824eca493102e20c71a4e09f2ce4649887e858d38b98d321e6d88720656c6386d9362762cd930e744c1524a51f08c9ce8988f8d311c27c9b1131fcab0b326259c2d94712e4ccad86d98e26c8188ca3e4ec699c615642c71a9e13b1c6a29761c62264f4e717a34c49c859b6136879710a4a328fad633a3e36c4e99d21a554a394926249cbf8bb15e166918e30e34cc5ad4f11f41436d030bb1b64b8a78e331c49c9f27620a5582ccbd56c56c34d4f42c2ec58d1f16624c819312765542f8af1c689871836d4f40c8f8691b24ec5789f20c43c5ad0b1314649193311324636c71a4e1c6bd8918fe15657847cab57ce71ec2f49e8992762525589b2e6204b28a298e2a4aa90511918e9890d055a062cc4c94b21a26cdb0e7276ad85d91947c2a5330bd9b6232738ab2aa52446a462b22ec2ed0b21a264a593327648c4da4e2322aa8993327617654992098952bd89fa32156649850955549485528a2d42ed2738c8f0930e315652c4e89910e17c4796a43c5489f1a236c5d85b17a2cc1f48991d27a1131f4b5172344348bd1d44748794f11419a9d8bd2541769d8db1a612e2a4e35542242f47194524c9b1551314ec859332464744c51913b34c24d290d21c64c4b50e35fc5eaca0432cd0505a9562545d8db2bc30a4649f07d2828e84e88f36cbf98b07b5ac4f4bd113324324ba965112558719232ec3255f073226654d28af1522ecaa8a09561ec1294504d1548304f85625cb547cb7))))))
(br 91
(br 156
(br 99
(k 9 33 0x1728f9312ec2ed4f2a623ea191905db068989da5a4f44c45848aa464148c93d302c998f11f5fc5bd5711362c23ca18870fe63c979572324f49189da26c385097a22a38c454a923227c3d90529e1ac9e92622624647ce327a53d6b06697663c979571426742594f126d782829d9c6b982d9322bc1c2418633261cc9e8b917c44c5cc6796f3164c471a462d62d889a5a0b6a78cd9062bc8e92f26c5ac50c4d9312329196624620d3312343caf8624a11735049d95f08e2ec1ed310b2a26224258c52beb0865c6b3124bcb795f4f45cd530af23e224af86b6bc2bc9b041a262cd4f2ac0b355d13176226498bd28221e3589b22c2d6898b59331334bc4b5292ccb294522a48ca189f0f624c9d8548a113b44c8309d97254c3f93d3165fce311f2f438d0534c4c4106b18c910e674a099328613d7f25a4ec8782850f2ec0cf65c832c24f4aa9192a6b7867b5e1064f82782d84733c9b17f226ab8b898928a55c8a90519713c9493153c19e559231a526caf0284ab20c9985d9260ab58cd315e53c4f8b947c1368984b2de4ec5791f13120c5f0832c627ab78acaa62a6a78949120d6b582857f61c47c64a467186991923e2ec4d86d13255c9d8e115e314a7a5e0c912aaa95925214247ca50661415d52f28a2b28a852899314284ab95369c47c3f83f2e24c4a089318a468bf94f414b34ac1a417c67c48c4554321c9da3e4146148f23aa092d11d2bc264790af286b09550628af504d296329a4744187517a5c85ca9e15f28623d41132534aa8791525948d05c97f1c50d0b0afe5545e8b925a4144690d23a508b98af29e38c9b14f21a1accf14305490e5085095e2b2a78948821428291d31e5353d04aafe2bc4f4a111f27a4bc8792323c2589593b20c4d83599e63ce10a10a91a4b894f08b624c787b052a3e53d4d4c4db)
(br 105
(k 8 24 0x63c598a197a54c9896529a38c918c58be44c114124a191f2244c55d232529613324156512a2629e8248e13445981e57112a8a82e4d129a51cc28ad2ba948499311423448aa1a1664343e8af8db2ea4ec5d89534445844a825ea8a31613e8699a18454821a5e89238ca693d0e347c154610bd6346d92727606b2845e97241438d750a10f25483599a1520fe5c9269983445097a554548951266bcb784709e57c538830be4ec8725a2a64745e8991c250c5f9290b296b30a399420ec498aa9725145ad8f10d1c25945ea762549885c965414a6a1e0d6184389310b61a40aa454af93b5143a8950c25083093233c718cd04f2a4ab)
(k 9 35 0x9984cc5f8fe1a27193b15d48c4a4b325a284a9126ce97d2ca2bc4accf17e2f42a4ad28e57c1525e8cf36c988a523a4cca695d55c2ac718af44c1c66894123a4342ccc917a4a82cc5f4e32a45949511222a9490d0a94742f47329a15257c948b94b4ae8f2055a2aab93314a2b5850b30bf5ac2cd230c944c3d854a964ec2bcdb55457c5584f468a3e4b43d8969660fe558af0559924984999e19e6d85297a5484c88a91e0944a85997e3241d9c2c6823cd118f1ac648ea0d61b6478b612b2f4648c096650cb08a71c62fd05064a26628550db0db23c6786329e17ca185ea26414254c5106324490998b336d0f01d51363c9589f0be20c9194322a226a69a50b64d83843097a50c4389898a324878470d624c538bf0a52cc8b28a13d38c1b639a564b45796b0622c659cc683124e4c4a7887a869d841a2657c6ac7188d48c43caf8af10d20d5314f1b628ac194315e57c9186167c43ca191f0ea2bea79834a4192989652be558a904d08d2f4c296b21e2bc5493d24e54c188cf23c23e9d95f12cbb0ba931189554b28c514a4a5130af23227c9188b2ae21c6294324e4ed2b057a866d8a709e956316898a0a568f84145c8891b49b10d0951326d87b19224812b5049915a4f4989232ac5b03b17247c5048f88623e2d9290e65985952908f2942bc9b08a6148a8953444a4989232be968598730d28786897623231a8989b0734ac4c99f21e4cc5793b14b2524ecb193336c4acbb384cd)))
(br 151
(k 9 28 0xa79332fa29e5c8c72ca5bc4cd3d1334344cca590d2ca514dbb162e66d847a1e266bf8bb05da9ab1852c539a6a98af10d4ec2cc9d8db4c44f82cd4b1362f45756b2662968693d0829712525995929a58ca09312cab997b0412ec2ec8593118a4153b15e36d431631412ec1cc37a5347f53c2f8b8a864ec9889d93e156bf89d976698998a59666d84b94b15664a3e0a2a7652c6d89b29cd78c7a1a62c4a5730509a69e8b293b176a195729cc990d1324741d8c91562746380b12e07c3f8bb35e33c9308113a2944d97321a1426d8972ae2f8b2a821265cc558d30fe5e8679930b5a860a28beb1926434d313a12e24c68a161450c233cc9aca5cc2ac9b2842f4bb05d8e612cdb063a625cd3b1b3126342b1931326c7849849ae64ec4e8c619e50c3248d14521cc795906150434c5f02336c25849a76136318318a12ec6903f9431b6ae8bd22a2ed3d0c9926ab8d60638a1902b193d276698408c724c318a593e14e6894f3641422ac870d996308ebf8ab12e454730a724c11853a7614eab85f29ea98c50b9936578b1898a0a11cd2919282282a796b33654cab8b195322a6bd4b0732ac5da3e0e60732644b90d23a262e389f2ae19567456a8a1022745c82f63cd905f23455c871992522648e97117352cb78aba8a71d1f098ac621c5489d21a4f41fd0514a33cab19d23255c5f54b53c2741e51f25418eab9361022c25c92913a2b44149915225411cc704743c2c694956498c491f27a2faa794345421c4a452a8235e5090f1633440b61787f53c0bc9b1c255cbd0be9721a44e97519a2ac639711c226cc52cd2b)
(br 161
(br 133
(k 7 17 0x828a128298887a562d44ed450a7a82a98c090561c43c43d3d282ab86493b2ae44cc716321e594c196b2fe5349f913554514a0a3252c514514a12ce5fcaba662c61632ae60d4f554a097f4a47343d331a254c4f52116a17e548db12b2ec5386499d2cc2ae9ea26232a694b0a2a2694843d2b4ecbd0bf26255cac85fd5d504688a2a66166a682e54120a4fc9990f484505132964a4d9)
(br 113
(k 9 24 0x2563365946984dae65aca10959420f8cd88e2562f83fa821025f8cd8d797e58ca285fa5614e699274ec5cca793b54c0d63f8bf67c4142b4a79422826c8f62825cc6ac9e89d414b587f19226411a408e112a1a43d9212fc2fd2914f23c4d9262b49d2665fccf9292f65ac3d84f16a2a48a8a093b20a2640d93334c1d8a117654c4d93e18d58cae98711e534cf9290278bf4ed2103db3e9382845da9edf85a93e242bf85f94124e6c8b98959b29984f8a111e60c3d89329a384908692a64a498a8a2fe5ac509730f62b44f8fe4b9b25ac709472ae564988871320d92ae5fc9397ec59530d24849e99f1bf4cca69731b626c5da321421ec3f88f10e4ac4c8db0b649c6ca461262b44f856ad63145f8c92a62ed3f1713262b2bd869aba22a5752327e15aab89487b58c2ed651632649982ed2336c1ed8b0d12464ccc09211b232453d5308e5c4348db5ac242568e12825f8208c91b68c838519165234ae9811455c45fd532aa4ec554b8a9e4a4a09234ac1ac5c8998962fc3d92928211a9195327c324aa8db5cd1f)
(br 109
(k 7 27 0x5552919f1654a55519a1854f0951d44e8b934e62d1f11f2f455d0d13f46427e43a461764a57110d4cc4a45ca4e26c2caaa9232e659cc395724e9d850a6224211a25486961554938b91662744c89b5046741f89d8a713a48c94aaa344278b32664c48c9270fe26c6708f10553c8f83b0be0ccaf129276b184157f10e12c20d4f2ae08c3185c96650453c25c6b2f41fc4f2c226c9d8af4ac53c4198128219c9d835a5655c26c2188f2bd47)
(br 105
(k 9 26 0x1450f69591a59545145454a08a78a7a56a98e62d4998a7a4225643853c8a8e64cc751310c58e6a296722a4cce392127c2b52714509649a565acaf913129234a0894a622d4b086124217e9992758c4acaaaf62aacf830ea2ababf85ea8e14f1cc4a49f2ec2c65952b43c2bad79874ec2e254d2b2e614d1068faaa51c47cbf99f3164f89594b2644f50f19d48c5551317128251c878a5a568c8a5abe49c44d331531429883d89da1e17e348a10d953c43d530ea0f64f85f97a17a5953d14b57d61090a3e4c4a38afa7a2b43a899ae22ca4f54512b455290430b62c657c9487e03c4f96117a13cbb2045549d8548a54ac538990215844ad5308d242364ad06b17e36547041a9a8780e8412c25097209f2042692908a34427ca10a516c344a717e2cc6c83a86b29a5e82097617a8782ed452ba4545486d2341c4a69451745fd7543453439820c358b315a9595528e48d5d12916648d1508b4842782789da2a4f93305e8f65483fad62d61069da2657cc7)
(k 9 28 0xd914b16c5d4a28a085eaea294d913619a4a44b8c5a9e54c930a913e4189893d1554a45e94214a28a4f89eaa687843d611c262a562963d85d46457f2e653c148aca322b29e8c505b296a0a560ec5c4a7916534b587b33e8f94543c9888f17a414a399f29a1ec4c52308f464949150aea7632e9190547cb394113b27a47d2111f58c9389588d23e49c9f05150f2857f11f4fcbb1412c23649e8a9a1e234585231234545852915226ca684326426d5f17329a55c5e8c528a3648c90509350443caba9617e8fa661214ec9595e1324a46384d8b2a522949095e2b46489f89f09b2bc998332be1645694b1921fcbd0af4ec5c4aa8a7a8e2ec52c3d9062bc09b2ecbd1165c4aaa422b4514c914f2aa9d9262be2aa4998d19264ccf93f2c61266694731622d5709b11e17a238835fc27c5c89b0fe2b426d292fc1ac5088b14b55cb30599530bd1ed4521a51ca09652766c866caf90d33a5149f9762429d8ad2d6332a58af97a0bb1ac4ec831b21fc9708948cc18a5aae2aa23c7b14b344324a28be07e2b4bf1452ae22cb347d13)))))
(br 166
(br 137
(k 8 22 0x550688c7134a5086ae24691913a08134d4106389a57d5711f1d42d4998812a45d4cf19a25420c9914512a648ab19a4aa828f89b1672ec23c4f0a0a3e184be92753c485551272ae1852d10d2642ed1905d98eb085a89909e324afb321123d8a785aa3e2649389689e5841f91934c1766389d91f34c274c91364f8464a521a324cf05d94a324459190824f44d8b34c4690951722a43d8d115a2ec2eca516a5782b49897328257d1f2ae0d2559471c65ec858cf1fc27451c5594b2e44b83499a2a45844695a0c7504278cd1365d83a86392a5145d84aa326644c99213a2a4638b50ea4f89fa16112252668f62ae3246687b3322d4949a249822c51caf0e62e46b29e1fc5688d07311625c239020922eca28950fe2b44f91e2423444385d15e01a498f213e4c8690a50d254827c95324324550b0ace47cba96506b3444a54708e1642a9810fa1d4a08c9184324528752ccbd)
(k 9 33 0x1312a66ad0b23a57cb593f17348c6d8a7a7a63c48d4b059d3d2cc505732f657c988db55c4c4a9aca1a6aa86891921e2544393f13649ca796b2961666d9651122d52d0994ec2629d8db2ec24ea7a1a2aa9983653b23a34cab95d28a65c65d330a29269489da4e24e8c890ac62ae3643a89d07d3245c89d9a226c5d9331b69889f93b48c1a64353b2fe5ac8c8bb27c26211ea794a4ccc78db1a222453cc92524fcbf91d4b4e313b2bca094513a2d44b9c62a6c995d0c94b45688920a694c596323211227d992460c938c459b22aa5c89199a3166881ed3b6bc13a2d4ba9932327195d5cc19271aae19248cb312323a2bcaa94f2524f4b193b5ac62cbd11d2464f4bf98b3262f48c96b09d9c6464bb36c59c6da960ad2ac5dabe1b6334ab95313e24c599652762f436aa09655cd330418794ec96856a521b2a58a0a7a2c64ed330971c614a4188914b27c4d0ae8d6908949a22764c4b39532524f4969412fe57c8c8be27658ca994f2beaa8db0891554ec6893d2ec52c36d6748c3664f499a9636cb334d1f))
(br 133
(k 7 17 0x6c93a2a45a8d929e29e89a9651cc596314f70c19a89aaa18e2d8a98cd96624cd7a560e626c279713166bce188f28e64cb19b61211134f462d4f1fc2396f09b33c629af0d929e2a48f14e5585b4f48284735e17c8c89b25a514a094b27624cc78cf61c2565989520a5c4a296323a484479192aa60d0f)
(br 113
(k 8 23 0x1023f89f1061923093b0612fc4a86d119192548268692464ed1507f15662854cc92822d84c52b1cc4647b13636c152ac8c92524541d8db13616cd112b13e54c258ab13624c508db1b2344b509d96520ca099335612c5998b1364cc3d953053c5b4ad9b2d636c6cc4d8b33565ac9999f2764fd231312c65545c8a104f5948a9050db5ccc51532564c49d99f246c38648e6638a7a565543d92d31ca9869102564a386393e62c126284c720c4157315629e13e67c2d94f4ec9f92314547c3f891ad65cc2a4ab20a6484c863a2a948348a90a92542a4b92525f84c84c8d14a4b514515925223282a561ecc98d116a2acd909498e5644c9410d112a5489d28e6db120ea29e9588308faf63129e9330a513a2a44ca824fc5bd472326385a95a27c16c9589f3241cc3f8932fce1)
(k 9 29 0x11f5cc62c8f88f88732663db319e2bc4d96314725a998365631924184a47f2c65084198a95898a9e2961153244d847cb7a8a4f47098e2fc114d1063b2a4749491a11a6289f0e13352b27e50451453c8e9591a258c9892914a959b20d1624a097a0e6232b0921252434989712821c24d8952c6654aaa6659829641a564c4b19472fe62c9e9532d623c9f90d14e26ca7af607348ca589b10c2d653d2b14e58d3b08f95627a5fac22045096711a0fe3985f1362bcb194f0af4ec2ad230bda52a28ac9451e42ad3105f8d2aa8469a213a33453cc738416aa58d12628c86693e08ea3a560b347c47c98a562fc4f9cf2ce654aa9b311a114b285520a9992623eaf85051915a11f1ac4792b17e0fe419630b52a589056929242c48b512a264528a299227661cb9a824cc0fe35abe58cab0af1563447b054929624ac94514a2f43d94112b14a2543d88d13a5554b2cc504c509318e1844e85986a5fce11191c24fcc09672d652c548c09a2314af91f11f3025fc958a92764c49f90d324b1aa605f0ec20c6b0ce17e4587b2a62d6b1af618e57cba93318a1ec2788315e2d4548992fe4f8a595d11e2743992b09e24258c9f14b3442526395a2fc9b0558ea13d1d4930f62942c9632f64a46885295a2767092b1552c6b289689327c1eca084f13e4d99a28e2cac49c111a58cd995f192106a08e11413144f8b52f6c9a2613b4ac9e858cc729e23e48ccd16a29c6883997a23e1acaf14f4ec47d8362462847d235ec2cd0d26657cdb)))))))
(br 86
(br 151
(k 9 25 0xab33c174c70814c485a062f4514c90b356c2cc4c50329431ab990e27c292598b99c216685a5609716642d7d33657c96859ab63d8574cf23a21c5a833cb342d190b30ab23256c9399e23c3daa61494acb783325213c4b8b910e27cad87b11e1cc4b50b52c23a284ab252324af8951523445e89f2162564646692917a42cb324c40c958e1296464a70b31cea18258649561ec4f85293d2424a49c87b16a534cf2fe50c198b99265145390b4cc4f43997b29a52c539432321ec2cd332b62866395e2be20a2f52b2668f863a7629e47c24d2b21650c8786796611e578b51434a40b612e81ad643cae9c225640ca50a52925f4b083b2324c4558a72b61cca7abe14f40ce72ec27a3d91f0bd2862642f4488a1132529660bd2cc9f24e23e2f84f82941d93e599c24ec5d82f84d8f64b84b89f12c4ac4f87b29a4650b0a18fe25c9d8cd16a2ec858ab0a147c93121216538af8ab4c42564d89584c94b2a6b98d914b1cc6bc7b13e599ab2061029884d8ba2664993b33cd3)
(br 161
(k 9 24 0xfe2c2408490ca23e9483d8ce43c2a64789095e29c4d97620a20aa295d2065f8469720bd19a34415e9dac23647b0d11142ecb098d4a45c86991a2c2ae94a1a61052fc6897a2a44e8b514e2bc6693e22a0b92425ea0a858a695d2ea654a49152c263829c688af1362a45c8a12f44c8b51b2334870b319a2bc5d8d15c42065f89706b10f38c8289d1524546893e13e45849a2617e5284e91520a5c87199a54c1ac9590e11a27c5cc8791f1ac40c5b0871a45e8c4a7644cc7024c9f0e67188329c24c24c9d1b220c668a5252344509570e685824c459c6a681d5552324f4a69052bcc90bb1662d4a390f13e24e4785e9021a64d85f069902242498b512b2ec9e9292e655c4782488947c2ec9da265f85d99a13e1065d85da0644ca392354c0f62eda1292176d99732ae23c5e92313640ca70d123e52457cbd21c19a4393a0d2b597e3345a89713e4a426d7309317458d0f14e12623e4fcb348c2fc5a92927a48cb98d16cc25c24cbf2942cc25ccd16c27c9d0970cd48c870bf2aaa38468871a262cbb38c0ea4b89d19a464c9090a0a2742ed292bce11550e1514a68d114a31c5e96b16748c2269490b0811522bcc90d1384324a51452445e96610b22647cb394f21e5993954c42cb909329c31c21d1f0bf24cbb14517282898a762661b2a295d2aa5242ed3927a2f49d84da4e3850315d11f5c42fd2327e31a9c870a7a21e4d927052a0a988919554a41acc909b0b35ac9338ce7)
(br 166
(k 9 24 0x1661061cd0b4f485ad65983592626ccf10b10f4f4bb08129eb984d95e29e63823d212525c57b16758c4654b0e74cc9d8b9a46b090523a5145c8ab18e5ccb189eaa6166a58c91ce206b885cd214cc9d92356c2e614533d611a25c4919664ecd31230bd1926545a8a540c85b3a07b156c589919a27c18eb89ce242584c584d98b294c993b1061ec23cab0c719c20cbb33c31c5586896124e13ab399e2a4c909924223268866a4e18e4a85797a14a858811522ecb309092733cb503dace25a599232be53c2f88d079344ce84c93e5cc9d9a6898324d117144c699492c2aa8548689ce41439c9b24e34ce313b05d97a0bd1ec949a65549da4248c4c8459921c4325711522445ace30c71a21a2c48b5172364668bd2526845d9ce8f8738268d30d31ec2053d34445861052a9ed08a293e11e558ad9231a620cb909b27453c294cf15e4cc9d8d31a22e4d909991e2fe5b4b30b364c9dae628a216a7a5228a102529a10b92ac669290e72544e8a92aa898678e72d44a4414a92f64ec8c8d929e57d5704797632a634a547c39cb6893156176bd9c616d22ca98af2fe15b2cd572be13e5586932531)
(k 8 24 0x11315e3356d35a2da688a92c22548a854927324a491f08fa2a235710e7294d0840cc957c4b411a27c670ee28aa48b5a2621e158bf2f48f95534c14a649714640e355d2b1564ecafa6215f51491252b692d34a49caf8a919a2fcb885e9ce4546384552953c2451929238c4a51f12a4c4aa8f60349128c99d30a256a48a9172264aa9891922cc3a864a2a0995f4aa95f2ce51c64a7a1ced081851919e19e548e717257d310a92840d2488baa6234d27052a561ce989c6828d08ab8c7266166a59291c6166a98a70cf59d3d23e23e38d712768e85082482551436899072244c289494a2523088f8ca6a4244a2ac218d515492ea31a828548910ca1a6718871922a6578cd153256244bb4f41c6828af55c23ea28a523c54c34c4f4a55142bda519a5d4b089f4642f45f8bb44c34c498cd10e27c5792a0668f63f86b1062846787710e1c6538c909b23c458af10339c294bb1d4e1))))
(br 170
(k 0 0 0x0)
(br 151
(br 71
(k 8 25 0x19258c2ccbb27654c988931560814149894107212cac8932e258c9689914a27d03015cbb16626cad8c953cb18932324eccf14312e5784f50329246587070a0a2bc968b308e4651f1311314e48fae652c0c933c31d3d2cc5385f24e6cc9d9972f658c4b8af28647c8590f4cc27aa785b0d629cbd96323256ca190f29647c9d88c9227382ad5b23e39ca594f286868a68ba933216b094b2cc5c89d2de4a4c91362ea23248ac60a18ea234c94342f4550b3194097324b314262886a8a19e09d31ab9ac6ca857498966224638e13165fc9493d4e4384b1a0615650c8c9762062ec4d94b14e24cc392d0914649e93959431c448ab19a19a9e89d16f3445c85598a266bf94325215e0ccc932a18ea28a19768f8a191f2064e4b8a2a0b34e4689952ca4544f5431723182f4a543cdb)
(k 9 31 0xa79b626c4384f0fe62c3d84f4c71492ca5c48aac251494a8628653d530db23a5ed0313e27a2ccaf053a6619240d432a652ce70999b614e818af2ac50c278a10fe2e4238e70b353c2b8630f62244d8cd1b22ac4f95318e868a18649222e44e8d920a3845a95321e27c818be13336c3595320658c8689721e27ccf10309d0629b6998cf1726d45590522a19e8194f5cca989f1dc40d3b0bd2c625a6489f42c43c31d3320a6246c9532be25cb98af0d639cb1885a86232a7867a1a4ed5b0b95cca58e113e4e4a29412522e46299d20a2321e5492cc4b98f2ca18e6693b1b229c5e843c5598e126b19a311929c2d8770d625d0b0bd50c31863c38573292364b310b12c364970c51fc29cab10517a4f8859260bd22a598a74a412ccf0a11730b333c558932c663cb785aa5267453ac25042ccb2b425c4709366982d9632a610c4d8be28642c829150be2e46689d12e1fc3591915218e4993b17a3846299221a2345489b20a25ca186314e578ac95d16564cab8b30a52b2ba96329e50c50d710c5434a58b2a3227a70818e52acaa08668c63265a82f4d30e628225cb30d324c34c9b1c24a4285435144ecb09432964f4ae99717d51431a2a6da561a62cc36cad8bd31c1665e92e27c31cc910e14e2f86d95e1a62f5970c75ac204324a71b22cc4f8972ac294294e1282828598c739d1f))
(br 130
(k 8 22 0x5f8c513e256324b58fa27c9f95931ce10e1123694cbac218e3d95711e153644644d311239c648b92ca2c6b0a860e334cb088913e39cc08c91441526988e98a55c738e20692448e99d62438ccd12b09d9c62ccc72844ac6d8bf11e59c5595e06314a9597f2ae39c9f88f31251c8ea822825842ad3b2e6604508639c6324578db0a96942bce12ae256c487b1ce2ce8188f53c474c8abe1612fc7095324639c69a4e17a31c4f8ab0bd2a44f4a51ce6842a4a98b298e2cc62a822ea2ce548ab98a1c4a493d17a6958116132427c1366388f40c3b8e731a2bce113d5142442bc612e436c36c7533519)
(br 53
(k 7 22 0x4798aa08e33247086da1e1524888313e0719925486d11a5985981b4a938cbf0db2564d86d9161925c815d2b0672ac478b919a2fccf0a51525e85f8c507b33c4587317a54c50cb940c1526788d28655c368b91162bd1313b2264cc5f90323e2ac719291727386d8cf0cf2cc878a514240c718c51d42ac504af1c6328578e114e184324b3116224898bd13e4a9450a51420ce5588311624caf9331362268f94310e0fe5389497e28a878e108738cd3)
(k 9 30 0x1360db38ca198e52c9d90d0db25aa094909d98a7084649b2f438cab0e327c4eca197e28640ca59532765788ca4620667864859561514515292862869e844a9a604718e144c324282648fe124879130cd192708a994e14a509031a619a5c94511f152384ab9660e12525d4a90922e43a9575842e4e71612f42ea5f8da40c89942744e095f21a47c50c9184d9a657ce094a38c5f8b31592ac5488d1ce153564c48e735ac884117d0e24b4c91614a43d851232534594ac94d23e0e26488d25a39d7106d926314548a1a7627c5f8389924b45943097a0b94fc411431362ca8c96d0ea73a822de0b33152d12a1a4498db2921b65384da061ec55d592864ec6f4bf0956242c23c9a62b2a286993e1ce549c263aba11619e3249306791f2665344686518a6391d13e2fc948d30912f431d450f659822c71093584e30e31a6256679421a6096638c914e21c3988311e4cc8f94b14517a324a5a2638c33ccd1222d8b086794534c5f8e340c50c5f8a112222c579131a69d82553d2c252407b2a4c75941dccd0a947431c4513e0da5085f99e2ea6485d44a9663a8548228b3295a50c72462fcaf13d06d285450a507b2cc3b87f1062845392b314e10910e124e464cf96f29494845aca2e4a293b1067388183128f98f26658ca396f19e5fc2d90f31c8f0ee4acb38d329e20c2e4a296607b31c2e52321e18a508a29921dc419c611e14a549ce0f60cc3f88719239c488a90c718c4988316634c5c94e2064a45c8c7286579b61f823a8f89f19e335710cf4f4af8a7031cb32965493b0b6514334c51927094311f504448584e12fc504bd0bd2823246691f2e431c5c95f2824ec479030f657834c4f94b16ca10b30db4ac5c8b9ac22f44193b2441ec71a9e524a390d1362ad15))))))))))),
(br 106
(br 143
(br 109
(br 146
(k 7 19 0x28c8927c27c9097234c638cb14e152c283d8b8982688bd04493e4e87d8ee14e2861f52114657cb395118e27e949312ec544991232960c71cd3f2a216e5d8771a628c43a1e1524a51d07735c5ac9fa9e2aa4c4638c51332ba6093f1564749392117a2653b)
(br 186
(k 7 22 0x4ecab23a554d288129a2dc0c4488812e450cd10d14841212acaa972102141664893048e8a68c25c4304a6922518958b71721f42ac911c40e26298e32c4845c8c12f4234564d117a5c49095e578ab1261fc408d31466dcc699b0ea534a28a72a239cc08cb17a4c8b8899afe4ac5c4872aa29aa4862b023445553103898a9095215f5fc988c0aaa545790b7a8248495857a9231c9894b19629c559452a22f4d7)
(k 9 26 0x54d3112b52438d3f12351452d4116d0a338c6284e8b74fca08fb07a39839864ada21c931210b74c551141152818544af2da99850477112306689850af4cd5f08f08f2bc2e4e309d224544c903e9724884f83e9c66284897a2564c82b83ea824ac949460b6938a58e34cc24c998bb2a4176182518b6176cd94f2660920f8951266bc3f85dabe1825b8710c91722ecaf0c91762045b88e0716445ba460bb27ce7133176548be1221f45c8bd16e264d30d128a34cbc8a313a2a23e854a42242a497129c4ac4e8a312b2a45b8e732d430d328c8795111a34c988be2ac554fb0e21125b80d9ae1f40652a5732e415634c895145249918d2bc2825143a8d316e65c7d8a663854992112658909452aa32cd117f28a4849890f2f24745c5492aa5b4e30389c61c65b87191235c2bd5f1f616e9393a15e3248e971196514b38c716e23a9d8a9aaa28a87a9e05310f5cd3108f1469d8a99f624e8189d8d748c49d8b1c63ba9a04707c38c3289d95652c8789923ca8887a9e0a6638272be11a23c1e94f23a43ce70ab18a52c7701f35c1dc1ccab1fc2764787183e43c6b8a193a3443255115c314a69551a257c6b8c10f62e4a89431c41fc3d8871469384388f2861343685518a0cc2d93311a49c3b87f1ae087242a092712b15c488a1abe4cc4850f28c2ed150c739ca88be1561564accb90328653c1e9272a4718d1192658878879521d44a4d108f2e44ccab22a4744a96e2564cca088d12b2445454913343c4ad3b12b2825d8879ae45435ca78772764ad272bd6b)))
(br 91
(k 8 22 0x5ec0ec1f41d87111a2e4e30bb50c878ad484384608b91124f9231f625e4a4989430fa1c65d8af10e4844cc1f4a31523045788721e9d85d96731663c730bb146b5857996688919671a614c1f4fb09d32cc703b0fb27c3d8689962746991d21ea58908c72ac474a29212e64c4aa8bf24a4cc4f89da8260c5e8a72ae1565c862a8649c474870e352d3f04d2ea10e3887329616ce31c255c38d230a329c5f8439562665d4d30b597631c518d32463eb3a0ba926699451762ac4a98f2fedb8bb93b0ab5153109d10e3845c9b702e5fc9994b3ec5cca1824c9d9635145f3362bcb595736a52d2f155015ad62aca19c649c4ecfb05f4bd4f0ae8e65ac25caf09717c1988712f2d62d8b595610e34c999266aca799603612a2245e8c521e2b4998c117e1f470ad6336e88bab6e0895042bcc11923853b2962feab8fb246c287d8d30ea1f425cd10d315232c688e613e2d84b95e28c4bc2a56b2ac3ecc712d2b)
(br 145
(k 8 27 0x4ac2ec7327cb584b0a613e5695b098a565187f09352c2ec27cd329c27c43d2b296548495031ec1a64f8d7256114bd0a3262304b3895aba122a898112b384a68a2a7e9d84689f1723241e84715a1243c9030912c6548530bb23c6098b0e24cc369a22d656cc792b06897e4f99f1491892beae93327e5eca2848aea2d634a7614c2eca709892224cd709d15f24ce10e21fc11e9d8a70a716c9492b146698928bb4bcc70bf0a3152699371921265c8519ae2764e93f0a952c2d8ae1842986d14e549030f2274a18551122343887f19230a5ccc510354470827ca9344274d7132276518638d715c5f0688f640c9590f12b55cb794b2bc2623d8bb1820bea695125e24cab8710fe15c709f60bf0c94acae98127c689c61762a28188e92531c31c7502127c1c4ad15e1c29583b9a6256718a68b19a638c5791e18ec08629922a26b869a5218e23c719254c4ab)
(br 73
(k 8 26 0x1a65249f97554ca58959c61466489595e2ea5385598e0e32ad830e31ec7d82bcab18eab894abe1a638d3115318e99823c6491d25231c399332ac5d97e5f94907b34c27d450b65643689586d274234a3132292264709312545d4a19820ce538908bf1464acaf17507b0ecd198e1c29f8c789115f2ecbd0a31492ec6995611a384518c728a29c5f94d2ea1b4389a217638cc91734cc4acfb4ec4fc40d2b35c0a9094952638e621c348279f69d8d732c344344fb17631ce70afa7611c2d94b2663ec14e9585d91e58cd313b2ac34c710d350c10e959961a61525d8772d62f83aa3a2bc3ece70711121a217c538e715e46aa21511c4c90c703b32c7f0c735d2f)
(k 9 31 0x31ca30af93e13e439252861ec959762565f82ece12be2fcba8574ec2fc7f0a6b4293839cbb29c6b82747f18e5bc5d8a92424ac9d9960e638855812d2b26664c2f90f2a4a88bd0ab31c4acc998356c2a54b2ce3442a42ec558c538c2ec952f62fc5e85d98e4bc878cb0548963443b9460af12d5112b49c12e25a669d8658475412644e8c51c2304639632962a44b2560d2a48c4aca1c65c88f04b2ec4bd5d2ac2b47b29a5550307b08728c2fce32040ee0ca65a76264819830fe52c5f96757c5ec40d2b0a91a232cbb17a23caf8bf27e43d430959566b85e8a31223043b8b9156054a767185314649c63976196ad8558bd18e56c43a7e156a5865a867381dcab0bb2a49583f92a3445e8732660ee6388132652cb395528639c8785f1aea9ad618e29c5d895a5e2a431cad1962f45c94334c14e908bd21e53cba9632663ec518479a618a2445389d0b628c28669a565343842f49134263c409030e362cbb91d1f657c34ca71852be3983ea565d85d95e17657cc19772a61c43f8a72965d4998fb3449f023d3b34c518ae1c60d11522f5430ce73ca694f1465d4388c11029d8fb1324385d46517629e58c27cd34eca689d2562bc1950331cab8718718c115e2642593f21ca19335ac31c5e9291121225d8e32ee4fc6892b2065ac3495715e5f868c6297629c578bda8615c7d87208924a4f821d530ce1cc928311465347096b2a42a4910514bb1dc9989130438cfb0da24a2569d8e131c5ac928c52f45385d871ad640cbb97e0911f65e979132a89560bd40c548d132c0912eca90e34fc5f8c70a932c31c710bb48431c5f943156608719a273ab228613e38ca18d14ec32caf02ecd14ec9594b1f653c4c87f54c3455f0cb4cc54c5e454a5e8189d97e2769f8570bf35c2bab593129a4bc4c47513149c12e818bb242a88a8af235cab0bb2062aca285531cc9)))))
(br 125
(br 142
(k 8 25 0x1a632c6b93624c958c526655c9d8710bb28c93818c9714e28cd30bb2a42925d99625694a5e176156a78c114e26c519ce18a719670a931c0b62796e1224586089b18e1365b87d1ae1dcdb0c90bd34e5543d8ee176205490c135c5686b9721465481dcbb2ac1d45d98e2fe26c69a6618ec082f4bb1ae9b8a892b29c18e918bb24eb386386297a9d8498cba067188186994626cc987b2fe6d82d83e97a5b85c8bb18e524e727c2aabf8939ce2faa79452c256c544629572c231d470ee0c740c65abe54c4984f89348c39d0b10b5242ae638cb4dc32cd30cb1ce978739821b65b8fe0634ac5497117624c505370a94bc8585d15748c658c530218a2b551103172388e10e12821c4558a92dccf)
(br 138
(k 8 25 0x15733c2ecd14acad847a7611ea189d9b61264ed5f040a7658cbd97f2c259cc093e0a94c4a1895a722453f14b1fc42c609ce16ea88a49432fa292b09512729b8b08ab2ca304b982faae24c648cf16e1c55919613e5e86894727630463a0626ec68a3aba17316727cbf867aae124be8ab9c61c451d0316e13e9da5623ca89370fe56cafa8a2f5431923443b96314640c07e9faae63c31ca395723c2eccf09b18a2345b8710fe244b903452b122a48b70e257cc688f26ec984fd61624544545376045485b9821c655d3b0c118eb782dd515d461456d9129223c36d432ca1829d8b7302146a8a72918a993b5045144acbd1435ec5197314f17c27d7f2822ca9898109f4e42ed3706d1a24dc9885f4ec3482f48f32c4e4989520da514cf1412621c4648d131c3249c9371fc73a52286544a089126239c4ecdb27e4ad27)
(br 147
(k 8 26 0x33e1ce0d750cb0aba5cc9794f504b39371392869f8aaa462722725d8b0ac6204bb9671392c648c5e9b613a9f93b14f34c59d7b28e27258cb393b2ee4fca797b50c1769c8711021fc64aa2286978594c11412ed4d40c16c348e717a674698c92e62b4478a71565b49ba662062b4548bd32c6885e94f2662766d8e70a34bc9c873a7e94813e5d99340cb393b1524cc558d3196ad840c9f18f1b626cbf8d717651d412164fd2b122bf965132274aa9392c6314ae82f92f28629ca328e27e6b8519b62c25c8818fe4ec2b4d30ad172c684d8bd2dc40c6d9961b62f4a90db13e2b53308193e6c4bd9332ee2dc6d90b4ac70a4a12234531)
(br 146
(k 8 26 0x5593e2a46b88f19e2b415224655895a1634c318ee14e4f8c794639c9984d31c304691dc549592c66f4ae84936215cd5973302594c68691160ee6395115a304bb0e72e42e4b70d706d27c3988b13f25c27cc70b723c2643d8ad116ab8a30a31e43045d9521126785197217612e2ec3d266754558c11a528c6983098e182de9225e8568a932c30428c9d8d32e4628608ee31c558d71521a41ae608612a25e86b9966d84f8c109f4ecc886095223c9f8aea5e152678548c21c65c84c89d096624698c52e2565810d315aa88bd9512ac18a548ad1723885483b9822e45e88b27e33c558bb31213ebd92f11e176a8a4610213e554279573044793f196544558bd36d03)
(k 9 39 0x2f46da8a31c5196319e4ec33c5d8a314e1a69794352452462ab22caaa89f94315f0c11562e4ae8bdac2b2836a760daa78bd9b629e519261a42ba499522865c4a993f15638c67a665fc182182b09121542c8691725ec21ca915a1f43c8a28c24cc19cdb1412ec33c8b14612e1b4518db07a6897a2665ecae9452de51c5753b5545ec9f92f0e3514bf84eac25544bca34c413e5e8cf28e36c4910b1652a47f1451464ac36c9f14e2ac6b8cf12b2dc4ad710d34bc568bb2a24fd391336044e436c68972272978a799e5442b4bd31227e8597f13f2ec459ce0fa2b4688c915263a522a62529796328638c2f4e72724c4408c94dc4bc770c719e15299aae40ca68a295d6b4cc96330a574ce9772ae5ecb79892164ac2753f5545556d0afa72d884fd6120433da10a2ac2a383f8cf176ad881a662c24e42ad0317664d370811c44e4608b738440c5d9a21035e4b08934bc13ab0957594c082648b2f41b651aa228e31ca993b11a4cca29552a21fd291032ae36c679810c22dc978b92da2f4388811263444895216e2a4648c512b17c3f92f19e0da269b1342272479811c21c4a89570c12f57509da064e46d96717224cc28afaaa2dd4d12b1933040b6a297622c2ec9113b4e42f4db1392a45195713b38c3fa86276256ab8d115336c2a4bb12b665310a70911dc67893165272272a295d1635e4bb05d9224e93b13b0912a4db10b0d25584f8d7276a184e8a960427eb28d12f42ec2c65d9225549c8db132a885d9c61392aa2eca8922628af8d109d33c6b93915255c3d8951564cc4c87f27670a92918574bd26e1611ccd127231ccb)))))
(br 146
(br 174
(k 9 35 0xd253c2ec16c55d2b16e36c85a7643ca708126c51863a6e0990d2274448b927e9d90f2fc2fc348a72a22a49086227e718d70492ac448a73842a83119e27c7189717b2ec348410a2246308790c72a44e8abb021c4b89510a495290822d492e448cc12962926d84789f1230c54acbf29e2aa2a44793f38c4ad970a9204c4891abe0a928d2712736c2ed2f16329e4dd0b4ec4ec5f86cd3b246958b908f36cc08e32965cc3f90f34c770a497642c719552be2dc23cdb31650c94951344146a18c11b6176b385d8b934c4e47d0d10f2224b3851976308ab1ae1a658c5192e17e1166daae2c225cb8830912628e48c5302644a909918263854830b429097a0812ec638c517a2ac43899089102b08959b621e9c8204aa929584c08fa112a885b8ab18e2f44c981164184750a335c28c879a26586d94310b29cb99671432fc2ed5b1962869c93f296286878879731cc4dcb90c49727185da5e7385d89909f10e35c48c5f9364e428c7b17a34c23cab3043c8608e218a2f4b595f312594b90519122e4b285d93a308bc8890bd2644e86098a272b2ab21ae2be314b960413e2e44b0c12be408bd0c25546b87948448caa9391562ed510c11492a2554a3344304cc9632c24fc698672ce544b88d118e1369c8bd17638c558cb36d03)
(br 54
(br 178
(k 8 29 0xd6a060e25782fd031a6164a325e1a44085189f2f4bc88713939c8197e17c328990420f43a8410b25e4b38711ae858a88459225393f0c51ce1ec439c611e11e35c3a8e314e1a6639225e46295618a0fe1dcbd1e498898943256204348a71032bca90a91512f4739a115e4e481ae21510e2488af18e1023e8d70a931412d3f2f21ae5599e17e18a558e327e59cbc8639527089c8bd0d238ca18310fa204629b61c25b834d0314631c2bca79b617e3152b10b1b66b82997a13634c6d92b2ce4c8408771d435c518d31fc2a46296729cc110f0ab35cb189d16e19c1495518a164209712f24c4cb048a0631c3f8cf28e36c51c8785910e6096312e1e43886096e256548cb1c61221224395e1d4d1)
(k 9 30 0x4cca3ae2724c5062104b79b11827044ad9124238438890af20421828189a0ce68826cc50f55921e29239d310c21311a52923a1475c46895a2d648cd73121b13146d93f28e5bc9d840b6a2dc579a124e18a5e8a58c24a49890f2f213a90ac22662862c25f97a39c5858b26e18b28cd12f217a629311ae246264af14e17a558e308d4849f86b9b61ce2bcb75440a32049c8db40c578ab091314bc94716e27236cc1060aae51c4085928695822d6138408ea88a311e234b785912268873b32112384a906089a1a4468e726650c70a42c68ac8db0e222c908610db204638569a22bc3c8b08312446b82bc51ac22ac738db0c24c8305592729484c93932c244948af10e35cb881dc44ac2309c11a25e86582c97a548708fa073304948d727459c34456a061564c8689b64849f8d35441964484893a4cc2a52117a34417e9caa2a4b0a1c2091314b38e136e10353d275841056f14f1644484b92762c2f643d612ae2742c8a9182a585e9ae256c48da8ac91e6884ed4b36c40d790a5ac2a38a3b3226e1ae1e49d484344b8a621b1296ac865a426f45e98d3324ecd08e34cc1d418e4898a184718959c235cc49792629c85e8db1c64cc638a94fc2f42f4548ab112664c52623324e8b89a620465854a42345495f452448cc52762925786115a32c42c34a62206b081508113e2687109154417e81a7e04f98a4886215a1a49888119673862a421526d84488197e1029d8771ce21c488a914e0a936c5f8a71222244093b1ce348d330416c224e72dc244548ad34555))
(br 42
(k 8 22 0x4e41726d83e8db1c295933524c689f8c51021b69898108b3853b16e0a49723b89d1a655c388694841b64e8b71342ec9089d9b64acc10b7922054c98631a6484998312ae6042684f0e62346098e1511463047709a564989a21461824f89b2922ac0c4c52421225f8274a31c62fe68c71976184812c238c6b93319e684628150ba534409223e860889234c084f8c130a36c3ea7234a3c8d08a48b0b0240859149484224c103936c469892e42ac4faa2176544718cf1b631cb39a281829cc11031b6184890f21142e22dc638711c626da536223c81302484708609a22925c8ac8fa2529895139c274cb)
(br 78
(k 8 32 0x2c6204bb1562068588d14655ca59a1266a492712716452473312488ce8c207413f525a531a49c628f21c4244890c76c45482aa8197628c5389f05910418c511562bc658970c21c41fc879520810c214d031961c4b798eb88448712c26d8a488a1762bc4788711a4bc4f8db14933c388c71562b262a421211b61243e92713e16c3b8cb2ec2a4c50a931c2a47108133c2352917e2924ed3f146988548b8aca5b84380e976584ab9b111e48c3e8390f6234678410a227c27cb7322268314478bf08127cbb0e72ac27d472462425483996e10e6d83898e18e1565f87f26c36c9f89914e4bca38bf35cc112126233c918cb17e26e51c9189b2ecb082ec6385113e5487d17e408b70ea35d81)
(k 9 35 0x28c5788715623c538891711122892236c989810e211a4f81d3124842c8625512524c4a49a20e23843098915e524988bd2a42254d2fa1a1245610bb2623445f951114484242719761766d8e718e40ca88d71962fcb0af2122584b91211321649c8bd1462442894d2c2608315612aa53460965292114c08e12621c4909790ba12131460862a62534a48910db594314bd16532c594992a46880c25e9a5245510b09bd19e564b89650b22e4bd0cb175290f40af1a2548cb2a2146448e108a2e5a52dc2e4bc90f2561c44d8911824c468921065564175a513e544810609125e4388c50f20e44b80d10226803d344af14e42c2293b1362ac5181e8a72c628c559515242c8390ba204269811b6d28b71121e4524b91963022e46103d484750b917a248246bd9392ae43c9788716e51c4f8e12422055112b04683d34404a5ea06485511a12c2544750915242e5310d20f22685caf22a25e4891492a5a5252124206bc84935a26c4b89f10e2441c929554ad1290f22ca488692425841e46515a1340c113561204a6826c608a31c6604189a222c6d9391ae179304590f20f25c84489a11a628a69034841a2c084d2b44c8450c0aca2bc624b90512249489ba721b6aa8ad08a15e2e8b7045314909521281285d8b715e1d4469291b6224d118aa886087091a248555211020f62a4d132c102102488b91d4314a90c5174c49810c55e42a5290814842481c95a3442ec568db0ea268568995443d634484124d29025245241896513e1c45b98a134348cb15e1147d)))))
(br 155
(br 145
(k 9 26 0x242314c70558ee29c23ca91364bc26ccf2ec2e417654a9217663916116a985d8a88ee9f8558cf4ac2fc679a22761f8688524ab31c2f87b28629c5b0244bf07b2ed3b13654c9584b28633c3f92f28c27626c4c85314e1ecc09751dc6ecbf32622ca18c727c31c4d89508e19c33c8f0bf15c538811a21343d85f06627d5713b0bb2d62ac2fd3b1dce316b0c70f62fcb39511723bb162c6474a68a92aa1a24fa4e15655c3046293e1c6c79471a70fc2ac9589b14c538538f6242518484a913212a6889f57c1769091e28e1c25589f31c2ecbd9572a26344e4a34bc2424d8c51466785d9432ae0fc4c8c725633c1ec9f59caf05595e0ce95840a4227ca89272ba4fcd711509107b2ec35cab09b28d490771762aca92524c4a88c112f3445c96f24e85827c859764a4315512423041f808c239763d98b1721566b8a49a21522988597e15e678a8848ac2176689211822a42c8b928c2ac5acbb25e484a893919e28c548c613f18c3d8a493e0cc298a307e1fc4e4bf50c2924896f3025f4b69292ba30a9c8a9092484b59750da4ccab87f0bb31c2eccf17eb397a1562bc18c63a5e4fc0b43b97525e2bc9f05d94626c2588f2fc2ac5f8af0fc2ec3f9490ee69c2fcab0ae2745489122c3244596328e69c9f92f15216c958af0ae2984853b2c626d570aa98e2fd0b04dabe0ee26caf2c614c3f8ab1ec7b1462f44785331e2fc319d32e672cdd85b17254c9f9ab12156c2be3d9762b69c98b1674ac5250b35c5cc6489b182292aa8ab5342ec2ec5f17e4ec6b95151503)
(br 100
(k 7 28 0xa318a18c5fa7606958ccb1532bca585785f9964bd430af35c4ec5f9c624299857c7721650c57a8e1270bb314388571dc5396d252544a592f0fe57c4588f1ae31ca193327c2ad3f0a1a42938af30a6bc9f959584d08a1a76116af97118231c5f89116728e958d12661c6a894525e32c388b0a165b4bc8a8a2a53503)
(br 64
(k 8 26 0x5dabe8185490329a9d97509b35c9896b02ece129a16caaa767189d9614844396b29a244a29761fc5f8d11614ad470bb17e3184d84797663851a1e13b2ed1d0771ae4fca492b18eb984f85f8c72768191d55c09f484548610ae58c9d90f2e618cbb296474958d74bc4ec818c72f44848e99617e998af94928a22ca88472b617e2ec45a0623c988cb0a947499881a4e52c17e38c2493f25e514a89312ec5e8911a22b465a8673899865a56678a48bd14931c7393325e2625248e92b11d2f44394d0bf1fc6792f21e5188eaae2921528e99625e5550308b0f64c4c190f23a1764d8a7514524d711550d0b)
(k 9 24 0x484771962fc738990bb31c2a4d10a917e488559c61ce244bd0e72aa9c885a1e2c25e51d090a5667871927256b79294cc9395d2422fc9797315e0bf28d3b17b50c39d6729613226685a5635c3b85d91d22c31c73aa60e750ce30b918e54ca58999522427197911e2ecab027541242938e115e28655ca69492721c4790d213e4c90b21e132485290879760da4f8cf1462f427d032165485d86593a24e44951216344e710313b2ec4e97118e344a29491c642c910711c6156489214755912c9884bd0b2f26049c9511a149c6888aa6238471871a1e4cc5c4ab9331ce32cc08639c28e854a4213940c87854a4231cab8a0a56524678cb2162664e51d1795142fc678670ea4ac5250b23aba8689290bb304629215855912a2ae1467388597a4ec33d63051a76558bc8d22929985e9ae26628caf29650c10c2f4a328643c5f84395e1d452cab32c276578d127e1fc8a91d25632c5f90f38d6b1742d6559432aa18e1ec859ce2fc42d310a3474474e32661a294863a1e35c314558af1c617c2bc7d2ce5552b19e09593e6b8a9897a1647457d3b09e2be6b94d2725bcbb0bb38c2ec6b97a2aa3f8958909c642cbf09d8d727c5f92f13142c3fa8627638d290bf02b2ec4ece72d64a42387f21626c6b9560d22f473a6633c1dd0f09c2de5d863a162a2a994527252c42d332c60874848785493e3444891d17e718a49552b252ca28e326627cb68578e3282b0895a164e50317457543122514a894f21e3449c9c652c8e85fa564bc8583d89b176638a185197e5e887ac618a18e4bd0b23c28ca19ae0d75d45d4c515639c638a0a5e256be9812c6544a596d28a584584a4951454a693940c6788192b0e738d3312d47))))
(br 149
(br 107
(k 8 27 0x17e0770cc3a98e25c1c2c989209ebe81d54948427e54cc718a1d4a183a92a59c608b955c930ee2e49f8c518e5cc4d8a72ee15c3385310e1cca99160ee08b24cbf18a5185d89d1c254cb98a3182216439570e2234638be12213aab99e01f9269f9b61b61465d89d16542c948a718a87828cdb12e2b44589b14e2ac9f02d946143304db19e12e5c89d2f61567088b06da725d85ca4227231445992578a093119e2d6459a333a16cd597329626c5d94349c29c224879762442fcab1b6116578488f215a4c89f0559222bca09722c2305212f418e9788910b112878db24e2863149789b2bc6799612151c31955136126504469652b658c3189b3264f890a4624257845a962465f8aba7e11a8a867a1616b19e858e1514554524e14e42aaa38af17ea1833d0b32d03)
(br 98
(k 8 25 0xaba468189b27c2794f21e2ae3489925e17e2765d9560fa27c3b0a714c29c5f97a0534ec448bf2dc2fcaf0819490bd2ac918bb15e5f90f5ac2bc2ad030912f4cf0ab0a72ec43cd321c2ad03182264aa97e2449f9330d24bc3a85b87e13c2fcaf15534c29c8706917e6795311c3846089a09e27cdb0156909164cc9cad62dc1f8578e65545f84d0ce15e2d93f10313c2bd230871a416cdb21e7188186795e3c83891d24211654941262264579960cf19c9d88b08755c4ece31231c614cab16121e21c918972ec55cc90b0a760cc2b9af1274e4bf95329e246878bf0f242c4c94609f1f46486132e5cc3c8bd0ab55c2984f29e264db159139262ab8922766589d8af0575f48784b0bb21c4845e89a2163c8cf04d32ca0a5e2765f4648752161a4278bd10e22ca78af2fe15eb38cb25e2ac678995d417a678e10a32249790b0ea24428c3990e2426489793b43c1465f932156608db5ac77)
(br 152
(k 9 28 0x8596550c812924e84e92a19c254d304993a5485f50b286cf8594a92342fcd110b2e493842c5f9262a66d8d304fa760fc5f9c62765d8538c715a34a2a22a22a4ec2fd652824cccf926da80ce38c931cccf84a16517e2dc4a94117638c9313a19c31c5f8d23085b89117634c9386512a28c9c97515a2a4688b922c5944553b1652fc4a8858c1274710688c924c42caa8db13e9d957172304388538b92dc938ea1472ec9192f68415a2a42a89d33e2e4930a91a52912f0c91652425c9261262e4a493e31c608538d249c4d0d11726782ec6384a5432fc6985fa2a36c4a49f0ea499272fe1222a46888b33c51833c9316eab9361723046889524e18e3683896e12a2284997e48431c9d09d09a6483984d8e25495e25e1765495319242c9d89d8a931caa9890a969c458a30c75d49c855aae0b955ce3046976608b290b2fc69cdb04d34e69851a4e3b8498ad33e1349483990b274bb83992a49c2a89b0ea1026889d9160b73247d0d12765f8549b60ee578549560e2204cf081504cb)
(br 62
(k 9 36 0x2925d8a31562f4aa84d36a454d098913e2bd9d0a265c5256d0d21e42aa489a613b132b089f2da34c678bd224644b910b2345b8712822aa36cd08d311a6c4274953125fc244992ea54c5c93349c5850f0711322e4a08cf09a2dc16c8947455430992095172a295919249c5250b344595390991a2274d786d08a58cd29890d21443c87119242c5ca521590859276756134a24ec493328a16468875324ba941342204518d31366443894917a2e52102b891a924e86d132132a091d272454e1129161514bf8d306d5042f49f09228a878af27249c19ce118533a9985e92213a8184a89f36a34c4d9911021c4818d111a2f45c87548429c9993915e36c8185f93e2e5570bb1412bd6d1152ca3449090328abaace1561932fc2e45717a2ac6d90f42c1a24d99e0bb344b7055a8a2dc53868aaa2bc610bf0bb3452909b20616e858e23225144a95d09a1e42a8b7102224309293424684e8af0ee40ce324e28a1565c8992ea43caa9a63424a44d89513a3452102d9229c8255651a213e4e91519e2dce162c2dc2bcbb13f1212bce30e312ab2845a922426582ed4928a408268b91266886d8991a432c5ca06196a084c9361c6132578389222dc4f0539726982f89914e708488af1965e84b89d14e1729089f1653244d88188132c204d315e0a71122589f28e2bc9c97a1762bd230d12342e5411611a44a84089f264184e107119242c912fd43)
(br 161
(k 9 26 0xc4a914e28c4589716538c344bf27617ecf92619f2823a95e17e0a85f8d10e41d43f10217e308b2a0614e2b46883a9722344d16d2525e81b4ae8af17ab09392763851503115e2cab58db0bd1651cc3a8970b622c579361722685f85fa1681b220e222c408c9136264cb07912a154cf89114e2521549b10e134329031b6152388810d14545e8af1295059d10b09215e978d326632c90941525771760b6698d315cd59361764f9270af13ebf85fa7e55c32c91a1e03f32caba9e28c3845b90f29e28c2ed230b61c24f8910e22e53b2a60bb2bd2f12f17e8185d8a315a1c4398b920618c458c11524bd0b05da4254c658990b627c5b85bafe53c858712062785b8af13e1d8608859465245b89713e55c24cd319617e348a92062bc5f05f2062e45495717a524a98af27e42c2e4d313e5cc8794b21c2ce579b612e34c5309996e36ca993b14648c5f8568a916e48c578b9296498a48cb13e6981e4b710e2d8568d22929f821d2140c48d0f38c230689c65bc9f8579462644585b2962549190b1225244d8a496f2765d8c10af2f417cd30e31332dcb585743c22c348910a318c718d31762164ec459471a22ec579490bb1a45e9265f8548d34bc2bc5197f0822164c89489495e564d10bf2f4a08499522ee6d92732c21c2fd0b27e216a392f40c470a385f93e36c5494f16e4bd3b2e210e0e62dc569c24fc979530e227c5c87909f24434d490e327e5ac2f90b0d25484e9672ec6d9263425c44a8712da594ac91528a648ba95d22a2965489128a68828d2122a49cd784f2fe4fca397315252c6992f40c0c6204bf2f43b2908711165949d9152524e4b694917a64428d410a33444c8a91b66588a9390e609342c4ccd329ca08531762f4818db30459)
(k 9 27 0x19e43c339261c24f833b260fc638a707195236c8585b55c126b59762aebf85f8c1152384a389513a2f4b71210bf1cc879960bf2422a4609270eeb584da723562dd4f13f36ca9838c712062726d95e272878a38b748c4844089133c42ce108915a514909a22b25746d98f2de54c5794f12955c38d4521e2ea6786085b4e59102f45396f276caa160c25b885aae27e7094f21e1c2578cf10319e3b885af638242dab1035fc34ccb12149c55d530730ad34c709c6b088e1292ae499410bf40c2dd3b1930892fd1d13b36c2fc9b1575bc104b58b7165384384d10e249caf0bf112a489088eac21a2879392826582590327636ca487724e9f95e8192616e938cb31242c4a5332b648c242a3aae29c878dba7652c5953923a1a2135451654fc4a4ce8c213b5949c85caaede83aaba5243504497e1a6608b715eba89f0e30c924e2e4488952ca5f84f0934e40c4a904d21c1cc1129d8963849f08b1a44e49392929c275491495bc31d3f0dba7687842c8197e474948db13343c7196f2ca2caa493f13ece85c5291721dc60894b22322908c4a72525570db16e1521cd0b10e658b2aa92f))))))
(k 9 36 0x5bc5cc9d96529612ecf9492bc484bb2b62963f8692e2252bf94f0931025f849a7e58c27e499921212de579712c61fcbb97f27e1a46496529ea68a312209d24cb28911a24a4a58bb0d2a2854a2a5042ec648d312628c54a7221c53c5f9ce1532463144387b4850f1291b6658e797628ca893b29664d4914e58431d2f1262dcb78b39392fc21653aa6152a18b09434a424d330bb5c429c4d94526635d3f13f2768782a4bb2bcab8918d72ac0628d2a48c948c3b8811164e4b18a321e5c4e313b26642ce70a498e658978a3a922bc9f9611965cc19251d0b50c42cab10b54c6b85da7227cab8e317b52d1504d8a717e42cc722a134c08bb1232e45b8cb25269858ccb13a1ec558d314615ea9a4e0da55d2911a3244098f15651c5b8a914323c2bc530775bca5ae627cbf8a485365c0c135d232861829c98112e2a42693612350cd12162164986ba7e2c229d151ce26665854a9e15209d26c6584d2bc5d9970cb3449f8e749c3142a4b90b739c498cb1a23248a94f27e58ce30a89c650c648c71461c6bd9630ee54c9f94f1964553b0d715759c658812764fc4b8a343c30421eab952314468812ea1dcb08912725344aae26d81dc5347184d146584af0af35c53871b2a2fc42c210e21366784d9021aebe93a2e4d28ab8aa172185750e31522fca785da865d4559711b629e9985c9a642c9307539c126b9a8a1a1514998712ae4ec369890d22bc4a89d2e2bc850ca78a724cda97124e56c9990b1a65f45353b17d39c2f2408a95d45798215e554ab98a09d26c538c713e1d425cd717e31549031860d4d33a6484d15a2be5d94525e55ca48d70e21574cd55274629752f26585157934415e648d70fa1c462895545214c413c5795726612ea087f14f39c2d94b1a623c6586497e5fc9f93940c5e91d))))))
(br 101
(br 109
(br 100
(k 8 29 0x4f4b093112749caf5dcaf95d2ae2528fa8624e559832e658c3042ba6612ea894d1294e41268f91e26639aca26281850d295145941cca909d50c4c92945449c8f9154ec1521cd65102584a288fabe534a8a1e4842ad1913911f2a4578951161824e88f13d13a4acab94512ab08a2a6643c5f4a295f484690b298a12e23c47d3d22a4649c8992425485494e2eea6855aa271850cb0a4e13a5853d1262046885991e4e42994514f28a999150ee2062a5191651cc52cb59212725850f14313343ce31ec564a591f21e252ab8c512954481921316316a68539c64e44654547426214eab9750775152b266232af8fb0c113d25c598a3206a184b8a349d0b)
(br 107
(k 7 20 0x256a795e60caf87f2e640ca584d89950c4749092b2cc2ac9528a31c8c88f09b2be878599430a125d0b09d11d2848908f2d65bca590f2161cc8198a12950cb893910f2864752b1610a24e48188b24eb596f03f92eaf94b19e23ca08ab2ae47cbd050a1e2de85859a4e1cc8f90312b282518939f623c2523f9772be40c8f88fade256a284f10323d430c710f24e28d292bcc1)
(br 135
(k 8 29 0xa88989c664d3d2722f6598b714b5c44c50b2b257c518988a8b5e6744797732669ccc96d18a4f43b894af638cbfa661c65c466939262a682bd675adbd33a25c518a52e22664e87129a1acc498b2fe2ce9c96d2aa55c718c52c2c28988e3524534a490b2f6704c497f1334f49c96131c4f56f131514494b096f18e5aca69452722c671aba23a9d82a50b2b25cc8e96b2529085ad3b15e53ca58b5a5262c19c629c60e2a88b596e55c3f94547c58c524a31265fc304a587718a5bc9d97755ca2864d6b5b41cd6115e039ac6b290b2dc42cb316d0c7252859452fe1c53318938c0d2c49654e52b)
(br 142
(k 7 23 0x53c448810a35fccc8cf1362543882ae1e8ab912949251294e4be95227aa6890b1622c256509c61563f9422dc3483d12a1842497129a1c4678b31163347507f07ab086788b0fe3394507f152484a297f29a2842a56b16b07f2faa78cf16b5145913319c9d92e14a2842cca92bc2ac1fc4a49295240cc58cd23e3142bce32246394512c28c7d8c516619c2523f95210e5085595e13663857a760fe23263a3e2762bc9510b514c1)
(k 9 28 0x11e24e609252721646384ea6608f89d5eca88a52723a8c72ae4cc859254a41820fe9c9571ce948650a12744791f133075284c70c742d671272aca281fc595042be9ca922522aa929c618e18249d3921647ca294140c27252d5529a55c3051f1ce4ec859492861a250d250afa4a549414c429e818af2be20693a320ea334609892ca4c46889513a4644948c9525141f69996129ea090b5c44a413a9384a9a23aa2a48469c1f88731e15652d2708726c21c8f8ce4644c4134c52861f4548bf96e024d48b5aea18e118614a918a4f4108771022dc5708f90e33847ca327aaa828c9e94b5f52716b5bc1fc9b11f4ec3040da274452844a971262344269192bc3044c89d10e19b2c63f899276228aba3e5cc4b11f12e26c3b96b0cd650b315e26c284b71652a49d853c6912cb98330ce52c938be2ca262584aa8fe49cb78a1a3e0811fd6b0b717ccf93328a2ca9d830438aca524988a92bc2a521030acab88891a21e850d4f2765d45bc5fc51a9e59c19cb78c716cc39735ac4ccaf24e30e53cb29752e65ac9c94b28a5bc8cac2a08b085b19b02cad6584a192ea78c70ce8585fc7f05095e254a10e269c4a859114b88210fa2aa2f9995945acb08c70b22a4690ab13c50c811195142323485753c5fcb094522acf86087a08e9d8515192c2a082d94547c49c3094f5bc53c330472665150b08913a42c9d89719d774ac18927215c55c4b242548890b7952a0a563123447514b262504c997b26657ca698b252938998f60a325d0b1f640ccf)))))
(br 115
(k 9 29 0x4dc4549291931c538b1a3a18e1045285912a554554531c61748e9421f65595115d24a50c9c88729a232a09762663888f9755c42dcad13324c2a44e53321643ca596627a8e9424cc14254a3e23a8a88fa3223ea1843a5e10e2de40aa21423a8a18a92ec5ac9796624a2655908a942c897510f0e4a68474a950417a545812822889daaa0d29c8ba94129a2b44b040a3247d715242ce4cc8591929a4bcc719e174559434c417628d4914a3344e8992aa1d4408ad21e1c48905905ba1e2ecae95222c328ab0aa55c368cf08b1242a4bd10e2540f45d8971461543695d224184a51a51124cc67887166544a28ab53446422d1f1f655c9b9331564e850ca49552ae53ca888f204989331662f45588f8cf4dc63a4a29e08b2a44da6ebaa4206392a2768794d2dc4ccad10f1fc908a717e15a5e887946146678528cf2a42f5490ad24c2cc5190e04f11621c8593b21e454ad26e31cae8b88a51d48c9490ee3ec938bf334d113d11f216494ab94f26e5549d9334843a8671433442ec224a91421744797d2f424c5e95a1429c89d8c743c24c2e93223a42cab093334c1)
(br 103
(k 9 23 0x2ed4d25e2ac524bb4849c941121474524bd1335148a8a490b5bc266a495743c4856725212f4842cd0b11d4ccb9a6e09d2cc324fb36429a98a4e10f1252f4909191f61529b859b268595718324cb99395741252b4478ab22a564a08675246b875272474648af24e3654b0651370fa4643c94d2c2648872de0892a50f12f25c4cd451293ec2dc7507b1774ccaf0b336410e9b8af2e65144b95b13624cbb34443c6894513a4845187d87b4dc8b0508349524e5313820a1204284a93264d84e90e2bc28c8b12f2166b82a48102e12ca79410ca5145d9af2f431eb09752ca5044b88b3364e49b8af2ee23aab96b59c1921fd373462745dc8b3144dca79412963645bc9d27258ca2852b124a415cb71263141fc4589327215e948a32a443c9ba420fe14a548812acb31671661e43e94b1212ac499652ee4a4688909422b498894a72514d1a66958a69210ad2ac1f51d133514458bb0a4a4259427a5097120468a5615a3253116d50447855a7215213a15a2ec52952be8871515143585491e1923e8514bc35c534c90e61ac2887d0fb0fa449452a23445e89391e25662895897902508b2989282ac853c5993d2824e8bd18a194558d91a255c5188f25e1f439a1625e3254b58503)
(br 91
(br 144
(k 8 26 0x19b50c34d271665c46256b0d312e2a44e8ab256b1895aba4c4629612bebf84b29a15a5746294d2cca89271272569d850cbb3ec4acaf11e13a5345588f2c62ea4091f1311cc275193244ecc74bc4c5550a18a2afe314578a2aba979ab2b253450d252aa2768f94f43c05b53c5f8bb156959310ab534a889712f34cbe85988151450cfb18e1764ad3b13b49d0b17d18e4ad3306157f0b31292a44b10233a5da562de938449f655c42d4d50416b1022752b504e313b25e514d28e32a225e9998117657c4ad2729a43d1d)
(br 149
(k 9 25 0x5045854512f50c53d2527255c8e89328a505435dca5b82216298458c617a22c8fbae17e43c9d9a621eb184a50b18ea78b9a3a2542865e91929e5845ccc715e17d2f0b7b82718979252fa2acb593b2161395055d142474a91552824ed8113b0c74bc2bc9da52688a294b2d655d3318442c31d0f14e26c8f91d5642fa949412aa9888592f15d29c4bc5f34e2fa4bca28a165c4bc3996147422a978875bcb388f92f17358c2589796628a9884e98a23eaa83faf631c4bd570e34cca582ba1e59d770d118e254979412bc1cc4e96315a42c5389512622c4c91d2fc6dc6390f26d3d05eac209a508a70bb26c2f4812aa22c34c950c73345484a93a0c2204548520c2628549c625e5dc9889d32e59c628c711625443a7a17eb585f03e8c253c718ab01e19cb589e8e617d6f0871329d82ac4bad65dd1f0508a94f4688951364ec1cd2f2bd650b7a825dc204d3143454c791d24a4f49c94b2662bc2fd3b23e938698b087358c4a55d09916b114698d12ea2ed4514355c4a4a1a96252115390c51569984e8c60d321c4d94f15e4a43998e0e62ba8584d8b1a9e9794b13328aa189892928a318a284ca5e6984231a718345452322cc8f885a863145798129e5d49c971296ac82889d2624bca28a295d1363367194b2ae2e64e89562450d6f12f68c1759313d3144bc59af649c858b5a661561fcd315c4c48f9672b25ac9c95712f5cc5c5431734a47186396621e5dc1f88924e2ac57097136114bf0cc132548c69c612e5e8a50594cca28578858fe4c46298e1664081a63f9323a84d08719c2743f8bf12e6c86393618e18ca291f2545da8237a05992ec4a8a4bc579930c738c5854b07342c5dd571bd4cc5acd34757f)
(k 8 25 0x1a610f17331ca8a7a15143d1f28217a9c915356554938c91394642f4979f6ae82854552c4e4928fb2623657108791f24a4e463955574b311f16110f4a53d11f454bf892a86192989191430a9324698d949c47cc709ea1e978649f618e43caf97623e23e87a8a3122528595a0b347ca59752d6454b085d8af4bc4c497a1e28aa68978da2869289492f28ad58d923231d713442cc4993a24a878c71665acac8acb564ecb292f29a324d112a514344fb28218e9e89898a2ca474a0a3e1555c4a093923a314bd93d1f61382ba4e2748ca6616647cab16b26652c2785751f31ce3)))
(br 85
(br 133
(k 7 25 0x9b82c97a4cc66a522644b8948fa3143ba56252514a89252ae21d7104f35c4bc9512112f4acb30d716621c3bade0cd4ac5494a12a3a8514ab95b26e0e652a5e6389587d2fc2829592f40c13c2a47f17ea494d15717f2665152b26e4eca685154f34e9094947425655d292b412955cc90871571fce08b32ea494b78c54ac21c324bf294284ad0c935ca6b02182192909310ce4dc2a89b10e5349287529240c8f)
(br 181
(k 8 31 0x2b48f8d30d331c938c915e1fc5985f921141475330a919c47c6c9332c663c4bc7f52c2f43faba1d44cd3909ca66204b89452ae4549794123e2a2264508c501669c528873322bc204c706b584a288f8fe27a3189e8632c6718224bf10e52c628af29e8ca3a23a908bb91f32469a0624e0fa928671b22422a47d18e058630ea2cc608ad1422f6408cd04bb1218c4513d24c49c4488120624c5990e2524c8fe2664d893bae4ec1c65489098a1f49c93b10e49c4a95e242254a504383a1423f86288714149c52a422b44c89507f1dc314b309d13225439b1219a4988128a1f84851f18a8c81f4e30d21cc9392519a0e69d8548ee26c499192fc49c8c8c52f62840fce315eb785983f98a69a5613d4ec4c8af3165fca78d324a1d4b8897a0638c594a093b4cc8f94923c15e63895a5e54449cbd1a623cd7)
(k 9 26 0x4642a462456a7618c12e97a3a23ac083b9a623a71897a66505211630ee4f4e19971362b5031031572b22551d2bc3ec9b84b32e70c638d32c6112819572b64cc7f1031d4338d702cd191265ed2f17e5b424c7f11d13b4a49298f2da19c4c53d2a4ac8b193b5942e24a52f232cb88f84f15ec082ba9e898a8a9794f0ee4cca5854afe5643f9a625e1fc8c87d0ce2bc448d72b22844d8bf18c4c45989dade67cbf88732e5b46289b1ae53c579b317e604aca821a693a562321c44d8811a6564a0a424746394a18c294b332e23a47c988ad40c4847f1212322bc2b8c70fe494a0b1e1a64cca091d2ba948670ea35c5fb0629e5fc3e8752de19c57825d2f10e604224a924e1f45f4af4ac10e5144ba56534b198165c102958fe262494ab96d07f2a4578e31f64cc93a520952948c96f0c619ca68819521fcc912b2fc4a4d72b2bb86482cc999190ca26c698634bd210ea40c8f04acd3232544988a315e978bf0fe2cc9b8e330652c7d93311e157295034e420423a464b092553cbb8c729a25e9c89b0ce58c6b8c62bcac8bf11e2b549)))
(br 100
(k 9 23 0x8f9163d90f2624543ed6750cb989e9c61dc9981a4a9266154438450e2498a30694ac0f690a4e152c7849d5d5dc2bd510814741c64cc7b31429c518a114a24c146a193d29a40cb31212bc5d81025990e5bc4c897176a884090349c4acc5252a18772e24e45ed5115727a9b8bda9613c7d90f2664ec4a52707f40cbd0958e61dc349520e62744092a1194843ec93266478142a18fb2964ecb78951264394d0e22bc56857a322ec99890a062a4d125c3c93d2de254598a914a1dc6089bad63644f4bb0550e24649e95b1f652cb79631666883994323c2045992629a5f47d95b21e52c8c95d22a4f49d08f4ec9988f93127a3ed291ec2564a4cb8812f24c4b893b50ca890307f1e41084393d3441cca711e29423c9d176a2a5e52ac6958fb2aa4649b8570ee2562ba9796660c4bc2052b0be5ec5f94626e9982fd2b50c58434ab09194ac9526212a18cbe93a1b257459ade09d28618950d3d2b228694a563ec999b12a24c5451510ee4784dc2525492e2624a94517a9588f5c44a4b792f09d51435cb323228a3b87d92a2c29d88f17d28a254aa8b34c428a2a4c99552ce259292864b9270c792b1cc9488f28c5d45e8b35444c5334842545096115a2f42a49303e952254a5129204584bb0951541fc3d8bf0fa2b449344356a28584970ae98895a862ca3d95923a16150d190a293a99814498a9e2fd370a18fe5855f40d0b)
(br 82
(k 9 23 0x4dc958890c73ec4ad3d0a92428e869a8a1dc59c69a66124508d909b8f6318958fb21c0c290aa22724749098a18e1f643aee14124c568af18a2f4a3066c7b4848e9552724ac51a4e28a2b4d1007e30926638810a92f459824cc712b28634c7d8a9126449761d431ca10a925c0ca31c4f29c2cc1f8c53641ec818c72bc256164a89391b22bc871520b34ac931421d49905712e6882248187323225c4d8a32ec2cd2b1a22a4498be1321245d8a104a4ccb084d8e624c3452924e34c6395a23d2f14325612e2fc24cc715a1425e84b9a29d83da9e0e234d511635c42ec6393662c50caf26625ebb91d2ce3150f0c791240ca792913216621c62a56256548d11524ac53a5e4ecac96b2b655c2d9671f64dc33933075554c71214742ec9097a0519029586b2aa48414695912256338518c7262548484a910318eaf97624a3d97e12b2fc3988716640c508d10bf31cad049945484574a2a5e16629caa8670572fc518c54ac4f4a7ace2ce9982b94550c0979325988912cd39312863449d8999362fc5184c8c615d3709e8e624c5194333a242279ab1b24ba1e05eaba27a4c4c743c4b897a422c63b88731e40c9391923d0b)
(k 9 22 0x25c25ca914231e478c494e1a65186398a1542b4870a91a6958a18874dc23c998ad2569382047f09e25c8e8bb1031295ac7f074a312e5bc6b85d9a6286ad9021a650c730bb2de638568f609e9d90e14e28c4c89d90247851813c9b1465d91d1120fe314a12722b8be81f89b2ec4792b27231810e56ad615c598d10f43448e8a20fa2b4a90770958d34a44d8c25449d8a19f628a9e9262fa4949b94314663c2852b43d2f0c111d0ba43ca907d3442a47910f29c598b590f2842ec9512721e4c8b18a494250cd704f2664a4b792f18e24218d1d0972cc35cd30a712e5f854ac607e12ca187f2c25188796316625c5184b24e19c3b97606d1f44d8d71a6252a18d120648428cfb0bb4648f20426e0d112d032523f8548ee2cc9d84dc9b31cb7854a5e18e5f95a09915c1f8b30e61a63443e8c11522ec4a50f07f17e43d4512f28429c5098e4084bade12e266949570ee11c50c608bb5146392f0bf15c5150f14308e1f84486328437a50a6e286b78c51746ac5ad0f2de50429d2f35c59c53d2904d8a29b84bade1426382846127aa28cea76bea560810b325c7f09e5f428c670b334c5d8408fa31c9d827ade1762cc6896f29e478a19030a357c698b312c0fe4087d47487090971252878439432ea55d4f22a4eca091d2661421ac4ad431664ecc59514bc7d88789e1f6478a888f4641fc509190e62a8bf08f17e43c7d24d0b))))))))
(br 96
(br 104
(br 115
(k 8 23 0x15927c978af0ad40c2b966122538a28a1ae249813cb358c2cc2cc4fa86aa8978ba1332324f96e24e16656893aaa27c7710b12740cbf1554ec23c518af51c52c938b947ca195e154b88732fa4fcb19470b219c9e94523e33419d2f166244639152ae7d89084b8cd4950f0488b70ce27659c4393ea19250508b750ca697312a24c5e8a947c25c7d91527a5f4a30915ac3ec92aae23e2445c8591022a45183b28aa78518a11dc2e45089124a2dc8c90b2c62a4b308f43cdb)
(k 9 32 0x1123581764f9363990f1460e634c359022465087d89b1ec3f84f4bb25e2464d8a11dc23d7515f0ee4dc4789f05621cba95a0e63682448f10e1942096315a53c8f87f25643c12c6d13e5d450850ab248cb309724e9981cd5f09f26ca709097a3344cc47d4509f3343682b8ce4ac8d0891d442ca707328c1cc870bd1244ecc704f91a4acd90710fe1cc5988711e11a4d90f07a1642cc7514e28cb9019d1f073334b317e224b993b11f19a4b89590e0e62e88f21e29c29c6d09351c3d83994611a5e84f9360b657cbb2040e62e4930731b4a905e93623c9509f0858e69591f16643c228bb0bb1d442c7f11e21c04895284b709f21e2845d8ad12a54c329372061cc4888f18e2cc5f95e12b27c9796f23223c548870fe4f4b72960f4af95b29e1649ba163ecaa8b904d93e668538ea216878ad12216e578bf2a640d571570a68a69029893d1125c95908f48427d151155c4157634bc94b2762254d24e43cac96b27e4649e94754c54c51a562562564fa521672969888f1124fcab9472664a48794f17a13e9596b27a4644ba8a08c93e17ca796b27a2cc878af47c5353b08149c509591dc4ac3384b24e40c878fb26c26c49ca112b2bc21c3f97a31e5983a92753c595730a34ec49c7713b23c4ac9da1e53449d0328a16f4c48a92b1762552309fa565143d97911e55498a42b089594f1462bc27ca12c20ce52d0b10b13e2bc5c9660a11b4a911a92804927c3f8714a48584f8ae5648903591224c7512a23448821cbd13627c668a7a7640c810af05b1664ec299232963ec9f0652a45189b08d40cb91251724cc3187b0623345486d0fe2dc3a94716653c4b8a11032442445997a13e4d81d4b08f6114288bb2bc8f50cdb))
(br 83
(br 151
(k 8 31 0xbb2ac4a85d97a1949394326653c3f84096619b2ecc90be1924390e19c4d93f29650c958a308743cab8d908747c3d8c91264cc9387f48c2465d8ab2162cc81831a862e49393312b24c9f10b13e24c5d9970c62585d8bd0c624ca1a322161ec970931c24784384d1c2578598930c626c990bd24e5148e8a1a420c69c85daf218a9884dcbb2bc8c9331262e82cc9388111e2644e8b948c2587d93e25c4985ea3255c638c501ccbd4ac63931242858a323e246709ae0c74ac8f9730bb50c42cb329628624cb991f2762bc5987f3ec42cab2669485989291d40c204bb12157c5f4bd1561fc8c9ce2061b43f8a321e4cc2594525231c23cd90814ec11e55a164845494313b21c47c4388f24c269a60631669589da4213e6c890abe142ab8aea9e2564651f0fb1b22c25991f2ae2ecafb36142174a91ce2160e6958bb23e27c7d97a4ccb7)
(br 146
(k 7 27 0x7d90b04b12b2fcab10e13b40cbb15f5cc57ae22b4b791f2b657cae8fb17643caa9310ee4e4a59671322f47087f27e7385f8568bb2624084b3164acb78b927e2bd4310335c27c8e95d286584989392aa35c244bb1032ac9593f10b4a4b30ab09669823d3f12955c9d8a32662b28187097e42c98894a8632aa5854aaa2e42acd348c2f45d87513e10e2d890a3e274264d91ce2469f89484c9568e8284752e4b7)
(k 9 34 0x4c50b28a52c439232ce1ecb78bfa4e17ca78bf21e1fcaa8c52be264176559273ec48d7315e27a6b82f5232be2bc9b10b17617c878af13e314b312318e4788c85e89f42c5990f17e498ad85793f2eca294b1f643c31c7f29e2fc4646b92627e49d3d08c8a695854d0b2064ad3b32442c26231a5656cd31230c94ec5750b21e5185189da7a57c3f90f29e514bf87b11e0fe7d8a79662069b8aca3212a579c21234ac519310bd3ec3d91923a21659898b060b669895ae6364b709ba6624c24c2dd334ac218233065d43d873a3226e26d2309b4c46c9732b655442c639462762acbf12318e8f86395e14b48ca99ae1ce2e442cc72a61ce558bf19b4ed0313f2425bc8794b10363cc193b28a54c3d88591e55442d4f26213e738af17e47c9bace27639c9583da1635c4ac9327e3142bc9b11d2ac4acb723e7daae176314af84cd3738469898a7a2628789eaba276938bd059865384518ab10e2f46b8bb4ac2ee91891a6e49caf94b21e2469987da762626985c8d3246958c61f62f4b70e11f62cc384bb1ce49c3f89b18a2dc2dcd30b72e5671531362ec57893296066958b710339cafa329c84f8329670da1a47d97a2a64a4c596610eb9859a0631456c8fabe2162be91936136ab85d87d93e57c519c21232f4d92661765788f97e27e40c2fd0b09f23cc18439462a448cb32b22e49313721e5549c92b2462e42eda124e2be859750da1032fca318a3ed3b10b10b5149c8a10d724c5793b2b22745c88f0d740c9905b0e627c2f4bb0fe1764e8498b92a408ca11462e65992717e2468f8d92dc0fb484a9997564b28b729e5149e9311223428c88f9262b49c90f39c6844cc5b92640c5c8d934d43)))
(br 41
(br 146
(k 9 27 0x8118e23e7d8918d711224651cd30d73ec48d0314756431c9586911225c469022ba5d85da762065782bc6b1765597a1ae12ca195529a564639660bb2aca190308d35d3f05d87f10e4ec578d34ac6283924647caa8d70f613e818a391f0fe7d8559668e8638b31224ccbf0bb15b27ca794d1a60ec2ed4310b6144ccbf2be144ac9551ae9084dcab2461768594323e3ec698b33844fc5f94b0f62649988598e27e598ae9ae1ae4382ad3f48c4645d8d721653c2f93b4ac81aee13e47c4394b3464ecc79852e223249cb791f2e2598bd2521fc5d840a7e2ac31ce11272ba634ab8730f65bc558bb09f3ec8ea1643c4cc23d0b17a2bc5c85d9122ac9d8a148426625cb7a42a39ce2862169093b2662d69f9391561668e89f97615e26cc7985166164b887523a4e45d9f613e2ac42cb319a2eca383f94226c314870be13e7d85d95e12e2e48d04748c18d3b4ac364bf2dc49c5c946a68c71564a4b585e9362ec398d72964e49f839ae643c5649fa4624e48c85a5629617aa79a63424a4b89391762529587b15d2064e4b88bd27647a8609239c534b9156274b313908149c4e93b19a0b35654b17634c28d030fb31c4a4d70a30fea183f91a3182e5030ee1d4578629321a45e88d14449c5e894a8640c4e86914227ca906ba0627e638a91562cc4fce746428628c39927124b88ab1764fc909032768f85488127e4ec4d8cd18a40c4a42e48150c42cbd08911e508409660ab5f45652929a4c84f8ee2e23d89c91a3322849d93a0fe4e4c98812065344e847aee63857a1e1312bc5dc8f0c531c23c9d0fe2fa5c88d53c53d1f4ccdb)
(br 161
(k 9 28 0x20647c8c93e13e858a2885a6e264648a322a464e106493e578648bd4ac3f9330d709f3245194f1c22bc3f93b3ec9f885ad605f2ec35ca309d2844ec8f2662bc5c9261762bc35c8f9023645c87f12a2847509f8a328ace94f0fe54c9985b296364b99661660f670895a16878252af94727cd30bd0fe32447895a3215caf93926e49c9f91f0b327c6293b15e4384a4bd1a64844855f2de17a3851f12a2a49f93b48c2cc81887276264478fb153384998a927e6689081cd212aa4e491a760e10d2648b909e48c5788d0fe2493f0e143c4c89b1a62cc6697e1362e52b2e65348792311a454b312a2a45f931049a562856510b55c4fcbd18513342c989152aa55cb294717e57d290b30a927c8f17321e5953d0918972ca95a3e0bd2cc7b15e24e2bcbb1210bb4ac51a760e617a47cb31c23345c9a62c64e4a397115255c2164985c9422bc918bd4ac479f65b82bcb30b72b254c9c94528e7d88c95f42c24c8594b4a41192cd0b4fc42c8197e2526682ed212624a53b21e0b72eca9a3e738574908d72065c961142142274738c662cb795312726635d3d28a27a4787d89b42c8a89493910e13c488bb1ae62cb7961262454a9ae62e64f4b30b78a15cd230a115e4cc859534ac11e7d97a32eab87d9272569d84784eaa6564c897928a4549e8a12564a51f04f8e1204b286918a23e1a48f0bd264b089b06b8a30aa21c5d8894a4a108fa52668509f61424844a8bb2bc102b2a621a1484b90b912123c4391f40c4ccba91f51464c5187509f16c348a10a11fc4d8b70a14ac9d14713e738b2857aaa4c423cc907553c4a8870af0d695a7624835caf88727234c3589513651c23c4d8bb64d031522cc8f88fade16647ce71612dc23c9095e2ba11eb08650fe54cbd0814ac2ed45464db)
(br 171
(k 9 25 0x8f13b13cbd0ab1f626c7306d28e818d728c5096f2fe1ec5c88593657c9b90f27656c8f8ab27c3ece704f9ae564a6aa616e578385031dc12626cb71464a85b91f02a5483f272554a3a5652c2b95b29e2e43f85f26e3ec478950761dc8192313e54d3312b0b748c35c9f2b6246478a2a3e1369f88fa9a53c3ec51a6e11e2dc9491913e13e9b95b23e24ca7a6620627c24d0b27e53c8f9c22621363142794f0ee9591f1f65589b8fb0f62ace731c2bc5e55322a4a49c89f93e2da0d65798916e95862ac20ee29ab7a620e64ad8b1261f62bd2320642ca3824a1e13f3ec4ac774ec28c3ed3328a5bc49a9e161224248b90ee1c49888d1022444e88f93e1020ee4495609a62899a9e5ec53d0317328c4b035a7e08f1253d1725f4b09472724ec9492b02a3148714b15347c3852b2520ce9185ca162f4d712b12b4cca68484af3eca090b11e22a818549421424f90f0674c44a43390f29e499366d8648249563345b90f27a39cbf)
(br 156
(k 8 24 0x246262a68bf16e39c2a61fc5793d1f6a6a4e0fe69466a7e1468a9291a62069585cca696628c6d91d1f6314bb891abe51c698e714d4dcc719951454c9fa762f434c34d3b0fb57c638e115f4dc4dd1d057a569e89596e1761f691a7e08f40c6b8b71a636c2ad2b15e938c627a54c59431a564dc8ea1e30a819f65ac4a9b321e514b892b0db166708afa5256c6284d8e118a63873b2e2f42eecb94f2dc54c8f0c721e9b89d97e34d33073a6e4a46995518a2569e93b12327634ca789ba4e584629652b64f454d2b3ec2daba05f166488a92ba15e2663f96f13e4ac992461c40cd9312a1724484c88731448c930893344acab12b1d44cc5996e2fc40c959234fc2f454d2b26e5d8a790334d19)
(br 166
(k 8 24 0x10b081a165bc699451666d890a6654ca589ea7e242cb899ae628e2e698a4613349c2252112740ce7059a4e2ec9189f1a6ad8859532664fd0f10b2462bc8793336431c4698f28a0baa097316f48c3491d2621d43b8599ce334578818e74cc87a6e2424f53b1312a6282818aa88193a1ce9f93127656d2113151448c9f8bb24c2069998e2629b8818af1b55544cd6510351c1d4c728a4dd1d12727e1fc57a7a7d8c99c2364998710fe1ec668a30c92ccfb2b25ac5490f16e1526389f8b319a3852329634c4dc4fce11a68189189f35c3425da760a31561929389554c52d6b11923c338bb08f43c4ec635532669084a8b9ae22ed4517929e5c493aba15d54cc7059a624f4919ae1a95149eb1627a62c639232665153f0a9a6652c9f8cd05f2a50336d1f)
(k 9 22 0x5ccb59274acce93718a5981ccd93ec578770c935c708958c759435cb9aa622a4845ea0628e2f4d31032fc2bd310bf26e1414dcc70e140c166858bb27e484989ae1ae6d8b70d9206a784dc818ce48c9d8b72f4484d30b795e1765549493e4fc224a121e32434c5092a18a2bc7f0893641ae3f87715e5e85fc8713e5bc2387514b3645954f1a62041d9232765ba561022063695d0e234c909732160db2043da761566c84096e0ce11e409472b248c6992b2f45645e8e1159264af10329e204708d716e2bc2dc8f26c40c5e8651421423487b1b23143b0acb324842043b22a5747f3ec1d44c8690fe26c5983297a1764a89b95e1924dc1aa5213a5c8a22489884a8b317627c3b8ab4ac5782f52b1566985ea7a0b72cd3f0af54c4ac2dcb32be54cc90bd35c2f47da0617640c5ea6e26e5f824503384970930ab4dc1dd5327e384384d710b2cc4c49b10353ca588194f36c2ec499452e658cad90324252c9193b2f42fcb70d734c1b6599230d21365590317634c1a50f0bd54c35c3f8d315628d0b0bd0ca2e45593e10307c5596f2c634c5e8d92a6bfa561662244e8db0db136508b90c72ac324bb19a4ec7085096e176498244a112e2f449870a0626c5d9467d8c62a62bc90885a6e2a69885d57d5cc40d652ba2062cc28ce11561fc5f85b2621b64989f0ee31457a8217a2fc649b224e8e94b28a3565fc988af24e57c479212962fc9196e15e06d6150333519))))))
(br 76
(br 159
(k 8 25 0x1cc5f89b2ce3244786311217c2ac6b2862544b8871720ae5e824cbd1521369589f1562962f84f84649c4ad230c65cc6c93b24a2fc8f96e39c39d8b1ac4787393e18caf96718a25c4a8a925e50c648e117a2843a8870e68184f83b98e4bc708c917a2a44a9430be23c4d9f605128624c9b35c2664ad1f0e116e284a191929e498d911f21c3655307327c31d5b14539c2dcb9a9612a2346293618a5fcfb13714d39c8c92b42c22a738629b2325030b096e644a09150d25e8a98939924647090335cb3058ca121e358932a653427d4310f23c6a52524e48c4cc9192540c4ac5c89f2326b81a49312e16cb313d39c17d3b03d27a2cc6494d31e13e07aa9a32166938c4b521ae4ad4112943c92a3e24649c5e96d31256499945252206a189119224c50d15166504a7892a3e0fe07e508bd23e9583189317a534d73ecdb)
(br 115
(k 7 22 0x5749e8753622743f8d91431c249c4e431a0692881a8262449881ac624a172a0af618e51d0b28a26626e2cca198b1b681851d031b64f45652542d191394bc4642ad031b64bc9d8a11f6a98ae89f08f2242a67da8e9485992f45416e59a1e50d7b28a4f43996729e4dcb996b1562446395b12658ca993b1534cc5f92f47c20642c359454cc2ccab23e18e204358a11727d9291122f51d)
(br 181
(k 8 25 0x3994f2ce47c40926126464859666b88f8be2246289d17e16654851a8e2161dc628890d62742cc5f17e818b90c94ec142649472169986391e11f2fc9381ecbf232548b30bf4a43147317218c4795618e4ac4acab26c1b2598c520657c4998b27659ca185593923c5f90f34c4bca994321e25c478205032cc1cc6395e28e5f897a76166928534b317e8f84ec314dca2835cb327424c5793617e07f314c710223c449567085e8af15631c598598be29e478a185f23a2244a8bd24a23c9d9232ce53487a3e5b85782f454c9495e2044eb0e14553c971452345c859ae60cc26c5795615e0fd6f1a695848a9629e18e6ba162aeaf89291e24a34ca3a1e232674628bb91e50c928a1a8e55c8795f4cc1569594f4ec5cc2bd4340c1ac50d2b0b62cc254c913d5349d88f14d4cc9290f47cdb)
(k 9 24 0x11d31c9989e9721662e4234db4ac2fc9d0c91f6918d688118e9289f09b2c22845997a25627cbfa8a27a57427cfb13a59cb784ea862baa286ba561ae5cb2e1f6126599561f613e4d85f1522fc21cb318e43c2fc6da465b817c4e8d727226d2b0ae40c2043989d286a28a915e2845c8ab18e9786986b1021ae518a90d92cc34c6b8fb4bc4e8b915e1a655aa612b0649ae8194d25e5cc9d89d70c1666c87531cae8ab4dc48c50d250db4cca08579660c742c99a7a2ce8a8d90599365143b957142979270a19b628691a3e18e2a4c289d1724cc648a156c2dc6d885a7a9d8fb1230bd34c1654652313347cb09b60e66b899b0a23e9d899a1e42c93aa626623297887a3e48c4d8fb24c54c8f8c92ac35c708639f69b84954313948c558e123e2469b863a5e49c2acd90db14351d33040a5e59a0624a3845b93b2fc8f02087b0fe0ba5097a1d424cc29660c724e50c753241a835cb313e2f89d0b28a107a2344ea56156638da13e2c2598288821fc238fb2dc1d45e90217a1362f4c723c11e0ba4f97a2bc3a89d1942ba5fc8f87b0d64dc3f90b1421365b97a274518ab15e4485b97209f2ac698b32fc50d432161ec9e95d24a5ccbeb422bae88c7b122e4225670d2286a9895a7211254c2f4690f617a8585e9022e435d5d07f47dc115d2165b4a9b525940725c94713e624b6a822f61244e8812ba9386b824c9b1852bc2849f1732cc69a5623c18d3b08f2ba91864af62560f50f0fb49d6136c19a2e8b32a529))))
(br 34
(br 109
(k 9 23 0x26c4cc9f0b22c28793922a2868184da421dc26d2719213f40c15c4fd8f284939293822cc1ec4695e20655c94a9e6b8908a7ab21669c881a7e19c2084fca135c35c3394f2ca9884784d96654853d3342c4cd472761ae5cc9190311e0f493850936a1a4a0be1665342ec8f29e29a5c90f28a4c4650654cc53cc510f59c28c4f9331924749495555c23c638c51ae2e44f91d2aa928988708d32048e8aba8226692945070a9a24d3b14d27611e5792a3b89981ec412aea79428f8fe514a68a6a662545852318a24e5989496150448c8f06542c0655845093e908b092155c50cc284eac28a84788111a2cc628a149424c4a9922c28e84a8b35550328a252a19572461aeb09970c663c9f8579462ae216a791e2ca5b893a8e12924c670935cc254bd14f24a55c5186720658491a3a4d86486547c534534af14d47c31d25272514275610a318c558bd14219a738ee7d83a80c4b32545143a8952ec254e70a32dc194bd18e0ea558250d71344cc329722ca3684a9360b950ca903da0662a3215e2dc5d89d1661fc558649422769384ea3e07a5e89392123454d4128a1429484689d2e427e8c8b720423e5bcb3133146274b909d2542dd570b31a44d88f942172578bd28aa183b8a10ca634348b934225c9489d3325f42852717a205250a30b92343b8170a3254b784a8ce1464985089e0ee4089f89308159c5b89ca665bca98af10b4a5571532721465094110f55c9d96f29e14257ad60c51dc1dc998d72841dd7306b24c27d390a12f42f4b30a12bc3f23ec785784d8fe2e42543f0d215659857a4a166628bd08706306a234518710be3f89717626ca12a52b)
(br 115
(k 8 25 0x12528a4dc4096722a4a4988b72722668c9661665189997a28eae92117e29a5d95725e17e4fc2fcbb2e653c5e9552722b42cd5321e4bc9391f15ea189992523e50c9fa9627e0d64f9670be2dc5795513718c5083b2b653ca98ad2624cc5e85591e11e63a762fd6b2e2594b69792be52c2cd5927655c9795313953c4a82769290213eab98522a5b4a69412729b859892946455550ada6ea3892ace28410eb59371375643d94750c15c5f90b286988979390be50c5d0b317e49a0627247c5ed271275345351d14d4844e4c717a21631c2b4ab49419424cad55c4c46389f2524749289327e2f54707715a49c9097613e105430932dcfb)
(br 91
(k 8 21 0xfb18e4fca78a316612c878af1b20f45d9362624a84d91f274275190fb2323a8918c721e234938d313f42c5d8fb2764084997e24a3ec4947dae62bc6c91f14f34c3ec7517a9089196517e2ec9d8fb1422bca907118a2ac7d8469461743f8470b213a3a86306498e508439522fc6988f8b909d36412c2e51f234628a92cc284bd06390e0c45e8698fe2bc9505f0e65d88c85f97238493887276172aa85f8a19660e85192a286698369360fe7d8bb2052b)
(k 9 26 0x5987709193e31c518b321e4a88f1911949292902a91a5089495e2a424c4fa5240c258650a21241c8413221349b10e154398af1660f46d0599422ec691151768c84ad6d2e209735c9d9031461eca19192b62ec4a927584ad05d0ca4648797d23a494ac9290d22cc2764aa8a6c82a48c94f2964cc91a4a55c2fc8f93112e21c4992f0c6958929b227e26e4ecbf40c40cfb10326c13a9093b206b084fcb95344ac4f96609d2fc3a9292064c4ad07711e578bd07715e5084a440c6b0fe4d8fb0d923e084b30ca0e63b89997e262318438859470c64da4a0e66289489b2425784d89f5345bcad0a10d211c5f8930a926c0acaf11d0f45e48108d1d456ad627e21d1931c2a45094f1721dc478652663349b8ad24a1d45ac479332322ccc524e9c840cb307f26c9893b1212062cc8f13e19a4951f08125e5d9a655856859849a1655cbf2be2be31ca323e2162ccfb10b28453c979521422b45f95617e2ccb08752865783f88f1269c8548bf0bf42c479762162ec3f8752a63ec9c87b0bb2cc5099a1dc2fc3693312a28c3fa4e17e2ec668bd0932a48f8d916640c938ad4644c454d4309525c938ab9021ec4ad1f23215a4e87709309d4650313123c48c9089f2b617e8182ba4e5183988f2bc2868190b57c2bc0fe5693e11e518630ee7d9ae648408ab1362cc554a69410ea1a4b293924a5145f9762062089c95a24627c599432166b85f8952bc15e9b91a08d15e9582123a0f48789711e256568950ea2ec3d89f6441765845693e2acab9f615640cd30952f2274204bb15a2764cc6287510e254208fb4842acbca0617440cc947c35c6989713618c5588733a144b99151035943f93317e102ab8c718a20628c558b32ae1b4998752742fc6992a1761d44146415a3484107e5944e5152a4176408c71ae4ec2e8598a3254ab84a97e0946284f89a232102bc95a15225591164e1))))
(br 20
(br 109
(br 161
(k 8 22 0x17d732ae1125e8651532be11c3388719b4a51f05f5bc2844f2062a49d83288927640c2d8591465c84389b34c21c47cb30d6274bb0d71467d82ec870fe3ece709b0ce2745c96e1120ca4087b10e1523ec5d05f384389651452542449b0b935c648690368ba508bc9612ca8c85c98a12b47c488c514259c4d9192cc9f00cc5d22a334498b94a45e8e1166324468a9122254af1331264ec99a3e449191212a45145927a2c6a389d96e4e424c2daae2723f83849f2665194f15e1214fcb58b715e53ca3936153464858fb17348cd709b09b464988a31ce21c26c7093e1125093324427c9191f146648bc9714948f)
(k 9 25 0x46494891ae62f48e93d24e6143382845c89f97ab58b711d2bc1fc87b4e0b32f57f09328c19c578b727d2b14724649c33a0626247493a7627e122508a797a484939030488da1746319b1944acaf09f16e9d8074bd1362741687109a2ba70865124fb05791208923cab0cd4644885792a28a5e44d057b4a9e86b855a3e4e8448be2eab388f96e065204b90ab15e2444a89d172358a78af26c1028f84e9c2324d09192cc2aa8f9453844d93e59cb69732c20e42044991f4c424cd729e1124884ea7a3344f51d0891224f46689d09428c558ba11e12a15477324fb53413e1ac598ca174a91711662325e8d710f24c2cca11532ca2ca8a92321e27c5b8b925295859c62a569d88c9ce18e8183989498e2ac5c88f29e58457d6f1276144ecd30a13144a49328a24e7089d8e7474fb4e40c548d311671562844f8af0ee5ac2ac3f09a12453ca31214cc384b70934a462a564ec24ccd93329648c518e742c4754d12310b24c8f13d1ae8185344ad9b266b697b2be13421cc513d38440c998b955464d4110f156a29291232665ba3e32e45454857a3e53c35d210a927e9588f9230673844d16d4744ece71030af48d7b0a33142f4508a342c48c12d7d3165bcb73ed570bd14206d28c5e88d0652cc4783d05726c5789394215f1a49d0691545f4c51853843b05d902102b287115e15e708a12a4194224e117a27411e5582694646873966112384a913d3424ac2d8d716623c4d825092164948c50aa274b919d25))
(br 115
(k 8 25 0x2664949e8870a94dc8fa7e2243f87710b23c42c9514328c4955d28e1ec13e2325fa165ac4c50f48412c8a8a90ee4e4bd15e1742cc9297605e4c4a86514bb2625052129a59c18cbd2a61564793315e9d88593912653c8f93d22a5742e8b728e4ec5f98e0bd42c9fa960bf2624084091e2b64f88c92625e70849a8e1992054308c95aa985d8bf12f2cca68408bf2ac578874dc204599472f42fc284ab15e17ca1893175030c70ba24c2aca913127c7082e94625425e8197625e28cbd24a28ea18a195e2ba5b85c943142164978650652ec9288f2ae908468498f61b49381d0e62f4928652cc13e5d85595a31c48449d0323c194b30732544bc9315f50c334b7204fb)
(br 91
(k 8 21 0x166879472aa4e44cd734fc48d250f629e558bf15e2828f8558b323eae863859a324f885a760672f4578710fe224fb0639f65189c89f15269823cbd2ec27c8f8a194d14d47c9d9571427d85da3207f2344e87112c27d4726213a2c86c9921f6a78699232165f8988bb43c266aaa3a9082acbd06b0090425085f0ab2245f8b323470836810942548590508b30fe274c7152388598bf13a6486388711a4a84985b08e21c388224051742c89d19d26c4a84d09b2f4810a1055224628b3102be8484552e52b)
(br 112
(k 8 26 0x3d8ee5d99d0ae21c3189b09b5940b68185da6e4bc9293315a2cc9f09d093244550933ec1025d94521e2444389b1263387313b1b41dca90871262cd730bb11a23ca992b18a1b45994620627c9d849a423144389b1665585992a256504485032ce4fc919552665d4928fb12a5351f1611fc17690836a066841c87327a0624a87f15f26c2557322a13eb28871462a426c54d1f256558818a9af2599a62a6122598a92065784084093a1945e48d12213a8a93d18a242448b891e1764d8a397e5943ec43d5f1a62069196524a4bc5994609b2cc4995e2ca43c0e88795e28c8f92a6b842c818a326e15a9f91f35ca98af15213e55aae16622a578ae98a43c4f85193a246bc82eb0a2f29085f8b347c234490914941745913d0b35e45189513627c909020d615c8f89f2820f49794d24a574254390b21b41289d2a41b4628ab10e4fc0e85d0ca0c4908b090207e4a95d464c7)
(k 9 25 0x40c9c89113e5092115a2fcc705f98eb591f10323c31c770bf1644a4b0a4e11a11acd9392cc0ba27e4698e27c4788931431c628a11125789f85c8af4e44e8871364bc8f92511e24c598a12a41b44a4c72ba11aa0836b0a164598920b623454895946244a29761034fc3187724e2a4b58491664cc48d1f13b4bc474bb0bf55c8117927a2a49c8ad53422455c4cc9ba062ccb98312040e8d923e2bc669894642cc0d51f12b48c5c4d909b51c4bc9308f4ecd30a11362045687709eb524689ea4a11e13e2b44093694881a720ce21c2c9520f62043485b09243c19c870b30ee8f850c8112a2442c8a111224c9191923c2842c9522c216d6352122a1229c95e5d84387729e2bcb19252664e4548fe24624659823a5620423c950ab4f427cfb08f1ac244a31520ee49848d5d286232979331294ac4ad0f16731c4bcfb17310eaf82688f40c9b1251228f9a6142126408770d61ec3687f09b0652ec2587b2b42065da6e06d24d6f09b12924c3f84b2cc23c5d849942a984088911d2ec488a109b23c23c9348c24c5698e04948c23c930ee578cd8aea8651c9f8b320624c4793e6b97a13a1a4638312161fc42c9f1520bf28c6d08f3ec2a4248872ac1a4b30bf0c72cc2f94b15649cd909a18e21c1b46924e5084a97a13a0da638b324e2ce2fc951761a45e85e89d12a4084a942488638bb2521cc249211425784f8871522845d1570fe5745999a0e61ec638498d23344395a17309f1664e49354c2b89d15e2568183d90f12327ca30b3146a789f8ce2565f8598d625697851afe09d2044b10b14321681abe2561669188f1dc31d3d03d96642c81a4e12a15a2093d0bd2bc3383d98e1dcfb35cc9)))))
(k 0 0 0x0)))))))
(br 91
(br 146
(br 149
(k 9 22 0x718fb604c49b13424e4c892f242384b08709561a227c558b910e1c65692f2ca4742284d8fa1b42e48d121274274296b0b0a4c95e1a25944f92123a384a91660970fa6397642d9d0a358436c990db1fc675232de13d31c8593928627c9389c9465984b86396626c5dace16f31c31d7f3ec2cc4bcbb27436c59a9e1025381fc1fc5331cc509c93f0751fc9d98e0e65d94f0b32b4918632ac574574b33322a44b88114e484558992e411abb8870ab594d991d28e25c5794f0ab26c474ad18142c2ac5989b4bc48d5712f2eccf2845840fa30aba2345749907d6f49c95906b0ad1fc4f84713226ca106b0a626c810a10c41fcae89f1292bc7929e1722045594e062a5eae8af2865644f9332721e854879142b2851ccf0fe29c399332c6136a789f27650c9c9595d44f4949660558e63149383b0965847f19e31c33cfb0a91f415d0f13e4ec184af0ab48428ca71b42a4698b92c22cc6297e5e817252c5193e2645acc50b918cc48d138c5e84c9a64bc31cab0ab22c1569094e102508a39360c717a4c87f11649ca195514b0962ee3989b29e49c571595d4629212665984d87326650c50d291432cc638599560e6458a79a617e2ad3b42c102508408e22245c991474d9)
(k 9 30 0x8128e4eca7817e9d93d604c889f2f44d96b0e648c9494d29623cb98a71c6b0863a5e2cc4f4a3a1e17a5485497624631d3910f50d5d0e31ce7082c67d9470534ecbf96729eae8890a32ce48d0b0a952c2ed432662b4a126214729e50c7194d0b639d5d15a3344e871262b889793d26221e48c94a862042cc9b0b7aba5850b18e0ea50cb09734ec50cbb1294cc564284b094d2be594ab8d91fc2b52309b49c4597123e266ce8af93346434d471874ec5dace11e42c42ca31664ec2e5752662a4bf1232662a447d5d27a51c6c9c66884691d2724ec6689f0e66c43699f18e29c1425594713e31d330a11c65486c8a1286334ae91f55c2cc8b0b32f417a639762862fcb09652ae39cbf94f08b47d0f059a865452f24e9f8b88a32662ac1ecfb2bc51c718698d098e5bc708689c65682c68fa76314508bd2e255c34cfb2a24bc38d4727c53439ce34fc1a62cd1f1ce2844087197e2f5430bd073284ab063a765544d9271c634c858a197a51c38d3f1ce5d83648110e1147d9310c23144e88d17a574318b30961641025991f0fe2bc4e88b2ba3ec7515634cb90aba162ec8f96127e31c97a1e9080f659cb88a92bc908118b2998b185948c3149f12306d344e30e3172a1899a7e15e3ed270909f615ed793f29e9d87d87234c2ac508811c62745494e1c65d86708f43c2a45389713e598548b310f3445d4a12c22ce539211432ec2ccab18e15e5c4fb2f423c53cc70b93449f93b14626c2752708f43c28cb30731a2718bb39c1fc4f85c9a257cb984fa521a24cd0f0a147454438d332243164f8cd24ea1838c39d2150cbb0948a631d3b15521e53493933276a7869c998fe9e87d8b317238cab47cdb))
(br 161
(br 109
(k 8 26 0x8f8ce1fc51a3e2a44e9470be3344b92927613cb089b0b913a17aa095e0ceb784ea7e04c8fe28d1f2c225c2e4af13607e5e88a9589c8f617a4784b88d0f6274a109191e2848f9331c61214ec9714618a9c83da520f64e83f9a63a812e5ea561d50b0fb27e1f69390b24247c4e94539c3342bc5b0cd4a4998998fe11ecc85712e2743ed6111f15e9184b8cd31447cb30c516651847ce727658c4c93929626c4e9c623e6989485495e508508992ae2e48f89d5149f0e31422a4958574b191538c8c88115e22aaa9712824c59d17b142b285288111250454a522744ecb2ac22824fcbd98b2c24f471a9a2429390b0491020964797a1c65184e85b28a42ce708f4e4bb)
(br 104
(k 9 24 0x51459c6d2ea1423242a45723c5987d9761cc4c50f0b5aba8f89095d57c31a9891f5c427a49cd362c9f815d4525e48c2cc9b1612ec49cfb057234365214ac4f52b262544ac8b330a48cb893f2ce53490ac23346c8a942c4ac91a3217634c410434cc43caf051a5647ca291921e2cc1462ba462b42b44130a246b385998b4f434c98abe1029989593327a858519275341662b8a94fc28cc92425c8bd8c69b3484485451b255c554e71a65943f92f2e229c5f8b309f12e8f93127e1b715c514d31460da4689b0fb2bc15e2b97625e5689f4ac12f364518d328e55d2b62c2a49195124227c5697119a16c595311ce3eca58bb42c11e2a4fb0f61cc9f8d912e334598d32624bc4fd4528e99a5213e2fe4a49d8b2ad65bd2b1a62562798328e23c595330fb5cc27ce70e746413e578b348c4ac5649d92334c3d96b29639c0369596b15e4849994b1ce34cc194d0f64ba3e04b8d6b589b24652d3f11f27648c5782ba4228cbb0959725d4b085d29a2049e9471450f4448ba94a5c44cd19364e3)
(br 144
(k 8 27 0x25657cb98308b91926c92715a24c4a8c6b6e9586d2be18a7d8649421f647ac21613ecaf0d939c5748c9412565e81f64093f21e2b4af8c55844785c95e39da506985c902baa622764bc9f94d3926ac919cd2e6694648599b255c4585752b1f6d095f1a64c5451b712b6651f0d31614ec2246297a2bc1051f1ce5d8b9833a599ab4acd911e1b4af85e9f62d657849aae39c2ecb584b9f62bcc894129a364bc9514ec2eca69514c42764b88b2fc3645349d47d6f05699223c738bd2a44ec1b2324b092f15adb9a10974cd2b2be39c938af0a12ec2de9d9f633a5ea5212b34c34cb1a765ac2ecc52ae09747cc93065cc126959f6276a389d8b79b291827cc54fc6ac16d1f15a27c46973136598508509923683649f2bc09f364971a69988f84b99b0634ec3f8a08b62c2b58e112a9587b2462a4bf0bf39ce3)
(k 9 32 0x2ec205230d92ca5cd3f1c22849c90f02da7e8f8fb04f9465bc6c8bb13a47d2712f17299842cbd1725492910b4c447ca58bb38c28a9f8fb1c6738af12323e9d86984fd1948c548fb0e23845793125243c48cae95528e43ca093b262859161c6554b18e730e5fcab94f146534b39272ee4bc9d94721e504988b5a6623e698fb5ec09b25c499422ec2e8ad0e23ec5f91911614a6989e88b08112e17a5d88596653c258fb1a6a282ca4ba8a2ed150814bc5149f58428a448d91612f447ce11f62ec668c5146b889789d97e26c6689f2962ec2ba820bb19234d612545781d5410b21324086d276324309571463ec918bb12a22443c599c21c2b884d95e2c28a8708d947c254a127434d390a1165274468a512a26ca099928a9885d9521cd852de22c5491f2f621652cd932a454ab93b28e32a9188d0bf6342f4870a329442c50a7a1b24d8af0c91465d89ea5e0715c5451411666693116f1712fc8f8af1762a44694526223e508518fe1529785fa82176b994b59413e5e92313605748c9795e2745053b3ec17a5f8873564eca38a0a9e4bcb28b8a3e4c4d34a45d44ec6c8a324e4648794b27a4e428c7da46274204cd18a216a08a795e14e2fcd358413e49a6212961459049aca36469b321f65055d0931a62f4a908597a3ec549420ae9194bc469275cc2790f13e42cb313d2aa48c9d9452528f9720a309652c7d8870c6bb8b917607310e509573246985b09f0732852312617e53d4707f6ac25461d6f33a55c3254f28a9d8949412de13c9d95d28e6c89485dd592c68f92335621c499661853143f89314616c438630bb254af38d2b))))
(br 156
(k 8 26 0x6d86d91953caa86da622ec5088ca7a1f69388c94e24eae8d30a7894ac2334989f64548e92714e9d8739662464986d97a2fc48d3f25e43c2645786d13b3242bc8a93d2964a86395a234505292ba5c41b4890e32a428c718fe1c2998448c91342ac2a4af2e42ec2bc5b43ca28b08af119264448b9152235570459529889786d2e22b44485692a1122e49f0229522248d0b91922ecaa88d1524c4511314ec4cc8c854972a084f9413849312f262384a096625224e48c8c8b39a6b098b0f2324188a71665e8638ab05263966454319330ba2d6564469462549d9651f6156578b2929324988949b65843ecc50519567083f82f99e43c978ab14611c5796118a38453a4609327e2245738c28a7d8a718936c708b32fe4f84bc9b1122545797614653d272852b)
(br 151
(k 9 29 0x23e18c15ea683ecbb5157b28251ca785ed7952c344a71212cc17625c8a8731562049490f4c44a8d32ca365610fb296224188a1166504a914119d47cbd11f2f6b1828abc9292a22f690a3e29c2f5613222655d0bb1462cc1d86717a5746c96326cb5891a3228a2c69093142c2d68f98e19215a4f87d93147c8e8b99769d8bd8514b2a9e7da660b33ed3d27e1a231c5bcb1a465db1234ca78921a28a89351457824a76092b585157555c58cab99322a1d4529314a42e6b2a7e2eaa58c51c2152b888596f28aa38684949212e624aba1712424fca386a8c814a172249b22bca785bd912f4668c52622a4b5aea5c494a821415944c54f2ae33a5d45e94f51455dc11754645d1570a35753d1450d6972988a29b2165624d88c53822cca109552c514699a21b290894a3a2ea1b462aba2de2ba5bc50b122cd3d13f282575191c423ea290b03ea822829e9630da55ca789f1521c4da9b13229485048fb3a3ec578c93626849e94b66433a1645c889504b195729e40885b1618ebe88f9c248c8a8b2a3a29e5148eaea2828c93227a09723eb1915176384b8a8a51c2cc538fb53c8c89493b2d62f45d952568b18a316b10f12e17d632ae2ad0b10b4ec58d310a370c26db30ab5bc5381fc5789b19e55ae61266685ea9624225c919f61b221c638a0a762f4bf9a61023ec6c8c517a31c29c4f15ea788599d2965f4948c70d94f4518a599a4648e93104648118a4f4b89b2a08698972f413d3647915a1b43a89510e6cc47097454364678aeb42a78668a2598246cea8a51c5193d1a624cbb5852b)
(br 166
(k 9 27 0x11d2762745d9b624c479711521610932b44790b2f65acb189b1cea79332aa544a294748449cb313b48c878ab9572bd231214ec5d87dac633c2bd5f31659c3ecb385b51c48ca38e32c659c9b2822667397f13353c4ec4f97b2ce2a50b29619e59859a3224259c648a91a62cd2714f43d3103ed1d15243c59af64653d13b57442c9393b24248c5da7e24649c859333645044853b0e318e4ed311412cc699271634f41d46493b1a23349e86d9334fc5055d13d43c4f58b0c74744ec9e95a149670a098e4ec9085689393e31cd10251e44cd8b12e2766c863a8a26438c2a47b3242ea9094613b6345193d24649ca29712ec4f4c18d94fc254550c73345d0d31554ec8e8c92d658c36cbb06da62574b998b48c358665214cc1b691a7e12a464a304695a2e65d863ac63845c8991921728e8d313b1b628c9193e0c92e4550c72766c9c60721ac3454b1b634c649662187d8b32322fe6d87b26234c4eca0aba2425785c9b21b6bc93d2ad1f)
(k 9 28 0xb394b23a48c518bf4649494721e4ecb993118e1610931525e9332620ae31498a762769185313b13c1fcd9043afe51c9d96f132508e132e13a538668c733cab0ab19e4d90f2ac638508fe51c9d98f1b2554a295d24653c3450f0d13344eca70a11a25d4b895d2ce554a394f2464eca912322c29e24c532e22f44a87f15648c999465bc4cccf42c27a24c6b0bd4cc919552ce5783345b0671922a49d94b0b21f49887f2de2fc67a462f8a285f14e4ccb78af26252cbf8bf27d2b13f17113d5cc91921121514708a30734c41cd9b15e4cc5dd4f2aa29c2fa5660ca587b1a259c4f9412be8f8959231322a44387f0ce1ec4585b28229e878a71232d619cc589194543c95a3e266359470a142c4ad3b08613a4cd3d14f28e27c9193b15e47ca311f27651c87b061890ab1c23353f1cca794558c4ccb190b39cdb1150a353cbf9472f633caf88eae257447866d4f484485510c750462cb0a622aa15e95a463165dd1f09323e42c4ad3b18e36c55ade03fa4633d2b514fb0998648ad3843247d14a5484c92a1525c85491a0ec47c750c78ea5789093a504628579b628c4cc465232763243d84b1464f8568a92fc53c36d1f13b48c9f97f28e2668c98e18e29647d772d623e5189309e17c47d2328e2429d847cc74fc28c4997e2ca2fc8f8930e24844c93a17e11c5594b3641b6469851c20f44845715257851a3219d0769181b2fe36c3594714633a28d3b27c2766c89d96b1f6638629b611a3084fa8e0b6708969588c92939ce3))))))
(br 86
(br 151
(br 84
(k 7 22 0x2f26391927a12626c2585f14e6987093e2749885da9a918919314649e94b0f628c5e86b2ae16655c9e93f25628cd58c942c5b4a10b34cca784946934c4cca688f40c5d4b693917a7d99e13a2f4970911755247d8d12725c82050323a23e9994929a5f48791939c5e4b692117a4e42ed7d1a64cd29)
(br 183
(k 8 25 0x2f4285231c224c0825d96653428a85a921232aca688e0932e66793d1322e4648a722a27c9d0c733438849aae29a1cd1f1c2b995713e33e5599127a4c4a48472a223caf8a712b58c6baa61634ac3d89513e534c181d2b61cc4ac8d2a657c388e125c2eca895708e1c4299a314e62c4f8c70a496655d2b2bc5cc5ecd72aea5891a4e0bd216334bb17249c35c7b14a1c464a8619e2426b90b2ae4fc388cd1a247c939f61c231c85a7611e11e4989714e2946887b2f21c4a68cd21638421e6693e29223c529661562f4c70fb33cd30fb11954ce7)
(k 9 28 0xa48545492ec2eca8a7e1121c87b1ce0924f84cb4a13f204ba9452a28a85da8e2462cc9f8c74e4284384bb0d64ec738fb1a64c4489711741323994a18ea68859231a668842cc74cc266698d152c31c6b99249c276a294f13b53433ca317249c3f82cd4514533c5389f1f61ecd30d30e61025e8bb634092a294b1362645193a29a31c9104ad753264e4c68921ece089127e5c4a88e136aab8a28c74cc64a060c740ca788914e1acb889b0819665e8529423ec52cd71032567082cd030d33eccf14f1461ac7d8d755c4ad3b05c94631ce7055a063849d0951a211e5e93b18e5d8b197324655c4e93b1ce18e99a7e0af0af23c49cbd1a28196b0fb48c9f8274fb0bd48c3f8579365985e97222aa586b0fb4ec33467a6617a2767d9a611e2ccc48b90d64a49c8d329a4f49993b27e6389d8fb24653869a322a64ec509570cd39c578c72d629c43a9e24634d2b0b314625470869aa62bcd70bd31657c5795727c3b10308199e5988195f21649cce98f2ae2f4519f61469591f27664b360d134c538d712e19eb888135c2acd314e19e454d10bb17c9d92243c9085e891224094750911a4388488a32840c26b87f2642f4699750d2264a50a32063ecc907111a244af10327434c9513e19e2ecb3119119344e705c8fe2243b83f93e264529331a22067390f3343ec6b89488f2bc688819464ec334c48b339c1325e9311226983352b42c42c9d1b49309914a4b89328e58434ca326e2ec23d3b2f42f84b1454cc1ecfb0a31269185d94e0d1166739332bc39c3ecbd2e44e8948819ce668688cd0e72cca38950a32bce10fb2069f84ecbb0fb11f40cd11321b49089d21c09e5e891a7e274518524bb2cc669ae09134c668bb13a176708a9a9212d2b0599032f4408a315e2745c93e1263ecc909487f17227cbd27640c708cd42d43)))
(br 146
(br 82
(k 7 18 0x1e9a21a45085913206892b6340d0564744c88b204225211722f2308c59372f4204212f46134c678e11ce284204d10bd5c41a23095e1a2188249c6342488918912cd750216d0871185751391d4584d1175484b894d27a63816c7305b2bc458811760e33447f0cf2e29481d98e102384bf12b43ccd15102ad5126e3f92909231ccd0ea2349ea7e19a5c479)
(k 9 25 0x94844850a525e899276252739311293445d8285a10d24c49089f2e25e44488595647468b4a38c4ec949a6176c684ca9a176708638939461c4708d11764cc18e859a617a3d91f15e10e3853b10b25254842c949664dc1d52b1ae2fc5599e0ab384e30bd50c2cc4d91f2764dc5c4d11c22fc544e30e350c5c9ce1892f433cdea5219e4f494921142344c70d32ac2f4184c72642bd8d0a93342a4e110b1554ad3701299e2ac9491a0d32ac6389b15242c878af474206459c630217aa88d126e59c518390d2384e71756b4ecb32ac738790a12f433cd10cf5f49485fa7e52c2aa5fa5619a7d84c9ae17a2cc7d8cf2fa26c6684c956638292369bd4f433d5131a52ca69220cd42c2ccfb5bc39d4310b29a31e709521722cca697d18e19a709c614942c348e72c64fc9391d1362345497618e0a31272fd0b19a22c6b10b2565d870a422e4aa82acb35bc40d4b0772924f47091f2aa548a4a861763853b0a8b1a534638ab2924689d90338c2eca48cd18e26ca88a89c673ad610b31cb78ea26e4cc2ed3115f4f49f848a9a5548f854a5224e9d8679ce0e63a85490e19e4494313e0e64c93a408a185c8e12565f85598e2642ace719a52c2fc55a663ec39d3f0ab1ce26c458b91a216c639c613e3445e95e17628cd713f33c244244c71ae2ea5c86928627c548d11c2634344cd34d47055a3e2fc2f53715e384a192b13a4a4b793f05d97a4384c881a566681a4ab38c5248193b23e5bc2693f2aa21ca68712f24c43a89d1426384dc7b18e4ad6705eaa22345192915e6342f4d318e688408cd0f638c988af2863449f18d2f25482852911e274a69310875c42ac892924ac8c8d31892e457c1cd51204634a884e8d2488a49c211a6889b94b29a43cab868ab626eb792b1492066b8639f62fd0b33d23))
(br 161
(k 9 26 0x4ba562bc9b9ae1223451924e1268f8499471725f8478b92041ec6910b24e3582fda129c99843d0b23e2e43f8bf48c2164f49c97e4cc9094f23e1fc938a72521cc5788d28c57c579361261ae859f61261ec469271361fc5f96604797656c9124e5d41e92912e1244c86d1722a45090e15215ea393e16351c23c5fa761a4485231672cc3449f34c1212f4932ee17c24cb30ce1a65383d97e1a22f4598bf27c51d330b32bc2cc8d14217e54cb90a715e5d84b8819763350b0bb2424394a2e50b22c4fccd1211cc3493311e13e7197e5340fe4faa617ea385388f21e4a48c9272163d84f9a22d64ec870e347c2765f8d10b61c493953216918a1024d2b48c8194d12b5ac5ad5f0d22565555324e1268f84fa7e6b8265531161ec47891952674859330e659848c819ae29671ae61ae40c40c730d22a65997a1272be4f94f17a42c9d9f617a22a2750309f2e49388f17e11e598a988e34454887276579920930d115e9189d2ec6685d94927a2346909335c38c9d99227e292698a48a49372324ac9e9766892112a40c7d8409ae292ab8a314a08738c5e5233244aca7891a3e4fc23843a6e34c4b96649c3253b54c2ec4e4a7927232a993b51c15e2f64989719229493a4228cb093707b2549e8b328e4fcbf1a124228a6493924e26c2fd191a22bc7d8b327c4849593f19255c4f93b1190d25f8cd42ce11331514dcb7931172334aa88fa9a4e4878a99c619a6cd271a14ec49d471f610b3444f9a14a4e7)
(br 166
(k 9 25 0xa390313940cfb18e2a2998810a8a6649d2115742c698909c643d851371a443c22a620e33ec699314ec266c28c739c48466a3e23a1512444e8816153d0e71532e24fcab9211315d4668e70f61d9a227a1573851f26642c1dc8124234d4910351415e6783d97635c8585d9ce0b66689da1e2da42c9d98e12213e688d72163345c46898e128a993d276334b98cf2f65c4d311f0ba4754910f1494dc4dd2324e39c3b5bc57c2ccaf2ae27c6b89b14648423d0313218f2e6cd9a642c4854910b39d190c5a7e15e718a313d40c38d4921e51c3ec6b8c94c49c857a761568587d8914cc33ce70e34742ecd313f26223e8e899966464bd90f1314e4cd24c38c2667088d12e67840976544388409120c44c8a29a214a698b9075081274c72ea0cf324698890a3344738739761ce5c94909d0e72169898e234490d318e878a48249025c51d0690cf5444a8811264fc4e9572924ec13a638a54f4448b924457c7390b0c74747193b0e75bc42d670d15244b8bb09934c878a799e19e499270e72e46119c4cc8f83da4619e2468191f31c33c9b09d22c48c3848712647cbb0e318e9d89b9192424c44399d30255c52d5b17253ca393b1263350b0c711f2345d91d0b333c2ec93232738a491f34c2bc739320d626c39ce327ca9)
(k 9 25 0x1c22f45989f1c656d490558d32cc638699c6a98a8aaa53c9e8e7166a494712a2325e93d28a2a669955172232638d0a621a6718524b339d3308ca469f8a48d32ce4fc9eabe0ee1a44695515634c5e89ba8a634578e727a5d89e8d31c227c98a1e1511562ec4d8a94dd291532465c4cb95117162455d3f12324c988d33ec38c2cd511462ec56c50952166499550e35242ac910fb53ca58a8a8e336464538612f49e864a6239c69a2a15e4ccce8951f62325e93d49c234718d32a249c708c917a9d86b85298931c6794f12739c48cbf0a924cb585da7e2469d9450aa9f617e93a6626ea48919a61ae33ca29491a6708e31314f453c9e855aa23845d96127634c664a9a4e4fca4a3a13e28e7391d1925ac678ab05c8ce27c548ad99e2fc5ccab48c2a46253d54c2ecaf94b28e2fc930a90a52453f4650303345f9c29190f1924c43889b11a0e454d151a62e24c4a908d0ea30854c9313e4484548c98e678308a9a2a2244f9331425583aa4e0ea455a10d321e9e8648bd4a52b)))))
(br 81
(br 146
(br 109
(k 9 28 0xc54ac9189d13940c939332862c2528539c20fb25629d614ec5fcbb12b43c2244d0972a443c51d2b1f629c528a92ee49c5fd436646643b9a20b927c6895e13a2e4b311d11e2cc2a4572162165d89b1613144ac8d1121ec689420aa2ec598c739c26453d3b34c314a188f2f41cc13ea1b3263c918d729e57c9da3e0b326234444ac2314558d711e2f4819331526784645ad870af51c4ba5613a6b8fb2be5ec53c8594758ca894d0bd49c2ca959194e4525711562be256a3a4616653d311ce13949c5ad3d40c2bc878c538c40c9395f2ae284918af17a1ec69a8617a53c2e54321e8fb1604ba665ecab9272baa786717628e6b89f2245293d13225c5499b24e51c508698fe33c8e8ab95e624166408d75dc2e5390a10811dcab05ea169084093e958a79ce0ea3144c4d717a8184ad4f17640d3b04d97242c93881952314708b31a62f4fb1311762ccd10b30af4ac3853b1522ec58d0f14e1ec739c6be85984b0ea4ec8795f28e1ec4f8e72a22ac6b9312e247c5788e8a95ec2a4ae90b2ed29)
(br 129
(k 9 31 0x678558c50ee14c2f88f31ca189b14e1734dcb097e364639f6b08da23458479102122b289c95e3649398137a54490895aba5d431d1d14217e678548912ecbd06319e0ee5d8870cf27c9d0bf1712f49b9a20bb2566791d2724cc638a693e2845491f2864dc33c8711a48cb30cf15e5ccad94f23e57c7d8d10aa29c2f81b4c389596627caf95733c5d828b1a18a2a92208d2cc6c8bb274a1855a6e26d8b0391392f42ad2b13e5c8358a193918c3c8b326431423c711227195509d0ab544c385c4bd1b229d5704b49c544610c7474388752ea574c081b51d2649085d1126342cccf0892ec988a10b308d2fd5517d18e33d39027cd925e2645e9024749c97226e554719a27389b8c697e574438d918a48c5492f15633c574c717a26457863a3a25631c6795d2be1ec7392f1335c4a19312a2ba8688e32e41f4448408910a498885aa222ca68cf27c2a25f8af1662f4678c7175264489992fa4ec988b94e418e6c8c52e233c488af1d418aae8ae98e2443158d19e4743e8bd1525d8958b304497e4f8cf0c518e1845595d0fa26c90afa1ce71867abe1223a8489762e4578409324e94a13a284d7)
(br 149
(k 8 23 0xab31cc70ee2bc3f85f294949430c50a52bc879c625c9389b0912a4314b914e0b631cbb09f20453c1f4548991169d88598e2e44ed57252234579431b25f8638a70a52fc5488d1766884bce12cc5840ab2fd6113e628639f64a4ae85f902156c094310b2cc2fcd109f21e5d8a18d11fc27c638b91529085595e5e821e63a162cc2ac6710f1763b94f15e29c4b87f0c6508314ab12e29c18c909724a431cbb0ab21c699431666b8408c70c7284a789d0a124e598ab9b217c6b89c8c72bc42c59a521b2285470d934c2bcab0d72fccf)
(k 9 34 0x5f8ce5285493e544468991421232fc17e85a8e5e8752e6ae82355d0fe8f85e98a18aa78ae94e15d31c9e853a76544a79c217a9985f85eae273858d5d17239d430610e20c25c48f9a2698a381dd4731cab09f09f14e2fc8797f1ce53cc74e42ba56cc723e7183995e13e19e5e8ae9ce26c134911165ac3a91d2725987389d85c9c6688cf18a2ac3a92e1571b2a387f1424cc7393b156164574e325e29c8f8af0562cc4f87523abd86c9ae1ce47c31c9f1c235cfb07388597a5349c9732ca56c6b9430c718a2f53b13738c2f4fb5742f4738e31664ed1f31a474bb0a71324e8b08e123e35c4b8c519e39c5d823d611422242f4991ce22c7d1395c431450b620911b26384899e1612f43a8d71b42a88b2042cc4ecc711a5c48f933262156708d7176224bf07dac22ec9d0245612f42f4bf2625c8858fb27651c708ab0562ec5c88927c27243d611ce2744094f26642caf91f27ac2847c42d3329e574c75642845c88913b246b093123e6887d8cf1561f65e89113e4e44cca792f13e13eae97b2cc1d42ad3325c48c9d89b2165d8639aebe83225e8a72f24f4c713e17a5f8b310f53c4f51f1121025c9521a22f54302f55b29e638d312e47c23cab1723ec1f6999ce0bd13e53d632a22cc4b85c89f4cc97a161ce2ac550c735c58cbb09f15642d5d0bb26651c42d5d2742654362c2746c8c523e31c9d8ab38d490bb28e1367d8b097d2aa698e10ea4e46ba4e1762cc468611a617e408c70328ee5481f47b062a6e62cb08b91f65d8638ca634458552ae34ca516118e2e4d10da24e1565d93a276578a106398a2ec204b90b938c34d591562ea4686d13a312508ea1a93645097a26e34ccf0bd28638d0f0a135d21))))
(br 151
(k 9 29 0xa10a11526284845f3165cc959430fb49c258870fb14ece89b11e50503050ac2688ce84b142c4850ca08b9312819660fa23c284478e61a2438a513b20643c4792b2444dc465712a4bd1612562ba5e89d8a897a9c8548be1c24e85ea1e485490d10fb1746493924c232c4a3e2063848f893156294a4a9a1b23141ccbd1490fc26ca71c24ec42c4dd232ec364a49662925789ca6619242d3114122a23c8598b2fe5249891d40c2769b93d23266d4f0bd1c20ee2b870966294a78af04b11c53a5613148c9999314218a8193b47c23e9d9af1a243caf99b2724cc3444cd1923c9f09d8ee24414a959c24cc4690b13e4a43194f2ac0bd42d372064cc29c6748723c5989187128442c3da620ae0fd2b0959425594f09d9768f84793e5482852b0fa5e42ad492c243c9889f11e46440d4f24cc70b30fb17c478ab12a2344c89f0ab314b2847a92040a2a598479f627c93847a42256a98a7a3e11e9d8ab07f1ac8797a2ba53c548bd31c17a43936384539a648d236240fd5b2a61ac8784d25223cc712e49c4d8524358fa66cbb19b12a6c87b15124c1265599268c21ca70bb3ec31c958a208f2acb928611f324b30959661f4638c51264f8938c534cd705750b2f4b2891976484ab9b11525e4628891560fa50891a622f65793d206206a78a79a60ce6b893057aa65244b97b28e292ae8528be56c2f56304b9423384d952166a78a393940c2a4cd963484484d90c51426b8558d717a2a48186755c34c934ac2cc3d89b4cccf02a5152a69e97b2a229c938a897a484989292c6464ad9432760772ec4997147c1765e91d12247c5793b0ea24c9c9f61223ecd11431fc29e8199e43ce7)
(br 161
(br 109
(k 9 32 0x27a67c8c99b28e5fca7957272a989ca06246c393b1ce58c8f12e42c4ed2126623e938548b31ce48d310bd4ac7d89b09f57c2cc9d0a99922844d8d12bc2cc629ae13e47caf85f33a39cb19892725d84f93b2724ac2f9612be6983f94f2ba58cab9272661990cc6987547c53d9b1032561c4438752bc40c8f88e0aec382b9f60ae9185795331647c2f8a993269c451411475d4989490f248c4e94d2ba2a45da420af5948a8bb0fb29e81ac22824e454d212c64c49986b9411fc5e89b12329d5f1190f224e7d89929a4cc1d9532ae4ac3148f1662828f92315e3449f15f15727d0b09089f64c7d91f0fe4f4e70fb20649c8f9874ec2bc8f94f0fa24e9890326626c8583a8bb484739425c89384f8c93446989917a5444b854a563125d89593b584ab895a2a2fe9c864abe1ce2a48f9395c52912122a4a4688bb0bb0bb16d1f2560ce9d88f92623e4ac53d032e44a4469413ec3ec9994e13367cbf93e12e5982e454a3e4cca79ce2bce3)
(k 9 32 0x1272328188b0ae584948d321e206624a6a4234447d231321c62446892623e438439b217e23217e8187f38c34c8f0bf56c4d8719f62a6918b09765c8818d926e31821cd32cc2ec554ab8d94842fd5d42c1474ac2fd3742c9387b1f62cc0e6204bf2ca5dc7d89b0bf42c5ca462be22c9308b2a294885a9e20617e859872524e4ad8532be3ec9ea762fe4389595129c23c4e57f54c26e5d8990bf2cd1f12b08b42c7f1421764ad0f15325217e5c92313621e4386b1f61ec27cb334cbd048a4638c5989c93e578d709ea164892124e43c8124654c2f8488e21e43a890a3e0712e493075294274408f62e29482f8fe126b982f4bb1cc23c5c90e2464a5570972844acd905c97e53840c989212e422c7d8a13144a89190f26e40cb30f6126539ae11627c598bd22a28443881a8e344af05fa560bb66c4c85321e29c8592909f48d3727a18aa991f10e2bca68fb4ec4842652b09f54c479731a2114c196b0ae18715cb988b336a78fb1310bf4853712151c2e48f8bf4644dc21d475fc24d0f11f2cc999c66485f8a12e2254b295723217e498d71162bc584afa061764385da7a4cc7d8bf94f14e2fc9d8af0bf4545090f266718b996613b206b088f26e858499a67085f85f93e1528f95f29e28490890a764f4485310e34e44e5531214a438c90a8e216538818bf272578a08b91664eca9a4e14a51c3f8af1d438cfb121142524bb12143ce7))
(k 9 28 0x2cc11954d5b14229c5f94712626d3302ed1938c5e98919e63871a622acaf81ce8c9c635c464b1931282544719892ae564b598b53cb095536c54c5d54934c625290c73ec4dc7395f19e2ac5e8fb1b6ae836cd7051172578a932e56c524a11a624c5e8cf2522cc1dc5e8a499e2ea578af8cf1423ecc907f19e2244d87d15e62870aaa0fe2bc8e97208963d9b15335d370184514dc9887715e17c6b9292fc17e8c8bd5dc87a462a6284314648bd13e2fca0a6e35c26ccf07136c499551ce26e9493d0e738c988d30fb53d151370bd1b6a994f26639c5599d1a64f47da4e1f6574c294f14f4a47191d24e2ec878bd4ec31c2a55b047a325d8b32b24745389311d1764c4ad9152fc678a99b635c36c639f65acdb26e2ac98857a8e55c448a70fe1f64f9970c518e6b8bd2322fc2fcaf89f2ec1926baa609f57c3ecdb26629d8b2d62e6bb8b31370bb324638e11421fc6bab616667a4617a0ac97e9b9ce53456c5ca461ceb5873a9e5dc325310fb5f42e54701dc648a74dcc7976a985d8bf35c2ac9995327a6784f8d72b22bcb58539922f45d8cf36d2713719209f15e31c47a6616cad8fb32e26c73afe2665f8bb29e454e30c72be53c2bd1d11a54cad8e717649c5e8bf4ed030a99592bc6787f2c634a2bccba460cf246cbaae1c25f9871571c2bf9ad0af161385651231a513b65c9f02ab022942488d2662cc5e9592ae6d8398c62bc368a992633d0f10f1c22fc558cf1155dcbf8bd0c72a62e49d8ab284284af624624cb8b922a6982f47098f2c2b293726c4545acab1a618cae95514a1c238cdb13b6244d8c7926a784f9230b92bc2bccf17a24c244bf2d6292a78db46413d2a446850b22c4a522d618a5e8932b23129da820af2e4b98fb1a64dc5d8578ab33c2f49f0ab2fc2f4650ac9568199d0af0ab2fd3b49d2b))))
(br 76
(br 151
(k 9 37 0x5986122a684bf9472b61665391929a5249298e8589d26640c2cd4124e2343f8a09522169d84e8bd10b294b910316c2f46b1235442cc4084b25c1b23893e0f625cfb0bd1912a49d93329240caf0a106327e2cca493b206294a7a1625c524a91121ae3e8508fe1421f4598d92de24ca70d61b28f85984e9ae47cb5a323ec9384b97227ea888f2ac504599030952849990f0fe1ac3c8bd1f65444889731420612b206498bd2844798e204358510c729c2f4b9039a161428198a29e99855857a82599430409ae2e4910859b2a885e9f60e23c8a08a52a49b018c9f9ae14240c2787915e5987f13623c206599521423e80ea1e0a52ad1f16327cc709f4cc3588fa760ab14a6384f9361564a8a121e1fc3c8913147d94312e7085284ac0f09f1f43f8711261aea083e9362de6288f95223cab17220635c5295e50ca88fb33429c24e19c87923091644d922a598294b340c26c439971ae1ac479530d91223998a1664b8628fe24c11f40c8126643c184c72e4524b78872665eca985b252184b293b21e2543f8935442164889188f25231423ca52cc1444f11224c2e46108f47c2450f0fe11e638b095116121c9b2f418e2cd610ea1f4488531ae26c0c4710825248a90308123c7902e9ae23cae9490e21ae0a84b18a29c5988127c1ae43c810fa3685989b16f1665254124a51c8e90f14e27ca914509f47ca9961384669a60c72325991f26e50ca393b0bd3ec4988199a43ce7)
(br 156
(k 9 25 0x59870a4650c2ad030b6544b08930a90ab13d1f649c87855a566d93b2063681524795e1d4ce84126e488a50a92fc9f8952ba648a49722067382a48aa82524878a0a8e1c291854b2254c6d88913658450951172718156648af27c938fb14a4cc2bc1283922a224538538ea2349495d1722942c9b60db38ce70a4a565f86da1e022454a933429c1423f85b0e6559370a73ec3c83b9522448190f06d99a2449b16613b38c6497e35c4a98a1b60db27a478732920fa5981d0db24eba94112a0da4dc652561b6b282328191e8a88910f1842c249c612322cc9e895a2a5c8a0a52578a12f4a28918fb1ce4fd1d14251ca996b2de558af9b624c5986d9c62069e86052529239cd694d2a66142cd1d2ca142d0a661235845115d322388628b343c48c39cfb45436d8905e98a4f4a9115079284488b0aa63024689d8a943c499914ac40d410db2ca50438d150c5282c0871a6e2ca648819ce246da8504c52ac504718db6441b6a0a660d718a30b421ce598ada7a8c81b671b4622c4649b0a94745f80e96662c38c9f12600636cab31218948d1518926eb58495234fc246469535bc29292a1e1b618aa996513e2fc4fcd71362cc24cb79235aca09034ac4ac9188f22a59d3b3844acb08499429498e09da822829598e6c4ae98d28a1e45394909d9522ac910a543c48ca496610329448aa21521ecbf14127c1fc07a5c92214aa09510db23c2444793e1e421ca91410645444508f13e15cb32f41c4cd1231264544f8690b65848c8a73626343f8ab0b32fc66945384d3)
(br 112
(k 7 22 0x5589197e4ccbe92b28e08a4f97e19a6d92312226c4acaf12b16c4394d38c538a694a17e85854a6e17e4acb312b04f97e719a618a508669ce09b2769585fa162cc7390f11d1c642d230671c643cdb0718650949f0b329227c738af04f284308ea26643c6d899a7a4acae9a10fe1d44f83134cc704f4b3284d7)
(k 9 29 0x1492ae25c50a1639caf93b1f618127a6396f16f3eca18e712ea385248117e8e8738a129c1ce5093e17e2f4d913a2bc15c408d935c20418e5e8bf42c9d9030ea27c4e8970bd3ec578639ae3d82e4e738c2162fc6b88d1b21a43984b136c082cc508a96049f0822e4c492712e2bcab1032466343d8970f250c858253144882fd03256524878bd2be62cbe84cc524ab48cb783d8ab1c655d3b29e4f41ec3921e13b244a531c1b5290399426b8ac9ce60423c62abac882f4204b923240cc71ae1b4c68890ea25c2566389729c284ab18a50c31c4fb220b67184393a2cc31caf36c01e9562fc8113a13a528e31b60c4128790c2c089718a2b257831559244605750612e4710b3152a685585c8204c72ac30a4f95e3644494227431c6d98a2fc5485094a38ca699a05dd0b2aca396b1032fc4598e4ecaf9270558e607d2ac188fb48cc507d956489830c514221c7d9655cc31c529190f621c4f94b18a5989709f2bc2fc6b97206ba6e8594f27e27a8198923249c31d5f08b5cc9d835c4598e244ab93f24e5f88195e1f64b8919665e812cab0c5474478628b922c50827d2324e60cd721e668668c518e40c9d9c61722ae5788f11616c5289d1561dc8c9832e638c3d93d0d2564939030ce4ec0c2558a7142628b31232764fc9597a17a4b9b6b08ba89104d8c24ec7d8890fa1641894a2ac52c8f14e2cc57ca913e1b23889d848a5627d030958c227c819b617a31c8192b17e1145988d13e605a10ab1722946da4e47c8785ad492ce9994334c2442fcb30d9314878629421b4574a50b3614364948ab10e1cc3c87f1f62844b90f1b6738368451b21b66b95e0a742c4dd2323a26e4f89b9ce4a4252579b615d5bcd32f551))))
(br 151
(k 9 28 0x1371725fca95ac5499b2c6598b1942294a98599b213e81881a9e20652c4f90b4cc2cca9b1a0cd133232639669c858d0b10b4dc6692951c10b26cb2a4a4f4989532e68788197321e42c930c72e63144b89d2ca4c4ab8a10d653cc909f35c2844f4c912e40ca88951661262cc9f13a2949c8909c2192669273ec35c40d0b29c1662464cc819774e42e54713f324465271361529089f0911669b8d733c4a84b97a558818c947c51cb592313aa18a48fb12640caf0d904b922364468952ccae85d1421f6a387513a24c538689472bc40c9291f14e50cb910358c6689291f31c4c52115343ce71031f69d82454316d2a23669c9271f62344d95e5142bc970d116c24226cfb62c4ed0f16516562c8194d2464ecb1a1612642c919032ac54ca192335c6687d99e05767467965142245a119d31c139464a886b943574a293124a47d2309297a12442cd707a504c791f2e251cfb1432468789714d4ec4e46791f40c48c6b8cd2065589087d28a43c9352466c3248ca461f43a8a109247c6389727615c224e10bd23450ca3a060e143c4e51927c13e638b912225892956629761664893d28a4a4ae921136528a92ca20663923292122558cd1720973646693d1a24c43150351c1a491a72103294930859b28786c89310351cfb0ad99e5d8558c74ec6b83489ea067082456131a31c1895d0913ec2ec548514842424f9b20a6598a517224a6889322a514295411214a42a2488bb25250c9d93320435c5d8912929e86dc5d14a35c36b121252cc4f8d743c6349ea725e854c9e8b92525142d86b294244ab1c224ca485747cd3)
(br 109
(k 7 21 0x1724c48f97104699a564a1156544408e10e31725487518d34c2a4971a20fe59850cd72bc55c3397a2ec3149f8cf17a34cbe94f2c258c50d0327651c6ba4227e5dcb9862a7651c8c96b20658c698699f62068586ba9e39cc706398a4e4c70a20e4b39632aa2a4b91c61a65588112e3342ad290e72cca88a88ab22451cd11392f457a6614a2e44c58917a2a2688a39a6172859210bd2041a4a111f2ae3446996318a708578bb35d0f)
(br 82
(k 7 19 0x2f4d12422ea6388597247cd32e619e2866c96628e26c2b9ce2168c8ab95621eb887d8b317a9189195e2762fc5785f9ce7182b8c717e9f85792315634c5e8cd13e33c5c8698b39228596318e818b885f8d327618e3da062344ed2112343c172909711422bc67a8e216bb8ab0ab38c2cc38d034fcc50611522cc6988189f2763a87b0c72444e8699f61a6878af1235dc1b227cb589d2cce70d138c27c9d8cf4fc43cb890333455840cc74e533)
(br 64
(k 8 28 0x5317642c908972ac4d8570f610c3a8870c63ec538d113f31c42cb30a92450b33651c2285f0fa21c338751361a43449f1721762e5770971649485d91229e4685c942678818bb246668a4a86286878638559726b82a49189e98e27c3a84d3844b89b26616c5995123240c538d9097344e305997225c468ab142738948819760bb2a46790317eae8b196607a5c88593b29c508590d92ac29c488a920631c5d8ce14e284558572066b82446c8b342c818895d4bd)
(k 9 35 0x136488890aa1943f8e31f64c42b8a70f62ec468cd0bd2a45c83faba2bc164509562062bc71252122114cda7e11a3085d9a22162a419c8d1443445c8ea166bb868b1215628409a62922184690890cd234508fb15242c34ccf1162ace10750891949d0bb0cf0d22421b487252548549772241dc750548ee4685487b40c33ccd05499e18c9723e19e6c85d8671220d32445d97a35c3a8d919a5585f92918a584318c70d32465e9550ea3446ca762422425e972122384a70971c6334e71632864ec9193118a554668bf17635c718a7274390ab17e18e47c629c628e6888faee15e31cfb0e329c27640c718ab2eeac93f21e5d8b9068a8e384b1a162064e8d705592258c719390ea2ec628a913a59839ca3ab23ec7089ba16166938751162ac5f93f1ae2e45d99e2ec6392235cde8fb1c62cc2f4b90b229c2485e9526349f95d08a154328cd156156389891034c4a88750911e4a188d1a23124eccd90b156708949371364cc3a93a91840c912162ac3c8492ba0c45dc5108a0bd244a90ca18434a6393b2ae5d45987f15640c9998d0aa468818e22161765e8ab484384751ae364484b910f18e364e70af0859527087534418a5590b0174cc738d91ae51ccf10f0b32a45c99a17651ca193b24638c318a9075244244872756b12c2066342c85b2ae5587510e59c698458690ea9084892e29c384af1b235c2accd14211a2fcd11ce14e2ec6288b1f634c8193315e63850885a922066285faae34c94842c77142638e71b267857826c9f10e18e6986995613e9f84f9a24886394243c33ca909f1422a5210b8922284d7054a7a224949471a5484b295121e48c699d515e124bb2f45d))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001000804000000000000000000000000001, 0x4105d5448000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000003000204800000000000000000000000001, 0x1d5c48000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000081008004000000000000000000000000001, 0x1d5e48000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000001408004000000000000000000000000001, 0x801d5e48000000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, false), (142, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, true), (133, true), (107, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, false), (123, true), (139, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, false), (123, true), (139, false), (130, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2.result
