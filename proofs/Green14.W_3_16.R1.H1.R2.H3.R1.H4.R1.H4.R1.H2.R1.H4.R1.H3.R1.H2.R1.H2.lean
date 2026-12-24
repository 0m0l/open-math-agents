import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000004011000804000000000000000000000000001, 0x405d5448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000004000000011000804000000000000000000000000001, 0x40405d5448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000401000804000000000000000000000000001, 0x10dd5548000080000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001020004000000000000000000000000001, 0x1dde48000000000000000000000000000) :=
  ⟨(br 113
(br 112
(k 9 36 0x9085105392230c47cab18a156a687b13e26c1824892e15e25c29c752e20e4aa89097656a926d45255119e0ad104c92520440943a8534251a4c110f1b49491a0d41e87b2ba3241b49f1361825383692e0da1c86492115410e3495a1140c6488babc8ac857a7a1349489f14e1a44904909583495a15662867136469820441d43925243d9116e11a02491e2ac9587b0da22c358911362cc8d3045385595a08d1543b97e27c2e8b719e5184f45d99929ebe9812ea5c4519552ba1143286088715e124288ea2aa5752d0c95349495116e5646d8cf0bb0d2304c5164244348c894d2f24a4c11f414628ea591325604a5783a8e749c878a48da608a4986544244ad19e324990879072bc64ac2292574aa95721e42c3b8e720e29c4d88719e2dc4c94b0b32b4610be99501e8ea0eaba87d5e45543913d5345243ab3229a398bcb6a2f25d49eab2292b885e47526e4ec3d8c30ca2344c8ab15a1b4a6a4e10f5e52925a6095119e584810878f63c85f8a315e2e22ecc52940db23455976144408490da6882688116612e64851d0b294294a725614e9d828c911b4294cf0a730c30c7395e2564f51312b2dc2fc1eca728e41c518af16e3c8564c1149574990810991644b90f1221025c49595d0b25289e99227a2fc6117948496b6a14a15e9e8c33445ac3d851a164b4678cc94a0f69098a12216e5283d98a5d868852aba9498e28e4b4a193b0c128e8591f21e1ecc0864ade1cc3087912e27647c8395328e528c723a1822fc8e8a52cc2acaf0ab2ec3244893e14a5b860a560bb3043685d17e1e44f98614e688b791f0e6286879571464ac688612262ec4b8c916616643cbf16e2768395a2763245f8a48c231cd4961264eb)
(br 57
(k 9 29 0xcda5650c2e25453729e624c592d262534a18bbb365cc278a72dcc182ee30d2b4a4a6a9615e8988fa3a18e3d84acd933658c328a70f6534488bb0ad132619131a64f82ee2ed2b18e9493126e1ec8e94d3245dd070d908f3ac698ad1462ec4b8a720e31cc3895ade5cc8f9631574dc50d1d29e1ed0f19e40d1f14e5e4359310fa23ca788312e52c4e9550992944589e9d618e878879661a24f8a58c124264851a3a129304c512b36c52c648c115a44c5191d244564648c12425346890f122474d919e40d0b068ae21551d4c1171324618bf0c152c2dd6f14f44c42c9f10615550c4fa3e1368391d0a198e52d0f10714b43c8995e23e6d8878c92ece706296e2cc42ca70992bc2dcbb0d127c3150706198eb9836441ab252885a2619d42c89a9616e5f8db0b70c12645f8671b22745991d14a2b43287b13e3ac5389125c818639131d61662fd0326e0fa95889aaa5cc42c62a9636c44cbb14b41c25c4f4c7344226b893d244c91a62ae42c8391333d3b)
(br 79
(k 8 33 0x9913a264eb1361a4439133325c49088b0be9d64e8ab2ea648a705f49d52cac9130aa12832a1e93a6186d0ad2342961592213a328750958c3122758812262dc4594a1663647f0569d644cd104c89d1a2a595e2162dc4b98a15e14a6c94615e0f43f91309925ce70ca8eb2fc3acab1222342b4a30e71943a86494a29c39d7714b54c5e5070d931457a060c93145798714e43c3f8e71211e43a8673225641ecbf1293646194911323c408649a21a2519762966785990334c324b19510da55c5194b102264db)
(br 167
(k 8 29 0x2dc5f90f1b63140b71d4b791a18a4c89b13a43c43cb310b1072dd2914e0ea314ab06896ebb887a7a6083ad5520662c9394317e296958c516643cd90b722640c9d9271ec184ae99317358c9688b21e49d47062ade16e85a3a4d92b0d20fc458af18e1fc558a70921b6298a30ce1823d8b317e1848e85d0e2364528792ec2645998b14652c608bf12b50cad04c98e6786394b28618caa87911a1a4a99471d62bc6c8bb18244c9107d09d1064389713631c304b323a0b36446089b2b45586394a132408d48521321a82b4c114e42c3c8ab0fa294590c1252274559761a930463922524252608639b29884b50f36c304579a22dc52ca3a0e28e5551310333ce70485a9122aa8bf0e226c55848455bb2294438bf13224450cc11f49e96104ec87ba63884ca864dc2c9a123a5d49096125a49cb305398e6888585f93a9881a521216c584889d3146785d8a736cc9)
(br 46
(k 8 27 0x4ecc75bc4895a18e819270912ecba8490c9143344a52b215a32461932292a586394634c4f4689570c24a4639711a64ecaf1912fc0c6569020a73244c94b2b22fc408912626c8559292342647d1712926294d2ec9b85d99219cab8750ee5d43e86194a39c61cc720611331d0b09d98e49c3e8a721c31c5d92e122408878e726430c5d89b11a61cba9570921f48193b15625c5295e122ac84c8b894a5f8c51a61022942b5851a2484d90d325a67b4e18e22c1248713b3ac3e86d0f226c136739461ce5d85d8c730c6987394d1a2578619020ab176618d90da26c698af10e324915ec2ecdb)
(k 9 28 0x598c517e0c723a6c8ad17e304a58609d65bc60cbb1362bc2fc608d14ac31c5fa265b96b0c554c4892724e44c838110e226c4090e23c3c8899324c43b86b08f2945b84881298257844cc12ec43cb314b10e5d43b92131a4f4d106b24e5f85798a619030c115549c4387b07522c8597f2e22cc3050313631c264a50f208b13c4188f0be26c338610d22649e87916e3126395a4742b4a198623e29aaaa2628615aa397e0af30c2b459a8642d0f0591435246c88598e40c31cc30a34dc66c638da1f489922182286908912ece71130c149c85849cc147c55d7f0bb2aa6297116366413257a1e2c63291d36c3ac4f4c72ea1166c99911326c1e54b067176608459561822ed2105b9132ec534c727a2428784394a3ac8194b0b590e5584597e4e89d94b2444f45d9a20ab274db3240ad3044691e11a6891d0ae1f4628512520f4344a50ad22c0f22ccc30f62b49b0c318e8586195d2441026094614b1922b4698bf574368791026143d94926430c62a4e40c32444d4d0c93445f8579821823e9291020da14a2c92713d5249907517630cbe9227385b857a1e16e518bf0a32ecdb2aa60c958bf20e20c20cb70f60991d4e714e26c878251860e4524c53048e8908a323a2dcad14a1c43c8469a23060b75749918a2fc909b21a26152964431c5d8b72562b28785fa062f29083aaea1928586498a11ac885d9b61ce4c84c8e72862b45295d25c2dc488c90f5710c4264cf))))))
(br 148
(br 174
(br 57
(k 9 29 0x60ca9ac2392b989931620c7395f20e64caa96f21e0c304f324688bf1464acbb9d6a58a99f62c23028792f20e57ca7a7a1428f88589dac252c5face10b104c109d1762648f87917e1f4608cf36c4f4a59a62c2a88b0a9a0daac89d92f17319c958870bfae64ad3d0bb28c738b394f2a655d070fe23e53d0f10b0ce13a618bf0fe2cd4b06096e1465e8759921fc738bf10b31c958274459d631cc313447c979313ec30ca59a618352c7390717625e9e92b26c21ea5a9a29ea8af62c23029e85b9b657c738cf14e186b38bf12e52c6098323e9f89e89e93f0bb36d850c74bc618d32ae33c2847d9460cf6b5310d12fca68e98d3146a586d89f1922b49b0aca5ea895629609e18e3ad7f256978a59060c352c9f17f59c304a7ae21426b95515a14e2a68592b08d30c2b48b0d960cb394b1a62747913d2b2634bf95129a5546b94b30253c870d113f13a508b71a62ecdb12b2fc430fb1674ec5fd4f12b66c25663ade256698a7b3227a75895a960c14ec6daaa62c5fc5fa6213b31c5dae229ea88d711f53513)
(k 9 28 0x6489da8e59c6d9312261fc7d86c851861a5e0d9731f62cc3251f226a58a3ade2b447cd30528d316647ceb43c1869d89d2fe6148389b21e6385b97735a2b45f92f0ea2343e8bd3263ec559731a628c85a5628e2760d8979130d62cc518f642c5f8db2622ac7397612b14b4bcd923e5cc7d9131b62cc6185f97625e5689d54444c18a9a12f3ac4bca5a565bc2ccc1a7639c2fcd911639c679592cc5d8d708343c6d8648cf2b2508599563442ccc110e21e5185eb165bc9595342c54d3f2e61d68383ad9d18e33cab8ad0b7554a58e729a51cb3a26a783f84b93a17e11a648d717a30435ca10ca75856a3e1465283282b15a284d10a5982284528ad0e21e43acd11d41ae664aba1651c52d2b20e47c568fb14a22cd90899d6b78a987f05664c3a8a117a364858b343c28ccf01e99e23c468a517e1e46b82b0ab364d314e13b44c598e728e5bc618d31134c48794d2ec9f11317f01b15a9d8bcab25840c50f1a21d6c49810bd21e2dc739b21a62ed130b394a7d85998153d7b25635d3d0bb25e51c2ec5fa5655c31ca705baf69d93f21e52c2ec2a8469920d14f4ac8492945b83107a758690a78f641c2886917e184478591f443c6d0c733c4bcad069304e1))
(br 165
(k 9 26 0x3043e9550ea5e8bf15651c618c90e21e42f4a316603442c5509f29c1926091a1823443ad0f11650b4a07a43c8995e2945ccaa89f0eb344598a514207a578d91328f8ad057b4a36cde89714230dd50d9314694cf061a5619c256bd94d3444b9911ce1421b6688d943c18628ca68d93445b9511324f85f96617eea86189f2bc3ac0acd11ce0f4b987596e25ca78d9164364c50d133c186344591025682bc409860e2204349d51ce29cdb132294304b716653c62aaa0b22943454d0ea4c4458452f25846c8bf1825443c9553242aa3d8ad0b21d65b89932222c518b319e3093a1d6554959a6256182344db0a730c51cd30c31c44f43d0732dc29c8b0c10e22d2468750c32a651d990a64f4c50bd25c332ac85127a264989612a2554ea8399a2114468190c225c9d14326e4bcac9470ba0e68f89f2a2738879592fa27d0b07b0fe304e10409861826889928e1864f8ab1c22c24ac5797a2dc274630fa2c2c08ce95513aa88c7861a5654cb597966454c970a734ceb16933c6d)
(br 183
(k 8 29 0x5d84919e314619ad21e35c839764dca38e121e2dc4c8a71574f467b1a186698a995727a63831a528af344bf169169344c104697eaa80698519e1d44c83d0c429c5d8a197e284898cf18e5a48119910b43d5915717e1026095f2c2b881285d9923c8614ad0ea1f41d4990f231a5290f0d11322b43c8bf2dc294408b2132649ad04a314d909d97629c35cc916e33c50cd32ce5ec70868a1e36443c870c915a3c8aa2b23649baa21869f8898ad05595e30c14e4c9d633c590af1a444c710c720433244c59012114a10c5192564638453644c4c11690d65d85284c88a30cbf05a5132162fc4799227a738738bb15e194cf96732244cc319e68830ceb16e0c544c6195e2ec2bd6721e4f85f8810e21645093d1b23c93a226102ac97a1822a28f8aba1643c7589b10b1e45b82e87929c30cd313d33c29c29ceb21617a89897143384678c51a64388586913e2dc608cf2ce186578792746d)
(br 93
(k 8 26 0x2843d0aa36481192314049284518f630c558b713e234ad1921ec4d95f0e620cc188b0ad1c46d9591b22a84698230a3e87900922a8ba50868b7a2fc3c8c111a6346c902314164a55a426e25e1ead25e89b8d2ab236d0f0a18bf0552b46087d32236cac8bd2a2b483d18a1a4a38751132d252881302b8835829e648cf5a51316927c60d0f14a1a45f8688a316e39cdb1511e4608664a113e3048787514a409812749e8408d13321b6c181297a17a25eb08a53ac6f4390d129c4bc9d0f268c9b8bf23e4ec4ed071472be958b088397a614a79b535a51cc097932a5f49e94d34613a3c85a5a53524dc8f8fb256604bc947664294bf5cc0f2a9895abe5442e94f5c53f)
(br 78
(k 8 21 0xa79b62fcc08c916e33ca18e6184bd86895e0d12bcc309742c20425cd14fc185510688c316e3145f8cf34a399463026386898105faae4b8ab2a63ec9f89dae651c30d0f16e758b88db8c70d13ad5734a132a884f86120425c7907328c508d916451c6054d6643ac6399918a33c578678973446d06899918a2946c9920d1324cc8870c925c67b261a25683d95731c4dc4ba1e5ecc08628c118e1141d0688bf3ac608a318e534aa97b21e604988ad012184810c92569f8879b71b569)
(k 9 26 0xb2628fb2be5846041d430cc729c3846398a3684b99e18e3c868b1a12e0ba368a18e6698a88a89425e44696b2e214e528251924fceb0758c322636d9327e6141297129a1fcc100b2628e61e8628c11d634ca387915a204688991b57b0584aab262a6758958975644dd4d2e2545570c998eea87f03698ec08aba1e85854431c878da53868a165ec9f8509d63242844c8bf0f442d8107f03a60864d0b0946642fa2f5933021f46d32a324b898a0c51b4c699eb48604a50ca0945187d17e34c5399315e2cc6485f88a102608878d32f6704d69992ae1d49f92f1461e45f95a31a2045918a30a5a4bd18d2aae484bbaa6c8538708ab3050b27e1c59307d1fc30981192156528b71d533c14a399b213f1cc608eb36ebd84f8d727a4acdb87f27e6184b8d93142dc10b64cc71cc4b84b98218e6195a15744c31d0b1f64fc368db0a530c29cb49471b66442e94f2f631c9f86116e758c506425c3d0c7085b262b46183d304528b71923146788b1b207919219c5188104a1fca688b11a305d50dab493f13c42c6d86cb0256475a1e14236c4b9a6186a88aa1d623e6381ccbd06b09925e6c98320e47cac84ca564c4a68c13ac9f9551933024689f8c131467ad22aa365510c711a5382fc3d2bc6148fb1a0c142c6d8eb2be4ac3ad3f28e4f41548591a8785e84b98212e50860a7e12e538652a23145781a08793f2aaa89d65ec6381024c90f256304eb18e4fc538cf097314194715a41248d0f218212e758cf1b23145513da5))))))
(br 99
(br 133
(k 9 27 0x5292e1d68188d1764c4a48c113635c619791a306235c55cb313730c35c61a5e27a5d89eaa627a8780d8c314aac8eb12f2fc0f20dade2764f5130aa83656454d5d29a1a32ec97a8e07393a81b022ba39d1309da26b784889d15a2ec648bd10e264c34b42fc978ab17a564a984ea6e2b2a6ad227657c30d0f06b2ac2b4d710328489ac6bd84685286221c388cf01b244c50d99ce55ce69632fe2dc458438971a25585588b5bc1d5311ae2ae75881937302618678a512223cbb0751825e85d8ab314b50bb0672b429a9dade4dc2052d16f23c4f49b06343c12e89aae142364628b51762766788994a39c5e8a711e19c4f0ad17a39d431431ec4f4eb0bb122264a31535ec132c584894d5e42f4a12ce50c6b8b0992314aa8a19ce34275a0610e19e9e86b0ee29c478a3092284a68d1132618ba2dd591675245d9810bb5ec4ad751534b4879890b75548f95d2de20623a598bb2569d8538c1484555310c12425654d0c51590a62dca69562f56307715a304c30bd3242de3a96909b5e49592f18a61c7396344c2b46492b18a5e461a8625a2864ac4caba4744ad59099314aa8810ee26c2ba438a354c28d3113b25e33c988b30ee2044d97b44c50d4d36443c2b4558e7364989493442be9d97d0b31ac7d98117d25c739370245931acaeb321563087392b3444ec6297615630cd713b2ba3d82ad5f2fa4745b8bd1cec484ca1e2ba4ecc48bb32458ca68739829083592d3ad3d1cc2cc17e5294626c26c8f15d11e44cc915725c294574c964c2ec64a4208f294d10973ac4f4be92d58c39c4b96a11e1463a9420ea5545f94d29258c294ae8b50fe5253d26439c958990bf14eaf93725a6089b9472f28785a8c12f22f25fade2e2664488bd2922b24b83dade2c65d8b317e43c30521314e1)
(br 143
(k 8 26 0x5d8e71431ecdf98f14351cb18b72ea59c7492f1922f43a8e116657c6797b15614a2444e8d32a62cc2b4790ad30c5752f16f18a274578cf0f664c3394336a4853d0c369c4bcc12aa9d84e90e2f62eca315d29a58cab987070a9a5ec5998912e61d3f25e39c2e6ac96f4f44f49db0a16ea185aa622e6aaa2603989a21ca39862f2708bd0e11d4ab93d13a758628cf0cf4dc6495516e0ad5e4c313f5cc7389ba8e2a6a48a32f634e64c30d472be4ec7395d0ce33c5b82e9923ad3d0e74c4fb)
(k 9 28 0x1ec2f29d8d321e40c54d2b0bf4c44bd3706494d17a9d8f655429cb7a862765b9b22e6cb85346299e8e8899c22342423ec2fd430da23450af244c7090f2924fce716f274274399861ce44cb5137276a785e82f5272566997913a2dc365131134bc4aca70ab324184899f6087364898cf574174e71271734ac9b95525a43ca19c20a749c8794305d3ec899372565ecc312b242534cd9630c614629abc98633c3a5372be1867d853d7325e54c2d55544c2f2564c343c5ec9d8f62265f8298fb39cbb0b72264bc439d6a38708ad28621c4e8af2de44c30c5284b0ae1d4439994ac574b712e16e308628c34dc51c7b2be18a8e96713a44ca193727e0f4299472ba21ca69861fcc38ab12e184af9f618a4bc3f87910230458ca398614e8195d0992b451c7b1634745a97a0a715a959ae03673829d2b27e534b596711e5eca78970c34bca193720e2cc898a79d6648558b71134ec7394703d8e644cc08970fe39cfb12f35c44d3f0fb4dc8e8558d71f6174bb8314ac8389588eac635c90a066c8af8bfa7651c25d2f2260e64ed5d2d6324bb8b5b0e53c44ce71071ec6f4c88a513a5ccc397531239c5a9591cd69c55d2f2424b48994d2ba664a7a06678698c316635d0f02c9220b25194329e1ec478490c21e4204b70ea286294489c215a6b867966122628528e239c7485b93a0ea256708e90e25a8678c3344584c382515d2ac9587f1f60f4be94d14f274c92ed3d)))
(br 155
(br 133
(k 9 25 0xa9a9654c4d8c915ac19432dc3087f14b22c21e6c8c92cc43c55d1d13651cb092b2e216c28ea594654c9697a10e43c5f8a30b3604c389d0f622db709f0d928e5554b0b71ec4747f14b22cba86ca5ad28a59c20d128ce70878b52f4608d12ea5442ccc90ee1ec4e88b1cec985b84384faae599ae16a52ccf1712561cec98d717e296599560e652c508be96a2742cc4596e10c3025994b0d1554a30c138428ce71812965585b9aebd8ab86846d2a250c9894d0b55654b08a164544bd2c25a46885ab26116678c52565c4c305a98609b182618bf1d2878611ce33c3d8ab5bc2f6b485190f0fac192b0a318cc286897e50c6b89b2761362f65f96625a61867cbf5bc03a51ca696b29ebda7a2de54cb48e719e2acaf8c5276ac9762e21712f4a18ab17e4f85e94a3442fd2b0b32b437a0e9861862ad3b1571662fc28d510ea6f46b12b13e5e4a88871b22fc688a21865455505725e25ea8992146564a18598bf39ccf9531562cec392b0bf3252d16735c59c2fd592621b49e9552d4274304c952d03)
(br 108
(k 8 20 0xc60d34ac2acbd0d33ec6b8b3192979856ed2f3ec4bd2b2f65dc4acbb33629ac28c90fb2cc4ad6b1024f8564bb15e17a51cd325625ebba763322569ea3a29613e7d96b1ae1d25d85ea561a693864a7628c4e8811852b22cca58d30bd4b49f956a9827cbd50c2d4648d31ae6349097940c2f4a390f2aa5dc5f89f1762044587113a4acd11530c929a5450317949cb785fa961f6438ab2d650c678d139c54c4849b13e2bc9f88f10e28cab89913a1165594323e52cb7)
(k 9 29 0xc33ec4bd0307d96a17a7d8c34f46b0bd29426d2b15a1868389d0af2842f4c117e5544f848992344324564c3182235212d65d856835c9089099230c3daa24b48e94f20e5cc9f9762ccb71511532f4d305e93d4bc1f98f296176618872aa1864f52b23a1864f8a9aee35c30cd30bb5ac7f14b07daee6fccd94f0f62fcb59730fb58cbb24e21d6f0fb07daf643ca68c11a25549e93125a1866995917e41c9089e861a56b78619532bc484c90f65da8e081ae253c8386d5449584f4b889727e5cd8325627a5d8b713e53d5323a1761ecc18c110e4fc47854d2b16a13e9095634d5f0d3206d5817633e6997a31a64870a4220647aa24b45c5572622a2bc8698da0da4e8b51829785455f5bc1856b17715965c579ab306304b58c921e5bcaaa9615627a6987d89d15620e5798616e275630bb1a62787da1e23d473142e2484094508c911a2d460a064b44bd472de5d95714752c938d12d67385e8aba563ec578b320e15e8182ad3d3844f84f4bb1a24848e96319228ea584ea9a5d4aa9312d25c4c324e9d855895861aa253c9d92f12e1ec5f83fa0e5d87494b25615125d2f07f41c2d44f23a69830cbb1f64e81fd2b12e5184854b61c28d5709e9769f8a7869a769387d94b2cccf0699272aa5690317e1ac458bc9f6344a593b0caa18a592f0ad2d639c484d12be54cc6839aaa5ec978e950c3598516f4f42744844e89a4f45994b0c31a2578d317a9d82ecbd19222c2b94316e2647388713a52c6103258d21e1fc408e12ecd289f0da39c4397516a274a58ea1862ec938ad16e4fcab96b10e2cccf1430c352c5d97b28c28c6c4b79862b2a982892f12e28c5b99d2aa2f4cd9661463e8b796317ac281dcc334c2ec4b99e1a652d3b3ec34c3ec43d4b30c1dcbd0824fc43d690fb55430d711822a25cc9e9762cc989433151f)))
(br 85
(br 183
(k 8 26 0x13d1766c8d10fe5d4608af06295e9ea561f657c4f55747c25d6b16329e6785db0606927a9589f18c1ec4591f30c2eca99832c630d4714711f30cb995126265ca798712e2dcb59d62a62bcc19471864fcb193b52c29ca39a60a64847496329e1c43194d2624fcbf89596e0ac3d88f3063acd713139c52c629471a628e6190e18b4ac619212a62964f4eb29e8389d97e1474ac8f8b1a7630c968c13065d430ca9a96186758a58d62fc43a1628e47c2fcbb29e2d4be8be97312e678d92a634c988e749c2ec35c2ed2151cd895109765c4394b2d65a469d1f2ae08d31418aab9865783258d2425a4a8b0e17a3a8989473ac65cc388d0e628e3d93a1d632e5d8d72a2858a59ce2c24fc5355149c2f430cbb16a39d071691632ecd30c31312ec51d2729e4ec1a53f1470f66b90b1ce6782f5530f664452d0b1531cc35ce717349c969a12d227a39c90b0a3445853113b262ae8a98bd4fc3254f36513)
(br 95
(k 4 7 0x4c547132364365792422cc53cad)
(br 197
(k 8 22 0xc295952ca996b2be55c54c2d4510fa9f828c51654315590512b26c8939a60d72eceb0e9615512bed2aa6a887d33a5f4ac969242344ba96b2e289861839a7eae8aca5a20644c93a9a15725a15a09e51a962aec9a5607d44c609572f6524a995d4fc5ecfb1612bab18708a73ac2ec9f92d1533ac89963326978cd92d16a698b582ed9b5ccbc94d25e5eca496149d4751c3f9032ae2d693973306206838c11513645999b14b3aca998527e53496a9e0d31b2b09690fa5c4ae94920653d311632ae40c5a851d2b15e34c89864a4e26c7d15136440d6129a0fa98851d513ac2bdb119b41c9698563452c3987385130a5cc678a3ad60eeafa261d65689fa421573ac89986186a48a98e934c344739472e6518648eb1ae474629852a26d8a89494bc5255947c55c2ed4f302574a995f23e2be2dcc995351c4bcd72265347388992f4b50b)
(br 169
(k 8 24 0xa38959a627451cbb2f221c5ed5936236cc293f29a53c34aa38d12ba5349892d44c8393b0a589b52d0716e35ca7851976cd98d0bb146c292d2b229e51c6b94d5ec2ed930a68feab93b1892b2344564b51a64ba7a18a4b45455917b51cc295e23a1865688329e12e5d8cd9ce25e9389f0bd61464a060d728e25cd196911d3ecbb29e55ca590314e13a288d31034ec29d072627589e89e89fa8e2d4d396929a5e85e897b0e29d5d0bd0bb4bcd726217a9d85e94b20628c5793b55c52c53ceb0bd2d45396e1ae51c5da5617a938a790339c44c29ceb2564c4b494d1a649d2d07da7a1f6ae8abaf249c96b0a262689b217351c7d8d31d62e69690314741c9f93b2d24c4be94d30a3e85d9471ae2bcaf8970d758ca58a5aae0af4fc7d1592925352719b4c44fcad17f4ed1f052d573acb89591f63645d9691134b428d5f29225ca78aba762bec98aba5640d0b)
(k 9 28 0x1972f29d92b306605570fe21c5b8eb2262aea58d71ce61d0b2e65ac8382aeb194b29234d3b20e4743152b1a239cb588e9d620652c7f15f61c1ec568eb1a62d4688c934a41ccca5e2ea5acb194b60458cbb4f455cc08bb1a258caeae22924ec8e96b2c656456889a5641d694ec688a317a34c5787f31e3246c8db2e65ace89bf18639c6b9872be2eca4a9a27693858c39c40d1d1b2af86092115eab85a92e1ae75a7a1f4b89692ba9f85fc73d3b42d3113b0d952c518db11a30c6b86c8d31f644c289592769794d2e24744bd4915f1b2958cd93b68415abc88d1865c4508c523a35cac8bb292c1857d516344fd072621a655c6c8eb1f61f65d82ec75a7eb984ac4f1b24ed593261f64bd5d51c1b25d8c306d2d41f65d9222bc244d30e21862ec9d0bd15e288c50b50ad30c991032964ec4e84b95a144384a718a0766c88715ed782e92d3245ec9f8cdac62bcd70c30fb3644e8d31ae7585a96b1ae14e25c70a5e598819a29e85e5a50d35d49697d29a5ecb58db23a25d2713b27e4ad851030fe61c519592e229c6b9631761aeaf91d12d4aca894d28e25e28875b0a85ac220625e27a89897a6227a9d8c195d30258cb30bb36c58d2b15e14e2ec6791340d7d12b35c35d512e639c9689ea7e27a8392728ea791f)))))
(br 169
(br 57
(k 9 26 0x34e698a195e3449d85789e90329cbd2ba15e4b89b09594e51829d3b27e1fc29c9d89b4bcc10c53240c32bc6b93f1a69e89b5bc30c529d61d21dc9797618a50c9793e1d61924acbb29e1766b8d9a0e176578959821f4a68432624ecb38b305b4bc4b96e13d3ece70c11761769f9072ba6d85a8a310e55cd38972ce41cb78e715e40ca5a2615d4f4534c10da3ec9d8810fe5243049593b132324db13e5c4574a520639c688a192b29a4fc9d853a0627a978a6a0e344b88bb1ce6193a226608c9106ae87f14e4ac488b518a57c578bb0c529416ec18bb34e59851853992438979f62de44c838fb4ec818d312b2de3ec5d93b10e17689835d1360c6983ed3d2d24eca5a5e1ae819312f43ac43cbd25e4ec3acb30b744c838fb206408819ce25639c5b9a26c85389e87b3ec2bd3b10e44cab94b13b59c2cc9726217697821cc32963a43b8971b239c5b8d143c52ca3068b4e2ec3d9a622625e699ae3263141dc344711ce5d89fa96276b385d9ae34cdb47c2cc256c99b62ae60831e51aba5b8a51920d743c969b22867389eaf621e4b54b05ba9647c6b9934c426d6f00957743caf87d10f4acbe96129221eb494d10f5540ee74ade5ec50d3125a1f68997616e9d89e94b15d53caa89d1b24b42dc5b169286608d110f14e15c898db2ec50d491674c42fa6bade1669d9d612e29ca58c940d0b)
(br 71
(k 9 23 0x8d17a51c649571ce41c4c85dade52c36ceb14a08751c5d91f34c4ec63d4d30c47d270bb2260f697893a7641d9b0b723e51c87864a1611a5185998a0f6698568c695e5d9270bb2168184c87910b35c698e709914e2dc5184191a2b4c110b40c9386c8db2ec1b69eaf21c4264e91a21b22dca564426447d3d29a3ac5384caa2618621763f8a70bb2f4628990492bca596730c47ca5a760a129c8f9b618c52c6990e1763082a8d325c4f4eb0bd22636c518632ce21cab94b1322950b0539861865d90b40c0973ec5197a34c408bb36436ce717417a258710a210e4084b93217aa587f14610e578519ce29452cb30bb40c52c5e9862924e86189934c2dc4c98a2162dcd10a727639c5da4e5a82ccd927617685897a9634430c6d93b34c30d030d10c32eca70c91a24e8758ca1a243c69a3e24e0f4a894325e174899032b4838518bb3149f03fa3e2d44f8d721e4b452d4725e41c4f5430db31436d1314b28c50c89a4e184ae89b0618960962d8938fe43c27ca310f3a44f4b30878ae6d97616a3529e9d61b639c4b875aba2ecb785d9ae51c2950f42ce1)
(k 9 27 0x3acb72d43aca334e53c4f82f1a21eca193b1b635c5983f8568a73046b8d116e8f98d01c26190e53ade1ce49d930b61868185687a14e10e6092e9e93f1ae5bcb49d537a1e46185d2a21460f4b503d0ea568608ae186388e913b2943849e9a20aa1142d97114a2d46887b0e258d4715116a5e8b096929a36c5857f4b428e89a625d85d8a50ba41c568e71d22642f5032ea5e428cd7184304bc8608b71344b4bc9b612e4c8ad14a2f41766b8bd5443ac96a7a0f6ab844c739824c49d84d96e5554b0750bb4f4d10a58e92e25d4a797a3446114b1ae81a1612e10e2c24b97a1a25a8689ce16a2ed79068a9e4d8710bb12e748584d70b73a4990c12061f42dcbb27c2f4910b5174d909f17714e6448993d30626c939762dc5689e8d12bc3245b9b213ea384f96613d0eb29cdb2262cc51ca30db64c4385d86d9d64b86d9a21766285b9b21fc4b4af13d2942ece727e1763ac89ade49c81a9e17660c9590718a13eb893b2fa6445b8a730c2cc5d87747c1466d9710812dc5d89115e15e28c5696f3442ec1e97130c53527206544a38a50d13646296a4e8d3)))
(br 176
(br 71
(k 9 29 0x4bc21cd324e2dee39692ec284b50bb1fc2d4992ae16a2ec911922dd130a395733d590c91a252c4388d1322942ed511842beb792f25c1922651310e4e83396624e25e4c51328c2266795130e25ca5a0e2763ec3d8b30ca0912d45199e41ca70bb2bc2de898648af1a48384fa4e5445185d8ce2cc3ec51c674bc2b45aaf213b5bc5d9790d2274aa8b3564564b72ee6c81cccf1132763446989d2d45113b13b5bca49512eec2834c5d9b255c33c5d9f6296938269861764e8a315e96833c66cc352c598649b25c4c512d43c2dc979513ac33625e9f98f24e6147594d5445a8d111a8184bd9b0bb05a9d96b0c22bc14e818bb2aebf851a0e25e2885dab21763d8b1a9635c3ed470fb3240d27dade2dc4fce11471b22c66b840976384264c915d274ab867a762ae5985d91a898a5a1e1f644c818d314e43ceb4f42ec55d132f229c7d9071a6276629b62ce40c3f9512924f49795929a344678db14e27607c9798b2a270cb587f29a22cc32e217a898b8946276b7851ac61d6bb95f1ae16635cac8eb2de20cbb16725e57ce114b51c55cfb16343d0b)
(k 9 25 0x2160c342c4c85f8bd28c2f4db0c322ceb0a335c29cb70e128e5a85e90b1d44f44ec52c908bf4ac898899460ea6d84ca060a351ca8a4e6349896a0e68584d0bd184cf0b51dc838ea16a5683a91626c4f83a94a2fc6183c89a0f23d8618922341c93d0b52f40f6528ad16a488d685d17a9882a8c25d82b4bb1d652c6d83917e2f4528b51034f44b9a22561466b89796a1ae4b86b9221065285d88a0a52dc6912f1763d90f03b51c2cc5d8d73ec2d55505d176554a79471ae4f85a8bd2fc2f45a9a26c828d7b0b530ca899501b5343a8b899229c314bb0811165bc3486312e1fc578b314e1d4a10b31762fa6197133c2ed470619925c44084099e528204b52ba3245186d244146618bb14e364a38cf3442ec1a4b521649cdb10b28e146204cf0aba067583d12e1ec5b8a68489666c85b99228e5785f8c32ec2ec989a21926d93e1463ac9d85f8cf2cc4aca394b166b18870352fa27ca8a261d63145f8af25a564a6a0614b42cdb53c2b45989f08129c5f85f8b33642ec7d99e19e2cd2114d276aa8b7a62242628488cf1b420c4d8bf2f260cdb0bb284689030fe53497a9662c8994f30e314b192b12e344324d919e2ec7d8c1a1e14eaf8a69b68585b8cf18a5249790f25636c42cc927e40c57979242b88e64e8d3))
(k 9 32 0x978578a4a0655c7d8bda7616a908510bb3ac58d4b0c118655d2b0bb1ce878c91030cf2b45d9210a32dc7587da56186878679b239c242cd992344734f4205552d24c432460aba20e4f85ad572ce57ca79592c64c4b487b2aa2dc6489f1766297115719e2b4438c50f22343045196e1444f8e912234425cd916617625ceb1a729e8786798332429e5daf612f0ac8795730c28c438c30c95ec33d4f40c3646285b96a0a3364cf0a34bc4f49d9d61d65984bd872ec31464a1e17636d2b13b1b6c98a592140c27aa58d125e3ec5d85b21e618e629673a16136938a18b98b998663cbb88747c634d10ca1fc2f456887364a889da7a62c2ec9ea1e1694ec9ead618650ca89771b257ca3a962765ccb59d61866789b0cf18636469cd32a243c6b8770fe2ec4d8ac93d51c2dca38c62769f9f623e3ece714b07930c7584d97607f176908c350c26d7504d8d65ec62a6232eac8870b1a7674a161d683857caf13d33cb893f1764ec31ede8cf51c30c509c214730c628bb17a5a873b0a30a4f8d495742c75a261770a8a565b89586096e858bf292204bb0bb3ec7486096a1822fc991a20732dcd907d20cb988f1a24ecab9671d20ae5f87f12ea193d0ee2565386d10b2647d91f10b44ca483d8ad14247c9e90641ceb1220b7216758d127e41c8f92732658cb991313e43842cbf1712eca507316342c9b0b717e41c3d89384ba161763da26226b983988993e7488733c49c898afa563ec4d95e15e0bf50d0b24e4fce704385f93e8587b2ae19c21c5b89b0ca608a5a2639c7d93f25641c9385097d2d45385d95e14e534c19973221ec4895927e5cc32a3e16a628a88a589937a41c8798d2d4ae8bc9592564ec328bf1325449095d18a1ea7a2ae56429d3b0b3a3ea5890a162a25792b09931460c488d10ce4f4bb17e41c738e616a2046892133cc32756f)))))))),
(br 115
(br 90
(k 9 23 0x2628e91b40c46cbb4f4a48609f62366394f12d51c0ea5da6e0994dcb311b54455c26ca8a6e618908a728e54461939122a588e88d976878818a741c50c7d95313d2ecdb06d9764b51706d9d29382a650c7f1422b4c312e23c304b313e2dc46cc70db1f646c9c9262a635ca70b714e17c9393713e31cd10519b646c4bb5e23624e6da820e230c254a31f629c5b9768f84f463a3e57cad9892b227c6b951272126a092d2622fca3a2609e4dc34427868a6e36c5fb6617e268908db17e5d85db1a242a08708a992a3665d9571d29e8254c725c47d5113725a6b84d8b317627c6b8a1a5a244538ad1212dc7488197e44d7f0c19b629c568e12e251cba92d0ae524748911325442fd3752c60c4894d292134af9714c50b1372162dc6ccbb17e25c538a9a822bc28696a2643c8388991f4f42545b8a517244d3109b1466884f8d720e264568bb1a28184c50b13e41c4c9135f42165ca3a1a29383993717628c1d53112a21c818bf0872b44c5af13d29c5049ba3a26e4c85da3e49c1a4e946cd9)
(br 42
(k 9 36 0x9d0db11f28c3e8ea524a184ba822929b8c913124428cb912a274e327e1294c4a0a4e1c25ec1e85b51c2dc5187711e384c30a317230d3906191a2743e83d92e2545093910e324488fe14b1861a4a093d0da0f464851906718618b6568274a33ec2b69391b12e57cb8931192818a092727cc114a26c4586112621e1063161729b83da4e4d96b0b7474989c61135ad1f13d22c1745c89d1c2284c58fe28608360d134a46441752923e8d84e9f663836c3587d0e22444a9463ec4586129e26c5b9ae071a9613938d1b0d61ecbe9491f640ca393f0c94c40e69e93a27a4b98226c3088b1b65384f46888112e25430863142274af9711922be94887122174c731a384a789f1b629c6ba1654442c4f47198e51c7090724e5445451b0c129c40d7111b45cbf16d15f1c23252d1273a450c1d261a4e3ec85937192c694112d45c1349ea362929c820d3d1d29889c98354420ca89491c22b4534a347c2346184e9c22842545094a324610a1192838518810e22444dd8b106614708a129249c648ea0e94f51d17b27a27a6389f186644b88c94a414294894a3e5448b8950e327445d0715343c4a50b2824b447d3f0294f4284e907107714938cc28711d44fc8127a324469726d976087032518819721024885c936172498a709d5c42e56f0b92b42e4a510330a648204b894a3243589f2b21029e97608d2ec608c914d49c8d92a10e3044f88197e688938ad19227d4b0bb12a2fc688c11ae1765694b0f42ec7196e2f608319c569761f4388d118223c29cbf1ae1165b8488950ad344528499721c45b946278242638411d2a78c917e35c3887d122254438689021c65391b11e3086486394a14c4f87f07d3047d90317508d31c5f97218e878609ae25a50c5294e0712047497617e05a2043197629c951ccd9)
(br 82
(k 9 25 0x719212d649c9e94740c5b85d97130c41c9312d24ea9830d4329c17661a2e24213a9ea1e1222fc90a26122324fb03997e2445085d93654c2ed3f0ee0e6989272b62e4568b746c0e3534c321e45c3a91b1f62e45f8b734456448a3e1371721844e976264a688716e8588d92e2ea185632de23e46d754f45352703d134b885d47b0a23a850d1d24eab8a996b2beae83081a23e49842d1f23690869d2107b4dc8f91b2ec2ecab95d4fc60cab94f4c4264708d14b409e8f871a5a46c9b9271760c8939752ba53c5d8c09c22fc508a69374844f5912e221655c8da7e4c4250a310b3841ec8717e44c265571c62bc9391b2744845c8951022ba49c995041923a8baa7a034718810c438c50d2d0ba4fcb98ad14327e44d4f17e5049131c1462e27193d0a342c5112118eaf8519f607a8d85193e0b7534af9a229a1462897229aa58c292132440c13d212e2a781f84b43f2ec5387d0c22046892a0a289853c519662ec5b9070592b4a58189211f41242913e2e42dcd11d42bc8d85c9462cc64820d3d29c1922c95a4fc8390e11a4dce90c7264d9)
(br 58
(br 93
(k 8 29 0x25433e4fc858a120e1acc68673249d0ba28c8788107a35c41c4ba42504a4a864fc8795314f67c3b8bda3e1749c8614b76442bc4089d4f4a382e8a3384ad84ea062a64f82f2ae877106254e32924dc8791b0721a45089f15e1cc20c9d2342369e95b13e4fca391f2f60cc54c5b0967d9820572343b89f1921b6508e11361c4408fe0d72845189d184384398710d626c518810b32345098e2422544f9b20731464e86093e4b41e89b1261c41f4d912d2040f5852e426e25a6d8e123a4fca091712ac192227a384ad)
(k 9 28 0x13a909390ba40c6b8a32bc569850620f48f8e32ba2421645695d1c60875c4b30d707346ca596e2862dc9b975242c282cd5d11a274a30fb2064f9b2103274b987713647c7195d0c92b46d0c938452cae92216e5d44e9020d7484db2921ae40c7192a13635c4991f2843ec4b9272b629c8d8a111a2b44a88b0af2dcb19470af38c325032e647cd114b13a1533ec4f45129ca484fa8653c47d3f2824b49b91720e1b693829c43a364dc9683d24ead81b5292bca3846ca740c27a41c568af1fc5b95744c44c8f9412624fc9b99330a4e45790321e50c938ad0a6598818ad13a2064f89714b2dc4c84dd4f2bc838d12366c921634539711c20872bd2913a25c4e4b328e2e28192d0b31ec9884591b32452d1f0e12044c88f90729e11a8d9b615e29c2785b0ce25cc88e129e5ec8396e14e13c29c9745c1b654ca59662b52713113a25c4887b1428989392a11f16c0e4db22646c508950732642047f2d610e418279161063586d8f611e2649385625a49cb592128e60c98a0605b2964396b095144e10810ce1422796e2625049493d129264971431275349e8912624a44b89893d0a25255d234a338cc104e84a91312e4848199216e5185cb226c8a127a36c538d142c17b55d3d23a5249898b2c612626cb599b38c6c881a6e54ca18348b71721069c89d1392bc6ca3643c2b51f04b09e1749c8279467d89389d32222cc189b2424c4c596f1264a4878fb23e15a4f44e8d946c7b05687f47c47c8d9392ba5ec6494d38d4106109ca365188b1363ec204ae9b201c4a893ae64886ca7e1321ac3688112228c1e8104e127420490972132325850e20e6484a105c8e64387f0b91322982486d146188bd8730b32645092a09b2dcd10ee0625685d42cc7))
(k 9 27 0x30cc115a2fc5d947102938e10e4e31f624c7487194244c9f838d0f29c38d1b0e331c4b4484c742c4b4c92a614b15c204a71f614e8d86b1c2236308689261a28e860a622642bd032161021c64995a1c6504b78731862ccac92122e4746ba6e0288b2608408ba534168690922b48e87118e5da7a06d1a29e8812ea2dcc88a705687f4f4538ba90210e129170fa608878c73844f8a147c6d49113719249c8faa227a45c54d590db2d644cab96f2f6a18fb38252c38d3714f51c50d3f2b6242a882ed590c953d030ad9824f8899275cc30448a3e13e3244d8872266446894f1d28589e921384144488c327a49c4d8731213848f94623e3051b071a5a49c4f91714e2ec7491b2bc9d0c715e25c398831ae2eca686394f29a46c4784913f29cba8d707d87369c8593f25a05ab893732a59822d4d17646c538fa6481c4c904a2ec4f83106a0f42c87d072488610b320414d21c5d8a71ae2441f99211440c9f30431cd107197e216638ad14e0e28f9031d246c6093223e27c53864a6244c535271824fc90881234d9)))))
(br 109
(br 98
(k 9 27 0x8a4aca09323842792713d25ca885093a1c2132a9a921422b8859d21f4124be87d13a4743a8a107615c711531321c4839221512645b8621422824a8da13261450875122b0898836a7a49c8f91d2e42e4518c316e564a08e148425c4392b2de0951d4969212dc2e8a594926452c1b4b71a422c5183993a54ce897d0da2e48d07312e6b843ce32fc265410a99c64b4a096f49c3369593e6085058523a274484b960416a54d3d28208a2e51f0455447158111a9c849c9f849a368f84ec51544c089732a5bcc1828a163a45a43d9830fe6481c4634911f45842ab2a1220e9810621242c8b51d42dc468c29229e8304750972d521024a9253c39871a7635c9f8b72725844792d27a182909c227649ca78bf2be2f64853d21e2d447cb945cbb03485d90f2764ad852844190b0a22fc598a714621c2c81b43d8832fa22c5f83d176608a12744987112e384484c912d26461a5205a2d40749d14613a95838c9d3049685dac20b50bb54c2d146264609611c64a8a88b2182948274c14857114923a0e24c89f06d234ce8bc8d69722c88bac234ea9836949304296b08e934e46c50951484284478991825842c8ba18f5bc6911f5c420e484a14a4d3)
(br 90
(k 8 24 0x27623a4a94927224c4e9021d49c8450ba584518d30573446b870898aa65d870a3a1a2498609721f62e4710bb3a4a08be9229e84e8812925c44f49530c2049907527c2041c44f93a344a88458ea13a598d31532ec52c4c88746c0fe4c95e29622e5d8af1244f45d92b12b27c27cd12e42bc2d1534742642ec8117449c9c8d113e34c9595723a5188d89f19c54c5d91b2dc264a992624e53a3e27a0eeab93f0ba59c15cc315719ca189590e0e4489410c33a42ed5314e1a25b89904ea965f830cbb1f619c4c95135c28c399211324b85d8a71ae5045f86896e24454ce91328d84c86710e29c4b8a3296172988b713d0b)
(br 42
(k 9 26 0xb91fc13ca347c28c28c13d7949c9c807186254e316e0ce1e830d0f13e2d88f8e613a9f85183993a146949392de4f41e8951228d854c509212ae44c8d93b22e27454cb7075234488468e61023489eaee504e325c16e7197e0710714ac3b9311c649c8391712a508a707111e234a087b16c4a43a8e12822355f1d211e4883b84f8a11d413e3a90215c7486b8ce1465384791a45cb903491e2f65b92722e5046188d0ce11a518e912a1ec8317e1c627c478671d224c5b91712a5043d88d25c28c48a7a12b2761355d08d49c1d53927e5a41c85d03a93e28c1f5d5204262518a124422e3aac629a4a85197b23641c8b9292de4fc348bf1729e98224e1dc9892911e1425b89707722e25ce10959c253457529124748b7a7a2569d95f13b2fc25685a7e1468d85f89760d3d0c62dc5c89f1c25249f89e91e16ea892917e13e4b8e322e30c4f51f12b49c4ad0743c09228c9e9c25383d99b2f62344f8bf0591f491274bb0771021ec3986093e21c4b89492614c2850713614e9e85d9222fcd3038ca693a1e49c8930e327c2e97d0fe15c29d1b0e62841fc7509d4a41ed5111b1c41fcb909d2a2489762528589b324908a30d223c6b87f09d24c4a84f272504a992d4f42569e90725a484a713e62c5091d0d119b29a618bb0fe34c6b89b0c324c52ca712b45c26c55c2d93a21c1e8a720e3d85d8ba9484389497664853a361132e41dcbb1ae34c1f45d94e186519670b914e8da3e14e2846489112a4b85c9592e24eca091d31627cbf0b70d126247c284b723a5d85c93621e4591b089ade5f8a98b729616ea191b28c17e4e88f1c2174c313f09d54c9542ceb)
(br 58
(k 9 25 0x24c8f8a11ae29cae857a962542bc913241ec47c688fe22c6b84f92226c2863f93a09135ca309d14c14d4f14f29c15e6895d4e421c3893909323c4889b12129c6b9925c85c8d142c34c6b8c949c252598110d21fc1e9911ae1744f8a31a64b8e30b913228c5396e13a129274c692d2c64fd5307d08714cb312912728d7d09f62c2cd931ae24e5786b0af11f52d6f0b30f447c1593d11a2849596e34c69c4f16f2ee9c85189d22e35c9e8af07a344b78d329e2dd1b12913e4b849c9c96720e2dca32de55c49c2354b27218c68b121468d86718d08a274970a323c28cbb8e614616e8d927172cd83d02717725c438b722e598419162262844a92d2721228d8531162e48793d15c56413a4baee54c9392931222c6909892e47ca59272520874e43e89724e878a48d119caf38cc10290969c649c4988b0e6234790cf9226488b972256908508320f23449592729a1dc3ea3e15f47c490a6a5a4ec98b06071af23c8af23e1c4248d716e28c3e8623c89f1063249593127619c388b712622c0945912e0c4b88d10fa94829c488d11ae4a449aba28d3d1021221e85089112e3242dc95097204284690ae84938c4f51f2e2344459272346342852927cc109e9292e44a90714923c9f93b2e24745b88154454c43ce114e28c838b6a4e1cc5449107724e38d310b347c42c9387720e43ca69310b354c7b05b27c1cd2b0a8a7a25a4f8b718207e7188315e0774845b8eb25c22c298831c54f0970ee14c419270ce0cd1b274bb)
(k 8 25 0x18271887a5a7197b0c31744d8719461c62ec578a205146ceb11f1a2478519c29e85d8e21a4204791d20ba4884b4bb07a1681e4bb29a4fc9892710e26c5f83d13eb083c84a14685859871a7a13e5d88b3241e47192612d1f649c7486d5e4ab8a310211e7594e11ea88bb8648d21ec4f93124e13e8f81ccbb14655ca6a1626c4389398605a5385f9663a45b87195327e21c9891f13e1c62892b2366085989724e708388a70b22ec21c911d25793a16e2bc990af1510d22a20d83f8e627c9c88d2ec38c8f15146c124d1173122648d70c3304a1)))))
(br 112
(br 98
(k 9 29 0x25630c8e9372962568584b9328e9592ea55ca595b24e5f94f2c213aa882bd3b18e2764dd1d2b254dad0c341c5447b1030af4ac938c3176718265613aa644a5967362604baa7a1c61ecada720e3474b7057071a564ea2e14b524819612a24ec8390b27a478a8a264b40ea5a8a30fa284264529371428189512e564a49512722b21468993d1d295889a4e45c284bb1595f5851492966b4b78fb22621c5b92b27a254da9821f62841637453d272544950a16a4a48c10e32745243104a9c66a4498b31f61dcb992b2b252c898b235ada8bb47c54c858524bf16e54d1d11e2deb39592ea5844ac42d614b42c29689d11ac897909ba92544e912b15e2743092a06913a96a260aa694ba92d1641c69698112e44d1712b12a6d4d491347c44cc912d305710e30f61766194b25644c5f98b04e9c630d1705b9c65984694e1865190312b31c2dd1d0a342c1649f1260b76a4c9025c6111a2c91713e3a4a50fb2de5aa4214227529)
(br 90
(k 8 23 0xa754c5b9a25f45f8a998e5bc838c2a2627ac49491530812ec2949d09314e638a9ab6958794f4a48951822844c89105a1744997d2b6634c30c3176a88b09212564f8255534e444c4f9035e42fe2428b9769383ed3d21e4b4939492425445795b0c7176a9a3a10309d30cc295f36e5d44c91d4f5370c109f81595eb78a9a1e31c5cd272722d6a888f26e618d714e14930cbb06193a25c3385d14a1d4539850c323c4f9d62a62be5d9a22a631c5d9711d6524a88a8aea8ea3e13a4ac2ecd70992be638968639329b896a0625c4b49ea9625a4ac9fa4225ac584fc8f5f430d1d0c30c34b4a30c33a41fc639512fd0b)
(br 42
(k 9 33 0xfa608878c92ea1e48e8830731025096e244122204c316e254168408ea1ec6491d11a09e2743998e1062044a8b7184af94e16e16e29cc722c52c28cc124257c4585b93a5acad89111a49c5392e14e2dc30c4f2721f430c9519225c9312725647cac87932244c7496126e2044a93d2522851712b1429ea0e619b72fa5c4a69493164fc47d3913d584a99d62929d841a5a44c29d2707b4dc4b88396e57c8e9292b412a13a618c10ea244eb24e44c3c8a11464f82b48e8b712e1cc899071467585b8452266097e0a731c5b94a14647c1dca70a1146638790fa204648972be45c4f8a516e1d45f9a20910812745b9865d4a495f0c328c458971a2474529f612b29cd704998e18251c9592730c29d510c327c528d70a7324afa0615a31c31c8e97e27c28c9594254c52430d2127431c9717544c31cc925229231c8f0ad18e8f8619d235d0b0750419864e87d05923428c89abe27c4883115d15d4f4c1093b5a28c810811746149eab215f4b5711275244dcbf05b8f61066189f22e47c939490ae2fcd115f24e35c8b8c30c25443d93d17e2342083aa263c8638b70ae5c4a508d1222849689f16e8e8a386124e56ca890b15a54c284c31ae7485b92725247468983324bb)
(br 198
(k 8 28 0x235212b658cab9752b228c4c8c295d2762526889493a56ca51220ea4082ed433055b5bd4322642cd49891322440613ac5da42274a51025d450d632a21a2205572b22bab08366ae8ea9da7a40c2765f88f1ae2742ecc949c15e528791d2584488691322848590313a35c164c14ac61844c758ea35c49caf182204818c354c5dc2b475312564ca8e9142164295470af3444883a93a968688bf176d68324d15342ecae8c11229c843a921ae1a29e9392ea49d7d)
(k 9 32 0x8f28e0c9544a38bca425642e88d29a45ce312754c3ad0b0796946382dd750ad0f4c896114624c858d12ba2ba9588f8eb15e2647919529a90a7a18627c5685789e98e5984b96e256484c912116e608b09222423e828c79082324af89102a1f5512744f415c8f1d2174568a317e2344c95104583f9c623c4895a11aae8a709d31c29ca32062428588130c19d751ae308324790c49929e84f43d1844c95115a2851d0870b99d644d171022543d9472724dc4798226c418990f22b447c971422bcb70eb0e64985b84216e688599ae1a281844cb722e2426b89086330444c68a765d8b984a96e49c4089911a0eb5ccb19372961ec5ccb72cc508d10c926c5cd0f0b72ec32493206126579c61a22ed1d06097659c9c94924e4dc7193b2565d4508991222546b94b0958d769cb727c5e438c95113274598930492dc4c93927a13a3c89125a4a450ab206ba4234415c7f21e5d89f10240c2786b122564b38a118b44c71859a9621c4a83d2ea2650b011a7186351c5d98213a5b89916624c8e90b1425184e88f896a425249588112213a4c8a314247457d2942c898af10e0952bc6488112e29c4c8631666088f84e8e34ac598a9a262648791d2dc2dc9f9532064ac8793922614e85818a5a216948bb23a23a2be8588320e4ac5d9a22449331c192858a316e5248e89f1d619250aa23a82cceb061d0b24e5cc7b1d228c0f4492ec1d657aa62164791f2061461228588f26e2649390323e41c8b8af38c23d7505dac24e81843392b13e28caf2161d4568e33441d4b71032562544b8bf0c209542cb78eb12b44c8f88f91e12a5b8858f625c57cbb20e0f281a7a43c27aafaf21464f4b788f20641c9b8b74842fd2715330e57c0f43fa169481653d2ba5e45090f24e25c9131ca5)))))
(br 97
(br 90
(k 8 22 0xda20499182399a514a2441eb5a5349892113115a2e221c8ba4209124cc88b92429e822881262c6a3e09d4f4249610e21a44c8931d22849519714b4ad49047440b8235c9d8510d21b44ea7a5c45cb02256093ad6b7a3ea889b84c93a24447c811d22e43b8a118e524c998d2a224c93a8e1175bc4393b26e5353912b40c292488b911d4f47494d0909423a45c93d1343a57116f1712049baa25d8c18cba6e4f420d2d2825445444f1374744f42698e2962757d0c70952752b12b40c4f57f1372fc17e9b877292504a184d25608f2555162c27448a621c14c4d6b1a8582f8418872844784ec40d1d1cc2489f10642c35834822d372648b907284256089d24a80ee9b973264b38bf09a155710952e24e81141c4732640e84d0aa1742483891e1324986d1441dc3489924423d2106d2e4c5)
(br 98
(k 8 21 0x2e2a996114b2849ca761428b8649072262fc52a4e15e4590f09daa68185446991d5ec1449f316524b793917e489272555916152ca4895aa247c52d3d07b2fcaf00d9225982896e4e464a6e2c23a5210a4a7671992748e612a479910e960c8788d13a12a898491c621e9e8b487321e5088b8a1942644398e94849c890a925d81842e87313e1c41c4e90fe38c2550f07a14b27c912bc2fd490af4e4870a512706d34e49c8995713e6483d0d2294af0fe5c45d8bf2729489086d16e3a4528512e44ea061549086d0c2644d38d3142174c99273020fc5c8bb0924e424250a525184dc5912b17ea484920e2549e8e32520f499)
(br 82
(k 9 25 0x1d62bcaf2bce31743ad5d08f2dc4a4710952523c85daa640c2ec909412ae4a537095242638638ce1175ec7f08b20440c6397220e1e49d05daf640c6389d5c409d23a40d512520d8b792923e42cc09031149e8b905d31c6944924e26e4098d2ba4c8174bb14e74813aae85448e84d0babd88f38c31d0b0832041b05d18e1fcb88af07e4a8858c629c8f9220ba244a895d13a132475032e218c9892b24e0fc5791f25224ca305c97622e2e9a610242c38c6388325641c2b93b14649c8b8ba17e4984193a0ba818a70308ba699a215e1c64f50f262504418fb0af52c274b91461a26989ea0627a8f82e9763a5910698c212a638a8ae21541dd2121625242cbc85d0af0e29e9a20c72848109929a5c4ad90722e20c2494b31a544575293243449d0d113a5f815c552e474831c9328c0f26384f12a3a45f89d146488908d32962742ba2c9222fc518908f214219815972296544990459c64a8a8a3a3a428c3b93d14b19c8b9a27581f87115e144c884929a4a44dc5692b4841e4b70ce26e5349d89eaa674874ae22741c4c903d2e42e4a32ec31c4ad0b40c7318b24234cdb8a89d21743a57117e38c1dc8f15a056518818eb41c274699060c91351d0e92bc40c5192a0a32bc1190b1c629c698771420f44a8813449f)
(br 74
(k 9 25 0x23e0c93ac419751a2204a69374f428c8b16e10608116eba8834f4c11260e6174538ad20e16e9d8c0a2e14e648d2a9a5d823c5d8ba3ec5b89313b47c3c89b8ac9c60b25d8b71261c43447905d15d3d0d257847c7f2064ec3589d97623c5d4c111f2cc2cc9321626e5b8a317329cc714325a4745b8d715a164858a311d18318245c8390b38c2ca7a1c46386964402d45ca6a7a6dccea722b5794ecd117128c3494d0f20a31457b18364428c4922e4e44390702911a388b313d2725b84fd2d24e484a693d1664e5c908d0811c6bd8730d2da8c208f5843acc954428c6094d22e1c64dc8394d2ec9f0eb1ae2dc4983f8c65bc458a318e21c4f88d22e2a6539d20aa13e26e38ca69761266387b15140c23ceb174129b508f1a41742d0e3234408c122e508818649031cc9b92713731c2453d23e0e66090f1830811cc6399f2264f4bb0bb6442ec399511161fc5985132247c858eb17e4182dceb1c649c1c4bb14e204488a69464f8348711a25793a27e27e102184c71822fcac89cb224dc52d170ad4743052d12b5ed3d24e1ac29c9307342c29d03146124508479d627c99)
(k 9 28 0xad1761d29e851875903184a58569a649c4f4bb0691424683cafa3242b8b89221245d0912f66080d89e9820ba5d8b71a628c4f58d0ae1243909d95a3044389b1c62fc5b8931462682e9491a2284498392044f4508a31765e4b90a11c605a5694b11a2051f04591a1a4ad83d24e34c3246098e21c3884d8931b42ba5205194234e568ba49c948b95440fe608a107f23426c8b057184a890312210644cbb11f52423443946535390b70d621ca48339461b4418948fe3069e83497e4e84393a0e42b8d11722348587708f24c22c6b04d1fc539d6474252468949421c45c98e13a5f8e90a71e43a48109321643c5f8b914e2526394615aa884e8a32ec0ce7591d2a23a4388b90ee24c638791440c25c4c729627a5d8bf14d2e21fc3d94b27a51856982124408391742164e8a71264e5030a714224c4f4bb1d22fc1e4b907211a409a639868851a5226c3b8298831fc304ad0e213a6488117e1e45094109d22c14e569a61a64e49307f13a8581347338c275471221722044887a1744a41ccc923aa88b090b40c2745185d2ec9f)))))
(br 164
(k 0 0 0x0)
(br 91
(br 90
(k 8 24 0x6089f3148e871062a7a4c889aa25043c8811d2226638bf1ae3440d254caf98a30468a7209344c8f9b222631c4f0609f65388d846cd912631c7d89514ea993608a4f4509392a24c43e8a712a23c638930c71b4eb09d23e315170b798235c8e93718a3449093f22e47c9d88f15e31c89a8e18e9088311e6b5b314a2b49e89b0a792127a6284b862c287d13d1e425cbf11b52c4846d04f29640862a6213631c4589725446ca984b54b26ec184d94e2545bc4f1260ea639a21461cce911b3ac08b43c758e66ba161f6366518c3a7a27c8f91d09f9b225a858ce9a29085084f18e8986889d1b24dc8d96f2a228c9ea5607242c20cc51ae54495034afea08a988f20e20c5693118a27a6386293a284e90830fa1341e8204d95fc53871081284a889d2943444e97145cbb)
(br 98
(k 9 27 0x4f52c9f823e579c61c6898278bb42d7b05d8750d22646caf61e8a589511ea98264579c654c52d0b4dc0f444c571c657cb1b261820fa4c89525c44c44ca10af28c61089af65c84ecbb16643c8593a26e1767189d33642c43899146958578234d90d927406ce91722cc4caf6c08a585da16b789482c9727d85c49714a13a564519766144a8458951a452ce90d90f438ca10972642ec4591e1b22a85998235c12e909724f84a8991728d825ce32163ec8d8610c90c46d0bb0c212a4b8a131c0c2858a5a360c227ce314b2bc2eec190b3eca38a98529f6b784f88b27423a30830a4246c9498e1f64985bc6164c3244c9210e33046c8879663a4c789bb0641c4ec54d2944c38ca311b57c38d170b30fa2424e85942c971211823065782a9922b234890a7a13a6390f08994a6c8a72820a27485289d28c4dcd72ed4f08eaae5bc8e98b2e64c4b394b5dc55d1308d60c5f94109e1ece327e26e47ca30e341c8781c650aee43c388c913a26452cd912635c484b317e8d89e889a5652c28c3a8da5bd5304fa264589e9410f624c4692104b49921e25c4529650428d3113a484275290ea13a5c8468992945dcb88b26c8b79421326b86d42c0cc9b983262504c286094643c484a127a4ec294e92ec44c4851b2621769f90f0da64c44d3b2de1769e8c757c730e3061264c697919136a608579922e4a885dafa4a539)
(br 42
(br 93
(k 8 26 0x3acc10c11cc9c868a52644b784ea3e0a48595106092a1ac14c9d20e4749ca7a2842045912a5189d2b24ac2546b25a47c9c99113e42c5095123a3e88e8c225244c2291d2165443099127a1d4d70a11c412a508d21a24742b9590e627c348752d2634a892909e1ec759131e443cad0690751cc188ad27a1eca085131c0d22b495a9e0c4398510ad35ce90952942b422d1314e4c44dce90e2062478931821042946b08328c3e89f0ad344d909513a20e4b84b93e57c398a11b24e4c9)
(k 9 39 0x38c44c9492e484968a32a6274839171754dcc08bf262474a096327a7188bb064fc87851a9622d4f0e31ac2362a6639c6b7889a8e1c68f8a994e544858d705d4a352c4188f15a24c3c85b18e274d90519064749b96f0f62768f907316274538bf2be45ca584d8d9106294438791261722fca30275d45683ca3a1822e53d0c10f43051f0da19d1b171146a884dcc72ae274274b92363250b05f93687824cc74fc4842264ece32625049e8b91826393f29646c8789d0d128c5f8689365447492e21e6b84dd0b10b31c748bf1720f46b91714e25c8b1cc2567187b28e57c8f88f09314285889a7625413c8995a1422943a8e912a0384393a15a459170b19162844ea1e13a106508ad0fa484748bf12a35ca58c10f438c9b0c74fd7b03991310e508859a21a25288127a1a242c4394b2263244787d11b29c234933643249d1d215a5f8688a122626c3e83329620c5f97128c53c7492a11623cd71842e4274c13ec42cb890722e01c9d89b11643c898951ae5747d83d27c3246385f8c706d20e5d4af9712825444a92ea793d0c73a4518a714b3642e41722b54f3242e4a710b0793645390f17e4d8a50c925453ca1146278958a314e364c106110b574d709708597925c959293241b44d93a22c518a589d3042753d14e296134d90c920ea884b93d57c7486486498242c3311b0d957cbf15f22e1645748d2823384ba1e12e15a648a147429c5688d35c7303495322e44c859924ec4ecbf09d17e5d48e8a32a6b887192a5043a8519ae29c528a108f304a393e1b21b21f44b90b0c21c42fce91724e83495a4744ac6095729623c7495113e1f44e9422546b87a7581d4e317247c9e8d117e14e468648f22b539))
(br 82
(k 8 23 0xafa523451323d21097254612ea5083ba7a5043d8310e327a2549931c1e48b0d128c0c41e9721a225c5194b21e44c7d8eb2425798d2a20364e89f14e0691710fa5d95d1e4309672ea0f41aca383490b2361cc5c44533a51cbb44c5c4870a395f12e898a090e2c84a54303d46c638eb26e306534bd92926e5043d9362cd2112d15a0fa43d5d0bb42c5389d10e23cba9670992cc7592161c2ec20c9b84e46ca787716651809c4e84e92e43cc58b361cb9013a164ac9891f27607b1e4bb27ca58138129532be19c9f90f0923593b09e23e438baa1622cd136417643d8727622c3494b1321729b9d213242c518859d2254bf)
(br 95
(k 3 6 0x19238c4c8613ac518a7)
(br 116
(k 3 4 0xe5792ec85951)
(br 26
(k 9 30 0x38c2f2a791b324e096115a1643888f10242c26cd10eb29c4f4c70c121c3083454f2bc3247582515e474469423b24c853cd16442ecd713732aa891f1712961b2648eb13229cb38f22963598d2ea43c2483d17131c730bb5745086397211e226399412e660820c7335c3044a4859b2c880e97121c08d0c4c1564574638da0732161844b9372a25741e89d23ab88871821b4a0b4e2269e815a3c8e629c5782b53d1825d8fb344102106474a69590fa44c409b222c5389d1362bcaf86489b3ac73014cd96cd7b17618e325710569b223a20c389762bc1cd371026b8cd8eb45ca3831982908a38bc9c642c6388112e29c9502788e8a6908930831844c86d2ba2421f62998e18e5087d88359c1362092e242688638220a131c3d113242578688994f424cd714e56461c36229ae2044508d72ec19c278831c629cc11915040f638d9b2ea584c89712624ac4093731225a4ac9b8971c6a9860ab21c657889a7e5048e875a162366b85d8af544951530f65cc5993f2a235c7d94114e42c8753c75)
(br 58
(br 108
(k 8 23 0x25c43b0a1025c843ade172a58bb16f2fa1286b95a25a6488d12b1312968f94f28e4fc074a58c117228d2919f16435d5112941c21641895a9628d2d21eae84093125667cc894f03a1822e54b098b062c9592364e825c419372965686393a5d41e84398213aac84e90227c518584d726423444cad2ea2ec8e9591462046b83d1824c48789eb88ad44caf23a6358711615a5bc3094b14cae8810b928c1cca893a13a4d89b8c125c2e43d1772162741483d0e247440ae20e62b4690a097226ca589d33ec88958ad13651caf98e1361f4114ad0c42e43c8b327c1e44b85691a4748d8a31361f46483d13e5d85852b0ad42c9b91b22620c4d9ae908574ad12e2ec608af2b226cd1)
(k 9 28 0x14b38c12b38c27aee57c8b9134848793f13618216c1cc418cd9c667ca88fb1022b44d89593e102a081ea3a90816ce313a1a4388a125620439860a7a12a3c89b564305132ec1cc3482f11a2644e8c91362e4438e329c484879660d12c210ca084e95ea798d07d27c399751324b815abb95f28e204648b92c650495a4227c598fb35c0d113a71a3616cb18792b24fc5988b08b29c8789b1ae25ca88da071a362e41284ba42036579390b64dc9595f28e6084b27e22c46ca713643c7d8d723aab82e52113a19c2d94116638cac97503d25c2746d102264459262de9d92b14b304259c643c7d8630c10af38d4315f2ea2851b12926438cb90c12cc305130b90bb4a4a39672ea264a588709e38d5304d8d792e718621c667ca5b2209915a2e44d9c69c84e83084f53c9c83108b1e4c486d0e25d493129236a882648d15aa084d89335c21c508bb11a2747d89329c2749f23a7584785089515c758ad2ce564a59131c620425c6d1722964e98b0d612eba84b93227c43a160e6ac9291c6c583113621c278970bb20c83829aea2529c8608da172a08a09022965788b0e211a4e49693213a2e49f060a7a51c958e3102264a70f21848e84692642ca30208e619c4e8110a647c2341cd0b28247cad11306d09e56859264504399760bb53c4b86125425ca78fb1ec5d471a7213a4e47107a0a361c4c9472ba46c42c2993b2e626c8d89338c7d91313a47cb909311e2ec4b94112a26c254ad20442c485292ba5bca39bf03628c44c4f0eb25651cb791b2b24e587089a164c83494f2521ccba87924c184bb12b47ca1090a1647c5d8a307a04e9486227a14c578fb2ce0f44d95923e46cb887190b254d105709d1ec349412522044688992e12b34473304c7))
(k 8 23 0x11a4d8a25d8c71261ac1d65d93a25cc90bb2040f64e871a9e24c7d0972b43ec8d9a21763aca713947c1f6a384122e4ec4b91f10e38c6114f043c959a29e9955dcab85d91a0c26394123a2b44e95e13d31c9088b2960da4b89094e5043891f1a421c5c43253b53d0b1610af87da9e9e91f1444e94132a32a758578e22368582c98e4745686964406d3248593a43cca9911464745788d0d211d53cc723e4e4689421590d24e83d0e243c408a3136344578a127c1829e86135c09f274d69393255109b93929a4b4a991d06897622c51a162b57918e45c3102b9821a49691d13e3ac278d721629c99)))))))))
(br 133
(k 8 23 0xa3a7a9b9212ea44cb38a72c638c6b9572fc5d89b0bb2cc3084b57b6942cc38aba30e5384dc731b425a5d8ba2265098e0e631c9ba360e62cc5f8bb25c2ba6398117e0e6898639222ba4b963236284b78b92642542544d8b38f61324b8c39c6398830639211ccb30c744c184bf12646cad039a6e0954c57b25650d0311304fd211cc33894af2254c715411e44cbb15a2fc5393a1372cc5d9130da2742ed2114e2f69e8599c62645d4d753c2ec9b8ba92e1763b8e30b326440c731422e42e85f94e1b46b98a0a540c4e8909764f82cc479291322b47f0950ea4b89d14aa5825c5d95f31c5288309d53ca5818c5d54f25cbd8c72cc12e638ee0ad1cc551570ee4f85ecc717125c9891d0d14a4bf17b15f48457cc72961754709b11f2b4bd89f0ad1544a45b35ceb)
(br 139
(k 7 21 0x2347592738c2bcd14a4eb634b897312a1327184855d24e4e4c10a7a42a08ea14ea387593947c3ad4b2560c295e504b98c11c63aa26126244598a72945cc5297e07529c8f93735c1d6528e327c17e254a594723e27c898eb3043acd71540bf574712e2174688a10074845c829c8d23c46c9088f27420e305a713e4842e9c111e4a9762720574f4bb13a20e27c5997312a5c4958bf44c6b82a9c6264c5)
(k 9 36 0x1d62babda7a4b4c18bda0e2f6cf93911b5d49b85f8c52721d88daae17e938ab9f640c6345d86d076898598528d92bd4b10313d574688420e32cea798327a41c899ab27e56ca588f1f60e307b53d1b27e4b49390725612e898b915e3ec38d5b4ec3ec7f23e0332bc3ecb33ac1f63045798e2e81c6638690b622c5c8af18215a6ca765f8958c12062063a9360ba1c69d87f34e296598579f626c4e95f29c12a638c11725445f8af4e40e65998a438639ae057a7e55d1309d3ac5c8d12ba1a21ccaea362529c825cb32ba2849c87313a13a5c98e18e4d81d4b329c2de3a88d8e67d82ea4b95e0ea7d9392ba26c53abe11f31c950eb29e4fc9c91f35c27459857ae235cc50c72365f812e63a764ac3f96b1062b46288b13a47c2b4eb2262fce30e31312566ca0627a12e3889d8ee41c9c8a9a2615c25c672ec908b495d27648427a5daf629c5688f0bf38c2ed070d72a6818529f6a392620624c25c5d825d1b2b651cd384b0c6274438d11725fa7617e4d87196754c2ec438ba3ec276718933ac17ea78c12364c4938050622e4538970e62ec41c6c9712624ac8d8eb1720f6609130e22ed3b15d1a25d45c8a71d43051f0ad226948438ba14f2b52131c24c608b935c24d391544ea765c4ae9392564dc498832061cc5085f97223c3687f2ae58c8f887242264568a705d8aa608909ae0ce7d95313b172ba83883b8f63644899f2ea20e9d8872bcb387da960bb40ca99c61762269d8fb2cc38c8391f3164848996f1721aea397d0b354c2ed293ac20e398d10ba22c8f8971d64ac5d8910aa0f64849d15a2e47187194e1372425d8b324e4a4688a712655c7189115a5f88f2949f))))))))),
(br 86
(br 100
(k 9 27 0x5086caa20a140c228bd046c554843652f1867591a1b4b09a11c22cc4097e465450a3a4226836422a8abc870871102344a1a7a2420f2d084697e5049e8810bca5e6898e1b223690b020aa40cf7151151484a098110e1346c9190cf664bc87153411a9089711b544150e10a13643087903ca8a3455127a25e7b8bd13220435121236938544e32f266824c5447f0d712e1dc731ee55c38ca70e348450c4926e1c21c99a4b4a283f9d62ac1ce668a746c29d2f0790810a71243687b4f434440a160b212843a422acc72540eb1b22ad3d4845f97908b5444f54125e1b2cc89511b0cf0c25e47125e5d42c8c733430a0c2638c310e908f7284342638d92f40c263846a7a29c4a9a25282f4286aa92e364978aa09727654ca08810ce6391717e4cc4cd2f1ee1f6b79570d950d4509098e3dd271434b43dc5f93d654242294a125e4f4bc8451321e44099a242c0a520931ee47c818a725a4fc950d2614d08669c26945089e8c21346152919e0c25ea7219a1f62cc7588323e2f44588107f2fc4f8228cf24c43a8a0feba83994e53431cf709a054a90b09a136238c450548811c653c9eac20c42c9430994e4a69553342fc979d65d43c8708bd0941574f4c7344344e08bd5443344f4450541e44c9511021a45494e19a344551b2928688e10e2284b089f0309b21c46894a07394e2843f8c31a2928934cc30c6c89224aa392d0cd3dc3ac4d8fb1869b85ea3e19a949390da2e4af)
(br 115
(br 163
(k 8 29 0xb38a8a4e2658b2522929ba862ea25292ade206b69152d22525453904a2865d4670cd24c2ac9125a1f650c6393725240d2f0b55345d42ed512f4204558b91c4a289c95512213e554ba97d544a292d704284a9143664544a19452542f2a18894f438c8a9812ae1562e8a2a064ec578a916a22c8585593e28a9c8d79153ec17238833c714e49494507155433d3b10325ec78bd07149485b1218b3325bc948fb624025a525e254a292d13b13e1dc998fb17242c6399aa69a212f50c545672fc2065a8a323e30c4d90f26642c7d9571031c642c9695611f524bb0e310318d670cd4a4204bd1374bc255451452a450c9998f2ce2868597e70828c364e307b31c9b85aa9220d432522ac42cbf28a45541)
(br 73
(k 8 27 0xe34fc3348796f15e35c28cbf07b30d4331668c5bcbaa3e2868b89c9562f247cad89e96a97897afa20623ea29433ec9e9465bc4490f0e22bc2d86717625c6c8610d1294a692d14d5045488d272244b90950813344b4b927c2a25c89f14617640919062d512e41d56f50c5bc950b94e5330fb2de8a871842d6f14a176a28969c619a7d85c8e34fc5ad8b50cbeaaa10e266978bf1862bc518550813348aa5214a54450d7912212cce8529a20c888150ccd0af2fc5f4872d6aa85c91216a70868a72342c585f53d2aa245671672dea482ca5e16a4d8a104f0ee3447092925e21c518ab14e7d83eccd33d1b)
(br 82
(k 8 30 0x4f4132244c713e1e4a88c30912fc8b9c62ac344a094329e27c3c95114e858b9085a8657ca093328c29c5510b08138c4945915640c8909298e2cc53a3e1c6a28538670feab92f08daa22e49b94128a6781848d94626c598ab24a1745c5451451e4188a8a5e19a9e9b218e29c28c38cc721619c25a8622c678af10626c5592f2364b83c85ea8a094929812824f46948919a022228b91025d83444bd7912a3d8710ea26411c890cd55c5587713620c45881ad29698640c3b8672864cc438970cd1ec4189b17a1e47d8b319e4bc624a30baa825e438a6e166858bb25a12d344d90d15142ecab04c99ae284ec89684184689721b24fa9a0ce1a2308690ba154a1)
(k 9 26 0x4f4538d90b533c5d86898613d2d4ab06790e28cb49552526845da4a122146508a91a23c8678c31562ed2f0b398e23659cb524a7186c9551126146892925e6686386115227c6885192f62459cbd063b12224549554f4624a105caea364618bb1222a4a2a821c67081d4872d43644f86c97a1c4548451865045a97e0ea2f4688a14542aa1c45a97e1143a9150c2284208d220631c8d88a93e6683d8750e321ca28a90a92544d87117623459c9125e13646c8588738446cd71172ac31c0e4a091b2d2de94d28c3855511b1864542ac718791b2454389769e87189523636427ab794352433aa224a40c979271524ec2d943266364418709462ec558c32fc1c6a093e2ea4948f92f12a23e3f8ab0e32d49b863a1653499915236688bab585987b1362ac618999f640c2ed3d13d12a53d430a916a2aca70fb286bf8a1a5216a7186693d42c255852aa0ba1944a9850e12cc3a8a310e5bc2ecb513e22c4d84f545172858514bb4dc5585d87b38c0ea3f8831124ec4589b15636ad614e19a85aae0b92ed7d38d0b1d46b9330c227c548910ee1c63f8a728a20c3d8c331e49c2cd5715626c4597d5d419aa18334e35bc50d0309e2fa939450cd2ec538369122a2488878a8a162868183b0ce49c544719760765596a92863870976184518871121d44d8d117a2ac12a5d8ab35c2ec70a520a338cab93316a1125f9291766685f82397a344a746c524aa8832662cc6190323e2aa7d896a9e5bcc489f45481))))
(br 112
(br 163
(k 8 20 0x28a28a292618979764a46889499a32894a86176aa85e946164c324a14924d4323e17653849aae1252ed532425147b84b4bb0c329c318a91ee978b08f72a62d428ca721c2ec8b96f35c5d4a29252f42ec33453986949022aa194818bb2bc54426ca925249c9c8cd146678818770c228428cbd13b2ec3ec6509924ca28952420bb3ad2f0c32ea8f894a5a2fcab0668b517e4a93d0bc9032764dc9694129a4a54314d5ad2108710228c5592d11a184368833441d4a10a1514678a18cd4946949293b2de555490bf3dc19c22cc32ece3)
(k 9 27 0xe330c8584c99e16a8194512e2a46b8a125215248468976176494a30a4a4a7b84384d0f661494889334aa88f90b0bd2ec3dce31ae554618a309f112264cd0cd1d428c4ec490aa0ea669272422a455a520870ca6187197e4ec1d68f9561769792109728c548618a12aa264cd1ee19a2fd2905d9566b8ba0592fc718af05d35c6889d97a2cd1b5ac2fc43c9399a30a4892d2ea0fe548a306a5541dc348bf2ae4b4818a138a5a89e8b50b51dc2a48728a2184d90b0ee13c9287324e0fe5d8ea342494ba8a918434426cbb4a430c8915525e2ec519ee0d2494a703d99a19c3b92917e18c5d8d125a224539751751d45195512214225e3a8669661665f8459765a85f91a0912ec668a90c24a46563c2d4348a1206be81745a87f11228c908a92ecd71250f7514bd2041664083f96a28c4b87197e2a4578aa9ee29c6b8bd2541671953b1c61ee514a9a7e27aa092d0952aa3d840a660e325c38c9f99a15e688610cd40c338bd15228a5d8d750c50c2fc3a9c657c1d8cf1ee2ce9994640c9989116a27a339c5152a18d71762f4678d9a8a0c64384cc6763c43cbf1ee0b564c170e30ac38ca988919e63c7b9463988f9560772d4488ab1ee2a44b8d119a2bc538d717e33d572fa0bf514668ab9932d430c950b79c647c578775ac4ed3f16b6942d45493e28a6b8399461ee47c9fb1215116f4f4b50ec33c518bb2ad3916f166142718d112222c75812e66a665790b0972ac59c4b875122224508af2ec42c870cf15e614a309d96a45c268890ee5f83b92a0b35bc6713b2f51b03499a0aa3dd454a493))
(br 103
(br 163
(k 7 23 0xb53447d82117a524548d726e224d08b3a420a31d4a28f728447d51054aea2d4391452445446503ecd12a2a68bd2c25c8348639420e515091142544991454a42845e99923218e18e4a49b97ab08584b52a4a48525034844852d02843b6247d9371524b4d117e3425e4638bf4cd2f1490bb2f417466ade2941c9450d217a948558e22c2cc8699520e22a42a58119430cd11c62fd250e32da33541)
(k 9 29 0x1250ea2926c848a7a5444c8929ae38c206b88b51223449d9a146c3ec2ca5a8dae2534c488306a08c088d11673652124a2cea885ca3e236344710439b24884896611f1f616425d515c41c54d27a6146c80908a2e4688621225449e999264a530a4bc9689110e45c3394a097294b0875344368a9112544a495316a4dc7191b151264a106c94a2d43a84927a534294618b52245c841012176688a1054184318a108a1d49e8991b225e9685089225e5c86511b344bd0d90a28c2142338912de106b88bf0b25289e96a2645489ea92039a425298f0f638c6b91f17a524891611d43684ca5a2422f44c8d9534690d11321a4a88c313b0b39222ccc72a238c31d1f0921a232848a5a52868972334208b51ae1c846c97957514448990f2194b89612a234412812ec2a422f4176a295329a7b87317e28c9e9992e2242448b9132164184d114d49ca51212a4668a2b2a1b5291211f6264488bf044a4266a821424f41dcb50ea344495292a29c91505c9210f7514439f61769488fa7e30c27a33468aae485031361768b8b31a61a22ec1cd152422fc5348fa2e3d8535572ac1cca32562422e2485450ea2425c82ed455844c890a521b26886242292951468971132ca80c5451a21643a9210dabe8d09212a45d4cd1711322ec11ca55442e4669511a28a87d89125647c688a91322e4b51492852f0730a125c34c19497334339631364ec5c88714e1b22c89797a142244ab8cd1a25044c96a2de335170a728c2d4bf0bf10e59a361422cc338a710e142668bc94659c9591f38c93))
(br 97
(br 151
(k 8 21 0x34d532c22a64a4a324a21c339390a34dca28ab17213b47cc71294fc4e4519d614247cb50a9a3e514758b518e0ec5f86740c1ae5c8bc9a247c5848fa5a12450c9928a5a4d48b0893284c88b58815c4205a11471a6a8a2a27616a4991514a284be8c9a4a4884b51549c31c2ac69a0618ed287b0e620699881a2a1f69c8518ee4a48f85b05b0ee5157d09da06498638733343352111521ca7050b4222a1465a8930c213c6389b2041d46389b5c41dc9114308a4548d03c91a1d529050a2a194bd0892fa538a383993b47c49d6b24209e51c939f623e8b88b92635c950508ce50d250a711f224204a1073624698b9294bb)
(br 146
(k 7 19 0x871462943a97916b081334858a32f22ac7f1291327184597668428c1d43b8a519a408bd22447c339451ae508af12215444ac218e688b096a2ec51da119a4a46b8c0a862dec8951009479344264cd122644398a516a175890d111f204a30538ba47cd34f4334264af2061dcbf)
(br 161
(k 9 25 0x49d750a8b42714b0a9a5045c4689215544f8a129409d1518317654c8a92611227c45c4492628422cc71511146cc993342253b090aaaaf849c9d96125a2fc9990b294d091732a3424f49395323e544719395d48aab612629845c932d414e908bf13e4e45aa8a18e1372ce1389f1fc498bb0922048594a0b45444f97a1a29d8630ea4b42d89917e238af02738c38d270811452947195329c950890bd1262848135c0c728c228652042d4eb12a4a4a288d15e45c47d0f21c29ca98a9a2e454ab8d724e1a2264c7121284294491954dc38c40852a6e4e4938d710b31d750a121c264638d727e5a8d089127a21d450a51763446517421c5d83a83f2e2638eb21c9c8b51766251f28a10233850a5212c28c9e8872f45f8284519024f82d51f21e2ed3b17321e1d81423a98e5788f8a4a2a1671fc9119420431cbd2e41fc5c92112257c5088117e2565790b13b23e604c729443c2a68f9214dc338bf2767189490b08738c2e4d724d6b05b1372bc4888aa822828f95111f12a1d5ad0cd524194529150ea524a88639725e85c8af3442ec578a713e19ca49c60612e4930991725a8268388c7674a492d2f2292c08bd9a21329b85c96a27c90aaa2b638c6b8830f624ca113321e55c638504c708e5e88ab4a2ea7585d4954ec4ad4913b19a1264a89f1a2aa8bb044b023452d12d17a52831d15284224938a148424c668c71ae2ec4396a408aa89099a15eab8bf1322249984498e2f4b39394a547)
(k 8 23 0x1556d46953d2a2714ca92934209518e669710bd6944f8872643354103b9171d4698e31123ac338a306692a1d4758a30ce164469a2408439422aa908aa97214a3284489511a68af2174335a11722840ea2490e2da1d4a311f5441d46524222e6645e8b90ce34c759210ba9e85c82057917a639a12a6284792e214a3ac47d03464184518e317249aea0932045c90f0ce0931dc3193f1cc9388b9760e21f819c9310424ce315e08720466921284b50ba91213d504a517a51c049292aa084550254c71762d56724234d4519d28a23e584544792e23ec8c89317228a68aea284a48b794d22e302a38b91a29e83682e92a28c5c8bb292114a28a12d45d447d3d18e34c9d88fb4235c5097a4a44f45197129229c5d9295f428c5c42f5756244c9a1142d2a7214e4fcb592922a2f4bf))))
(br 82
(k 8 26 0x598a10f62444391b5044b89b1424b4418930a125a5d8551221765997a0891425d88713624cab8a759c5c4d907128c31d210c72e2484518a722e688e30791533dc4b8d1062124488a310e51c948c72bcaa8184bd2e41b2344b08f75d418945122204638559426985990b0b25f80ec328f625c264a71062cc2bc930aa0c26c8489a245c5c89e9a612a96818491172344a310b2fc50a861724f83ec9b8f62fc498b09661464382a9612844f8514614a42c2a292553424a514d310229cd107baea9386ca5a3d8b317e29c4384529a6a44c9d10621d4cc8490ca4b40e91b26e2048c83a94227c68b4a978cd)
(k 9 32 0x17524a4b4a089120618c4953d27e6387da4246c8b8bc8fb2524b4d11c635c204b911f1423dc538971ae4984896627e5f8245671662ac448bb08d90e22a519a111b2e4508578a90ea585290a30c2a09261a40ee6990b16635cb38a704f31c28c9112f22421ca90a32ec810a19460bb18e35d0b12d2a22a23d89f27e978ab0b345d15093514348248ca13c42da109c2a4488638bb16634ca30ca1a2a284f13e1c8276439262a831c57aea3442e58906a2ec948691b22a44885c8a31a62ac8b96f0d28a8caa2ab591b22e2245593738a4ec3498f1ae13c454b325222ed0ac215624ca2aae28a2a4654f413b1553d14228c398a711227c9788b90b1b22244f92f1d47909112925a625152da22aa889f1f67b82852f3421a4a08a0a3622835cab1a2176858a30d3284a9831c752762ec8113e9283a8ceaa22c29485192f2ce2e4639c125255c8a88ab3ac48bab0224a34cba9992be31c9ba8624a8c92d2da22aa482eaa1aa2464a492d28a5a5a10a18b90ea365a705ca86688c49ee1022448929e4a48fa7a27a50c9296d1a42ec438c750547089032a8aa882534228a548d0a5a3422a8b39b212626c6b8b318e2ec6c8a92c29e86ca822822e44092d2522a4a35341045bc51d1511559c399222a4448a882a494228652fc1e422a488d70d2224810320942284110e27c1fc4d845082504578b314e35c519260812446889f0c40a81e4811261c8650870d151c49091154952f42fc3ac5c8d324c9e8a093d024928690a935c1c892a521228d8418ab15e5bc9d91b25227c4d8bf13b1ae69ad612927aa291525e544a08351ae5d849966069454ba82aa8a50a7223620451c46d6b13634c5984995120454c859ee15e244448690b247d17454504d90f72845584502053b2a24bc318d917e244438a12f5250a127c204750bf174be8cd16a4c955)))))))
(br 81
(br 141
(br 109
(k 8 29 0x224872e4cd2662345284d0fe50c3387d0b525c538eb0592a4488bb849aae234948a734455cc499e20c5dca492f34e6985dc8a895aae4995603157753cb386708e499760f621c5a98335c1d4878e1176c085a8c197612e7092f25216ac48d30bb2ac314b928431ea49832d61fc688a529a33c719292aa938718aba9e33cb317722a2ac29cd324e35caf0c52561761fd3d16724e1f4a1a2a55c50d831735344f50f0a51a649d290a9142678b39252e25d4a1a1622aa08a18b9aae998b48a929cbd15724e4545387510e5c449d252521dc4888a97a5a455d4915617aa085c9ae2824cc929762865dd3913d1514cd0f0d72ce97838d43434e7)
(br 115
(k 9 35 0x115125384544a692125e22aa494127a2e8c885d554454650720a92acd105d10e5a84187d1365e8708468ba24a5e97e27a434950cd0b50792f4508e3122b58951d42ec384b53126785f83a99a0fe5a8a915633c6b8a7264a18578e10e65a56731e33ca0a7a2ac5d8b4a9a71cd98aab3e67455499af216355d871215dc8798b1221f45093909e9851a262d5713d5dc9c96750c4cca095b19e42cc797d2a24555f1554a44385fa5e13229c3f8970ee21c339291564bc489f629238c50539434930ab16a1325d4932525c8a495713d2fcbb9710b550443843aaa17e334548a726417e5053757c59c638bb21e5c4af90d13d524931494bc17ec193d50c285690498e2264b91492f45f48aa52206524979412be4cc939a32e2674949d71f6494869435445249e8a497a17e6685e8ea06a5c8a91ae27a544d89764a58f0449254f4b896928216b4954912222a54886972d090204b4cc9b8992d233c4dc871362bc3452724a266a892f1670e303cc18bf1365e4aa8990ea2bc438cf4f44f45c5432661fc4a92f26e1647302ca8218e908184892a2a18a189ba9a68868a4a2e8aa89b9335045a89b9a249c979251f431cfb1412424bca8a1a25e4dca089ea423ecab0a9059504978bb244a5)
(k 9 31 0x1370ab07512f2e4949262ea5284909e9225d89798a29c56ca193316a4a50b0ab4e4878818ab494bd0e209312531c558d12f4868b51ae3355704da9a5c4b4941286638b50e61dc2ed0d0971fc759571565e8b324e29c6baa60c50752868a9a643ca684924a40c858732421c4758d71c629c668b521c4a422ab098159c4990f1a2484a0871116334a90d15f455c55c772064489b89baae2e859c959331662ea14f4549ca52978a7a164dca494d3121024a840a4a5e85d2fa5085d42ec9318a10e3a855a2a5e885a4a2522e885a062925452f1512162ce9e92114217486925286c492719a1c4d902486508a9266388110f2fc4a814263a2a3184996a1023152516629cbd0bd18e34c468652e6364ca8754a45d4c690b0d669c559290ea494868711c62245a8d92942e8cd2fa4c85cca4863a72484285335f4a689c88aa921cc438a51291c6c3862aa253431cbb1492d45ccc392b1562ec4b9812ae58ca994d0d6bb9262069282e83889124c5d9812423443444d1d13644da7a2c22849594917e16a68a4e14a4f43154f29214a8685a90e26c938d950434cb309914f2849589b1522fc9e81d8751364884924a14e57ca089b144284d12f44f44f4b535c2cc584bd2f24349c9491ae284a6a6e6781842ad1516a11cab8bf1a22543392629caf055a163ac998751ae4a4438454a792b24e4e44c92f12c8185e9492a4688b519a1fc2f45592f0bd31412d2519a2d46b97617a758b31672fc18a449150d63344c9332163b881a42b585e82e8a21c85084a97a40c958b097d152264af8a145416631c5f8a91321d4668771428aa5e0bf2f4b510b21c2f529286216a490217e718a486b33c3ac7195f17621c3a8cf18e334868c507d484b385f8bb224508454c71f638c758d60ce4a8a9a1e498af8628890fe5587908d4a44543934621cc49210c61ec7195e70955)))
(br 146
(br 109
(k 8 29 0x42cb50a250c3e85a912408cf11a0ee62828b860e6cc840afa17a308711533446f41dc512ac30a334b98a754c7da3e17a3345b03d9123449f0d11942c25e9192fa5482d23ed612f5890cd3022aca10810814cd550ab2bc4e4aa8af23e176448c50a12a41b4bd0bd5a52910b2662945e8b51a2738b08949a239c49d430af3847b8a1a564e4b490b2c633c599c60bd0974a4a114e194d30aa87751ca18a50e12240752f23e11247c618b3144224af1ae12e6983b8af27c284cf12f1f655ce70c4942094628612f50d)
(br 115
(k 8 28 0x21e54443d694a4508a727a344638b51372fcb98298a52cca396b18605331d0f11f38d3314f28e38d1910b61c51caf13606d42c6057517e53ca38b519a4e5570912fa33c618a11a2232639511369384a53335c2e6465332fa5a4a49872ae26d2f0c722c55c5d9561024cc598af24e19a63891137284a882aa52252b98a73ec49c29c8fa8638caf8cf25e364639692ae8682d686a86664545271a233c559390e34f44349eb061c6be87197d2aa534af87114255c2d89f1f65453307342d03)
(br 112
(k 8 21 0xab0a10bea7a558aba162e8559332f44ad511512665542f58f2ae9487593e1761750d0a117a31d2f3ac5d8a1122234c49370d118e2844c8cd09c3a82a50b17e264a18d71d62587d91926629ccc8bd26e979550d114e438af1552a255d290a11d62a4264cd4342ec558fb0a9176335292ea42c9f51c3dc4b8612a25e8d117e8594707b49c548cd1123122d4359761ee2ec508892ac17650aaa1d618e7b8cd21c1a2368cd11a2fc9e88915214299a522ae4f90224e27249caf0b543c5390b0f6718438810512f44f8e30e31ec585290e451ccf)
(k 9 31 0x9e8bf0c58a12ac438409523146c82ac5116625c9c8bb54c1843a95f0754f4628bb14a534c72f41222a4318d142ca693917634c3906895f42d7111f21e49cc59712724cd8f13d5f45a43649e91f1762d4438c52f42f4d115e156509390c534c2e9554dc31c3443f889176294284d90a51545f8c50d32d4ab0912bc66ab226e26e6c85d9a2224668a927c1512b22fc6d0f2216548d914a27cbd4a40874f5612325e8948bf5444f8733222243a9590ba156529710e217a5098d0bf2d50b15e1b2698d7025314669321695d48f855aae2a45445596a1ee47d6328e4cc938bb14e3152f11f26e0f72ac6293304b97e859270369ee50c5784f2725981250b12c2bd030f726654c628d934c5d849c6b14e2ec288d31565344387518a364c71750a24f97a06b2945519a3d808e52a3e1d41584f2c213714e409322f44d8bf0d116a2fc528e614a25666a5209929c791291a29c80fe51d1f0ee448e215629c911ae1695ac53a4e18e4a48f9421272244880d4812b26885089a14222839089294244250ea1025a850a522f4bb03b8d155c488712d22ac878872c659c4d82253747c5d9552a219a9589ba8e50c1dd490d12f45f84894e4a431ca142c524488558e2114188bd0724a42f4a1314c303a82598629c4b8ab0ba4887f0911e45a8cd0c517a4c9552521022f4bb0c51222d4509121a947c5d9472c24a47b8790c223e4094a2a426e259b28685f9c612b14d4bd032c22c623e9990324e206958a9aa22a68cab22a22664ac5f92931e534d136428440c9b8f70d153c628ba26452850a5260471afa1855644c9612a25c4628388a8922584a55a454c8f8be9332a281a72176604c88452a2164949851b221668a7a1a238c6197130234c508992c642c9c85098d31e2652b2d25448fa922b21949e91f2521cc5a8bb2165e854863cc72f4ab8d71b2344b38b1a924348f8e351ccf))))
(br 151
(br 138
(k 8 34 0xb0aae949a510e5ec599792d6174388913a26c4939432ea58c28e61a5a2d225a9bb4217a99875a722d2b88d912b2e28f8959532663454f14325a29eac85d1561c4beb220eb51d5114f28e55ca88b32f254c30ca3861b1eb08710bd33a4e48f8ab264bea0618f2e6224b69570bd0d5611932ce334d10bd6442f4ab34256457d390eb1242e8baafa2646c8714f430c5997d17e1868f8ab12d4dc205290e24f83c86325230c284bb132142a891f1294aca3863881aae4b5611614dc31c9b8a1344cf0b98bb18e409ad31a694d08eb2da224d4895a6e5e4cc9912e227c57d89132674508409535a453cab16b1424dc75a722c2285291470ab584b88b0b122a69c9914b4e1059c2c98e2845992953c8f96326e73825a55d732fa24c24873256b09790b95a45a5512b21c4328cf1632ac5f59d2e22ae4cc9689b4a454c55a7239cdb)
(br 98
(k 8 31 0x184b4b4a3356b5244355936a58c9989516913eab91f1b24b44347911f0bab885c872142be83990d24c2ac4e5a51726d8a9149142678ac92d16b6944f89e9c21c267b5a2e238ab094a19d2440e8db0ea28413ed28b926e9c84915951c7097a17a33c9b83917217ab089c9c25a45285d13412e5e8a93626f49e96913e144b889934a9486952927a52428430956334b0895172a8830c30da51c22545d07933cda8a50a14b45c8d94840f2ac8912523349685594a2c25c4a9172089674584db14424c508772d22e49914312a36d5127a3647112d13233c36d511b20e6508b927a384b50a116b26431ccf25212a2844c8ba3628f84d0aa2c24f4948e209930c489a131e2cc3ca0611a685c51b22662642ad513421b69488d122ce85449394326e58c999575ac51d0d36a4841dc73252708868552f595)
(br 186
(k 8 28 0x1561225e8d70cf4cc4b943256c98bd1365847d8f711f3ac2e4a913323e5ccbe8c334c3dc679b617240d272943dca10cf12636ccd0a894a598584bd1f65f45588f98633c7f0b31b618ca70c7172334d9030cb940c7d8ab1b633c9c8cd14e35ce70f71b21fc9c8a119a33d370ab102708708bd2b22b266a1a0812cc33cdb14e14e698651ae39c81834cbd31c1f4ab0db4843882f5391ce0e72f5032e4142678a749c122309211ce33c6c94a2c2365710a513e2ac7392a3342e48191214e39c5c9321ee1ce639c214e40c5cd1f2561f6a891912b2063353d0672065287091f1fc2f45099e19a2f4d30d349c759863a82e4a51865f85ad1f1ee2a49389716b35c2e4cd17e2a25e8205512069e8498c60b936c698bf34453d7d0812a653824c3a9722668f8bd2e27385e9b20e612c688db33c33c2ae3a9b639c8f82509b3645ea1a1421865e85099e9b8448ab06330c908e719a2849507f1564dc1d4f7384b5)
(k 9 30 0x815344892d534528bf15629c488bc94d564d11b213e6785297a2e20e8669716245c57d02694a2f41cb6212d294a6932124564752920a52644654d2926747d8e73125f494aa217121a52b4218b294675990921d49497d21a2a6b89496440e2528949a22cd210c321a2cc5eac20ce94ab88639a2204294ab0d15f49395717a34a9095229a2bea88d12845c939047d511565245f8d70ce49c205610bb4b45e9862a42ac439a20bb2acdb0b92a61b69994236a5382a4bd3dc284a88529a2678a987136440ca19711b6544e70c32c212a5086c9ce33d371390810ea5b4664d8a9ada8d323236c5f8bd2928689586895630c15667ac22c25c8869b6908284819575344c9512921325e85e94e2328f850b223642accf25a1865346c8bf4842fc909ce1892a258481242b88668cf1362e4d114d1192bea893721a5f4968a10a1584b88e2ca829490a9a5f4c494932a0bb30c4384924e55c968f7156b08a119e2b26c86c8ba4e4124bd714b502ec812d42482ecb5544268610b52a65389098e714448cf21a4a4e1))))
(br 156
(br 138
(k 7 23 0x3ed5f132738ab17a5c4698eb2d6544a497715b1421266687daa21ceb3863ab2186698559d68f82645ea66a7861ac205e98ea3849072174758650e627c9b8fb50c23e639492e658c6993733c11cad9792921943f87714e5c4be97315659c67aa628e50c7398913e5cc9697d1431cc438b338447c47ce738c3ec719b618e30d2902f4ab3ac1c89f172564498db1f640cf7)
(k 9 34 0xe3061857ad656d5f1ae1c2a18d124c5f89b11621c93a0617a698b30b59ee6d8eb1272667d8999ce12a39ce35d436c450e3206172319560e33850f051cd31f638cf74dc17230cc08cd2c62544f4c75d431cd10c739c39ce308a8f8638c49a22849b97610e4cc6984897a38c6d99e0184bd1d6154930bd12d751222ea6d8618ba2a4718bb0da39cda823e4a8875d4cd1942bc9b8c71c20c4558fb1d638c678710f22244c903142d28334a988707333c5c86d13e664558368590a133d7510d1ce3c85d06d36c75292112d28950830cf2244f8870da254710b92ea2553d0590e44cc5f90f24e0e4a18d71f626c698eb2c22cc9b85d09621c9e9a515627c3887399e19e71863264548498391561d4bd05d1c62ac2f53d3443345f9531ae504ab8a70c62f4618871b62ac36d2710f24c2ad371f67096a30a1f647cdb13e21caf94718627a31c5c8ab23e4dc328509eeba8e70c311f2d48934a33dc52522d61a15acbd03f861961156284bd5ac4b16b1c412d7d0c35c412db50ab174c282e8bd33c14267a522524f8968cf504042614da9bd16a3344fad60a86685d05097a3c8cf28227c7d8e31564985e96b0e417a4994736a3344f89a1332e2504bd13e38c948ab0920e4db14109b98633ca08e31563ec24d1f0fb334996042f44f8710bd30cbb09f1474dc868e318e2ac308969a62d44f55f12d2645c94107133436c244d333c30c388db27a948ea26e334d28492521c44f8db21a2ac5091a14340c7d8491c633c4dcab0f72ec5ac5593e24e6d929384c5))
(br 115
(k 8 22 0x2ec811411261322ed55292534b92a230a19a5da3e2425385d8e62e66d829c5d95b19a284b92b2544fb18543c266b19771994b43398729e2846690f2a255c1fc102c294f266258ac8e65c58b12a8583a96712e2ed3d05d06b29e24c618bb59c224cd0955545350f0294bb1741a8489b22a82a9750845086c84a97647c490c293d0ce24c8794a2046513d2160bac28931d416c12a9ea1630c708a129e3ec9931c08c708ba19a3a8890ce264b512e53c938ac85a9262645f97b1cc6845b0f60cd2658514d23449cdb10e27a206a693321e1a2938c2899ae24c8c2b0628e9694a29a4b44f49926643cc48a08e11a25452711f1225c4ce9b6aa82cd2d14d2e48f83da662fcad9370c749c49cdb5d4e30a68db186604bb15e31cb386d8e158c40cd90d956c51ca89f65c4af95721e24c538a8a8286840896932564688a905528529)
(br 109
(k 8 18 0x1423f8298cd29c2e48a92918654cd747c5e8a111a2444589514a578a790b21c33475b4a08724c948bd166314204a115e1426b8a38d718a2bce160447c1c2ba9294546712b18a19c999c60b911c998e310b16c539760599026688b17629c46885ace384126628a52922ec5d1672f44a8a12a42f427d670fb55c9706728e868aa8e1a3e282c385d8b514220d2d12d34c4b816cb909c2e44b5615241a65c91f2bc23e4b4cd14a2ec61c7f1662d41f83338c4b454d1f2541fc1fc952f438c8f95743527)
(k 9 24 0xaf8a78d316aa390d24e27c9493714e43c24cbb10f24ec184f8d33ec4a49b93d2ae434eb0d32cc124bf07303aa6e408a113721cb389bad605fa6eb393d2a6a38a716124c4f52917755c2ed6305fa065c8e2843b0659ca396b17e63a1629e2c6b0881aa649c57d2909f3ec51d371515ac49d0d5642ec55ca99372661f91523e4ac4ac31c4f1615c55f15f20424c5315b2fc57c1fa16093344454fb0a549c9585295f42c5f88e342538338d092b49c2944997214a488711324f8539291322c23069b95f56c112c18fe18a298d38a72545849baea2165a863a2a13e2ec8a8cd24e4089b8c754c2e6248c715369c8793709c56cb9a1aac8639a135c2b2448bd1633146b8ad9421265c90f1151594ad0b1a243869d811ae43cce8505a758421d731262824f9150d34ac4acc390f12b2ec8696357c5f86382395e21c628bf11f49cbd99a282a4ad61422c212a6898e4dc3f8af2520fe31ca508127c5f8cc8d11944a4c50c71a6314b9093ae68685c96a31c991a22841d87117e22c4f87f10212a238aaa520fe9b88698a1425a85a90e1a23299a17b49c344bb18e2d4bd11f1ae172ba8c712a2aead8bda6e4cc8589497e8aa8e618e30a897a4f4aa8aaa925cc39885aae4b44f863a062bc6845d861abe2a6df8fb21e27c9313343454cc398515722ad994d1ae94824ca724e2fc639c616b16685842cc71868a8a71371cc42ce321c19d42c8192630c438618922167184c93e62856cc71734344589393343c2d4688cd18a5d4fb1214a45ccb1a2a09340ce310f3ac30d370909269589582f4c331c718a12065dc2fd4f04b54c38ceb0a14dd0b11509098e4487d12129c6b9290cd3148751ce1)))))))
(br 76
(br 141
(br 100
(k 6 18 0x584408e10872844898d25e0ce4a97a39c8685d272204538e134a184929523ac15650aa22a2818559252bc6f4284eb25e628509b218e3ac6d)
(br 181
(k 8 25 0xa10e309e97a858a9a2a2165292959c31c7d0773642f463a1a5544a45a8d915e334d718b34c3342f5152529787182e89e9164541c85304e1ecd795e26c524bb963216554930fa126549253161b286857a661524184197a1366b9ce1ce24c9e8a890e1a65297237a07a529a51b235c7188b16a0c72f45a8d742c2f5151033345c98a2d4a08a914254ca78a524c869291161d4718338e13144ecc724a17a364810c542c3157d2aa17a9b85e9ae2e42d4d32cc1c2638d71222945c8d322e364ab)
(k 9 24 0x5aa7a2a43a87d14e3ec55439cfb0ee286638a7334558739724341565f98a34c2d46c9710fa5d4a68cd0bf2cc8699e0b521e2548599a2e47094210245450929282314bd0812ccb342d3d0ba3024cc951c627a204e7161314314d31413344a5710638c2164cf0bf2e427a678a09ce38840aaa0cf4ec4587914e184878e30ea39cb892217a4f4871b217a5094a544b385e86384a9a638c85926334116639ce19a67845458ce727a5a8892fc2fc2853319e4d849c8a97a22c6b89124a1426787536431c2d4639ce5c834cb312ac082fc4387112236469850a92334792165045c83c97a6284d8598e724c4881098a54833c5f8971ae42c6c96a2a44a8508bf1ae738ba27a59c5f9251429487d8b896159c584c50c55446c8b39422a2d285aa1a18e2d45f99a13d0d2678d91424344a9665287387da2a38c9d87d9c21c68684997e34c504d909345c3e85291524a49c9b9771a62e43a8e318e598a11ae4a4af63c0a1454999955849b83c85090d2be3ec81ac24dccf27e534a48e716132a52571062971292455690963342e8d75441512d4931b229c94949204708ab4bc2d48a84484f4e70fa54cc724c4551725215e6c8d70b50ba67863a4a08199a6798a13d2d4549221426986294e0ba34cab0668a9314510c719e21caa8a12cc19aa089121a52812262991316554ba8a124c5a8830fa35cb389b16638833c930a91c4ba8d91d634c284c714a434cc8528c71b2b8a5e16a16a708b32057d)))
(br 146
(br 112
(k 7 24 0x2d4628830f621c449c627c2d4ab0d72043e8a11363dd6b0ab25e50c9987b13e2d6619d63ec17eb593d1ae2ad0b0c502e9ce5a87216a31c7d9191ae2bc738a1186598a719e0e319a534b52a63ac694c70b567431cb79531d653455b2a156a883926e1ae2fc758a7204aa9892ea0af29d0d0b515e31ca151c314524f70b51ce678a70b521c204a11125557d13d18a6486784dd3d42c7d8eb2aa324a9)
(br 168
(k 8 25 0x2e22d46c8f719a57c3385d15e2fc9c89f0631024f45c45297b4a55912942c2bce312f2ac2fc2052939c42ca98e75bc4f5491272861f65e8ab1ee4fc99a1a1024a48690f29e4e44f90b5842f420461aa65843acc508b4a43085e95e18642c878611d654c9589718a7188195621657cf70f734d6b0ab2a61b29490d2924fccf58c998872c254c9489b2562848c8a719d3ac628d71f618a2d4bd19e3644a4d321618a3085e8af1027b86990d2ac3ed2f51c2046c8790e2334628558b22bcc9)
(k 9 27 0xdaac88699a524ba97d13e33c598250ea3655927a31418a1d4a152447c5387519e3143353930c3157d16b0c52f5690a11c471b0223e9785286755927a314a38bd13d5d467861152142a4b0254c71a16031d3d42c5f97d2d634c62b024bc6789724e4e42844b2ac2d427cbd0cf1752f4a50ab1c633d4931a2d63a85eb0a0968686d2443340f466a7a144388e31d63dc698af1b22a4308ab19e0954d04898aaa80893343a88597a3646b8ab13e29c5a4bf0bf55481604979ce10b23e4bc5398633ca49c911a1f46386100f261ab25a47110e27c2d86911a1f49f86115933cc504a26e204bd0859127395508119a9486181c4a505b30d5915e39c755c40c534aac9752d2554710c32843a94d112216a48af0fb4f46c89488927a0642d845216738528c251c408ba19e112538e31ee27655cc294a2cc30d290a142c408508f72d61144094916c524610772a457c67a061a6524bd9691d649c488b518640cab0c681d4a52d44899e3489495e1125ac858309293dc12cc52b22d4614ac975204a697a1022f433cc5122554ba82518e2ac8697e14e2a45f8f72665ac578d310b2cc6187119a38c2e8c510b2ac152c099e03d244598c508a3343ec5990252a7ab08c50fa26c5f93b0ba204818f724494889081122b097d28e1225387b04bac20fc2d91f2b26442f4b542c2f477073102c685d4328892f42c91f20638c315910ba1f43d84521a1d4949d531a0b21f4312940caba8b52a417a2d59117e51c8686d1525c4448c531a4a4cf1b231a364e719a1c85e98527a2a4c9)))
(br 170
(k 0 0 0x0)
(br 133
(k 0 0 0x0)
(br 156
(br 138
(k 8 22 0x504a107229c284611612e4548524a128259cbd0754f41d4910caa38713622064bc9eaa212a5582f5590eb266b388faa226e45cf717e4bc5ac94871152564cd12c14417aac95112d710cc9863ac55d4f206be87d83923e4f49797139c3168f94f19a5ccb196f22e4cca1961075a8e9b87338419e2ac4b38c292a38a8ab220c29c9b1592ac29d3d13345c3152f0832447b8559521862d418cc7252758ac97e0a118cac96b34c5d0a9a0645c338c09a6194708a91665ac2f52909531c7391f13d2ac45ce31432fc7b8718ab4fc584508cf2a2978618fb3ac93)
(k 9 31 0x1372bcc31ee51c8c83927a4dc75384758868960ea5586396635c27cbf11634c29ccf3322e4128910a12c209618e498bf1b4334e30a2126b8891038b3a678c317eba89110e4bc044869421423aaa20945b42e439aa221ca09591c6228585476640f24992a19e19e2593e1514bcab0753840709261c24a94d6b4a387138234db53322453d071aa25ac6787504233a488e10e4a496a12a0a1544b53322449e84498e2e8678930e131c2e9520d325438caf1220844493d1c239c6110d0e647c508a71d62244344351f19e5a8a90b527a6383c8962e4bd05254736a6042445c9511f666454a7a2845c4a8ab216d4f4cc8ba1ae2fc114e31722845e90d6342e48704f10e1c49e86b3324496a29c7b8616940da144585990ba619a50f21c67090d1221a49688ba9216a558610b52f447cd713d1c21845e98e16a2f4d30c729c4f4a906392a7b8ca19e4fca48a90b51b43c88d0fa194b591f1ee2f4d28b08c22444f4e10ba0d422b8a19a0ea638d317233c5f881a7a244acb0a13d544c90ac86392643439966124a385d19a1261a530c71ad6174e28210e34f471473181564525c111f6644bc5f891434b503847954c8694e25e5c84587f0fa5644992d0b645c5f8cf0e65588696f19a0c340c758872862ac47d6f16717e5ac708ab4ecb51ee28663875b0a9f81c4790ba4fca90e31a64f89b91f26624c5f90318638c868a71c25445089f172694c90e2a8e2ccb88a383d2c2614910910f2ac83ca5a4fca084fc9124c649512f4c50791525045e8d327a33529))
(k 9 27 0x973625a99d29a6a4c497d18e4dc9486787d9032f494ac24342c2408ca664738948ac8c540ca8ae212e39c315031d45648192a14230c2e5511026686113d2a27081eea999e0e65985a9022fc3145992d102638638ea2e2be88188125229cc30bd332938544c899e4a4b592d0c251c758d9142204ab099ae24a4a89ce15330c679293341c48c9491ce2d53717129a868206b590d314e16941cc5ad491b22dac68cf0cd1e4318e70bd1565ad3d10253417a9e9490cd5441cce124e27c40cf715639c6c8cc886ac2678a893f5c4b50558cc9262d68f96a29c3096919e3689e87b8bd19e4b84f0bd49ca6855863a06a385a9b207a3083692a16a398ca4b494831ca11ae4dc598cd1a621a6288197225c9485a9ce36440ccf1612ac750ce867a9249cb53324a57d6542f41c251c4997d1a69e8bd6549495211969425d613245443ed6d1331593dc1cccf08931d611934dc5b51f0c30c33351914719e5587b99223e4cce70e72da5a4e11510e74654d1713641eeaca1a2a418ca98c728e1262a25e9033325a43114e3643ecc923e3848c9892d639d3d0970bf2d49b8c715645c6790d25a2a2b88b08f219e388678c721a5ad27152244544e71c21d4544208c725a6c8ca073544b18711b217a488eb25a1744f9171862d64f5931ce5c4938e12fa2ac86b22ba83c86317d4f45485e9426a45c859c508eb152b08c22c2559c1031cbd58454959156365291372864f46291f17a2a5b10e22ce4893f062a9e54c488ab27a5f4b893f23e50c7b8cd16a57d510c71862c2969c2256136998d935a6c4cb93f142384a889fa0647ccf0ab39d15))))))
(br 109
(k 8 27 0xbb89493325e4846796f12624a079425dae61cc3f8b90ce0bb5cc338b90ee698bf08b55c1ccb3097ae64e45c95735c43850a4e14e758142949765d4284cf24a50c5290b22a1769e86d14f244998a9a4e176a088790e14a5c8699d61a65f84baae1765cca72f4514a18bf10e4849793d14e494284d32aa17633c3987f27a2445f8ba42c5c5151d6504a6a922ce35c4892f10e22c9995739c1253146792e1fc25c8b0c91a6194448cd5f45ccbb0a719c3852704194e438b997243c4cc8a85dad64a4bf17d14d33c5fa822ce29c999ce10e20c698bf2cca90b9a862847099f2fe5f4c795121e2865c43994d59c4cd4f13354c34d390e72e25fc878b310e5dca98d331e9282cc930a54f487aae27a938aa852b0a55c998e7272654284c78b314a21d250da2e5290a1912a08c192131e53459c932ae5dca08e72862823292743424a5da921775cc5f8d70fa4a49c85051750c29c489915544cce7454af)
(br 100
(k 9 27 0x1261762a8a70a90e4ba8cd0e71745e89dac2534bb0a731c4ecb31d61664d8ba9034bc2ecab0bb2841cc932542ed0d09a17626e978eb1520d4ba8cd10e4f46105f9524f45c8ab14e2f4b0a5214f1542852136408a5342e8911551a53d2520722a8b92062842682e85510e29c668c20aa6cb0a2bc24c40cc70c717a40ca715e1ac53c4a44883f15629c938938ba5f9030c22845e9761614f4584bd14240c75a8a1a27d82fcbb4dc5854d0cd0e7254508d11d671818ce343438cd9294152a28930ab2ec40c5d1ce124334a115e70881863a7621c539511d62e45085d95639c57a7215625e08d104a112f2f44985cd611fc29c49a7225e3897621c2765497e286758509ae2a22fc9495b26e2acaf09d8d2604d289c97a9e81a49517a2a8599c61c66c98a07a0c51c2548d10c639c5d8b91511f41aa8a2442a94d2ea3644a4628e329a5d443942334cf1a72162c26285dabe54c2bcab13627a3f8b0b422c2ba89d90e216538810ab34421ccd1c633c738558af544334999422a22f4d90d940d25)
(br 115
(k 8 23 0x5da7a1d4858cf35218c9984b1266392514524a1cca103b942204d90e138c6b83e97e1362fc2a57d19a38cd10cd1b253846832a82484508ab1222fc4ccd12bc2ac538a92664e42294d10e5e84f4930e24dc204fb075434448cf12221c558a297a5c838c2246b2829e9450bb554978aaa6e24a3e89b9421062fc4713713b2fc2a53d2b62bc418d11b29985d8d929c1cc931f618e56c978a7434a50bf1b217e244228710a52e46689712a126508a917a59cbb054976255270a53426384887517e578578a53ec2fc870a735d43)
(k 9 32 0x2fc42c8188112636421cafaea10ea984926e45c2fcd31ae2ec4dc40c870925785d53d5342fcab142126978914f44d9672a25c4a084d8ab25e4a4b88d921c3984d9720c44f48112f3ec364a70628525f86c88a122868a110b0d66894a2a24ec7d9370ea4bc294d332243c205670d921c928a1097ac25d9661a94f422e9e9262e697a725e8710691523144ecb33a20d91e5150a72fc4e463b4a21a5154d0e267817e4084bcbb1b2528294613146797a22e9c843d6725e1f42f4bf2f217a364b302bd612f45498a2844a49ea9a1122cc578bf122529261c42949e8fb11638c4d8a14941332fc6797a644398e31163645d8d7166124388a142d8f0451521e46298f17e544a687213d514504c50921d433d752aa4945796b2ce21c52afa0691421cc6b9761426290b136142439750cf29c5f8812aa294b596715e2e881869868976224244c708929c3454d0f24e4bd0d238c628248a71662949c8c50ba38ca11520e44992a0cf1ae5d87d1662040ea6797221c2a84194a2fc4a95519d3145796b4842a49086d0ea2e41c87111a224c48d92ea5349299a14231c6b82797a17a8588b0a921c9084a41a88b1564ed0b2a21348a9572fc31c910858fe758598a91366685e91217e718328cd5f4334cf0bb0bb0c72ac5d17e38c5984a17a2a82ec5d19a62845c419370c640c598a119a21d6b0a914218cab242578598c70c638c5d84d1a22bc6787210e10e5e8e307233c598ea156284628b32544e417e5997a1dc548eb18e33c688548753342cc5da161745d5210b3254a68a124ce1))))))),
(br 107
(br 109
(br 99
(br 133
(k 8 36 0x16f13a608512ce25c438c5242998512aa16c3494122a48cb791325650cb3897132474439292a42464794e182a68a48ce2de938710f60a91fc988bd35423c9e88712e50ccb14712363d2d0ee11e30511027915304398670e21dc438d522259c9592708f24649ca730c614658938a1282305490ee604a68c32224b45f14d226554a0829a8e2aa51c439252a43d87322223c9f1111114ac4487728a4c45354725a32c3051d27a2f459d292d40a923cc116a132438d509732cc1831a4e12e6187b116878609290a74444e8a91851824787b09f4b48786517a224b9)
(br 98
(k 8 28 0x28ca086d0e616c53aaa1dc439790b91ec968ab0c11d46455d3422aab885191a1968a865a262be2692114214e5e87904589f13a3045387f32ca385094521a504968bd0bd51c990bd4945ccb08bd1d42843c9461424cd0f14119c246608f613a4b4d50a105093e5487b16a1043c8a317116732c2c9321528a84ca1a4ac928b91123885e92d485290c2942084269570c2604a097115225c284b50891ec468870cb2ac584bd03f2e43547913343c41c998b919635a3a24614e2a63587f4fc2845189a27a454cf99a25cbf96f09e12e4549f14340c5249ea9e16a8784b84555f5cc5597f24253c878a30ee9984392b25a33eb787b10648c5386b2664552902296a1445e84b8921c49089522a4cc3086d05215435b021573045c89126689a2213940c3c98125214e888672fe5bc14e91a7e0912e4519031cc524cb06527a8982653f2f505)
(k 9 27 0x23c40c6194e60cb694524244c4cc1a499989242af89f33e14e4948f15e53d232de24e246539961425bc969334e427a57a3a07132d4d10513e354c10a393d29d4321e41c2bc928551862e4c092b0a941c246658204cb49c9885d24a5a94708ea4e5389f8a920e51d730938ea518838a326c29d050369421422ea7219623a5945096a1242e8552621144f5050af23c4d9470994e4548d20f61424e8af2e61424b95d0e64e4a3905152494c109b0a7a4e4c43996a5748394521e23cc496d06a1142a90524a2a4bd09d17a13a3889b192304d504d8e250c999452e21cc274a917a4e429ca14b52905486b32c8293e50c2a89b274468c317251c9e86929240c578bd0ca254ba95723a4e541023d3d2aa4fc1785b2ba6fc4598955c278971335b48189faee63c4fa2218227cb5354910c92346182d4a18fe6085a8c621c2bcab18160c304814443044897a07f305290af93e28c575292e42bd410d509129c1fccb146548c783fabe8189fa2613f0b51fd1127a4945e8a1a5a184a08a941c3364acb68c32729f8c10f632c8397728263cc1913152358c793f0c15241529f99641c9e93a25a524c0931172252a08c924a11e5e93d0eea389f89fa5660ca097b0b95249e94717a40c898cb4145ec6595f1432be434be9132de4cc959aa2beb884f8af28c9e9072245bc27caa88750c8397f2664a431a3a0c655451d051562c29f8bd16121a2f4b793f4a44a49fabe2528392549d15)))
(br 102
(k 9 27 0x12d444b894d25e2ae8a84589707f24d3f29615693891a8e27a73867a3a43c1fc4551123c999922bc3588912615e3a8951333045a9430cf2dcc1899a8e554534e70cf50433d1d0733142ac2645c98a194bf9070f623c408b714250d1154c33c5b85ba264c4939510b911133cab28682848ca7899a1e17c2dccf54c4984d8931ec4b9431964bc93a160ab4448e8518af4ac54921262624b89050b91944d8891965384f5112e213a609410e24c4ae91d11a18a5082c91220a408998a73244ad210c120a594a890b23a5d4839390414812745391d18a5baaa14e156679552422844e95e1823288e9552a4474265112d4216aa96d2d24f4a897527232c8e9112628a86791d2ea314b2853aba0ea6489c8cf4148383e89351c614aa939454102a09525cafa11a3249c93114e2922269e89b16e29d2f2422d462915127127455051274b42dd2b0e71960828fea096e264978b525a33d0b09919242d0f12741c15e9e8b92422d49695d12e2dc27e5598a4142e423cc145458c454af544454810af0e62843d8b52266788b20e19e8785ca16888484ab2a62dcb88890b93051d5bc2ac264af04ea4a5c8a31253046592d2aa1828586b11224ca0840a2a132504b708f29c4bc408c922a3a8505230eaba89198a15e33c3189314e42c2e4c50af1e465a3a18a2e4474812d42ac328b721e1ac928cf1160ea5784794e14e5a85d0d225c4cc8d0220cf1fc4cd4d11a5049905b99e308468a14f433c5b9361328584bcb899f30a454a08570ca4853f1721ec5b8a3314494579928882e5491465c4ae90b0b916c3685591e1722ac5090222aa89210b913a6783f8772225b84554924254ca786d1155c4af4156109315e33c1e4c52a20ea5b81d96a16e538a0a2a39d0d)
(br 96
(br 133
(k 8 28 0x26627ca19250934a435859d2924a23cc592b4bc9704fa964592d07318f2ae0fc9726c91813d4f11127c969232eeb18998ae08b27d5f09717c11e4ba8e0974cc25c4591e3f84753314f1169494722a4c42992d24a29e9e92339c1524b84b91e318ab92f31e4449693d1168995f1cd2f22a1942985b07e11cbf85713d1fd3331660cc383faf62d44a425c8f09ea785493e20c63cb7ac648ccb0972ae44cb18e710624c9197f2961fc4e82f99633855d2f0bd23cc312910618c4a8250da244248530f613e5a8571aa2924d83fa461962f4c31934b413a4b9422922527389b22d271431864545488b25a24c979572e44a4738bd0b630c919331420fe8992b0ce4449796e27a252a58b92c22229892f0bd49425d330cb25e318b7b264b425e65841aae54c5e92d2a41346a8a7a529382f48f12e2a5491c319d4a4a79574ad0f)
(br 138
(k 8 23 0x5484b8918752524344e94615c358b923c2243f18a26c25d3f17a0be314b512349c49cb723a25a32c28ce717216c57d032221cc1d48d2e226c2041cc532a432c4b89341449cb727c2e44148d17a26639ca912a2d448894a1a578318e722214948cd50772222a5250d552ca188892e1ce899070e749c958918771264446599212b444af1832aa5c51d1a46a90728e39c2a86311e1ec618c913a1f4324a30ea2dc5c8b896a28e8685aa220ba40a520b755c918cb2ce2449f8499722e2578954147f)
(br 98
(k 8 23 0x1344689293225a4fc4c9aa4744b4b91792425049ca0a25e4fd6f0a25194712e54c348e127e4b4499450954743548e9525bc474b512d2dc9090f554172aa90525a4bc4a8972e22aa355532428889f9410ea47497a7a11213e889052468985c8a316e86828c9313e64c4cd2d2fe4944fd0725e13c24c8396316a1f4418ce25a28c4b49b22c1464b49343c43c3f96e25e1126a8a316a494970458da20ab190f12e4846a92f2e2888a58f625a1aca390512e93820e5493e4bc908570a924c519110a14143384fa3a08a3d8b88ea4341ecb532d29)
(k 9 35 0x14129a9390f11e1ccb79032e65c49c93d2a625c978274a327a1fc7392712e46851a862aa8e86b09d23a5c8a28952241d4af16a9984e95228a08619254a5e4ac9193208d1d51102343f8972743892b4cca083aa221274bc9186934a4ac388939aa224cb9110b44cc649521ce8eaca0a329623c9693f2de4f450c5b1260f42d4971332a44593a475470a92f457c3f12121e25c28ca918c12d15e9990f1461262bc4d4bcc19c32aa4443192328e4d824e4c9411aa739231412a4ae96e29a4f4a19852ea5843992d28a24e979392a62822252121e28289857a3a27e3a86311e48c9291138412e204b28991c25a88f06926c2d8ae9425145c8969520671d4b705b1965944b92b05b1943493e2262845514327e63cce8b728e26c95a4a0751fc53d2712716a9e8b720e2a4e70e70826a825c24651aaa1ccaf88f1425749c86939c4f8614e72e2b289d0971465c4398a10fe274869322862e44e89f2ba49c6507326c2d84f5a531a1b49999d21a0d6c295d0b61cc4797a0b52f54511d09096aaa88f17a0fea282eaca27c2082532c13c1b52713a25c5a8bd0e630c4d9aa2ba4f48e83ea8a5484e8553848922209d13326cd50fa1543a86a9721365084e85489725e2753320e43ca31793849307510d3846944b96a1c23589f8e6126af9392da06b44d27097284132448fe6242293124a2a4af4a41960da448a1a4213a5b89112a26c28c4d902142a386b1aa2e5271294ac2dc7722224c47850a4609d1fd3f08b2f41c439d2134a634af0af0e25143f95711e26ca388d2da3842292e40d05))))
(br 90
(br 148
(k 9 31 0x1811a42424e8a324e6445381d2a21d4b393f0b251412996134484a68972f45844910d17a738388a723a174888cf11224e5e86594f42c4d83983d92e225070cb31441d532561fd212c659c918432664442f92b08918c538c313e1744d8bd10e20cb712130a256538c528ca105396e28c29a908a713d2f4cb0cb4fc5952f12117a7385354b434a2b620ea14f13c2254317a4ac399071473124b5272841d5b126255428871073444868f217a8a833ca123a28c2886716e584388ab2a25c4224594e420414e9390f22a315610fe26c4f87125e1072049794731e5cc4f5132a627c3192e1022846289f0ec9c82f4a293932c458e64b419e408ab18a1644189b1124b49c87126227c6505d28c2f42f45d39ca90cb0ca2ac4f92b0f612b204b726626c43ca309d41c28d4713f39c164af49433c20cb71432de408c8a4e4fc284888ea5c442c7110b1cc1c4250730ce42c419431fc5445105b8fe1d85b91126c1432248124e328448cb2ac196a893d25a20c9d0512aa1649282cae2514a898a25a10e629520c8a966589b1ce224a68bd2a28693211211521e4bd7121a13a9692b1c4888a717a1069887d3544cc518a129649c4486a94e2429690d14b24e738b293a2ac30a8895e29e858c8851112194508591021c4990cf2a4b903694230a3f8810b72261cc8b12e256888c28ce14699896a4e2f29085b95224e5793f0a72f4e1)
(k 9 27 0x4945b99e4f43189b24e30c3d851534548992f4615132aa4f4c898109727496865afa2a63892742c1ad3108116e4c4a710b24e4345e9ce45422c4b84c9cea386792341c5189982449fac227c32c9faa21c44cd3148ca790f13325a9788708153439d7113212f43ca592717113a92887a5a1128aa161234548587120611221c911315549690f2a61221c92f2a448c48c8112b29e859511122e22752f594d514d48427a4c87527241c918e704a13441c892c229c5189d2846046a95128e594408832722a48188b15641c51881a2a1ce539723144f487827d0b0cf18a9792715622c3f85b93a50c9907313e22c3fa722921dc96a8e25a538979461342ac9fa0e25e5790317a7083289f12e4f4658ab14e20432c678c615651862aaa25e3146797226627c4589724e1c45c98142c434519ce2660a2538a915627c5c9aa1722a45e86aae233c578ab07f60473a2a8e87084cc992ac5b8a3206554a183d94e1fc3c84da2a0fe0ea628cf2de43c1fd330ce4bc9c8910a32bc6194d0c52ac314990c6266539720a71130ec8788b07a28c810e2134af89b04a4e4a192d18a1cca10ab92f0ea1f44587b09a44c55897122284538b9314a698317a2045baa613e2e454c678cb2ae30c458971cd0b04fa4622a998712a62dc8390b25e2ac5194f21e5544589735511))
(br 84
(br 106
(k 8 24 0x13a22a5044b98a2065054711a18c4bcb90c52f44cc8a92613a928b0902266c088aa6222a5b818ccb25a2f47394e1134545394928e126b089b29e54c9592518ab8896896a661154cd4125654d6f1162662dd0f10e369966292f11223c4392d1562662f8b91160da938448a592622ca306292d32ca994543c9298913307e49c518871061968792b2dc58473a8e0933144584124a4b8224612f413a498bd24a1a42f50f4c41b44388329d29022cbd2244989d0cb43c25e658a7314314339220c54cc5f14f1fc29cc909118a4c43887f08b3249b172858b884f8b710ea08811922e49690313324c4b50f0cb0892dc9284f12a3149595312e2ac611612f4184a70b71024949c94912a314a38714bd1d)
(k 9 37 0x27aab97a19c4388d13e4b49992f1251163990f24640c3f88901cccf25ca74cc4388304a40cbd2921069683113e22c87ac21a4a187f1c239c2f49326411e9293a19e13233d251125783985e88f195410a095e55849d41122628628629035144a462a4a225390c524aaa8628931122045781b49933c7102644587f0ba3844f94324d2911e18a509031ce2244688128c4a45192715e39d1509498a40c96a3a22a146929412ea2746293911a5c82ac4e99228c9505190f0c9484c52ea554a592512a45446894a3a17a9388aaae524818649ce13e5c88e92924253c5588f22a51ca088b33c4a5231c28387088113239c8e94110f2f48a82e5152bc23c9506b24e5584a8cf25243c5791622a5196e08a10f32497a8a5f4b990717a23c53822c42d253245789797a5bd3d11213d49422d452f24844e8910e24e44f8ca21e4bc2f52513e2dc4e8c95c442d550730ca4a84949728a49c448952ac4cc4e84f89742cc508913273864a2a1334bc649231ce524a790727a5bc9095526227a4a91512f29e59c5ba1609927464a4e1671948150418cc08389ce2051d0712824f4ae8a312d07e5c42897d12e174508692fe2e28e8a7aba2864cd9d3144b4aea261321a8575614544093112125e48d070a598a41c1a8e11024f4a1aaa21e22a3fb120e60f43387f1161322ad0722aa285850f1611949790749424c5798d0d643c9987925e514308cf1922840c95049313239ca598915e20c731674745388f1c2225394a4cb))
(k 9 34 0x1fd432460c54749686a93948c7394129a55c2793151c454a392757c50c9892618a44427d1d13a39c2b97f4cc41c41d2324e52c48d0d0e64cc5f133133222524a092129a26c7088d12aaf91e18a6584793318a53861a7a0fe6249e9270ba948710d60e47392f07e2ac2389927a3a88b099a5e4680ea989892744c83f1565349b09d133264e112221aba84c83f94649853a3a4e4a08709410fe2344992123a5d4988ca0ea4349e9121262243d9412f4156648a12721c4aa85ea5232c29c489728880d6b28a124a2349181313d4c4a093a2f4b7086a662dc9516f065a862ac649292429393f2060fa4988f12954c2dcb92e2244a48bd41455c2565c94616e4788903886b126ab933274948889ce2221c49389d156434911112ee4a49399b0d239c4f89d28227a64a7e0e2434cb12a8a8328b2894a4a4c92322224ac0888a622341d45e89d2dc44505097aa2504a98929321945ba2629e4450312920a2dd390b7454cf2bc0c7a524149393a54c7391d11a24a24a678a7112654909752822548ea5e26caf17a19e888931022443f91528e41c618c51aa4b90b))))))
(br 134
(br 145
(k 9 30 0x16e2aca684f2a22d45789d0a727c2f4d91ce266534bb27e1aa30c578a715260c3d8ab13a3851b09396e2ecc509f0fe8a88a8631266a9572e48d97125232ca686a86a89318a4f9821824e84f95622a204b503d8ce24caf0a91aa1414cc579264b4b7057a6640c549c20cb4a44f0af262c885789293e7387394e15e2ce494c12f632cba8b51723145592d292644a89b205492640d3315e1c2628e747440ca68e109e5949485b1563649699f20e39c5b9760932aaa393729a4a46391b17639ca09865185b8969512e28a8b50af2f428ca71ce3848f19e28a1c4385751ce30c2f55105b91232ca8a9a16ac4849d1d5845c8628b73243d8aa9272ba5f4c98cb0ae624a69a52ea1a4b087b0ca3246294516a27c619820c5324d90c127e948a08c1189254ba94d16a266a49271b24acaf94525a83a421261925786485796e6793f0c927e39c98a4a0a240cc113341c6599a2ae252af93f13f49439d4d1b227e5d85d96333c614505732bc33c9386c97611ea38a31274b44549faae2ae578b75851302d4608b2a7e274898e70f630d9312216a518e626670851a8e2dcdb846c6789f16a494968cb4cc2549295e1265182f5333149889991b51c28d5d2a4574cb91327e39cd90c30c5384648999aa18a8e86ca629383a8e115b204468670ae4cc1dc6314e0ee5b8a9016d3314483899a4e16e3a85353346c1453f077314bd09685b3544888117c23ccb0488a2498a38b70be49ce70839cec484cca90a9514248b513a6786794d1c2908255331335948d95e11a5c846881364bb067902254928b524e364264c53352f)
(br 142
(k 9 28 0xbd0955949284f2526092e2f48d9270f628c3b89489e6a8648fe1531fc539712821ecc084f55c304b90932ac2f4c312f16e41ca091b26e49c619962f212694a420b729cb50a3524146949ce1462e46192516a39d0303896a3a89498e0a72d5510b903d2dc538c316a6983589527228c658650e22a46092505eae65a8498fe1964b98919246caf03054d26e644a497116a5143885eb1e56c61a5e0c12f454a421714bce70e71aa41ca78fe17a5788397225e4cc6a88b2b624ca888d3844cc6aafa11b2a27393312643ca3073a5e5145c8b50c32f46398724e5442dc73a9e1e42dd3320624d472ec224304c68b909a1e8790c712a2a4658792f42924487912f2a46389f12e6a81e9862641dc1e4a917a2640d1210bb38464a8a14640c3494b24227c4a8791545a98a2f239c408bb156668668928594628b724ab08ba334a93225c43a866929264335510b72f43547d0612341c4578a712e27c399212d42f44c9722c2514739810aa6482a4b71767089994720c61892a06504cf)
(br 102
(k 5 9 0x33ccf46d153245049908a9ce55862ac21ce2dd2512f41c658c1)
(br 115
(k 8 23 0x26265d471362d41785ba5a28e3f97616e8a88a926112898548bd324454af057a5e4e865854a5e3545d8b533c25ea085b9c24549f90711a5f4648815ec44d5f0cf1c2a6826d2f19e9284094720e6048d9b214d24a4e4a591b25a32c408b71aa988a90e12ecd8985112274c8a4e24e352494d920e4e4d886730a354708a39762bc258935442f41c4bb29a3252102dcb552c494c93260d5545272823845e88112e14649ca902d5514e4a6b0e11233c5e8a713a25c64ac625e9f8548a32ec26cd913f0fe838a695548529)
(br 148
(k 9 30 0x8b24cb713e4fc9389b14e09d32c3695257ac2296898b093a22ca6897982498af8fe64849899a2620c4d8c604f8752bc4d8a73247b12f25c25d47098a5e18ca397634c638b505496e31c5a8a71a4454810af11a44c318c73640c51aa979814cc2bc6d176364639565441aa5490f0aa1244594d2d2073354c115e34c3551318e364408750a918e304c48d3176928c50c12d4a897a1262ec234d930c0e2628bb1822e43a87d1732245a8978af2344bcd90629924c85c9025443366ca8e0b9324630c51aa2a4a89561822bc9b98924e16ca88b528e2ec6996e14e314498cb30ca307127e504a88b518ec881924f85d312266aaabe2a49b861a4a18a4955310f5dc44cab20e17a2245485e90219662a5e29632c2e6499826a83552f0da2745185ea96495473844fca7967136264449970ba154618c716a624a5927054d6163c4e99533a6246185d1967084bd5316a22c578c71b258c9395526e52da709fa5ecd86a8bb17a52c459152aa31c83a8e14716e979892c654d774b42aa9994126e4fc548651564bc5c8674c93145e92d4844e499941062965584a79710a932c2bd4105d2ec43d2d08d3842f48116a9785b84fd734cd470976044dca38af63c2344d951364624408d9192908c794758ccf)
(k 8 26 0x17a354a28c51212ec9b8498afa2651844d5727e64cb195113263c9b97f23623cc494d254304629451562a4ad91b3243d890986226968a399e16524a2acbc871194d094d2e21146288789b1962ac2aca3051952628fa2043b87311321e25c931275245185583a32c5c97618a3055f0cb09f28d4d2a4288549025342a5412be2ac368792e227c4b8c533cd509112a5945c8ea17a5042f4a92bc1266a8c128e28c5b93213e0ca5493a0891653045387118a24c5b94513a2e4bb30c2f48d85d196494388b9147264d90d924a3148d86d1025745944cd25282234a90c5354618a30a351c3548f122304939921472ec2742ecbd13346c878cb11e2668996e24aad89f0773142a4c90a09252924fcad96f13e6289712a23c5395e18a3986584d96e2646484695e314cf0c51ec314538810d233c6585d8812f4c33841472ec5b85c99e6a9891322bc6c89d18a5a8999a697915))))))
(br 129
(br 115
(k 9 28 0x2a209f18c455834cc9f84b31e15e4551b0989926786a8e128659c5798f13641ca797d24c2aa9985d1525145e8bb4844dc8d88a8ba9e84cd152fe5742752711b53428d4f15b5146793f05d51b49d3d1454c446ccd0bf8fe4f4384c32629b89ca0ea3851cd54b4928a0871354708a111a2f44c8cf28a9994924a4b41fc950a346c90820e7099e1ec4d9412a228c409252be9e85d89ea8ea184f94329c2ec5391b27a454c111b3342823251b2bc355274742eca19132364fc33c8992d4e49892554c51c8e8b922614346ca795f13e54489a721722fe234bb49c21ccd15e27446d1524a28e9889e8af9762e4a094928a14698851a2627ca789d19a24a6789393735446d1d0d54548112730c498305374850509525a4e4a990704f53c264494ad10219ca28d526246ccf11523c0a629c67aea4f85c94f19e6c867a422429385354f33e2a45d52732259c9085e9c21769c847aae29c484cf14d495330950b3aa2669271c24e46a8674fd230bb03f9763043e86720421c8f0b51c25183f95107635233986335371765943e9152824749c94726241c9193f25ac786c93f2862785a8ad0f61b22eca3132a786194f32e4fc54d331cc4dc54cc317c4fc9f0bb2661cc930499822442448d1765784d8538e6648364ad20e48c4849f05a8fe99866a7e2644dd470ad414234999231324757315e0c6a784c95f24a594828e20ad51c6d2e427ea894733c2bc648c31723043e8b50bb50c4dc5a898a7e67c519b211ecb89c99e0bb4fce108f13d66d4746c182495051335d44556712a33c5a91335511)
(br 130
(k 9 29 0x28d2b19a1ed1523625c279311323045e860a7e54c6c8d324e2566297f08b2c22f4698649b21d44494d13a192928609460e21ecc51250c14541c51d2a66a854cbd54414e355472b42f4cb27c2f44994d2724949094912124a28456abe25c658cd1462748f08e93e484659533841464c434d151aa5346592527caf9570c14fd770929270934ac90abe29caf062a4a5c4b294f29a5249094523a5049891122a44cab91b60c23c4fd2b24a60cbb97f24e2bcbb0c51813549388713a2341fc6a95a2f41726a8bd196608939b21369f86289e1b2538af8bd544364cd06399246c469511962f8a495123c0f69b9492624fcaf0a73841aa5188f09e59cdd99310e32c938af2365da4633617a49a7a07728c08f28d232365fc14d533365dc4dd8315b12c48db10a3594bb15f55c4e89188f0bd4fc4487712a274509b209b91e8894913a314a092b23a59c9395f4f41aa518c118e6486a93f1822841423055f1224789fa364f4bf931123474c18d32825dd1505ca7e3165d87f1923546998313f314ad86ca4e27811ecd831976b08c53762543b833ae60ee6a8c91154ac4453d17c1235843b92109644c888a24ac3549598a1b29386b27c48c9f8d92264c49091d13e499862724ac9887091d2b44e57f1922e42f55f14519c19d672420fea789f14e17a578578e20fe9285caae2723d8929b211b2bccb139314cf)
(br 136
(k 9 25 0x5788998a364658d32364dc638b51431214dc2869099f364958c71022e4898b0a7e4f8a38b524218a5c88123623cc894603d9821e4438b55d4d50bd0d52564fa2a28e15f139354708c551c7f22655c9b97717a4fc6c84f2fe2bd670b928e5d86c99a1332bc165384629265d87b1b24549ba7a2aa59c4dd212e62b4c891b25628c9f89fa7a3345794e0d54cc988af17a13c9092531e5fc63937236c183f83f89f3642f46a8c13142f4870c5644368ad324c88c52e22044d8911822d4638bd4541aa46c408b91222be6395a304628b517ab38314c917c2d4e106a93760ca98c723621c5e90712a644bb0e11155d48f0b923631ccd14729c46c3c827c498bd3251512a23c5d8e12bc32c538cd4fd2313f25a384a884aafe3142e45686714629caba362feb397723a28e9586c8c548c4f51513f41c31489851a2a29cc893f27c27c5d8c548446c8ab066186689e8a899a3f89912e1726c8c918646cb284096a172628af93e2f4538898669725789988f0c54f4a092d48427a614b5242324628a795e7084fd13354cf)
(br 142
(k 9 32 0x9928e67a3650c1463f92606a946a389b19a2d4a9a6612ebb92514e3042544ad831822d44aa6622cd518a514c995314b4b425d2129a494538cf27c14b51cc7840abe60c9f5fc1513549f27a54d870519aa6386799617f51c3154327a5e846c25cd51fcc38c714e4946099317a5fc65ace23633829c52c9f1c24f492a863d833d1b30c13928c6354f3225d46592b2a6514508fe31c4c83f92a1722728a9924844e4c517530c5e8a706733c5051b19a495230a8a8228c4c9651024ac6a94b2664e4a193d19212346c9e8a7a664ac3554351c4f053d2318e4948d9432fe2646487b18a186a38fe5d46693d17a2be4fa4e11b1962ed4f2a62545185da4660427d5518e5785e8a89aa28cc19270d548c5dd1b16754c385211475fc6693d15e15232c9585c8d52ec5791b14725635851d1b4f4668498e66786a98e1764544a8a318a618618d52050706aa8e20e32c929392424cc5a99e09ea92a38c130c354810cf196354618c71462d46089924ebe86aaaa0c71fc4f12b53c33428cd50f629c2eaaf98631c60a460c548ca389b12a2046197a1521fc24c678d517a1ed5f0cf146a784f18622a638c132557)
(k 9 35 0xa78cf2be28e4993319616757c152b389d14d0890a20fe55c8129a24460abe27457c3f8ea518990b91ec60c24595314d516713cb88a690e33c30d2104cd495342ed3931e5d4678aa8c3314a092d1515144cc9515516a5d44c8c50f630c4389e29c6084dd4f23ce119a918354bb0c32a2204a488d12a274549413545054f0e2519312e22646794548c458971a63646686198e15f48ca59820fe5a82ec60a4623c6c89199e52c9e9135343555314eb2831421ccf1863552322a4f4899252965e8a38678539862ce5d94518a304bc85d92a3543353311e9191527a52d3f0538cd05755f24a5049894646c838af9b2244454cd0a34842724398e32c6293f06929c7f0931424fc908d917c1aa4846386710eaf8c122a6182ce9f9b2278548cd33d2329644cc92fe1260f633c9b92d17a25a7089548c9291324e578355230af95111a13d2318e264524c51965a4ae94d20e13960c629924b4938d928c988bd14e1ac678af8a690715299891a4e29c9b8b518a9086c9150a3354538cf26649d2b0a7242438485232624e59106a8c516a4852320e2746c94d2fe33cc198650c5c4a692d29264495a4a28e8993f14552c9f)))))
(br 99
(br 97
(k 9 31 0x4a4c93642f9812e644c8d907107504a39570d905f4f48286915a5eca08b7a425c450d2b16719c28a16494be98310e414a093127a10290a160ec289290ce1ec4c91b2ce4ac8397a11e6a8142b29922f45a85eafa354aa98f2728789494726e1442e88107e5ecc79572fa2245d8bd1aa34d5313127a4dc55d2b0f65fca18a327241c8da9231e31e5e8c907e55cbe829a8e8e84142e9b22eca391d1aa1aa858fe1250da2649c93d23ca994723a1ec3391b20e3b82550b2524f52d11507f4143252120e16c3b8bd28e12a6a9492824b489a7e1051dc524a117a3644f8af95750c2555306a89917ccb939136958828d91fc55c9b88f48457d291211464a52d15f32e63ca3ace13e1fcb99531b28982fa0e0a10d92ce53927414968a6a4222a89889a8e9f82f882890a92479071b244cbb48c326b696527a5bcbd891a2a27a59d0b07f12a4f45192150c1fc53a362168989e86b4ac2e4539154fc106478a1a7e286bf8d514617c6c90b2ec36436454d2529c3586113d306534358bb5949c84f4791944952906b2d459c6c90e3542eca31434fd0f07f13729c59c9ea1614e9187112365c958b7a8614e9faae2ee2464789f41d11)
(br 106
(k 7 20 0x15618a51915444604cb17a4f88a8c654c3c88897625627c8d96513a438a3ade42c2b4538b515213e3c8770961a4268631fc48c43a7e14e22a5191e1962aca98790e244460cc1216264348bd11e949291fca392d0bd60c51d7d2ae1dc409532662ecbf96f21621c24485a228983a85594e60c3c9130ad42cc90ad09f29c234ab0ab2ec27c5597a079445290812642f50b0a717a2ecad91b0fe2be8594f52423ccb4144cd0f)
(br 100
(k 9 25 0x1272b45790f364364ab22646c4693915350cbb85b0d22260c2b3a2a28eab8770949562344f97a1561b228c9f27e20c8389b8f643c8d92115f4f421d1344411551c939b22ac3a86109b9b21dc8990f2364e43e8d62e4630b3888a4244c9e8cd28a6c87f1152753309d24254841a3a1294dc8e9272ae4e48d92509f414958cd22a4f4bb94711a2a45194e13e07b15a8894e21c9384f8438538a24a51126c4a49083f90e46c83b0622a2b85394614ead8538a320e624a98a789b15c9089f2841fc770a12742ae4a45e91359c9593f2425788a89f13a9985e52709f50ca29250be4fc5085397a22a274af0a38f6828c793f2be20d7b0af03f8af1eca7a864fccd22629e2843894d24a624d798f13257c8d85f0fa20c9f90e6c86c87524a5d45191328e29cab11515629ca948c0954f5110ce5fc479331021f412a22d110630f64148f2b44888898119a49c9907b2224849f14328464d2b13a15a55cad09644c8b10215c338712561446089107e13c2f87d13e284d91652c629c3389513a4cc898d61dc548a38bd14e0e64f8c112541490892a4e26e338609521b248c60877142ab8ab9372de49c48d5d15f41460890a664548f26c2264849f2ad0b)
(k 9 26 0x336a394f2a64c8a3ade2b43d8cb146474448a49371270da264cb0693144cc90a221124a92b0534fc4143e88910621c5a93312a4d84c91a2468e94f0c54e4364a327c504a90668cb16a454a48ad6045dabe0bc3649496f2bc8388298913e19d4f082a9e3649915a1ac998a717655c4f2de28e27d4322620a5793f11e23a1964f88f0f25c49887510e44c908812662ec8aa4a15a264af89f534414b289527a44c6c88f30448d0713f13e20a5587515f2543c8afa4244c2d48988a936a183186c93e4383649b182358468d912550c8989723c44c559762661ac538bb3062bca491d22a51c6584c8f64f45598a0d628e3d92134d1121e11350c6983188732c54ca39913064c4939231ec54c92a0a2fa51c93a924ac2269b8a60f632d210d3161204bd94522a264968b1869a8e9299309648c39891aae246a98485570c651d331474444389197f22a13c3193313e5bd431273265bcb884b26621ca19234dc61429d3d24641495121031916a39232ae21c5d93344c8f0445254f4a49830b91a6a698f26264431496949088a869e9454844f45da5613754c4b1674cd0f42cbd))))
(br 94
(br 144
(br 96
(k 8 23 0x698888c30aeade5352f1a656c27cc91c22669192a0a723c8789f08a284b0a1624626eba90b2c246d1d09527a42c2883a8fa204551372ead292908342c949165845089f08134c4f51b15e1cc42c970a756c6853310b1745bd7d10b3644f46ca2248cb503990b54c1cc4d176474b0881252498a9093098afa5048113e3249f89593723634c9f9b20b52fa4f50b1c232496a5208a2551d0972362ec3b8894bc584252859125b84bc7348d4513310b54c09626c8114244c34873192478a905da7a708af27e2221d4c30d927c42ce71615c5250a193e11e5d85d8892b42dc3b06d28450c4792713e494d89312165384a9261a61f84d95e14505)
(k 9 33 0x48c8284d9b218c6985798a1366790b12910f0b934c43c8136434c6111b2846785098a8888389b04a98a20c708a146cc90d344c4d86922620c2795112a12c970691f42a92d0a21cc4bd0f0d922c8d8930f22e4112a29252a442c948b924e2a52312750c50c4154f2ae57c8789324e42da10450ea46c5399206d414af10f1024a496943126698524979021029488da46324499c217619e5a9250c6254938d31c28385089e94e33c284928952ec49975079364578585252e4828708b526c574709928891e11d27a57889aea1126786924a21ca287911e254408a708908b3842a4cf2d40a92d48b2625048894d25e48c99a1620a498628b60f65088784a8a110624c890792048888f0a11d4314828ab22c514cf0d238422c3ca4a14223c4086b10e26c558cf1c25a84a95e1611125a9252a4bb12919e42c538a11025c8254bb06942c9486b15e1c2548b90752242250534cb707912e1b2be8af186216678938499a68292306c8492540286b02a0d4228650ea5d849b1215e348318829a64085ca4a105312a29330ea1a4ba9252842ec27c8b24630c4083d156184368a719e1765b8af1361544a8934444cc8784f15e49cc90449765d4e10be957514979752462ec3491d02a0d4a08891925495a0b722416e21654949174b0a8a1122dc509020730ba548949425a85a86a08105d2dc3b86524623c1c8470d65aa9a12e4f5110a1152204ad04d2c22a85b89312e23c858ad0b5092a292a1452a488aea152928408929527084988b32433c948490ae4944391116e628204972ac4b49293e2162fa9788596a28a9e87092a4944bd1108f5d45853326e2226291b34ccb))
(br 149
(k 9 30 0x27c10e6189f4fc8d8438d31825ba5210e2dd1d11d25449424caba3a3848391b3365784f90f15e88852d5328e182444b7186ba824c94a964fc8d9110c62a65d9331b2678ab04450f16a19cbe8d318263ca09470d6b38b719e858548ba544a18c349443cb520e24464833d291863c91d0b7176889271b2222698448c92ca5cc8395726650caf0c4a224a4b09370a25bcb28c923a1ac730cf10f0e634d5326e44457a3619e3154113738426e5b9561425849b91b122504325070bb4748885d9a62ac7090e16e42c95019c632be879290d2234a08771123843591d0e6608af90712933d3f06284995754c2dd7333d474f455c9fa4605150b18a5756d34c838a72ae2a45a93f0813842a4cf0913243151110f1366a85b487a164dc18cc30821dc448d53041cc568810b521c5c8950c33544dc9498210e8e86a48c1aa498499a626c34c8710f2d42a557192305530a907534c9189b2dc21c5a82b9a632430c7316e8d83c8d30ce1dc2d9232bc2b4244d516e558578b492515a5749f9450af3652916a1266083308708724cd30b289524a5d44f9c316a525932f6858328730924dc2b94b1922047093f16a46c5689f19e3c85b8c60ce618d616a16a284514492dc514ad2622542b4a987e16e5784c50f21648c888ba15a5153f06746c15c6185b87a21eb78932821449b9232a663cd515d16512aa298219e222338b71acbb4bc52c364d309315657815e49a524dc559232c629cb70912c6364bb04a49f32e5ec488670ee2ed2f18628a9f93728e13e3292316e204c11431224449f98a2869385b8af46c50c9396918a1b4a78b713e22cd50b716f4bc4b9810ce354a18bb42c15a2c65b9761aa4894b1b2678578b709715e6092755d05)
(br 159
(k 9 32 0x5a8e1112454a290f1cc628bb19614c4199f286644af8d54a4618ab1264b43651115351c252738e131e324879111562bd0703c986939330bb28e9185252325a4445a95b18a2469986ab222bc28e1fa2a5bc4f98f0a7324498a3a8a266708ab2a64c44790f25426e9295f28e2bcb297328a2a42d4608739c216aa395f2c630c2ed0714536462870a229484591b28a28894a6205133d0f1314542f688a5a10623673a4e20ea18879151c24982ad534cc4c4968e12ca49c954f4494176709aa2a6a182bcbb0ca55d2312736448c9918a18665888a3615267a2628a4949691b1562864987912a24450cb50949aa879272260d5305110a748c3546590e0c215e2d89190e504988494a93244955128e5342bc912222d4cf0910a933cb285d09b18455929246284a88e122262863cc11121ac6798615e0c64b8c917239c5148d0aa46c91861a4e222558c536457434a35493594a189518a49c37649a22494708b50d29aa24a4792930c6954506ab1e8d82d98f18f4f4694b528abe863cd505b33c690d515c28e16da50d563ce70c5b1e142678811cea986a8e122231e47956266694a4a4610222661893b1e2665582e9ce2faa98af0d524c91891a8641d4d0e120e1c26a8a90d563c898af95a0c66586a92618a91844cd512323d4721cbb4bc26e488871922e45097b09133c4f867252236584d887d13e2acb78932c651ca188b192a286795e29c44c929292d249ca18b604115e5d92e0c126d570bb11a5154912926429c2ec4b9822ac308479221e42ac8b17227c454af1451272bc993642242464d8ad2449789711516c929692ca11294848c9149c304a89110f25ec490c129c4f8b913255cd50578c929c8a8cf1b416c4c8ab31505)
(br 174
(k 9 26 0x24a4c449cb71b57b31a8594509755cc10892041162d84929c30c6710b20aa7844ca192e2dd2f12927a8795104da5e55ccf10f0929524599224a43c1ac811cc3244092212e30442c9f1921cd150a2a526283550f2a25249886b20e53ca694713e09752d2912a4143548f1314549312f444305230624cf2a4738a3ada4dc2a4c918629e4a5272a250c43cc529a0a94bd2308938482853a228d861846d2916125ea394321627a4bd2522aa283c9020e746c951264449181acb7a8a32c88925312828204c349c494949311230a144494a5e246828b7a6e20a10e91b4625e5ed2716c4f450c889292162dc4982da4646ca9a5e28a3549495312a29c4588326224cc39232c64548db0657c16c4da0a20a9398212f514c489710224c8894724e8984bd0b0770d670888b4615ac48c4a9e10e6789295239c8392304595ab384392f32c6085692f25c1252226a89e23c9b0cf11e8288d8ab0ae1a48394225e1e49324453429cd513126e314a7a5249424c9795a2ca9e892afa2542583552f29e888a7a0e24a24d670bda5e60c4a53d22268d0b43cbb09712f20e414444979272ac304e712f48cbb08591e4582ac4988b23ca7aae10b2b4619631ec4bca709783ba2248cbb2ae53c45abe22219c4b86b20e6789190722224ca988b2e43245390b32a614498c292a59c5c91343c33c29c8f24e43c83a9609122ca191525e2e4619272462543993e314d908729244ca792729a2549e90723643c408750932ec508b91522dc5144a5252221cc4094b0f65d44f89312a70894a6e11e2deb29850b7514a99612ea09f1b4a28d921e21c9ea4a1b22a44f8cb1942dc4b14b25a4989294726254d110b74150b04a88927caf94f28624c5c91b10244483a2a314d3)
(br 169
(br 93
(k 9 30 0xc34bcc8857a26504af947246414b18708ca24a85897a6628ea28204c343c2369794725a4941cc6511b4449b95f21c33c5590b28ab488290f12c1a65ec88a5e4dc8790b53c444a69262044788323642c8996a21cb888d12658c2844948da1eb28ab0b52a423c8988711a204624a90aaa2825e39c5491d2d496a7a5143094729e58c85ade16a0aa11e3c8a711a508ab124a088788f1365148b16131443d690c5a7a0f5330e12bc1025a8c5224b709299e4dc63d2f1262bd670535112dc858a6a26222c49670b71743289b15e364739051224a8a282992353457d430954742850f073114b0889896a5e9287395e0254948d94f1025bcc692d15e24c89a222c642c50d45414226969111c2284752b423a8791b2c251c888452464dc51d250811c229a9194716e4dc88a5e28a898a2a0a1ce18c99ac66089b90f2365bc6dcb499116a4789509896163cad88e95a11463d0f28a2c243a5e2ce2628d90f53c1064a88f4ccd5)
(k 9 29 0x32836897a1e678229260934a4d508726e4f4b091250491894a8e19e192498892c6998c68cf44c43c385252824c4b097513d4cc55c6b2268585b90639c4c8c30831ad4b29e584a19332222fa27a888e60ba1428887d0d227ca784123a21c33c9925c33cd50a592e43d130b722433d0724621e16e678891c248d1b09191b29c558cf4bcb518925a4c41c94d0a72048388906b26495099133504c505450b28641c888634949690f25e24c898892461e48d8c524482850d0f25e30c4a47316e21e14e9792608f4dc709c72e6524b28d52be2528790722c25d0504945322c999ce48c29c4992f1522dc4491d24643c3baae13d25251d4b12e898a189194e8d9822160cf42c5591643c29c568c125a24c5a93328e41ca79230a59162789512943c439362ae14b42c8b2224dcc090722648d5f055d3326c6788621e33c610a712527c318432663c826c53a1ea185c8ab14e6282786089f25e3e84709f14e4c83e9362b4304d987625e318859261368389498a24aa192e6c843c45129126a691b24a4dc47897a2612ebe94111344423c951291114bc6293736424c628894144cc9e84b1b2738c08e726e44c6c92919e4152312f222538b789499e2824bce72862de26ca71c22ac5b89312916e6283152f1ce8984794b2268289eb0218a5499257828e5bc30c21d2f4f4c08c5364c2a2212c40863d1d24c4a94b12f09f21d051452a441d331293844a4829122965b8479b71125dc40893326414c096f2be4f48e9112ce29aa790f42cd3))
(k 9 26 0x4dc6794f15248c7929c812648d8c51b233c2a5232fa444838931369788d8859154dcc11112664f81ec4f4a71e44d89313e2684bc632be33c8e83cb42454b3a8a1114bcb903ca5e6a84c8d341442d4b10b24e558918d312324caf0cf14f4144f89195e26ea58559261c26a85ca1ec081a6544458a933e938b2a4a43c5391508a92509651c88af61a6c78730a743c53c8b25a9ea1612f444930b53544bcb09153642222e8792c667c4f88b3225d44189325a5048a8d533c1a91aa53d2f42c8793d2be22cb19372e234ca092d236a5897885a7a4dc449072e650c2254d28a5049691b12643ce108785ca4a858cf1aa4386786c92e4550515e12f49c8d89f20a2bd2323c29a9993124e384a191b32260c42ca396153c5784aa4623648c88885ade2368e8bda6e11e9681a4c1ac2928c505d0db89e919255152f09191123c494889c211e8d91d306558a194715633cc18cb22c04d18a4b44f1561d413c89089544544448692545ec9b88f29c49a5e2224388b0f268cd506b0d96f446c8e93d51423d1515e8297614724a384bb23a23c6085cc61a5e20c458cf2c65384d9b224aa1847a16176af92d13d13d31e354549334bd2706aa4e4cd4f09ea8e4151514727c20caf05789e11229c2ec9b20e9785491e614a789f48ce7))))))
(br 144
(br 64
(br 130
(k 7 26 0x126af9b21a4c08711129490b1422be5d91d0c14444389719a0c62ec2e44e88f12a2846696e54c9f89f9267385ccbb1ce25c6c95727e53c3d8715441766695a10b49d8b032aa239ce10c92163645c88756c364474e721625c568a12a24f8658a117242ca994b1ce1c4ab87b23627c32cd912e29c504b733c2841d46699ea482dce713a4c49295b1c26044b95129255c658a119e36811ea4976364ab0cd1262ecd3)
(br 146
(k 8 25 0x4bc42d530c139c2dd3313e16a5585a99e889a11d42660ad5f50b2aa4c4389822682699a0a49612d511195304669513421dcc48722ac5b96a26cae8cd0ca0e45187b1c249c98945292634634c125ea68888c20508cb0ca5f49b8a70a72d5b30a225c4dcc10d2976cc87b10f42c30a226853d13305aaaa305110c14bc54d450e24c4b08cd0c25357110b27a54873897996534c90e70cf32c9d067aa229c8586519a4bc43888a8628c42cab13a2841fc27d0b6143249b0fa49cd9)
(br 170
(k 8 25 0x2c2aba16182708cb04d2a419650c958872963343988b17225d0b2d457ca084e8454a44795116a42c3b9864fc24cad2969493f1525f41f98f0551a4c08c92823345a87713a4cc85aa612649c5b83f8ee28c888a0a7e46d23026e5aaf24fcae9414448394d0e25146585a93a5846685a9524c424cb93025d86089d192544c08b52162a49f05d9c21ec5c89f22215285a9222232438851112504a4825cb52825c9850c922249861a163343e9b22861761ed110b90bb3043d94b32a948519861125b89994e14e2ec950518e22526c93a26c938889435fc5f4cb09b946ab84a4a9a861dc4d8cb20e0d64e97d2ae2541144aa7a708aba1616a2e4859291361dc83a3a27a2a6948770bb41c6190b09f4444d8ba23a2e42dcc13342d4a916f0948e23f854a7e3051b0c1324e7)
(k 9 31 0x26e445954f44994d25e14ea992313e2ac2ba888cd2844f49d1a609d32d0b15a1953048d8ab2a213a999c218614d4447f2ee11c19eb08e27141fda12da29ac789993e05d87633427c871fc44471186af84fd430fe919271a643c2786d236154458d314621c61a7a48c4f48924e55c668a6a665b8a69111822887d0e72a427a948e72ac50c8889e8c14cc7392733a55d0b1290cab5288853afa2b4a68771112ec39c9d0caaf2a883b8ea714445a513d5cc42d6d246674e10c283f99e42d1152453ca1ae24bc25257cbb24652c9996d1522528597108892730d4d0951527089eaae1765585e4b89532ecb6a5e0a9694448c15241129e8e12562b4a714927c225c509798648c939c52b61443e86b2661fca788b1822ac5489f112b0a3a4c4b50c5a16216918e10cd474d292f2626485d832cbb2a626c619ce0ba6c828495a525a8c10cf55c4a50b13f25ea68569a61ce55c5a94d21641ce115f097af273865a1643c4f5570ee112a08af88734c15a268b21ce5c82ece73641c2ab8d91ce6793168441c7085452f39c8d870a1e5743082295221e3855704533c24c659a65b842cc125e364684bb19e25ecea922361865d8a79ce1ce6c91d29233e8588daae9185493d2161826c855262142878b932545))))
(br 69
(k 9 26 0x182738948e71a65d4b095723a15a95894a1e17655d0b24c9b9250b546c478a28b524a3846299e0e724c43a0a2e41252ae3647391d5f45d19e0ba838b90f63145195649c858d3282574a29731962ce8d90f26e4acb094315a3152908da3a67832d2915e24c55d0b41423c6788a0a2414348e716a3c86088d8b51263a8cf0c20ae3c8ab12d1f42bd9d2ea27aa689495a0d21f4a9069254829253842546742bc3116a42c7391234c6589d0e114466aa2093414949725b84989f26e2acba90f27e28c42ce10c139c4a51b09347439ccb095534316474ad16e2a85499e152628b911d1725786785796e3048592714632ca6a0a21619a6787927a384578a91ce929921c21ec6486496e05d29c2dd0b3043649f2165a9765b4e13826a43e94d2c2574208490ca164308c91563652908792a4982acad41439c4f9551a632c8284d92a388858559c23249489f0e26282d4578ea2b4649720ea14d58c5591d15e27cb533c314314678f621c5686298232c33c9f1462165a8d328511)
(k 9 29 0x2dc10e29c858cf11ebe84796e5a86799231e1573250b4945c81150b27434c1e95b24c44832ccf07d324c505d18a35264a820ba314739312ba2b4a09250c50e2a28a31823295e414858d30a2544878690f22ec4e91d25e28c6685d8d32a22d43496f146314c30932663145d8490a22d42e8a322454ca69890921c4ba92d2161748e82bc9d4f439d452dc3285b8710ba56c99a6e1763142e8c112f4cc3d9492b68d84e8cd16a4388590512625cab09990f0e228c8388f13a498ab09d2dc2dc878ad2ec978c52a44745b94211b3047388f0d214e4e8a13641566687521e0d2a98a326e1fc284498ba3145785da0a2b424c478a1a6e608738ca0a89766194f2464bc9987518a26c3ea360612ec42cc10c11143895520a2d4b715b18a4f4498a20b5364af87f1563142e95b2a21b28290b0a22b45b90e08f2dc249051ce1c44d8650a225c5687315e24c791330ab42c629c28885b89b14e21c829230f20fe2dccd07e246ad9270be13c2dc9189328c9785ba1e0c61d46c90528a8586087519a3e882860a7a4745bd0b30c0752b4d916ea886c95615a42ca909d11b28cc53249510b0224c114e25c2e8ea1465a8a912330c2d50b0af2b5290d332c16e6198a15e97865aba26eba86505ca3a678950d351448cab0b7182604a495b14e48c6189193f09325c579b216e7387392742c32ccf0c534d0511d1862dc5486512a514628cf41c2e5250478c52dc16e949450fe5f4a68970ca1ccad85b93a2b4829821f4534b519e13a3c90b152494e109d1ce2545449f83995a4a4859333643049295e15e29c7918a0f25c82bd051f42bc6c94224a2bca928a6484d83995a1ec6583898a2dc2bcc90921941d420c1e8b50a21949509e42c20a56a5230c5b9a53042d47d14d25a4149b8ab0572bca10c119215e15e998ea2dcb906516a4784989518231e4b8af16e518979a617254d5d4449f)))
(br 149
(br 84
(k 8 27 0x4095a2dd53284b88af0859569987328634c5cc4bcb2a5260498855a725d46695512a50c9316527c4a4c113f48c518594a109b1dc31821d4524c594ab09322ab98b892a093264c504f8ab4a4a30af12a4bc51a461334a58132423626d1d12a1948a93926227411624ccf4a4474bb11d1cc1dca30a327c2d4ab139216978d315719e4fc85a46c786490723a2bc9191b17220432862832a8a42c8d99e24451a820a099e8ea9219e9683990b51459d7113e624aa85556152cc79072723049888592a5ec21d1514b4cc488c79460f2555572ea1615144aa3a498a3897aea475490a59472de594c697512a244a493324d410a312a21e43a5a1761764993f48cd50cf11b2dc284ab13e224538790ce274aa8991aa16e4984986a1aaa08838ca0ca608999461424a8a48c11928585d85da3a29c8592d2d428d230a30a134c15a1e9760ee608519921a6858af14748c525414bce1)
(br 74
(k 9 22 0x20a9788d9869f87f2a6051a224b4a295f13a628b743c5552714342c5053315f15f30c859454544b4a989f2222bd1d0c32162dc698a3156e1854cb51b2414578a119a2a66489d156c085b92f23a6a90512eb78b523a3544f8d330254cba93715641c2dd1b14226659c6693729e8892f51c2dc2dcd30b53148a8911121d44689713a414648828828b5444d90d924c3244999a2bc6a8f228e2be5189328a27e5588915f30c69830d4342c43c4450b05b2dc3b8934bc4445b92f50445424d1121649cc08972922ad0511b2a628caf92f14234c324cd0ce2b44990736442cd518c53c579892ee274a19072824bc4996528e54c9f945216355230654b74442bd0518525a53ca19462f69189310551453c5b95626e5688d88da22b189b8b61864e82490e14216e16e97a0a3385b91127a2a6a18ad21e858858575654447112341c0ea52482973574aa882aca1264154512f28cb393325a1114bd0f3543044e8a320e4e48d8a1334bb)
(k 9 27 0x153024cc954ccc9370b727a55849946524af24e51c0936bc538a329e5b8431532bc7f0ab14f4a42dc9313a2ec538662224a4a391b15625c938d309e258828c629620a558be2966a87083f96e2ec24cd5192438ab9474fc54cab8972221934445a90724a6685a8cd58c1b24c8e12222dc33a360a12a28eaea16e8285d90535441d4b33c22219e264634f42a632467a524988890e50c50c730b734c444a31aa87892943176176af86aa1e32455ccf24e64d0b062a521267099b1422dea994716a34c1e4c30971462bd2f0499c2a4841d1d22a968948af2a2574a49336444546189727e9488b12258c969553026444093312e1fcae89322a69a222224542bcc917414352cb193f1a664ca99914a42d52f36430c2bcb7296264a2853a5eba8a99332ac0f28e92925e266889aa0af25e4995326e3848a86314e51c3f8889392925145c9934fc16e609a62ac34cc30c125c4445b9150ee64cd509494f28e70c9297726ea59462a62dd6314749d050d5025c534bc4c96364c8399e1292848895530254c4e92d28636499a160c52d45c89f92f282384a5907112414568d530c858cf13a3248727c364518cf1aa2acc990716e4bc5a83992f2bd23)))
(br 91
(k 0 0 0x0)
(br 97
(k 6 16 0x82a5e25e608ab12a4c49c888a6e20a918a712345457d27053a464bc948a112641c7091216a4d88895a1428992d)
(br 159
(k 9 31 0x64867a4a1264f55d494a29926445153133c2994329218d2f09299ed9867b1e1453254112f51c1263252921c0d22052f28e55c6524e1334bd230678ab33a49c468830c621cca94111651c8d992898a0a5a55433c5585f1425f4a19912364a51509e8e64b44396a2ce4a88984099655ca48a09332365e448991254be90f0679761569685d92621c51c6498f4a448d5d2ae2864b86093146c2ad2715b2ae4b4324be9965c50f4bcd512f19651c4bc9328650421c912f620cb191352c48c57433c918bb4944489d2725044948794951416d2d4bc102678d515632d29032a5e5789e9235f451c950af116a589192612644cc138446c8386a97d2be20ca794720e645532c64dc4bd3312f254aa8c8a2a15621d412f62a64bd4b24e252a18a293306d4bc9312928e9689b84a92f24e6154929e6449494348ce7088a5e2844988989325c9686790625e3c9150e152c9182d51320e3f83149492f2a45599616a4385952f3244cc6a8c922a4b45592a0ab4cc8387f13a50c594a599220c4983896d286304a088915a2a496896a468984e96a226aa91512a5784394b1022d45c88f32654cc89331562969789736448c364c949c4cc9190710e7386786c8ab21c4451322c3242bc5c9b230414c9b1c239c6a8112a198224c9192f29c1ce4995a09795a5799e1b247a0a4f88d89d14e4f46792507f21c368ab20e3145a8cb0cf264cd)
(k 8 29 0x8a8e90b0cf32c4c9472461966688eaaa28c46ca298220e1a86094725423a4a90b4bc5844c96a0bb33d250811325049b8bdb4a978c528657d2322a1fc3c89d10e1028e88a8519ceab88b11d25c21d871255bc282918cf28641ca9ac625e25e4394319e8d84cc4694639c5587913a9384f915282a583685d13a1e4455332964985389325a2644397118a1828e8cb25424a97860a965d430495172614275812aa4c50b3541572d53d10e5546986094e28c2d4b294524a1aab088112d1ce9e83593d304bb08f08a308978532ea22c539121763543e96528227c4f4ab32c11240a961964a84093a10e43c931232bce1)))))))))))
(br 135
(br 133
(br 99
(br 136
(k 9 30 0xcb0f62744f8c118a2f4c08ad08d18690865b06186575670691826d8308be2ba284a70992cc20432c6128c458338621865a8608ad0a530c538b31160c45a9221b6242619720f20f24a830d5919c4889d0532d4308b315d22c2dcdb061125564d28b34cc2553d06128c9b05eaba438308d918a1d43588d1162b4d29831463025289109617c4393d14e5645d0bd14658446aba26c568b31c607a30ca52842b4d90a71b2c28529a227aaa96506d5645a8c50ae95a6786797212a4c89f9aa1213424f5432f662c6a93f2624744c9373243553311f2566d830c9092a18a6d85109f92a5e89099e12aac86d99627e33c27cc90c30ea6d85a9721b6aa89e9212f4628d914c2d4d50cb08136c4c8d9192354690750f661c3b8812b21946a8c311a2442888733a264258b505e33ca50cf14250c688bd0912b46c85694a3142b4e30be10e10e569721c63b80fc872cc6a8cb0f5930e31872b2294d933a684bc8b52ca29c364c50d95c41326c8d21b2688d50a532461c599252a65b44786517a31453a7ac08e605a9864f4908ad12a1865289096e4ed4311e2cc30c608d956450ccb04ec4d8aea18a528c16e29d5933c19eacafa13a2e4528b723432c5186b13a38cdb0912aa4943c8cf2ca274949aa4b813cc58a625250cc327e2942b4519471225e95f2662864f4c908761c345710908a65fccf1212cc4cc9e8b48a34dd8319612228c569aa5d86184b96e186688a10f62e4014594988f64ec9f89924264825c4caca2dc909252343442e83112e4945c8a509faca4c8a115a2cc810b73144385c9b60c2364b295f1761925383dada53414ccf0c91d42558517214a328db18a398188730732cd7b0952ca10e688c517229cb514332ccd)
(br 146
(k 8 23 0x57c6456714d13254c5ba8632465c6485648928d710a351c284b38d926c2bac095a6a47189bac215932c5b8bd4cc26cd498519633c47961524524a188f266274c105952d2be33c52ab23049497d1923645ea561531435758723e1cc489611862f2a29671872b296860996127535490a125a26ec394933c50c25a5e8a92ce57ca52fa564b08c156c584ad8bd18264a7a16e1422c2aca561945387b0ad3646599a29a98825a44b4228c9887527a15f2f4a29773164b46594a234958c931e29aac850c572dc54ccf18a908971524b4c10c951c1cda1149514aa89eaba14228d670a2146308508e225a474949472ca5eca98cd15214caeac225690838d4d4c42cece858d9d4cd8106097aaf80bea3a7a554a697f2ce2dca2b0e2ca0d32f53328eb883d88f0b513a26c6692d2dc6a8a31dc2e24c5330a628aaf86332c34ca99b3185146b88c31c649c5e5211474c45ecc147cdb)
(k 9 31 0x2a62f44845ea8a4c4ae9670b494a242a296d3243248eb3a2aa3254713d23a16728cae9310e23452d28a4fc47aca2ca4ed591673422dca3959354485491b21492e25e9671aa3342f95932c51c5aa429386716623c9f96512e1cca18990f221c5d8a3a7a5545246d94614252856aba28e49c518ad59c1cc4b95d2ceb88528618db28cb2b0214a6789095527a5249dafa0cf2b4cd11f12a4ec3995d19a2ecc08d92aa294c28cf25aac88f89e8892ce28cbd26213d2f4698ad28a5552119a2ccac99624258c9d97728a4a4938b1b3a594bc89daba3044853d26236cbd8aaa8e27a99850c8911a5e4aa9315c44844a82b2ba284ad08933a4c8a991d4dcb70b330a2d4438a516e684a98db0896049493115a6aa9a25a14a568db252654c298f27625a14a908cb28a57432cdb0994acb705694a3295b0449b60ea9e855242608908db2be4f4a386d2522645495d3141425b8a915a2e24c9452622345192b2b63b83285c94d36cae8870aa615491372762caa299e364182b28cd2ba1549498f3021dc364a53242b214c5c4cb1e41125355d0ee264c087323a594af9872864cca30534ac36ca195b0f2324270b70f463c1eace25a608658969b634947040a5aa28e28268690fa2dc598bb0eaac97d28e36c8735561)))
(br 103
(br 108
(k 6 15 0x1852948f896a6252c998992a2222274949370b54fc4ca9a5b4a48a4aca54c57474a5625626e4a5532422a6a692d1294c454d330ce172a48cb4942d4d1)
(br 105
(k 7 19 0x64cbb2a42f4ad0e954c4487f10615215a74895a5e2f49f11617b08e598ad16719d7f0e9149444c78cd2a6d38ae89f25e1cd9712f22247d8715d1aa10e4098616a2cc6a94e2221cc4188b1321025397f1861ec5d1450c22f4548992a6528438a2a7614e56a422be4bcb1859a662e44583baa66d8458bd14a1029085388321c2247d0312cc10e409b6276248549722ca4946a8c223e4dc5c99a2ecb7)
(k 9 34 0x13f2ec468891322b42d8db2ae54c3f8748db2763b99620c2f4264659b6524a9ace07eab85d09e224468e62a62f819cdb1ec07336c6707732c9f0ae26c3a4b70b758c0e63c94e16627c4dccb574092932399b655ca9961172354568b72761e412c4f0c626c7492e27e3580e64b8a71765a87b1aa1a92d4b31d2176568398a65844d8568db27c27c9d2ba4385242b4812e24c43e8872a21fc708891cc584438e913e15cd399730e354af9372ec5b89734652caea5e17213e568b717618cb092f1d226c2ec7496616a288c509727665a420bd16e5d92127655c438630d619c6d8929a72da4c4968ad1aa5fcc993d58c9781dcbb08e59a562961fcc59631aa5b4ad89d92e12125d1f0bb1aa2e4bd93116636c532c218cb3831a6e4b49785aa66276b78a98be184aeb060b51aa4e91d05d96a5945299658c4ecb711223454c9111d106624b09531222949f1535744d9a216e0a6a985b9b616e908d113e29c14a4396610e4acd50b72ec1ec632c23a48b09f0792cc908a114e7186a9531295146582f525342584229291aa0e659cb08530fe27ccb2042ae6aab20e2628338cb13e21cbf9b33260cc949611aa4dc5c94a1966486589b36c3544c93b1d25b85e8b1a4ad189d95723e17c6d94b2fe4949883307b29c65b0616e5d92f12d2c22b4a98d51a22929293725625e5dcbb1b62765b89e8e94c43a496afe9982652f1420c29691f18a104be9252920e6264870874a49891d24224a56862992192264cf8b926221c4f1251d2264468a126226cdb04c8625b96613e2cc908d11b65249f9c65484c93124a574a49592fa65c2cd572de2e44852b2c238c4e89b15a4dc2ec4c8ad27c2eca59aa344539860c311226c46a424fc3a82b4b30ba2d4a50a529c2d4970ad2a43a4c50a99022d4b70b71726d854aca25e26c9f9320b75648893b16d3844b571132314b284c91112e5bcaf8b92e24c49f9b61724ed2f4accd)))
(br 83
(k 9 30 0xb0823d4b514628a52aa49c2f5251222742f4a289f4ac334a296624e6a873484a894515221c3b98b30e2f49b860851a92102a184095a47d6715f60cbd860a8e15d2f08117c4a8770e65844588d10e20c4ccc9095444aaa7e0c350c4b14319a528999493a42f4b309597a60428c9fa5a47ca39aa29215c4a95f2b222c4088d1aa325530599822864b4c30ee4f83284b05e3846a89e9862b44f8891161cc8f14303354cb716725e57d272ec584a2866a7e2746a89094517a95983302ab84f4a193727e514444d50e92624ac3c93d1474dc9497a17a12c9f8c92a417c8b13e1464785e9661aa28e748cd16663c64aa61462cc958e947c20cb70e117aa497619c3d957126ae82bea189f2fa49d630c15849b8bb12117a59854922252528988b197a4a4358ad4cc0e62595925c0c63847324c24a9485f1222244c949121584a31331260ee518ae0634849d0b328a484c30bd2dc2425c45f52f2624b4b28a2a3a2dcbd2b229288899a5249c4e89115a5a86487497a564c78ad0a928c3d8c30ae2dcd519a6582ccc115a25a1dc59a4a0ba204c30a92645c95528a1825a8519aa19a43851a8e2944f9c61c22425b91117659ca48c5093a5660845a7a26422ca309f1dc524e9032a5e5849e88d1492ec748b923a3144c9521254ac8e86114a1cca89812223a49e9472b6314ae8c319c2b2548549466a8a992f2b627c3a53b2cc23e9093b32c2cccd16529254c8e921254d3)
(br 79
(br 109
(k 8 24 0x24a94a2261cd78a2b261ec5496a16c508275111121ec9708882e284449532c25b91f29e23c5c8329963242d465a4e18a444e909319612ea78b729247c49494a2212b2dd2d0b925257c4c91f49c5148e9d212e4b474a7e1526898225209129247d271366142d4b90b951c52c8f11232ea289492e25425d3f304718a530257439a9a1554442852529a18a968c311e438a384a4b75742ca94a4e2aa968a912625e628598e628e479a60871cc98881142624a695d0f249cb088f1660e6688a519232c77)
(k 9 23 0x23c3e8630a924c93a425e8810d22844793116e7493725e4cc25c950a928c194911663446c85e8cb12723a24ce90931466485492516aac8951471462ccac8495341cc328e92a64744688117450c9b0650a320451547192608518e22920a65e8932861cc1cca32424783452f25624ca98e91662540e63b97a25ccf9912428886892926e08c97829a860ae47897a6628c1f49d0a349cb72ec28cc19431664385732c50d2126620c598730a34ac1929593a136388670f6204478479a23642f4b705b16ea98ad2942dc939932a617a32c15ca396e1955d11129a2f56f0bb2422942dcd129221c5986518ab083295224e22228cd123c196708d12ce2345989922221c6285d94a53428e479372565144997a25290a5e15a25e1dcbd1a2484731270b526e224384bb4aca4895982242478b31b2314a39d26989097214634ce309b2c213c5844d9652522b4c10b74ac252958ce14b2d5811270f2ae89592224a2d41e4672cc1365a90e256574304b7274a381823392f52d3f1c62c2304d112d25e49c4989b91e444af91f0d124e2dc97a8e2869f828c8726e9597612b3025a95d13a52c9089123e256518830be23cb08d117639813c5c86512a6085da2223e5b8b09961e42ba9594638c9712b10225a9f8b514a2f44bc9f94d24e3389ba9216a554909251042568893a2aa494b92ba222688890529a22d49f9632f64844a94b13a1cc8f0b30d1294cb14d11e264e3364c3))
(br 91
(k 9 30 0xad252294d30e922ca198f3021aa8f92d1714942053d1422524c8354e915c4bcc513626e619570a53343342045a93b13674a220950ea5d8a93244443a45449518255c888a924a2d43a8d52e24089294d4a41333a44b9765bcab87b2869b860c7d136518499434bc0d5624239d22844c88916a4394b2f424e9295727658c5288728652c4a85da5e4789984a84d96a2f5112761361364a85d15a3047511121c554c30755844b42ed2b50c23c9b8890ee2a4a192929428c6185d90e6a89eaae6886086889934ca988b10269c5183aa9e25c548c52cc57469866952264528c32866584bcd31a260c9394b19a25cb90b32744ac1d4969762a64a43b87f11e4184a99636e182949a228a4946588f1534a454c2b09b13c249632f4182888cd17a50ca98da25232ca90cb2cc254410c3176564b196f1064b4a79532868e89492d24a564a68c923a2f42758f166254a315312a628b911114a2ec548bd0bb152948c097b474585270821022d4571454c49292f34c34c7487497a1d23489b0953045c92508150c5484113b4746486093a314ab9169089e9531651532ae5bd452e244413d3152c4948fa8e2ae5bd2f04b09726cbd96304699899b26252355811290875952714b13a4742852128c49c8fa5a06b20c2b92725a14c339931664cc3c8a30fe16c8f8b913a95899899242204688ee24e44413c959426986154d2224b4938c213a0814b49596f29e62cbe85709a564688491dc2751f262102888c114d2e428e4cc4b93d2043aa3a1a4cd05299a19a4e8a12525144c49712f484478b332c2ca334811653446589d11e3546289757432c47c6a90e65453c8fa5224a2543e94225a5c89983396621c9d2a434413ca59272244d8c115215221c2d91e1526a812c8925c20d310972cc13ca30a115225c518c231434cb92f4db)
(br 71
(k 9 31 0x5e8c90e6549430d215c548b91c2bb8d50be254938b308e20ca19760bb4449d031a922e4688b51423246a93f2a6608ad0298b32f42cc7515a2e4398a911a18c9705317a2a4d19431062546492751c2f4324631525186a8c91124c8258c93642645a94328e534709c61492cc688971ec17a1547485a8e6354718c10ae16c708a35dc5c85f24c1766a9211123449782f57709628cd4abe2844e95b0ae1d26c8b91c249c9b86d1324381f8a18a315c51cc91524849387b10e24c4c93627e2d45988311625c518bd09d24c3d8570b5484568b913651c4395329425e529910ee25e888a9127484495530bd1742f5470cb564384bb14f28e384518610be564658c115249868ac214949ce90b327a4c8ac93b19615c4994724e28c979aa6989082f4928e62cc4f52d24e27e4199622c5654916350c518d12a60fc2b94713621c97aae06ca922225a9662345089b97a2e42ccab93609e3f8ad11209713d3f0c217aae8a513d174358384b524e32c348a117a3645295d25424e908a51223644845bd4325c568608ce575630991725245e8e612a4e8528b327a6889092726e3444b98b2ec2f4a31212f64bc9d9a66183883d10e34412e2f54b25a62c449631361362924b95209b25ca132607c12e618562ae3f8598a95ec2d8b909492e52c909460bd15ce1304aa82f49725a2e4470549822f4998a31a21cccb0570bd25c8b12f19625c5e94a04f18247c3094f51cd30a31dcdb)
(k 9 40 0x5da864449793b18a55cc1032c932f53f06519c489250304bd2054912163c1121f4c14dc1d4908e6286958948e221c2f4a506596a18a978610fa1e4990c15845249098518a594499552c2294d909b0c61364486118a364e90bb2b42f4b90bb18225617cab93b0e63144c8c1186a28b914a6a8a283aab21e45c8bb0792045685d9aa27e4c85e9d21aa264872cc24224cc31b21ac598732342041b23c98615ca386b10e1aa4a8a52740bb50c59c8326e354b18c32f44e8950e61865a9c20732f41c42cc991aa6189b1c23682f49b9964bc2d4d525626c4a8631dc4444845998221c4c8e10ee182508ad14a718908f606196a2952926e16a1f45d97a1dcb08d516623e7194605197a2b46a8d1a2217aa48498ee25ea38cb14963c50d3f2ec399630d53164acad93b2961cc46959186598e35741422cc609860b514a619963a43d8959462b4584709761f43b8b913266813712cbd2b226425249a7e4cc51996234598870bd5244d94725618ca903a49096f27e515432ecbe8c513a334ab8b914a2b4ac8711522642ccab9aa1ec2952b54c1365d8933761cc708531b22945c9591321ec5485da4255c8b0931c22641663e88b2c63544c8632a638c1f4c694607d4449b097a52709821aa3989494a21c314998630ca3044986294615c238751665e81e92528a3849489399659432c9d30c3b83184097a6b4a39591c6604aa824449996528ab9c226c6291d0e1132888929272564445e53f25e1663b888b0a2ae719aa17a126a28d51ec2aaab8bd0e238450949242444a3054a7a5149f8932aa4cd5315527e60cb88bd2de53c999512da3548e945088a425554d060a965152524e54d292d428c8d0c12aa5bc4e8870e32cc548a50b8893222b096f264305530631ec54cb5334db)))))))
(br 136
(br 109
(br 113
(k 6 20 0x1722e4c12643d8550e21fc2624ccc126c688c902698a6685998620ebd84d91e33c3149f13308d4c4af11d17b26d8912d25225c688c519e41c4f8c90970ce619c218a6a951)
(br 103
(k 7 20 0xb18544b34946989498a22c24c9712224a39ac29992f2765c93116720e948a58ee2dc4f5210a1125384a88c51224b84fd2523e4c4958e15c43852d0691726689ea7216e6883ca3a5a81967087d15e195290ea5f46889113f122398c90d32e4628cd6142d41cd650d14f45dd8713b284bf83b8be15cc290717722cab8cd19218a25c4e96e26d6f12912534cbd12d0b8a66a693f2c661c3491d12b2669e85b8c54ecc7)
(k 9 29 0xaf0ca0812dc6597315341c4f4af2724c4b50c14746488e97217352c60a4a2664fc479aa20e2dcd304f90e2781364387b18232c978630fe1364f96a0e64a87709493e3245e93d5bc5bd571511a6234d51730ee999262aa1062bce125c34450aba34a24c6a8c212a03f0b31fcb390754c5c84d1468f99a09320e9487716e15c41c609022aeb784991e12eb0824cb52e42d52f07716e25d331ac2d46a95111a26c4c8a305b9a64cc6a849ace55d390af32c1b4c917a172b789502bc934e4158d50935bcc10389a61dc4693d10210e39b2626224c4a8c216eae8254518572de8f99a1c24b8ea31c2e20ee344af126668c32de21c2dc6192b27663857aaa2cc5c80298218e3349596d53c52c9f1425b9250d64cc3c94927e4ec979311722cc498a31a227c4c4af25a31cc996a16e30c6092e0959864954b09925c9995d17232551061899172344b52da1a2578650b757c16ea5af661c27e4ba0e19952d250b564c52ca318e07aae8aea5a15e30a5229a4ac1cd2d2ba708af84ba66544d507098221c578328730e2494c30479826681e96628c554b90b9252b68399aa2f6468234af184334c705196e2e55d0af1aaa8a3e4e82524fcb5554252aa92e234508a58974f44884b90e13a4856106094952cb90ca0aa6a85ca3a1169689e94f2fa544b89492ae244b685caaa3549991d0ee9c86110733452c66b021460ba186e59732ae1d44384f92618625ca32d41a47713632c2d4b31aa398bd1731866980bc9911a2a65b84c92e1cc4f8999461325e89e95547c4fc51b3e2aa5c8698871062de4b8d52662752931cc5)))
(br 103
(k 9 27 0xe11572565295f0a518e5b8aca4214a3889f8c7154614908ca25a594c29b21664845b8909c2a682dcc72423843d86d3341a29e89d31a3342c8e10da154b88b32423f859d4d2ca4ecad94734c194688cb1864c4978bb524be8528af0b731c698911c28e89e9b35245d8cd23627c2ed5f2422b44855b15b4b4d31a218ea389704e4a15644c96e16eab88e89596ea58b8967296484e108d8cd5249085bb2e5c451db514957cb29a52961fc70a9a2c63844f92d4fcb50bd05ea3a909971b225e9598125225e9f81fd612b65c4c29391c226c598d32f23a54d13ea88968d1171142638bb2a2b694a4e4a68b92423a456d1b1c2244b095729651c2953f1c65246885255924214c294b70f63a44f98e0e63843a93a0c7594970838e925e0612b49b1860ceb294a2b23a852b4a14c3d8cb0e26c8528594a527630c49897204509490f62e47099a5b4a8aba12d4aca895b1d21969f8bd09f34427ea88e22ae9885d8fe2ce3851d2966a852d212a257cb497117a604c28d50af4744f52b2de17a4b8afaca27c699470b53344fcc70b518e32d492da6284392b0d534c3a4c71664dc54469b1e32cab89b8c72dc2ccb1a420e665c485511762bc1cc692b6bb894859906314354d307316ab98a698e296998bb0bb18aa481c4b318e72cb98bd4fc4b09118e34ce314909f5749fa8e2a24dc9785752957c5b9332923d89094927e0669997319a38ce115f26e384978bb09f2ba698b7ae62f498890a9a17aa384dc9fac61aa59a9613e9985aa921d24845b93a102668e314731c57c8388ea6627c598b71c63849b18c21c5452f2e24f43985aa4213e62840a9229c5295d08727427caf17a26c58cd31732ec5dd9b0a5a7ea38cd18f31cc312f2b658c9682755f2b24746296525e9e8bb2625cc9994760d25)
(br 97
(br 99
(k 8 29 0x12ab3a8e2f429463096aca5353d2aa3545a8b7a4a28e469590b2ace8ea862729b89c96513a2d42ca9ca7a8d9290b484fabaa397f16741c51d392622ce1cd3733628e9488f5ec8f82ceb894e0f4399a60ca13d4949b96934246c8ea8659450ca51aa2d4aaac62f62de9baee28e09f28d63236c78ae8bba6e908286538d111e1849b9692baa38b2a3628e5d95516a2749892111b47c69a9228e9f869a56043b3ea185da7e4dc5ed4d13d2f44b5670a560c3089b92529c4684d9252c64dca68bd143154b492d1768e8ac9a610e4f52b13d2568d86c843936948928a18e355494a422428f8c193a2e65643895526e5a4a691f1a65748d8552424a45eada27a33ea195512117ac389fa522529c8c16242524f4bb2d429cd554c5540aeb7947272a18c11aa14a4a87116a2753b1472a60e46489d09528c4c8acae227a66894a422a68f87b27634cb7)
(k 9 35 0x12e132538c116e13c578a31762a68f97b1592a6a884b971272544caa362a25bc629652365c52f13b35429c579c627270850834ca11532b24a4b70b71ac659712d42d4c10fe16a5c847c7f07f494658a11464782a94e2562753b0cb16a5286108f14325c4388d1366c8928b915a334e30bb93b18c968d92b247c23ac195959c5685659538c62871ae226e7093f1362a25bd2b05296f14e234d91423248f8e32da3846286496e545532541614b507082524be96d1495745786d18a4752f484a3841d2f25225cb385dac2194ac829cbba96359a51a65c44b8572c6555252a624aac897a8624ac082bd253325da564c4b6939092acea685852f28e4a4b196f4b44bc4ad532548e83255127e4c4b19912ce52c4acd957429c5a8d32ba5684fcc528ea48a994b47c5dcb194612f254a5a761422345e5b314a574648951c216aa59492a21c221c28a4a1728e89fa9a2aa8f869a7607f47cad48424aa98652b2594aa8a514e52c568912624e46a8990ce51ca49c64f86c8a704398a19caf2ba23c3c9890c61832d4264af0a49324b89d2ba3244686c8c529c2d4631aaa88cd04b91e4d8c11212525b96608736415a41c9f18c26c5509b24c3686c8ca1a6528a189b9b21b4398b925224c3292e1726a96d0bb09b25ce10572bc2ec838ad14624a4d8d51c253826cbb11e24c18cc109b27a2443d87920e4744996a2bc6a8e12545346996d09f36492a3e12512a5d91a176308488339b22ecc52f421c1764392a1c6b893b107055554d909f2bc18cbd0ce2da9484a9c213123a4a8ca1c61fc41ccd13628ca509592a5b85b8a992a2f49d93d1b21951f15515a121364a514221cd30949762542eca323a2942dd1f354d1))
(br 91
(k 9 29 0x53c9695150c9c92d25262cc799123e4c4bba562569e8cd060aa62844797108f3a49b09b1c217a4aa5e12953c8f9311314bc9f0872ee5ccc789b31666c9b98328c4f41c226c52aa623cbd4cc284354e912c5649e8959652544f4750e12e2668a9ae616a519951333548f8614564bd19a99a3a26e54d4318327aaa9a25d96301a2a98bd29a9e8a89294dc2a69bb1e29e8f9760bdaa6534cb95111a5853d24a28c21d3713750c5387b17247d832ae0a7976bd99931a4acc38a32d255ca897d3025bc5c91b57ca58a191d4bcb1a4216a13d3b03a86127a544b0929053554b28c50932742744989526e46d2b14a5d86292b1d22f44691d12612c3d89f20c9d8b91465785289c95e50c979210ad1214dcbb0a52de23c5192f24a5e88113d21c47d3b12158c24c21cbd35458c9086133e4ccc58cd29cd30d31aa1a65297b13653c4a8971531fc6289d2cc1373442f5531533a48d868a7a3342e6689462a69984f9a65d87b0870bb5749306329cb193b13aa385684e99a24247ca111f06906918c8f84b4f4334510694cc1f9d21765552b17a0832d5291532e213a6685d92a2f412a5d9333a42ed552421424f52926c2a6959473065dc6a8a12522565a84b3441872ed3d252324508530ea47c598d321c554518b519a9d85094a2bc2cc990cd2e46081ad3d13921c4a49916f484b88c11461825785194a1326689097213354cb3314c7)
(br 112
(k 8 36 0x1331370538570f6a994d484338999462564dc659d241c9f2963344849730604b53726c9f0ee5ccab90712e584b6967256354658969a225ab286893a09b2eca4aba9797a344b18532b2264508830f65944d9ab0fe53c568479262865189bb0652c959672ae41c2ecaf0bb1294bca59672ae41d5f04097617a4f94b1222745794e2ca6686899213e354c523e22c8709f23e3a48d9332521469789d15a60c538928a72922d4689390fe47c5695513a594870bb334648c518252cb388b51c34c5785d93e28c3d8a399a324e301aa314319433a4648c127caf9610665fc6591b0b092d27ca4a5e23657c9318b2b4bb0cb28e4584bcbb5cc958a99a203c89b27cbb4cc669634fc2529095d28e4fc4e8d14ec27c9d87b14724c95)
(k 9 32 0xa996725e23a18290a862cc294cb038976628909460c6a593e2baa39831431969d8a3a7a12f2ec5995310721ca386714e4984998532a3149284b0ae18c6593b1d413e5d9a209ca8627c2998e2845c89993628c578712a21fc978d116624c7b12f20e3191b1221d43e84b0664744794f2ecc28670c70650ea18e529364f91f03e9766284f86311e29c6094611e18a51a7614a13e4d8f625e21c5381e4bb18ca591f27628cb50c532c3146589b172498a99660c52ecaf0499472764bcae86ca4a4785248f4dc1a294ace10e838438bb2bc518578c21466286298e698142094bb27c308c51261466985512a4697a55403351c10e5e8b308d23cb28d10fe9788384bd4310253d5110724c244bd1935dc25ea19532345747f09351c234a19a21964b43329fa4a998979512b2598ac868a5e5193e28e272978d160cbb0a305198a4f89993a2cc5386331c31c43a7611a3d85452b0c24e45c84f92228c5e86091e41ca384398e1fc3d9a66a823e2d4c71464bc0e4af2fa234b89512da4744a86398a534bd13a32c29d4914918a694930971264e46693d25e51d3f0d32cc21d652aa4c83454731e4946a87f09b27c9097712154431d8318a25c3445c49f2ec4acd315e524e3))))))
(br 142
(br 109
(br 103
(k 7 33 0x4a49096a244b897b2da4cc4f94d32ca49250c620c5090d0ea16a708a5aa22e6a98b196e23427cc910d0925e85b87324a25c8716626c25c14cb72bc1cce30a91a20e25285296a324b906707f2dc4f53b2664bc26c650e6698a391f21a244339712c24ccb696729263831cb093328e4b4c50c52e45c5450d22f4b28529422bc525251c27484b8a90e659c9e92d1c647ca489314231ccd)
(br 113
(k 7 31 0x16d2aa41ca4ac6604bd8610e628e6198e142a58d119a47c998b91534e4a282d5274944b4672a2384234c51922ca388524c11fc31ca51661465444693325a2427093e1c227c93046982544498a52bc28c2997b2a62544886713e30c498af21c27cd5)
(k 9 30 0x14b49c698494938bd172334a68c718215489049ac2494b512a093384488cd2da24a4d88d1a649c4a87f1d53309d9121dc438c70fe204a6953122624b68d335425ce920e1250b752c69a525349d8e13125b427624cb08d51c294a9e9c8584e124a3a4658c716e20e3a4928c716e54a8a0929530b74cc9d8934a4b797724e252b39121dca2883ada978485074b427c41c25cc11aa34d2918e2dc4a4a7a7625eb2a8e0448b72bc2dd072da1ac4b86a98e15431d454a43a8d312a3084b96e22c3f8e91a219616a5093b2a6494c10c70fe5291228c5989511a126548cd12212e3287708921c3984bada51425d891a624e2dc6487112a2844687b1222a4b68d331228c328c71d257a7a55c17a448e1276554a78d51a255c3889113e1fc25c4990d2f64e4489961dc6988d12a2cc648b90cb21a34cb683508a4bca98b92aa17a929571922344899512a5793d544a485b89ea4e4b45dc5ba7649452c9da0e0c09a6bd96719a515470a331c1865baae1512045445ea521945c8d5122294598cd1a62bcbd9572da07f2053d18e2767492d54c13b2dc939671a24089dae62bc31ca8a720a32259f4cc20e494b886b2a4a28e11062cc499730549aa5b8e917a2bc3845b98616e668bd98e43a3e0388e65483894a1842887909f2441acb90ae0e6348c911a1d413e948d5146244c112926c16a4f9c22f428c6a90e1824bc21cd528a294a39492f626c198532a62e5730a92cc27c7709f0e64bc608d524e1ac519a615151c6a8b30aa1d441cd30d616a6584a497304304e11fc276a394919655cc087917a5cc5aa1a0752d4928839722f4648e1112618709533341d45c8cc92d4a44389099a3a45e96e16e2dab089b2ce53c47d251475ec26d330aa1cc4b825d3332c8381549728c27a4b97f2521546086b0a149474ac625254d2131cc5)))
(br 134
(k 9 29 0xd531412e498d14cc3a8629a62e44cc629212dc308698d618a4ccc909b1aa3f86488397a294a88708c917a46c5298a2e45a870aa61c25b89b29c1526599a1c213e2dccb13225caf0a72ae5dc4b9832a22bcac85b9464843c87f2a6334b30628b727c6698e2ca2dc1364f8c589b2dc3987095e34a4cd2909f49c4a537129564355392929784bd2948454d5119a5d92f0c2314bd0c132450d531c225e2e83315967c3588305b9c25456505d93eb38a88e11fc2ed490c725e2ce4994658c28463b060332eca719a4eca59570f6a3828d492e656450c26d2f18a19cb39630e624c4c97a0c72dd212ae4ec2ec5b95e2ce3d94b19a57c890c938c55412e9786097a194358731063545449f2ec324c50ce2b25b87f05352f2ec9305e9765443f9791325c4af95530260cb50a752c1466295e18a5bc5aa762cc146a69552a25641b725d73276a38579254e44ed653024dc1461ad732ca4ec578bd52d29165276524a187f15e1ac9b85d2a228cd309493b51cc70979672d45289514e564aa94929650c6391b28a4dd211470da1c45b87316a204b99810fe2cc688af2aa1c25d99a2a659c2bd3925227c26921126354c79c60fe3444f89495e6598628a16a41c618284992bc5b8548410a2534a49a116a4984d8b72ec1cc5989c9864eccb0a10a141c4d89f34c2244c96534234c5eae29781c53927658cb49372e21428d949334584508d2a9a4dcc09491a21762654516151c6114d0a95143287531e5f4a489328e7085daa20a92de31ca48c519a9d91b13b4a4565371c6908b08d32f6614c78bd3025c4b496d12f594a68a69452f65b8bb95e58c9b95b1810cd2762ec57acaa99514cc09d896548ab96a978b91c21c2698c7354cf)
(br 144
(k 9 28 0x16e0b54bc1dd451725e8608ea25e4a85a865a529d8514c90cb584699713142524f42f4a524e5d85c4bb314ab93b5dc28a4bcbb292314b695919255c9d8cd16aa984f4669765145a8b92964dcab97925a4ec979296544ec2953d14615466b0a0a52f43289e96a1ac3259530a2364a97918a6395513d565292843694923655c9d8870fe32c4d96a0cb13e4b5290752ec55d1b142608cd07f13e52829489182578a293d16a5e86089e94e598a29922521c4c50b9a5249ca59572762f49b9492e42f4648a534429ca193b236252a298e24e314a993725a4ec2a69e89b976538d1254c313d09f1824b450cad54cbe896ae21869495b29653c5cd272fe15e8d977146718a18e30b71434b49315b5f42bd27127544af894a5e55c2ec7497a2524bccb12725ac28a58b731410294a763244a9c218e16e31d452d25344ec9e9a62ec2dcaf17a2d241da52b238ca88a59454a4b08892e2564708e920e2dc8d929356a293729a2bc619510aa6583253b126ca8698bda6e968af93d1d4515671454bc20e32c24c5ba369e85ba765c42a53710734c56d2f1c20ba385511614b45e84f4b70a124cb88b91c24b4a2a9a31e4dca68e159c4dd592d455c4f4658e324c5e95925ab6854870a8aa48308792c2172a48491c654450865ba24a43a8b69711c4708c9314cf)
(br 164
(k 8 26 0x68a4e29c5e8938c6334748872366392f08fa4e5d85d92756c31c34449cc32ed430519761252f4688a10ce5145a84b30c2e87493e4d8748329765485d8c32bc27c4f4c32cc4f427c9b1525849c93b2aa2646684694e498549612364bca29431766589c8d117a698578fe0d32f4518b92c2554a29a12962bd5113b5f452c47d472e22eca88d115e4b4499c619638caa85d18e3a45498a0ea152314b286296a3a4a29426441c8cb0a924c604512fa5c41961b55f2da4b4d298511a134748990ca314a292212634cb30a120ebd851cbd5443a4929760a92d4d133c1d24084a97a51451d1b0bd24ca58cd0bb3442f5511c61743a44f89933c2764995e314e1)
(br 169
(k 9 27 0x63c5b8970c32d4649570b54ec4eca90c31a62a45d8979aa0a9355671471a67085495a438618619766085384885b98224c4f840aa2352648a12ec2ecb513247c6292a10e2b46794a10e1524bccf52c21c21cb714a564288c12bc509762645686114a3244385d92213e4f47314e2a24085b92e0732d4628ad1aac097108d59c5c4a915e18634ce10b552c7906989117a22c5a8c12aa604ab89718627861a3e12a5d8af0ee16a102698579863143548d95234a5b8970d52ec8705338c24c2b45a8a51452a45099e20433cc912e15a14cbb0a738c792cc2e86b0cf16e1426999a1263545eca512e2f4a18c109f3842ed5f0bd254408cd1370f66984093d2f26447094b27225ceb9810d641c4f9571524ec578b92c23346996e0349765ba3e554e902f48923e17a748354e94b4a29023023587508138c628cf32211f5644097d28e14a9d92219e5785e94d23611f204e91594b57102ec5b87b2f4815942bcc09921922bc8f99a1862045289e8d32dc5e96d2b61864a8309591724ec358cd10238c568c921c21c4a93e28a254e92842526192d18a2f46a89f0a95544b8e9304c709697312d2b4c299e32461856ccf2944a9812aa2c25b4d512d50c354a197a252b288daae0b5296678c715255c4aa0e102186948bd3044f4979a616a15a5787b14a1dc25ccf192354699c61c641ccd0b093733c55d3d19a9d8a890747cd1)
(k 8 26 0xa6883883952314cf1020bd50c585272be46cc315f24e644a18b791b1aa56c9986b2ee408f61862046111b19e30c3d8d525a47c4894551c30d7d161186354a299212718f4f44a91f30cbb8c53042a23854519663c3f97d30c25a618b32a2ca87714515a648af2aeb38638698e1514ca8a39c62bebd8a3aee8f82844daca3a8a394314757cabaaa2525b85d8cea8a5e85191b1822cc658c72b219a5b8892d447c3f8e32ee51c5684496e4cc438c92941333249f6141965d86596e1c66189498e25e308978ea47c2a2a394317a4bc65896851a8e1768f92f16620c244cb18e4f97d14a18e25e3185e98638c2f51f2fa448a38f6b386184fa5e51c718971fc38c5aa962c250c9cb0a55cd50d511f51cab8a1186614b28b3afa2f44d85494a14a578619630e6514cb0b52a22a53d0af324354c707946c47c9796e679a215133c638cd23e9d893))))))
(br 148
(br 112
(br 105
(k 8 29 0x54d7325e5b879565071362b460a5656c4bd6729e1534949c85ea5e4ecbea6e16e2ba2b654d252ca5e90e1472f5a908329e2b43d96315e24c9b85d60cbc8aeada1452f51b12515eb08978d613e2f481029d0711e56c9394f23e32c9d9612722ed5915a3048b0a118232cad96d28e2bca305ea0e5cc5b92f32a2bab19592f65a44bd5118263cc085b99627c5793b24e1d49ba4233a484585652664ecc189d98632ca3aaa11251c6a9252ca1252f46aa5e3045a8af12154c2f56d12147c359550fe38c678a32f25854d1452aa3225ea5a14725eae8a11165b4b293b2724cc358cf23e2d43f92d2aa8982269dac206d0e66aa5e20e3a8b0aca114b18cb3122be9284dd255441546589353490a1a06113e4495511f1fc578c30e61125493907f2d424c9b2ce09351c8705296e20ccf0b70fe5184f8b724e609b6107554b294516a2728f8e30b746cd1)
(k 9 26 0x2dc8133c418929122343986793e27433c5b95a1a42253b13628c538e30ca0ca49867a5a0cb515550cb35418629a90a3e63cc09612ca4946a89fa5a1865094709f4bc27d3b30a2a4688ad92b2422728384fd4546c41d650ad3445645ba4a6789092d152344a308711641c548a50ca1cc4f89d09d0fe618e30a90834e51f07d24c24c6893625a519b65a83282e99e196928e343423e4bc6d947136548a7242124968ad12544c438a32361d4a686a986314bd0b705ba564849f0f633c648359a246c3448f10d1a24843299619652819ccb2b21b5330cf16a2e852865a4a5489695521a4988d8cb2964586184596e554a690e15a126619c61a21a23149f16a22c538e328c14a4489d06759c43839b0e49c2dd5509d2a449cc923e4e433cb51c624cdb14d1265e95e19613e13ea692f4844346d24a594514568b50ba26d3f0c34b40da4495e0af434e310d22c29a9088699653ca392d49c30d3910d25e548a58a5a1a514458a94ac1ec584891c612e49844a9a1941ec4b84f146324498fa256978448fe26c27ccb0a323c08a8395223e92847a7224a1d42292d1964e4718a92bcdb1250af36c5b8d514e5e98217a54c2a65ea2624ab986919e16a499552ca2bca299112559c494c113732c54d2d0b758428c5ea664e41429c89ca5a51ca29a21aa5e4b099530a2045a8a924a1fcc896511e33c9c94546c24a5b8b38acaa69c8ad18246d2b11b1615653f09316a5a4578c5145534608cb14629c939372aa908608b70513541aaa994d19e2dca893928eb093715a142354d12421a25a85798a2ba13e2a4cb49451c6928a14e2bc9ba5615e4382981cd8b4dca28c51464ac62c6315a226314a3ae60ad54caf1135bc2dd3305392162caf8af30cbd4bcbb))
(br 109
(br 131
(k 9 25 0xb7060a8e518cf09f1825b44b8d514aa98608b70a928c93a3e1121828f9272ca6044d8cf20c0e628c4c96d1024f4a914a5ccb286317226cc90cf09d20c5199613b49cc30990d23046a8c924e5cc51965186718691aa294aa8611322046084f8ce32c304972a40f65487d142594409461543188716114a5546a8c11fc1cc9b186498608b2942354688c3146534bd2a214227662820c970f65356f0a32744845ba5a18a5bc7309f38c0f65088710249850952081594b98971fc2845b9a218a336315390d22a46a8c12de49d1f0a396e24cbd13f126434b386730647cbd99623e51c14d8b1935cc24d3b1962dc4196f2c628e7199e5a830425a3e18c979ab145594968b69c616e4e87312e5cc5185ba761265ecc32a24784e49f2be1c6b289d18a1cc5197312d30c6a84e58312e30d53054adaa285ed6d16d4b53f12125a3d83146b16e146b999614613e4fd5f4ac624628631462be2a4c109e49d3b05709b20c618a32f426c9d99e638688c105702533ca114723c284a909b1d46a92f0e616e304c315928c33c5b0a93143152d0a918a19c264cf0f62e663cce90d3264acb91aa4b4608d9a5e2ba21cc33064985e97308f53cc70528b908a22c54c508f617c4795153c24c7333e272619670b74ac628d999e0f651a3e49cd3)
(br 146
(k 9 26 0x57c9910e2e46498f17a5788126213225c3f94215c34ca588f0511a65c4c30d32f4988a590261c2f4b92dc6a85793912e2f4a309717a13c2d8d30fe61c5098217a60d5d12b1652a699895a7e25cd598e16716e4cd532f225c4e5590714f4aa9630cf52cae945182192274a10cf4c4a91511a6284638c917ace8a68b296e16e2baa599e61c33d3f0d323c2dcc313360c2bca31aac0850852c5795333cae8d328a4ccb705796e274c10698c10ae5789759c6a834c579312ba5b8a92f46912f1821c42d8692966c45b8509523543e85131459c25c25c811452dc0d4a12a41ed510ae15221a5b933166194bd85b95e5a854a620fe5185498a12e30cc10c513a639961892a65b89f186142478c90c39426397b0ea16a4bd510815c49889d1463544e45e9822f25c4a8b3a25e62a8e272054912a3ae61025453f1515149e8a38afab2326a993f28416a5b8a3abaa585b8a9986152638af304284b88812a6274224a92962bca88448d333c2bc7f59c3045e8cb1722cc9f8b515e65cb38a399e328a583fa8a5749f8549972cab88509a65442dd39614152298cf0e698a3e13117351ca914760c4d87b0fe58c998972a24ace3)
(br 156
(k 9 25 0x34a6142656128a624a987f12621a6787b06130a5a8d3146564a2942142b291f3125b8c90a316e5154709eac2574aa94728a624a90a50af1524b43d9651c4a2ae20c22888695d2aaa88868612e22a4649850b89322e4d318a2842b8132afac26394728ab38554c51362e4a88639422941c4a90c50d31122945489b1c4b7151144314c927cd3284c70f22cc5c9851460d42287f0da1d4a38c906538c2a951151554a291e1a55fca893b16523ca289334e17324cd392b15e3382a5652e22cc5c8a159d2f08911e27c4b4af28a24c628a306909e1ecc7072132b685488219455451192544cb10d18a2aa5494f09934c2a44c95e28ca38619554ec294c895547c71a4e3aa18e24c5b8c22d4d50b51722cc338e306593e2cc4c98a5c4142369861124d8348c71aa2e4a907f0ca0e25491e2e21271fc4f9711365a92d1262a4af03489f4cc318d50509121d47f16647ca68a925a5b982047c8914218cb730e28c51d3b02dc392de448a149cb385b99625e32c65294368c1155186544398c917228430d0d1364bc439472da5747525a0cb13e549890cb2d4b695125a1d4d50b733cd1)
(br 67
(k 5 17 0x147584b88b9192344d50d62bcc98cf06196e345891c604151c931812ba354b6a3e1aabf92b2ce12d35499)
(k 9 28 0x49c639811aa5cc4b99b06912627452cc54eca992b13b4c4a896d27e060996314970674ed3d01264b9825a89f14a5082e66295331d2d0d32a25544d91e27628421a9d9aa4fcc0a8e0c74f4a3b0e19724e5cc972cea59591aa5ecb6951256c78a118f434cd95313357c27aa593329e5549593f2a62b9870ce51c25d8111e34c7f0c189d49c264a92565b4a889b25a24cc38d32bc13e18a4b967354c399b0f630ca9862ae64b42b8a114718a30c9598727a54c5c98eae8af84e95d2b2484a887f2f64c493b0628425d0d18a61ca984ed550e22cc4d87d18a08c9884f15223c3f8b2942608aea8e2ca3153d06a982d786a860a9e95862493a9e968b29a65b8c790d0af26ca392d0c21ccc095d14a23c5489f2a271852d6514a314cf02d40355d13a4485b09e52c4b9550c32bc3e85297206124e25ca1242112ce8509726383fa62354b70b94b458cae96725a4cc4b8bd28c2bc5092d26415e508174a112e13a4c91f27e59c6396a0fe4f8d517a2942bd9d32c59c930af32459c2d5270cb434bd83a9422ca5e85a85c8eab69450811532f48696e13a6a92d1262ca698a589728e4c49f90d25a2798212125a47d27302574e303d96e1145789313261c4d89f19267a9a0ae8399465494d1aa12e608c30ae1522f49b12b544bd95f65ce392d30e2662a432cc327651c2e4bd25a0fe4f82848996a71cc38b91021e43095d26c4eca313d1826296e09716acb91329a52ca9857186304a897b2be26c239c730e4989688917c2f64cd4703d93a5b90d1465448f14d2664fca887b38e194499a730e4b4b693d2bc4f425cc12a227a628608b5514544cb09b1842b8a3097434544d52bab384c8a925633c968c50ce12c2f8b313627c27d670fe0c319c930991cc579a62623149093b1524b48996f33234c5e96d1a2574ac84ba7a59ca894749d2f)))))
(br 103
(br 151
(k 9 27 0xb89323145a8631aa2dc65854a6644c619075946c85b8d93445953105493d29a2656534c1e42bcd11425346a93118a34cbd1660b31424c9470d32dc4355d2ca1a65e869a621a65682d50d2662bc438a728a8385e92e21a4e85b9a217a6a85b9965dc9710e494529c70fe2bcbf89b0872cc5fc7b0b8a7e4e4ae945142b38438be262584598513546883989332c34c3155b15d4c4a710d10e2bc39a0e5484f56f2a651cda9a50a5574a592519625cd95cc34c2f4d9272274514d1544594648a514e4dc5e8345651ec594c528e41c32d452ba1266a8ad27c0f624c648b9186868549663144dc5dc9ea561aa869a615a5e94b12b4c416e599451965a45093318a52c4393a0b3584988c336e5dd3f133344132cb8b719630c970a99874342653f2bc34cd91655453b12b12b2eeb98dbb5e364a39670be32c0ba508931c49f85e9aa20e6ac4e86592626c438bd26220e9e856a7e5485950727c2b4b326e5d89d8c528a5344eccb4842dc5bcb50d11072d42ccb715a548344b71546c8b28b528a434d317b27e1e4a687b1b26d4b68b52ca658338cb3142dc6994717a27c628b53552d)
(br 137
(k 8 27 0x1a15fc969812f64f4cb863a3e5085eae225c9989ca6e0b754c9c93754457d310ad16eb0843961354166b0a7624a584a882251b06211c409510f624c6cabaa385e93b64c1ed6707b27c4ec6707b0ad5b426d2d17a2bc6c857a76544af9a20661425c42cd6116a16a6289baa2365531a628aaf89ca7625a2057b13e4c8c785ed534e42dd470ce16e3553b32e24ac289293607b51c6509764c18a50a6e1523553116d17a68a1a16e16e52cbf8972de57d1b25a90816a498c563c4489d1a25942d8d90e62bc598c313e66cd38672ce25ccb)
(k 9 28 0xbb95328e5b4b889ca0e142a2951171194434a689ca8a4c99516135424aa382a5254ac16e8f951312a28aca6e272578a88b72f4494d9083a8e694a88b71aa5ecbc9a93225a4a9b0217154caf95b1aa3644096317ab28b88d55b441d2d12d2a2575611252c654cb996d28a47c4992d0674e53f1072c26842dd512a6a690e4c48d85488da3e1665b97d09b2f42dcaf92615aae8ae9252a26a8ae95f24a3d840892952344b88d55844fc689961662f46cca92bc494d90c097a544ad9315354b054cb74e48689caa24dc988ad18d2cab092d18a6253b0a993f604659392762ee65c5b53728e57c9d846cc727683854996ad8658a214218a21d5b2cc4fc4fd5b7242641421ec1ad0756c658b729ac087a326b385a9391534952b04945b8a650b222569885845298e4ec4998108714a6989f97a2dc234b307930c624af8f615232854ca12be0f6b08c32f65a86390717a2ccc50a164458567262c38638a98932dc4d8499762a6928cb0b54fc3148d13a0c3284af0b52cc188510c50934ac4c87b17a31c598b08620e22888d131194529523645944e86b1c94ac2d53116629426cc71b2408d20b70af41d2b0ce2cc6c8c79964c43d8c328e3f820ca51b24b49d8cb3443422344495f0b32dcb79071a218ee28a39534e44e9421425d8509962ce69841d532ce4fcae8a9594324499071c42dc510d098924a1cd1f2ca409b12763129892d5153d0294b70cd9a166d532b4ca8af94a3242495908d5345dc5b94d25c1c4568c959d452f652d1f1952a652d81054a3e9f89eac20a916e9e95e20e628c48c318a6585a91f256234ac95d3642b43d9076ac868a6a5a0a9ac24b4d8a7a5bcc29712fa5649f9512969b8a88c54ed21)))
(br 100
(k 8 20 0x1fc5488f26e49c628a517a0ea4982bc9d2dc23ca30b73441ccd50508e251453827c9323c6a8c9a3e17a21c68a261265784796628e31841c5386360ca293d32c0b34fc6893e5cc4bc6b0874f4908bd0c62589791b24a2bc9593724259c5386354c4ad47535654344bd5d12f5444389324e17a6286327a18a908499462c26884e9aa5b97617b22628cbb2da2423a94b1664ec938d50f66082625e9761ac1884d0f609d14621c9b284578568c12366c99714e1b21d53b16508394a9d94749c21c539aa13eb698e0d951c21cbb16623e518c524216c498c124e7185985090d1964ec5993e2b41a8d90d91822bc7504f9b2528acada1669383c94548427c4c8a13141725d9aa13e4346a8578ea274ae8da2c22bcd108723e354609131073648d86c8bb49447ca31454ec578b28c3a7a21c579452dc46d2131cc3)
(k 9 27 0x2c252d5317a43567262304688c714610e1866894d18224c989610c343421ce30e352d4709323c494a892d2625345e96120e296c886390714e2f460aca4f8a58d10e21a4968b318a34ca9b8a1464ac6090d25ad086889732c18618a639462cca28518c332c47861afe41d3b05487f14e2b44e9510e224d5d14b43428ca510d34c345910d21865c97b25654c6596e57c5b94b12e41c598753443f8638f234c538af8b094a2d4519392ec294c30d21611c4498c332c1c4b088210747c3489323421ab0b0218e2cc991393041c469a4a16aa88bd15d5355904b4b714e5487f12e16a25c608ad14e21c9f10d28c2ec5b9661660b33050d25a184c30608a910e2d4598b927629c9325a9f857c931a62ec4ea620c130cbd0bb172265510519761f45293b3442a44b8b71123442dcb513a132518c332d2f08911f17a16e4f9760c130c931974ec3c8b91321762dc5e92f0c64eccb8b30f65486889f21aaf8608499763f82d4d12da15c5189d1322f46399610d304c510d28e32c5ea4e0e20712c29d8cb17a57c98a1a21ca38990fe6982a46387b30a53cb9ab254c31d471262f4309b359d13)))))
(br 151
(br 112
(k 9 29 0x16e2926d89991334a609b51922b427c6d88f514ad93a3545a9592424e49285e85e92d4342d9972721e4ab8a130ca884f8ad28e23c9b9512426995d10e2b43b9130a3a92a983192e2dc872be60cbc96f0624ac57cc79495444b50d16f62c3424ac9091b28a4398b5cc54c3987e17a5144e8d1192294608ad1aa17ac58b61922c2a492b1a42f4a98a29a25ec5a92b28421a2592731e998899961aa5245187316a4844084b477344205130d112d594d328a1a6508a512d2dc285511920770e44d8c928a2dca18891475245297a1834955f15b12544c258a528a6583b8a71420be49ccb1272dc49db303344c355530e624a6483197a2924da662929593e0d511e1a4cb96151c524a32561aa688c488f256508ad0412dc908c92be618958ad2e660c548d32662ca5b8d1186579760a10b2a964eccb4349b94707d0bb27d2d0c928e2ba6da7e0ee2bd950bb1b6958648cb56c32c5daa213e4dd391392544b4a3a921b69085d94921c28c6588712b354a493b1b630cbd31414d28ab096d2ce50c8393a654ac9512725246086322615e6892516a54c5691b1a62f47b16524262c8d94b35656c9b85ba5612c2dd3b04f8a93a44c8c55240d29592130c30d830648bb2a53314916a3d84cd45236354578a50c6524619a21521cc5a8928f6ab8908d12926585d8c394728a55c2997b2725b4d09592a4ae9670f608116a548c527226439a9241c5b8d30d34ac6194d5cc27c344bb12e33469a2604f9022d525122524494af13a4ac2dc4da0e1523184d9a624a3285a98a6d84cc4d88d11244ca902996e44cbb0ce1523d8494c916e25a5d99a0b73344b9b62a6318928af20e698579862ae1425da8e196276549aa13236cc5434cf)
(br 109
(k 8 21 0x2ce1526189f49cb785cd331823b83f83b91a478b78a95c4318649364e83bab213a28c24c9f186a385284e8c11462bd4d25c2be4e857a4e2a4a397116a25cac8b928a4482bd335442768992d0cb494d50a941c51cd309f1aa494a48cd0ee184648a12425445a84b9824f4c50c51522f6a68d50cb0d53a4a989b1462bc2787b1a6998a11a2484989512b25b86294511e11c9390716e354bd04b93224ca389d0af2f43d84b8bd15e6584e90d0774ccb70a917ab684c8b72cc15c1c48154451c9b09f41c2f4a389b09341c5b93b34c34c4e8a5102244548bd28a41c688b32342dc468a120e4849889b1666684345e9211264eca4a9a55c4f8b51522bca897203893917a41c969452944daca284598b72425445a89131420e548b313e4ec3b84e95e15c2bccb324cf)
(br 166
(k 8 25 0x266678d3142244a29792ca1025c85c8309125e8ac95e8685d982544668bca621a4ac99e5c43f9472c2684684b914325c518cd5741965ea9215a4c4a49b20c62f43c95116a90851ccf1212eca192710e3346c8ad1463049d10709b434b28911321365e85d99a23c4b85e95e2740c65d8d32dc4354724e50c518cb0cf17a27cac9274cca50a5172244988a109b2ec668a310e2bcbc8ad1825444e846a4223c5b9862662a2564a38b51aa4b4cf292334658929b211a869432429f815e5282f176514909a65e44d89319630c684a28bb31ea885aa9223c9985d92e49c304a896e5983085d84d96e2449f89f95e67844ccf274515210bb2cc6085d946334619922ba2b4449a12a22cc9d8c313234c83953254544b293f0bd2d53d)
(br 106
(k 8 24 0x5845a8b72f259c4fa5a4e49b9a625cab853aba514ac88728e28a5986298654429460a564cca90b619c3b88f2264ac86925166574ad9392a251c2b86310e9f85993a03bae22e2868c30b3ae2a388696e9695f12d2baac85ea6e2862f4b79a11a62dc2f4649a12c262a8a24e5985652554421cd08b7266514c195f2a29c82cd732be24cad89f2665444cd6154c0e23048398b5952b2ec57c5b88d14a51c4b8bd12d21c57cc30fe1d4ab93b34415c9b9a12562b6a197328a186345472ae4ed310b70498869962dc274b3172b087115b2b48392b2a40fe5d9a21025e8628539962d44b8c313a4ac3887f24a57c910b2a2630d310bd2344b45952b1a218a5e87316610286865a6214521a9f959272af85b8c549457cc35cc2de4c4439524cc18448a722342d89725a34461a761962f4688b32ba4e5511611224ec584b2a1a3225e925262276a89470fe698bb8cb2f665ca998b0ad9524ecb31863445155155ccf)
(k 9 32 0x1665b8594b72725294b059ab2a296d0b3272698c50a38b28d351424d2b294bd9391665e4b68a12a41660d32a4a50ca1ccc88cb5653d0a112b2a4610b30a95946c8cb18aae85284c95232c910bb1724ec2ecb318a2446c91a2d45d96515e574a92be196b89b51123643a97916127457d39093314132aca1a196928b9049a8a4f4ab8c314e8d96d0a528446a7e1d24ad310a2a0e2a4264b51723142a4aca4a11a6c87b0bb2724dccb1072445993127c2cca2a92102a8883a422b45641425b96a26c6c8c49761845c8ac8b72042e57d20e236908a8996142176909d216e578495212a4484b293d196528a895a2b232c508a516a488b29513142fa528b51962dd310911326c4548a51513a44ed212b651c6c98d32224a9698926218d5156d08159415cafaba16d16a5948108218452921262328529892ca8d84ca1ab897a16514ac49712c21c4ac8a91660b72944887b15a5446187f1666590727268826c5e8a1294294d12e25745985290d35641cbb12212b2dcaf852a1a27c988bd0bd3444c57d10d5e42a45293a132ac8915145cc550b294a6682f4a95b4515510af17690826427ccb2a44e89b382244ae96935a5c45e9512422dcc50a53642bc4888714e55c0cb4fc5dabe21c7315328e5b89f17a17a628abaa221a6c89ba564842bcb3494c9)))))
(k 9 29 0xaf47c6194b2a22b2a389d306334748a32262965b8d30a498652d530a4a1a3543c8a527218a96a4e28eae88f9a220e24c5ba56145534a98c31464dcab97d21a5749694348450c998c60cb484548a6a6e1d432ca72ca242939432ae354b097d2264e4aa865a1a4b44b4d12ba3d85b9210a915e748c30e632c1a690ab61063a4cd0e95e44354d12e256485370e9544484d10d54e48394b29212e899472660773443252b13a4dc4b8af2263345352147ccf0e928e16f18e1cc292a6a4e44c47a6627aaf8a4afe62428cc915d55c838838e94ac5953114d5449d14d4841824789f18628a2a5071532ba41c5145a916274594a908f6249896e28c2dccb24e2a65c8595812aa11aa28cd3123042dd0715f49c5498e16e6242844e8514d32946bca596a2cc2a6a293224d4d03993a4acb895917acaade28a49ca88b910e64a3e057cd32aa449891728f9132a218e938c91c24c49697d2c2434a9a7216e12b12e2bcb71614844c495b2eab8c912b38416e528e13a44845c9a61212f4c713d25aa68af9654e45c4a2a8e0e11a6a2aa21d231c988a5098afe57d6521a16e9c9496cc4f4a69492fe5944c93961c0ee5ba665b8bd1c25e44f8c91663345789d197534a88751452d4515491452966edc30bd61ca38b90e232c98874a7a8f85a8a298e3245c97d292544a68cd2c261c869390b74b50733c0e62a49c9070c228aaf8608ea272689810a35443884ea628f92721a25c969aa13e574439470c13a44ac7085854735539065ac2678970b094f22630d9755c2de8fabe1612aa96a4e14a384a2a0e21a2ca95afa1aaca87497a23ea8893a9217a9e870a4219e6498a6d8d9))))))
(br 115
(br 93
(br 134
(k 9 25 0x12f2424e87509d484284b5152d087112f4949c8791432465544f9214a413697b6e46c25e5951d11d48c8dace17b4bc989270bd4a4a7b16123324548bd27246c6190617a30caf09f1c2a88a392f12a1d4559392362bc5a99a24e46d1505726e3fa929385a9b22dc5383f8ae1868e87083e2061dc5986317a4d8b28e61675cd294bc49ccf93e0e130c4f08931c11d27d431a125a2952f12f5fc2ac711712529c9552924554f04fa7213cc794d24eb18364ada5e1cd1b0b996712630c8d8fe64c4d8b318e40c56c9f2c6c583f9065193f19e24617327297ab65fc9f897a8208c4bccf0232a2b7833c931cc4bc5f1394540ca4fd734a45cd4332c23a3886ca5e64412aa189b30c475211211444852915608d50cbd0811e42340c6a7a8624c18c7f33e5fc5591b28c24a4f8af2b22548eaa22522f4a905297b1c45a93912160450890aa24548d92533c324679513340c648c39ac64bc258cd29a25e4899628a2d4c8981236484578948fe192718cd22a5444f96e8382869693123a28691a9e494bd8970fe15148d8f12367c14348c951034dd070ac93ec8829eac94d2547097f16a49494931272b78919070e114f48c792624e45f0a3070891104c588b24a26c2dd1d1596449f0be938cf94146c54456495322384cf9414fc25a6ec5103a09b685413165cc51d1d14741c5c99126203ba623f8b349c3984c44f0f22dc8e97117a94849d5b27e41c5b96f13613c2f4bc50429e979c24c4c49510792d45c8c733cd5)
(br 129
(br 131
(k 8 28 0x2222be648cd14f071a224397726629cca84b8be23a4f84ba420be8da861220ce648d530ec186a9560ce6784994a28e2869793f0529b23246aa4a4849c94514a564aea6e594a081db660c6b19ab12656c3354312f4fc4dd151412728d88da8eaf8fe31e53c6785f142274c89952ba29cbb91b48c1fc6495e30e25c338cf15e618a291b2f40a894557d253165cc53911286978cf13e1469089292e15a3f8a197d4fc2b56309f35435499a2a1464851b15528a354b391b48c2f48a95e0a3304122a795a62c254af2c62746688704f92a1f4c90ad192618a70d52e56d23451c6a8a48a8aba144438a8a9e6644455f24a97856523137494d912351423aa8b1614f48d63187272a192d15116a294a08c913a2f274a4226e5153d12d45427c8e8a18be7189b92324a38c8ab4e242454bd27e2424749e8bd2468d85e95e4d8505230e31569c93d17b4b4c385e95e30490833a662369f8b99334bc32427d1d50ca9)
(br 116
(k 9 32 0x9b830c40abea093d05e28293a3618ea68a397a28e4f44f14127c498a49a7564a99212664c451d2d22a4957f2be24cbd9832a664c3395b1561dc8a98f33e504b19330775dc65d3715a266a79471434b450c339c228698832eaf9494dd1b12d27a61a221361368887f1c257857ca28ab36e3f89b07e54cac94d2ca27ca484fcd913f594224a1a6e928638c14e456d3113728a46d3d15e27e9989311b0af4e4a1ace2be50cbf94929a4449993151c57ca8933455051511333846384f2b627c5497b28e49c69c7f31e9186192528e274a188d9aa53c0a26a94914214a6684eb122d51115d0ab51cb915e31699892a5a0c351c5594d2664b49509528e358a896613615e4397a1c2908c109ea36548b48b91aa544aca4e0ae1366a849aa221c5ea460810fa9291b09b2e4a393126e03f54cdd94129a4dc5e8ad50c4154929e1c490838a6629a919273652f001a8e49421d1115f50c53c9312562c8a843a3609f49d7f11120a6189386b29e528222a7b4259c528c348c30c408b317a48c708ae2222953310626ca3)
(br 106
(k 9 29 0x12323a1c4438338a347456d2328e5445c87133ea789b1c61468a843a224f92535e02393e1dca33164443c9450a34dc8a95357c27249ca091128a4b4b288b1394554f2ee38cb996324a54dbb32621c3a9692c626cb69651c64f9372ba5149291522254c91b4e23a146938a92545448a9bb2c6514a98953264959109399353d430870feb38888be13348ca39254fc4b43c9732c66dcc58832a650ca299f3224dc92afe0a6a4e494a189324651a3632621c469472fe678b38969392e4a48a7afe5c4224bd152254182544b9272324b88bd12ab288e9391dc4cc5cb760a79915441d2b2534a08e133aeb888a6e089172a7855a92384a68bd33aa38a49512826745492d29a5c4bd96d14754c5456536e21c51caea6e57cc58a3a362929399111d33c1fd33144144439710b225499861c8718cd394d17a57ca9a869782257f2a6254af8448ba5cc5c89b15a59c2784f95b204888889514fc49c5f1276ec4fccf9c624c4754719e4540fea895b2ca534bb8af95b4fc1523fa2a0fc38d4713715cdb92713762c8e89b89e1029285499e8d8524cfa8e4945cd331bd54465d370b913a568934bd05)
(k 9 27 0x24aaf942142a8850cb53645549797238ca08aaada0fe8a8469212869e85292f32488a9e2843293d20a2944e8b522a4c49698924a49c4dc8894f0c94e47093e24e1fd7f1230952fe9b99a2f426eaf98615114e618c924a48c988e327a8d82ac8d13d38462d5102f0b9335270b932449d1b11b26e156c98972460fea38a72e62e65c98608130c9d00f24e0bd334bc46c21d373764f46388314e6bc118e30c753d4328c2e4559212364f4b38a117a4bca912f26e48c4192d2420bdabe102c189893d28e1fa5e186b98178c620ca315f58c07e51a9e11a46d530a31371fca28ba15f2553f11b11a4984195f0c624c9393f152a188d97a27c5793616324eaf98b0a64c4498a199a08aa7a6c8471122a49c92707e4153f0828feb38e10c727aa092d13f4cc50c1fa9e09e494bd16748c18ea791b47453c9b8c72464945290522a2a45e9392365fc335271365183f9332bc5fc1dc40840a4e2f44a8cd2ce2369f91524aaf8578764b4c30afa3649457c579632624b51123a48cbb89ca8e53cb399e24a23a9e9a112a504988dea6e2bea98a189d29e6d45a8970cd66d1117315366d8b10512a5149311d48c2e4af0b94b449453d4525a4147094d2824f5331511372e51b15117323a9e96728e4cca18d626654a5e5689089e91a2f4ac9670ca11ca08a38e213e2351d04e92ab288d93115416ccd24613e518578bd9862cca785f14e9782f9250af1922f52f2423344dc950a31b24951b49c1d4aa8a315e27c4cd2112215464d23384254a90449330ee51c9893e2862f84e525242bf89089e08d57d1b05f13762d2f0e129c56cc30909c249ca18ae2425484fa3a1114cc7095e8282453924a46c2f8a3454c1))))
(br 144
(br 116
(k 8 22 0x18e46c9f9372626942e92325a1b242cbf91b16e50c33c6c8791426248e8b72f5450b7514968452624fca495321658c8147c2a6a0a6628aa888391b4f45a89185a9565148e9511531949e8b8afa24c669851422e44ea9a26611b2549ea3aaa82289516a1a8bea4a1c5204534ae94209f6549f94f15e4e9a90ba0ba1f44ea4a33667850b1a2a6614b197d2d25b4af92f32a4dca8ae225a4f4638811445251d0d909d42d5517288814e2ba8a2dc305251121029e891aaa0caa08be8c14742fa3292324c889c2089222b79332aa4f48e8658e241c4f4cd1070cf46c9b0cf2663f865a4e28a33c4f8beabe474938b91561fd0b07f15624e4196e2661fca68a099e46d230559124f4c309b17f57c9e888a364dc26caf94d172515433124ccb892736447c4a89f24e2e45989d28ca5)
(br 96
(k 9 25 0x17c810fe49ca691108127c5980fea1a82614a78472826187d34a5341683ab0a5b86c87d48c54c8d8710888e6a192329e27c6305d0ea5784094d49c951522ba13a67c40891992aa91a24e5e8a68aeae64cd2f081194858ab05490250c468b714f42c42d2308d38c23e5ea0e2161a97927aa289392314547c859333841464bc5b95527e708a115e27c54ca19731592a6998d908138c85a2213ea684bd3327a5e8719669287184dc286579c62369999a15e968bd25438c3d13e36a5c896b4a2ac1fd4503a8af13eaa89a4bc85a3a0652ac2aca70972dc1949d08b284142a293e12e448a29720825e85389993e2f46b08130c4b47189728c5352709f2cc57a5215630c2551f0b727c598be9592f40e644a5215347c8b1332225e45b929262274519530774bca18c31b24980f48911b274888d92ba514bc89ba5e25e98888a4a11294b5216e4950b053489564928953522e44e8752623282dc66a660a6a194527e0e69b9271734bc1d45f1270cabf84e8ae332384858a962c4dd1d17325450d3120505)
(br 101
(k 8 23 0xc72862c63e8a794a67c284490b74dc2dd1b0512524e8248ca2c682844452a864dc8391b25e17a2942285d20a5b8858fa408aca4a27e08358cbd93750c8704498e12688b1616aa8842cc723a16a9492f20a14a92892a6e9383890b28a286638e611c0450ba24c3b9025a8fe09522447c3fa0a1c431d1d0a7444cd0930931944a83e96e2949b8a288fb128d9550b76746cc9f045a8a5e897a0a14e0e24fa862869384f8771064a44498e1262f48288294a5c43513a5482545d0fa24a4e84e88a1341146113d2f441ca50812a49499213a44453423ea2a4a6449393d2942955512f2a451529145324e1)
(k 9 28 0x4f88d12504aaa2094b898d29a2786113a5b44dd3d25a88850a8a23a444b895325e4951b13d05ca224f44089e5fcb19710b54b45351b12d42c4981d5115b4509453644485b5450b54f4ce85ca9a20e4e841cb513a8d867a5e2cc4489311a9484dcbf8af2da8889d112aa85c867a5232850cbd88318647c2321652833d07504514a914f07f27a3489994a59c9890b5342249f31c2f4a0a3e4dc31d2507926c47d2f12f2bc23aa699a156838674bd0c617c3f87105f2466388f92f2d492a3609e1dca88ae11d2848d9c619a2d40feb798e41c3c92525e544949860a52526393a26e12ea789b1261f4bd88d2d24944f9592a22bc8291f25e8883b87f1361366384447d27c5792f09d49431cbd14513a50831d551845bc5792525e8d84ea526485145d05f2d413c712ba4b4aa83891227a9288f94a30666847c2f8c726227c71a4a828448a519d6254104f13647461a224083e8a51121fc88893052902668c913a27ce108d07d27c4487720e29c708af1164bc648931065496e16311b22248c978fe3667192a21c2245e91b0e3325250b70d91fc7087941442cb313d2666381cc6318e2f459afe26e16e6383f1c226c438bd25ea78114c927c1fc24c9f16626c9194f0e25c82e95219a1941fd2520e26ca19231414bc2a4b3a362be6194f17a5289996328642c618b313e4b84a91113e4bc5c8bd09f29492a5a14e332278bd07724c2388926225cbf8558530e6a794d1362224a8a904f2cc204398988fe4743293e38c1fc4a8a946cb509b0771729789f16616ec789ba9e31c8593d1c60b75351f49c41450927274a3))))
(br 99
(br 159
(k 7 21 0x65a624b49c95b29e50cb68a92ce196354889410ad41529056a0a9294710b5fc2a6889331868f8be91528e266af9d232650c5718b1c64c52714d48c2fa2624d9d259c26ca199a30c9393d1bb62c7192346c48c5051b22256caf9332860774450b11a30a4ccb9a0a2ced48e30a11029e89ea8ea484d95f26267cc89152721acbf92527a46c5685599a06921c6a87f15a30c9e86aa3e748439962f415a3f91a0fe3a52712333c83)
(br 174
(k 9 31 0x12224a4f94329a17cb68ad684aa893b1659c9e84fa622b2968969451aaa78829375fc20c4f9274a44141222093e594a99313a44951509293e056c5a162864c45195520a3a48a9252824e4bf93d13e888988a79d24dc91b1e2228d8a391158c598e32e6414159872de64da134e147564a796748c2dc4b0c4956c59531891893a4531112a6bf891996534928b394746c096a3b2e12d2dc7498615630c5997336620d270889231050b47c1c68f94d14d48c9284f93653c35474a224144c488a161d250488a86a48a491b21648c4199e09cac65c5472225045057330626ea989b9b22a61128f8ad4a44e4b1a7a1124a51511f2729889e8a316347c28c9111c222b195342c21ccb04f56342c619531cc1945048925260c8893127c29a948910e9444c1a9e2364a49c94729a354504a324a53c10628cb7196294569422829890b0828c64fa4e2362629295929ea1abe0aca9e13cb707e62c7497315957cad95311b59c2dcaf8b391153d430b71aac78748d514c13cafaf61272be54c399111fd6f14f19c26d9307f42c1fca792332c2dca30d533c57)
(k 9 26 0x444415310e65dc4f94f2be8f9151c627c448734cc46c8d24a61cb785cd3911238ccf98729a2dcb794f28abf95925a2624449cb122824d89693351c2b52912513351d0b1632366049c9871365649690b0a95b53d0c48e92dcb6a4613613e58cb72fe70c968bfada6dccfa6e25a42c8da8613341453c9b9333a4b78a3a3e6443a46aa4e0a151d3d00fd1b13e2f43994f3a45191d20413a4094f29a5f4519391124f4cb0a33344cc5352756451c4d91f2a6928b196f42c35426ce914627c8f8e329e4cd111391aa12c4d8810a344428d272465bca28a919e42c3f91b2340d96ed5f2de28c7192350d49053d1113349428d391723a44d8a39525fc156a08a149d4908d33423e8897711a64c17d3311f4949c892a9a2f45052914f13c47d2309622c4dc9b0790633a49f2165b80fe93afea184f8a495226c858ad2522dc93a0a1d267af623e17113e5185093d2dd391361c624613e5649c93d18d4f50c1868fa4a252bf80e64fade23ebd95f4dc324b889b88135447ca517f2445f0e90872a68fa3613e2da8fa9a15232c2849e96e06346c9b4142dc91937376524b695f1230fcd385ba662444f491a862c64a57f137534302318c31922847193327a53491a363f858d390ae53431647d7b0e9624b729214d48d432be2869983fafea08a293728e5349998f2de2841787308e2c63b8a18be50427c9b1475fca48b1b524f50b14933d67)))
(br 159
(br 102
(k 0 0 0x0)
(br 94
(k 8 24 0x196a188715e9493312958c358952fe51ca08c4ab22462cd2f1812868384084912541cc30632b24bc548e61295342b56742c0e658ca195f12acd891ace504bf95914a5c59108715e67cc293712a42ca694132248c9491554c28a248910ca828468ae28e42c4388320e244549052ac63cb18b3142534535471c23244bca715e27c4bc951960b65495912f41c5654312f24a50d2312342cc109ba0a58c5152f28653441d2924a29a4bcb98ad24a5247909525e91826d2f20ea3854a626a8a08a996329a16c969c25ec999372625644cd1f09b48c46c5518923654882a862fe8582da4e136282918bfa162ac939b21233849792d1254c46c96a28e2844bd4d2b25749e97d544e9)
(k 9 29 0x9194128e57c8591f25a45441846ce925e66c82b264a4bf86795aa2846cd521c3a46714550c16ca72722bc35421c578b66482d83b85b30424cd54cc2b2828279023a41d26092f17493955067a0a8a86087d14220cab0331e42b4870a125448d4314a32446ce30b3a5e414bf9231062feb1897aa62b2718af96750c46c7492f4ccd51fc3244ccac9aa302948649421aa97a0e2364543628d989061514d52b24b4938978a642c38cb195314a254388ad08220c438af5fcbd83a4d54cc48d4314141c354c92443a4354871452869795527a284838952d420424c7081cc4f284968891aa20c53a5249c8a8a1a461026489d12f2541cd410fa192488489d21d23850b0771065299629a2664b47094f167534a98f22ce4390b20a4c4938354a78f221c9c95318214ca489514a2b23993125aa18a1857a9e9184a4d5262254a89472a624c8592315e3649b13349435453c950926444690714a4a432ca1081364558c913a2e442cc14444149290b14a51c6492713641c88871246d484099324a49c8f9512f65bc8295b31657c298a505259347c929a934e5447312d23ea98afa862225794704b41ce906720a41c9c92515e7193e20a3844398f24e24c8f94d2521374b44dd2706747c4452956422274b5223eb98e313126647c9392934e5689395149449494a7a12719c928d5294534b79632f62b4928e348c19cc91490a69c9670e127a3169492315e4cc6c8711922b6b69311a9222a88998d52a46cc9c8af49d2f041b0a44453d0b0956a4494a6a66102255730ea2b49e8648a94a462d2f05aa9243996598c3)))
(br 94
(k 9 24 0x13309e91d5642e8c294f48c82a8a28cc7822a8e286b185954516d48cc094141c12c8fa9a1d247c6790b15e53491891a6628ab79054dc48c495335f432d150519823a497a4e0a8b1e9789197d59caf9851362461f8b3afe58cd184f51f51c30cb189b24ab784d89733c3048b11f41c3a4af2868d859d4d24646c2a50722a494a182a4cf5cc5647493628e5cd0514524e5bc4d9072a221d2f354948c111414e609924b4bf864a864142b4609330e62d88296616e30ca19052669b89293e16e2bc6194f1e446d410e111a5444a4b70e64dc9987929e33c4f88da82a688297b42c01ea789f28626c5792a12a266978538e691867891a5e438b989b11b33c9983993e286a789794f5ec5b8bd93312c4bc8735447ca698334e27cc998925a57c9b9592fe53c82ac624a26c4948709790e8d93129a58ca094709724a6788fa6e1369189f11f42c4bd4309f1365b8999231334bd4f091ade1528f9432fe28ec39634b45ec6c95e7488d8a7a7a8aaa613e29ebd86754d292b797f12f57cc48355413222550714f50c50c9ba8a2be41d3d14a41457d31147454748b285cd2957c419312922446c9151535444bd5b09750c8294709b41c5b851a1610e91a4a0a89aa318b30ca4bc53ca692f24a3a45097315a26ca31155a40bc8127a1aa948c78ae13e6c8c3106938145492b64dca98c314e3244b86710e1acc486498f16e2945746c4f4419452e654c92840852a163985196e67c4f498a9e1d227a8590e14f3a5690e924a6c85189f49c4f4b316348c54d2f1631568386c89114661a3e1aa0e6979070ad2a46582d9d21968583a49b10e9284d84d9d247d6933d5d)
(k 9 21 0x304810d20453a4e10ab13e3e90b24e1828a870b3a0ba469430c1282838309220ca1f4a30e127427d551412545a84097d3a4a391d2ce28c4d8ab10e8d874a4e17346c4e92d13649893a162e23c89511b48c3261e95b30e282be8bea3649c99a5e24eac8939533264b49791d21648d4316d2f6604afa0e6a81cc998b546c4888da3a0bebd88fafe1f43546912f53c175071824548585aa4e20e4f8b9a861269c9962c65649183548d29a4453312312f13e544b7a66146308e309721ce109311c44497b6612353c97b0e2de4d85445c93d1b25bd2f25a5548a92512f10e8f87094f11f222494a8a5e9989795e13647c9f13323e4f4678af2357b05f25e2e44942e499a5e2e6919aa10e468979231d44f51f15e3652709b90502b47cd9b2659c9e88713661cbd92311f10527a2d4a915a10243899a2225cc382bd2926c2b5510d53a43a46aa4a33253c4d86112e2665685690e10e5457f15e324e106516d53c4d9729785fc5358d5304695914aa690527a26ccb97731e61cb396f1375fc49d1f31229e03ebd89b2fe61d1115a05354d9342cb3)))))))
(br 108
(br 100
(k 9 33 0x1e4cf22a3343d85f25e1dc3389f26c5382494b19a1cc3d8992bc2a89d18205e9169891a08a3f8a58a599eae85992a20422c338b317a2c81dc7195919a2744d91627d0b08d27e27466a6614e22aab946166304a109f8a31c6554b325e46c3fa4e18211423c88829c730731fcc12542048d03d27423ca50e327a23c4692914a21c4d87528422c528ba97a27c4e95e25224a59a8a0412f45799e9085685998246c3d88f0e628d790a30a1a364a8e315326c2d87727e2645786730c12f2ccaba7e2bc398c323628c7113109b30c9284109528413eb79074842f47705eada298508952764a4aa92113e2f52710725ea78e312533c5d44c490a4a59a1a10225e1970be2b93656c4988133e63cbf88b2cc468bd14e12a3f95313a2229f851a0e46c4f88d95a15a4949387f2364fce31271666084bca727ea184699e19b26c3b893182444a187d10622cc294f13e2b55f40c3044c423ca1182b79812e215323c991295b449ca31275fc5bd7504d94644c9f8ce262a089185ecc100f4944d96d0ce44d6f146ab8c187f11a26c7d12724a4c4510a0936c28609310c1484a08cd42c11a578469672262bcad0ad2544fcb389113a574819211464d85198620626c6194a0672b50b1032cc1c48584a1362cc2cd0b1451115718627aa687f11e26c4f8af14a2f4148712e2604a0ab2136262ba8a32264849e90d46c2ce3f9212be4448696528a19aae94f0ce27c3e8910e613e274569822ea1cc4c94a15a1fc610be2220e626ca130c2b466a362ba49c4f93d08f53c3896728c49c4687b30a4346188d925146564cb98324e4349b0a54f4af0bd07f2b50350cc7)
(br 163
(k 9 32 0x17a11e869512f494a5e618831d22b4a0a4e25e5383f12717c5354f14d47c252619822164356f07716c534a490d22250c2d94f2de0fc42d1f58c12949cc31fcb38186868a52ce3a48889320e2b4609221d54b05591f2f5530a332e5cc8395f28659d3304697a2ac568c126617a539114fc17a558a312659ca194b21a4f84153f0fe458e3097a9a1225e85f0a32e43e8a194a252828a690538c4bc9b09744422a51a6617a49cad0672921d4b50889564f8b689b2be54493a7e25a25a6192f41c52c4b916688458d115a4545a97b2be0d14fc7f157434cf019c7728266cc79712f43e89303b8ce414948a5222688618bd2541fd670d14fc1fd430cf2b4435531432ca1f4c10c122c28ce314e8d8444ad0fe30cd0869102524ac8b5132414a08cf14e668608bd1122d45c98913e56c8393f27648caa94d1114f4a485551129a98888b3228225e8894527abd95f141262654bf94912a5545f49d16a1444f85c94913ecd8e949c57c7d047a4e718b890712657ca8897ab286898a2a086986a69112821125c488b7a4f4418ad116334b28c116a1724349e98924c3e8e308329c4bd2346c29d4340c53455529282454869032264fc9d93108d22630c53d313a44cd572461f41235ec9b4944fd2d11309f48c16d3708f5ecb190309f4cc4955f21a4a5430b393357c9f871a066249490d2468d8a093d25211e8a92324a1868d85d51b2c64442795d25248c9997b22659c3b8c619a30d1f25a51830c5591b17260c5ea821c44689129a292508aaa622ae8a85e875262928a6a1a3449488189f41446ca5125252344ad14d4fd2705689f0ce2244b95922a4d8a315949c305252ee12c55d3b0be17a478519721a22ac8fa2618227d0542cc7)
(br 170
(br 79
(k 7 22 0x28cac8971d4af9152465bc9f90315a2065aa222542bc8889d112204c109d1a42227194a20630457a4a1213048d132172294e90e914648c3e87493650c28ca524e12c2744094f24e0a4388892e21443487d11a3a5210a509b59c399211462444092a1021824fd114145ec27851a4649caf0991822943e90b09a2055931c44460a0e133304718ad21a4a45988b29c4145291121638ca889b11a2b477)
(k 9 35 0x52a364fc819651d2494ac8810ce26448c4844d89b9463a8594a5344294b30a5234c309d4a42751103f9a25689292d0d63349892120a4f494965094af6a68a32921ed11254990f660ca29492664ec2554d19a4a43f86724223e5184b2ca4150b1232ae578504a549c48d1b04d8472b55f1115642b42b48893274824a28c819364c84d90b28a4b4b292512244489921146529290e625c294512b2a18a68a305794647c9f96f2ea1dd110d14f44c494a261cc449652922743584b19a484444e920a5648d03a87f1365288d20a5bc9498f04e286ac9111663a4c304893f444909332be604a08d10ce224279430fe1468d88d1d24098e13215a1d4909491322249d857a4624c8d07534448d2708d204534b305798e40c47c81096414688949665648898618e2b4938b3274c11110ad23449863936242528631112cc2949707528c57cc307527e534748ce15f31c9893f07225c498511661f4998c340c4488292208f08a13c608af1d44889309b2cc44a8252426c0ea438c308e519330d12944b8cd11a3a4812e42528392519a46d0d0b30a58ea6893f1823347189098649c448692062945453b12a0ea4c9490b343414a3a8b22922b50b051a1a339592d42224cd032a248c9d9592ca5bc8f95f15e22c948b519a4845994e13a15e22243972224ac874868946608970751724989199a15e4a83aa820c32e4810c11a430c54cd1276528618c61dc3048b08898e8188894e20e8686393208748c4689b08d2bc6088b0953441c8cd09624c334a514e56830d271824a48f91124a598334a342c83))
(br 177
(k 9 25 0xab14260828cab2e44dc9b099a0a6784d97a2228a94b20618e918748a329511146514a490d0d25b4818a51362645e94b1825a888aa22668383047f29c18e398529a24145a94b17a40d4304d8ab286888a728a454508952b2174478990689465a9c6095544b305598221c4d8a522a3a52705e94627cb78630fe54c4d92314e4fc4590d20617a172818ab22a13629c9733c48cc31151d29389f90326649d431030e223c4c91f24e4ec5944a9822664ec9391f3a4594c31422b233cbd13d182be89da8a24e9192931c49c529664189e8b3a9a4545e94924e40c9190d11547d1b09686393129499a2218e4f8b528a5042351b10b4fc27a68a2a14a9d8888b94a44fcb311b40c42c8f97a15b534a79332764dc5a8b3206504a293122a918919455445049fa4e2064dca09950c74b4ba91324e4eca28bd252a195a0993a430426cb3444508304c7174818938c148c2922554d1c62ac9b9152ae3a4a314a2062ad1b0c134428c28cc150c8389f90329c59ca59752062348a899182344ad1134342b2479050c62345f51b24618e4f89b14b4fc49cb30a533c8397a262504919452e491)
(k 9 34 0x7341494840833d4f2948a84da0a74826ce919c2d47112714c2049914f286494a308908129e1cd592fa4a450d0b3041221c8820c1224578be94f2ac2f50d14e2d43983f99e4a4408a51744a507041d252e4e305aab241c2bc63a862865291534431c559530c738c2ad0b16625c38d1f10341c67a2228615e1462bc83304348499121dc28c870fa1564795119e096a168888895e57c3f96d2a25248194522a5a89b9360e228c55932294304a721a0c11cc4b90312128ca89660a71a2a197a22a26450c59895304528e34fc2649184a87f31c5a8a520a2bc8a9113a405e8ea52523096194a590d12eba88f10229aac9852362162243c89b45412f524a19512baac9d2103455110e92925350502ca0a4449d05998231c305110bd414388409d243426d592543044094312648c8a8a191e624389a228a3a44f93314e2ac9d8a6a622cc5e92d28252922b8826d032860ea5c825c1894a6396d11110318e228888e25b4991711644fc7f29e27c4b94b11e46c8f93322ab88ab2da29c0cd535712bc31d5f25e24c9d8631822d4950c72cc24663a520b55345298927a4ec4552928a4b4d113b2521328a848cc7514344b927a2248d0468ea4cc948a50a1a46a29890964f48d91f24a454b697a093286514a08671fc468bd1744446882ea063345c84aaba495510ba845a263a5710c728c11ccd2fa18e4b863a6617a2594b12618e50c998a3126234ba9a217428ca524a858668c49512f52712509298e2829391b27e5292f16a2e4598c11a227e4948a94d2ba10e24a5795d59c4fc9713f27ca88529133a49787194352c14c898992d48d8928978ce8188990b296544b34442ba504a19912d259c9f903236514c092f2944d8c11a2544b892922a234bd5fcad)))))
(br 99
(br 113
(br 133
(k 8 32 0x51cad88f2a648c9b9493162aa9389913727a49cad17207f49cdb093aaa2784c99a50d4d1275dccf98f0ad4fc6484fd2327a5fc8a927242524cf98f26c2cc7312728667c458be16e5bc4795b0c12429394927a1364f51527619c5052d20aab84744b9823248292214a48c8714307b16f0ac5491528e5ecb727c174cf0910ae2e4278990f621c528ad2ce6bc58cb714327c9b98f33e5181857113a2866d86da622e43245198233c5686499a4f451caeb0228647d210a4a4e8ea4a0b71324d93d10e2863f9152625246688a8cd2ee4f4ac9494dc278b1a3e11e518911662ce6787306509b2624dc7524a2845285313a2cc5b8ad14625ca38a3a3e5c8a196f055122508b915a12c3491530511)
(br 147
(k 9 27 0x1d45289e88eb065744e47513d15e47d1b11b4fd4106695a46c6311b272388568a32364fca10b18ea9888e9a204f60c23d1b23ea392113f0952424fd410a20d68e9390af28c20c3a864a726d847c3fa3a468ca91d157264a191b48cc10908a7992a0890aaa36c265592722d41d4a50952b42651d2dc304a38994954124a6dcd69a321a36c3589710e6144f4a51321dc5195526e6fc2f8868c9282bf8aea3e524264579832ee574568c940c4851d27e9d85185aa1a2aa9099d0b74e44c98f23e5744f51b1414fc2d4ad22a9484f50310325498898941252ae89c9320a50db4e4a143428d4902891e8d8c2a3e4fc2dc5a85b99221c328348ea4fc389034849288929e4f4ad9590b7a9e2a9651495ec2290324a8e94715a15a6485f13a11a478d2a3e12a9688da7e0db55451a521551d4bd90328e2744894912a2b4b514905d30c348b920624451932262494bf94130a4e494aba6082252105328c2b50329248c8d9590b72bc9f84a8513042d5293454d)
(br 91
(k 9 28 0x1634948f9054ecc98d7b1660cb997708f51c47c4194731e998a78a78fa278478ee2e411e6d90d11f484c313b29eb383394f28c23c5493922a2584b91514603c12d1124a4f8b38fe13e4d8ab8b392113e5dc33a7643420d4f35e64cc59732bc276a692519b09eab97f28e444bb98b14d276b19931361fca0aba11158ca789f14648c998991212bd370c90c926c318ad23a15e3384784f03e3d890a7a1acb39370919863f8ac92e27c2524749ca9e272579251522944d99335e51813c2fa760cc2185313266c9e85b1b655c6187f29e26d6309c8c6504b1853c9f272494ab8a50ea1840f84f0fe4dc478f699a860b2324aa94729e2b49e89f1214ed5307512d4449486329a2cea1830a662724b4ac8ba15e5188f9521ac48c7911127250ccf9af306574b789e12a8a90524a136ab855cdb252254c30af4344a447d5328e50c4d8c329a55d3d1630be13c5794f1835c454943246454ab92509554d375ec0a7aaa9d9b64f425d2131e18626c3588312a4f4af07b0ec0ac9f0af13eb3848c5b51c23caaaf614704353d235cc55c4c93d29a455591431fc254a28aea72484a38a922a8f8a69214144a49091d2e62e4bb91510d2bcc597b0a664c4d817a2251828d4d26236c53d2125a4e45494309e504abac627a51c1ed3b49589057aae1868f92321a50d1b)
(k 9 32 0x1394fd372d2594a99732c65fcac9472520ce36c9f8ad122928aea0a4d84f9462829e91d1293057b04ca7e8d9210712368684949c932234b197f2de4f49691d20aa4867a62236312abab624603faaa524519452b25fcb896327a4348d9363242788d20aab9210a33044f83f0f654d670abaf615251a9e14124254a061320f68d89c95a08a6084b102234a990547c51c5191f27a9988d8871062446d8c913e1052b46089e88aa0a10e508b315e888b78673242b51d0ad5fc445a711b12e22239a522ae6c53f1152ca4a47d0a290546ca92342ae192989492664683a97b13e46c86a9a11a67888a0a51446ca6af213d235a725a505750609422a4a389f122325590c9056ae24c91b12351432a720ae0fc669032fe2e44389f08d2b45792d28256c27d3708d46c9c83328c292102aa99a1ac4c55d28a4dc4452d1114543c89690e474949052422726d86da1a4f44dd8313758c4dc56aa624661c9e93f12355c9ca9e1572de88ab22368189b9464dada1550c947d151874a4a784c96a23e528951294146790d13a4f4969214ec05e23c6d8732f2b797728a4cc23c4f92a0e66095927a1474749704d9b6948918be25243839888a5a3049e86b2624a4af29214d51cad9533365dcca896ace55c4ca06434192474c10e2908534b8a9e29e9091d25260ca302648f48ca394927a5549892d20613cb189713e28c3049ca3a2ca869290be9d803b48c7f5bccd95328e4ec3384f0ad27c484c12b217c438a32529b8528ad13e4dc9e90312228c8e92926692891a360c1494b3892a0621c4953707b0c68e8192aca4a304a38be23a3f88896f36c4b58308f16a222bc92548447490a822b260ca99932f6484a7a522523069b94715e8dafe24a46c3593312e24a6d9312424f4564c14fd43))))
(br 103
(k 9 30 0x1472462f42f49495a1aa8a8cd0d53a43a51d01195a8282e9311ec17aab9024842b49182e9472ac5e8af21a8d8569921055746893d11d19a9b8ab29a3fac60c6c297b0e2434b392104e9864383da9e05130d1f03da6e888558b791f30d730774fc4f466967242998399920ce1cc6495b27e14c3191123621c6b13929a4746485320a504888d529e28a4e4a3a368182b40cd332223f94f1921722193b3261ac3988da06578488ab54c1214cc7b27c0c68d82996a4584c89e95a484234e913b19a47c9fa8e12c408a3a223763188f9aa41abe137236a39ab32225c399670b394948d1517b5bc46d3111b434908829452629488d9214f4204888c2a46898889136241f83a8918792ae226a391b4e4514e917a4842446a8e923a4f4731394dc2f5590e91541cc650914144e8889232262049f846d13246a389194723c5bcc912d5651512925c28427e3a8a4a2a9190d07d46c749213356d1294942225646a94d2ae4948a93d4dc7b26c4dc1ec9995315a4c51b1922645292d2460f62956723e4ec4b503098a462d9591052cc272a39932b64c49991f26e5ecb393b0ce898334992ac0fc7311523a26c899292622f2294b31930ce918ad1020f6a3852a3622a46c6888128248cacafa01c8f6aca766a83d8ad2ce28415a8d9362cc3993b4f42ad210651594749d91509127299848aa66242451324217a91826d151121ec9f09b246cb84ec414a12ac670c4a464c49b91f2764ccad09b266bd84086aa46599d25484d8aca4644c2b44952314a5654d02a5132b4b309295a3d85691319c2ac14d1313615a9186715d2cc5c48f0ad2262ae599922ce2ba569228884fc9b8cd4446493b15754c4952322c294ae88117a12254888b2e1d4989131372ce414ad3550b)
(br 133
(br 63
(k 9 29 0x4d97f2be524ba94126ea9889aae23e9f85355368cd5856af62f69399b09b62c5587b12732c22649c6595a4749f8ee11322d5b04945b83395aa684498224294b52564648d548c5546493130e5048f8c123a27cbd8cb27e1ec7304f9b6484a996709617c3993f4cc2dc19cad2ea414a488117232460851152b1826c89ade6ec47456a6e29a948b1b8e61cbd89bb360a24c490a7e2ba12826d31354245591a918c44d3344415d44d550e619aa686b242624a98a9a4a9e8334ab9871714c49192123a4d8971133544ddb310e0c92b48e93313e48ca391359c4796318232c2f8b72fea184485d2e22223a85b92727e5fc4494928a4543383a96a4949915628432ca92ae0992aa8883a9432dea084cc9945433927081574286a095241421c6693d284ad0751969083a88895a17c4a88f1162dc4c87d11260826c9289f2b49e9210c65ec998732c62465482f96e1dc6d8c132426e4949b12527c339a33164cc558b71965ecad95f16758c2588724e71c57c7709f67c49c90afe24a8fa3a23a304648ad2525345b8ab322444d561444ca995926613e9095727a0e68a88113d26e8e83199222621d430d522a49c9b075102574829151aa9488e88eac65eca99692262628f84aa9211f4f55d08b4fc55499a421364e839a520cd1cd15444d1)
(br 58
(k 9 26 0xb94fc60848c9b2cc2cc8b05f22417d2710525c2ad8f2de0bd1117222c648a10f632ccb92512a274528bd1826d85589e156908b715a44c5181b693905242298871272ce11612260aba8989388928c21c2b089ade4b8305851cc17aae93612744c5195a15a8a8688398d12ba4d87114214a658a312e27e56a224f89f8cb1dc1664a53f24e494a394d12e47427a7a1422d4438a516628c4d8b8b262929d94313d4c44cd29175326918689055fc5fcc28c79b6898919552669085189b08757c9f091aba5ecad1311472425fc5babab18c29971424c49e89b1a2484304c90c12b45d4d549c4842d54725c3444a877122324a382995a172898d9848ae24d85c91336c36cb8860a4234456912b791e0972b46589196a21c4689d0f62945592123a28c5b84f33465c1945748912e334528b9077474509212623554d1291132dcd10cd28254c5355d51c534688c12e225cad19222621c298733262946d9491714b4a99212625bc648c8a460ee5984395a928ae859a7e29ab781ecd12824dc7328e2ba6a91d1314944852912e888ae94d28e25c58c674f51f)
(k 9 21 0x1222ba24ebc95a26c5e4b912123e444a19a20da949651474f41cc8a856aa664cc189b28611e30965252af84889e07e50d3f09b1222f826c26c732f636c8f08e16e2f8c127e64839a3a137226478329821365b8bfb061ec4eccb09b0e632c3d86350c0f668a660e6158970972b415a99a4e0bfaa64da2a15a22a4a83c94a1f4489464f83549111313336c344a327a4792908b1961ec5195a2dc51c4f2424755d19a4dc58d472be29a9493d0a34eca0851a4e29a4949ea922266d9211674fc22c48aa61222944689910239a3e15923c4b93d28258c999132522dc9091d50c0548cb182ac9a2488b717c19432c5b87a2542a8659564541b64898228c2de27972053574459272b450c609a214d14c5185b1b622c3192e14a14ca927c890c28b29924793f0b710423d911975ec244d112519748c64a3e2d46588f860922448478489123446494930a25c5908988f10e8f96f2862e44d8a32663446695f27e5684485686514aae8828b911a60832952244324409a24444b91527c2b45b91f22208e608a316615a5a8cb4f49d)))
(br 78
(br 143
(k 7 18 0x15229e29e4789f08e2248315336c1983e91619a2a4cb08f5cc36216a92abe618548ad14a4948da262cc2a52302f28d3322625a618991252cc444810972e45084c9961926a8a91d229a25c8908915d5354708993ebf830c898ea8d866865a4622c5992517211e618a12b4b714d0e9504909651934a4b98a092212228ea0a36282354ad09949450892b22242528519c13245041a4c15ec51cd10c34fd27)
(k 9 25 0x2422ae938afa36aaa822f6a49670ca1926895314d56c2954f0a6b1e89893973226344a7a8e0b746d450a94b449c50490aaa3449f94f28a4b543041aca2d45789115a1a2648a18c257c6aa2229e57d3b02baa0a4e182909922bc468a516a32c24e22640843a42a088d0d1295550caa422b46585aa6e888889d22ca2acc493b14a968594819491d2939132ce54ca293751c2a4579552428d899a7e9e88d86729e5ec354568db27e2bd2729229e908a693e245052fe2de52490847a7a2444dc5ba222669f8a693e192c284447f2b459450d6f54c244d509ea9a5788893627aad8b889128e15a4f95d2926244da0a48cbfa4a0c2089184b715f4944f4ad1060d64f95b09f2de8993b08f4cc2e46888914221c418ad50c06327c47a8626c5059725c12e3a84193e204710970b7324418890ce2264f91a0720cb44d4331248c9b97b2be3f83fa7e0c12223549f87b25c46ada0693042249f17251c6489925a434508d127e322b28a69aa2b43555d20a9383f9432be604928a324e41423d3d46c49c828ad14646cc0888a4a15a5a95e0d544c9e89090e1aa6d90528e54a520be4946a91332628c36c8998923c4cd5310e0b732423cd54ec658495713a4a0a8e69cc290d2ce5c4819532aa15a9d9450ca3457f13d1d2968af83a8ad0a33544088d0ca344a98569031462357f55c495651d2c78a08a0a4e48c5b9892da524a99452664f51b11311e57c6da520b75046492524e3a4af16f15a51c48a0a192414579472e24a54f05493d2ac4b9230d526c5996d1b62bc414919d22e69383f9969f8569411a224a4493e1362da2b56f09b8be48cb713e2bc26d0316d46c2ca99894a9eaf8aab122464dc99a7e20646d7f44515))
(br 138
(br 58
(k 9 32 0xce1060ce4791a186bd94130a21c2b49f02511c2a8468c60ce38897041932558cb15f354354a31660a33043b8951f4324bd0af34423c8109f2d42ce4155f2440d63245bc8316628c8d102508468952524c45794122227c308bd10e14cc28b50e2344408cd192288a38cd2253711a0946487335661c6d90d31227cb296f22653c46d472a6146918b7a522cad0894ad2292ae89cb224949e855d3709caae9191d13e28d7b03f8ce1f4359ab1aa5bc59a7e15e3344a8a317a6249e8d523aa08324889a727a57c82ada2ae8d93f29e989362262245ecb7a462469fa5a0952242b56709534465d0521a276599231292726d8cba4a19a27ca31572724cc8da2617a2ae688d52364e4928a36242bea98af2fe65c4f93630a26247d3b23604aa993928e44c96a7a226414d293d23e4445192306691330e55c31b2e26c2b4af59c55d5d0be12aa9a9e1b64e4a789b1aa2269482a8fe2269291d09b4144f4c314f2cc4a88eaae19a36c4da461064f855946bd96e13e2da5a4434d551c9e886a763344ccdb060a8e3349e8b3142a48a3a36292435230aea82305550c93442baa3a0a2aa65891a7e27e9489197b47527)
(k 9 27 0x16e8e9474cc57c99a760e2bc899996266ce9871334b4408474b72a6bf88ea064fc4744f55f22653c9f82f55c16a33450891565251372be5e8bc85491365c8ea36133494468c1a365bc9f84ba269485491d23e4dc928ad3025c46885708d0e4870a094f2a65b88128e27c8e90326c36c27d6721a55d2305196e1224f8d51b62f49483390e40c3548f1862824e461a2628e28e8fa4616e9283553708f44c9b27e10e264468a3a5223e929331d22ac5f0b7173504cb047a46abaf614147c5fcad2aa10e418a11a25e44cd1d252435270569523a44f93b1324a461925302152688af17a3045b02a691a3e474578c32dc8d94914718f48c8d94955cb9836d411391d24c54729215e9e91d2a451d05051d531865ccab13248c54d056942ac55d1b15e818c585b9475ed3307302faae69cb791f19623457a464cd3f092a2646c82a521572bd5b0a927e0f68f90e099b2e5b89b27e5ecb798f0b732c265a50c617b55c5b9022264f887153226bf84d9251a24f4818f6b384dade2548f88713e3a4829130ab1557b15e2a426c5b0e60ec9f93315746c2dccb2ce56c3da6e23648c579051964442646d23a6a42a8490ab3041244c95a13669c9f02d49b51c9f9372b64c4409331963052908d092648408889564744f8c918232c4194220a1068899a15a316a39851921dc3246a87748c51d3d14927a8e8409422724c49b13d64421c829a22e62ce89a5254ada0c35ec2524148899b23a5797b4cc0f699b0651cad8bdafe186749870af26e4946198913e56cd3a0626e9f8258951113a4999291530f6828558c6206c584a9868dabe0cb52444ce914120cae8ad1923448693f0db2266a8afa4a2929992949c7f))
(br 143
(k 9 30 0xb7a822c68e96925aba93f1324f4509252420e61065483d30451c2cea3843a76af88e98226459d4127e2be504db4e451c929411c4354550a09aa658a3a9a1862a4b294116a09c9f8db242948bd88e0614942791d07a2d49692919a504810a905f51c998c346c36c51a4625c5041aa6884f53359cb7a722f44b89195f0d625c9d91314232e9e933534504cd141142204e90baa666d8a6aa61aa5c57f1294844eca395317a22c6692114648c89a4a0ea474528d51560c2518b88e9604b78559522e466889a4abd8a99371864cc57d4146cb708b08128c9098533664cb78db12153c304559735ec9b95b29226e9d828ca48b5081354c158c4a4a3942282172a68a12424948314d0a328e6a9222524ec409493442945b8bd28e344408db31e484418cda36618c79472b42b2a49253223451d121292998568831b69fa4e0e65291e184c095d05621c28251d5f2ac3e857d3946c8e8a39921824189515f2e457c57c8328430c3d8a627c07b58c58cc30ab46c2248357c8999f27e5bd7f061abe4a4899253124f49f8308af986b78872b420c5685c9b6bd815612c8296f58d5f33e1b68988727e48c6704cac61cc6d85315a27c4588732c57c5b4c3106494748a11962be264ab1726685692e13219c528230a12446495324614c2d8264ab20c5686592e27c48d6710e0e92beb391b1ec1ec3989492e6a9520b920c3e820c20d2358c8d9330a662c44c27099846358970449061069e85317d8303932c44cdb05f2c62580e56f2be46c908a512e61859d7b14d54ca38bdabea08b292324a6149894133e156bd86a89920a4755f1b62ce999213a430c57ca51ecb713d27230aa08e91aa282a692526269ccd8a0a924dc908a09214cc4a55b11b2b65eca39055cc36d1d0569869fa4e3f8b3)
(k 8 28 0x1411b5551022726944852714325c13d250551cc2ca939411023a81d2b20949e8928da2723492107549c2e96e2b43987a608025304752fe1841e9872725bcbd8af132aa9255348682dc51aaa6889b0208368a31d4c10f221c9f8d130214690868a9a5c82de608ea674bf8cb236054a793f0f21fc2ad2709ba4a2a94d0c21444d83a9a260490aba10e2bc304688ea5085086d839a2621c4d9271d4a09212f42b42dc1ed553041d4812b29685085904f1d436c8b1331ec0e4ab0ce1a24d8608a109e10d5c4751024749913d10244cad04ca3a5e96a102548608970c1264a089b15214430860946136152519a21822e81b439982928ad0899b6438790a346cd5)))))))
(br 102
(br 100
(k 8 34 0x4456f15554cbe91b2dc2e8a107f20e4bc8594f09e23d6d2aa5749d91f10646c9788f126564a7020a6e5f48d88f28c4689e852284269824c52114a5d4b292506d2bc29d150af26c29cad0a714638cc303992a1d415d0b12538c2dd530ba5e43889914259456915204454cf1721861fc264af1c614e458a3a3a11b2a4cf0714fc30c4a8af4bc38d271724850d04918620e46caf21a49c275431521165289998226e4fce307f08da2a579461264cd2f11523a504af94d29e4cc7185699ea383f89330653c9788719e57c9389b15e5ca0612f2bc2bd1124255426ca909938c2a85492a15e5084a8a51865190710208f94623ce32be53c2792f27e17cb79531152bc3e98230a26c388e311e204998a349429c49d1529e4bd0d0a324e1464fc8f9c64cc579721462a49193327e54ca185c94e5bca787742cdb)
(br 142
(k 9 32 0x26e32a0aaa464a95e16a5595730a414af8cb14a2dc2dc458719332bca714f3a457cab92615654a422464dccf0544ab9712964dca49c530a4a9412be33c33d0514a5545b8814849394722a18c3ba361824852f12347c5681c65a9551823a4a68a7484679252e45242e299821c7f1565248a94630c93a6e4841d54f12e2925c847cab29221ca189b24630c5192615a454af0b8a6620a708ab34622d1b024ca313c50c518bd90e2a2559272bc22c9b11b1562b4bd9860fe3d9150c647c3b9c62b647ca193d26e5252f3442662945a947276494e30c1a865049d92529e2e57f49c4198b2ee51c3b9670af4ccab8a924651907071a9648cb993b2ce2a4b793347c304c31931c61eca192617d1c65194e32c47cb70b38e323e51a162764cc85885a3e3985391f4bcdb384438c111a2e4d398508d524b396329625e54867a9a56caa897a3611a92867a8225e2e50711b48c968679514ec25e8d933172a389994d13d28e9792518648c7f11b27a51c8915126c3048d97f2ce56caa92d24653d1524e50c4ec6bcbe9111b62ee358931165787f0f62b25f4968db5fc5fd2512763ccf87715133c52ca19872e2554b197f2828d867a8e718da87f1264bc8140c174918a528e36c2bc3f9861425588da862541424c94e14e978678e318c2d457a4e2a209e1d4e328c41cd11072042bc678652ae5f43d9c22822bc708e3242498b295209933cb916e32d0d)
(br 86
(k 8 25 0x1264c447c918c2aa60ec5497d2da0950e312aa69692da88855a8e4989ea621562a65ba2a27aa8852aaa24e0ba30d3141424c8f8c307f38c4b88713320a52a7e2aa6148a93a2a62629f92742cd10e126432c8aa82024d4d4ccbd87f16aa69c6689752764bc5d53912a6845388913a5542726891b12e2bc43923276255151322aa4154110533ca8ae222a4fc9793313a47c538cf1121a43a9a131249ca08e14b410b2943847f2725443a9a230c4fccb1122743455516e29c67869282ae92509997d44c9f91b2762a29889b13119e2649f93b266718b504aa229e89993127626c9b8a712a4f5752ba236aa898a2a2fa4558511104ea22a195f2765552509294d1414555148c12a7195f2941368884da8216c27a5a1c63225295f25e4943b92320a938828afa2a33ca913d0c29562bc82a4e19e8985793619e9788298628e49896a4620a48ca738503)
(k 9 37 0x7f0a688f2d46888f9c27188d22249454428511454344b70afa668288890516a294ae8e11465385492716a20a5c94d5242ac2dcd146c2948aa1a1c21529f99e0e11b6918c11724f4468919329e8b520e5b4c2937136384ae8a311a44c4589927e48c96a2214a4089fafe544b18969491c24e889a061c64a88991b26e49c4e90341426c4b8889324b4918a327649c4448d13a16e408952068a88a9051822548d8e129c5344fcab27629c9386da0a25c51a3e33c47c15e689271463848d9054cd2f05a9a22650b08914338438c6891a1b68f8810ba2d45285c54d1c4a893d2162e52104089d2fe524a792308147c7189914a1c657857a7e42c8a939196aaa8208aaae50c839752724ec938b525a484688a755441ce143423c8392719e264a094304d9052e4264c32868186894125c2648b1123842ac8a91f2165044c91b116274b70b916c4548593f29216c8189d1c238c9504ba662e42792323649ca690328642ca08e311230c2ac8b1322547085b304254444b91822dc4593912e5385392f266454858819c62064585592a0c79c6818a713c4b83f16e47ca316f21638c5385ca3e1329691510554c869b6a38ea1461154cca19130e149c9183fa166082a4c1216a78b1a3e2942acc2a421464846888f27455d3f0ab2428d84ea4a24c868a394e26c58c4b88d94a48449c5b09e29c58d1f30c678af0db15e222384a891b2ac4f4a513615e2949314e33c294c30892dc38d250c314a86a721820fe5591f0952a49089096e4344999608b51c4e8931124fc3b8870c129c4d92514a1fc67a061b626612d51d0310b36c8fa225043445190222234455071a0649c3088919e368a693228e92921152434b904e95e254a38871b620410323ce11467182353b304498e908d9864c85796e28e8f84a85295e54828cc14545348f99614336c6185bd1f2dc24caf0b7434295035045048f9720752e50b55483))))
(br 96
(br 113
(br 109
(k 9 37 0x8d24627a0670fe46a861ac1f8472824a4498ab2bc06b1fd1d2de2744a9250910d64b9232762cc2453f0be0b78d64551d26257a4e04b91a5788b0af2444993f2c6274444ab166b88534891425e42bd430f61c4a78b30e624d390671325484689495247817d2724a4448e8932a648c5fc9f8fe418928bda4e12950c2896f2764b45490723a2e449939246a7a8e14b27e55c9d81724a13c4b96313a1325c8a12722cc3d84749cb39470be23c8398607328cc918319c9d91d1924e43e8ab11609c358bd8be485272ee48cb99670d254cb7851a6634e9f91109653c399930ab41c3d8a58732cc22c8f07324c61a3e03387b11620d1f2760fc2f8ab2c664c4b8c349cb39071dc14d28e8f8b92ce50cab94f2c607e4794622c4984b0d217c20c2f9472ce54c929430fe4b96f27e858338cd94d2725bc9991d15607c3d847d1d2964a47f07f63c1f83fa4213c0fd4f49c4784752731e42cbb91124a54c9985f1275fc839570ce296a396725c5ec939572424b48888f12748c48c671291154745592312a5a931155146a79252bc16f05f53d212f69394709723c8393b58cb7)
(k 9 30 0x50c0b31d49fada4ec4886a9a21160ea55cb349c5a8598aa2743f92a2525481925492a538102444499662065794724623e9f88909d14e54881a361fc9538423e4a84792e49c929431a21fd0b14313218c4b93326e4ecac92728e2043d88d19247c858771ac59423c6b1a21a29f9451661fc549560b91271f48a91b2225fc1f8932761cc579a209ea1875132384488892aa1d45c8530b641c4188f2664549da9e66c4ed7f046a22564af0e626ea184785a95e07625c8d24c24e6a8930cc0ce938f608e2349940c28e204d147c23419c2e87b1262acb383f1724ec8a88f8fe6887508f2b50b07d073524709032a449cc928c0d528c24c4b83f88d0a213ca30ba20c4cd531f42588f09530c0ea279291534545a9272bc2bc2bd1d24e9e9a2324b70e119207f21653c7309e2168f93b0ee518b90ae9291294f49d92d3848d94e2aa1fcc30950da6943e92908d52c5c8892bc5587088d1722ac59a8a2465a88d82aa4a9064b888a962366492d11b1dc20c64946236a287096a2aa5996e31e53428cb72fe1064b84b9864fc42cb32461165782aa522ac5aa4e31e2762aa53453a365ec1d49d94949d6f0af41c4ed7f133236db8a7a1612ed29930708b746c969592525dc9994d24e42c9da965151d08323a26e578931928186495214e27e5797707a1268193b24e1923587b09311a4fca692e1922f84fca758c324630a715e478579a223aa28b79492d255cae95305e17c4789faaa58cc3025c4f1d4a98530278ea3583f8f609e1d8630be24ebf84b07a29c54c8f2dc54a86102328aa89724e42c358a349521))
(br 133
(k 9 33 0x14b1d248c929431b623c22ca783fa2266c3d9832ea24274913246156b188f13f50c2ccb70894949f31a22636d4712d2864dcb192116653c91aae156454499231aa2545984f92e4181a4ab1b663459a7a0a59632862796e1cc5586b2fe57c2cd1f09727d1d0b714b2cc8a8d52860bcc90971262aca18b92b424a4448e87f23e60cbf89115a458b732650c4183189f1d20bea1a7e48c4f49f96612ecb94e07f08315a1d44496516a47c4a84b8e6b192d2469f8b18fa27e4898d1635fc6893711e474cb08914d2c655c2f841a2a29cd492531a0825c88f14351c204a38a76ec971250972a4e136c5a93120a1b4258550b62045e8453766345394735214c4a87d1723a8b3b2613e59c4a9571723859704491353cc98a72464b49292220a2dcd10a712e53d4b03fa864951d13f4f412cc906d90512e0812cd8517a57c54ae22c6558d524a3a4ab87f2862ce65898913111454969250fe4883f8ae1a235893091224224a713707553c44a3a0831fc47a7a0a6104c91cc2cc5383499656a6616e27c2dc478a6956458431aa55c36c910db19c55cae92e092a2655d5d51c58d930831b68e84ba661212ad4908b23a9185645489910263c4e95758c898949b6494999961561b64fa7e23a36cac95712e598928e928e5689f93d325270830559c24f8558ce0e61ad370ea1025e88b08b1063e88eace1164e822c7d24a4dd4709ea426481cd3d13a22c3e88929c3445487335456813cab1aa264689720d113c4f88f89293e9096e0ea3446a8a724453c2dd1d122574cb8a71575fc9e8ad1a2354484c92cc29e6a88e92d2e43553109724c61d67093a92354479232ce4cc7f14d4a408d430894941f451d4f12259c4787347c47d3d36ca3)
(br 138
(k 9 39 0x1cc9f2bc8d9290c61dcae8810d627436c4c88d12a9991f0a335428d6328212a649071334fc8e94726e5747f0b51dc12a3f902514505492361468182823993e4fc9d84b2741fca10aaa66504c58672ae4ec550432b431abe09913e5748d93716a2747f14613a8188905320c36c5908311238841902102284d108f9a2c4846a3a2b4ab15928e15e6d97a15a2bc971960451fc17417cab09a03a5192311e19c198919921324f8bd1cc2f4a101fc7320e6d8d1206cb87491b11b32c9d0894ec2ce2ae9f85f13a48c730ce0a98e6b392315a1dc479470be2d8bd20664c9db120fe1283288d12a2b4418469121a423c9917a0fe6495e54855c8893a1d45796615e13a5485789d08f23e559b654c36c819060a92ad391072f653cb38a12723a4a58771269f88892925c2243597a0d52261ac889562549193b12e1ec408bd3442a64a48e9595b45796623a5eccb036c992a45a88112a474659391662f5891f4236578ab13a28440c689462ae5e8b328a2d4c301f4508891024147f1aa6884c8d253c5e8b783a91e47ca792e0db1fd1d0db07f344a308f0762a44b8672b25045e86da3a578c90af27c344b32dc1a2998e929646c8284f91a16c6489514625c2346895e20a618cb0c3224274b30b315e8e857d3f2ba254968db166c484f87710218d2309f4ec1d54117a4880ee5193316a5fcbd189344ab83b11b18c5484793a1a24a47f0d117c13abf8c90be28c8f92936c1fc9f15d13d5252509f2bc36c82a7e1b674a4e13d15e4144e46916e2f40baa48bd15a8e89f10617a3e83e9d254855186244a7)
(br 143
(k 9 32 0x46c2a4a30b725c4cd7b1164fcb68558974844cc519b616e708548971464f82e4a31461ecb794f16e5c8a126e24417c5c9562f4388830db1a44a83e883485270938ce469530db0fa548af8ab1cc3449087315a2451b0a94fc13c5b9270e6264e10190e6618548b613e234a393f16a354354751272ac3391d15a2442dcd10132a42d84f89128c972241c212e9993f1861cc6d861946264254932464482a4735143845709146c384750a9344cb13314b65c5348b2725984f8b704b96e27a27ce124a598c310611e56841abe24a938909461469185189f324a3822c27ca317b555272e230c4785b0b94cc57c731074fc649b624e1cc5184888e6888985b92e1cc999271665485a85ba4222c51a364e84847312a4143e8b90398a922c9791d15a1524b94719208f1cdb317a48c25c8314b2224fc6592f3664e4b338409e24c8b03c08b52c419c2238398aaa42af84baba2765b8499861164851b0a90e6484a30e10811064bcc493b12a9089119257c8e8ad2da5749c89f1462a94e1262466a450929126414228d52a428d270ab5cc2555322630c5b825cb710622c2844f11129c5144a95214e39854a7e24a55894a4e16327d0515528c41cb90828ea24a649864bd2114712e3542e8930f628cb387d2b212e5b95304b22c4a89d0752b41f46714216e4f89392224e244cb27e16e548244ab0ea30c7334414254854a26152c58c59464945c41cd4b272af89c96e1561cd5d0ab22c23ac59872f62ac4196f2465cc8989e08f112254489452a65bd4b30c20a9986aa821945bd393162828985ca8e14c2e48327a32c618a5a524fd2736c7f)
(br 148
(k 9 28 0xa315641855a8e4141a25749f92f5346a91124a41ca781fd5550c399b624e5985992f38436c20d132a44f4909921160826d8b914217c23cb315219cb706894f0d2354db0db44455925090a7e4cc7088f41c23cb70691666593e186344ad05196ea187f13c2bc971862ac48ccb0bd1563984cd210e683841cb759441d5d0af54c9f8204619050af1ec328cb156908bd2ca51caea4e0af15552c9396e17c3993f0fe194829160a312d1d5552ba22ca68ab28e4fce11052a444c688a335457c15e3a91d3449187315211e408d517a59457d5d1c249c4845f27e8d828d474bc27c5a9330cb4fd250518fa1a2469051320a11d4af0d21a2398aaa4e32c6197d246684a0a7211d50c25c5793929a19c535472a6156bd81eabe9993d14314d4cd1317b296bf8a1a7e1cc5345357f286aa95f1161f4618ab1964752135e29a3d8a08ca23a13d651474fc1a4aa8c330a9c8a697a27e17cd514d2aaaea4e143354ae85f12e4fc128af0fa2f49e8811390ba8295224e5946aa5e2be2cea588b09e25eae88315f4fc39a4a09f1fc92a0e6d88288297a569120811162aa8d92f27e908838b628c23cc30ce51c649390c31cc19cab15a12e4fc6184b8fe1ec2e88d8b52f62ac4f116226398619462a44cc9f13907f1d4a299668857c5491120eaa8d538413e99890a5e23c9c9232cc47450c09a474892dc48444952688671063242249f1052344153f068a0a23ca98830fa2644693d13f4bc45923236325650b52cc1d4e12bc2a45789c850952398518c63522785487a2729f827d431434bc971160fe8388336c9308393325c9b9672fe0fc2048ea5e1b427ea1a361922f97b03d57c1949f0e120e45816ca90ea578908a91331121946a9253842f8af18613e8292f1fc27cb312126630c9c8b32dc2aa2bd210fe4e4548ad28ca7)
(k 9 24 0x13f48cc315222c9893b24a46c258548be2064bd430bd57c3f881a3a2dc28e324e120a17a978af28a206568909062ac50d3926215e8e89b8fe0fe23a578a3272af84151d2a44848e90546c27690864a4a1494dd1d15620cb30548b322cb70b307536c1b6b289b9c22cd2f0c8a06524a08db4b4a283a8e12542b4a90e120c1868188b2aa186938b746c688708e628e9281d45b8db11a1545a94d186aa9454844448d92713b384a79651964bc30cdb3249d4f420c4594327c2d42bc4c4b91034848991d2365141fcab2de0fe508899962dd5f11d15e0da8d8228d22cc5088d9720669684a96e13e909232a41cc818b91aa2048d8990733445a84f9391fc1cccb2924fc968b31d4174648810fa1d46a91b0d22442a8730f418c5792e15e0a936c5953912354c4153f0e42bd4924220a2d4418ad2729e89e8332ce12a578b527e8185190516a5083986495540c9094b08d4745a8810af27c2e52307346c9f8cb25a3a89f89e9525988291b0f40d11d48d0aa5945a92eb685b896ace0e244cdb1322a41cd4508f32c3194927e2ee5048e94746c4e46d946242818b793f0be6aa8623615e8e92d07327ca286aa46206899c212e0ee27cdb0a12ac658832061966882544f92e20cb307f244234a48afaaa4f44152f28a4fc65893a4a24ea192d0cb48c49cb719c2da5ecb30972dc979471962d87087d2a61949189528e2aaab92d27a3a4979521228d85588289f4444a955126166659230658fe6d88f04693e38943152398599110b64f4a292512250cb389725e54c3f8d12b41526d8b732413e67ce111e1f45c82b16e50c36c7f15520a40c51d2527a2b464a4e46ca32744e47327a5dc4193f384385552be2f46484315a11eb194715213e58c5693925a51c494c94ec1cd230a928c4ec889052bc19290856a464147f1392be0af2a4bd46c192908ab13e46c6a92525a5149c96515a2cc5e92f4741fcb729d33))))))
(br 90
(br 104
(br 142
(k 9 30 0x3844393b2ae5583fa1649c839432aa1ac4d80fe38459a524995e1268683f9262ac4595e4dc4096335e0894a5512ae4ec93840a161042a8a78af384434bd136294b70a5a1a4cd4708925e12f2247f16624cb39571272160fcab93b51c918164a312f2dd3305ba666242885d0e648c9d95717257849a2241cdb14f156a4812aa78b34cc8388b24656ca49630871fc9d93710b1d45590d15e49c9f0a590b2be518b72de16e4cd270a322c4b816e51ae260c3a89529659cc990758c28d2314b12659a3e23e42c28d291365148d84a4932bc47d491662b53d03315e2850317324651499839a6e2046a91f156272524db0b70ea36d6324e1b64f4bdaae22255cb31491b68382b68d95e81a2a08b1f45088f8e62e41f43d07b2cc4d85b95e07d354ab0558ce1c49507f18c1c41c87b2942dc708559aa1dc5987b12c15e8391b2442bc24c3d9c22dc4885789128ea595a0ad28c358932065fc528910c61dc458b315646c8f90214658c4597726e51c9184b08f9aa998a5a7626cb78388a51421f44887912e384af27c09e6bcb708b4e4398a59aa16e9387b0af40c1b69c95b1e42dd1b0e115e14cad87311640ca4a7a292598578b92aa5c4ad1d4e314f0ab2be53ca18bd0ea399372461263e88fa2a0d6259570ab46c46c6314f4bc9d82cd1f49c4bc77093a3e0e63f89122a8584a8a912e5b853ca324e4bc358951262ac13d5728a22c9090e16e22ca291b24225ca521a65825849a5e15a9e8a507f27c47c8190e2069d81fc871cc21c9707f4341d4508a548456425d2f08b21c709650cb4f43852121a294a90979c246c3f8d60ad384a885cd2f1164ec9b83b242be87094248c3e8892b22f45295e42ccf)
(br 86
(k 8 21 0x4bcaf172124918812626446a9554a4488408f210e49c488812061043cb1214d4a4858a95f421c4d8a691f19e57d4b14b42c968814444e42ac9b0da1048192d1854442a8889726044a57d1224cd1305d2545348a8af28e38c4b8a90aa1ac9383d936274a31275d421c2051329a38c358b88f22545ba8a16e204c592d28a1562744091f19e8888f8aa24e8593b1115541d5474f41ac205132464bc5189b09721c4f89504b1264bc4b49112a55840a221c626c4389d1023a95504b2264bca68811364b49396e12924c6786513a4cc5192712a4bc8892d2bce1)
(br 79
(k 8 24 0x12909b1422624989d0b3a6626c6b4449d885911136244548cf29442c4cd15242554b18e11d4222519431542be88899a46838435292c61748a90b2221244a96e0d8aca285290e1266266a59432a62dd110735bca290d14a5fc810ab1262cc6791e25a434a288f11111ea686b276274678e30e32528392322c4e421a89a9652444ce129e5ec4a5151221162585f2de26d470a69461025b85ca224344e8a8a2a33c1265b95e4b854448d0b19e5344b86da86388b31362a470a7ea891521a1dc1fd1f16e4ec9b92d246384318454e31265186d93a23c384b31360db38c8b0518fe5588f8ab21c25c1cd3333c166998a344cd50d53125649f88b15e26c358b32425d42dce114a23c9c90b49c42cbd)
(k 9 32 0x5c44cc7f196a586589d9b626c970b714c55d272b605336c4787721c26d150db10241c8d9211c238d4909e40c126338790ee2545494f23e859670860ec9f8e323e1949984d8ee2041fc7d354354591160fe22c7b17a2968884d94309b2dc3186d9c62549705b93f36c9992f0f646c5587e0fa0fa5ba0e14313649c868ea5644a94923c22c4990b13c49c6ac6d936818528b710244c318410aa444a48bd28c1ec71871956204859720a50fa3f88995267847c558ce4b49e92909625e67833a9628a2c98f27e59c52d5320670a8e11649c4ccd50625989990724e46c909572ea13a455110db48c4382c9c25787185b8b89468f8448fe2bca890d19e4f421a6aa5e23e49c8d90d23c22451c7d4a4354978a31b641d2d0e216e33c598cb21a6242e9420b724c2249b14227a26c8f08f32c22ca5127354b88579c240c598888e133c41c6a88f19eb68578a10b7224b887926223c8d8a54344a46a89496e2949d92338c751132461421fd4d0e22266d87516e22451d2d28626c9386d9272b27188faa226636ca6a52246112948a55544444a4979452262949baf64c4ada7a2b252c49d3d15e41c979554fc4bc6d93125a2a42bd130f246c38ca319e2950d19c2ac2bc448412466243f8a58f21c43e8ea16e8985909b21c2dd7b1032cc21c6d93d0f2a884d8af16e51819cb716628c6794208f164a90714ed154e409a528b89aa0fe5455924e11b2956312317444867a5a23e3a84e91f554354e321a3128a86a9590b89aa6787911536c2ac9b0db38c7086da0e25452c8d91e50d470679aa50c811152f41fc658b895652c408e116650c22ccf42c91))))
(br 106
(k 9 28 0x1a4e117226444859902604c8975524224bd07a54429c474b307a54c98a96272888598598b91361a5491962ac5b95f19e2242f87f13251c750e20f2488709310e21fc5b9432a265c8389b13a4a45254724e9784b95a0a32cc938389522ac5b8a727c2ca5443aa9221c4887915a444388ba2ca152a390b13e2dc9387122222c569511122cc4e9d209727c38539087554a383c9361162764395a266838928bd4bc09e59a4e25e3a4709111568d851cab25e22c4cca712332c4095529a3f8ac9c69f81b53113228e4085f0e22729789f0932e44bccf0792450d0b32f627cb38bd26622c518cf44c074a2a3f9561e4454a910e56c1c22a47921a2228991b24649424d2f09311e318548c89c25599e1c24b87091d2364948b11528c1e4409c60ab444aa9451c22248e91329a48c979650ea4d82787f50c164c8a4e818a388b22648c99927093a8e2cc4387d0ae1525c87493a0e24484388920451c9319c20438d311263985444c9712862dc4384b07a1a4548a70a89c64f8a229449a721d24bc9710d0518733125caa22e24c852d253424bc869472c65bc8990230a9384fa2a4b41fd3913f21a28c49a621723c8ea05487d22ab898117a2cc8110e49c1c49b0892a24589783d1491d49712727d1d0b913628d0311f2164ccb891511625c4ea2259c4bb764eca893313a2ac4cc8eae62f4409850fa0fe45826c7f38c8383aa3e0fe42c3d8a51022745710b53c2752f0cb13c13a659260e31fcb90ab21c4547712717126ca18999c622aa888b15221c4e93e0fe41c9689d27648c4588721647ca7244db)
(br 103
(k 8 22 0x1132428d88b0ba3f8812964cc4349f26209f5453f0872b41024984ca8e81840c38abe4889483a8388ad27c83aa240c90aa613254440d072e24c4489210fa17447881196a48264af2cc27a8e94a206b28bd18921a4a49f89109119652894a0e1664c848902266252499492462e45e88914a9088193e0814a48d8b92261ec4895a5489092508a897a4a44c9b92957c90899a0e4c457d3d1fd110508a52ae5c52127e4f44489917a2266588e9522e2a984b95a858458918992361ad4922207b27d2108f51c5689989e9334749787d25a38c4b49e9490f222c3e8a951cb28b194e22644428e53ca995f11655d394f44f889a5a4789c88f25e9d897ab210e9183da4281859839aa623d2509793d2b44886b2b222c5387d0f20f24f9214fc21c9790b252474b894d222494358ad0872cc3c91319ce1)
(k 9 35 0xb2474a10a211247c7124e4fc258548ce9488e9220e2204938911325584bd1d0870bc5194e23a859b64c42a4a5038a5290851454490a526d84ca165554d094a7e9b85492f29a2449c8b746c47828a6d88b1328e92129aa48554db12246d1116713236c9089092622cb19390812a4389660871024844493716646d1d13223c951730694542087714a2450d065a2a15651d0b09f29cb38489662dc224539b623a23a459710e64c4478e113e9488e89fa8e8d82847528c3847488115246c458a748444c2dc4f0e64744852f07527c518a91328697a2225c451847d4d0c642c2f88f1664893a08f42c5384b96e58c8394327e1167489288727e5347489946d5308914e5788a89f0ba4944894d1d226493a0638c5c838d5911529a9c86da3a4c425c52c978570d66d83b27a41c278a5ace54c0e26d89b5bc36c8aa4e46c139224db4fc9889f96726e51c3d90723623ce310d13646c989269482268693213c2f92f27e3b88687f2941c66da9229a23a71a4223a888e108903aa2aa397a2e2474278af1264bc888e11152249108d92125e8e8930d20fe7085f11e54c9f91117a4a87192508f49c49d151d24bcb30948b929a38c9e9672a623d471711d436ca12924444f4b31c22549093a0bf8fe49d3f04a4a30ea244b696f28a38cdb24e54c4ba9658c8d8bd2428f89191123a3850330c32c4989d1121fc15e70a0629c4f8b7172474ad))))
(br 87
(br 103
(k 9 29 0xad19259c9b94924226e17cb3a224943e85d12222c07b2b5031265244597326422d0d061224445591d215a20c3884c9660e28289f92320e4f95318548422238ade4342cc2cc7520a4984c9160ea126569a21264344a4d12422e84f89d14408e8f6369851a2634979424147497108e0e4288655640f64f8b3129172689213255117a116272438ab13e25c5683fa261923d85ea3615a498a48c91745957b03255140d070bd3a41d489a1a0f690856a0a4680c42e46d0ba124968452b44c8598ca4942648b0a9ade4f87b0995241e44bd1b4348385e9d225e48cac9412ca15a8d90511b44474a7e20a21a8e91313e48d7b08e8e2909360749335f4568ba26420a8d81129791b4149695a27c2a6b89d24984a46897f2928293725abd89788748c624c909141c909521d215a2f49ea364dc2a4ab1c64344c89d25a52881ae259ca793b25e3a89126e2aca99592464b492868a7e2347485993a16424c838e92943448b137236206718ab13a4c84589babe59c9f9532826344e95b13241c9d92f2b24b4919522062a56518523a1ec9290732444471892a3a2ac4e93e1334952912f24a868748c9484e1)
(br 104
(k 9 29 0xad3241d5271364cc9698515627c5993a2448e8b715204aa225b8ad1222a41d426c4f93a2dc6d9133125d4388a912941c59d1d1232442dd3b3242dd27454ac8aa8568a14444a97525a7088a8911c24488a89d12a144650a92220ea568e11422244f89141424c475151c212aaa9111921924889f1032b427c3b0c91cc4a50d0ca1245d0c90a913a1d436c7f23a2ac82a6649c6188916e52888a3a20c289152dc9f82105e1949c84b03d16411e5b9425644e4792520950f49f88b10e1e450a0a1065188e8ce1c2474b309312e22c518870e11641b4711361244749491134e08423d0514a26e1d96e2223c843a465684a98d0a51c42dc512ca564948ab0f2164438831f404f50c7927e1c41e9070a23845293e1060b738428a3a27c1d5290e25643c85291e4486d8b32744e42e9052a4384828ab2365644f8db146489c60c20ea444e325228c4b8a193a13a1e85b89a13aa884509d26c2746d09d0e23289107513a2dc9195a1c6938289120a25492d2e4474448ad2b6384bd)
(k 9 26 0x9191508915a9489124247429c495155649e8db14a15a21a3689b1422f440d251221b64e8484888db0dab792f27207a49822ca71cc1d49d08d13a3849f8a115a2cc453021c493a7a27c54854cb309e9322629291136c4f53f06d936818869252448d84897a1665383a87f2065089f08f2b41fc4d93a133504ab9231134a4b693b2a446d274542745546d10d11d40d150a74f454a0e2e61169492329a50d7316636c9793724e4845c8490ae3a88a93a444455313120fd4f0b313a2a4a787126215254c9315a434a532422a499331b60da4488b2aa1269088a8fe1244e8a920a2545296e38c1b64e8a115a0971d47486b454248648fe0748fe8a91d1423842492740c1b465050a2a86886a0e22a2744195515a4488ea921c2284951254845284497a23a1d411a9e99220c598a506d0fe3a441a8612a7087097a17a3285e95a5381b51d0db2929c93727e4948d9070ce11e56883105484e31572921ec518e915a59c9791b04b9669f88920e57ca19031b61c63f8bd244c3)))
(br 84
(br 100
(k 8 29 0x9c91b0fe0f24585d17a166818499b64840ee4f4ad8ad29c14e99a3614ea387111b14548c909c64a84f4e308aae84c8ad20446c15a8d8bd5146d85b27e0fe8392727228d1f049d6538d0d09a12111e0f29990312a36cae88716627c7310738c23645a3e49c242678991fc24c8d94619e23c6592712a57451a1a5289f88f15a38c5b88b42c9b93b246718993422344a88121a13336d412be284598a719e574a98bd13340c41c5688127a254508d114e9f88e9372464a49996712a29d1b0910d25949e93f2362546da6242c938ab89fb1249c9488ea364e4ae8ad32c2f4b745429c4c86899636c528b72424e85cc3308f9b64a44fd552a622a688fe4ec44c8b0539b68e81fd2922aae85388746c22d270a189322a184488a72766d9462824a50d14f2cc81828d29246684c089fa8224c53d3110726e1229993e14621d1f1292465389188b54c1fd0d20625221d1b0a7254e31812dcd5)
(br 101
(k 8 27 0x2e24bcd514a24c6d87f0fa25ebe85d2fe254ab13f14a2cc829490b311e6da7248c53c2ac9311236ca1a160ca5386d96e0fa165290cf2528692106a9461fc484e920e50c9190b09a24c348a514e4f86d8338971224f90d28a46c9792913f33c5197a20a9e84591f0961749496726633c5257d0488ba6889512914e6d8a48a324e2ac6d96612133cbb9272ce8d84494a21629c6a91f1562ccb70cf4345242dd21166194458a512236c5190d24d1d0228d121a2548a8970ce42c4996e22452873122aa87091d13248c9490d1020be3293b17a0fe3983f922294599060b33a48d88faaa4149494308b2dc388690b741c9793a22628c2e8930519226888aa7a2743c9550689266845b92a414ad)
(br 94
(k 7 22 0x6a9b6568a30874544551b1361cc8184787a4742b52f13116422c4d91d41422c41a7e1aa4f88a9425382dcdb5042764b88f16e22cab2421aa22c8e92f23e24e4bcdb2442285647b0f20e4509211024fc3545d08f1368d85909155c4842d9d209122c998ce23a9788d97d2de13c3197b2ae4cc3393f24654cad33c2ac41c4899e2dc8e83513228ca5)
(k 9 25 0x2921467192f22647c9491d08349c8faaa3694e3f9330f2234b90e24744745543087123a5c88b12e449b610238d0d13f1a147ca987f23a11aa490d2442ad0305b88738cb30899b6524c690321a554194910b94742e4b310221c4c92612320c8e8892ba4a433a160ee1b671ae20894a4ab91b26619c9c8a523e13e719c212238cad036a527193b246246499aa23e33a3e9c89f14724cd52ae23d65041a52624611294cc28d0b1895f448842c7f12e4ed1d0528949aa4849f88d12654c919c64749790b2cc0e34a4d52aa48c1087d14a434969492fa4489191d2521e48589f0fe51cad0ba254294384e3624708fe38ca560c234235394a40fe71906236d783512d11447cad11f47429436b324844c48e92a0ce0fea1a1617213e4e4e30fa42c9089e18d47c8d92951438c9c92128a57c9791d55c1e44a88d2421c48585108a174aa9265b9a22e4db2065243b89b28a55c2dc7f0e22045b8a32e43b89b1c221c932161b44a85c9291332523551d11d1dc36c5f11e1727189b0b71430ca6a88f1564f85c89f42cd105c9267489905c96e5685ca7229c2b4468812440ad4bc529592ba525790d536c859211223a4b34141fc46d472762242ad1d2164a44d8734f427c354d12741ec11e52a724744e8338e9234234651020fe4f891040a062449793341c4e52909311b51c5290b24644c46c9d92340c40d2d0a52068e88da1a6a8265332265748689313316c55c8e9132628184c9222044cce9082a729f9212cc22625e5993f12e55c83a0612e9491f27a1668e8498e346cad33c1d240c6a9664a49387f14616e688830a32b220446929282264749b6554a384ed0347419d1b13e41d15))))
(k 8 41 0x4788e8d08b943498a5e26e8892130a2feaa85ea364149298b2ee1923994e21c938ab0c9344af82be51c9d19b63c29d2d09d24cac83fa720fc2798620c8e8db4f42ad4f12f2cc23623c9b9592824443244c8951022344894b0a224c828a12b23a49eabe41c9292325a618971b64ec1d4bd0e253c59a2a2264545e8b30b3274d513e33e29a648892ae4f4968270fa144c290d0c93842e955102c19110e25949897120a4844dd0726624ec793b0c927c49a9e1a24b8939561926d8a50c950c32456afe1275fc7f11d26c3b8ac91e29ce3)))))))))
(br 131
(br 136
(br 109
(br 99
(k 8 32 0x9ca864f43d8c311a2dca08570c34943158f14327cdf8b1b5613a494b094d2da504b3aa638c50c3255335663cafa9e5dc4b4afb06244a485949fa5a57ca98bda5238ca4aaa15f2a6a19252da60cc797718a538a9afe09753d1d13f2be62ca984f3065bcbb8e329eab8a7864a524e48e96311a494ab84f14e19a29d5f10360c9fa762521c6aa97524a27e6497f4845b4af9b32c627c50c8a97727627d971a929c50ca993d2dec9841b5627e2e44e8b728629d731460a327cc34ac574a488b14e5bcab96d15640c4d8632f657c3f99e2ba0ea2725c92538c5b58f14929c2e63f9412762e6a798a312494aeabe25a16e26d392765044e4c533d2309c8fe14e95846a7a33c6187313d52457d251220fe8e92d31e5fc4794129a698c38aaaf6272ae91d2d2484a98bda924944e4aea7a2de67d2b07318aab862a7614e6184e439abe30cd30734fd1f)
(k 9 27 0x7f12e18a12e1025189a29e9e8d511d2728a81fca334447c7952c4546308f96e7188f2520c1116454659872ce55cb08d52a65fc7f12e246c18a19c6b1852c972564bc47ade28648c9692b22a4a49c8a325e5386596a8a8fe284aeac65442984daa618c5e8ab2e613a6188b08329c25e4b92605aa2a1e5292565bc96896926574cf8c32ae9c8438c52445fd1f07f23d3f09711f2ae5196313966c58d8d11f5fc3152308f9469588fa5e2564bc6088f0a725c6191f4fccd05b93a2520e613e4b9292462449d09d52c4fd8b2d424a9faa62968f84b96338c28cb691e0e331651aae2ae4fcc30b727eb78a70e33555509693e2beb292512d156624488e127254ca18a727a9f85591e2a69086088f0fe5fc539c654450c9d99a27227c47a5e48d0311f07913a18c478bd2468199e05f29659ca98c347c2d52115526ccf84792263cbf92525a4bc2e51d18a25c26ccf12f35425e5c8e621c11a2f84096936628c9496e2641c49b18625e4b88f9aa0fe1a4c789733a3549490e1cd2b15f07f0cf4a46094117a30c62a561cc4b4d558cd311d22a4949592f08f4a44bca72de0fe23c5ca7e3544bc9192919c38c910a347c27cc517a33cc9))
(br 99
(br 103
(k 7 17 0x14f29260d4f27250426d491d25ed230e22825946197729e624c7a7a2929989bb0e47c9d84ac830fe0fe20ca496d156354a0a4638c748c3123292504358e927a4daba0269162952b314aca725246294127a47c4e5872ee4ec4ec9593d306af8c782a98a9986304e47924226c8319a2941fc8b0f65b8c359c12b27a354b386311e5343d87329eaf8fe8189b94122a4f459c959494e430d0313d61cd3)
(k 9 27 0x15e23e4cc3c8a313358c20d3b27c27cab09b2b458c4789f48c47499a8622a47d2b1230f260ca18918c65d8719292724fcbc85caca4cc38891aea26618d7b1333342deaa99b2c64ad4316547457d251530a28a85e4a1a2a4cc948e34ec2722ec57c7b14f38d231032bc4a891a664748f9152a6c18a1a7a1534f44fc8f9231326693309ea2ab689f12a28c9d9566489192d04692d454aa8bd3a4455751152869988f8f2266319293544844a57b0475391b710627c64a425a49baa658d4317b27a998a99154944f4bb25a15326654d8317662d6f1962f457a7a4e42894d1a23129083b1aa5051f11f28d2919a3a44d9211aa5643194d282594928ab33667cbf8cb25a4e55d11f08358ccb94318a5ccbd93726628d2b1630c638c5bd3315f5044cd392e62ec58ca325ac783a89d26e1765a8c513e16a928d1196594bd8aaa2a2de58d1d15f1c6b38a9a56575770b392a286bd94132e5e49b95f2564a4284bb0719925e4af93713e2d4528c52560ea8ea42242b18c19462827489c99a0be314b78b515a504a688132e3a4a994f33e8f8cba6691847c230f613c38d411a22f44f52b16364c5c89e9d23349984784a9c628c689932a64ad154ecb70a10a138c2f97722a13c688c11723a4519a60aa9395bcd791523a66d4316316e504c597b4dc8189917759c2bc9b85537e15c5bca754c5355703595e958bd15628629d8314317727a4e56f18c09f1ad434ec4e49e8b763c2dc948e3276bf89d92b16f14e55ca68bd156276cb91a3546c8bb47c1152bca716e15c8f9a62de2ec58d372fe4d85bc9b4fcc3))
(br 129
(k 9 30 0x9529a56c4bc9d26613aa38b914745432cc515a15f19551c6283f16a4fc91a6e5e85d92e19421c810712643981c47f0e622c4b8c505d93e5189d19a2d44d9561923d8324658a30ee4f42f8ab4dc4b88d0fe33421ca70e626e4e8b51212e43d94a15108712caf972564632549f097274c885452f3a421da718a5d8a517a11a25e3f8731164949f92b13a4dc9689b2ac3695716a1254bca89232ea59ca58e930699848c9292d2864ccbb56c2665d8c54543d9aa09e90e979a614724622cbd0912ac6684694650c3f89d132294318a70f6478658bd0c52acaf0bd0ab14f2ee57c918b51166a84a8d51466485e95e5d8544ad9764cd8b14e4984f52f54c18a9e9473849d83151d14727c4b9151a62945d87f26e276998d524a4b4479c61232ec5ed2d07e11e318d922a4ec33877125314709212fe474498538b9aa29589592e18a246ac95327218a96896a6e1d29f8b6851aa2338a695148421cd51262a24e8909c24f85349d25a48c5e86514a3445d8918e123c5593f2bc51cbf9252566986285c9b218d54d3d0c55f43156116a13b5652513d169545b11472ec51cbba6e27a51d2d11d18a6aa5e6185585d84958b57c7f1a213eb285db4e15a4c8650568b29765b4ac98529a4f551364618a70b92bc5e8a50a53144949c94927651ca693d3866d45e88125a5a831455951284498d90b52b42e56d17a29c4e49916129256ca694127a4cc5389a1b26893b15ebe857471047972344b394b2663147f3541fc528990ce4f4408b08d618c4796d1aa4ccdb98715ecc84884898a3243f9c628e4e43f85c96a4ac388650e662c1e4a51b22b44889585c90e6a85c8a5264314e315e6985a85c90e324538c3156574579152f65b4478bb15d3366685a8f2294718c525a3549d1650ad274ba8c514a23cae8d5384cf)
(br 104
(k 8 28 0x95aaa59c3d95315552c5c8254bb30c9f82a99227e6692f1562aa5a8a6aea1652ec66a661942dc648b52be528bd1292666585d9aa2426786354d13947c6784e96a1342bc750b55949f8a316f4a49792b38412a30a58d392521544bca19aa28c30d552ec234a196938c5d52114a23eab8a3a7e52c70aba25e0b54844a9762342685daca5d48f9632564eca38970c3242518b28cf27651ca492b52c1fd574742aa5d8a5276146a586a9264cc558b51474ac4a4bd1962f6679570cd296274b68e31964593f4b41764685d9c622c50c9d0fe2e43287515e57c568b519633cd916f2664dcb089d25a574948a30c65ec5596d2565246c8d517a4fc5a95f0af33c5d8cd1968a84a45b95e2ba979370d921c594bb04b10e4b494ac62424cc9488728e23c3292d38c28c2dc3f85b896a58cd45425654d552423645d9592da574a685ba664b4a48be2523986c91508f51c5d93730cd3)
(br 144
(k 9 33 0x29e30d4115d4bc23a978e625e3a8979c22ba614ba8b525a4947093d6242ec384c3266ac84e857a46a686192f1b425497b16246328b789b0c6234498a714a21c7092f23c08fade5b92f2ec9f8d929655d5f0958534b718a5d8bd90e28c3d8932ba4742ed2f12329e62d5f1164a9570da52d770b75f427a5d8d91421ec9f8ab4a423cd32c20bb4dc918284e94744e87b33c2565544796325e6193f2962dc998c9252a985d9632ce4dcab94b0ae12c418630fe53c8f9410bb324328bb8a332a5347525a09528653cbb48c4b53325212a3d857953116498255232ac928cf38c5045b87b11a5c85785b86492a2943a8710c5192508b91d25d84ccaf52c52c5d96a0ea608648c514a2b45a99312652c6594625ec39530278af146bd8cf28259ca998729a47cc3133186558aa9332a64b53f0a58a32d4718c13842a69f8609c24b93e0d26791f2862e4748c114e23c4397612f2ecad0b74ac5352314d24c2b47b28254c46833cbb16a234c38ad1824f83c8d30a758cc386d13a18450c468e66185d85a96e294a30a19862a26792d18222c4987330e52cbfb4a1c62ee34ccf30e28c27cc394a0bb2dd6f1251941825d8610e612c4d89315a58c750b71c6c49416144bc9713d1868e8748d92a657c3a87f2662b4658af96a3049508729a1869496f0fe57c748cb2961d5550cf1d230433d2518632cc395614133d571634fc2dc9985b89b96a6993f19613a668acafe27a678aaa925749192f15625247c67a561163049f0519c68e85589d3a4e12042669582dd2b34c2783a94653433c9f1961a614262a3a1a633cad0af32434c4d83e96e1029288f0611364a83a9822665588d0d90cb184c52ecbd)
(k 9 31 0x2dc918fe5289d16a6797666ca98e12762ac54d1f35624c23e6993b2ba67460b2625e1d23f862ad22ba648e8b463043259d0a618a559ab16364c398cc8e950c4993e27250d871530992dc6d0564bb27a354748c52ee679671c250ccd9531261cd6f0e119e3546186727a61c9794e18634c4993b16361ca305d9165789704f8d51562d25b89196a09e618af2ec4c8979c24ec498cf96f454a98d90ce22c51c7f0bb25c950ab1aa15e3c8cf55c1a63544e8b92be26c1fd6315a6794307f54c6087314647c578971924bc4aa9627a33d33018cd527c2d49b88d062976544ae91514e4f99b18250cc3062986325630af38430d7315511f3a5530c33342ac8b2ae186204b98832a625ca889792a1d44c95f3643246194d2aa384a994724c3547f0a39aa3349e9434cc2a24b9491c2334cba769f86999e5748f99b0e65bc4f91618c49818cd314cce9871823549f9232ae254998a315625c6481d26a93725221c608d90748fe67893266093565774aca785b99a28c6494d1294f42599b2ecc193b61464c4193329657ccb08a813d2f26c5ec9ba7a3a4bb0bb2f6b789f926136b684f89f8ae13e6a86517259cc50da18a26c4a9490c33049d89328c28d570d954c30c6295e14950cbd85725648cb6a6615e3d84b82952f2b2174369330f6264b3a525b44a83c9aa186254c10ca09e9363a45297650c8a83f4dca98b90a71365188f18c3a4518af27a264b50c51365b46495612515e97867276534a787911658cab96730e56c5a897a926786491512a5d47486782544f1d24cc308c55ec9b12f13e12ca511621c368b51322bcb38b92a65b857a96102658618af18a52c5b8a338430c2a6a596d2d297847a2a47430d1f12f33c30495ac619e4cca58bb52416ce10b5296a6867a5a1366445c89114206251887574659a65e8e3))))))
(br 142
(br 103
(br 105
(k 8 22 0x176a49531242b9426442851f13d5d42e8e91495043f8285530a547c5c8a90e9244b098e2a624c458671722bc2d44f0c53a4454c7033ac25484a5915052b06b0fe56c4ace918e3082852b33428451c3554926e5e87f0e69784585497a2b6968e3292908549610a9284b28e2242525510a10e63344d8c323e2bca49c21454bc9b8e124253ca891b0a950446d49434121284932b2152978c70fe20c2d4390b915a2a4910a122c56ca703c926708979322564f581049a7a564668c714e4b58f0a92b250424ca111a0e248841b2e2a6668a0b1e22c5da3e13d1514ac9698323e49857ab223e5c831a5e176b189623618e8f92f15233421ce3242594a50b91765444595915935421d4b1491fc668e351d030b710317a5254721a4bc498a38bd26c284e90a747c24c7315331cdb)
(br 99
(k 8 19 0x6187915f27a5689e8ce5046891b57c919891924a44f8a115e4b45aa420ba564c48f617a9d8d504da8a454b69411aa7483a52324a3342951b1634f49d8909562b2948c922a2f659ca4945256354689211d248cacaa61230756d2a418948c3d952246b69b608d2842ed411a28f8719812560c253ca29792725949486b27a12c48537236b18b18e34ec484a08a127656553095915284a08e347cb71411cb1ac245032c610d565b50e346c284cd0e9484c5)
(br 87
(k 8 26 0xc198f2765255113721cd109a494468c51361375650d11b2fa54466a422a61a27196e0b952cbd12532455c26e669162449c8d12429186887f18a8a85e88b10638c6898929422a958a529243455c7f2f6292345230c5484a91214a454d2f09ba5a54c8a8cd2a225e25eb39374e454ca90d15244bd2b0a55044bd3d10d2ee54c9c93722c59d4f0a9ada3845b997312534d997b0ee5645288b34e5dcc18e326ea582a53d18632491925272084a095131243454d2b14b34414cad97a4a4528abb2e8dade2a221a6692d1a21265292122a5d8a98e315a47c5e8832564a45590d0a664c918c327c1221726890d5441b4a9192276c285096538446d250e15a44bc3c90d19a2f41098a12f1a23aa420c08f64996a2424f4484a125a534b294129503)
(br 93
(k 8 21 0x1632acb75152b2725345bd4f2da4bca39511651422dd0d1652564f89b99607f2a46718947c58c5484bcd526c908cb524334a7b3e21a4dd870b72be51c625231d22443a56d2a2594b990d0a4ac64f4c98c917a51c55a560e92f4c319a8d8ac96f1aa5944a4b50ad1fc484931422ac285871632dc8d92f1926882dcbd10d2344359117211a558a499112c28e12a5a31ea786888d25a63c61a6e16317243aee0c630ca392f4a41ac0ed2308d30d73097a424349b8e625e658398399a28faf61a22843545c8c92ac2350d14a2d422c11a5c8129aa439871565485055b25648ca8a4233503)
(k 9 31 0xf52116a5b42a8549c21d42591610e4f42a4db0e60e423865ca909a4bc71a4215421d6d0a9242134629c21b607c630e113d0305488da4220c2a83d8a93843e8b914a818d51d22b4790932b24bc528871962acd115213c0f94f096458630f214a4f85b15a2e4484470a9224bd96f10615c2a487192388528a72344855108d85b1ec6d8709060a71ec389166684ac5aac22063885291a164369491425ecc896d1c22062d42b81f2de27cd12a21e49104d2ca264528439265fcb68d140c1e453196a78508c65a446d8130e152b18e310625e2d49f10314a13cb698107e36c708d512c27c32c4b5eca88a78b52368a81d9921264bc9b8e613266854ade3f821c8b0964ec9788195627a314688db2f659c86825092398e31062061b64f5612da1e4c8981292434ac92f0a93443f875142384719265bc7495119c13e708b907b126538550e254415229cb52a21ac2a84d17a45827cb55f42b48d0bd2a24885488193e3f9590892ca5288d99227646c708c926e658116498b098140cbe96d0f2284a93142065492111a294628db3341928185c9161164992d2ca318709451471fc3188d1922b4c18bd20c4846888d2a271a9616a46ccf92f30e15cb48cb1561269097b21a3346d8830a638cb70bd0771422f44889346c9b06d13e334a490d106234489991362f4689862e632d29)))))
(br 143
(br 109
(k 7 20 0x54c3445e8c50ee544618c10a929d0314b2dc10e688ab16e4eca31533343145b88194b276305271421cc4898709e24c2d49f08719c619c615624e549aa1c2354488a912628ca78a50e62f4a69a617b21c5397325651c499533021cd2909396e14e61ade4f4949a713e62c39af62525953928a22aa994d153504618a730248c958939bf55c504c51694ecc7)
(k 9 38 0x5b82f1272bcc32ae54ca584f55345430c930d361465824cb735439831cc319638ca30d1063abe6197619c224951a2b38e919a514359472ae52c398a31262bc9786399666459d8512f22a698bb25c182b794b16e5385d92721c344a58e324e0b72beac98f28e2f49793b126619b13425049f0732ac2a65eaf613929655d671a657c710c724e3f849c4ecb731caf8a714621c658930c72ec9794b1672f46699209131c6098a0d154cbd87114e5b44f4a08fe55c62b020a2922b387b2ae34c938af54434c3454b2ae27c939c224654c3f87310e28c4994b28e3342dcd31762ac7191609917a32cb71561cc4f92725e52c458a314e34c31cbb1c21a2498872a424c5183448128267cc72962bc2c66394b2f6698a692e0f2b6869a8e2ce6a86999618615e699233847189caa215960c7194b1c269c3553b49c504638939a23fa92276524559410e2324ab89190e0aaa76639232823143984f8e221c4b8af17554cab98627654c629575144f47f0bb24c2eca2a5e24e7081cc930c78b51464a56325e1c4c30fe2bc639a617628c4ba8e2c6a5a5607927c27cbb27a1ac3556311618e5186aa4e1460d66399212228c7b12329c668731c21c24b855a8e17a5c8930c72bc4f5530a88979aa254af88b24c539a615127a5d82ec3f95655cb197529660c3d8b5354538a119a28c708af2a643869825c891510b653847176112388a990e6655915949c1d52d0bb25a5c825cbd12a6282ec9710e5d42b8990f61cc3695716a304699aa1a62d4e1055c572ce4b88719acd83a82d89592e698af9762d425d570e121c5199924c54c9795e6185593938d03))
(br 87
(k 9 28 0x1821294844a51518265cb71760b72ed2f0931212ec8184330656c4b0c71442ec9108322a9d8248bb344454ab14e0b6aae31d8f4f49c94d28238cd3aa665c968a9a76624bd89d8314948e9014688e32952716724e4b4b71bf31e5bc698932ae2dd59046d5b0d361c5056f2ae65cbd824a4e53449d3b63c948b74dc4f4949152b65249b9571535ecd081f93721a234bd2b234e63849b3630671863b3e2ae9da860d30ea6893b14e4a44c8bd23624c9590321c454306938d638cbd8a197625a5b89327c2f6b294d14d56c2dd2d26e54cba8a6ad218a595392564ec235490bd4f481a5e6188d862a5e2dccb0bb15a2dc5ec21c4a8c49a212a609590f2334e316a494654c510d4bc604ab071a9a5284394e1c618a02a7624e4c86297a618adaae2f6c18cb48c48427c5d98a29c4350325621a30c5191b1964aca0a5252c9d8434c52dcaa97519a1868a848aa61b42ecd112b4f45c8908b72766399206d21a1761e4952b227c13ec193b38c654b7086976a692f1212ac48529192618b90e30c954cbe9550bb48c4f98f29e1869d94b2924bc5a87f344bb88b54426e30cc686d19a19441a4212a28c66a1a1865e84a94e21c38d031560da40d7d1162a44f8cb077137286718cb2922864593925640c548bd48c2ac2dce30c32ae498cb2522a53b05189d92a5b97d2ae26ea584aa4616e4a5211291fc5e8cd1966885bd292b69782f4c5324e1)
(br 63
(k 9 35 0xc64a4a591b4342e54948c569432e620c4d85d96e3048d89312e52cd52ca334324c50bb2529085094a25270850a5655c21c9181022555f3243988b15221c3a85d912176b283b94a1ac4b93e2b4668a71322d470a060c6bf8818f62a256c959492422944992912e3a4668b70c929c709572ac57c70a7a1832856f05b9c2698688d554c2062a64a9aa4f4c709e8a9a5659d5f16e674ab8cb2928a8324639732c64dc3587914652c9494527a21c688b99451a628ca593927a5ed4f2065097f1aa24c48d4938c17d544918979925fcaf95b28658c9c8a916a8196f08746c6092b06a9671a614cbb2925fc3b96f21a494c592b5ccba8e929633451897aca1765b84f92b2842ac959372928a93d0a14a42eca72a655c40ce151c10e2acc530e5ccab8c11a6306c584d8ee12eb78c72822068a85c9155245bd6312f22a3983b84b9423845190349c4bc8a99625e5245bc41a4e40d3d0d514a2e4b988725e2a45b85095669c65a9e534242638638a199a939411552fe608a304ba9e29ccf99b29627d033025cce314f2de51c979150cb16a93a520e3252a78a3ade252978cb24cdb)
(br 79
(k 9 29 0xc11154a42d8a524611530c2e8a5256518e119218628cdb2a21b62526296a24e5b86282b9b64586d94e05718a6da960d196310e53c97946524db0d24aca98a115629d4714b0d536ce30c51c629ca68bd2be12c4d8cb24c1c4548c11cc11536cb296921a564908c92b66085c946141554e30709825385ab022f4484a50f218a548628e3354435270a932c304658c622a55a0611a338775243897922a163354a90674ac28a5eb3e2ce58c91b0e0e2558bd8d209e9089598a28e67cb706097a1e4388d1152204558730d1354c78a34a4a889b88115617a9486728433e909c62b20b62be5092d1c628c234ab12b2dc5258f5ec344b529eb289492b26e50c254d54344ac2f5211221e44390d146648b1890992434cb14f25c4dca798f2ca4946a8692aa54465865a725041a48695131e2e49c937524354a4a5a1675251512128295a4e24c152978a50caaa25549505592a434c514324ead87912f2f4354a3a5a16124a3146092f1924355909416d650c3151434594bd28c4bc32551322294a09720bd4bc659432b64e45454f18aa289796a1aa30c9699128a50d1515f2b62f5211c6819760e62422425493908936c9d87306b28c2f450976948242cf95f31e6193b0bb21a4ecbda465f44ec812a6ad848923106658938e952433e57d5b30e5ec7494524663ca98db16e314559490d224465af212a314959531b629cd505ea52284c912724a4e4358a712730c559752a64aca193b1b681830ea18c32f663c519830ae6d95317724ebf8a1ab62ec55850abe1b66a94f0a32f4604689928a8a194f29236cb286da763143145da4628c3150338cc7)
(br 138
(k 0 0 0x0)
(br 113
(k 6 25 0x4a4a688b1066d86516731e5a83f0b731436d470f23349712a18c31cb914b16e4986299218ea9863a46146314870639465684b8ce16a69825cb735460cbb)
(k 9 30 0xb293d306524ad9550bd3448189e92e5444f4c70f62063449090d0f631cd313254c4f4439b61aa7089e92114336c688a32f643436d630ae19c9b85ba4e31c28c638ad2be56c8d9472e6449670b389b18e63ca396e20cc189721a28cbb16732d290bb21a354438cd20654c6d8c73249d82e9450c90bb3545e87328a34c9590e1ec354528a11922a44d8cb15b34c931c22426d93716f2b62d43baa624e4f44993b15268c658db0e654cad96f2ac25c24c938299765e86d16a4ec9684b996948bb84b9862565d8a9a064ec6593710e24ead94e0a890e50c298770c6818d313612c7086998a2066da8e10e519763044c87718a2a42d84a462ace4b8524bd4f43d8629921cc18cd32a617a4982046292e8181465d87730c5b9531322d4908c554430c1865b8670ae18c648a92ee1ccbb5bc4842f5291d421c618c530e4ec3195316e32cb7956252206a89aa206a38819c20a916a2dcc50a618c1cc570b632c3387712928cbd8ab36c4848689097a4b43b9372565a436d3d06a976a4886a8a242a889090e152a984392740c40cad8b70cb4f53b0a91c2a394e178b294752c1292dca184a98a4f4ad894a4228a4848188190e3a41365b9425e85b9034b421d390b512a514af9650d521c3992954421ca90bd1022a4909925d8a899616e18c438438bd2ec608b09aa4e4a894727a186a48570bd19c25d0334c2f54b0871864f4a486349c314e1025d2928e629512924b46584ba9619c3b8732064ecdb0bb2d2314ac9532be264a88d3256324292699c21a66a86192610d2ecb70c92a42044d8d51222d4549770966d8cb27627a21abda4e2d234c9395356c5445da421b634c2425e97624c4852d0bd384a889e9961469da522b626ea3a965384b8a28439aa2d45eaf6484ad97530e0d64a4d31494e45484a99228a34d6f0f64ec708db29649cd113d2f))))))))
(br 145
(br 103
(br 129
(k 8 23 0x61464a9a504408bd176272292a896d59416a569c21c25049094a25e6a8a91525e9a118e5043c86894a5d45845b56536c47d7902848d2ec6d93a11aa8843932256908af85eab26c84bc792a26a85496a15636ce151451c648e12a22645a98a0ea294628c93344cca28d916a56caf93b0e12a4594c529209ea095112158c6d8b299a868648a88af4bc6d89c95229a66854a764cc5845098a9285289918a5b4564bd1a23542795d2c22bcad854a422d4b285529a3352d)
(k 9 28 0x4843242bd214cc20d3b0f219ab2886a922445e8671a205295e634c912158c66a9a242958b185495e9685292b4e44bd4510d0c94843fa361a25249588113e4bcb18cd28a438909d225a54cb39411225344f887236458db0b2ac624a1d2b1ac2644a28669422524b4a294913e3c8d128214558ca09291a2b682d56316e9089692519a548cc8b7906594649492e66d85054d0e9514c997b152494324cd156344ad14925a4949114112155c748a2aca17ab38af1b24dcaf98127647c928cd11f5252b09d99a2c66d9211d2628284a685eca16144947136c3696d0db58455d411893346191b2922b4688e94e4c703a86714a14a5b8af93b1522c2a285316119ca083a96e5b4db09f242244c50a1163624a491f4945149b95a0b75bcaf8c30ce5b4bd91f0962b44a4ab4ac6a98e19246c9c92b3224846296d334438e12a263497aba1c2504a294d252544c091b10630cac8872725745e8d11b622d470a097b5243c8ad0e22a4a28c30d25f4a68bd524225650e2748a109d1422a8549a25449c84f87315e1aa3c91a1a2234750a49590fea291b21c59d290c732431ca516f11b2de58545141604515372662be6c8968ea25ac788d2a252464a422424b4cd01a59b4844bcb72923345e8c32d41732b64dd7b4bc295210d55049484bcb3b3628a9091a14a648a68978f24cca091b51c4855119a868a483aa726dc5a94124219f5bc9ba8a28a638b99d2272438af25a25a47c6a8c90e95944850d58c294cd4ac2f44bc5796e21c4ad632925448d933494bb))
(br 109
(k 8 25 0x14a10c649594ac9f4e4a994f2865145e92d2769489494f63c53caa8ae07f24e9493a12930254c31d3912928d5f122484a194919a538c084a53957c96af62ba53d5708b183334ab8408cd1fd510a314e28aafb2e31e28c8f0a713b4a5470a707f3246a8c71c22f4a494d28221c2188f40c18b565390c1514a4854a8e13a3152d07f29eab863aa64ec4e4bda52146a88539c22dc95a3e18a3545e8cd2c2206b29210a9344384c132e206a887316e24a484a69924ad2f0509412864b4618ab11e14e8f8bd4a417a44a5618e3148f92d29e29c74543163515650a732423e23e9c98e6045e96313650c9686a91f13623ca7116548629433340a13252923e1cc9d0b554431d571394bca3ade29e47c47cc927629eab84ec8f63c5589d94e19c4384e58723e4f8969272ae2a4438ab23e4585bb1a51ce3)
(br 112
(k 8 32 0x619a21b49787513a29c6494118a578c1062aaa344a192f484524cb1031fc408579522f438d0d0c329a2a4b09591422ac3f93917a57ca492f23ebd861a8a0e318a40caf21a5144391617a929292ba061aaa5785599640cae87f2be4e4a48718c553c97a4e07b2aa234bd99b2725795310215c8f859c7b0ae3f87313618d33030d552bc484cb1163246291f28a494ae8bd2dc30c494ad1962444487910e57c15a90a5231474a3615247c3f90358c40c94a562064a42528694d1163445289516e554af26651840c4a53930c2be47cc325246cc119a1462d8b729e2a4b788b0fe4cd47)
(br 106
(k 9 29 0x5d89f28a2dcbb282604cb9532f613ec784f952315332561a216ea0891167314534730bb24caba3e23e4955f059d812dc4589321a16e6292b1223456f0bd2be2a4b193b13231431c6299f254c796f29e2aa634529332a64ece90e92744cc9356c3a4448ad8e923e2dcae90d2ec8f0bb26631447ca09d232cab09998e57cb292b0aa89131d1f11eba831c3c88319f23c279250be5d8c51362be5b97523661862961091254a70998ad93327c5385e8c20fe5b847a3e125634bd992204584b796766c122cd8b7344bb4bc4cc2446187311629c3f8a92545b94515557c2792b09d09e2a43fa3e2649d9750b731c4b44c98a2ac9298231a5545b91f0f6604ad9892ca32cb18c12565a85242b281a8a5bccf933306324525251036dcaa96704a93e1250d10d2dc47c81a561d25a89788692a554558e916a206a48fe5d85252f29d510618514a4a063449f2862929594117b2f44984d85597b27d3309f1fc17a9794e0ea968a892f4942f68696e09b0ba2a48f2ee20c3a8ab2be25e5387904f17c7494f0feb7825ea093e53427d251d24b4b784b57b2dd8314d17a63cb78d121a2dd6309f0b72f4a896312a47ca68910fe24c5a85b9863a4af90359cbb09509f2446086716a29c8b0bb46caba8e1322a5290bb0869762a44987f14e21aba92a55ca989d16a46ce3)
(br 97
(k 9 35 0x9b0b519a5b88d2ae24263827a864dc3d891272494b290d284669410bb4b49395709938c9d89693b63c438a1a3619c63c90946182484bd18f28626cbc963272264a8a9214921a2dc5a976a38638e354c31e1cce35d42ece923c126a19372925145a9471292ec519b20a7434c502f4a891a24ea096714e5d8a51323244e8a39b23150305e8db90e11e908c116e5d92d0ac976b189093a17653975149282748949491822d443a7216767c365492760bc4e90d09e6accb8a71d24b4baa4e1d2628439c62f626e9396325a16c950770ce4eccb9ab14e58c58ca49650da31471987564969751d216ca3b5e24c5944d8951d25045956d1595e462856cbb484a889d14e81856c2da4e1652aaac8a5077434928b52725d8530bb40c5b88198a272314e91274b440d750cfaf6d7829ac627457c93242518544628932ecba8b50bb2826c8a9b3604f5d474a8e1b2638bd9c6c785d85d867234818a718a2be498e325a272a18e64f84f8c70a695331eaa9372822952114d33431cb513b31413ea6aea18a818c697a2522aa90ab218e254294d118a4ac819494b4182c692b252095295550bd5d44c86299a2424a4c943413e438bd4942369498f25a35e6295724233429d2716e5195e17b534af8af8794ac5294115e256b795b15a23c50c2f4a3af628a6295b18d484494c915e0c9535510bd18a9681dd6f504bb0b297657cb70d921a524a09512ea31456a4e16f57cd395b2929c85d9512722bc958a397a324d14bc5142bc5d9572de132504c724a4685d88e2aa2a2649a20c39635648d1725186894a192294a098a292314a697a0a2aa2b185198e9489c94125e544579472a664ca299f2dd1f)
(k 9 25 0x950af23e2949d2720ea538a68aaa52254d09892b2694aea421469281ec9d334ba8b78e614e0f2528a307b2544a45f23e2bc254538af2ba4196504e95e5d4bd91f2be15c7515929a669253644e49495612936447c9293931c2dca10a160c4985197a2b2a68610bd29c31c8f15128223c8715e1655749ca5e040a5eb08ad9472ee9b85196125e31d411652e4554c104aa728da061554a41d5412661b2c484e8955345292f48421c63843a722bc5b99a0a18b714e5656128c4a83a91e2bc5745ba421b2c48595414bc2824a98225e28d2509092a13a5285524a56451a9a16e66a1a2ee234585652526897619327c509332a2254b39773124bc3a96507f2ca584b78c11521d4558b723e4a42a4bd15e315410811522ac4e91b2de624b39291822dd250c50c52a45952712617cab8a743419c14a549469d8af8870c52ad390bb0aa1d4499a26584f8ad484c794114d2543b96d31c5587518a2dc2dc53ae6242479472724945043c93959463ca7a7618a494a91213444945593928e46c53aae16e4986393b2668f853d1b21ce3))))))
(br 148
(br 109
(br 105
(k 8 19 0x53cb98b2854942a194528209e31453a5a2ba3384197909251cc094d3165cd1f147182c788f92530e64c8a9ab31e5949699e12e19d2f05948f5e45b8cf25a16c5ec969152ba6ad4714f30ec0897a9a0eac78678b71670cf5ed4f14e51c61a3e0a1286bd90e28a434c296525a54c51d4f58c53cc28afa86434a998e9c86784491e47c3a92f12631c9097a5b89714e31cd99930e630c30d2f11f67c24d4328a0a94bd2117a2862d8871432a64f4538971aa504a2ac651d2b16312f4b527)
(br 149
(k 7 20 0x2761c45b9423144b8ab1631cca09732a618618a398ab2a650c61c574ec284a71532c64fc5b31c57c8f88728e5bc2d8ce18650c4197a186978b199e11f07358ca099f31ccd89728616ca392f1fc2a46305592e50c6189b24c47ca3)
(k 9 32 0x60849aca32cce92d051cc158d3b1534bc4fd8123e0af9065744998b19b31e6055327a4b53f2a4106b1ade182c68a9b0e10628c60a8618436628d6325a5a4af9870fe8a8a3b3e17ac1860ae60fe3044ecb99ab1363842e5631824bc8696a386c38b718616cc69452de9c854982354658a51866acc09511564f8b509f4bcb78a716e1524799f13f61c2fe548430c6284b78b50ac16a9fa2a184c693a17f16a66ca89432de60caf8cb25ab1851c53ac638c4f89d9264592f09b1fc2f58721a47c670a32760fe24cc132465c1a49d85b0ce1d46095f03f13e38c8b58c4984fc4fc9f21a61c6196a514b7a7213e8f8b72d26346492f64c314b996513a5bc51c648459c68f8a98c25748a89f91f29c27cd516e1066581069f93e50c8f98f17a3543095d22a5bc5b9834b46192f5ecaa8968559520ea8f8c18fe0c12dce318629c28c5499610630c5c85b2742426592e1523063a94212e60c3389f96f30c5bd3914629c4fce325e1963f89ca3e5a83497a23e594a18e308728c61992938116182a99150a125c9f11e26c9697318624c65a7e6345ecc90c7a7ec3861a5e11eb79551cc6789d93f1430e614c1524b53b1725144c9c61122b8448b62c64d8969633145393e12d0e64f8ce5bc29d5f02790665824e4f89b2de50d832be23cd793f2da1ec658a7156184c88ea30632d210a793b3064f84f91e508b187193e50c7f2e611e5e87254133c2aabd92727e28cb98c30b4aaa9da3e04c8d22dc22942142618348618ea2ac458670fe0fe399820ea4d8574c12825c823ca11271fc8f8b21993145c87f14e33c2c84d1421885a86d099314490c11442843a8c21422648f9550f62aa968c1282454710a118a5b4a995524a5742652728a4ec8f8f214327c928b514e13e508a32a619c9d87911220c5c9520fe14e3498332c19e9d92d1421425387b24e1d43f89fa3e52a7224e2a4a18a124a2f44d88f99e14e8a8d5324c7)))
(br 112
(k 8 25 0xaf1b4c9434325330d52a4a69451162b424e61aba18643828ca958c30c5ba7a18641893aaa19230c5b9a21452aa6098929a4cc548a5484484b509f15a554b1aa627e2d43fa7251c5bc68a56186186608b51528d84f54524a22c978909252bc484d1057a668685790e574cf0aa8c32a6579590a34ec9f8690aaa42498519422c651c67a7a242439c616e2ca68895a3e09624c93a4216ac08484b70ea4e46912b11f29c519820a92dcaf12b1423050d0b70d221d630d115a434c308f9a257467a8e09727a568a79062d424c75146344b2858d5347c869212562bcbd15f25e4e44988b32cd3)
(br 103
(k 9 25 0x12b21a2565149b87f21c8f93b14531c434af13b6440874acb392d1b256ca694f0d347c57ab243434d470c74ec21c9589f1922b5531674cca10a39a6a091b5946c9a63652b16a2baa29910bb1c43685144f54c4e85d85e9a6548548bd1041b438a721cc126698fe16122c5108b0a52f541095aa65793b0a995d1814ac5e9422a4568969024ec4e4e313930c2a46152517a208619535bc2047315f34264839a820c630c5597663a7a0ce2bc5ed2b18410e2ec8b15a3249d91b2661764faa213634c9989915d28416e999873265743385d9a6868c915a176c889d27225634c8f92d17a56c9994f1335ec4d9520bb2047315d21a3685152b28ed193b13917b2a4d299517621a528b52764949e94d15a578959331735bd5315d2c24f9514bc1925789996d15e574618b7aa23264cd2b10663cbb05daa22946b12f57c3986186358c152b191628a8a8c723668854c58c698bb153654b517b6953d2b254456d4114143466c58d2b0d35eca79532b230ea6866d1f2a68d87f2dea284dd5b4b42ec5ed1f2b69789589b94531ca692f27c5bc54ca92bc174388ad0932d4959692825b4a88414cc234c913d25a574958b731521)
(br 113
(k 6 17 0x12123e1b430d3d1212844586495221c558d11461b2a38930909b2284be9912825cd3f0d210e968a78c724e47cc893f1824f4c495116a9d8af)
(k 9 27 0x25e4fc4b9832a64ec4e85d0f22d44c8cb092ac2514c18a723e126608d316e4ec5a9532a40ad2a4d31b432c8b0611822645c9831524fc3d8ab08932ca98c327622c5a97f1062b4b197a21ac0897aa223e4fc2ba4d8d34bc24c6592e25ea993b0bb30c5058112b21a2655116a0a92dc5109f31e4cc3a89913a19c5a87f15212e69982b3814f24d2f0a9564bb0498b92ec9f0e62749d8c12a62945ecc32366886185496e6385598313a4ed2f27e4f8830c65443d850c398830ea23cbb4842ecc10cb2424086d099a5e68855a561569e8578b728c32d1f07524a176318a51061b48a8a32761ecbd2a614623c5582dca32bc9f84f05793a4f852a3e16e3f85e84e95e47c7905094a908d531c1643d82345693e3895114254c294a6a422be6585d8a320413e50d0d2564fcb795d2a61cc52a5e4f4d905b89793e654c295f2ec1e4c5146294294af0c54844cd5522a2428d93d0d6146538ab27654c930cb0e660c298831435dc0eca308d057976978d50a6938d90a3126278a1a562be8d8630f658c368318cb14e58c908810a647c5089b2561ec5588327ca993b21c28c6889311e2bc2952106710d28c4984915e54c689211064f8264529b22bc790c51b232c5393b10258c7304bd2127e4f84e9a254c278d51a924c2eca716c27e21c9f040a1a51879081484a98d1564494908529a2b78304a32de10e5d8c62aa15e9393f3025742bc9322a3543c8da14e5048f95327e34428d5d0a323e2bd211212dc304adace1b22944e9760ea508bda4a35423d1531c4ac908d146c2be4ec6c91f0f22c2c38c1242638931963153d30cc905e821d67344af89695217a3497b2ec59d8f173684345590bb6044e9510439765051f1512661ec4d86d1324b4791731866093b02ce5e93e2a4518a12de4341b261a5e13e4785e9562823f861a3e2e64986c8bd2e69986a9a25d99222c5bca788f0fe544d306485d2f4448b512e22ca98d346d47)))))
(br 151
(br 112
(k 8 18 0x47cab2066d89d2d4608a697aa285689299634d2113315e23d4927e19e152818db11f24a698a3a7e2bca70bd15aae86d89f242634b69411d423e5a5474f413e99a1a484a9a9664c9f93d2ba634d687919a5bc5e903314434629591b65bc6999b27a938314a092132c4a93d17a50c28cdb0c530c435030c33044cd4712124a8f99228a19a8685a95e24234d2508f9a61fcb70679a647d4b12128c28c3f9b60c3514ae9a21869fa5628a28aac8b72de07733c47ca736cad9671464fc3a96118a206ae92b2a64dd39)
(k 9 27 0x515532b4489490ee21c5a8a71525ed1f29626c3f9331a22ac868cb0c327c64899a7e18a9389d0a3860a928f9331a1584644a796d2be24c5b9472caa28a494726e959692fa2929394310331e5bc3b96709e51d4d12b15626c5486312627c5b88f98a62ccd9832865a45153328ea08ac96529a5b4c78b71261654ad452fa2dea094754459ca89932b6292408b72f2584b49832da5349685ba6650cbe8c93444cc939652a24b4959471269f82054928e28e60c4088f17a24e3b8b716a968d11831e45fc92a9a17a282488b54ad0d2ec2a2928d925a66cad93d2f624218a4ad0356456c930c55045b96f08124240ca90bb3442ce4ac9d8d929e818c51525bc4d97b2825b49e89332440c909592f65b4b29411a2998c68a52642de6194f28224c26d3327624aad85c95e344b297a2964cd470579a6504204a0a6633425657a961a6c38488a51cc2ec69aa217a618d10bd03e2bc5355309d5045c9650a2a82a38a69a232419cc89411252bd51159192628a6b0e17615a2e8a69a613c5a9aa81a3e1452425243a95b564b28b2a823645b85295e20662896a662064c8b51475d42a4a09aa16ea6840d213244cd252be0934ac23d4f266524a993724a534d3434cf0818bb1a62dcc58cd47cbc9372de5f4b09511a22bc5a881a7a324a694910d4b4a9a7217a2a4a094521a4b440d471031aa5a8a38c933c40c9699a23e9586492b16a3983250330419c30d2525a11e4d87321a6986990309e1cc3f85151f5fc538c924464c81a7a28a21a9697d2f25349d88f8ab28c3a8c5992584a893d25654d3915915140ca68bd2865e52108f9864ad6f16527a18aa390329e4ec4f8ab12253497095a4a5fca3a7e2ca5fc9e8d349cdb))
(k 9 31 0x3150d28253433c40c6291527c60860a8e55c304a39154fd2529e1821162e46a8505892e6574c72a4a38b52d22dc5e94d31a8f84542a51f624ab852a4a9c831cc118a344b29410e65348699210610224c68947152528c11035645a85ea2a2441826393f28e6c48a9811a2634b4891152648a39aa11e47c8189328ca0abe16e16e7188914213e6294d27a4b84f88aa06534aba8613e4fc192638d62f4a0851a3e55c4994719e9589faa209f18638cc70c73346884fd6522a5a9a10e32442d55131a55c51829d1557c294648a960c29d3d0e313c18eae8b530e2f4a894d2ca5fcbb94b2922749f8b91564ac4f99311635453a3e9389f89383b8ab4fc9c9c628c494c515e15724e7194b2ca5fc6293f43438d51149272a688696e27ea286d93a0db23ca29552963142bd034f42067190d28a344bf9391ec494434c3206af823cc316e434a38d14dc2bccb08195e4353303c8db494718b52a2524a68951d22749f0c50ab2bca89531aa51486861a8e9594f10d2ae52ccf0cf24c2dc525331963042d53f0af30c2dd271560ad254d513f2a62bcbd1474f47486599a4ac182a998d2563249c8cd30630c719b68f86285b9c616e2946188f1526d895a6e2f42a48199624ca29332a656c0c530d3d28a5240ea609492c620c4f8564af13e618db28a314e3103126af8bd13732c16e71a669081d52134c2429989095223c9c93b1b66784a8a90cf40c4f553122306939390cf4ac40d651aa514868718cf4cc9f8ad8d357c5e81b4c93151b0cf18a38c99a8e0af564699823542b87b554a28bd18a2745285548f13a38cb70c351c54d7f0c332c2a53b1561226d84eaca0d354c258572be22c9d94715663c6da5628a54c718c324e4cc5793e0ad30c5b8c519643851ca933c2dc5543297f2bc5e93b15633c4f89d27e5246d8d553451436da929a15274a72352534609928fa82708bb))))))
(br 103
(br 143
(br 105
(br 99
(k 8 28 0x51464c9916e51c713562b2b19530ad4ac2bd3d4a42b47b0972049886da42244294a695926e61ca492b1b68582b5632564e44e59328eba890885b2661ca3afe25a4e4a4a3a2264a46d86da724f54105ba52474d513d1b61e49094f2562dd9f08e96e354568acafe60ca9913216bd8a2850915302504b8959474e90b71aa5053312b2428d8538b72564744884897a2b451cb929a0ca2b4a51b21662a4538bd14a2dc8112b4845fcb892b12229461a36828a493911d27a6d847a2a15a9088a8c24ac5254112b302a388a864d670eca092e1d26a84ecaf94d284e393d0a21eca48bd28227a6c8829aa282748b95751111b2b24842652510535503)
(k 9 26 0x36c2f4771022e44986aa5205c0fcb71c646c2f85d89f48411d530b92362645695328e59c6a87725e2dca713b0c391e4ecb1a8e59c4446d94e1064089318730c61cbb52423d3708f15c14e244298db61c3b836c771ec3891b1322b4a98810a92dcb30a722c061b0e2391351c3ba064ac04a49361c6a94e5cd2f22220c958979b62f45988b32e1ec6049b8ee44c22c4f97b2c66dce7861926a385a54712120a538b326e44d1b06d96625ea38a60931dc459762784453708d2dc2e4931392946d8598ad29c4e4889c60e638c9f07740caf0e91591672dc4f88f22220c2a57f09f315210ea1f4a391d08314746c718491b244414c9f0b715c30c774ac2dc4452b1764582b52b2442ec619aa2421124f82e91e1ac24c224b909f354ad1491534bc2e9132644f42e5251aa4cc8896e21658c90a5606d2429584f1523544ad450bb4cc1f4751220ee9ba365e814a569471228291d1aa1522841b4ad14a23ca9a5e58c414979474ac53450a620f632e47a4a1494bc24525264264d940c97149534bd2164a43d8e327a1c4358ad12f204204b311614f4bc991474e42e41cd2908f38d1114a1725b85d0a8a2214559d2f083096a58888d62ce9e83552f4e409f4bd932fe4e4539b72ce2b271a762f6a3a561aa2165d85497261c53947085a8a5b85caf2172568a495e15c4787329a7484994917a8d9131512724c49e8812fe15a24c27d7917925c24cbb14e2bd2f15f62c4e49e9c612e4bc5e54714e8d8d08529aa46c4154715e38d4d08e94a38c2ccad4942b48d9b222647a06113276a38a737611ec28b30ee244328a3a7a42c3149f23a28e2dd2b0812523d85c8b744451ce936c67))
(br 84
(br 116
(k 9 26 0x48c246a29762dc48d5711a0874145e85b2761acc70919768e8559221b49086389589f1224e48e8ab1c2918a517a1acdb1534bc2ed331331764842d8bd1b629c4c8448d61e4488871162e45295e10226623a638a62447b02f9332ec2447710e6a89188b32ca58ab89591d1729988b25c5642445d11d194528bd0659224c8a99c218e564b39764841dca996725e4f821c5795d59c32c9709f48498a9e0bb094438db0f6264468ab0ce1562ec9115e25c8b0bb1725fc4c88920418e9193b0f652cb19331162445292114e2645f1232b4474cd1cc28a8e9572722ac1cd3328e2445684bb5a11d1e4268a52bc5149c99317248c90b2e23acc8999aa23c17c9991514a3548e99715e5dc458b717a61c909764988294528e354a093924a4fc22c4892f1cc4aca388b31ea4852a4210e63a3624a27cc73062f4b39530da16c488cb0f6176569151264c45ccdb13f614a7a0a48419d3b1c24b49c8414928891aa2f43b8ad4fcc396316e2ed231334bd13)
(br 141
(k 8 21 0xda07b2a6494e112128ec48a714557c2ac5155f5745789e94732e639772821c4ad1962d44f53908b194c78af0935944c8d55b52912160cba8cd04516e2846892914a1a2ba98905f2449082825ba8a9585286d1225d55d0e114a3284ad452925b4b28973542bc8199216a66a5e12950466963322244c092528e484c522a28e06d24d2b27a49447838992336c485d8ab31c575831911763252112120665851ce319228a5b93325e29e6695b12157c9295a1c622c558b31922be8a8a1312494629220ad5c49b8c918e494525332522da908f618e24c2b448a8e62431c9094732424d3318925c2b4a70cd4ac57ca554d05)
(br 151
(k 8 29 0x1aa12c4acb70a642cc19491b62b2599232762bc2ecab057aaea98578fa4944c82ec6723c659ab0508cb1532dc3d9252fe4b8d111e354d38db1661f54b01dd7716e5d8af0bb2b44b8bd16d4846da66043514524bb2ce12eabb0e1a24ccae8af44cb31561cc9089f20a4c421c8107762c6486b1233425685597206b21c1f2a62b23d8db08e51c2e46487b28e4984c94e13e244568a7176172a398b05e478d994725c4948285693a2e4a10ad2bc25cb38ad2464e4648bb15e17ccb11d335030cb1762ccac94b22657455c974dc1765143389ea565746d8aea422657b12e5b4368a58e649529)
(k 9 31 0xc706b12b1aa126cb92eab9030d52cc4dd131591cc2b23150516e25c1e56d10564cbf8c915a4f466851242998829162821168e9c21aa2ee8e92d28248455c5ba664dc8999609ba0a6a8ad19251c8f0708d54749911d4ec32c2cc355034149689f0734c44c94115a21c9d8cd22622d23071a0a9f88a89198e4dc5298b18354c5c8c5132578958c728e244db1764a42be2b22ccc711636c7182d4c751c31d134a4264c51224cc2dcaf9871aa4c4a48cd2ea52c998e14ecab85295e2be8a90308d17622c1148f0992066d8ab0e61329683397208a9489f1152b4668948d12d41a4cb141384264c515d0f26aa4610315a5d41ed470ad48c29893276438c2a962842b53d0d62ac6d88b094ace4c8cd29208b624cb4753902dc5693727e324c71c2484af94108748c4ac29ac65dca794955c36c5593b4743989119616e38c6a8a525c2b54b22627c5da162c615a17619cad9031965652327251436d3b0c74a49e863a8e206a588b57c9f8264648a517a354c893d0bd2849898e18e5d8a2a0614a66850a0a2e2c694b62408b5c4c0898a72af8a10d62e465d4727eab88736c4f87b27a5d45795b2b258c658b31894145088b176524a5891a06634369572662d827d5f1aa36c3d96a2be284599894744149f8992ce454508cb2964f43559124409707e4c905196b898a08f176828e3105624568c527a90823c648bb31cb38a726e25c5291316e2c691889a9632c58c8b1932cc14a488a117248431cad192ab8db42c48c4145693b4cc4ec972164a48e8a4a8e32432c8b13f2644745695e2663d89996e11e6d89e94526642c8e859a5251c4491352c4fc99845a164855738525))))
(br 112
(k 9 24 0x4e422d1115a524a98b70ba27a4a51b04f9a235868a5e2368984188b48446ca384853f27c9792514755c998408ba4749711d15f28e54c619210ee8da5616e0b722c9936c2b429a569113444589908b246598db2564e44f0ad1233542b410cd51591cc524992421ac3d8c393e36c55a5e1323549708129c9f88b40c2845288d9371224e421ce33441669b95327a9f88309fa726484b93a26614aa998719210e7193e27246c8b0829a24e4ab0732726d82f665a7e9489288889334a568c94844e4ab93f4aca52820a28891d19220c4985d3162be54d291533a44c8672362e254c8b0ad38c5c497a5611232c509372524cc419b325e5b865a7e1422cc719b6a585354127a4ac9691d24615a978b3a72236658a740caf0a516929220a6593e494525450a520c0c252a420ee488958d62065784f84f9d25084fc6aa9257c909251564785288f14246825c8f09191e8196a1021133547714a4f4508cb26e24427c8715e484b30870a52ccc91111a359c9088e90321c4848f0158ee9f8a98932bc4b46aa6e2422384188151c4b8578d6568112959165b8829452524842490b14929a9786aa5a2529c86a8ba252c49a912f6445786aa3a11e9e84ea2228a29a5149e989414358a996a2f297827a425685a8329aab289c9474ac284484932dcd12ec1662723b84723c5391d2662bc4ed2b14940c2724988924a36a2c84725a2064148114e568568a759c4949c9b616aa38508814dc22c67d1b15e5b82ed2118a7482348125ccd)
(br 133
(k 9 29 0x11e090a9619c23d3f2d48e88893e3a4830b54acc98888e914c22ccd08f48c898889c630c112bd92125657cb194f0ce1864b833ace17a484a996e1d2c397608896a4b8f61232d42d5251922945c8a716e3346193223a2ec928a70f6334ab8b72cc27e25d4d192444928cd13a2d419c810b65d43694b13e55cad0991226a84f89d16e1ec4885b95616e568a52ea56cab94b3446d857d631321f46d9590bd4a4a290e2642e9930bd44c828db4945753d0568e68e8b3a6e2bacf89686892d4dcac8db0734f55709113c2649709695a6682f9132c62dcc90ac91e474d397f1862cc9b97611e11256a822e21225745d93123a59d6352421d7b1452c69584ca7e3122b29b93b2625045353f1b62b2958a095948423cab92e04aa489f97627a4ecc195757c1a2c08a227a27a958b1a762ca9f9712eaaea220992cc479631564741cd5909e27e59cbb15d4ac538438f62b24b848a0a6a98e1661452ec6a8a71923453f13f10660c9e91d3a46185e84fd4d13a4844b9765fc368d114eb197524a17aab8db32c17a67cbb8b724262cbb16652d2f)
(br 98
(k 8 20 0x919710b20e26d92f0da1ec25c8d92f3021e54923a2e24fc929490f2224c29532bc16a46cb31b6324cb0891725b88d8b72f4ae89585aa222749685aa4a514aea4211d264918db20a81838c8b23a16ea9937236414978a4a062ccae99a27e2a69591d33223a9991b2c64e44894528e48c6d9d2354a3942604235392820972653b09da72958928a22826a81cd2927c36c7b0992e455ca49710f61546aa3a24636c3c95d1661ec9116d16e669051051228d85ba4212b23625c5789f5049c91d1414ec488a717a484e925659c6d88b2f66cc990e21b4b894909917a25c8e93b3a4489210e912e4e49f15f1ec66cb90915b4294d5444c7)
(br 91
(k 9 27 0x9186909704612c8d86727648c89895a66106ae97a2a22665d88b2f6325210ae9212ec7185d92ecf86a8872363b844c971132ac4754f086306568e314a48c19c4ba661169d84b0bb17c2ec793442045b1721c6484a091511a1ec1d47187b026a9855a3617a5d8830a12e23b88292127659c91916242348558b91762943b93311620c7193b2469595e17616a4593a27248cd992f0e314c5eca9a66296c588111e44c4192928a574a39b615625c9092f3662a68d9373345982ed1311d20c4453316620ab98b92822c641557051d1d57ca0a561976cc95a521c66d8c095d1b6335530a395d21c2045c4991d24c4888d12822884dc9590ed191314d2bc68da5172919153a4c08b329e4c421d1115611d4553d1671e4445052260d62cc9891320a3e84394f36c294599aa0748d228452a225d8b295e2ba12d390d11322bc558db1d2414510408d2222558db0d62cc8299a22a23a9c9720a54e45aa52bd8234770be23c4384b17622ca98359c61ed1b0a095f66c94a423064acaf95328e1b6418c28c29a2504475911564c4828d524a2c6748749769189c8e917a5049e9150d636d1316729a2c6899214a45c420c458811a4474a524a4545ca22139184275152bc38ca992b12b2cd1b11123a20cac95725c54c414ab30a484cd62459c4ad2926e246ae8888d638c59c7b2a62baaf993282272574e91564848989b99a4546d99f4ecc7)
(k 9 25 0x12912925ea689d24a3a48a93d0b51473451d1232cca086a8e919627a6892516640d591924141245aa220b505d344310da4882d51128a504829594842b49b90525220a8d8b89321325a8475714ac3242b5234947484583bae24f511050a2224d212bc30e38d672662ac4e49591d1224bc4e97155c908e1a9651c275532066d8454455596b44486518624c5d8b313a1d44850515a16c5a8499590b5264a08c920a20a569021252646484a2b29b84c8a220a3e8e933448c948db2424149f8979112725d48288b296bdaba1663244bd032e25d4958949711924154512b4445d492905484689b21331dc4cc7317221c3544125213e2b49709f2442e52107720c24caf2ae1263d88b061a464c8b18c927245423d233342bce914729a25e918e92b24f49d9293643445ea3a20a23cdb12f0af1eca393b0af4142bce910522c495290bb8ce5d82754d0e65d4489391166885ea3a12623c559530ee27c9b8a724255c19caf122568224a4a8a167514d125609e489aa13a19c4799928a6d84745d9424f49584cae22444f4ad1a2484a0856a0a18120cad8578831a4569330672ac3d8793a42b43c8388d1414528ab35430d1b31d5f11b0a119b3652f0ad31cab99527c568bb1665d4499894144bc9d09363c1cc498fa15a57819d4511e4a52319229a4c85d899192b28db048c4515a525451b6244579754e45d51d08d92619263a2a1392bc47ab215d4bc8292133418e8a8830c72b46c8b92722648e92f242274669d225e2e423c5d95748cac89325238cd55b48d)))))))
(br 155
(br 99
(br 133
(k 8 25 0x5d891afe9e99233462d051a2574a694111d2245a96e4ec48aae266c7838ca696e9685b91e4c44cd290a12ba414958a9826d052b62ac66a462d42a69d8e62a69e98b1860b71dc5689138d5708734c1055649eaae534a2a6627a27c568bb2ea96866a62928298358e627a6990511e28a9989e9864c4bd06695a2ba829b2524102b88245050915652b082ae23886184e9664cc919a220ac088292d2b42b2968611224949197605d59c9197a4c4d50d50ad0ad2dd2d282252c785ba7629ac985692d2842949f1b23251302c99a2ec9f92d1223248e89194d1761acb714d2da8993108eab268855c6c89d3348a8668a65b4ad0252b21228ea8210e5647b159524564a491e0f65244ac990e22dc478c94f421c3155935511)
(br 130
(k 9 22 0xb194729e534b688d84d95718624ab7abe2825495a17a53c549aa22a4f8568bb14230d390a117a17a2bd5f3a45643a55731411565d570d62ec8989c9c62ccb70bd091ae22828eaae2dcb395d16d4ac27a29a2627294af613957c398af97a3d93a494ad282548748f66a4bc85ea6215a5c84a4bd5842a4710b73244f8d129a32e9c89292316e29c3e8d10b722c5289299327c2948d2bc46c5e9132b24a44f94d0bd494504b72724781a55f0a3a525b95d03b3a42a4810ad3242dd4d0a926c4556d0b717230cb6a3616e5b47d05ba524f559113314a10bd0bd314d560455c58c61abe13f3a4958752f25fd6d09f2f44e49b1415d448c8da9a15f1ecc509d0772444d8bd18a344d50c556490a9219366c629572361a22b4b392127e6b45d8ab4cc27d2b09b65c2bc568a738c314b309b44c57d2309f5ec53c558b317a13a2f49b3544849c9232dc26c6292117a0aa5c8b75045b4ac98688828471099a224a4a683fa4a47891a362222e8ac8a60fcd9)
(k 9 31 0xaf1451533255724229a74852a820fc3251b0e9354d287494509b4949091b22a5e8ac8af9d2a48ba9391d2274534d51524843555d139454535455b43a4c505155757d3b0b7aae4ec354b313922c2423ba8228e9989d9c630ed28b38a15ec22c9d97a15a578a08d52ec495532dc3345655f1d227cd99a507e46cd913929a302142368712be3442dcaf4f4294568f2272629410f6302bf85794d44c5644f5532ee96892b5625a8a8ac93135434c9293d282282b697b3562f4a692d12d3556709296e27c959132fe4b4869154ec57cd9242948a389290e2443c89704e5575ec3095f153494958d12b46a83a86aabe2bc3592911a4949e8a15640f24d87e1391e49e92510e1cc599230d6628ab9492da344868bd46c2b25053d3564b49d8439aa698604691492a41c88917a2643c8549aa5140f24c98a09ab8850ab20c6a088d976748748c294a3245a9292de3149695948413610eb39422f4ac843a824ec969b3046a2a514928c53327497108727a688972362823a44b8d30c663d970e31593446a8e92e24ac8db4a14124a308bb3343350d057cad55c3194527625c628ab96634cd99a525a28a748e32529096e8e8bb15a2ac59b2e1ac2e87327216e6692926244c478e90e211d53c9592d30e9e85a8f627c26d6d13d454a688e9772762cc8996330e4b56714111d2dc39895aee2945e94d13e44c478bb9232825b45a97f2be1cc5e89f59d7b15f4fc454c309b2525648989127e1c4d515f0ad4844f98729a4fc598e31869284c9670992822c84c9562e42645d0f62f41ed7111d4841ec9f1aa22a25c39859922749133144fc4549b13f3143157509b53549039ace2567487927a23c899872421aa30a8aa9216a5d54d34d11)))
(br 105
(k 9 28 0x4f11b18627c4793b25e4cc9894d11b205491293645248b12e1530a516e97894ace4f4a59752f6216bfaba4cc4ed1512558c15aae91322aa386a95d24ac784f4b73028e8a3a920b34bd1b2f408113c22ca12f413d49097aba294911494c52d05b966708474b5187454c28970d62ec6a8c519a3a51106c91521647474a922b45b8475492847f0bd12f2b43b89f1d2454898978ba3848d84b079444af04495222d3b2dc468a51862444389b0b725c14c3a4a92846053929236427645a221492a51b36e22222c7f03f9112dda7045a16574438458b71d28e94516f2a4574811111525156705989e709b70a12224b859a36bf85046b236524968d922230c3f95e16f3a42989734e4a4439670e91fc9f052d6f27ca898d32654ca79412725ec4094527a13e9d888a921aaae8929522228d8b74bc14c26d2f22a29e8d8332a62764bc888b92661423b96e23a2364394925a444d512f09916e4386b07c2de4cb6e292a28b793d42cbd0358888ee26caea964f46c85328a4b49d8b30b633435425c9f1727489d8b313e408668b72365387f2b52b0a50e92a45a88b12f2f46282dce10a2544c2a4a27640897ab216a2e424a508e23a45688f13d2051111d13e18647559236204ae9451113647f19518a09f444b54a5211212822762dd2f12d25e9c84b5391ec30c354974742dc5352f20463c4bd4146c3554912f3650d)
(br 93
(br 91
(k 7 17 0x17b2d490a2610c5ec631cf22ca28c0ade19a9585312e09b13a958469420c64b98712b11123ab897a0fe659450e12feb3ac61054849595e15e9689090b63c44c8da1a17a0a21acc587f21ac399324625c5792b34648492aa620a25a928cd22a2d45285495e32c2d45291b1aa32c26c4b0c64b4891532745bc1dcaf25a5585589d44454c8f1131214449711d51533)
(br 101
(k 8 26 0x2de27c278b514a13e3f89124a385711253242447116f6ac1284fa724745bca8ac6246c384895a0b3074a908f01c27c4488f1fc12c99aee13c770b52161183f889122294af07f1ac15c8b0e115e1fc48848896224479631cc5246849d15e2944589f870a26af8b50b313e3f8bd17b13f44d0b21c1aa9192920a2f45a8a527a1cc23cb30772bc5686b14920a48c870289228e8cd8fe1225dc4392511e8588e0d125e5048e91114ac198f2ba66c4590d1132f497)
(k 9 23 0x1152424a48886892125612b3a488a922344d9ab4bc4ac2bd7b5fc42c733461aa145354bd242898209932569f84fc979933546c8c914aa989791514a354710ada5e2de9595349426c7494948c07730c4689b0e230e59a5e68c2943553f2563259314711c4fd1314948c4452515b6ac4bb4e1d22d43a55108e18c9c8a90813846a82b93612e469450d520a484a48af1fd33081048a22204d5a5e25e5481f12f0bc138888fe25a43896afe12e2395a1c21368888d1024a45f4889aa09c6494758c11a5ea92444528828d21c4d5111384d59811721ac2a51315e2845bd2119a4f411a5dd0525651c2054114514a8e92f0b317a21d1112f3542e24088d3446055d0af25cad08114a494a391d2be24a284a91254845e8afa8a748528529112b4d946c1051dcbba36152384e92262b43a4d90bd4942f691a5e12111d29061a7e25c3f8b30e28883b88a8a0a46a48afa22684870ab2be222bb90d17b27c4b8d925e2f44bd132a62b85e8bb9bb16c48c7712e2cd3314917a4544fc6a9714444b92f24a8584455912e11124a3a49c881116e389f0ee2b85e9525085650b4b442c6ecc332646c42d2d19251c869290774bc458b315f48c48c331bb1569999b5bc56c5b4a69112a226cc3a365ec948e121610548c5e93325a748444e125244c5e8a91561fc8596a20aa988295911529a5e92d09f1362f51110561c439aa28e21c6199b1561fca998b08e364c38b325a568a992ec7863d1318f62ca388985648cbb8732be246b1891b0e56c48c48d4525a44ca392f2b6438976ac8f)))
(br 87
(k 9 31 0x1dd1d24a0f22d4605252821667095f12f2724750d13f1668a87196d1664589297a2468d89492f04ea5292992252246929524c845a0a17a38c3024d891a4a21c898949c65b4a912e0732a4298ee17a6188d825344242a993f09b2f4242ab87511a1ec688532763b84da562de6c85e9862fe1ec9f03c23633490a464a49d86cb2627c2357f0a94bc0947b2cc1ec8989991b3246c95708d30c1ec6502e933166829152822583d8fe1c25a892a5e1d92d2b42d416ac992f30a29aab8bd1b25d4ad2924b57b10d019466966569c22a4a508b31e62847462a4220a2841c88298a2749f2821a4458b307743424a22d210e21ec6885990e454c90d14e4488689051d41dc991051a22a48ea921522723447713e15c538629161ac43862846122598c3294242918919869f868852a422423453d1522649c95929a4fc4cd2d0a94942650d384cb099a0a1214f4b088e8ba629392da384a893129a04b2cca889f17a1c290a4a2b2a48a68e14fc4952d03318627e59a3614a3151322a7485dc1444e49f06d4b4c30774cc2cd9b22609f1fd2309f3241dcab4fc9791d0708389865dc6299b0fa5993b2465bc998618d62f65591b4ac3a4ab8b31964589585bd291c56d0ad34410e688c31ec30c8d9051920c23f8748e610e3d8384872b421c4599a18a1c51d4843446595710e1ec45abe13a2445c8790ba2264c88b18a2b49b08e92b30c998719c24bcc19851362666889f8fa13e8992e1864743d859a424ac4d89929c344568b514a1e44398707256c748c32f5110a5a2647454d252a4528b522a4b42f8990b6314a882993608926cd112e1a2564a09c20a6118b8ace1a2494430ea2528984ba1a1a22b44e8690fe505114cc2ac2b42f10e32d2311b1925bc3b10d15a9c82b45312e958898d60d10ab47523236458568a0a5623421d3938cb7)
(br 108
(k 8 21 0x27e4ca225b4829416cca986327e25ca494723c8984ca461361cc43490a4a998558a5a162e8414a5916bd88889289f4fc7f1051772cd1b06691655c5e895a9618c9d87322646c999632da51ce912e4ba225049d94524621a2224f8fe51c3aaa25ec4450b07f12342ce904a0ec9698621627c8d052d6f5448590d3361f4898b6a361d23992d2f69781fc889362ac3a4c32762ae8592925eaf8ae915192284398a52663444b88b14e2d4cb13b0b30ec444d107313e1284387357c26c4b8892764a43c97a07f12eb7a164b4ad)
(br 149
(k 8 19 0x2a49713e12e5b84f0e310c53d3b0b53544d8618c62365e83548117a27d1109948c2dce9074aae11c8d8bd2763544c9664b42a4cd2225991d27a4a410225c532d4d18ab9c627e57d632761d2a994b14b2dca385b8c62a24f4318afac68d916166166c08889c654c9188d9862f46a93b25a5682ac218971dc0fcab85b12e2dccd2524346889f10b2d455c648ad0ae2e4688a713e198559c62223184d83b85596e549b314e27c4c8b51c619a8894928a5088d97a4b533)
(k 9 28 0x14216610b2cc770d148c354472523c8ab27615622c5d08d9668e8d1a5e1ac2cc5251b2761ac858c321c2744088f14a90850939113244c507f51c4bc9fa1a2e25e83987f0ee2b48993b10e07f21c5311e4bc9f09121623c568b91c25382053310e1ac8a890a360fe868ad25a4ec5e96e05caa288870a8e474528c513223a8685088721a5b85289a116434691962446a8bd11d25e4fd0b25c4949085e8919923ba4a66ca08fe4c5572429f89f23a51c2f447899166bf80b2918911324853f52413e458a618a132282748e64a48e8e328e5fc508d54cc29c2f5331c21dc7b0a5122494438991c242c9494717210e5e8629422668e8b603b8991fc538e30f6ab95a11d1fc4702ad3355c54ca10be5dc868872262b4b70999054a44cd213060e6a594f045a0a8e83fa261164fc858630d64a44f9132944847490b29e44c8e8a548c4cc688a52dccb0b32de9d855d1d2da65c859310e945454d2502eaa6568999aa22a9f829a8e22a494e31211214cd290708a62f47193e1d2252494bd16e318d5a264b8475574bc5b45b9490bd51c628c097713363ca4a3a1c2ab88294108152489abe20a2c2116a28734749893914924274882a8e081414709422425e84e9152ba52486a821c264a46246246a4a5e8d81ad2928e4bc51d1d4b4a91491494741328ea1a23a3f88692e57414a74a424fc4084c84791b2169292f32422c8d96e11d1923b94d1723a81c45088f2cc4e88116e3a44c89744418686a8e0b31332a47192355c2a4a12fe30c3d92f0a92dc1d84714e08720459a3666cae85092e56825d212924353b12123a5749d9591323a45b9392924bc869474b4cd)))))))
(br 151
(br 105
(br 91
(k 8 26 0xa7961087172438990fa498af2a21122e63597a10e5387f4ac1c4ad13d21aa697909596f2964cc5a82311e5ea162ba15295a4a0538871645687f10254464d0b4ac99b5608723a5e8309423844c88f1d423c4ed2b2f64cc4ece10fe434b322615d4ad1110d28a4ac829252169085e93311e24c2bc54a561fc909760ad23c5790d14e21c8ea5a10d16c4f4968dba56598b52669c84388d97a4b41d8a711e10e2593129a5e48991151c29e9c90d2224b44f51d15d494a293b16f2ee64c319471522f49d89492e9582f93b204db)
(br 83
(k 7 17 0x24c4c4d5222204525790b32b2748548b342c4749594a2162645d03289f2cc8f0e94849da4261cb789719a6ec9c8af2e63649e90b2b45f4528812924444ec8f0a546cbb882a624ac23cb3242818959291364844f88f272474db11124a36c5689b256a38174d52924e50d)
(br 75
(k 8 22 0x1732bca993d24a2fed1a0623abb81350366424a56ace0e2ae83ca924a440885838a065d85e8a99032b48589b102528494a28b92b4448c5136564a4a4213e40c999671b251490a1a2427485789936c52cac9292665049e8811765248592105ea524f89b1b688818ca997a2a65d91e0b917a2f25dd1b0c31c46286d0a121ca5a0626c4f8509523344446a95b2a64cc4f8a929ab385e9534949484cca536d4702f0fe53c6d8930c614f5dcae94b0da2a44890e48421c4d8db3264346b2a254c0da298bd14740c1c47f1113649090d5fc3344c8c320626c5786695a54c4702389924c9286317630c2ecd519326c6d8e93764356716f42d2b)
(k 9 27 0xe246c2f68884b0991768982392611330633a3608d23d730bb13ca5a062924d8818bb0ae2bca493d12626d67027d67167524578ce9282eb761aa858a29474a490824a13e8897a4785e8bb29e5ecb3947514898929110bb3a5211111c45248991135448459a3a24a4749905e8a12cc4c89b15e24d1b11b4e423c564a394b276b08264548a1166c395113d4451b1711522d44f90211d53c899113542e52d0bb28eb382ecae88d51ca488f51446c8889928ebb847a4217692a064382cc48813893524870ae17a4f95b2764c42f42ecb89472be544b294d0e235415c5d61d250a94b408f53c872b269c5792d2622a292a0614a4a4a39390f61749996f1262f5671792b42f4b38ad206408478a92b64b4aca42a98244872cc5aa222ec3f94f043a8e8e843a7654c18a4f8a115a618a3a4a1867482ee8190edd843a1612913b0872ccd5172339cf08e2b4a9b2628eb784395e0e221c4a44724c1aa2cc872be15ca99512de2b43fa360e246c328572de54c948bd0873a4858d60d50e2a393614a2d4618b90fe2846c8bd1392bc888570af2ce818949672cc21ca3a4a0fe859320e290a561322bc9085c5392965745493129e94833aee4945095323a18a514598a12a62bc9f136226479b614124d0d))))
(br 93
(br 91
(k 8 22 0x10d25a4f41194f23a082498b792924a4f4bb94f32cafa1a6a9262849c94d2a24f4a99250d132d3316504f435af14f2665785aa220afaf627aba11232eb794f50474848d6f2ce51caf98b12e2bc3f9534ac53c4452520a4c46892b48454c16c409363545a8cb0b523c88859c9b08c26d232422a69584d9265dc4f487086a664ac91a9e126294af2f414565d2b09326617d6730e694266919c212c8988729e2d4cf97115313916a51466849a8248c99a1a10d6654f1454c43453d0bd266475471d209b19a2bc934ad7b1875741fca08d51672f45589d11e1accf95357c57d775cc26c62c4d9b72fe5dc90a5642dab043453d53266db87f1934acbcaca2a6898bbae62a668895a224851b)
(br 75
(k 7 23 0x11b53cad0ba2045a92910e2bc2b4bd0d526c5295908f0b53451324a1a2358928d54445945956d0d113a1c4d5222b786a8893a440c24c7132c11a2e4d52221ac2848891d08d344ae8a51c47493e24a40ca28a791a52452a422924fc9599b0fa3546584cd3f44d0b05e8a10e22bc9b43410223c5aa364fc68829a8e42cac8aea221869286aa3a2bc51d331691a22d499a2626690827c9d3a434463068b361ac5796f2b4e1)
(br 67
(k 8 22 0x8e8b2ace5249182c89b2ba2cce90d55dc6c90b0e944c252958e21721b26895a2bc44cb995f17a65853d872924f49695b28e26d112464f92d15e32c568d52562f64ad1127a1964ac61a522462b4398931522bc6a97a2462b8c39252cc4a461ab62be858afa2625656db74fc29e9685c88f525210bd1b7292478d508f4a4388479b21fc578c38cd2a257cad0b315e9292b24264cb3aa61361669598714913f2a656d7315e548d92428d8b28a2952152b3840a7a15aa88528ae2bc46d4916527a9283fa22112144548af94a324598af0d627c2e93d384514515510b64943f9962ee0fa7085d16614aa38cb05a5a846a422222923f9b211a52413a2b9c224c51ca923d03)
(k 9 27 0xc588f14930d3f15a1c42cea891b4ac364a48b52e62b55f15d1c20feb38cd91e62d0321a25259417c3f0893542852514a1f416d2d2ba0d524c5287d13a0bc64ace548568d51c209e59c711d20e23595f09f11e46c5289330d7717a1d227c2a41fd9917a364a48611924996611e2a4568531b241435859d033265bcae91b2f60bcc38d90d615d132342cc61a161263984e95e3388185354948cae93d25a2068d83889144456d2507147440d2b0a14347484897a2943a44787d2a4096999310d630c624d12b4234a48bd23a5742f4e90899226a8cd14a4ac1846513a1aa4950d0632a42f4ad26c5ecd534424d3f09219c6688d0d5494528a108d1365e892a161264e88987332653c929330d54fd231b34842752b17317b09b48d4912357ca786aa3a10251c49a661668984f9862c2184659211aa2a43c95113e2844497a7486a8d116a4cc5148e9964846c8e22f64fc5bd331aa27e9695a2265946891d324144908cb16615c488a113a44cc486b40c4e46a96d19230c338d924a284448e111a8684e89111a30c7495e2661d25bc91ada242a898307f40c434af1031c4b98b795161c15c9cb12152be8908d51d2af8c954d6708195a56423d8d0a932c1c4e913d2945ecd517b51c35490ada2e26ad0b16508f42d110a91aa8682cd711714345a55d2424449ea361474948690b2229f84791d093444c906321653c46a562b21125289111a5783190d1862ac858ada4a2929083386aa06958584e94cc2044f1b328e4cd3f0a515657859a3a324e15dc77))))
(br 87
(br 91
(k 7 21 0x9092534a64c9489098a21a5a436a1a4f56f09736c628772f63351d0cd46c25c6112552c1a470887136234228c9172133434b28ea4c48891b4e40ea6895a03b4850513121a504d299329e2ac5e86d99a9185948e83698a274930bd41455d210ee36c918b0aa20d124d3d1534952b090894a56495052465649d8db21a54c2692d2a455c659390772362b443a46528435332d24b4c389717b34513)
(br 83
(k 6 18 0x40c2a4931924149327a4b4ad056a7e928398ee252618494992cc4e4c50933a41cd5909d36c2b494a2215220a4e99619232c19499434474b50489962f45694a24a4749592112b434568b50a54a42b5111223a4e1)
(br 171
(k 8 23 0x11d17146cb332646c5c93127249597136958b2a460ce998c308d952236a692d24a4e45c92117c345a305f13c2e4db0db13613c9c99711d524731331a2558598c34fc1a28e89299224448c4f4a946c0d6559b61365e8549752b236c6493924a5ec6296624695848852966618ee1d218648c384a513a2a43d8d12b22ac4c4db15f4cc7754c1928d88eaca0f6ca8b524a0ee9f99327227295a1a0e618660c6890d0e6cb94f13621a998618564b84989d32a524ba90524a54c4886d9720ce3d8ad10e30c274958b918a5988e9d21b68885bcad0f63a4ac9114845842e4ad21a2d4928c52225e85691134567)
(br 179
(k 8 26 0x4f96f4a4db1c22a42a4ad3064842b4389861b64e89e85ca9230c7b15134416c4ba6611a186708a94342a44e4c321c9189585e9111265c8898bd08cc58d121a12225cdb09d30c9ea0606524c4acdb07f186888a50a53846284e24a41424ca90fa43436c568fe186708c511c12236c62a2227c958ae13e0f28e8ad2722268295914a7489493329a324b68c529218470864a06274688a917c13a4f41fa063a456894932252708628e14e46684c89d2a44696609f25c2a51d122324bd9392061fccb05ca224d86a5132b6564c692b1a248ca79492424b42cc818d121a12c9086495218ad482d94a29e9584b9b64b49d0894e45951d1dc2f42b41b55140c6d8b30db27a4b43a93912226c3d8ee16cc9881afe4cc0ad1cc771d236c2749727c9584b9723444cd290a91c240d0d07931553)
(k 9 31 0x4c8b91121645293d33234427ce121a5cc6d8388b92a6658991862946d8e121a5cc8995325c4a539332c386290d1b64f4a79a727234425ce11d425c5c89924424d5f17146c5e84b98d2424cc9c9521b62745255327a53c998b31724e48d9d213232cc902d551264439731d29584b8a516a5bc3a8890ce48c3c8828a924c6187f17a568568a50ad61c9490d24a30c36c992fe2ac40cb32340534447129669c958e114b32c166948b92461ac4e92b1a240c872be29e469332361fc570c510353c948a596521c9891327a494868f612e12e2ad7111326491852a225eca585bd87274998a6a361864884e95a296958549921669c87f1dc40c4f5532e6e384893617c25c658909664fc958930bd31424c9f1653446d84b98d2a44ac598498e61ec9089f4a414a929312b6524e395929a4b49e8cd0e6206568ac91a634c309f25246d330b8986b781a2b29261211c51115236cb912509f5c48e8659b64ac908619d20acab0b69323850d0be1662ac6184c91b40c3989f0b8a2224a6593a06746cb795a2226d84689ea226484fd2b23a46d0d1dd77)))))
(br 108
(k 8 21 0x59ca38a12961cc908e9172b683f95a4146691a13e5a8cb16640c9f93e53c535712922526885599a20639868aae2f40f24691124a568234ad2928d93d14709f1fd0554430c414b3132284234b90ab57c538bd0bd2b41fca52440ce28a5691a28e668a516a15a658b896628ebd91b14711a27c319b31425945e92514a2d4770b896651c544ad2924345285697a32cbd9a76945c55f14e9981dcab0910fe59947043a7e4f8afa0a11a9990d2ca0fe5293d14e28a5e9922ae44c9992525a5244fd7f14b344c6a162365cca98bd07f14a484ab8bd1a26188d96617227a568b517a0e2618b340c40c6307f3a457d770ab1665245694f27668cbb85b326858a74ac6ac4b94b21a2341471fd3f2946acab0e64cc5387b1921664c8868598e62e51b07312e5e817a4b8b35bc1dc9308e0945389f2b49b)
(br 102
(k 9 24 0x2360b0a1a4c89d96e4841ec632223a42e4868b72cd1d11b44c1fc74a7e22246c8f09faae29c868b728e4744449910d1dc8d88691214e9d9210930db264971d42cc2422ae415254cc888a39b61543a8ee2aea589097220a2388714e2e63d81f88f4ec434b72366483f91b13266c2cc930b3284ba89d94a24ad5849a22574474972b4ae93d29a2847f19266cbf9470c94344384c92616f1722a47f16e4c50507f5941052b4888e91dc5a96521a1d47307f11c284570c94eca483f9b62224b9022a64752d05c8fe056ace1ec4692627a4b4708e61f42d456849952a38890990f6628ee15144496953236384b48490da474909490f62349290e1611562a47713d54c908a79724c49190d0a5186928628a946c444db0f6ab8274ad2a2314bf84f11a4345c91d07746cb30ab07b4745709d2422343848d8e613c888c529c264568a521a2a45b0ab95a1522d4e123d0304b8990994fc9310d30c5ccad0c348c2f63f96629c5dc2b49d13b2acb284997223a494991414341c51b09915c2cca7028886224ac9868188d9532dd2b)
(br 77
(k 7 19 0x2e44f8694748992325221c4a4ad2365049092b21a294b289f2f41323b8fe0ee21c8d87314229c930ad4b42b4b387d1321ec3183f05e1cc4384b08e4b4b310b03995a4344fc8f07f2ac4081d4cc3d98728e46c2385f14221cc9)
(br 84
(br 129
(k 8 27 0x23a324c4a8e5d47b0c90b6972829612be498a38e25646d8a296615a23cb504b96a4c88999623a3988ea5a09617c650ad14e21c399411022749face14523c82a464342849f9133144e43154723a5c49889eafa528b38689722f44784312e6a82b51d4ec2b5250cb13e24a125474cb1aa4e4ab06896a498ab91e272474b907f2ce3388e94e2da5ec5b1a5256474bd0d5236438659250f644c958871a224c29d673256524228a34a4b92d2924349c85f12312e53d5728e2e425d21056aee4f8708ad29c1fc5dd5f12e928a095f23c24c5b49735451d7b17d32617cc887b27e52417499102344a08a127a2ae478af97b27a64c478b344c928929b61923153b1050a225ce119d33)
(k 9 26 0x398772824ca1a344930a72f49592516724abb9210bd3a42524991e1ac14e868f61674ccdb086853a4a4149e9390be2aca094f4cc4f983226658a3b0e14ea586d96e12124a4e48586495a15a9f8b2a0a27e9e8399b621aa39414cc5b92b55c076b390e2721b69f87927a344438932564754912529e2e62264f8ad2164342b52927a226a3a7e52432d2117355cc6859cb992614c4f863196242d29b31c28e854c90a3a204a381d16e494859932ce44d831611295b4d49052822245e93d2e62768e8d129255c5c9210b5384474b707b2b424256a1699821c21d570a74fc4892124ca78498a15b424cdb2169592e06292227c90ae236656a5a14762c0fea484fa1a474568aba4213e5092508f32c4e4b71732f4d98399b63453314744c9688748c1fc1c2325331dc498cb1b64ec204a72625046895d1254344cd2907f48455cbba9644c2952d1051328e92b16e5982ca4985a9429f953023a722445f17314155cb306764c1eca70a10a555c2f824c670e12ad4704eafab88508a764c7708e96a314558e12e229497179147434a9921356594b711d073172294932262e24897a17a28a9f93124229c20a3f96e434d58a53240771cc488b35f4a593d06653c2f8a11924e4cb0338b914e324488b98fe294931656ac1dc5f292484b794717705f55cb34ad1b))
(k 8 23 0x4eca8adeab9770a596622468925484b38a728e1669588d98a2424f84f911276224b992b07f5945b52d043a4ad293d04f344aba7e1672925cc4489329e61cab88da4239b2629646ca996e2ce2ae2661968e9a244c7f14946c46c8714e27e6288d96e2369592d4e41323f855a262ae5b855a22484969250cb16e8e88893e4ac539b61a22666d8c50bfa7e8986daa61f44784796e2a26584c986133565211114ac6a8488d51a244c4c86896e23a888a524c1ac439471aa8d92e03f96e6ad330b746c4a4c50974fc51cb7a5612e9d89f2924b50d15712b46c8984ba665e8ab89ea7e5eccba224842851d226628d115a222478ab9020eea68b290e0ee4f44394a15ab68d50c62f425a889332262e2ac847a8e48c528db07727a5986aa564842469695a7087088f29d0302b5331cc5c49727a4ad0b))))))))
(br 167
(br 91
(br 99
(k 9 30 0x2bc4a513306574a2857895a629196317612b55d1d069a26c7857a7a0c910526c558b0a3a48cab8832bca2a661652564c4ac98b55cd29732fe2ecbb98f36658cbd93d25234c9c8b651c2628a8c4a422648e8c1a7a44c6ac6ad2b4a44e4899733064c46d9a623a4f4e9246b299922a5e4a38e318a6ccb095334a60caf94d2265cc5a5332625ec6988da524e54514d2261a68d88da3a5ec989892c223a7495763ca112b3544cca28d511d6f43a54108ea9a698513124544151b1592469088d88eb124cd3d1591653a45d5214ac1455bd972822a46297330e4f48d87b2f6ab97a29a5045297f16a2568681e4b29531061356f36625c718d147454d3d28e242b4844a7244c5bcd326616a9489e98a282af84753969423c9c94710257498a2a0c5474e911d1314a4d54ec4742ad3d1975744a51520a12b4c49e933594474c52720c516a4755f1ec3244152b5046cc5e8b518a294d515934a504a6899a7a4e4c1845987324b98c39332e659899a8e1973156359c505130a51394749e8230722e43d9411922b4898bd11d354748cd0d52744c4a095d4144f48996ac4821d2b2ba474a3987226bd86a86493a15a828bd2ea5645291d16a2646294d242b8a2223a153534a08d1242918b1a721ec19c8e9d227262891aae34c574698e930238c5d9394ac34d331132824c4409871d2bd8b292b176142528ab0bd264748d512131461cd11415ec335334442b45d9652721eca9850a3a504699291a22528993d4552d)
(br 105
(k 7 21 0x348bb93b2d4a09750ea2725cc6da3a52c36d47121414988a9890b1e23a8695d11d4151b059a36a289d90d4544850b10d1134a5651522f43390d1762cca2a365bcb38cd2b2236a98484a92bc6d94727642d2b06d504a393b29a23c9897a1e4998690ee2d47090d1662b4529130fe6a8a693b1aa48436d2b4b442c4b49993b474ae92111e44ce9)
(k 9 25 0x177093222334973260e3594658a297a57cab8574a95cc51418cb5196414abac62425984993d4442e64b99a19a86a36059916a5a162ae4acdb08b60c1c64ac559b325c9c85aae61a259a761c224c6052154c5145aa8e07f485230af9a20fe9090b17a59c418c91b648c9693b21a898c1af61a49096a1b6708b90db3346285a8a957c16aa693954c18d1b02e47f34428b320e12424b8cb10b1dc1ed1b18a4b56f056aae2d84847f2a63549694510625c6d9021b619aab8d529a4b50d1995ec19a3fa2a0e32a42e8ab21a4b49d8ce0ad4848693a2ae4846690d0ce274bb8db2a64b49d9662427482b50b18a57cbd89b1725e82cc8d8fe4e46045c942544445211212a2ab8b4a1a5145e92d4ad331112c651c58d1d0c7a36c48e90a5144294a925a0ee434670a09452ca51d1325a4543191d1d21d84b97a0fe5055317b0b51a25e90d61c3544cc7742c44c669111114848d8e948c2363f868a4645858c7f10624c25c90a6628a43899ab24349c8b4a360a266a562ba266a69732ce51c658bd1d254c5493914d4342567490d3542f454d212e63549997f2524e486874b06a287092134428290a3623a9eade5d88693d2364543088d99a27a5e9412624447483a55311d5bd2113d13a5042d5212b42a6689c61a24c4a983d21a5648d88699a9189491513a2e48d88b52c22c57d1515a384a90bd09dae69994127a266a989711d38c989b61525cd7b0889c61c68d888a6619a529151934a4435392be2629188daa612674a5618b2de9989593938c345150e35cc5bd2903b2821ecc997346c45899a468289c94b1414446d92344c1c2256908a1294294bd10d454658e9115444454d12ecaf)))
(br 99
(br 136
(k 8 24 0x17728e2e28988f048d4723cbf92922a3148e8c9a564d8354c540c48c524a398a33848cc561c25a48cc54fc3144fd2355c144a493f2b218a3396d2de15f66c0cc4d92d18f44c9fafe36cb798b27c60dad0c564cb3841aee13e23c969bb5ec314af9aa17aab8bf9210c53a4ab8db475331470671544b874a3a4f53b1364846289e97a59cac9394cc5fd772ba67c2e4818ad2ba3459304898a109871775bc1e55704d62c314e31661362f49c9472ba40c57c2126255d8307613b57c5c9872ae4b48195d3665bd733123d84753313326c9893f272334474c50992c62b4749895041d447881166264668971c62ba3db3626648c6719b18a388b18c551c5057713f6ec2ba144e91a228ec48a5354315130674f51b)
(k 9 30 0x21a5096127a2bc44c48cc294528e5ecae8d322a272b39422523449095e26648d2d2b425a56a3a5946c9490698a9090a66af95a818918a6a0a9f84a5054ac1a68283a8e32e44a4af8bd1b22bc3b83b9a625d2109b3345e93694987166a99770ee1369087191a44c4a4d30a22728189ca923648f1231b217694b121892a5650c48ab1a682831abe5945d88b19c23c94a7a27a4c89598a1a62424f4a52462245c8c517a144c48cd2ca52464a3a11e2f42e4ad226334338770ad246818c509947448d8909197523c6691d1454746c4e42642e949474c088f2ba189244a0ae20914e47137660c4f4cd2ce22a4749e8cd282574c48d92b486882a424c451c46d7d242948a38d12524858f0ad2042824e51b19a594c7967584ac92d1ec28e8691d2ba19ab394d4ec46c48d8915a0ad4149e91528a3149687b2ca0f64e57d5b4bd92b11b5dc9d95955c4ecd39632e25fca288988991e174c19892ea4acbd175276b394920608740c9da3a10e3d89495d4e425643aae4c48d8408ab9410fa2345e93108d205150871a23088b08b2443a84d15f274604c510324689929414d507f266252a39452566d8b693b22a58c9088e98a55c4793f32e5cc408b304f97a524185412564c413e5e921534314ab8b622a5093b0673645b4b291d34a4c4a6a5a91815ac9a4618a6aa262e2204275412b62845e88ea7625a988a2a9a246af8d927a23a8d95d242155891472765c46a87127a6049894124246c9988f226204d31491b6236a39330a1564525230795b4ab94d32e32ea289c89115a47913056ada9f8b291d5044fd891894f42bcc4a628288e97f5ece9))
(br 75
(k 9 30 0x15720651c949410a49032ae2047b12911d2f4819572b40d35c4a4a0a23d3302d58f4f42b5410ad4a41a64ccb79452ee56a0a5fcb188f4841a2948b7a3a5d856a628d89989ea523848693259c3853b0a52ae8582b51b11b4cd132b232e24289890a7627a998a2aae1574ccaea2a4c4818628c78932de1e4b19334f4a694b2268d85489f0a92b445a0a6588692133425212c991454842ad052a626c51547099294ab83fb123152b04883f90e1269985d2a486881136384858770d228e24c2e454a0a42c4094d1a25e8458b9294174ab10532c5d85485497a1e45d854a162ad5914b1294149d10b10b4a47096a15255d313542942ed2b20a244545151261225051b069a565249e8e11330c563d214744854d12b18a5049e8a117a534478e156423a99a8e312485312267485e8999051d25bc4e8e127e20ca8848a164c4cb0e92bca690d13b4a42bd131212ee8186593223c669b62065a9472664fc8982e90232ce117254416a9093e3543549e97a574988528f224274898929594b685bd0b4542d490a562262b25049894b2264185aaa22f48a9b21161aa244bd26c454c50439c24ec2d51334407b3854d36c384b892b0e22b28e88eaa218a40d1511d36c5649b1032f4af062a562a2484b794d4ccad9133062b4b193d28e1fc2a8631c24c5050c51b62ec474bb90b10b58c74a564c4a38ad33511)
(br 67
(k 9 35 0x2429e95e3645a971122514ae84a5714fc888d528e206cf87f25a0a2b562d4cda3616a47419d1b166122578b2a2236ca988a9d251d771531fcb1a561a64fc7087f1d235496a9a15329240d3d1ec172818e919a9c881996177444a68e927e4853b0a91a236d1311d2568585051b48c4442825d4a591323a339110672465152913f4f49c95369c90848c70a7e15d48ca28db252315632ea4f4455832964742bd3b2724b4cb0e311158d2b095a9651ca69212266989490b5ec088a563a4a6973242bba7e2223a465a462068993d13f4e43d8d32a6c9ace4fc6598d2b25d4a89652ba524a29475dc3388b23a5ccc192d11b52c64cd32b627e9d89b0e92eca689fa164e48999f0fe006bd9635fc16a2a4698d52b2345291b64e49182f433a3634c9db3e69c8990b242478604454548d90ad3353f48cae890a7a15e9697b165222574a491d2b25dcbda5632e9d9390cb2424ac88b262e66258311b35413b2cd8352c41854891a565ec9e9392761ec4788d93642ce30384ad504888db07f4fc3d93d1aa4e44853b1965dd0355c54c4749c9712ca36424d0346ca48d308ea3627c4093227454ce31815844449d9aa27aa288e86aa065fc4f9592a2574a297b2c63454713d2ec444598d324219cb397b15e27ce909e8e32ee3645e8d346ca39512ca4542d8d5176478db11b32c27a8da7e27e85885a260d92ec5951b15e4544fd112ea474c696328e9189f8a596a364a38bb29a5ecac85ea2642c6a85d93928e2751113f59c4fc5e8c510647469a4227c2ec899a21b24f4af1114ec444db4a41b256cbfa7e544c18d51712bc3553b1034e4bd90b55c58c819111b627ca589c9294fc578731521528e87b2fe55c9d8c54b587)
(br 59
(k 9 24 0x2b4454828bd444868d510546c4e5410a14b44cccd066a72c3882a62199474a49812ba23c888bd2f64c496a7a1232a4e927620a4449d899b165ed2b13936c4444789094516f5049e93146c23c88a16090a0a8d8b7a223a54d12b12b2223394d25a544479aa216c1822299ae242c7b0af1a6434a593f2563553b1b61d22ba8894d22a3546d98764c23c569922164b45d88da6265864ce929a2068d8d118f4f4a48a4a4261c19d0b0d51963453b1591263d8c907b36c17a908d129236c9d90b4443350d47440c9d905256a3aee28232c99869a5a28229a574cb2764cc266534829965056f27a2c64452d27427499a8e16a1b23392d2664ec3f0db242a2839aea0e94cd1d14525a4445a97527640c57a560bb3a4b289193f19cb894528e5d48890b20a25a4452b12b52c6993b354196474d54e4a98578a8a6658c584d328a42c9c91d1aa22c7b048d133550d59c7494d4fca082a54548486891a5a4c46a91d2721aa5c4858cd27262cb9ab24f434495891a428d9770c52a24353b12360c294db090b06a584acb8a164ec62d4d2725448e90d0b7a3a4451b4cc58c999730f65dcc190b1893346d939115544292999211b6216669312a24e4731b22162bc6496f196354bd062a46cba0a2462a4b193d16342cbb8b530615e19a3f8e90b62743355121a9984fccd5749c8668ad4ec419c225652d7b0a4952504a69112724ac998911973146c94b0d54ec9e891aa20c54eccd16d36cbb97b40d57)
(k 9 30 0x2842f4af0c92744683d8b52445eca88b624c4f88f0cb22c2724447926489836c36d1d2620e29094d2f61b64749d88b4ad57041aaec3859902434cd12312342ca693d226414949330e627caf88d364548294b315623c4987b196166579531b6256908bd0af61c4f8a93a4172749a61a6568222a896d29a3849daae22c6587311e54caf89313e234549930571ec4f4ad1a62bd0305a89b1c2315112de58c4ad4b111474a688b13b32c4f88d22642c306ab9233a4548ad1a6cb85783a4af0cccf9532be2be819bb2ba4e41723f8c50f238c5e8e92a4a59131232d4256ab99a11e6981982c6818fea3b2e192474731470fec392946c24220a8e93122aab92b07346c2d89330e40c5789f1522b4b38d35dc48c708a9a26564b389f19a5d8b92a49892924617c4182b14a2ac9d84311e1524892b29a2525a89d25a3a45245650325a59cbb08f2f63a48d97a15c9f88b22252c398cb3541a28e89d99311e32c8890d40c21ab3911206898474d142c4754913b1a744d3f2622062ed2b0b683fa261aa8883d1321cc535bb07f2b5670cb40c5657511623d2316112d44cbf94929a4ecba83da9658c6990323a4c58701c42a56735488a66206959872161566c93f1475350508e8369525149693927644c2ec9311ab38ab0f65ec399310b32762764993f4cc4797f14564c4acaf06cacec389daba256699d20a8ab20c54450521a6344451d28eb388e9d22524ad3b0e11673a4698cb4b49888f05da66bf94d5dc4cc4fce325223c989134f422c4ac6988b1b22064795d4147491321a8d82bce927a60c9c87323a1669d94b048a924c4649512723449e91d256998564d13642a4365332f43a4959164342668e92340c4cc9597b27a5dc8588f1925045ed3129a3648893941448c958930fe3a51b55c67))))))
(br 163
(br 141
(k 9 36 0x5da7aae9424fcad87d15227a3fb0238c618e138e24c8aa52364a285e96a17ad59391d2256b29332ae2a291891a92246c1891aea0c931ca68771b25444b8d327a6685252340c284334639326ac31c9997928a4e4e90c32a657d5708719c4f48b332256a087483c98e2e45d9a516a18e669a1282a48a48ad332314618972ea709510514d31c633461a56a5859499282544618ad1c4272b69a52fa5a4c495f1d21226394b0e2504a88f6142116264a91ad52452864b02142638d3939504524e11765444f463949334bf8a0aee48d0315727a54cb19ab3321a654c99969272545652f25ba3a2b65245c470a4a38cba92918e6a89e92b31223c6a8b713d16a4545e98954ca895d2e24fc998d92924a4d10c08ae97a3848aa525143b933272354b29031a28983362d52b29a44c59458cb51c29e8898fa2726a94140c9489594b2f42068e9a2296b48959b20b6a7a9c8d12524ac288cd2e221c4d96927e57cc72660cd31ce908748d1100c24d8932de19c489112ecbd16e1fcbc94d1a21226a8e30d12ac528a70d12e47089ca061723d86a8a713d2dcd302e48740c689632de17a899250bd4cc369572b434c710b723a648c5095a06668918c50da5249d0478e92ecab85d8874ac354d107f1c4718818f624a568b693924a55cab17a2da368cd1453245b8749333145b44e47f16e314a08d14f4136a493d34c1ac5c8bb2c62c6998a49a631464922548818688548a10ce444030d64ac4f4b496129a5048895a14968cd514eb68310e94e42852506b1aa292b1abe1492ec7189b2565c85956d44c206438cda222f46c83129a6981dc7195222c958d12c21f426cc514e14e6c91114129457c9d144574b296e63a0a0c4a462d48a99a4ac929751422828e87b28a5345e8d92723550d)
(br 91
(k 9 27 0x12e033883494b3a762be9987f3166d899a0a07d31ce908e93b25a8689dae25745690522224a9199a09736c749411923543f915252444828ad4c4266c5aa612331d7b12311d494285291c24148697948ca995f356544c797b102414ae8e155c495111262f49b02664d98b2ee12d2531c4e50d2ec31cae9530fe5fc5d98f30659c871250b38d52624a52531c8e87f0c75ec968bb22a24a4b55307b444314cb8e30da25ca88e131aaeac63060872ae9198e2ec8297b10d4c44c5531524588a91104b9b6869a20891c663a7a11659cae94123a5eca9845a7a1fd4b08d0fe1a4cd9651264b4c59771025449895313d45431d1120a5048e97b34c2a6282b894527a5748a9831534c4c715d2ced589d31a28a59ca99291c2544c695f1a65d8cd2d22a65a8285252522d4a99152a25a4a29711aa5049887b1fc48c625292d2514a086736c2e6699ab4ec2ec5e94114231d33069a523849193b1232766d96767c2764a4b396931c7095313b354a0a1a097434930b51a63343fa96898e781d8e325c3122d98e28a3184bb5614c31d7b12922214c318e11b620cbd96a5bc1c44384b20a444bd94138e10eb886aaee4c4d312554c558698fe2a62f834d7b2ae2043190d38638ccd8db0a61a60788331a514559ab0465bc6395362c54cbb11d22252c9b0638c9116b78cd0fe6cc438b988721a2ac5a87f16f62d7b1529185d90d03c87f0ccc717a52c548a889b1d2258db17b5dc13a3f9721761c27495f1b66cc670c525c63cd34cd2b)
(br 171
(k 8 29 0x2626693331656cba95910e11e4697710638c5a8c52a69293d25615f584c492d1250c0a4a638792f6534b69492b6625231532b49e93219a494c30b519a4ece12821972562728698e36c6894d47416d31d331ec2569993b2e2a586d8cd27a4ac98a060434e112645498a76cb96d2a240cc492e15928ab09812b64944e9311a217a2464c4459522c24e8ad2de38c49889172315051232d4a8941276434709aa0cd264d91710c723a4ad5f12b24ad686a9022e2c484f5033845c4d90c7206ae88191d262a582ace1344384970794cc18e344b0abe62c718932964ccbb8c30ee29c4b8d91c2b688283f99a30c6284cd5f2ac344d905d4f4c494b1235ec2e48b1c24d823a95a06a884d8d52f51106aa662fa5e436d711334ac4cd050d25dca0891b122229e91d18656c48d492ba2c2a98525232f256c88af6030a92444a997135233523262b698e52c494972a2384e9)
(br 191
(k 9 33 0x698b998e40c96881a621c6a5a762eca09052f654cc589b11113a888d52722a46da924eca595309b59c26cc511238c569612fa534af9452a238417a888b28c719a3646998b1b366ca596f2e65dd050db57d250a4a2aa0868a5a1b68e90d4cc4c42f5531b21e4bd96d1065744fce313b4349694d2b29488e8e92522de638e130c30ea494b21c30c52c63a5a2eca994120a5ec8eab6069a225ecb7953206222bb8a9176828495332ea38c699030ab5dcb384b91620cd5082a223585685612e1c49907924a34d4b1110d352cc306198e029a2252ca2af6698a59c654c870d326619c43888986274e905e9d26d8b99034ec0e2b2847112234548db2a62228e8e93352b1391394cc4fd5d3124ecaf8b51c21c25484fd3b2666d96d1330bd4fd3113320a6885bd3b51431d5315d15d414d921a17a4454106aa0a8a8312534a131c868bd2661eca098f1aa18e9d8a9a9624a6ca521aa2625446aa224ec66cd331230ca98db40d13)
(br 71
(k 9 29 0xa8ae650a2629a8288297a113415751232725d45a90d282a48548c340c4a53b05aa267086b0991aa5348719f2d25ecb6a963644c52d086a72414cd10d36c4e53d13327e6a4a88afa762f4a094b2ba4b4528d919a1424b8e127a74826244c9b31ca888b27638448c8725a25c53a2257d0526c68a222d4498c31c65742d94b2a62669493d2b6186c499712e22c4c49288b5444c5031052524f44595b1a2504cb9032245b52d094a66bd8355294341869f9c225225231d251aa2daa98949b62669d8ada2226657c6da0622270a2633e1fc58482981292504748748d25ec494bd1051d26a854a766386aa060e931c989491a224c6d8ab17a22ca88e1534494a48e11168889990512231c3f88d19a033414668bd0064d8749865d84386198e5a892a1a13f19c2da749392226393b44c52424c7f2062065690d12d4948993b0bb2f440d4511d2373c302948d92be3a4a097b2924b43541528995b2ba3448694217d2ec26ce95245245496f26218d2d0c719f525250c71c436c5c8a0976434cb8ad2de3f89286aa62344ad961226c48548d52821aaa48639324585d90d1b63245a8d13842b4564d540d230d10cd1d225c9b21a12ca094b22658482a6618e12926c4995d20667cc58a757c5bd6d2b6246438bd13e1c26193d13f44d1169c574548ae97a0da36cb98d91762d46a8994a49985ea0a69c4452d10554c7097b16140cd3)
(k 9 32 0x444bd94b1a24346d945292624a09312be26ca88e120a4749688e95220a18eaf85e9b65b44d97b2a216a7084b8f29983144698e9d84cc8898e91892951364266889512ba52c868db33418e575a729629c4d8cd12e4ec8b08d20a2a42f9762260ab4448288b246222c489317a5b4264d9061234709511492a49697319c668bb0c09112e6338d127a5d429953256334ad276e7892831c8e89325a5043d89692b6244ad650ab4444f8af98633833a2652c44c9716d0bb48cd969ca888899a23a9d9d218e4b4c495123a22c2de6388b2ba25ca58b52a22ec69d3325a16a7084b95d17a888ce4ed4d05a9451b25b474a9660cc797925a58c2ce92a6610ebd93130e56c495492a66982ecad8cd2e25ccb79451c644469ace4ec3a44447b5249e94b091a926d888aba292a985647b434222639452e64ec6698f1561fcae9531764351312d2924453f04cb4e2a4a58d317645a720458e10e12ec4a4c31c6339ab31e5943891118a27e3f8b569c4b94b07934cbb89b0958ad14e31c6289b0ad34c7196169c0be26da7176534a898f14a3c83da964353327629635e256af94927e3387f39e56c870bb27e31cd598f2ba54c869232e64ec5ea266a848c1ecc3017a4634c7087708e29c8706a8ce2993369c86931031d2b69ca69314f45446b19a222898d39b62262225349c93107748c34d1333e4cda714e2662f97741503))))))
(br 99
(br 133
(k 7 29 0xd1a9248c2448f13e604b28714145c8d11423645293b31226496830d2b21ca08478ad17a5f4c5896a9a8986b19a4f4948db1920c92bab28c50ad454535590a692d18a3251322a36c538ce5e4122348c92ee57ca6a7a2662acd10996cc2ba898bb27648c8a8b523c55cae979322b8827c5c8512ba2cc9d96f0d68aa922924acd505a8a55649e8ab4a448d874442b4ab9412e25b49590528a324a4a4219a44c2d4db242414a99452929895b)
(br 98
(k 7 21 0x2826d94125a4343c94534e6d4439130aa5752314119c36d2927a48425c6dab20ae246b293916327ca084fa5a3549086b2268883886a922828888898ce222488b2a4619748c3f1231062a4a0855a0a54c908a615e5e8388a717419c88891b264f855d234e4e90e922238d1b)
(k 9 27 0x2e618478c30ee414749bb17691891aa625635861ace27ca0841a661a705c8715713d20c7308e0ee4ccb18c3282334359292ac1c68d9532f655c1aa494b3abe2bc2ca8294d282344da91b4e4524b6ab21d2668a49b238c908b3a52292bc90d48c2cc579294cc15e918ad27224a8299b1cc8d09912323d13159226bf84ad2913d46d771592561ac669214ec0fe0feab85391eaf9132fe6d8898968d521a2e691987113454c58b89331b62f6b190d2de4f49ca924849482be88a66988b99a3494132285236248f09297671ca489189630c4e57346c57c46c2f47491e4449ca464b4cdb2e1aa264a71110c346d2b256af895a92624a692d12d3549892127a38c20d531934cc48d1b31e22264848cb88c3336af91e15f444c598f2a6534869491c623c6a97927a495391792ca4ccdb1332b44cd4155c4ac8693d59c1f82929198f3a48a8969aa2b49e86aa521aa9588a9b6564524ab9134e42b4c95b45b490859513292455112ce38cb792b2524957f26c2269289cabe4cc2f4e915f2ae4c4b8949354354529131923c8625232bec797711354cbf91b12348446d3d0a533446c6b04ca52564e309195a324b19792ca15e899532b64349e86b2665fc719315ec4f4749561aa3a4bf9572a65dcafa8217a3a42aec495f11e4c85ea825ec9e97f2666d8a48a28748e28a981102266a08d10d54c466850a4a1d22ec508c21a21c8c492527255c335150722cc6889ca624786a8bd2565046885995eb78e311356c28a91b6a24a30274a7a1d246c9295a4844c42b52527a38c598ab0b65fc7498922611c504af14a4e82b47194236c398b31aa4846897b12b5b4a08af1564c5294140b611e2247326644c959b656c598c48d22ac4a4d54eca9)))
(br 83
(k 8 23 0x9c90d10d32c908731d215e9490312e4144a51b2c627c2a84695a18c2f41ccc91394a456894a424f44e48d0b29451943c95910e3249e9c22467489092946c32cb5059c932b5052a423632c690b610c9c85489f27a458998e140c46c8712e15421c8d2a215c6191e1962b422c9f1720ac7488d98618c4ca2221a2b42951b1b61227085693a5144b91115622c9b08f15a5146d8870cb16648ca91455846492b42c16682882a6252c4152525a32c8d89d2a23846193b08b20a43843a52444869aa0db21a5788892340c48d1b12e414111265574e48589c9d211e4599a13e26c8892908d2b4d9)
(br 75
(k 8 23 0x59c2b64c44f4e942c948909314446a82965650b3655d074a1682870a1a292414a28d521aa6ac640c2b222ab3ac6898b1847a762c6a988315a5452511312565d1b1252225b4668e128a6cca091b21a1364453124216d46d2907d44c24a8884a4a92ca2e870922234668d54ec4ec948832624cc8294a1d22645a827d2520a888d5236334c51215657f13325254c930e12a22344d96d2161525048898a266444910a92f46698711155c20ce911e6d838c9d8a528a55ca4ac2334ac9111c2314a886aab646c4c53308581d1aa2bc4d9bb1c6334ad9511c24149497f4ccab93b59c2b52112153424436c44d110a63547494d20a4f90315a16aa88cd1772ed255c56326620c3890313d4446c8cd1761fc4686a84f9d26184724a5fc57892874b2e4a48590d09f2645e8a91aa6282595a0a955c3182b2364d85951b2ce10294ada2ae59c92aa2222152ab9254ec0fc3385ea6616a49973056266578e336d2b)
(br 67
(k 9 31 0x672ba5152b1b24b4355591295c48a9032a6252a08a29213a4a68b291b0775eca69531b6485571294ec5152306aae2a8a7a3a4db97f2a25ecb199b0af5645446199357c2be126c9a5663cbfae61aa9c94129a256d48889b62529d8b2a46236b0b2e14115d4a4a8a563246d92d2464e474ada252659790c92065945dd110b535440cdb103454bc94d0a94ec2ec4728a16a3669ea522ca9189093932d250748af23632c9d8ee19c5c85c91b5fc9c8d50672ed491112462b45c88d1862bc6a97f2823f8598d5122364418ad18632c4f4339762569195342c8989c90b56c15a4e45492118a8d82a503242298670b63646d8830b33244f89b04715713a3b8c51d25788d99766c8587f062a7626c6a94921646d7f08d0d91dc70959106444bd874ab64f4a88712fe42c5792d2525d85d86a97b242514e10fe66cbf93b21665b0e152081116ab9321cc5789586727419d030a2aae248751061164f83f8b32ec234c912b4843846495b27a58c5950b28a45442d2d276314cb04caae9c87483a442d114ad571233642a4af176484658e216348c9585a8bb19c6490519a4ec2567095e2ae548aba5a4e422a339512165c95a1251c231465870a5a4849586296a2a56104da4642c4990522230ca68ad55c2e4cd0e1152494af272c98338398a897915a33ac2256a29c334e44c4b4cb5fc1965d8748b89964e8711722b46495b1214f458462a4a2469c85c99313a40d2b14d24aa282bd2d5fd9900ec672225052b22656c19d250b54ec3f8cb3544945c4152d38fe5752b1262f4a689d1aa2ecb49452e64b46c95b1511c22eccb10b4ed2959c2a4468b88bb16a564898bdb36919630cd1765646a88da22345391234b44d8d90ad17644d2108d9769485c9b62be5c57715b50456d3b0ad42c20644ca993b10636c6497f61c4c97716c8f)
(br 59
(k 9 27 0x5245c5255f49e8791454ac9692119a4e88584e996b7848c8593a2bc6690364cdd95907e1961d22ba65a46544908c91654f44555f0b8a469285da0a24a32d0312b12132d4558428265a1a38c4ac968d992b28257cb2951292919aa2e2116549334ec85a564c4d186310638cb99251861662ad630b62b4649530bb1cc444419514ec4eccb10b09d1768892b4cc444af0e140ca0823c454e9312444668af69d055dc4943a42ed1315e38d2321a4f4196b192530e32491a42242478595254ec4953313311e82a9a0829929288315b4ec4893d22a564a085c5332ee4ec91a22152858b185493d3249886b186658488ad1c24145e9653a442c888bd152384569312d424291905177444af0e92b248c8a8bd2e224a828458578cd2ccb28b0ae25745ea222162cc4997717a9982d5111525dc61a061313a5451c64352b10b16a2b4818ada0a6aaae2ae49415a828bba222226ca56186d989596a0c34acbb05aa566a870aa6292a6882b0e27ad492346c57ca695331e0b51d26a9532f22928a8ab1c6152828af48c2d49696f1a240c4f8bb44438d3121a46d39)
(k 9 25 0x810490c3106284710ba8889905e22235843539222398868ab1664588289146c264c9167192264458af0d6414d909907115e1b486945236234c986b0cd22cae89d06115e74a5616c2bc73111244294558e34e49b1390d90cc3258b2ee2729d84da4216662cdb0b63a43589d23c4e4d509d95e276818d907f4ac2bc384af9631aa95a222664f44ed252d42662bd115641c239a5a222a68a8a820a94cc6ca161528680c25496558c648ad1c61e4ac99f1862bc958d921a9182464583f9962167193e55cb983f842cb52ee9989f2cc32c99a26246418899b21c281845abe19221694874a4625a89891a8213e1fc56a0a13e20c8d15f0b342cbb95216348c9492b15a1ac44c7312340c968b5384bb0a0a462729591125a5341cd290735dcab8d924c22c2fe998e30d64aca693929615a6596a0d6818e9106234858d94ec142418d90832741c4e9122264889570fe38c6583f9664ecc315b2224f87f0db3249d2565fc5457715124cb682747f534222388e624a4ace10a955c5ed390cb4ec2a43f97207646865865a526285c88993e30cac87f3a44ac9e9c62268695eb38958748c9262af92346c67)))))))))))
(br 99
(br 143
(br 133
(br 136
(k 9 28 0x61c1753d26e5049f85297a19a6488f0da27a3494918a2d44ec5252b1164dc9f88f284608b18b71924c85584aaba328569252ca3145a8a10a137a5188f182264aa8da96eab8958c9182264db15f2a6908c313b44c9896d27cb28559490ad58cb3856986078618ee22648890976326aa8b714d27e668aa99229a4c4a49c61c66d89f9552fe9595715d33e264af8810c35549d8c550401ea6862a828e84a84fa9a19aab95f2da4a4a497524a9bade25c69455c62c5b99a958c12de6743457529a16e2564b93e29a55c7315d3645bc4ac9495f57444d4718a26471afe09516a264ab1c64a4628608d2b88abada13e9281ccab29227ab1a3a1461dc5b93f2822cc538cb14a23c8e976132aa8bf89ea5628cb18870a538c594b70d95c455d8312b4ec2ec8f16f4a4c313d14632c3d89913e364718c52444fc6684fca1574c09b6ac85a84893f5544a8c51556141a2aaaea2aab689faca09f344628b914e274528b71c64acb68bd58c6494713f2ec2b25b95515917661889922614554d91b630a5e89099232d5d147262504cd0911c6324a397b0a655c66866a624dd251471a2524a09631762de9d8e347451141167185292b18b1a7667ca0856afe5c55d2aa27a59c6cb020e69b83995d256302b1aae15757468a260e6cd94711318a64caa835ace9f86159325238caa9471814ac4f09e97ad8844c613242ac2b51319223ca48bd2beb78a393f0e65d8508b70e62cc4f88f0ca294538b513d2ba4a46c84f2aa1b4d10f214e608399222924c8e35643145a84f14e184649b6338ae9232da594bd96f2a65645953f0bb5245752b1494dc60d572ea29256495a3a36cd5)
(br 146
(k 9 27 0x23a2be9095922655451a76334891632ec2ccc911348c27c484d36044755712149c2ae27cb1a9a5ec93a5a1592ce2645e91d2ea6a4892463253704fae24ec565211942ec948a2a5a2648e8c914c2ec64a621022ce0cd574b891258c91b2e4c5470908a15142652d2fe4c43258536c192354949024ec9b85119a104c88b88bb1b6294668d50a1644890b7484a393154c17ac28a29b6354aa947262a481aa448991466c42aeb3b22cb95320a4c4a492209f574a49211523543987d1b61aa4898520a2528e8c93042ac9692719a2ec55d9107f604284c0a92167564c3044a8eae8358d31864a4899b6153564549924853d15d0c2a9a5e5632ce2babf94717955410eb38ce27a51caa8da4b454cd51323028e975040a76514cf95f26e63c48d670bd4848288996751c64ae2568b88a4a9a47452851d8b2a66d8ab9494144c460a462ca968a997b4dc5fcb1a522b2414c39211212e49e88709e19439882922524618cd4ece3)
(br 166
(k 9 31 0x36c13c4743aa4e6186906193e23cd08991b63984b0db61422461b2623a36c6710524451c4588f38c30cc28e325c5bc31693971326b39230a612ea99372c62643449494130a48ca9856334ab8b38c314648c598530c15c51d0db25250458d532ba484610bf93e9896e0913046c96d262484519472f447449d67282484b19311dc55cb18b6a8e684a998726260490a7a14651c59d632ec58c5e931242112399051a614a2ecd10918a127e4f95616e59859c5e9123449d95744c41452a7a1a24f49108913e6d9962ea5b93b16a61ccc963252b396924216e969810d14c454c8f03a96e264a30614f42764f4b7414ac84bae224e6d8672be51c5d93f29236448aaa18b2c65545299324e57c9d96d30a1028e923342cb949185304949310751672ec4896f14a292ac83aa761128e84eb12226949a230a262b89b66a8b193b0a5342614d991324e4dc2ea52aba4ed6f1214a42c6b797159c4a55305b97134249cafade4c93d09baea17a16ea08cd17534460b0a2ec5bc2b0992be3384cae22d4250a51b23345d9710b52044e84e9711b24c9792529684092d2e2264a289138a224c09410cd68421d2927a19c60a3a4fc5bc5e96718619a968b78c261454c22d712ac504949452dc5e4ca94130a59ca2aba25a5da460bd4b5470d123a60c899a12da6149f8c5ae24ecba896b021d468499354ad)
(k 9 33 0xb74ad71159524329891455e4c09310b70ea688688894dc514610912b40ee2ac9129c4c43a8fe1122aa689794743458503a94266c61aca58d3d2be5bcad97933a59cba8ad0b75c49b96d14127a2a4c88a0996ae84f4b196e8284f4953240990ea226db8b3a4e5b90518a57c6d95b504a396325aaa8a09220a52ea9e89124657cb88c9344245491231b656ce197112e246a486d89633ea998b2de2466194725658c39a3a10e5553f0b70c296e5c4958a71565484f0871c622c478c936c618b38c32a623c8993d25c3993f087244a48c88c4ae2282d0abaa283065fd413265e4b193d2dcad98b18a36caf92b16a4fca495948451c6196316660c23c9913f54c9b9232e220a2dc54cbd186565452de3265942b92316e49ca387d2e25bdad0bd5242465ea5a16e30cbd85b14622c30d271711cd411494744fc8e8bd0fa4b88e9a21475649f9561a21565693d24232513304514959832be256918a98ea6146fcb3a9228ab78598a364c59ccba4e2469b8c91970c3554564d128e8e8af91d2b415921d1d604d555c5d89f))))
(br 130
(br 91
(k 8 19 0xb29450e31468a89f0af30455ca90d6534ac8971332ec4cd1b11b4a4c929a22aaa868a6e0ea608918fe1d2a289197631458ca1071a6e53d7109f5045057f13b26e5148a93d2223044f54151d5d23a23a3069b8aaa2a2aa4a8e307f4f4ab89ea9a49c4a42ed335044a545068972608b30afa7a24e9b94130c4444a8c5152494508c49a23048a8bd0ad3a438cd315f5153b59c4e94748c5bd3b5745289f22aa28519aa1ac618bb0e9504444b314734c5045bd3b38c66d1b13b2de51d2911b2ae4ed3d0bb4cd2b0611332345183d8ea5145985d88e192718c333e4dc30c9293e133304c50ad32c46d29484184474a3aae0ea27d5d0e34ec554a3a4e182c288e8a117238ccda6648422a74ae20fe55c6a92515d4f4a913b5fc5ec3aae628a4eccd94726649c21d413262224f83e9aa1466184a9a695855d2b334db)
(br 105
(k 7 20 0xc31a22cc518bd0c32e43e89509f2a44445488b12a28c5c9820e24891d0c314a5686a8d932c474618ad0ad27c3f94749413e2b4c30a72643f9d21aa1fc810bd1aa2e4748a90d62224aca388129c254912426d836ca515a2e49e8b353415c4f8ad38c4ad1b)
(br 147
(k 8 21 0x559565593e624bc8a519234492a063324a44f98613e505371411a253c6ab221569889294d15a3a4c99731969d89895713b4952110327627ab191d26213e9084f8d52b42ad7b1d2c1830c9eb064949d97531e3a45d91b2f653c4088b196b382acad14f3245d97b1d23446a92b4cc3a53f081b7a27c6188715a4fc4789294622cc297b2ce32d1309d1d2314304a791d192ab8749334ac1fcc31551ec226628ab3543a4a709e8ee6152511d2de4c4aa8748269429e9964a4db0ab186474958c92f646cb3)
(br 98
(k 8 21 0x14a488488f614a1c6a99322ccb285ea4613e94a2228255ca90d932c3c8659111c42f4b909f48432ca10a91322f41dcd513e17a6c8b914248465a4a2462f42f5110b9264389d209a27c958693041c63da3628e222a49292362a4ae8cb1aa2526097507d49454d412e22265ec999370f661c8196319648c50888a924949f02147436422ce92465d89e94124a528bf97b2463546591d24a55c3dade2a6495212ac4848893d1713a4182a3a4a2ac65892a3a0ca2ad7f17f27c69c558a353c51ca084fa42ba84c87528e5c48e8a114a718ab83b8b90a6889211571fcbf87488e0a61fc51982292718a74acdb)
(k 9 31 0x11e6488184cab2575252923449591d0f6b789530c604a70ad1ac33828afe20488892ace1862b86190e15a74823c5398653cd50ad14e5d86196f37659cae8730aa29c5294f2560ce5d83b27c494cd14212358c184af22c48cab8439aaa38cb09d19a2845c888a9e21c27d251d229c3047498613e6586593d40c9484794a51c6a9b61a72951b0508fe07e6a98f11e16c438aa95e2fec18cd08f2e4458b30650a73547b0d52b4514988872c6474569551aa17c525113262cc3d87916323c94a462ae29c63c7f0d52b41fd2b11121cc30b91d21b66089923a2b82f8a727c2c66087732623c518c314e2b46b095a223a4d90a711e27c608ad2f423c568d52ec27c508cd38c15a23ca51b228c2eca10ad3444c86a9821461ece916f33624257468b2e4f43a52b14d2b42641c9aa2b2b38a294a618305551154ac3589d07b29c5353d11e206a3857a9e2941fc9f36d5f0508508ce558c30d12951b23440c2ae32cb68f62bc468e92ea295230d644c4b821cd51924f83d8e665cbd8a31252cc27cbb09f2f4324a109d08ea4a23a2eca112a7487b30613a60850aea2cc688929aa2ae658a3a362ca27448ca12ea2943d8b31a232da912b0a120628d471662bd972ac2b44ac9f1664843b89127a284c494e1966681823d89f2429292b1d24fc559974ec4ac13e3e88f274aa8b8992484ba9a123a2449e8479422542544e8cd8be4ecb398229c29e4f99627a9488996719a5ed1511327e5cc608672561944f9295b4518658a7354db1250b35ec569830d2504b693b38ca9)))))
(br 136
(br 105
(k 8 23 0x574b78af2f64e420c3f9861743596512157c3286c9d21865a83aa2a2e64aca715f0ea2bc8a8531c62449d8a730e9e91309115e29c5189c98218229d5d09f4540a219d2b2e4db0af8fe36c61865b1216ebd899b662ca36d9f23a186574a984f0ba3a451ac644c36c538a54ec4ece31b2c194a2e46089115a2d42e9ab13e69c9d8d914e5fccf8619462b2c389c8ce44c3a51b51c28c4c98a056ac64dc5c89f3645a8c51b6474a68b72f418a454529463a48984895a1e4d5)
(br 91
(br 189
(k 8 22 0x2ba2baac8674f4b88af95728eb189f13d4dcb488a96550414aaea622a653c8e86b2e24dc68ade2ba1d258c4c8cb28e9e99b26e6688eb8e69d5317a6cc3596524a322c597326e504519134cc306ae8b51323148aa7222a62c5e99d3664dcab9632262cc94933182b38ae8a9ade59cb9057ccd2e260c7f1c62a63089d2bd3d2ca5c4629152e674421cd517a70cda89ea525bcb395515f69ccd9931c62cd2b1991c61a74e52b2be354b794714128ec589c9634dc564aab3e282a98b39594a4474e913926e8987195e1554e53116749458ca0a669185785a9422ac519412e23144c96913a494a989ca2a2524f8a7a3a2e69989c8c2334db)
(k 9 38 0x3045089289188d955184b38fe2e44f8b9a720c2908aa95d564614a357c18aac99a10e154d59b315e5646b139139604aa852aba2428d8a31a264c510a99732aa4e4908d0aba3f8bd17314458db30ad0a66cc8e8bd1d4ac856b4e0feab937282246c593b1a2b78668958ce4840c233aba32c4f9b116a4e8509c605cb021468d89e83b8a2478d10212acac88d98aaf8b304d38c61a2a1824b848d3309f2de2f8648958a10c529a74955366348bd58c4f51b12b344cf91312321ca38a51865d811e9e95529a60cba8ab9b65c4ac9210a35048e8cb336af8d12262cc718b195f19a574c09412264a4b7ace30c3b15d2b228c4f8970f24dca08c1192344619253546841fd472e25a45753114738c9493717a29e8a8b3abe13ac98b3a761c64556f07f2dec28b99b630a5d4a093d2622e24e92529a9984cc45464ccdaaea789f115654c58ab98644c948a7ac60fea3ace1c668a462aa57c4389f09f4ecb189712351c8d98a15f574bb0c32c625c5586b1d22bc259691b64c421d5d16f4ec8e851a7a2decd8aca8e28e8d82bd5f27a99a560e325c2755d18a2d4574c314f11a3082597690b2e4ac6d8e92b2282ae8cd2ea474b29ab316ab99b32a2ac3593113a2ec4f9692fe2f49493d29e27ab9855d2357cc79212262baa98aa95334247563094ac65d4b99533524c4aa93d2565c4cda8e2c66588a9831534f458d471968d8ac91527a54ca38cb23a5553b12349589))
(k 9 28 0x54caf11e192a786d9322ec5591d1331a26a84e57b62c48dab2560f6b984ccdb5fc48c6ab0e19220cb98ad1a24dc8e8d52462aa3daae1d25d466ac613e2b8a99632ae48c8712146c355470d3b4e48c5d937256b7973306619710ae0764f97f1aa2aea38bfa522463a859d4722a54c43a3627a354670d528c5d4948d52ac3544a8e91c6334518571721ec4386729e288619572564f4a789f2f64cd591531714aca093d26615e898870a735455cab36c28c304aa8b919214e958ac9466d89f1472646a85c8732b42752907e1aa2b8459b20d62e4871152ac688bb57c8d13d0c92ac6586a9461cc4394a08f364135151021ec648db1322e45b4a71aa244354c3125304bd0ab095a7ab992504d474b19550951ecda8bb1062f44f42c9b217a4acb904397a3a49e96f0a1146274418a736c6c8bb244244aa95f09615c3d9331564a40fd3f2f658c8e93217a3649f04fa7628cab87f1564b88aa3617622c19c5190e0be5591327a2e4718cd51c10e38c898652d26a4911321229e8a113a334b28b9294c5)))
(br 142
(br 109
(k 8 23 0x812953b2dc5e9491a66044e4c51525b5410a9494604a6a521e44e44a86299664448cb72de4cc6453b292534719420a121d2b14d54c29a5b8c509d9129293912234d7108114d2447b0811522769285a8fe6243c96d12229c698c51c64ac670b72722565097232410eb88d09812845589517a314a09d207e12a20c8108928c504ab13e2a6a3848b1230c5052b04d454948488ea324324a73542762ae3aa4e1cc9c8d31573148a84489393e16e5c8419a61cc284c514d2445e85b87f2bc5545b91a268ab07f18a54850929324c1)
(k 9 28 0x19215f26660474a9a192555571a25b8324a7aae29c48851252bd85baea0b7142504c2963252b3a7215a2ec749524889714e38c818573164f4a49a13222844fa4a16e2345995e16e14e5e98216e6585b8a291517a54d670bd494ba85394632c748f6152398aa864a2a224949320892f4688a9294282818d12ce5249285b947304254e932293853ca697559ca48892a657c658c89532e29292b1d29d8224b719a1fca68d10b72ec659392923a4ab0a09924e474ada0b796e9c8b183face29cc592b27a2b2a48aca8e56cc195355c234455575b455466cacabe2dcb88e309715a688f62822aa608a22722dca30408f21425d854cb72ea2f44d15f29ce90af98228c298472d2514d889940c2b2408a717a194ad9932fe1ec489531914f4288a30a340ca48e349429259d631a24a49b94116e1a29c8b79b1342324558d128e28d3b2ae1495655b15a32e7481e4e94ad271570d1322594ba9032824ad274b4c30b72b24543399324a3a4958cb14638cd30b70a1494c5075075564272af98124649c538c5115252555410c355d6715f5c417959c81494504494c32aa5242a89729ec8853cc514657c938a6a9234d3b0a918a2dd531714ac2243f89da2a2643c86112b684c88a71a649c62840922748af8aa92b504455911c9614268792a653c454a398924e534a99a25b4345b50819120a23faf216ed08a71a63a57501b52718a518bd16634c3451516a1cc5487f12b29c55869304d5))
(br 145
(br 109
(k 9 28 0x19719755c9588709588b1fc1fc6515f29c35438aea3022848928224a4e8284449824944e8bd5348d0d3aae65c530c105a8c32924ec328bd304929c70a71f495abe5048ab522e2c28b884a94917a504b892b234e9139139316b9997276504a31962be0fe57cc12624a54f1c62ca494a28bd057d734e54d25a2f6a09bb0e33162f6bc9292aa57ca68c351c4e4b8b4a0fea989ca2a2ae2aabdb2e2ba0ea9cb0a11266850489a8e3349d1714ec5754f0a51d210e4e8c314669455a5611257c9594f29a4f85cd394ccb709fa52608ab2764a4494993244f88d2565144a4b530a5d40f65b9252942dd4f0ca0991c4608653225d51508d2244a4a11221472dce898f13aa0894946112658505653a43a4bd06529e28e4492b1226a828d2b17a539522e228e27241a82154ae953147494a783894a2a6508ab97a1871c460a5614e1825187135455c4b0c1366694a094f1aa3d85748932c4e4a08d527c5049c8c13a427c5c4a0a726944e8e9244c5)
(k 9 37 0x12913929a40c534ad2ce4ac182acabe21c6691a1821d8478cd64c2649494a13211a66a4a2522989c92520655ca3139182a084c941292514d892b17666c53846912748a28c4a9a1463d815a5627465d251d23345d8b7a624542dec48bb2ba4e54114d694132b192b4a4b70b393a58d2d05348a8a7156b698207569c719732de614988ab504a684d0f251c689792ca44cac9372baab9632564ccb711369457495abe2ca948a51292264ccc993f2065b54502dc711720e2b695f34a29c30cc14543c8c499a28428cd12f24c4ce95d3424a427e4c8b7095674276a0aaa2aa988719a2b28aa8a315a4fc66a9a16e34451879122282669a52dac28b78bb44c5649590314ea285694a9c88992b0b72be9c99528e6749f8d1155304a989f0a15e444d710a0a2a4cc9f8ab1425c4689952ba5e5591554c416e5655d15e44c519555945552913922ab684c94a16e4e5455ec2dc89959146614488b89522a6298609424c42dccd0cd38d25324262bd895abe60cb688916d5d46c8e92f4658c509c98a23c5b83156d14f2dd410c14a43044eb121523149102f9670e69c84b0ad27d7b05e49b9632929c98329e60abe12918251b4211a4084085ba72c08448cb96e2b25da9a16e3c80fac18914e4ce9951790b52dd4d0914b42dd453124544e9a24c460c33e55c2dd7b3154132a6b4a69792ca186269153126842248f09129c98879302ba827c4898a274a695f3124a49891517638844839982314af8a9362182c885b8ba2b250499095604989291563f84c8b9982314309853222b4a49890fe2449887149451c1a4b727e59cc28570c127c6245cd3f50417a5baf61412dc81044a82c085b95a16e2dacb9861525b5311570da68a2615a15a265811475042dd390bb4ac62832225ac651c9c94d102684913a4d5))
(k 9 34 0x2b234ec893332623ca7a725a4bc89ca9215f4e57f26251c908c916f16e204b99475344e498aaa28e9e823c671862dc648612564549c9a52664f4afa8a0c39734e56f27a69451947192e185bd4d1ac4e5890991925389393a14d2e65a43998f5bc4889f30e2de548c911a314999c618938c93a7e13e5749f9a515257ccf92b1922fe5359354c3543553338659c6297329a6dcd599f17a3249e94709f34e57cb3b0e18a9f9271532dc49ce31469286a86a98a242a093d28e282409891132746246b09f13a51cd398930e4e54d0d528c274a70a32f4e90b72aa22662893a7220c534a327a65857c750ab28cc789f15f294a38aaab2182a29850a52a457d2b27e14a51d7b16744c5bd5303d96e16e5084f9524c5251450555356d09ea4a9d8504575390d15343452d15d2aca31391a2ac843b22112928b98c31c446d8509c8d128d7b1591e457d2b0c34fc57cacaa613757451c5bace5ec46d530449065d8a3a4a28e59cc544c2e68994d4c430458cc396f0f221c9fa722b4958d124e3249898912b29c4ea766a85b96d33a4ec3a92716f2da2a555484c292b2f2284b698129a9c87b132089304b696925a518532422049889ca7a09ca4eb3a2614644c9d8531024c43d9962764acbd9313544ad710574bd95f22539276204989975fc1d54f27e30e6ecd899d35667ccd9a52f62725ed5f27e34a5ed9315f5fccbae62aaa98899552745cc9597f2a664c9d93f24e5c4658a362412d5ed392ba2728993b262554a992b51c54cc90c529c09f4e45499b53c6193b1394fc3d8c3a5654ce315f15315327d453022a6a38b49452726945389d1026245ba761862f53f09fb3228a279c630216e71a62929b694957))))))
(br 147
(br 130
(br 87
(k 8 24 0x27c628a136c258a11560f46d12a1b64fc94b3660c4ac8193f4ec4a5230959231b43e8b92064fd3907b29c0a129c5ba7a6189189493a548564c31b64884a4b70ba568608a910e48c9989f1562dca08a14741325494a25206d3046b5610ae5394d0a7284c91291413146097a0c136cb093728244c9f8a119b30c479290b746c5586099227e988bd4542dcd109d1924ac6189f23a32ccc8a0aea29c609a52c24fd210a313d24a9591b2aa324908cb1593a4d9)
(br 79
(k 8 26 0x28e2453917a1d44d9331612629289d88f26613631923284216608952dc2dc530b71fca78209852746889da9a10b4ec274252664c44ed291421fc549392b42ea5e9aa2ca494bb0a71823449da2a6da72508950a11f43c95524a5343893109d4842a85f0c114c284811461565688590e2ec18c5096e282548b09a21a2529961224c45e8a129a504e90c113a1ecc88918d33aa5756129e6143e8509325045e8619d21a22f464a2a294344cb3644e44e56130a2fe1953b2824c49b857cd923c194cb052a72a781566294d3046c8bb11e2f46aa660c35fd2b099a9a2569c9312821ac618919b20ca9d8b08959764ec6c91d51ca3074965272b089b2565eca71332b503)
(k 9 24 0x1b209f9b2558b9304ba8db13f4e44e8bb15a494748d513d1564ac568c955c81a464c4a09212565fcbb8af87b51c9f8c12162de42c909572be21c5c87d1766c86aa4a3a40975548992140ca094d33a4549f9b62f82ec4e5231b62f8ad11b53c8e90b2944cc5bc2ad232bea795b14e274bb9152162065d8ad32c3144fd612424cc359152562265d8c126242c5397a0d11424a84e92b123266ab82b996a784a83e1361f86b2162b45d8bd2dc1dc6c97317f2f4c303d8a3206af82f94a3a44394d1334e44b8bd16630c5585186b15630c3dafe2522848e92129a304ada460f630c59ade10e5b8e49962b53b1231b209b575150b78ee32c2ae3aa2a1866c8861222dc6b0a393a569390649862cc6c9470c30caae94e2ba1a4438cb17a28cbb13d22a2b46cb0a1763642ecc33442468a93d62c196284a69252723aaea27e644585650bd29a6a853aea226ab8b714d48c3545d0bb32d0b2660ea1926c92913b2942663b95a62c1d57514e2ec2ecbd19690857cc898f3644e8908ba32ca78ad14e2caa392313d4e4c5899aea1b46aa06478a392329aae94f2626149b8b1a7e3a4a11651552b69193f25218d3923a30c568618ab942b389f8b728eb982fabf94f55d330c90ad2845350b4845cc594b72ec3d8218509b648c21d3926212e6088e8a614e9086d9562ce6883447557416e9991327a5d99615d32c2dd0b1aa2946493f30630cb30aa9822ae5b88595a4fcbf86da72624b08ab9d221c8d8c328216d2b15f113494db8c512b2645c8871d22ec264a50d146c4ad850fa32cd90b91560c536d3909d2b44f52516632c6a86a8cb2ec144c30ac9b253c8f40c7f)))
(br 133
(k 9 29 0x4ec564969151d4d51495041ecab14a0d551cbd1552dc2ae3a9b62aeb392104793b1325e5571962f4ad090afec4851cd50cb4f55f1575943543fa56165242479671412424f4ad8c10f65fc7f17a364989924a45d8508ab9962aa4f4b74749f89f11d0ad23cb38db19aa09a70bd4fc9085ea9255c9693d01d54127a949372922447f2b227aaf93b0b196ece8ae93f2ac4844ccdb474cb0cd16634d5b0a492322a5dc9e9572ce6bcc785f1765544c8db32caf94651c58d2b08f2566185e92d276244bb9572b651c28e47a9257cb184fa3a1b65749891313458d3d25625a688968aeafe2b4b1a7e17a9089e98a0a34549e84faca9498211e4846099225227e55494ab21226d9471474c45251519209e958a4a3a14923ca3355610ac92a0cb474b52ba59432d2311323a6a86aaaa15935490976242176bfb5e1755249e91313d345470af97a354a50bd197226609b62c6584ae8d52ca51c584db2765b8c5975262484ad0b296127ca399b06317a3454915d23cac84f9595ec274898d9166aa85a8aa96e4ecaba422ca2dcbb1210c15251d0aa996668508b7182364990afa422424dd750814cc5a85d0d93344ed1d2f6264a395ab783042f4cb0d644c6c8c31461611a4609292b24844d8d113b56c44cdb292bf93e4f40cb2dd4127a3f82dcd117a5d85b96f18613cb18d925a2f5af0608fe6aace16348c5089b1c65e4d997d2c251c5a8b18b35fc525591a2226478cd0c34845653d065ac6528bfa6e1a2aa8899551563549d9b328e3349e95a9fa9a1495341fc5d48f322624658a6ac6488b724205d57ca39921551d56530a15d23ca49760915246499730a6a89095a1868e82b4618fe1425b8c10ab28c2d93b25a3545ea561372663f96f59c1422dc7f1966d85653b2564b4a494d23a19251cbd14a0c35643d0bd4cc658519b61b65b87f0278c6274ab03193236c4e921196474531472ce4cd1327d25)
(br 71
(k 8 31 0x21a6c92d51c438af0964ec21d5f27a1aa9f86a9a2644555211211fc2b4948c928d150bd2249c84f12929c5d9331c61fc2585796e1922dc5d0b0aba3c8274c914a2f46a92a1aa4559115d61412a719134fc4345d8c31c6988528a69921929899a1862b24a89d2623348aa92266454e90ada524b4a493932e1865d8e321c324a490d22a4a4d10c90c938cb18649422eca48bd1963a52148c132132304484c92624e4318a525a718a397a14a948d50a5129355131214cc4a4aa91b19652460a2a2661328a9d29193d1a44844ec4489115a46ca188728e4b46589f1322f4325291294e4c28a3a92454274d548c6c86b1d24f47b08a8d24fc94889aca5ec30d2d1962f44f85ed232aa1843f89d19aa38919763a4c28a38bd3224ec719211d2a486b1294cc6c95f27aa082ecd510e2f503)
(br 142
(k 9 33 0x5e8a309497a6286da5a524ab841a0628e9183c92a18ab285e93210e10618cdb2ac4a55b1a228e1d22b66aa2a294314a1a060f6538509155d4bc83d8a34341a4adace08930cc1074a922928a90d2ceb785d9562be22a619a2155454b70a30bd4545daca12a5048a83c96e5e4c896510234450a66167564518c14a4254584c52aa5d4a4a42304628651229d8b50a630c4d8b924a3543d8a329e4cc524269414b4112949420d24381e94e2544849488732c2829d9290d252851956182484bc8cb1462ac43a06196a687936c9f0b2a529e8a48628cb1065049e8ab29a18c20cb2a5218f32d3304d16e69ca088929a53c55aae2f6524b7a2a6d8a4abe1aa2dc5b1a229414a2dc8a9b63b8b30af94e6186da062923a4659763f818a28eaa8c3172609c316e254509970f216ed38b7b2a1429483f14e6d8772ee4945693b132294e307717628455d151a24a46d93b1034841fce332436c1b65652b2928a89e9422643c829d894a42c25394a2b2da88a992192568a188927c4a4ab050a2a5b8a1a461151ac53a662924f51b06194e1864cc918512362b4890ca3249289113221c3c8e912a294bd05e912a0850ca70a730474895192908bf83a9b663c9493b10e5dc484509431062524d83a97210e4c8ad2dc21ca308753c2b52514346ce30b094a6289185b9c646c288ab1465dc65933344af)
(br 145
(k 9 28 0xaf254908cd5bc9f90323613b2bc9495d2ea63c819494e4748a30af10644c9d1552442bd5f0a32ec28c568b72363a515121272304718a31d22ed5b0e32de2782bd4123656cbc95d34a654b295f143564d49290f6294519b229a27eb789f51c2de4f97a18a149534ae91b12d44c5955714d4cc28ca71415d4292999d2aa8a7a2a0bb59cad27eb09650f646ca195533e4ccba8c109f504989152521764a4790c555c4a47f14e13e4e8b09d21a2b791327ea389d88999628e9687914d2449888989534460d4915b18a818ad9d228e4c4b7a662be28ca74e4d514907489f4cca384d0c63445947925225a899aa21c2be6591b1862acbb1595e427d5b11b3641969495b2ca4c45092d21a2eca38d913b69c908ab5bc28e6a93b2823a49892114255cbd9332dc13944d290c50fe55c5ba8e22655865a665344395b13c4a53f0c52263a427cbb10e48427ca314e364ab91b2f56315d15945413eb08af2be4fcae9833369498913f5342aa9491529c9885052d2922f45095f0d529c9892929a4fd4708305306915c2599b0cb16c4c56302f534238658fe4f89b2061dc5084f8d529c5793a09f35451d4117a32cbc94d24428eaa96319b314a7aae1aa4b4e913b1471021968696758c1fd7b09d18ac984eaae146538e9157454524a7aea13a57a6616e1fc48883282718968b2a8657c2d4112949613147197955450ccfb06186a684a4c520c5389114351ca4853a624cd3936c4a429a568ac98244cd90be29455cb70b72ec2ecd50a329c2f2a6a3616f50cc49592b64c4d490318255c434d910d46caf1290aa98250cd92ae286bb9832b66245d9a516e908a3aea0af304868bd1422864f8bda528a8608a128e2de5da72236484485294fc27e508db17546c5b86914f1ecdb8a7a8e4e45549f8ee2722f93b38cc9)
(k 9 42 0xa50b71464f829c9f0c660c9906293e6a8770a74f4354a0a2a06929cc929a14620c9d06913c53452983266578359c61562be4f4b296e4b45081ad4130638cc484f9824f44f52d0cb20c5350d14e1729884f942065ccb66d7f057306a78e335ea184f841a9aae863d2d29e29cc48e308914e63caf8871a62645194f2bc57d334e4649b613303331e14c9f27a624554631c61ec434590cb20c15ecda861526a84f8cb31ece8509926d9731fc0a12f26948a9734b54f2aa704ad9312c23443f95f19244d4714336430429c5784f95d21a449891aa51c559b6344b98e315a15e574c90b0a1aaf8508d51e49ea7613e16a294538c532cbb973176364568af4842ceafa369481e4c92623446094324244c31450cb296127632d290fa1544b8b9314539b312a226528811224849f2625dca484a49f272524d51652aa4aca4abe2c250cc4a7a112196538fe13e50caf2ae0f62bd4d083286554a499b09f3544ed471224acab93a1aa648949554541ace31d26d8949652fa564ba86da7249474894a9a354a495723413b28e4f4db24218a5955d25a15451d430b5534c497711a2b5290c11121dc408d112244cd51c6254ad8d913c2a49d95f2e61dc2752d0fe18c5c8b31292bc529750ea2444a53d2b23349092b15a51c718bb1923a4ab9491b2a084e45b93b2f61dcdb15e4846c89115a2ec648b31a2454ba95724a4aca4956b78a393d0ee354af85b89d8529124f844a72204568d12ba35427c448d11029683a8d513c9083dae646d2919b6bc4558f0a738c46cd911b15a3545b8fe2ecc30c912922a5dccd98b25644c4e53d36c74894a8e1b6a191b4fc1b614727cd527e32c59c628db2dc36c3f04f30c30d1b0d91b61b68a95e485290874acbd))))))
(br 155
(br 133
(br 159
(k 8 18 0xa089f4cd1315d534509490c12e2414a69432aa525230aca9abf8a19054c43046c8c514a1e4c092d29a564a1a522aa5149697722a48c259962529e89688f29a50c8989f1925d8609572be1aaa48a50d66acc092d2fe254438aba7a95848d4d334a6ae259ca197f19f2ce17d2d18a2e25e8a51413244a4a9a7a27a47818513554129534731924f85fd2d32650c478cb30a44c919292aa365590613545549592e2be4f4bb8c910e2f4a485e91e266524afab232c4a4a49153542acc52ed11)
(k 9 27 0x3b85d9532841e85329a724829672622ae6a8959251aa524a68990ab51caa82599259d110689554449895d2de34c9988929a30c9513350c355450929925bc6895d2923d8ba86aaaa5142a55d08e2246694d27a34830d2b30463c5d4132ba9674cc6a9052b2222898c32ba07e5ecd9112bf899a925143b86a84f53331e5588928614c718a198330c0b54cc2d95d1c64d95b12cbd84f55f18619a99b1648c57c60d2367c284b7226ab88a8d534c0b34cc39afe2accb11109285ba56ab88a8ce2ec948d90c151cc306887e5584a9422522dd5d159524364918a131e8985ba86186af8598772be17c631672922ce648b72ba3d844cab32d6f0ab16e2564a4a18b70ce48c5da222ce415151293545ed490b757455d4512330e6590e3f92d17a0325594955d2de5044a8ba8cb17a2745da462b296851a220b8aaeacaa628e4c85c5232bea484957b2ae9e8b797b4a42b24a4a48f22f4344950c928d331230c32464cd2527a504a28659475245bd294140ad54d7f2aa564d59a32e250c9d92331619cc999b1a6196b78bb28e4cd1323c2f68a9552b231e50c699472aa604ac95f57441451c61c5ea764c4a189d28ca98508c32c248cad95f25654d590a3455251436ac5ec23d255142ba59ca989561c899594b42f457cc10232e22f52531e54d330c123a62c4d93b25621c4a90552425454c2f5674549894129227659d4714313c3c84da662aa5a55f2b225a5d8619a61875649713344d110ab0d330e574bd2aa2dcc584b24650c44ca1a66658ba9532be4b4d68adab234c51c5fd75574c185d9676fc2ecb715f414a2897534324d11924a8911722944c8a90e6167254c32f62ac5e98315a1a28a88f08f3042555d1452aa4b4298bb1562465355d1455ec50dbb0bd23d131331860eaac9292be5852b0ab15a2f457543252584d9169192928a693b30212b36525226828828c3524224689231712ac929552922dccb5bc9f))
(br 130
(br 175
(k 9 23 0x4a4ad2b6aa95d22a4743988e8d53141ed772569193d17a17a6c86a8a908193a4784b07e0a340cc512313c564438fe2844ed4917a11e6ca8e07321c6b05bc7b1b2919572661cccd91d0c92bc484a49472ba5e88da7e4f49597b29c3a6999790d6266ad93f2fe4f4c1843936a985787f0c66581acbd0c506b2f4a48af0c64d84d888aa64fca70bd15e5249d85614e478999b22723d93109b2b4a28a10ce36468a661fca695b48c64c9191614c2941d23298a518478a927414e26c6c8d15fc1c5931250e2534248a12b49d84e9033541ec7306b13a1c48f08f22c5199214e4cc529964f8631d44e91b16f29c5e92507659ca699b1493541fc5787a6a4ac94118156c2de91833a364ac5194129a4f4929b22b23249189b1c45e4908712944ec9ca526185192503f8488624f8bd3544a44e8d914260c27ca330c27cbfa8e2726686887f17a3348709f29430c3f95a10e2a4e90ac92330c888c92923a43182b18a2944b05d28e1aaad8a517a4cc9f82f93a36462a3617a354cb2ec1fc578cb09295e9982aa82574ac8aa9760d65094d06a97148c3b96351c444264951a2284a3088921314ae9821154ac4549d2ba534658a6282314bd28a12b4cc6895d55c086b7a76256444aea7a13359cae8a309f2845e8c61151ac4e92930cb7)
(br 182
(k 8 30 0xa9354aea66a9afe5149095b0f65593d0d54542663dade13e5785e8d52c25148a93213e5683b14713e7493f1930ab4545307523c27c6294628e4844852921c2c22a6889b22de8a98627e2bc5fd8f55c1b2a78a79568d94d19627e0763f83f93f29c5786a99627e5e8710ab0961dc8d8b08791ecc51bf07f27cc793615663d5708d8fe32c8715312929cb79630e256cb3986535231312ae5846c95923a22240cd52525dca69920d526c3553309117cb791d08f1fc474ad11b18c27c531922ac26ca31523142fe549d232cbb0ac953444a397f27e46c2464d8aa314519c61931969197f0a71ec8887115e1fc3645fc7f22a2bcb78cb2422ecab1211564a4718bb2a4444c91292226185da9a46d83)
(k 9 28 0x9c83f89f444e318745427cbb14767c5dd8f07f55c5e846d772bc524659932aa60c909332821cc899031812724f4156a4aea55464c6598b574484cba06a7853c8ea46ad871903266bf8c39232bc26644c9f15eb38cb94709f524a083b24a5649eac60c158458d1129232c7493d19745459caf1aa9d84752355cc519d13940c9e8818bd45427c9d10317ca484fa7613e48c9492513ac78b395e2feab82dc8d8772061a597272718a72a425615e9996e2c6319392ae1fc13e13c658d11aa5354f14e2ecc786348c89ade22a574598a12c61c61b2aa84faba22a81899ace2aa59c4589629e4395b12958d470bb64c4558310316e3f84f96eaa8a12624745e94539e6bcad94d31e28c819630962ba4394948c27ccb2ae1c62dcb795e28e1ac3f8b70a35fc48d6f15e32cab89b2ad7b1552ce58cb794d2ee52455cc54fc284454af0bd977554ab94d2c6694aca221555ed290a12ec9e90317a5246c8bbafe22a9f8a715d4ecad98633e53c09b63c5ed9f29e4f9772b225cdfb2613e1388d0c60af38c870af0fc56d3f09f30c9d8a7a8e28e1362ec7194d15a3a42ed2517b3549f06aa223d9570533523a43d8ad1c6365790c953c694a503f0f6574898630a62ecbd06c93e38c43a7e34a51c8d13960c38d3b12930cacafea98619631214cc2ed231322bc8f)))
(br 136
(br 97
(k 8 18 0xcd0a34548e9390d909f2748d0ee23a9581f8860b38e6a18612725d427ca522a7184e8919b260c9c84f9bf0be46ce326c56419c9f15e50c928a511e15a9f94e2da1c6b795908d3648d8d525a4e49fb1e5a4d90e94545189d16a48cc7975175234b191b27238d4718f16d11e4fc8d4f42de6c89db2a2f423ca98d65344384f8fe22a9497b2721b2c18525152062b23f96327246d471aa2d4d30a1a8e454bb874a9238c9e92930608d23d8f0e24fcbb08a8fe0fe4b88f2462de3084f87f4e45fc4f8a129a4a4bb13d34cb7)
(k 9 23 0x9f0a7252a9899144928898ce4f409b1542947b2542accd1334844551d1762429488ea7aaf84f8689712264d8aa5a57f27248c9e88723623d470ab1a2108438438ce23ca308714657c4fc2b4551464f92519a4f457d212a646825451a46334a98875dc19d3b0af8948d90d9455230a351c8d08d4942898512346c5587612a19a918a393f2ee57c9d97111d5045288da9a2529296159c908908afa46aa84fa26a1851c9ea9e1444b8b92de0fc3d804f3154f2ad3327650c358a70d923c48c6308714723c5da2a18a2ecbd9432ee9f8a39a626625253889a8e14c478629460e6bd8929b2226a68cb1292a65348e9471532ec3288d50c2ec4b4c50c53649096340c5bc999a64549f2f434450c629464fcb78a715324a22a969492560c69991d17a74899868a8e3a8968d125427c91aaa146565290f20bfa8eac86295618c24525252324bb15544cd513d14f1470e94cc9e95954cbb09d48c9d9b34f4a99851aa494d98d1182252b897508d13e8e93928eaf80be4eabe25c9c92d2ea2cc9ea5619ab389295e4cc5297b25660c4d97628c898ab2de48c9d8aa95e0ee4ad472522cd9712b0c62cc51d23040976a98999a259c7f1a613e0fe15954d3912e21ca10874b49d8bd2e227a6082853d25a9482747114a26c9caaa2464e4999212e45bc17ca516644c8d932628518b395e2549e8a9a9e3041fcd105517abf96f09912a1d4698d21465c84e91e27a5d82e4750fe4ac3485d99259c4e8993342543493e17b53caf89ea4a13e98869ade2625788f3a448cc187f04d4cca192909f284598bb315151430b91635bd3b12126c2864f8be60c1e4d309d0f29197b1462721acaf12518428d150af1464385bd2b0b8aaa9093912b4549694d0d292aa9a9e05554d3d38cb7))
(br 142
(k 8 30 0x32c5186b1764aca997f4b4a795f2de564538cb1152b64a8284893a43a5210a12ac29d330973149f0d20c30874549f5243b8c927a1124842ec288c91322449089094e3042dd2509528c9f0519210d62549f236628a3aea24214e1125d93e524e914915b484948c22ea9e86a8d09468a97a55c9595328259c9e9212b258cad94f55c348c90f64cc4f97f1a650c438c51761bf30c65a9216c565470bb28432d291fc0bd1acc794f2ea29ca09612d228eaf84ace918ab78749a61d29094d27c648cd2ae4f53b0b709d9422dd430b61dca697b1a6314a48a531e13c9291b18228ca79c625218a28c298c313332e8a96e2b69185b9152928d85b95914a3f88a8af8afa7a22a6998653850cb72d24b460d7b2da7181d462a5210c3f92304498a528d12ac4ec92915324af)
(br 63
(k 8 30 0x2ec7192550c9995e1dc7497d14240ca494f1aa9182bc6c8a119240cab963266a1ab22b2525bf12329418527d43504246355432a6c1850c3656f32e9187731e40d4708187748ca78a51423645791e1324a4a90ab874a36484ac88713e4a450a46302cd8abaa61aa4a4ad9033364cc508d923ca093d57c4fc928c11aabf81d8d511250cb79290954ccac8348af12a2a4a192922a53874a9a15ea08a51c615e4f93d1ec24a649492ae4fca798f2be23c1815bc5259f1294fc6a95750cc198f2be246478718d91dc12a47a0628657c8194729260c6730c3257f27abd8999132521866c8bb13e0f6a388da824f4bf956206628d30c31aa4a44a48a83b2262ac459ab2bc55d5315363c69857a664f45d94718a5b8569291024c44a9711a21222dc25a8221ccb)
(k 9 25 0x2dac7843a7a30ca18ca943182615ab1632869d85e96e152c189da2629ac08b39132de4fcaea2a13e5b96f2d258cbd96d2aa2b296ac24cc4c88989b4342f4969462666892b0a18a1ae2bface2ce344cb16121aaf857ccb53417d250874fc649aa1761d4146609aa32d390aaa86908998599410d28a8bd08d1364fca714740c27890829d43272564a6869182468472f65785785f3642be23d1529e4fcb79332da388579561b214e6088722628c5856d0c11c49c93e057ae2468469b26fc5599b2828d84786c93e5d8948afa4a504a28bb2422824a95914a5489d84e95e284949591152f4b70ba8872723349295a63cb691b18255c5b85b94d53c3b9c637e949210a138cbd91327cdd9032ae63c0cd38d430ee0ce8a95e0c150cd903994e56d5f14307e8d87b1150e246c9488717c27c22a4695e518cf98f1430bc7196f51c2348a9d22820a722490a52194ab94916f286a39030a61dc2349d08e3441dc9b23c17a5194922a514908d92362b4b784db1e4fc898e92ec504948bd95e1c6ab99719a2be5d96e618c51591460818be5184b16e30c2ba5d92aa38a3ade2064e851c4f96f17c6089d282b38a7aae56c08c3c99628e9d82f87e13e30cba9414542eca689d17a47828c9f1969484aa7e2524544a4cb18a4fcaba2611e4c49f97d252538a489fa8a53451cc32822dc5852b0e24c4e935523))))))
(br 159
(br 133
(br 136
(br 71
(k 7 22 0x610634f4604c325248c57d21113196b78e692e5244f490915166255331368a8c30c2594d295730219c648692e25744b83f94e1925e8950ca6d830d21226524948b8abe5d82445da26644949aa1422944a93327a614284db564194648acaae454d1)
(k 9 34 0xc136c5a86b05618c46853986142438a509b2b4458264c32a629932504aa95f1925c5151165345092d2ce19c539b6294ae8ad0db04c9b639a262aa4b52127c22c569672ae554d502995a14e618871840e24d8c1276264458ad3264b8538ad29a36ccd05c5572f6618ee2b244c1796713e25c6a85c8ab8c926c264a729a172668a12ba184db09f18c3549191619a3b83e0528ce14aa18a130c458609aa14e6d86482e1326286d8a634443850cdb18a294b90db0a613e618e22f8338959aa4f44c8a092127a6486316a5345681b47f21cb30619331c444cd51415344382f292314bb11504cc674ac159474f4a993b149504a6899a2611555c3596f1769689ea5206744d310ae832ac22cc45a5a4ecab8a703e0bc628990674ac3092929a1fca4afe18a2924fa421922b464cbb334ab055a624f427ca509136c29d55115344294bb32c59c315532f40fe264264a718a58c2accd30225c30a56171244b195d11512cb294d2aa16a61b2605336c2649b1d459547051324454969aa26630cb193e2664849e9771722cc5e9bb1865d8354531422e4608c30fe51caa9670ea324d1021c994543c88b17a3040b6349b658c318730d6246c38558872cc26460a261422ccd103f9563545a8c317a36c3d1150774cc5987318a30c308e20d23249e9763389e95522629ca3aa62ae2ae4b451c674f41ad5515544c2ae558752be5a8669135bc44cd52b42e22b491256234408454db2e433461932364136569920c3264a70991365e82b42f54c186569a21925d82d45d9362b4d550c35466896aca3144acab2f20e69d862c628751826ecc2a56584a1ab22ca5a8612fa07544d31133534504c912d4a4594db2922ca59c6484faa655ca395d142504568bb1662f46692d2b20e621cd54544c46d8d122aaa8aa92d4857f0bb1b6354b29850ee27aaa89e8d52b41a48995527c27cd132c3f))
(k 9 29 0xd914a595132ee63caf8552fa4a46293d5842ca27a564ab44d4d2921522f456a8622622612aa68a196a34444cad2ae65896afe4ec910ad27a4b45245e95b11a4f494aba334908ea13e2264842248b12948c6d97a478a48b89b350c514948c52cabe98f2b25d8af8992b65045a98f27625a3697f30c15d224cb27a55cb28bb0ea2346c93b0db4b5551134144842f57132448d4706d99648494a6213e2c20ad585233124ecad97a334689290db50c9893d2aa30c4690528e325150bd0d93252b0bd12b29a6d93b2b622a27d1312b29a4b46886b2b6ac85e8db504534ab0afa569e9310a193e9084a94113d17aa695a2fe4f45652b13e2acb697934a5bcb39132b64c54711512b55c55d3d2765042a52115d5fcc915909f5946c98f27632caea5205653d4ac575452465a4a694111eab891a2656cbf89f2524c5050469b25fc98855a8e32c50895947122284db2ba1549d84f92d24636c4548914e5949597a25a36c17cab1d42be2f459a5658d3d29a07536d290bd0aa3649d9922ca55c989851665c4a398b17a54c918919b244c62cb7aba2566d8c992e828ac9051921d4a4a420b2a0a234a18a90be4ec9f0ce2cc9e98ab09821222f2918b8ab23241963b836d2b36a54cbeae256c2e295a2a51c648c481fae256825c9508ea4aae15528695a6625a5c4525432aabf8aa9630c94cd8511328e254828c9304292918c8a2a3f820513292c08969592464146487f312554d10c10a492a4cc56989344438db1455c49d86112ea68b8a522263245d9292ee32c56a6205102896552477414ac9bd07968cbf8b191e50c1d4db31254c998438489b69682466da9221c828fe0629b696aaa1595254d15d22a6595b0cb4a41525f4b289728e152b385b4ad3b12b28e9884aca71562b4988bb08f2568287536a4b46294d0874a43c93b2f42b41d48f14a14717cab1672a42b4b31311362ccbb14d31e3f86d90e32513584d5))
(br 130
(br 98
(k 8 21 0x3645084443593d2ad331475dc9c855a564842ac4f85f1c62e4538b3176245230a757c304172959550c12aa9185f44451d3924238c505134acbf9292a65c4ae8971c64e4a387d494444d514e0d2549b618528421cd52923644895f46c28e4ac9988daa6558ee1b62ae9184fa6646c3a43a5412ac9097a09f4ac3b95722651c3283ba6648422d2312257c1941cd2b2c26d8e317a9d82224f9563a49595e10e1c4558a12c219cae971099504468af13e484a5)
(k 9 27 0x670a7454dd87311e3368d9730d958c324bb0af36ca08d511b51ca9861ab61869e85786b2c6998264bf86b1822b45c8b31765245795f5b446c0fe91a2a2ecad9860c348ca391e4443642ec3f2f42cca711519a4e86194a17a3653b0a708aabe578bd28e294308a127a1164e94f36c8d1150d629c478970e92ec23857d151c457cd90c65fc8993e157256928e9182578a517a6d91b10e23631827d1565c4cd3d27268c4cd630730a618c8d9761472beb28d511e6ccc794f2722ec8d9535cc6c83a4999b6494a38ad17a17a5d8a51153540fc439b2336959b513317623c9f029c99b2623c6723621c29a5206caca24a948325554555f0fe3264fb2e53d230732a65fc9c93d2c60fe1ad3313e68cab1661b2454b986085d8b88fe29c5e95d17b525152ce4a52331e54c454db12923c358afa7a5fcc317306c818d5f4451514a26450a4663c5985daa6186da8af1292566d8959566ac9894f27a4858917f2c22ac1fd4f27a36c48c8d97f176958a993351c30c750e91f45245d9aa1aa2ed310d55344ac6494e15a90ada28e4f4579652726ac4546ca6646c4f8bb44c9b02846897128253c1986331e54cbfaf64f48a93107e484ac8a52364d9c6014c748430c250448899454af1426d84794e2946a8771212f429c4e8c616527c749760bb2f450a361290bd454c4a4644c87095a2a9d8c4966236494e30ad0a13047486d9aa1dc27cbd16618d7b05da4662448caf2fe1d21dd330a14a41767489f3265fc948ab9aa3344c9215b49d8bd2aca9))
(br 136
(k 9 27 0x3099330c6a93909136c0fed3a2a59c43848cd927c2669188f2ec564478ab0d93a49e93919aa3834e364a9a465046a94929a4c47f11e74c9e859515272a391355c654968a9a4a63c454db2aabf82acd50c611e6d86487e1b6578bb1232f46c8958bb27c324cd0bb1b64f47306305f09d16a8a9b615c529470d509d3a46d9562569e85397a11e1923396f2b26c8354872ec11e919252624ac9f053a6646c9189d1b2579360d555cb388a864a7a5246694d0a65743252927255426648d574acb39b61aaa383594a15c19c870872ec6c89192146c4f8fe1b665abe14e25a4e4a495529a619210c34a4658bb14912d484bd09b12929d590d915e1b4a489d2be264e9053aee2bd3d02e4d92b2618bb2be54c48d151c41b2534aa929242918918c6246ac8e91962925d93d1fc4b49e89f17a535130539d26a86aa6615e2be4cc2d4af8812523244688308313210c4888d2be5ca562469ca2a2525082d4692723253d017c478af48d1530c11a8a982266118bd04a8e915ca70a754c4cd131166da861732ad771aa2745c9631421d472d652fa234908b2a4a6d8550d527c22a4e4969b6cf8af9532e65946a92d4a4244bb03393e2ac36d252661964197a2ca17c50c9f2a632c22a4f8ab4cc4ed131ac0a41dc9587e2444e9790aa6d44186b2c61844b9532264ec908b3176aa8d904cc91226304d519aa386aa3617a55421cb1a5651c8d9774f427c5e94a2bcc5)
(br 141
(k 6 17 0x4e48a9290d6254264a390e2bc48c57182354b69910633a45693917a4a44a52148c50d6d28e2466a95b22a19c554e930c485411654f462913)
(br 145
(k 9 23 0x2864544ed251151b2a9941143594484bd0cd12c2b8899822bc44c5d871a424f88a89556433465c8717644d390c12724ec3894d0c244c19cd90ea23c718cd176495930ad55c564494cd03f44cab12a64982172a0a2a59c454d90912821cc9c9d2226568ab97a29457d4d0e91c44e82f4e92ec4e4569c609b334b39151153a5251254a44543221fd7b2da1c49915a27471941252298568c10a13249488729249469d131292f4304d90e32ec4545e9d2a19863146582728aada2a428eb094129a2f4e912b57c51c9f19f152b2851ce96ec19c47b26256c885e8a605f13e558333145bcb19960a72ac6192a0e951c7903197d0ea55d6124a255331391152666594729a254abace18aa192935435449423c9d1431362449094e24a149521d455c928538feae89599a1cc0c2284a729a9c8cb93312520c4895519a658a185e95274843892a5225a6a93b17a2dea18448d52a4aa8539d213e4e81cd2926651c408e91aa3f82449909d304c91392765dc998872e265854a828a8286608bba4a57822a4c9252bc9987d2e6244418632a4ae88119251c264a10a11412bc2f8a714a27c8d1251829d860a5a71835561161504389250a71961992104d304304b18872425049b17a0bd26d4713928e5a85654925a2f4659d2122564a09392764a42f94f286484264e33262f59f314db)
(k 8 30 0xa90871aa2f44093128e10eb08c12be9e8d52fe51c538812622f43049d8bd326b08a193e30c6056d36c36c8f06daba3c9451b228a90898996948619d2152ab90d14319608f1293146a95f17a9d8af06b32c2847f27a26c6194336c314cd2f63a490a4a1251296248a9b65b4619434b40494c14a4d2957594468d51292868a8929965244955512b5645856d1153a44a52d2426d8ab92a3349ea6611219427d3317a23c6496144c157454db18626cbd96d15a4aca3836d3b4e474a821b62fe11e9499125a3645d8c51aa92847a72252ac895125334568999d217a438afaae1b6a096d28e4f461913286a9813a234969b63644a8e927a335332262ed4d))))))
(br 79
(br 129
(k 7 22 0xaa9694444ad612229995b2928e831549574b183d8d54b4414ad28a13a4cd410c916541461882ab69c84d91e2b2868afa9a1594754313b13b13b50cc514e504af90529a6d882a622561054ad1529a58c4ac61a5a2f4478a7272224e909b09d5b453cc516328a133314b18871922b474aea3d8baabe3522b456d612664c53905b13ac494d07519c2b8414a91365d8ac8fe18a26cd910d29d230bb13327282a26146444e3)
(br 153
(k 9 26 0x12a1426d90518120a324b292313aa78a19396bc4348f1132b4414970db5344ed252921526a83a94622a12220a528b913629c231494ecca98b24a44d11088a2a2f52d05f3062ce9194321618c8990514e5d84949c96e5348696911e19c4146da7620a28892a16216a18a6a920a9414bd1050a48469ca22216444a797613b4144a8bd3541349d86728c59c85a5abf8649052762ec414a53646a9592ce494a69792ea2869ca2220a5484497a25c254af92212326cd925a28c1b2aaa7622250ca68d22fe5c58313b36c4148894d5242ca828d55dc445132c61f85c5112464acc595f0b7284a48afa0a53434d0b2ee25a29412a4156718b17cbb8a18bb53c6995f2dc1342549b354415490d544c231132be524ab0792266484d8b1a9e5648997a1110be4a983246414a79b22165c4dd95f4ed6f0bf83e8ad29a4d942344718bb22614217cb71251aa9683f8f20c5284950bd1ec414524db2262047192d17a42c8e8b71a424a2694616f414252829aa59cac829a3a176968a9a4a2de89a222224541e5253658f)
(br 183
(k 8 25 0xa696e57c6a91126263d2317a5c4af95d29207e2748ea56256274a687b14ce911611d3a4d32820c53a56d12329458d29156142252534b294123a58d433124c4284a70a13a450cb298214d48d6d13b2528a9491c66d8a18a11c65b4af86915a4945d8b72223645e99216357ca78b6a56828bf89197629ea186da2a4c44ed691155f44c5550bb3244550544c2ecaf9792925342ed312da12b22a434688a14b43554d2aa4c45e4e91b6525431434e41862d8b72be9d8918889763a4bc93127236cc7aa616748d6311d246718b6a0a2f258cd315d2d2455132545646dc454b759c274dda5625603811aee2ac16cbd26216748cc90e31ac4aca71a91a2c18719b637694871a0a20aa488f29e63d7b0b19b62f4958ad2625844c51331e29aa48d91134ec535591152568289d91312b414a193111563cc094925a9282785d52d28219c4b94d29269c3d88f1c650c9d963254929130bf92a5a5314450b)
(br 191
(k 7 31 0x564565255ec619051762ac459411064740383f2a624a69a562ba22ab88ad182414a78d12825188e92e2929d888896ab2b48acb56222b085652d5345eca6a6212b4543f95314e2ecd521a2da654be97923a504989552c263ca695b21a4b4a9a5238642c71ace2c259d4513b286354c78c3a9228ca093136c574b494112b4b4a293129a18c51888a3a2845e895a0a364539d232e53cad8a715a344718d34e4c1913)
(br 149
(k 7 21 0xd51d214f286aa9652c22b2b383f155192564b3b0254c94a2a32eaf84f1756ac5d896b5e0ca17cd59af2ce5e8d51434442549b0a3564748db05f41438cd308a953445a70a34a430ca71774ec61c4b1972ce3fb3e115252518d553d5d04ed252924a4a7aba4b869a8a22a2ec514bd941252ae8969c634c8596e094a8638ca49bb17a33e61af62ac4b8db2161d2b084ba761b642dab16116e828bd9435d569)
(k 9 29 0x216224a28cf99735e9694d16d4a44c55f0d95848e85486d8bd32e44851ac215c224bb10b3643f89c98a26c5ec6289d216224b710b32e1fcb09af19c22423111292435ab10d25a4c4899a215a5386298b25256cd787f1b23da46145494c190d2ce284a48db1524e4a69c618f20a2dd2535e504948e929a4e43d8972be4c4d3085afa6848691d25a534b4862a4615298891abe112338585251124b49196e9d8b18b19294e4b096d21a554a29ab35e1251834c494844af62b4b093b32e919152ceaf96921644dbb13b17633e505670be584688e34a4cc8db2824c4b894921a54cb08d136670c2ec71b6e69c4b577056af6e798308c538cb9a60fcd59692166bc89a8605ba461d2af8c558c54854aea2269c862a0a15f58d1d1b238c4b8d3286454cfa9e1120d6949230fe192178d90b1a76454888ad29c50c41a9e2c6858e32a670c2be9182546895348c7186b11e60cb72925d88e9292be698719110b7344c18e929ebd83a4832221ec6993118629c5650b0b949426d290e93544ec6b13b216438a9b7e33e42ca694936c5b10d25a14f2caa6925574445690304d54a5391234c448c574859612aacf9bf2be354b489726225a68aea1235748f15d5ec4454912d36c36ce923a5186a961222534d190b316514b491d12e246a993102f4e454ce914352471838ca1969272cf98b2ec699636bc02fb46d296d28c538acac6146af9150a32ec5c4d30e95eca98ac97542c42daf63c1424e49da4642c6996d13b554a68a7a2a5a4a291d0afa462f4b4a9229298863d235ec42d5341587))))))
(br 71
(br 133
(k 8 23 0x17f31e2245098b28a534a08b2a6216a494a195f2f6a48c7ac638c648ad0414aaa664951528658c968b510e2555315334a56caa898a921b6c088728667c96a46175454d10a4ab2888828afac65d8928aa931222998b533e4b857c1b6519125d52515a344b095512a14963d2328a2ca88891a824155d18f28a604968648a92c2344b49412aa62433915302ab93129a50d3d054d3163c9994333667c9da2622a2c2989452aa2ea555230db50c928a1a762924550509b1864948a96a1b6514a6a2612d36c445131b25641e53b2ca5248296957428236cc35ed6f)
(k 9 29 0x43423469a4a1129e9b614ea48afa661123493129e2b434cb70ee28661c948c916e194b793d15a53c36c871428a86d98938c68a7617aa98bb05091517a2246aa521dd1306a9b6bd8899b240c2748a92924a40ca48d12a65fd2d09b2763447b115292186718c90ba13a928d917654c44c619594a454d6512d40cbd84a8cd2c23a4cb96d28657c519132065253344457c4452946c4c499894a364b54115d2720ba718aea9e4549881dcb717a5245d91b2729986da0644c4cca48bd1b22ec5693d29a4448dada2364cd534144b444515155534818bd31210e5d975082aaa4e45849d24a2769894d06d8ee648829425742852917a524354bb15d2e2494a49650962e4518cd0ce21c52a22af8564bb13b4a4c315f2b217557d1529236c8997b50c2b46d94e0a72648a94d33e21c454bd14f0ce9486d952344a083a96e15f4cc9115a0a25d86d99a44c890648db574a2905236718a1866aba5643357b1525349485d4c35b42a4a50a6986868ac9aa0c32ba5091144c55c9683a96e2f699896a2a1c69c8a70a7354899b6192354888a799a6a4619592265cc99a7617b54ce90bb2f65e85088a9b657450d3b17a3a45d91157c38c669a22e253d055bc1ec9d8469865ecba83f09e2f411a6194e15a718448d117c30c968b514a2f43c89622a298568b61c63888725219a2729d8349aa4a45e95213a89840cb18ad2362f4a98c682856850912274a31161b6414a492d1123547493917a2366193622a2a44e89b10e20a7192227221c8d87d2523245492d266414bb63d23))
(br 63
(br 191
(k 8 23 0x6d8558db26650cc4a26324a085353328629a98a161b62d89490e0a142ca791d197304949731332ac2dc87282958648a7a0a10e5495a1ec36c9ca92216524c311d40c1252ad051a650c61a361134cc2851d31246c6194d24a5046c8893a45c421c4550b524d505e508d11222545c94309996e16e1190616c266558d6156cf85b91629c3349b10540c3545b99214c69861d2b21c2dc4d9032ba3d82ac5546c50ccd95529a504b493926226289929236618a48b2a6267c4cd1315f4946a88711d24aac95d42d11)
(br 175
(k 8 31 0x859630db4e498aae2aeac8b194a24aa682b9922ac5d88719a53cb3a46246d9898b0621630d430c61b6298aa9151ec1dd1b11b2dc4e5410538d5524608b915a14c5d8b741446c859a6022ca70962a43e8ee2ac3187b2ca534a188729e59c5da46b98b890b1822b4548d121a2dc36cab4cc41448cdb09b2c634d0b26214a6898f0b757436d0d0ab9b6608668b72ac3054910510e8d8e9284176438618e91aa53d231054ac4554327a81864a520ad2ce46d2312a14a82861a164c46093d1761867490336413d574a7a865bcb89572f616750ca791b4ac42d3314f2ac53cabae60f62acd10d12ba254748d527a41848d5d62c3369989629e42d63079216a48439052166988d9230c94ac9e93340d11)
(k 9 28 0x6d96d21616c5d96748c6985328605e2dc669391564f4a18a71a62ecb382b30c30c2564a93119a3b8a71d222ab383f3063543a8ab0ab4f430d390c68886bd0b0eea48454ab94d272888db27a2ec629a31b229c699492e660cb6b162863d842d311b2b182da6d97b26ca186aa922ac318b74cc365290b74142943a879252494118571d262c42cb70c6414539422862ce929392661b2948b6a0a43431a2618612b2628892a1863585bace60c2547b28613434816e16e3a99226462a22668505113a44446aa661924cc6314d095324a110b0b948c5287b364334859572ac2ec3aa7a22294885a9216348d0515d286624b3a260a72845b8e922a6d8be0b721c4a915334b189d1365b47492927a16350cc39832e65640ec919732dc870e92ac98855a6610e6885d9291725bc4d9332da8985b92915695a2215622cb7a0a0bb4cc55af616e2ca8a95214206920c5d87b1d22e4b70e9354c51a6133312d38b68c91568d93125622aa197b1a6818b391209e50c8e92b2ca324b89051d25046a87b36c30434eb6941262694d52f6a486a86249e8d246c3e8c514a354b716f18a8284cd115ec4d8531b634c7711b10614c749311a650c324873654f)))
(br 47
(k 9 30 0x970968a31424c5432720875b5292264ed1514a04e96f445434f42de504a292d3163a46696ec4848c688c3a865b48da22334e305152405b60d3b36c38c508db27ab189185ca228183544193a5ccac8a31b6548b29232762ac274d54cc4cc444ba8e907650cb994127a5b8871b6bd826688af648c5bc4e95646c9d8a94144a4969121824b4a089997123648c368c11722acb69032928889c949252505050872443549c9291814b4a09b62224157b3141dc559390b65ec3185b9422462842aa5b8b56242588b0c921c1dc7115534448850902256558a50b72ba344d504d9aab698b26629abd85098a2e481a22222a49762f616f414919564c49d8e93124b4a19b20d51315249594325214264a4621c5b8b284daae34498a2a4f42dcbb2565cc3196129ca197f0771ec3889496e28c358750a12749e8949760a148c9e86328a3a44d30c55cc511540c1366aa663045745bd492fe53c68853a1a1c4958b71871b68a8bcaae123354c52ce1aa435331671d24e891a069d8624c92923a481a3624a0a34a48a94927a4954317224a558ae98240c7493318a6c850cb3a461b2869492064f46da9a2aa62cbf96d1235246d9a30d5574a696928a276989670db4cc28d630994f4454d10d109a364c142c1468591b504324608b910329421cbb2922ca5089d90336c2ec0c4a342c28c6093d2562ec858a5236538918c128246c28c2992325259ca12dc16e508d129e4ec81a662464ec748c12166ca0a09528220c94a563443d94d2aa2644cd4f1925cc438acae258c2ec5bccd50c4ac5ecba8bb2de4e43db36192b986329a9e8b7b062662ece90b916e22a99ace5248188a8aca562923a5231614a43a5551154c4345330c91d2929aa2b25bc5099b0f640c3488b19a29c504a513224466c608b912222c5396720664852a7621d054455f)
(k 8 32 0x1aa354a2ac2434bd95d2e225ac09552623445c9390969aa574e90b6312649764ac27251a060c91d24c49c8752aa4b4558832ec6319a28a1a15951d2842f4d30bd23a6d8b2a921b63553b0bd13b4a53d20a2e61b69d8d31362b4969412721428285ba361828194938c2dc4152b0b71762d53320657c3a44d9aa44c38d1b09b12e1412dc871722444187550c4c86a97a10546d3d0b716a3552908d4ed1112d19a2544b8911564f4438d12824c42d8c920a444a48a1a461b68191b0ee3d82f44448e8a25d8751322ac4b82f0f614cc081085b8a28285e89a05326ca087127a1f5290910a216d130438a2142888cd20c136266a196eb788288e97a5c8b492d152aa88e9a623a2f44ad2926644c9c95536c20a5b851a222e69991b38c3a448c7b2364e45c8d32868198a11b4146488d90e4b4988b78bd48c19d7b28634cd9)))))))))
(br 143
(br 87
(br 109
(br 113
(k 8 26 0xb24742849f2a6142949312824143e88e89f5342551113a5b8b30b70ee16e4f89310e4fc9906889d13e3f8471321cc27c5089d1dc5588b0ac3448f08e91127249c4589311d294d10892d44e8b30e1264b68ea2224885a85baae1cc59931292274a888720652c9f927126244948ce07716c22a358fe11e558731162442dc9934e05aa725b8a0aae49cc311d15730d6d15724c9898216e2ae828990ea2448196d0b74c44ed2728c1329388a96e5c8709110c311e1b43096e4544e8a510e27c8d1271c2184989210e229455d391465444389f13a9285b9252ae69c4f9522221c29c95514a2a49393b2820e28291d14123a17755d115fc4752507528ccd)
(br 148
(k 7 18 0xa30d1444624cb0a723a61890a9a1c22953f2620fe828a589d0e2544aa89f1122e4cca4a2f4384c10a11722f4238712a20fe5a9055b429c618539722f48e9a60ea2ca5081e8338c20c2b494a264608a597a484458ae19c34c6b17a4ac908870fa27cb525a08f24a6193a2aa27d310751a6c9828d4b23a8296e2de2dc9f94b14e4c44395203fa72a697b15548527)
(k 9 30 0x4452716e4e4d38958d127ca892d2e44149110550453d8317a2941fce105ca0a448a7149296e186693a13d4448f1571652e4a099220a20a1465590362d4d0bd0ab9564944f94b33e29d8b25a978908c917b24c4f93f564b88a68d155417a2dc649722be4392b26255c3b8a748c1d214925222524359692da8e93b1861a205653d282ab8a8ae62ae9f91e2ae388889a253c53d6708e185274a7206648ab982222aa86495214e698a79721864f88886893e48cab96e18230a8893d1524946509d3a455c730b915738430d1116e8e824c2e51d3348a8a913a2448189f2ac2dc274558e120a4b47493d14a4bd57192344609551a629d2b54c5c427455c4e8ee4bd1117a224274cb1a62a408923cb985a53829c9798d1a62a44e91e08847b321865cc30c978ee4c8abafe25e2225394d4e430c3b9820a74452b0c114d4bcb91114743848ea4e186474cc85e9727485546192109d4149793b17a34c5c92b1d48e96e14b554a496727e4b4a093b30e5dc1664798216e3249d0774ac55c6499629c5344f0cb14e2d49d8b71129c8e909c8ea3252f03aa0a9391d12416e6582e54d1d244c91939224689531261dc9f0888c11962345e8bd93d20a64aae4ecc389e89d29c29ca90e94fc4f87084ea2267c7488d17a5cc6093959c2e4d304ea0a3452723a09d27cb70c12be2dc6987714e2f52b19c67c23c4589f38459ca90c357c2e4d314d49c1a2338cd24c25e4f48f29c8e8ca0a691232cd111e4e41acc913e61c9384784aa4e0cc468ea1165cc829271fc27419c430fe324479ab1165283a95319a4993f171152899562a219c1c2448aa8fe3b8b919623c1fc478c330e24d3906723459c9f16734c59ca91cd6f)))
(br 97
(br 172
(k 8 19 0x2ae2a624a64b2e494cc95f5544ed712461a29c8b7a92479670979d2304aa8d34ac27e5e9391795bc68892a423243f9560b7b2e5593e2764ad27166b797129a4e4a588913e65cc38d316e49c689c74742be5591d40c4f440d9733656c5d95f2822fe9d95317f4bc385390b7ab68e88894b2a6a48bba7e2a291a6e15729654cbba2223caa8bb25a2ae9193f068a469c87093b1762464797753455d270b74742fe59a4a718609112424bc4bd2b0d114b4acb713727ea9868a4e49529)
(br 150
(k 5 16 0xe13844e88f48c718991561c2949891291c4528d326e2dc68881a4e18a49521)
(br 73
(k 7 21 0x10e2cc8748444471a560a34ac570cd2565b9312722de2cd3b10516e978438994a4274bb0bb11e698829921764549f1291824ec22acfa223241d49d1a6294d104ad573442d92916a28c5d8a722a2cd230e125629cb38c52ae1fc919391822344fa7e2361d253a061a22dc59860a222d4415031d24b87087b0d62cc384911061663289f15a23c6997a12f344ab8bd1462ec698b312240d1d)
(k 9 32 0x1731a220c41470a562a6599291924e44f91309f1922cd831271c64fd3b12b13e5e8888d34745cc6892b40c2cc4f49092b13d29c3a4cd1c68884b0ba3044c88914a57c18a484a52ee4ac8ea062462383687194a388cc89914a384909922f43844a9a21a24ac8d9a62064e45e94927e4ac7091b252938274698562962752b09546cc98bb0d1334225152723249196e1212943251b1a211a32d2317a14e608bb8488e317a264388d315c688bb13e8888295322221ce912b1a24448289f2dd9b1442dd2f29a4e42dd1d2ce46c4e8ab13d32e5295f344415a12822344c83b8b74ac3444f30e242539290a52cc2cc4e8773242549483d94a938629232f42ce555210bd3446995124a8884bd1116e324cd95f0e148d370bd1a217ad3a9224e9f85b95326e16e4ad4b32613c64c771d21945587327c2dc7089794a2528e94910659c2aa474711823a4475054ac444bd0bd68427c5b85b93b19a8292b0e11645a86d04f9c24ec9488f20c2ecbd0f69084e8d1324314539732cc3b0aa87193e908629252f4af85da462429797f13d0773852b137454554958a6aa629c4784fa7e828274b74a41c69193f2cc4ac5e84fa422e8948b726e48d1d08291d25e9e92b3242945088e8889c22f4951b216e448c915527448c9108f24214a4887f174d10771a229d4909448427e485115dcab93923a17ab3891a5617a0ee4f8ae256af85e89f294444529a22566984547092a27c9589287127449482a5226427cb50d148cb70909c62f495a922422465e94e2464ac689972cc4842dd2b11e2444c91d1662f49493f2b6525270b89660e26892116e264c91456f))))
(br 113
(k 8 38 0x12a889712562eeab8931121845586928220c294a68a122a5051d172274b72da2349394927e22c818911662d454834d110568954449691d12d664bd87724e5044192b1525b888aae2342dcab38438454d053143441a25b8e154c488b913a16e6288295a294bb0b3a22534ac9891525d4a493f48c3849909d96e92834ca595714a54446983242185110fe22c2787324e524818ad24a2cc5a8c528c3848e88912223c4385ba462cc8194927e504628994e41532b4e10e10e12b5110569c240d2512b1c48e8a3334314958bb3641d416e4ad112ae4fc3389115a4749d9392465241b4d11324a9291162725992715249448ca495916ed3903304254688d984b4ad1b)
(br 105
(k 8 23 0xe91a25b9110470ce5e85ea8213c4a94916740c1b4991668d95927661c34414a8896e2f42dd4d0972cc54828d2b1263146d07f0ae5a92d4a42dd1d0a91462544c89127225c3295923a27c7710549c2923451125e2543591b176294484b711240d3703357b1224155327249c5489d905122524772062cc8f14e03f8751764782ed8d0ce1ed1b0bd20c9c91d2dca484f11b4ac4bd031660ad1fc4a4529124149f11b2824445e88d23a3b89092f1224442588323a4e4b392b13e4a53b0931cc1a23f88925617a4f8b30ee2b8484b71a2524c189493e9388194e708534930548894bc9096e61c4c8b30fe40cb9)
(k 9 22 0x20a5b86899226e2ac4457b4cc4146498a1cc224830888e2bb8454b748c22a649570ce25c5397713a46c9196616625e909520ad324629271224f49c91b0e623c48cab40c49c9911152482a6e4bc5692304e1cc5389711e21c27caa90514d32491835a726244ba0620c4586881ed2f5bc4b96626626e5988b04e12c2b9231569d897852a068d84e88b2dc57c97a527089d92912921c3989d95646d3f09308749449c5b8ea222234ab03d27e524a893d18a49cbd0c927e5244ad230c93445e85b594324cd0629924f827d110922f4a50d11524e86525a25214a1cc21d1b4bc4e88d12527c2929793911620c4889291e968418d120627430489252558ac8478cb4bc568ca08725a528ab252cd955099aca498528b72a62a6aa8ab192a084448b1d219c6593925e2849b89d2660923a4bd20627cc50871962f4b79331562dc68a467094d2aa5bc9c96e5444b853ca096e1e8cd0d229c4396d2ca2cc4f92f2464a82668896e1a2559870d14fc5490313e49c74a2a20652440d231263a49e8d12564a424c88aa62e416e95a361331a25cc959032362dd7732e61cbd9112ac24c32ca5153444295411412dc95888a9220654ca49562a2534a9a46978948b72e63a48d92b1212ad2717714121c298bf93e29c93a7e829761291372ad0514e44464824cbd19221c4bcab01dc3f89f14d531065b86895218925e55a5618259835a9216e938cb2ec3845b8a722252c649890d62b86497240d1d)))))
(br 91
(br 109
(br 105
(k 8 23 0x4483c85a8204834ec8292f07d2a48908b25e368224834ac5985b5bca389483894a1123e8a908a16c598ce08f05e448d64744ac518752e40f424b165286911e17228c248be07a2e5ab08f38452c1e8ae2f6a98aab3e3163e82648f3342e4d5027c3d2ba1d54f2aa51c338d52224082fa2a2aa25e4f8b3a7212a959692421725199f12b33423d4730c17c959394cc0f45353944c7f06a94a1464a88b10614a4c92114d3341fcb316f15c474a11520991fc508a324a5c83a9472665dc6193b2a61b4b492115267c8f1844cc59ca3252484224b923a9383f84f9662544580e90230c9094733e49cbc89c8d51724ac8913d23c3547729c07a528b788e8c24bd2905f64c226948ce0c26a861a4e16f4a4938560fe24e448fa252354a912b1a24449292f07f51c238892e422453d5333430c8989f23c5149488367d0b)
(k 9 30 0x28c438389aa10ca99450e30ce3553307b146256939a209f38c6b0a324e458938d524229c4aa622ae35494851a225145588325e4943489908622c811531565e84447f08749d150b92ae528790e253c2c92b0a607f0530fca312a1c4873541747d08712c28c810d52665589905c9461f49f1331ec4784094e14a418939c224e348979422f411e689161c64cc3f8d65481aa95a4e22c5088f1721d44f93a23a2ac478b32ee21c9d98b1060d52a5271274a413e9993a29e919960d61aa5196f28a54c4198611d07f17b4448e8d12be5353918a2744f9932ae25e339154cc9d8832ba62ca392907a04c8a919ca316654c9988f18b1fc348998b94e41fd3d07d34455434ade2764f822d531c6708d3b662ce959570b92be504978d528a4a44f8831c25bc9d83d116a7a962664557713944c25214c7f3266184687d1422648e8bd1551dc258264e31ac27c691551ec5345049d9c67085495520c5584e5670995ecbfa520bda523f87b27a3843b8ab44c2d29481f9725bc8b06907727c74a420fe51c8e92b27244cc993b1421dcc349cc105c95324244ca0a66274438c309651cc58830a5a8262c8b12723a0ac9189d2a6484ab12745430d2b04d28ccd))
(br 104
(br 105
(k 8 24 0x1c24dc2952918651c57c6711d5149085daba17a4785a88f2c628c9095d2ce07ca395526e2953b11d2522f44b9330fa3a85157141440ace5743a86d2ea6dca382ba3a0ae16d2b0e163c9084fa6e28a498b314742c27c9997b23c23c17d290964ec988570b624d534bc4145286b07f54c5e88282fa564b87b1460be478829661663ba3625229a25d050fe42c54d1d2b2304e3028d2b2622b42d88f07e1d490a0a20a5e88d98645453485aca2568e9720a50eaa690528e1b49993b23a4ad2712923a2de9d88b25628a4791b11228c5c95d11a9c82f825c5f25e7093b09733451846a0a0d6454bd2520fa7180c4972e423c3c91b0ce2e4ad03b0be1dc6587d16627c508962162d427d0544c2b424cb91822ec5098607617c7188b2de2842346b09f2d43a8cd11e19a4b861a3a0d63350b29511)
(k 9 32 0x2f4b38fa16c358998964845588f09322c43889a4e1922545f1132ba9c84fa2a5d8a914a2e42225d9692424bcc30c160c1864f94d22a2f54b0a91ec22c99aae1862ac5d88f33419c57cd52aa234478ab2c630c22cb99632662ac47aee454a383b0f68d82845a96314f2265592721612c3f83f9860fe2f88d911454bb0ab0ba4848588f11a1e435967096158618860952ec5b10b22c49c870e12a4a598314a1ecab8528bb3347704f808e8d83fac63b89724e4a47d2ec48c4e427c952522345086d0f61acc330424e618b88ce4bc30d1b0f652c3b0c3484548cd07755c6488714a2e4459462724743d86599a4541fca921619c4592314659859c1262f46733e0ecb7a5e6bc0ec8724244445843aba27a8a9765d44e52714a334a5893aae60c5caf62f642cb38d528a6cc8e9773265bca78470d60feb186a8c111b1fc359452726185709316c1f48589319c4e5331164ec0be58c9c88719a30cbb48c1fd7524e2365142baae19a598469729580be2224b48e92a6a4458716643c93d0aaa224bd2b09e97a2585551118690807a3fac65ed1312321cbb04660c3d84baae0c1186554baa5612eab8b914a224cd03fb16858668c316644c9d9234544754b0ad18242ca954c51c708972522cc0ce8592916a9587f0ea27c62d4d10b15c5351d2a62ae9984acd526654c4b9152ae608c911d4e45ec4aca32164f490a2212a2ccc305192e49c9991535e44428d2b2729d923105131444b392714d4749c93d12130c4144b0c348c28c8710545428d1b2ece3))
(br 144
(k 9 27 0x17624ab8aa6b18ab1762754d25e2e4c98c514f534bb2aa5fc1412ecaaa9a4192f24a2cc5cade0ad25ce30d33266587488f5d45bc92b3e12f2ec698a9a4a294ac9552c65d471af614154cac8d333425661aae25e648718a5a522f4648bb25a334a342c9991b5bcb52ec2049f16f574559412361764a8a51725d434c619c64ac4e85da9e0a15752918a0bb5ecc889f29e182958870f2aa8144c310e574668e30d33a53d14f0a12eccb0a119a0c4255c135207c27d2518a28ca585d98632c5c9921865545aaae155196b78a114638ca595718634c614441a627a9491319630c38d4b2be4ec99a9a4ac9b8e92ae938325252b2504d0894a5e5d4519371722749395715738c8d9332be548aa84bc971d229caf9730ee3249592d15a504c326609f25caa92928a24c2f4b525e30c628b48cd236af85e88318638c3b8c918a3c8070c30c35bc1f0bd27a4bd9f0812ee2d85a94528230c2052f0ad534528fe2364bca92ec4bc718b525612b54c5295f25e888bd55c4a49992b16a55d270c510625c928498bba821fc9597524a8d9630a644c44ca99632eeaf894a4e55c3d94b3062cc8b0c31521864f92b19a145494cb4ec2b42952919f5549284bac644c1d4c312949c4dc948974ec5d44ba5e077204535292222b4478e325a4f8a99454acd338413e2f45357710e614bb1721026090b0b193e6185d95a0892eccd0a953c3349396618649d2b0c30c5504e30a91869d8ab91603da36af92533e2569784f98612ebb8bb9c611238c5c80714e9d92734d05)
(br 149
(k 9 30 0x31244452ce120a1d25bc449aa4a43a4a294b1a42a46080b4933a4828755d42deba87518252c948e153c16619cd54e45d4224e912c222b790b146384db9b331617c5711103d2047f0a314f2cc49a361c24147499a216474528e149c52c889271662be9c86d1122165491b1aa2f4b908713e59ca382e643a3620a21c5ea22474931411634e5231771052eeb188717a5583f82fa36a98bb8a0ace48d4f21613a46c4e4e13342a68890528e28cb3afe236938bf8c485dd8908ca789d20a315452ce0a31a6a79535049e86aa8e0460ee2fa66173354c990e28e93855a72749761aa2245c8889d220a8d8a51114a43f84984a8be54c448cd11621cbf97632a5992e23654a0a2044a9592a254c8e8a52162ea608a113a12e255111c21aa46cb90c15fc3047f0a51723848293e216628709760b66489891d1563245da4e2ea5a9231632ea52c9e9270a34453938c57ca9842d3b09d9675bcbd89527a498bb15353c5c82e52928c63d1b16613d5dc8d94729c359a62f69180cea791b34db311b1fc12a27ca79472a270c158be54d8b0891261d4db8a72f61fc4b19312e438cba969786085183a8fe5543593e09925c438071c62e46d13a1d22526992d2d434c7709708134c4a9812521d43c84b0d66dc438561840f85156f0fe4a45a92d14625e9e8e328e5d84f8389462943c84a9a6184ae87710e6dd7505a9d234d270b79aa4a45ca7213a5545199a12e5988885128e5143a9272be12a828e12528d9861523849387f16654c8585489a6048e830c51897254b52be2949c92f07f3349992317a22d57)
(k 8 32 0x9192f14d54c8d8932265d8b311d04c70a8a2de5a97a28c9d9270da52c999570b61fc71821c5497a1fc5192e1524e81d49989320a21c5997a1dc5488329649cab86d0b61fc4e8e312c06716353ca99730a346c2462486722453cb50a9a9eb79761b4a593307749cbd2ae16c3f8609c63e83049717c091aa62224191b2d25d8b32f44f93912e29e9994b2ae49c3a4a30b615c4787f13a3547194a2e4668b78d515d04a9c2448690ce2e53b0a92661742306d4142e4a3111454358ae97611d15a53cb181fce1334384a78a72364b4bd92a27d530ad4bc25c2f49519a4f46597b25e85867272414519661722844a96317c2a6a7b161120f2445531760971245d89f0b62d466959146a683699620a5482f55346c748889314bd7703384483c8ea368492f4358e919a4bc2d87f12c2ec4b8a313e445130a349cd309e89f25cc3)))))
(br 79
(br 105
(k 9 30 0x54d2b12f2ee4b98725266c5696725a28a4a4d38ad216b7a5615c4750309728c25d4d0ee242478a6a4e6189099653c9b84444987f1462b49784724e1468e88ea8a6187d1966889495229a5988588920a2cd2509494a14aa68771860ca30c929460ca56856aa61221dc259253044dc7312512953432ab21134dc8291e11e51c36419c8f0ae9b86d08f1d4948a51294ac24c6512b31423c3c93211e48a222164844794720a9397a0d147539061a8e0ee4bcb51462a4b785a8ce11e5383b88f14e598445290e925ea398a077514a988f1cc939b6176718618408a2926608b30b7a0a5d90303b91e4dd530b51ec4dd111271114dc750bb4e42ec15c5d98228e47873222978a794726e2243b8fe1514dc3f94512e224a99a229e23c449322421762f4479a2112548c113740ccb0d48e92249c8a9a2236ca708294e17651c688935143b8532aa4e493a5629e3449385327225c3048919630a908909474446a52b4a4444a392d24a2f44992b12d3a417a478d108f224aa9255143451311314e94882849a9a4bc9292725a9084b8cb294ad0a10972b424d39176719c22722625e84154938444cbb1664a42664b94b28e5452f0a792224a3b85b28aae89b8ba0bb2cc8103149116a5ea2212f244829291463059706529c5244a9c630c1ccad1111022443e87925e2545684b88a152388670832d42d8264972cc25e9494e09a12e618e127257ca98ee2ea938339470ee25c51d2f07730c4997620a444a393912a2ecaf94b09330ca9aaa9585a8a71222a4a392526e38c4b94a2a632e608fe0bba5ea896325a4e4af92b07529e52c9596334ea387317944c5e4a8a0a6fc12c498ae20a3b89c92b17c52854c9730e05291297a6ec984e54149c4bd2514738c49cb540c53c3b92b11212a9385198220a5385a88a14ebc89384aca32249789398a29cc316618a2cc7336cd5)
(br 109
(k 9 28 0x24e1293549496f13a25289a4e4ac5753f17140c354e32424945098a23c142c4895a8e32c244d532424a8286b1022ad33071196688a3a5e5482a4d525e66c4ed330d11fcb78978a359c354490c50fe74893a7e1034e48b1214942a49d12732449c9929a5c8a789798a2b8628ee44424e544549132a648c718910e224cd518a2467493f13f22c3996f11d40c3552f0d54cc52c42d6744422c6b2d4216518999aa384629272cc2a26a97727e514949532ce5bc7192b19949cc303453f2e428c54c68a7e2268193b29e1167092b51c53c818d21c2618898ee1461fc818e606aa56614978d11522243face4e48194f26254d3312f0890731dc5492b0ae3448594f59c619875bc09a1024587f27e44c102519664ac3597212c474ab1062728185584a8ce708948b314613ab78d514c14f2e54d19251cb79851294e4488f607f2662554d206138bf9420b32447709132c2e49d8a34942ac5ed291a42963f92b0765bc9d98612b2e4e949cc10b5256224a7)
(br 113
(k 6 16 0x10528e5dcbb4944c93b0974743d8bd94628e2ed390c5186ba84a4c93644152308b146858598909763542eca32163451116712e2b49c8479522d451a6629a1335dcd529628eba8b51b22cd03)
(br 101
(k 8 28 0x42ca2ac616c9d99330652c8288b12128c598899764cc5e8a71213144e8930e12942452323a4e42cc489aa26e48460854a82818ac90305193317a5ec89a6e4ec28d852de10255a0a1c2978294a0a066a8a6a5212149d0b2721524cc354a3524484a49262065384846089d1427087513240c6289118626e528a297a4e5a9081abe4ecb39291262ad1d0a90c340c388c548c246a692527624c6a863ce125c48d770a94a49ca7e4484cc5492e1665d92f065474af9230c14143848704090e6486094614a6c8998bd15c478b19332ac25d0304ba0620c5489322609c9d897a66176339632de4fc918573544744fd291aa2069c97549d4f0832060fe2ac6c93f2764bc538831a4438bd1264443848b12e17a5189f98610e6a8a52b41469c9050fe25c1c25da5e4ec558ad18230c5942a50542c4147091d5d424e829b22943844b96722a27442cd9444d1)
(br 61
(k 0 0 0x0)
(br 93
(br 116
(k 8 25 0x6a83f88264d5f2feb1b2e28edd819cae94d57d8b0e113c538d092e0cebb870ab632e93a0652457c82b0a14726e48c5297a858a48560aea8a354bd59c0bd57c159121c5531472926a491a7e282182708cb97a9085489ba062fe6153f2460e6a98a30a627e9c8bfa92484c512126e2264c491a7e5251118921620624d2f2c61aa1fd231b229440cc51494e44bd5d19328c4bd1122aa78c99a714f54ccb91518649c448a347424c355230fe384a38bb9561aa1590b08e0fc40da71234fc5dd6310314cbf8970b79654bcc31232224e4a310b49c156388c52161fcb919354d2b)
(k 9 28 0x20a61442d2110540c9f9492a63847723a4a4bf82a49397a28cc285c90b3644a4c514a2067091d0bd10e1c461aa617a3393f22425e28c77624324439371c226eb79a212916330ca3282314529252062ccc28979c24fd3909995318a25c4a51d4bc85a9e25242c4bd8b2ce58c93a5613725e332709a23146ccb18a4aee9584752f53c1a29ba661c221c9cb22159524998c5256644c9a7e14f1c21c5772569081fc85a6e384a9b0a11e26e68a2626e344b79531c225e344c325c53a221c2414a99c24485d12e1026199312163c4a8bd11351c224a312612a8e844cab126614a99931dc47589047926a08909054a411e828a348c42c4a8e153c53c7085eb0a28e6290b0c325d1110510b24e6193322a2f4398398bd19c4b8a934423a4aa721460d64786714e104c90a712e474239872ce48ca38708ce51493a561422423854509754c479291a94dc48844ade2e42f47308930c44ca9a8e186538bb9b32be34ea98b3a0a4746294f20651c4ba5618668a5e6089286152515f49ca089728e644bfa0630a5353f1032469c8a79662ce4e482a920a9414b3aa632e64ca783b99354c99a222721055fc51a8e16351d6710523cc9889a224cc4fca3aa614d30c59d5328ebb8a88a308e5dd2311d1c2c882f9526885dd110b3414c9a560c33442ee68af621c104aea26186c38b7aa61265bc59d774ac5dd0302589319c3f8bdb0e2ac9895b24654d4f05154f5ec23c8735662cad8c32a61fc898a91a2a389595325c1a22cecb92e99848d7b29c575254bcd5))
(k 8 27 0x2563f835491aa2818a30a6284a289d23a5fd031551aa959293144bce112b234858468b60a30ee95ac612b4bd6f05a88d18a5dcb18a1276cb96714e42cb78e10fc0a89465ca06514a9929222274cd96f6a416acbb261994accba4e2fe9f828c9b88d40c5e99b07f4fc355272de29cad0d515a54c979930ac23449c892de29c8591e34411223c3f8c95648886495a344c989d10248c4994703f1cc3b8688aca3a51c6492310b4ac8889317a2da46893a062b4a309707f1dc20ce12da2b4478519210b31fc6492b0d240c568a109e938a611a12e7090b4bcc1097a5622a888a5a6e23cb792724a12e242504a321651cb892b16f444b3868a5248cc989b8774bd97352095a0a344d4862a2223c64afe64c929234fc40c959112461cd9b0d14b4d9)))))))
(br 109
(k 8 30 0xb914b18112f59c2457728e1acd31471fc9f862a0655c8eae6484858bd08922243851996146a59032be4eca99452de4bcc987b2fe55c1e8911661462dae64846593f30c1944492311e2f46595727e30c4b0a320c2d41fc4a9570ee518e9196458628c32745bc44888aa66682a53923a494aa8810d52d44e8e911e32c5189c9121fc17d8b27e55c1dc87206334334af88f2ac5eb0a2762e4225290ab4752713918a2f434cb510e4fc819271292ac484c31852062d45491d2aa6684193a28d3d08f15232c518b91aa648408948519722942b84c9021322e85c89d9466a8baa4e484d30d52d45e88710b30c648ab127274444cd07f4fd2b)
(br 185
(k 7 19 0x40c21c81a5e25e918a33164749984796634cbb0f655c51d270ae4ec24aab8939822ed2317657c938d323cc993b27a708afa3a2be3b84791a4b4598c54bc2de4e49520656859a52091176818b92de4ec8e8ad3a41825988d2420fe478c51a6888398770d921c1cc6c84a484ab86d2f4474818f636224e9494612b2542eca30b62743f8d31666a986095272384d324c21c9184396655c9389927624ca9)
(k 9 31 0x59870a3a294888912364a49f95d0b342c9089099223a4fcbd10310e24c5592721610348c88a7e22c8e8a52b458c918b312225c4493d16a709392223346c89113a2e4828af94a28c2f4c5236438708fe49c4f48d0b19233a4889050fe4849388d1064e48d90322c24a48cbd20a22c8893923619c518c151c4bc6c88197a17a21c9495f21620c8f08f22c30474a4620611eb18ce4e420c81a3655842cab10b49c6292a16621c9f8692a620c8193316a4e4a388d04b2f4a9043a2248c51855a5e4e52b04188f2ac2cd2f20628c91939324bb0a908316648c9785e95649c49d332ec2b44392630a2eca30ae2923d8559826a842c598489aaa48ad03545719a599052f649c9996f29657ca385550b5d4a997f2c622c9c91b4ac0ae408930b54452112b23a414518e925e46c950bb10b4acb893926e46ca395312a52897a06698628a9a5e34c528c128e0fc2ad0312b48c2188b106039a165d9331b22d4608832362469790319c64833276264598a30ae0b5354932ae1ec770484bb3042048f2964fc4b58113249cbf87b12155c244cb1031b43059b0790ee23c3d8cb2ae1763997a2ae4449f93a24e2344889d18a8d89e896a0666ccd0445214f497048a06234931031533048593b2c6ac8948bd2b240c968b9159224a312111d3849c9251d22642d9632764a4859112fe1dc519a619a4744c9750f624c818a519246c9c92f2cc5642ed112c64ec979292e251c484c910334c9692336454cd50a98529aa25e6992a12a708d912f28a8186cd2128e544939631033251b252132236568c11468882eca30e1304568930ae40c28c8725a66c304d52f4246b193b33e4bc6092924e1aa64a7210b30493903151364b34acc3))))))
(br 147
(br 91
(br 134
(k 9 31 0x1b625e1b65298a1c24e94f0a7554304d531234c4ace30c51c6648585252f2564bb0a3a5a53d6909997638d4d14d34453438d3b4e43845d9554849882bd3929aa884f8c14540b629a99a5e0ce6d8a6ab2176899312422cc698832a24ac649152f409e5786297a274c295522a2245494b14a2d4348d30c30e29686b1311e4284548b532c324e30751c60bd28cbb22629a698899822aa648578e316628c6498a29e1d46a979296534d48d12763042eccb1a62cc64a5e708658a54844bc96899a721822bc719af4ec50d6514e2766985789d534136969aa1c62d86289f32c314bd36d2905d8db0bc25a5d93e1aa2f95f1614ec418a193b55430c8f0fe18a4555712f1766685a8d10e12eccb0d52a453ce313717646c4f92f31245430c832764c4af097af61fc8993b2661765185d99655c549751aa28e62899a421525389d92138c669929185e9231462643a8c314e2cc3d93929651c29e5d94738e64c4585da4620c598c314728ca587b27c29e97b1e2ded586d09e36c4ccb7852979132ce8c32d43593350c5988b12a46cba9252561dc9c9792de5fcbb955296544a3827986b995f0a12561ec5c95f1aa36c618690da2d47f02f13e9d84f8a112932ca90a733425e5d9a60fe71868861a56664484948d1304548b919a14a62895976714648418448d65e8948e32462aca88fe18a3d85a9961c66995e19a19a3c9551a22a4af8af55d1d)
(br 144
(k 9 33 0x1a63a49793722616129a53d1d2ec4a96f16a5449188f3065f4aeb3a18a74864a622943a89795f0ea2945a92b29cba9250c54f4bd12929e296b0a1615e5c89793a18a6184a8c520a23a61864aba5445752315d2745dd851562e4be8a1aaa186ba8b0a4a3a42865d95f0fe44c5392b0ee2749e9751863a44152538573063cc324a578a199271806b2bd2963c618e326223a9e8770af284c998322648c9596311d42ca18c514e20cdb14d02f48c1929195e564b195f20a53c53441961172564a08ab36c42ca12fe20a958538ab26e8e8bd25eab82952911e2ac3f8a6a5e574ba85512a494cd892ac620c5a84bc578b19b69493733625491a3a2a2494c90c925213e4e87910625c538bd314554cd097a661acd315124a554b195f29e1c25284f92a2d41c44e98a286d384e92963c72c8f097adecd8b097b3365fc9298f4dcbb0db129384929434f42de4e9291a61a6b098f2ea29e978ab14d4949ea1617f2de30c7f27a0fe48d5f12e266978db11623a6288355ccb0e30a1a3a6888116622c5e8db2c627464836ce34ac9289594e57415e50ce323c918ae93e2c260cbb97314659caf94b1a6304ac969282574ba95729a49495a0a20a4744a49f17a628b08b0a529789284f9a6504a895d23a3144e8ab1c64a46893d42d3b)
(br 149
(k 8 28 0x10242d3b28651cc30e950427cb91aa3846293d09f27428c5f2661c2bb9732ae46c4383856f2bc0a31a69e9611aa46cbf92d272494ae91d0c62045988729651ce138c4e4ab0ab53c2bc6993323651ca08631163444e8ab57c0fe618af32434c12c9b9bf2bc274a128e13e2d8ab26653d05096ac2304205571720ee4e9311a225c2d97f09d384508e304a89b0ee1e4aa9570d22251d13d2668285491a22aaf8829320b6ac86894a272558d32bc544a3a9e0af38c96a822aa2d45087f14a3345598a10e2648293d282859b623a42c6d97a1560532aca19371c6578b50b628e1984fa5a53c1fc631052be2d4a785b0d22bc5f1aa1422ad0b0d52f4bb)
(br 109
(k 9 29 0xaa8a10a3a2650c318d11c642cbf9391fc9492d10b22a4f98258c2d98d0e12726585589d1726685a52d34c0812d44e84e93e658c112934c1fcb92d228c50ce308294d2c23a49f0c7aaa48c8289511a384a08a331250d3924a2729e899a5e5784e49f25e38c5350b4b418a9c92d1c66a84a53929650c9e94133a4cc4b49e93342c4a50517238d63057a72354928a727a2048a89193a42c9788355c1c650c5c95e1e4978a50d21dccf88b14630c6589496a42c4a4a114e314668969520a91fc4f8c1204304d50cb1c24b46294d15e22a6aaae8eace22a12f59ca19314a42d4a718a5e9c629c528b92521a4234252a38a72847514f2f44389b0d627451c2f4b397f4bc6712f6741fc8b0b627254859d050ee57c5594f2ae4c4979252bc2bcab9431663544b044aca14ec78d529e55c4f50b0ee3148a813c9494f11a5787914e28ca08b510251c929c68e828c5c8af1c69c8be1291fcaf8a718616c5e89d11613a38c7758c38c31e8e9232bc2bc4f0be2045c9330c11a2948e916f4546a8c514e42c35547152aa82de6245cb3260ca09311865793e1562748a93328e2e4cd04a95e58c2bc7d1323142bc4f1474bc3149f27a1464083049e98a45833a2a09f17d0b0a919a53a5a2162ac15e2d4892862f49785a94e454968ab4a4628cd12928666cb187724a4bc968c521629c9e95719a2d49d0a92626a99602623bade53ce355c32d2907f2e427d2d1020fe4585b07f3345e906bd85347495e27c9284f9aa50c2aab298d29a6bc5fcbb95717a9298f27a34427d1d2c6544a385358455852cb498d1c660cc396309f50d671569484949f2aad3867caea86534a88c52ae63c998a19c6b784f85b2ae28c4f08e8a71a6b39394bd3b)
(k 9 31 0x18c8a89797612f5a50b15248c684548b91562257b06d184458c58920da60827c9e9762ac4189b28c4142b4cb13cab82b50b272454bd8a919257c919051aa21661828cd327c1b4cb0a303b9464f88711e20c6588b2ec2f444ccb07228c3693b09e38c9689208a8fa12c2a89528646d831960e4a38e31fc2161dce355c4b4cd0810d308930ca68b51134bc54a5219a569570bd0bd42d1d18321650c4a9892ea55c998ad25e9e81fd294544a48e8c346c9c8c9133354b18a32464cc3c87710621cbd15e2544a450d3309553c2190b10630c4dca34742f4811292a2d78999a62525345f1291fc4dc58c89b1650c418770fe2a25793360c34d550cb0d315c5792d4e42529787f1332bd3d0b2a4657cc793d2fe8a83f92f02d2d4468c31468d9761a65c829a9d8c328655c969c226e9188111a53c4dd0b0c63246a9c6b39a21466286986088599a688a32f630c42c7f07f38c5496609f16c4d93b2161ec55951166304458831465389d)))))
(br 83
(br 109
(k 9 28 0x319c24e8cd4bc5e8978912e4aa85cabe0fec285e96a12f172519120fe9e8308cd0be4c4829391c257c65026ca32f4b1883116244aa89d0fe324810a319254851c8e8b09366ec9e8c30a33352f16a07c9c95550c51c9cade1c25286289796a9489482549687615c4d98b0ee519a60b941416a9c8c912f475290c32444951512e578668a92529f8649562725544351d10e2f4828c922a42c3852927e16a16a2a482ac2334948909492bc4a8948ca4e53d057ac22a44c97f0ee254c28652722f4668b523a208948a912f2045e891224474ab32c32c9f0a4aa213a116a39292161842d84fc653142e4b306930c64834956b0818c558c31a4698c91465449b094ac29882445296a42c4c8c913e3b89797a6a82766aac232c968bd1126442f49712d4c4828a124220a8186a9024f41fca307f13e4bc770d5274314bf94711230c699252724745e9c22bce909d16a09f0b66a9a61fcab8bd15e12a5186aa3a2ad2b06aa762e4968771861ec818cd13a474ab8a1146067264af17f42ce3)
(br 97
(k 9 30 0xc1304748559966c91b11b4ac57d7325a5242ed0d12b1765e8ac92e27e48d031c22be40ccd06ca463349eb1e10d32d1d11d206c185bd2116640d5711b0cd5bc9fa8e1ec0990fe929b257ca490d10238c669475fc264414909825cc5987b0bd2b44b91b4a448c749050f632cab9aa0ca32c818d938621a948d528c074a7e6087f19c4089d0bd32c4a8b312948427d930ee3342d86592e55c51a1609f102749291aa4e4828870671e458d5d27a4aca190d12a0ce4e8430c125cc692119a1ecab8a34ec19c86890a86364d30518e91124a4909151aa2ec18c9714a5e8b312a4141b43f8568922242f45710e4e4a3a7e2442549d0bb15a2545992105e4f85f5470a348d0306a9128683490328e434d30bb38c2cc4a856a062eccd09093f4143587b0fe5ec4194921a204a390312a4f4d923c095ab250d37095ab2be93b4149688f2ca17a949831595244e90d121292242719290bb14a2650d05d21d1d090a7a4ac3b99b2be50c4e8ad3242b22aa9db1e4fc8d97717623d0310d18255ca1859146242718a192a5cc568bd1764e4584ada069195e1491aa27cbb1922fe26c4494908616c6a8bd0ee4b4b98af12e33450cbb4fc3151d05da922944e8c92524fd3d0bd2b44a4304c915a2052109d1313548e92a0ea2ec24a9f94b2522b4252d4a5a4f91d19a34d47018d0b10e364bd15e2cc908c91964791b13f20a2545c8d526251c5d93b31a34cab8a34e4474929651235844f5b112a27a5295d27e23c2fa9ea0a3244e882a622b2708b0a5a81892816d475242f2a3ab209b51c57a5a2543825842da8e0c8a50772f21945c98a28e6a87093a2cc5ec4d94b11e50cc914313a5e46596f27623a52ca195d1662743698acb8a49b2292988448d9484355390a516f26d294352f)
(br 113
(k 6 17 0x192649569d93925612a4b50b08f51cc111a064a1647a4a24a5289f87f3064ac9497f50c51ca32362461dc349aa0f68181f8c925228c55a3a252438af)
(br 105
(k 7 22 0x2045652b2a24345984949f122b0902858ac96a4cca1827d594bc4cd6f5248693915a7081949f15a4ac5c91b47457ca512f2162e9210a12429486a92b2522e4af8a114a46c3b89551c6c8384cb18a1b4488a31d24e4a38c112a2a43b96513246cb78599aa82823d4727625e9e8c51b262c5c91b26e818af)
(k 9 28 0x908818f623d332522cc4c8912724f49fa5e15622c3307f57caa88ea920cd0f2484969312924fc489395848a9852528688e8c92f42cc9488b20a43855b3623a4146495f18c474276559c2b18b7818c7b4bc4750350c17a978819c2518869aa1923849795f1564cc4bca908b4146a85b14a40c9f0af09f4a413e90a664bc1ed390e15243255127e252438910c627e8a8579461524349f96522a668b509f20a28cd512f19a40cab12120643496865112524d948c0ce5e88293e2543e83fa3a12a11e708c520a4749482f8ca5489496a0e94fc4395117a474d512f25c528cd42c4f450c27d032725ccc488d2362b46a8432422cc518cb4142062f50529225a6a8cb21c4ccb38832c660cac92528632c528d55942ac32c9f47457823a5e9470a32662e4d515626c27c5d52451c3846a93e868a490d40c485291034143a46591b2063666aa7e16640d310b32060e121c359052f421cc90965bc99a7a30621a2e4408d5151564595290c14cc9f8c6324b788f50d2f08e9822b42664f85e8ee57c5989ca7e22a8d9aa0e91b24f99613e3a42e8ae25e3252105697a3c8cd0a19333548a9392aa51c4e9371723242f9460753545e8961961d25e90e25e354ab0cb1aa9487491e2bc4bc4854307f3049c8ab0c14fc818af12123c3649118d46c99850cbd28c7485e9aa828a38a89555249c856c874dc555290872929693312f2ac1aa9788f434e148c26617a2ca35533524d9ace3669f89fac651c4fd5f0c11962744a8b91560ce6a92113326c458662b452415ce1a5e554c493748c594830225611d24dc59a465fc9298b15a4f4b193313e478a49050ce9586a8a89311964b56113a5549496327a1492f55f26e23ca342cbb)))))
(br 109
(k 9 28 0x98aaa34425c5bd55262284cd8cd11aa68248b5075274228a90c31a25289b11d13a57cc793b2da3283295f28c32d3f0c153c554708a9276c48aaa6223a3443699935663ccb2c21f43d9ab13648c99a424fc9c8b31a62f5051411521844d8d31423045e869a724c92d4a40d6659221214a46199209d28c989892ea55c9781a99217a2489916613b1924a45493a65882a66254328345653569ca7a4ac3244153349410532cc495719a1acc289725a4eca48912564e9252724fc34503246474ab04c93e189344a78990ee26c5088912248c988aa9863349d11a4745e95707d3249c92512a4ad0d0c10992524e9721430aaace4fa522449697527a2aa9d8a0a462529f94913b4ac4348d0959495555717a21a4a4919921831466acc793b0c155ca493d59c95a3a22655864a4a8a828ccd15548cbb8d12522e48e8518ea19c468971432524e42724c8a111a25c55491097474bb98626c30c6b1291391acab13b2821fcaba5628c2463a91d1861f98213b304619212a29293138c474e9)
(br 97
(k 9 28 0x20a315051b224419cbb12a12941465a8655cba89fa722d49289b8bd2864a45993f1251969098a1829d82b9513a42549913727a1d29f949505590bb17a314749051222644a8b31b263c9fa5e13720a245592ca47450cbb1a24a424294982264e10990994750d15a2aa2062b2b9943414a490d27620c5691e07747482a362421961d2254e387b4dc9289915c3292f0992ac475031611034751b005176869130a31b26888f26252882882ab2525150234a3236454a09553143c8c114a2649f92b27a23c24447a0a20a264d90772ec25e5d9a22764150315a6484f8628da2b48186516a4549284f92b414a492d1662549d0a492127eac9772522b4344a50c1434ab890a4a1a28d88f38c25a2ed0d1a2176a8844a52252568c68da2868a84550d5242b43b97a2aa4149786d146176908c90d166c4a93a0ce22a16c7f2ea6ac978609150ca3b8bb27c56d0313b2824fccd92d2ae5245d8aaa861941fd73314314315510a34a45a9574e432c2ac5d87f1dc4c8d11822b4328aca6e4551d0c10950e123c63c77252aa871095344564990f21663448a8a5252264ad13f4e43388738d23)
(k 9 25 0x252364489922b4448528ea4e443494a3a4f4295030d9344324990a5081a0a0f6929925942c8751662444a90d129344485411032649d22a0a5324454558cb13a8285992321c5c840d0523c3886092f43433496a7217a13e64a4a1568d8829d217a569760a9414af89914a2b4a185316620caa82426597320a23cc92f646c4c8ad19b2f45aa461929ca7e06594127d5f105484aa865a462cc9e850cbb13e3248713220652820a4f93d12a2cccb2742f5150c119662891860a521ad0d105252614a091d1ec3a4918ad2de5fc59891aaa264414a51031ad3f5dc324869391661211eca09391329988905e2422b894a7e22a3151d10e9d94925614608f294569392de2e44c92b13e8291534c7185043252f0c541427d7d23a206ac85d1591a22b29489922459c8193315a47466cc92debb8629891665bc9f91d48c46d490971290ea62a1a6598309494a3a44b21a4941f9773065f48e90527c8d85d11a3243248f1822064bcab08f14a41460a462a25697610e2aa569c60434d124214cb99495fc2e89927e474919964e48192b15a15a648bd1a618a5993d4ec14a868c90ad25a81894a9a252559391d24944c8a319a46c224c116a23c4848b09488f32cb30c54f4a48bd1ece1)))))
(br 151
(br 91
(br 105
(k 9 31 0x11d1a256a9a498cb142204b891d1324945a86aaf21b62b46914a948498a11a22b4a88cb17a4749f09315a4acc312b17a3586a88a1aa4ac668af29e23c5b0b893919616d291fc1a23885483e8b93446689517a172ae93908a5449329a8282d4931961244091d14254c3f98311e4384acbd4dc15e958c794621c998971964b4a69c220a1672ba4ac43a9e498a10bd3846d8c324a1fc5cd130934b547028e4b92529a2d49689322454857a3a0af24cad19615a4145491e948cd0a69b63848ea722549ba7a13e20a13eae92d344ba91d4445984a4870b3204478949125941022249ea76548950db4cc264448d510223c3f93e09f36d9f13d30c16c930959375dc61a8e25227630d2b4344cca38b34b42e4989112b46594e0a594e9481a28ea52514c98a924a4c5051731c23f8b495128a56496af20fe24cc309f15aae85152b29e4945e92d36c25cae91d4445348e99a0febfa420a1222414225514849284127a10e2bc479132f42b8968c793724a41444a562f40f4af15223c8993e27a2428292a12a2be5e8573544945e85eaa25749694536667c54ade0af484a7a6624a1d44cc5f2262baa78b512d14a24cd50bd514668579862550d14f186254aea8e03344c8e921252104258c326e21c5488295e29e23c950a797a44463ccb15e8d85aa1a689761aa1aa224498a14ac688db8921fcd089505491117a959020ea3445994d25a5c85e95a27653d2117627653d3307517647847929222494a694726e25c5bc492964b4db81d46d2f45284117624216a958ae44c4dcd111124a9993e276126b787f22253c9912d2525c4a08d529e25a888bd36d0b)
(br 93
(br 141
(k 8 23 0x60cb395f6dc4f4c516554c4388f2521aa0e9690a32a63598b23a2bc624b986b0a228c709290bd64d2b1514e42a65e8af2a44ac898a32464c49c89518632c8896a1aa5a42cec4aa2474918c315e2e69585eaa62d2a3911082a5251c8892318654451aba6889580ecd124c124c32c22a4634af26e48c5eade2a2222a79532e6504a693148433a594b48c514557547123504b98cb2622d49093915e868bb8708b9b4a57d670b4a1ab28a9a2229a65d8f14f54444d411975bc538a99054f533)
(br 153
(k 9 30 0x4b54f14a2b4689392825657b19232c6284f9aa5f4a290514f59450d5f17751c5952311d1dc4b52538e24253d730931023543f8af19617c12e48cb992d05ea3a324b497131a5f49c94513c578ae23a3258b53c4e84da0a3a45384ea4a2a4a0ace09b33aa28b3a5a1dc55a2617a0b65dce111e1fc1427082a97a278cb12e07d27c9304b3243247095e126e38b38b3a52334c1ae609616159c3f9c72ee17c658af11e25a6a9390cc2bc19c9b33a3342f92d24c270e12ac5cca384b15e5bc1454d0bd24c908bba8229c9c8ee2ce674b285719a29c3f8ab0be0b5584559c734a334a792617a9092d0bd384658b7aee2ce5789f48d0d1650b0a9e9697d2a229ce392528e4e4a0a224f425c278bd8e1434b797f2f23a4908a3877494694b295171c59d3d05f2bd5303556f0bd12a29c5489e67c2709b62ce5829a9e19a354688be1423f85e89d1aa4f8a7a2229a484a28ad28e57cac89d0fe444a8a4a4f41365e91125c3443850d17aa982757724a828688275672ca868bdaa61fc5cd9f2224152318c12d59c8e84fa9e0bd53d4d322869392825642f6a794d2a64e4649a225a88859d53484b78b3a7a27a85889a0a5458f)
(br 183
(k 8 21 0x286594514a398f2ba5852b2ce28654d0d1113142be6885ea3a16a0d65ea5619d2f4630b52e2888474bd09d495211431415152d09197a3346a8b50e14b50d05e92131438450d0b4b488896b4257d8312d13a322888e11926a4bf92154c4acb38932c24dccb90b63c9b0684ce9475ec4756925a1922d25ea1a3449e90b1294849b3065dc5b1231fc5fccb09497f14d50c2d8b52225049897a27886b4221a2f9970bd4f41dc8f26c5495f2421fd731212824e4a688f04aa42a893d19a4345a42243d2f4334d11214b4af09b0ce97326c9693d16cbb8cb0ee2ce119b719a12b674db92d27a3344f96a2bc3f895a2270cc188f62c1111242d91d27c9c94d27a59ca99451215cc2424e95e0fe484858ee216444d112b2226a86a894a42968509111aa5a89091e2ca1247092515e1d4528c507f18a2a83593a3345a921434c3)
(k 9 26 0x1362a24749518653c1584a94215148c5739e28653cb9aba1866295f0a1ad224c91b6e282544b993d156574448a110e518b9b1e1130a315c24c9b24627894a9eae90b24624c6706293659ca1a6e1368e8b28b662c2d22785b04f53c6a89f54c5149496923a62c4745b09f4ac26c2d9532d24a4858ad1266a84f8f25dc1f0932ac3844ac4918928c6a85b21c62c1e45723cbd14322665895854d2916c4e95e33a1362be1e419d654ac2c8512e22243885e9d2a899f12b5cc6596a137254a78fe31e44482a720bd316958a9ae62bc6595229e50c5849e8ae2524397715e44c918c50ce42cb38a34b424c2ca6dc931112d48115628aaf8318920fa2042d4ab28c28d3705760c0bc47488872a984098628a59c5c45450528a4e52926e898a193d23c414af0a2a7a2ac9b89f33a2864b457aca23c950af92650ca984d2e61dc2d8aea2225226cbd25a2a24b443a3a65cc19aa2c22cacea462222fa8e989153246db8a2b062a6b486b51c534a894f28e48d0b3445045a4154a311d2946a88f0921fcae8cb0823152916a5141c22b8b529a14a5cd4512d30c625690c31ac5c4708a131426c2886b1122d43e8a518a5e810d692f23451d51c14ab487712a57894a72868ca96110509520a8eb3a57cbc8ce9c22529b9232a630c24aa197d2a6574a79414442bc62a5a18a5c4ac895186414cb9772625cd8f1a142d21))))
(k 9 34 0xc107520a2d50510e16c2192125a3685293a494af2ce64c1d8528c22de9c88110d1aa1fc4f2ba618b395218c4ad1b09344c46c5494d21a294929512f64b433966075274928b523a53c2d4890a915e2545588f2361dcb790d15a324d10934e459a662523848e8ab13226c6a897024cc30fe4149095e53c3d886a6626c8993e196a88618c92264a8612ba2cc6098a2661528695d1823442bd2b55c4849585b2a63243455121a6682bc2722d46d01f3164dc9f0b52052912a1dc24294aa2a5861165334ab94605a89f2baa589d28a67496a523354709598234424caf326514bd84a9462d4549334f42d44997a099a426584ba564b45e85193e8588984e89705a9462e66ac599531962b8968be4ed2952cc98b299a23c55c296a3946858518c32164f86b095a523341196713e2cc5e8cb27623d6f09d2169e83a8c20fe32c5588f0d627c899521530a192b3261445593d1325aade274bd8a914a28c2249f2ce4b52924644c4a95e03f95e1aca3a529c82224b9823446584f9521428e8e91132165e88584851d142434a08a313e42cb988f2a65dcab92e27827c9725a2ac25d1d17a62859c5997736627c9728617d6f13b1844b42ad1d3349e8b782947f2224ecb2a529c823ab392d0461842792517a505292ee4f466957272254af4ccdb02f8a117a2969d89daae30c3c93728c6591b15a23664851d0d2422cc4798227ca7)))
(br 109
(k 8 29 0x16f20615234ca70a72b25b56129a504ba992352b2864926b993d29e29a44853833ace53ce5a3a32ebf8ab88e14e1f8869a53969c847b4e9989291d6246193113e1822d432c9d12234c4d88f24a29c970cd2de4eca98d317a3045191d1a21352b09904f89b25c5c8a11322a4c122228c478b88c32743f8658a929c25c8e94a071142384548b92825445191d29a52c659332e2b2a720a92744f4a73245a4528b798d1945495133e1324fca59ab49429ca32720fe28da52422ce4e430c972d428c574ad2909d0328a72ca545710a653c2a4d127a21a29ca793d47429d7f055a3a4484449727c434d34cc2752b5dc13a06b2750319c6194b13e25c3892b23a4e477)
(br 97
(k 9 29 0x12223469a362223997522617a9287505d5f41cc328bb40c564890963453d16a1a650ca50d30972ec930772ac2ec8f025468999282b3a7a44ca492124a25cb897f13e4e88e8921a21761fd1d1c25d429cb316a4855b06d1a240cc915115a4845444e94e9182ece114a2ac5189911e2ca888494b4346539962a61121e4468872b624c36895a421fce919213e658910771ec25c670e929c32c8293a13a59cab94612b2ae8e865ab623acb9132ee8d848491aa254c95890a224e4a48952da5049684486527259c4aa3a44d3709c93717a54c5584b31a888970f214a8e9131763253d314294448c12560ea648cb8cb3846884b91e2650d041456a6e61c9c97712e4f44151d2fa12e498c910d594564d314a20a7497628c5a957534434434435390c26b43994d19c30521089242274871052422245692b2ca5382cc9c83c98a21d6734a64c8d84f9a6184a5ae218a29c2192e29a22456464a1a2cc908b516425c4348929419cbb16511a15a498c514a5e8828a10972949b8e13452912527a24a484a89311260a74453d0bd48c4ea56246a4890a9a2424dcad91326254c48d490ca4acacae22e29684ad1111e63450a5225a20a9592529a59882889282234988b8aca5244a95929a4b57f0b3121314c903156f256918bb4344344344aa562ecd31112e24a4a690d13a56496923344d9)
(k 9 24 0xa52720a707b2428293a13f2744f9772ac478871374a414e9495a649491a2252294890c94f440cac8c910e05325d292ae48c2744b9252449e84e95a18a8e88189495a538629494e4e11031921924f8d127e434711254945e84393e2a44d91b2ce32cc90871563a86511118232c4398a19253856a5a07a4b88692a07aca8438b315213e5989f27a528a90d2174cb156304468c924624a2f48f0c193e3a85295a344e10ab0c90c521ccb12a4e84756712e498928a511a1c25985b26626c388c51266682a4ab0e1156888889d224c648a708f18a43849aa2156668334ab48c4cc9d05099265854d332944a4634bd24626ca895a8297613e20a5e959262294ba85ea7a2d49295108e2cc444324cb2ca1969e98a1252eca588d2fa5b44994d19a2d49ea7e17aa492d0b311a8689b8b92364343887515a23c258cd25a25c53936136689b215a0f62b44991d44424d4f08e23a5188f11203392623c528491125e85b146244ba8a9a661fc4acd90528498da9493e3350504f96f4443da6e2069c85f44f97a32c668712b23a4bb01249490e4344d8bd11a2b446c8f12125cbb2ea2545a9c213d2527089b15a434368a929cd3))))
(br 105
(k 9 26 0x17a25a17a28a908a12ecce87f16617a6aa3a1a26595105a90222a6184b2d49f12b294284990d146c568d51722425e85d88a8750c625c529293448f0d122c21cb30479a222c6111532d1111111127c278888b31fca68cb2de48461ace0feae83f83f9a22bc9695d0d128c908a912a53ce309f1c6296518a9115574479211865153b090a2222c548e315e3584f86049f116908b31aa23c27c951965745494e2264484495f196344a79752365343587f1422bc5da1a12112554c579554a48d84fa224e48e93b1510a54a50d0448a34a4568a995f1f44ca562424346089927a32c7f12a12b4ec8891d2c22663b89927a51c4a8cb29c27cb30a122653c438af30230c3d8a312e2a45e91d14a5d44a8cb28a4ecd11752724849e857a3613e48525153534a284f95315e96853d2b5bc0973451113e53c7f0d52deae84f92b24a4454713b504e33845fc47852d1d252a794515335427d150670ea2f88eade252b38658fe29e958508b39532564f845ade2e4658d50d123c9ea222aa514ae93d29a4c4478cb3a40febf97b2de67c9e8e31723a4618a991e22c66887196928748cb12a2d471859cbd354928d12a50b)
(br 94
(k 9 41 0x8f1773a49b4844a91d04f2ac8a93d54c8290b0a909c1d88119d2223b83b882956c18929162d412d4728a136ae9670bd95122a5784728a9188704619d23d1305aa42144578279a25448a94528251c54d0b2ba48c86a9e1cb22c9e86aa2659c5aa360d14cc670298d64b83a489af6046919452cec3854457d212bca790b2bab789195310b44d4316f2463182544d8a2518a99131535fc828a9a9e46ca186314619cb389758cbb13313344c908c528658c8d923013cbb1a2a789183d2bc8a9674444548988aa52354ba9592c6534a38b90ce314b396f21a5752d12e08b2ec6308728c23c5184b42ca593b2ae0bc750a98d608c5691b4ac224a714f0fc0fa14c4a86928608c29e918b53543458312925c23d0b19f54c54d8705a9aa318909c2242528af10b29e18c259872a62b84a95943458ce905721a89882911057584a9857449484414909122ba478b3a9a20a928479d2bd84a90b18a1dc529465d8b92964f8b3)
(br 113
(k 9 31 0x47460c44aaa2649e97509595e30c449670feb78615531325553328a2aaab8ad25a23a5a888a2a2ae9c94d06b11225c4c87b02849295e9594528264cc30af50c52d3907f2e4b18908508e130cc19765349f0889764ad1b13d13312d2768e905484810c1296a383044f2560c3102909764ed2309f04aa223f8611211e4a286d08652c3051b0ce55c9d99212153c5d8a595e1ec559830fe51860a160a32ecd51432de48c908612564b4c19472bcc18c115a2044694722a13e9984fa9e6ac9688e90e13e5187f17b54ca297615e54c61947306ba854d4f186b18888c1286534bb9ab29e6043184f28e4cd4b07718628c3fa361ec22a5790555c55c579232d426d0b043aae0e12bd4b11a18c3d9634ec2ac2787b0c64ac4f947082942484a28872ec5445f1531fc444a311b2d49734424254cbba9e42cbd9330ee11c919392364b4b313b2164149191b1a26055d11524a50455d0512d354908c924646c63c7712d2465dcbb1052bca9)
(br 89
(k 4 6 0x65a16484a98fe22c4f8a3)
(br 133
(k 6 24 0x252534959414cc4394d246186a888f28644c9e89891d24a5549494d1d221c89aa65d4b3a222a4a2827c949761d45589910e4f466a5a17612c6188732c4ad5d13355c9d85d92e13ea588b)
(br 83
(k 7 19 0x2be3f92b18128c9695313e24227c4fa6658c4392315a30c8d92904d8a1254b18a511b30d2b44430c8f2ba2a413e608cd306574518a91aa968948c11aa46c4d88f4342beb19965d85d90527a55c6a9530ee51ca58a32564593b)
(k 9 31 0xa914a5143a92b146545212ba05849f2246493d31e57882952574a69112724946a84fa561a240a5220a4ac4f92a0a34aca19132c61ec4d8671562746494f0484c30fea593e4ccae98a1868d89484495e458242444950ee4749294d20a48cae9592864b4479864cc6888b334095a964b4c34a4998cd1828686890d51c23a9e92903f93e4746095f09e3352111b48c46d4711d434458d52662a46896a0cd28c222519a225c6586b0b531427c9d0cb43446c8f2ce53c2369594b25260c11e61ade614a19673565044ad0d2bc25d330892a51507f1292bcaf90d54c2844ad1d1924e4a694104a95618c56a42af85692b2eea786712e61c4ac2549e8c613ca887f5bc13e9088764c30458c9560c60d4311e12c2d494a26266a381fd2b30d11053d11096bb9470a8a424a49893928664913095a226194d121474c1967282b88608648969863a44855127c4784311144c5593d22a57844c30543444c784d0ee51c8b04941f53315a16a9ea222228e82d53d2ee59cac888ac2c79431cf4b521058d21444a892a1615ec7491512e6198754c324c09521d24b44592919d4144cd532ce2a4d50af24212a304958a8ac653ca09472624e4928811474548ea22242a98a9b0e15a3a533152534a2a4615127a29e88a42354444e129a22291888a8e8d8df94129e16327cbe94315a5ec5a98f5448d9251254cc96894a3a2669e9961294ac9c94329a354b794114332d5d18104f9960ae579434147085591547459c9098623a9e8aea8e15e958a1aa620a46860a520e14752d0ab06089e2f24a8ad664a98829392d228d150a9abe584a69472b25bd3d09530c584a994f4ac4688e92915eaa8bd89711a15ea988a8af1fc3858b23630d83444444d79052ba59c57ccb0cb48c8e8aca566a9a223a0cd324af0c098a70857996354a392d434bb))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000004011000804000000000000000000000000001, 0x405d5448000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000004000000011000804000000000000000000000000001, 0x40405d5448000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000401000804000000000000000000000000001, 0x10dd5548000080000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000001020004000000000000000000000000001, 0x1dde48000000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, false), (146, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, false), (146, false), (170, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, false), (142, true), (116, false), (131, false), (91, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, false), (123, false), (125, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2.result
